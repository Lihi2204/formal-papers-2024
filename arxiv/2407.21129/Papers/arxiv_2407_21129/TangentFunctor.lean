module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Paré, "Taut functors and the
   difference operator", arXiv:2407.21129, https://arxiv.org/abs/2407.21129, DOI:
   https://doi.org/10.70930/tac/6c9naj3e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Products.Basic
public import Papers.arxiv_2407_21129.ChainRule

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The Tangent Lax Monoidal Functor on Taut Endofunctors

Formalization of Section 3.3, Part 2 (`Section3.tex`,
lines 1165–1212) of Robert Paré, *Taut functors and the difference operator* (`arXiv:2407.21129`):

* Componentwise characterization of monomorphisms (`mono_prod_iff`) and pullback squares
  (`isPullback_prod_iff`) in Cartesian products of categories `C × D`.
* The tangent projection `tangentSpaceProj : (Type u × Type u) ⥤ Type u` and the tangent lift
  `tangentObj F : (Type u × Type u) ⥤ (Type u × Type u)` sending `(A, B)` to
  `(F A, Δ[F](A) × B)`, together with its tautness (`isTaut_tangentObj`).
* Linearity in the second variable (`Section3.tex`, lines 1176–1178): the partial functor
  `tangentSecondVarFunctor F A` (`B ↦ Δ[F](A) × B`) is left adjoint to
  `powerFunctor ((delta F).obj A)` (`tangentSecondVarAdjunction`), hence preserves colimits of all
  sizes (`instPreservesColimitsOfSizeTangentSecondVarFunctor`), and is canonically determined by
  its value at `1` (`tangentSecondVarIsoFromAtUnit`).
* Functoriality along taut natural transformations (`tangentMap`, `isTautNatTrans_tangentMap`,
  `tangentEndoFunctor`).
* Theorem `\label{Thm-DMMonoidal}` (`Section3.tex`, lines 1185–1200): the lax monoidal structure
  `instLaxMonoidalTangentEndoFunctor` on
  `tangentEndoFunctor : TautEndo (Type u) ⥤ TautEndo (Type u × Type u)`, bundled as
  `tangentLaxMonoidalFunctor`, with invertible unit comparison
  (`instIsIsoLaxMonoidalUnitTangentEndoFunctor`) and monic tensorator
  (`mono_laxMonoidal_μ_tangentEndoFunctor`).

## Formalization Notes
None. Note on terminology: in `Section3.tex` (lines 1180, 1185–1200) the author uses "monoidal
functor" in the classical lax monoidal sense (`Functor.LaxMonoidal`), as induced by the lax chain
rule `γ_{G,F}` (lines 1165–1166) and applied to transport monads in Section 4.5 (lines 944–954).
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits
open MonoidalCategory

section ProductCategoryPullbacks

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A morphism in a product category `C × D` is monic if and only if both of its components are
monic. -/
theorem mono_prod_iff {X Y : C × D} (f : X ⟶ Y) :
    Mono f ↔ Mono f.1 ∧ Mono f.2 := by
  refine ⟨fun hf ↦ ⟨⟨fun {Z₁} g₁ h₁ hEq ↦ ?_⟩, ⟨fun {Z₂} g₂ h₂ hEq ↦ ?_⟩⟩,
    fun ⟨hf₁, hf₂⟩ ↦ ⟨fun {Z} g h hEq ↦ ?_⟩⟩
  · have hpair : ((g₁, 𝟙 X.2) : (Z₁, X.2) ⟶ X) ≫ f = ((h₁, 𝟙 X.2) : (Z₁, X.2) ⟶ X) ≫ f :=
      Prod.hom_ext hEq rfl
    exact congrArg _root_.Prod.fst ((cancel_mono f).1 hpair)
  · have hpair : ((𝟙 X.1, g₂) : (X.1, Z₂) ⟶ X) ≫ f = ((𝟙 X.1, h₂) : (X.1, Z₂) ⟶ X) ≫ f :=
      Prod.hom_ext rfl hEq
    exact congrArg _root_.Prod.snd ((cancel_mono f).1 hpair)
  · exact Prod.hom_ext ((cancel_mono f.1).1 (congrArg _root_.Prod.fst hEq))
      ((cancel_mono f.2).1 (congrArg _root_.Prod.snd hEq))

/-- A square in a product category `C × D` is a pullback square if and only if both component
squares are pullback squares in `C` and `D`. -/
theorem isPullback_prod_iff {P X Y Z : C × D}
    (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback fst snd f g ↔
      IsPullback fst.1 snd.1 f.1 g.1 ∧ IsPullback fst.2 snd.2 f.2 g.2 := by
  constructor
  · intro h
    refine ⟨IsPullback.of_isLimit' ⟨congrArg _root_.Prod.fst h.w⟩
        (PullbackCone.isLimitAux' _ fun s ↦ ?_),
      IsPullback.of_isLimit' ⟨congrArg _root_.Prod.snd h.w⟩
        (PullbackCone.isLimitAux' _ fun s ↦ ?_)⟩
    · have hw₂ : fst.2 ≫ f.2 = snd.2 ≫ g.2 := (_root_.Prod.mk.inj h.w).2
      have hcond : ((s.fst, fst.2) : (s.pt, P.2) ⟶ X) ≫ f =
          ((s.snd, snd.2) : (s.pt, P.2) ⟶ Y) ≫ g := Prod.hom_ext s.condition hw₂
      let l := h.lift ((s.fst, fst.2) : (s.pt, P.2) ⟶ X) ((s.snd, snd.2) : (s.pt, P.2) ⟶ Y) hcond
      refine ⟨l.1, (_root_.Prod.mk.inj (h.lift_fst _ _ hcond)).1,
        (_root_.Prod.mk.inj (h.lift_snd _ _ hcond)).1, fun {m} hm₁ hm₂ ↦ ?_⟩
      have hmEq : ((m, 𝟙 P.2) : (s.pt, P.2) ⟶ P) = l :=
        h.hom_ext
          ((Prod.hom_ext hm₁ (Category.id_comp fst.2)).trans (h.lift_fst _ _ hcond).symm)
          ((Prod.hom_ext hm₂ (Category.id_comp snd.2)).trans (h.lift_snd _ _ hcond).symm)
      exact (_root_.Prod.mk.inj hmEq).1
    · have hw₁ : fst.1 ≫ f.1 = snd.1 ≫ g.1 := (_root_.Prod.mk.inj h.w).1
      have hcond : ((fst.1, s.fst) : (P.1, s.pt) ⟶ X) ≫ f =
          ((snd.1, s.snd) : (P.1, s.pt) ⟶ Y) ≫ g := Prod.hom_ext hw₁ s.condition
      let l := h.lift ((fst.1, s.fst) : (P.1, s.pt) ⟶ X) ((snd.1, s.snd) : (P.1, s.pt) ⟶ Y) hcond
      refine ⟨l.2, (_root_.Prod.mk.inj (h.lift_fst _ _ hcond)).2,
        (_root_.Prod.mk.inj (h.lift_snd _ _ hcond)).2, fun {m} hm₁ hm₂ ↦ ?_⟩
      have hmEq : ((𝟙 P.1, m) : (P.1, s.pt) ⟶ P) = l :=
        h.hom_ext
          ((Prod.hom_ext (Category.id_comp fst.1) hm₁).trans (h.lift_fst _ _ hcond).symm)
          ((Prod.hom_ext (Category.id_comp snd.1) hm₂).trans (h.lift_snd _ _ hcond).symm)
      exact (_root_.Prod.mk.inj hmEq).2
  · rintro ⟨h₁, h₂⟩
    refine IsPullback.of_isLimit' ⟨Prod.hom_ext h₁.w h₂.w⟩
      (PullbackCone.isLimitAux' _ fun s ↦ ?_)
    have hc₁ : s.fst.1 ≫ f.1 = s.snd.1 ≫ g.1 := congrArg _root_.Prod.fst s.condition
    have hc₂ : s.fst.2 ≫ f.2 = s.snd.2 ≫ g.2 := congrArg _root_.Prod.snd s.condition
    refine ⟨(h₁.lift s.fst.1 s.snd.1 hc₁, h₂.lift s.fst.2 s.snd.2 hc₂),
      Prod.hom_ext (h₁.lift_fst _ _ hc₁) (h₂.lift_fst _ _ hc₂),
      Prod.hom_ext (h₁.lift_snd _ _ hc₁) (h₂.lift_snd _ _ hc₂),
      fun {m} hm₁ hm₂ ↦ Prod.hom_ext
        (h₁.hom_ext ((congrArg _root_.Prod.fst hm₁).trans (h₁.lift_fst _ _ hc₁).symm)
          ((congrArg _root_.Prod.fst hm₂).trans (h₁.lift_snd _ _ hc₁).symm))
        (h₂.hom_ext ((congrArg _root_.Prod.snd hm₁).trans (h₂.lift_fst _ _ hc₂).symm)
          ((congrArg _root_.Prod.snd hm₂).trans (h₂.lift_snd _ _ hc₂).symm))⟩

end ProductCategoryPullbacks

section TangentObjectAndLinearity

universe w w' u

/-- The unique element `Sum.inr PUnit.unit` of `(delta (𝟭 (Type u))).obj A`. -/
def deltaIdUnit (A : Type u) : (delta (𝟭 (Type u))).obj A :=
  ⟨.inr PUnit.unit, fun ⟨_, h⟩ ↦ Sum.inl_ne_inr h⟩

/-- Underlying value of `deltaIdUnit`. -/
@[simp] lemma deltaIdUnit_val (A : Type u) :
    (deltaIdUnit A).1 = (.inr PUnit.unit : A ⊕ PUnit.{u + 1}) := rfl

/-- Every element of `(delta (𝟭 (Type u))).obj A` equals `deltaIdUnit A`. -/
lemma eq_deltaIdUnit {A : Type u} (u : (delta (𝟭 (Type u))).obj A) : u = deltaIdUnit A := by
  rcases u with ⟨a | ⟨⟩, hu⟩
  · exact False.elim (hu ⟨a, rfl⟩)
  · rfl

/-- Action of `(delta (𝟭 (Type u))).map f` on `deltaIdUnit`. -/
lemma delta_id_map_deltaIdUnit {A B : Type u} (f : A ⟶ B) :
    (delta (𝟭 (Type u))).map f (deltaIdUnit A) = deltaIdUnit B :=
  eq_deltaIdUnit _

/-- Compatibility of `deltaIdIso.inv` with `deltaIdUnit`. -/
lemma deltaIdIso_inv_app_unit (A : Type u) (p : PUnit.{u + 1}) :
    deltaIdIso.inv.app A p = deltaIdUnit A :=
  eq_deltaIdUnit _

private lemma isPullback_types_prod_map {P₁ X₁ Y₁ Z₁ P₂ X₂ Y₂ Z₂ : Type u}
    {fst₁ : P₁ ⟶ X₁} {snd₁ : P₁ ⟶ Y₁} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁}
    {fst₂ : P₂ ⟶ X₂} {snd₂ : P₂ ⟶ Y₂} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}
    (h₁ : IsPullback fst₁ snd₁ f₁ g₁) (h₂ : IsPullback fst₂ snd₂ f₂ g₂) :
    IsPullback (↾_root_.Prod.map fst₁ fst₂ : P₁ × P₂ ⟶ X₁ × X₂)
      (↾_root_.Prod.map snd₁ snd₂ : P₁ × P₂ ⟶ Y₁ × Y₂)
      (↾_root_.Prod.map f₁ f₂ : X₁ × X₂ ⟶ Z₁ × Z₂)
      (↾_root_.Prod.map g₁ g₂ : Y₁ × Y₂ ⟶ Z₁ × Z₂) := by
  obtain ⟨hw₁, hinj₁, hex₁⟩ := (Types.isPullback_iff _ _ _ _).1 h₁
  obtain ⟨hw₂, hinj₂, hex₂⟩ := (Types.isPullback_iff _ _ _ _).1 h₂
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext; rintro ⟨p₁, p₂⟩
    change (f₁ (fst₁ p₁), f₂ (fst₂ p₂)) = (g₁ (snd₁ p₁), g₂ (snd₂ p₂))
    exact _root_.Prod.ext (ConcreteCategory.congr_hom hw₁ p₁)
      (ConcreteCategory.congr_hom hw₂ p₂)
  · rintro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ ⟨hfst, hsnd⟩
    exact _root_.Prod.ext
      (hinj₁ p₁ q₁ ⟨(_root_.Prod.mk.inj hfst).1, (_root_.Prod.mk.inj hsnd).1⟩)
      (hinj₂ p₂ q₂ ⟨(_root_.Prod.mk.inj hfst).2, (_root_.Prod.mk.inj hsnd).2⟩)
  · rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hEq
    obtain ⟨p₁, hp₁x, hp₁y⟩ := hex₁ x₁ y₁ ((_root_.Prod.mk.inj hEq).1)
    obtain ⟨p₂, hp₂x, hp₂y⟩ := hex₂ x₂ y₂ ((_root_.Prod.mk.inj hEq).2)
    exact ⟨(p₁, p₂), _root_.Prod.ext hp₁x hp₂x, _root_.Prod.ext hp₁y hp₂y⟩

private lemma isPullback_id_horiz_types {X Y : Type u} (m : X ⟶ Y) :
    IsPullback (𝟙 X) m m (𝟙 Y) :=
  (Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun _ _ ⟨h, _⟩ ↦ h, fun x _ hxy ↦ ⟨x, rfl, hxy⟩⟩

/-- First projection `P₁ : Type u × Type u ⥤ Type u`, modeling the tangent bundle projection on
`Set` (`Section3.tex`, lines 1168–1169). -/
def tangentSpaceProj : (Type u × Type u) ⥤ Type u :=
  CategoryTheory.Prod.fst (Type u) (Type u)

/-- Evaluation of `tangentSpaceProj` on objects. -/
@[simp] lemma tangentSpaceProj_obj (X : Type u × Type u) :
    tangentSpaceProj.obj X = X.1 := rfl

/-- Evaluation of `tangentSpaceProj` on morphisms. -/
@[simp] lemma tangentSpaceProj_map {X Y : Type u × Type u} (f : X ⟶ Y) :
    tangentSpaceProj.map f = f.1 := rfl

/-- The tangent lift `D(F) : (Type u × Type u) ⥤ (Type u × Type u)` of a taut endofunctor `F`
sending `(A, B)` to `(F A, Δ[F](A) × B)` (`Section3.tex`, lines 1170–1175). -/
def tangentObj (F : Type u ⥤ Type u) [IsTaut F] : (Type u × Type u) ⥤ (Type u × Type u) where
  obj X := (F.obj X.1, (delta F).obj X.1 × X.2)
  map f := (F.map f.1, ↾_root_.Prod.map ((delta F).map f.1) f.2)
  map_id X := by
    refine Prod.hom_ext (F.map_id X.1) ?_
    apply ConcreteCategory.hom_ext; rintro ⟨u, b⟩
    change ((delta F).map (𝟙 X.1) u, b) = (u, b)
    rw [(delta F).map_id]; rfl
  map_comp f g := by
    refine Prod.hom_ext (F.map_comp f.1 g.1) ?_
    apply ConcreteCategory.hom_ext; rintro ⟨u, b⟩
    change ((delta F).map (f.1 ≫ g.1) u, g.2 (f.2 b)) =
      ((delta F).map g.1 ((delta F).map f.1 u), g.2 (f.2 b))
    rw [(delta F).map_comp]; rfl

/-- Object action of `tangentObj F`. -/
@[simp] lemma tangentObj_obj (F : Type u ⥤ Type u) [IsTaut F] (X : Type u × Type u) :
    (tangentObj F).obj X = (F.obj X.1, (delta F).obj X.1 × X.2) := rfl

/-- First component of `(tangentObj F).map f`. -/
@[simp] lemma tangentObj_map_fst (F : Type u ⥤ Type u) [IsTaut F] {X Y : Type u × Type u}
    (f : X ⟶ Y) : ((tangentObj F).map f).1 = F.map f.1 := rfl

/-- Second component of `(tangentObj F).map f` evaluated on a pair `(u, b)`. -/
lemma tangentObj_map_snd_apply (F : Type u ⥤ Type u) [IsTaut F] {X Y : Type u × Type u}
    (f : X ⟶ Y) (p : (delta F).obj X.1 × X.2) :
    ((tangentObj F).map f).2 p = ((delta F).map f.1 p.1, f.2 p.2) := rfl

/-- `tangentObj F` commutes strictly with `tangentSpaceProj` (`P₁ ∘ D(F) = F ∘ P₁`). -/
@[simp] theorem tangentObj_comp_tangentSpaceProj (F : Type u ⥤ Type u) [IsTaut F] :
    tangentObj F ⋙ tangentSpaceProj = tangentSpaceProj ⋙ F := rfl

/-- For every taut endofunctor `F` on `Type u`, `tangentObj F` is a taut endofunctor on
`Type u × Type u` (`Section3.tex`, lines 1188–1197). -/
theorem isTaut_tangentObj (F : Type u ⥤ Type u) [IsTaut F] : IsTaut (tangentObj F) where
  map_isPullback {P X Y Z fst snd f g} hg hpb := by
    obtain ⟨_, _⟩ := (mono_prod_iff g).1 hg
    obtain ⟨hpb₁, hpb₂⟩ := (isPullback_prod_iff fst snd f g).1 hpb
    exact (isPullback_prod_iff _ _ _ _).2
      ⟨IsTaut.map_isPullback (F := F) hpb₁,
       isPullback_types_prod_map (IsTaut.map_isPullback (F := delta F) hpb₁) hpb₂⟩

/-- Typeclass instance witnessing that `tangentObj F` is taut. -/
instance instIsTautTangentObj (F : Type u ⥤ Type u) [IsTaut F] : IsTaut (tangentObj F) :=
  isTaut_tangentObj F

/-- Left-multiplication endofunctor `B ↦ C × B` on `Type u`. -/
def leftProdFunctor (C : Type u) : Type u ⥤ Type u where
  obj B := C × B
  map g := ↾_root_.Prod.map id g

/-- Second-variable partial functor `B ↦ ((tangentObj F).obj (A, B)).2 = (delta F).obj A × B`
for fixed `A : Type u` (`Section3.tex`, lines 1176–1178). -/
def tangentSecondVarFunctor (F : Type u ⥤ Type u) [IsTaut F] (A : Type u) : Type u ⥤ Type u :=
  leftProdFunctor ((delta F).obj A)

/-- Object evaluation of `tangentSecondVarFunctor`. -/
@[simp] lemma tangentSecondVarFunctor_obj (F : Type u ⥤ Type u) [IsTaut F] (A B : Type u) :
    (tangentSecondVarFunctor F A).obj B = ((delta F).obj A × B) := rfl

/-- Morphism evaluation of `tangentSecondVarFunctor`. -/
lemma tangentSecondVarFunctor_map_apply (F : Type u ⥤ Type u) [IsTaut F] (A : Type u)
    {B₁ B₂ : Type u} (g : B₁ ⟶ B₂) (p : (delta F).obj A × B₁) :
    (tangentSecondVarFunctor F A).map g p = (p.1, g p.2) := rfl

/-- Explicit currying adjunction `tangentSecondVarFunctor F A ⊣ powerFunctor ((delta F).obj A)`. -/
def tangentSecondVarAdjunction (F : Type u ⥤ Type u) [IsTaut F] (A : Type u) :
    tangentSecondVarFunctor F A ⊣ powerFunctor ((delta F).obj A) where
  unit := { app := fun _ ↦ ↾fun b d ↦ (d, b) }
  counit := { app := fun _ ↦ ↾fun p ↦ p.2 p.1 }

/-- Linearity of `D(F)` in the second variable (`Section3.tex`, lines 1176–1177): for every fixed
`A`, `tangentSecondVarFunctor F A` preserves colimits of every size. -/
instance instPreservesColimitsOfSizeTangentSecondVarFunctor (F : Type u ⥤ Type u) [IsTaut F]
    (A : Type u) : PreservesColimitsOfSize.{w', w} (tangentSecondVarFunctor F A) :=
  (tangentSecondVarAdjunction F A).leftAdjoint_preservesColimits

/-- Evaluating the second component of `D(F)(A, 1)` recovers `(delta F).obj A`
(`Section3.tex`, lines 1177–1178). -/
def tangentSecondVarAtUnitEquiv (F : Type u ⥤ Type u) [IsTaut F] (A : Type u) :
    ((tangentObj.{u} F).obj (A, PUnit.{u + 1})).2 ≃ (delta F).obj A :=
  Equiv.prodPUnit ((delta F).obj A)

/-- Natural isomorphism reconstructing `tangentSecondVarFunctor F A` from the value of `D(F)` at
`(A, 1)` (`Section3.tex`, lines 1177–1178). -/
def tangentSecondVarIsoFromAtUnit (F : Type u ⥤ Type u) [IsTaut F] (A : Type u) :
    tangentSecondVarFunctor F A ≅ leftProdFunctor (((tangentObj.{u} F).obj (A, PUnit.{u + 1})).2) :=
  NatIso.ofComponents
    (fun B ↦ ({ toFun := fun ⟨d, b⟩ ↦ ((d, PUnit.unit), b)
                invFun := fun ⟨⟨d, _⟩, b⟩ ↦ (d, b)
                left_inv := fun ⟨_, _⟩ ↦ rfl
                right_inv := fun ⟨⟨_, ⟨⟩⟩, _⟩ ↦ rfl } :
      (tangentSecondVarFunctor F A).obj B ≃
        (leftProdFunctor (((tangentObj.{u} F).obj (A, PUnit.{u + 1})).2)).obj B).toIso)
    fun _ ↦ rfl

end TangentObjectAndLinearity

section TangentFunctorAndLaxMonoidal

universe u

/-- Action of the tangent functor `D` on a taut natural transformation `t : F ⟶ G`:
`D(t)(A, B) = (t_A, Δ[t]_A × id_B)`. -/
def tangentMap {F G : Type u ⥤ Type u} [IsTaut F] [IsTaut G]
    (t : F ⟶ G) (ht : IsTautNatTrans t) : tangentObj F ⟶ tangentObj G where
  app X := (t.app X.1, ↾_root_.Prod.map ((deltaMap t ht).app X.1) id)
  naturality {X Y} f := by
    refine Prod.hom_ext (t.naturality f.1) ?_
    apply ConcreteCategory.hom_ext; rintro ⟨u, b⟩
    change ((deltaMap t ht).app Y.1 ((delta F).map f.1 u), f.2 b) =
      ((delta G).map f.1 ((deltaMap t ht).app X.1 u), f.2 b)
    rw [NatTrans.naturality_apply (deltaMap t ht) f.1 u]

/-- First component of `(tangentMap t ht).app X`. -/
@[simp] lemma tangentMap_app_fst {F G : Type u ⥤ Type u} [IsTaut F] [IsTaut G]
    (t : F ⟶ G) (ht : IsTautNatTrans t) (X : Type u × Type u) :
    ((tangentMap t ht).app X).1 = t.app X.1 := rfl

/-- Second component of `(tangentMap t ht).app X` applied to `(u, b)`. -/
lemma tangentMap_app_snd_apply {F G : Type u ⥤ Type u} [IsTaut F] [IsTaut G]
    (t : F ⟶ G) (ht : IsTautNatTrans t) (X : Type u × Type u) (p : (delta F).obj X.1 × X.2) :
    ((tangentMap t ht).app X).2 p = ((deltaMap t ht).app X.1 p.1, p.2) := rfl

/-- Identity law `tangentMap (𝟙 F) _ = 𝟙 (tangentObj F)`. -/
theorem tangentMap_id (F : Type u ⥤ Type u) [IsTaut F] (h : IsTautNatTrans (𝟙 F)) :
    tangentMap (𝟙 F) h = 𝟙 (tangentObj F) := by
  ext X : 2
  refine Prod.hom_ext rfl ?_
  apply ConcreteCategory.hom_ext; rintro ⟨u, b⟩
  change ((deltaMap (𝟙 F) h).app X.1 u, b) = (u, b)
  rw [deltaMap_id]; rfl

/-- Composition law `tangentMap (t ≫ s) _ = tangentMap t ht ≫ tangentMap s hs`. -/
theorem tangentMap_comp {F G H : Type u ⥤ Type u} [IsTaut F] [IsTaut G] [IsTaut H]
    {t : F ⟶ G} {s : G ⟶ H} (ht : IsTautNatTrans t) (hs : IsTautNatTrans s)
    (hts : IsTautNatTrans (t ≫ s)) :
    tangentMap (t ≫ s) hts = tangentMap t ht ≫ tangentMap s hs := by
  ext X : 2
  refine Prod.hom_ext rfl ?_
  apply ConcreteCategory.hom_ext; rintro ⟨u, b⟩
  exact _root_.Prod.ext (delta_ext rfl) rfl

/-- For every taut natural transformation `t : F ⟶ G`, `tangentMap t ht` is taut. -/
theorem isTautNatTrans_tangentMap {F G : Type u ⥤ Type u} [IsTaut F] [IsTaut G]
    (t : F ⟶ G) (ht : IsTautNatTrans t) : IsTautNatTrans (tangentMap t ht) := by
  rw [isTautNatTrans_iff]; intro X Y m hm
  obtain ⟨_, _⟩ := (mono_prod_iff m).1 hm
  exact (isPullback_prod_iff _ _ _ _).2
    ⟨ht.isPullback m.1,
     isPullback_types_prod_map ((isTautNatTrans_deltaMap t ht).isPullback m.1)
       (isPullback_id_horiz_types m.2)⟩

/-- The tangent functor `D : End_Taut(Set) ⥤ End_Taut(Set × Set)`
(`Section3.tex`, lines 1188–1198). -/
def tangentEndoFunctor : TautEndo (Type u) ⥤ TautEndo (Type u × Type u) where
  obj F := ⟨@tangentObj F.1 F.2, @isTaut_tangentObj F.1 F.2⟩
  map {F G} α := ⟨@tangentMap F.1 G.1 F.2 G.2 α.1 α.2,
    @isTautNatTrans_tangentMap F.1 G.1 F.2 G.2 α.1 α.2⟩
  map_id F := Subtype.ext (@tangentMap_id F.1 F.2 (isTautNatTrans_id F.1))
  map_comp {F G H} α β := Subtype.ext
    (@tangentMap_comp F.1 G.1 H.1 F.2 G.2 H.2 _ _ α.2 β.2 (α.2.comp β.2))

/-- Underlying functor of `tangentEndoFunctor.obj F`. -/
@[simp] lemma tangentEndoFunctor_obj_val (F : TautEndo (Type u)) :
    (tangentEndoFunctor.obj F).1 = @tangentObj F.1 F.2 := rfl

/-- Underlying natural transformation of `tangentEndoFunctor.map α`. -/
@[simp] lemma tangentEndoFunctor_map_val {F G : TautEndo (Type u)} (α : F ⟶ G) :
    (tangentEndoFunctor.map α).1 = @tangentMap F.1 G.1 F.2 G.2 α.1 α.2 := rfl

/-- Canonical natural isomorphism `𝟭 (Type u × Type u) ≅ tangentObj (𝟭 (Type u))` induced by
`deltaIdIso.inv : const PUnit ≅ delta (𝟭 (Type u))`. -/
noncomputable def tangentUnitIso : 𝟭 (Type u × Type u) ≅ tangentObj (𝟭 (Type u)) where
  hom :=
    { app := fun X ↦ (𝟙 X.1, ↾fun b ↦ (deltaIdIso.inv.app X.1 PUnit.unit, b))
      naturality := fun {X Y} f ↦ by
        refine Prod.hom_ext (by change f.1 ≫ 𝟙 Y.1 = 𝟙 X.1 ≫ f.1; simp) ?_
        apply ConcreteCategory.hom_ext; intro b
        exact _root_.Prod.ext ((eq_deltaIdUnit _).trans (eq_deltaIdUnit _).symm) rfl }
  inv :=
    { app := fun X ↦ (𝟙 X.1, ↾_root_.Prod.snd)
      naturality := fun {X Y} f ↦ Prod.hom_ext (by change f.1 ≫ 𝟙 Y.1 = 𝟙 X.1 ≫ f.1; simp) rfl }
  hom_inv_id := by ext X : 2; exact Prod.hom_ext rfl rfl
  inv_hom_id := by
    ext X : 2
    refine Prod.hom_ext rfl ?_
    apply ConcreteCategory.hom_ext; rintro ⟨u, b⟩
    change (deltaIdIso.inv.app X.1 PUnit.unit, b) = (u, b)
    rw [deltaIdIso_inv_app_unit, eq_deltaIdUnit u]

/-- Tensorator natural transformation
`tangentObj F ⋙ tangentObj G ⟶ tangentObj (F ⋙ G)` induced by `chainRuleApp F G`. -/
def tangentMulNatTrans (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G] :
    tangentObj F ⋙ tangentObj G ⟶ tangentObj (F ⋙ G) where
  app X := (𝟙 (G.obj (F.obj X.1)), ↾fun ⟨y, x, b⟩ ↦ (chainRuleApp F G X.1 (y, x), b))
  naturality {X Y} f := by
    refine Prod.hom_ext
      (by change G.map (F.map f.1) ≫ 𝟙 _ = 𝟙 _ ≫ G.map (F.map f.1); simp) ?_
    apply ConcreteCategory.hom_ext
    rintro ⟨(y : (delta G).obj (F.obj X.1)), (x : (delta F).obj X.1), (b : X.2)⟩
    change (chainRuleApp F G Y.1 ((delta G).map (F.map f.1) y, (delta F).map f.1 x), f.2 b) =
      ((delta (F ⋙ G)).map f.1 (chainRuleApp F G X.1 (y, x)), f.2 b)
    rw [← chainRuleApp_naturality]

/-- First component of `(tangentMulNatTrans F G).app X`. -/
@[simp] lemma tangentMulNatTrans_app_fst (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G]
    (X : Type u × Type u) :
    ((tangentMulNatTrans F G).app X).1 = 𝟙 (G.obj (F.obj X.1)) := rfl

/-- Second component of `(tangentMulNatTrans F G).app X` applied to `(y, (x, b))`. -/
lemma tangentMulNatTrans_app_snd_apply (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G]
    (X : Type u × Type u) (y : (delta G).obj (F.obj X.1)) (x : (delta F).obj X.1) (b : X.2) :
    ((tangentMulNatTrans F G).app X).2 (y, (x, b)) = (chainRuleApp F G X.1 (y, x), b) := rfl

/-- Bridge expressing the second component of `tangentMulNatTrans F G` directly via the categorical
`chainRuleTrans F G`. -/
theorem tangentMulNatTrans_app_snd_chainRuleTrans (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G]
    (X : Type u × Type u) (y : (delta G).obj (F.obj X.1)) (x : (delta F).obj X.1) (b : X.2) :
    ((tangentMulNatTrans F G).app X).2 (y, (x, b)) =
      ((chainRuleTrans F G).app X.1 (FunctorToTypes.prodMk y x), b) := by
  rw [chainRuleTrans_app_prodMk]; rfl

private lemma isPullback_chainRuleApp (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G]
    {A₁ A₂ : Type u} (m : A₁ ⟶ A₂) [Mono m] :
    IsPullback (↾chainRuleApp F G A₁)
      (↾_root_.Prod.map ((delta G).map (F.map m)) ((delta F).map m))
      ((delta (F ⋙ G)).map m) (↾chainRuleApp F G A₂) := by
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext; rintro ⟨y, x⟩
    exact chainRuleApp_naturality F G m y x
  · rintro ⟨y₁, x₁⟩ ⟨y₂, x₂⟩ ⟨h, _⟩; exact injective_chainRuleApp F G A₁ h
  · rintro u ⟨y₂, x₂⟩ hEq
    have hpb := (isTautNatTrans_chainRuleTrans F G).isPullback m
    let p₂ : ((F ⋙ delta G) ⨯ delta F).obj A₂ := FunctorToTypes.prodMk y₂ x₂
    have hEq' : (delta (F ⋙ G)).map m u = (chainRuleTrans F G).app A₂ p₂ :=
      hEq.trans (chainRuleTrans_app_prodMk F G A₂ y₂ x₂).symm
    obtain ⟨p₁, hp₁_app, hp₁_map⟩ := Types.exists_of_isPullback hpb u p₂ hEq'
    obtain ⟨⟨y₁, x₁⟩, rfl⟩ :=
      (FunctorToTypes.binaryProductEquiv (F ⋙ delta G) (delta F) A₁).symm.surjective p₁
    let p₁' : ((F ⋙ delta G) ⨯ delta F).obj A₁ := FunctorToTypes.prodMk y₁ x₁
    have hp₁_eq : ((F ⋙ delta G) ⨯ delta F).map m p₁' = p₂ := hp₁_map
    let fstProj : (F ⋙ delta G) ⨯ delta F ⟶ F ⋙ delta G := Limits.prod.fst
    let sndProj : (F ⋙ delta G) ⨯ delta F ⟶ delta F := Limits.prod.snd
    have hy : (delta G).map (F.map m) y₁ = y₂ := by
      have hfst := congrArg (fstProj.app A₂) hp₁_eq
      have hnat := NatTrans.naturality_apply fstProj m p₁'
      exact (congrArg ((F ⋙ delta G).map m)
        (FunctorToTypes.prodMk_fst (F := F ⋙ delta G) (G := delta F) y₁ x₁)).symm.trans
          (hnat.symm.trans (hfst.trans
            (FunctorToTypes.prodMk_fst (F := F ⋙ delta G) (G := delta F) y₂ x₂)))
    have hx : (delta F).map m x₁ = x₂ := by
      have hsnd := congrArg (sndProj.app A₂) hp₁_eq
      have hnat := NatTrans.naturality_apply sndProj m p₁'
      exact (congrArg ((delta F).map m)
        (FunctorToTypes.prodMk_snd (F := F ⋙ delta G) (G := delta F) y₁ x₁)).symm.trans
          (hnat.symm.trans (hsnd.trans
            (FunctorToTypes.prodMk_snd (F := F ⋙ delta G) (G := delta F) y₂ x₂)))
    refine ⟨(y₁, x₁), (chainRuleTrans_app_prodMk F G A₁ y₁ x₁).symm.trans hp₁_app,
      _root_.Prod.ext hy hx⟩

/-- For taut endofunctors `F, G`, `tangentMulNatTrans F G` is a taut natural transformation. -/
theorem isTautNatTrans_tangentMulNatTrans (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G] :
    IsTautNatTrans (tangentMulNatTrans F G) := by
  rw [isTautNatTrans_iff]; intro X Y m hm
  obtain ⟨_, _⟩ := (mono_prod_iff m).1 hm
  refine (isPullback_prod_iff _ _ _ _).2 ⟨isPullback_id_horiz_types (G.map (F.map m.1)), ?_⟩
  obtain ⟨_, _, hex₁⟩ := (Types.isPullback_iff _ _ _ _).1 (isPullback_chainRuleApp F G m.1)
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    rintro ⟨(y : (delta G).obj (F.obj X.1)), (x : (delta F).obj X.1), (b : X.2)⟩
    change ((delta (F ⋙ G)).map m.1 (chainRuleApp F G X.1 (y, x)), m.2 b) =
      (chainRuleApp F G Y.1 ((delta G).map (F.map m.1) y, (delta F).map m.1 x), m.2 b)
    rw [chainRuleApp_naturality]
  · rintro ⟨(y₁ : (delta G).obj (F.obj X.1)), (x₁ : (delta F).obj X.1), (b₁ : X.2)⟩
      ⟨(y₂ : (delta G).obj (F.obj X.1)), (x₂ : (delta F).obj X.1), (b₂ : X.2)⟩ ⟨h, _⟩
    have hyx : (y₁, x₁) = (y₂, x₂) :=
      injective_chainRuleApp F G X.1 ((_root_.Prod.mk.inj h).1)
    exact _root_.Prod.ext ((_root_.Prod.mk.inj hyx).1)
      (_root_.Prod.ext ((_root_.Prod.mk.inj hyx).2) ((_root_.Prod.mk.inj h).2))
  · rintro ⟨u, b₁⟩ ⟨(y₂ : (delta G).obj (F.obj Y.1)), (x₂ : (delta F).obj Y.1), (b₂ : Y.2)⟩ hEq
    obtain ⟨⟨y₁, x₁⟩, hu, hyx⟩ := hex₁ u (y₂, x₂) ((_root_.Prod.mk.inj hEq).1)
    refine ⟨(y₁, (x₁, b₁)), _root_.Prod.ext hu rfl,
      _root_.Prod.ext ((_root_.Prod.mk.inj hyx).1)
        (_root_.Prod.ext ((_root_.Prod.mk.inj hyx).2) ((_root_.Prod.mk.inj hEq).2))⟩

/-- `tangentMulNatTrans F G` is a monomorphism in `(Type u × Type u) ⥤ (Type u × Type u)`. -/
theorem mono_tangentMulNatTrans (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G] :
    Mono (tangentMulNatTrans F G) := by
  refine ⟨fun {H} α β hEq ↦ ?_⟩
  ext X : 2
  have hX := NatTrans.congr_app hEq X
  refine Prod.hom_ext ?_ ?_
  · have h₁ : (α.app X).1 ≫ 𝟙 (G.obj (F.obj X.1)) = (β.app X).1 ≫ 𝟙 (G.obj (F.obj X.1)) :=
      (_root_.Prod.mk.inj hX).1
    simpa using h₁
  · apply ConcreteCategory.hom_ext; intro p
    have hp := ConcreteCategory.congr_hom ((_root_.Prod.mk.inj hX).2) p
    let p₁ : (delta G).obj (F.obj X.1) × ((delta F).obj X.1 × X.2) := (α.app X).2 p
    let p₂ : (delta G).obj (F.obj X.1) × ((delta F).obj X.1 × X.2) := (β.app X).2 p
    have hp' : (chainRuleApp F G X.1 (p₁.1, p₁.2.1), p₁.2.2) =
        (chainRuleApp F G X.1 (p₂.1, p₂.2.1), p₂.2.2) := hp
    have hyx : (p₁.1, p₁.2.1) = (p₂.1, p₂.2.1) :=
      injective_chainRuleApp F G X.1 ((_root_.Prod.mk.inj hp').1)
    exact _root_.Prod.ext ((_root_.Prod.mk.inj hyx).1)
      (_root_.Prod.ext ((_root_.Prod.mk.inj hyx).2) ((_root_.Prod.mk.inj hp').2))

/-- Theorem `\label{Thm-DMMonoidal}` (`Section3.tex`, lines 1185–1200): `tangentEndoFunctor`
carries a canonical lax monoidal structure between the monoidal categories of taut endofunctors
`TautEndo (Type u)` and `TautEndo (Type u × Type u)`. -/
noncomputable instance instLaxMonoidalTangentEndoFunctor :
    Functor.LaxMonoidal tangentEndoFunctor.{u} where
  ε := (TautFunctorCat.isoMk (F := 𝟙_ (TautEndo (Type u × Type u)))
    (G := tangentEndoFunctor.obj (𝟙_ (TautEndo (Type u)))) tangentUnitIso.{u}).hom
  μ F G := ⟨@tangentMulNatTrans F.1 G.1 F.2 G.2,
    @isTautNatTrans_tangentMulNatTrans F.1 G.1 F.2 G.2⟩
  μ_natural_left {F F'} t G := by
    have : IsTaut F.1 := F.2; have : IsTaut F'.1 := F'.2; have : IsTaut G.1 := G.2
    apply TautFunctorCat.hom_ext; ext X : 2
    refine Prod.hom_ext (by change G.1.map (t.1.app X.1) ≫ 𝟙 _ = 𝟙 _ ≫ G.1.map (t.1.app X.1); simp)
      ?_
    apply ConcreteCategory.hom_ext
    rintro ⟨(y : (delta G.1).obj (F.1.obj X.1)), (x : (delta F.1).obj X.1), (b : X.2)⟩
    have hL : (t.1 ◫ deltaMap (𝟙 G.1) (isTautNatTrans_id G.1)).app X.1 y =
        (delta G.1).map (t.1.app X.1) y := by
      rw [NatTrans.hcomp_app, deltaMap_id]; rfl
    have hNat := chainRuleApp_naturality_taut (F := F.1) (F' := F'.1) (G := G.1) (G' := G.1)
      t.2 (isTautNatTrans_id G.1) X.1 y x
    rw [hL] at hNat
    have hwh : t.1 ◫ 𝟙 G.1 = Functor.whiskerRight t.1 G.1 := by ext A; simp
    have hR : (deltaMap (t.1 ◫ 𝟙 G.1) (t.2.hcomp (isTautNatTrans_id G.1))).app X.1
          (chainRuleApp F.1 G.1 X.1 (y, x)) =
        (deltaMap (Functor.whiskerRight t.1 G.1) (t.2.whiskerRight G.1)).app X.1
          (chainRuleApp F.1 G.1 X.1 (y, x)) := by
      apply delta_ext; rw [deltaMap_app_val, deltaMap_app_val, hwh]
    exact _root_.Prod.ext (hNat.trans hR) rfl
  μ_natural_right {G G'} F u := by
    have : IsTaut F.1 := F.2; have : IsTaut G.1 := G.2; have : IsTaut G'.1 := G'.2
    apply TautFunctorCat.hom_ext; ext X : 2
    refine Prod.hom_ext
      (by change u.1.app (F.1.obj X.1) ≫ 𝟙 _ = 𝟙 _ ≫ u.1.app (F.1.obj X.1); simp) ?_
    apply ConcreteCategory.hom_ext
    rintro ⟨(y : (delta G.1).obj (F.1.obj X.1)), (x : (delta F.1).obj X.1), (b : X.2)⟩
    have hL₁ : (𝟙 F.1 ◫ deltaMap u.1 u.2).app X.1 y = (deltaMap u.1 u.2).app (F.1.obj X.1) y := by
      rw [NatTrans.hcomp_app]; change (delta G'.1).map (𝟙 (F.1.obj X.1)) _ = _
      rw [(delta G'.1).map_id]; rfl
    have hL₂ : (deltaMap (𝟙 F.1) (isTautNatTrans_id F.1)).app X.1 x = x := by
      rw [deltaMap_id]; rfl
    have hNat := chainRuleApp_naturality_taut (F := F.1) (F' := F.1) (G := G.1) (G' := G'.1)
      (isTautNatTrans_id F.1) u.2 X.1 y x
    rw [hL₁, hL₂] at hNat
    have hwh : 𝟙 F.1 ◫ u.1 = Functor.whiskerLeft F.1 u.1 := by ext A; simp
    have hR : (deltaMap (𝟙 F.1 ◫ u.1) ((isTautNatTrans_id F.1).hcomp u.2)).app X.1
          (chainRuleApp F.1 G.1 X.1 (y, x)) =
        (deltaMap (Functor.whiskerLeft F.1 u.1) (u.2.whiskerLeft F.1)).app X.1
          (chainRuleApp F.1 G.1 X.1 (y, x)) := by
      apply delta_ext; rw [deltaMap_app_val, deltaMap_app_val, hwh]
    exact _root_.Prod.ext (hNat.trans hR) rfl
  associativity F G H := by
    have : IsTaut F.1 := F.2; have : IsTaut G.1 := G.2; have : IsTaut H.1 := H.2
    apply TautFunctorCat.hom_ext; ext X : 2
    refine Prod.hom_ext
      (by change H.1.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _; simp) ?_
    apply ConcreteCategory.hom_ext
    rintro ⟨(z : (delta H.1).obj (G.1.obj (F.1.obj X.1))),
      (y : (delta G.1).obj (F.1.obj X.1)), (x : (delta F.1).obj X.1), (b : X.2)⟩
    have hAssoc : ∀ u : (delta ((F.1 ⋙ G.1) ⋙ H.1)).obj X.1,
        (deltaMap (Functor.associator F.1 G.1 H.1).hom
          (IsTautNatTrans.of_isIso _)).app X.1 u = u := fun _ ↦ delta_ext rfl
    have hz : (delta H.1).map (𝟙 (G.1.obj (F.1.obj X.1))) z = z := by
      rw [(delta H.1).map_id]; rfl
    change ((deltaMap (Functor.associator F.1 G.1 H.1).hom _).app X.1
        (chainRuleApp (F.1 ⋙ G.1) H.1 X.1
          ((delta H.1).map (𝟙 (G.1.obj (F.1.obj X.1))) z, chainRuleApp F.1 G.1 X.1 (y, x))), b) =
      (chainRuleApp F.1 (G.1 ⋙ H.1) X.1 (chainRuleApp G.1 H.1 (F.1.obj X.1) (z, y), x), b)
    rw [hAssoc, hz, chainRuleApp_assoc]
  left_unitality F := by
    have : IsTaut F.1 := F.2
    apply TautFunctorCat.hom_ext; ext X : 2
    refine Prod.hom_ext (by change 𝟙 _ = F.1.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _; simp) ?_
    apply ConcreteCategory.hom_ext
    rintro ⟨(y : (delta F.1).obj X.1), (b : X.2)⟩
    have hLUnit : ∀ u : (delta (𝟭 (Type u) ⋙ F.1)).obj X.1,
        (deltaMap (Functor.leftUnitor F.1).hom
          (IsTautNatTrans.of_isIso _)).app X.1 u = u := fun _ ↦ delta_ext rfl
    have hy : (delta F.1).map (𝟙 X.1) y = y := by rw [(delta F.1).map_id]; rfl
    change (y, b) = ((deltaMap (Functor.leftUnitor F.1).hom _).app X.1
      (chainRuleApp (𝟭 (Type u)) F.1 X.1
        ((delta F.1).map (𝟙 X.1) y, deltaIdIso.inv.app X.1 PUnit.unit)), b)
    rw [hLUnit, hy, chainRuleApp_id_left]
  right_unitality F := by
    have : IsTaut F.1 := F.2
    apply TautFunctorCat.hom_ext; ext X : 2
    refine Prod.hom_ext (by change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _; simp) ?_
    apply ConcreteCategory.hom_ext
    rintro ⟨(x : (delta F.1).obj X.1), (b : X.2)⟩
    have hRUnit : ∀ u : (delta (F.1 ⋙ 𝟭 (Type u))).obj X.1,
        (deltaMap (Functor.rightUnitor F.1).hom
          (IsTautNatTrans.of_isIso _)).app X.1 u = u := fun _ ↦ delta_ext rfl
    change (x, b) = ((deltaMap (Functor.rightUnitor F.1).hom _).app X.1
      (chainRuleApp F.1 (𝟭 (Type u)) X.1
        (deltaIdIso.inv.app (F.1.obj X.1) PUnit.unit, x)), b)
    rw [hRUnit, chainRuleApp_id_right]

/-- The unit comparison `ε` of `tangentEndoFunctor` is an isomorphism in
`TautEndo (Type u × Type u)`. -/
instance instIsIsoLaxMonoidalUnitTangentEndoFunctor :
    IsIso (Functor.LaxMonoidal.ε tangentEndoFunctor.{u}) :=
  inferInstanceAs (IsIso (TautFunctorCat.isoMk (F := 𝟙_ (TautEndo (Type u × Type u)))
    (G := tangentEndoFunctor.obj (𝟙_ (TautEndo (Type u)))) tangentUnitIso.{u}).hom)

/-- For all taut endofunctors `F, G`, the lax monoidal tensorator `μ F G` of `tangentEndoFunctor`
is a monomorphism in `TautEndo (Type u × Type u)`. -/
theorem mono_laxMonoidal_μ_tangentEndoFunctor (F G : TautEndo (Type u)) :
    Mono (Functor.LaxMonoidal.μ tangentEndoFunctor.{u} F G) := by
  have : IsTaut F.1 := F.2; have : IsTaut G.1 := G.2
  have : Mono (tangentMulNatTrans F.1 G.1) := mono_tangentMulNatTrans F.1 G.1
  exact ⟨fun α β hEq ↦ TautFunctorCat.hom_ext
    ((cancel_mono (tangentMulNatTrans F.1 G.1)).1 (congrArg Subtype.val hEq))⟩

/-- Typeclass instance witnessing that `μ F G` is monic in `TautEndo (Type u × Type u)`. -/
instance instMonoLaxMonoidalMuTangentEndoFunctor (F G : TautEndo (Type u)) :
    Mono (Functor.LaxMonoidal.μ tangentEndoFunctor.{u} F G) :=
  mono_laxMonoidal_μ_tangentEndoFunctor F G

/-- Bundled `LaxMonoidalFunctor` packaging `tangentEndoFunctor`
(`\label{Thm-DMMonoidal}`, `Section3.tex`, lines 1185–1200). -/
noncomputable def tangentLaxMonoidalFunctor :
    LaxMonoidalFunctor (TautEndo (Type u)) (TautEndo (Type u × Type u)) :=
  LaxMonoidalFunctor.of tangentEndoFunctor.{u}

end TangentFunctorAndLaxMonoidal

end Papers.arxiv_2407_21129
