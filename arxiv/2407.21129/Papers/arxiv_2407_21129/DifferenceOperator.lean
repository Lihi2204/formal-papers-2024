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

public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Papers.arxiv_2407_21129.TautColimits

import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The Difference Operator on Taut Functors

Formalization of Sections 3.1–3.2 (`Section3.tex`, lines 1–548)
of Robert Paré, *Taut functors and the difference operator* (`arXiv:2407.21129`): the set-difference
pullback lemma, shift and difference functors (`shiftFunctor`, `deltaSubfunctor`, `delta`,
`deltaAddSelfIso`, `deltaMap`, `deltaFunctor`), evaluation on constants and identity
(`deltaConstIso`, `deltaIdIso`, `deltaConstMulIso`), commutation with confluent colimits and
coproducts (`deltaConfluentColimitIso`, `deltaSigmaIso`, `deltaCoprodIso`), binary and infinite
product rules (`deltaProdIso`, `deltaPiIso`), and connected limits (`deltaConnectedLimitIso`,
`not_delta_pullback_prod_proj`).
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits

section SetDifferenceLemma

universe u

/-- A map `f : A → B` carrying `A₀` into `B₀` carries `A₀ᶜ` into `B₀ᶜ` iff `A₀ = f ⁻¹' B₀`. -/
theorem mapsTo_compl_iff_eq_preimage {A B : Type u} (f : A → B) (A₀ : Set A) (B₀ : Set B)
    (hsub : ∀ a ∈ A₀, f a ∈ B₀) : (∀ a ∉ A₀, f a ∉ B₀) ↔ A₀ = f ⁻¹' B₀ :=
  ⟨fun hc ↦ Set.ext fun _ ↦ ⟨fun ha ↦ hsub _ ha, fun hfa ↦ by_contra fun ha ↦ hc _ ha hfa⟩,
   fun heq _ ha hfa ↦ (heq ▸ ha) hfa⟩

/-- A subset inclusion square in `Type u` is a pullback iff `f` carries `A₀ᶜ` into `B₀ᶜ`. -/
theorem isPullback_subtype_iff_mapsTo_compl {A B : Type u} (f : A → B) (A₀ : Set A)
    (B₀ : Set B) (hsub : ∀ a ∈ A₀, f a ∈ B₀) :
    IsPullback (↾(Subtype.val : A₀ → A)) (↾Set.MapsTo.restrict f A₀ B₀ hsub) (↾f)
        (↾(Subtype.val : B₀ → B)) ↔ ∀ a ∉ A₀, f a ∉ B₀ := by
  rw [Types.isPullback_iff]
  refine ⟨fun ⟨_, _, h⟩ a ha hfa ↦ ?_, fun hc ↦ ⟨rfl, fun _ _ ⟨h, _⟩ ↦ Subtype.ext h, ?_⟩⟩
  · obtain ⟨⟨_, hx⟩, hxa, _⟩ := h a ⟨f a, hfa⟩ rfl; exact ha (hxa ▸ hx)
  · rintro a ⟨b, hb⟩ hab; have hfa : f a = b := hab
    exact ⟨⟨a, by_contra fun hna ↦ hc a hna (hfa ▸ hb)⟩, rfl, Subtype.ext hfa⟩

/-- If `f : A → B` carries `A₀` into `B₀` and `A₀ᶜ` into `B₀ᶜ`, the complement square is a
pullback in `Type u`. -/
theorem isPullback_compl_of_isPullback {A B : Type u} (f : A → B) (A₀ : Set A) (B₀ : Set B)
    (hsub : ∀ a ∈ A₀, f a ∈ B₀) (hc : ∀ a ∉ A₀, f a ∉ B₀) :
    IsPullback (↾(Subtype.val : ↑A₀ᶜ → A)) (↾fun a : ↑A₀ᶜ ↦ (⟨f a.1, hc a.1 a.2⟩ : ↑B₀ᶜ))
      (↾f) (↾(Subtype.val : ↑B₀ᶜ → B)) := by
  rw [Types.isPullback_iff]
  refine ⟨rfl, fun _ _ ⟨h, _⟩ ↦ Subtype.ext h, fun a ⟨b, hb⟩ hab ↦ ?_⟩
  have hfa : f a = b := hab; exact ⟨⟨a, fun ha₀ ↦ hb (hfa ▸ hsub a ha₀)⟩, rfl, Subtype.ext hfa⟩

/-- Combined set-difference characterization: `f` restricts to complements iff the subset square
is a pullback, in which case the complement square is also a pullback. -/
theorem isPullback_compl_iff {A B : Type u} (f : A → B) (A₀ : Set A) (B₀ : Set B)
    (hsub : ∀ a ∈ A₀, f a ∈ B₀) :
    ((∀ a ∉ A₀, f a ∉ B₀) ↔
      IsPullback (↾(Subtype.val : A₀ → A)) (↾Set.MapsTo.restrict f A₀ B₀ hsub) (↾f)
        (↾(Subtype.val : B₀ → B))) ∧
      (∀ hc : ∀ a ∉ A₀, f a ∉ B₀,
        IsPullback (↾(Subtype.val : ↑A₀ᶜ → A))
          (↾fun a : ↑A₀ᶜ ↦ (⟨f a.1, hc a.1 a.2⟩ : ↑B₀ᶜ))
          (↾f) (↾(Subtype.val : ↑B₀ᶜ → B))) :=
  ⟨(isPullback_subtype_iff_mapsTo_compl f A₀ B₀ hsub).symm,
    isPullback_compl_of_isPullback f A₀ B₀ hsub⟩

end SetDifferenceLemma

section ShiftAndDelta

universe v₁ u₁ u

/-- The shift endofunctor `X ↦ X ⊕ PUnit.{u + 1}` on `Type u`. -/
def shiftFunctor : Type u ⥤ Type u where
  obj X := X ⊕ PUnit.{u + 1}
  map f := ↾Sum.map f id
  map_id _ := by ext x; cases x <;> rfl
  map_comp _ _ := by ext x; cases x <;> rfl

/-- Object evaluation of `shiftFunctor`. -/
@[simp] lemma shiftFunctor_obj (X : Type u) : shiftFunctor.obj X = (X ⊕ PUnit.{u + 1}) := rfl

/-- Morphism formula for `shiftFunctor`. -/
@[simp] lemma shiftFunctor_map {X Y : Type u} (f : X ⟶ Y) :
    shiftFunctor.map f = ↾Sum.map f id := rfl

/-- Morphism evaluation of `shiftFunctor`. -/
lemma shiftFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (x : X ⊕ PUnit.{u + 1}) :
    shiftFunctor.map f x = Sum.map f id x := rfl

/-- The canonical inclusion `X ↪ X ⊕ PUnit.{u + 1}` into `shiftFunctor`. -/
def shiftInclusion : 𝟭 (Type u) ⟶ shiftFunctor where
  app _ := ↾Sum.inl
  naturality _ _ _ := rfl

/-- Component formula for `shiftInclusion`. -/
@[simp] lemma shiftInclusion_app (X : Type u) : shiftInclusion.app X = ↾Sum.inl := rfl

/-- Component application of `shiftInclusion`. -/
lemma shiftInclusion_app_apply (X : Type u) (x : X) :
    shiftInclusion.app X x = Sum.inl x := rfl

/-- Each component of `shiftInclusion` is a monomorphism. -/
instance mono_shiftInclusion_app (X : Type u) : Mono (shiftInclusion.app X) :=
  (ofHom_mono_iff_injective _).2 Sum.inl_injective

/-- `shiftFunctor` is taut. -/
theorem isTaut_shiftFunctor : IsTaut (shiftFunctor.{u}) where
  map_isPullback {_ _ _ _ _ _ _ _} _ hp := by
    rw [Types.isPullback_iff]; refine ⟨by rw [← map_comp, ← map_comp, hp.w], ?_, ?_⟩
    · rintro (x | ⟨⟩) (y | ⟨⟩) ⟨h₁, h₂⟩
      · exact congrArg Sum.inl
          (Types.ext_of_isPullback hp (Sum.inl_injective h₁) (Sum.inl_injective h₂))
      · exact absurd h₁ Sum.inl_ne_inr
      · exact absurd h₁ Sum.inr_ne_inl
      · rfl
    · rintro (x | ⟨⟩) (y | ⟨⟩) hxy
      · obtain ⟨p, hp₁, hp₂⟩ := Types.exists_of_isPullback hp x y (Sum.inl_injective hxy)
        exact ⟨Sum.inl p, congrArg Sum.inl hp₁, congrArg Sum.inl hp₂⟩
      · exact absurd hxy Sum.inl_ne_inr
      · exact absurd hxy Sum.inr_ne_inl
      · exact ⟨Sum.inr PUnit.unit, rfl, rfl⟩

/-- Typeclass instance witnessing that `shiftFunctor` is taut. -/
instance instIsTautShiftFunctor : IsTaut (shiftFunctor.{u}) := isTaut_shiftFunctor

/-- `shiftInclusion : 𝟭 (Type u) ⟶ shiftFunctor` is a cartesian natural transformation. -/
theorem isCartesianNatTrans_shiftInclusion : IsCartesianNatTrans (shiftInclusion.{u}) := by
  rw [isCartesianNatTrans_iff]; intro X Y f; rw [Types.isPullback_iff]
  refine ⟨rfl, fun _ _ ⟨h, _⟩ ↦ Sum.inl_injective h, fun x _ hxy ↦ ?_⟩
  rcases x with x | ⟨⟩
  · exact ⟨x, rfl, Sum.inl_injective hxy⟩
  · exact absurd hxy Sum.inr_ne_inl

/-- `shiftInclusion : 𝟭 (Type u) ⟶ shiftFunctor` is taut. -/
theorem isTautNatTrans_shiftInclusion : IsTautNatTrans (shiftInclusion.{u}) :=
  IsTautNatTrans.of_isCartesianNatTrans isCartesianNatTrans_shiftInclusion

/-- Right-whiskering `shiftInclusion` by `F : Type u ⥤ Type u`, giving `F ⟶ shiftFunctor ⋙ F`. -/
def shiftInclusionRight (F : Type u ⥤ Type u) : F ⟶ shiftFunctor ⋙ F where
  app X := F.map (shiftInclusion.app X)
  naturality _ _ f := by dsimp [shiftFunctor]; rw [← F.map_comp, ← F.map_comp]; rfl

/-- Component application of `shiftInclusionRight`. -/
@[simp] lemma shiftInclusionRight_app (F : Type u ⥤ Type u) (X : Type u) :
    (shiftInclusionRight F).app X = F.map (shiftInclusion.app X) := rfl

/-- Naturality of `shiftInclusionRight` in `F`. -/
@[reassoc (attr := simp)] lemma comp_shiftInclusionRight {F G : Type u ⥤ Type u} (η : F ⟶ G) :
    η ≫ shiftInclusionRight G = shiftInclusionRight F ≫ whiskerLeft shiftFunctor η := by
  ext X x; exact (NatTrans.naturality_apply η (shiftInclusion.app X) x).symm

/-- When `F` is taut, `shiftInclusionRight F : F ⟶ shiftFunctor ⋙ F` is cartesian. -/
theorem isCartesianNatTrans_shiftInclusionRight (F : Type u ⥤ Type u) [IsTaut F] :
    IsCartesianNatTrans (shiftInclusionRight F) := by
  rw [isCartesianNatTrans_iff]; intro X Y f
  have := mono_shiftInclusion_app Y
  exact IsTaut.map_isPullback (isCartesianNatTrans_shiftInclusion.isPullback f)

/-- When `F` is taut, `shiftInclusionRight F : F ⟶ shiftFunctor ⋙ F` is taut. -/
theorem isTautNatTrans_shiftInclusionRight (F : Type u ⥤ Type u) [IsTaut F] :
    IsTautNatTrans (shiftInclusionRight F) :=
  IsTautNatTrans.of_isCartesianNatTrans (isCartesianNatTrans_shiftInclusionRight F)

/-- The difference subfunctor of `shiftFunctor ⋙ F`. -/
def deltaSubfunctor (F : Type u ⥤ Type u) [IsTaut F] : Subfunctor (shiftFunctor ⋙ F) where
  obj X := { x : F.obj (X ⊕ PUnit.{u + 1}) | x ∉ Set.range (F.map (shiftInclusion.app X)) }
  map {X Y} f x hx hmem := by
    have heq := Types.range_fst_of_isPullback
      ((isCartesianNatTrans_shiftInclusionRight F).isPullback f)
    rw [shiftInclusionRight_app, shiftInclusionRight_app] at heq
    have hx' : x ∈ (shiftFunctor ⋙ F).map f ⁻¹' Set.range (F.map (shiftInclusion.app Y)) := hmem
    rw [← heq] at hx'; exact hx hx'

/-- Object evaluation of `deltaSubfunctor`. -/
@[simp] lemma deltaSubfunctor_obj (F : Type u ⥤ Type u) [IsTaut F] (X : Type u) :
    (deltaSubfunctor F).obj X =
      { x : F.obj (X ⊕ PUnit.{u + 1}) | x ∉ Set.range (F.map (shiftInclusion.app X)) } := rfl

/-- Membership characterization for `deltaSubfunctor`. -/
lemma mem_deltaSubfunctor_iff (F : Type u ⥤ Type u) [IsTaut F] (X : Type u)
    (x : F.obj (X ⊕ PUnit.{u + 1})) :
    x ∈ (deltaSubfunctor F).obj X ↔ x ∉ Set.range (F.map (shiftInclusion.app X)) := Iff.rfl

/-- The difference operator `Δ F : Type u ⥤ Type u` of a taut endofunctor on `Type u`. -/
def delta (F : Type u ⥤ Type u) [IsTaut F] : Type u ⥤ Type u := (deltaSubfunctor F).toFunctor

/-- Definitional expansion of `delta`. -/
lemma delta_def (F : Type u ⥤ Type u) [IsTaut F] : delta F = (deltaSubfunctor F).toFunctor := rfl

/-- Object evaluation of `delta F`. -/
@[simp] lemma delta_obj (F : Type u ⥤ Type u) [IsTaut F] (X : Type u) :
    (delta F).obj X = ↑((deltaSubfunctor F).obj X) := rfl

/-- Morphism action of `delta F` on underlying values. -/
lemma delta_map_apply (F : Type u ⥤ Type u) [IsTaut F] {X Y : Type u} (f : X ⟶ Y)
    (x : (delta F).obj X) : ((delta F).map f x).1 = F.map (shiftFunctor.map f) x.1 := rfl

/-- Membership criterion for `(delta F).obj X` in `F.obj (X ⊕ PUnit)`. -/
lemma mem_delta_iff (F : Type u ⥤ Type u) [IsTaut F] (X : Type u)
    (x : F.obj (X ⊕ PUnit.{u + 1})) :
    x ∈ (deltaSubfunctor F).obj X ↔ x ∉ Set.range (F.map (shiftInclusion.app X)) := Iff.rfl

/-- Extensionality for elements of `(delta F).obj X`. -/
@[ext] lemma delta_ext {F : Type u ⥤ Type u} [IsTaut F] {X : Type u} {x y : (delta F).obj X}
    (h : x.1 = y.1) : x = y := Subtype.ext h

/-- Canonical inclusion `delta F ⟶ shiftFunctor ⋙ F`. -/
def deltaι (F : Type u ⥤ Type u) [IsTaut F] : delta F ⟶ shiftFunctor ⋙ F :=
  (deltaSubfunctor F).ι

/-- Definitional expansion of `deltaι`. -/
lemma deltaι_def (F : Type u ⥤ Type u) [IsTaut F] : deltaι F = (deltaSubfunctor F).ι := rfl

/-- Component application of `deltaι F`. -/
lemma deltaι_app_apply (F : Type u ⥤ Type u) [IsTaut F] (X : Type u)
    (x : (delta F).obj X) : (deltaι F).app X x = x.1 := rfl

/-- The inclusion `deltaι F : delta F ⟶ shiftFunctor ⋙ F` is cartesian. -/
theorem isCartesianNatTrans_deltaSubfunctor_ι (F : Type u ⥤ Type u) [IsTaut F] :
    IsCartesianNatTrans (deltaι F) := by
  rw [isCartesianNatTrans_iff]; intro X Y f; rw [Types.isPullback_iff]
  refine ⟨(deltaι F).naturality f |>.symm, fun _ _ ⟨h, _⟩ ↦ Subtype.ext h, fun a b hab ↦ ?_⟩
  have hmem : a ∉ Set.range (F.map (shiftInclusion.app X)) := fun ⟨z, hz⟩ ↦ b.2 ⟨F.map f z, by
    have hn : F.map (f ≫ shiftInclusion.app Y) z =
        F.map (shiftInclusion.app X ≫ shiftFunctor.map f) z := rfl
    rw [F.map_comp_apply, F.map_comp_apply, hz] at hn; exact hn.trans hab⟩
  exact ⟨⟨a, hmem⟩, rfl, Subtype.ext hab⟩

/-- The inclusion `deltaι F : delta F ⟶ shiftFunctor ⋙ F` is taut. -/
theorem isTautNatTrans_deltaSubfunctor_ι (F : Type u ⥤ Type u) [IsTaut F] :
    IsTautNatTrans (deltaι F) :=
  IsTautNatTrans.of_isCartesianNatTrans (isCartesianNatTrans_deltaSubfunctor_ι F)

/-- If `F : Type u ⥤ Type u` is taut, then `delta F` is taut. -/
theorem isTaut_delta (F : Type u ⥤ Type u) [IsTaut F] : IsTaut (delta F) :=
  IsTaut.of_natTrans (deltaι F) (isTautNatTrans_deltaSubfunctor_ι F)

/-- Typeclass instance witnessing that `delta F` is taut. -/
instance instIsTautDelta (F : Type u ⥤ Type u) [IsTaut F] : IsTaut (delta F) := isTaut_delta F

private noncomputable def coprodObjIso {A : Type u₁} [Category.{v₁} A] (F G : A ⥤ Type u)
    (X : A) : (F ⨿ G).obj X ≅ F.obj X ⊕ G.obj X :=
  (PreservesColimitPair.iso ((evaluation A (Type u)).obj X) F G).symm ≪≫
    Types.binaryCoproductIso (F.obj X) (G.obj X)

@[simp] private lemma inl_coprodObjIso_hom {A : Type u₁} [Category.{v₁} A] (F G : A ⥤ Type u)
    (X : A) (x : F.obj X) :
    (coprodObjIso F G X).hom ((coprod.inl : F ⟶ F ⨿ G).app X x) = Sum.inl x := by
  have h1 : (coprod.inl : F ⟶ F ⨿ G).app X ≫
      (PreservesColimitPair.iso ((evaluation A (Type u)).obj X) F G).inv = coprod.inl := by
    rw [Iso.comp_inv_eq, PreservesColimitPair.iso_hom]
    exact (inl_coprodComparison ((evaluation A (Type u)).obj X) F G).symm
  exact (congrArg (Types.binaryCoproductIso (F.obj X) (G.obj X)).hom
    (ConcreteCategory.congr_hom h1 x)).trans
    (ConcreteCategory.congr_hom (Types.binaryCoproductIso_inl_comp_hom _ _) x)

@[simp] private lemma inr_coprodObjIso_hom {A : Type u₁} [Category.{v₁} A] (F G : A ⥤ Type u)
    (X : A) (y : G.obj X) :
    (coprodObjIso F G X).hom ((coprod.inr : G ⟶ F ⨿ G).app X y) = Sum.inr y := by
  have h1 : (coprod.inr : G ⟶ F ⨿ G).app X ≫
      (PreservesColimitPair.iso ((evaluation A (Type u)).obj X) F G).inv = coprod.inr := by
    rw [Iso.comp_inv_eq, PreservesColimitPair.iso_hom]
    exact (inr_coprodComparison ((evaluation A (Type u)).obj X) F G).symm
  exact (congrArg (Types.binaryCoproductIso (F.obj X) (G.obj X)).hom
    (ConcreteCategory.congr_hom h1 y)).trans
    (ConcreteCategory.congr_hom (Types.binaryCoproductIso_inr_comp_hom _ _) y)

@[simp] private lemma coprodObjIso_inv_inl {A : Type u₁} [Category.{v₁} A] (F G : A ⥤ Type u)
    (X : A) (x : F.obj X) :
    (coprodObjIso F G X).inv (Sum.inl x) = (coprod.inl : F ⟶ F ⨿ G).app X x :=
  injective_of_mono (coprodObjIso F G X).hom
    (by rw [inl_coprodObjIso_hom]; exact Iso.inv_hom_id_apply _ _)

@[simp] private lemma coprodObjIso_inv_inr {A : Type u₁} [Category.{v₁} A] (F G : A ⥤ Type u)
    (X : A) (y : G.obj X) :
    (coprodObjIso F G X).inv (Sum.inr y) = (coprod.inr : G ⟶ F ⨿ G).app X y :=
  injective_of_mono (coprodObjIso F G X).hom
    (by rw [inr_coprodObjIso_hom]; exact Iso.inv_hom_id_apply _ _)

/-- Fundamental coproduct decomposition `F ⨿ delta F ≅ shiftFunctor ⋙ F` for any taut
functor `F : Type u ⥤ Type u`. -/
@[no_expose]
noncomputable def deltaAddSelfIso (F : Type u ⥤ Type u) [IsTaut F] :
    F ⨿ delta F ≅ shiftFunctor ⋙ F := by
  let d : F ⨿ delta F ⟶ shiftFunctor ⋙ F := coprod.desc (shiftInclusionRight F) (deltaι F)
  have hApp : ∀ X, IsIso (d.app X) := fun X ↦ by
    let φX : F.obj X ⊕ (delta F).obj X ⟶ (shiftFunctor ⋙ F).obj X :=
      (coprodObjIso F (delta F) X).inv ≫ d.app X
    have hinl (x : F.obj X) : φX (Sum.inl x) = F.map (shiftInclusion.app X) x := by
      change (d.app X) ((coprodObjIso F (delta F) X).inv (Sum.inl x)) = _
      rw [coprodObjIso_inv_inl]; exact ConcreteCategory.congr_hom
        (congr_app (coprod.inl_desc (shiftInclusionRight F) (deltaι F)) X) x
    have hinr (y : (delta F).obj X) : φX (Sum.inr y) = y.1 := by
      change (d.app X) ((coprodObjIso F (delta F) X).inv (Sum.inr y)) = _
      rw [coprodObjIso_inv_inr]; exact ConcreteCategory.congr_hom
        (congr_app (coprod.inr_desc (shiftInclusionRight F) (deltaι F)) X) y
    have : IsIso φX := (isIso_iff_bijective φX).2 ⟨by
      rintro (x | y) (x' | y') hab
      · rw [hinl, hinl] at hab
        exact congrArg Sum.inl (injective_of_mono (F.map (shiftInclusion.app X)) hab)
      · rw [hinl, hinr] at hab; exact absurd ⟨x, hab⟩ y'.2
      · rw [hinr, hinl] at hab; exact absurd ⟨x', hab.symm⟩ y.2
      · rw [hinr, hinr] at hab; exact congrArg Sum.inr (Subtype.ext hab), fun z ↦ by
      by_cases hz : z ∈ Set.range (F.map (shiftInclusion.app X))
      · obtain ⟨x, rfl⟩ := hz; exact ⟨Sum.inl x, hinl x⟩
      · exact ⟨Sum.inr ⟨z, hz⟩, hinr ⟨z, hz⟩⟩⟩
    rw [← Iso.hom_inv_id_assoc (coprodObjIso F (delta F) X) (d.app X)]; infer_instance
  have : IsIso d := NatIso.isIso_of_isIso_app d; exact asIso d

/-- Left coproduct injection composed with `(deltaAddSelfIso F).hom`. -/
@[reassoc (attr := simp)] lemma inl_comp_deltaAddSelfIso_hom (F : Type u ⥤ Type u) [IsTaut F] :
    coprod.inl ≫ (deltaAddSelfIso F).hom = shiftInclusionRight F := by
  dsimp [deltaAddSelfIso]; exact coprod.inl_desc _ _

/-- Right coproduct injection composed with `(deltaAddSelfIso F).hom`. -/
@[reassoc (attr := simp)] lemma inr_comp_deltaAddSelfIso_hom (F : Type u ⥤ Type u) [IsTaut F] :
    coprod.inr ≫ (deltaAddSelfIso F).hom = deltaι F := by
  dsimp [deltaAddSelfIso]; exact coprod.inr_desc _ _

/-- `shiftInclusionRight F` composed with `(deltaAddSelfIso F).inv` equals `coprod.inl`. -/
@[reassoc (attr := simp)] lemma shiftInclusionRight_comp_deltaAddSelfIso_inv
    (F : Type u ⥤ Type u) [IsTaut F] :
    shiftInclusionRight F ≫ (deltaAddSelfIso F).inv = coprod.inl := by
  rw [← inl_comp_deltaAddSelfIso_hom F, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- `deltaι F` composed with `(deltaAddSelfIso F).inv` equals `coprod.inr`. -/
@[reassoc (attr := simp)] lemma deltaSubfunctor_ι_comp_deltaAddSelfIso_inv
    (F : Type u ⥤ Type u) [IsTaut F] :
    deltaι F ≫ (deltaAddSelfIso F).inv = coprod.inr := by
  rw [← inr_comp_deltaAddSelfIso_hom F, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Action of the difference operator on a taut natural transformation `t : F ⟶ G`. -/
def deltaMap {F G : Type u ⥤ Type u} [IsTaut F] [IsTaut G] (t : F ⟶ G)
    (ht : IsTautNatTrans t) : delta F ⟶ delta G where
  app X := ↾fun x ↦ ⟨t.app (X ⊕ PUnit.{u + 1}) x.1, fun hmem ↦ by
    have heq := Types.range_snd_of_isPullback (ht.isPullback (shiftInclusion.app X))
    have hx' : x.1 ∈ (t.app (shiftFunctor.obj X)) ⁻¹'
        Set.range (G.map (shiftInclusion.app X)) := hmem
    rw [← heq] at hx'; exact x.2 hx'⟩
  naturality {X Y} f := by ext x; exact NatTrans.naturality_apply t (shiftFunctor.map f) x.1

/-- Component application of `deltaMap` on underlying values. -/
lemma deltaMap_app_val {F G : Type u ⥤ Type u} [IsTaut F] [IsTaut G] (t : F ⟶ G)
    (ht : IsTautNatTrans t) (X : Type u) (x : (delta F).obj X) :
    ((deltaMap t ht).app X x).1 = t.app (X ⊕ PUnit.{u + 1}) x.1 := rfl

/-- `deltaMap t ht` commutes with `deltaι`. -/
@[reassoc (attr := simp)] lemma deltaMap_ι {F G : Type u ⥤ Type u} [IsTaut F] [IsTaut G]
    (t : F ⟶ G) (ht : IsTautNatTrans t) :
    deltaMap t ht ≫ deltaι G = deltaι F ≫ whiskerLeft shiftFunctor t := rfl

/-- `deltaMap` sends identity transformations to identity transformations. -/
@[simp] lemma deltaMap_id (F : Type u ⥤ Type u) [IsTaut F] :
    deltaMap (𝟙 F) (isTautNatTrans_id F) = 𝟙 (delta F) := by ext X x; rfl

/-- `deltaMap` preserves composition of taut natural transformations. -/
lemma deltaMap_comp {F G H : Type u ⥤ Type u} [IsTaut F] [IsTaut G] [IsTaut H]
    (t : F ⟶ G) (ht : IsTautNatTrans t) (u : G ⟶ H) (hu : IsTautNatTrans u) :
    deltaMap (t ≫ u) (ht.comp hu) = deltaMap t ht ≫ deltaMap u hu := by ext X x; rfl

/-- Natural isomorphism on `delta` induced by a natural isomorphism of taut functors. -/
def deltaMapIso {F G : Type u ⥤ Type u} [IsTaut F] [IsTaut G] (e : F ≅ G) :
    delta F ≅ delta G where
  hom := deltaMap e.hom (IsTautNatTrans.of_isIso e.hom)
  inv := deltaMap e.inv (IsTautNatTrans.of_isIso e.inv)
  hom_inv_id := by rw [← deltaMap_comp]; simp
  inv_hom_id := by rw [← deltaMap_comp]; simp

/-- Forward component of `deltaMapIso`. -/
@[simp] lemma deltaMapIso_hom {F G : Type u ⥤ Type u} [IsTaut F] [IsTaut G] (e : F ≅ G) :
    (deltaMapIso e).hom = deltaMap e.hom (IsTautNatTrans.of_isIso e.hom) := rfl

/-- Inverse component of `deltaMapIso`. -/
@[simp] lemma deltaMapIso_inv {F G : Type u ⥤ Type u} [IsTaut F] [IsTaut G] (e : F ≅ G) :
    (deltaMapIso e).inv = deltaMap e.inv (IsTautNatTrans.of_isIso e.inv) := rfl

/-- If `t : F ⟶ G` is a taut natural transformation, then `deltaMap t ht` is also taut. -/
theorem isTautNatTrans_deltaMap {F G : Type u ⥤ Type u} [IsTaut F] [IsTaut G] (t : F ⟶ G)
    (ht : IsTautNatTrans t) : IsTautNatTrans (deltaMap t ht) := by
  rw [isTautNatTrans_iff]; intro X Y m hm
  have : Mono (shiftFunctor.map m) := (ofHom_mono_iff_injective _).2
    (Sum.map_injective.2 ⟨(mono_iff_injective _).1 hm, Function.injective_id⟩)
  have hOuter : IsPullback ((deltaMap t ht).app X ≫ (deltaι G).app X)
      ((delta F).map m) ((shiftFunctor ⋙ G).map m)
      ((deltaMap t ht).app Y ≫ (deltaι G).app Y) := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, deltaMap_ι]
    exact IsPullback.paste_horiz ((isCartesianNatTrans_deltaSubfunctor_ι F).isPullback m)
      (ht.isPullback (shiftFunctor.map m))
  exact IsPullback.of_right hOuter ((deltaMap t ht).naturality m).symm
    ((isCartesianNatTrans_deltaSubfunctor_ι G).isPullback m)

/-- The difference operator as an endofunctor on `TautFunctorCat (Type u) (Type u)`. -/
def deltaFunctor :
    TautFunctorCat (Type u) (Type u) ⥤ TautFunctorCat (Type u) (Type u) where
  obj F := have : IsTaut F.1 := F.2; ⟨delta F.1, isTaut_delta F.1⟩
  map {F G} α :=
    have : IsTaut F.1 := F.2; have : IsTaut G.1 := G.2
    ⟨deltaMap α.1 α.2, isTautNatTrans_deltaMap α.1 α.2⟩
  map_id F := by have : IsTaut F.1 := F.2; ext X x; rfl
  map_comp {F G H} α β := by
    have : IsTaut F.1 := F.2; have : IsTaut G.1 := G.2; have : IsTaut H.1 := H.2; ext X x; rfl

/-- Underlying functor of `deltaFunctor.obj F`. -/
lemma deltaFunctor_obj_val (F : TautFunctorCat (Type u) (Type u)) :
    have : IsTaut F.1 := F.2; (deltaFunctor.obj F).1 = delta F.1 := rfl

/-- Object evaluation of `deltaFunctor` on a bundled taut functor. -/
@[simp] lemma deltaFunctor_obj (F : Type u ⥤ Type u) [IsTaut F] :
    (deltaFunctor.obj ⟨F, inferInstance⟩).1 = delta F := rfl

/-- Underlying natural transformation of `deltaFunctor.map α`. -/
lemma deltaFunctor_map_val {F G : TautFunctorCat (Type u) (Type u)} (α : F ⟶ G) :
    have : IsTaut F.1 := F.2; have : IsTaut G.1 := G.2
    (deltaFunctor.map α).1 = deltaMap α.1 α.2 := rfl

/-- Component application of `deltaFunctor.map α`. -/
@[simp] lemma deltaFunctor_map_app_val {F G : TautFunctorCat (Type u) (Type u)} (α : F ⟶ G)
    (X : Type u) (x : (deltaFunctor.obj F).1.obj X) :
    ((deltaFunctor.map α).1.app X x).1 = α.1.app (X ⊕ PUnit.{u + 1}) x.1 := rfl

end ShiftAndDelta

section BasicDeltaValues

universe v₁ u₁ u

private theorem isTaut_const' {C : Type u} {A : Type u₁} [Category.{v₁} A] :
    IsTaut ((Functor.const A).obj C) where
  map_isPullback {P X Y Z fst snd f g} _ _ := by
    have : IsIso (((Functor.const A).obj C).map fst) := inferInstanceAs (IsIso (𝟙 C))
    have : IsIso (((Functor.const A).obj C).map g) := inferInstanceAs (IsIso (𝟙 C))
    exact IsPullback.of_horiz_isIso ⟨rfl⟩

/-- Typeclass instance witnessing that constant functors are taut. -/
instance instIsTautConst (C : Type u) {A : Type u₁} [Category.{v₁} A] :
    IsTaut ((Functor.const A).obj C) := isTaut_const'

/-- Binary coproducts of taut functors `A ⥤ Type u` are taut. -/
instance instIsTautCoprod {A : Type u₁} [Category.{v₁} A] (F G : A ⥤ Type u)
    [IsTaut F] [IsTaut G] : IsTaut (F ⨿ G) :=
  (isTaut_coprod_iff F G).2 ⟨inferInstance, inferInstance⟩

/-- Arbitrary coproducts of taut functors `A ⥤ Type u` are taut. -/
instance instIsTautSigma {ι : Type*} {A : Type u₁} [Category.{v₁} A]
    [HasColimitsOfShape (Discrete ι) (Type u)] (F : ι → A ⥤ Type u) [∀ i, IsTaut (F i)] :
    IsTaut (∐ F) := (isTaut_sigma_iff F).2 inferInstance

/-- Binary products of taut functors `A ⥤ Type u` are taut. -/
instance instIsTautProd {A : Type u₁} [Category.{v₁} A] (F G : A ⥤ Type u)
    [IsTaut F] [IsTaut G] : IsTaut (F ⨯ G) :=
  isTaut_limit (pair F G) (by rintro ⟨_ | _⟩; exacts [‹IsTaut F›, ‹IsTaut G›])

private theorem isTaut_pi' {I : Type*} {A : Type u₁} [Category.{v₁} A]
    [HasLimitsOfShape (Discrete I) (Type u)] (F : I → A ⥤ Type u) (hF : ∀ i, IsTaut (F i)) :
    IsTaut (∏ᶜ F) := isTaut_limit (Discrete.functor F) fun ⟨i⟩ ↦ hF i

/-- Typeclass instance witnessing that products of taut functors are taut. -/
instance instIsTautPi {I : Type*} {A : Type u₁} [Category.{v₁} A]
    [HasLimitsOfShape (Discrete I) (Type u)] (F : I → A ⥤ Type u) [∀ i, IsTaut (F i)] :
    IsTaut (∏ᶜ F) := isTaut_pi' F inferInstance

/-- Colimit of a confluent diagram lifted from `TautFunctorCat` is taut. -/
instance instIsTautColimitForget {I : Type*} [Category I] [IsConfluent I]
    [HasColimitsOfShape I (Type u)] {A : Type u₁} [Category.{v₁} A]
    (Γ : I ⥤ TautFunctorCat A (Type u)) : IsTaut (colimit (Γ ⋙ TautFunctorCat.forget)) :=
  isTaut_colimit _ fun i ↦ (Γ.obj i).2

/-- Limit of a diagram lifted from `TautFunctorCat` is taut. -/
instance instIsTautLimitForget {I : Type*} [Category I] [HasLimitsOfShape I (Type u)]
    {A : Type u₁} [Category.{v₁} A] (Γ : I ⥤ TautFunctorCat A (Type u)) :
    IsTaut (limit (Γ ⋙ TautFunctorCat.forget)) :=
  isTaut_limit _ fun i ↦ (Γ.obj i).2

/-- The difference of any constant functor is empty at every object. -/
theorem isEmpty_delta_const (C X : Type u) :
    IsEmpty ((delta ((Functor.const (Type u)).obj C)).obj X) :=
  ⟨fun ⟨c, hc⟩ ↦ hc ⟨c, rfl⟩⟩

/-- The difference of a constant functor is naturally isomorphic to `const PEmpty`. -/
@[no_expose]
noncomputable def deltaConstIso (C : Type u) :
    delta ((Functor.const (Type u)).obj C) ≅ (Functor.const (Type u)).obj PEmpty.{u + 1} :=
  NatIso.ofComponents
    (fun X ↦ have : IsEmpty ((delta ((Functor.const (Type u)).obj C)).obj X) :=
        isEmpty_delta_const C X
      have : IsEmpty (((Functor.const (Type u)).obj PEmpty.{u + 1}).obj X) := ⟨PEmpty.elim⟩
      (Equiv.equivOfIsEmpty _ _).toIso)
    fun _ ↦ by ext x; exact (isEmpty_delta_const C _).elim x

/-- The difference of `𝟭 (Type u)` is naturally isomorphic to `const PUnit`. -/
@[no_expose]
noncomputable def deltaIdIso : delta (𝟭 (Type u)) ≅ (Functor.const (Type u)).obj PUnit.{u + 1} :=
  NatIso.ofComponents
    (fun X ↦
      ({ toFun := fun _ ↦ PUnit.unit
         invFun := fun _ ↦ ⟨Sum.inr PUnit.unit, by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h⟩
         left_inv := by rintro ⟨x | ⟨⟩, hx⟩; exacts [absurd ⟨x, rfl⟩ hx, rfl]
         right_inv := fun _ ↦ rfl } :
        (delta (𝟭 (Type u))).obj X ≃ PUnit.{u + 1}).toIso)
    fun _ ↦ rfl

/-- The space of natural transformations `delta (𝟭 (Type u)) ⟶ delta (const PUnit)` is empty. -/
theorem isEmpty_delta_id_to_delta_const_punit :
    IsEmpty (delta (𝟭 (Type u)) ⟶ delta ((Functor.const (Type u)).obj PUnit.{u + 1})) :=
  ⟨fun η ↦ (isEmpty_delta_const PUnit.{u + 1} PUnit.{u + 1}).false
    (η.app PUnit.{u + 1} (deltaIdIso.inv.app PUnit.{u + 1} PUnit.unit))⟩

/-- Tautness of `t` is essential for functoriality of `delta`: there is a non-taut natural
transformation `𝟭 (Type u) ⟶ const PUnit` with no map between the difference functors. -/
theorem exists_not_delta_hom_of_not_isTautNatTrans :
    ∃ t : 𝟭 (Type u) ⟶ (Functor.const (Type u)).obj PUnit.{u + 1},
      ¬ IsTautNatTrans t ∧
        IsEmpty (delta (𝟭 (Type u)) ⟶ delta ((Functor.const (Type u)).obj PUnit.{u + 1})) :=
  ⟨{ app := fun _ ↦ ↾fun _ ↦ PUnit.unit },
    not_isTaut_toConstPUnit, isEmpty_delta_id_to_delta_const_punit⟩

private noncomputable def prodObjIso {A : Type u₁} [Category.{v₁} A] (F G : A ⥤ Type u) (X : A) :
    (F ⨯ G).obj X ≅ F.obj X × G.obj X :=
  PreservesLimitPair.iso ((evaluation A (Type u)).obj X) F G ≪≫
    Types.binaryProductIso (F.obj X) (G.obj X)

@[simp] private lemma prodObjIso_hom_fst {A : Type u₁} [Category.{v₁} A] (F G : A ⥤ Type u)
    (X : A) (p : (F ⨯ G).obj X) :
    ((prodObjIso F G X).hom p).1 = (prod.fst : F ⨯ G ⟶ F).app X p := by
  have h1 := ConcreteCategory.congr_hom
    (Types.binaryProductIso_hom_comp_fst (F.obj X) (G.obj X))
    ((PreservesLimitPair.iso ((evaluation A (Type u)).obj X) F G).hom p)
  have h2 := ConcreteCategory.congr_hom
    (prodComparison_fst ((evaluation A (Type u)).obj X) F G) p
  dsimp [prodObjIso, PreservesLimitPair.iso_hom] at h1 h2 ⊢; exact h1.trans h2

@[simp] private lemma prodObjIso_hom_snd {A : Type u₁} [Category.{v₁} A] (F G : A ⥤ Type u)
    (X : A) (p : (F ⨯ G).obj X) :
    ((prodObjIso F G X).hom p).2 = (prod.snd : F ⨯ G ⟶ G).app X p := by
  have h1 := ConcreteCategory.congr_hom
    (Types.binaryProductIso_hom_comp_snd (F.obj X) (G.obj X))
    ((PreservesLimitPair.iso ((evaluation A (Type u)).obj X) F G).hom p)
  have h2 := ConcreteCategory.congr_hom
    (prodComparison_snd ((evaluation A (Type u)).obj X) F G) p
  dsimp [prodObjIso, PreservesLimitPair.iso_hom] at h1 h2 ⊢; exact h1.trans h2

@[simp] private lemma prodObjIso_inv_fst {A : Type u₁} [Category.{v₁} A] (F G : A ⥤ Type u)
    (X : A) (a : F.obj X) (b : G.obj X) :
    (prod.fst : F ⨯ G ⟶ F).app X ((prodObjIso F G X).inv (a, b)) = a := by
  rw [← prodObjIso_hom_fst]; exact congrArg _root_.Prod.fst (ConcreteCategory.congr_hom
    (prodObjIso F G X).inv_hom_id ((a, b) : F.obj X × G.obj X))

@[simp] private lemma prodObjIso_inv_snd {A : Type u₁} [Category.{v₁} A] (F G : A ⥤ Type u)
    (X : A) (a : F.obj X) (b : G.obj X) :
    (prod.snd : F ⨯ G ⟶ G).app X ((prodObjIso F G X).inv (a, b)) = b := by
  rw [← prodObjIso_hom_snd]; exact congrArg _root_.Prod.snd (ConcreteCategory.congr_hom
    (prodObjIso F G X).inv_hom_id ((a, b) : F.obj X × G.obj X))

/-- The difference operator commutes with multiplication by a constant functor. -/
@[no_expose]
noncomputable def deltaConstMulIso (C : Type u) (F : Type u ⥤ Type u) [IsTaut F] :
    delta (((Functor.const (Type u)).obj C) ⨯ F) ≅ ((Functor.const (Type u)).obj C) ⨯ delta F := by
  let K : Type u ⥤ Type u := (Functor.const (Type u)).obj C
  let fst₁ : K ⨯ F ⟶ K := prod.fst; let snd₁ : K ⨯ F ⟶ F := prod.snd
  let fst₂ : K ⨯ delta F ⟶ K := prod.fst; let snd₂ : K ⨯ delta F ⟶ delta F := prod.snd
  let fwd (X : Type u) (x : (delta (K ⨯ F)).obj X) : (K ⨯ delta F).obj X :=
    let p : (K ⨯ F).obj (shiftFunctor.obj X) := (deltaι (K ⨯ F)).app X x
    (prodObjIso K (delta F) X).inv
      (fst₁.app (shiftFunctor.obj X) p, ⟨snd₁.app (shiftFunctor.obj X) p, fun ⟨y, hy⟩ ↦ by
        let w : (K ⨯ F).obj X := (prodObjIso K F X).inv (fst₁.app (shiftFunctor.obj X) p, y)
        refine x.2 ⟨w, injective_of_mono (prodObjIso K F (shiftFunctor.obj X)).hom
          (Prod.ext ?_ ?_)⟩
        · have hL := prodObjIso_hom_fst K F (shiftFunctor.obj X)
            ((K ⨯ F).map (shiftInclusion.app X) w)
          have hR := prodObjIso_hom_fst K F (shiftFunctor.obj X) p
          have hn : fst₁.app (shiftFunctor.obj X) ((K ⨯ F).map (shiftInclusion.app X) w) =
              fst₁.app X w :=
            ConcreteCategory.congr_hom (fst₁.naturality (shiftInclusion.app X)) w
          exact hL.trans (hn.trans ((prodObjIso_inv_fst K F X
            (fst₁.app (shiftFunctor.obj X) p) y).trans hR.symm))
        · have hL := prodObjIso_hom_snd K F (shiftFunctor.obj X)
            ((K ⨯ F).map (shiftInclusion.app X) w)
          have hR := prodObjIso_hom_snd K F (shiftFunctor.obj X) p
          have hn : snd₁.app (shiftFunctor.obj X) ((K ⨯ F).map (shiftInclusion.app X) w) =
              F.map (shiftInclusion.app X) (snd₁.app X w) :=
            ConcreteCategory.congr_hom (snd₁.naturality (shiftInclusion.app X)) w
          exact hL.trans (hn.trans ((congrArg (F.map (shiftInclusion.app X))
            (prodObjIso_inv_snd K F X (fst₁.app (shiftFunctor.obj X) p) y)).trans
            (hy.trans hR.symm)))⟩)
  let bwd (X : Type u) (q : (K ⨯ delta F).obj X) : (delta (K ⨯ F)).obj X :=
    ⟨(prodObjIso K F (shiftFunctor.obj X)).inv
      (fst₂.app X q, (deltaι F).app X (snd₂.app X q)), fun ⟨z, hz⟩ ↦
      (snd₂.app X q).2 ⟨snd₁.app X z, by
        have hn : snd₁.app (shiftFunctor.obj X) ((K ⨯ F).map (shiftInclusion.app X) z) =
            F.map (shiftInclusion.app X) (snd₁.app X z) :=
          ConcreteCategory.congr_hom (snd₁.naturality (shiftInclusion.app X)) z
        exact hn.symm.trans ((congrArg (snd₁.app (shiftFunctor.obj X)) hz).trans
          (prodObjIso_inv_snd K F (shiftFunctor.obj X) _ _))⟩⟩
  refine NatIso.ofComponents
    (fun X ↦ ({ toFun := fwd X, invFun := bwd X,
                left_inv := fun x ↦ by
                  let p : (K ⨯ F).obj (shiftFunctor.obj X) := (deltaι (K ⨯ F)).app X x
                  apply delta_ext
                  refine injective_of_mono (prodObjIso K F (shiftFunctor.obj X)).hom
                    (Prod.ext ?_ ?_)
                  · exact (prodObjIso_hom_fst K F (shiftFunctor.obj X) _).trans
                      ((prodObjIso_inv_fst K F (shiftFunctor.obj X) _ _).trans
                        ((prodObjIso_inv_fst K (delta F) X _ _).trans
                          (prodObjIso_hom_fst K F (shiftFunctor.obj X) p).symm))
                  · exact (prodObjIso_hom_snd K F (shiftFunctor.obj X) _).trans
                      ((prodObjIso_inv_snd K F (shiftFunctor.obj X) _ _).trans
                        ((congrArg ((deltaι F).app X)
                          (prodObjIso_inv_snd K (delta F) X _ _)).trans
                          (prodObjIso_hom_snd K F (shiftFunctor.obj X) p).symm)),
                right_inv := fun q ↦ by
                  refine injective_of_mono (prodObjIso K (delta F) X).hom (Prod.ext ?_ ?_)
                  · exact (prodObjIso_hom_fst K (delta F) X _).trans
                      ((prodObjIso_inv_fst K (delta F) X _ _).trans
                        ((prodObjIso_inv_fst K F (shiftFunctor.obj X) _ _).trans
                          (prodObjIso_hom_fst K (delta F) X q).symm))
                  · refine (prodObjIso_hom_snd K (delta F) X _).trans ?_
                    refine (prodObjIso_inv_snd K (delta F) X _ _).trans ?_
                    refine Eq.trans ?_ (prodObjIso_hom_snd K (delta F) X q).symm
                    apply delta_ext
                    exact prodObjIso_inv_snd K F (shiftFunctor.obj X) _ _ } :
        (delta (K ⨯ F)).obj X ≃ (K ⨯ delta F).obj X).toIso)
    fun {X Y} f ↦ by
      apply ConcreteCategory.hom_ext; intro x
      let p : (K ⨯ F).obj (shiftFunctor.obj X) := (deltaι (K ⨯ F)).app X x
      change fwd Y ((delta (K ⨯ F)).map f x) = (K ⨯ delta F).map f (fwd X x)
      refine injective_of_mono (prodObjIso K (delta F) Y).hom (Prod.ext ?_ ?_)
      · rw [prodObjIso_hom_fst, prodObjIso_hom_fst]
        have h1 : fst₁.app (shiftFunctor.obj Y) ((K ⨯ F).map (shiftFunctor.map f) p) =
            fst₁.app (shiftFunctor.obj X) p :=
          ConcreteCategory.congr_hom (fst₁.naturality (shiftFunctor.map f)) p
        have h2 : fst₂.app Y ((K ⨯ delta F).map f (fwd X x)) =
            fst₁.app (shiftFunctor.obj X) p :=
          (ConcreteCategory.congr_hom (fst₂.naturality f) (fwd X x)).trans
            (prodObjIso_inv_fst K (delta F) X _ _)
        exact (prodObjIso_inv_fst K (delta F) Y _ _).trans (h1.trans h2.symm)
      · rw [prodObjIso_hom_snd, prodObjIso_hom_snd]
        apply delta_ext
        have h1 : snd₁.app (shiftFunctor.obj Y) ((K ⨯ F).map (shiftFunctor.map f) p) =
            F.map (shiftFunctor.map f) (snd₁.app (shiftFunctor.obj X) p) :=
          ConcreteCategory.congr_hom (snd₁.naturality (shiftFunctor.map f)) p
        have h2 : (deltaι F).app Y (snd₂.app Y ((K ⨯ delta F).map f (fwd X x))) =
            F.map (shiftFunctor.map f) (snd₁.app (shiftFunctor.obj X) p) :=
          (congrArg ((deltaι F).app Y)
            (ConcreteCategory.congr_hom (snd₂.naturality f) (fwd X x))).trans
            (congrArg (fun u : (delta F).obj X ↦ F.map (shiftFunctor.map f) ((deltaι F).app X u))
              (prodObjIso_inv_snd K (delta F) X _ _))
        exact (congrArg ((deltaι F).app Y) (prodObjIso_inv_snd K (delta F) Y _ _)).trans
          (h1.trans h2.symm)

end BasicDeltaValues

section CoproductAndConfluentColimits

universe w w' u₁ u

private noncomputable def diagCoprod {I : Type w} [Category.{w'} I] {C : Type u₁}
    [Category.{u} C] [HasBinaryCoproducts C] (D₁ D₂ : I ⥤ C) : I ⥤ C where
  obj i := D₁.obj i ⨿ D₂.obj i
  map f := coprod.map (D₁.map f) (D₂.map f)
  map_id _ := by apply coprod.hom_ext <;> simp
  map_comp _ _ := by apply coprod.hom_ext <;> simp

private noncomputable def deltaAddSelfDiagIso {I : Type w} [Category.{w'} I]
    (Γ : I ⥤ TautFunctorCat (Type u) (Type u)) :
    diagCoprod (Γ ⋙ TautFunctorCat.forget) (Γ ⋙ deltaFunctor ⋙ TautFunctorCat.forget) ≅
      (Γ ⋙ TautFunctorCat.forget) ⋙
        (whiskeringLeft (Type u) (Type u) (Type u)).obj shiftFunctor :=
  NatIso.ofComponents (fun i ↦ @deltaAddSelfIso (Γ.obj i).1 (Γ.obj i).2) fun {i j} f ↦ by
    have : IsTaut (Γ.obj i).1 := (Γ.obj i).2; have : IsTaut (Γ.obj j).1 := (Γ.obj j).2
    apply coprod.hom_ext
    · change (coprod.inl : (Γ.obj i).1 ⟶ _) ≫
        coprod.map ((Γ.map f).1) (deltaMap (Γ.map f).1 (Γ.map f).2) ≫
        (deltaAddSelfIso (Γ.obj j).1).hom =
        (coprod.inl : (Γ.obj i).1 ⟶ _) ≫ (deltaAddSelfIso (Γ.obj i).1).hom ≫
        whiskerLeft shiftFunctor (Γ.map f).1
      rw [coprod.inl_map_assoc, inl_comp_deltaAddSelfIso_hom, inl_comp_deltaAddSelfIso_hom_assoc]
      exact comp_shiftInclusionRight (Γ.map f).1
    · change (coprod.inr : delta (Γ.obj i).1 ⟶ _) ≫
        coprod.map ((Γ.map f).1) (deltaMap (Γ.map f).1 (Γ.map f).2) ≫
        (deltaAddSelfIso (Γ.obj j).1).hom =
        (coprod.inr : delta (Γ.obj i).1 ⟶ _) ≫ (deltaAddSelfIso (Γ.obj i).1).hom ≫
        whiskerLeft shiftFunctor (Γ.map f).1
      rw [coprod.inr_map_assoc, inr_comp_deltaAddSelfIso_hom, inr_comp_deltaAddSelfIso_hom_assoc]
      exact (deltaMap_ι (Γ.map f).1 (Γ.map f).2).symm

private noncomputable def colimitCoprodIso {I : Type w} [Category.{w'} I] {C : Type u₁}
    [Category.{u} C] [HasColimitsOfShape I C] [HasBinaryCoproducts C] (D₁ D₂ : I ⥤ C) :
    colimit D₁ ⨿ colimit D₂ ≅ colimit (diagCoprod D₁ D₂) := by
  let inlNat : D₁ ⟶ diagCoprod D₁ D₂ :=
    { app := fun _ ↦ coprod.inl, naturality := fun _ _ _ ↦ by simp [diagCoprod] }
  let inrNat : D₂ ⟶ diagCoprod D₁ D₂ :=
    { app := fun _ ↦ coprod.inr, naturality := fun _ _ _ ↦ by simp [diagCoprod] }
  refine ⟨coprod.desc (colimMap inlNat) (colimMap inrNat),
    colimit.desc (diagCoprod D₁ D₂) { pt := colimit D₁ ⨿ colimit D₂, ι :=
      { app := fun i ↦ coprod.desc (colimit.ι D₁ i ≫ coprod.inl) (colimit.ι D₂ i ≫ coprod.inr)
        naturality := fun _ _ _ ↦ by apply coprod.hom_ext <;> simp [diagCoprod] } }, ?_, ?_⟩
  · apply coprod.hom_ext
    · rw [Category.comp_id, ← Category.assoc, coprod.inl_desc]; apply colimit.hom_ext; intro i
      rw [ι_colimMap_assoc, colimit.ι_desc]; exact coprod.inl_desc _ _
    · rw [Category.comp_id, ← Category.assoc, coprod.inr_desc]; apply colimit.hom_ext; intro i
      rw [ι_colimMap_assoc, colimit.ι_desc]; exact coprod.inr_desc _ _
  · apply colimit.hom_ext; intro i; rw [Category.comp_id, colimit.ι_desc_assoc]
    change coprod.desc (colimit.ι D₁ i ≫ coprod.inl) (colimit.ι D₂ i ≫ coprod.inr) ≫ _ = _
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, Category.assoc, coprod.inl_desc, ι_colimMap]; rfl
    · rw [coprod.inr_desc_assoc, Category.assoc, coprod.inr_desc, ι_colimMap]; rfl

private lemma inl_comp_colimitCoprodIso_hom {I : Type w} [Category.{w'} I] {C : Type u₁}
    [Category.{u} C] [HasColimitsOfShape I C] [HasBinaryCoproducts C] (D₁ D₂ : I ⥤ C) :
    coprod.inl ≫ (colimitCoprodIso D₁ D₂).hom =
      colimMap { app := fun _ ↦ coprod.inl, naturality := fun _ _ _ ↦ by simp [diagCoprod] } :=
  coprod.inl_desc _ _

/-- For a confluent diagram `Γ : I ⥤ TautFunctorCat (Type u) (Type u)`, taking `colimit` on
underlying functors commutes with `delta`. -/
@[no_expose]
noncomputable def deltaConfluentColimitForgetIso {I : Type w} [Category.{w'} I] [IsConfluent I]
    [HasColimitsOfShape I (Type u)] (Γ : I ⥤ TautFunctorCat (Type u) (Type u)) :
    colimit (Γ ⋙ deltaFunctor ⋙ TautFunctorCat.forget) ≅
      delta (colimit (Γ ⋙ TautFunctorCat.forget)) := by
  let Φ := Γ ⋙ TautFunctorCat.forget; let ΔΦ := Γ ⋙ deltaFunctor ⋙ TautFunctorCat.forget
  let W := (whiskeringLeft (Type u) (Type u) (Type u)).obj shiftFunctor
  let eAdd := deltaAddSelfDiagIso Γ
  let φ : colimit Φ ⨿ colimit ΔΦ ≅ colimit Φ ⨿ delta (colimit Φ) :=
    colimitCoprodIso Φ ΔΦ ≪≫ HasColimit.isoOfNatIso eAdd ≪≫
      (preservesColimitIso W Φ).symm ≪≫ (deltaAddSelfIso (colimit Φ)).symm
  have hφ : coprod.inl ≫ φ.hom = coprod.inl := by
    let inlNat : Φ ⟶ diagCoprod Φ ΔΦ :=
      { app := fun _ ↦ coprod.inl, naturality := fun _ _ _ ↦ by simp [diagCoprod] }
    have hcomm : colimMap inlNat ≫ (HasColimit.isoOfNatIso eAdd).hom ≫
        (preservesColimitIso W Φ).inv = shiftInclusionRight (colimit Φ) := by
      rw [← Category.assoc, (Iso.comp_inv_eq _).2]; apply colimit.hom_ext; intro i
      rw [ι_colimMap_assoc, HasColimit.ι_isoOfNatIso_hom]
      have h2 : inlNat.app i ≫ eAdd.hom.app i = shiftInclusionRight (Φ.obj i) :=
        @inl_comp_deltaAddSelfIso_hom (Φ.obj i) (Γ.obj i).2
      rw [← Category.assoc, h2, comp_shiftInclusionRight_assoc]
      exact congrArg (shiftInclusionRight (Φ.obj i) ≫ ·) (ι_preservesColimitIso_hom W Φ i).symm
    simp only [φ, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, inl_comp_colimitCoprodIso_hom]
    have hcomm' : (colimMap inlNat ≫ (HasColimit.isoOfNatIso eAdd).hom) ≫
        (preservesColimitIso W Φ).inv = shiftInclusionRight (colimit Φ) := by
      simpa [Category.assoc] using hcomm
    rw [hcomm', shiftInclusionRight_comp_deltaAddSelfIso_inv]
  exact natIsoCoprodCancelOfInl φ hφ

/-- Underlying-functor form of confluent-colimit commutation for `deltaFunctor`. -/
@[no_expose]
noncomputable def deltaConfluentColimitValIso {I : Type w} [Category.{w'} I] [IsConfluent I]
    [HasColimitsOfShape I (Type u)] (Γ : I ⥤ TautFunctorCat (Type u) (Type u)) :
    (colimit (Γ ⋙ deltaFunctor)).1 ≅ delta (colimit (Γ ⋙ TautFunctorCat.forget)) :=
  preservesColimitIso (TautFunctorCat.forget : TautFunctorCat (Type u) (Type u) ⥤ _)
    (Γ ⋙ deltaFunctor) ≪≫ deltaConfluentColimitForgetIso Γ

/-- In `TautFunctorCat (Type u) (Type u)`, `deltaFunctor` commutes with confluent colimits. -/
@[no_expose]
noncomputable def deltaConfluentColimitIso {I : Type w} [Category.{w'} I] [IsConfluent I]
    [HasColimitsOfShape I (Type u)] (Γ : I ⥤ TautFunctorCat (Type u) (Type u)) :
    colimit (Γ ⋙ deltaFunctor) ≅ deltaFunctor.obj (colimit Γ) :=
  have : IsTaut (colimit Γ).1 := (colimit Γ).2
  TautFunctorCat.isoMk (deltaConfluentColimitValIso Γ ≪≫ deltaMapIso
    (preservesColimitIso (TautFunctorCat.forget : TautFunctorCat (Type u) (Type u) ⥤ _) Γ).symm)

private noncomputable def discreteNatIso {ι : Type w} {C : Type u₁} [Category.{u} C]
    {D₁ D₂ : Discrete ι ⥤ C} (h : ∀ i, D₁.obj ⟨i⟩ ≅ D₂.obj ⟨i⟩) : D₁ ≅ D₂ :=
  NatIso.ofComponents (fun ⟨i⟩ ↦ h i) fun {a b} f ↦ by
    obtain rfl : a = b := Discrete.ext (Discrete.eq_of_hom f)
    rw [Subsingleton.elim f (𝟙 a), CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- The difference operator commutes with arbitrary coproducts of taut functors. -/
@[no_expose]
noncomputable def deltaSigmaIso {ι : Type w} [HasColimitsOfShape (Discrete ι) (Type u)]
    (F : ι → Type u ⥤ Type u) [∀ i, IsTaut (F i)] :
    delta (∐ F) ≅ ∐ fun i ↦ delta (F i) :=
  let Γ : Discrete ι ⥤ TautFunctorCat (Type u) (Type u) :=
    Discrete.functor fun i ↦ ⟨F i, inferInstance⟩
  deltaMapIso (HasColimit.isoOfNatIso
      (discreteNatIso (D₁ := Discrete.functor F) (D₂ := Γ ⋙ TautFunctorCat.forget)
        fun _ ↦ Iso.refl _)) ≪≫
    (deltaConfluentColimitForgetIso Γ).symm ≪≫
    HasColimit.isoOfNatIso
      (discreteNatIso (D₁ := Γ ⋙ deltaFunctor ⋙ TautFunctorCat.forget)
        (D₂ := Discrete.functor fun i ↦ delta (F i)) fun _ ↦ Iso.refl _)

/-- The difference operator commutes with binary coproducts of taut functors. -/
@[no_expose]
noncomputable def deltaCoprodIso (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G] :
    delta (F ⨿ G) ≅ delta F ⨿ delta G :=
  let Γ : Discrete WalkingPair ⥤ TautFunctorCat (Type u) (Type u) :=
    Discrete.functor fun p ↦ WalkingPair.casesOn p ⟨F, inferInstance⟩ ⟨G, inferInstance⟩
  deltaMapIso (HasColimit.isoOfNatIso
      (discreteNatIso (D₁ := pair F G) (D₂ := Γ ⋙ TautFunctorCat.forget)
        fun | .left => Iso.refl _ | .right => Iso.refl _)) ≪≫
    (deltaConfluentColimitForgetIso Γ).symm ≪≫
    HasColimit.isoOfNatIso
      (discreteNatIso (D₁ := Γ ⋙ deltaFunctor ⋙ TautFunctorCat.forget)
        (D₂ := pair (delta F) (delta G))
        fun | .left => Iso.refl _ | .right => Iso.refl _)

end CoproductAndConfluentColimits

section ProductsAndInfiniteProducts

universe u

/-- Product rule for the difference operator on taut endofunctors `F, G : Type u ⥤ Type u`. -/
@[no_expose]
noncomputable def deltaProdIso (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G] :
    delta (F ⨯ G) ≅ (delta F ⨯ G) ⨿ (F ⨯ delta G) ⨿ (delta F ⨯ delta G) := by
  let R := (delta F ⨯ G) ⨿ (F ⨯ delta G) ⨿ (delta F ⨯ delta G)
  let dHom : (F ⨯ G) ⨿ R ⟶ (F ⨿ delta F) ⨯ (G ⨿ delta G) :=
    coprod.desc (prod.map coprod.inl coprod.inl)
      (coprod.desc (prod.map coprod.inr coprod.inl)
        (coprod.desc (prod.map coprod.inl coprod.inr) (prod.map coprod.inr coprod.inr)))
  have hApp : ∀ X, IsIso (dHom.app X) := fun X ↦ by
    let bwd : (F.obj X ⊕ (delta F).obj X) × (G.obj X ⊕ (delta G).obj X) → ((F ⨯ G) ⨿ R).obj X
      | (.inl a, .inl b) => (coprod.inl : F ⨯ G ⟶ _).app X ((prodObjIso F G X).inv (a, b))
      | (.inr a, .inl b) => (coprod.inr : R ⟶ _).app X
          ((coprod.inl : delta F ⨯ G ⟶ R).app X ((prodObjIso (delta F) G X).inv (a, b)))
      | (.inl a, .inr b) => (coprod.inr : R ⟶ _).app X
          ((coprod.inr : (F ⨯ delta G) ⨿ (delta F ⨯ delta G) ⟶ R).app X
            ((coprod.inl : F ⨯ delta G ⟶ _).app X ((prodObjIso F (delta G) X).inv (a, b))))
      | (.inr a, .inr b) => (coprod.inr : R ⟶ _).app X
          ((coprod.inr : (F ⨯ delta G) ⨿ (delta F ⨯ delta G) ⟶ R).app X
            ((coprod.inr : delta F ⨯ delta G ⟶ _).app X
              ((prodObjIso (delta F) (delta G) X).inv (a, b))))
    have hbwd (sa : F.obj X ⊕ (delta F).obj X) (sb : G.obj X ⊕ (delta G).obj X) :
        dHom.app X (bwd (sa, sb)) = (prodObjIso (F ⨿ delta F) (G ⨿ delta G) X).inv
          ((coprodObjIso F (delta F) X).inv sa, (coprodObjIso G (delta G) X).inv sb) := by
      have hinl_app {A B C : Type u ⥤ Type u} (f : A ⟶ C) (g : B ⟶ C) (x : A.obj X) :
          (coprod.desc f g).app X ((coprod.inl : A ⟶ A ⨿ B).app X x) = f.app X x :=
        ConcreteCategory.congr_hom (congr_app (coprod.inl_desc f g) X) x
      have hinr_app {A B C : Type u ⥤ Type u} (f : A ⟶ C) (g : B ⟶ C) (y : B.obj X) :
          (coprod.desc f g).app X ((coprod.inr : B ⟶ A ⨿ B).app X y) = g.app X y :=
        ConcreteCategory.congr_hom (congr_app (coprod.inr_desc f g) X) y
      have hpfst {A B C D : Type u ⥤ Type u} (f : A ⟶ C) (g : B ⟶ D) (q : (A ⨯ B).obj X) :
          (prod.fst : C ⨯ D ⟶ C).app X ((prod.map f g).app X q) =
            f.app X ((prod.fst : A ⨯ B ⟶ A).app X q) :=
        ConcreteCategory.congr_hom (congr_app (prod.map_fst f g) X) q
      have hpsnd {A B C D : Type u ⥤ Type u} (f : A ⟶ C) (g : B ⟶ D) (q : (A ⨯ B).obj X) :
          (prod.snd : C ⨯ D ⟶ D).app X ((prod.map f g).app X q) =
            g.app X ((prod.snd : A ⨯ B ⟶ B).app X q) :=
        ConcreteCategory.congr_hom (congr_app (prod.map_snd f g) X) q
      refine injective_of_mono (prodObjIso (F ⨿ delta F) (G ⨿ delta G) X).hom ?_
      rcases sa with a | a <;> rcases sb with b | b <;>
        · ext
          · simp only [prodObjIso_hom_fst, prodObjIso_inv_fst, coprodObjIso_inv_inl,
              coprodObjIso_inv_inr, bwd, dHom, hinl_app, hinr_app, hpfst]
          · simp only [prodObjIso_hom_snd, prodObjIso_inv_snd, coprodObjIso_inv_inl,
              coprodObjIso_inv_inr, bwd, dHom, hinl_app, hinr_app, hpsnd]
    have hsurj : Function.Surjective bwd := fun z ↦ by
      rcases h1 : (coprodObjIso (F ⨯ G) R X).hom z with p | r
      · refine ⟨(.inl ((prodObjIso F G X).hom p).1, .inl ((prodObjIso F G X).hom p).2), ?_⟩
        have hz : z = (coprod.inl : F ⨯ G ⟶ _).app X p := injective_of_mono
          (coprodObjIso (F ⨯ G) R X).hom (by rw [h1, inl_coprodObjIso_hom])
        rw [hz]; dsimp [bwd]; rw [Prod.mk.eta]
        exact congrArg ((coprod.inl : F ⨯ G ⟶ _).app X)
          (ConcreteCategory.congr_hom (prodObjIso F G X).hom_inv_id p)
      · have hr : z = (coprod.inr : R ⟶ _).app X r := injective_of_mono
          (coprodObjIso (F ⨯ G) R X).hom (by rw [h1, inr_coprodObjIso_hom])
        rcases h2 : (coprodObjIso (delta F ⨯ G) _ X).hom r with p | r'
        · refine ⟨(.inr ((prodObjIso _ G X).hom p).1, .inl ((prodObjIso _ G X).hom p).2), ?_⟩
          have hr' : r = (coprod.inl : delta F ⨯ G ⟶ R).app X p := injective_of_mono
            (coprodObjIso (delta F ⨯ G) _ X).hom (by rw [h2, inl_coprodObjIso_hom])
          rw [hr, hr']; dsimp [bwd]; rw [Prod.mk.eta]
          exact congrArg
            (fun x ↦ (coprod.inr : R ⟶ _).app X ((coprod.inl : delta F ⨯ G ⟶ R).app X x))
            (ConcreteCategory.congr_hom (prodObjIso _ G X).hom_inv_id p)
        · have hr' : r = (coprod.inr : (F ⨯ delta G) ⨿ (delta F ⨯ delta G) ⟶ R).app X r' :=
            injective_of_mono (coprodObjIso (delta F ⨯ G) _ X).hom
              (by rw [h2, inr_coprodObjIso_hom])
          rcases h3 : (coprodObjIso (F ⨯ delta G) (delta F ⨯ delta G) X).hom r' with p | p
          · refine ⟨(.inl ((prodObjIso F _ X).hom p).1, .inr ((prodObjIso F _ X).hom p).2), ?_⟩
            have hp : r' = (coprod.inl : F ⨯ delta G ⟶ _).app X p := injective_of_mono
              (coprodObjIso (F ⨯ delta G) _ X).hom (by rw [h3, inl_coprodObjIso_hom])
            rw [hr, hr', hp]; dsimp [bwd]; rw [Prod.mk.eta]
            exact congrArg (fun x ↦ (coprod.inr : R ⟶ _).app X
              ((coprod.inr : (F ⨯ delta G) ⨿ (delta F ⨯ delta G) ⟶ R).app X
                ((coprod.inl : F ⨯ delta G ⟶ _).app X x)))
              (ConcreteCategory.congr_hom (prodObjIso F _ X).hom_inv_id p)
          · refine ⟨(.inr ((prodObjIso _ _ X).hom p).1, .inr ((prodObjIso _ _ X).hom p).2), ?_⟩
            have hp : r' = (coprod.inr : delta F ⨯ delta G ⟶ _).app X p := injective_of_mono
              (coprodObjIso (F ⨯ delta G) _ X).hom (by rw [h3, inr_coprodObjIso_hom])
            rw [hr, hr', hp]; dsimp [bwd]; rw [Prod.mk.eta]
            exact congrArg (fun x ↦ (coprod.inr : R ⟶ _).app X
              ((coprod.inr : (F ⨯ delta G) ⨿ (delta F ⨯ delta G) ⟶ R).app X
                ((coprod.inr : delta F ⨯ delta G ⟶ _).app X x)))
              (ConcreteCategory.congr_hom (prodObjIso _ _ X).hom_inv_id p)
    let eR : (F.obj X ⊕ (delta F).obj X) × (G.obj X ⊕ (delta G).obj X) ≃
        ((F ⨿ delta F) ⨯ (G ⨿ delta G)).obj X :=
      ((coprodObjIso F (delta F) X).toEquiv.prodCongr
        (coprodObjIso G (delta G) X).toEquiv).symm.trans
        (prodObjIso (F ⨿ delta F) (G ⨿ delta G) X).toEquiv.symm
    have hcomp : dHom.app X ∘ bwd = eR := funext fun ⟨sa, sb⟩ ↦ hbwd sa sb
    have h1 : Function.Bijective (dHom.app X ∘ bwd) := hcomp ▸ eR.bijective
    exact (isIso_iff_bijective _).2 ⟨fun z₁ z₂ hz ↦ by
      obtain ⟨s₁, rfl⟩ := hsurj z₁; obtain ⟨s₂, rfl⟩ := hsurj z₂
      exact congrArg bwd (h1.1 hz), h1.2.of_comp⟩
  have : IsIso dHom := NatIso.isIso_of_isIso_app dHom
  let W := (whiskeringLeft (Type u) (Type u) (Type u)).obj shiftFunctor
  let φ : (F ⨯ G) ⨿ R ≅ (F ⨯ G) ⨿ delta (F ⨯ G) :=
    asIso dHom ≪≫ prod.mapIso (deltaAddSelfIso F) (deltaAddSelfIso G) ≪≫
      (PreservesLimitPair.iso W F G).symm ≪≫ (deltaAddSelfIso (F ⨯ G)).symm
  have hφ : coprod.inl ≫ φ.hom = coprod.inl := by
    have hmid : prod.map (shiftInclusionRight F) (shiftInclusionRight G) ≫
        (PreservesLimitPair.iso W F G).inv = shiftInclusionRight (F ⨯ G) := by
      have hfst : prodComparison W F G ≫ prod.fst = W.map prod.fst := prodComparison_fst W F G
      have hsnd : prodComparison W F G ≫ prod.snd = W.map prod.snd := prodComparison_snd W F G
      rw [(Iso.comp_inv_eq _).2]; apply prod.hom_ext
      · rw [Category.assoc, PreservesLimitPair.iso_hom]
        have h1 : (prod.fst : F ⨯ G ⟶ F) ≫ shiftInclusionRight F =
            shiftInclusionRight (F ⨯ G) ≫ W.map prod.fst :=
          comp_shiftInclusionRight (prod.fst : F ⨯ G ⟶ F)
        exact (prod.map_fst _ _).trans
          (h1.trans (congrArg (shiftInclusionRight (F ⨯ G) ≫ ·) hfst.symm))
      · rw [Category.assoc, PreservesLimitPair.iso_hom]
        have h2 : (prod.snd : F ⨯ G ⟶ G) ≫ shiftInclusionRight G =
            shiftInclusionRight (F ⨯ G) ≫ W.map prod.snd :=
          comp_shiftInclusionRight (prod.snd : F ⨯ G ⟶ G)
        exact (prod.map_snd _ _).trans
          (h2.trans (congrArg (shiftInclusionRight (F ⨯ G) ≫ ·) hsnd.symm))
    have h1 : prod.map (coprod.inl : F ⟶ F ⨿ delta F) (coprod.inl : G ⟶ G ⨿ delta G) ≫
        prod.map (deltaAddSelfIso F).hom (deltaAddSelfIso G).hom =
        prod.map (shiftInclusionRight F) (shiftInclusionRight G) := by
      rw [prod.map_map, inl_comp_deltaAddSelfIso_hom, inl_comp_deltaAddSelfIso_hom]
    simp only [φ, Iso.trans_hom, Iso.symm_hom, asIso_hom, prod.mapIso_hom, ← Category.assoc,
      dHom, coprod.inl_desc, h1]
    rw [hmid, shiftInclusionRight_comp_deltaAddSelfIso_inv]
  exact (natIsoCoprodCancelOfInl φ hφ).symm

private noncomputable def evalPiEquiv {I : Type u} (G : I → Type u ⥤ Type u) (X : Type u) :
    (∏ᶜ G).obj X ≃ ∀ i, (G i).obj X :=
  let hcG := isLimitOfPreserves ((evaluation (Type u) (Type u)).obj X)
    (limit.isLimit (Discrete.functor G))
  (Types.isLimitEquivSections hcG).trans
    { toFun := fun s i ↦ s.1 ⟨i⟩
      invFun := fun f ↦ ⟨fun ⟨i⟩ ↦ f i, fun {a b} u ↦ by
        obtain rfl : a = b := Discrete.ext (Discrete.eq_of_hom u)
        rw [Subsingleton.elim u (𝟙 _), CategoryTheory.Functor.map_id]; rfl⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun ⟨_⟩ ↦ rfl)
      right_inv := fun _ ↦ rfl }

@[simp] private lemma evalPiEquiv_apply {I : Type u} (G : I → Type u ⥤ Type u) (X : Type u)
    (x : (∏ᶜ G).obj X) (i : I) : evalPiEquiv G X x i = (Pi.π G i).app X x := rfl

@[simp] private lemma pi_apply_evalPiEquiv_symm {I : Type u} (G : I → Type u ⥤ Type u)
    (X : Type u) (f : ∀ i, (G i).obj X) (i : I) :
    (Pi.π G i).app X ((evalPiEquiv G X).symm f) = f i :=
  Types.isLimitEquivSections_symm_apply
    (isLimitOfPreserves ((evaluation (Type u) (Type u)).obj X)
      (limit.isLimit (Discrete.functor G)))
    _ ⟨i⟩

/-- Infinite product formula for the difference operator: `delta (∏ᶜ F)` decomposes as the
coproduct over proper subsets `J ⊂neq I` of `(∏ᶜ j ∈ J, F j) ⨯ (∏ᶜ k ∉ J, delta (F k))`. -/
@[no_expose]
noncomputable def deltaPiIso {I : Type u} (F : I → Type u ⥤ Type u) [∀ i, IsTaut (F i)] :
    delta (∏ᶜ F) ≅
      ∐ fun J : { J : Set I // J ≠ Set.univ } ↦
        (∏ᶜ fun j : J.1 ↦ F j.1) ⨯ (∏ᶜ fun k : { i : I // i ∉ J.1 } ↦ delta (F k.1)) := by
  classical
  let Sub := { J : Set I // J ≠ Set.univ }
  let Q (J : Sub) : { i : I // i ∉ J.1 } → Type u ⥤ Type u := fun k ↦ delta (F k.1)
  let P (J : Sub) : Type u ⥤ Type u := (∏ᶜ fun j : J.1 ↦ F j.1) ⨯ (∏ᶜ Q J)
  let W := (whiskeringLeft (Type u) (Type u) (Type u)).obj shiftFunctor
  let hc : IsLimit (W.mapCone (limit.cone (Discrete.functor F))) :=
    isLimitOfPreserves W (limit.isLimit (Discrete.functor F))
  let compMap (J : Sub) (i : I) : P J ⟶ shiftFunctor ⋙ F i :=
    if hi : i ∈ J.1 then prod.fst ≫ Pi.π (fun j : J.1 ↦ F j.1) ⟨i, hi⟩ ≫ shiftInclusionRight (F i)
    else prod.snd ≫ Pi.π (Q J) ⟨i, hi⟩ ≫ deltaι (F i)
  let τ (J : Sub) : P J ⟶ shiftFunctor ⋙ ∏ᶜ F :=
    hc.lift { pt := P J, π := Discrete.natTrans fun ⟨i⟩ ↦ compMap J i }
  have hτ_pi (J : Sub) (i : I) : τ J ≫ whiskerLeft shiftFunctor (Pi.π F i) = compMap J i :=
    hc.fac _ ⟨i⟩
  have hτ_mem (J : Sub) (X : Type u) (p : (P J).obj X) :
      (τ J).app X p ∈ (deltaSubfunctor (∏ᶜ F)).obj X := by
    obtain ⟨k, hk⟩ := (Set.ne_univ_iff_exists_notMem _).mp J.2
    rintro ⟨y, hy⟩
    have hcomp := congrArg ((Pi.π F k).app (X ⊕ PUnit.{u + 1})) hy
    have hL : (Pi.π F k).app (X ⊕ PUnit.{u + 1}) ((∏ᶜ F).map (shiftInclusion.app X) y) =
        (F k).map (shiftInclusion.app X) ((Pi.π F k).app X y) :=
      ConcreteCategory.congr_hom ((Pi.π F k).naturality (shiftInclusion.app X)) y
    have hR : (Pi.π F k).app (X ⊕ PUnit.{u + 1}) ((τ J).app X p) =
        ((Pi.π (Q J) ⟨k, hk⟩).app X ((prod.snd : P J ⟶ _).app X p)).1 := by
      have h1 := ConcreteCategory.congr_hom (congr_app (hτ_pi J k) X) p
      simp only [NatTrans.comp_app, types_comp_apply, compMap, dite_eq_right hk] at h1
      exact h1
    rw [hL, hR] at hcomp
    exact ((Pi.π (Q J) ⟨k, hk⟩).app X ((prod.snd : P J ⟶ _).app X p)).2
      ⟨(Pi.π F k).app X y, hcomp⟩
  let leg (J : Sub) : P J ⟶ delta (∏ᶜ F) :=
    { app := fun X ↦ ↾fun p ↦ ⟨(τ J).app X p, hτ_mem J X p⟩
      naturality := fun _ _ f ↦ by ext p; exact NatTrans.naturality_apply (τ J) f p }
  let φ : (∐ P) ⟶ delta (∏ᶜ F) := Sigma.desc leg
  have hApp : ∀ X, IsIso (φ.app X) := fun X ↦ by
    let hcSig := isColimitOfPreserves ((evaluation (Type u) (Type u)).obj X)
      (coproductIsCoproduct P)
    have hcoord (J : Sub) (p : (P J).obj X) (i : I) :
        (Pi.π F i).app (X ⊕ PUnit.{u + 1}) (φ.app X ((Sigma.ι P J).app X p)).1 =
          (compMap J i).app X p := by
      have hv : (φ.app X ((Sigma.ι P J).app X p)).1 = (τ J).app X p :=
        congrArg Subtype.val
          (ConcreteCategory.congr_hom (congr_app (Sigma.ι_comp_desc leg J) X) p)
      rw [hv]; exact ConcreteCategory.congr_hom (congr_app (hτ_pi J i) X) p
    have hi_mem (J : Sub) (p : (P J).obj X) (i : I) :
        (Pi.π F i).app (X ⊕ PUnit.{u + 1}) (φ.app X ((Sigma.ι P J).app X p)).1 ∈
          Set.range ((F i).map (shiftInclusion.app X)) ↔ i ∈ J.1 := by
      rw [hcoord J p i]; dsimp [compMap]; by_cases hi : i ∈ J.1
      · rw [dite_eq_left hi]; exact ⟨fun _ ↦ hi, fun _ ↦ ⟨_, rfl⟩⟩
      · rw [dite_eq_right hi]
        exact ⟨fun h ↦ absurd h ((Pi.π (Q J) ⟨i, hi⟩).app X ((prod.snd : P J ⟶ _).app X p)).2,
          fun h ↦ absurd h hi⟩
    let Jof (x : (delta (∏ᶜ F)).obj X) : Sub := ⟨{ i : I |
      (Pi.π F i).app (X ⊕ PUnit.{u + 1}) x.1 ∈ Set.range ((F i).map (shiftInclusion.app X)) },
      fun huniv ↦ by
        have hall (i : I) : ∃ y : (F i).obj X,
            (F i).map (shiftInclusion.app X) y = (Pi.π F i).app (X ⊕ PUnit.{u + 1}) x.1 := by
          have h : i ∈ { i : I | (Pi.π F i).app (X ⊕ PUnit.{u + 1}) x.1 ∈
              Set.range ((F i).map (shiftInclusion.app X)) } := huniv ▸ Set.mem_univ i
          exact h
        let y : (∏ᶜ F).obj X := (evalPiEquiv F X).symm fun i ↦ (hall i).choose
        apply x.2; refine ⟨y, (evalPiEquiv F (X ⊕ PUnit.{u + 1})).injective (funext fun i ↦ ?_)⟩
        exact (ConcreteCategory.congr_hom ((Pi.π F i).naturality (shiftInclusion.app X)) y).trans
          ((congrArg ((F i).map (shiftInclusion.app X)) (pi_apply_evalPiEquiv_symm F X _ i)).trans
            (hall i).choose_spec)⟩
    let pof (x : (delta (∏ᶜ F)).obj X) : (P (Jof x)).obj X := (prodObjIso _ (∏ᶜ Q (Jof x)) X).inv
      ((evalPiEquiv _ X).symm fun ⟨_, hj⟩ ↦ hj.choose,
       (evalPiEquiv (Q (Jof x)) X).symm fun ⟨k, hk⟩ ↦
         ⟨(Pi.π F k).app (X ⊕ PUnit.{u + 1}) x.1, hk⟩)
    let invHom : (delta (∏ᶜ F)).obj X ⟶ (∐ P).obj X :=
      ↾fun x ↦ (Sigma.ι P (Jof x)).app X (pof x)
    have hleft : φ.app X ≫ invHom = 𝟙 ((∐ P).obj X) := by
      refine hcSig.hom_ext fun ⟨J⟩ ↦ ?_; ext p
      have hc0 := hcoord J p
      have hJ0 : Jof (φ.app X ((Sigma.ι P J).app X p)) = J :=
        Subtype.ext (Set.ext fun i ↦ hi_mem J p i)
      change (Sigma.ι P (Jof (φ.app X ((Sigma.ι P J).app X p)))).app X
        (pof (φ.app X ((Sigma.ι P J).app X p))) = (Sigma.ι P J).app X p
      generalize hq : φ.app X ((Sigma.ι P J).app X p) = q at hc0 hJ0 ⊢
      subst hJ0; congr 1
      refine injective_of_mono (prodObjIso _ (∏ᶜ Q (Jof q)) X).hom (Prod.ext ?_ ?_)
      · rw [prodObjIso_hom_fst]; dsimp [pof]; rw [prodObjIso_inv_fst]
        apply (evalPiEquiv _ X).injective; ext ⟨j, hj⟩
        rw [evalPiEquiv_apply, pi_apply_evalPiEquiv_symm, evalPiEquiv_apply, prodObjIso_hom_fst]
        have hc' := (hj.choose_spec).trans (hc0 j)
        simp only [compMap, dite_eq_left hj, NatTrans.comp_app, types_comp_apply,
          shiftInclusionRight_app] at hc'
        exact injective_of_mono ((F j).map (shiftInclusion.app X)) hc'
      · rw [prodObjIso_hom_snd]; dsimp [pof]; rw [prodObjIso_inv_snd]
        apply (evalPiEquiv (Q (Jof q)) X).injective; ext ⟨k, hk⟩
        rw [evalPiEquiv_apply, evalPiEquiv_apply, prodObjIso_hom_snd]
        refine (congrArg Subtype.val
          (pi_apply_evalPiEquiv_symm (Q (Jof q)) X
            (fun r : { i : I // i ∉ (Jof q).1 } ↦
              ⟨(Pi.π F r.1).app (X ⊕ PUnit.{u + 1}) q.1, r.2⟩) ⟨k, hk⟩)).trans ?_
        have hc' := hc0 k
        simp only [compMap, dite_eq_right hk, NatTrans.comp_app, types_comp_apply] at hc'
        exact hc'
    have hright : invHom ≫ φ.app X = 𝟙 ((delta (∏ᶜ F)).obj X) := by
      ext x; refine (evalPiEquiv F (X ⊕ PUnit.{u + 1})).injective (funext fun i ↦ ?_)
      change (Pi.π F i).app (X ⊕ PUnit.{u + 1})
        (φ.app X ((Sigma.ι P (Jof x)).app X (pof x))).1 =
        (Pi.π F i).app (X ⊕ PUnit.{u + 1}) x.1
      rw [hcoord (Jof x) (pof x) i]; dsimp [compMap]; by_cases hi : i ∈ (Jof x).1
      · rw [dite_eq_left hi]
        change (F i).map (shiftInclusion.app X)
          ((Pi.π (fun j : (Jof x).1 ↦ F j.1) ⟨i, hi⟩).app X
            ((prod.fst : P (Jof x) ⟶ _).app X (pof x))) = _
        dsimp [pof]; rw [prodObjIso_inv_fst, pi_apply_evalPiEquiv_symm]; exact hi.choose_spec
      · rw [dite_eq_right hi]
        change ((Pi.π (Q (Jof x)) ⟨i, hi⟩).app X
          ((prod.snd : P (Jof x) ⟶ _).app X (pof x))).1 = _
        dsimp [pof]; rw [prodObjIso_inv_snd]
        exact congrArg Subtype.val
          (pi_apply_evalPiEquiv_symm (Q (Jof x)) X
            (fun r : { i : I // i ∉ (Jof x).1 } ↦
              ⟨(Pi.π F r.1).app (X ⊕ PUnit.{u + 1}) x.1, r.2⟩) ⟨i, hi⟩)
    exact ⟨⟨invHom, hleft, hright⟩⟩
  have : IsIso φ := NatIso.isIso_of_isIso_app φ; exact (asIso φ).symm

end ProductsAndInfiniteProducts

section ConnectedLimitsAndCounterexample

universe w w' u

private noncomputable def limitCoprodIso {I : Type w} [Category.{w'} I] [IsConnected I]
    [HasLimitsOfShape I (Type u)] (D₁ D₂ : I ⥤ (Type u ⥤ Type u)) :
    limit D₁ ⨿ limit D₂ ≅ limit (diagCoprod D₁ D₂) := by
  let D₁₂ := diagCoprod D₁ D₂
  let inlNat : D₁ ⟶ D₁₂ :=
    { app := fun _ ↦ coprod.inl
      naturality := fun _ _ f ↦ by dsimp [D₁₂, diagCoprod]; exact (coprod.inl_map _ _).symm }
  let inrNat : D₂ ⟶ D₁₂ :=
    { app := fun _ ↦ coprod.inr
      naturality := fun _ _ f ↦ by dsimp [D₁₂, diagCoprod]; exact (coprod.inr_map _ _).symm }
  let hom : limit D₁ ⨿ limit D₂ ⟶ limit D₁₂ := coprod.desc (limMap inlNat) (limMap inrNat)
  have hApp : ∀ X, IsIso (hom.app X) := fun X ↦ by
    let hc₁ := isLimitOfPreserves ((evaluation (Type u) (Type u)).obj X) (limit.isLimit D₁)
    let hc₂ := isLimitOfPreserves ((evaluation (Type u) (Type u)).obj X) (limit.isLimit D₂)
    let hc₁₂ := isLimitOfPreserves ((evaluation (Type u) (Type u)).obj X) (limit.isLimit D₁₂)
    have hlim_inl (x : (limit D₁).obj X) (i : I) :
        (limit.π D₁₂ i).app X (hom.app X ((coprod.inl : limit D₁ ⟶ _).app X x)) =
          (coprod.inl : D₁.obj i ⟶ D₁₂.obj i).app X ((limit.π D₁ i).app X x) := by
      have h1 := ConcreteCategory.congr_hom
        (congr_app (coprod.inl_desc (limMap inlNat) (limMap inrNat)) X) x
      have h2 := ConcreteCategory.congr_hom (congr_app (limMap_π inlNat i) X) x
      simp only [NatTrans.comp_app, types_comp_apply] at h1 h2
      exact (congrArg ((limit.π D₁₂ i).app X) h1).trans h2
    have hlim_inr (y : (limit D₂).obj X) (i : I) :
        (limit.π D₁₂ i).app X (hom.app X ((coprod.inr : limit D₂ ⟶ _).app X y)) =
          (coprod.inr : D₂.obj i ⟶ D₁₂.obj i).app X ((limit.π D₂ i).app X y) := by
      have h1 := ConcreteCategory.congr_hom
        (congr_app (coprod.inr_desc (limMap inlNat) (limMap inrNat)) X) y
      have h2 := ConcreteCategory.congr_hom (congr_app (limMap_π inrNat i) X) y
      simp only [NatTrans.comp_app, types_comp_apply] at h1 h2
      exact (congrArg ((limit.π D₁₂ i).app X) h1).trans h2
    refine (isIso_iff_bijective (hom.app X)).2 ⟨?_, ?_⟩
    · intro a b hab
      obtain ⟨sa, rfl⟩ := (coprodObjIso (limit D₁) (limit D₂) X).toEquiv.symm.surjective a
      obtain ⟨sb, rfl⟩ := (coprodObjIso (limit D₁) (limit D₂) X).toEquiv.symm.surjective b
      let i₀ : I := Classical.arbitrary I
      rcases sa with x | x <;> rcases sb with y | y <;>
        simp only [Iso.toEquiv_symm_apply, coprodObjIso_inv_inl, coprodObjIso_inv_inr] at hab ⊢
      · congr 1
        refine (Types.isLimitEquivSections hc₁).injective (Subtype.ext (funext fun i ↦ ?_))
        have h := congrArg (fun z ↦ (coprodObjIso _ _ X).hom ((limit.π D₁₂ i).app X z)) hab
        rw [hlim_inl, hlim_inl, inl_coprodObjIso_hom, inl_coprodObjIso_hom] at h
        exact Sum.inl_injective h
      · have h := congrArg (fun z ↦ (coprodObjIso _ _ X).hom ((limit.π D₁₂ i₀).app X z)) hab
        rw [hlim_inl, hlim_inr, inl_coprodObjIso_hom, inr_coprodObjIso_hom] at h
        exact absurd h Sum.inl_ne_inr
      · have h := congrArg (fun z ↦ (coprodObjIso _ _ X).hom ((limit.π D₁₂ i₀).app X z)) hab
        rw [hlim_inr, hlim_inl, inr_coprodObjIso_hom, inl_coprodObjIso_hom] at h
        exact absurd h Sum.inr_ne_inl
      · congr 1
        refine (Types.isLimitEquivSections hc₂).injective (Subtype.ext (funext fun i ↦ ?_))
        have h := congrArg (fun z ↦ (coprodObjIso _ _ X).hom ((limit.π D₁₂ i).app X z)) hab
        rw [hlim_inr, hlim_inr, inr_coprodObjIso_hom, inr_coprodObjIso_hom] at h
        exact Sum.inr_injective h
    · intro s
      have hw {i j : I} (f : i ⟶ j) :
          (D₁₂.map f).app X ((limit.π D₁₂ i).app X s) = (limit.π D₁₂ j).app X s := by
        have h := ConcreteCategory.congr_hom (congr_app (limit.w D₁₂ f) X) s
        simp only [NatTrans.comp_app, types_comp_apply] at h; exact h
      have hinl_map {i j : I} (f : i ⟶ j) (a) :
          (D₁₂.map f).app X ((coprod.inl : D₁.obj i ⟶ D₁₂.obj i).app X a) =
            (coprod.inl : D₁.obj j ⟶ D₁₂.obj j).app X ((D₁.map f).app X a) := by
        dsimp [D₁₂, diagCoprod]
        have h := ConcreteCategory.congr_hom
          (congr_app (coprod.inl_map (D₁.map f) (D₂.map f)) X) a
        simp only [NatTrans.comp_app, types_comp_apply] at h; exact h
      have hinr_map {i j : I} (f : i ⟶ j) (b) :
          (D₁₂.map f).app X ((coprod.inr : D₂.obj i ⟶ D₁₂.obj i).app X b) =
            (coprod.inr : D₂.obj j ⟶ D₁₂.obj j).app X ((D₂.map f).app X b) := by
        dsimp [D₁₂, diagCoprod]
        have h := ConcreteCategory.congr_hom
          (congr_app (coprod.inr_map (D₁.map f) (D₂.map f)) X) b
        simp only [NatTrans.comp_app, types_comp_apply] at h; exact h
      let val (i : I) := (coprodObjIso (D₁.obj i) (D₂.obj i) X).hom ((limit.π D₁₂ i).app X s)
      let J : Set I := { i : I | ∃ a : (D₁.obj i).obj X, val i = Sum.inl a }
      have hJ_step {i j : I} (f : i ⟶ j) : i ∈ J ↔ j ∈ J := by
        refine ⟨fun ⟨a, ha⟩ ↦ ⟨(D₁.map f).app X a, ?_⟩, fun ⟨b, hb⟩ ↦ ?_⟩
        · have h1 : (limit.π D₁₂ i).app X s = (coprod.inl : D₁.obj i ⟶ D₁₂.obj i).app X a :=
            injective_of_mono (coprodObjIso _ _ X).hom (by rw [inl_coprodObjIso_hom]; exact ha)
          dsimp [val]; rw [← hw f, h1, hinl_map f a, inl_coprodObjIso_hom]
        · rcases hvi : val i with a | b'
          · exact ⟨a, hvi⟩
          · have h1 : (limit.π D₁₂ i).app X s = (coprod.inr : D₂.obj i ⟶ D₁₂.obj i).app X b' :=
              injective_of_mono (coprodObjIso _ _ X).hom (by rw [inr_coprodObjIso_hom]; exact hvi)
            have h3 : val j = Sum.inr ((D₂.map f).app X b') := by
              dsimp [val]; rw [← hw f, h1, hinr_map f b', inr_coprodObjIso_hom]
            exact absurd (hb.symm.trans h3) Sum.inl_ne_inr
      let i₀ : I := Classical.arbitrary I
      rcases hvi₀ : val i₀ with a₀ | b₀
      · have hall := induct_on_objects J ⟨a₀, hvi₀⟩ hJ_step
        let sec (i : I) : (D₁.obj i).obj X := (hall i).choose
        have hsec (i : I) : (coprod.inl : D₁.obj i ⟶ D₁₂.obj i).app X (sec i) =
            (limit.π D₁₂ i).app X s := injective_of_mono (coprodObjIso _ _ X).hom
          (by rw [inl_coprodObjIso_hom]; exact (hall i).choose_spec.symm)
        have hcoh {i j : I} (f : i ⟶ j) : (D₁.map f).app X (sec i) = sec j := by
          have h1 : (coprod.inl : D₁.obj j ⟶ D₁₂.obj j).app X ((D₁.map f).app X (sec i)) =
              (coprod.inl : D₁.obj j ⟶ D₁₂.obj j).app X (sec j) := by
            rw [← hinl_map f (sec i), hsec i, hw f, hsec j]
          have h2 := congrArg (coprodObjIso (D₁.obj j) (D₂.obj j) X).hom h1
          rw [inl_coprodObjIso_hom, inl_coprodObjIso_hom] at h2; exact Sum.inl_injective h2
        let x : (limit D₁).obj X := (Types.isLimitEquivSections hc₁).symm ⟨sec, hcoh⟩
        refine ⟨(coprod.inl : limit D₁ ⟶ _).app X x,
          (Types.isLimitEquivSections hc₁₂).injective (Subtype.ext (funext fun i ↦ ?_))⟩
        change (limit.π D₁₂ i).app X (hom.app X ((coprod.inl : limit D₁ ⟶ _).app X x)) = _
        rw [hlim_inl x i]
        change (coprod.inl : D₁.obj i ⟶ D₁₂.obj i).app X
          ((((evaluation (Type u) (Type u)).obj X).mapCone (limit.cone D₁)).π.app i x) = _
        rw [Types.isLimitEquivSections_symm_apply hc₁ ⟨sec, hcoh⟩ i, hsec i]; rfl
      · have hall_not := induct_on_objects Jᶜ
          (by rintro ⟨a, ha⟩; exact absurd (hvi₀.symm.trans ha) Sum.inr_ne_inl)
          fun f ↦ not_congr (hJ_step f)
        have hall' (i : I) : ∃ b : (D₂.obj i).obj X, val i = Sum.inr b := by
          rcases hvi : val i with a | b
          · exact absurd ⟨a, hvi⟩ (hall_not i)
          · exact ⟨b, rfl⟩
        let sec (i : I) : (D₂.obj i).obj X := (hall' i).choose
        have hsec (i : I) : (coprod.inr : D₂.obj i ⟶ D₁₂.obj i).app X (sec i) =
            (limit.π D₁₂ i).app X s := injective_of_mono (coprodObjIso _ _ X).hom
          (by rw [inr_coprodObjIso_hom]; exact (hall' i).choose_spec.symm)
        have hcoh {i j : I} (f : i ⟶ j) : (D₂.map f).app X (sec i) = sec j := by
          have h1 : (coprod.inr : D₂.obj j ⟶ D₁₂.obj j).app X ((D₂.map f).app X (sec i)) =
              (coprod.inr : D₂.obj j ⟶ D₁₂.obj j).app X (sec j) := by
            rw [← hinr_map f (sec i), hsec i, hw f, hsec j]
          have h2 := congrArg (coprodObjIso (D₁.obj j) (D₂.obj j) X).hom h1
          rw [inr_coprodObjIso_hom, inr_coprodObjIso_hom] at h2; exact Sum.inr_injective h2
        let y : (limit D₂).obj X := (Types.isLimitEquivSections hc₂).symm ⟨sec, hcoh⟩
        refine ⟨(coprod.inr : limit D₂ ⟶ _).app X y,
          (Types.isLimitEquivSections hc₁₂).injective (Subtype.ext (funext fun i ↦ ?_))⟩
        change (limit.π D₁₂ i).app X (hom.app X ((coprod.inr : limit D₂ ⟶ _).app X y)) = _
        rw [hlim_inr y i]
        change (coprod.inr : D₂.obj i ⟶ D₁₂.obj i).app X
          ((((evaluation (Type u) (Type u)).obj X).mapCone (limit.cone D₂)).π.app i y) = _
        rw [Types.isLimitEquivSections_symm_apply hc₂ ⟨sec, hcoh⟩ i, hsec i]; rfl
  have : IsIso hom := NatIso.isIso_of_isIso_app hom; exact asIso hom

/-- Underlying-functor form of connected-limit commutation for `deltaFunctor`. -/
@[no_expose]
noncomputable def deltaConnectedLimitForgetIso {I : Type w} [Category.{w'} I] [IsConnected I]
    [HasLimitsOfShape I (Type u)] (Γ : I ⥤ TautFunctorCat (Type u) (Type u)) :
    delta (limit (Γ ⋙ TautFunctorCat.forget)) ≅
      limit (Γ ⋙ deltaFunctor ⋙ TautFunctorCat.forget) := by
  let Φ := Γ ⋙ TautFunctorCat.forget; let ΔΦ := Γ ⋙ deltaFunctor ⋙ TautFunctorCat.forget
  let W := (whiskeringLeft (Type u) (Type u) (Type u)).obj shiftFunctor
  let eAdd := deltaAddSelfDiagIso Γ
  let φ : limit Φ ⨿ limit ΔΦ ≅ limit Φ ⨿ delta (limit Φ) :=
    limitCoprodIso Φ ΔΦ ≪≫ HasLimit.isoOfNatIso eAdd ≪≫
      (preservesLimitIso W Φ).symm ≪≫ (deltaAddSelfIso (limit Φ)).symm
  have hφ : coprod.inl ≫ φ.hom = coprod.inl := by
    let inlNat : Φ ⟶ diagCoprod Φ ΔΦ :=
      { app := fun _ ↦ coprod.inl, naturality := fun _ _ _ ↦ by simp [diagCoprod] }
    have hcomm : limMap inlNat ≫ (HasLimit.isoOfNatIso eAdd).hom ≫
        (preservesLimitIso W Φ).inv = shiftInclusionRight (limit Φ) := by
      rw [← Category.assoc, (Iso.comp_inv_eq _).2]; apply limit.hom_ext; intro i
      rw [Category.assoc, HasLimit.isoOfNatIso_hom_π, limMap_π_assoc]
      have h2 : inlNat.app i ≫ eAdd.hom.app i = shiftInclusionRight (Φ.obj i) :=
        @inl_comp_deltaAddSelfIso_hom (Φ.obj i) (Γ.obj i).2
      rw [Category.assoc, h2, comp_shiftInclusionRight]
      exact congrArg (shiftInclusionRight (limit Φ) ≫ ·) (preservesLimitIso_hom_π W Φ i).symm
    have hinl : coprod.inl ≫ (limitCoprodIso Φ ΔΦ).hom = limMap inlNat := coprod.inl_desc _ _
    simp only [φ, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, hinl]
    rw [Category.assoc (limMap inlNat), hcomm, shiftInclusionRight_comp_deltaAddSelfIso_inv]
  exact (natIsoCoprodCancelOfInl φ hφ).symm

/-- Value-level form of connected-limit commutation for `deltaFunctor`. -/
@[no_expose]
noncomputable def deltaConnectedLimitValIso {I : Type w} [Category.{w'} I] [IsConnected I]
    [HasLimitsOfShape I (Type u)] (Γ : I ⥤ TautFunctorCat (Type u) (Type u)) :
    delta (limit (Γ ⋙ TautFunctorCat.forget)) ≅ (limit (Γ ⋙ deltaFunctor)).1 :=
  deltaConnectedLimitForgetIso Γ ≪≫
    (preservesLimitIso (TautFunctorCat.forget : TautFunctorCat (Type u) (Type u) ⥤ _)
      (Γ ⋙ deltaFunctor)).symm

/-- In `TautFunctorCat (Type u) (Type u)`, `deltaFunctor` commutes with connected limits. -/
@[no_expose]
noncomputable def deltaConnectedLimitIso {I : Type w} [Category.{w'} I] [IsConnected I]
    [HasLimitsOfShape I (Type u)] (Γ : I ⥤ TautFunctorCat (Type u) (Type u)) :
    deltaFunctor.obj (limit Γ) ≅ limit (Γ ⋙ deltaFunctor) :=
  have : IsTaut (limit Γ).1 := (limit Γ).2
  TautFunctorCat.isoMk (deltaMapIso
    (preservesLimitIso (TautFunctorCat.forget : TautFunctorCat (Type u) (Type u) ⥤ _) Γ) ≪≫
    deltaConnectedLimitValIso Γ)

/-- Counterexample showing that tautness of transition morphisms is necessary in connected-limit
commutation for `delta`: for the pullback cospan `𝟭 (Type u) ⟶ const PUnit ⟵ 𝟭 (Type u)`,
every object is taut, yet the transition maps are not taut, no morphism
`delta (𝟭) ⟶ delta (const PUnit)` exists, and `delta (limit Φ)` is not isomorphic to
`delta (Φ.obj .left) ⨯ delta (Φ.obj .right)`. -/
theorem not_delta_pullback_prod_proj :
    let t : 𝟭 (Type u) ⟶ (Functor.const (Type u)).obj PUnit.{u + 1} :=
      { app := fun _ ↦ ↾fun _ ↦ PUnit.unit }
    let Φ : WalkingCospan ⥤ (Type u ⥤ Type u) := cospan t t
    (∀ j : WalkingCospan, IsTaut (Φ.obj j)) ∧
      ¬ IsTautNatTrans (Φ.map WalkingCospan.Hom.inl) ∧
      (∀ [IsTaut (Φ.obj .left)] [IsTaut (Φ.obj .one)],
        IsEmpty (delta (Φ.obj .left) ⟶ delta (Φ.obj .one))) ∧
      (∀ [IsTaut (limit Φ)] [IsTaut (Φ.obj .left)] [IsTaut (Φ.obj .right)],
        ¬ Nonempty (delta (limit Φ) ≅ delta (Φ.obj .left) ⨯ delta (Φ.obj .right))) := by
  dsimp only
  let t : 𝟭 (Type u) ⟶ (Functor.const (Type u)).obj PUnit.{u + 1} :=
    { app := fun _ ↦ ↾fun _ ↦ PUnit.unit }
  let Φ : WalkingCospan ⥤ (Type u ⥤ Type u) := cospan t t
  refine ⟨by rintro (_ | _ | _) <;> dsimp [Φ] <;> infer_instance, not_isTaut_toConstPUnit,
    fun {_} {_} ↦ isEmpty_delta_id_to_delta_const_punit, ?_⟩
  intro _ _ _ ⟨e⟩
  have hsub1 : Subsingleton ((delta (𝟭 (Type u))).obj PUnit.{u + 1}) :=
    @Equiv.subsingleton _ _ ((deltaIdIso.app PUnit.{u + 1}).toEquiv)
      (inferInstanceAs (Subsingleton PUnit.{u + 1}))
  have hsub : Subsingleton ((delta (Φ.obj .left) ⨯ delta (Φ.obj .right)).obj PUnit.{u + 1}) :=
    ⟨fun a b ↦ injective_of_mono (prodObjIso _ _ PUnit.{u + 1}).hom
      (Prod.ext (hsub1.elim _ _) (hsub1.elim _ _))⟩
  let c : Cone Φ := PullbackCone.mk (prod.fst : 𝟭 (Type u) ⨯ 𝟭 (Type u) ⟶ 𝟭 (Type u))
    (prod.snd : 𝟭 (Type u) ⨯ 𝟭 (Type u) ⟶ 𝟭 (Type u)) (by ext _ _; rfl)
  let hc : IsLimit c := PullbackCone.IsLimit.mk (by ext _ _; rfl)
    (fun s ↦ prod.lift s.fst s.snd) (fun _ ↦ by simp) (fun _ ↦ by simp)
    fun _ _ hm₁ hm₂ ↦ prod.hom_ext (by simpa [c] using hm₁) (by simpa [c] using hm₂)
  let isoLim : limit Φ ≅ 𝟭 (Type u) ⨯ 𝟭 (Type u) :=
    (limit.isLimit Φ).conePointUniqueUpToIso hc
  let e' := ((e.symm ≪≫ deltaMapIso isoLim).app PUnit.{u + 1}).toEquiv
  let fstP : 𝟭 (Type u) ⨯ 𝟭 (Type u) ⟶ 𝟭 (Type u) := prod.fst
  let sndP : 𝟭 (Type u) ⨯ 𝟭 (Type u) ⟶ 𝟭 (Type u) := prod.snd
  let p₁ : (delta (𝟭 (Type u) ⨯ 𝟭 (Type u))).obj PUnit.{u + 1} :=
    ⟨(prodObjIso (𝟭 (Type u)) (𝟭 (Type u)) (PUnit.{u + 1} ⊕ PUnit.{u + 1})).inv
        (Sum.inr PUnit.unit, Sum.inr PUnit.unit), fun ⟨z, hz⟩ ↦ by
      have h : fstP.app (shiftFunctor.obj PUnit.{u + 1})
          (((𝟭 (Type u) ⨯ 𝟭 (Type u)).map (shiftInclusion.app PUnit.{u + 1})) z) =
          Sum.inr PUnit.unit :=
        (congrArg (fstP.app (PUnit.{u + 1} ⊕ PUnit.{u + 1})) hz).trans
          (prodObjIso_inv_fst _ _ _ _ _)
      rw [NatTrans.naturality_apply fstP (shiftInclusion.app PUnit.{u + 1}) z] at h
      exact Sum.inl_ne_inr h⟩
  let p₂ : (delta (𝟭 (Type u) ⨯ 𝟭 (Type u))).obj PUnit.{u + 1} :=
    ⟨(prodObjIso (𝟭 (Type u)) (𝟭 (Type u)) (PUnit.{u + 1} ⊕ PUnit.{u + 1})).inv
        (Sum.inl PUnit.unit, Sum.inr PUnit.unit), fun ⟨z, hz⟩ ↦ by
      have h : sndP.app (shiftFunctor.obj PUnit.{u + 1})
          (((𝟭 (Type u) ⨯ 𝟭 (Type u)).map (shiftInclusion.app PUnit.{u + 1})) z) =
          Sum.inr PUnit.unit :=
        (congrArg (sndP.app (PUnit.{u + 1} ⊕ PUnit.{u + 1})) hz).trans
          (prodObjIso_inv_snd _ _ _ _ _)
      rw [NatTrans.naturality_apply sndP (shiftInclusion.app PUnit.{u + 1}) z] at h
      exact Sum.inl_ne_inr h⟩
  have hp : p₁ ≠ p₂ := fun heq ↦ by
    have hfst := congrArg (fun p ↦ fstP.app (PUnit.{u + 1} ⊕ PUnit.{u + 1}) p.1) heq
    simp only [p₁, p₂, fstP, prodObjIso_inv_fst] at hfst
    exact Sum.inr_ne_inl hfst
  exact hp (e'.symm.injective (hsub.elim (e'.symm p₁) (e'.symm p₂)))

end ConnectedLimitsAndCounterexample

end Papers.arxiv_2407_21129
