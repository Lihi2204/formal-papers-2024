module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiyu Zhang, Yiwen Shi, Dajun Liu, Li Wang,
   Jiaqun Wei, "Quotients of extriangulated categories induced by selforthogonal subcategories",
   arXiv:2408.14098, https://arxiv.org/abs/2408.14098. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_14098/README.md.
-/

public import Papers.arxiv_2408_14098.LeftQuotientBasic

import PaperLib.CategoryTheory.FinitelyPresentedFunctor.Basic
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Left Quotient Equivalence Theorem and Corollaries

This module formalizes the second half of Section 3 of Peiyu Zhang, Yiwen Shi, Dajun Liu,
Li Wang, and Jiaqun Wei, *Quotients of extriangulated categories induced by selforthogonal
subcategories* (`arXiv:2408.14098`), on top of
`CategoryTheory.Extriangulated.ExtriangulatedStructure` and
`Papers.arxiv_2408_14098.LeftQuotientBasic`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_14098.leftExtFunctorH_mod`,
  `Papers.arxiv_2408_14098.leftExtFunctorF`:
  the corestricted functor `ℍ : X^U_L ⥤ mod (X / [U])` and descended functor
  `𝔽 : X^U_L / [X] ⥤ mod (X / [U])`.
- `Papers.arxiv_2408_14098.isEquivalence_leftExtFunctorF`:
  **Theorem 3.3**: `𝔽 : X^U_L / [X] ⥤ mod (X / [U])` is an equivalence of
  categories.
- `Papers.arxiv_2408_14098.isEquivalence_leftExtFunctorF_projectiveSubcat`:
  **Corollary 3.4 (`\label{Cor1}`, `[ZZ1, Theorem 3.4]`)**: specialization to `U = P(C)`.
- `Papers.arxiv_2408_14098.leftAdmissibleSubcat_eq_top_of_isClusterTilting`,
  `Papers.arxiv_2408_14098.isEquivalence_clusterTilting_quotient`:
  **Corollary 3.5 (`lines 643--649`, `[ZZ1, Remark 2.11]`)**: when `X` is cluster-tilting,
  `X^P_L = C` and `C / [X] ≌ mod (X / [P])`.
- `Papers.arxiv_2408_14098.abelian_leftQuotient`:
  **Corollary 3.6 (`lines 651--657`)**: when `X` is strongly contravariantly finite in `C`
  and `U` is strongly contravariantly finite in `X`, `X^U_L / [X]` is abelian.

## Source correspondence

Corresponds to Section 3 (`lines 518--657`) of `main.tex`
(`arXiv:2408.14098`).
-/

namespace Papers.arxiv_2408_14098

open CategoryTheory CategoryTheory.Extriangulated CategoryTheory.Limits Preadditive Opposite
  TauCeti ZeroObject

universe w v u

public section

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]

/-! ### Coherent corestriction and descent `𝔽 : X^U_L / [X] ⥤ mod (X / [U])` -/

/-- Corestriction of `ℍ` to finitely presented functors `mod (X / [U])`. -/
@[expose]
noncomputable def leftExtFunctorH_mod (S : ExtriangulatedStructure.{w} C)
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts] :
    (leftAdmissibleSubcat S U X).FullSubcategory ⥤ modCat (stableQuotient U X) :=
  (TauCeti.isFinitelyPresentedFunctor (stableQuotient U X)).lift
    (leftExtFunctorH S hX hUX) (isFinitelyPresented_leftExtFunctorH_obj S hX hUX)

/-- Additivity of `leftExtFunctorH_mod`. -/
noncomputable instance instAdditiveLeftExtFunctorH_mod (S : ExtriangulatedStructure.{w} C)
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts] :
    (leftExtFunctorH_mod S hX hUX).Additive where
  map_add {_ _ _ _} := by
    apply ObjectProperty.hom_ext
    exact (leftExtFunctorH S hX hUX).map_add

/-- **Lemma 3.2**: the descended functor
`𝔽 : X^U_L / [X] ⥤ mod (X / [U])`. -/
@[expose]
noncomputable def leftExtFunctorF (S : ExtriangulatedStructure.{w} C)
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts] :
    quotientCat (subcatProp X (leftAdmissibleSubcat S U X)) ⥤ modCat (stableQuotient U X) :=
  (subcatProp X (leftAdmissibleSubcat S U X)).factorIdeal.lift
    (leftExtFunctorH_mod S hX hUX)
    (fun A B f hf ↦ by
      rw [Functor.mem_kerIdeal_hom]
      apply ObjectProperty.hom_ext
      exact (Functor.mem_kerIdeal_hom _).mp
        (factorIdeal_le_kerIdeal_leftExtFunctorH S hX hUX A B hf))

/-- Object action of `leftExtFunctorF` on quotient objects. -/
lemma leftExtFunctorF_obj (S : ExtriangulatedStructure.{w} C) {U X : ObjectProperty C}
    (hX : IsSelforthogonal S X) (hUX : U ≤ X) [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    (A : (leftAdmissibleSubcat S U X).FullSubcategory) :
    (leftExtFunctorF S hX hUX).obj
      ((quotientFunctor (subcatProp X (leftAdmissibleSubcat S U X))).obj A) =
      (leftExtFunctorH_mod S hX hUX).obj A :=
  rfl

/-- Morphism action of `leftExtFunctorF` on quotient morphisms. -/
lemma leftExtFunctorF_map (S : ExtriangulatedStructure.{w} C) {U X : ObjectProperty C}
    (hX : IsSelforthogonal S X) (hUX : U ≤ X) [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    {A B : (leftAdmissibleSubcat S U X).FullSubcategory} (f : A ⟶ B) :
    (leftExtFunctorF S hX hUX).map
      ((quotientFunctor (subcatProp X (leftAdmissibleSubcat S U X))).map f) =
      (leftExtFunctorH_mod S hX hUX).map f :=
  rfl

/-- Compatibility `π ⋙ 𝔽 = ℍ` into `mod (X / [U])`. -/
theorem quotientFunctor_comp_leftExtFunctorF (S : ExtriangulatedStructure.{w} C)
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts] :
    quotientFunctor (subcatProp X (leftAdmissibleSubcat S U X)) ⋙ leftExtFunctorF S hX hUX =
      leftExtFunctorH_mod S hX hUX :=
  rfl

/-- Additivity of `leftExtFunctorF`. -/
noncomputable instance instAdditiveLeftExtFunctorF (S : ExtriangulatedStructure.{w} C)
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts] :
    (leftExtFunctorF S hX hUX).Additive where
  map_add {A' B' f' g'} := by
    obtain ⟨A⟩ := A'
    obtain ⟨B⟩ := B'
    obtain ⟨f, rfl⟩ := (quotientFunctor _).map_surjective f'
    obtain ⟨g, rfl⟩ := (quotientFunctor _).map_surjective g'
    rw [← Functor.map_add, leftExtFunctorF_map, leftExtFunctorF_map, leftExtFunctorF_map,
      Functor.map_add]
    rfl

/-! ### Theorem 3.3: Equivalence `X^U_L / [X] ≃ mod (X / [U])` -/

private noncomputable def biprodInlStableIso {U X : ObjectProperty C}
    (hUX : U ≤ X) [X.IsClosedUnderBinaryProducts]
    (z₁ : X.FullSubcategory) {U₀ : C} (hU₀ : U U₀) :
    (stableQuotientFunctor U X).obj z₁ ≅
      (stableQuotientFunctor U X).obj
        ⟨z₁.obj ⊞ U₀, X.prop_biprod_of_isClosedUnderBinaryProducts z₁.property (hUX U₀ hU₀)⟩ where
  hom :=
    let inlU : z₁ ⟶
        ⟨z₁.obj ⊞ U₀, X.prop_biprod_of_isClosedUnderBinaryProducts z₁.property (hUX U₀ hU₀)⟩ :=
      ObjectProperty.homMk biprod.inl
    (stableQuotientFunctor U X).map inlU
  inv :=
    let fstU :
        (⟨z₁.obj ⊞ U₀, X.prop_biprod_of_isClosedUnderBinaryProducts z₁.property (hUX U₀ hU₀)⟩ :
          X.FullSubcategory) ⟶ z₁ :=
      ObjectProperty.homMk biprod.fst
    (stableQuotientFunctor U X).map fstU
  hom_inv_id := by
    rw [← Functor.map_comp]
    have hcomp : ((ObjectProperty.homMk biprod.inl :
        z₁ ⟶ ⟨z₁.obj ⊞ U₀, X.prop_biprod_of_isClosedUnderBinaryProducts z₁.property (hUX U₀ hU₀)⟩) ≫
        (ObjectProperty.homMk biprod.fst :
          ⟨z₁.obj ⊞ U₀, X.prop_biprod_of_isClosedUnderBinaryProducts z₁.property (hUX U₀ hU₀)⟩ ⟶
            z₁)) = 𝟙 z₁ := by
      ext
      simp
    rw [hcomp]
    exact (stableQuotientFunctor U X).map_id z₁
  inv_hom_id := by
    let z₁U₀ : X.FullSubcategory :=
      ⟨z₁.obj ⊞ U₀, X.prop_biprod_of_isClosedUnderBinaryProducts z₁.property (hUX U₀ hU₀)⟩
    let fstU : z₁U₀ ⟶ z₁ := ObjectProperty.homMk biprod.fst
    let inlU : z₁ ⟶ z₁U₀ := ObjectProperty.homMk biprod.inl
    have hid : 𝟙 ((stableQuotientFunctor U X).obj z₁U₀) =
        (stableQuotientFunctor U X).map (𝟙 z₁U₀) :=
      ((stableQuotientFunctor U X).map_id z₁U₀).symm
    rw [← Functor.map_comp, hid, (subcatProp U X).factorIdeal.quotientFunctor_map_eq_iff]
    have hdiff : fstU ≫ inlU - 𝟙 z₁U₀ =
        (ObjectProperty.homMk ((-biprod.snd) ≫ biprod.inr) : z₁U₀ ⟶ z₁U₀) := by
      apply ObjectProperty.hom_ext
      have hl : (fstU ≫ inlU - 𝟙 z₁U₀).hom = biprod.fst ≫ biprod.inl - 𝟙 (z₁.obj ⊞ U₀) := rfl
      have hr : (ObjectProperty.homMk ((-biprod.snd) ≫ biprod.inr) : z₁U₀ ⟶ z₁U₀).hom =
          (-(biprod.snd : z₁.obj ⊞ U₀ ⟶ U₀)) ≫ (biprod.inr : U₀ ⟶ z₁.obj ⊞ U₀) := rfl
      rw [hl, hr]
      apply biprod.hom_ext'
      · simp
      · simp [Preadditive.comp_sub]
    rw [hdiff]
    exact mem_subcatFactorIdeal_of_comp hUX hU₀
      (x := z₁U₀) (y := z₁U₀) (-biprod.snd : z₁U₀.obj ⟶ U₀) (biprod.inr : U₀ ⟶ z₁U₀.obj)

private lemma leftExtFunctorF_essSurj {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts] [X.IsClosedUnderBinaryProducts]
    (hU : IsStronglyContravariantlyFiniteIn S U X) :
    (leftExtFunctorF S hX hUX).EssSurj where
  mem_essImage F := by
    obtain ⟨x₁, x₀, ubar, p, hup, ⟨hc⟩⟩ := TauCeti.exists_isColimit_cokernelCofork_modYoneda F
    obtain ⟨z₁⟩ := x₁
    obtain ⟨z₀⟩ := x₀
    obtain ⟨a, ha⟩ := (stableQuotientFunctor U X).map_surjective ubar
    obtain ⟨A₀, U₀, a₀, b, δ₀, htri₀, hb⟩ := hU z₀.property
    obtain ⟨B, gh, δ, htri⟩ := isDeflation_biprod_desc a.hom (isDeflation_of_isETriangle htri₀)
    have hcoex : IsCoexactOn S U gh (biprod.desc a.hom b) δ := by
      refine ⟨htri, fun {W₀} hW₀ f ↦ ?_⟩
      obtain ⟨e, he⟩ := hb.exists_comp_eq hW₀ f
      exact ⟨e ≫ biprod.inr, by simp [he]⟩
    have hZ₁U₀ : X (z₁.obj ⊞ U₀) :=
      X.prop_biprod_of_isClosedUnderBinaryProducts z₁.property (hUX U₀ hb.prop)
    have hB : leftAdmissibleSubcat S U X B :=
      ⟨z₁.obj ⊞ U₀, z₀.obj, gh, biprod.desc a.hom b, δ, hZ₁U₀, z₀.property, hcoex⟩
    let bObj : (leftAdmissibleSubcat S U X).FullSubcategory := ⟨B, hB⟩
    let z₁U₀ : X.FullSubcategory := ⟨z₁.obj ⊞ U₀, hZ₁U₀⟩
    let vbar : (stableQuotientFunctor U X).obj z₁U₀ ⟶ (stableQuotientFunctor U X).obj z₀ :=
      (stableQuotientFunctor U X).map (ObjectProperty.homMk (biprod.desc a.hom b))
    let e : (stableQuotientFunctor U X).obj z₁ ≅ (stableQuotientFunctor U X).obj z₁U₀ :=
      biprodInlStableIso hUX z₁ hb.prop
    have hev : e.hom ≫ vbar = ubar := by
      dsimp only [e, vbar, biprodInlStableIso]
      rw [← ha, ← Functor.map_comp]
      congr 1
      ext
      simp
    have hcB := TauCeti.isColimitModYonedaCokernelCofork
      (F := (leftExtFunctorH_mod S hX hUX).obj bObj)
      (w := leftExtPresentationPi_comp_zero hX hUX hZ₁U₀ z₀.property hcoex)
      (leftExtFunctorH_exact_isColimit hX hUX hZ₁U₀ z₀.property hcoex)
    let q : modYoneda.obj ((stableQuotientFunctor U X).obj z₀) ⟶
        (leftExtFunctorH_mod S hX hUX).obj bObj :=
      ObjectProperty.homMk (leftExtPresentationPi hX hUX z₀.property hcoex)
    have hvq : modYoneda.map vbar ≫ q = 0 :=
      ObjectProperty.hom_ext _ (leftExtPresentationPi_comp_zero hX hUX hZ₁U₀ z₀.property hcoex)
    have hvu : modYoneda.map ubar = modYoneda.map e.hom ≫ modYoneda.map vbar := by
      rw [← Functor.map_comp, hev]
    have huq : modYoneda.map ubar ≫ q = 0 := by
      rw [hvu, Category.assoc, hvq, comp_zero]
    let hcB' : IsColimit (CokernelCofork.ofπ q huq) :=
      CokernelCofork.IsColimit.ofπ _ _
        (fun s hs ↦ hcB.desc (CokernelCofork.ofπ s (by
          change modYoneda.map vbar ≫ s = 0
          have hv : vbar = e.inv ≫ ubar := by
            rw [← hev, Iso.inv_hom_id_assoc]
          rw [hv, Functor.map_comp, Category.assoc, hs, comp_zero])))
        (fun s hs ↦ hcB.fac (CokernelCofork.ofπ s _) WalkingParallelPair.one)
        (fun s hs m hm ↦ hcB.uniq (CokernelCofork.ofπ s _) m (by
          rintro (_ | _)
          · rw [Cofork.app_zero_eq_comp_π_left]
            change (modYoneda.map vbar ≫ q) ≫ m = modYoneda.map vbar ≫ s
            rw [hvq, zero_comp]
            have hv : vbar = e.inv ≫ ubar := by
              rw [← hev, Iso.inv_hom_id_assoc]
            rw [hv, Functor.map_comp, Category.assoc, hs, comp_zero]
          · exact hm))
    exact ⟨(quotientFunctor (subcatProp X (leftAdmissibleSubcat S U X))).obj bObj,
      ⟨IsColimit.coconePointUniqueUpToIso hcB' hc⟩⟩

private lemma leftExtFunctorF_full {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts] :
    (leftExtFunctorF S hX hUX).Full where
  map_surjective {A' B'} α := by
    obtain ⟨A⟩ := A'
    obtain ⟨B⟩ := B'
    obtain ⟨X₀, X₁, e, c, δA, hX₀, hX₁, hcoexA⟩ := A.property
    obtain ⟨Y₀, Y₁, g, d, δB, hY₀, hY₁, hcoexB⟩ := B.property
    let x₀ : X.FullSubcategory := ⟨X₀, hX₀⟩
    let x₁ : X.FullSubcategory := ⟨X₁, hX₁⟩
    let y₀ : X.FullSubcategory := ⟨Y₀, hY₀⟩
    let y₁ : X.FullSubcategory := ⟨Y₁, hY₁⟩
    let cbar : (stableQuotientFunctor U X).obj x₀ ⟶ (stableQuotientFunctor U X).obj x₁ :=
      (stableQuotientFunctor U X).map (ObjectProperty.homMk c)
    let πA := leftExtPresentationPi hX hUX hX₁ hcoexA
    let πB := leftExtPresentationPi hX hUX hY₁ hcoexB
    have hcA := leftExtFunctorH_exact_isColimit hX hUX hX₀ hX₁ hcoexA
    have hcB := leftExtFunctorH_exact_isColimit hX hUX hY₀ hY₁ hcoexB
    have : Epi πB := Cofork.IsColimit.epi hcB
    obtain ⟨v₁, hv₁⟩ := CategoryTheory.exists_preadditiveYoneda_map_comp_eq πB (πA ≫ α.hom)
    have hcv₁ : preadditiveYoneda.map (cbar ≫ v₁) ≫ πB = 0 := by
      rw [Functor.map_comp, Category.assoc, hv₁]
      change (preadditiveYoneda.map cbar ≫ πA) ≫ α.hom = 0
      rw [leftExtPresentationPi_comp_zero hX hUX hX₀ hX₁ hcoexA]
      exact Limits.zero_comp
    obtain ⟨f₁, hf₁bar⟩ := (stableQuotientFunctor U X).map_surjective v₁
    have hpull0 : S.pullback (c ≫ f₁.hom) δB = 0 := by
      have h0 := (TauCeti.preadditiveYoneda_map_comp_eq_zero_iff (cbar ≫ v₁) πB).mp hcv₁
      have hcomp : cbar ≫ v₁ =
          (stableQuotientFunctor U X).map ((ObjectProperty.homMk c : x₀ ⟶ x₁) ≫ f₁) := by
        change (stableQuotientFunctor U X).map (ObjectProperty.homMk c : x₀ ⟶ x₁) ≫ v₁ = _
        rw [← hf₁bar, ← Functor.map_comp]
      rw [hcomp] at h0
      have h0' := congrArg (leftExtObjEquiv hX hUX B ((stableQuotientFunctor U X).obj x₀)) h0
      exact (leftExtPresentationPi_app_map hX hUX hY₁ hcoexB
        ((ObjectProperty.homMk c : x₀ ⟶ x₁) ≫ f₁)).symm.trans (h0'.trans (map_zero _))
    obtain ⟨f₀, hf₀⟩ := (hcoexB.isETriangle.exists_comp_y_eq_iff (c ≫ f₁.hom)).mp hpull0
    obtain ⟨f, -, hpushf⟩ :=
      S.et3op hcoexA.isETriangle hcoexB.isETriangle (b := f₀) (c := f₁.hom) hf₀
    let fHom : A ⟶ B := ObjectProperty.homMk f
    refine ⟨(quotientFunctor (subcatProp X (leftAdmissibleSubcat S U X))).map fHom, ?_⟩
    rw [leftExtFunctorF_map]
    apply ObjectProperty.hom_ext
    apply Cofork.IsColimit.hom_ext hcA
    change πA ≫ (leftExtFunctorH S hX hUX).map fHom = πA ≫ α.hom
    have hαeq : πA ≫ α.hom = preadditiveYoneda.map v₁ ≫ πB := hv₁.symm
    rw [hαeq]
    apply preadditiveYoneda_obj_hom_ext
    have hid : (𝟙 ((stableQuotientFunctor U X).obj x₁) :
        (stableQuotientFunctor U X).obj x₁ ⟶ _) =
        (stableQuotientFunctor U X).map (𝟙 x₁) :=
      ((stableQuotientFunctor U X).map_id x₁).symm
    dsimp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [hid]
    apply (leftExtObjEquiv hX hUX B ((stableQuotientFunctor U X).obj x₁)).injective
    have hlhs : leftExtObjEquiv hX hUX B ((stableQuotientFunctor U X).obj x₁)
        (((leftExtFunctorH S hX hUX).map fHom).app (op ((stableQuotientFunctor U X).obj x₁))
          (πA.app (op ((stableQuotientFunctor U X).obj x₁))
            ((stableQuotientFunctor U X).map (𝟙 x₁)))) = S.pushout f δA := by
      have hπ : leftExtObjEquiv hX hUX A ((stableQuotientFunctor U X).obj x₁)
          (πA.app (op ((stableQuotientFunctor U X).obj x₁))
            ((stableQuotientFunctor U X).map (𝟙 x₁))) = δA := by
        have hid_hom : (𝟙 x₁ : x₁ ⟶ x₁).hom = 𝟙 X₁ := rfl
        exact (leftExtPresentationPi_app_map hX hUX hX₁ hcoexA (𝟙 x₁)).trans
          (by rw [hid_hom, S.pullback_id])
      exact (leftExtObjEquiv_map_app S hX hUX fHom ((stableQuotientFunctor U X).obj x₁) _).trans
        (by change S.pushout f _ = S.pushout f δA; rw [hπ])
    have hrhs : leftExtObjEquiv hX hUX B ((stableQuotientFunctor U X).obj x₁)
        (πB.app (op ((stableQuotientFunctor U X).obj x₁))
          ((preadditiveYoneda.map v₁).app (op ((stableQuotientFunctor U X).obj x₁))
            ((stableQuotientFunctor U X).map (𝟙 x₁)))) = S.pullback f₁.hom δB := by
      rw [preadditiveYoneda_map_app_apply, ← hid, Category.id_comp, ← hf₁bar]
      exact leftExtPresentationPi_app_map hX hUX hY₁ hcoexB (f₁ : x₁ ⟶ ⟨Y₁, hY₁⟩)
    exact hlhs.trans (hpushf.trans hrhs.symm)

private lemma leftExtFunctorF_faithful {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts] [X.ContainsZero]
    (hInj : HasEnoughInjectives S) :
    (leftExtFunctorF S hX hUX).Faithful where
  map_injective {A' B'} hbar₁ hbar₂ hmap := by
    apply sub_eq_zero.mp
    have hmap0 : (leftExtFunctorF S hX hUX).map (hbar₁ - hbar₂) = 0 := by
      rw [Functor.map_sub, hmap, sub_self]
    obtain ⟨A⟩ := A'
    obtain ⟨B⟩ := B'
    obtain ⟨hHom, hh⟩ :=
      (quotientFunctor (subcatProp X (leftAdmissibleSubcat S U X))).map_surjective (hbar₁ - hbar₂)
    rw [← hh] at hmap0 ⊢
    rw [leftExtFunctorF_map] at hmap0
    have hH0 : (leftExtFunctorH S hX hUX).map hHom = 0 :=
      congrArg (fun f ↦ f.hom) hmap0
    obtain ⟨I, A₁, i, j, δI, htriI, hI⟩ := hInj A.obj
    obtain ⟨A₂, k, δ₂, htri₂⟩ :=
      isInflation_biprod_lift hHom.hom (isInflation_of_isETriangle htriI)
    obtain ⟨X₀, X₁, l, m, δA, hX₀, hX₁, hcoexA⟩ := A.property
    have hpush_fst : S.pushout biprod.fst (S.pushout (biprod.lift hHom.hom i) δA) = 0 := by
      rw [← S.pushout_comp, biprod.lift_fst]
      have h0 := congrArg
        (fun α : (leftExtFunctorH S hX hUX).obj A ⟶ (leftExtFunctorH S hX hUX).obj B ↦
          leftExtObjEquiv hX hUX B ((stableQuotientFunctor U X).obj ⟨X₁, hX₁⟩)
            (α.app (op ((stableQuotientFunctor U X).obj ⟨X₁, hX₁⟩))
              ((leftExtObjEquiv hX hUX A
                ((stableQuotientFunctor U X).obj ⟨X₁, hX₁⟩)).symm δA)))
        hH0
      have hl : leftExtObjEquiv hX hUX B ((stableQuotientFunctor U X).obj ⟨X₁, hX₁⟩)
          (((leftExtFunctorH S hX hUX).map hHom).app
            (op ((stableQuotientFunctor U X).obj ⟨X₁, hX₁⟩))
            ((leftExtObjEquiv hX hUX A
              ((stableQuotientFunctor U X).obj ⟨X₁, hX₁⟩)).symm δA)) =
          S.pushout hHom.hom δA := by
        rw [leftExtObjEquiv_map_app, AddEquiv.apply_symm_apply]
      have hr : leftExtObjEquiv hX hUX B ((stableQuotientFunctor U X).obj ⟨X₁, hX₁⟩)
          ((0 : (leftExtFunctorH S hX hUX).obj A ⟶ (leftExtFunctorH S hX hUX).obj B).app
            (op ((stableQuotientFunctor U X).obj ⟨X₁, hX₁⟩))
            ((leftExtObjEquiv hX hUX A
              ((stableQuotientFunctor U X).obj ⟨X₁, hX₁⟩)).symm δA)) = 0 := by
        rw [NatTrans.app_zero, AddCommGrpCat.zero_apply, map_zero]
      exact hl.symm.trans (h0.trans hr)
    have hpush_snd : S.pushout biprod.snd (S.pushout (biprod.lift hHom.hom i) δA) = 0 := by
      rw [← S.pushout_comp, biprod.lift_snd]
      exact (isInjective_iff_ext_eq_zero I).mp hI _
    have hpush0 : S.pushout (biprod.lift hHom.hom i) δA = 0 := by
      calc
        S.pushout (biprod.lift hHom.hom i) δA =
            S.pushout (𝟙 (B.obj ⊞ I)) (S.pushout (biprod.lift hHom.hom i) δA) :=
          (S.pushout_id _).symm
        _ = S.pushout (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr)
              (S.pushout (biprod.lift hHom.hom i) δA) := by rw [biprod.total]
        _ = S.pushout biprod.inl (S.pushout biprod.fst (S.pushout (biprod.lift hHom.hom i) δA)) +
              S.pushout biprod.inr
                (S.pushout biprod.snd (S.pushout (biprod.lift hHom.hom i) δA)) := by
            rw [S.pushout_add, S.pushout_comp, S.pushout_comp]
        _ = 0 := by rw [hpush_fst, hpush_snd, map_zero, map_zero, add_zero]
    obtain ⟨n, hn⟩ := (htri₂.pushout_x_eq_zero_iff δA).mp hpush0
    have h1n : S.pushout (𝟙 A.obj) δA = S.pullback n δ₂ := by
      rw [S.pushout_id]
      exact hn.symm
    obtain ⟨uv, huv, _⟩ := S.realization_mor hcoexA.isETriangle htri₂ h1n
    rw [(subcatProp X (leftAdmissibleSubcat S U X)).factorIdeal.quotientFunctor_map_eq_zero_iff]
    have hfac : hHom.hom = l ≫ (uv ≫ biprod.fst) := by
      calc
        hHom.hom = (𝟙 A.obj ≫ biprod.lift hHom.hom i) ≫ biprod.fst := by simp
        _ = (l ≫ uv) ≫ biprod.fst := by rw [← huv]
        _ = l ≫ (uv ≫ biprod.fst) := Category.assoc _ _ _
    have hcomp_eq : hHom = (ObjectProperty.homMk (l ≫ (uv ≫ biprod.fst)) : A ⟶ B) := by
      ext
      exact hfac
    rw [hcomp_eq]
    exact mem_subcatFactorIdeal_of_comp (le_leftAdmissibleSubcat S U X) hX₀ l (uv ≫ biprod.fst)

/-- **Theorem 3.3**: when `X` is selforthogonal, `U ≤ X` is strongly
contravariantly finite in `X`, and `C` has enough injective objects, the functor
`𝔽 : X^U_L / [X] ⥤ mod (X / [U])` is an equivalence of categories. -/
theorem isEquivalence_leftExtFunctorF {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts] [X.ContainsZero] [X.IsClosedUnderBinaryProducts]
    (hU : IsStronglyContravariantlyFiniteIn S U X)
    (hInj : HasEnoughInjectives S) :
    (leftExtFunctorF S hX hUX).IsEquivalence :=
  { essSurj := leftExtFunctorF_essSurj hX hUX hU
    full := leftExtFunctorF_full hX hUX
    faithful := leftExtFunctorF_faithful hX hUX hInj }

/-! ### Corollaries of Theorem 3.3 (`lines 629--657`) -/

/-- **Corollary 3.4 (`\label{Cor1}`, `[ZZ1, Theorem 3.4]`)**: taking `U = P(C)` when `(C, S)` has
enough projective and injective objects and `P(C) ≤ X`, `𝔽 : X^P_L / [X] ⥤ mod (X / [P])` is an
equivalence of categories. -/
theorem isEquivalence_leftExtFunctorF_projectiveSubcat {S : ExtriangulatedStructure.{w} C}
    {X : ObjectProperty C} (hX : IsSelforthogonal S X) (hPX : projectiveSubcat S ≤ X)
    [X.ContainsZero] [X.IsClosedUnderBinaryProducts]
    (hProj : HasEnoughProjectives S) (hInj : HasEnoughInjectives S) :
    (leftExtFunctorF S hX hPX).IsEquivalence :=
  isEquivalence_leftExtFunctorF hX hPX
    (isStronglyContravariantlyFiniteIn_projectiveSubcat hProj X) hInj

/-- **`[ZZ1, Remark 2.11]`**: when `X` is a cluster-tilting subcategory of `(C, S)`,
`X^P_L = C`. -/
theorem leftAdmissibleSubcat_eq_top_of_isClusterTilting {S : ExtriangulatedStructure.{w} C}
    {X : ObjectProperty C} (hCT : IsClusterTilting S X) :
    leftAdmissibleSubcat S (projectiveSubcat S) X = ⊤ := by
  ext A
  constructor
  · intro _
    trivial
  · intro _
    obtain ⟨X₀, X₁, x, y, δ, htri, hx⟩ := hCT.1.2 (A := A) trivial
    have hX₁ : X X₁ := by
      refine (hCT.2.1 X₁).mpr fun {X'} hX' ↦ S.isEOrthogonal_iff_forall_eq_zero.mpr fun θ ↦ ?_
      have hpull0 : S.pullback y θ = 0 :=
        ((hCT.2.1 X₀).mp hx.prop hX').eq_zero (S.pullback y θ)
      obtain ⟨f, rfl⟩ := (htri.pullback_y_eq_zero_iff θ).mp hpull0
      obtain ⟨g, rfl⟩ := hx.exists_comp_eq hX' f
      rw [S.pushout_comp, (htri.exists_x_comp_eq_iff x).mpr ⟨𝟙 _, Category.comp_id _⟩, map_zero]
    exact ⟨X₀, X₁, x, y, δ, hx.prop, hX₁, htri, fun {P} hP f ↦ hP htri f⟩

private lemma isSelforthogonal_of_isClusterTilting {S : ExtriangulatedStructure.{w} C}
    {X : ObjectProperty C} (hCT : IsClusterTilting S X) : IsSelforthogonal S X :=
  fun h₁ h₂ ↦ (hCT.2.1 _).mp h₁ h₂

private lemma projectiveSubcat_le_of_isClusterTilting {S : ExtriangulatedStructure.{w} C}
    {X : ObjectProperty C} (hCT : IsClusterTilting S X) : projectiveSubcat S ≤ X :=
  fun P hP ↦ (hCT.2.1 P).mpr fun {_} _ ↦ hP.isEOrthogonal _

private lemma isClosedUnderIsomorphisms_of_isClusterTilting {S : ExtriangulatedStructure.{w} C}
    {X : ObjectProperty C} (hCT : IsClusterTilting S X) : X.IsClosedUnderIsomorphisms where
  of_iso {A B} e hA :=
    (hCT.2.1 B).mpr fun {X₀} hX₀ ↦ S.isEOrthogonal_iff_forall_eq_zero.mpr fun δ ↦ by
      have h0 : S.pullback e.hom δ = 0 := ((hCT.2.1 A).mp hA hX₀).eq_zero _
      calc
        δ = S.pullback (𝟙 B) δ := (S.pullback_id δ).symm
        _ = S.pullback (e.inv ≫ e.hom) δ := by rw [e.inv_hom_id]
        _ = S.pullback e.inv (S.pullback e.hom δ) := S.pullback_comp _ _ _
        _ = 0 := by rw [h0, map_zero]

private lemma containsZero_of_isClusterTilting {S : ExtriangulatedStructure.{w} C}
    {X : ObjectProperty C} (hCT : IsClusterTilting S X) : X.ContainsZero :=
  ⟨0, isZero_zero C, (hCT.2.1 0).mpr fun {_} _ ↦ S.isEOrthogonal_of_isZero_left (isZero_zero C)⟩

private lemma isClosedUnderBinaryProducts_of_isClusterTilting
    {S : ExtriangulatedStructure.{w} C} {X : ObjectProperty C} (hCT : IsClusterTilting S X) :
    X.IsClosedUnderBinaryProducts := by
  have : X.IsClosedUnderIsomorphisms := isClosedUnderIsomorphisms_of_isClusterTilting hCT
  refine X.isClosedUnderBinaryProducts_of_prop_biprod fun {Y₁ Y₂} h₁ h₂ ↦ ?_
  refine (hCT.2.1 (Y₁ ⊞ Y₂)).mpr fun {X₀} hX₀ ↦ S.isEOrthogonal_iff_forall_eq_zero.mpr fun δ ↦ ?_
  have hfst0 : S.pullback biprod.inl δ = 0 := ((hCT.2.1 Y₁).mp h₁ hX₀).eq_zero _
  have hsnd0 : S.pullback biprod.inr δ = 0 := ((hCT.2.1 Y₂).mp h₂ hX₀).eq_zero _
  calc
    δ = S.pullback (𝟙 (Y₁ ⊞ Y₂)) δ := (S.pullback_id δ).symm
    _ = S.pullback (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) δ := by
        rw [biprod.total]
    _ = S.pullback biprod.fst (S.pullback biprod.inl δ) +
          S.pullback biprod.snd (S.pullback biprod.inr δ) := by
        rw [S.pullback_add, S.pullback_comp, S.pullback_comp]
    _ = 0 := by rw [hfst0, hsnd0, map_zero, map_zero, add_zero]

/-- **Corollary 3.5 (`lines 643--649`, `[ZZ1, Remark 2.11]`)**: when `(C, S)` has enough
projective and injective objects and `X` is a cluster-tilting subcategory of `C`, there is an
equivalence of categories `C / [X] ≌ mod (X / [P])`. -/
theorem isEquivalence_clusterTilting_quotient {S : ExtriangulatedStructure.{w} C}
    {X : ObjectProperty C} (hProj : HasEnoughProjectives S) (hInj : HasEnoughInjectives S)
    (hCT : IsClusterTilting S X) :
    Nonempty (quotientCat X ≌ modCat (stableQuotient (projectiveSubcat S) X)) := by
  have hSelf : IsSelforthogonal S X := isSelforthogonal_of_isClusterTilting hCT
  have hPX : projectiveSubcat S ≤ X := projectiveSubcat_le_of_isClusterTilting hCT
  have : X.IsClosedUnderIsomorphisms := isClosedUnderIsomorphisms_of_isClusterTilting hCT
  have : X.ContainsZero := containsZero_of_isClusterTilting hCT
  have : X.IsClosedUnderBinaryProducts := isClosedUnderBinaryProducts_of_isClusterTilting hCT
  have hTop := leftAdmissibleSubcat_eq_top_of_isClusterTilting hCT
  have hMem : ∀ A : C, leftAdmissibleSubcat S (projectiveSubcat S) X A := by
    intro A
    rw [hTop]
    trivial
  let L : C ⥤ (leftAdmissibleSubcat S (projectiveSubcat S) X).FullSubcategory :=
    { obj := fun A ↦ ⟨A, hMem A⟩
      map := fun f ↦ ObjectProperty.homMk f }
  have : L.Additive := ⟨fun {_ _ _ _} ↦ by ext; rfl⟩
  let toSub :
      quotientCat X ⥤ quotientCat (subcatProp X (leftAdmissibleSubcat S (projectiveSubcat S) X)) :=
    X.factorIdeal.lift
      (L ⋙ quotientFunctor (subcatProp X (leftAdmissibleSubcat S (projectiveSubcat S) X)))
      (fun A B f hf ↦ by
        rw [Functor.mem_kerIdeal_hom, Functor.comp_map,
          (subcatProp X _).factorIdeal.quotientFunctor_map_eq_zero_iff]
        rw [X.mem_factorIdeal_iff, X.factorsThrough_iff] at hf
        obtain ⟨X₀, hX₀, i, p, hip⟩ := hf
        have hcomp : L.map f = (ObjectProperty.homMk i : L.obj A ⟶ L.obj X₀) ≫
            (ObjectProperty.homMk p : L.obj X₀ ⟶ L.obj B) := by
          ext
          exact hip
        rw [hcomp]
        exact (subcatProp X _).comp_mem_factorIdeal (Z := L.obj X₀) hX₀ _ _)
  let fromSub :
      quotientCat (subcatProp X (leftAdmissibleSubcat S (projectiveSubcat S) X)) ⥤ quotientCat X :=
    (subcatProp X (leftAdmissibleSubcat S (projectiveSubcat S) X)).factorIdeal.lift
      ((leftAdmissibleSubcat S (projectiveSubcat S) X).ι ⋙ quotientFunctor X)
      (by
        rw [(subcatProp X _).factorIdeal_le_iff]
        intro A B M hM i p
        rw [Functor.mem_kerIdeal_hom, Functor.comp_map,
          X.factorIdeal.quotientFunctor_map_eq_zero_iff]
        exact X.comp_mem_factorIdeal hM i.hom p.hom)
  let eQuot :
      quotientCat X ≌ quotientCat (subcatProp X (leftAdmissibleSubcat S (projectiveSubcat S) X)) :=
    { functor := toSub
      inverse := fromSub
      unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {x y} fbar ↦ by
        obtain ⟨x₀⟩ := x
        obtain ⟨y₀⟩ := y
        obtain ⟨f, rfl⟩ := (quotientFunctor X).map_surjective fbar
        simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, Category.comp_id,
          Functor.id_map, Functor.comp_map, Category.id_comp, toSub, fromSub,
          CategoryTheory.Quotient.lift_map_functor_map]
        rfl)
      counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {x y} fbar ↦ by
        obtain ⟨x₀⟩ := x
        obtain ⟨y₀⟩ := y
        obtain ⟨f, rfl⟩ := (quotientFunctor _).map_surjective fbar
        simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, Category.comp_id,
          Functor.id_map, Functor.comp_map, Category.id_comp, toSub, fromSub,
          CategoryTheory.Quotient.lift_map_functor_map]
        rfl) }
  have : (leftExtFunctorF S hSelf hPX).IsEquivalence :=
    isEquivalence_leftExtFunctorF_projectiveSubcat hSelf hPX hProj hInj
  exact ⟨eQuot.trans (leftExtFunctorF S hSelf hPX).asEquivalence⟩

/-- **Corollary 3.6 (`lines 651--657`)**: when `X` is a strongly contravariantly finite
selforthogonal subcategory of `C`, `U ≤ X` is strongly contravariantly finite in `X`, and `(C, S)`
has enough injective objects, the quotient category `X^U_L / [X]` is abelian. -/
@[instance_reducible]
noncomputable def abelian_leftQuotient {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X)
    (hSCX : IsStronglyContravariantlyFinite S X)
    (hUX : U ≤ X) [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    [X.ContainsZero] [X.IsClosedUnderBinaryProducts]
    (hU : IsStronglyContravariantlyFiniteIn S U X)
    (hInj : HasEnoughInjectives S) :
    Abelian (quotientCat (subcatProp X (leftAdmissibleSubcat S U X))) := by
  have : (leftExtFunctorF S hX hUX).IsEquivalence :=
    isEquivalence_leftExtFunctorF hX hUX hU hInj
  have : Abelian (modCat (stableQuotient U X)) :=
    abelianModStableQuotient hUX hU hSCX
  have : HasFiniteProducts (quotientCat (subcatProp X (leftAdmissibleSubcat S U X))) :=
    ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (leftExtFunctorF S hX hUX)⟩
  exact abelianOfEquivalence (leftExtFunctorF S hX hUX)

end

end Papers.arxiv_2408_14098
