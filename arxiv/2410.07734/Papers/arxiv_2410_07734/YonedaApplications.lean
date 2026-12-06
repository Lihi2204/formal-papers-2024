module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fethi Kadhi, "Optimisation Abstraite",
   arXiv:2410.07734, https://arxiv.org/abs/2410.07734. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.RestrictedYoneda
public import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.CategoryTheory.Functor.KanExtension.Yoneda
import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Pointwiseness Criterion, Yoneda/coYoneda, Density, and Nerve--Realization

Formalization of Section 3, part 2 (Definition 4, Theorem 2, Example 6, Corollary 2,
Theorem 3, and Exercise 1) of Fethi Kadhi, *Optimisation Abstraite* (`arXiv:2410.07734v1`).

## Main declarations

* `Papers.arxiv_2410_07734.isPointwiseRightKanExtension_iff_forall_coyoneda`,
  `Papers.arxiv_2410_07734.isPointwiseLeftKanExtension_iff_forall_yoneda`: Definition 4 and
  Theorem 2 (pointwiseness criterion: a right Kan extension is pointwise iff it is preserved by
  all covariant representables $H^c = C(c, -)$, and dually for left Kan extensions and
  contravariant representables $H_c = C(-, c)$).
* `Papers.arxiv_2410_07734.isPointwiseRightKanExtensionId`,
  `Papers.arxiv_2410_07734.yonedaEquivFromPointwiseRightKan`,
  `Papers.arxiv_2410_07734.isPointwiseLeftKanExtensionId`: Example 6 (recovering the Yoneda
  and coYoneda lemmas from $\mathrm{Ran}_{1_A}(X) \cong X$ and $\mathrm{Lan}_{1_A}(X) \cong X$).
* `Papers.arxiv_2410_07734.isIso_counit_of_isPointwiseRightKanExtension_of_fullyFaithful`,
  `Papers.arxiv_2410_07734.isIso_unit_of_isPointwiseLeftKanExtension_of_fullyFaithful`:
  Corollary 2 ($\mathrm{Ran}_K(X) \circ K \cong X$ and $\mathrm{Lan}_K(X) \circ K \cong X$
  when $K$ is full and faithful and the extension is pointwise).
* `Papers.arxiv_2410_07734.lanYonedaSelfIsoId`: Theorem 3, showing that for any small
  category $C$, $\mathrm{Lan}_y(y) \cong 1_{\mathbf{Set}^{C^{\mathrm{op}}}}$.
* `Papers.arxiv_2410_07734.hasLeftKanExtension_yoneda`,
  `Papers.arxiv_2410_07734.rightAdjointOfLanYonedaIsoRestrictedYoneda`,
  `Papers.arxiv_2410_07734.lanYonedaAdjunctionRestrictedYoneda`: Exercise 1 (existence of
  $\mathrm{Lan}_y(F)$ for small $C$ and cocomplete locally small $E$, uniqueness of its right
  adjoint $R_e(c) \cong E(F(c), e)$, and the nerve--realization adjunction
  $\mathrm{Lan}_y(F) \dashv \mathrm{restrictedYoneda}(F)$).

## Source correspondence

* `main.tex` (`arXiv:2410.07734v1`, Section 3, lines 851--987).
-/

public section

namespace Papers.arxiv_2410_07734

open CategoryTheory CategoryTheory.Limits Opposite

section PointwisenessCriterion

universe v v₁ u₁ u₂ u₃

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v} B]
  {C : Type u₃} [Category.{v} C]

/-- Theorem 2(1): a right extension `E : Functor.RightExtension K X` is pointwise
(`E.coneAt b` is a limit cone for every `b : B`) if and only if for every `c : C`, the
covariant representable functor `H^c = coyoneda.obj (op c)` sends `E` to a right Kan
extension of `X ⋙ coyoneda.obj (op c)` along `K`. -/
theorem isPointwiseRightKanExtension_iff_forall_coyoneda
    {K : A ⥤ B} {X : A ⥤ C} (E : Functor.RightExtension K X) :
    Nonempty E.IsPointwiseRightKanExtension ↔
      ∀ c : C, (E.left ⋙ coyoneda.obj (op c)).IsRightKanExtension
        ((Functor.associator K E.left (coyoneda.obj (op c))).inv ≫
          Functor.whiskerRight E.hom (coyoneda.obj (op c))) := by
  constructor
  · rintro ⟨hE⟩ c
    have : (coyoneda.obj (op c)).PreservesPointwiseRightKanExtension X K := fun b ↦
      (coyoneda.obj (op c)).preservesPointwiseRightKanExtensionAtOfPreservesLimit X K b
    exact (hE.postcompose (coyoneda.obj (op c))).isRightKanExtension
  · intro hRep
    refine ⟨fun b ↦ ?_⟩
    let coconeOf (s : Cone (StructuredArrow.proj b K ⋙ X)) :
        K.RightExtension (X ⋙ coyoneda.obj (op s.pt)) :=
      Functor.RightExtension.mk (coyoneda.obj (op b))
        { app := fun a ↦ TypeCat.ofHom fun f ↦ s.π.app (StructuredArrow.mk f)
          naturality := fun a₁ a₂ g ↦ by
            ext f
            dsimp [coyoneda]
            let φ : StructuredArrow.mk f ⟶ StructuredArrow.mk (f ≫ K.map g) :=
              StructuredArrow.homMk g
            have hw := s.w φ
            dsimp [φ] at hw
            exact hw.symm }
    let liftOf (s : Cone (StructuredArrow.proj b K ⋙ X))
        (h : (E.left ⋙ coyoneda.obj (op s.pt)).IsRightKanExtension
          ((Functor.associator K E.left (coyoneda.obj (op s.pt))).inv ≫
            Functor.whiskerRight E.hom (coyoneda.obj (op s.pt)))) :
        coyoneda.obj (op b) ⟶ E.left ⋙ coyoneda.obj (op s.pt) :=
      (E.left ⋙ coyoneda.obj (op s.pt)).liftOfIsRightKanExtension
        ((Functor.associator K E.left (coyoneda.obj (op s.pt))).inv ≫
          Functor.whiskerRight E.hom (coyoneda.obj (op s.pt)))
        (coconeOf s).left (coconeOf s).hom
    refine IsLimit.mk
      (fun s ↦ coyonedaEquiv (liftOf s (hRep s.pt)))
      (fun s g ↦ by
        have : (E.left ⋙ coyoneda.obj (op s.pt)).IsRightKanExtension
            ((Functor.associator K E.left (coyoneda.obj (op s.pt))).inv ≫
              Functor.whiskerRight E.hom (coyoneda.obj (op s.pt))) := hRep s.pt
        have hfac := ConcreteCategory.congr_hom
          ((E.left ⋙ coyoneda.obj (op s.pt)).liftOfIsRightKanExtension_fac_app
            ((Functor.associator K E.left (coyoneda.obj (op s.pt))).inv ≫
              Functor.whiskerRight E.hom (coyoneda.obj (op s.pt)))
            (coconeOf s).left (coconeOf s).hom g.right)
          g.hom
        have hnat := ConcreteCategory.congr_hom ((liftOf s (hRep s.pt)).naturality g.hom) (𝟙 b)
        dsimp [liftOf, coconeOf, coyoneda, coyonedaEquiv, Functor.RightExtension.coneAt]
          at hfac hnat ⊢
        rw [← Category.assoc, ← hnat, Category.id_comp, hfac]
        cases g
        rfl)
      (fun s m hm ↦ by
        have : (E.left ⋙ coyoneda.obj (op s.pt)).IsRightKanExtension
            ((Functor.associator K E.left (coyoneda.obj (op s.pt))).inv ≫
              Functor.whiskerRight E.hom (coyoneda.obj (op s.pt))) := hRep s.pt
        suffices hmEq : coyonedaEquiv.symm m = liftOf s (hRep s.pt) from
          (Equiv.symm_apply_eq coyonedaEquiv).mp hmEq
        apply (E.left ⋙ coyoneda.obj (op s.pt)).hom_ext_of_isRightKanExtension
          ((Functor.associator K E.left (coyoneda.obj (op s.pt))).inv ≫
            Functor.whiskerRight E.hom (coyoneda.obj (op s.pt)))
        ext a f
        have h1 := ConcreteCategory.congr_hom
          ((E.left ⋙ coyoneda.obj (op s.pt)).liftOfIsRightKanExtension_fac_app
            ((Functor.associator K E.left (coyoneda.obj (op s.pt))).inv ≫
              Functor.whiskerRight E.hom (coyoneda.obj (op s.pt)))
            (coconeOf s).left (coconeOf s).hom a)
          f
        have hm' := hm (StructuredArrow.mk f)
        dsimp [liftOf, coconeOf, coyoneda, coyonedaEquiv, Functor.RightExtension.coneAt]
          at h1 hm' ⊢
        simpa [Category.id_comp] using hm'.trans h1.symm)

/-- Theorem 2(2): a left extension `E : Functor.LeftExtension K X` is pointwise
(`E.coconeAt b` is a colimit cocone for every `b : B`) if and only if for every `c : C`, the
contravariant representable functor `H_c = (yoneda.obj c).rightOp : C ⥤ (Type v)ᵒᵖ` sends `E`
to a left Kan extension of `X ⋙ (yoneda.obj c).rightOp` along `K`. -/
theorem isPointwiseLeftKanExtension_iff_forall_yoneda
    {K : A ⥤ B} {X : A ⥤ C} (E : Functor.LeftExtension K X) :
    Nonempty E.IsPointwiseLeftKanExtension ↔
      ∀ c : C, (E.right ⋙ (yoneda.obj c).rightOp).IsLeftKanExtension
        (Functor.whiskerRight E.hom (yoneda.obj c).rightOp ≫
          (Functor.associator K E.right (yoneda.obj c).rightOp).hom) := by
  constructor
  · rintro ⟨hE⟩ c
    have : ∀ b : B, PreservesColimit (CostructuredArrow.proj K b ⋙ X) (yoneda.obj c).rightOp :=
      fun b ↦ ⟨fun {d} hd ↦
        let hl := (PreservesLimit.preserves (F := yoneda.obj c) hd.op).some
        let coneS (s : Cocone ((CostructuredArrow.proj K b ⋙ X) ⋙ (yoneda.obj c).rightOp)) :
            Cone ((CostructuredArrow.proj K b ⋙ X).op ⋙ yoneda.obj c) :=
          { pt := s.pt.unop
            π :=
              { app := fun j ↦ (s.ι.app j.unop).unop
                naturality := fun i j f ↦ by
                  have hw := congr_arg Quiver.Hom.unop (s.w f.unop)
                  dsimp at hw ⊢
                  simpa using hw.symm } }
        ⟨IsColimit.mk
          (fun s ↦ (hl.lift (coneS s)).op)
          (fun s j ↦ Quiver.Hom.unop_inj (hl.fac (coneS s) (op j)))
          (fun s m hm ↦ Quiver.Hom.unop_inj
            (hl.uniq (coneS s) m.unop fun j ↦ Quiver.Hom.op_inj (hm j.unop)))⟩⟩
    have : (yoneda.obj c).rightOp.PreservesPointwiseLeftKanExtension X K := fun b ↦
      (yoneda.obj c).rightOp.preservesPointwiseLeftKanExtensionAtOfPreservesColimit X K b
    exact (hE.postcompose (yoneda.obj c).rightOp).isLeftKanExtension
  · intro hRep
    refine ⟨fun b ↦ ?_⟩
    let extOf (s : Cocone (CostructuredArrow.proj K b ⋙ X)) :
        K.LeftExtension (X ⋙ (yoneda.obj s.pt).rightOp) :=
      Functor.LeftExtension.mk (yoneda.obj b).rightOp
        { app := fun a ↦ Quiver.Hom.op (TypeCat.ofHom fun f ↦
            s.ι.app (CostructuredArrow.mk f))
          naturality := fun a₁ a₂ g ↦ by
            apply Quiver.Hom.unop_inj
            ext f
            dsimp [yoneda]
            let φ : CostructuredArrow.mk (K.map g ≫ f) ⟶ CostructuredArrow.mk f :=
              CostructuredArrow.homMk g
            have hw := s.w φ
            dsimp [φ] at hw
            exact hw }
    let descOf (s : Cocone (CostructuredArrow.proj K b ⋙ X))
        (h : (E.right ⋙ (yoneda.obj s.pt).rightOp).IsLeftKanExtension
          (Functor.whiskerRight E.hom (yoneda.obj s.pt).rightOp ≫
            (Functor.associator K E.right (yoneda.obj s.pt).rightOp).hom)) :
        E.right ⋙ (yoneda.obj s.pt).rightOp ⟶ (yoneda.obj b).rightOp :=
      (E.right ⋙ (yoneda.obj s.pt).rightOp).descOfIsLeftKanExtension
        (Functor.whiskerRight E.hom (yoneda.obj s.pt).rightOp ≫
          (Functor.associator K E.right (yoneda.obj s.pt).rightOp).hom)
        (extOf s).right (extOf s).hom
    refine IsColimit.mk
      (fun s ↦ ConcreteCategory.hom ((descOf s (hRep s.pt)).app b).unop (𝟙 b))
      (fun s g ↦ by
        have : (E.right ⋙ (yoneda.obj s.pt).rightOp).IsLeftKanExtension
            (Functor.whiskerRight E.hom (yoneda.obj s.pt).rightOp ≫
              (Functor.associator K E.right (yoneda.obj s.pt).rightOp).hom) := hRep s.pt
        have hfac := congr_arg Quiver.Hom.unop
          ((E.right ⋙ (yoneda.obj s.pt).rightOp).descOfIsLeftKanExtension_fac_app
            (Functor.whiskerRight E.hom (yoneda.obj s.pt).rightOp ≫
              (Functor.associator K E.right (yoneda.obj s.pt).rightOp).hom)
            (extOf s).right (extOf s).hom g.left)
        have hfac' := ConcreteCategory.congr_hom hfac g.hom
        have hnat := ConcreteCategory.congr_hom
          (congr_arg Quiver.Hom.unop ((descOf s (hRep s.pt)).naturality g.hom)) (𝟙 b)
        dsimp [descOf, extOf, yoneda, Functor.LeftExtension.coconeAt] at hfac' hnat ⊢
        rw [Category.assoc, hnat, Category.comp_id, hfac']
        cases g
        rfl)
      (fun s m hm ↦ by
        have : (E.right ⋙ (yoneda.obj s.pt).rightOp).IsLeftKanExtension
            (Functor.whiskerRight E.hom (yoneda.obj s.pt).rightOp ≫
              (Functor.associator K E.right (yoneda.obj s.pt).rightOp).hom) := hRep s.pt
        let αm : E.right ⋙ (yoneda.obj s.pt).rightOp ⟶ (yoneda.obj b).rightOp :=
          { app := fun x ↦ Quiver.Hom.op (TypeCat.ofHom fun h ↦ E.right.map h ≫ m)
            naturality := fun x y f ↦ by
              apply Quiver.Hom.unop_inj
              ext h
              dsimp [yoneda]
              simp [← Category.assoc] }
        have hNat : αm = descOf s (hRep s.pt) := by
          apply (E.right ⋙ (yoneda.obj s.pt).rightOp).hom_ext_of_isLeftKanExtension
            (Functor.whiskerRight E.hom (yoneda.obj s.pt).rightOp ≫
              (Functor.associator K E.right (yoneda.obj s.pt).rightOp).hom)
          ext a f
          have h1 := congr_arg Quiver.Hom.unop
            ((E.right ⋙ (yoneda.obj s.pt).rightOp).descOfIsLeftKanExtension_fac_app
              (Functor.whiskerRight E.hom (yoneda.obj s.pt).rightOp ≫
                (Functor.associator K E.right (yoneda.obj s.pt).rightOp).hom)
              (extOf s).right (extOf s).hom a)
          have h1' := ConcreteCategory.congr_hom h1 f
          have hm' := hm (CostructuredArrow.mk f)
          dsimp [αm, descOf, extOf, yoneda, Functor.LeftExtension.coconeAt] at h1' hm' ⊢
          simpa [Category.comp_id] using hm'.trans h1'.symm
        have hcomp := congr_arg Quiver.Hom.unop (NatTrans.congr_app hNat b)
        have happ := ConcreteCategory.congr_hom hcomp (𝟙 b)
        dsimp [αm, yoneda] at happ ⊢
        simpa [Category.id_comp] using happ)

end PointwisenessCriterion

section YonedaAndFullyFaithfulApplications

universe v

/-- Example 6 (right extension along identity): `Ran_{1_A}(X) ≅ X` is pointwise, so
`X.obj a ≅ limit (StructuredArrow.proj a (𝟭 A) ⋙ X)` for every `a : A`. -/
noncomputable def isPointwiseRightKanExtensionId
    {A : Type*} [Category* A] {C : Type*} [Category* C] (X : A ⥤ C) :
    (Functor.RightExtension.mk X X.leftUnitor.hom).IsPointwiseRightKanExtension := fun a ↦
  IsLimit.mk
    (fun s ↦ s.π.app (StructuredArrow.mk (𝟙 a)))
    (fun s g ↦ by
      let φ : StructuredArrow.mk (𝟙 a) ⟶ g :=
        StructuredArrow.homMk g.hom (by simp)
      have hw := s.w φ
      dsimp [φ, Functor.RightExtension.coneAt] at hw ⊢
      simpa using hw)
    (fun s m hm ↦ by
      have h := hm (StructuredArrow.mk (𝟙 a))
      dsimp [Functor.RightExtension.coneAt] at h
      simpa using h)

/-- Example 6 (Yoneda lemma from `Ran_{1_A}(X) ≅ X`): for `X : A ⥤ Type v` on a locally small
category `A`, `X.obj a ≃ (coyoneda.obj (op a) ⟶ X)`, derived directly from the pointwise right
Kan extension limit cone `isPointwiseRightKanExtensionId X a`. -/
noncomputable def yonedaEquivFromPointwiseRightKan
    {A : Type*} [Category.{v} A] (X : A ⥤ Type v) (a : A) :
    X.obj a ≃ (coyoneda.obj (op a) ⟶ X) :=
  let E : Functor.RightExtension (𝟭 A) X := Functor.RightExtension.mk X X.leftUnitor.hom
  let hlim : IsLimit (E.coneAt a) := isPointwiseRightKanExtensionId X a
  let coneOf (α : coyoneda.obj (op a) ⟶ X) : Cone (StructuredArrow.proj a (𝟭 A) ⋙ X) :=
    { pt := PUnit.{v + 1}
      π :=
        { app := fun g ↦ TypeCat.ofHom fun _ ↦ α.app g.right g.hom
          naturality := fun g₁ g₂ φ ↦ by
            simp only [Functor.const_obj_map]
            ext ⟨⟩
            have hnat := ConcreteCategory.congr_hom (α.naturality φ.right) g₁.hom
            have hw : g₁.hom ≫ φ.right = g₂.hom := by
              simpa using StructuredArrow.w φ
            dsimp [coyoneda] at hnat ⊢
            rw [← hw, hnat] } }
  let toNat (x : X.obj a) : coyoneda.obj (op a) ⟶ X :=
    { app := fun b ↦ TypeCat.ofHom fun f ↦ (E.coneAt a).π.app (StructuredArrow.mk f) x
      naturality := fun b₁ b₂ h ↦ by
        ext f
        let g₁ : StructuredArrow a (𝟭 A) := StructuredArrow.mk f
        let g₂ : StructuredArrow a (𝟭 A) := StructuredArrow.mk (f ≫ h)
        let φ : g₁ ⟶ g₂ := StructuredArrow.homMk h rfl
        have hw := ConcreteCategory.congr_hom ((E.coneAt a).w φ) x
        dsimp [g₁, g₂, φ, coyoneda] at hw ⊢
        exact hw.symm }
  { toFun := toNat
    invFun := fun α ↦ hlim.lift (coneOf α) PUnit.unit
    left_inv := fun x ↦ by
      let m : (coneOf (toNat x)).pt ⟶ (E.coneAt a).pt := TypeCat.ofHom fun _ ↦ x
      have huniq : m = hlim.lift (coneOf (toNat x)) := by
        apply hlim.uniq (coneOf (toNat x))
        intro g
        ext ⟨⟩
        rcases g with ⟨⟨⟨⟩⟩, b, f⟩
        dsimp [m, coneOf, toNat]
      exact ConcreteCategory.congr_hom huniq.symm PUnit.unit
    right_inv := fun α ↦ by
      ext b f
      exact ConcreteCategory.congr_hom (hlim.fac (coneOf α) (StructuredArrow.mk f)) PUnit.unit }

/-- Example 6 (left extension along identity / coYoneda): `Lan_{1_A}(X) ≅ X` is pointwise, so
`X.obj a ≅ colimit (CostructuredArrow.proj (𝟭 A) a ⋙ X)` for every `a : A`. -/
noncomputable def isPointwiseLeftKanExtensionId
    {A : Type*} [Category* A] {C : Type*} [Category* C] (X : A ⥤ C) :
    (Functor.LeftExtension.mk X X.leftUnitor.inv).IsPointwiseLeftKanExtension := fun a ↦
  IsColimit.mk
    (fun s ↦ s.ι.app (CostructuredArrow.mk (𝟙 a)))
    (fun s g ↦ by
      let φ : g ⟶ CostructuredArrow.mk (𝟙 a) :=
        CostructuredArrow.homMk g.hom (by simp)
      have hw := s.w φ
      dsimp [φ, Functor.LeftExtension.coconeAt] at hw ⊢
      simpa using hw)
    (fun s m hm ↦ by
      have h := hm (CostructuredArrow.mk (𝟙 a))
      dsimp [Functor.LeftExtension.coconeAt] at h
      simpa using h)

/-- Corollary 2 (right Kan extension along a fully faithful functor): if `K : A ⥤ B` is full
and faithful and `E : Functor.RightExtension K X` is a pointwise right Kan extension, then
`E.hom : K ⋙ E.left ⟶ X` is a natural isomorphism (`K ⋙ Ran_K(X) ≅ X`). -/
lemma isIso_counit_of_isPointwiseRightKanExtension_of_fullyFaithful
    {A : Type*} [Category* A] {B : Type*} [Category* B] {C : Type*} [Category* C]
    {K : A ⥤ B} {X : A ⥤ C} (E : Functor.RightExtension K X)
    (hE : E.IsPointwiseRightKanExtension) [K.Full] [K.Faithful] :
    IsIso E.hom :=
  hE.isIso_hom

/-- Corollary 2 (left Kan extension along a fully faithful functor): if `K : A ⥤ B` is full
and faithful and `E : Functor.LeftExtension K X` is a pointwise left Kan extension, then
`E.hom : X ⟶ K ⋙ E.right` is a natural isomorphism (`X ≅ K ⋙ Lan_K(X)`). -/
lemma isIso_unit_of_isPointwiseLeftKanExtension_of_fullyFaithful
    {A : Type*} [Category* A] {B : Type*} [Category* B] {C : Type*} [Category* C]
    {K : A ⥤ B} {X : A ⥤ C} (E : Functor.LeftExtension K X)
    (hE : E.IsPointwiseLeftKanExtension) [K.Full] [K.Faithful] :
    IsIso E.hom :=
  hE.isIso_hom

end YonedaAndFullyFaithfulApplications

section DensityAndNerveRealization

universe v u

/-- Theorem 3: for any small category `C`, the left Kan extension of the Yoneda embedding
`yoneda : C ⥤ Cᵒᵖ ⥤ Type v` along itself is naturally isomorphic to the identity functor
`𝟭 (Cᵒᵖ ⥤ Type v)`. -/
noncomputable def lanYonedaSelfIsoId (C : Type v) [SmallCategory C] :
    (yoneda (C := C)).leftKanExtension yoneda ≅ 𝟭 (Cᵒᵖ ⥤ Type v) :=
  Functor.IsDense.leftKanExtensionIso yoneda

/-- Exercise 1(1): for any functor `F : C ⥤ E` from a small category `C` to a locally small
cocomplete category `E`, `F` admits a left Kan extension along `yoneda : C ⥤ Cᵒᵖ ⥤ Type v`. -/
theorem hasLeftKanExtension_yoneda {C : Type v} [SmallCategory C]
    {E : Type u} [Category.{v} E] [HasColimitsOfSize.{v, v} E] (F : C ⥤ E) :
    (yoneda (C := C)).HasLeftKanExtension F :=
  inferInstance

/-- Exercise 1(3): the restricted Yoneda (nerve) functor `Presheaf.restrictedYoneda F` is right
adjoint to the Yoneda extension `Lan_y(F) = (yoneda (C := C)).leftKanExtension F`. -/
noncomputable def lanYonedaAdjunctionRestrictedYoneda {C : Type v} [SmallCategory C]
    {E : Type u} [Category.{v} E] [HasColimitsOfSize.{v, v} E] (F : C ⥤ E) :
    (yoneda (C := C)).leftKanExtension F ⊣ Presheaf.restrictedYoneda F :=
  let α : F ⟶ shrinkYoneda.{v} ⋙ (yoneda (C := C)).leftKanExtension F :=
    (yoneda (C := C)).leftKanExtensionUnit F ≫
      Functor.whiskerRight shrinkYonedaIsoYoneda.inv _
  (Presheaf.restrictedShrinkYonedaAdjunction.{v} α).ofNatIsoRight
    (Presheaf.restrictedYonedaIso F).symm

/-- Exercise 1(2): if `Lan_y(F) ⊣ R`, then for every `e : E` and `c : Cᵒᵖ`,
`(R.obj e).obj c` is naturally isomorphic to `(F.obj c.unop ⟶ e)`, i.e.,
`R ≅ Presheaf.restrictedYoneda F`. -/
noncomputable def rightAdjointOfLanYonedaIsoRestrictedYoneda {C : Type v} [SmallCategory C]
    {E : Type u} [Category.{v} E] [HasColimitsOfSize.{v, v} E] (F : C ⥤ E)
    (R : E ⥤ Cᵒᵖ ⥤ Type v) (adj : (yoneda (C := C)).leftKanExtension F ⊣ R) :
    R ≅ Presheaf.restrictedYoneda F :=
  adj.rightAdjointUniq (lanYonedaAdjunctionRestrictedYoneda F)

end DensityAndNerveRealization

end Papers.arxiv_2410_07734
