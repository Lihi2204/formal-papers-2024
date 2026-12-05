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

public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Papers.arxiv_2412_20286.SmallSets

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Products
import Papers.arxiv_2412_20286.HowlettSchumacher
import Papers.arxiv_2412_20286.KanColimits

/-!
# Algebraic Functors, Left Kan Extension Adjoints, and Shift-by-One Functors

Formalizes Section 4.2 (the finitary algebraic functors Corollary 4.5 and the shift-by-one
Remark 4.6, `Volger_March_2026.tex`, lines 799–807) of Matías Menni and Walter Tholen,
*Revisiting Hugo Volger's paper Über die Existenz der freien Algebren* (`arXiv:2412.20286v2`),
using standard Lean axioms: the finitary product bridge
(`preservesCardProducts_aleph0_iff_preservesFiniteProducts`), left Kan extension adjoint to
algebraic restriction (`algLanAdjunction`), and the shift-by-one remark with Marmolejo's shift
isomorphisms `marmolejoShiftTrivialIso` (`(X_+)_1 ≅ X ⊕ PUnit`) and `marmolejoShiftTrivialAlgIso`
(`X_+ ≅ X + 1` in `Alg (S_{ℵ₀}ᵒᵖ)`).

## Source correspondence

- `Volger_March_2026.tex`, lines 799–801 (Section 4.2, Corollary 4.5):
  `preservesCardProducts_aleph0_iff_preservesFiniteProducts`, `prodFunctorTypeAdjunction`,
  `instPreservesColimitsOfSizeProdFunctorType`, `hasFiniteProducts_of_algebraicTheory`,
  `preservesFiniteProducts_of_theoryHom`, `preservesFiniteProducts_of_theoryHom_eq`,
  `algRestrictFunctor`, `algRestrictFunctorOfEq`, `algLanFunctor`, `algLanAdjunction`,
  `algLanAdjunctionOfEq`, `algLanFunctorType`, `algLanAdjunctionType`,
  `algLanAdjunctionTypeOfEq`.
- `Volger_March_2026.tex`, lines 803–807 (Section 4.2, Remark 4.6):
  `shiftByOneFunctor`, `shiftByOneFunctor_not_preservesTerminal_trivial`,
  `shiftByOneFunctor_not_preservesFiniteProducts_trivial`, `shiftAlg`,
  `marmolejoShiftTrivialIso`, `marmolejoShiftTrivialAlgIso`.
-/

public section

namespace Papers.arxiv_2412_20286

open CategoryTheory Category Limits Opposite ConcreteCategory Functor
open scoped Cardinal

section FinitaryBridge

universe w u₁ u₂ u₃ v₁ v₂ v₃

/-- Preservation of `< ℵ₀`-indexed products is equivalent to `Limits.PreservesFiniteProducts`. -/
theorem preservesCardProducts_aleph0_iff_preservesFiniteProducts
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    PreservesCardProducts F (ℵ₀ : Cardinal.{w}) ↔ Limits.PreservesFiniteProducts F := by
  rw [preservesCardProducts_iff]
  refine ⟨fun h ↦ ⟨fun n ↦ ?_⟩, fun _ I hI ↦ ?_⟩
  · have := h (ULift.{w} (Fin n)) (by simp)
    exact Limits.preservesLimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{w, 0}) F
  · have : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI; infer_instance

/-- Left-product adjunction `(C ⨯ -) ⊣ coyoneda.obj (op C)` in `Type w`. -/
noncomputable def prodFunctorTypeAdjunction (C : Type w) :
    Limits.prod.functor.obj C ⊣ coyoneda.obj (op C) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun f ↦ ↾fun x ↦ ↾fun c ↦ f ((Types.binaryProductIso C X).inv (c, x))
          invFun := fun g ↦ ↾fun p ↦
            let cx := (Types.binaryProductIso C X).hom p
            let h : C ⟶ Y := g cx.2; h cx.1
          left_inv := fun f ↦ by
            apply ConcreteCategory.hom_ext; intro p; dsimp; rw [Prod.mk.eta]
            have h := ConcreteCategory.congr_hom (Types.binaryProductIso C X).hom_inv_id p
            simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h; rw [h]
          right_inv := fun g ↦ by
            apply ConcreteCategory.hom_ext; intro x
            apply ConcreteCategory.hom_ext; intro c; simp }
      homEquiv_naturality_left_symm := fun {X X' Y} f g ↦ by
        apply ConcreteCategory.hom_ext; intro p; dsimp
        have hfst : ((Types.binaryProductIso C X').hom (Limits.prod.map (𝟙 C) f p)).1 =
            ((Types.binaryProductIso C X).hom p).1 := by
          have h1 := ConcreteCategory.congr_hom
            (Types.binaryProductIso_hom_comp_fst C X') (Limits.prod.map (𝟙 C) f p)
          have h2 := ConcreteCategory.congr_hom (Types.binaryProductIso_hom_comp_fst C X) p
          have h3 := ConcreteCategory.congr_hom (Limits.prod.map_fst (𝟙 C) f) p
          dsimp at h1 h2 h3; exact h1.trans (h3.trans h2.symm)
        have hsnd : ((Types.binaryProductIso C X').hom (Limits.prod.map (𝟙 C) f p)).2 =
            f ((Types.binaryProductIso C X).hom p).2 := by
          have h1 := ConcreteCategory.congr_hom
            (Types.binaryProductIso_hom_comp_snd C X') (Limits.prod.map (𝟙 C) f p)
          have h2 := ConcreteCategory.congr_hom (Types.binaryProductIso_hom_comp_snd C X) p
          have h3 := ConcreteCategory.congr_hom (Limits.prod.map_snd (𝟙 C) f) p
          dsimp at h1 h2 h3; exact h1.trans (h3.trans (congrArg f h2.symm))
        simp [hfst, hsnd]
      homEquiv_naturality_right := fun {X Y Y'} f g ↦ by
        apply ConcreteCategory.hom_ext; intro x; apply ConcreteCategory.hom_ext; intro c; rfl }

/-- In `Type w`, `C ⨯ (-)` preserves all `w`-small colimits since it is left adjoint to
`coyoneda.obj (op C)`. -/
scoped instance instPreservesColimitsOfSizeProdFunctorType (C : Type w) :
    Limits.PreservesColimitsOfSize.{w, w} (Limits.prod.functor.obj C) :=
  (prodFunctorTypeAdjunction C).leftAdjoint_preservesColimits

/-- Any algebraic theory `A : AlgebraicTheory r` for a regular cardinal `r` admits all finite
products. -/
theorem hasFiniteProducts_of_algebraicTheory {r : Cardinal.{w}} (hr : r.IsRegular)
    (A : AlgebraicTheory r) : Limits.HasFiniteProducts A.Cat where
  out n := by
    have hlt : #(ULift.{w} (Fin n)) < r := by simpa using hr.nat_lt n
    have := hasProductsOfShape_of_algebraicTheory hr A (ULift.{w} (Fin n)) hlt
    exact Limits.hasLimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{w, 0})

end FinitaryBridge

section AlgebraicFunctorsCorollary

universe w u₃ v₃

/-- Any morphism of finitary algebraic theories `J : B.Cat ⥤ A.Cat` satisfying
`B.functor ⋙ J ≅ A.functor` preserves finite products (`Volger_March_2026.tex`, lines 799–801). -/
theorem preservesFiniteProducts_of_theoryHom {A B : AlgebraicTheory (ℵ₀ : Cardinal.{w})}
    (J : B.Cat ⥤ A.Cat) (hJ : B.functor ⋙ J ≅ A.functor) :
    Limits.PreservesFiniteProducts J where
  preserves n :=
    { preservesLimit := fun {K} ↦ by
        have := hasProductsOfShape_smallSetsSkeletonOp (ℵ₀ : Cardinal.{w})
          Cardinal.isRegular_aleph0 (ULift.{w} (Fin n)) (by simp)
        have : Limits.HasLimitsOfShape (Discrete (Fin n))
            (SmallSetsSkeleton (ℵ₀ : Cardinal.{w}))ᵒᵖ :=
          Limits.hasLimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{w, 0})
        have := (preservesCardProducts_aleph0_iff_preservesFiniteProducts B.functor).mp
          B.preserves_products
        have := (preservesCardProducts_aleph0_iff_preservesFiniteProducts A.functor).mp
          A.preserves_products
        have : Limits.PreservesLimitsOfShape (Discrete (Fin n)) (B.functor ⋙ J) :=
          Limits.preservesLimitsOfShape_of_natIso hJ.symm
        let K₀ : Discrete (Fin n) ⥤ (SmallSetsSkeleton (ℵ₀ : Cardinal.{w}))ᵒᵖ :=
          Discrete.functor fun i ↦ Classical.choose (B.bijective_obj.surjective (K.obj ⟨i⟩))
        let hIso : K₀ ⋙ B.functor ≅ K := Discrete.natIso fun ⟨i⟩ ↦
          eqToIso (Classical.choose_spec (B.bijective_obj.surjective (K.obj ⟨i⟩)))
        have hc₁ : IsLimit (B.functor.mapCone (limit.cone K₀)) :=
          isLimitOfPreserves B.functor (limit.isLimit K₀)
        have hc₂ : IsLimit (J.mapCone (B.functor.mapCone (limit.cone K₀))) :=
          IsLimit.ofIsoLimit (isLimitOfPreserves (B.functor ⋙ J) (limit.isLimit K₀))
            (Cone.ext (Iso.refl _) fun _ ↦ by simp)
        have := preservesLimit_of_preserves_limit_cone hc₁ hc₂
        exact Limits.preservesLimit_of_iso_diagram J hIso }

section
variable {A B : AlgebraicTheory (ℵ₀ : Cardinal.{w})}

/-- Equality-based overload of `preservesFiniteProducts_of_theoryHom`. -/
theorem preservesFiniteProducts_of_theoryHom_eq
    (J : B.Cat ⥤ A.Cat) (hJ : B.functor ⋙ J = A.functor) :
    Limits.PreservesFiniteProducts J :=
  preservesFiniteProducts_of_theoryHom J (eqToIso hJ)

section AlgRestrict
variable (E : Type u₃) [Category.{v₃} E]

/-- Restriction functor `AlgIn E A ⥤ AlgIn E B` induced by a morphism of finitary algebraic
theories `J : B.Cat ⥤ A.Cat` (`Volger_March_2026.tex`, lines 799–801). -/
@[implicit_reducible, expose]
noncomputable def algRestrictFunctor (J : B.Cat ⥤ A.Cat) (hJ : B.functor ⋙ J ≅ A.functor) :
    AlgIn E A ⥤ AlgIn E B where
  obj Y :=
    ⟨J ⋙ Y.obj, by
      have := preservesFiniteProducts_of_theoryHom J hJ
      have := (preservesCardProducts_aleph0_iff_preservesFiniteProducts Y.obj).mp Y.property
      exact (preservesCardProducts_aleph0_iff_preservesFiniteProducts (J ⋙ Y.obj)).mpr
        inferInstance⟩
  map f := ObjectProperty.homMk (Functor.whiskerLeft J f.hom)
  map_id _ := by apply ObjectProperty.hom_ext; ext; simp
  map_comp _ _ := by apply ObjectProperty.hom_ext; ext; simp

@[simp]
theorem algRestrictFunctor_obj_obj (J : B.Cat ⥤ A.Cat)
    (hJ : B.functor ⋙ J ≅ A.functor) (Y : AlgIn E A) :
    ((algRestrictFunctor E J hJ).obj Y).obj = J ⋙ Y.obj := rfl

@[simp]
theorem algRestrictFunctor_map_hom (J : B.Cat ⥤ A.Cat)
    (hJ : B.functor ⋙ J ≅ A.functor) {Y₁ Y₂ : AlgIn E A} (f : Y₁ ⟶ Y₂) :
    ((algRestrictFunctor E J hJ).map f).hom = Functor.whiskerLeft J f.hom := rfl

/-- Equality-based overload of `algRestrictFunctor`. -/
@[implicit_reducible, expose]
noncomputable def algRestrictFunctorOfEq (J : B.Cat ⥤ A.Cat)
    (hJ : B.functor ⋙ J = A.functor) : AlgIn E A ⥤ AlgIn E B :=
  algRestrictFunctor E J (eqToIso hJ)

@[simp]
theorem algRestrictFunctorOfEq_obj_obj (J : B.Cat ⥤ A.Cat)
    (hJ : B.functor ⋙ J = A.functor) (Y : AlgIn E A) :
    ((algRestrictFunctorOfEq E J hJ).obj Y).obj = J ⋙ Y.obj := rfl

@[simp]
theorem algRestrictFunctorOfEq_map_hom (J : B.Cat ⥤ A.Cat)
    (hJ : B.functor ⋙ J = A.functor) {Y₁ Y₂ : AlgIn E A} (f : Y₁ ⟶ Y₂) :
    ((algRestrictFunctorOfEq E J hJ).map f).hom = Functor.whiskerLeft J f.hom := rfl

end AlgRestrict

section AlgLan

variable (E : Type u₃) [Category.{v₃} E] [HasFiniteProducts E] [HasColimitsOfSize.{w, w} E]
  [∀ C : E, Limits.PreservesColimitsOfSize.{w, w} (Limits.prod.functor.obj C)]

/-- Left Kan extension functor `AlgIn E B ⥤ AlgIn E A` along an arbitrary functor
`J : B.Cat ⥤ A.Cat` between finitary algebraic theories, preserving `< ℵ₀`-ary products by
`hsTheorem_preservesFiniteProducts` (`Volger_March_2026.tex`, lines 799–801, 804). -/
@[implicit_reducible, expose]
noncomputable def algLanFunctor (J : B.Cat ⥤ A.Cat) : AlgIn E B ⥤ AlgIn E A where
  obj Y :=
    ⟨J.lan.obj Y.obj, by
      have := hasFiniteProducts_of_algebraicTheory Cardinal.isRegular_aleph0 B
      have := (preservesCardProducts_aleph0_iff_preservesFiniteProducts Y.obj).mp Y.property
      exact (preservesCardProducts_aleph0_iff_preservesFiniteProducts (J.lan.obj Y.obj)).mpr
        (hsTheorem_preservesFiniteProducts J Y.obj inferInstance)⟩
  map f := ObjectProperty.homMk (J.lan.map f.hom)
  map_id _ := by apply ObjectProperty.hom_ext; simp
  map_comp _ _ := by apply ObjectProperty.hom_ext; simp

@[simp]
theorem algLanFunctor_obj_obj (J : B.Cat ⥤ A.Cat) (Y : AlgIn E B) :
    ((algLanFunctor E J).obj Y).obj = J.lan.obj Y.obj := rfl

@[simp]
theorem algLanFunctor_map_hom (J : B.Cat ⥤ A.Cat) {Y₁ Y₂ : AlgIn E B} (f : Y₁ ⟶ Y₂) :
    ((algLanFunctor E J).map f).hom = J.lan.map f.hom := rfl

/-- **Finitary Algebraic Functors Corollary** (`Volger_March_2026.tex`, lines 799–801):
the left Kan extension functor `algLanFunctor E J` is left adjoint to the algebraic restriction
functor `algRestrictFunctor E J hJ`. -/
noncomputable def algLanAdjunction (J : B.Cat ⥤ A.Cat) (hJ : B.functor ⋙ J ≅ A.functor) :
    algLanFunctor E J ⊣ algRestrictFunctor E J hJ where
  unit :=
    { app := fun Y ↦ ObjectProperty.homMk ((J.lanAdjunction E).unit.app Y.obj)
      naturality := fun {Y₁ Y₂} f ↦ by
        apply ObjectProperty.hom_ext; exact (J.lanAdjunction E).unit.naturality f.hom }
  counit :=
    { app := fun X ↦ ObjectProperty.homMk ((J.lanAdjunction E).counit.app X.obj)
      naturality := fun {X₁ X₂} g ↦ by
        apply ObjectProperty.hom_ext; exact (J.lanAdjunction E).counit.naturality g.hom }
  left_triangle_components := fun Y ↦ by
    apply ObjectProperty.hom_ext; exact (J.lanAdjunction E).left_triangle_components Y.obj
  right_triangle_components := fun X ↦ by
    apply ObjectProperty.hom_ext; exact (J.lanAdjunction E).right_triangle_components X.obj

@[simp]
theorem algLanAdjunction_unit_app_hom (J : B.Cat ⥤ A.Cat)
    (hJ : B.functor ⋙ J ≅ A.functor) (Y : AlgIn E B) :
    ((algLanAdjunction E J hJ).unit.app Y).hom = (J.lanAdjunction E).unit.app Y.obj := by
  exact rfl

@[simp]
theorem algLanAdjunction_counit_app_hom (J : B.Cat ⥤ A.Cat)
    (hJ : B.functor ⋙ J ≅ A.functor) (X : AlgIn E A) :
    ((algLanAdjunction E J hJ).counit.app X).hom = (J.lanAdjunction E).counit.app X.obj := by
  exact rfl

/-- Equality-based overload of `algLanAdjunction`. -/
noncomputable def algLanAdjunctionOfEq (J : B.Cat ⥤ A.Cat)
    (hJ : B.functor ⋙ J = A.functor) :
    algLanFunctor E J ⊣ algRestrictFunctorOfEq E J hJ :=
  algLanAdjunction E J (eqToIso hJ)

end AlgLan

/-- Specialization of `algLanFunctor` to `E = Type w` (`Volger_March_2026.tex`, lines 799–801). -/
@[implicit_reducible, expose]
noncomputable def algLanFunctorType (J : B.Cat ⥤ A.Cat) : Alg B ⥤ Alg A :=
  algLanFunctor (Type w) J

@[simp]
theorem algLanFunctorType_obj_obj (J : B.Cat ⥤ A.Cat) (Y : Alg B) :
    ((algLanFunctorType J).obj Y).obj = J.lan.obj Y.obj := rfl

@[simp]
theorem algLanFunctorType_map_hom (J : B.Cat ⥤ A.Cat) {Y₁ Y₂ : Alg B} (f : Y₁ ⟶ Y₂) :
    ((algLanFunctorType J).map f).hom = J.lan.map f.hom := rfl

/-- Specialization of `algLanAdjunction` to `E = Type w`
(`Volger_March_2026.tex`, lines 799–801). -/
noncomputable def algLanAdjunctionType (J : B.Cat ⥤ A.Cat)
    (hJ : B.functor ⋙ J ≅ A.functor) :
    algLanFunctorType J ⊣ algRestrictFunctor (Type w) J hJ :=
  algLanAdjunction (Type w) J hJ

/-- Equality-based overload of `algLanAdjunctionType`. -/
noncomputable def algLanAdjunctionTypeOfEq (J : B.Cat ⥤ A.Cat)
    (hJ : B.functor ⋙ J = A.functor) :
    algLanFunctorType J ⊣ algRestrictFunctorOfEq (Type w) J hJ :=
  algLanAdjunctionOfEq (Type w) J hJ

end

end AlgebraicFunctorsCorollary

section ShiftByOneRemark

universe w u₃ v₃

/-- Shift-by-one endofunctor `A.Cat ⥤ A.Cat` mapping `ω : A^n ⟶ A^k` to
`ω ⨯ 𝟙 A¹ : A^n ⨯ A¹ ⟶ A^k ⨯ A¹` (`Volger_March_2026.tex`, line 805). -/
@[implicit_reducible, expose]
noncomputable def shiftByOneFunctor (A : AlgebraicTheory (ℵ₀ : Cardinal.{w})) :
    A.Cat ⥤ A.Cat :=
  let _ := hasFiniteProducts_of_algebraicTheory Cardinal.isRegular_aleph0 A
  Limits.prod.functor.flip.obj (A.functor.obj (op (smallSetsOne ℵ₀ Cardinal.isRegular_aleph0)))

/-- Definitional unfolding of `shiftByOneFunctor`. -/
theorem shiftByOneFunctor_def (A : AlgebraicTheory (ℵ₀ : Cardinal.{w})) :
    shiftByOneFunctor A =
      let _ := hasFiniteProducts_of_algebraicTheory Cardinal.isRegular_aleph0 A
      Limits.prod.functor.flip.obj
        (A.functor.obj (op (smallSetsOne ℵ₀ Cardinal.isRegular_aleph0))) := rfl

private noncomputable def opSmallSetsZeroIsTerminal (r : Cardinal.{w}) (hr : r.IsRegular) :
    IsTerminal (op (smallSetsZero r hr)) :=
  IsTerminal.ofUniqueHom
    (fun Y ↦ ((smallSetsIncl r).preimage (↾isEmptyElim :
      (smallSetsIncl r).obj (smallSetsZero r hr) ⟶ (smallSetsIncl r).obj Y.unop)).op)
    (fun _ _ ↦ Quiver.Hom.unop_inj
      ((smallSetsIncl r).map_injective (ConcreteCategory.hom_ext _ _ isEmptyElim)))

/-- For the trivial finitary algebraic theory `S_{ℵ₀}ᵒᵖ`, `shiftByOneFunctor` fails to preserve
terminal objects (`Volger_March_2026.tex`, line 806). -/
theorem shiftByOneFunctor_not_preservesTerminal_trivial :
    ¬ Limits.PreservesLimit (Functor.empty.{0} _)
      (shiftByOneFunctor
        (trivialAlgebraicTheory (ℵ₀ : Cardinal.{w}) Cardinal.isRegular_aleph0)) := by
  intro hPres
  let hr := Cardinal.isRegular_aleph0.{w}
  let A := trivialAlgebraicTheory (ℵ₀ : Cardinal.{w}) hr
  let _ := hasFiniteProducts_of_algebraicTheory hr A
  let z : A.Cat := op (smallSetsZero (ℵ₀ : Cardinal.{w}) hr)
  let o : A.Cat := op (smallSetsOne (ℵ₀ : Cardinal.{w}) hr)
  have hzTerm : IsTerminal z := opSmallSetsZeroIsTerminal (ℵ₀ : Cardinal.{w}) hr
  have hjzTerm : IsTerminal ((shiftByOneFunctor A).obj z) :=
    Limits.IsTerminal.isTerminalObj (shiftByOneFunctor A) z hzTerm
  let e : (shiftByOneFunctor A).obj z ≅ o :=
    { hom := Limits.prod.snd, inv := Limits.prod.lift (hzTerm.from o) (𝟙 o)
      hom_inv_id := by apply Limits.prod.hom_ext <;> [exact hzTerm.hom_ext _ _; simp]
      inv_hom_id := by simp }
  exact IsEmpty.false ((smallSetsIncl (ℵ₀ : Cardinal.{w})).map ((hjzTerm.ofIso e).from z).unop
    default)

/-- For the trivial finitary algebraic theory `S_{ℵ₀}ᵒᵖ`, `shiftByOneFunctor` fails to preserve
finite products (`Volger_March_2026.tex`, line 806). -/
theorem shiftByOneFunctor_not_preservesFiniteProducts_trivial :
    ¬ Limits.PreservesFiniteProducts
      (shiftByOneFunctor
        (trivialAlgebraicTheory (ℵ₀ : Cardinal.{w}) Cardinal.isRegular_aleph0)) := by
  intro hFin; apply shiftByOneFunctor_not_preservesTerminal_trivial.{w}
  have := hFin.preserves 0
  have : Limits.PreservesLimitsOfShape (Discrete PEmpty.{1}) (shiftByOneFunctor
      (trivialAlgebraicTheory (ℵ₀ : Cardinal.{w}) Cardinal.isRegular_aleph0)) :=
    Limits.preservesLimitsOfShape_of_equiv
      (Discrete.equivalence (Equiv.equivOfIsEmpty (Fin 0) PEmpty.{1})) _
  exact inferInstance

section ShiftAlg
variable (E : Type u₃) [Category.{v₃} E] [HasFiniteProducts E] [HasColimitsOfSize.{w, w} E]
  [∀ C : E, Limits.PreservesColimitsOfSize.{w, w} (Limits.prod.functor.obj C)]

/-- Shifted algebra `X_+ := Lan_J X` obtained from an `A`-algebra `X` along
`J = shiftByOneFunctor A` (`Volger_March_2026.tex`, lines 803–806). -/
noncomputable def shiftAlg (A : AlgebraicTheory (ℵ₀ : Cardinal.{w})) (X : AlgIn E A) :
    AlgIn E A :=
  (algLanFunctor E (shiftByOneFunctor A)).obj X

/-- Definitional unfolding of `shiftAlg`. -/
theorem shiftAlg_def (A : AlgebraicTheory (ℵ₀ : Cardinal.{w})) (X : AlgIn E A) :
    shiftAlg E A X = (algLanFunctor E (shiftByOneFunctor A)).obj X := by exact rfl

@[simp]
theorem shiftAlg_obj (A : AlgebraicTheory (ℵ₀ : Cardinal.{w})) (X : AlgIn E A) :
    (shiftAlg E A X).obj = (shiftByOneFunctor A).lan.obj X.obj := by exact rfl

end ShiftAlg

private noncomputable abbrev skeletonOne : SmallSetsSkeleton (ℵ₀ : Cardinal.{w}) :=
  smallSetsOne (ℵ₀ : Cardinal.{w}) Cardinal.isRegular_aleph0

section SkeletonCoprod
variable [Limits.HasFiniteProducts (SmallSetsSkeleton (ℵ₀ : Cardinal.{w}))ᵒᵖ]

private noncomputable def skeletonCoprodOneIsColimit
    (s : SmallSetsSkeleton (ℵ₀ : Cardinal.{w})) :
    IsColimit (BinaryCofan.mk
      ((smallSetsIncl (ℵ₀ : Cardinal.{w})).map
        (Limits.prod.fst : op s ⨯ op skeletonOne ⟶ op s).unop)
      ((smallSetsIncl (ℵ₀ : Cardinal.{w})).map
        (Limits.prod.snd : op s ⨯ op skeletonOne ⟶ op skeletonOne).unop)) := by
  let I := smallSetsIncl (ℵ₀ : Cardinal.{w})
  let ι₁ : s ⟶ (op s ⨯ op skeletonOne).unop :=
    (Limits.prod.fst : op s ⨯ op skeletonOne ⟶ op s).unop
  let ι₂ : skeletonOne ⟶ (op s ⨯ op skeletonOne).unop :=
    (Limits.prod.snd : op s ⨯ op skeletonOne ⟶ op skeletonOne).unop
  have hc₀ : IsColimit (BinaryCofan.mk ι₁ ι₂) := BinaryCofan.IsColimit.mk _
    (fun {T} f g ↦ (Limits.prod.lift f.op g.op : op T ⟶ op s ⨯ op skeletonOne).unop)
    (fun {T} f g ↦ Quiver.Hom.op_inj (by simp [ι₁]))
    (fun {T} f g ↦ Quiver.Hom.op_inj (by simp [ι₂]))
    (fun {T} f g m hm₁ hm₂ ↦ Quiver.Hom.op_inj <| Limits.prod.hom_ext
      (by simpa [ι₁] using congrArg Quiver.Hom.op hm₁)
      (by simpa [ι₂] using congrArg Quiver.Hom.op hm₂))
  have := preservesColimitsOfShape_discrete_smallSetsIncl (ℵ₀ : Cardinal.{w})
    Cardinal.isRegular_aleph0 (ULift.{w} Limits.WalkingPair)
    (Cardinal.lt_aleph0_iff_finite.mpr inferInstance)
  have : Limits.PreservesColimitsOfShape (Discrete Limits.WalkingPair) I :=
    Limits.preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{w, 0}) I
  exact Limits.isColimitMapCoconeBinaryCofanEquiv I ι₁ ι₂ (isColimitOfPreserves I hc₀)

private noncomputable def skeletonCoprodOneIso (s : SmallSetsSkeleton (ℵ₀ : Cardinal.{w})) :
    (smallSetsIncl (ℵ₀ : Cardinal.{w})).obj (op s ⨯ op skeletonOne).unop ≅
      (smallSetsIncl (ℵ₀ : Cardinal.{w})).obj s ⊕
        (smallSetsIncl (ℵ₀ : Cardinal.{w})).obj skeletonOne :=
  (skeletonCoprodOneIsColimit s).coconePointUniqueUpToIso (Types.binaryCoproductColimit _ _)

private theorem skeletonCoprodOneIso_hom_inl (s : SmallSetsSkeleton (ℵ₀ : Cardinal.{w}))
    (a : (smallSetsIncl (ℵ₀ : Cardinal.{w})).obj s) :
    (skeletonCoprodOneIso s).hom ((smallSetsIncl (ℵ₀ : Cardinal.{w})).map
        (Limits.prod.fst : op s ⨯ op skeletonOne ⟶ op s).unop a) = Sum.inl a := by
  have h := ConcreteCategory.congr_hom (IsColimit.comp_coconePointUniqueUpToIso_hom
    (skeletonCoprodOneIsColimit s) (Types.binaryCoproductColimit _ _)
    ⟨Limits.WalkingPair.left⟩) a
  rw [ConcreteCategory.comp_apply] at h; exact h

private theorem skeletonCoprodOneIso_hom_inr (s : SmallSetsSkeleton (ℵ₀ : Cardinal.{w}))
    (u : (smallSetsIncl (ℵ₀ : Cardinal.{w})).obj skeletonOne) :
    (skeletonCoprodOneIso s).hom ((smallSetsIncl (ℵ₀ : Cardinal.{w})).map
        (Limits.prod.snd : op s ⨯ op skeletonOne ⟶ op skeletonOne).unop u) = Sum.inr u := by
  have h := ConcreteCategory.congr_hom (IsColimit.comp_coconePointUniqueUpToIso_hom
    (skeletonCoprodOneIsColimit s) (Types.binaryCoproductColimit _ _)
    ⟨Limits.WalkingPair.right⟩) u
  rw [ConcreteCategory.comp_apply] at h; exact h

private theorem skeletonCoprodOneIso_hom_prod_map
    {s s' : SmallSetsSkeleton (ℵ₀ : Cardinal.{w})} (g : s' ⟶ s)
    (z : (smallSetsIncl (ℵ₀ : Cardinal.{w})).obj (op s' ⨯ op skeletonOne).unop) :
    (skeletonCoprodOneIso s).hom ((smallSetsIncl (ℵ₀ : Cardinal.{w})).map
        (Limits.prod.map g.op (𝟙 (op skeletonOne))).unop z) =
      Sum.map ((smallSetsIncl (ℵ₀ : Cardinal.{w})).map g) id
        ((skeletonCoprodOneIso s').hom z) := by
  let I := smallSetsIncl (ℵ₀ : Cardinal.{w})
  rcases h : (skeletonCoprodOneIso s').hom z with a' | u
  · have hz : z = I.map (Limits.prod.fst : op s' ⨯ op skeletonOne ⟶ op s').unop a' :=
      (skeletonCoprodOneIso s').toEquiv.injective
        (h.trans (skeletonCoprodOneIso_hom_inl s' a').symm)
    have hc : (Limits.prod.fst : op s' ⨯ op skeletonOne ⟶ op s').unop ≫
        (Limits.prod.map g.op (𝟙 (op skeletonOne))).unop =
        g ≫ (Limits.prod.fst : op s ⨯ op skeletonOne ⟶ op s).unop := Quiver.Hom.op_inj (by simp)
    have hm := congrArg (fun m ↦ I.map m a') hc
    simp only [Functor.map_comp, types_comp_apply] at hm
    rw [hz, hm, skeletonCoprodOneIso_hom_inl]; rfl
  · have hz : z = I.map (Limits.prod.snd : op s' ⨯ op skeletonOne ⟶ op skeletonOne).unop u :=
      (skeletonCoprodOneIso s').toEquiv.injective
        (h.trans (skeletonCoprodOneIso_hom_inr s' u).symm)
    have hc : (Limits.prod.snd : op s' ⨯ op skeletonOne ⟶ op skeletonOne).unop ≫
        (Limits.prod.map g.op (𝟙 (op skeletonOne))).unop =
        (Limits.prod.snd : op s ⨯ op skeletonOne ⟶ op skeletonOne).unop :=
      Quiver.Hom.op_inj (by simp)
    have hm := congrArg (fun m ↦ I.map m u) hc
    simp only [Functor.map_comp, types_comp_apply] at hm
    rw [hz, hm, skeletonCoprodOneIso_hom_inr]; rfl

private noncomputable def shiftElemSum
    (k : CostructuredArrow (shiftByOneFunctor
      (trivialAlgebraicTheory (ℵ₀ : Cardinal.{w}) Cardinal.isRegular_aleph0)) (op skeletonOne)) :
    (smallSetsIncl (ℵ₀ : Cardinal.{w})).obj k.left.unop ⊕
      (smallSetsIncl (ℵ₀ : Cardinal.{w})).obj skeletonOne :=
  (skeletonCoprodOneIso k.left.unop).hom
    ((smallSetsIncl (ℵ₀ : Cardinal.{w})).map (k.hom : op k.left.unop ⨯ _ ⟶ _).unop default)

end SkeletonCoprod

/-- **Marmolejo's shift isomorphism** (`Volger_March_2026.tex`, line 806): for the trivial finitary
algebraic theory `S_{ℵ₀}ᵒᵖ` and any type `X : Type w`, `(X_+)_1 ≅ X ⊕ PUnit`. -/
noncomputable def marmolejoShiftTrivialIso (X : Type w) :
    (forgetfulAlgFunctor Cardinal.isRegular_aleph0
      (trivialAlgebraicTheory (ℵ₀ : Cardinal.{w}) Cardinal.isRegular_aleph0)).obj
        (shiftAlg (Type w)
          (trivialAlgebraicTheory (ℵ₀ : Cardinal.{w}) Cardinal.isRegular_aleph0)
          (restrictedHomAlg (ℵ₀ : Cardinal.{w}) Cardinal.isRegular_aleph0 X)) ≅
      (X ⊕ PUnit.{w + 1}) := by
  let hr := Cardinal.isRegular_aleph0.{w}
  let A := trivialAlgebraicTheory (ℵ₀ : Cardinal.{w}) hr
  let _ : Limits.HasFiniteProducts (SmallSetsSkeleton (ℵ₀ : Cardinal.{w}))ᵒᵖ :=
    hasFiniteProducts_of_algebraicTheory hr A
  let J := shiftByOneFunctor A; let s₀ := smallSetsZero (ℵ₀ : Cardinal.{w}) hr
  let c₁ : A.Cat := op skeletonOne; let I := smallSetsIncl (ℵ₀ : Cardinal.{w})
  let D : CostructuredArrow J c₁ ⥤ Type w :=
    CostructuredArrow.proj J c₁ ⋙ restrictedHom (ℵ₀ : Cardinal.{w}) X
  have hshift : ∀ {k k' : CostructuredArrow J c₁} (f : k ⟶ k'),
      shiftElemSum k = Sum.map (I.map f.left.unop) id (shiftElemSum k') := fun {k k'} f ↦ by
    have hmap := congrArg (fun m ↦ I.map m default) (Quiver.Hom.op_inj f.w :
      k'.hom.unop ≫ (Limits.prod.map f.left.unop.op (𝟙 (op skeletonOne))).unop = k.hom.unop)
    simp only [Functor.map_comp, types_comp_apply] at hmap
    exact (congrArg (skeletonCoprodOneIso k.left.unop).hom hmap.symm).trans
      (skeletonCoprodOneIso_hom_prod_map f.left.unop (I.map k'.hom.unop default))
  let φ : Cocone D :=
    { pt := X ⊕ PUnit.{w + 1}
      ι :=
        { app := fun k ↦ ↾fun (x : D.obj k) ↦
            let x' : I.obj k.left.unop ⟶ X := x
            match shiftElemSum k with | Sum.inl a => Sum.inl (x' a) | Sum.inr _ => Sum.inr ⟨⟩
          naturality := fun {k k'} f ↦ by
            apply ConcreteCategory.hom_ext; intro x; dsimp [D]; rw [hshift f]
            cases shiftElemSum k' with | inl a' => rfl | inr u => rfl } }
  let k₁ : CostructuredArrow J c₁ := CostructuredArrow.mk (Y := op skeletonOne)
    (Limits.prod.fst : op skeletonOne ⨯ op skeletonOne ⟶ op skeletonOne)
  let k₀ : CostructuredArrow J c₁ := CostructuredArrow.mk (Y := op s₀)
    (Limits.prod.snd : op s₀ ⨯ op skeletonOne ⟶ op skeletonOne)
  let x₀ : D.obj k₀ := (↾isEmptyElim : I.obj s₀ ⟶ X)
  let ψ : X ⊕ PUnit.{w + 1} ⟶ colimit D :=
    ↾Sum.elim (fun x ↦ colimit.ι D k₁ ((↾fun _ ↦ x : I.obj skeletonOne ⟶ X)))
      (fun _ ↦ colimit.ι D k₀ x₀)
  let colimIso : colimit D ≅ X ⊕ PUnit.{w + 1} :=
    { hom := colimit.desc D φ
      inv := ψ
      hom_inv_id := by
        apply colimit.hom_ext; intro k; apply ConcreteCategory.hom_ext; intro x
        let x' : I.obj k.left.unop ⟶ X := x
        have hdesc := ConcreteCategory.congr_hom (colimit.ι_desc φ k) x
        dsimp [φ, ψ] at hdesc ⊢
        rcases h : shiftElemSum k with a | u <;>
          (rw [h] at hdesc; dsimp at hdesc; rw [hdesc]; dsimp)
        · let ptA : skeletonOne ⟶ k.left.unop := I.preimage (↾fun _ ↦ a)
          have hw : J.map ptA.op ≫ k₁.hom = k.hom := by
            apply Quiver.Hom.unop_inj; apply I.map_injective; apply ConcreteCategory.hom_ext
            intro (v : I.obj skeletonOne); rw [Unique.eq_default v]
            apply (skeletonCoprodOneIso k.left.unop).toEquiv.injective
            have h1 : (J.map ptA.op ≫ k₁.hom).unop = ptA ≫
                (Limits.prod.fst : op k.left.unop ⨯ op skeletonOne ⟶ op k.left.unop).unop :=
              Quiver.Hom.op_inj (Limits.prod.map_fst ptA.op (𝟙 (op skeletonOne)))
            rw [h1, Functor.map_comp, types_comp_apply]
            have hpt : I.map ptA default = a := by simp [ptA]
            change (skeletonCoprodOneIso k.left.unop).hom (I.map _ (I.map ptA default)) =
              (skeletonCoprodOneIso k.left.unop).hom (I.map k.hom.unop default)
            rw [hpt, skeletonCoprodOneIso_hom_inl]; exact h.symm
          let f : k ⟶ k₁ := CostructuredArrow.homMk ptA.op hw
          have hx : D.map f x = (↾fun _ ↦ x' a : I.obj skeletonOne ⟶ X) := by
            apply ConcreteCategory.hom_ext; intro (v : I.obj skeletonOne)
            rw [Unique.eq_default v]; change x' (I.map ptA default) = x' a; simp [ptA]
          have hcol := ConcreteCategory.congr_hom (colimit.w D f) x
          rw [ConcreteCategory.comp_apply, hx] at hcol; exact hcol
        · let emptyMap : s₀ ⟶ k.left.unop := I.preimage (↾isEmptyElim)
          have hw : J.map emptyMap.op ≫ k₀.hom = k.hom := by
            apply Quiver.Hom.unop_inj; apply I.map_injective; apply ConcreteCategory.hom_ext
            intro (v : I.obj skeletonOne); rw [Unique.eq_default v]
            apply (skeletonCoprodOneIso k.left.unop).toEquiv.injective
            have h1 : (J.map emptyMap.op ≫ k₀.hom).unop =
                (Limits.prod.snd : op k.left.unop ⨯ op skeletonOne ⟶ op skeletonOne).unop :=
              Quiver.Hom.op_inj
                ((Limits.prod.map_snd emptyMap.op (𝟙 _)).trans (Category.comp_id _))
            rw [h1]; change (skeletonCoprodOneIso k.left.unop).hom (I.map _ default) =
              (skeletonCoprodOneIso k.left.unop).hom (I.map k.hom.unop default)
            rw [skeletonCoprodOneIso_hom_inr]; change Sum.inr default = shiftElemSum k
            rw [h, Unique.eq_default u]
          let f : k ⟶ k₀ := CostructuredArrow.homMk emptyMap.op hw
          have hx : D.map f x = x₀ := by
            apply ConcreteCategory.hom_ext; intro (v : I.obj s₀); exact isEmptyElim v
          have hcol := ConcreteCategory.congr_hom (colimit.w D f) x
          rw [ConcreteCategory.comp_apply, hx] at hcol; exact hcol
      inv_hom_id := by
        apply ConcreteCategory.hom_ext; rintro (x | ⟨⟩) <;> dsimp [ψ, φ]
        · have hdesc := ConcreteCategory.congr_hom (colimit.ι_desc φ k₁)
            ((↾fun _ ↦ x : I.obj skeletonOne ⟶ X))
          dsimp [φ] at hdesc
          rw [show shiftElemSum k₁ = Sum.inl (default : I.obj skeletonOne) from
            skeletonCoprodOneIso_hom_inl skeletonOne default] at hdesc; exact hdesc
        · have hdesc := ConcreteCategory.congr_hom (colimit.ι_desc φ k₀) x₀
          dsimp [φ] at hdesc
          rw [show shiftElemSum k₀ = Sum.inr (default : I.obj skeletonOne) from
            skeletonCoprodOneIso_hom_inr s₀ default] at hdesc; exact hdesc }
  exact (lanObjIsoColimit J (restrictedHom (ℵ₀ : Cardinal.{w}) X) c₁) ≪≫ colimIso

/-- **Marmolejo's shift isomorphism in `Alg (S_{ℵ₀}ᵒᵖ)`** (`Volger_March_2026.tex`, line 806):
`X_+ ≅ X + 1` as algebras over the trivial finitary theory. -/
noncomputable def marmolejoShiftTrivialAlgIso (X : Type w) :
    shiftAlg (Type w)
        (trivialAlgebraicTheory (ℵ₀ : Cardinal.{w}) Cardinal.isRegular_aleph0)
        (restrictedHomAlg (ℵ₀ : Cardinal.{w}) Cardinal.isRegular_aleph0 X) ≅
      restrictedHomAlg (ℵ₀ : Cardinal.{w}) Cardinal.isRegular_aleph0 (X ⊕ PUnit.{w + 1}) :=
  let hr := Cardinal.isRegular_aleph0.{w}
  let A := trivialAlgebraicTheory (ℵ₀ : Cardinal.{w}) hr
  let e := trivialTheoryAlgEquiv (ℵ₀ : Cardinal.{w}) hr
  e.fullyFaithfulFunctor.preimageIso
    (eqToIso (congrArg (·.obj (shiftAlg (Type w) A (restrictedHomAlg (ℵ₀ : Cardinal.{w}) hr X)))
      (trivialTheoryAlgEquiv_functor (ℵ₀ : Cardinal.{w}) hr)) ≪≫
      marmolejoShiftTrivialIso X ≪≫
      (e.counitIso.app (X ⊕ PUnit.{w + 1})).symm ≪≫
      eqToIso (congrArg e.functor.obj
        (congrArg (·.obj (X ⊕ PUnit.{w + 1}))
          (trivialTheoryAlgEquiv_inverse (ℵ₀ : Cardinal.{w}) hr))))

end ShiftByOneRemark

end Papers.arxiv_2412_20286
