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

public import Papers.arxiv_2403_06244.TensorIdealsAndStructure
public import Papers.arxiv_2403_06244.LocallyFiniteQuotient

import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Simple

/-!
# Peirce Component Decomposition, Proposition 4.16, and Quotient Structure

This module formalizes the structural consequences of Propositions 4.15 and 4.16 in Section 4 of
Zhenbang Zuo and Gongxiang Liu, *Quotient Category of a Multiring Category* (`arXiv:2403.06244`),
on canonical `Mathlib` and `PaperLib` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_06244.exists_biprod_splitting_of_twoSidedSerreTensorIdeal`,
  `Papers.arxiv_2403_06244.quotientRestriction_isEquivalence`, and
  `Papers.arxiv_2403_06244.quotientEquivComplComponentSum`: the Peirce splitting of objects and
  the equivalence `A / C ≃ ⨁_{i,j ∉ J} A_{i,j}` (`main.tex:1076-1088`).
* `Papers.arxiv_2403_06244.essentialImage`: the essential image of an object property under a
  functor (`main.tex:1128`).
* `Papers.arxiv_2403_06244.isTwoSidedSerreTensorIdeal_componentSum` and
  `Papers.arxiv_2403_06244.twoSidedSerreTensorIdealEquivAdmissible`: Proposition 4.16 and the
  classification bijection between two-sided Serre tensor-ideals and admissible index sets
  (`main.tex:1092-1124`).
* `Papers.arxiv_2403_06244.quotientUnitDecomposition` and
  `Papers.arxiv_2403_06244.quotientUnitDecomposition_componentObj_iso`: the induced unit
  decomposition of the quotient category `A / C` (`main.tex:1126`).
* `Papers.arxiv_2403_06244.essentialImage_eq_componentSum_quotientUnitDecomposition`,
  `Papers.arxiv_2403_06244.isAdmissibleIndexSet_quotient_diff`, and
  `Papers.arxiv_2403_06244.isTwoSidedSerreTensorIdeal_essentialImage`: the essential image of
  another two-sided Serre tensor-ideal in `A / C` (`main.tex:1128`).
-/

public section

universe w v u v' u'

namespace Papers.arxiv_2403_06244

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.ObjectProperty PaperLib.CategoryTheory.MultiringUnit ZeroObject

local instance instHasFiniteBiproductsComp (C : Type*) [Category* C] [Abelian C] :
    HasFiniteBiproducts C :=
  Abelian.hasFiniteBiproducts

local instance instHasBinaryBiproductsComp (C : Type*) [Category* C] [Abelian C] :
    HasBinaryBiproducts C :=
  Abelian.hasBinaryBiproducts

section BiproductHelpers

variable {A : Type u} [Category.{v} A]

private noncomputable def biproductMapIso {B : Type u'} [Category.{v'} B] [Preadditive A]
    [Preadditive B] [HasFiniteBiproducts A]
    (F : A ⥤ B) [F.Additive] {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → A) :
    F.obj (⨁ X) ≅ ⨁ fun i ↦ F.obj (X i) where
  hom := biproduct.lift fun i ↦ F.map (biproduct.π X i)
  inv := biproduct.desc fun i ↦ F.map (biproduct.ι X i)
  hom_inv_id := by
    rw [biproduct.lift_desc]
    have hsum : (∑ i : ι, F.map (biproduct.π X i) ≫ F.map (biproduct.ι X i)) =
        F.map (∑ i : ι, biproduct.π X i ≫ biproduct.ι X i) := by
      rw [F.map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ (F.map_comp _ _).symm
    rw [hsum, biproduct.total, F.map_id]
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, ← F.map_comp]
    by_cases hij : i = j
    · subst hij; simp
    · simp [biproduct.ι_π_ne _ hij]

private noncomputable def biproductSubtypeIso [Preadditive A] [HasFiniteBiproducts A]
    {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → A) (p : ι → Prop) [DecidablePred p]
    (hzero : ∀ i, ¬ p i → IsZero (X i)) :
    (⨁ X) ≅ ⨁ fun i : { i // p i } ↦ X i.1 where
  hom := biproduct.lift fun i ↦ biproduct.π X i.1
  inv := biproduct.desc fun i ↦ biproduct.ι X i.1
  hom_inv_id := by
    rw [biproduct.lift_desc, ← biproduct.total]
    rw [← Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp)
      (fun i ↦ biproduct.π X i ≫ biproduct.ι X i)]
    refine Finset.sum_subset (Finset.filter_subset p Finset.univ) fun i _ hi ↦ ?_
    have hnp : ¬ p i := by simpa using hi
    rw [(hzero i hnp).eq_of_tgt (biproduct.π X i) 0, zero_comp]
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp [biproduct.ι_π_ne _ hne, biproduct.ι_π_ne _ hij]

private noncomputable def biproductSplitIso [Preadditive A] [HasFiniteBiproducts A]
    [HasBinaryBiproducts A] {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → A)
    (p q : ι → Prop) [DecidablePred p] [DecidablePred q]
    (hdisj : ∀ i, ¬ (p i ∧ q i)) (hzero : ∀ i, ¬ p i → ¬ q i → IsZero (X i)) :
    (⨁ X) ≅ (⨁ fun i : { i // p i } ↦ X i.1) ⊞ (⨁ fun i : { i // q i } ↦ X i.1) where
  hom := biprod.lift (biproduct.lift fun i ↦ biproduct.π X i.1)
    (biproduct.lift fun i ↦ biproduct.π X i.1)
  inv := biprod.desc (biproduct.desc fun i ↦ biproduct.ι X i.1)
    (biproduct.desc fun i ↦ biproduct.ι X i.1)
  hom_inv_id := by
    rw [biprod.lift_desc, biproduct.lift_desc, biproduct.lift_desc, ← biproduct.total]
    rw [← Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp)
        (fun i ↦ biproduct.π X i ≫ biproduct.ι X i),
      ← Finset.sum_subtype (Finset.univ.filter q) (fun _ ↦ by simp)
        (fun i ↦ biproduct.π X i ≫ biproduct.ι X i)]
    have hdj : Disjoint (Finset.univ.filter p) (Finset.univ.filter q) := by
      rw [Finset.disjoint_filter]
      intro i _ hp hq
      exact hdisj i ⟨hp, hq⟩
    rw [← Finset.sum_union hdj]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hnp : ¬ p i := fun hp ↦ hi (Finset.mem_union_left _ (by simp [hp]))
    have hnq : ¬ q i := fun hq ↦ hi (Finset.mem_union_right _ (by simp [hq]))
    rw [(hzero i hnp hnq).eq_of_tgt (biproduct.π X i) 0, zero_comp]
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biproduct.hom_ext'
      intro i
      apply biprod.hom_ext
      · apply biproduct.hom_ext
        intro j
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
          simp [biproduct.ι_π_ne _ hne, biproduct.ι_π_ne _ hij]
      · apply biproduct.hom_ext
        intro j
        have hne : i.1 ≠ j.1 := fun h ↦ hdisj i.1 ⟨i.2, h ▸ j.2⟩
        simp [biproduct.ι_π_ne _ hne]
    · apply biproduct.hom_ext'
      intro i
      apply biprod.hom_ext
      · apply biproduct.hom_ext
        intro j
        have hne : i.1 ≠ j.1 := fun h ↦ hdisj i.1 ⟨h ▸ j.2, i.2⟩
        simp [biproduct.ι_π_ne _ hne]
      · apply biproduct.hom_ext
        intro j
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
          simp [biproduct.ι_π_ne _ hne, biproduct.ι_π_ne _ hij]

end BiproductHelpers

section QuotientSplittingAndEquivalence

variable {A : Type u} [Category.{v} A] [Abelian A]
  [MonoidalCategory A] [MonoidalPreadditive A] [IsBiexactMonoidal A]

/-- **Object splitting** (`main.tex:1076-1088`): For any two-sided Serre tensor-ideal `P` with
index set `J = idealIndexSet D P` and any object `X : A`, `X` decomposes as `X ≅ X' ⊞ X''` with
`X' ∈ componentSum D Jᶜ` and `X'' ∈ P`. Moreover, for any Serre localization `T : A ⥤ B`,
`T.obj X' ≅ T.obj X`. -/
theorem exists_biprod_splitting_of_twoSidedSerreTensorIdeal [RightRigidCategory A]
    (D : UnitDecomposition A) (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal]
    {B : Type u'} [Category.{v'} B] [Preadditive B]
    (T : A ⥤ B) [T.Additive] [T.IsLocalization P.isoModSerre] (X : A) :
    ∃ (X' X'' : A),
      componentSum D (idealIndexSet D P)ᶜ X' ∧ P X'' ∧
      Nonempty (X ≅ X' ⊞ X'') ∧ Nonempty (T.obj X' ≅ T.obj X) := by
  classical
  let J := idealIndexSet D P
  let F : D.Idx × D.Idx → A := fun p ↦ D.componentObj p.1 p.2 X
  let pC : D.Idx × D.Idx → Prop := fun p ↦ p.1 ∉ J ∧ p.2 ∉ J
  let pJ : D.Idx × D.Idx → Prop := fun p ↦ p.1 ∈ J ∧ p.2 ∈ J
  have hadm := (isAdmissibleIndexSet_iff D J).mp
    (isZero_component_cross_of_twoSidedSerreTensorIdeal D P)
  have hdisj : ∀ r : D.Idx × D.Idx, ¬ (pC r ∧ pJ r) := fun r ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ h1 h2
  have hzero : ∀ r : D.Idx × D.Idx, ¬ pC r → ¬ pJ r → IsZero (F r) := by
    intro r hnc hnj
    by_cases h1 : r.1 ∈ J
    · have h2 : r.2 ∉ J := fun hr2 ↦ hnj ⟨h1, hr2⟩
      exact (hadm r.1 h1 r.2 h2).1 _ (D.component_componentObj r.1 r.2 X)
    · have h2 : r.2 ∈ J := by
        by_contra hr2
        exact hnc ⟨h1, hr2⟩
      exact (hadm r.2 h2 r.1 h1).2 _ (D.component_componentObj r.1 r.2 X)
  let X' : A := ⨁ fun r : { r // pC r } ↦ F r.1
  let X'' : A := ⨁ fun r : { r // pJ r } ↦ F r.1
  let e : X ≅ X' ⊞ X'' := (D.peirceIso X).trans (biproductSplitIso F pC pJ hdisj hzero)
  have hX' : componentSum D Jᶜ X' := by
    have : (componentSum D Jᶜ).IsSerreClass := isSerreClass_componentSum D Jᶜ
    refine prop_biproduct_of_serre (fun r : { r // pC r } ↦ F r.1) fun r ↦ ?_
    exact componentSum_componentObj_of_mem D Jᶜ r.2.1 r.2.2 X
  have hX'' : P X'' := by
    refine prop_biproduct_of_serre (fun r : { r // pJ r } ↦ F r.1) fun r ↦ ?_
    exact component_le_of_summand_left D P ((mem_idealIndexSet_iff D P r.1.1).mp r.2.1) _
      (D.component_componentObj r.1.1 r.1.2 X)
  have hTX'' : IsZero (T.obj X'') := (isZero_obj_iff T X'').mpr hX''
  let eT : T.obj X' ≅ T.obj X :=
    { hom := T.map (biprod.inl ≫ e.inv)
      inv := T.map (e.hom ≫ biprod.fst)
      hom_inv_id := by
        rw [← T.map_comp]
        simp [Category.assoc]
      inv_hom_id := by
        have htot : (biprod.fst : X' ⊞ X'' ⟶ X') ≫ (biprod.inl : X' ⟶ X' ⊞ X'') +
            (biprod.snd : X' ⊞ X'' ⟶ X'') ≫ (biprod.inr : X'' ⟶ X' ⊞ X'') = 𝟙 (X' ⊞ X'') :=
          biprod.total
        have hmap_inr :
            T.map ((biprod.snd : X' ⊞ X'' ⟶ X'') ≫ (biprod.inr : X'' ⟶ X' ⊞ X'')) = 0 := by
          rw [T.map_comp, hTX''.eq_of_tgt (T.map biprod.snd) 0, zero_comp]
        have hmap_inl :
            T.map ((biprod.fst : X' ⊞ X'' ⟶ X') ≫ (biprod.inl : X' ⟶ X' ⊞ X'')) =
              𝟙 (T.obj (X' ⊞ X'')) := by
          have h := congrArg (fun f ↦ T.map f) htot
          rw [T.map_add, T.map_id, hmap_inr, add_zero] at h
          exact h
        calc
          T.map (e.hom ≫ biprod.fst) ≫ T.map (biprod.inl ≫ e.inv)
              = T.map e.hom ≫
                  T.map ((biprod.fst : X' ⊞ X'' ⟶ X') ≫ (biprod.inl : X' ⟶ X' ⊞ X'')) ≫
                  T.map e.inv := by
                simp [Category.assoc]
          _ = T.map e.hom ≫ T.map e.inv := by rw [hmap_inl, Category.id_comp]
          _ = 𝟙 (T.obj X) := by rw [← T.map_comp, Iso.hom_inv_id, T.map_id] }
  exact ⟨X', X'', hX', hX'', ⟨e⟩, ⟨eT⟩⟩

/-- The restriction of a Serre localization `T : A ⥤ B` to `(componentSum D Jᶜ).FullSubcategory`
is an equivalence of categories (`main.tex:1088`). -/
theorem quotientRestriction_isEquivalence [RightRigidCategory A]
    (D : UnitDecomposition A) (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal]
    {B : Type u'} [Category.{v'} B] [Preadditive B]
    (T : A ⥤ B) [T.Additive] [T.IsLocalization P.isoModSerre] :
    ((componentSum D (idealIndexSet D P)ᶜ).ι ⋙ T).IsEquivalence := by
  let Q : ObjectProperty A := componentSum D (idealIndexSet D P)ᶜ
  have : Q.IsSerreClass := isSerreClass_componentSum D (idealIndexSet D P)ᶜ
  have hPeq : P = componentSum D (idealIndexSet D P) :=
    twoSidedSerreTensorIdeal_eq_componentSum D P
  have hPQ0 : ∀ {Y : A}, P Y → Q Y → IsZero Y := fun hPY hQY ↦ by
    rw [hPeq] at hPY
    exact isZero_of_componentSum_of_compl D (idealIndexSet D P) hPY hQY
  have : T.EssSurj := Localization.essSurj T P.isoModSerre
  have hess : (Q.ι ⋙ T).EssSurj :=
    { mem_essImage := fun Y ↦ by
        let X := T.objPreimage Y
        obtain ⟨X', _, hX', _, _, ⟨eT⟩⟩ :=
          exists_biprod_splitting_of_twoSidedSerreTensorIdeal D P T X
        exact ⟨⟨X', hX'⟩, ⟨eT.trans (T.objObjPreimageIso Y)⟩⟩ }
  have hfaith : (Q.ι ⋙ T).Faithful :=
    { map_injective := fun {X₁ X₂} f g hfg ↦ by
        have hsub : T.map (f.hom - g.hom) = 0 := by
          rw [T.map_sub, sub_eq_zero]
          exact hfg
        have hPimg : P (Abelian.image (f.hom - g.hom)) :=
          (map_eq_zero_iff T (f.hom - g.hom)).mp hsub
        have hQimg : Q (Abelian.image (f.hom - g.hom)) :=
          Q.prop_of_mono (Abelian.image.ι (f.hom - g.hom)) X₂.property
        have h0 : IsZero (Abelian.image (f.hom - g.hom)) := hPQ0 hPimg hQimg
        have hdiff : f.hom - g.hom = 0 := by
          rw [← Abelian.image.fac (f.hom - g.hom), h0.eq_of_src (Abelian.image.ι _) 0, comp_zero]
        exact InducedCategory.Hom.ext (sub_eq_zero.mp hdiff) }
  have hfull : (Q.ι ⋙ T).Full :=
    { map_surjective := fun {X₁ X₂} φ ↦ by
        obtain ⟨r, hr⟩ := exists_gabrielRoof (P := P) T φ
        have : Mono r.incl := r.mono_incl
        have : Epi r.proj := r.epi_proj
        have hQcok : Q (cokernel r.incl) := Q.prop_of_epi (cokernel.π r.incl) X₁.property
        have hcok0 : IsZero (cokernel r.incl) := hPQ0 r.cokernel_incl_mem hQcok
        have : Epi r.incl := Abelian.epi_of_cokernel_π_eq_zero r.incl (hcok0.eq_of_tgt _ _)
        have : IsIso r.incl := isIso_of_mono_of_epi r.incl
        have hQker : Q (kernel r.proj) := Q.prop_of_mono (kernel.ι r.proj) X₂.property
        have hker0 : IsZero (kernel r.proj) := hPQ0 r.kernel_proj_mem hQker
        have : Mono r.proj := Abelian.mono_of_kernel_ι_eq_zero r.proj (hker0.eq_of_src _ _)
        have : IsIso r.proj := isIso_of_mono_of_epi r.proj
        refine ⟨ObjectProperty.homMk (inv r.incl ≫ r.hom ≫ inv r.proj), ?_⟩
        change T.map (inv r.incl ≫ r.hom ≫ inv r.proj) = φ
        have : IsIso (T.map r.incl) := inferInstance
        have : IsIso (T.map r.proj) := inferInstance
        apply (cancel_epi (T.map r.incl)).mp
        apply (cancel_mono (T.map r.proj)).mp
        rw [← hr]
        simp [Category.assoc] }
  change (Q.ι ⋙ T).IsEquivalence
  exact ⟨hfaith, hfull, hess⟩

/-- **Quotient equivalence** (`main.tex:1088`): For any two-sided Serre tensor-ideal `P` and any
Serre localization `T : A ⥤ B`, the quotient category `B` is equivalent to the full subcategory
`⨁_{i,j ∉ J} A_{i,j}` where `J = idealIndexSet D P`. -/
noncomputable def quotientEquivComplComponentSum [RightRigidCategory A]
    (D : UnitDecomposition A) (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal]
    {B : Type u'} [Category.{v'} B] [Preadditive B]
    (T : A ⥤ B) [T.Additive] [T.IsLocalization P.isoModSerre] :
    (componentSum D (idealIndexSet D P)ᶜ).FullSubcategory ≌ B := by
  have : ((componentSum D (idealIndexSet D P)ᶜ).ι ⋙ T).IsEquivalence :=
    quotientRestriction_isEquivalence D P T
  exact ((componentSum D (idealIndexSet D P)ᶜ).ι ⋙ T).asEquivalence

end QuotientSplittingAndEquivalence

section EssentialImageDef

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]

/-- The essential image of an object property `P'` under a functor `T : A ⥤ B`
(`main.tex:1128`). -/
def essentialImage (T : A ⥤ B) (P' : ObjectProperty A) : ObjectProperty B :=
  fun Y ↦ ∃ X : A, P' X ∧ Nonempty (T.obj X ≅ Y)

/-- Unapplied definitional formula for `essentialImage`. -/
theorem essentialImage_def (T : A ⥤ B) (P' : ObjectProperty A) :
    essentialImage T P' = fun Y ↦ ∃ X : A, P' X ∧ Nonempty (T.obj X ≅ Y) := by
  unfold essentialImage
  rfl

/-- Membership characterization for `essentialImage`. -/
@[simp]
theorem essentialImage_iff (T : A ⥤ B) (P' : ObjectProperty A) (Y : B) :
    essentialImage T P' Y ↔ ∃ X : A, P' X ∧ Nonempty (T.obj X ≅ Y) := by
  rw [essentialImage_def]

end EssentialImageDef

section Prop4_16AndQuotientStructure

variable {A : Type u} [Category.{v} A] [Abelian A]
  [MonoidalCategory A] [MonoidalPreadditive A] [IsBiexactMonoidal A]

/-- **Proposition 4.16** (`main.tex:1092-1122`): If `J ⊆ D.Idx` is an admissible index set, then
`componentSum D J = ⨁_{i,j ∈ J} A_{i,j}` is a two-sided Serre tensor-ideal of `A`. -/
theorem isTwoSidedSerreTensorIdeal_componentSum
    (D : UnitDecomposition A) (J : Set D.Idx) (hJ : IsAdmissibleIndexSet D J) :
    (componentSum D J).IsTwoSidedSerreTensorIdeal := by
  have hJ' := (isAdmissibleIndexSet_iff D J).mp hJ
  have : (componentSum D J).IsSerreClass := isSerreClass_componentSum D J
  have hten : (componentSum D J).IsTwoSidedTensorIdeal :=
    { tensor_left := fun Y {X} hX ↦ (componentSum_iff D J (Y ⊗ X)).mpr fun p q hpq ↦ by
        have hX' := (componentSum_iff D J X).mp hX
        let G : A ⥤ A :=
          tensorRight X ⋙ tensorLeft (D.summand p) ⋙ tensorRight (D.summand q)
        have : G.Additive := inferInstance
        let e1 : D.componentObj p q (Y ⊗ X) ≅
            ⨁ fun r : D.Idx × D.Idx ↦ G.obj (D.componentObj r.1 r.2 Y) :=
          eqToIso (D.componentObj_def p q (Y ⊗ X)) ≪≫
            G.mapIso (D.peirceIso Y) ≪≫
            biproductMapIso G (fun r : D.Idx × D.Idx ↦ D.componentObj r.1 r.2 Y)
        refine (isZero_biproduct_of_forall _ fun r ↦ ?_).of_iso e1
        change IsZero ((D.summand p ⊗ (D.componentObj r.1 r.2 Y ⊗ X)) ⊗ D.summand q)
        by_cases hr1 : r.1 = p
        · subst hr1
          let eTerm : (D.summand r.1 ⊗ (D.componentObj r.1 r.2 Y ⊗ X)) ⊗ D.summand q ≅
              D.summand r.1 ⊗ (D.componentObj r.1 r.2 Y ⊗ D.componentObj r.2 q X) := by
            have eA : D.componentObj r.1 r.2 Y ≅
                D.componentObj r.1 r.2 Y ⊗ D.summand r.2 :=
              eqToIso (D.componentObj_def r.1 r.2 Y) ≪≫
                (Iso.refl (D.summand r.1 ⊗ Y) ⊗ᵢ (D.tensorSelfIso r.2).symm) ≪≫
                (α_ (D.summand r.1 ⊗ Y) (D.summand r.2) (D.summand r.2)).symm ≪≫
                (eqToIso (D.componentObj_def r.1 r.2 Y).symm ⊗ᵢ Iso.refl (D.summand r.2))
            have eB : D.componentObj r.1 r.2 Y ⊗ X ≅
                D.componentObj r.1 r.2 Y ⊗ (D.summand r.2 ⊗ X) :=
              (eA ⊗ᵢ Iso.refl X) ≪≫ α_ (D.componentObj r.1 r.2 Y) (D.summand r.2) X
            have eC : (D.componentObj r.1 r.2 Y ⊗ X) ⊗ D.summand q ≅
                D.componentObj r.1 r.2 Y ⊗ D.componentObj r.2 q X :=
              (eB ⊗ᵢ Iso.refl (D.summand q)) ≪≫
                α_ (D.componentObj r.1 r.2 Y) (D.summand r.2 ⊗ X) (D.summand q) ≪≫
                (Iso.refl (D.componentObj r.1 r.2 Y) ⊗ᵢ
                  eqToIso (D.componentObj_def r.2 q X).symm)
            exact (α_ (D.summand r.1) (D.componentObj r.1 r.2 Y ⊗ X) (D.summand q)) ≪≫
              (Iso.refl (D.summand r.1) ⊗ᵢ eC)
          refine IsZero.of_iso
            (IsTwoSidedTensorIdeal.tensor_left (P := IsZero (C := A)) (D.summand r.1) ?_) eTerm
          rcases hpq with hp | hq
          · by_cases hr2 : r.2 ∈ J
            · exact IsTwoSidedTensorIdeal.tensor_right _
                ((hJ' r.2 hr2 r.1 hp).2 _ (D.component_componentObj r.1 r.2 Y))
            · exact IsTwoSidedTensorIdeal.tensor_left _ (hX' r.2 q (Or.inl hr2))
          · exact IsTwoSidedTensorIdeal.tensor_left _ (hX' r.2 q (Or.inr hq))
        · have h0 : IsZero (D.summand p ⊗ D.componentObj r.1 r.2 Y) :=
            D.isZero_tensor_componentObj_left (Ne.symm hr1) Y
          have eTerm : (D.summand p ⊗ (D.componentObj r.1 r.2 Y ⊗ X)) ⊗ D.summand q ≅
              ((D.summand p ⊗ D.componentObj r.1 r.2 Y) ⊗ X) ⊗ D.summand q :=
            (α_ (D.summand p) (D.componentObj r.1 r.2 Y) X).symm ⊗ᵢ Iso.refl (D.summand q)
          exact (IsTwoSidedTensorIdeal.tensor_right (D.summand q)
            (IsTwoSidedTensorIdeal.tensor_right X h0)).of_iso eTerm
      tensor_right := fun {X} Y hX ↦ (componentSum_iff D J (X ⊗ Y)).mpr fun p q hpq ↦ by
        have hX' := (componentSum_iff D J X).mp hX
        let G : A ⥤ A :=
          tensorLeft X ⋙ tensorLeft (D.summand p) ⋙ tensorRight (D.summand q)
        have : G.Additive := inferInstance
        let e1 : D.componentObj p q (X ⊗ Y) ≅
            ⨁ fun r : D.Idx × D.Idx ↦ G.obj (D.componentObj r.1 r.2 Y) :=
          eqToIso (D.componentObj_def p q (X ⊗ Y)) ≪≫
            G.mapIso (D.peirceIso Y) ≪≫
            biproductMapIso G (fun r : D.Idx × D.Idx ↦ D.componentObj r.1 r.2 Y)
        refine (isZero_biproduct_of_forall _ fun r ↦ ?_).of_iso e1
        change IsZero ((D.summand p ⊗ (X ⊗ D.componentObj r.1 r.2 Y)) ⊗ D.summand q)
        by_cases hr2 : r.2 = q
        · subst hr2
          let eTerm : (D.summand p ⊗ (X ⊗ D.componentObj r.1 r.2 Y)) ⊗ D.summand r.2 ≅
              (D.componentObj p r.1 X ⊗ D.componentObj r.1 r.2 Y) ⊗ D.summand r.2 := by
            have eA : D.componentObj r.1 r.2 Y ≅
                D.summand r.1 ⊗ D.componentObj r.1 r.2 Y :=
              eqToIso (D.componentObj_def r.1 r.2 Y) ≪≫
                ((((D.tensorSelfIso r.1).symm ⊗ᵢ Iso.refl Y) ≪≫
                  α_ (D.summand r.1) (D.summand r.1) Y) ⊗ᵢ Iso.refl (D.summand r.2)) ≪≫
                α_ (D.summand r.1) (D.summand r.1 ⊗ Y) (D.summand r.2) ≪≫
                (Iso.refl (D.summand r.1) ⊗ᵢ eqToIso (D.componentObj_def r.1 r.2 Y).symm)
            have eB : (D.summand p ⊗ X) ⊗ D.componentObj r.1 r.2 Y ≅
                D.componentObj p r.1 X ⊗ D.componentObj r.1 r.2 Y :=
              (Iso.refl (D.summand p ⊗ X) ⊗ᵢ eA) ≪≫
                (α_ (D.summand p ⊗ X) (D.summand r.1) (D.componentObj r.1 r.2 Y)).symm ≪≫
                (eqToIso (D.componentObj_def p r.1 X).symm ⊗ᵢ
                  Iso.refl (D.componentObj r.1 r.2 Y))
            exact ((α_ (D.summand p) X (D.componentObj r.1 r.2 Y)).symm ≪≫ eB) ⊗ᵢ
              Iso.refl (D.summand r.2)
          refine IsZero.of_iso
            (IsTwoSidedTensorIdeal.tensor_right (P := IsZero (C := A)) (D.summand r.2) ?_) eTerm
          rcases hpq with hp | hq
          · exact IsTwoSidedTensorIdeal.tensor_right _ (hX' p r.1 (Or.inl hp))
          · by_cases hr1 : r.1 ∈ J
            · exact IsTwoSidedTensorIdeal.tensor_left _
                ((hJ' r.1 hr1 r.2 hq).1 _ (D.component_componentObj r.1 r.2 Y))
            · exact IsTwoSidedTensorIdeal.tensor_right _ (hX' p r.1 (Or.inr hr1))
        · have h0 : IsZero (D.componentObj r.1 r.2 Y ⊗ D.summand q) :=
            D.isZero_tensor_componentObj_right (Ne.symm hr2) Y
          have eTerm : (D.summand p ⊗ (X ⊗ D.componentObj r.1 r.2 Y)) ⊗ D.summand q ≅
              (D.summand p ⊗ X) ⊗ (D.componentObj r.1 r.2 Y ⊗ D.summand q) :=
            ((α_ (D.summand p) X (D.componentObj r.1 r.2 Y)).symm ⊗ᵢ Iso.refl (D.summand q)) ≪≫
              α_ (D.summand p ⊗ X) (D.componentObj r.1 r.2 Y) (D.summand q)
          exact (IsTwoSidedTensorIdeal.tensor_left (D.summand p ⊗ X) h0).of_iso eTerm }
  exact {}

private lemma idealIndexSet_componentSum (D : UnitDecomposition A) (J : Set D.Idx) :
    idealIndexSet D (componentSum D J) = J := by
  ext i
  rw [mem_idealIndexSet_iff, componentSum_iff]
  constructor
  · intro hi
    by_contra hni
    have h0 : IsZero (D.componentObj i i (D.summand i)) := hi i i (Or.inl hni)
    rw [D.componentObj_def] at h0
    have e : (D.summand i ⊗ D.summand i) ⊗ D.summand i ≅ D.summand i :=
      (D.tensorSelfIso i ⊗ᵢ Iso.refl (D.summand i)) ≪≫ D.tensorSelfIso i
    have : Simple (D.summand i) := D.simple_summand i
    exact Simple.not_isZero (D.summand i) (h0.of_iso e.symm)
  · intro hi p q hpq
    rw [D.componentObj_def]
    rcases hpq with hp | hq
    · have hne : p ≠ i := fun h ↦ hp (h ▸ hi)
      exact IsTwoSidedTensorIdeal.tensor_right (D.summand q) (D.tensor_eq_zero_of_ne hne)
    · have hne : i ≠ q := fun h ↦ hq (h ▸ hi)
      exact (IsTwoSidedTensorIdeal.tensor_left (D.summand p) (D.tensor_eq_zero_of_ne hne)).of_iso
        (α_ (D.summand p) (D.summand i) (D.summand q))

/-- **Classification bijection** (`main.tex:1124`): Two-sided Serre tensor-ideals of `A` are in
bijection with admissible subsets of `D.Idx` via `P ↦ idealIndexSet D P` and
`J ↦ componentSum D J`. -/
noncomputable def twoSidedSerreTensorIdealEquivAdmissible [RightRigidCategory A]
    (D : UnitDecomposition A) :
    { P : ObjectProperty A // P.IsTwoSidedSerreTensorIdeal } ≃
      { J : Set D.Idx // IsAdmissibleIndexSet D J } where
  toFun P :=
    have := P.2
    ⟨idealIndexSet D P.1, isZero_component_cross_of_twoSidedSerreTensorIdeal D P.1⟩
  invFun J := ⟨componentSum D J.1, isTwoSidedSerreTensorIdeal_componentSum D J.1 J.2⟩
  left_inv P := by
    have := P.2
    exact Subtype.ext (twoSidedSerreTensorIdeal_eq_componentSum D P.1).symm
  right_inv J := Subtype.ext (idealIndexSet_componentSum D J.1)

/-- Distinct simple unit summands outside `idealIndexSet D P` remain pairwise non-isomorphic in
any Serre localization `T : A ⥤ B` (`main.tex:1126`). -/
theorem quotientUnitDecomposition_pairwise_not_iso [RightRigidCategory A]
    (D : UnitDecomposition A) (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal]
    {B : Type u'} [Category.{v'} B] [Preadditive B]
    (T : A ⥤ B) [T.Additive] [T.IsLocalization P.isoModSerre]
    {i j : { i : D.Idx // i ∉ idealIndexSet D P }} (hij : i ≠ j) :
    IsEmpty (T.obj (D.summand i.1) ≅ T.obj (D.summand j.1)) := by
  let J := idealIndexSet D P
  let Q : ObjectProperty A := componentSum D Jᶜ
  have hEq : (Q.ι ⋙ T).IsEquivalence := quotientRestriction_isEquivalence D P T
  have hQ_summand : ∀ k : { k : D.Idx // k ∉ J }, Q (D.summand k.1) := by
    intro k
    have hmem : k.1 ∈ idealIndexSet D (componentSum D Jᶜ) := by
      rw [idealIndexSet_componentSum]
      exact k.2
    exact (mem_idealIndexSet_iff D (componentSum D Jᶜ) k.1).mp hmem
  refine ⟨fun e ↦ ?_⟩
  have hff : (Q.ι ⋙ T).FullyFaithful := Functor.FullyFaithful.ofFullyFaithful (Q.ι ⋙ T)
  let eA : (⟨D.summand i.1, hQ_summand i⟩ : Q.FullSubcategory) ≅
      ⟨D.summand j.1, hQ_summand j⟩ := hff.preimageIso e
  exact (D.pairwise_not_iso (Subtype.coe_ne_coe.mpr hij)).false (Q.ι.mapIso eA)

/-- The unit isomorphism `𝟙_ B ≅ ⨁_{i ∉ J} T (1_i)` for a monoidal Serre localization
`T : A ⥤ B` (`main.tex:1126`). -/
noncomputable def quotientUnitDecomposition_unitIso
    (D : UnitDecomposition A) (P : ObjectProperty A) [P.IsSerreClass]
    {B : Type u'} [Category.{v'} B] [Abelian B] [MonoidalCategory B]
    (T : A ⥤ B) [T.Additive] [T.IsLocalization P.isoModSerre] [T.Monoidal] :
    𝟙_ B ≅ ⨁ fun i : { i : D.Idx // i ∉ idealIndexSet D P } ↦ T.obj (D.summand i.1) := by
  let _ : DecidablePred (fun i : D.Idx ↦ i ∉ idealIndexSet D P) := Classical.decPred _
  exact Functor.Monoidal.εIso T ≪≫
    T.mapIso D.unitIso ≪≫
    biproductMapIso T D.summand ≪≫
    biproductSubtypeIso (fun i ↦ T.obj (D.summand i)) (fun i ↦ i ∉ idealIndexSet D P)
      (fun i hi ↦ (isZero_obj_iff T (D.summand i)).mpr (by simpa using hi))

/-- **Unit decomposition of `A / C`** (`main.tex:1126`): For a two-sided Serre tensor-ideal `P`
and a monoidal Serre localization `T : A ⥤ B`, the tensor unit `𝟙_ B` decomposes as the direct
sum of the simple objects `T.obj (D.summand i)` for `i ∉ idealIndexSet D P`. -/
@[expose]
noncomputable def quotientUnitDecomposition [RightRigidCategory A]
    (D : UnitDecomposition A) (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal]
    {B : Type u'} [Category.{v'} B] [Abelian B] [MonoidalCategory B]
    (T : A ⥤ B) [T.Additive] [T.IsLocalization P.isoModSerre] [T.Monoidal] :
    UnitDecomposition B where
  Idx := { i : D.Idx // i ∉ idealIndexSet D P }
  fintypeIdx := @Subtype.fintype D.Idx (fun i ↦ i ∉ idealIndexSet D P) (Classical.decPred _)
    D.fintypeIdx
  decEqIdx := inferInstance
  summand i := T.obj (D.summand i.1)
  simple_summand i :=
    have : Simple (D.summand i.1) := D.simple_summand i.1
    simple_obj_of_simple_of_not_mem T ((mem_idealIndexSet_iff D P i.1).not.mp i.2)
  pairwise_not_iso hij := quotientUnitDecomposition_pairwise_not_iso D P T hij
  unitIso := quotientUnitDecomposition_unitIso D P T

/-- The Peirce component objects of `quotientUnitDecomposition` satisfy
`(1_i ⊗ T X) ⊗ 1_j ≅ T ((1_i ⊗ X) ⊗ 1_j)` (`main.tex:1126`). -/
noncomputable def quotientUnitDecomposition_componentObj_iso [RightRigidCategory A]
    (D : UnitDecomposition A) (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal]
    {B : Type u'} [Category.{v'} B] [Abelian B] [MonoidalCategory B]
    (T : A ⥤ B) [T.Additive] [T.IsLocalization P.isoModSerre] [T.Monoidal]
    (i j : (quotientUnitDecomposition D P T).Idx) (X : A) :
    (quotientUnitDecomposition D P T).componentObj i j (T.obj X) ≅
      T.obj (D.componentObj i.1 j.1 X) :=
  eqToIso ((quotientUnitDecomposition D P T).componentObj_def i j (T.obj X)) ≪≫
    (Functor.Monoidal.μIso T (D.summand i.1) X ⊗ᵢ Iso.refl (T.obj (D.summand j.1))) ≪≫
    Functor.Monoidal.μIso T (D.summand i.1 ⊗ X) (D.summand j.1) ≪≫
    T.mapIso (eqToIso (D.componentObj_def i.1 j.1 X).symm)

private lemma mem_of_compl_of_essentialImage [RightRigidCategory A]
    (D : UnitDecomposition A) (P P' : ObjectProperty A)
    [P.IsTwoSidedSerreTensorIdeal] [P'.IsTwoSidedSerreTensorIdeal]
    {B : Type u'} [Category.{v'} B] [Preadditive B]
    (T : A ⥤ B) [T.Additive] [T.IsLocalization P.isoModSerre]
    {X : A} (hX : componentSum D (idealIndexSet D P)ᶜ X)
    (hY : essentialImage T P' (T.obj X)) : P' X := by
  obtain ⟨Z, hP'Z, ⟨eZ⟩⟩ := hY
  obtain ⟨Z', _, hZ'Q, _, ⟨eSplit⟩, ⟨eTZ'⟩⟩ :=
    exists_biprod_splitting_of_twoSidedSerreTensorIdeal D P T Z
  have hP'Z' : P' Z' := P'.prop_of_mono (biprod.inl ≫ eSplit.inv) hP'Z
  let Q := componentSum D (idealIndexSet D P)ᶜ
  have : (Q.ι ⋙ T).IsEquivalence := quotientRestriction_isEquivalence D P T
  have hff : (Q.ι ⋙ T).FullyFaithful := Functor.FullyFaithful.ofFullyFaithful (Q.ι ⋙ T)
  let eA : (⟨Z', hZ'Q⟩ : Q.FullSubcategory) ≅ ⟨X, hX⟩ := hff.preimageIso (eTZ'.trans eZ)
  exact P'.prop_of_iso (Q.ι.mapIso eA) hP'Z'

/-- **Image of another two-sided Serre tensor-ideal (Peirce formula)** (`main.tex:1128`): For two
two-sided Serre tensor-ideals `P, P'` of `A` with index sets `J, J'`, the essential image of `P'`
in `A / P` equals the component sum for `J' \ J`. -/
theorem essentialImage_eq_componentSum_quotientUnitDecomposition [RightRigidCategory A]
    (D : UnitDecomposition A) (P P' : ObjectProperty A)
    [P.IsTwoSidedSerreTensorIdeal] [P'.IsTwoSidedSerreTensorIdeal]
    {B : Type u'} [Category.{v'} B] [Abelian B] [MonoidalCategory B]
    (T : A ⥤ B) [T.Additive] [T.IsLocalization P.isoModSerre] [T.Monoidal] :
    essentialImage T P' =
      componentSum (quotientUnitDecomposition D P T)
        { i | i.1 ∈ idealIndexSet D P' } := by
  let Dq := quotientUnitDecomposition D P T
  let J := idealIndexSet D P
  let J' := idealIndexSet D P'
  let Q := componentSum D Jᶜ
  have hPeq : P = componentSum D J := twoSidedSerreTensorIdeal_eq_componentSum D P
  have hP_to : ∀ Z : A, P Z → componentSum D J Z := fun Z hZ ↦ hPeq ▸ hZ
  have hP'eq : P' = componentSum D J' := twoSidedSerreTensorIdeal_eq_componentSum D P'
  have hEq : (Q.ι ⋙ T).IsEquivalence := quotientRestriction_isEquivalence D P T
  ext Y
  obtain ⟨⟨X, hXQ⟩, ⟨eY⟩⟩ := Functor.EssSurj.mem_essImage (F := Q.ι ⋙ T) Y
  have hXQ' := (componentSum_iff D Jᶜ X).mp hXQ
  have hcompIso : ∀ (p q : Dq.Idx),
      Dq.componentObj p q Y ≅ T.obj (D.componentObj p.1 q.1 X) := fun p q ↦
    eqToIso (Dq.componentObj_def p q Y) ≪≫
      ((Iso.refl (Dq.summand p) ⊗ᵢ eY.symm) ⊗ᵢ Iso.refl (Dq.summand q)) ≪≫
      eqToIso (Dq.componentObj_def p q (T.obj X)).symm ≪≫
      quotientUnitDecomposition_componentObj_iso D P T p q X
  have hzeroIff : ∀ (p q : Dq.Idx),
      IsZero (Dq.componentObj p q Y) ↔ IsZero (D.componentObj p.1 q.1 X) := by
    intro p q
    constructor
    · intro h0
      have hT0 : IsZero (T.obj (D.componentObj p.1 q.1 X)) := h0.of_iso (hcompIso p q).symm
      have hP0 : P (D.componentObj p.1 q.1 X) := (isZero_obj_iff T _).mp hT0
      have hQ0 : Q (D.componentObj p.1 q.1 X) :=
        componentSum_componentObj_of_mem D Jᶜ p.2 q.2 X
      exact isZero_of_componentSum_of_compl D J (hP_to _ hP0) hQ0
    · intro h0
      exact (T.map_isZero h0).of_iso (hcompIso p q)
  rw [componentSum_iff]
  constructor
  · intro hY p q hpq
    have hY' : essentialImage T P' (T.obj X) := by
      obtain ⟨Z, hP'Z, ⟨eZ⟩⟩ := hY
      exact ⟨Z, hP'Z, ⟨eZ.trans eY.symm⟩⟩
    have hP'X : P' X := mem_of_compl_of_essentialImage D P P' T hXQ hY'
    rw [hP'eq, componentSum_iff] at hP'X
    exact (hzeroIff p q).mpr (hP'X p.1 q.1 hpq)
  · intro hY
    refine ⟨X, ?_, ⟨eY⟩⟩
    rw [hP'eq, componentSum_iff]
    intro p q hpq
    by_cases hpJ : p ∈ J
    · exact hXQ' p q (Or.inl (by simpa using hpJ))
    · by_cases hqJ : q ∈ J
      · exact hXQ' p q (Or.inr (by simpa using hqJ))
      · exact (hzeroIff ⟨p, hpJ⟩ ⟨q, hqJ⟩).mp (hY ⟨p, hpJ⟩ ⟨q, hqJ⟩ hpq)

/-- The index set `J' \ J` is admissible for the quotient unit decomposition
(`main.tex:1128`). -/
theorem isAdmissibleIndexSet_quotient_diff [RightRigidCategory A]
    (D : UnitDecomposition A) (P P' : ObjectProperty A)
    [P.IsTwoSidedSerreTensorIdeal] [P'.IsTwoSidedSerreTensorIdeal]
    {B : Type u'} [Category.{v'} B] [Abelian B] [MonoidalCategory B]
    (T : A ⥤ B) [T.Additive] [T.IsLocalization P.isoModSerre] [T.Monoidal] :
    IsAdmissibleIndexSet (quotientUnitDecomposition D P T)
      { i | i.1 ∈ idealIndexSet D P' } := by
  let Dq := quotientUnitDecomposition D P T
  let J := idealIndexSet D P
  let J' := idealIndexSet D P'
  let Q := componentSum D Jᶜ
  have hPeq : P = componentSum D J := twoSidedSerreTensorIdeal_eq_componentSum D P
  have hP_to : ∀ Z : A, P Z → componentSum D J Z := fun Z hZ ↦ hPeq ▸ hZ
  have hadm' := (isAdmissibleIndexSet_iff D J').mp
    (isZero_component_cross_of_twoSidedSerreTensorIdeal D P')
  have hEq : (Q.ι ⋙ T).IsEquivalence := quotientRestriction_isEquivalence D P T
  have hlift : ∀ (a b : Dq.Idx) (Y : B), Dq.component a b Y →
      ∃ X : A, D.component a.1 b.1 X ∧ Nonempty (T.obj X ≅ Y) := by
    intro a b Y hY
    obtain ⟨⟨X, hXQ⟩, ⟨eY⟩⟩ := Functor.EssSurj.mem_essImage (F := Q.ι ⋙ T) Y
    have hXQ' := (componentSum_iff D Jᶜ X).mp hXQ
    refine ⟨X, (D.component_iff a.1 b.1 X).mpr fun p q hpq ↦ ?_, ⟨eY⟩⟩
    rw [← D.componentObj_def]
    by_cases hpJ : p ∈ J
    · exact hXQ' p q (Or.inl (by simpa using hpJ))
    · by_cases hqJ : q ∈ J
      · exact hXQ' p q (Or.inr (by simpa using hqJ))
      · let p' : Dq.Idx := ⟨p, hpJ⟩
        let q' : Dq.Idx := ⟨q, hqJ⟩
        have hpq' : p' ≠ a ∨ q' ≠ b := by
          rcases hpq with hp | hq
          · exact Or.inl fun h ↦ hp (congrArg Subtype.val h)
          · exact Or.inr fun h ↦ hq (congrArg Subtype.val h)
        have h0 : IsZero (Dq.componentObj p' q' Y) := by
          rw [Dq.componentObj_def]
          exact (Dq.component_iff a b Y).mp hY p' q' hpq'
        have eComp : Dq.componentObj p' q' Y ≅ T.obj (D.componentObj p q X) :=
          eqToIso (Dq.componentObj_def p' q' Y) ≪≫
            ((Iso.refl (Dq.summand p') ⊗ᵢ eY.symm) ⊗ᵢ Iso.refl (Dq.summand q')) ≪≫
            eqToIso (Dq.componentObj_def p' q' (T.obj X)).symm ≪≫
            quotientUnitDecomposition_componentObj_iso D P T p' q' X
        have hT0 : IsZero (T.obj (D.componentObj p q X)) := h0.of_iso eComp.symm
        have hP0 : P (D.componentObj p q X) := (isZero_obj_iff T _).mp hT0
        have hQ0 : Q (D.componentObj p q X) := componentSum_componentObj_of_mem D Jᶜ hpJ hqJ X
        exact isZero_of_componentSum_of_compl D J (hP_to _ hP0) hQ0
  rw [isAdmissibleIndexSet_iff]
  intro i hi k hk
  constructor
  · intro Y hY
    obtain ⟨X, hX, ⟨eY⟩⟩ := hlift i k Y hY
    exact (T.map_isZero ((hadm' i.1 hi k.1 hk).1 X hX)).of_iso eY.symm
  · intro Y hY
    obtain ⟨X, hX, ⟨eY⟩⟩ := hlift k i Y hY
    exact (T.map_isZero ((hadm' i.1 hi k.1 hk).2 X hX)).of_iso eY.symm

/-- **Image of another two-sided Serre tensor-ideal** (`main.tex:1128`): For two two-sided Serre
tensor-ideals `P, P'` of `A` and a monoidal Serre localization `T : A ⥤ B`, the essential image
of `P'` in `B` is a two-sided Serre tensor-ideal of `B`. -/
theorem isTwoSidedSerreTensorIdeal_essentialImage [RightRigidCategory A]
    (D : UnitDecomposition A) (P P' : ObjectProperty A)
    [P.IsTwoSidedSerreTensorIdeal] [P'.IsTwoSidedSerreTensorIdeal]
    {B : Type u'} [Category.{v'} B] [Abelian B] [MonoidalCategory B]
    (T : A ⥤ B) [T.Additive] [T.IsLocalization P.isoModSerre] [T.Monoidal] :
    (essentialImage T P').IsTwoSidedSerreTensorIdeal := by
  let Q : ObjectProperty A := componentSum D (idealIndexSet D P)ᶜ
  have : Q.IsSerreClass := isSerreClass_componentSum D (idealIndexSet D P)ᶜ
  have hPeq : P = componentSum D (idealIndexSet D P) :=
    twoSidedSerreTensorIdeal_eq_componentSum D P
  have hPQ0 : ∀ {Y : A}, P Y → Q Y → IsZero Y := fun hPY hQY ↦ by
    rw [hPeq] at hPY
    exact isZero_of_componentSum_of_compl D (idealIndexSet D P) hPY hQY
  have hEq : (Q.ι ⋙ T).IsEquivalence := quotientRestriction_isEquivalence D P T
  have hff : (Q.ι ⋙ T).FullyFaithful := Functor.FullyFaithful.ofFullyFaithful (Q.ι ⋙ T)
  have hmono_of_T : ∀ {X₁ X₂ : Q.FullSubcategory} (f : X₁ ⟶ X₂),
      Mono (T.map f.hom) → Mono f.hom := by
    intro X₁ X₂ f hf
    have hPker : P (kernel f.hom) := (mono_map_iff T f.hom).mp hf
    have hQker : Q (kernel f.hom) := Q.prop_of_mono (kernel.ι f.hom) X₁.property
    exact Abelian.mono_of_kernel_ι_eq_zero f.hom ((hPQ0 hPker hQker).eq_of_src _ _)
  have hepi_of_T : ∀ {X₁ X₂ : Q.FullSubcategory} (f : X₁ ⟶ X₂),
      Epi (T.map f.hom) → Epi f.hom := by
    intro X₁ X₂ f hf
    have hPcok : P (cokernel f.hom) := (epi_map_iff T f.hom).mp hf
    have hQcok : Q (cokernel f.hom) := Q.prop_of_epi (cokernel.π f.hom) X₂.property
    exact Abelian.epi_of_cokernel_π_eq_zero f.hom ((hPQ0 hPcok hQcok).eq_of_tgt _ _)
  have hserre : (essentialImage T P').IsSerreClass :=
    { exists_zero := ⟨0, isZero_zero B, ⟨0, P'.prop_zero, ⟨T.mapZeroObject⟩⟩⟩
      prop_of_mono := fun {Y₁ Y₂} f hf hY₂ ↦ by
        obtain ⟨X₁, ⟨e₁⟩⟩ := Functor.EssSurj.mem_essImage (F := Q.ι ⋙ T) Y₁
        obtain ⟨X₂, ⟨e₂⟩⟩ := Functor.EssSurj.mem_essImage (F := Q.ι ⋙ T) Y₂
        let g : X₁ ⟶ X₂ := hff.preimage (e₁.hom ≫ f ≫ e₂.inv)
        have hg_map : T.map g.hom = e₁.hom ≫ f ≫ e₂.inv := hff.map_preimage _
        have : Mono (T.map g.hom) := by rw [hg_map]; exact inferInstance
        have : Mono g.hom := hmono_of_T g inferInstance
        have hY₂' : essentialImage T P' (T.obj X₂.obj) := by
          obtain ⟨Z, hP'Z, ⟨eZ⟩⟩ := hY₂
          exact ⟨Z, hP'Z, ⟨eZ.trans e₂.symm⟩⟩
        have hP'X₂ : P' X₂.obj := mem_of_compl_of_essentialImage D P P' T X₂.property hY₂'
        exact ⟨X₁.obj, P'.prop_of_mono g.hom hP'X₂, ⟨e₁⟩⟩
      prop_of_epi := fun {Y₁ Y₂} f hf hY₁ ↦ by
        obtain ⟨X₁, ⟨e₁⟩⟩ := Functor.EssSurj.mem_essImage (F := Q.ι ⋙ T) Y₁
        obtain ⟨X₂, ⟨e₂⟩⟩ := Functor.EssSurj.mem_essImage (F := Q.ι ⋙ T) Y₂
        let g : X₁ ⟶ X₂ := hff.preimage (e₁.hom ≫ f ≫ e₂.inv)
        have hg_map : T.map g.hom = e₁.hom ≫ f ≫ e₂.inv := hff.map_preimage _
        have : Epi (T.map g.hom) := by rw [hg_map]; exact inferInstance
        have : Epi g.hom := hepi_of_T g inferInstance
        have hY₁' : essentialImage T P' (T.obj X₁.obj) := by
          obtain ⟨Z, hP'Z, ⟨eZ⟩⟩ := hY₁
          exact ⟨Z, hP'Z, ⟨eZ.trans e₁.symm⟩⟩
        have hP'X₁ : P' X₁.obj := mem_of_compl_of_essentialImage D P P' T X₁.property hY₁'
        exact ⟨X₂.obj, P'.prop_of_epi g.hom hP'X₁, ⟨e₂⟩⟩
      prop_X₂_of_shortExact := fun {S} hS h₁ h₃ ↦ by
        obtain ⟨X₁, ⟨e₁⟩⟩ := Functor.EssSurj.mem_essImage (F := Q.ι ⋙ T) S.X₁
        obtain ⟨X₂, ⟨e₂⟩⟩ := Functor.EssSurj.mem_essImage (F := Q.ι ⋙ T) S.X₂
        obtain ⟨X₃, ⟨e₃⟩⟩ := Functor.EssSurj.mem_essImage (F := Q.ι ⋙ T) S.X₃
        let f : X₁ ⟶ X₂ := hff.preimage (e₁.hom ≫ S.f ≫ e₂.inv)
        let g : X₂ ⟶ X₃ := hff.preimage (e₂.hom ≫ S.g ≫ e₃.inv)
        have hf_map : T.map f.hom = e₁.hom ≫ S.f ≫ e₂.inv := hff.map_preimage _
        have hg_map : T.map g.hom = e₂.hom ≫ S.g ≫ e₃.inv := hff.map_preimage _
        have hfg : f.hom ≫ g.hom = 0 := by
          have hTfg : T.map (f.hom ≫ g.hom) = 0 := by
            rw [T.map_comp, hf_map, hg_map]
            simp [Category.assoc]
          have h0 : (Q.ι ⋙ T).map (f ≫ g) = (Q.ι ⋙ T).map 0 := by
            simpa using hTfg
          exact congrArg InducedCategory.Hom.hom (hff.map_injective h0)
        have : Mono (T.map f.hom) := by rw [hf_map]; have := hS.mono_f; exact inferInstance
        have hf_mono : Mono f.hom := hmono_of_T f inferInstance
        have : Epi (T.map g.hom) := by rw [hg_map]; have := hS.epi_g; exact inferInstance
        have hg_epi : Epi g.hom := hepi_of_T g inferInstance
        let SA : ShortComplex A := ShortComplex.mk f.hom g.hom hfg
        have hSA_iso : SA.map T ≅ S :=
          ShortComplex.isoMk e₁ e₂ e₃ (by simp [SA, hf_map]) (by simp [SA, hg_map])
        have hT_ex : (SA.map T).Exact := (ShortComplex.exact_iff_of_iso hSA_iso).mpr hS.exact
        have : PreservesFiniteLimits T := SerreClassLocalization.preservesFiniteLimits T P
        have : PreservesFiniteColimits T := SerreClassLocalization.preservesFiniteColimits T P
        have hT_hom0 : IsZero (T.obj SA.homology) := by
          have eH : T.obj SA.homology ≅ (SA.map T).homology :=
            (SA.mapHomologyIso T).symm
          exact ((ShortComplex.exact_iff_isZero_homology (SA.map T)).mp hT_ex).of_iso eH
        have hP_hom : P SA.homology := (isZero_obj_iff T SA.homology).mp hT_hom0
        have hQ_hom : Q SA.homology := by
          have hQ_cyc : Q SA.cycles := Q.prop_of_mono SA.iCycles X₂.property
          exact Q.prop_of_epi SA.homologyπ hQ_cyc
        have hSA_se : SA.ShortExact :=
          { exact := (ShortComplex.exact_iff_isZero_homology SA).mpr (hPQ0 hP_hom hQ_hom)
            mono_f := hf_mono
            epi_g := hg_epi }
        have hP'₁ : P' X₁.obj := by
          obtain ⟨Z, hP'Z, ⟨eZ⟩⟩ := h₁
          exact mem_of_compl_of_essentialImage D P P' T X₁.property ⟨Z, hP'Z, ⟨eZ.trans e₁.symm⟩⟩
        have hP'₃ : P' X₃.obj := by
          obtain ⟨Z, hP'Z, ⟨eZ⟩⟩ := h₃
          exact mem_of_compl_of_essentialImage D P P' T X₃.property ⟨Z, hP'Z, ⟨eZ.trans e₃.symm⟩⟩
        exact ⟨X₂.obj, P'.prop_X₂_of_shortExact hSA_se hP'₁ hP'₃, ⟨e₂⟩⟩ }
  have hten : (essentialImage T P').IsTwoSidedTensorIdeal :=
    { tensor_left := fun Y {W} hW ↦ by
        have : T.EssSurj := Localization.essSurj T P.isoModSerre
        obtain ⟨X, hP'X, ⟨eX⟩⟩ := hW
        let Z := T.objPreimage Y
        let eZ : T.obj Z ≅ Y := T.objObjPreimageIso Y
        exact ⟨Z ⊗ X, IsTwoSidedTensorIdeal.tensor_left Z hP'X,
          ⟨(Functor.Monoidal.μIso T Z X).symm ≪≫ (eZ ⊗ᵢ eX)⟩⟩
      tensor_right := fun {W} Y hW ↦ by
        have : T.EssSurj := Localization.essSurj T P.isoModSerre
        obtain ⟨X, hP'X, ⟨eX⟩⟩ := hW
        let Z := T.objPreimage Y
        let eZ : T.obj Z ≅ Y := T.objObjPreimageIso Y
        exact ⟨X ⊗ Z, IsTwoSidedTensorIdeal.tensor_right Z hP'X,
          ⟨(Functor.Monoidal.μIso T X Z).symm ≪≫ (eX ⊗ᵢ eZ)⟩⟩ }
  exact {}

end Prop4_16AndQuotientStructure

end Papers.arxiv_2403_06244
