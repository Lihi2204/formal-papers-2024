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

public import Papers.arxiv_2403_06244.Preliminaries
public import PaperLib.CategoryTheory.Monoidal.MultiringUnitDecomposition
public import Mathlib.CategoryTheory.Monoidal.Functor

import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Simple

/-!
# Tensor-Ideals, Triviality for Tensor Categories, and Peirce Characterization

This module formalizes Theorem 2.7, Propositions 4.11 and 4.12, Lemma 4.14, and Proposition 4.15
(characterization of two-sided Serre tensor-ideals via Peirce components) of Zhenbang Zuo and
Gongxiang Liu, *Quotient Category of a Multiring Category* (`arXiv:2403.06244`), on canonical
`Mathlib` and `PaperLib` carriers under standard Lean axioms. The companion module
`Papers.arxiv_2403_06244.ComponentDecomposition` develops the quotient equivalence,
Proposition 4.16, the classification bijection, the quotient unit decomposition, and essential
images of two-sided Serre tensor-ideals.

## Main declarations

* `Papers.arxiv_2403_06244.simple_unit_of_isRingCategory_with_leftDuals` and
  `Papers.arxiv_2403_06244.exists_unitDecomposition_of_isMultiringCategory_with_leftDuals`:
  Theorem 2.7 (EGNO Theorem 4.3.8) on simplicity and semisimple decomposition of the unit object.
* `Papers.arxiv_2403_06244.twoSidedSerreTensorIdeal_trivial_of_isTensorCategory` and
  `Papers.arxiv_2403_06244.quotient_of_isTensorCategory_isZero_or_equiv`: Proposition 4.11
  showing every two-sided Serre tensor-ideal of a tensor category is trivial, so the quotient is
  either zero or equivalent to the original category.
* `Papers.arxiv_2403_06244.serreClass_trivial_of_monoidal_canonFunctor`: Proposition 4.12
  showing that if a Serre localization functor on a tensor category is monoidal, then the Serre
  subcategory is trivial.
* `Papers.arxiv_2403_06244.imageEvIsoSummand`,
  `Papers.arxiv_2403_06244.component_inter_ideal_dichotomy`,
  `Papers.arxiv_2403_06244.component_le_of_nonzero_mem_component`, and
  `Papers.arxiv_2403_06244.mem_iff_forall_componentObj_mem`: Lemma 4.14 and its Peirce
  consequences for two-sided Serre tensor-ideals.
* `Papers.arxiv_2403_06244.idealIndexSet`,
  `Papers.arxiv_2403_06244.componentSum`,
  `Papers.arxiv_2403_06244.IsAdmissibleIndexSet`,
  `Papers.arxiv_2403_06244.isSerreClass_componentSum`,
  `Papers.arxiv_2403_06244.isZero_component_cross_of_twoSidedSerreTensorIdeal`, and
  `Papers.arxiv_2403_06244.twoSidedSerreTensorIdeal_eq_componentSum`: Proposition 4.15 and
  the Peirce characterization of two-sided Serre tensor-ideals.
-/

public section

universe w v u v' u'

namespace Papers.arxiv_2403_06244

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.ObjectProperty PaperLib.CategoryTheory.MultiringUnit ZeroObject

local instance instHasFiniteBiproducts (C : Type*) [Category* C] [Abelian C] :
    HasFiniteBiproducts C :=
  Abelian.hasFiniteBiproducts

local instance instHasBinaryBiproducts (C : Type*) [Category* C] [Abelian C] :
    HasBinaryBiproducts C :=
  Abelian.hasBinaryBiproducts

section PrivateHelpers

variable {A : Type u} [Category.{v} A]

private lemma evaluation_ne_zero_of_not_isZero [Preadditive A] [MonoidalCategory A]
    [MonoidalPreadditive A] [RightRigidCategory A] {X : A} (hX : ¬ IsZero X) :
    ε_ X (Xᘁ) ≠ 0 := by
  intro h0
  apply hX
  rw [IsZero.iff_id_eq_zero]
  have hzz := ExactPairing.evaluation_coevaluation (X := X) (Y := Xᘁ)
  rw [h0, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at hzz
  have h1 : (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom =
      (λ_ X).inv ≫ 0 ≫ (ρ_ X).hom := by
    rw [← hzz]
  simpa [Category.assoc] using h1

private lemma coevaluation_ne_zero_of_not_isZero [Preadditive A] [MonoidalCategory A]
    [MonoidalPreadditive A] [RightRigidCategory A] {X : A} (hX : ¬ IsZero X) :
    η_ X (Xᘁ) ≠ 0 := by
  intro h0
  apply hX
  rw [IsZero.iff_id_eq_zero]
  have hzz := ExactPairing.evaluation_coevaluation (X := X) (Y := Xᘁ)
  rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp] at hzz
  have h1 : (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom =
      (λ_ X).inv ≫ 0 ≫ (ρ_ X).hom := by
    rw [← hzz]
  simpa [Category.assoc] using h1

private lemma isZero_of_epi_from_isZero [Preadditive A] {X Y : A} (f : X ⟶ Y) [Epi f]
    (hX : IsZero X) : IsZero Y := by
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi f).mp
  rw [Category.comp_id, comp_zero]
  exact hX.eq_of_src _ _

/-- A Serre subcategory of an abelian category is closed under finite biproducts. -/
theorem prop_biproduct_of_serre [Abelian A] {P : ObjectProperty A} [P.IsSerreClass]
    {ι : Type*} [Finite ι] (F : ι → A) [HasBiproduct F] (hF : ∀ i, P (F i)) : P (⨁ F) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin ι
  let G : Fin n → A := fun i ↦ F (eqv.symm i)
  have hG : ∀ i : Fin n, P (G i) := fun i ↦ hF (eqv.symm i)
  let eFin : (⨁ G) ≅ ⨁ F :=
    { hom := biproduct.desc fun i ↦ biproduct.ι F (eqv.symm i)
      inv := biproduct.lift fun i ↦ biproduct.π F (eqv.symm i)
      hom_inv_id := by
        apply biproduct.hom_ext'
        intro i
        apply biproduct.hom_ext
        intro j
        by_cases hij : i = j
        · subst hij; simp [G]
        · have hne : eqv.symm i ≠ eqv.symm j := fun h ↦ hij (eqv.symm.injective h)
          simp [biproduct.ι_π_ne _ hne, biproduct.ι_π_ne _ hij]
      inv_hom_id := by
        rw [biproduct.lift_desc, ← biproduct.total]
        exact Fintype.sum_equiv eqv.symm
          (fun i ↦ biproduct.π F (eqv.symm i) ≫ biproduct.ι F (eqv.symm i))
          (fun j ↦ biproduct.π F j ≫ biproduct.ι F j) fun _ ↦ rfl }
  refine P.prop_of_iso eFin ?_
  suffices ∀ (s : Finset (Fin n)), P (⨁ fun i : s ↦ G i.1) by
    let e : (⨁ fun i : (Finset.univ : Finset (Fin n)) ↦ G i.1) ≅ ⨁ G :=
      { hom := biproduct.desc fun i ↦ biproduct.ι G i.1
        inv := biproduct.lift fun (i : (Finset.univ : Finset (Fin n))) ↦ biproduct.π G i.1
        hom_inv_id := by
          apply biproduct.hom_ext'
          intro i
          apply biproduct.hom_ext
          intro j
          by_cases hij : i = j
          · subst hij; simp
          · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
            simp [biproduct.ι_π_ne _ hne, biproduct.ι_π_ne _ hij]
        inv_hom_id := by
          rw [biproduct.lift_desc, ← biproduct.total]
          exact (Finset.sum_subtype (Finset.univ : Finset (Fin n)) (fun _ ↦ Iff.rfl)
            (fun i ↦ biproduct.π G i ≫ biproduct.ι G i)).symm }
    exact P.prop_of_iso e (this Finset.univ)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h0 : IsZero (⨁ fun i : (∅ : Finset (Fin n)) ↦ G i.1) := by
      rw [IsZero.iff_id_eq_zero]
      apply biproduct.hom_ext
      intro i
      exact absurd i.2 (Finset.notMem_empty i.1)
    exact P.prop_of_isZero h0
  | @insert a s ha ih =>
    let t : Finset (Fin n) := insert a s
    let e : (G a ⊞ ⨁ fun i : s ↦ G i.1) ≅ ⨁ fun i : t ↦ G i.1 :=
      { hom := biprod.desc (biproduct.ι (fun i : t ↦ G i.1) ⟨a, Finset.mem_insert_self a s⟩)
          (biproduct.desc fun i : s ↦
            biproduct.ι (fun k : t ↦ G k.1) ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        inv := biprod.lift (biproduct.π (fun i : t ↦ G i.1) ⟨a, Finset.mem_insert_self a s⟩)
          (biproduct.lift fun i : s ↦
            biproduct.π (fun k : t ↦ G k.1) ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        hom_inv_id := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext
            · simp
            · apply biproduct.hom_ext
              intro j
              have hne : (⟨a, Finset.mem_insert_self a s⟩ : t) ≠
                  ⟨j.1, Finset.mem_insert_of_mem j.2⟩ := by
                intro h
                have hval : a = j.1 := congrArg (Subtype.val : t → Fin n) h
                exact ha (hval.symm ▸ j.2)
              simp [biproduct.ι_π_ne _ hne]
          · apply biproduct.hom_ext'
            intro i
            apply biprod.hom_ext
            · have hne : (⟨i.1, Finset.mem_insert_of_mem i.2⟩ : t) ≠
                  ⟨a, Finset.mem_insert_self a s⟩ := by
                intro h
                have hval : i.1 = a := congrArg (Subtype.val : t → Fin n) h
                exact ha (hval ▸ i.2)
              simp [biproduct.ι_π_ne _ hne]
            · apply biproduct.hom_ext
              intro j
              by_cases hij : i = j
              · subst hij; simp
              · have hne : (⟨i.1, Finset.mem_insert_of_mem i.2⟩ : t) ≠
                    ⟨j.1, Finset.mem_insert_of_mem j.2⟩ := by
                  intro h
                  have hval : i.1 = j.1 := congrArg (Subtype.val : t → Fin n) h
                  exact hij (Subtype.ext hval)
                simp [biproduct.ι_π_ne _ hne, biproduct.ι_π_ne _ hij]
        inv_hom_id := by
          rw [biprod.lift_desc, biproduct.lift_desc, ← biproduct.total]
          let g : Fin n → ((⨁ fun i : t ↦ G i.1) ⟶ (⨁ fun i : t ↦ G i.1)) :=
            fun x ↦ if hx : x ∈ t then
              biproduct.π (fun i : t ↦ G i.1) ⟨x, hx⟩ ≫
                biproduct.ι (fun i : t ↦ G i.1) ⟨x, hx⟩
            else 0
          have hg_t : (∑ k : t, biproduct.π (fun i : t ↦ G i.1) k ≫
              biproduct.ι (fun i : t ↦ G i.1) k) = ∑ x ∈ t, g x := by
            rw [Finset.sum_subtype t (fun _ ↦ Iff.rfl) g]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [g, k.2]
          have hg_s : (∑ i : s,
              biproduct.π (fun k : t ↦ G k.1) ⟨i.1, Finset.mem_insert_of_mem i.2⟩ ≫
              biproduct.ι (fun k : t ↦ G k.1) ⟨i.1, Finset.mem_insert_of_mem i.2⟩) =
              ∑ x ∈ s, g x := by
            rw [Finset.sum_subtype s (fun _ ↦ Iff.rfl) g]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hit : i.1 ∈ t := Finset.mem_insert_of_mem i.2
            simp [g, hit]
          have hg_a : biproduct.π (fun i : t ↦ G i.1) ⟨a, Finset.mem_insert_self a s⟩ ≫
              biproduct.ι (fun i : t ↦ G i.1) ⟨a, Finset.mem_insert_self a s⟩ = g a := by
            have hat : a ∈ t := Finset.mem_insert_self a s
            simp [g, hat]
          rw [hg_t, hg_s, hg_a]
          exact (Finset.sum_insert ha).symm }
    let Y : A := ⨁ fun i : s ↦ G i.1
    have hbip : P (G a ⊞ Y) := by
      let S : ShortComplex A :=
        ShortComplex.mk (X₁ := G a) (X₂ := G a ⊞ Y) (X₃ := Y) biprod.inl biprod.snd biprod.inl_snd
      have hS : S.ShortExact :=
        { exact := S.exact_of_g_is_cokernel <|
            CokernelCofork.IsColimit.ofπ S.g S.zero (fun w _ ↦ biprod.inr ≫ w)
              (fun w h ↦ by
                change biprod.inl ≫ w = 0 at h
                have htot := congrArg (· ≫ w) (biprod.total (X := G a) (Y := Y))
                simp only [Preadditive.add_comp, Category.assoc, h, comp_zero, zero_add,
                  Category.id_comp] at htot
                exact htot)
              (fun _ _ m hm ↦ by
                rw [← Category.id_comp m, ← biprod.inr_snd, Category.assoc, hm])
          mono_f := inferInstance
          epi_g := inferInstance }
      exact P.prop_X₂_of_shortExact hS (hG a) ih
    exact P.prop_of_iso e hbip

/-- A biproduct of zero objects is a zero object. -/
theorem isZero_biproduct_of_forall [Preadditive A]
    {ι : Type*} (X : ι → A) [HasBiproduct X] (hX : ∀ i, IsZero (X i)) : IsZero (⨁ X) := by
  rw [IsZero.iff_id_eq_zero]
  apply biproduct.hom_ext
  intro i
  exact (hX i).eq_of_tgt _ _

private lemma hom_to_unit_comp_proj [Abelian A] [MonoidalCategory A]
    (D : UnitDecomposition A) {Y : A} (f : Y ⟶ 𝟙_ A) (k : D.Idx) :
    f ≫ D.proj k =
      (λ_ Y).inv ≫ (D.proj k ▷ Y) ≫ (D.summand k ◁ f) ≫ (ρ_ (D.summand k)).hom := by
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, unitors_inv_equal,
    rightUnitor_naturality, Iso.inv_hom_id_assoc]

private lemma incl_comp_hom_from_unit [Abelian A] [MonoidalCategory A]
    (D : UnitDecomposition A) {Y : A} (g : 𝟙_ A ⟶ Y) (k : D.Idx) :
    D.incl k ≫ g =
      (ρ_ (D.summand k)).inv ≫ (D.summand k ◁ g) ≫ (D.incl k ▷ Y) ≫ (λ_ Y).hom := by
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, ← unitors_inv_equal,
    leftUnitor_naturality, Iso.inv_hom_id_assoc]

private lemma sum_idem_asHom [Abelian A] [MonoidalCategory A] (D : UnitDecomposition A) :
    (∑ k : D.Idx, (D.idem k).asHom) = 𝟙 (𝟙_ A) := by
  have hsum : (∑ i : D.Idx, D.idem i).asHom = ∑ i : D.Idx, (D.idem i).asHom := by
    induction (Finset.univ : Finset D.Idx) using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change (D.idem a).asHom + (∑ i ∈ s, D.idem i).asHom = _
      rw [ih]
  rw [← hsum, D.sum_idem]
  rfl

end PrivateHelpers

section Theorem2_7

variable {k : Type w} [Field k]
  {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

/-- **Theorem 2.7(1)** (`main.tex:353-355`, EGNO Theorem 4.3.8(1)): In a ring category with left
duals (`RightRigidCategory A`), the unit object `𝟙_ A` is simple. -/
theorem simple_unit_of_isRingCategory_with_leftDuals
    [IsRingCategory k A] [RightRigidCategory A] :
    Simple (𝟙_ A) :=
  PaperLib.CategoryTheory.MultiringUnit.simple_unit_of_isRingCategory (k := k) (A := A)

/-- **Theorem 2.7(2)** (`main.tex:353-360`, EGNO Theorem 4.3.8(2)): In a multiring category with
left duals (`RightRigidCategory A`), the unit object `𝟙_ A` is semisimple and decomposes as a
finite direct sum of pairwise non-isomorphic simple objects `1_i`. -/
theorem exists_unitDecomposition_of_isMultiringCategory_with_leftDuals
    [IsMultiringCategory k A] [RightRigidCategory A] :
    Nonempty (UnitDecomposition A) := by
  have : IsFiniteLengthObject (𝟙_ A) := IsLengthAbelianCat.isFiniteLengthObject (𝟙_ A)
  exact PaperLib.CategoryTheory.MultiringUnit.exists_unitDecomposition

end Theorem2_7

section TensorCategoryTriviality

variable {k : Type w} [Field k]
  {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

/-- **Proposition 4.11** (`main.tex:964-975`): Every two-sided Serre tensor-ideal of a tensor
category `A` is trivial (`P = IsZero` or `P = ⊤`). -/
theorem twoSidedSerreTensorIdeal_trivial_of_isTensorCategory
    [RigidCategory A] [IsTensorCategory k A]
    (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal] :
    P = IsZero (C := A) ∨ P = ⊤ := by
  by_cases hne : ∃ B : A, P B ∧ ¬ IsZero B
  · right
    obtain ⟨B, hPB, hBnz⟩ := hne
    have hPBB : P (Bᘁ ⊗ B) := IsTwoSidedTensorIdeal.tensor_left (Bᘁ) hPB
    have : Simple (𝟙_ A) := simple_unit_of_isRingCategory_with_leftDuals (k := k) (A := A)
    have hev_ne : ε_ B (Bᘁ) ≠ 0 := evaluation_ne_zero_of_not_isZero hBnz
    have : Epi (ε_ B (Bᘁ)) := epi_of_ne_zero_to_simple hev_ne
    have hunit : P (𝟙_ A) := P.prop_of_epi (ε_ B (Bᘁ)) hPBB
    exact IsTwoSidedSerreTensorIdeal.eq_top_of_prop_unit P hunit
  · left
    push Not at hne
    ext X
    exact ⟨fun hPX ↦ hne X hPX, fun hX ↦ P.prop_of_isZero hX⟩

/-- **Remark after Proposition 4.11** (`main.tex:977`): For any two-sided Serre tensor-ideal `P`
of a tensor category `A` and any Serre localization `T : A ⥤ D`, either `D` is the zero category
or `T` is an equivalence of categories. -/
theorem quotient_of_isTensorCategory_isZero_or_equiv
    [RigidCategory A] [IsTensorCategory k A]
    (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal]
    {D : Type u'} [Category.{v'} D] [Preadditive D]
    (T : A ⥤ D) [T.Additive] [T.IsLocalization P.isoModSerre] :
    (∀ X : D, IsZero X) ∨ T.IsEquivalence := by
  have : T.EssSurj := Localization.essSurj T P.isoModSerre
  rcases twoSidedSerreTensorIdeal_trivial_of_isTensorCategory (k := k) P with h0 | htop
  · right
    have h0' : ∀ X : A, P X → IsZero X := fun X hX ↦ h0 ▸ hX
    have hfaith : T.Faithful :=
      { map_injective := fun {X Y} f g hfg ↦ by
          have hsub : T.map (f - g) = 0 := by
            rw [T.map_sub, sub_eq_zero]
            exact hfg
          have himg : IsZero (Abelian.image (f - g)) :=
            h0' _ ((map_eq_zero_iff (P := P) T (f - g)).mp hsub)
          have hdiff : f - g = 0 := by
            rw [← Abelian.image.fac (f - g), himg.eq_of_src (Abelian.image.ι (f - g)) 0,
              comp_zero]
          exact sub_eq_zero.mp hdiff }
    have hfull : T.Full :=
      { map_surjective := fun {M N} φ ↦ by
          obtain ⟨r, hr⟩ := exists_gabrielRoof (P := P) T φ
          have : Mono r.incl := r.mono_incl
          have : Epi r.proj := r.epi_proj
          have hcok0 : IsZero (cokernel r.incl) := h0' _ r.cokernel_incl_mem
          have : Epi r.incl :=
            Abelian.epi_of_cokernel_π_eq_zero r.incl (hcok0.eq_of_tgt _ _)
          have : IsIso r.incl := isIso_of_mono_of_epi r.incl
          have hker0 : IsZero (kernel r.proj) := h0' _ r.kernel_proj_mem
          have : Mono r.proj :=
            Abelian.mono_of_kernel_ι_eq_zero r.proj (hker0.eq_of_src _ _)
          have : IsIso r.proj := isIso_of_mono_of_epi r.proj
          refine ⟨inv r.incl ≫ r.hom ≫ inv r.proj, ?_⟩
          have : IsIso (T.map r.incl) := inferInstance
          have : IsIso (T.map r.proj) := inferInstance
          apply (cancel_epi (T.map r.incl)).mp
          apply (cancel_mono (T.map r.proj)).mp
          rw [← hr]
          simp [Category.assoc] }
    exact ⟨hfaith, hfull, inferInstance⟩
  · left
    intro X
    have hPX : P (T.objPreimage X) := by
      rw [htop]
      trivial
    exact ((isZero_obj_iff T (T.objPreimage X)).mpr hPX).of_iso (T.objObjPreimageIso X).symm

/-- **Proposition 4.12** (`main.tex:982-998`): Let `A` be a tensor category and `P` a Serre
subcategory of `A`. If a Serre localization functor `T : A ⥤ D` is monoidal, then `P` is trivial
(`P = IsZero` or `P = ⊤`). -/
theorem serreClass_trivial_of_monoidal_canonFunctor
    [RigidCategory A] [IsTensorCategory k A]
    (P : ObjectProperty A) [P.IsSerreClass]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [MonoidalCategory D]
    (T : A ⥤ D) [T.Additive] [T.IsLocalization P.isoModSerre] [T.Monoidal] :
    P = IsZero (C := A) ∨ P = ⊤ := by
  have hT0 : IsZero (T.obj (0 : A)) := T.map_isZero (isZero_zero A)
  by_cases hunit : P (𝟙_ A)
  · right
    have hT1 : IsZero (T.obj (𝟙_ A)) := (isZero_obj_iff T (𝟙_ A)).mpr hunit
    let e10 : T.obj (𝟙_ A) ≅ T.obj (0 : A) := hT1.iso hT0
    ext X
    refine ⟨fun _ ↦ trivial, fun _ ↦ (isZero_obj_iff T X).mp ?_⟩
    have h0X : IsZero ((0 : A) ⊗ X) := IsTwoSidedTensorIdeal.tensor_right X (isZero_zero A)
    have hT0X : IsZero (T.obj ((0 : A) ⊗ X)) := T.map_isZero h0X
    let e : T.obj X ≅ T.obj ((0 : A) ⊗ X) :=
      T.mapIso (λ_ X).symm ≪≫ (Functor.Monoidal.μIso T (𝟙_ A) X).symm ≪≫
        (e10 ⊗ᵢ Iso.refl (T.obj X)) ≪≫ Functor.Monoidal.μIso T (0 : A) X
    exact hT0X.of_iso e
  · left
    have hT1_nz : ¬ IsZero (T.obj (𝟙_ A)) := mt (isZero_obj_iff T (𝟙_ A)).mp hunit
    ext B
    refine ⟨fun hPB ↦ ?_, fun hB ↦ P.prop_of_isZero hB⟩
    by_contra hBnz
    have hTB0 : IsZero (T.obj B) := (isZero_obj_iff T B).mpr hPB
    let eB0 : T.obj B ≅ T.obj (0 : A) := hTB0.iso hT0
    have hB0 : IsZero (Bᘁ ⊗ (0 : A)) := IsTwoSidedTensorIdeal.tensor_left (Bᘁ) (isZero_zero A)
    have hTB0' : IsZero (T.obj (Bᘁ ⊗ (0 : A))) := T.map_isZero hB0
    let e : T.obj (Bᘁ ⊗ B) ≅ T.obj (Bᘁ ⊗ (0 : A)) :=
      (Functor.Monoidal.μIso T (Bᘁ) B).symm ≪≫ (Iso.refl (T.obj (Bᘁ)) ⊗ᵢ eB0) ≪≫
        Functor.Monoidal.μIso T (Bᘁ) (0 : A)
    have hTBB0 : IsZero (T.obj (Bᘁ ⊗ B)) := hTB0'.of_iso e
    have : Simple (𝟙_ A) := simple_unit_of_isRingCategory_with_leftDuals (k := k) (A := A)
    have hev_ne : ε_ B (Bᘁ) ≠ 0 := evaluation_ne_zero_of_not_isZero hBnz
    have : Epi (ε_ B (Bᘁ)) := epi_of_ne_zero_to_simple hev_ne
    have : Epi (T.map (ε_ B (Bᘁ))) :=
      (epi_map_iff T (ε_ B (Bᘁ))).mpr (P.prop_of_isZero (isZero_cokernel_of_epi (ε_ B (Bᘁ))))
    exact hT1_nz (isZero_of_epi_from_isZero (T.map (ε_ B (Bᘁ))) hTBB0)

end TensorCategoryTriviality

section Lemma4_14

variable {A : Type u} [Category.{v} A] [Abelian A]
  [MonoidalCategory A] [MonoidalPreadditive A] [IsBiexactMonoidal A]
  [RightRigidCategory A]

omit [RightRigidCategory A] in
private lemma isZero_summand_tensor_of_component (D : UnitDecomposition A) {k i j : D.Idx}
    (hk : k ≠ i) {X : A} (hX : D.component i j X) :
    IsZero (D.summand k ⊗ X) := by
  obtain ⟨e⟩ := (D.component_iff_iso i j X).mp hX
  exact (D.isZero_tensor_componentObj_left hk X).of_iso (Iso.refl (D.summand k) ⊗ᵢ e)

private lemma ev_comp_proj_eq_zero_of_ne (D : UnitDecomposition A) {i j k : D.Idx}
    (hk : k ≠ j) {X : A} (hX : D.component i j X) :
    ε_ X (Xᘁ) ≫ D.proj k = 0 := by
  have hdual : D.component j i (Xᘁ) := D.component_rightDual hX
  have h0_left : IsZero (D.summand k ⊗ Xᘁ) := isZero_summand_tensor_of_component D hk hdual
  have h0 : IsZero (D.summand k ⊗ (Xᘁ ⊗ X)) :=
    (IsTwoSidedTensorIdeal.tensor_right X h0_left).of_iso (α_ (D.summand k) (Xᘁ) X).symm
  rw [hom_to_unit_comp_proj D (ε_ X (Xᘁ)) k]
  rw [h0.eq_of_tgt (D.proj k ▷ (Xᘁ ⊗ X)) 0, zero_comp, comp_zero]

private lemma incl_comp_coev_eq_zero_of_ne (D : UnitDecomposition A) {i j k : D.Idx}
    (hk : k ≠ i) {X : A} (hX : D.component i j X) :
    D.incl k ≫ η_ X (Xᘁ) = 0 := by
  have h0_left : IsZero (D.summand k ⊗ X) := isZero_summand_tensor_of_component D hk hX
  have h0 : IsZero (D.summand k ⊗ (X ⊗ Xᘁ)) :=
    (IsTwoSidedTensorIdeal.tensor_right (Xᘁ) h0_left).of_iso (α_ (D.summand k) X (Xᘁ)).symm
  rw [incl_comp_hom_from_unit D (η_ X (Xᘁ)) k]
  rw [h0.eq_of_tgt (D.summand k ◁ η_ X (Xᘁ)) 0, zero_comp, comp_zero]

private lemma ev_fac_through_summand (D : UnitDecomposition A) {i j : D.Idx}
    {X : A} (hX : D.component i j X) :
    (ε_ X (Xᘁ) ≫ D.proj j) ≫ D.incl j = ε_ X (Xᘁ) := by
  calc
    (ε_ X (Xᘁ) ≫ D.proj j) ≫ D.incl j
        = ∑ k : D.Idx, (ε_ X (Xᘁ) ≫ D.proj k) ≫ D.incl k := by
          symm
          refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
            (fun hj ↦ (hj (Finset.mem_univ j)).elim)
          rw [ev_comp_proj_eq_zero_of_ne D hkj hX, zero_comp]
    _ = ε_ X (Xᘁ) ≫ ∑ k : D.Idx, (D.idem k).asHom := by
          simp_rw [Category.assoc, ← D.idem_asHom, ← Preadditive.comp_sum]
    _ = ε_ X (Xᘁ) := by rw [sum_idem_asHom D, Category.comp_id]

private lemma coev_fac_through_summand (D : UnitDecomposition A) {i j : D.Idx}
    {X : A} (hX : D.component i j X) :
    D.proj i ≫ (D.incl i ≫ η_ X (Xᘁ)) = η_ X (Xᘁ) := by
  calc
    D.proj i ≫ (D.incl i ≫ η_ X (Xᘁ))
        = ∑ k : D.Idx, D.proj k ≫ (D.incl k ≫ η_ X (Xᘁ)) := by
          symm
          refine Finset.sum_eq_single i (fun k _ hki ↦ ?_)
            (fun hi ↦ (hi (Finset.mem_univ i)).elim)
          rw [incl_comp_coev_eq_zero_of_ne D hki hX, comp_zero]
    _ = (∑ k : D.Idx, (D.idem k).asHom) ≫ η_ X (Xᘁ) := by
          simp_rw [← Category.assoc, ← D.idem_asHom, ← Preadditive.sum_comp]
    _ = η_ X (Xᘁ) := by rw [sum_idem_asHom D, Category.id_comp]

private lemma epi_ev_comp_proj (D : UnitDecomposition A) {i j : D.Idx}
    {X : A} (hXnz : ¬ IsZero X) (hX : D.component i j X) :
    Epi (ε_ X (Xᘁ) ≫ D.proj j) := by
  have : Simple (D.summand j) := D.simple_summand j
  refine epi_of_ne_zero_to_simple fun h0 ↦ evaluation_ne_zero_of_not_isZero hXnz ?_
  rw [← ev_fac_through_summand D hX, h0, zero_comp]

private lemma mono_incl_comp_coev (D : UnitDecomposition A) {i j : D.Idx}
    {X : A} (hXnz : ¬ IsZero X) (hX : D.component i j X) :
    Mono (D.incl i ≫ η_ X (Xᘁ)) := by
  have : Simple (D.summand i) := D.simple_summand i
  refine mono_of_ne_zero_from_simple fun h0 ↦ coevaluation_ne_zero_of_not_isZero hXnz ?_
  rw [← coev_fac_through_summand D hX, h0, comp_zero]

/-- **Lemma 4.14 (image of evaluation)** (`main.tex:1031-1047`): For any nonzero object `X` in the
`(i, j)`-component subcategory `A_{i,j}`, the image of `ev_X : Xᘁ ⊗ X ⟶ 𝟙_ A` is isomorphic to
the simple unit summand `1_j`. -/
noncomputable def imageEvIsoSummand (D : UnitDecomposition A) {i j : D.Idx}
    {X : A} (hXnz : ¬ IsZero X) (hX : D.component i j X) :
    Abelian.image (ε_ X (Xᘁ)) ≅ D.summand j := by
  have hepi : Epi (ε_ X (Xᘁ) ≫ D.proj j) := epi_ev_comp_proj D hXnz hX
  have hfac : (ε_ X (Xᘁ) ≫ D.proj j) ≫ D.incl j = ε_ X (Xᘁ) := ev_fac_through_summand D hX
  let f : Abelian.image (ε_ X (Xᘁ)) ⟶ D.summand j := Abelian.image.ι (ε_ X (Xᘁ)) ≫ D.proj j
  have hfac_img : Abelian.factorThruImage (ε_ X (Xᘁ)) ≫ f = ε_ X (Xᘁ) ≫ D.proj j := by
    simp [f, ← Category.assoc]
  have hf_epi : Epi f := epi_of_epi_fac hfac_img
  have hf_mono : Mono f := by
    have hcomp : f ≫ D.incl j = Abelian.image.ι (ε_ X (Xᘁ)) := by
      apply (cancel_epi (Abelian.factorThruImage (ε_ X (Xᘁ)))).mp
      rw [← Category.assoc, hfac_img, hfac, Abelian.image.fac]
    exact mono_of_mono_fac hcomp
  have : IsIso f := isIso_of_mono_of_epi f
  exact asIso f

/-- If a two-sided Serre tensor-ideal `P` contains a nonzero object `X` in `A_{i,j}`, then
`P` contains the right unit summand `1_j`. -/
theorem summand_mem_of_nonzero_mem_component (D : UnitDecomposition A)
    (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal] {i j : D.Idx}
    {X : A} (hXnz : ¬ IsZero X) (hPX : P X) (hX : D.component i j X) :
    P (D.summand j) := by
  have : Epi (ε_ X (Xᘁ) ≫ D.proj j) := epi_ev_comp_proj D hXnz hX
  exact P.prop_of_epi (ε_ X (Xᘁ) ≫ D.proj j) (IsTwoSidedTensorIdeal.tensor_left (Xᘁ) hPX)

/-- If a two-sided Serre tensor-ideal `P` contains a nonzero object `X` in `A_{i,j}`, then
`P` contains the left unit summand `1_i` (`main.tex:1050-1054`). -/
theorem summand_left_mem_of_nonzero_mem_component (D : UnitDecomposition A)
    (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal] {i j : D.Idx}
    {X : A} (hXnz : ¬ IsZero X) (hPX : P X) (hX : D.component i j X) :
    P (D.summand i) := by
  have : Mono (D.incl i ≫ η_ X (Xᘁ)) := mono_incl_comp_coev D hXnz hX
  exact P.prop_of_mono (D.incl i ≫ η_ X (Xᘁ)) (IsTwoSidedTensorIdeal.tensor_right (Xᘁ) hPX)

omit [RightRigidCategory A] in
/-- If the left unit summand `1_i` lies in a two-sided Serre tensor-ideal `P`, then the entire
Peirce component `A_{i,j}` is contained in `P`. -/
theorem component_le_of_summand_left (D : UnitDecomposition A)
    (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal] {i j : D.Idx}
    (hi : P (D.summand i)) : D.component i j ≤ P := by
  intro Y hY
  obtain ⟨e⟩ := (D.component_iff_iso i j Y).mp hY
  rw [D.componentObj_def] at e
  have h1 : P (D.summand i ⊗ Y) := IsTwoSidedTensorIdeal.tensor_right Y hi
  have h2 : P ((D.summand i ⊗ Y) ⊗ D.summand j) :=
    IsTwoSidedTensorIdeal.tensor_right (D.summand j) h1
  exact P.prop_of_iso e.symm h2

omit [RightRigidCategory A] in
/-- If the right unit summand `1_j` lies in a two-sided Serre tensor-ideal `P`, then the entire
Peirce component `A_{i,j}` is contained in `P`. -/
theorem component_le_of_summand_right (D : UnitDecomposition A)
    (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal] {i j : D.Idx}
    (hj : P (D.summand j)) : D.component i j ≤ P := by
  intro Y hY
  obtain ⟨e⟩ := (D.component_iff_iso i j Y).mp hY
  rw [D.componentObj_def] at e
  have h2 : P ((D.summand i ⊗ Y) ⊗ D.summand j) :=
    IsTwoSidedTensorIdeal.tensor_left (D.summand i ⊗ Y) hj
  exact P.prop_of_iso e.symm h2

/-- **Lemma 4.14** (`main.tex:1021-1048`): For any two-sided Serre tensor-ideal `P` and any
component subcategory `A_{i,j}`, either `P ∩ A_{i,j}` consists solely of zero objects, or
`A_{i,j} ≤ P`. -/
theorem component_inter_ideal_dichotomy (D : UnitDecomposition A)
    (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal] (i j : D.Idx) :
    (∀ X : A, P X → D.component i j X → IsZero X) ∨ D.component i j ≤ P := by
  by_cases hne : ∃ X : A, ¬ IsZero X ∧ P X ∧ D.component i j X
  · right
    obtain ⟨X, hXnz, hPX, hX⟩ := hne
    exact component_le_of_summand_right D P
      (summand_mem_of_nonzero_mem_component D P hXnz hPX hX)
  · left
    push Not at hne
    intro X hPX hX
    by_contra hXnz
    exact hne X hXnz hPX hX

/-- **Consequences of Lemma 4.14** (`main.tex:1050-1056`): If `P ∩ A_{i,j}` contains a nonzero
object, then `1_j, 1_i ∈ P`, and `A_{l,j}, A_{j,l}, A_{l,i}, A_{i,l} ≤ P` for all `l`. -/
theorem component_le_of_nonzero_mem_component (D : UnitDecomposition A)
    (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal] {i j : D.Idx}
    (hne : ∃ X : A, ¬ IsZero X ∧ P X ∧ D.component i j X) :
    P (D.summand j) ∧ P (D.summand i) ∧
      ∀ l : D.Idx, D.component l j ≤ P ∧ D.component j l ≤ P ∧
        D.component l i ≤ P ∧ D.component i l ≤ P := by
  obtain ⟨X, hXnz, hPX, hX⟩ := hne
  have hj : P (D.summand j) := summand_mem_of_nonzero_mem_component D P hXnz hPX hX
  have hi : P (D.summand i) := summand_left_mem_of_nonzero_mem_component D P hXnz hPX hX
  refine ⟨hj, hi, fun l ↦ ⟨component_le_of_summand_right D P hj,
    component_le_of_summand_left D P hj, component_le_of_summand_right D P hi,
    component_le_of_summand_left D P hi⟩⟩

omit [IsBiexactMonoidal A] [RightRigidCategory A] in
/-- **Peirce membership characterization** (`main.tex:1056-1064`): An object `X` lies in a Serre
subcategory `P` if and only if every Peirce component `D.componentObj i j X` lies in `P`. -/
theorem mem_iff_forall_componentObj_mem (D : UnitDecomposition A)
    (P : ObjectProperty A) [P.IsSerreClass] (X : A) :
    P X ↔ ∀ i j : D.Idx, P (D.componentObj i j X) := by
  constructor
  · intro hPX i j
    have hPB : P (⨁ fun p : D.Idx × D.Idx ↦ D.componentObj p.1 p.2 X) :=
      P.prop_of_iso (D.peirceIso X) hPX
    exact P.prop_of_mono (biproduct.ι (fun p : D.Idx × D.Idx ↦ D.componentObj p.1 p.2 X) (i, j))
      hPB
  · intro h
    have hPB : P (⨁ fun p : D.Idx × D.Idx ↦ D.componentObj p.1 p.2 X) :=
      prop_biproduct_of_serre (fun p : D.Idx × D.Idx ↦ D.componentObj p.1 p.2 X)
        (fun p ↦ h p.1 p.2)
    exact P.prop_of_iso (D.peirceIso X).symm hPB

end Lemma4_14

section ComponentSumsAndProp4_15

variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]

/-- The index set `J = { i ∈ I | 1_i ∈ P }` associated to an object property `P` and a unit
decomposition `D` (`main.tex:1069`). -/
def idealIndexSet (D : UnitDecomposition A) (P : ObjectProperty A) : Set D.Idx :=
  { i | P (D.summand i) }

/-- Unapplied definitional formula for `idealIndexSet`. -/
theorem idealIndexSet_def (D : UnitDecomposition A) (P : ObjectProperty A) :
    idealIndexSet D P = { i | P (D.summand i) } := by
  unfold idealIndexSet
  rfl

/-- Membership characterization for `idealIndexSet`. -/
@[simp]
theorem mem_idealIndexSet_iff (D : UnitDecomposition A) (P : ObjectProperty A) (i : D.Idx) :
    i ∈ idealIndexSet D P ↔ P (D.summand i) := by
  rw [idealIndexSet_def]
  rfl

/-- The direct sum subcategory `⨁_{i,j ∈ J} A_{i,j}` consisting of objects whose `(p, q)`-Peirce
components vanish whenever `p ∉ J` or `q ∉ J` (`main.tex:1076, 1093`). -/
def componentSum (D : UnitDecomposition A) (J : Set D.Idx) : ObjectProperty A :=
  fun X ↦ ∀ p q : D.Idx, (p ∉ J ∨ q ∉ J) → IsZero (D.componentObj p q X)

/-- Unapplied definitional formula for `componentSum`. -/
theorem componentSum_def (D : UnitDecomposition A) (J : Set D.Idx) :
    componentSum D J =
      fun X ↦ ∀ p q : D.Idx, (p ∉ J ∨ q ∉ J) → IsZero (D.componentObj p q X) := by
  unfold componentSum
  rfl

/-- Membership characterization for `componentSum`. -/
@[simp]
theorem componentSum_iff (D : UnitDecomposition A) (J : Set D.Idx) (X : A) :
    componentSum D J X ↔ ∀ p q : D.Idx, (p ∉ J ∨ q ∉ J) → IsZero (D.componentObj p q X) := by
  rw [componentSum_def]

/-- Admissibility condition on a subset `J ⊆ D.Idx` (`main.tex:1093`): all cross components
`A_{i,k}` and `A_{k,i}` with `i ∈ J` and `k ∉ J` vanish. -/
def IsAdmissibleIndexSet (D : UnitDecomposition A) (J : Set D.Idx) : Prop :=
  ∀ i ∈ J, ∀ k ∉ J, (∀ X : A, D.component i k X → IsZero X) ∧
    (∀ X : A, D.component k i X → IsZero X)

/-- Unapplied definitional formula for `IsAdmissibleIndexSet`. -/
theorem isAdmissibleIndexSet_def (D : UnitDecomposition A) (J : Set D.Idx) :
    IsAdmissibleIndexSet D J =
      (∀ i ∈ J, ∀ k ∉ J, (∀ X : A, D.component i k X → IsZero X) ∧
        (∀ X : A, D.component k i X → IsZero X)) := by
  unfold IsAdmissibleIndexSet
  rfl

/-- Characterization of `IsAdmissibleIndexSet`. -/
@[simp]
theorem isAdmissibleIndexSet_iff (D : UnitDecomposition A) (J : Set D.Idx) :
    IsAdmissibleIndexSet D J ↔
      ∀ i ∈ J, ∀ k ∉ J, (∀ X : A, D.component i k X → IsZero X) ∧
        (∀ X : A, D.component k i X → IsZero X) := by
  rw [isAdmissibleIndexSet_def]

/-- The complement of an admissible index set is again admissible. -/
theorem IsAdmissibleIndexSet.compl {D : UnitDecomposition A} {J : Set D.Idx}
    (hJ : IsAdmissibleIndexSet D J) : IsAdmissibleIndexSet D Jᶜ := by
  intro i hi k hk
  have hk' : k ∈ J := by simpa using hk
  exact ⟨(hJ k hk' i hi).2, (hJ k hk' i hi).1⟩

variable [MonoidalPreadditive A] [IsBiexactMonoidal A]

/-- For any subset `J` of indices, `componentSum D J` is a Serre subcategory of `A`
(`main.tex:1097-1122`). -/
theorem isSerreClass_componentSum (D : UnitDecomposition A) (J : Set D.Idx) :
    (componentSum D J).IsSerreClass := by
  let Q : D.Idx → D.Idx → ObjectProperty A := fun p q ↦
    ObjectProperty.inverseImage (IsZero (C := A))
      (tensorLeft (D.summand p) ⋙ tensorRight (D.summand q))
  have hQ : ∀ p q : D.Idx, (Q p q).IsSerreClass := by
    intro p q
    have : PreservesFiniteLimits (tensorLeft (D.summand p)) :=
      IsBiexactMonoidal.preservesFiniteLimits_tensorLeft (D.summand p)
    have : PreservesFiniteColimits (tensorLeft (D.summand p)) :=
      IsBiexactMonoidal.preservesFiniteColimits_tensorLeft (D.summand p)
    have : PreservesFiniteLimits (tensorRight (D.summand q)) :=
      IsBiexactMonoidal.preservesFiniteLimits_tensorRight (D.summand q)
    have : PreservesFiniteColimits (tensorRight (D.summand q)) :=
      IsBiexactMonoidal.preservesFiniteColimits_tensorRight (D.summand q)
    infer_instance
  have hQ_iff : ∀ p q X, Q p q X ↔ IsZero (D.componentObj p q X) := fun p q X ↦ by
    rw [D.componentObj_def]
    exact ObjectProperty.prop_inverseImage_iff (IsZero (C := A))
      (tensorLeft (D.summand p) ⋙ tensorRight (D.summand q)) X
  refine
    { exists_zero := ⟨0, isZero_zero A, fun p q _ ↦ by
        have := hQ p q
        exact (hQ_iff p q 0).mp (Q p q).prop_zero⟩
      prop_of_mono := fun {X Y} f hf hY p q hpq ↦ by
        have := hQ p q
        exact (hQ_iff p q X).mp ((Q p q).prop_of_mono f ((hQ_iff p q Y).mpr (hY p q hpq)))
      prop_of_epi := fun {X Y} f hf hX p q hpq ↦ by
        have := hQ p q
        exact (hQ_iff p q Y).mp ((Q p q).prop_of_epi f ((hQ_iff p q X).mpr (hX p q hpq)))
      prop_X₂_of_shortExact := fun {S} hS h₁ h₃ p q hpq ↦ by
        have := hQ p q
        exact (hQ_iff p q S.X₂).mp ((Q p q).prop_X₂_of_shortExact hS
          ((hQ_iff p q S.X₁).mpr (h₁ p q hpq)) ((hQ_iff p q S.X₃).mpr (h₃ p q hpq))) }

/-- If `i, j ∈ J`, then the `(i, j)`-Peirce component of any object lies in `componentSum D J`. -/
theorem componentSum_componentObj_of_mem (D : UnitDecomposition A) (J : Set D.Idx)
    {i j : D.Idx} (hi : i ∈ J) (hj : j ∈ J) (X : A) :
    componentSum D J (D.componentObj i j X) := by
  intro p q hpq
  rw [D.componentObj_def]
  have hne : p ≠ i ∨ q ≠ j := by
    rcases hpq with hp | hq
    · exact Or.inl fun h ↦ hp (h ▸ hi)
    · exact Or.inr fun h ↦ hq (h ▸ hj)
  exact (D.component_iff i j _).mp (D.component_componentObj i j X) p q hne

omit [IsBiexactMonoidal A] in
/-- Any object belonging to both `componentSum D J` and `componentSum D Jᶜ` is zero. -/
theorem isZero_of_componentSum_of_compl (D : UnitDecomposition A) (J : Set D.Idx) {X : A}
    (h1 : componentSum D J X) (h2 : componentSum D Jᶜ X) : IsZero X := by
  have hall : ∀ p : D.Idx × D.Idx, IsZero (D.componentObj p.1 p.2 X) := by
    intro p
    by_cases hp : p.1 ∈ J
    · exact h2 p.1 p.2 (Or.inl (by simpa using hp))
    · exact h1 p.1 p.2 (Or.inl hp)
  exact (isZero_biproduct_of_forall _ hall).of_iso (D.peirceIso X)

/-- **Proposition 4.15** (`main.tex:1068-1074`): For any two-sided Serre tensor-ideal `P` and
`J = { i | 1_i ∈ P }`, all cross component subcategories `A_{i,k}` and `A_{k,i}` with `i ∈ J` and
`k ∉ J` vanish. -/
theorem isZero_component_cross_of_twoSidedSerreTensorIdeal [RightRigidCategory A]
    (D : UnitDecomposition A) (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal] :
    IsAdmissibleIndexSet D (idealIndexSet D P) := by
  intro i hi k hk
  rw [mem_idealIndexSet_iff] at hi hk
  constructor
  · intro X hX
    by_contra hXnz
    have hPX : P X := component_le_of_summand_left D P hi X hX
    exact hk (summand_mem_of_nonzero_mem_component D P hXnz hPX hX)
  · intro X hX
    by_contra hXnz
    have hPX : P X := component_le_of_summand_right D P hi X hX
    exact hk (summand_left_mem_of_nonzero_mem_component D P hXnz hPX hX)

/-- **Characterization of two-sided Serre tensor-ideals** (`main.tex:1076`): Every two-sided Serre
tensor-ideal `P` equals `componentSum D (idealIndexSet D P)`. -/
theorem twoSidedSerreTensorIdeal_eq_componentSum [RightRigidCategory A]
    (D : UnitDecomposition A) (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal] :
    P = componentSum D (idealIndexSet D P) := by
  ext X
  constructor
  · intro hPX p q hpq
    have hPpq : P (D.componentObj p q X) := (mem_iff_forall_componentObj_mem D P X).mp hPX p q
    by_contra hnz
    rcases hpq with hp | hq
    · exact hp (summand_left_mem_of_nonzero_mem_component D P hnz hPpq
        (D.component_componentObj p q X))
    · exact hq (summand_mem_of_nonzero_mem_component D P hnz hPpq
        (D.component_componentObj p q X))
  · intro hX
    refine (mem_iff_forall_componentObj_mem D P X).mpr fun p q ↦ ?_
    by_cases hp : p ∈ idealIndexSet D P
    · exact component_le_of_summand_left D P hp _ (D.component_componentObj p q X)
    · exact P.prop_of_isZero (hX p q (Or.inl hp))

end ComponentSumsAndProp4_15

end Papers.arxiv_2403_06244
