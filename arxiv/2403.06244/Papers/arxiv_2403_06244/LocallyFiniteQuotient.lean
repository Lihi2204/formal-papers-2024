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

import PaperLib.CategoryTheory.Abelian.ObjectLength.Basic
import Mathlib.CategoryTheory.Simple

/-!
# Localization Preserves Local Finiteness

This module formalizes Section 3 of Zhenbang Zuo and Gongxiang Liu, *Quotient Category of a
Multiring Category* (`arXiv:2403.06244`), proving that the Gabriel quotient category `A / C` of
a locally finite `k`-linear abelian category `A` by a Serre subcategory `C` is again locally
finite, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_06244.objectLength_obj_eq_zero_of_mem`,
  `Papers.arxiv_2403_06244.simple_obj_of_simple_of_not_mem`,
  `Papers.arxiv_2403_06244.objectLength_obj_eq_one_of_simple_of_not_mem`, and
  `Papers.arxiv_2403_06244.simple_obj_length_zero_or_one`: Lemma 3.1 showing that every simple
  object in `A` has length `0` or `1` in `A / C`.
* `Papers.arxiv_2403_06244.objectLength_map_le`,
  `Papers.arxiv_2403_06244.isFiniteLengthObject_map`, and
  `Papers.arxiv_2403_06244.isLengthAbelianCat_quotient`: Proposition 3.2 showing that
  `objectLength (T.obj X) ≤ objectLength X` and that localization preserves finite length.
* `Papers.arxiv_2403_06244.homLinearEquiv_of_no_serre_quotient_no_serre_sub`,
  `Papers.arxiv_2403_06244.finiteDimensional_hom_map`,
  `Papers.arxiv_2403_06244.finiteDimensional_hom_quotient`, and
  `Papers.arxiv_2403_06244.isHomFiniteCategory_quotient`: Lemma 3.3 proving finite-dimensionality
  of Hom-spaces in `A / C` by induction on object lengths.
* `Papers.arxiv_2403_06244.isLocallyFiniteLinearAbelian_quotient` and
  `Papers.arxiv_2403_06244.isLocallyFiniteLinearAbelian_serreQuot`: Proposition 3.4 proving that
  the quotient category `A / C` of a locally finite `k`-linear abelian category is locally finite.
-/

public section

universe w v u v' u'

namespace Papers.arxiv_2403_06244

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty ZeroObject

section ObjectLengthHelpers

variable {C : Type u} [Category.{v} C] [Abelian C]

private lemma isZero_subobject_bot (X : C) : IsZero ((⊥ : Subobject X) : C) := by
  let z : Subobject X := Subobject.mk (0 : (0 : C) ⟶ X)
  have hmono : Mono (Subobject.ofLE ⊥ z bot_le ≫ (Subobject.underlyingIso _).hom) :=
    inferInstance
  exact IsZero.of_mono (Subobject.ofLE ⊥ z bot_le ≫ (Subobject.underlyingIso _).hom)
    (isZero_zero C)

private noncomputable def subobjectTopIso (X : C) : ((⊤ : Subobject X) : C) ≅ X := by
  have : IsIso (⊤ : Subobject X).arrow :=
    (Subobject.isIso_arrow_iff_eq_top (⊤ : Subobject X)).mpr rfl
  exact asIso (⊤ : Subobject X).arrow

private lemma subobject_bot_eq_top_iff_isZero (X : C) :
    (⊥ : Subobject X) = ⊤ ↔ IsZero X := by
  constructor
  · intro h
    have e : ((⊥ : Subobject X) : C) ≅ X :=
      (Subobject.isoOfEq _ _ h).trans (subobjectTopIso X)
    exact (isZero_subobject_bot X).of_iso e.symm
  · intro hX
    refine le_antisymm bot_le (Subobject.le_of_comm (0 : ((⊤ : Subobject X) : C) ⟶ _) ?_)
    exact hX.eq_of_tgt _ _

private lemma objectLength_eq_zero_iff (X : C) :
    objectLength X = 0 ↔ IsZero X := by
  constructor
  · intro hlen
    rw [← subobject_bot_eq_top_iff_isZero]
    by_contra hne
    have hlt : (⊥ : Subobject X) < ⊤ := lt_of_le_of_ne bot_le hne
    have h1 : (1 : WithBot ℕ∞) ≤ Order.krullDim (Subobject X) :=
      Order.one_le_krullDim_iff.mpr ⟨⊥, ⊤, hlt⟩
    rw [← coe_objectLength X, hlen] at h1
    exact absurd h1 (by decide)
  · intro hX
    rw [objectLength_eq_intervalLength, (subobject_bot_eq_top_iff_isZero X).mpr hX,
      Order.intervalLength_self]

private lemma objectLength_eq_one_of_simple (X : C) [Simple X] :
    objectLength X = 1 := by
  have hcov : (⊥ : Subobject X) ⋖ ⊤ := by
    refine ⟨bot_lt_top, fun c hc1 hc2 ↦ ?_⟩
    rcases eq_bot_or_eq_top c with rfl | rfl
    · exact hc1.ne rfl
    · exact hc2.ne rfl
  let s : CompositionSeries (Subobject X) :=
    { length := 1
      toFun := ![⊥, ⊤]
      step := fun i ↦ by
        fin_cases i
        exact hcov }
  have hkd : ((1 : ℕ) : WithBot ℕ∞) = Order.krullDim (Subobject X) :=
    ModularLattice.krullDim_compositionSeries s rfl rfl
  rw [← coe_objectLength X] at hkd
  have h1 : ((1 : ℕ∞) : WithBot ℕ∞) = (objectLength X : WithBot ℕ∞) := by
    simpa using hkd
  exact (WithBot.coe_injective h1).symm

private lemma objectLength_eq_of_iso {X Y : C} (e : X ≅ Y) :
    objectLength X = objectLength Y := by
  let S : ShortComplex C := ShortComplex.mk e.hom (0 : Y ⟶ 0) (by simp)
  have hS : S.ShortExact :=
    { exact := (S.exact_iff_epi rfl).mpr inferInstance
      mono_f := inferInstance
      epi_g := inferInstance }
  have hlen := hS.objectLength_eq_add
  have h0 : objectLength (0 : C) = 0 := (objectLength_eq_zero_iff (0 : C)).mpr (isZero_zero C)
  simpa [S, h0] using hlen.symm

private lemma shortExact_mono_cokernel {X Y : C} (i : X ⟶ Y) [Mono i] :
    (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact where
  exact := by
    let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
    have hlim : IsColimit (CokernelCofork.ofπ S.g S.zero) := cokernelIsCokernel i
    exact S.exact_of_g_is_cokernel hlim
  mono_f := inferInstance
  epi_g := inferInstance

private lemma simple_cokernel_ofLE_of_covBy {X : C} {U V : Subobject X} (h : U ⋖ V) :
    Simple (cokernel (Subobject.ofLE U V h.le)) := by
  let u : (U : C) ⟶ (V : C) := Subobject.ofLE U V h.le
  let p : (V : C) ⟶ cokernel u := cokernel.π u
  have hker : kernelSubobject p = Subobject.mk u := by
    apply le_antisymm
    · have hS := shortExact_mono_cokernel u
      let ℓ : (kernelSubobject p : C) ⟶ (U : C) :=
        hS.exact.lift (kernelSubobject p).arrow (kernelSubobject_arrow_comp p)
      refine Subobject.le_of_comm (ℓ ≫ (Subobject.underlyingIso u).inv) ?_
      rw [Category.assoc, Subobject.underlyingIso_arrow]
      exact hS.exact.lift_f _ _
    · refine Subobject.mk_le_of_comm (factorThruKernelSubobject p u (cokernel.condition u)) ?_
      simp
  have hmap_u : (Subobject.map V.arrow).obj (Subobject.mk u) = U := by
    rw [Subobject.map_mk]
    have heq : Subobject.mk (u ≫ V.arrow) = Subobject.mk U.arrow :=
      Subobject.mk_eq_mk_of_comm _ _ (Iso.refl _) (by simp [u])
    rw [heq, Subobject.mk_arrow]
  have hmap_top : (Subobject.map V.arrow).obj ⊤ = V := by
    rw [Subobject.map_top, Subobject.mk_arrow]
  have hnt : Nontrivial (Subobject (cokernel u)) := by
    refine ⟨⟨⊥, ⊤, fun hbt ↦ h.lt.ne ?_⟩⟩
    have hzero : IsZero (cokernel u) := (subobject_bot_eq_top_iff_isZero _).mp hbt
    have hp0 : p = 0 := hzero.eq_of_tgt _ _
    have : Epi u := Abelian.epi_of_cokernel_π_eq_zero u hp0
    have : IsIso u := isIso_of_mono_of_epi u
    refine le_antisymm h.le (Subobject.le_of_comm (inv u) ?_)
    rw [← Subobject.ofLE_arrow h.le, IsIso.inv_hom_id_assoc]
  have hsimp : IsSimpleOrder (Subobject (cokernel u)) := by
    refine ⟨fun W ↦ ?_⟩
    let eP := Subobject.pullbackOrderIsoIcc p
    let eM := Subobject.mapOrderIsoIcc V.arrow
    let W' : Subobject (V : C) := (Subobject.pullback p).obj W
    have hW'_ge : Subobject.mk u ≤ W' := by
      rw [← hker]
      exact (eP W).2.1
    let Z : Subobject X := (Subobject.map V.arrow).obj W'
    have hUZ : U ≤ Z := by
      rw [← hmap_u]
      exact (Subobject.map V.arrow).monotone hW'_ge
    have hZV : Z ≤ V := by
      rw [← hmap_top]
      exact (Subobject.map V.arrow).monotone le_top
    rcases h.eq_or_eq hUZ hZV with hZU | hZV'
    · left
      have hW'_eq : W' = kernelSubobject p := by
        have h1 : (eM W').1 = (eM (Subobject.mk u)).1 := by
          simpa [eM, Z, hmap_u] using hZU
        have h2 : W' = Subobject.mk u := eM.injective (Subtype.ext h1)
        exact h2.trans hker.symm
      have hle : eP W ≤ eP ⊥ := by
        change (eP W).1 ≤ (eP ⊥).1
        have hW_val : (eP W).1 = kernelSubobject p := hW'_eq
        rw [hW_val]
        exact (eP ⊥).2.1
      exact le_antisymm (eP.le_iff_le.mp hle) bot_le
    · right
      have hW'_eq : W' = ⊤ := by
        have h1 : (eM W').1 = (eM ⊤).1 := by
          simpa [eM, Z, hmap_top] using hZV'
        exact eM.injective (Subtype.ext h1)
      have hge : eP ⊤ ≤ eP W := by
        change (eP ⊤).1 ≤ (eP W).1
        have hW_val : (eP W).1 = ⊤ := hW'_eq
        rw [hW_val]
        exact le_top
      exact le_antisymm le_top (eP.le_iff_le.mp hge)
  exact simple_of_isSimpleOrder_subobject (cokernel u)

end ObjectLengthHelpers

section Section3_Length

variable {A : Type u} [Category.{v} A] [Abelian A]
  {D : Type u'} [Category.{v'} D] [Abelian D]

/-- **Lemma 3.1 (length-0 case)** (`main.tex:392-394`): If an object `X` of `A` lies in `P`, then
`T.obj X` is zero and has `objectLength (T.obj X) = 0`. -/
theorem objectLength_obj_eq_zero_of_mem {P : ObjectProperty A} [P.IsSerreClass]
    (T : A ⥤ D) [T.Additive] [T.IsLocalization P.isoModSerre] {X : A} (hX : P X) :
    objectLength (T.obj X) = 0 :=
  (objectLength_eq_zero_iff (T.obj X)).mpr ((isZero_obj_iff T X).mpr hX)

/-- **Lemma 3.1 (simple case)** (`main.tex:392-424`): If `X` is a simple object of `A` not lying
in `P`, then `T.obj X` is simple in `A / P`. -/
theorem simple_obj_of_simple_of_not_mem {P : ObjectProperty A} [P.IsSerreClass]
    (T : A ⥤ D) [T.Additive] [T.IsLocalization P.isoModSerre] {X : A} [Simple X] (hX : ¬ P X) :
    Simple (T.obj X) := by
  refine ⟨fun {Y} fbar hfbar_mono ↦ ⟨fun hiso h0 ↦ ?_, fun hne ↦ ?_⟩⟩
  · have hid : (𝟙 (T.obj X) : T.obj X ⟶ T.obj X) = 0 :=
      calc
        𝟙 (T.obj X) = inv fbar ≫ fbar := (IsIso.inv_hom_id fbar).symm
        _ = inv fbar ≫ 0 := congrArg (inv fbar ≫ ·) h0
        _ = 0 := comp_zero
    exact hX ((isZero_obj_iff T X).mp ((IsZero.iff_id_eq_zero (T.obj X)).mpr hid))
  · have : T.EssSurj := Localization.essSurj T P.isoModSerre
    let Y₀ : A := T.objPreimage Y
    let e : T.obj Y₀ ≅ Y := T.objObjPreimageIso Y
    let g : T.obj Y₀ ⟶ T.obj X := e.hom ≫ fbar
    have hg_mono : Mono g := inferInstance
    have hg_ne : g ≠ 0 := by
      intro hg0
      apply hne
      have : e.inv ≫ g = 0 := by rw [hg0, comp_zero]
      simpa [g] using this
    obtain ⟨r, hr⟩ := exists_gabrielRoof (P := P) T g
    have : Mono r.incl := r.mono_incl
    have : Epi r.proj := r.epi_proj
    have : IsIso (T.map r.incl) := Localization.inverts T P.isoModSerre r.incl r.isoModSerre_incl
    have : IsIso (T.map r.proj) := Localization.inverts T P.isoModSerre r.proj r.isoModSerre_proj
    have hker_zero : kernel.ι r.proj = 0 := by
      by_contra hker_ne
      have : IsIso (kernel.ι r.proj) := isIso_of_mono_of_ne_zero hker_ne
      exact hX (P.prop_of_iso (asIso (kernel.ι r.proj)) r.kernel_proj_mem)
    have : Mono r.proj := Abelian.mono_of_kernel_ι_eq_zero r.proj hker_zero
    have : IsIso r.proj := isIso_of_mono_of_epi r.proj
    let f : r.sub ⟶ X := r.hom ≫ inv r.proj
    have hTf : T.map f = T.map r.incl ≫ g := by
      apply (cancel_mono (T.map r.proj)).mp
      rw [← Functor.map_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← hr,
        Category.assoc, GabrielRoof.map_incl_comp_eval_comp_map_proj]
    have hf_ne : f ≠ 0 := by
      intro hf0
      apply hg_ne
      have : T.map r.incl ≫ g = 0 := by rw [← hTf, hf0, T.map_zero]
      have : inv (T.map r.incl) ≫ T.map r.incl ≫ g = 0 := by rw [this, comp_zero]
      simpa using this
    have : Epi f := epi_of_ne_zero_to_simple hf_ne
    have : T.PreservesEpimorphisms := SerreClassLocalization.preservesEpimorphisms T P
    have : Epi (T.map f) := inferInstance
    have : Mono (T.map f) := by
      rw [hTf]
      exact inferInstance
    have : IsIso (T.map f) := isIso_of_mono_of_epi (T.map f)
    have hfac : T.map r.incl ≫ e.hom ≫ fbar = T.map f := by
      simpa [g, Category.assoc] using hTf.symm
    have hef_iso : IsIso (e.hom ≫ fbar) :=
      IsIso.of_isIso_fac_left (f := T.map r.incl) (g := e.hom ≫ fbar) (h := T.map f) hfac
    exact IsIso.of_isIso_fac_left (f := e.hom) (g := fbar) (h := e.hom ≫ fbar) rfl

/-- **Lemma 3.1 (length-1 case)** (`main.tex:392-394`): If `X` is a simple object of `A` not lying
in `P`, then `objectLength (T.obj X) = 1`. -/
theorem objectLength_obj_eq_one_of_simple_of_not_mem {P : ObjectProperty A} [P.IsSerreClass]
    (T : A ⥤ D) [T.Additive] [T.IsLocalization P.isoModSerre] {X : A} [Simple X] (hX : ¬ P X) :
    objectLength (T.obj X) = 1 := by
  have : Simple (T.obj X) := simple_obj_of_simple_of_not_mem T hX
  exact objectLength_eq_one_of_simple (T.obj X)

/-- **Lemma 3.1** (`main.tex:392-394`): Every simple object `X` in `A` has length `0` or `1` in
the quotient category `A / P`. -/
theorem simple_obj_length_zero_or_one (P : ObjectProperty A) [P.IsSerreClass]
    (T : A ⥤ D) [T.Additive] [T.IsLocalization P.isoModSerre] {X : A} [Simple X] :
    objectLength (T.obj X) = 0 ∨ objectLength (T.obj X) = 1 := by
  by_cases hX : P X
  · exact Or.inl (objectLength_obj_eq_zero_of_mem T hX)
  · exact Or.inr (objectLength_obj_eq_one_of_simple_of_not_mem T hX)

/-- **Proposition 3.2 (length bound)** (`main.tex:428-452`): For every object `X` in `A`,
`objectLength (T.obj X) ≤ objectLength X`. -/
theorem objectLength_map_le (P : ObjectProperty A) [P.IsSerreClass]
    (T : A ⥤ D) [T.Additive] [T.IsLocalization P.isoModSerre] (X : A) :
    objectLength (T.obj X) ≤ objectLength X := by
  by_cases htop : objectLength X = ⊤
  · rw [htop]
    exact le_top
  · have hfl : IsFiniteLengthObject X :=
      (isFiniteLengthObject_iff_objectLength_ne_top X).mpr htop
    obtain ⟨s, hbot, hlast⟩ := (isFiniteLengthObject_iff_exists_compositionSeries X).mp hfl
    have hlen_eq : objectLength X = (s.length : ℕ∞) := by
      have hkd := ModularLattice.krullDim_compositionSeries s hbot hlast
      rw [← coe_objectLength X] at hkd
      exact (WithBot.coe_injective (by simpa using hkd)).symm
    have hstep : ∀ (i : ℕ) (hi : i ≤ s.length),
        objectLength (T.obj (s ⟨i, Nat.lt_succ_of_le hi⟩ : A)) ≤ (i : ℕ∞) := by
      intro i
      induction i with
      | zero =>
        intro hi
        have hs0 : s ⟨0, Nat.lt_succ_of_le hi⟩ = ⊥ := by
          simpa [RelSeries.head] using hbot
        have hzero : IsZero ((s ⟨0, Nat.lt_succ_of_le hi⟩ : Subobject X) : A) :=
          (isZero_subobject_bot X).of_iso (Subobject.isoOfEq _ _ hs0)
        have hTzero : IsZero (T.obj (s ⟨0, Nat.lt_succ_of_le hi⟩ : A)) :=
          T.map_isZero hzero
        rw [(objectLength_eq_zero_iff _).mpr hTzero]
        exact bot_le
      | succ i ih =>
        intro hi
        let U : Subobject X := s ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩
        let V : Subobject X := s ⟨i + 1, Nat.lt_succ_of_le hi⟩
        have hcov : U ⋖ V := s.step ⟨i, hi⟩
        let u : (U : A) ⟶ (V : A) := Subobject.ofLE U V hcov.le
        have hS : (ShortComplex.mk u (cokernel.π u) (cokernel.condition u)).ShortExact :=
          shortExact_mono_cokernel u
        have hTS : ((ShortComplex.mk u (cokernel.π u) (cokernel.condition u)).map T).ShortExact :=
          shortExact_map P T hS
        have hadd : objectLength (T.obj (V : A)) =
            objectLength (T.obj (U : A)) + objectLength (T.obj (cokernel u)) := by
          simpa using hTS.objectLength_eq_add
        have : Simple (cokernel u) := simple_cokernel_ofLE_of_covBy hcov
        have hq_le : objectLength (T.obj (cokernel u)) ≤ 1 := by
          rcases simple_obj_length_zero_or_one P T (X := cokernel u) with h0 | h1
          · rw [h0]; exact bot_le
          · rw [h1]
        rw [hadd, Nat.cast_succ]
        exact add_le_add (ih (Nat.le_of_succ_le hi)) hq_le
    have hlast_le := hstep s.length le_rfl
    have hslast : s ⟨s.length, Nat.lt_succ_self s.length⟩ = ⊤ := hlast
    have eX : T.obj X ≅ T.obj (s ⟨s.length, Nat.lt_succ_self s.length⟩ : A) :=
      T.mapIso ((subobjectTopIso X).symm.trans (Subobject.isoOfEq _ _ hslast.symm))
    rw [objectLength_eq_of_iso eX, hlen_eq]
    exact hlast_le

/-- If `X` has finite length in `A`, then `T.obj X` has finite length in `A / P`. -/
theorem isFiniteLengthObject_map (P : ObjectProperty A) [P.IsSerreClass]
    (T : A ⥤ D) [T.Additive] [T.IsLocalization P.isoModSerre]
    (X : A) [IsFiniteLengthObject X] :
    IsFiniteLengthObject (T.obj X) := by
  rw [isFiniteLengthObject_iff_objectLength_lt_top]
  exact lt_of_le_of_lt (objectLength_map_le P T X)
    ((isFiniteLengthObject_iff_objectLength_lt_top X).mp inferInstance)

/-- **Proposition 3.2** (`main.tex:428-430`): If every object of `A` has finite length, then every
object of `A / P` has finite length. -/
theorem isLengthAbelianCat_quotient (P : ObjectProperty A) [P.IsSerreClass]
    (T : A ⥤ D) [T.Additive] [T.IsLocalization P.isoModSerre] [IsLengthAbelianCat A] :
    IsLengthAbelianCat D := by
  have : T.EssSurj := Localization.essSurj T P.isoModSerre
  refine ⟨fun Y ↦ ?_⟩
  have : IsFiniteLengthObject (T.objPreimage Y) :=
    IsLengthAbelianCat.isFiniteLengthObject (T.objPreimage Y)
  have : IsFiniteLengthObject (T.obj (T.objPreimage Y)) :=
    isFiniteLengthObject_map P T (T.objPreimage Y)
  exact (isFiniteLengthObject_iff_of_iso (T.objObjPreimageIso Y)).mp this

end Section3_Length

section Section3_HomFinite

variable {k : Type w} [Field k]
  {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D]

/-- When `M` has no proper subobject with quotient in `P` and `N` has no nonzero subobject in `P`,
the functor `T` induces a `k`-linear equivalence `(M ⟶ N) ≃ₗ[k] (T.obj M ⟶ T.obj N)`
(`main.tex:461-471`). -/
noncomputable def homLinearEquiv_of_no_serre_quotient_no_serre_sub
    {P : ObjectProperty A} [P.IsSerreClass]
    (T : A ⥤ D) [T.Additive] [T.Linear k] [T.IsLocalization P.isoModSerre] {M N : A}
    (hM : ∀ U : Subobject M, U < ⊤ → ¬ P (cokernel U.arrow))
    (hN : ∀ V : Subobject N, ⊥ < V → ¬ P (V : A)) :
    (M ⟶ N) ≃ₗ[k] (T.obj M ⟶ T.obj N) := by
  let Φ : (M ⟶ N) →ₗ[k] (T.obj M ⟶ T.obj N) :=
    { toFun := fun f ↦ T.map f
      map_add' := fun _ _ ↦ T.map_add
      map_smul' := fun c f ↦ T.map_smul c f }
  have hbij : Function.Bijective Φ := by
    constructor
    · intro f₁ f₂ hfeq
      have h0 : T.map (f₁ - f₂) = 0 := by
        rw [T.map_sub, sub_eq_zero]
        exact hfeq
      have himg : P (Abelian.image (f₁ - f₂)) := (map_eq_zero_iff T (f₁ - f₂)).mp h0
      let V : Subobject N := Subobject.mk (Abelian.image.ι (f₁ - f₂))
      have hPV : P (V : A) := P.prop_of_iso (Subobject.underlyingIso _).symm himg
      have hVbot : V = ⊥ := by
        by_contra hne
        exact hN V (lt_of_le_of_ne bot_le (Ne.symm hne)) hPV
      have hzero_img : IsZero (Abelian.image (f₁ - f₂)) :=
        ((isZero_subobject_bot N).of_iso (Subobject.isoOfEq V ⊥ hVbot)).of_iso
          (Subobject.underlyingIso _).symm
      have hdiff0 : f₁ - f₂ = 0 := by
        rw [← Abelian.image.fac (f₁ - f₂), hzero_img.eq_of_src (Abelian.image.ι (f₁ - f₂)) 0,
          comp_zero]
      exact sub_eq_zero.mp hdiff0
    · intro φ
      obtain ⟨r, hr⟩ := exists_gabrielRoof (P := P) T φ
      have : Mono r.incl := r.mono_incl
      have : Epi r.proj := r.epi_proj
      let U : Subobject M := Subobject.mk r.incl
      have hPU : P (cokernel U.arrow) := by
        have eCok : cokernel r.incl ≅ cokernel U.arrow :=
          cokernel.mapIso r.incl U.arrow (Subobject.underlyingIso r.incl).symm (Iso.refl M)
            (by simp [U])
        exact P.prop_of_iso eCok r.cokernel_incl_mem
      have hUtop : U = ⊤ := by
        by_contra hne
        exact hM U (lt_of_le_of_ne le_top hne) hPU
      have : IsIso r.incl := (Subobject.isIso_iff_mk_eq_top r.incl).mpr hUtop
      let V : Subobject N := kernelSubobject r.proj
      have hPV : P (V : A) := P.prop_of_iso (kernelSubobjectIso r.proj).symm r.kernel_proj_mem
      have hVbot : V = ⊥ := by
        by_contra hne
        exact hN V (lt_of_le_of_ne bot_le (Ne.symm hne)) hPV
      have hker0 : kernel.ι r.proj = 0 := by
        have hzero_ker : IsZero (kernel r.proj) :=
          ((isZero_subobject_bot N).of_iso (Subobject.isoOfEq V ⊥ hVbot)).of_iso
            (kernelSubobjectIso r.proj).symm
        exact hzero_ker.eq_of_src _ _
      have : Mono r.proj := Abelian.mono_of_kernel_ι_eq_zero r.proj hker0
      have : IsIso r.proj := isIso_of_mono_of_epi r.proj
      refine ⟨inv r.incl ≫ r.hom ≫ inv r.proj, ?_⟩
      change T.map (inv r.incl ≫ r.hom ≫ inv r.proj) = φ
      have : IsIso (T.map r.incl) := inferInstance
      have : IsIso (T.map r.proj) := inferInstance
      apply (cancel_epi (T.map r.incl)).mp
      apply (cancel_mono (T.map r.proj)).mp
      rw [← hr]
      simp [Category.assoc]
  exact LinearEquiv.ofBijective Φ hbij

/-- **Lemma 3.3** (`main.tex:456-474`): If `A` is a locally finite `k`-linear abelian category,
then `T.obj M ⟶ T.obj N` is a finite-dimensional `k`-vector space for all `M, N : A`. -/
theorem finiteDimensional_hom_map (P : ObjectProperty A) [P.IsSerreClass]
    (T : A ⥤ D) [T.Additive] [T.Linear k] [T.IsLocalization P.isoModSerre]
    [IsLocallyFiniteLinearAbelian k A] (M N : A) :
    FiniteDimensional k (T.obj M ⟶ T.obj N) := by
  suffices h : ∀ (n : ℕ) (M N : A),
      (objectLength M).toNat + (objectLength N).toNat = n →
      FiniteDimensional k (T.obj M ⟶ T.obj N) by
    exact h _ M N rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M N hn
    have hflM : IsFiniteLengthObject M := IsLengthAbelianCat.isFiniteLengthObject M
    have hflN : IsFiniteLengthObject N := IsLengthAbelianCat.isFiniteLengthObject N
    by_cases hM : ∃ U : Subobject M, U < ⊤ ∧ P (cokernel U.arrow)
    · obtain ⟨U, hU_lt, hPU⟩ := hM
      have hS := shortExact_mono_cokernel U.arrow
      have hadd := hS.toNat_objectLength_eq_add
      have hflCok : IsFiniteLengthObject (cokernel U.arrow) :=
        IsLengthAbelianCat.isFiniteLengthObject (cokernel U.arrow)
      have hcok_nz : ¬ IsZero (cokernel U.arrow) := by
        intro hz
        have hp0 : cokernel.π U.arrow = 0 := hz.eq_of_tgt _ _
        have : Epi U.arrow := Abelian.epi_of_cokernel_π_eq_zero U.arrow hp0
        have : IsIso U.arrow := isIso_of_mono_of_epi U.arrow
        have hUtop : U = ⊤ := by
          rw [← Subobject.mk_arrow U]
          exact (Subobject.isIso_iff_mk_eq_top U.arrow).mp inferInstance
        exact hU_lt.ne hUtop
      have hcok_pos : 0 < (objectLength (cokernel U.arrow)).toNat := by
        have hne0 : objectLength (cokernel U.arrow) ≠ 0 :=
          mt (objectLength_eq_zero_iff _).mp hcok_nz
        have hneTop : objectLength (cokernel U.arrow) ≠ ⊤ :=
          (isFiniteLengthObject_iff_objectLength_ne_top _).mp hflCok
        cases hlen : objectLength (cokernel U.arrow) with
        | top => exact absurd hlen hneTop
        | coe m =>
          have hm : m ≠ 0 := fun hm0 ↦ hne0 (by simp [hlen, hm0])
          simpa using Nat.pos_of_ne_zero hm
      have hlt : (objectLength (U : A)).toNat + (objectLength N).toNat < n := by
        dsimp at hadd
        omega
      have : FiniteDimensional k (T.obj (U : A) ⟶ T.obj N) := ih _ hlt (U : A) N rfl
      have hker0 : P (kernel U.arrow) := P.prop_of_isZero (isZero_kernel_of_mono U.arrow)
      have : IsIso (T.map U.arrow) := (isIso_map_iff T U.arrow).mpr ⟨hker0, hPU⟩
      let e : (T.obj (U : A) ⟶ T.obj N) ≃ₗ[k] (T.obj M ⟶ T.obj N) :=
        { toFun := fun g ↦ inv (T.map U.arrow) ≫ g
          invFun := fun f ↦ T.map U.arrow ≫ f
          map_add' := fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _
          map_smul' := fun _ _ ↦ by simp
          left_inv := fun g ↦ by simp
          right_inv := fun f ↦ by simp }
      exact Module.Finite.equiv e
    · by_cases hN : ∃ V : Subobject N, ⊥ < V ∧ P (V : A)
      · obtain ⟨V, hV_gt, hPV⟩ := hN
        have hS := shortExact_mono_cokernel V.arrow
        have hadd := hS.toNat_objectLength_eq_add
        have hflV : IsFiniteLengthObject (V : A) :=
          IsLengthAbelianCat.isFiniteLengthObject (V : A)
        have hV_nz : ¬ IsZero (V : A) := by
          intro hz
          have hVbot : V = ⊥ := by
            refine le_antisymm (Subobject.le_of_comm (0 : (V : A) ⟶ _) ?_) bot_le
            exact hz.eq_of_src _ _
          exact hV_gt.ne' hVbot
        have hV_pos : 0 < (objectLength (V : A)).toNat := by
          have hne0 : objectLength (V : A) ≠ 0 := mt (objectLength_eq_zero_iff _).mp hV_nz
          have hneTop : objectLength (V : A) ≠ ⊤ :=
            (isFiniteLengthObject_iff_objectLength_ne_top _).mp hflV
          cases hlen : objectLength (V : A) with
          | top => exact absurd hlen hneTop
          | coe m =>
            have hm : m ≠ 0 := fun hm0 ↦ hne0 (by simp [hlen, hm0])
            simpa using Nat.pos_of_ne_zero hm
        have hlt : (objectLength M).toNat + (objectLength (cokernel V.arrow)).toNat < n := by
          dsimp at hadd
          omega
        have : FiniteDimensional k (T.obj M ⟶ T.obj (cokernel V.arrow)) :=
          ih _ hlt M (cokernel V.arrow) rfl
        have hker : P (kernel (cokernel.π V.arrow)) := by
          have eKer : (V : A) ≅ kernel (cokernel.π V.arrow) :=
            (Limits.imageMonoIsoSource V.arrow).symm.trans (Abelian.imageIsoImage V.arrow).symm
          exact P.prop_of_iso eKer hPV
        have hcok0 : P (cokernel (cokernel.π V.arrow)) :=
          P.prop_of_isZero (isZero_cokernel_of_epi (cokernel.π V.arrow))
        have : IsIso (T.map (cokernel.π V.arrow)) :=
          (isIso_map_iff T (cokernel.π V.arrow)).mpr ⟨hker, hcok0⟩
        let e : (T.obj M ⟶ T.obj (cokernel V.arrow)) ≃ₗ[k] (T.obj M ⟶ T.obj N) :=
          { toFun := fun g ↦ g ≫ inv (T.map (cokernel.π V.arrow))
            invFun := fun f ↦ f ≫ T.map (cokernel.π V.arrow)
            map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _
            map_smul' := fun _ _ ↦ by simp
            left_inv := fun g ↦ by simp
            right_inv := fun f ↦ by simp }
        exact Module.Finite.equiv e
      · push Not at hM hN
        have : FiniteDimensional k (M ⟶ N) :=
          IsHomFiniteCategory.finiteDimensional_hom (k := k) M N
        exact Module.Finite.equiv
          (homLinearEquiv_of_no_serre_quotient_no_serre_sub (k := k) T hM hN)

/-- **Lemma 3.3 (arbitrary objects)** (`main.tex:456-458`): Every Hom-space `X ⟶ Y` in the
quotient category `A / P` is a finite-dimensional `k`-vector space. -/
theorem finiteDimensional_hom_quotient (P : ObjectProperty A) [P.IsSerreClass]
    (T : A ⥤ D) [T.Additive] [T.Linear k] [T.IsLocalization P.isoModSerre]
    [IsLocallyFiniteLinearAbelian k A] (X Y : D) :
    FiniteDimensional k (X ⟶ Y) := by
  have : T.EssSurj := Localization.essSurj T P.isoModSerre
  let eX : T.obj (T.objPreimage X) ≅ X := T.objObjPreimageIso X
  let eY : T.obj (T.objPreimage Y) ≅ Y := T.objObjPreimageIso Y
  have : FiniteDimensional k (T.obj (T.objPreimage X) ⟶ T.obj (T.objPreimage Y)) :=
    finiteDimensional_hom_map (k := k) P T (T.objPreimage X) (T.objPreimage Y)
  let e : (T.obj (T.objPreimage X) ⟶ T.obj (T.objPreimage Y)) ≃ₗ[k] (X ⟶ Y) :=
    { toFun := fun f ↦ eX.inv ≫ f ≫ eY.hom
      invFun := fun g ↦ eX.hom ≫ g ≫ eY.inv
      map_add' := fun _ _ ↦ by simp [Preadditive.comp_add, Preadditive.add_comp]
      map_smul' := fun _ _ ↦ by simp
      left_inv := fun f ↦ by simp
      right_inv := fun g ↦ by simp }
  exact Module.Finite.equiv e

/-- **Lemma 3.3 (Hom-finite class)** (`main.tex:456-458`): The quotient category `A / P` of a
locally finite `k`-linear abelian category `A` is Hom-finite. -/
theorem isHomFiniteCategory_quotient (P : ObjectProperty A) [P.IsSerreClass]
    (T : A ⥤ D) [T.Additive] [T.Linear k] [T.IsLocalization P.isoModSerre]
    [IsLocallyFiniteLinearAbelian k A] :
    IsHomFiniteCategory k D where
  finiteDimensional_hom := finiteDimensional_hom_quotient (k := k) P T

/-- **Proposition 3.4** (`main.tex:478-480`): The quotient category `A / P` of a locally finite
`k`-linear abelian category `A` is again a locally finite `k`-linear abelian category. -/
theorem isLocallyFiniteLinearAbelian_quotient (P : ObjectProperty A) [P.IsSerreClass]
    (T : A ⥤ D) [T.Additive] [T.Linear k] [T.IsLocalization P.isoModSerre]
    [IsLocallyFiniteLinearAbelian k A] :
    IsLocallyFiniteLinearAbelian k D := by
  have : IsHomFiniteCategory k D := isHomFiniteCategory_quotient (k := k) P T
  have : IsLengthAbelianCat D := isLengthAbelianCat_quotient P T
  exact {}

end Section3_HomFinite

section CanonicalQuotient

variable {k : Type w} [Field k]
  {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
  (P : ObjectProperty A) [P.IsSerreClass]

/-- **Proposition 3.4 (canonical localization model)** (`main.tex:478-480`): Under its canonical
abelian structure and `k`-linear structure from `Localization.Linear`, the Gabriel quotient
`SerreQuot P` of a locally finite `k`-linear abelian category `A` is locally finite. -/
theorem isLocallyFiniteLinearAbelian_serreQuot [IsLocallyFiniteLinearAbelian k A] :
    let : Abelian (SerreQuot P) := SerreClassLocalization.abelian P.isoModSerre.Q P
    IsLocallyFiniteLinearAbelian k (SerreQuot P) := by
  let : Abelian (SerreQuot P) := SerreClassLocalization.abelian P.isoModSerre.Q P
  exact isLocallyFiniteLinearAbelian_quotient (k := k) P (canonFunctor P)

end CanonicalQuotient

end Papers.arxiv_2403_06244
