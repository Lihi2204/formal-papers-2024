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

public import Papers.arxiv_2408_14098.CounterexampleModels
public import Papers.arxiv_2408_14098.Defs
public import Papers.arxiv_2408_14098.RetractErrata

import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Standing Non-Vacuity and Exactness-Condition Errata Counterexamples (`arXiv:2408.14098`)

This module establishes standing non-vacuity and proves the two exactness-condition
counterexamples on `RepA3 := Fin 3 ⥤ FGModuleRepr.{0} ℚ`:

1. `leftAdmissible_u_exact_counterexample`: under the source's literal "$\mathcal{U}$-exact"
   condition in Section 3 (`main.tex`, line 496), Lemma 3.2, Theorem 3.3, and Theorem 1.1(1) fail.
2. `rightAdmissible_v_coexact_only_counterexample`: under the source's literal
   "$\mathcal{V}$-coexact"-only condition in Section 4 (`main.tex`, lines 682--683),
   $\mathbb{G}$ fails to be faithful, refuting Theorem 4.2, Theorem 1.1(2), and Section 4's
   cosyzygy corollary.
3. `standing_hypotheses_nonvacuous`: all standing and section hypotheses hold jointly on a
   non-degenerate `RepA3` configuration.
-/

namespace Papers.arxiv_2408_14098

open CategoryTheory CategoryTheory.Extriangulated CategoryTheory.Limits Opposite TauCeti ZeroObject
open CounterexampleModels
open scoped CounterexampleModels

public section

/-! ### Literal Section 3 & 4 Definitions for Errata 3 & 4 -/

section LiteralDefs

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- The source preprint's literal Section 3 definition of `X^U_L` (`main.tex`, lines 494--496),
requiring `IsExactOn S U` instead of `IsCoexactOn S U`. -/
@[expose]
def literalLeftAdmissibleSubcat (S : ExtriangulatedStructure.{w} C)
    (U X : ObjectProperty C) : ObjectProperty C :=
  fun A ↦ ∃ (X₀ X₁ : C) (x : A ⟶ X₀) (y : X₀ ⟶ X₁) (δ : S.EObj X₁ A),
    X X₀ ∧ X X₁ ∧ IsExactOn S U x y δ

lemma literalLeftAdmissibleSubcat_def (S : ExtriangulatedStructure.{w} C)
    (U X : ObjectProperty C) :
    literalLeftAdmissibleSubcat S U X =
      fun A ↦ ∃ (X₀ X₁ : C) (x : A ⟶ X₀) (y : X₀ ⟶ X₁) (δ : S.EObj X₁ A),
        X X₀ ∧ X X₁ ∧ IsExactOn S U x y δ :=
  rfl

@[simp]
lemma mem_literalLeftAdmissibleSubcat_iff (S : ExtriangulatedStructure.{w} C)
    (U X : ObjectProperty C) (A : C) :
    literalLeftAdmissibleSubcat S U X A ↔
      ∃ (X₀ X₁ : C) (x : A ⟶ X₀) (y : X₀ ⟶ X₁) (δ : S.EObj X₁ A),
        X X₀ ∧ X X₁ ∧ IsExactOn S U x y δ :=
  Iff.rfl

/-- The source preprint's literal Section 4 definition of `X^R_V` (`main.tex`, lines 682--684),
requiring only `IsCoexactOn S V` without `IsExactOn S V`. -/
@[expose]
def literalRightAdmissibleSubcat (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) : ObjectProperty C :=
  fun A ↦ ∃ (X₁ X₀ : C) (a : X₁ ⟶ X₀) (b : X₀ ⟶ A) (δ : S.EObj A X₁),
    X X₁ ∧ X X₀ ∧ IsCoexactOn S V a b δ

lemma literalRightAdmissibleSubcat_def (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) :
    literalRightAdmissibleSubcat S V X =
      fun A ↦ ∃ (X₁ X₀ : C) (a : X₁ ⟶ X₀) (b : X₀ ⟶ A) (δ : S.EObj A X₁),
        X X₁ ∧ X X₀ ∧ IsCoexactOn S V a b δ :=
  rfl

@[simp]
lemma mem_literalRightAdmissibleSubcat_iff (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) (A : C) :
    literalRightAdmissibleSubcat S V X A ↔
      ∃ (X₁ X₀ : C) (a : X₁ ⟶ X₀) (b : X₀ ⟶ A) (δ : S.EObj A X₁),
        X X₁ ∧ X X₀ ∧ IsCoexactOn S V a b δ :=
  Iff.rfl

omit [HasZeroObject C] [HasBinaryBiproducts C] in
/-- Canonical additive functor from `X / [V]` to `C / [V]` induced by `X.ι ⋙ quotientFunctor V`. -/
@[expose]
noncomputable def stableToQuotientFunctor (V X : ObjectProperty C) :
    stableQuotient V X ⥤ quotientCat V :=
  (subcatProp V X).factorIdeal.lift (X.ι ⋙ quotientFunctor V) (by
    intro a b f hf
    rw [Functor.mem_kerIdeal_hom, Functor.comp_map, ObjectProperty.ι_map,
      TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff]
    exact mem_factorIdeal_of_mem_subcatFactorIdeal hf)

omit [HasZeroObject C] [HasBinaryBiproducts C] in
lemma stableToQuotientFunctor_obj (V X : ObjectProperty C) (x : X.FullSubcategory) :
    (stableToQuotientFunctor V X).obj ((stableQuotientFunctor V X).obj x) =
      (quotientFunctor V).obj x.obj :=
  rfl

omit [HasZeroObject C] [HasBinaryBiproducts C] in
lemma stableToQuotientFunctor_map (V X : ObjectProperty C) {x y : X.FullSubcategory}
    (f : x ⟶ y) :
    (stableToQuotientFunctor V X).map ((stableQuotientFunctor V X).map f) =
      (quotientFunctor V).map f.hom :=
  rfl

private instance instAdditivePreadditiveYoneda {D : Type u} [Category.{v} D] [Preadditive D] :
    (preadditiveYoneda : D ⥤ Dᵒᵖ ⥤ AddCommGrpCat.{v}).Additive where
  map_add {_ _} f g := by ext X h; simp

private instance instAdditiveWhiskeringLeft {D₁ D₂ : Type u} [Category.{v} D₁] [Category.{v} D₂]
    (F : D₁ ⥤ D₂) :
    ((Functor.whiskeringLeft D₁ D₂ AddCommGrpCat.{v}).obj F).Additive where
  map_add {_ _} α β := by ext X; rfl

/-- The source preprint's literal functor `𝕂 : X^R_V ⥤ Mod (X / [V])` on the
`IsCoexactOn`-only category `literalRightAdmissibleSubcat S V X`. -/
@[expose]
noncomputable def literalRightHomFunctorK (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) :
    (literalRightAdmissibleSubcat S V X).FullSubcategory ⥤ ModCat (stableQuotient V X) :=
  (literalRightAdmissibleSubcat S V X).ι ⋙ quotientFunctor V ⋙ preadditiveYoneda ⋙
    (Functor.whiskeringLeft (stableQuotient V X)ᵒᵖ (quotientCat V)ᵒᵖ AddCommGrpCat.{v}).obj
      (stableToQuotientFunctor V X).op

instance instAdditiveLiteralRightHomFunctorK (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) :
    (literalRightHomFunctorK S V X).Additive := by
  dsimp only [literalRightHomFunctorK]
  infer_instance

private lemma isZero_literalRightHomFunctorK_obj (S : ExtriangulatedStructure.{w} C)
    {V X : ObjectProperty C} (hX : IsSelforthogonal S X)
    {A : (literalRightAdmissibleSubcat S V X).FullSubcategory}
    (hA : literalCosyzygySubcat S V X A.obj) :
    IsZero ((literalRightHomFunctorK S V X).obj A) := by
  obtain ⟨X₀, V₀, x, y, δ, hX₀, htri, hx⟩ := hA
  refine Functor.isZero _ fun z ↦ ?_
  have hsub : Subsingleton (((literalRightHomFunctorK S V X).obj A).obj z) := by
    suffices ∀ h : ((literalRightHomFunctorK S V X).obj A).obj z, h = 0 from
      ⟨fun f g ↦ (this f).trans (this g).symm⟩
    intro h
    change (quotientFunctor V).obj z.unop.as.obj ⟶ (quotientFunctor V).obj A.obj at h
    obtain ⟨f₀, rfl⟩ := (quotientFunctor V).map_surjective h
    obtain ⟨u, hu⟩ := (htri.exists_comp_y_eq_iff f₀).mp
      (hX.ext_eq_zero z.unop.as.property hX₀ _)
    rw [← hu, (quotientFunctor V).map_comp]
    have hy0 : (quotientFunctor V).map y = 0 := by
      rw [TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff]
      simpa using V.comp_mem_factorIdeal hx.prop (𝟙 V₀) y
    change (quotientFunctor V).map u ≫ (quotientFunctor V).map y = 0
    rw [hy0, comp_zero]
  rw [IsZero.iff_id_eq_zero]
  ext v
  exact Subsingleton.elim _ _

/-- The source preprint's literal functor `𝔾 : X^R_V / [Ω⁻¹_V X] ⥤ Mod (X / [V])` on the
`IsCoexactOn`-only category `literalRightAdmissibleSubcat S V X`. -/
@[expose]
noncomputable def literalRightHomFunctorG (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) (hX : IsSelforthogonal S X) :
    stableQuotient (literalCosyzygySubcat S V X) (literalRightAdmissibleSubcat S V X) ⥤
      ModCat (stableQuotient V X) :=
  (subcatProp (literalCosyzygySubcat S V X) (literalRightAdmissibleSubcat S V X)).factorIdeal.lift
    (literalRightHomFunctorK S V X) (by
      rw [(subcatProp _ _).factorIdeal_le_iff]
      intro a b z hz i p
      rw [Functor.mem_kerIdeal_hom, Functor.map_comp]
      have hz0 : IsZero ((literalRightHomFunctorK S V X).obj z) :=
        isZero_literalRightHomFunctorK_obj S hX hz
      rw [hz0.eq_of_tgt ((literalRightHomFunctorK S V X).map i) 0, zero_comp])

noncomputable instance instAdditiveLiteralRightHomFunctorG (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) (hX : IsSelforthogonal S X) :
    (literalRightHomFunctorG S V X hX).Additive where
  map_add {A' B' f g} := by
    obtain ⟨f, rfl⟩ :=
      (stableQuotientFunctor (literalCosyzygySubcat S V X)
        (literalRightAdmissibleSubcat S V X)).map_surjective f
    obtain ⟨g, rfl⟩ :=
      (stableQuotientFunctor (literalCosyzygySubcat S V X)
        (literalRightAdmissibleSubcat S V X)).map_surjective g
    rw [← Functor.map_add]
    exact (literalRightHomFunctorK S V X).map_add

lemma literalRightHomFunctorG_obj (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) (hX : IsSelforthogonal S X)
    (A : (literalRightAdmissibleSubcat S V X).FullSubcategory) :
    (literalRightHomFunctorG S V X hX).obj
        ((stableQuotientFunctor (literalCosyzygySubcat S V X)
          (literalRightAdmissibleSubcat S V X)).obj A) =
      (literalRightHomFunctorK S V X).obj A :=
  rfl

lemma literalRightHomFunctorG_map (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) (hX : IsSelforthogonal S X)
    {A B : (literalRightAdmissibleSubcat S V X).FullSubcategory} (f : A ⟶ B) :
    (literalRightHomFunctorG S V X hX).map
        ((stableQuotientFunctor (literalCosyzygySubcat S V X)
          (literalRightAdmissibleSubcat S V X)).map f) =
      (literalRightHomFunctorK S V X).map f :=
  rfl

end LiteralDefs

/-! ### Auxiliary Properties on `RepA3` and Errata 3 & 4 + Standing Non-Vacuity -/

section RepA3Errata

private lemma repA3_inj_U_props :
    let S := ExtriangulatedStructure.abelian RepA3
    let X : ObjectProperty RepA3 := injectiveSubcat S
    let U : ObjectProperty RepA3 := X ⊓ fun W ↦ Mono (W.map fin3_01)
    U.ContainsZero ∧ U.IsClosedUnderIsomorphisms ∧ U.IsClosedUnderBinaryProducts ∧
      IsStronglyContravariantlyFiniteIn S U X := by
  intro S X U
  have hU0 : U.ContainsZero := ⟨0, isZero_zero _, ⟨X.prop_zero,
    (IsSplitMono.mk' ⟨0, (repA3_eval_zero_isZero 0).eq_of_src _ _⟩).mono⟩⟩
  have hUiso : U.IsClosedUnderIsomorphisms := ⟨fun {A B} e ⟨hAX, hmA⟩ ↦ by
    refine ⟨X.prop_of_iso e hAX, ?_⟩
    have hid : e.inv.app 1 ≫ e.hom.app 1 = 𝟙 (B.obj 1) :=
      congrArg (fun η : B ⟶ B ↦ η.app 1) e.inv_hom_id
    have hmap : B.map fin3_01 = (e.inv.app 0 ≫ A.map fin3_01) ≫ e.hom.app 1 := by
      rw [← e.inv.naturality fin3_01, Category.assoc, hid, Category.comp_id]
    change Mono (B.map fin3_01)
    rw [hmap]
    have : Mono (A.map fin3_01) := hmA
    have : Mono (e.inv.app 0 ≫ A.map fin3_01) := mono_comp _ _
    exact mono_comp _ _⟩
  have hUbip : U.IsClosedUnderBinaryProducts :=
    U.isClosedUnderBinaryProducts_of_prop_biprod fun _ _ ⟨hMX, hmM⟩ ⟨hNX, hmN⟩ ↦
      ⟨X.prop_biprod_of_isClosedUnderBinaryProducts hMX hNX, repA3_mono01_biprod hmM hmN⟩
  have hcontra : IsStronglyContravariantlyFiniteIn S U X := by
    intro A hA
    obtain ⟨h01, _⟩ := repA3_epi_of_isInjective hA
    obtain ⟨σ₀₁, hσ₀₁⟩ := fg_isSplitEpi_of_epi (A.map fin3_01)
    let K := kernel (A.map fin3_01)
    let ιK : K ⟶ A.obj 0 := kernel.ι (A.map fin3_01)
    obtain ⟨r, hr⟩ := fg_isSplitMono_of_mono ιK
    let U₀ : RepA3 := mkRepA3 (biprod.lift (A.map fin3_01) r : A.obj 0 ⟶ A.obj 1 ⊞ K)
      (biprod.desc (A.map fin3_12) 0 : A.obj 1 ⊞ K ⟶ A.obj 2)
    let f : U₀ ⟶ A := mkRepA3Hom (𝟙 (A.obj 0)) biprod.fst (𝟙 (A.obj 2))
      (by simp [U₀]) (by apply biprod.hom_ext' <;> simp [U₀])
    let s₀₁ : A.obj 1 ⟶ A.obj 0 := σ₀₁ - σ₀₁ ≫ r ≫ ιK
    have hU₀01_epi : Epi (U₀.map fin3_01) := by
      refine (IsSplitEpi.mk' ⟨biprod.desc s₀₁ ιK, ?_⟩).epi
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
        simp [U₀, s₀₁, Preadditive.sub_comp, Category.assoc, hσ₀₁, hr,
          show ιK ≫ A.map fin3_01 = 0 from kernel.condition _]
    have hU₀12_epi : Epi (U₀.map fin3_12) := by
      have hdesc : (biprod.desc (A.map fin3_12) 0 : A.obj 1 ⊞ K ⟶ A.obj 2) =
          biprod.fst ≫ A.map fin3_12 := by
        apply biprod.hom_ext' <;> simp
      change Epi (biprod.desc (A.map fin3_12) 0 : A.obj 1 ⊞ K ⟶ A.obj 2)
      rw [hdesc]
      have : Epi (biprod.fst : A.obj 1 ⊞ K ⟶ A.obj 1) :=
        (IsSplitEpi.mk' ⟨biprod.inl, biprod.inl_fst⟩).epi
      exact epi_comp _ _
    have hLiftMono : Mono (biprod.lift (A.map fin3_01) r) := by
      refine ⟨fun {Z} g₁ g₂ hg ↦ ?_⟩
      rw [← sub_eq_zero]
      have h0' : (g₁ - g₂) ≫ biprod.lift (A.map fin3_01) r = 0 := by
        rw [Preadditive.sub_comp, hg, sub_self]
      have h01' : (g₁ - g₂) ≫ A.map fin3_01 = 0 := by
        rw [← biprod.lift_fst (A.map fin3_01) r, ← Category.assoc, h0', zero_comp]
      have hr' : (g₁ - g₂) ≫ r = 0 := by
        rw [← biprod.lift_snd (A.map fin3_01) r, ← Category.assoc, h0', zero_comp]
      let u : Z ⟶ K := kernel.lift (A.map fin3_01) (g₁ - g₂) h01'
      have hu : u ≫ ιK = g₁ - g₂ := kernel.lift_ι _ _ _
      have hu0 : u = 0 := by
        calc u = u ≫ (ιK ≫ r) := by rw [hr, Category.comp_id]
          _ = (u ≫ ιK) ≫ r := (Category.assoc _ _ _).symm
          _ = 0 := (congrArg (· ≫ r) hu).trans hr'
      rw [← hu, hu0, zero_comp]
    have hU₀m : Mono (U₀.map fin3_01) := hLiftMono
    have : ∀ i : Fin 3, Epi (f.app i) := fin3_forall
      (by change Epi (𝟙 (A.obj 0)); infer_instance)
      (IsSplitEpi.mk' ⟨biprod.inl, by
        change biprod.inl ≫ biprod.fst = 𝟙 (A.obj 1); simp⟩).epi
      (by change Epi (𝟙 (A.obj 2)); infer_instance)
    have : Epi f := NatTrans.epi_of_epi_app f
    obtain ⟨δ, htri⟩ := (ExtriangulatedStructure.abelian_exists_isETriangle_shortComplex_iff
      (ShortComplex.mk (kernel.ι f) f (kernel.condition f))).mpr
      (TauCeti.kernelSequence_shortExact f)
    refine ⟨kernel f, U₀, kernel.ι f, f, δ, htri,
      ⟨⟨repA3_isInjective_of_epi hU₀01_epi hU₀12_epi, hU₀m⟩, fun {W} ⟨_, hmW⟩ g ↦ ?_⟩⟩
    obtain ⟨ρ₀₁, hρ₀₁⟩ := fg_isSplitMono_of_mono (W.map fin3_01)
    refine ⟨mkRepA3Hom (g.app 0) (biprod.lift (g.app 1) (ρ₀₁ ≫ g.app 0 ≫ r)) (g.app 2) ?_ ?_, ?_⟩
    · change W.map fin3_01 ≫ biprod.lift (g.app 1) (ρ₀₁ ≫ g.app 0 ≫ r) =
        g.app 0 ≫ biprod.lift (A.map fin3_01) r
      apply biprod.hom_ext
      · simp [g.naturality fin3_01]
      · simp only [Category.assoc, biprod.lift_snd]
        rw [← Category.assoc, hρ₀₁, Category.id_comp]
    · change W.map fin3_12 ≫ g.app 2 =
        biprod.lift (g.app 1) (ρ₀₁ ≫ g.app 0 ≫ r) ≫ biprod.desc (A.map fin3_12) 0
      simp [g.naturality fin3_12]
    · apply repA3_hom_ext
      · change g.app 0 ≫ 𝟙 (A.obj 0) = g.app 0; simp
      · change biprod.lift (g.app 1) (ρ₀₁ ≫ g.app 0 ≫ r) ≫ biprod.fst = g.app 1; simp
      · change g.app 2 ≫ 𝟙 (A.obj 2) = g.app 2; simp
  exact ⟨hU0, hUiso, hUbip, hcontra⟩

private lemma repA3_proj_V_props :
    let S := ExtriangulatedStructure.abelian RepA3
    let X : ObjectProperty RepA3 := projectiveSubcat S
    let V : ObjectProperty RepA3 := X ⊓ fun W ↦ Epi (W.map fin3_12)
    V.ContainsZero ∧ V.IsClosedUnderIsomorphisms ∧ V.IsClosedUnderBinaryProducts ∧
      IsStronglyCovariantlyFiniteIn S V X := by
  intro S X V
  have hV0 : V.ContainsZero := ⟨0, isZero_zero _, ⟨X.prop_zero,
    (IsSplitEpi.mk' ⟨0, (repA3_eval_zero_isZero 2).eq_of_tgt _ _⟩).epi⟩⟩
  have hViso : V.IsClosedUnderIsomorphisms := ⟨fun {A B} e ⟨hAX, heA⟩ ↦ by
    refine ⟨X.prop_of_iso e hAX, ?_⟩
    have hid : e.inv.app 2 ≫ e.hom.app 2 = 𝟙 (B.obj 2) :=
      congrArg (fun η : B ⟶ B ↦ η.app 2) e.inv_hom_id
    have hmap : B.map fin3_12 = (e.inv.app 1 ≫ A.map fin3_12) ≫ e.hom.app 2 := by
      rw [← e.inv.naturality fin3_12, Category.assoc, hid, Category.comp_id]
    change Epi (B.map fin3_12)
    rw [hmap]
    have : Epi (A.map fin3_12) := heA
    have : Epi (e.inv.app 1 ≫ A.map fin3_12) := epi_comp _ _
    exact epi_comp _ _⟩
  have hVbip : V.IsClosedUnderBinaryProducts :=
    V.isClosedUnderBinaryProducts_of_prop_biprod fun _ _ ⟨hMX, heM⟩ ⟨hNX, heN⟩ ↦
      ⟨X.prop_biprod_of_isClosedUnderBinaryProducts hMX hNX, repA3_epi12_biprod heM heN⟩
  have hcov : IsStronglyCovariantlyFiniteIn S V X := by
    intro A hA
    obtain ⟨h01, h12⟩ := repA3_mono_of_isProjective hA
    obtain ⟨r₁₂, hr₁₂⟩ := fg_isSplitMono_of_mono (A.map fin3_12)
    let V₀ : RepA3 := mkRepA3 (A.map fin3_02) (𝟙 (A.obj 2))
    have hV₀01 : Mono (V₀.map fin3_01) := by
      change Mono (A.map fin3_02); rw [repA3_map_02_eq]; exact mono_comp _ _
    have hV₀12m : Mono (V₀.map fin3_12) := by change Mono (𝟙 (A.obj 2)); infer_instance
    have hV₀12e : Epi (V₀.map fin3_12) := by change Epi (𝟙 (A.obj 2)); infer_instance
    let f : A ⟶ V₀ := mkRepA3Hom (𝟙 (A.obj 0)) (A.map fin3_12) (𝟙 (A.obj 2))
      (by simp [V₀, repA3_map_02_eq]) (by simp [V₀])
    have : ∀ i : Fin 3, Mono (f.app i) := fin3_forall
      (by change Mono (𝟙 (A.obj 0)); infer_instance)
      (by change Mono (A.map fin3_12); exact h12)
      (by change Mono (𝟙 (A.obj 2)); infer_instance)
    have : Mono f := NatTrans.mono_of_mono_app f
    obtain ⟨δ, htri⟩ := (ExtriangulatedStructure.abelian_exists_isETriangle_shortComplex_iff
      (ShortComplex.mk f (cokernel.π f) (cokernel.condition f))).mpr
      (TauCeti.cokernelSequence_shortExact f)
    refine ⟨V₀, cokernel f, f, cokernel.π f, δ, htri,
      ⟨⟨repA3_isProjective_of_mono hV₀01 hV₀12m, hV₀12e⟩, fun {W} ⟨_, heW⟩ g ↦ ?_⟩⟩
    obtain ⟨σ, hσ⟩ := fg_isSplitEpi_of_epi (W.map fin3_12)
    let h₁ : A.obj 2 ⟶ W.obj 1 :=
      r₁₂ ≫ g.app 1 + (𝟙 (A.obj 2) - r₁₂ ≫ A.map fin3_12) ≫ g.app 2 ≫ σ
    have hfh1 : A.map fin3_12 ≫ h₁ = g.app 1 := by
      simp only [h₁, Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
        hr₁₂, Category.id_comp, sub_self, zero_comp, add_zero]
    have hnat12 : h₁ ≫ W.map fin3_12 = g.app 2 := by
      simp only [h₁, Preadditive.add_comp, Preadditive.sub_comp, Category.id_comp, Category.assoc,
        hσ, Category.comp_id, ← g.naturality fin3_12]
      abel
    have hnat01 : A.map fin3_02 ≫ h₁ = g.app 0 ≫ W.map fin3_01 := by
      rw [repA3_map_02_eq, Category.assoc, hfh1, g.naturality fin3_01]
    refine ⟨mkRepA3Hom (g.app 0) h₁ (g.app 2)
      (by change A.map fin3_02 ≫ h₁ = g.app 0 ≫ W.map fin3_01; exact hnat01)
      (by change 𝟙 (A.obj 2) ≫ g.app 2 = h₁ ≫ W.map fin3_12; rw [Category.id_comp, hnat12]), ?_⟩
    apply repA3_hom_ext
    · change 𝟙 (A.obj 0) ≫ g.app 0 = g.app 0; simp
    · change A.map fin3_12 ≫ h₁ = g.app 1; exact hfh1
    · change 𝟙 (A.obj 2) ≫ g.app 2 = g.app 2; simp
  exact ⟨hV0, hViso, hVbip, hcov⟩

/-- **Erratum 3 (`main.tex`, lines 494--497, 514, 526, 547, 591, 132)**: Under the source's
literal Section 3 definition `literalLeftAdmissibleSubcat` (requiring `IsExactOn S U` instead of
`IsCoexactOn S U`), Lemma 3.2, Theorem 3.3, and Theorem 1.1(1) fail on `RepA3` even though all
standing and Section 3 hypotheses hold. -/
theorem leftAdmissible_u_exact_counterexample :
    let S := ExtriangulatedStructure.abelian RepA3
    let X : ObjectProperty RepA3 := injectiveSubcat S
    let U : ObjectProperty RepA3 := X ⊓ fun W ↦ Mono (W.map fin3_01)
    HasEnoughProjectives S ∧ HasEnoughInjectives S ∧
      X.ContainsZero ∧ X.IsClosedUnderIsomorphisms ∧ X.IsClosedUnderBinaryProducts ∧
      X.IsStableUnderRetracts ∧
      U.ContainsZero ∧ U.IsClosedUnderIsomorphisms ∧ U.IsClosedUnderBinaryProducts ∧
      U ≤ X ∧ IsSelforthogonal S X ∧ IsStronglyContravariantlyFiniteIn S U X ∧
      ∃ (A : RepA3) (_ : literalLeftAdmissibleSubcat S U X A) (I₁ : RepA3) (hI₁ : X I₁),
        (stableQuotientFunctor U X).map (𝟙 ⟨I₁, hI₁⟩) = 0 ∧
        Nontrivial (S.EObj I₁ A) ∧
        ¬ ∃ H : (literalLeftAdmissibleSubcat S U X).FullSubcategory ⥤ ModCat (stableQuotient U X),
          ∀ (B : (literalLeftAdmissibleSubcat S U X).FullSubcategory) (x : X.FullSubcategory),
            Nonempty ((H.obj B).obj (op ((stableQuotientFunctor U X).obj x)) ≃+
              S.EObj x.obj B.obj) := by
  intro S X U
  obtain ⟨hU0, hUiso, hUbip, hcontra⟩ := repA3_inj_U_props
  have hXself : IsSelforthogonal S X := fun {_ _} _ h₂ ↦ IsInjective.isEOrthogonal h₂ _
  let S₂ : RepA3 := mkRepA3 (0 : (0 : FGModuleRepr.{0} ℚ) ⟶ 0) (0 : 0 ⟶ fgOne)
  let I₂ : RepA3 := mkRepA3 (𝟙 fgOne) (𝟙 fgOne)
  let I₁ : RepA3 := mkRepA3 (𝟙 fgOne) (0 : fgOne ⟶ 0)
  let x₂ : S₂ ⟶ I₂ := mkRepA3Hom 0 0 (𝟙 fgOne) (by simp)
    (by change (0 : (0 : FGModuleRepr.{0} ℚ) ⟶ fgOne) ≫ 𝟙 fgOne = 0 ≫ 𝟙 fgOne; simp)
  let y₂ : I₂ ⟶ I₁ := mkRepA3Hom (𝟙 fgOne) (𝟙 fgOne) 0
    (by change 𝟙 fgOne ≫ 𝟙 fgOne = 𝟙 fgOne ≫ 𝟙 fgOne; rfl)
    (by change 𝟙 fgOne ≫ (0 : fgOne ⟶ 0) = 𝟙 fgOne ≫ 0; simp)
  have hxy : x₂ ≫ y₂ = 0 := by
    apply repA3_hom_ext
    · change (0 : (0 : FGModuleRepr.{0} ℚ) ⟶ fgOne) ≫ 𝟙 fgOne = 0; simp
    · change (0 : (0 : FGModuleRepr.{0} ℚ) ⟶ fgOne) ≫ 𝟙 fgOne = 0; simp
    · change (𝟙 fgOne : fgOne ⟶ fgOne) ≫ (0 : fgOne ⟶ 0) = 0; simp
  obtain ⟨δ₂, htri₂⟩ := functor_isETriangle_of_forall_eval x₂ y₂ hxy (fin3_forall
    (fg_shortExact_zero_id fgOne)
    (fg_shortExact_zero_id fgOne)
    (fg_shortExact_id_zero fgOne))
  have hI₂X : X I₂ := repA3_isInjective_of_epi
    (by change Epi (𝟙 fgOne); infer_instance)
    (by change Epi (𝟙 fgOne); infer_instance)
  have hI₁01 : Epi (I₁.map fin3_01) := by change Epi (𝟙 fgOne); infer_instance
  have hI₁12 : Epi (I₁.map fin3_12) := by
    change Epi (0 : fgOne ⟶ 0)
    exact (IsSplitEpi.mk' ⟨0, (isZero_zero _).eq_of_src _ _⟩).epi
  have hI₁X : X I₁ := repA3_isInjective_of_epi hI₁01 hI₁12
  have hI₁U : U I₁ := ⟨hI₁X, by change Mono (𝟙 fgOne); infer_instance⟩
  have hS₂ : literalLeftAdmissibleSubcat S U X S₂ :=
    ⟨I₂, I₁, x₂, y₂, δ₂, hI₂X, hI₁X, htri₂, fun {_} ⟨hWX, _⟩ f ↦ hWX htri₂ f⟩
  have hIdZero : (stableQuotientFunctor U X).map (𝟙 ⟨I₁, hI₁X⟩) = 0 := by
    rw [TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff]
    simpa using (subcatProp U X).comp_mem_factorIdeal (Z := ⟨I₁, hI₁X⟩)
      (by exact hI₁U) (𝟙 _) (𝟙 _)
  have hδ₂_ne : δ₂ ≠ 0 := by
    intro h0
    obtain ⟨⟨s, hs⟩⟩ := htri₂.eq_zero_iff_isSplitEpi.mp h0
    let s₁ : fgOne ⟶ fgOne := s.app 1
    let s₂ : (0 : FGModuleRepr.{0} ℚ) ⟶ fgOne := s.app 2
    have hs1 : s₁ = 𝟙 fgOne :=
      (Category.comp_id s₁).symm.trans (congrArg (fun η : I₁ ⟶ I₁ ↦ η.app 1) hs)
    have hn : (0 : fgOne ⟶ 0) ≫ s₂ = s₁ ≫ 𝟙 fgOne := s.naturality fin3_12
    rw [zero_comp, Category.comp_id, hs1] at hn
    exact fg_id_ne_zero_fgOne hn.symm
  have hNoH : ¬ ∃ H :
      (literalLeftAdmissibleSubcat S U X).FullSubcategory ⥤ ModCat (stableQuotient U X),
      ∀ (B : (literalLeftAdmissibleSubcat S U X).FullSubcategory) (x : X.FullSubcategory),
        Nonempty
          ((H.obj B).obj (op ((stableQuotientFunctor U X).obj x)) ≃+ S.EObj x.obj B.obj) := by
    rintro ⟨H, hH⟩
    let a : (literalLeftAdmissibleSubcat S U X).FullSubcategory := ⟨S₂, hS₂⟩
    have hX0 : X 0 := X.prop_zero
    have : U.IsClosedUnderIsomorphisms := hUiso
    have : U.ContainsZero := hU0
    have hU0' : U 0 := U.prop_zero
    let qI₁ := (stableQuotientFunctor U X).obj ⟨I₁, hI₁X⟩
    let qz := (stableQuotientFunctor U X).obj ⟨0, hX0⟩
    have hzI₁ : IsZero qI₁ := (IsZero.iff_id_eq_zero qI₁).mpr
      (by rw [← (stableQuotientFunctor U X).map_id, hIdZero])
    have hzz : IsZero qz := (IsZero.iff_id_eq_zero qz).mpr (by
      rw [← (stableQuotientFunctor U X).map_id,
        TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff]
      simpa using (subcatProp U X).comp_mem_factorIdeal (Z := ⟨0, hX0⟩)
        (by exact hU0') (𝟙 _) (𝟙 _))
    let eAdd := (H.obj a).mapIso ((hzI₁.isoZero).trans (hzz.isoZero).symm).op
    let eGrp : (H.obj a).obj (op qz) ≃+ (H.obj a).obj (op qI₁) :=
      { toFun := eAdd.hom.hom, invFun := eAdd.inv.hom, map_add' := eAdd.hom.hom.map_add,
        left_inv := fun v ↦
          congrArg (fun φ : (H.obj a).obj (op qz) ⟶ (H.obj a).obj (op qz) ↦ φ.hom v)
            eAdd.hom_inv_id,
        right_inv := fun v ↦
          congrArg (fun φ : (H.obj a).obj (op qI₁) ⟶ (H.obj a).obj (op qI₁) ↦ φ.hom v)
            eAdd.inv_hom_id }
    obtain ⟨e₁⟩ := hH a ⟨I₁, hI₁X⟩
    obtain ⟨e₀⟩ := hH a ⟨0, hX0⟩
    let eE := e₁.symm.trans (eGrp.symm.trans e₀)
    exact hδ₂_ne (eE.injective
      ((S.isEOrthogonal_of_isZero_left (isZero_zero RepA3)).eq_zero _ |>.trans
        ((S.isEOrthogonal_of_isZero_left (isZero_zero RepA3)).eq_zero _).symm))
  exact ⟨repA3_hasEnoughProjectives, repA3_hasEnoughInjectives,
    inferInstance, inferInstance, inferInstance, inferInstance,
    hU0, hUiso, hUbip, inf_le_left, hXself, hcontra,
    S₂, hS₂, I₁, hI₁X, hIdZero, ⟨⟨δ₂, 0, hδ₂_ne⟩⟩, hNoH⟩

/-- **Erratum 4 (`main.tex`, lines 682--683, 802--805, 855--856, 886--889, 134)**: Under the
source's literal Section 4 definition `literalRightAdmissibleSubcat` (requiring `IsCoexactOn S V`
without `IsExactOn S V`), `literalRightHomFunctorG` fails to be faithful on `RepA3`, refuting
Theorem 4.2, Theorem 1.1(2), and the Section 4 corollaries. -/
theorem rightAdmissible_v_coexact_only_counterexample :
    let S := ExtriangulatedStructure.abelian RepA3
    let X : ObjectProperty RepA3 := projectiveSubcat S
    let V : ObjectProperty RepA3 := X ⊓ fun W ↦ Epi (W.map fin3_12)
    HasEnoughProjectives S ∧ HasEnoughInjectives S ∧
      X.ContainsZero ∧ X.IsClosedUnderIsomorphisms ∧ X.IsClosedUnderBinaryProducts ∧
      X.IsStableUnderRetracts ∧
      V.ContainsZero ∧ V.IsClosedUnderIsomorphisms ∧ V.IsClosedUnderBinaryProducts ∧
      V ≤ X ∧ IsSelforthogonal S X ∧ IsStronglyCovariantlyFiniteIn S V X ∧
      ∃ (hX : IsSelforthogonal S X) (A : RepA3) (hA : literalRightAdmissibleSubcat S V X A),
        (∃ (X₁ X₀ : RepA3) (a : X₁ ⟶ X₀) (b : X₀ ⟶ A) (δ : S.EObj A X₁),
          X X₁ ∧ X X₀ ∧ IsCoexactOn S V a b δ ∧ ¬ IsExactOn S V a b δ) ∧
        (∀ {X₀ : RepA3}, X X₀ → ∀ f : X₀ ⟶ A, (quotientFunctor V).map f = 0) ∧
        (¬ ∃ (J X₀ V₀ : RepA3) (x : X₀ ⟶ V₀) (y : V₀ ⟶ J) (δ : S.EObj J X₀),
          X X₀ ∧ S.IsETriangle x y δ ∧ IsLeftApproximation V x ∧ Nonempty (Retract A J)) ∧
        𝟙 ((stableQuotientFunctor (literalCosyzygySubcat S V X)
          (literalRightAdmissibleSubcat S V X)).obj ⟨A, hA⟩) ≠ 0 ∧
        (literalRightHomFunctorG S V X hX).map
          (𝟙 ((stableQuotientFunctor (literalCosyzygySubcat S V X)
            (literalRightAdmissibleSubcat S V X)).obj ⟨A, hA⟩)) = 0 ∧
        ¬ (literalRightHomFunctorG S V X hX).Faithful := by
  intro S X V
  obtain ⟨hV0, hViso, hVbip, hcov⟩ := repA3_proj_V_props
  have hXself : IsSelforthogonal S X := fun {_ _} h₁ _ ↦ IsProjective.isEOrthogonal h₁ _
  let P₁ : RepA3 := mkRepA3 (0 : (0 : FGModuleRepr.{0} ℚ) ⟶ fgOne) (𝟙 fgOne)
  let P₀ : RepA3 := mkRepA3 (𝟙 fgOne) (𝟙 fgOne)
  let S₀ : RepA3 := mkRepA3 (0 : fgOne ⟶ 0) (0 : (0 : FGModuleRepr.{0} ℚ) ⟶ 0)
  let ι₁ : P₁ ⟶ P₀ := mkRepA3Hom 0 (𝟙 fgOne) (𝟙 fgOne)
    (by change (0 : (0 : FGModuleRepr.{0} ℚ) ⟶ fgOne) ≫ 𝟙 fgOne = 0 ≫ 𝟙 fgOne; simp)
    (by change 𝟙 fgOne ≫ 𝟙 fgOne = 𝟙 fgOne ≫ 𝟙 fgOne; rfl)
  let π₀ : P₀ ⟶ S₀ := mkRepA3Hom (𝟙 fgOne) 0 0
    (by change 𝟙 fgOne ≫ (0 : fgOne ⟶ 0) = 𝟙 fgOne ≫ 0; simp) (by simp)
  have hιπ : ι₁ ≫ π₀ = 0 := by
    apply repA3_hom_ext
    · change (0 : (0 : FGModuleRepr.{0} ℚ) ⟶ fgOne) ≫ 𝟙 fgOne = 0; simp
    · change 𝟙 fgOne ≫ (0 : fgOne ⟶ 0) = 0; simp
    · change 𝟙 fgOne ≫ (0 : fgOne ⟶ 0) = 0; simp
  obtain ⟨δ₀, htri₀⟩ := functor_isETriangle_of_forall_eval ι₁ π₀ hιπ (fin3_forall
    (fg_shortExact_zero_id fgOne)
    (fg_shortExact_id_zero fgOne)
    (fg_shortExact_id_zero fgOne))
  have hP₁01 : Mono (P₁.map fin3_01) := by
    change Mono (0 : (0 : FGModuleRepr.{0} ℚ) ⟶ fgOne)
    exact (IsSplitMono.mk' ⟨0, (isZero_zero _).eq_of_src _ _⟩).mono
  have hP₁X : X P₁ := repA3_isProjective_of_mono hP₁01 (by change Mono (𝟙 fgOne); infer_instance)
  have hP₁V : V P₁ := ⟨hP₁X, by change Epi (𝟙 fgOne); infer_instance⟩
  have hP₀X : X P₀ := repA3_isProjective_of_mono
    (by change Mono (𝟙 fgOne); infer_instance)
    (by change Mono (𝟙 fgOne); infer_instance)
  have hP₀V : V P₀ := ⟨hP₀X, by change Epi (𝟙 fgOne); infer_instance⟩
  have hCoex : IsCoexactOn S V ι₁ π₀ δ₀ := ⟨htri₀, fun {_} ⟨hWX, _⟩ f ↦ hWX htri₀ f⟩
  have hS₀ : literalRightAdmissibleSubcat S V X S₀ := ⟨P₁, P₀, ι₁, π₀, δ₀, hP₁X, hP₀X, hCoex⟩
  have hNotEx : ¬ IsExactOn S V ι₁ π₀ δ₀ := by
    intro hex
    obtain ⟨g, hg⟩ := hex.exists_ext hP₁V (𝟙 P₁)
    let g₀ : fgOne ⟶ (0 : FGModuleRepr.{0} ℚ) := g.app 0
    let g₁ : fgOne ⟶ fgOne := g.app 1
    have hg1 : g₁ = 𝟙 fgOne :=
      (Category.id_comp g₁).symm.trans (congrArg (fun η : P₁ ⟶ P₁ ↦ η.app 1) hg)
    have hn : 𝟙 fgOne ≫ g₁ = g₀ ≫ (0 : (0 : FGModuleRepr.{0} ℚ) ⟶ fgOne) :=
      g.naturality fin3_01
    rw [Category.id_comp, comp_zero, hg1] at hn
    exact fg_id_ne_zero_fgOne hn
  have hVanish : ∀ {X₀ : RepA3}, X X₀ → ∀ f : X₀ ⟶ S₀, (quotientFunctor V).map f = 0 := by
    intro X₀ hX₀ f
    obtain ⟨h01, h12⟩ := repA3_mono_of_isProjective hX₀
    have h02 : Mono (X₀.map fin3_02) := by rw [repA3_map_02_eq]; exact mono_comp _ _
    obtain ⟨ρ₀₂, hρ₀₂⟩ := fg_isSplitMono_of_mono (X₀.map fin3_02)
    let f₀ : X₀.obj 0 ⟶ fgOne := f.app 0
    let i₂ : X₀.obj 2 ⟶ fgOne := ρ₀₂ ≫ f₀
    let i : X₀ ⟶ P₀ := mkRepA3Hom f₀ (X₀.map fin3_12 ≫ i₂) i₂
      (by
        change X₀.map fin3_01 ≫ X₀.map fin3_12 ≫ i₂ = f₀ ≫ 𝟙 fgOne
        dsimp only [i₂]
        rw [← Category.assoc, ← repA3_map_02_eq, ← Category.assoc, hρ₀₂, Category.id_comp,
          Category.comp_id])
      (by change X₀.map fin3_12 ≫ i₂ = (X₀.map fin3_12 ≫ i₂) ≫ 𝟙 fgOne; simp)
    have hfac : i ≫ π₀ = f := by
      apply repA3_hom_ext
      · exact Category.comp_id f₀
      · exact (isZero_zero _).eq_of_tgt _ _
      · exact (isZero_zero _).eq_of_tgt _ _
    rw [← hfac, TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff]
    exact V.comp_mem_factorIdeal hP₀V i π₀
  have hNotRetract : ¬ ∃ (J X₀ V₀ : RepA3) (x : X₀ ⟶ V₀) (y : V₀ ⟶ J) (δ : S.EObj J X₀),
      X X₀ ∧ S.IsETriangle x y δ ∧ IsLeftApproximation V x ∧ Nonempty (Retract S₀ J) := by
    rintro ⟨J, X₀, V₀, x, y, δ, hX₀, htri, hx, ⟨ret⟩⟩
    obtain ⟨_, _⟩ := repA3_mono_of_isProjective hX₀
    obtain ⟨_, _⟩ := repA3_mono_of_isProjective hx.prop.1
    have hV₀02 : Mono (V₀.map fin3_02) := by rw [repA3_map_02_eq]; exact mono_comp _ _
    obtain ⟨u, hu⟩ := hP₀X htri (π₀ ≫ ret.i)
    have huyr0 : (u.app 0 : fgOne ⟶ V₀.obj 0) ≫ y.app 0 ≫ ret.r.app 0 = 𝟙 fgOne := by
      exact congrArg (fun η : P₀ ⟶ S₀ ↦ η.app 0) (by
        calc u ≫ y ≫ ret.r = (u ≫ y) ≫ ret.r := (Category.assoc _ _ _).symm
          _ = π₀ ≫ ret.i ≫ ret.r := by rw [hu, Category.assoc]
          _ = π₀ := by rw [ret.retract, Category.comp_id])
    obtain ⟨w, hw⟩ := (htri.exists_comp_x_eq_iff (ι₁ ≫ u)).mp
      (by rw [Category.assoc, hu, ← Category.assoc, hιπ, zero_comp])
    let e₁ : fgOne := fgOneEquiv.symm 1
    let v : X₀.obj 2 := fgToLinearMap (w.app 2) e₁
    let R : Submodule ℚ (X₀.obj 2) := LinearMap.range (fgToLinearMap (X₀.map fin3_02))
    by_cases hv : v ∈ R
    · obtain ⟨v₀, hv₀⟩ := hv
      have hu02 : (u.app 0 : fgOne ⟶ V₀.obj 0) ≫ V₀.map fin3_02 =
          (u.app 2 : fgOne ⟶ V₀.obj 2) :=
        (u.naturality fin3_02).symm.trans (Category.id_comp (u.app 2 : fgOne ⟶ V₀.obj 2))
      have hwx2 : (w.app 2 : fgOne ⟶ X₀.obj 2) ≫ x.app 2 = (u.app 2 : fgOne ⟶ V₀.obj 2) :=
        (congrArg (fun η : P₁ ⟶ V₀ ↦ η.app 2) hw).trans
          (Category.id_comp (u.app 2 : fgOne ⟶ V₀.obj 2))
      have hV02_eq : fgToLinearMap (V₀.map fin3_02) (fgToLinearMap (u.app 0) e₁) =
          fgToLinearMap (V₀.map fin3_02) (fgToLinearMap (x.app 0) v₀) := by
        calc fgToLinearMap (V₀.map fin3_02) (fgToLinearMap (u.app 0) e₁)
            = fgToLinearMap (u.app 2) e₁ := by rw [← hu02]; rfl
          _ = fgToLinearMap (x.app 2) (fgToLinearMap (X₀.map fin3_02) v₀) := by
                rw [← hwx2]; exact congrArg (fgToLinearMap (x.app 2)) hv₀.symm
          _ = fgToLinearMap (V₀.map fin3_02) (fgToLinearMap (x.app 0) v₀) := by
                change fgToLinearMap (X₀.map fin3_02 ≫ x.app 2) v₀ = _
                rw [x.naturality fin3_02]
                rfl
      have hux0 : fgToLinearMap (u.app 0) e₁ = fgToLinearMap (x.app 0) v₀ :=
        ((fgMono_iff_injective (V₀.map fin3_02)).mp hV₀02) hV02_eq
      have he1_0 : e₁ = 0 := by
        have h1 : fgToLinearMap (u.app 0 ≫ y.app 0 ≫ ret.r.app 0) e₁ = e₁ := by
          rw [huyr0]; rfl
        have h2 : fgToLinearMap (u.app 0 ≫ y.app 0 ≫ ret.r.app 0) e₁ =
            fgToLinearMap (y.app 0 ≫ ret.r.app 0) (fgToLinearMap (u.app 0) e₁) := rfl
        have h3 : fgToLinearMap (y.app 0 ≫ ret.r.app 0) (fgToLinearMap (x.app 0) v₀) =
            fgToLinearMap ((x ≫ y).app 0 ≫ ret.r.app 0) v₀ := rfl
        have h4 : fgToLinearMap ((x ≫ y).app 0 ≫ ret.r.app 0) v₀ = 0 := by
          rw [htri.comp_eq_zero]; simp
        exact h1.symm.trans
          (h2.trans ((congrArg (fgToLinearMap (y.app 0 ≫ ret.r.app 0)) hux0).trans (h3.trans h4)))
      exact (one_ne_zero (α := ℚ)) (by simpa [e₁] using congrArg fgOneEquiv he1_0)
    · obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one ℚ
        (fun h0 ↦ hv ((Submodule.Quotient.mk_eq_zero R).mp h0) : R.mkQ v ≠ 0)
      let w₂ : fgOne ⟶ X₀.obj 2 := w.app 2
      let z₂ : X₀.obj 2 ⟶ fgOne := fgHomMk (fgOneEquiv.symm.toLinearMap.comp (ψ.comp R.mkQ))
      have hz02 : X₀.map fin3_02 ≫ z₂ = 0 := by
        apply fgHom_ext; ext a
        have ha : R.mkQ (fgToLinearMap (X₀.map fin3_02) a) = 0 :=
          (Submodule.Quotient.mk_eq_zero R).mpr ⟨a, rfl⟩
        simp [z₂, ha]
      have hwz2 : w₂ ≫ z₂ = 𝟙 fgOne := by
        apply fgHom_ext; ext a
        have ha : a = fgOneEquiv a • e₁ := fgOneEquiv.injective (by simp [e₁])
        have heq1 : fgToLinearMap (w₂ ≫ z₂) e₁ = e₁ := by
          change fgOneEquiv.symm (ψ (R.mkQ v)) = e₁; rw [hψ]
        rw [ha, map_smul, heq1, fgToLinearMap_id, LinearMap.id_apply]
      have h02z : X₀.map fin3_01 ≫ (X₀.map fin3_12 ≫ z₂) =
          (0 : X₀.obj 0 ⟶ P₁.obj 0) ≫ P₁.map fin3_01 := by
        rw [← Category.assoc, ← repA3_map_02_eq, hz02, zero_comp]
        rfl
      let z : X₀ ⟶ P₁ := mkRepA3Hom 0 (X₀.map fin3_12 ≫ z₂) z₂ h02z (by simp [P₁])
      have hwz : w ≫ z = 𝟙 P₁ := by
        apply repA3_hom_ext
        · exact (isZero_zero _).eq_of_src _ _
        · change w.app 1 ≫ (X₀.map fin3_12 ≫ z₂) = 𝟙 (P₁.obj 1)
          rw [← Category.assoc, ← w.naturality fin3_12, Category.assoc]
          change (𝟙 fgOne : fgOne ⟶ fgOne) ≫ (w₂ ≫ z₂) = 𝟙 fgOne
          rw [Category.id_comp, hwz2]
        · exact hwz2
      obtain ⟨h, hh⟩ := hx.exists_comp_eq hP₁V z
      have huh : ι₁ ≫ (u ≫ h) = 𝟙 P₁ := by
        rw [← Category.assoc, ← hw, Category.assoc, hh, hwz]
      let uh₀ : fgOne ⟶ (0 : FGModuleRepr.{0} ℚ) := (u ≫ h).app 0
      let uh₁ : fgOne ⟶ fgOne := (u ≫ h).app 1
      have huh1 : uh₁ = 𝟙 fgOne :=
        (Category.id_comp uh₁).symm.trans (congrArg (fun η : P₁ ⟶ P₁ ↦ η.app 1) huh)
      have hnat : 𝟙 fgOne ≫ uh₁ = uh₀ ≫ (0 : (0 : FGModuleRepr.{0} ℚ) ⟶ fgOne) :=
        (u ≫ h).naturality fin3_01
      rw [Category.id_comp, comp_zero, huh1] at hnat
      exact fg_id_ne_zero_fgOne hnat
  let C' := literalCosyzygySubcat S V X
  let qS₀ : stableQuotient (literalCosyzygySubcat S V X)
      (literalRightAdmissibleSubcat S V X) :=
    (stableQuotientFunctor (literalCosyzygySubcat S V X)
      (literalRightAdmissibleSubcat S V X)).obj ⟨S₀, hS₀⟩
  have : V.IsClosedUnderIsomorphisms := hViso
  have : V.ContainsZero := hV0
  have : V.IsClosedUnderBinaryProducts := hVbip
  have hC_ne : C'.Nonempty := ⟨0, ⟨0, 0, 𝟙 0, 0, 0, X.prop_zero,
    ExtriangulatedStructure.IsETriangle.id_zero S 0,
    isLeftApproximation_id V.prop_zero⟩⟩
  have hC_iso : C'.IsClosedUnderIsomorphisms := ⟨fun {B₁ B₂} e ⟨X₁, V₁, x₁, y₁, δ₁, hX₁,
      htri₁, hx₁⟩ ↦
    ⟨X₁, V₁, x₁, y₁ ≫ e.hom, _, hX₁,
      htri₁.isETriangle_of_iso (Iso.refl X₁) (Iso.refl V₁) e (y' := y₁ ≫ e.hom)
        (by simp) (by simp), hx₁⟩⟩
  have : C'.IsClosedUnderIsomorphisms := hC_iso
  have hC_bip : C'.IsClosedUnderBinaryProducts :=
    C'.isClosedUnderBinaryProducts_of_prop_biprod fun B₁ B₂
      ⟨X₁, V₁, x₁, y₁, δ₁, hX₁, htri₁, hx₁⟩ ⟨X₂, V₂, x₂, y₂, δ₂, hX₂, htri₂, hx₂⟩ ↦
      ⟨X₁ ⊞ X₂, V₁ ⊞ V₂, biprod.map x₁ x₂, biprod.map y₁ y₂, _,
        X.prop_biprod_of_isClosedUnderBinaryProducts hX₁ hX₂,
        S.isETriangle_biprod htri₁ htri₂,
        hx₁.biprodMap_of_prop hx₂
          (V.prop_biprod_of_isClosedUnderBinaryProducts hx₁.prop hx₂.prop)⟩
  have hIdNe : 𝟙 qS₀ ≠ 0 := by
    intro h0
    rw [← (stableQuotientFunctor (literalCosyzygySubcat S V X)
        (literalRightAdmissibleSubcat S V X)).map_id,
      TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff] at h0
    have hf : (𝟙 S₀ : S₀ ⟶ S₀) ∈ C'.factorIdeal.hom S₀ S₀ :=
      mem_factorIdeal_of_mem_subcatFactorIdeal h0
    rw [@ObjectProperty.mem_factorIdeal_iff _ _ _ C' _ _ _ _ hC_ne hC_bip,
      ObjectProperty.factorsThrough_iff] at hf
    obtain ⟨J, ⟨X₀, V₀, x, y, δ, hX₀, htri, hx⟩, i, p, hip⟩ := hf
    exact hNotRetract ⟨J, X₀, V₀, x, y, δ, hX₀, htri, hx, ⟨⟨i, p, hip.symm⟩⟩⟩
  have hGId : (literalRightHomFunctorG S V X hXself).map (𝟙 qS₀) = 0 := by
    rw [(literalRightHomFunctorG S V X hXself).map_id qS₀]
    ext z v
    change (quotientFunctor V).obj z.unop.as.obj ⟶ (quotientFunctor V).obj S₀ at v
    obtain ⟨f₀, rfl⟩ := (quotientFunctor V).map_surjective v
    have hv0 := hVanish z.unop.as.property f₀
    simp only [NatTrans.id_app, AddCommGrpCat.hom_id, AddMonoidHom.coe_id, zero_app,
      AddCommGrpCat.hom_zero]
    exact hv0
  have hNotFaith : ¬ (literalRightHomFunctorG S V X hXself).Faithful := fun hF ↦ by
    have hG0 : (literalRightHomFunctorG S V X hXself).map (0 : qS₀ ⟶ qS₀) = 0 :=
      (literalRightHomFunctorG S V X hXself).map_zero qS₀ qS₀
    exact hIdNe (hF.map_injective (hGId.trans hG0.symm))
  exact ⟨repA3_hasEnoughProjectives, repA3_hasEnoughInjectives,
    inferInstance, inferInstance, inferInstance, inferInstance,
    hV0, hViso, hVbip, inf_le_left, hXself, hcov,
    hXself, S₀, hS₀, ⟨P₁, P₀, ι₁, π₀, δ₀, hP₁X, hP₀X, hCoex, hNotEx⟩,
    hVanish, hNotRetract, hIdNe, hGId, hNotFaith⟩

/-- **Standing non-vacuity (`arXiv:2408.14098`)**: All standing assumptions on `(C, S, X, U, V)`
(enough projectives/injectives, closure of `X` under zero/isos/biproducts/retracts, closure of
`U, V` under zero/isos/biproducts, inclusions `U, V ≤ X`, selforthogonality of `X`, strong
contravariant finiteness of `U` in `X`, strong covariant finiteness of `V` in `X`, and strict
non-degeneracy of both `X` and `X / [U]`) hold jointly on `RepA3`. -/
theorem standing_hypotheses_nonvacuous :
    let S := ExtriangulatedStructure.abelian RepA3
    let X : ObjectProperty RepA3 := injectiveSubcat S
    let U : ObjectProperty RepA3 := X ⊓ fun W ↦ Mono (W.map fin3_01)
    let V : ObjectProperty RepA3 := X
    HasEnoughProjectives S ∧ HasEnoughInjectives S ∧
      X.ContainsZero ∧ X.IsClosedUnderIsomorphisms ∧ X.IsClosedUnderBinaryProducts ∧
      X.IsStableUnderRetracts ∧
      U.ContainsZero ∧ U.IsClosedUnderIsomorphisms ∧ U.IsClosedUnderBinaryProducts ∧
      V.ContainsZero ∧ V.IsClosedUnderIsomorphisms ∧ V.IsClosedUnderBinaryProducts ∧
      U ≤ X ∧ V ≤ X ∧ IsSelforthogonal S X ∧
      IsStronglyContravariantlyFiniteIn S U X ∧ IsStronglyCovariantlyFiniteIn S V X ∧
      (∃ A : RepA3, ¬ X A) ∧
      ∃ (I₀ : RepA3) (hI₀ : X I₀), 𝟙 ((stableQuotientFunctor U X).obj ⟨I₀, hI₀⟩) ≠ 0 := by
  intro S X U V
  obtain ⟨hU0, hUiso, hUbip, hcontra⟩ := repA3_inj_U_props
  have hXself : IsSelforthogonal S X := fun {_ _} _ h₂ ↦ IsInjective.isEOrthogonal h₂ _
  have hcov : IsStronglyCovariantlyFiniteIn S V X := fun {A} hA ↦
    ⟨A, 0, 𝟙 A, 0, 0, ExtriangulatedStructure.IsETriangle.id_zero S A,
      isLeftApproximation_id hA⟩
  let S₂ : RepA3 := mkRepA3 (0 : (0 : FGModuleRepr.{0} ℚ) ⟶ 0) (0 : 0 ⟶ fgOne)
  have hNotX : ¬ X S₂ := by
    intro hS₂X
    obtain ⟨_, h12⟩ := repA3_epi_of_isInjective hS₂X
    have h12' : Epi (0 : (0 : FGModuleRepr.{0} ℚ) ⟶ fgOne) := h12
    obtain ⟨a, ha⟩ := (fgEpi_iff_surjective _).mp h12' (fgOneEquiv.symm 1)
    have : Subsingleton (0 : FGModuleRepr.{0} ℚ) := fg_zero_subsingleton
    have ha0 : a = 0 := Subsingleton.elim a 0
    exact (one_ne_zero (α := ℚ)) (by simpa [ha0] using congrArg fgOneEquiv ha)
  let S₀ : RepA3 := mkRepA3 (0 : fgOne ⟶ 0) (0 : (0 : FGModuleRepr.{0} ℚ) ⟶ 0)
  have hS₀01 : Epi (S₀.map fin3_01) := by
    change Epi (0 : fgOne ⟶ 0)
    exact (IsSplitEpi.mk' ⟨0, (isZero_zero _).eq_of_tgt _ _⟩).epi
  have hS₀12 : Epi (S₀.map fin3_12) := by
    change Epi (0 : (0 : FGModuleRepr.{0} ℚ) ⟶ 0)
    exact (IsSplitEpi.mk' ⟨0, (isZero_zero _).eq_of_src _ _⟩).epi
  have hS₀X : X S₀ := repA3_isInjective_of_epi hS₀01 hS₀12
  have : U.IsClosedUnderIsomorphisms := hUiso
  have : U.ContainsZero := hU0
  have hU_ne : U.Nonempty := ⟨0, U.prop_zero⟩
  have hIdNe : 𝟙 ((stableQuotientFunctor U X).obj ⟨S₀, hS₀X⟩) ≠ 0 := by
    intro h0
    rw [← (stableQuotientFunctor U X).map_id,
      TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff] at h0
    have hf : (𝟙 S₀ : S₀ ⟶ S₀) ∈ U.factorIdeal.hom S₀ S₀ :=
      mem_factorIdeal_of_mem_subcatFactorIdeal h0
    rw [@ObjectProperty.mem_factorIdeal_iff _ _ _ U _ _ _ _ hU_ne hUbip,
      ObjectProperty.factorsThrough_iff] at hf
    obtain ⟨W, ⟨_, hmW⟩, i, p, hip⟩ := hf
    have hS₀01_0 : S₀.map fin3_01 = 0 := (isZero_zero _).eq_of_tgt _ _
    have hi01 : i.app 0 ≫ W.map fin3_01 = 0 := by
      have hnat := i.naturality fin3_01
      rw [← hnat, hS₀01_0, zero_comp]
    have hi0 : i.app 0 = 0 :=
      (cancel_mono (W.map fin3_01)).mp (by rw [hi01, zero_comp])
    have hid : 𝟙 (S₀.obj 0) = 0 := by
      have h0 : 𝟙 (S₀.obj 0) = i.app 0 ≫ p.app 0 := congrArg (fun η : S₀ ⟶ S₀ ↦ η.app 0) hip
      rw [hi0, zero_comp] at h0
      exact h0
    exact fg_id_ne_zero_fgOne hid
  exact ⟨repA3_hasEnoughProjectives, repA3_hasEnoughInjectives,
    inferInstance, inferInstance, inferInstance, inferInstance,
    hU0, hUiso, hUbip, inferInstance, inferInstance, inferInstance,
    inf_le_left, le_rfl, hXself, hcontra, hcov, ⟨S₂, hNotX⟩, S₀, hS₀X, hIdNe⟩

end RepA3Errata

end

end Papers.arxiv_2408_14098
