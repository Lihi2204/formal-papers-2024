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

/-!
# Retract-Closure Counterexamples for `arXiv:2408.14098`

This module constructs genuine counterexamples on
`FinBoolProd := Discrete Bool ⥤ FGModuleRepr.{0} ℚ` showing that retract closure (closure under
direct summands) is required for two claims in `main.tex`:

1. `remark2_9_requires_retract_closure`: without retract closure of `X`, Remark 2.10
   (`[ZZ1, Remark 2.9]`, `lines 394--405`) fails even when `X` contains zero and is closed
   under isomorphisms and finite direct sums.
2. `cosyzygy_corollary_requires_retract_closure`: without retract closure of `Ω⁻¹_V X`, the
   Section 4 corollary (`lines 866--881`) asserting
   `Ω⁻¹_V X = { A ∈ X^R_V | Hom_{C/[V]}(X, A) = 0 }` fails even when `X` and `V` satisfy all
   standing and Section 4 assumptions.
-/

namespace Papers.arxiv_2408_14098

open CategoryTheory CategoryTheory.Extriangulated CategoryTheory.Limits Opposite ZeroObject
open CounterexampleModels
open scoped CounterexampleModels

universe w v u

public section

section LiteralCosyzygy

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- The source preprint's literal definition of `Ω⁻¹_V X` (`main.tex`, lines 684--688),
without retract closure. -/
@[expose]
def literalCosyzygySubcat (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) : ObjectProperty C :=
  fun B ↦ ∃ (X₀ V₀ : C) (x : X₀ ⟶ V₀) (y : V₀ ⟶ B) (δ : S.EObj B X₀),
    X X₀ ∧ S.IsETriangle x y δ ∧ IsLeftApproximation V x

lemma literalCosyzygySubcat_def (S : ExtriangulatedStructure.{w} C) (V X : ObjectProperty C) :
    literalCosyzygySubcat S V X =
      fun B ↦ ∃ (X₀ V₀ : C) (x : X₀ ⟶ V₀) (y : V₀ ⟶ B) (δ : S.EObj B X₀),
        X X₀ ∧ S.IsETriangle x y δ ∧ IsLeftApproximation V x :=
  rfl

@[simp]
lemma mem_literalCosyzygySubcat_iff (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) (B : C) :
    literalCosyzygySubcat S V X B ↔
      ∃ (X₀ V₀ : C) (x : X₀ ⟶ V₀) (y : V₀ ⟶ B) (δ : S.EObj B X₀),
        X X₀ ∧ S.IsETriangle x y δ ∧ IsLeftApproximation V x :=
  Iff.rfl

end LiteralCosyzygy

section FinBoolHelpers

private abbrev mkFinBoolProd (A₀ A₁ : FGModuleRepr.{0} ℚ) : FinBoolProd :=
  Discrete.functor (fun b ↦ Bool.rec A₀ A₁ b)

private def mkFinBoolHom {A B : FinBoolProd}
    (f₀ : A.obj ⟨false⟩ ⟶ B.obj ⟨false⟩) (f₁ : A.obj ⟨true⟩ ⟶ B.obj ⟨true⟩) : A ⟶ B where
  app | ⟨false⟩ => f₀ | ⟨true⟩ => f₁
  naturality := by rintro ⟨b₁⟩ ⟨b₂⟩ ⟨h⟩; cases h; cases b₁ <;> simp

@[simp]
private lemma mkFinBoolHom_app_false {A B : FinBoolProd}
    (f₀ : A.obj ⟨false⟩ ⟶ B.obj ⟨false⟩) (f₁ : A.obj ⟨true⟩ ⟶ B.obj ⟨true⟩) :
    (mkFinBoolHom f₀ f₁).app ⟨false⟩ = f₀ := rfl

@[simp]
private lemma mkFinBoolHom_app_true {A B : FinBoolProd}
    (f₀ : A.obj ⟨false⟩ ⟶ B.obj ⟨false⟩) (f₁ : A.obj ⟨true⟩ ⟶ B.obj ⟨true⟩) :
    (mkFinBoolHom f₀ f₁).app ⟨true⟩ = f₁ := rfl

@[ext]
private lemma finBool_hom_ext {A B : FinBoolProd} {f g : A ⟶ B}
    (h₀ : f.app ⟨false⟩ = g.app ⟨false⟩) (h₁ : f.app ⟨true⟩ = g.app ⟨true⟩) : f = g := by
  apply NatTrans.ext; funext ⟨b⟩; cases b <;> assumption

private lemma finBool_isSplitMono_of_mono {A B : FinBoolProd} (f : A ⟶ B) [Mono f] :
    IsSplitMono f := by
  obtain ⟨r₀, hr₀⟩ := fg_isSplitMono_of_mono (f.app ⟨false⟩)
  obtain ⟨r₁, hr₁⟩ := fg_isSplitMono_of_mono (f.app ⟨true⟩)
  exact ⟨⟨mkFinBoolHom r₀ r₁, by apply finBool_hom_ext <;> simp [hr₀, hr₁]⟩⟩

private lemma finBool_isProjective (P : FinBoolProd) :
    IsProjective (ExtriangulatedStructure.abelian FinBoolProd) P := by
  rw [isProjective_iff_ext_eq_zero]
  intro A δ
  obtain ⟨B, x, y, htri⟩ := (ExtriangulatedStructure.abelian FinBoolProd).exists_etriangle δ
  obtain ⟨_, hs⟩ := (ExtriangulatedStructure.abelian_exists_isETriangle_iff x y).mp ⟨δ, htri⟩
  have := hs.mono_f
  exact htri.eq_zero_iff_isSplitMono.mpr (finBool_isSplitMono_of_mono x)

private lemma finBool_isInjective (I : FinBoolProd) :
    IsInjective (ExtriangulatedStructure.abelian FinBoolProd) I := by
  rw [isInjective_iff_ext_eq_zero]
  intro D δ
  obtain ⟨B, x, y, htri⟩ := (ExtriangulatedStructure.abelian FinBoolProd).exists_etriangle δ
  obtain ⟨_, hs⟩ := (ExtriangulatedStructure.abelian_exists_isETriangle_iff x y).mp ⟨δ, htri⟩
  have := hs.mono_f
  exact htri.eq_zero_iff_isSplitMono.mpr (finBool_isSplitMono_of_mono x)

private lemma finBool_hasEnoughProjectives :
    HasEnoughProjectives (ExtriangulatedStructure.abelian FinBoolProd) :=
  fun A ↦ ⟨0, A, 0, 𝟙 A, 0, ExtriangulatedStructure.IsETriangle.zero_id _ A, finBool_isProjective A⟩

private lemma finBool_hasEnoughInjectives :
    HasEnoughInjectives (ExtriangulatedStructure.abelian FinBoolProd) :=
  fun A ↦ ⟨A, 0, 𝟙 A, 0, 0, ExtriangulatedStructure.IsETriangle.id_zero _ A, finBool_isInjective A⟩

private lemma finBool_eval_zero_finrank (b : Discrete Bool) :
    Module.finrank ℚ ((0 : FinBoolProd).obj b) = 0 := by
  have hz : IsZero ((0 : FinBoolProd).obj b) :=
    ((evaluation (Discrete Bool) (FGModuleRepr.{0} ℚ)).obj b).map_isZero (isZero_zero FinBoolProd)
  exact (fg_finrank_eq_of_iso hz.isoZero).trans fg_finrank_zero

private lemma finBool_leftApprox_diag (V : ObjectProperty FinBoolProd)
    (hV : ∀ A₀ A₁, V (mkFinBoolProd (A₀ ⊞ A₁) (A₀ ⊞ A₁))) (M : FinBoolProd) :
    ∃ (V₀ A₁ : FinBoolProd) (f : M ⟶ V₀) (y : V₀ ⟶ A₁)
      (δ : (ExtriangulatedStructure.abelian FinBoolProd).EObj A₁ M),
      (ExtriangulatedStructure.abelian FinBoolProd).IsETriangle f y δ ∧
      IsLeftApproximation V f := by
  let M₀ := M.obj ⟨false⟩
  let M₁ := M.obj ⟨true⟩
  let V₀ := mkFinBoolProd (M₀ ⊞ M₁) (M₀ ⊞ M₁)
  let f : M ⟶ V₀ := mkFinBoolHom biprod.inl biprod.inr
  let y : V₀ ⟶ mkFinBoolProd M₁ M₀ := mkFinBoolHom biprod.snd biprod.fst
  have hfy : f ≫ y = 0 := by
    apply finBool_hom_ext
    · exact biprod.inl_snd
    · exact biprod.inr_fst
  obtain ⟨δ, htri⟩ := functor_isETriangle_of_forall_eval f y hfy fun ⟨b⟩ ↦ by
    cases b
    · exact fg_shortExact_inl_snd M₀ M₁
    · exact fg_shortExact_inr_fst M₀ M₁
  refine ⟨V₀, mkFinBoolProd M₁ M₀, f, y, δ, htri, ⟨hV M₀ M₁, fun {W} _ g ↦ ?_⟩⟩
  refine ⟨mkFinBoolHom (biprod.desc (g.app ⟨false⟩) 0) (biprod.desc 0 (g.app ⟨true⟩)), ?_⟩
  apply finBool_hom_ext
  · exact biprod.inl_desc _ _
  · exact biprod.inr_desc _ _

end FinBoolHelpers

/-- **Erratum 1 (`main.tex`, lines 394--405, Remark 2.10, citing `[ZZ1, Remark 2.9]`)**:
Without retract closure, a subcategory `X` closed under zero, isomorphisms, and finite direct sums
can be strongly functorially finite without containing `P(C)` or `I(C)`. -/
theorem remark2_9_requires_retract_closure :
    let S := ExtriangulatedStructure.abelian FinBoolProd
    let X : ObjectProperty FinBoolProd :=
      fun M ↦ Module.finrank ℚ (M.obj ⟨false⟩) = Module.finrank ℚ (M.obj ⟨true⟩)
    HasEnoughProjectives S ∧ HasEnoughInjectives S ∧
      X.ContainsZero ∧ X.IsClosedUnderIsomorphisms ∧ X.IsClosedUnderBinaryProducts ∧
      IsStronglyContravariantlyFinite S X ∧ IsStronglyCovariantlyFinite S X ∧
      IsStronglyFunctoriallyFinite S X ∧
      ¬ (projectiveSubcat S ≤ X) ∧ ¬ (injectiveSubcat S ≤ X) := by
  intro S X
  have hzero : X.ContainsZero :=
    ⟨0, isZero_zero _, by simp [X, finBool_eval_zero_finrank]⟩
  have hiso : X.IsClosedUnderIsomorphisms := ⟨fun e hM ↦ by
    dsimp [X] at hM ⊢
    rw [← fg_finrank_eq_of_iso (e.app ⟨false⟩), ← fg_finrank_eq_of_iso (e.app ⟨true⟩), hM]⟩
  have hbip : X.IsClosedUnderBinaryProducts :=
    X.isClosedUnderBinaryProducts_of_prop_biprod fun M N hM hN ↦ by
      dsimp [X] at hM hN ⊢
      rw [functor_eval_biprod_finrank, functor_eval_biprod_finrank, hM, hN]
  have hcontra : IsStronglyContravariantlyFinite S X := by
    intro M _
    let M₀ := M.obj ⟨false⟩
    let M₁ := M.obj ⟨true⟩
    let X₀ := mkFinBoolProd (M₀ ⊞ M₁) (M₀ ⊞ M₁)
    let x : mkFinBoolProd M₁ M₀ ⟶ X₀ := mkFinBoolHom biprod.inr biprod.inl
    let f : X₀ ⟶ M := mkFinBoolHom biprod.fst biprod.snd
    have hxf : x ≫ f = 0 := by
      apply finBool_hom_ext
      · exact biprod.inr_fst
      · exact biprod.inl_snd
    obtain ⟨δ, htri⟩ := functor_isETriangle_of_forall_eval x f hxf fun ⟨b⟩ ↦ by
      cases b
      · exact fg_shortExact_inr_fst M₀ M₁
      · exact fg_shortExact_inl_snd M₀ M₁
    refine ⟨mkFinBoolProd M₁ M₀, X₀, x, f, δ, htri, ⟨rfl, fun {X'} _ g ↦ ?_⟩⟩
    refine ⟨mkFinBoolHom (biprod.lift (g.app ⟨false⟩) 0) (biprod.lift 0 (g.app ⟨true⟩)), ?_⟩
    apply finBool_hom_ext
    · exact biprod.lift_fst _ _
    · exact biprod.lift_snd _ _
  have hcov : IsStronglyCovariantlyFinite S X := fun {M} _ ↦
    finBool_leftApprox_diag X (fun _ _ ↦ rfl) M
  let Q₀ : FinBoolProd := mkFinBoolProd fgOne 0
  have hnot : ¬ X Q₀ := by
    dsimp [X, Q₀]
    rw [fg_finrank_one, fg_finrank_zero]
    exact one_ne_zero
  exact ⟨finBool_hasEnoughProjectives, finBool_hasEnoughInjectives,
    hzero, hiso, hbip, hcontra, hcov, ⟨hcontra, hcov⟩,
    fun hle ↦ hnot (hle Q₀ (finBool_isProjective Q₀)),
    fun hle ↦ hnot (hle Q₀ (finBool_isInjective Q₀))⟩

/-- **Erratum 2 (`main.tex`, lines 866--881, Section 4 corollary)**: Without closing
`Ω⁻¹_V X` under retracts (direct summands), the characterization
`Ω⁻¹_V X = { A ∈ X^R_V | Hom_{C/[V]}(X, A) = 0 }` fails even when `X` and `V` satisfy all
standing and Section 4 assumptions and `X^R_V` requires both `V`-exactness and `V`-coexactness. -/
theorem cosyzygy_corollary_requires_retract_closure :
    let S := ExtriangulatedStructure.abelian FinBoolProd
    let X : ObjectProperty FinBoolProd :=
      fun M ↦ Module.finrank ℚ (M.obj ⟨false⟩) ≤ Module.finrank ℚ (M.obj ⟨true⟩)
    let V : ObjectProperty FinBoolProd :=
      fun M ↦ Module.finrank ℚ (M.obj ⟨false⟩) = Module.finrank ℚ (M.obj ⟨true⟩)
    HasEnoughProjectives S ∧ HasEnoughInjectives S ∧
      X.ContainsZero ∧ X.IsClosedUnderIsomorphisms ∧ X.IsClosedUnderBinaryProducts ∧
      V.ContainsZero ∧ V.IsClosedUnderIsomorphisms ∧ V.IsClosedUnderBinaryProducts ∧
      V ≤ X ∧ IsSelforthogonal S X ∧ IsStronglyCovariantlyFiniteIn S V X ∧
      ∃ A : FinBoolProd, X A ∧
        (∃ (X₁ X₀ : FinBoolProd) (a : X₁ ⟶ X₀) (b : X₀ ⟶ A) (δ : S.EObj A X₁),
          X X₁ ∧ X X₀ ∧ IsExactOn S V a b δ ∧ IsCoexactOn S V a b δ) ∧
        (∀ {X₀ : FinBoolProd}, X X₀ → ∀ f : X₀ ⟶ A, (quotientFunctor V).map f = 0) ∧
        ¬ literalCosyzygySubcat S V X A := by
  intro S X V
  have hX0 : X.ContainsZero := ⟨0, isZero_zero _, by simp [X, finBool_eval_zero_finrank]⟩
  have hXiso : X.IsClosedUnderIsomorphisms := ⟨fun e hM ↦ by
    dsimp [X] at hM ⊢
    rw [← fg_finrank_eq_of_iso (e.app ⟨false⟩), ← fg_finrank_eq_of_iso (e.app ⟨true⟩)]
    exact hM⟩
  have hXbip : X.IsClosedUnderBinaryProducts :=
    X.isClosedUnderBinaryProducts_of_prop_biprod fun M N hM hN ↦ by
      dsimp [X] at hM hN ⊢
      rw [functor_eval_biprod_finrank, functor_eval_biprod_finrank]
      exact Nat.add_le_add hM hN
  have hV0 : V.ContainsZero := ⟨0, isZero_zero _, by simp [V, finBool_eval_zero_finrank]⟩
  have hViso : V.IsClosedUnderIsomorphisms := ⟨fun e hM ↦ by
    dsimp [V] at hM ⊢
    rw [← fg_finrank_eq_of_iso (e.app ⟨false⟩), ← fg_finrank_eq_of_iso (e.app ⟨true⟩), hM]⟩
  have hVbip : V.IsClosedUnderBinaryProducts :=
    V.isClosedUnderBinaryProducts_of_prop_biprod fun M N hM hN ↦ by
      dsimp [V] at hM hN ⊢
      rw [functor_eval_biprod_finrank, functor_eval_biprod_finrank, hM, hN]
  have hXself : IsSelforthogonal S X := fun {_ _} _ _ ↦
    IsProjective.isEOrthogonal (finBool_isProjective _) _
  have hcov : IsStronglyCovariantlyFiniteIn S V X := fun {M} _ ↦
    finBool_leftApprox_diag V (fun _ _ ↦ rfl) M
  let A : FinBoolProd := mkFinBoolProd 0 fgOne
  have hXA : X A := by dsimp [X, A]; rw [fg_finrank_zero, fg_finrank_one]; decide
  have hAdm : ∃ (X₁ X₀ : FinBoolProd) (a : X₁ ⟶ X₀) (b : X₀ ⟶ A) (δ : S.EObj A X₁),
      X X₁ ∧ X X₀ ∧ IsExactOn S V a b δ ∧ IsCoexactOn S V a b δ :=
    ⟨0, A, 0, 𝟙 A, 0, by simp [X, finBool_eval_zero_finrank], hXA,
      ⟨ExtriangulatedStructure.IsETriangle.zero_id S A,
        fun {_} _ _ ↦ ⟨0, (isZero_zero _).eq_of_src _ _⟩⟩,
      ⟨ExtriangulatedStructure.IsETriangle.zero_id S A,
        fun {_} _ f ↦ ⟨f, Category.comp_id f⟩⟩⟩
  have hVanish : ∀ {X₀ : FinBoolProd}, X X₀ → ∀ f : X₀ ⟶ A, (quotientFunctor V).map f = 0 := by
    intro X₀ _ f
    let V₁ : FinBoolProd := mkFinBoolProd fgOne fgOne
    have hfac : (mkFinBoolHom 0 (f.app ⟨true⟩) : X₀ ⟶ V₁) ≫
        (mkFinBoolHom 0 (𝟙 fgOne) : V₁ ⟶ A) = f := by
      apply finBool_hom_ext
      · exact (isZero_zero (FGModuleRepr.{0} ℚ)).eq_of_tgt _ _
      · exact Category.comp_id _
    rw [← hfac, TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff]
    exact V.comp_mem_factorIdeal (by rfl : V V₁) _ _
  have hNotCosyz : ¬ literalCosyzygySubcat S V X A := by
    rintro ⟨X₀, V₀, x, y, δ, hX₀, htri, hx⟩
    have hVV₀ : V V₀ := hx.prop
    have hd0 := fg_finrank_shortExact (functor_evaluation_shortExact htri ⟨false⟩)
    have hd1 := fg_finrank_shortExact (functor_evaluation_shortExact htri ⟨true⟩)
    dsimp only at hd0 hd1
    have ha0 : Module.finrank ℚ (A.obj ⟨false⟩) = 0 := fg_finrank_zero
    have ha1 : Module.finrank ℚ (A.obj ⟨true⟩) = 1 := fg_finrank_one
    rw [ha0, add_zero] at hd0
    rw [ha1] at hd1
    dsimp [X] at hX₀
    dsimp [V] at hVV₀
    omega
  exact ⟨finBool_hasEnoughProjectives, finBool_hasEnoughInjectives,
    hX0, hXiso, hXbip, hV0, hViso, hVbip, fun _ ↦ le_of_eq, hXself, hcov,
    A, hXA, hAdm, hVanish, hNotCosyz⟩

end

end Papers.arxiv_2408_14098
