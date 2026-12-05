module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Linckelmann, "The operad of Latin
   hypercubes", arXiv:2402.19077 (v2), https://arxiv.org/abs/2402.19077v2, DOI:
   https://doi.org/10.1017/S0017089525000047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Papers.arxiv_2402_19077.InternalOperad

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# General Internal Automorphism Object and Internal Latin Suboperad

Formalizes the Section 4 internal construction of Latin hypercube subobjects and the internal
Latin suboperad from Linckelmann's *The operad of Latin hypercubes* (`arXiv:2402.19077v2`,
`main.tex`, `lines 574–740`) in a general Cartesian closed monoidal
category `{C : Type u} [Category.{v, u} C] [CartesianMonoidalCategory C] [MonoidalClosed C]` with
pullbacks, using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2402_19077.ihomComp`, `Papers.arxiv_2402_19077.lift_curry'_comp_ihomComp`,
  `Papers.arxiv_2402_19077.bAutNu`, `Papers.arxiv_2402_19077.bAutIota`,
  `Papers.arxiv_2402_19077.mono_bAutIota`, `Papers.arxiv_2402_19077.bAut`,
  `Papers.arxiv_2402_19077.bAutPair`, `Papers.arxiv_2402_19077.bAutHom`,
  `Papers.arxiv_2402_19077.bAutInvHom`, `Papers.arxiv_2402_19077.isPullback_bAut`,
  `Papers.arxiv_2402_19077.mono_bAutPair`, `Papers.arxiv_2402_19077.bAutInvolution`,
  `Papers.arxiv_2402_19077.bAutInvolution_comp_self`,
  `Papers.arxiv_2402_19077.eq_bAutInvolution_of_comp`,
  `Papers.arxiv_2402_19077.autDelta`, `Papers.arxiv_2402_19077.autMu`,
  `Papers.arxiv_2402_19077.isPullback_aut_set`,
  `Papers.arxiv_2402_19077.bAutGlobalPointEquiv`,
  `Papers.arxiv_2402_19077.bAutGlobalPointEquiv_involution`,
  `Papers.arxiv_2402_19077.mono_of_faithful_coyoneda_unit`,
  `Papers.arxiv_2402_19077.mono_bAutHom`, `Papers.arxiv_2402_19077.mono_bAutInvHom`:
  internal automorphism object `\bAut(Y)`, its order-2 involution, and global-point bijection.
- `Papers.arxiv_2402_19077.gammaComponent`,
  `Papers.arxiv_2402_19077.mem_latinHomSet_iff_forall_isIso_gammaComponent`,
  `Papers.arxiv_2402_19077.gamma`, `Papers.arxiv_2402_19077.autTupleIncl`,
  `Papers.arxiv_2402_19077.isPullback_latinHomSet`: set-level pullback characterization
  (`Lemma \label{lem-3}`) in any category with finite products.
- `Papers.arxiv_2402_19077.ihomGammaComponent`,
  `Papers.arxiv_2402_19077.curry'_comp_ihomGammaComponent`,
  `Papers.arxiv_2402_19077.ihomGamma`, `Papers.arxiv_2402_19077.bAutTupleIncl`,
  `Papers.arxiv_2402_19077.bCLPullback`, `Papers.arxiv_2402_19077.bCLPullbackInclusion`,
  `Papers.arxiv_2402_19077.isPullback_bCLPullback`,
  `Papers.arxiv_2402_19077.bCLPullback_unique_up_to_unique_iso`,
  `Papers.arxiv_2402_19077.bCLPullbackGlobalPointEquiv`,
  `Papers.arxiv_2402_19077.mono_bCLPullbackInclusion`: general internal Latin subobject
  `\bCL(X^d, X)` (`Theorem \label{thm3}` and `Statement \label{LinternalDef}`).
- `Papers.arxiv_2402_19077.HasBAutLiftOn`, `Papers.arxiv_2402_19077.HasBAutLift`,
  `Papers.arxiv_2402_19077.hasBAutLiftOn_of_regularMono`,
  `Papers.arxiv_2402_19077.bCLPullbackUnit`, `Papers.arxiv_2402_19077.bCLPullbackReindex`,
  `Papers.arxiv_2402_19077.bCLPullbackPartialComp`,
  `Papers.arxiv_2402_19077.bCLPullbackSuboperadOfLift`,
  `Papers.arxiv_2402_19077.bCLPullbackSuboperad`: internal suboperad theorem
  (`Theorem \label{thm4}`) and regular monomorphism criterion (`Remark \label{Rem-thm4}`).
- `Papers.arxiv_2402_19077.instFaithfulCoyonedaUnitType`,
  `Papers.arxiv_2402_19077.regularMono_bAutHom_type`,
  `Papers.arxiv_2402_19077.hasBAutLift_type`,
  `Papers.arxiv_2402_19077.permThreeMulMap_lifts_to_bCLPullback`,
  `Papers.arxiv_2402_19077.constOne_not_lifts_to_bCLPullback`: non-vacuity and separation
  witnesses in `Type v` and on `Equiv.Perm (Fin 3)`.

## Source correspondence

Corresponds to `main.tex` v2 (`lines 574–740`):

- Statement `\label{bAut}` (`lines 574–605`): `ihomComp`, `bAutNu`, `bAutIota`, `bAut`, `bAutPair`,
  `bAutHom`, `bAutInvHom`, `bAutInvolution`, `autDelta`, `autMu`, `isPullback_aut_set`,
  `bAutGlobalPointEquiv`, `mono_bAutHom`, `mono_bAutInvHom`.
- Lemma `\label{lem-3}` (`lines 625–644`): `gammaComponent`,
  `mem_latinHomSet_iff_forall_isIso_gammaComponent`, `gamma`, `autTupleIncl`,
  `isPullback_latinHomSet`.
- Theorem `\label{thm3}` and Statement `\label{LinternalDef}` (`lines 609–619`, `647–666`):
  `ihomGammaComponent`, `ihomGamma`, `bAutTupleIncl`, `bCLPullback`, `bCLPullbackInclusion`,
  `isPullback_bCLPullback`, `bCLPullback_unique_up_to_unique_iso`,
  `bCLPullbackGlobalPointEquiv`, `mono_bCLPullbackInclusion`.
- Theorem `\label{thm4}` (`lines 669–730`) and Remark `\label{Rem-thm4}` Sentence 3
  (`lines 737–739`): `HasBAutLiftOn`, `HasBAutLift`, `hasBAutLiftOn_of_regularMono`,
  `bCLPullbackUnit`, `bCLPullbackReindex`, `bCLPullbackPartialComp`,
  `bCLPullbackSuboperadOfLift`, `bCLPullbackSuboperad`.
-/

public section

namespace Papers.arxiv_2402_19077

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

/-! ### 1. Internal Automorphism Object `\bAut(Y)` (`Statement \label{bAut}`) -/

section SetLevelAut

variable {C : Type u} [Category.{v, u} C]

/-- Set-level map `δ : Aut Y → (Y ⟶ Y) × (Y ⟶ Y)` sending `σ` to `(σ.hom, σ.inv)`. -/
def autDelta (Y : C) : Aut Y → (Y ⟶ Y) × (Y ⟶ Y) :=
  fun σ ↦ (σ.asIso.hom, σ.asIso.inv)

/-- Evaluation of `autDelta Y`. -/
lemma autDelta_apply (Y : C) (σ : Aut Y) :
    autDelta Y σ = (σ.asIso.hom, σ.asIso.inv) := by rfl

/-- Set-level composition map `μ : (Y ⟶ Y) × (Y ⟶ Y) → (Y ⟶ Y) × (Y ⟶ Y)` sending
`(α, β)` to `(α ≫ β, β ≫ α)`. -/
def autMu (Y : C) : (Y ⟶ Y) × (Y ⟶ Y) → (Y ⟶ Y) × (Y ⟶ Y) :=
  fun p ↦ (p.1 ≫ p.2, p.2 ≫ p.1)

/-- Evaluation of `autMu Y`. -/
lemma autMu_apply (Y : C) (p : (Y ⟶ Y) × (Y ⟶ Y)) :
    autMu Y p = (p.1 ≫ p.2, p.2 ≫ p.1) := by rfl

/-- Set-level pullback square characterizing `Aut Y` (`main.tex:578–580`). -/
theorem isPullback_aut_set (Y : C) :
    IsPullback (↾autDelta Y) (↾fun _ : Aut Y ↦ PUnit.unit)
      (↾autMu Y) (↾fun _ : PUnit.{v + 1} ↦ (𝟙 Y, 𝟙 Y)) := by
  rw [Limits.Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext σ
    · simp [autDelta, autMu]
    · simp [autDelta, autMu]
  · intro σ₁ σ₂ ⟨h, _⟩
    have h₁ : σ₁.asIso.hom = σ₂.asIso.hom := congrArg _root_.Prod.fst h
    exact Aut.ext (Iso.ext h₁)
  · intro p _ hp
    have hp₁ : p.1 ≫ p.2 = 𝟙 Y := congrArg _root_.Prod.fst hp
    have hp₂ : p.2 ≫ p.1 = 𝟙 Y := congrArg _root_.Prod.snd hp
    refine ⟨Aut.of ⟨p.1, p.2, hp₁, hp₂⟩, rfl, rfl⟩

end SetLevelAut

section InternalAut

variable {C : Type u} [Category.{v, u} C] [CartesianMonoidalCategory C] [MonoidalClosed C]

/-- Internal composition morphism `(ihom A).obj B ⊗ (ihom B).obj D ⟶ (ihom A).obj D` in a
Cartesian closed category. -/
noncomputable def ihomComp (A B D : C) :
    (ihom A).obj B ⊗ (ihom B).obj D ⟶ (ihom A).obj D :=
  MonoidalClosed.comp A B D

/-- Unfolding characterization of `ihomComp`. -/
lemma ihomComp_def (A B D : C) : ihomComp A B D = MonoidalClosed.comp A B D := by rfl

private lemma lift_curry'_eq_leftUnitor_inv_tensorHom {A B D : C} (α : A ⟶ B) (β : B ⟶ D) :
    CartesianMonoidalCategory.lift (MonoidalClosed.curry' α) (MonoidalClosed.curry' β) =
      (λ_ (𝟙_ C)).inv ≫ (MonoidalClosed.curry' α ⊗ₘ MonoidalClosed.curry' β) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp

/-- Evaluating `ihomComp A B D` on curried global points `(curry' α, curry' β)` yields
`curry' (α ≫ β)`. -/
@[reassoc (attr := simp)]
theorem lift_curry'_comp_ihomComp {A B D : C} (α : A ⟶ B) (β : B ⟶ D) :
    CartesianMonoidalCategory.lift (MonoidalClosed.curry' α) (MonoidalClosed.curry' β) ≫
        ihomComp A B D =
      MonoidalClosed.curry' (α ≫ β) := by
  rw [lift_curry'_eq_leftUnitor_inv_tensorHom, Category.assoc, ihomComp_def,
    ← MonoidalClosed.curry'_comp]

/-- Internal endomorphism-pair composition map `ν : (ihom Y).obj Y ⊗ (ihom Y).obj Y ⟶ ...`
lifting `(α, β) ↦ (α ≫ β, β ≫ α)`. -/
noncomputable def bAutNu (Y : C) :
    (ihom Y).obj Y ⊗ (ihom Y).obj Y ⟶ (ihom Y).obj Y ⊗ (ihom Y).obj Y :=
  CartesianMonoidalCategory.lift (ihomComp Y Y Y) (prodSwap _ _ ≫ ihomComp Y Y Y)

/-- Unfolding characterization of `bAutNu`. -/
lemma bAutNu_def (Y : C) :
    bAutNu Y =
      CartesianMonoidalCategory.lift (ihomComp Y Y Y) (prodSwap _ _ ≫ ihomComp Y Y Y) := by
  rfl

/-- Evaluating `bAutNu Y` on curried global points `(curry' α, curry' β)` yields
`(curry' (α ≫ β), curry' (β ≫ α))`. -/
@[reassoc (attr := simp)]
theorem lift_curry'_comp_bAutNu {Y : C} (α β : Y ⟶ Y) :
    CartesianMonoidalCategory.lift (MonoidalClosed.curry' α) (MonoidalClosed.curry' β) ≫
        bAutNu Y =
      CartesianMonoidalCategory.lift
        (MonoidalClosed.curry' (α ≫ β)) (MonoidalClosed.curry' (β ≫ α)) := by
  rw [bAutNu_def, CartesianMonoidalCategory.comp_lift, lift_curry'_comp_ihomComp,
    ← Category.assoc, prodSwap_lift, lift_curry'_comp_ihomComp]

/-- Swapping factors commutes with `bAutNu Y`. -/
@[reassoc]
theorem prodSwap_comp_bAutNu (Y : C) :
    prodSwap ((ihom Y).obj Y) ((ihom Y).obj Y) ≫ bAutNu Y =
      bAutNu Y ≫ prodSwap ((ihom Y).obj Y) ((ihom Y).obj Y) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [bAutNu_def]
  · simp [bAutNu_def, prodSwap_prodSwap_assoc]

/-- Canonical global point `ι : 𝟙_ C ⟶ (ihom Y).obj Y ⊗ (ihom Y).obj Y` lifting
`(𝟙 Y, 𝟙 Y)`. -/
noncomputable def bAutIota (Y : C) : 𝟙_ C ⟶ (ihom Y).obj Y ⊗ (ihom Y).obj Y :=
  CartesianMonoidalCategory.lift (MonoidalClosed.curry' (𝟙 Y)) (MonoidalClosed.curry' (𝟙 Y))

/-- Unfolding characterization of `bAutIota`. -/
lemma bAutIota_def (Y : C) :
    bAutIota Y =
      CartesianMonoidalCategory.lift (MonoidalClosed.curry' (𝟙 Y)) (MonoidalClosed.curry' (𝟙 Y)) :=
  by rfl

/-- `bAutIota Y` is invariant under coordinate swapping. -/
@[reassoc (attr := simp)]
theorem bAutIota_comp_prodSwap (Y : C) :
    bAutIota Y ≫ prodSwap ((ihom Y).obj Y) ((ihom Y).obj Y) = bAutIota Y := by
  rw [bAutIota_def, prodSwap_lift]

/-- Since `𝟙_ C` is terminal, `bAutIota Y` is a monomorphism. -/
instance mono_bAutIota (Y : C) : Mono (bAutIota Y) :=
  ⟨fun g₁ g₂ _ ↦ CartesianMonoidalCategory.toUnit_unique g₁ g₂⟩

section PullbackAut

variable [HasPullbacks C]

/-- Internal automorphism object `\bAut(Y)` constructed as the pullback of `bAutNu Y` and
`bAutIota Y` (`Statement \label{bAut}`). -/
@[expose] noncomputable def bAut (Y : C) : C :=
  pullback (bAutNu Y) (bAutIota Y)

/-- Unfolding characterization of `bAut`. -/
lemma bAut_def (Y : C) : bAut Y = pullback (bAutNu Y) (bAutIota Y) := by rfl

/-- Canonical pair inclusion `bAut Y ⟶ (ihom Y).obj Y ⊗ (ihom Y).obj Y` (`(γ, γ')`). -/
noncomputable def bAutPair (Y : C) : bAut Y ⟶ (ihom Y).obj Y ⊗ (ihom Y).obj Y :=
  pullback.fst (bAutNu Y) (bAutIota Y)

/-- Unfolding characterization of `bAutPair`. -/
lemma bAutPair_def (Y : C) : bAutPair Y = pullback.fst (bAutNu Y) (bAutIota Y) := by rfl

/-- Forward inclusion `γ : bAut Y ⟶ (ihom Y).obj Y`. -/
noncomputable def bAutHom (Y : C) : bAut Y ⟶ (ihom Y).obj Y :=
  bAutPair Y ≫ CartesianMonoidalCategory.fst _ _

/-- Unfolding characterization of `bAutHom`. -/
lemma bAutHom_def (Y : C) :
    bAutHom Y = bAutPair Y ≫ CartesianMonoidalCategory.fst _ _ := by rfl

/-- Inverse inclusion `γ' : bAut Y ⟶ (ihom Y).obj Y`. -/
noncomputable def bAutInvHom (Y : C) : bAut Y ⟶ (ihom Y).obj Y :=
  bAutPair Y ≫ CartesianMonoidalCategory.snd _ _

/-- Unfolding characterization of `bAutInvHom`. -/
lemma bAutInvHom_def (Y : C) :
    bAutInvHom Y = bAutPair Y ≫ CartesianMonoidalCategory.snd _ _ := by rfl

/-- First projection of `bAutPair Y` is `bAutHom Y`. -/
@[reassoc (attr := simp)]
lemma bAutPair_comp_fst (Y : C) :
    bAutPair Y ≫ CartesianMonoidalCategory.fst _ _ = bAutHom Y := by rfl

/-- Second projection of `bAutPair Y` is `bAutInvHom Y`. -/
@[reassoc (attr := simp)]
lemma bAutPair_comp_snd (Y : C) :
    bAutPair Y ≫ CartesianMonoidalCategory.snd _ _ = bAutInvHom Y := by rfl

/-- `bAutPair Y` is the Cartesian lift of `bAutHom Y` and `bAutInvHom Y`. -/
lemma bAutPair_eq_lift (Y : C) :
    bAutPair Y = CartesianMonoidalCategory.lift (bAutHom Y) (bAutInvHom Y) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- `bAut Y` sits in a pullback square with `bAutNu Y` and `bAutIota Y`. -/
theorem isPullback_bAut (Y : C) :
    IsPullback (bAutPair Y) (pullback.snd (bAutNu Y) (bAutIota Y)) (bAutNu Y) (bAutIota Y) :=
  IsPullback.of_hasPullback (bAutNu Y) (bAutIota Y)

private noncomputable def bAutSnd (Y : C) : bAut Y ⟶ 𝟙_ C :=
  pullback.snd (bAutNu Y) (bAutIota Y)

private lemma isPullback_bAut_snd (Y : C) :
    IsPullback (bAutPair Y) (bAutSnd Y) (bAutNu Y) (bAutIota Y) :=
  isPullback_bAut Y

/-- Since `bAutIota Y` is a monomorphism, `bAutPair Y` is a monomorphism. -/
instance mono_bAutPair (Y : C) : Mono (bAutPair Y) :=
  (isPullback_bAut Y).mono_fst_of_mono

/-- Canonical order-2 inversion automorphism `ε : bAut Y ⟶ bAut Y` swapping `(γ, γ')` to
`(γ', γ)`. -/
noncomputable def bAutInvolution (Y : C) : bAut Y ⟶ bAut Y :=
  (isPullback_bAut_snd Y).lift (bAutPair Y ≫ prodSwap _ _) (bAutSnd Y) <| by
    rw [Category.assoc, prodSwap_comp_bAutNu, reassoc_of% (isPullback_bAut_snd Y).w,
      bAutIota_comp_prodSwap]

/-- `bAutInvolution Y` swaps the factors of `bAutPair Y`. -/
@[reassoc (attr := simp)]
theorem bAutInvolution_comp_bAutPair (Y : C) :
    bAutInvolution Y ≫ bAutPair Y =
      bAutPair Y ≫ prodSwap ((ihom Y).obj Y) ((ihom Y).obj Y) :=
  (isPullback_bAut_snd Y).lift_fst _ _ _

/-- Composing `bAutInvolution Y` with `bAutHom Y` yields `bAutInvHom Y`. -/
@[reassoc (attr := simp)]
theorem bAutInvolution_comp_bAutHom (Y : C) :
    bAutInvolution Y ≫ bAutHom Y = bAutInvHom Y := by
  rw [bAutHom_def, bAutInvolution_comp_bAutPair_assoc, prodSwap_fst, bAutInvHom_def]

/-- Composing `bAutInvolution Y` with `bAutInvHom Y` yields `bAutHom Y`. -/
@[reassoc (attr := simp)]
theorem bAutInvolution_comp_bAutInvHom (Y : C) :
    bAutInvolution Y ≫ bAutInvHom Y = bAutHom Y := by
  rw [bAutInvHom_def, bAutInvolution_comp_bAutPair_assoc, prodSwap_snd, bAutHom_def]

/-- `bAutInvolution Y` is an involution on `bAut Y`. -/
@[reassoc (attr := simp)]
theorem bAutInvolution_comp_self (Y : C) :
    bAutInvolution Y ≫ bAutInvolution Y = 𝟙 (bAut Y) := by
  rw [← cancel_mono (bAutPair Y), Category.assoc, bAutInvolution_comp_bAutPair,
    bAutInvolution_comp_bAutPair_assoc, prodSwap_prodSwap, Category.comp_id, Category.id_comp]

/-- Uniqueness of `bAutInvolution Y` via `bAutPair Y`. -/
theorem eq_bAutInvolution_of_comp_bAutPair {Y : C} {e : bAut Y ⟶ bAut Y}
    (h : e ≫ bAutPair Y = bAutPair Y ≫ prodSwap ((ihom Y).obj Y) ((ihom Y).obj Y)) :
    e = bAutInvolution Y := by
  rw [← cancel_mono (bAutPair Y), h, bAutInvolution_comp_bAutPair]

/-- Uniqueness of `bAutInvolution Y` as the morphism satisfying `e ≫ γ = γ'` and `e ≫ γ' = γ`. -/
theorem eq_bAutInvolution_of_comp {Y : C} {e : bAut Y ⟶ bAut Y}
    (h₁ : e ≫ bAutHom Y = bAutInvHom Y) (h₂ : e ≫ bAutInvHom Y = bAutHom Y) :
    e = bAutInvolution Y := by
  apply eq_bAutInvolution_of_comp_bAutPair
  apply CartesianMonoidalCategory.hom_ext
  · simp [h₁]
  · simp [h₂]

/-- Canonical bijection between global points `𝟙_ C ⟶ bAut Y` and `Aut Y`. -/
noncomputable def bAutGlobalPointEquiv (Y : C) : (𝟙_ C ⟶ bAut Y) ≃ Aut Y where
  toFun pt :=
    let α := MonoidalClosed.uncurry' (pt ≫ bAutHom Y)
    let β := MonoidalClosed.uncurry' (pt ≫ bAutInvHom Y)
    have hcomm :
        CartesianMonoidalCategory.lift (MonoidalClosed.curry' α) (MonoidalClosed.curry' β) ≫
            bAutNu Y =
          bAutIota Y := by
      have hpair :
          CartesianMonoidalCategory.lift (MonoidalClosed.curry' α) (MonoidalClosed.curry' β) =
            pt ≫ bAutPair Y := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [α]
        · simp [β]
      rw [hpair, Category.assoc, (isPullback_bAut_snd Y).w,
        ← Category.assoc pt, CartesianMonoidalCategory.toUnit_unique (pt ≫ bAutSnd Y) (𝟙 (𝟙_ C)),
        Category.id_comp]
    have hpair_eq :
        CartesianMonoidalCategory.lift
            (MonoidalClosed.curry' (α ≫ β)) (MonoidalClosed.curry' (β ≫ α)) =
          CartesianMonoidalCategory.lift
            (MonoidalClosed.curry' (𝟙 Y)) (MonoidalClosed.curry' (𝟙 Y)) := by
      rw [← lift_curry'_comp_bAutNu, hcomm, bAutIota_def]
    Aut.of
      { hom := α
        inv := β
        hom_inv_id := MonoidalClosed.curry'_injective <| by
          simpa using congrArg (· ≫ CartesianMonoidalCategory.fst _ _) hpair_eq
        inv_hom_id := MonoidalClosed.curry'_injective <| by
          simpa using congrArg (· ≫ CartesianMonoidalCategory.snd _ _) hpair_eq }
  invFun σ :=
    (isPullback_bAut_snd Y).lift
      (CartesianMonoidalCategory.lift
        (MonoidalClosed.curry' σ.asIso.hom) (MonoidalClosed.curry' σ.asIso.inv))
      (𝟙 (𝟙_ C)) <| by
      rw [lift_curry'_comp_bAutNu, σ.asIso.hom_inv_id, σ.asIso.inv_hom_id,
        Category.id_comp, bAutIota_def]
  left_inv pt := by
    apply (isPullback_bAut_snd Y).hom_ext
    · rw [(isPullback_bAut_snd Y).lift_fst]
      apply CartesianMonoidalCategory.hom_ext <;> simp
    · exact CartesianMonoidalCategory.toUnit_unique _ _
  right_inv σ := by
    apply Aut.ext; apply Iso.ext
    change MonoidalClosed.uncurry' ((isPullback_bAut_snd Y).lift _ _ _ ≫ bAutHom Y) = σ.asIso.hom
    rw [bAutHom_def, (isPullback_bAut_snd Y).lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
      MonoidalClosed.uncurry'_curry']

/-- Postcomposing a global point `pt : 𝟙_ C ⟶ bAut Y` with `bAutHom Y` yields
`curry' (bAutGlobalPointEquiv Y pt).asIso.hom`. -/
@[reassoc]
theorem bAutGlobalPointEquiv_comp_bAutHom (Y : C) (pt : 𝟙_ C ⟶ bAut Y) :
    pt ≫ bAutHom Y = MonoidalClosed.curry' (bAutGlobalPointEquiv Y pt).asIso.hom :=
  (MonoidalClosed.curry'_uncurry' (pt ≫ bAutHom Y)).symm

/-- Postcomposing a global point `pt : 𝟙_ C ⟶ bAut Y` with `bAutInvHom Y` yields
`curry' (bAutGlobalPointEquiv Y pt).asIso.inv`. -/
@[reassoc]
theorem bAutGlobalPointEquiv_comp_bAutInvHom (Y : C) (pt : 𝟙_ C ⟶ bAut Y) :
    pt ≫ bAutInvHom Y = MonoidalClosed.curry' (bAutGlobalPointEquiv Y pt).asIso.inv :=
  (MonoidalClosed.curry'_uncurry' (pt ≫ bAutInvHom Y)).symm

/-- Postcomposing `(bAutGlobalPointEquiv Y).symm σ` with `bAutHom Y` yields `curry' σ.asIso.hom`. -/
@[reassoc (attr := simp)]
theorem bAutGlobalPointEquiv_symm_comp_bAutHom (Y : C) (σ : Aut Y) :
    (bAutGlobalPointEquiv Y).symm σ ≫ bAutHom Y = MonoidalClosed.curry' σ.asIso.hom := by
  change (isPullback_bAut Y).lift _ _ _ ≫ bAutHom Y = _
  rw [bAutHom_def, (isPullback_bAut Y).lift_fst_assoc, CartesianMonoidalCategory.lift_fst]

/-- Postcomposing `(bAutGlobalPointEquiv Y).symm σ` with `bAutInvHom Y` yields
`curry' σ.asIso.inv`. -/
@[reassoc (attr := simp)]
theorem bAutGlobalPointEquiv_symm_comp_bAutInvHom (Y : C) (σ : Aut Y) :
    (bAutGlobalPointEquiv Y).symm σ ≫ bAutInvHom Y = MonoidalClosed.curry' σ.asIso.inv := by
  change (isPullback_bAut Y).lift _ _ _ ≫ bAutInvHom Y = _
  rw [bAutInvHom_def, (isPullback_bAut Y).lift_fst_assoc, CartesianMonoidalCategory.lift_snd]

/-- `bAutInvolution Y` lifts group inversion on `Aut Y` via `bAutGlobalPointEquiv Y`. -/
theorem bAutGlobalPointEquiv_involution (Y : C) (pt : 𝟙_ C ⟶ bAut Y) :
    bAutGlobalPointEquiv Y (pt ≫ bAutInvolution Y) = (bAutGlobalPointEquiv Y pt)⁻¹ := by
  apply Aut.ext; apply Iso.ext
  apply MonoidalClosed.curry'_injective
  rw [← bAutGlobalPointEquiv_comp_bAutHom, Category.assoc, bAutInvolution_comp_bAutHom,
    bAutGlobalPointEquiv_comp_bAutInvHom, Aut.inv_asIso, Iso.symm_hom]

end PullbackAut

end InternalAut

section FaithfulUnitReflection

variable {C : Type u} [Category.{v, u} C] [MonoidalCategory C]

/-- If `Hom(𝟙_ C, -)` is faithful and `f : A ⟶ B` is injective on global points `𝟙_ C ⟶ A`, then
`f` is a monomorphism. -/
theorem mono_of_faithful_coyoneda_unit [Functor.Faithful (coyoneda.obj (Opposite.op (𝟙_ C)))]
    {A B : C} (f : A ⟶ B) (hf : ∀ g₁ g₂ : 𝟙_ C ⟶ A, g₁ ≫ f = g₂ ≫ f → g₁ = g₂) :
    Mono f := by
  refine ⟨fun {Z} u v huv ↦ ?_⟩
  apply (coyoneda.obj (Opposite.op (𝟙_ C))).map_injective
  apply ConcreteCategory.hom_ext
  intro p
  change p ≫ u = p ≫ v
  exact hf (p ≫ u) (p ≫ v) (by rw [Category.assoc, huv, Category.assoc])

end FaithfulUnitReflection

section MonomorphicAutHoms

variable {C : Type u} [Category.{v, u} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
variable [HasPullbacks C] [Functor.Faithful (coyoneda.obj (Opposite.op (𝟙_ C)))]

/-- When `Hom(𝟙_ C, -)` is faithful, `bAutHom Y : bAut Y ⟶ (ihom Y).obj Y` is a
monomorphism. -/
instance mono_bAutHom (Y : C) : Mono (bAutHom Y) := by
  refine mono_of_faithful_coyoneda_unit (bAutHom Y) fun g₁ g₂ hg ↦ ?_
  apply (bAutGlobalPointEquiv Y).injective
  apply Aut.ext; apply Iso.ext
  apply MonoidalClosed.curry'_injective
  rw [← bAutGlobalPointEquiv_comp_bAutHom, hg, bAutGlobalPointEquiv_comp_bAutHom]

/-- When `Hom(𝟙_ C, -)` is faithful, `bAutInvHom Y : bAut Y ⟶ (ihom Y).obj Y` is a
monomorphism. -/
instance mono_bAutInvHom (Y : C) : Mono (bAutInvHom Y) := by
  refine mono_of_faithful_coyoneda_unit (bAutInvHom Y) fun g₁ g₂ hg ↦ ?_
  apply (bAutGlobalPointEquiv Y).injective
  rw [← inv_inj]
  apply Aut.ext; apply Iso.ext
  apply MonoidalClosed.curry'_injective
  simp only [Aut.inv_asIso, Iso.symm_hom]
  rw [← bAutGlobalPointEquiv_comp_bAutInvHom, hg, bAutGlobalPointEquiv_comp_bAutInvHom]

end MonomorphicAutHoms

/-! ### 2. Set-Level Pullback Characterization (`Lemma \label{lem-3}`) -/

section SetLevelPullback

variable {C : Type u} [Category.{v, u} C] [HasFiniteProducts C]

/-- Coordinate endomorphism `γ_i(f) = prodGraph X f ≫ dropProj X d i.castSucc` on
`∏ᶜ fun _ : Fin d ↦ X`. -/
noncomputable def gammaComponent (X : C) (d : ℕ) (i : Fin d)
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) :
    (∏ᶜ fun _ : Fin d ↦ X) ⟶ ∏ᶜ fun _ : Fin d ↦ X :=
  prodGraph X f ≫ dropProj X d i.castSucc

/-- Unfolding characterization of `gammaComponent`. -/
lemma gammaComponent_def (X : C) (d : ℕ) (i : Fin d) (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) :
    gammaComponent X d i f = prodGraph X f ≫ dropProj X d i.castSucc := by rfl

/-- For `0 < d`, `f ∈ latinHomSet X d` iff `gammaComponent X d i f` is an isomorphism for all
`i : Fin d`. -/
theorem mem_latinHomSet_iff_forall_isIso_gammaComponent {X : C} {d : ℕ} (hd : 0 < d)
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) :
    f ∈ latinHomSet X d ↔ ∀ i : Fin d, IsIso (gammaComponent X d i f) := by
  rw [mem_latinHomSet_iff, isLatinHypercube_iff]
  refine ⟨fun ⟨_, h⟩ i ↦ h i.castSucc, fun h ↦ ⟨hd, fun s ↦ ?_⟩⟩
  cases s using Fin.lastCases with
  | last => rw [prodGraph_comp_dropProj_last]; infer_instance
  | cast i => exact h i

/-- The tuple map `γ : Hom(X^d, X) → (Fin d → Hom(X^d, X^d))`. -/
noncomputable def gamma (X : C) (d : ℕ) (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) :
    Fin d → ((∏ᶜ fun _ : Fin d ↦ X) ⟶ ∏ᶜ fun _ : Fin d ↦ X) :=
  fun i ↦ gammaComponent X d i f

/-- Coordinate evaluation of `gamma X d f`. -/
@[simp]
lemma gamma_apply (X : C) (d : ℕ) (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) (i : Fin d) :
    gamma X d f i = gammaComponent X d i f := by rfl

/-- Componentwise inclusion `(Fin d → Aut (X^d)) → (Fin d → Hom(X^d, X^d))`. -/
def autTupleIncl (X : C) (d : ℕ) (α : Fin d → Aut (∏ᶜ fun _ : Fin d ↦ X)) :
    Fin d → ((∏ᶜ fun _ : Fin d ↦ X) ⟶ ∏ᶜ fun _ : Fin d ↦ X) :=
  fun i ↦ (α i).asIso.hom

/-- Coordinate evaluation of `autTupleIncl X d α`. -/
@[simp]
lemma autTupleIncl_apply (X : C) (d : ℕ) (α : Fin d → Aut (∏ᶜ fun _ : Fin d ↦ X)) (i : Fin d) :
    autTupleIncl X d α i = (α i).asIso.hom := by rfl

/-- Set-level pullback characterization of `latinHomSet X d` for `0 < d` (`Lemma \label{lem-3}`). -/
theorem isPullback_latinHomSet (X : C) {d : ℕ} (hd : 0 < d) :
    IsPullback
      (↾(Subtype.val : ↥(latinHomSet X d) → ((∏ᶜ fun _ : Fin d ↦ X) ⟶ X)))
      (↾fun f : ↥(latinHomSet X d) ↦ fun i : Fin d ↦
        let _ : IsIso (gammaComponent X d i f.1) :=
          (mem_latinHomSet_iff_forall_isIso_gammaComponent hd f.1).mp f.2 i
        Aut.of (asIso (gammaComponent X d i f.1)))
      (↾gamma X d)
      (↾autTupleIncl X d) := by
  rw [Limits.Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext f i; simp [gamma, autTupleIncl]
  · intro f₁ f₂ ⟨hf, _⟩; exact Subtype.ext hf
  · intro f α hmatch
    have hiso : ∀ i : Fin d, IsIso (gammaComponent X d i f) := fun i ↦ by
      have hi : gammaComponent X d i f = (α i).asIso.hom := congrFun hmatch i
      rw [hi]; infer_instance
    have hf : f ∈ latinHomSet X d :=
      (mem_latinHomSet_iff_forall_isIso_gammaComponent hd f).mpr hiso
    refine ⟨⟨f, hf⟩, rfl, ?_⟩
    funext i
    apply Aut.ext; apply Iso.ext
    exact congrFun hmatch i

end SetLevelPullback

/-! ### 3. General Internal Subobject `\bCL(X^d,
  X)` (`Theorem \label{thm3}` & `\label{LinternalDef}`) -/

section InternalBCLPullback

variable {C : Type u} [Category.{v, u} C] [CartesianMonoidalCategory C] [MonoidalClosed C]

private noncomputable def ihomGammaProdGraph (X : C) (d : ℕ) :
    (∏ᶜ fun _ : Fin d ↦ X) ⊗ (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X ⟶
      ∏ᶜ fun _ : Fin (d + 1) ↦ X :=
  let P := ∏ᶜ fun _ : Fin d ↦ X
  let H := (ihom P).obj X
  Pi.lift (Fin.lastCases ((ihom.ev P).app X)
    (fun j : Fin d ↦ CartesianMonoidalCategory.fst P H ≫ Pi.π (fun _ : Fin d ↦ X) j))

private lemma lift_ihomGammaProdGraph_eq_prodGraph (X : C) {d : ℕ}
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) :
    ((ρ_ (∏ᶜ fun _ : Fin d ↦ X)).inv ≫ (∏ᶜ fun _ : Fin d ↦ X) ◁ MonoidalClosed.curry' f) ≫
        ihomGammaProdGraph X d =
      prodGraph X f := by
  let P := ∏ᶜ fun _ : Fin d ↦ X
  apply Pi.hom_ext
  intro t
  cases t using Fin.lastCases with
  | last =>
    dsimp only [ihomGammaProdGraph]
    rw [Category.assoc, Pi.lift_comp_π, Fin.lastCases_last, Category.assoc,
      MonoidalClosed.whiskerLeft_curry'_ihom_ev_app, Iso.inv_hom_id_assoc, prodGraph_comp_π_last]
  | cast j =>
    dsimp only [ihomGammaProdGraph]
    rw [Category.assoc, Pi.lift_comp_π, Fin.lastCases_castSucc, prodGraph_comp_π_castSucc,
      Category.assoc, ← Category.assoc (P ◁ MonoidalClosed.curry' f),
      CartesianMonoidalCategory.whiskerLeft_fst, ← Category.assoc,
      CartesianMonoidalCategory.rightUnitor_inv_fst, Category.id_comp]

/-- Internal morphism `\bHom(X^d, X) ⟶ \bHom(X^d, X^d)` lifting `gammaComponent X d i`. -/
noncomputable def ihomGammaComponent (X : C) (d : ℕ) (i : Fin d) :
    (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X ⟶
      (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj (∏ᶜ fun _ : Fin d ↦ X) :=
  MonoidalClosed.curry (ihomGammaProdGraph X d ≫ dropProj X d i.castSucc)

/-- Evaluating `ihomGammaComponent X d i` on `curry' f` yields `curry' (gammaComponent X d i f)`. -/
@[reassoc (attr := simp)]
theorem curry'_comp_ihomGammaComponent (X : C) {d : ℕ} (i : Fin d)
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) :
    MonoidalClosed.curry' f ≫ ihomGammaComponent X d i =
      MonoidalClosed.curry' (gammaComponent X d i f) := by
  apply MonoidalClosed.uncurry'_injective
  rw [MonoidalClosed.uncurry'_curry']
  dsimp only [MonoidalClosed.uncurry', ihomGammaComponent]
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    ← Category.assoc ((ρ_ _).inv), ← Category.assoc ((ρ_ _).inv ≫ _),
    lift_ihomGammaProdGraph_eq_prodGraph, gammaComponent_def]

/-- Product of `ihomGammaComponent X d i` across all coordinates `i : Fin d`. -/
noncomputable def ihomGamma (X : C) (d : ℕ) :
    (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X ⟶
      ∏ᶜ fun _ : Fin d ↦ (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj (∏ᶜ fun _ : Fin d ↦ X) :=
  Pi.lift fun i ↦ ihomGammaComponent X d i

/-- Unfolding characterization of `ihomGamma`. -/
lemma ihomGamma_def (X : C) (d : ℕ) :
    ihomGamma X d = Pi.lift fun i ↦ ihomGammaComponent X d i := by rfl

/-- Projecting `ihomGamma X d` onto coordinate `i` yields `ihomGammaComponent X d i`. -/
@[reassoc (attr := simp)]
lemma ihomGamma_comp_π (X : C) (d : ℕ) (i : Fin d) :
    ihomGamma X d ≫
        Pi.π (fun _ : Fin d ↦ (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj (∏ᶜ fun _ : Fin d ↦ X)) i =
      ihomGammaComponent X d i :=
  Pi.lift_comp_π _ i

section PullbackCL

variable [HasPullbacks C]

/-- Product of `bAutHom (∏ᶜ fun _ : Fin d ↦ X)` across all `i : Fin d`. -/
noncomputable def bAutTupleIncl (X : C) (d : ℕ) :
    (∏ᶜ fun _ : Fin d ↦ bAut (∏ᶜ fun _ : Fin d ↦ X)) ⟶
      ∏ᶜ fun _ : Fin d ↦ (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj (∏ᶜ fun _ : Fin d ↦ X) :=
  Limits.Pi.map fun _ ↦ bAutHom (∏ᶜ fun _ : Fin d ↦ X)

/-- Unfolding characterization of `bAutTupleIncl`. -/
lemma bAutTupleIncl_def (X : C) (d : ℕ) :
    bAutTupleIncl X d = Limits.Pi.map fun _ ↦ bAutHom (∏ᶜ fun _ : Fin d ↦ X) := by rfl

/-- Projecting `bAutTupleIncl X d` onto coordinate `i` pulls back to
`bAutHom (∏ᶜ fun _ : Fin d ↦ X)`. -/
@[reassoc (attr := simp)]
lemma bAutTupleIncl_comp_π (X : C) (d : ℕ) (i : Fin d) :
    bAutTupleIncl X d ≫
        Pi.π (fun _ : Fin d ↦ (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj (∏ᶜ fun _ : Fin d ↦ X)) i =
      Pi.π (fun _ : Fin d ↦ bAut (∏ᶜ fun _ : Fin d ↦ X)) i ≫ bAutHom (∏ᶜ fun _ : Fin d ↦ X) :=
  Limits.Pi.map_π _ i

/-- General internal Latin hypercube subobject `\bCL(X^d, X)` constructed as the pullback of
`ihomGamma X d` and `bAutTupleIncl X d` (`Statement \label{LinternalDef}`, `Theorem \label{thm3}`).
-/
@[expose] noncomputable def bCLPullback (X : C) (d : ℕ) : C :=
  pullback (ihomGamma X d) (bAutTupleIncl X d)

/-- Unfolding characterization of `bCLPullback`. -/
lemma bCLPullback_def (X : C) (d : ℕ) :
    bCLPullback X d = pullback (ihomGamma X d) (bAutTupleIncl X d) := by rfl

/-- Canonical morphism `bCLPullback X d ⟶ (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X`. -/
noncomputable def bCLPullbackInclusion (X : C) (d : ℕ) :
    bCLPullback X d ⟶ (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X :=
  pullback.fst (ihomGamma X d) (bAutTupleIncl X d)

/-- Unfolding characterization of `bCLPullbackInclusion`. -/
lemma bCLPullbackInclusion_def (X : C) (d : ℕ) :
    bCLPullbackInclusion X d = pullback.fst (ihomGamma X d) (bAutTupleIncl X d) := by rfl

/-- `bCLPullback X d` sits in a pullback square over `ihomGamma X d` and `bAutTupleIncl X d`. -/
theorem isPullback_bCLPullback (X : C) (d : ℕ) :
    IsPullback (bCLPullbackInclusion X d) (pullback.snd (ihomGamma X d) (bAutTupleIncl X d))
      (ihomGamma X d) (bAutTupleIncl X d) :=
  IsPullback.of_hasPullback (ihomGamma X d) (bAutTupleIncl X d)

private noncomputable def bCLPullbackSnd (X : C) (d : ℕ) :
    bCLPullback X d ⟶ ∏ᶜ fun _ : Fin d ↦ bAut (∏ᶜ fun _ : Fin d ↦ X) :=
  pullback.snd (ihomGamma X d) (bAutTupleIncl X d)

private lemma isPullback_bCLPullback_snd (X : C) (d : ℕ) :
    IsPullback (bCLPullbackInclusion X d) (bCLPullbackSnd X d)
      (ihomGamma X d) (bAutTupleIncl X d) :=
  isPullback_bCLPullback X d

/-- Any pullback square over `ihomGamma X d` and `bAutTupleIncl X d` is canonically isomorphic to
`bCLPullback X d` via a unique isomorphism (`Theorem \label{thm3}`). -/
theorem bCLPullback_unique_up_to_unique_iso (X : C) (d : ℕ) {P : C}
    {fst : P ⟶ (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X}
    {snd : P ⟶ ∏ᶜ fun _ : Fin d ↦ bAut (∏ᶜ fun _ : Fin d ↦ X)}
    (hp : IsPullback fst snd (ihomGamma X d) (bAutTupleIncl X d)) :
    ∃! e : P ≅ bCLPullback X d,
      e.hom ≫ bCLPullbackInclusion X d = fst ∧
        e.hom ≫ pullback.snd (ihomGamma X d) (bAutTupleIncl X d) = snd := by
  refine ⟨hp.isoPullback, ⟨hp.isoPullback_hom_fst, hp.isoPullback_hom_snd⟩, fun e ⟨h₁, h₂⟩ ↦ ?_⟩
  ext
  exact (isPullback_bCLPullback X d).hom_ext
    (h₁.trans hp.isoPullback_hom_fst.symm) (h₂.trans hp.isoPullback_hom_snd.symm)

private lemma globalPoint_bCLPullback_isIso_gammaComponent (X : C) {d : ℕ}
    (pt : 𝟙_ C ⟶ bCLPullback X d) (i : Fin d) :
    IsIso (gammaComponent X d i (MonoidalClosed.uncurry' (pt ≫ bCLPullbackInclusion X d))) := by
  let f := MonoidalClosed.uncurry' (pt ≫ bCLPullbackInclusion X d)
  let q : 𝟙_ C ⟶ bAut (∏ᶜ fun _ : Fin d ↦ X) := pt ≫ bCLPullbackSnd X d ≫ Pi.π _ i
  have hcur : MonoidalClosed.curry' (gammaComponent X d i f) =
      MonoidalClosed.curry' (bAutGlobalPointEquiv (∏ᶜ fun _ : Fin d ↦ X) q).asIso.hom := by
    dsimp only [f, q]
    rw [← curry'_comp_ihomGammaComponent, MonoidalClosed.curry'_uncurry', Category.assoc,
      ← ihomGamma_comp_π, reassoc_of% (isPullback_bCLPullback_snd X d).w,
      bAutTupleIncl_comp_π]
    simp only [← Category.assoc]
    exact bAutGlobalPointEquiv_comp_bAutHom _ _
  rw [MonoidalClosed.curry'_injective hcur]
  infer_instance

/-- Canonical bijection between global points `𝟙_ C ⟶ bCLPullback X d` and `latinHomSet X d` for
`0 < d` (`Theorem \label{thm3}`). -/
noncomputable def bCLPullbackGlobalPointEquiv (X : C) {d : ℕ} (hd : 0 < d) :
    (𝟙_ C ⟶ bCLPullback X d) ≃ latinHomSet X d where
  toFun pt :=
    ⟨MonoidalClosed.uncurry' (pt ≫ bCLPullbackInclusion X d),
      (mem_latinHomSet_iff_forall_isIso_gammaComponent hd _).mpr
        (globalPoint_bCLPullback_isIso_gammaComponent X pt)⟩
  invFun f :=
    let σ : Fin d → Aut (∏ᶜ fun _ : Fin d ↦ X) := fun i ↦
      let _ : IsIso (gammaComponent X d i f.1) :=
        (mem_latinHomSet_iff_forall_isIso_gammaComponent hd f.1).mp f.2 i
      Aut.of (asIso (gammaComponent X d i f.1))
    (isPullback_bCLPullback_snd X d).lift
      (MonoidalClosed.curry' f.1)
      (Pi.lift fun i ↦ (bAutGlobalPointEquiv (∏ᶜ fun _ : Fin d ↦ X)).symm (σ i)) <| by
      apply Pi.hom_ext; intro i
      simp only [Category.assoc, ihomGamma_comp_π, curry'_comp_ihomGammaComponent,
        bAutTupleIncl_comp_π, Pi.lift_comp_π_assoc, bAutGlobalPointEquiv_symm_comp_bAutHom]
      rfl
  left_inv pt := by
    apply (isPullback_bCLPullback_snd X d).hom_ext
    · rw [(isPullback_bCLPullback_snd X d).lift_fst, MonoidalClosed.curry'_uncurry']
    · rw [(isPullback_bCLPullback_snd X d).lift_snd]
      apply Pi.hom_ext; intro i
      rw [Pi.lift_comp_π, Equiv.symm_apply_eq]
      apply Aut.ext; apply Iso.ext
      apply MonoidalClosed.curry'_injective
      rw [← bAutGlobalPointEquiv_comp_bAutHom]
      dsimp only
      rw [asIso_hom, Category.assoc, ← bAutTupleIncl_comp_π,
        Category.assoc pt (bCLPullbackSnd X d), ← reassoc_of% (isPullback_bCLPullback_snd X d).w,
        ihomGamma_comp_π, ← Category.assoc pt,
        ← MonoidalClosed.curry'_uncurry' (pt ≫ bCLPullbackInclusion X d),
        curry'_comp_ihomGammaComponent, MonoidalClosed.uncurry'_curry']
  right_inv f := Subtype.ext <| by
    dsimp only
    rw [(isPullback_bCLPullback_snd X d).lift_fst, MonoidalClosed.uncurry'_curry']

/-- Postcomposing a global point `pt : 𝟙_ C ⟶ bCLPullback X d` with `bCLPullbackInclusion X d`
yields `MonoidalClosed.curry' (bCLPullbackGlobalPointEquiv X hd pt).1`. -/
@[reassoc]
theorem bCLPullbackGlobalPointEquiv_comp_bCLPullbackInclusion (X : C) {d : ℕ} (hd : 0 < d)
    (pt : 𝟙_ C ⟶ bCLPullback X d) :
    pt ≫ bCLPullbackInclusion X d =
      MonoidalClosed.curry' (bCLPullbackGlobalPointEquiv X hd pt).1 :=
  (MonoidalClosed.curry'_uncurry' (pt ≫ bCLPullbackInclusion X d)).symm

/-- Postcomposing `(bCLPullbackGlobalPointEquiv X hd).symm f` with `bCLPullbackInclusion X d`
yields `MonoidalClosed.curry' f.1`. -/
@[reassoc (attr := simp)]
theorem bCLPullbackGlobalPointEquiv_symm_comp_bCLPullbackInclusion (X : C) {d : ℕ} (hd : 0 < d)
    (f : latinHomSet X d) :
    (bCLPullbackGlobalPointEquiv X hd).symm f ≫ bCLPullbackInclusion X d =
      MonoidalClosed.curry' f.1 :=
  (isPullback_bCLPullback_snd X d).lift_fst _ _ _

/-- When `Hom(𝟙_ C, -)` is faithful, `bCLPullbackInclusion X d` is a monomorphism
(`Theorem \label{thm3}`). -/
instance mono_bCLPullbackInclusion [Functor.Faithful (coyoneda.obj (Opposite.op (𝟙_ C)))]
    (X : C) (d : ℕ) : Mono (bCLPullbackInclusion X d) := by
  have : Mono (bAutTupleIncl X d) := by
    rw [bAutTupleIncl_def]
    infer_instance
  exact (isPullback_bCLPullback X d).mono_fst_of_mono

end PullbackCL

end InternalBCLPullback

/-! ### 4. Internal Suboperad Theorem (`Theorem \label{thm4}`) and Regular Monomorphisms -/

section InternalSuboperadHelpers

variable {C : Type u} [Category.{v, u} C] [CartesianMonoidalCategory C]

private lemma pi_zero_mem_latinHomSet' (X : C) :
    Pi.π (fun _ : Fin 1 ↦ X) 0 ∈ latinHomSet X 1 := by
  rw [isLatinHypercube_prodGraph_iff_forall_isIso_replaceSlot]
  refine ⟨Nat.zero_lt_one, fun s ↦ ?_⟩
  have hid : replaceSlot X (Pi.π (fun _ : Fin 1 ↦ X) 0) s = 𝟙 (∏ᶜ fun _ : Fin 1 ↦ X) := by
    apply Pi.hom_ext; intro j
    rw [Subsingleton.elim j 0, Subsingleton.elim s 0, replaceSlot_comp_π_self, Category.id_comp]
  rw [hid]; infer_instance

private lemma piReindex_mem_latinHomSet (X : C) {d d' : ℕ} (e : Fin d' ≃ Fin d)
    {f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X} (hf : f ∈ latinHomSet X d) :
    CartesianMulticat.piReindex (fun _ : Fin d ↦ X) e ≫ f ∈ latinHomSet X d' := by
  rw [← isCategoricalLatinOp_fin_iff_mem_latinHomSet] at hf ⊢
  exact hf.reindex e

private lemma isIso_gammaComponent_pnatPartialComp (X : C) (d e : ℕ+) (i : Fin d)
    {f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X} {g : (∏ᶜ fun _ : Fin e ↦ X) ⟶ X}
    (hf : f ∈ latinHomSet X d) (hg : g ∈ latinHomSet X e) (k : Fin (pnatPartialArity d e)) :
    IsIso (gammaComponent X (pnatPartialArity d e) k (cartesianPartialCompFin X f i g)) := by
  change IsIso (gammaComponent X ((d : ℕ) + (e : ℕ) - 1)
    (Fin.cast (pnatPartialArity_coe d e) k) (cartesianPartialCompFin X f i g))
  exact (mem_latinHomSet_iff_forall_isIso_gammaComponent (pnatPartialArity d e).pos _).mp
    (cartesianPartialCompFin_mem_latinHomSet X i hf hg) _

end InternalSuboperadHelpers

section InternalSuboperadClosedHelpers

variable {C : Type u} [Category.{v, u} C] [CartesianMonoidalCategory C] [MonoidalClosed C]

private noncomputable def ihomPartialCompPnat (X : C) (d e : ℕ+) (i : Fin d) :
    (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X ⊗ (ihom (∏ᶜ fun _ : Fin e ↦ X)).obj X ⟶
      (ihom (∏ᶜ fun _ : Fin (pnatPartialArity d e) ↦ X)).obj X :=
  ihomPartialComp X (d : ℕ) (e : ℕ) i

private lemma lift_curry'_comp_ihomPartialCompPnat_ihomGammaComponent
    (X : C) (d e : ℕ+) (i : Fin d)
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) (g : (∏ᶜ fun _ : Fin e ↦ X) ⟶ X)
    (k : Fin (pnatPartialArity d e)) :
    CartesianMonoidalCategory.lift (MonoidalClosed.curry' f) (MonoidalClosed.curry' g) ≫
        ihomPartialCompPnat X d e i ≫ ihomGammaComponent X (pnatPartialArity d e) k =
      MonoidalClosed.curry'
        (gammaComponent X (pnatPartialArity d e) k (cartesianPartialCompFin X f i g)) := by
  change CartesianMonoidalCategory.lift (MonoidalClosed.curry' f) (MonoidalClosed.curry' g) ≫
      ihomPartialComp X (d : ℕ) (e : ℕ) i ≫
      ihomGammaComponent X ((d : ℕ) + (e : ℕ) - 1) (Fin.cast (pnatPartialArity_coe d e) k) =
    MonoidalClosed.curry'
      (gammaComponent X ((d : ℕ) + (e : ℕ) - 1) (Fin.cast (pnatPartialArity_coe d e) k)
        (cartesianPartialCompFin X f i g))
  rw [← Category.assoc, lift_curry'_comp_ihomPartialComp, curry'_comp_ihomGammaComponent]

end InternalSuboperadClosedHelpers

section HasBAutLiftOnDef

variable {C : Type u} [Category.{v, u} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
variable [HasPullbacks C]

/-- Lifting property on `Y : C` for `bAutHom Y : bAut Y ⟶ (ihom Y).obj Y`: any morphism
`ζ : Z ⟶ (ihom Y).obj Y` whose global points uncurry to automorphisms of `Y` factors through
`bAutHom Y` (`Theorem \label{thm4}`). -/
@[expose] def HasBAutLiftOn (Y : C) : Prop :=
  ∀ (Z : C) (ζ : Z ⟶ (ihom Y).obj Y),
    (∀ p : 𝟙_ C ⟶ Z, IsIso (MonoidalClosed.uncurry' (p ≫ ζ))) →
    ∃ ζ' : Z ⟶ bAut Y, ζ' ≫ bAutHom Y = ζ

/-- Definitional unfolding of `HasBAutLiftOn`. -/
lemma hasBAutLiftOn_def (Y : C) :
    HasBAutLiftOn Y =
      (∀ (Z : C) (ζ : Z ⟶ (ihom Y).obj Y),
        (∀ p : 𝟙_ C ⟶ Z, IsIso (MonoidalClosed.uncurry' (p ≫ ζ))) →
        ∃ ζ' : Z ⟶ bAut Y, ζ' ≫ bAutHom Y = ζ) := by rfl

/-- Characterization of `HasBAutLiftOn Y`. -/
theorem hasBAutLiftOn_iff (Y : C) :
    HasBAutLiftOn Y ↔
      ∀ (Z : C) (ζ : Z ⟶ (ihom Y).obj Y),
        (∀ p : 𝟙_ C ⟶ Z, IsIso (MonoidalClosed.uncurry' (p ≫ ζ))) →
        ∃ ζ' : Z ⟶ bAut Y, ζ' ≫ bAutHom Y = ζ := Iff.rfl

end HasBAutLiftOnDef

section HasBAutLiftGlobal

/-- Global lifting property on `C`: every object `Y : C` satisfies `HasBAutLiftOn Y`. -/
@[expose] def HasBAutLift (C : Type u) [Category.{v, u} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] [HasPullbacks C] : Prop :=
  ∀ Y : C, HasBAutLiftOn Y

/-- Definitional unfolding of `HasBAutLift`. -/
lemma hasBAutLift_def (C : Type u) [Category.{v, u} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] [HasPullbacks C] :
    HasBAutLift C = (∀ Y : C, HasBAutLiftOn Y) := by rfl

/-- Characterization of `HasBAutLift C`. -/
theorem hasBAutLift_iff (C : Type u) [Category.{v, u} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] [HasPullbacks C] :
    HasBAutLift C ↔ ∀ Y : C, HasBAutLiftOn Y := Iff.rfl

end HasBAutLiftGlobal

section InternalSuboperad

variable {C : Type u} [Category.{v, u} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
variable [HasPullbacks C]

/-- Sentence 3 of `Remark \label{Rem-thm4}`: when `Hom(𝟙_ C, -)` is faithful and `bAutHom Y` is a
regular monomorphism, `HasBAutLiftOn Y` holds. -/
theorem hasBAutLiftOn_of_regularMono [Functor.Faithful (coyoneda.obj (Opposite.op (𝟙_ C)))]
    (Y : C) (hr : Nonempty (RegularMono (bAutHom Y))) : HasBAutLiftOn Y := by
  obtain ⟨r⟩ := hr
  intro Z ζ hζ
  have heq : ζ ≫ r.left = ζ ≫ r.right := by
    apply (coyoneda.obj (Opposite.op (𝟙_ C))).map_injective
    apply ConcreteCategory.hom_ext
    intro p
    change p ≫ ζ ≫ r.left = p ≫ ζ ≫ r.right
    have : IsIso (MonoidalClosed.uncurry' (p ≫ ζ)) := hζ p
    let σ : Aut Y := Aut.of (asIso (MonoidalClosed.uncurry' (p ≫ ζ)))
    let p' : 𝟙_ C ⟶ bAut Y := (bAutGlobalPointEquiv Y).symm σ
    have hp' : p' ≫ bAutHom Y = p ≫ ζ := by
      dsimp only [p', σ]
      rw [bAutGlobalPointEquiv_symm_comp_bAutHom]
      exact MonoidalClosed.curry'_uncurry' (p ≫ ζ)
    rw [← Category.assoc, ← hp', Category.assoc, r.w, ← Category.assoc, hp', Category.assoc]
  exact ⟨Fork.IsLimit.lift r.isLimit ζ heq, Fork.IsLimit.lift_ι r.isLimit⟩

/-- `IsRegularMono` wrapper for `hasBAutLiftOn_of_regularMono`. -/
theorem hasBAutLiftOn_of_isRegularMono [Functor.Faithful (coyoneda.obj (Opposite.op (𝟙_ C)))]
    (Y : C) [hr : IsRegularMono (bAutHom Y)] : HasBAutLiftOn Y :=
  hasBAutLiftOn_of_regularMono Y hr.regularMono

/-- Lifted unit morphism `𝟙_ C ⟶ bCLPullback X 1`. -/
noncomputable def bCLPullbackUnit (X : C) : 𝟙_ C ⟶ bCLPullback X 1 :=
  (bCLPullbackGlobalPointEquiv X Nat.zero_lt_one).symm
    ⟨Pi.π (fun _ : Fin 1 ↦ X) 0, pi_zero_mem_latinHomSet' X⟩

/-- `bCLPullbackUnit X` lifts `ihomUnit X` along `bCLPullbackInclusion X 1`. -/
@[reassoc (attr := simp)]
theorem bCLPullbackUnit_comp_bCLPullbackInclusion (X : C) :
    bCLPullbackUnit X ≫ bCLPullbackInclusion X 1 = ihomUnit X := by
  rw [bCLPullbackUnit, bCLPullbackGlobalPointEquiv_symm_comp_bCLPullbackInclusion, ihomUnit_def]

/-- Lifted coordinate-reindexing morphism `bCLPullback X d ⟶ bCLPullback X d'` under
`HasBAutLiftOn (∏ᶜ fun _ : Fin d' ↦ X)`. -/
noncomputable def bCLPullbackReindex (X : C) {d d' : ℕ} (e : Fin d' ≃ Fin d)
    (hL : HasBAutLiftOn (∏ᶜ fun _ : Fin d' ↦ X)) :
    bCLPullback X d ⟶ bCLPullback X d' :=
  let φ : bCLPullback X d ⟶ (ihom (∏ᶜ fun _ : Fin d' ↦ X)).obj X :=
    bCLPullbackInclusion X d ≫ ihomReindex X e
  let ψ : ∀ i' : Fin d',
      { ζ' : bCLPullback X d ⟶ bAut (∏ᶜ fun _ : Fin d' ↦ X) //
        ζ' ≫ bAutHom (∏ᶜ fun _ : Fin d' ↦ X) = φ ≫ ihomGammaComponent X d' i' } :=
    fun i' ↦
      have hd' : 0 < d' := Fin.pos i'
      have hd : 0 < d := Fin.pos (e i')
      have hEx : ∃ ζ' : bCLPullback X d ⟶ bAut (∏ᶜ fun _ : Fin d' ↦ X),
          ζ' ≫ bAutHom (∏ᶜ fun _ : Fin d' ↦ X) = φ ≫ ihomGammaComponent X d' i' :=
        hL (bCLPullback X d) (φ ≫ ihomGammaComponent X d' i') fun p ↦ by
          let f := (bCLPullbackGlobalPointEquiv X hd p).1
          have hf : f ∈ latinHomSet X d := (bCLPullbackGlobalPointEquiv X hd p).2
          have hcur : p ≫ φ ≫ ihomGammaComponent X d' i' =
              MonoidalClosed.curry' (gammaComponent X d' i'
                (CartesianMulticat.piReindex (fun _ : Fin d ↦ X) e ≫ f)) := by
            dsimp only [φ]
            rw [← Category.assoc p, ← Category.assoc p,
              bCLPullbackGlobalPointEquiv_comp_bCLPullbackInclusion, curry'_comp_ihomReindex,
              curry'_comp_ihomGammaComponent]
          rw [hcur, MonoidalClosed.uncurry'_curry']
          exact (mem_latinHomSet_iff_forall_isIso_gammaComponent hd' _).mp
            (piReindex_mem_latinHomSet X e hf) i'
      ⟨Classical.choose hEx, Classical.choose_spec hEx⟩
  (isPullback_bCLPullback X d').lift φ (Pi.lift fun i' ↦ (ψ i').1) <| by
    apply Pi.hom_ext; intro i'
    simp only [Category.assoc, ihomGamma_comp_π, bAutTupleIncl_comp_π, Pi.lift_comp_π_assoc]
    exact (ψ i').2.symm

/-- `bCLPullbackReindex` lifts `ihomReindex` along `bCLPullbackInclusion`. -/
@[reassoc (attr := simp)]
theorem bCLPullbackReindex_comp_bCLPullbackInclusion (X : C) {d d' : ℕ} (e : Fin d' ≃ Fin d)
    (hL : HasBAutLiftOn (∏ᶜ fun _ : Fin d' ↦ X)) :
    bCLPullbackReindex X e hL ≫ bCLPullbackInclusion X d' =
      bCLPullbackInclusion X d ≫ ihomReindex X e :=
  (isPullback_bCLPullback X d').lift_fst _ _ _

/-- Lifted internal partial composition
`bCLPullback X d ⊗ bCLPullback X e ⟶ bCLPullback X (pnatPartialArity d e)` under
`HasBAutLiftOn (∏ᶜ fun _ : Fin (pnatPartialArity d e) ↦ X)`. -/
noncomputable def bCLPullbackPartialComp (X : C) (d e : ℕ+) (i : Fin d)
    (hL : HasBAutLiftOn (∏ᶜ fun _ : Fin (pnatPartialArity d e) ↦ X)) :
    bCLPullback X d ⊗ bCLPullback X e ⟶ bCLPullback X (pnatPartialArity d e) :=
  let φ : bCLPullback X d ⊗ bCLPullback X e ⟶
      (ihom (∏ᶜ fun _ : Fin (pnatPartialArity d e) ↦ X)).obj X :=
    (bCLPullbackInclusion X d ⊗ₘ bCLPullbackInclusion X e) ≫ ihomPartialCompPnat X d e i
  let ψ : ∀ k : Fin (pnatPartialArity d e),
      { ζ' : bCLPullback X d ⊗ bCLPullback X e ⟶
          bAut (∏ᶜ fun _ : Fin (pnatPartialArity d e) ↦ X) //
        ζ' ≫ bAutHom (∏ᶜ fun _ : Fin (pnatPartialArity d e) ↦ X) =
          φ ≫ ihomGammaComponent X (pnatPartialArity d e) k } :=
    fun k ↦
      have hEx : ∃ ζ' : bCLPullback X d ⊗ bCLPullback X e ⟶
            bAut (∏ᶜ fun _ : Fin (pnatPartialArity d e) ↦ X),
          ζ' ≫ bAutHom (∏ᶜ fun _ : Fin (pnatPartialArity d e) ↦ X) =
            φ ≫ ihomGammaComponent X (pnatPartialArity d e) k :=
        hL (bCLPullback X d ⊗ bCLPullback X e)
          (φ ≫ ihomGammaComponent X (pnatPartialArity d e) k) fun p ↦ by
          let p₁ : 𝟙_ C ⟶ bCLPullback X d := p ≫ CartesianMonoidalCategory.fst _ _
          let p₂ : 𝟙_ C ⟶ bCLPullback X e := p ≫ CartesianMonoidalCategory.snd _ _
          let f := (bCLPullbackGlobalPointEquiv X d.pos p₁).1
          let g := (bCLPullbackGlobalPointEquiv X e.pos p₂).1
          have hf : f ∈ latinHomSet X d := (bCLPullbackGlobalPointEquiv X d.pos p₁).2
          have hg : g ∈ latinHomSet X e := (bCLPullbackGlobalPointEquiv X e.pos p₂).2
          have hp_split :
              p ≫ (bCLPullbackInclusion X d ⊗ₘ bCLPullbackInclusion X e) =
                CartesianMonoidalCategory.lift
                  (MonoidalClosed.curry' f) (MonoidalClosed.curry' g) := by
            conv_lhs => rw [← CartesianMonoidalCategory.lift_comp_fst_snd p]
            rw [CartesianMonoidalCategory.lift_map]
            congr 1
            · exact bCLPullbackGlobalPointEquiv_comp_bCLPullbackInclusion X d.pos p₁
            · exact bCLPullbackGlobalPointEquiv_comp_bCLPullbackInclusion X e.pos p₂
          have hcur : p ≫ φ ≫ ihomGammaComponent X (pnatPartialArity d e) k =
              MonoidalClosed.curry'
                (gammaComponent X (pnatPartialArity d e) k (cartesianPartialCompFin X f i g)) := by
            dsimp only [φ]
            rw [← Category.assoc p, ← Category.assoc p, hp_split, Category.assoc,
              lift_curry'_comp_ihomPartialCompPnat_ihomGammaComponent]
          rw [hcur, MonoidalClosed.uncurry'_curry']
          exact isIso_gammaComponent_pnatPartialComp X d e i hf hg k
      ⟨Classical.choose hEx, Classical.choose_spec hEx⟩
  (isPullback_bCLPullback X (pnatPartialArity d e)).lift φ (Pi.lift fun k ↦ (ψ k).1) <| by
    apply Pi.hom_ext; intro k
    simp only [Category.assoc, ihomGamma_comp_π, bAutTupleIncl_comp_π, Pi.lift_comp_π_assoc]
    exact (ψ k).2.symm

/-- `bCLPullbackPartialComp` lifts `ihomPartialComp` along `bCLPullbackInclusion`. -/
@[reassoc (attr := simp)]
theorem bCLPullbackPartialComp_comp_bCLPullbackInclusion (X : C) (d e : ℕ+) (i : Fin d)
    (hL : HasBAutLiftOn (∏ᶜ fun _ : Fin (pnatPartialArity d e) ↦ X)) :
    bCLPullbackPartialComp X d e i hL ≫ bCLPullbackInclusion X ((d : ℕ) + (e : ℕ) - 1) =
      (bCLPullbackInclusion X d ⊗ₘ bCLPullbackInclusion X e) ≫
        ihomPartialComp X (d : ℕ) (e : ℕ) i :=
  (isPullback_bCLPullback X (pnatPartialArity d e)).lift_fst _ _ _

/-- Packaging `bCLPullback X d` and its lifted operadic operations into an
`InternalPosSuboperad (ihomEndOperad X)` given `HasBAutLiftOn` on all positive powers of `X`
(`Theorem \label{thm4}`). -/
@[expose] noncomputable def bCLPullbackSuboperadOfLift
    [Functor.Faithful (coyoneda.obj (Opposite.op (𝟙_ C)))] (X : C)
    (hX : ∀ d : ℕ+, HasBAutLiftOn (∏ᶜ fun _ : Fin d ↦ X)) :
    InternalPosSuboperad (ihomEndOperad X) where
  subObj d := bCLPullback X d
  incl d := bCLPullbackInclusion X d
  mono_incl d := mono_bCLPullbackInclusion X d
  unitLift := bCLPullbackUnit X
  unitLift_comp := bCLPullbackUnit_comp_bCLPullbackInclusion X
  reindexLift {_ d'} e := bCLPullbackReindex X e (hX d')
  reindexLift_comp {_ d'} e := bCLPullbackReindex_comp_bCLPullbackInclusion X e (hX d')
  partialCompLift d e i := bCLPullbackPartialComp X d e i (hX (pnatPartialArity d e))
  partialCompLift_comp d e i :=
    bCLPullbackPartialComp_comp_bCLPullbackInclusion X d e i (hX (pnatPartialArity d e))

/-- Object component of `bCLPullbackSuboperadOfLift X hX`. -/
@[simp]
lemma bCLPullbackSuboperadOfLift_subObj [Functor.Faithful (coyoneda.obj (Opposite.op (𝟙_ C)))]
    (X : C) (hX : ∀ d : ℕ+, HasBAutLiftOn (∏ᶜ fun _ : Fin d ↦ X)) (d : ℕ+) :
    (bCLPullbackSuboperadOfLift X hX).subObj d = bCLPullback X d := by rfl

/-- Inclusion morphism of `bCLPullbackSuboperadOfLift X hX`. -/
@[simp]
lemma bCLPullbackSuboperadOfLift_incl [Functor.Faithful (coyoneda.obj (Opposite.op (𝟙_ C)))]
    (X : C) (hX : ∀ d : ℕ+, HasBAutLiftOn (∏ᶜ fun _ : Fin d ↦ X)) (d : ℕ+) :
    (bCLPullbackSuboperadOfLift X hX).incl d = bCLPullbackInclusion X d := by rfl

/-- The internal Latin suboperad of `ihomEndOperad X` under `HasBAutLift C`
(`Theorem \label{thm4}`). -/
@[expose] noncomputable def bCLPullbackSuboperad
    [Functor.Faithful (coyoneda.obj (Opposite.op (𝟙_ C)))] (hC : HasBAutLift C) (X : C) :
    InternalPosSuboperad (ihomEndOperad X) :=
  bCLPullbackSuboperadOfLift X fun d ↦ hC (∏ᶜ fun _ : Fin d ↦ X)

/-- Object component of `bCLPullbackSuboperad hC X`. -/
@[simp]
lemma bCLPullbackSuboperad_subObj [Functor.Faithful (coyoneda.obj (Opposite.op (𝟙_ C)))]
    (hC : HasBAutLift C) (X : C) (d : ℕ+) :
    (bCLPullbackSuboperad hC X).subObj d = bCLPullback X d := by rfl

/-- Inclusion morphism of `bCLPullbackSuboperad hC X`. -/
@[simp]
lemma bCLPullbackSuboperad_incl [Functor.Faithful (coyoneda.obj (Opposite.op (𝟙_ C)))]
    (hC : HasBAutLift C) (X : C) (d : ℕ+) :
    (bCLPullbackSuboperad hC X).incl d = bCLPullbackInclusion X d := by rfl

end InternalSuboperad

/-! ### 5. Non-Vacuity and Separation Witnesses in `Type v` -/

section TypeWitnesses

/-- In `Type v`, the global-point functor `coyoneda.obj (Opposite.op (𝟙_ (Type v)))` is
faithful. -/
scoped instance instFaithfulCoyonedaUnitType :
    Functor.Faithful (coyoneda.obj (Opposite.op (𝟙_ (Type v)))) where
  map_injective {A B} f g h := by
    ext a
    let u : 𝟙_ (Type v) := CartesianMonoidalCategory.toUnit PUnit.{v + 1} PUnit.unit
    let p : 𝟙_ (Type v) ⟶ A := ↾fun _ ↦ a
    exact congrArg (fun φ : (𝟙_ (Type v) ⟶ A) ⟶ (𝟙_ (Type v) ⟶ B) ↦ (φ p) u) h

private noncomputable def regularMonoOfMonoType {A B : Type v} (f : A ⟶ B) [Mono f] :
    RegularMono f where
  Z := ULift.{v} Prop
  left := ↾fun b ↦ ULift.up (b ∈ Set.range f)
  right := ↾fun _ ↦ ULift.up True
  w := by
    ext a
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨a, rfl⟩⟩
  isLimit :=
    Fork.IsLimit.mk _
      (fun s ↦
        ↾fun w ↦
          Classical.choose <| show s.ι w ∈ Set.range f by
            have h : ULift.up (s.ι w ∈ Set.range f) = ULift.up True :=
              ConcreteCategory.congr_hom s.condition w
            exact of_eq_true (congrArg ULift.down h))
      (fun s ↦ by
        ext w
        exact Classical.choose_spec <| show s.ι w ∈ Set.range f by
          have h : ULift.up (s.ι w ∈ Set.range f) = ULift.up True :=
            ConcreteCategory.congr_hom s.condition w
          exact of_eq_true (congrArg ULift.down h))
      (fun s m hm ↦ by
        have hm' : m ≫ f = s.ι := hm
        rw [← cancel_mono f, hm']
        ext w
        exact (Classical.choose_spec <| show s.ι w ∈ Set.range f by
          have h : ULift.up (s.ι w ∈ Set.range f) = ULift.up True :=
            ConcreteCategory.congr_hom s.condition w
          exact of_eq_true (congrArg ULift.down h)).symm)

/-- In `Type v`, `bAutHom Y : bAut Y ⟶ (ihom Y).obj Y` is an explicit regular monomorphism. -/
noncomputable def regularMono_bAutHom_type (Y : Type v) : RegularMono (bAutHom Y) :=
  regularMonoOfMonoType (bAutHom Y)

/-- In `Type v`, `HasBAutLift (Type v)` holds via `hasBAutLiftOn_of_regularMono`. -/
theorem hasBAutLift_type : HasBAutLift (Type v) :=
  fun Y ↦ hasBAutLiftOn_of_regularMono Y ⟨regularMono_bAutHom_type Y⟩

private lemma permThreeMulHom_eq_productIso_permThreeMulMap :
    permThreeMulHom =
      (Types.productIso.{0, 0} (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3))).hom ≫ ↾permThreeMulMap := by
  refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun t ↦ ?_))
  change Pi.π (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) 0 t *
      Pi.π (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) 1 t =
    ((Types.productIso.{0, 0} (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3))).hom t) 0 *
      ((Types.productIso.{0, 0} (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3))).hom t) 1
  rw [Types.productIso_hom_comp_eval_apply, Types.productIso_hom_comp_eval_apply]

private lemma permThreeConstHom_eq_productIso_constOne :
    permThreeConstHom =
      (Types.productIso.{0, 0} (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3))).hom ≫
        ↾fun _ : Fin 2 → Equiv.Perm (Fin 3) ↦ (1 : Equiv.Perm (Fin 3)) := rfl

/-- Non-vacuity witness: `permThreeMulHom` lifts to a unique global point of
`bCLPullback (Equiv.Perm (Fin 3)) 2`. -/
theorem permThreeMulHom_lifts_to_bCLPullback :
    ∃ pt : 𝟙_ (Type 0) ⟶ bCLPullback (Equiv.Perm (Fin 3)) 2,
      MonoidalClosed.uncurry' (pt ≫ bCLPullbackInclusion (Equiv.Perm (Fin 3)) 2) =
        permThreeMulHom :=
  ⟨(bCLPullbackGlobalPointEquiv (Equiv.Perm (Fin 3)) (by decide : 0 < 2)).symm
      ⟨permThreeMulHom, permThreeMulHom_mem_latinHomSet⟩,
    by simp⟩

/-- Non-vacuity witness for `permThreeMulMap`: under `Types.productIso`, group multiplication on
`Equiv.Perm (Fin 3)` lifts to a global point of `bCLPullback (Equiv.Perm (Fin 3)) 2`. -/
theorem permThreeMulMap_lifts_to_bCLPullback :
    ∃ pt : 𝟙_ (Type 0) ⟶ bCLPullback (Equiv.Perm (Fin 3)) 2,
      MonoidalClosed.uncurry' (pt ≫ bCLPullbackInclusion (Equiv.Perm (Fin 3)) 2) =
        (Types.productIso.{0, 0} (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3))).hom ≫
          ↾permThreeMulMap := by
  rw [← permThreeMulHom_eq_productIso_permThreeMulMap]
  exact permThreeMulHom_lifts_to_bCLPullback

/-- The binary component `(bCLPullbackSuboperad hasBAutLift_type (Equiv.Perm (Fin 3))).subObj 2`
is nonempty. -/
theorem nonempty_bCLPullbackSuboperad_permThree_two :
    Nonempty ((bCLPullbackSuboperad hasBAutLift_type (Equiv.Perm (Fin 3))).subObj 2) := by
  obtain ⟨pt, _⟩ := permThreeMulMap_lifts_to_bCLPullback
  exact ⟨pt (CartesianMonoidalCategory.toUnit PUnit.{1} PUnit.unit)⟩

/-- Separation witness: `permThreeConstHom` does not lift to a global point of
`bCLPullback (Equiv.Perm (Fin 3)) 2`. -/
theorem permThreeConstHom_not_lifts_to_bCLPullback :
    ¬ ∃ pt : 𝟙_ (Type 0) ⟶ bCLPullback (Equiv.Perm (Fin 3)) 2,
      MonoidalClosed.uncurry' (pt ≫ bCLPullbackInclusion (Equiv.Perm (Fin 3)) 2) =
        permThreeConstHom := by
  rintro ⟨pt, hpt⟩
  have hmem : MonoidalClosed.uncurry' (pt ≫ bCLPullbackInclusion (Equiv.Perm (Fin 3)) 2) ∈
      latinHomSet (Equiv.Perm (Fin 3)) 2 :=
    (bCLPullbackGlobalPointEquiv (Equiv.Perm (Fin 3)) (by decide : 0 < 2) pt).2
  rw [hpt] at hmem
  exact permThreeConstHom_not_mem_latinHomSet hmem

/-- Separation witness for `constOne`: the constant binary `1` map on `Equiv.Perm (Fin 3)` does
not lift to a global point of `bCLPullback (Equiv.Perm (Fin 3)) 2`. -/
theorem constOne_not_lifts_to_bCLPullback :
    ¬ ∃ pt : 𝟙_ (Type 0) ⟶ bCLPullback (Equiv.Perm (Fin 3)) 2,
      MonoidalClosed.uncurry' (pt ≫ bCLPullbackInclusion (Equiv.Perm (Fin 3)) 2) =
        (Types.productIso.{0, 0} (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3))).hom ≫
          ↾fun _ : Fin 2 → Equiv.Perm (Fin 3) ↦ (1 : Equiv.Perm (Fin 3)) := by
  rw [← permThreeConstHom_eq_productIso_constOne]
  exact permThreeConstHom_not_lifts_to_bCLPullback

/-- The inclusion `bCLPullbackInclusion (Equiv.Perm (Fin 3)) 2` is a proper monomorphism (not an
isomorphism), separated by `permThreeConstHom`. -/
theorem not_isIso_bCLPullbackInclusion_permThree_two :
    ¬ IsIso (bCLPullbackInclusion (Equiv.Perm (Fin 3)) 2) := by
  intro hiso
  refine permThreeConstHom_not_lifts_to_bCLPullback
    ⟨MonoidalClosed.curry' permThreeConstHom ≫ inv (bCLPullbackInclusion (Equiv.Perm (Fin 3)) 2),
      ?_⟩
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, MonoidalClosed.uncurry'_curry']

end TypeWitnesses

end Papers.arxiv_2402_19077
