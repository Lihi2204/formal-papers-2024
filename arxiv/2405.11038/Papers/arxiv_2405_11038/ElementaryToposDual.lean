module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Cappelletti and Andrea Montoli, "Homological lemmas in a non-pointed context",
arXiv:2405.11038 (published in Theory and Applications of Categories, Vol. 44, 2025, No. 18,
pp. 544-564), https://arxiv.org/abs/2405.11038. Original paper copyright (c) 2024-2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.CategoryTheory.Logic.ElementaryTopos
public import PaperLib.CategoryTheory.RegularCategory.Protomodular
public import Papers.arxiv_2405_11038.Context
public import Papers.arxiv_2405_11038.ElementaryToposColimits
public import Papers.arxiv_2405_11038.ToposDual

import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Unconditional Dual Elementary Topoi as Non-Pointed Contexts (`arXiv:2405.11038`, Section 3)

This module proves unconditionally for **every** Lawvere–Tierney elementary topos
`[IsElementaryTopos E]` (without assuming `[Adhesive E]`, `[HasFiniteColimits E]`, or
`[HasImages E]` separately) all claims of Section 3 (line 219) of Andrea Cappelletti and Andrea
Montoli, *Homological lemmas in a non-pointed context* (`arXiv:2405.11038`,
`non-pointed_hom_lemmas_revised.tex`):

1. **Partial-map classifier `B̃` (`partialMapClassifier`)**: for every object `B : E`, the subobject
   of `P(B)` consisting of subsingletons (`≤ 1` element) classifies partial morphisms into `B`, with
   canonical monomorphism `η_B : B ↣ B̃`.
2. **Pullback stability of epimorphisms and regularity of `E`**:
   - Pullbacks preserve epimorphisms (`epi_of_isPullback_of_epi`), via `PowerObject.fiberTranspose`.
   - Every epimorphism is a regular epimorphism (`isRegularEpi_of_epi_topos`), via Mikkelsen's
     coequalizers.
   - Every elementary topos `E` is regular (`regular`) and has images (`hasImages`).
3. **Pushouts along monomorphisms in `E`**:
   - Pushouts along monomorphisms preserve monomorphisms (`mono_of_isPushout_of_mono_left`) via
     partial-map extension into `B̃`.
   - Pushouts along monomorphisms are pullbacks (`isPullback_of_isPushout_of_mono_left`).
   - Pushouts along monomorphisms satisfy Bourn's isomorphism-reflection property
     (`isIso_of_mono_pushout_iso`), proved directly in the internal logic of `E`.
4. **Dual elementary topos `Eᵒᵖ`**:
   - `Regular Eᵒᵖ` (`regularOp`).
   - `IsBournProtomodular Eᵒᵖ` (`isBournProtomodularOp`).
   - `IsZeroSubcategory (regularQuotientsOfInitial Eᵒᵖ)` (`isZeroSubcategoryOp`) and
     `mem_regularQuotientsOfInitial_op_iff`.
   - `isRegularEpi_initial_to_terminal_op` ($0 \to 1$ is a regular epimorphism in
     $\mathcal{E}^{\mathrm{op}}$).
   - `nonempty_zeroPart_op_iso_iff_truthValueSubobject_eq` and
     `nonempty_zeroPart_op_iso_iff_truthValueHom_eq`: two objects of $\mathcal{E}^{\mathrm{op}}$
     have isomorphic zero parts if and only if they determine the same truth value in $\mathcal{E}$.

All limit, colimit, regularity, and image constructions are exposed as non-instance theorems so
that importing this module never introduces typeclass diamonds on `Type u`, presheaves, or sheaves.

## Main declarations

- `Papers.arxiv_2405_11038.ElementaryToposDual.PartialMapClassifier`,
  `Papers.arxiv_2405_11038.ElementaryToposDual.partialMapClassifier`:
  partial-map classifier `B̃` for every object of an elementary topos.
- `Papers.arxiv_2405_11038.ElementaryToposDual.epi_of_isPullback_of_epi`,
  `Papers.arxiv_2405_11038.ElementaryToposDual.isRegularEpi_of_epi_topos`,
  `Papers.arxiv_2405_11038.ElementaryToposDual.regular`,
  `Papers.arxiv_2405_11038.ElementaryToposDual.hasImages`:
  universal epimorphisms, regularity, and images in any elementary topos `E`.
- `Papers.arxiv_2405_11038.ElementaryToposDual.mono_of_isPushout_of_mono_left`,
  `Papers.arxiv_2405_11038.ElementaryToposDual.isPullback_of_isPushout_of_mono_left`:
  pushout stability of monomorphisms and pullback property of pushouts along monomorphisms.
- `Papers.arxiv_2405_11038.ElementaryToposDual.regularOp`,
  `Papers.arxiv_2405_11038.ElementaryToposDual.isBournProtomodularOp`,
  `Papers.arxiv_2405_11038.ElementaryToposDual.isZeroSubcategoryOp`,
  `Papers.arxiv_2405_11038.ElementaryToposDual.isRegularEpi_initial_to_terminal_op`,
  `Papers.arxiv_2405_11038.ElementaryToposDual.nonempty_zeroPart_op_iso_iff_truthValueSubobject`,
  `Papers.arxiv_2405_11038.ElementaryToposDual.nonempty_zeroPart_op_iso_iff_truthValueHom`:
  unconditional dual elementary topos results for `[IsElementaryTopos E]`.

## Source correspondence

Corresponds to `non-pointed_hom_lemmas_revised.tex`:
- Section 3 ("Examples", line 219): dual categories $\mathcal{E}^{\mathrm{op}}$ of arbitrary
  elementary topoi $\mathcal{E}$.

## Formalization Notes

None.
-/

public section

universe v u

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Subobject Opposite
open Papers.arxiv_2405_11038.ElementaryTopos

namespace Papers.arxiv_2405_11038.ElementaryToposDual

section PartialMapClassifier

variable {E : Type u} [Category.{v} E] [IsElementaryTopos E]

private lemma mono_prod_lift_snd {A X Y : E} (f : A ⟶ X) (m : A ⟶ Y) [Mono m] :
    Mono (Limits.prod.lift f m) :=
  ⟨fun {W} u v huv ↦ (cancel_mono m).mp (by
    simpa [Category.assoc] using congrArg (· ≫ (Limits.prod.snd : Limits.prod X Y ⟶ Y)) huv)⟩

/-- Predicate on `P(B)` expressing that a subset of `B` is a subsingleton:
`∀ b₁ b₂ : B, (b₁ ∈ S ∧ b₂ ∈ S) ⇒ b₁ = b₂`. -/
private noncomputable def isSubsingletonPred (𝒞 : Classifier E) (B : E) (PB : PowerObject B) :
    PB.obj ⟶ 𝒞.Ω :=
  forallΩ 𝒞 (Limits.prod B B)
    (impPred 𝒞
      (conjPred 𝒞
        (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd ≫ memPred 𝒞 PB)
        (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) Limits.prod.snd ≫ memPred 𝒞 PB))
      (Limits.prod.fst ≫ 𝒞.eqPred B))

private lemma isSubsingletonPred_elem (𝒞 : Classifier E) (B : E) (PB : PowerObject B)
    {T : E} (S : T ⟶ PB.obj) :
    S ≫ isSubsingletonPred 𝒞 B PB = 𝒞.trueConst T ↔
      ∀ {T' : E} (b₁ b₂ : T' ⟶ B) (t : T' ⟶ T),
        Limits.prod.lift b₁ (t ≫ S) ≫ memPred 𝒞 PB = 𝒞.trueConst T' →
        Limits.prod.lift b₂ (t ≫ S) ≫ memPred 𝒞 PB = 𝒞.trueConst T' →
        b₁ = b₂ := by
  dsimp only [isSubsingletonPred]
  rw [forallΩ_eq_trueConst_iff_elem]
  constructor
  · intro h T' b₁ b₂ t h₁ h₂
    have h' := h (Limits.prod.lift b₁ b₂) t
    rw [comp_impPred, impPred_eq_trueConst_iff_elem] at h'
    have hlhs : 𝟙 T' ≫ Limits.prod.lift (Limits.prod.lift b₁ b₂) (t ≫ S) ≫
        conjPred 𝒞
          (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst) Limits.prod.snd ≫ memPred 𝒞 PB)
          (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) Limits.prod.snd ≫ memPred 𝒞 PB) =
        𝒞.trueConst T' := by
      simp only [Category.id_comp, comp_conjPred, conjPred_eq_trueConst_iff]
      exact ⟨by simpa [← Category.assoc] using h₁, by simpa [← Category.assoc] using h₂⟩
    have hfin : Limits.prod.lift b₁ b₂ ≫ 𝒞.eqPred B = 𝒞.trueConst T' := by
      simpa [← Category.assoc] using h' (𝟙 T') hlhs
    exact (𝒞.prod_lift_eqPred_eq_trueConst_iff b₁ b₂).mp hfin
  · intro h T' p t
    rw [comp_impPred, impPred_eq_trueConst_iff_elem]
    intro T'' u hu
    simp only [comp_conjPred, conjPred_eq_trueConst_iff] at hu
    have h₁ : Limits.prod.lift (u ≫ p ≫ Limits.prod.fst) ((u ≫ t) ≫ S) ≫ memPred 𝒞 PB =
        𝒞.trueConst T'' := by
      simpa [← Category.assoc] using hu.1
    have h₂ : Limits.prod.lift (u ≫ p ≫ Limits.prod.snd) ((u ≫ t) ≫ S) ≫ memPred 𝒞 PB =
        𝒞.trueConst T'' := by
      simpa [← Category.assoc] using hu.2
    have heq := h _ _ (u ≫ t) h₁ h₂
    have hcomp : (u ≫ Limits.prod.lift p (t ≫ S)) ≫ Limits.prod.fst =
        Limits.prod.lift (u ≫ p ≫ Limits.prod.fst) (u ≫ p ≫ Limits.prod.snd) := by
      apply Limits.prod.hom_ext <;> simp
    rw [← Category.assoc, ← Category.assoc, hcomp]
    exact (𝒞.prod_lift_eqPred_eq_trueConst_iff _ _).mpr heq

/-- Partial-map classifier `B̃` for an object `B` in an elementary topos `E`, packaged with its
canonical monomorphism `η : B ↣ B̃` and universal property for partial morphisms `(m, f)`. -/
structure PartialMapClassifier (B : E) where
  /-- The classifying object `B̃`. -/
  obj : E
  /-- The canonical inclusion `η : B ⟶ B̃`. -/
  eta : B ⟶ obj
  /-- `η` is a monomorphism. -/
  [mono_eta : Mono eta]
  /-- Universal extension of a partial morphism `(m : A ↣ X, f : A ⟶ B)` to `X ⟶ B̃`. -/
  extend : ∀ {A X : E} (m : A ⟶ X) [Mono m], (A ⟶ B) → (X ⟶ obj)
  /-- The extension square `(f, m, η, extend m f)` is a pullback. -/
  isPullback : ∀ {A X : E} (m : A ⟶ X) [Mono m] (f : A ⟶ B),
    IsPullback f m eta (extend m f)
  /-- Uniqueness of the classifying morphism `X ⟶ B̃`. -/
  unique : ∀ {A X : E} (m : A ⟶ X) [Mono m] (f : A ⟶ B) (g : X ⟶ obj),
    IsPullback f m eta g → g = extend m f

attribute [instance] PartialMapClassifier.mono_eta

/-- Every object `B` in an elementary topos `E` admits a partial-map classifier `B̃`, constructed as
the subobject of subsingletons in the power object `P(B)`. -/
noncomputable def partialMapClassifier (B : E) : PartialMapClassifier B := by
  let 𝒞 : Classifier E := HasSubobjectClassifier.exists_classifier.some
  let PB : PowerObject B := PowerObject.of B
  let subObj : Subobject PB.obj := 𝒞.predEquiv PB.obj (isSubsingletonPred 𝒞 B PB)
  let Btilde : E := (subObj : E)
  let incl : Btilde ⟶ PB.obj := subObj.arrow
  have heta_fac : ∃ η : B ⟶ Btilde, η ≫ incl = PB.singleton := by
    rw [exists_comp_predEquiv_iff, isSubsingletonPred_elem]
    intro T' b₁ b₂ t h₁ h₂
    rw [lift_singleton_memPred_eq_trueConst_iff] at h₁ h₂
    exact h₁.trans h₂.symm
  let η : B ⟶ Btilde := heta_fac.choose
  have hη_incl : η ≫ incl = PB.singleton := heta_fac.choose_spec
  have hmono_η : Mono η := mono_of_mono_fac hη_incl
  have hη_pb_aux : ∀ {T : E} (b : T ⟶ B) (y : T ⟶ Btilde),
      Limits.prod.lift b (y ≫ incl) ≫ memPred 𝒞 PB = 𝒞.trueConst T ↔ b ≫ η = y := by
    intro T b y
    constructor
    · intro hmem
      have hy_sub : (y ≫ incl) ≫ isSubsingletonPred 𝒞 B PB = 𝒞.trueConst T := by
        have hy0 : incl ≫ isSubsingletonPred 𝒞 B PB = 𝒞.trueConst Btilde :=
          (𝒞.le_predEquiv_iff subObj _).mp le_rfl
        rw [Category.assoc, hy0, 𝒞.comp_trueConst]
      rw [← cancel_mono incl, Category.assoc, hη_incl]
      apply powerObject_hom_ext_pred 𝒞 PB
      apply pred_eq_of_elem 𝒞
      intro T' x
      let b' := x ≫ Limits.prod.fst
      let t := x ≫ Limits.prod.snd
      have h1 : x ≫ Limits.prod.map (𝟙 B) (b ≫ PB.singleton) =
          Limits.prod.lift b' ((t ≫ b) ≫ PB.singleton) := by
        apply Limits.prod.hom_ext <;> simp [b', t]
      have h2 : x ≫ Limits.prod.map (𝟙 B) (y ≫ incl) =
          Limits.prod.lift b' (t ≫ y ≫ incl) := by
        apply Limits.prod.hom_ext <;> simp [b', t]
      rw [← Category.assoc, ← Category.assoc, h1, h2, lift_singleton_memPred_eq_trueConst_iff]
      have hmem_t : Limits.prod.lift (t ≫ b) (t ≫ y ≫ incl) ≫ memPred 𝒞 PB = 𝒞.trueConst T' := by
        have hcomp : Limits.prod.lift (t ≫ b) (t ≫ y ≫ incl) =
            t ≫ Limits.prod.lift b (y ≫ incl) := by
          apply Limits.prod.hom_ext <;> simp
        rw [hcomp, Category.assoc, hmem, 𝒞.comp_trueConst]
      constructor
      · intro hb
        rw [hb]
        exact hmem_t
      · intro hb'
        exact (isSubsingletonPred_elem 𝒞 B PB (y ≫ incl)).mp hy_sub b' (t ≫ b) t hb' hmem_t
    · rintro rfl
      rw [Category.assoc, hη_incl, lift_singleton_memPred_eq_trueConst_iff]
  have hext : ∀ {A X : E} (m : A ⟶ X) [Mono m] (f : A ⟶ B),
      { g : X ⟶ Btilde // IsPullback f m η g } := fun {A X} m _ f ↦ by
    let r : A ⟶ Limits.prod B X := Limits.prod.lift f m
    have _ : Mono r := mono_prod_lift_snd f m
    let g0 : X ⟶ PB.obj := PB.transpose r
    have hg0_fac : ∃ g : X ⟶ Btilde, g ≫ incl = g0 := by
      rw [exists_comp_predEquiv_iff, isSubsingletonPred_elem]
      intro T' b₁ b₂ t h₁ h₂
      rw [lift_transpose_memPred_eq_trueConst_iff] at h₁ h₂
      obtain ⟨k₁, hk₁⟩ := h₁
      obtain ⟨k₂, hk₂⟩ := h₂
      have hm₁ : k₁ ≫ m = t := by
        simpa [r, Category.assoc] using
          congrArg (· ≫ (Limits.prod.snd : Limits.prod B X ⟶ X)) hk₁
      have hm₂ : k₂ ≫ m = t := by
        simpa [r, Category.assoc] using
          congrArg (· ≫ (Limits.prod.snd : Limits.prod B X ⟶ X)) hk₂
      have hk : k₁ = k₂ := (cancel_mono m).mp (hm₁.trans hm₂.symm)
      have hb₁ : k₁ ≫ f = b₁ := by
        simpa [r, Category.assoc] using
          congrArg (· ≫ (Limits.prod.fst : Limits.prod B X ⟶ B)) hk₁
      have hb₂ : k₂ ≫ f = b₂ := by
        simpa [r, Category.assoc] using
          congrArg (· ≫ (Limits.prod.fst : Limits.prod B X ⟶ B)) hk₂
      rw [← hb₁, hk, hb₂]
    let g : X ⟶ Btilde := hg0_fac.choose
    have hg_incl : g ≫ incl = g0 := hg0_fac.choose_spec
    have hcomm : f ≫ η = m ≫ g := by
      rw [← hη_pb_aux, Category.assoc, hg_incl, lift_transpose_memPred_eq_trueConst_iff]
      exact ⟨𝟙 A, by simp [r]⟩
    refine ⟨g, IsPullback.of_isLimit' ⟨hcomm⟩ ?_⟩
    have hlift : ∀ s : PullbackCone η g, ∃ k : s.pt ⟶ A, k ≫ f = s.fst ∧ k ≫ m = s.snd := by
      intro s
      have hmem : Limits.prod.lift s.fst (s.snd ≫ g ≫ incl) ≫ memPred 𝒞 PB =
          𝒞.trueConst s.pt := by
        rw [← Category.assoc, hη_pb_aux]
        exact s.condition
      rw [hg_incl, lift_transpose_memPred_eq_trueConst_iff] at hmem
      obtain ⟨k, hk⟩ := hmem
      refine ⟨k, ?_, ?_⟩
      · simpa [r, Category.assoc] using
          congrArg (· ≫ (Limits.prod.fst : Limits.prod B X ⟶ B)) hk
      · simpa [r, Category.assoc] using
          congrArg (· ≫ (Limits.prod.snd : Limits.prod B X ⟶ X)) hk
    refine PullbackCone.IsLimit.mk _ (fun s ↦ (hlift s).choose)
      (fun s ↦ (hlift s).choose_spec.1) (fun s ↦ (hlift s).choose_spec.2)
      (fun s k _ hk2 ↦ (cancel_mono m).mp (hk2.trans (hlift s).choose_spec.2.symm))
  refine
    { obj := Btilde
      eta := η
      mono_eta := hmono_η
      extend := fun m _ f ↦ (hext m f).1
      isPullback := fun m _ f ↦ (hext m f).2
      unique := fun {A X} m _ f g hpb ↦ ?_ }
  rw [← cancel_mono incl]
  apply powerObject_hom_ext_pred 𝒞 PB
  apply pred_eq_of_elem 𝒞
  intro T x
  let b := x ≫ Limits.prod.fst
  let y := x ≫ Limits.prod.snd
  have hL : x ≫ Limits.prod.map (𝟙 B) (g ≫ incl) = Limits.prod.lift b ((y ≫ g) ≫ incl) := by
    apply Limits.prod.hom_ext <;> simp [b, y]
  have hR : x ≫ Limits.prod.map (𝟙 B) ((hext m f).1 ≫ incl) =
      Limits.prod.lift b ((y ≫ (hext m f).1) ≫ incl) := by
    apply Limits.prod.hom_ext <;> simp [b, y]
  rw [← Category.assoc, ← Category.assoc, hL, hR, hη_pb_aux, hη_pb_aux]
  constructor
  · intro hby
    let k : T ⟶ A := hpb.lift b y hby
    have hkf : k ≫ f = b := hpb.lift_fst _ _ _
    have hkm : k ≫ m = y := hpb.lift_snd _ _ _
    rw [← hkf, ← hkm, Category.assoc, Category.assoc, (hext m f).2.w]
  · intro hby
    let k : T ⟶ A := (hext m f).2.lift b y hby
    have hkf : k ≫ f = b := (hext m f).2.lift_fst _ _ _
    have hkm : k ≫ m = y := (hext m f).2.lift_snd _ _ _
    rw [← hkf, ← hkm, Category.assoc, Category.assoc, hpb.w]

end PartialMapClassifier

section RegularityOfTopos

variable {E : Type u} [Category.{v} E] [IsElementaryTopos E]

/-- In any elementary topos `E`, pullbacks preserve epimorphisms: if `e : X ⟶ Y` is an epimorphism
and `(p₁, p₂, e, f)` is a pullback square, then `p₂ : P ⟶ Z` is an epimorphism. -/
theorem epi_of_isPullback_of_epi {P X Z Y : E} {p₁ : P ⟶ X} {p₂ : P ⟶ Z}
    {e : X ⟶ Y} {f : Z ⟶ Y} (hpb : IsPullback p₁ p₂ e f) [Epi e] : Epi p₂ := by
  refine ⟨fun {W} u v huv ↦ ?_⟩
  let m : equalizer u v ⟶ Z := equalizer.ι u v
  let k : P ⟶ equalizer u v := equalizer.lift p₂ huv
  have hkm : k ≫ m = p₂ := equalizer.lift_ι p₂ huv
  let PZ : PowerObject Z := PowerObject.of Z
  let fib : Y ⟶ PZ.obj := PZ.fiberTranspose f
  let t : Y ⟶ PZ.obj := PZ.transpose (m ≫ graphHom f)
  have hef : e ≫ fib = e ≫ t := by
    apply (PZ.relEquiv X).injective
    rw [PZ.relEquiv_comp, PZ.relEquiv_comp]
    dsimp only [fib, t]
    rw [PZ.relEquiv_fiberTranspose, PZ.relEquiv_transpose]
    have hsq : IsPullback (Limits.prod.lift p₂ p₁) p₂ (Limits.prod.map (𝟙 Z) e) (graphHom f) := by
      refine IsPullback.of_isLimit' ⟨by apply Limits.prod.hom_ext <;> simp [hpb.w]⟩ ?_
      refine PullbackCone.IsLimit.mk _
        (fun c ↦ hpb.lift (c.fst ≫ Limits.prod.snd) c.snd (by
          have hc2 : (c.fst ≫ Limits.prod.snd) ≫ e = c.snd ≫ f := by
            simpa using congrArg (· ≫ (Limits.prod.snd : Limits.prod Z Y ⟶ Y)) c.condition
          exact hc2))
        (fun c ↦ by
          have hc1 : c.fst ≫ Limits.prod.fst = c.snd := by
            simpa using congrArg (· ≫ (Limits.prod.fst : Limits.prod Z Y ⟶ Z)) c.condition
          apply Limits.prod.hom_ext
          · simp [hpb.lift_snd, hc1]
          · simp [hpb.lift_fst])
        (fun c ↦ hpb.lift_snd _ _ _)
        (fun c l hl1 hl2 ↦ by
          have hl_snd : l ≫ p₁ = c.fst ≫ Limits.prod.snd := by
            simpa using congrArg (· ≫ (Limits.prod.snd : Limits.prod Z X ⟶ X)) hl1
          exact hpb.hom_ext
            (hl_snd.trans (hpb.lift_fst _ _ _).symm)
            (hl2.trans (hpb.lift_snd _ _ _).symm))
    have hmono_lift : Mono (Limits.prod.lift p₂ p₁) := by
      refine ⟨fun {T} a b hab ↦ hpb.hom_ext ?_ ?_⟩
      · simpa using congrArg (· ≫ (Limits.prod.snd : Limits.prod Z X ⟶ X)) hab
      · simpa using congrArg (· ≫ (Limits.prod.fst : Limits.prod Z X ⟶ Z)) hab
    have hpb_left : (Subobject.pullback (Limits.prod.map (𝟙 Z) e)).obj
        (Subobject.mk (graphHom f)) = Subobject.mk (Limits.prod.lift p₂ p₁) :=
      Subobject.pullback_obj_mk hsq.flip
    have hle_sub : (Subobject.pullback (Limits.prod.map (𝟙 Z) e)).obj
        (Subobject.mk (m ≫ graphHom f)) ≤
        (Subobject.pullback (Limits.prod.map (𝟙 Z) e)).obj (Subobject.mk (graphHom f)) :=
      (Subobject.pullback (Limits.prod.map (𝟙 Z) e)).monotone (Subobject.mk_le_mk_of_comm m rfl)
    refine le_antisymm ?_ hle_sub
    rw [hpb_left]
    have hpb_m := Subobject.isPullback (Limits.prod.map (𝟙 Z) e) (Subobject.mk (m ≫ graphHom f))
    let q_iso := (Subobject.underlyingIso (m ≫ graphHom f)).inv
    have hcomp : ((Subobject.underlyingIso (Limits.prod.lift p₂ p₁)).hom ≫ k ≫ q_iso) ≫
        (Subobject.mk (m ≫ graphHom f)).arrow =
        (Subobject.mk (Limits.prod.lift p₂ p₁)).arrow ≫ Limits.prod.map (𝟙 Z) e := by
      have h1 : q_iso ≫ (Subobject.mk (m ≫ graphHom f)).arrow = m ≫ graphHom f :=
        Subobject.underlyingIso_arrow (m ≫ graphHom f)
      have h2 : k ≫ m ≫ graphHom f = Limits.prod.lift p₂ p₁ ≫ Limits.prod.map (𝟙 Z) e := by
        rw [← Category.assoc, hkm]
        apply Limits.prod.hom_ext <;> simp [hpb.w]
      rw [Category.assoc, Category.assoc, h1, h2, ← Category.assoc,
        Subobject.underlyingIso_hom_comp_eq_mk]
    exact Subobject.le_of_comm
      (hpb_m.lift ((Subobject.underlyingIso (Limits.prod.lift p₂ p₁)).hom ≫ k ≫ q_iso)
        (Subobject.mk (Limits.prod.lift p₂ p₁)).arrow hcomp)
      (hpb_m.lift_snd _ _ _)
  have hft : fib = t := (cancel_epi e).mp hef
  have hmk_eq : Subobject.mk (graphHom f) = Subobject.mk (m ≫ graphHom f) := by
    have h := congrArg (PZ.relEquiv Y) hft
    dsimp only [fib, t] at h
    rwa [PZ.relEquiv_fiberTranspose, PZ.relEquiv_transpose] at h
  have hfac : (Subobject.mk (m ≫ graphHom f)).Factors (graphHom f) := by
    rw [← hmk_eq]
    exact Subobject.mk_factors_self (graphHom f)
  rw [Subobject.mk_factors_iff] at hfac
  obtain ⟨s₀, hs₀⟩ := hfac
  let s : Z ⟶ equalizer u v := s₀
  have hs : s ≫ m ≫ graphHom f = graphHom f := hs₀
  have hsm : s ≫ m = 𝟙 Z := by
    have h1 := congrArg (· ≫ (Limits.prod.fst : Limits.prod Z Y ⟶ Z)) hs
    simpa [Category.assoc] using h1
  have hms : m ≫ s = 𝟙 (equalizer u v) :=
    (cancel_mono m).mp (by rw [Category.assoc, hsm, Category.comp_id, Category.id_comp])
  have _ : IsIso m := ⟨⟨s, hms, hsm⟩⟩
  exact (cancel_epi m).mp (equalizer.condition u v)

/-- Symmetric form: in any elementary topos `E`, pulling back an epimorphism on the right yields an
epimorphism on the left. -/
theorem epi_of_isPullback_of_epi_right {P X Z Y : E} {p₁ : P ⟶ X} {p₂ : P ⟶ Z}
    {f : X ⟶ Y} {e : Z ⟶ Y} (hpb : IsPullback p₁ p₂ f e) [Epi e] : Epi p₁ :=
  epi_of_isPullback_of_epi hpb.flip

/-- In any elementary topos `E`, every epimorphism is a regular epimorphism: given `p : X ⟶ Y`
with `[Epi p]`, `p` is the coequalizer of its kernel pair. -/
theorem isRegularEpi_of_epi_topos {X Y : E} (p : X ⟶ Y) [Epi p] : IsRegularEpi p := by
  have _ : HasFiniteColimits E := hasFiniteColimits
  let k₁ : pullback p p ⟶ X := pullback.fst p p
  let k₂ : pullback p p ⟶ X := pullback.snd p p
  let c : X ⟶ coequalizer k₁ k₂ := coequalizer.π k₁ k₂
  let d : coequalizer k₁ k₂ ⟶ Y := coequalizer.desc p pullback.condition
  have hcd : c ≫ d = p := coequalizer.π_desc p pullback.condition
  have hd_epi : Epi d := epi_of_epi_fac hcd
  have hd_mono : Mono d := by
    refine ⟨fun {W} u v huv ↦ ?_⟩
    let x₁ : pullback c u ⟶ X := pullback.fst c u
    let q₁ : pullback c u ⟶ W := pullback.snd c u
    have hq₁_epi : Epi q₁ := epi_of_isPullback_of_epi (IsPullback.of_hasPullback c u)
    let x₂ : pullback c (q₁ ≫ v) ⟶ X := pullback.fst c (q₁ ≫ v)
    let q₂ : pullback c (q₁ ≫ v) ⟶ pullback c u := pullback.snd c (q₁ ≫ v)
    have hq₂_epi : Epi q₂ := epi_of_isPullback_of_epi (IsPullback.of_hasPullback c (q₁ ≫ v))
    have hq₁₂_epi : Epi (q₂ ≫ q₁) := epi_comp q₂ q₁
    have hp_eq : (q₂ ≫ x₁) ≫ p = x₂ ≫ p := by
      have h1 : (q₂ ≫ x₁) ≫ p = (q₂ ≫ x₁) ≫ (c ≫ d) := congrArg ((q₂ ≫ x₁) ≫ ·) hcd.symm
      have h2 : x₂ ≫ (c ≫ d) = x₂ ≫ p := congrArg (x₂ ≫ ·) hcd
      calc
        (q₂ ≫ x₁) ≫ p = (q₂ ≫ x₁) ≫ (c ≫ d) := h1
        _ = q₂ ≫ (x₁ ≫ c) ≫ d := by simp only [Category.assoc]
        _ = q₂ ≫ (q₁ ≫ u) ≫ d := by rw [pullback.condition]
        _ = (q₂ ≫ q₁) ≫ (u ≫ d) := by simp only [Category.assoc]
        _ = (q₂ ≫ q₁) ≫ (v ≫ d) := by rw [huv]
        _ = (q₂ ≫ (q₁ ≫ v)) ≫ d := by simp only [Category.assoc]
        _ = (x₂ ≫ c) ≫ d := by rw [← pullback.condition]
        _ = x₂ ≫ (c ≫ d) := Category.assoc _ _ _
        _ = x₂ ≫ p := h2
    let l : pullback c (q₁ ≫ v) ⟶ pullback p p := pullback.lift (q₂ ≫ x₁) x₂ hp_eq
    have hc_eq : (q₂ ≫ x₁) ≫ c = x₂ ≫ c := by
      calc
        (q₂ ≫ x₁) ≫ c = (l ≫ k₁) ≫ c := by simp [l, k₁]
        _ = l ≫ (k₁ ≫ c) := Category.assoc _ _ _
        _ = l ≫ (k₂ ≫ c) := by rw [coequalizer.condition]
        _ = (l ≫ k₂) ≫ c := (Category.assoc _ _ _).symm
        _ = x₂ ≫ c := by simp [l, k₂]
    have huv' : (q₂ ≫ q₁) ≫ u = (q₂ ≫ q₁) ≫ v := by
      calc
        (q₂ ≫ q₁) ≫ u = q₂ ≫ (q₁ ≫ u) := Category.assoc _ _ _
        _ = q₂ ≫ (x₁ ≫ c) := by rw [← pullback.condition]
        _ = (q₂ ≫ x₁) ≫ c := (Category.assoc _ _ _).symm
        _ = x₂ ≫ c := hc_eq
        _ = q₂ ≫ q₁ ≫ v := pullback.condition
        _ = (q₂ ≫ q₁) ≫ v := (Category.assoc _ _ _).symm
    exact (cancel_epi (q₂ ≫ q₁)).mp huv'
  have hd_iso : IsIso d := isIso_of_mono_of_epi d
  exact ⟨⟨RegularEpi.ofArrowIso
    (Arrow.isoMk (f := Arrow.mk c) (Iso.refl X) (asIso d) (by simp [hcd]))
    (IsRegularEpi.getStruct c)⟩⟩

/-- **Regularity of Elementary Topoi**: every Lawvere–Tierney elementary topos `E` is a regular
category (with coequalizers of kernel pairs via Mikkelsen's theorem and pullback stability of
regular epimorphisms via `epi_of_isPullback_of_epi` and `isRegularEpi_of_epi_topos`). -/
theorem regular : Regular E := by
  have _ : HasFiniteColimits E := hasFiniteColimits
  refine
    { hasCoequalizer_of_isKernelPair := fun _ ↦ inferInstance
      regularEpiIsStableUnderBaseChange :=
        { of_isPullback := fun {P X Y Z f g f' g'} sq hg ↦ by
            rw [MorphismProperty.regularEpi_iff] at hg ⊢
            have _ : Epi g := hg.getStruct.epi
            have _ : Epi g' := epi_of_isPullback_of_epi sq
            exact isRegularEpi_of_epi_topos g' } }

/-- Every Lawvere–Tierney elementary topos `E` admits images (`HasImages E`), via the
strong-epi/mono factorizations of `Regular E`. -/
theorem hasImages : HasImages E :=
  have _ : Regular E := regular
  inferInstance

end RegularityOfTopos

section PushoutsAndAdhesivity

variable {E : Type u} [Category.{v} E] [IsElementaryTopos E]

/-- In any elementary topos `E`, every pushout along a monomorphism `f : W ↣ X` preserves
monomorphisms: `i : Y ⟶ Z` is a monomorphism. -/
theorem mono_of_isPushout_of_mono_left {W X Y Z : E}
    {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    [Mono f] (hpo : IsPushout f g h i) : Mono i := by
  let P := partialMapClassifier Y
  let e : X ⟶ P.obj := P.extend f g
  have hsq : f ≫ e = g ≫ P.eta := (P.isPullback f g).w.symm
  let desc : Z ⟶ P.obj := hpo.desc e P.eta hsq
  have hi_desc : i ≫ desc = P.eta := hpo.inr_desc e P.eta hsq
  exact mono_of_mono_fac hi_desc

/-- Symmetric form: in any elementary topos `E`, a pushout along a monomorphism on the right
produces a monomorphism on the left. -/
theorem mono_of_isPushout_of_mono_right {W X Y Z : E}
    {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    [Mono g] (hpo : IsPushout f g h i) : Mono h :=
  mono_of_isPushout_of_mono_left hpo.flip

/-- In any elementary topos `E`, every pushout along a monomorphism `f : W ↣ X` is also a pullback
square. -/
theorem isPullback_of_isPushout_of_mono_left {W X Y Z : E}
    {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    [Mono f] (hpo : IsPushout f g h i) : IsPullback f g h i := by
  let P := partialMapClassifier Y
  let e : X ⟶ P.obj := P.extend f g
  have hpb : IsPullback f g e P.eta := (P.isPullback f g).flip
  let desc : Z ⟶ P.obj := hpo.desc e P.eta hpb.w
  have hh_desc : h ≫ desc = e := hpo.inl_desc e P.eta hpb.w
  have hi_desc : i ≫ desc = P.eta := hpo.inr_desc e P.eta hpb.w
  have _ : Mono i := mono_of_isPushout_of_mono_left hpo
  refine IsPullback.of_isLimit' ⟨hpo.w⟩ ?_
  refine PullbackCone.IsLimit.mk _
    (fun s ↦ hpb.lift s.fst s.snd (by
      rw [← hh_desc, ← hi_desc, ← Category.assoc, s.condition, Category.assoc]))
    (fun s ↦ hpb.lift_fst _ _ _)
    (fun s ↦ hpb.lift_snd _ _ _)
    (fun s m hm1 _ ↦ (cancel_mono f).mp (hm1.trans (hpb.lift_fst _ _ _).symm))

/-- Symmetric form: a pushout along a monomorphism on the right is a pullback square. -/
theorem isPullback_of_isPushout_of_mono_right {W X Y Z : E}
    {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    [Mono g] (hpo : IsPushout f g h i) : IsPullback f g h i :=
  (isPullback_of_isPushout_of_mono_left hpo.flip).flip

/-- **Bourn Isomorphism Reflection for Monomorphisms in Elementary Topoi**:
given monomorphisms `p : B ↣ X` and `p' : B ↣ Y` and a morphism `v : Y ⟶ X` with `p' ≫ v = p`,
if the induced morphism `vp : P₂ ⟶ P₁` between their pushouts along an arbitrary morphism
`g : B ⟶ E₀` is an isomorphism, then `v : Y ⟶ X` is an isomorphism.

This directly establishes `IsBournProtomodular Eᵒᵖ` for every elementary topos `E`. -/
private lemma isIso_of_mono_pushout_iso
    {B E₀ X Y P₁ P₂ : E}
    {p : B ⟶ X} {p' : B ⟶ Y} {g : B ⟶ E₀} {v : Y ⟶ X}
    {i₁ : X ⟶ P₁} {j₁ : E₀ ⟶ P₁} {i₂ : Y ⟶ P₂} {j₂ : E₀ ⟶ P₂} {vp : P₂ ⟶ P₁}
    [Mono p] [Mono p'] [IsIso vp]
    (hpv : p' ≫ v = p) (hvi : v ≫ i₁ = i₂ ≫ vp) (hj : j₂ ≫ vp = j₁)
    (hpo₁ : IsPushout p g i₁ j₁) (hpo₂ : IsPushout p' g i₂ j₂) :
    IsIso v := by
  let 𝒞 : Classifier E := HasSubobjectClassifier.exists_classifier.some
  -- Part A: `Epi v` via subobject classification of `equalizer u₁ u₂`
  have hv_epi : Epi v := by
    refine ⟨fun {W} u₁ u₂ hu ↦ ?_⟩
    let m : equalizer u₁ u₂ ⟶ X := equalizer.ι u₁ u₂
    let v' : Y ⟶ equalizer u₁ u₂ := equalizer.lift v hu
    have hv'm : v' ≫ m = v := equalizer.lift_ι v hu
    have hp_chi : p ≫ 𝒞.χ m = g ≫ 𝒞.trueConst E₀ := by
      have hp_fac : ∃ l : B ⟶ equalizer u₁ u₂, l ≫ m = p :=
        ⟨p' ≫ v', by rw [Category.assoc, hv'm, hpv]⟩
      rw [(exists_comp_mk_iff 𝒞 p m).mp hp_fac, 𝒞.comp_trueConst]
    let ψ : P₁ ⟶ 𝒞.Ω := hpo₁.desc (𝒞.χ m) (𝒞.trueConst E₀) hp_chi
    have hi₁ψ : i₁ ≫ ψ = 𝒞.χ m := hpo₁.inl_desc _ _ hp_chi
    have hj₁ψ : j₁ ≫ ψ = 𝒞.trueConst E₀ := hpo₁.inr_desc _ _ hp_chi
    have hvpψ : vp ≫ ψ = 𝒞.trueConst P₂ := by
      apply hpo₂.hom_ext
      · rw [← Category.assoc, ← hvi, Category.assoc, hi₁ψ, 𝒞.comp_trueConst]
        exact (exists_comp_mk_iff 𝒞 v m).mp ⟨v', hv'm⟩
      · rw [← Category.assoc, hj, hj₁ψ, 𝒞.comp_trueConst]
    have hψ : ψ = 𝒞.trueConst P₁ := by
      have h := congrArg (inv vp ≫ ·) hvpψ
      simpa [Category.assoc, 𝒞.comp_trueConst] using h
    have hm_chi : 𝒞.χ m = 𝒞.trueConst X := by
      rw [← hi₁ψ, hψ, 𝒞.comp_trueConst]
    have _ : IsIso m := (isIso_iff_chi_eq_trueConst 𝒞 m).mpr hm_chi
    exact (cancel_epi m).mp (equalizer.condition u₁ u₂)
  -- Part B: `Mono v` via the equivalence relation `y' = y ∨ (y ∈ B ∧ y' ∈ B)` on `Y`
  have hv_mono : Mono v := by
    let PY : PowerObject Y := PowerObject.of Y
    let χB : Y ⟶ 𝒞.Ω := 𝒞.χ p'
    let Φ : Limits.prod Y Y ⟶ 𝒞.Ω :=
      disjΩ 𝒞 (𝒞.eqPred Y) (conjPred 𝒞 (Limits.prod.fst ≫ χB) (Limits.prod.snd ≫ χB))
    let S : Y ⟶ PY.obj := relTranspose 𝒞 PY Φ
    let nameB : ⊤_ E ⟶ PY.obj := relTranspose 𝒞 PY (Limits.prod.fst ≫ χB)
    have hp'S : p' ≫ S = terminal.from B ≫ nameB := by
      apply powerObject_hom_ext_pred 𝒞 PY
      have hL : Limits.prod.map (𝟙 Y) (p' ≫ S) ≫ memPred 𝒞 PY =
          Limits.prod.map (𝟙 Y) p' ≫ Φ := by
        apply pred_eq_of_elem 𝒞
        intro T x
        let y := x ≫ Limits.prod.fst
        let b := x ≫ Limits.prod.snd
        have hx1 : x ≫ Limits.prod.map (𝟙 Y) (p' ≫ S) = Limits.prod.lift y ((b ≫ p') ≫ S) := by
          apply Limits.prod.hom_ext <;> simp [y, b]
        have hx2 : x ≫ Limits.prod.map (𝟙 Y) p' = Limits.prod.lift y (b ≫ p') := by
          apply Limits.prod.hom_ext <;> simp [y, b]
        rw [← Category.assoc, hx1, lift_relTranspose_memPred_eq_trueConst_iff,
          ← Category.assoc, hx2]
      have hR : Limits.prod.map (𝟙 Y) (terminal.from B ≫ nameB) ≫ memPred 𝒞 PY =
          Limits.prod.fst ≫ χB := by
        apply pred_eq_of_elem 𝒞
        intro T x
        let y := x ≫ Limits.prod.fst
        let b := x ≫ Limits.prod.snd
        have hx1 : x ≫ Limits.prod.map (𝟙 Y) (terminal.from B ≫ nameB) =
            Limits.prod.lift y ((b ≫ terminal.from B) ≫ nameB) := by
          apply Limits.prod.hom_ext <;> simp [y, b]
        rw [← Category.assoc, hx1, lift_relTranspose_memPred_eq_trueConst_iff,
          ← Category.assoc, Limits.prod.lift_fst]
        simp [y]
      rw [hL, hR]
      apply (𝒞.predEquiv (Limits.prod Y B)).injective
      dsimp only [Φ]
      rw [comp_disjΩ, comp_conjPred]
      have h1 : Limits.prod.map (𝟙 Y) p' ≫ Limits.prod.fst ≫ χB = Limits.prod.fst ≫ χB := by
        simp
      have h2 : Limits.prod.map (𝟙 Y) p' ≫ Limits.prod.snd ≫ χB =
          𝒞.trueConst (Limits.prod Y B) := by
        rw [Limits.prod.map_snd_assoc]
        have hp'chi : p' ≫ χB = 𝒞.trueConst B :=
          (exists_comp_mk_iff 𝒞 p' p').mp ⟨𝟙 B, Category.id_comp p'⟩
        rw [hp'chi, 𝒞.comp_trueConst]
      rw [h1, h2]
      have hconj : conjPred 𝒞 (Limits.prod.fst ≫ χB) (𝒞.trueConst (Limits.prod Y B)) =
          Limits.prod.fst ≫ χB := 𝒞.conjHom_trueConst _
      rw [hconj]
      refine le_antisymm ?_ (le_disjΩ_right 𝒞 _ _)
      refine disjΩ_le 𝒞 ?_ le_rfl
      rw [← impPred_eq_trueConst_iff, impPred_eq_trueConst_iff_elem]
      intro T x hx
      have heq_xy : x ≫ Limits.prod.fst = (x ≫ Limits.prod.snd) ≫ p' := by
        have hcomp : x ≫ Limits.prod.map (𝟙 Y) p' =
            Limits.prod.lift (x ≫ Limits.prod.fst) ((x ≫ Limits.prod.snd) ≫ p') := by
          apply Limits.prod.hom_ext <;> simp
        rw [← Category.assoc, hcomp] at hx
        exact (𝒞.prod_lift_eqPred_eq_trueConst_iff _ _).mp hx
      rw [← Category.assoc]
      exact (exists_comp_mk_iff 𝒞 (x ≫ Limits.prod.fst) p').mp ⟨x ≫ Limits.prod.snd, heq_xy.symm⟩
    have hp'g : p' ≫ S = g ≫ (terminal.from E₀ ≫ nameB) := by
      rw [hp'S, ← Category.assoc, Subsingleton.elim (g ≫ terminal.from E₀) (terminal.from B)]
    let d : P₂ ⟶ PY.obj := hpo₂.desc S (terminal.from E₀ ≫ nameB) hp'g
    have hS_fac : v ≫ (i₁ ≫ inv vp ≫ d) = S := by
      calc
        v ≫ (i₁ ≫ inv vp ≫ d) = (v ≫ i₁) ≫ inv vp ≫ d := (Category.assoc _ _ _).symm
        _ = (i₂ ≫ vp) ≫ inv vp ≫ d := by rw [hvi]
        _ = i₂ ≫ (vp ≫ inv vp) ≫ d := by simp only [Category.assoc]
        _ = i₂ ≫ d := by simp
        _ = S := hpo₂.inl_desc _ _ hp'g
    refine ⟨fun {T} a b hab ↦ ?_⟩
    have hSa_Sb : a ≫ S = b ≫ S := by
      rw [← hS_fac, ← Category.assoc, hab, Category.assoc]
    have haa_Φ : Limits.prod.lift a a ≫ Φ = 𝒞.trueConst T := by
      apply (𝒞.predEquiv T).injective
      rw [𝒞.predEquiv_trueConst]
      refine top_unique ?_
      dsimp only [Φ]
      rw [comp_disjΩ, eqPred_lift_self, ← 𝒞.predEquiv_trueConst T]
      exact le_disjΩ_left 𝒞 _ _
    have hmem_a : Limits.prod.lift a (a ≫ S) ≫ memPred 𝒞 PY = 𝒞.trueConst T :=
      (lift_relTranspose_memPred_eq_trueConst_iff 𝒞 PY Φ a a).mpr haa_Φ
    rw [hSa_Sb] at hmem_a
    have hab_Φ : Limits.prod.lift a b ≫ Φ = 𝒞.trueConst T :=
      (lift_relTranspose_memPred_eq_trueConst_iff 𝒞 PY Φ a b).mp hmem_a
    dsimp only [Φ] at hab_Φ
    rw [comp_disjΩ, comp_conjPred] at hab_Φ
    have h_conj_le :
        𝒞.predEquiv T (conjPred 𝒞 (Limits.prod.lift a b ≫ Limits.prod.fst ≫ χB)
            (Limits.prod.lift a b ≫ Limits.prod.snd ≫ χB)) ≤
          𝒞.predEquiv T (Limits.prod.lift a b ≫ 𝒞.eqPred Y) := by
      rw [← impPred_eq_trueConst_iff, impPred_eq_trueConst_iff_elem]
      intro T' t ht
      rw [comp_conjPred, conjPred_eq_trueConst_iff] at ht
      have hta : (t ≫ a) ≫ χB = 𝒞.trueConst T' := by simpa [← Category.assoc] using ht.1
      have htb : (t ≫ b) ≫ χB = 𝒞.trueConst T' := by simpa [← Category.assoc] using ht.2
      obtain ⟨a₀, ha₀⟩ := (exists_comp_mk_iff 𝒞 (t ≫ a) p').mpr hta
      obtain ⟨b₀, hb₀⟩ := (exists_comp_mk_iff 𝒞 (t ≫ b) p').mpr htb
      have ha₀b₀ : a₀ = b₀ := by
        apply (cancel_mono p).mp
        calc
          a₀ ≫ p = (a₀ ≫ p') ≫ v := by rw [← hpv, Category.assoc]
          _ = t ≫ a ≫ v := by rw [ha₀, Category.assoc]
          _ = t ≫ b ≫ v := by rw [hab]
          _ = (b₀ ≫ p') ≫ v := by rw [← Category.assoc, hb₀]
          _ = b₀ ≫ p := by rw [Category.assoc, hpv]
      have htab : t ≫ a = t ≫ b := by rw [← ha₀, ha₀b₀, hb₀]
      have hcomp : t ≫ Limits.prod.lift a b = Limits.prod.lift (t ≫ a) (t ≫ b) := by
        apply Limits.prod.hom_ext <;> simp
      rw [← Category.assoc, hcomp, htab]
      exact eqPred_lift_self 𝒞 (t ≫ b)
    have hle_eq : 𝒞.predEquiv T (𝒞.trueConst T) ≤
        𝒞.predEquiv T (Limits.prod.lift a b ≫ 𝒞.eqPred Y) := by
      rw [← hab_Φ]
      exact disjΩ_le 𝒞 le_rfl h_conj_le
    have htop_eq : 𝒞.predEquiv T (Limits.prod.lift a b ≫ 𝒞.eqPred Y) =
        𝒞.predEquiv T (𝒞.trueConst T) := by
      rw [𝒞.predEquiv_trueConst] at hle_eq ⊢
      exact top_unique hle_eq
    exact (𝒞.prod_lift_eqPred_eq_trueConst_iff a b).mp ((𝒞.predEquiv T).injective htop_eq)
  exact isIso_of_mono_of_epi v

end PushoutsAndAdhesivity

section DualElementaryTopos

variable {E : Type u} [Category.{v} E] [IsElementaryTopos E]

/-- **Regularity of `Eᵒᵖ` for every Elementary Topos** (`arXiv:2405.11038`, Section 3, line 219):
for every Lawvere–Tierney elementary topos `E`, the opposite category `Eᵒᵖ` is regular. -/
theorem regularOp : Regular Eᵒᵖ := by
  have _ : HasFiniteColimits E := hasFiniteColimits
  refine
    { hasCoequalizer_of_isKernelPair := fun _ ↦ inferInstance
      regularEpiIsStableUnderBaseChange :=
        { of_isPullback := fun {P A B S f g f' g'} sq hg ↦ by
            rw [MorphismProperty.regularEpi_iff] at hg ⊢
            have hg_mono : Mono g.unop := (Adhesive.isRegularEpi_unop_iff_mono g).mp hg
            have hpo : IsPushout f.unop g.unop g'.unop f'.unop := sq.unop
            have hg'_mono : Mono g'.unop := mono_of_isPushout_of_mono_right hpo
            exact (Adhesive.isRegularEpi_unop_iff_mono g').mpr hg'_mono } }

/-- **Bourn Protomodularity of `Eᵒᵖ` for every Elementary Topos** (`arXiv:2405.11038`, Section 3,
line 219): for every Lawvere–Tierney elementary topos `E`, the opposite category `Eᵒᵖ` has
pullbacks (dual to pushouts in `E`) and is Bourn-protomodular. -/
theorem isBournProtomodularOp :
    @IsBournProtomodular Eᵒᵖ _
      (have _ : HasFiniteColimits E := hasFiniteColimits; inferInstance) := by
  have _ : HasFiniteColimits E := hasFiniteColimits
  rw [isBournProtomodular_iff]
  intro E' B' f
  refine ⟨fun {P Q} u hu ↦ ?_⟩
  let B : E := B'.unop
  let E₀ : E := E'.unop
  let g : B ⟶ E₀ := f.unop
  let X : E := P.obj.unop
  let Y : E := Q.obj.unop
  let p : B ⟶ X := P.p.unop
  let s : X ⟶ B := P.s.unop
  let p' : B ⟶ Y := Q.p.unop
  let s' : Y ⟶ B := Q.s.unop
  let v : Y ⟶ X := u.hom.unop
  have hp_sec : p ≫ s = 𝟙 B := by
    have h := congrArg Quiver.Hom.unop P.sec
    simp [p, s, B, ← unop_comp] at h ⊢
  have hp'_sec : p' ≫ s' = 𝟙 B := by
    have h := congrArg Quiver.Hom.unop Q.sec
    simp [p', s', B, ← unop_comp] at h ⊢
  have _ : IsSplitMono p := IsSplitMono.mk' ⟨s, hp_sec⟩
  have _ : IsSplitMono p' := IsSplitMono.mk' ⟨s', hp'_sec⟩
  have hpv : p' ≫ v = p := by
    have h := congrArg Quiver.Hom.unop u.w_p
    simp [p', v, p, ← unop_comp] at h ⊢
  let P₁_op : Eᵒᵖ := Limits.pullback P.p f
  let P₂_op : Eᵒᵖ := Limits.pullback Q.p f
  let P₁ : E := P₁_op.unop
  let P₂ : E := P₂_op.unop
  let i₁ : X ⟶ P₁ := (Limits.pullback.fst P.p f).unop
  let j₁ : E₀ ⟶ P₁ := (Limits.pullback.snd P.p f).unop
  let i₂ : Y ⟶ P₂ := (Limits.pullback.fst Q.p f).unop
  let j₂ : E₀ ⟶ P₂ := (Limits.pullback.snd Q.p f).unop
  have hpo₁ : IsPushout p g i₁ j₁ := (IsPullback.of_hasPullback P.p f).unop.flip
  have hpo₂ : IsPushout p' g i₂ j₂ := (IsPullback.of_hasPullback Q.p f).unop.flip
  let uPb : P₁_op ⟶ P₂_op := ((PtCat.pullback f).map u).hom
  have huPb_iso : IsIso uPb := (PtCat.isIso_iff_isIso_hom _).mp hu
  let vp : P₂ ⟶ P₁ := uPb.unop
  have hvp_iso : IsIso vp := inferInstanceAs (IsIso uPb.unop)
  have hvi : v ≫ i₁ = i₂ ≫ vp := by
    have h1 : uPb ≫ Limits.pullback.fst Q.p f = Limits.pullback.fst P.p f ≫ u.hom := by
      dsimp only [uPb]
      rw [PtCat.pullback_map_hom]
      exact Limits.pullback.lift_fst _ _ _
    simpa [vp, i₁, i₂, v, ← unop_comp] using (congrArg Quiver.Hom.unop h1).symm
  have hj : j₂ ≫ vp = j₁ := by
    have h2 : uPb ≫ Limits.pullback.snd Q.p f = Limits.pullback.snd P.p f := by
      dsimp only [uPb]
      rw [PtCat.pullback_map_hom]
      exact Limits.pullback.lift_snd _ _ _
    simpa [vp, j₁, j₂, ← unop_comp] using congrArg Quiver.Hom.unop h2
  have hv_iso : IsIso v := isIso_of_mono_pushout_iso hpv hvi hj hpo₁ hpo₂
  have hu_hom_iso : IsIso u.hom := by
    have : IsIso v.op := inferInstance
    simpa [v] using this
  exact PtCat.isIso_of_isIso_hom u

/-- **Zero Subcategory of `Eᵒᵖ` for every Elementary Topos** (`arXiv:2405.11038`, Section 3,
line 219): `regularQuotientsOfInitial Eᵒᵖ` is the unique replete zero subcategory of `Eᵒᵖ`, and its
objects are precisely `{ Z ∈ Eᵒᵖ | ∃ m : Z.unop ⟶ ⊤_ E, Mono m }`. -/
theorem isZeroSubcategoryOp : IsZeroSubcategory (regularQuotientsOfInitial Eᵒᵖ) :=
  have _ : Regular Eᵒᵖ := regularOp
  isZeroSubcategory_regularQuotientsOfInitial

/-- Characterization of `regularQuotientsOfInitial Eᵒᵖ` for every elementary topos `E`:
$$\mathcal{Z} = \{ Z \in \mathcal{E}^{\mathrm{op}} \mid \exists\, Z \rightarrowtail 1 \text{ in }
\mathcal{E} \}.$$ -/
theorem mem_regularQuotientsOfInitial_op_iff (Z : Eᵒᵖ) :
    regularQuotientsOfInitial Eᵒᵖ Z ↔ ∃ m : Z.unop ⟶ ⊤_ E, Mono m :=
  Papers.arxiv_2405_11038.mem_regularQuotientsOfInitial_op_iff Z

/-- In `Eᵒᵖ` for any elementary topos `E`, the unique morphism `0 ⟶ 1` is a regular epimorphism. -/
theorem isRegularEpi_initial_to_terminal_op :
    IsRegularEpi
      (initial.to (@terminal Eᵒᵖ _ (@hasTerminal_op_of_hasInitial E _ hasInitial))) := by
  have _ : HasInitial E := hasInitial
  have _ : InitialMonoClass E := initialMonoClass
  exact Papers.arxiv_2405_11038.isRegularEpi_initial_to_terminal_op

/-- Bridge lemma: in any elementary topos `E`, the zero part of `op A` in `Eᵒᵖ` un-ops to an object
isomorphic to `image (terminal.from A)` over `⊤_ E`. -/
private lemma zeroPart_op_iso_image (A : E) :
    have _ : IsZeroSubcategory (regularQuotientsOfInitial Eᵒᵖ) := isZeroSubcategoryOp
    have _ : HasImages E := hasImages
    ∃ i : ((zeroFunctor (regularQuotientsOfInitial Eᵒᵖ)).obj (op A)).unop ≅
        image (terminal.from A),
      i.hom ≫ image.ι (terminal.from A) =
        terminal.from ((zeroFunctor (regularQuotientsOfInitial Eᵒᵖ)).obj (op A)).unop := by
  have _ : Regular E := regular
  have _ : Regular Eᵒᵖ := regularOp
  have _ : IsZeroSubcategory (regularQuotientsOfInitial Eᵒᵖ) := isZeroSubcategoryOp
  have _ : HasImages E := hasImages
  let Z0 : ObjectProperty Eᵒᵖ := regularQuotientsOfInitial Eᵒᵖ
  let ZA : E := ((zeroFunctor Z0).obj (op A)).unop
  let εA_op : (zeroFunctor Z0).obj (op A) ⟶ op A := (zeroCounit Z0).app (op A)
  have hmono_ε : Mono εA_op := mono_zeroCounit_app Z0 (op A)
  let q : A ⟶ ZA := εA_op.unop
  have hepi_q : Epi q := inferInstanceAs (Epi εA_op.unop)
  have hreg_q : IsRegularEpi q := isRegularEpi_of_epi_topos q
  have hstrong_q : StrongEpi q := inferInstance
  have hZA_mem : regularQuotientsOfInitial Eᵒᵖ ((zeroFunctor Z0).obj (op A)) :=
    zeroFunctor_obj_mem Z0 (op A)
  have hmono_ZA : Mono (terminal.from ZA) :=
    (mem_regularQuotientsOfInitial_op_iff_mono_terminal_from _).mp hZA_mem
  have hfac : q ≫ terminal.from ZA = terminal.from A := Subsingleton.elim _ _
  let F : StrongEpiMonoFactorisation (terminal.from A) :=
    { I := ZA
      m := terminal.from ZA
      e := q
      fac := hfac }
  let iso : ZA ≅ image (terminal.from A) := IsImage.isoExt F.toMonoIsImage (Image.isImage _)
  exact ⟨iso, IsImage.isoExt_hom_m F.toMonoIsImage (Image.isImage _)⟩

/-- **Unconditional Truth-Value Characterization of Zero Parts in `Eᵒᵖ`** (`arXiv:2405.11038`,
Section 3, line 219): in **every** elementary topos `E`, two objects `op A` and `op B` of `Eᵒᵖ`
have isomorphic zero parts if and only if `A` and `B` determine the same truth-value subobject
`truthValueSubobject A = truthValueSubobject B` in `Subobject (⊤_ E)`. -/
theorem nonempty_zeroPart_op_iso_iff_truthValueSubobject (A B : E) :
    Nonempty ((@zeroFunctor Eᵒᵖ _ (regularQuotientsOfInitial Eᵒᵖ)
        isZeroSubcategoryOp).obj (op A) ≅
      (@zeroFunctor Eᵒᵖ _ (regularQuotientsOfInitial Eᵒᵖ)
        isZeroSubcategoryOp).obj (op B)) ↔
      @truthValueSubobject E _ _ hasImages A = @truthValueSubobject E _ _ hasImages B := by
  have _ : Regular Eᵒᵖ := regularOp
  have _ : IsZeroSubcategory (regularQuotientsOfInitial Eᵒᵖ) := isZeroSubcategoryOp
  have _ : HasImages E := hasImages
  obtain ⟨iA, _⟩ := zeroPart_op_iso_image A
  obtain ⟨iB, _⟩ := zeroPart_op_iso_image B
  rw [truthValueSubobject_def, truthValueSubobject_def]
  constructor
  · rintro ⟨e⟩
    let isoImg : image (terminal.from A) ≅ image (terminal.from B) :=
      iA.symm ≪≫ e.unop.symm ≪≫ iB
    exact Subobject.mk_eq_mk_of_comm (image.ι (terminal.from A)) (image.ι (terminal.from B))
      isoImg (Subsingleton.elim _ _)
  · intro heq
    let isoImg : image (terminal.from A) ≅ image (terminal.from B) :=
      Subobject.isoOfMkEqMk (image.ι (terminal.from A)) (image.ι (terminal.from B)) heq
    exact ⟨(iA ≪≫ isoImg ≪≫ iB.symm).op.symm⟩

/-- **Unconditional Classifier-Morphism Truth-Value Characterization** (`arXiv:2405.11038`,
Section 3, line 219): in **every** elementary topos `E`, two objects `op A` and `op B` of `Eᵒᵖ`
have isomorphic zero parts if and only if `A` and `B` determine the same classifying truth-value
morphism `truthValueHom A = truthValueHom B : ⊤_ E ⟶ Ω E`. -/
theorem nonempty_zeroPart_op_iso_iff_truthValueHom (A B : E) :
    Nonempty ((@zeroFunctor Eᵒᵖ _ (regularQuotientsOfInitial Eᵒᵖ)
        isZeroSubcategoryOp).obj (op A) ≅
      (@zeroFunctor Eᵒᵖ _ (regularQuotientsOfInitial Eᵒᵖ)
        isZeroSubcategoryOp).obj (op B)) ↔
      @truthValueHom E _ _ hasImages _ A = @truthValueHom E _ _ hasImages _ B := by
  have _ : IsZeroSubcategory (regularQuotientsOfInitial Eᵒᵖ) := isZeroSubcategoryOp
  have _ : HasImages E := hasImages
  have h1 := nonempty_zeroPart_op_iso_iff_truthValueSubobject A B
  rw [h1, truthValueSubobject_eq_iff_truthValueHom_eq]

end DualElementaryTopos

end Papers.arxiv_2405_11038.ElementaryToposDual
