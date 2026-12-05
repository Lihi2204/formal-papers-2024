module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Castelnovo, Marino Miculan, "On The
   Axioms Of $\mathcal{M},\mathcal{N}$-Adhesive Categories", arXiv:2401.12638,
   https://arxiv.org/abs/2401.12638, DOI: https://doi.org/10.46298/lmcs-21(1:22)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Comma.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Pi.Basic
public import Papers.arxiv_2401_12638.Defs

import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Limits.VanKampen
import Mathlib.CategoryTheory.Types.Monomorphisms

/-!
# Categorical Closure Constructions and Relation to $\mathcal{M}$-Adhesivity

This module formalizes Subsection 2.2 (closure under products, functor categories, full
subcategories, and comma categories, including the Erratum #1 counterexample and sharp repair) and
Subsection 2.3 (comparison with $\mathcal{M}$-adhesivity and quasiadhesivity) of
`arXiv:2401.12638` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_12638.piMorphismProperty`, `isMNAdhesive_pi`: product categories.
- `Papers.arxiv_2401_12638.isMNAdhesive_functor`,
  `Papers.arxiv_2401_12638.isMNAdhesive_fullSubcategory`: functors and full subcategories.
- `Papers.arxiv_2401_12638.commaMorphismProperty`, `isMNAdhesive_comma`,
  `isMNAdhesive_comma_repaired`, `not_lemma_comma_literal`: comma categories and Erratum #1.
- `Papers.arxiv_2401_12638.hasOfPostcompProperty_monomorphisms_of_isStableSystemOfMonos`,
  `mem_of_comp_mono`, `IsMAdhesive.isStableUnderCobaseChange`, `adhesive_iff_isMAdhesive`,
  `isMAdhesive_regularMono_iff`, `isMAdhesive_iff_isMNAdhesive_top`,
  `adhesive_iff_isMNAdhesive`, `quasiAdhesive_iff_isMNAdhesive`: comparison with
  $\mathcal{M}$-adhesivity, adhesivity, and quasiadhesivity.

## Source correspondence

- `\label{cor:varie1}` (`main.tex:490-496`): `piMorphismProperty`, `isMNAdhesive_pi`
- `\label{cor:varie2}` (`main.tex:497-503`): `isMNAdhesive_functor`
- `\label{cor:varie3}` (`main.tex:506-507`): `isMNAdhesive_fullSubcategory`
- `\label{comma}` (`main.tex:509-516`): `commaMorphismProperty`, `not_lemma_comma_literal`,
  `isMNAdhesive_comma`, `isMNAdhesive_comma_repaired`
- `\label{lem:deco}` (`main.tex:564-565`): `mem_of_comp_mono`
- `\label{prop:po}` (`main.tex:588-590`): `IsMAdhesive.isStableUnderCobaseChange`
- `\label{ex:ad}` (`main.tex:595-596`): `adhesive_iff_isMAdhesive`
- `\label{prop:qad}` (`main.tex:600-606`): `isMAdhesive_regularMono_iff`
- `\label{lem:mad}` (`main.tex:623-629`):
  `isMAdhesive_iff_isMNAdhesive_top_of_isStableUnderCobaseChange`
- `\label{cor:mad}` (`main.tex:642-648`): `isMAdhesive_iff_isMNAdhesive_top`
- `\label{cor:equi}` (`main.tex:651-653`):
  `adhesive_iff_isMNAdhesive`, `quasiAdhesive_iff_isMNAdhesive`

## Formalization Notes

- Lemma `\label{comma}` (`main.tex:509-516`): literal hypothesis requires `L` to preserve only
  $\mathcal{M},\mathcal{N}$-pushouts, which is insufficient for `M ↓ M'` pushout stability; see
  `not_lemma_comma_literal` and the sharp repairs `isMNAdhesive_comma` /
  `isMNAdhesive_comma_repaired`.
-/

public section

universe w v₁ v₂ v₃ v u₁ u₂ u₃ u

namespace Papers.arxiv_2401_12638

open CategoryTheory CategoryTheory.Limits

/-! ### 1. Closure under Products, Functor Categories, and Full Subcategories -/

section ProductCategory

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]

/-- Given morphism properties `M i` on categories `C i`, `piMorphismProperty M` is the
componentwise morphism property on the product category `∀ i, C i`. -/
def piMorphismProperty (M : ∀ i, MorphismProperty (C i)) : MorphismProperty (∀ i, C i) :=
  MorphismProperty.pi M

lemma piMorphismProperty_def (M : ∀ i, MorphismProperty (C i)) :
    piMorphismProperty M = MorphismProperty.pi M := by rfl

@[simp]
theorem mem_piMorphismProperty_iff {M : ∀ i, MorphismProperty (C i)}
    {X Y : ∀ i, C i} {f : X ⟶ Y} :
    piMorphismProperty M f ↔ ∀ i, M i (f i) := by rfl

private def piPatchObj [DecidableEq I] {C : I → Type u} (X : ∀ j, C j) (i : I) (P₀ : C i) (j : I) :
    C j := if hj : j = i then hj ▸ P₀ else X j

private lemma piPatchObj_self [DecidableEq I] {C : I → Type u} (X : ∀ j, C j) (i : I) (P₀ : C i) :
    piPatchObj X i P₀ i = P₀ := by simp [piPatchObj]

private def piPatchOut [DecidableEq I] {X Y : ∀ j, C j} (f : X ⟶ Y) (i : I)
    {P₀ : C i} (g₀ : P₀ ⟶ Y i) : piPatchObj X i P₀ ⟶ Y := fun j ↦
  if hj : j = i then by subst hj; exact eqToHom (piPatchObj_self X j P₀) ≫ g₀
  else eqToHom (by simp [piPatchObj, hj]) ≫ f j

private lemma piPatchOut_self [DecidableEq I] {X Y : ∀ j, C j} (f : X ⟶ Y) (i : I)
    {P₀ : C i} (g₀ : P₀ ⟶ Y i) :
    piPatchOut f i g₀ i = eqToHom (piPatchObj_self X i P₀) ≫ g₀ := by simp [piPatchOut]

private def piPatchIn [DecidableEq I] {X Y : ∀ j, C j} (f : X ⟶ Y) (i : I)
    {P₀ : C i} (g₀ : X i ⟶ P₀) : X ⟶ piPatchObj Y i P₀ := fun j ↦
  if hj : j = i then by subst hj; exact g₀ ≫ eqToHom (piPatchObj_self Y j P₀).symm
  else f j ≫ eqToHom (by simp [piPatchObj, hj])

private lemma piPatchIn_self [DecidableEq I] {X Y : ∀ j, C j} (f : X ⟶ Y) (i : I)
    {P₀ : C i} (g₀ : X i ⟶ P₀) :
    piPatchIn f i g₀ i = g₀ ≫ eqToHom (piPatchObj_self Y i P₀).symm := by simp [piPatchIn]

private lemma pi_mono_iff {X Y : ∀ i, C i} (f : X ⟶ Y) : Mono f ↔ ∀ i, Mono (f i) := by
  classical
  refine ⟨fun hf i ↦ ⟨fun {Z₀} a₀ b₀ h ↦ ?_⟩,
    fun hf ↦ ⟨fun a b hab ↦ funext fun i ↦ (hf i).right_cancellation _ _ (congr_fun hab i)⟩⟩
  have hab : piPatchOut (𝟙 X) i a₀ ≫ f = piPatchOut (𝟙 X) i b₀ ≫ f := by
    ext j; by_cases hj : j = i
    · subst hj; simp [piPatchOut_self, h]
    · simp [piPatchOut, hj]
  exact (cancel_epi (eqToHom (piPatchObj_self X i Z₀))).mp
    (by simpa [piPatchOut_self] using congr_fun (hf.right_cancellation _ _ hab) i)

private lemma pi_isIso_iff {X Y : ∀ i, C i} (f : X ⟶ Y) : IsIso f ↔ ∀ i, IsIso (f i) := by
  refine ⟨fun _ i ↦ inferInstanceAs (IsIso ((Pi.eval C i).map f)), fun h ↦ ?_⟩
  let e : X ≅ Y := Pi.isoMk fun i ↦ asIso (f i)
  rw [show f = e.hom by ext i; rfl]; exact e.isIso_hom

private lemma pi_isPullback_iff {A B C₀ D : ∀ i, C i}
    {f : A ⟶ B} {g : A ⟶ C₀} {h : B ⟶ D} {k : C₀ ⟶ D} :
    IsPullback f g h k ↔ ∀ i, IsPullback (f i) (g i) (h i) (k i) := by
  classical
  refine ⟨fun H i ↦ ?_, fun H ↦ ⟨⟨funext fun i ↦ (H i).w⟩, ⟨PullbackCone.IsLimit.mk
    (funext fun i ↦ (H i).w) (fun s i ↦ (H i).lift (s.fst i) (s.snd i) (congr_fun s.condition i))
    (fun _ ↦ funext fun i ↦ (H i).lift_fst _ _ _) (fun _ ↦ funext fun i ↦ (H i).lift_snd _ _ _)
    (fun s m hm1 hm2 ↦ funext fun i ↦
      (H i).hom_ext ((congr_fun hm1 i).trans ((H i).lift_fst _ _ _).symm)
        ((congr_fun hm2 i).trans ((H i).lift_snd _ _ _).symm))⟩⟩⟩
  have hcond (s : PullbackCone (h i) (k i)) :
      piPatchOut f i s.fst ≫ h = piPatchOut g i s.snd ≫ k := by
    ext j; by_cases hj : j = i
    · subst hj; simp [piPatchOut_self, s.condition]
    · simp only [Pi.comp_apply, piPatchOut, dite_eq_right (fun h ↦ absurd h hj), Category.assoc]
      exact congrArg (eqToHom _ ≫ ·) (congr_fun H.w j)
  let lift (s : PullbackCone (h i) (k i)) : s.pt ⟶ A i :=
    eqToHom (piPatchObj_self A i s.pt).symm ≫
      (H.lift (piPatchOut f i s.fst) (piPatchOut g i s.snd) (hcond s)) i
  refine ⟨⟨congr_fun H.w i⟩, ⟨PullbackCone.IsLimit.mk (congr_fun H.w i) lift
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm1 hm2 ↦ ?_)⟩⟩
  · simpa [lift, piPatchOut_self] using
      eqToHom (piPatchObj_self A i s.pt).symm ≫= congr_fun (H.lift_fst _ _ (hcond s)) i
  · simpa [lift, piPatchOut_self] using
      eqToHom (piPatchObj_self A i s.pt).symm ≫= congr_fun (H.lift_snd _ _ (hcond s)) i
  · have hEq {E : ∀ j, C j} (p : A ⟶ E) (sp : s.pt ⟶ E i) (hm : m ≫ p i = sp) :
        piPatchOut (𝟙 A) i m ≫ p = piPatchOut p i sp := by
      ext j; by_cases hj : j = i
      · subst hj; simp [piPatchOut_self, hm]
      · simp [piPatchOut, hj]
    have huniq := congr_fun (H.hom_ext ((hEq f s.fst hm1).trans (H.lift_fst _ _ (hcond s)).symm)
      ((hEq g s.snd hm2).trans (H.lift_snd _ _ (hcond s)).symm)) i
    simpa [lift, piPatchOut_self] using eqToHom (piPatchObj_self A i s.pt).symm ≫= huniq

private lemma pi_isPushout_iff {A B C₀ D : ∀ i, C i}
    {f : A ⟶ B} {g : A ⟶ C₀} {h : B ⟶ D} {k : C₀ ⟶ D} :
    IsPushout f g h k ↔ ∀ i, IsPushout (f i) (g i) (h i) (k i) := by
  classical
  refine ⟨fun H i ↦ ?_, fun H ↦ ⟨⟨funext fun i ↦ (H i).w⟩, ⟨PushoutCocone.IsColimit.mk
    (funext fun i ↦ (H i).w) (fun s i ↦ (H i).desc (s.inl i) (s.inr i) (congr_fun s.condition i))
    (fun _ ↦ funext fun i ↦ (H i).inl_desc _ _ _) (fun _ ↦ funext fun i ↦ (H i).inr_desc _ _ _)
    (fun s m hm1 hm2 ↦ funext fun i ↦
      (H i).hom_ext ((congr_fun hm1 i).trans ((H i).inl_desc _ _ _).symm)
        ((congr_fun hm2 i).trans ((H i).inr_desc _ _ _).symm))⟩⟩⟩
  have hcond (s : PushoutCocone (f i) (g i)) :
      f ≫ piPatchIn h i s.inl = g ≫ piPatchIn k i s.inr := by
    ext j; by_cases hj : j = i
    · subst hj; simp [piPatchIn_self, s.condition_assoc]
    · simp only [Pi.comp_apply, piPatchIn, dite_eq_right (fun h ↦ absurd h hj), ← Category.assoc]
      exact (congr_fun H.w j) =≫ eqToHom _
  let desc (s : PushoutCocone (f i) (g i)) : D i ⟶ s.pt :=
    (H.desc (piPatchIn h i s.inl) (piPatchIn k i s.inr) (hcond s)) i ≫
      eqToHom (piPatchObj_self D i s.pt)
  refine ⟨⟨congr_fun H.w i⟩, ⟨PushoutCocone.IsColimit.mk (congr_fun H.w i) desc
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm1 hm2 ↦ ?_)⟩⟩
  · simpa [desc, piPatchIn_self, Category.assoc] using
      congr_fun (H.inl_desc _ _ (hcond s)) i =≫ eqToHom (piPatchObj_self D i s.pt)
  · simpa [desc, piPatchIn_self, Category.assoc] using
      congr_fun (H.inr_desc _ _ (hcond s)) i =≫ eqToHom (piPatchObj_self D i s.pt)
  · have hEq {E : ∀ j, C j} (p : E ⟶ D) (sp : E i ⟶ s.pt) (hm : p i ≫ m = sp) :
        p ≫ piPatchIn (𝟙 D) i m = piPatchIn p i sp := by
      ext j; by_cases hj : j = i
      · subst hj; simp [piPatchIn_self, reassoc_of% hm]
      · simp [piPatchIn, hj]
    have huniq := congr_fun (H.hom_ext ((hEq h s.inl hm1).trans (H.inl_desc _ _ (hcond s)).symm)
      ((hEq k s.inr hm2).trans (H.inr_desc _ _ (hcond s)).symm)) i
    simpa [desc, piPatchIn_self, Category.assoc] using huniq =≫ eqToHom (piPatchObj_self D i s.pt)

/-- The product of a family of $\mathcal{M}_i,\mathcal{N}_i$-adhesive categories is
$\prod_i \mathcal{M}_i, \prod_i \mathcal{N}_i$-adhesive. -/
theorem isMNAdhesive_pi (M N : ∀ i, MorphismProperty (C i))
    (hMN : ∀ i, IsMNAdhesive (M i) (N i)) :
    IsMNAdhesive (piMorphismProperty M) (piMorphismProperty N) := by
  let p := fun i ↦ (hMN i).preadhesive
  refine
    { preadhesive :=
        { mono_le := fun _ _ f hf ↦ (pi_mono_iff f).mpr fun i ↦ (p i).mono_le _ (hf i)
          iso_le_left := fun _ _ f hf i ↦ (p i).iso_le_left _ ((pi_isIso_iff f).mp hf i)
          iso_le_right := fun _ _ f hf i ↦ (p i).iso_le_right _ ((pi_isIso_iff f).mp hf i)
          comp_left := ⟨fun _ _ hf hg i ↦ (p i).comp_left.1 _ _ (hf i) (hg i)⟩
          comp_right := ⟨fun _ _ hf hg i ↦ (p i).comp_right.1 _ _ (hf i) (hg i)⟩
          decomp_left := ⟨fun _ _ hg hfg i ↦ (p i).decomp_left.1 _ _ (hg i) (hfg i)⟩
          decomp_right := ⟨fun _ _ hg hfg i ↦ (p i).decomp_right.1 _ _ (hg i) (hfg i)⟩
          m_decomp_right := ⟨fun _ _ hg hfg i ↦ (p i).m_decomp_right.1 _ _ (hg i) (hfg i)⟩
          pullback_left := ⟨fun sq hg i ↦ (p i).pullback_left.1 (pi_isPullback_iff.mp sq i) (hg i)⟩
          pushout_left := ⟨fun sq hf i ↦ (p i).pushout_left.1 (pi_isPushout_iff.mp sq i) (hf i)⟩
          pullback_right :=
            ⟨fun sq hg i ↦ (p i).pullback_right.1 (pi_isPullback_iff.mp sq i) (hg i)⟩
          pushout_right :=
            ⟨fun sq hf i ↦ (p i).pushout_right.1 (pi_isPushout_iff.mp sq i) (hf i)⟩ }
      hasPullback_of_mem := fun _ _ _ m g hm ↦
        have _ (i : I) : HasPullback (m i) (g i) := (hMN i).hasPullback_of_mem (m i) (g i) (hm i)
        (pi_isPullback_iff.mpr fun i ↦ IsPullback.of_hasPullback (m i) (g i) : IsPullback
          (fun i ↦ pullback.fst (m i) (g i)) (fun i ↦ pullback.snd (m i) (g i)) m g).hasPullback
      hasPushout_of_mem := fun _ _ _ m n hm hn ↦
        have _ (i : I) : HasPushout (n i) (m i) :=
          (hMN i).hasPushout_of_mem (m i) (n i) (hm i) (hn i)
        (pi_isPushout_iff.mpr fun i ↦ IsPushout.of_hasPushout (n i) (m i) : IsPushout n m
          (fun i ↦ pushout.inl (n i) (m i)) (fun i ↦ pushout.inr (n i) (m i))).hasPushout
      vanKampen_of_mem := by
        intro _ _ _ _ _ _ _ _ hm hn H _ _ _ _ n' m' q' p' a b c d hn' hm' sqq sqp sqt
        rw [pi_isPushout_iff, pi_isPullback_iff, pi_isPullback_iff, ← forall_and]
        exact forall_congr' fun i ↦ (hMN i).vanKampen_of_mem (hm i) (hn i)
          (pi_isPushout_iff.mp H i) (n' i) (m' i) (q' i) (p' i) (a i) (b i) (c i) (d i)
          (pi_isPullback_iff.mp hn' i) (pi_isPullback_iff.mp hm' i)
          ⟨congr_fun sqq.w i⟩ ⟨congr_fun sqp.w i⟩ ⟨congr_fun sqt.w i⟩ }

end ProductCategory

section FunctorCategory

variable {X : Type u₁} [Category.{v₁} X] {D : Type u₂} [Category.{v₂} D]

/-- If `X` has all pullbacks and pushouts and is $\mathcal{M},\mathcal{N}$-adhesive, then for any
category `D`, the functor category `D ⥤ X` is $\mathcal{M}^D, \mathcal{N}^D$-adhesive. -/
theorem isMNAdhesive_functor [HasPullbacks X] [HasPushouts X]
    {M N : MorphismProperty X} (hMN : IsMNAdhesive M N) :
    IsMNAdhesive (M.functorCategory D) (N.functorCategory D) := by
  let p := hMN.preadhesive
  refine
    { preadhesive :=
        { mono_le := fun _ _ _ hf ↦
            (MorphismProperty.functorCategory_monomorphisms D).le _ fun d ↦ p.mono_le _ (hf d)
          iso_le_left := fun _ _ _ hf d ↦
            p.iso_le_left _ ((MorphismProperty.functorCategory_isomorphisms D).ge _ hf d)
          iso_le_right := fun _ _ _ hf d ↦
            p.iso_le_right _ ((MorphismProperty.functorCategory_isomorphisms D).ge _ hf d)
          comp_left := ⟨fun _ _ hf hg d ↦ p.comp_left.1 _ _ (hf d) (hg d)⟩
          comp_right := ⟨fun _ _ hf hg d ↦ p.comp_right.1 _ _ (hf d) (hg d)⟩
          decomp_left := ⟨fun _ _ hg hfg d ↦ p.decomp_left.1 _ _ (hg d) (hfg d)⟩
          decomp_right := ⟨fun _ _ hg hfg d ↦ p.decomp_right.1 _ _ (hg d) (hfg d)⟩
          m_decomp_right := ⟨fun _ _ hg hfg d ↦ p.m_decomp_right.1 _ _ (hg d) (hfg d)⟩
          pullback_left := have _ := p.pullback_left; inferInstance
          pushout_left := have _ := p.pushout_left; inferInstance
          pullback_right := have _ := p.pullback_right; inferInstance
          pushout_right := have _ := p.pushout_right; inferInstance }
      hasPullback_of_mem := fun _ _ _ _ _ _ ↦ inferInstance
      hasPushout_of_mem := fun _ _ _ _ _ _ _ ↦ inferInstance
      vanKampen_of_mem := fun { _ _ _ _ _ _ _ _ } hm hn H ↦ by
        rw [IsPushout.isVanKampen_iff]
        refine isVanKampenColimit_of_evaluation _ _ fun x ↦ ?_
        refine (IsVanKampenColimit.precompose_isIso_iff (diagramIsoSpan _).inv).mp ?_
        refine IsVanKampenColimit.of_iso ?_ (PushoutCocone.isoMk _).symm
        exact (IsPushout.isVanKampen_iff (H.map ((evaluation D X).obj x))).mp
          (hMN.vanKampen_of_mem (hm x) (hn x) (H.map ((evaluation D X).obj x))) }

end FunctorCategory

section FullSubcategory

variable {X : Type u} [Category.{v} X]

private lemma fullSubcategory_isPullback_of_map (P : ObjectProperty X)
    {A B C₀ D : P.FullSubcategory} {f : A ⟶ B} {g : A ⟶ C₀} {h : B ⟶ D} {k : C₀ ⟶ D}
    (H : IsPullback (P.ι.map f) (P.ι.map g) (P.ι.map h) (P.ι.map k)) : IsPullback f g h k :=
  ⟨⟨P.ι.map_injective (by simpa using H.w)⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ P.ι.preimage (H.lift (P.ι.map s.fst) (P.ι.map s.snd) (by
      simpa only [← Functor.map_comp] using P.ι.congr_map s.condition)))
    (fun _ ↦ P.ι.map_injective (by rw [Functor.map_comp, P.ι.map_preimage]; exact H.lift_fst _ _ _))
    (fun _ ↦ P.ι.map_injective (by rw [Functor.map_comp, P.ι.map_preimage]; exact H.lift_snd _ _ _))
    (fun _ _ hm1 hm2 ↦ P.ι.map_injective (by
      rw [P.ι.map_preimage]; exact H.hom_ext
        (by rw [← Functor.map_comp]; exact (P.ι.congr_map hm1).trans (H.lift_fst _ _ _).symm)
        (by rw [← Functor.map_comp]; exact (P.ι.congr_map hm2).trans (H.lift_snd _ _ _).symm)))⟩⟩

private lemma fullSubcategory_isPushout_of_map (P : ObjectProperty X)
    {A B C₀ D : P.FullSubcategory} {f : A ⟶ B} {g : A ⟶ C₀} {h : B ⟶ D} {k : C₀ ⟶ D}
    (H : IsPushout (P.ι.map f) (P.ι.map g) (P.ι.map h) (P.ι.map k)) : IsPushout f g h k :=
  ⟨⟨P.ι.map_injective (by simpa using H.w)⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ P.ι.preimage (H.desc (P.ι.map s.inl) (P.ι.map s.inr) (by
      simpa only [← Functor.map_comp] using P.ι.congr_map s.condition)))
    (fun _ ↦ P.ι.map_injective (by rw [Functor.map_comp, P.ι.map_preimage]; exact H.inl_desc _ _ _))
    (fun _ ↦ P.ι.map_injective (by rw [Functor.map_comp, P.ι.map_preimage]; exact H.inr_desc _ _ _))
    (fun _ _ hm1 hm2 ↦ P.ι.map_injective (by
      rw [P.ι.map_preimage]; exact H.hom_ext
        (by rw [← Functor.map_comp]; exact (P.ι.congr_map hm1).trans (H.inl_desc _ _ _).symm)
        (by rw [← Functor.map_comp]; exact (P.ι.congr_map hm2).trans (H.inr_desc _ _ _).symm)))⟩⟩

/-- A full subcategory `P.FullSubcategory` of an $\mathcal{M},\mathcal{N}$-adhesive category `X`
with pullbacks, equipped with a preadhesive structure `(M', N')` contained in `(M, N)` and closed
under pullbacks and $\mathcal{M}',\mathcal{N}'$-pushouts, is $\mathcal{M}',\mathcal{N}'$-adhesive.
-/
theorem isMNAdhesive_fullSubcategory {M N : MorphismProperty X} (hMN : IsMNAdhesive M N)
    (P : ObjectProperty X) [HasPullbacks P.FullSubcategory]
    [PreservesLimitsOfShape WalkingCospan P.ι]
    {M' N' : MorphismProperty P.FullSubcategory} (hPre : IsPreadhesiveStructure M' N')
    (hM' : ∀ ⦃A B : P.FullSubcategory⦄ (f : A ⟶ B), M' f → M (P.ι.map f))
    (hN' : ∀ ⦃A B : P.FullSubcategory⦄ (f : A ⟶ B), N' f → N (P.ι.map f))
    (hpo : ∀ ⦃A B C : P.FullSubcategory⦄ (m : A ⟶ B) (n : A ⟶ C), M' m → N' n → HasPushout n m)
    (hpres : ∀ ⦃A B C : P.FullSubcategory⦄ (m : A ⟶ B) (n : A ⟶ C),
      M' m → N' n → PreservesColimit (span n m) P.ι) :
    IsMNAdhesive M' N' where
  preadhesive := hPre
  hasPullback_of_mem _ _ _ _ _ _ := inferInstance
  hasPushout_of_mem _ _ _ m n hm hn := hpo m n hm hn
  vanKampen_of_mem := by
    intro _ _ _ _ _ _ _ _ hm hn H A' B' C' D' n' m' q' p' a b c d hn' hm' sqq sqp sqtop
    have _ : PreservesColimit (span n' m') P.ι :=
      hpres m' n' (hPre.pullback_left.of_isPullback hm'.flip hm)
        (hPre.pullback_right.of_isPullback hn'.flip hn)
    have _ : PreservesColimit (span _ _) P.ι := hpres _ _ hm hn
    have hVK := hMN.vanKampen_of_mem (hM' _ hm) (hN' _ hn) (H.map P.ι) (P.ι.map n') (P.ι.map m')
      (P.ι.map q') (P.ι.map p') (P.ι.map a) (P.ι.map b) (P.ι.map c) (P.ι.map d) (hn'.map P.ι)
      (hm'.map P.ι) (P.ι.map_commSq sqq) (P.ι.map_commSq sqp) (P.ι.map_commSq sqtop)
    exact ⟨fun Htop ↦ let ⟨hq', hp'⟩ := hVK.mp (Htop.map P.ι)
        ⟨fullSubcategory_isPullback_of_map P hq', fullSubcategory_isPullback_of_map P hp'⟩,
      fun ⟨hq', hp'⟩ ↦ fullSubcategory_isPushout_of_map P (hVK.mpr ⟨hq'.map P.ι, hp'.map P.ι⟩)⟩

end FullSubcategory

/-! ### 2. Comma Categories, Erratum #1 Counterexample, and Sharp Repairs -/

section CommaCategory

variable {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
  {Z : Type u₃} [Category.{v₃} Z]

/-- Given morphism properties `P` on `X` and `Q` on `Y`, `commaMorphismProperty L R P Q` is the
class of morphisms in `Comma L R` whose left and right components lie in `P` and `Q`. -/
def commaMorphismProperty (L : X ⥤ Z) (R : Y ⥤ Z)
    (P : MorphismProperty X) (Q : MorphismProperty Y) : MorphismProperty (Comma L R) :=
  fun _ _ f ↦ P f.left ∧ Q f.right

lemma commaMorphismProperty_def (L : X ⥤ Z) (R : Y ⥤ Z)
    (P : MorphismProperty X) (Q : MorphismProperty Y) :
    commaMorphismProperty L R P Q = fun _ _ f ↦ P f.left ∧ Q f.right := by rfl

@[simp]
theorem mem_commaMorphismProperty_iff {L : X ⥤ Z} {R : Y ⥤ Z}
    {P : MorphismProperty X} {Q : MorphismProperty Y} {A B : Comma L R} {f : A ⟶ B} :
    commaMorphismProperty L R P Q f ↔ P f.left ∧ Q f.right := by rfl

private lemma comma_isIso_iff {L : X ⥤ Z} {R : Y ⥤ Z} {A B : Comma L R} (f : A ⟶ B) :
    IsIso f ↔ IsIso f.left ∧ IsIso f.right := by
  refine ⟨fun _ ↦ ⟨inferInstanceAs (IsIso ((Comma.fst L R).map f)),
    inferInstanceAs (IsIso ((Comma.snd L R).map f))⟩, fun ⟨hl, hr⟩ ↦ ⟨⟨{
      left := inv f.left
      right := inv f.right
      w := by
        rw [← cancel_epi (L.map f.left), ← L.map_comp_assoc, IsIso.hom_inv_id, L.map_id,
          Category.id_comp, CommaMorphism.w_assoc, ← R.map_comp, IsIso.hom_inv_id, R.map_id,
          Category.comp_id] }, by ext <;> simp, by ext <;> simp⟩⟩⟩

private lemma comma_isPullback_iff {L : X ⥤ Z} {R : Y ⥤ Z}
    [HasPullbacks X] [HasPullbacks Y] [PreservesLimitsOfShape WalkingCospan R]
    {A B C₀ D : Comma L R} {f : A ⟶ B} {g : A ⟶ C₀} {h : B ⟶ D} {k : C₀ ⟶ D} :
    IsPullback f g h k ↔
      IsPullback f.left g.left h.left k.left ∧ IsPullback f.right g.right h.right k.right := by
  refine ⟨fun H ↦ ?_, fun ⟨Hl, Hr⟩ ↦ ?_⟩
  · let lim := Comma.coneOfPreservesIsLimit (cospan h k) (limit.isLimit _) (limit.isLimit _)
    have _ : PreservesLimit (cospan h k) (Comma.fst L R) := preservesLimit_of_preserves_limit_cone
      lim (IsLimit.ofIsoLimit (limit.isLimit _) (Cone.ext (Iso.refl _) fun j ↦ by
        change (limit.cone _).π.app j = 𝟙 _ ≫ _; exact (Category.id_comp _).symm))
    have _ : PreservesLimit (cospan h k) (Comma.snd L R) := preservesLimit_of_preserves_limit_cone
      lim (IsLimit.ofIsoLimit (limit.isLimit _) (Cone.ext (Iso.refl _) fun j ↦ by
        change (limit.cone _).π.app j = 𝟙 _ ≫ _; exact (Category.id_comp _).symm))
    exact ⟨H.map (Comma.fst L R), H.map (Comma.snd L R)⟩
  · have hw : f ≫ h = g ≫ k := by ext <;> simp [Hl.w, Hr.w]
    exact ⟨⟨hw⟩, ⟨Comma.fstSndJointlyReflectLimit
      ((isLimitMapConePullbackConeEquiv (Comma.fst L R) hw).symm Hl.isLimit)
      ((isLimitMapConePullbackConeEquiv (Comma.snd L R) hw).symm Hr.isLimit)⟩⟩

private lemma comma_mono_iff {L : X ⥤ Z} {R : Y ⥤ Z}
    [HasPullbacks X] [HasPullbacks Y] [PreservesLimitsOfShape WalkingCospan R]
    {A B : Comma L R} (f : A ⟶ B) : Mono f ↔ Mono f.left ∧ Mono f.right := by
  refine ⟨fun _ ↦ ?_, fun ⟨hl, hr⟩ ↦ ⟨fun {W} a b hab ↦ by
    ext <;> [exact hl.right_cancellation _ _ (congrArg CommaMorphism.left hab);
      exact hr.right_cancellation _ _ (congrArg CommaMorphism.right hab)]⟩⟩
  obtain ⟨hl, hr⟩ := comma_isPullback_iff.mp (IsKernelPair.id_of_mono f)
  exact ⟨IsKernelPair.mono_of_isIso_fst hl, IsKernelPair.mono_of_isIso_fst hr⟩

private lemma comma_pushout_aux [HasPushouts Y] {L : X ⥤ Z} {R : Y ⥤ Z}
    {A B C₀ : Comma L R} (f : A ⟶ B) (g : A ⟶ C₀) {D₁ : X} {inl₁ : B.left ⟶ D₁}
    {inr₁ : C₀.left ⟶ D₁} (H₁ : IsPushout f.left g.left inl₁ inr₁)
    (HL₁ : IsPushout (L.map f.left) (L.map g.left) (L.map inl₁) (L.map inr₁)) :
    HasPushout f g ∧ PreservesColimit (span f g ⋙ Comma.fst L R) L ∧
      PreservesColimit (span f g) (Comma.fst L R) ∧
      PreservesColimit (span f g) (Comma.snd L R) := by
  have _ : PreservesColimit (span ((Comma.fst L R).map f) ((Comma.fst L R).map g)) L :=
    H₁.preservesColimit_span_iff.mpr HL₁
  let isoL := spanCompIso (Comma.fst L R) f g; let isoR := spanCompIso (Comma.snd L R) f g
  have _ : PreservesColimit (span f g ⋙ Comma.fst L R) L :=
    preservesColimit_of_iso_diagram L isoL.symm
  let hc₁ := (IsColimit.precomposeHomEquiv isoL _).symm H₁.isColimit
  let hc₂ := (IsColimit.precomposeHomEquiv isoR _).symm (pushoutIsPushout f.right g.right)
  let col := Comma.coconeOfPreservesIsColimit (span f g) hc₁ hc₂
  refine ⟨⟨⟨⟨Comma.coconeOfPreserves (span f g) hc₁ _, col⟩⟩⟩, inferInstance,
    preservesColimit_of_preserves_colimit_cocone col
      (IsColimit.ofIsoColimit hc₁ (Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _)),
    preservesColimit_of_preserves_colimit_cocone col
      (IsColimit.ofIsoColimit hc₂ (Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _))⟩

private lemma comma_isPushout_iff {L : X ⥤ Z} {R : Y ⥤ Z} [HasPushouts Y]
    (hL_cocone : ∀ {A B C₀ : X} (f : A ⟶ B) (g : A ⟶ C₀), Nonempty (PushoutCocone f g) →
      ∃ (D : X) (inl : B ⟶ D) (inr : C₀ ⟶ D),
        IsPushout f g inl inr ∧ IsPushout (L.map f) (L.map g) (L.map inl) (L.map inr))
    {A B C₀ D : Comma L R} {f : A ⟶ B} {g : A ⟶ C₀} {h : B ⟶ D} {k : C₀ ⟶ D} :
    IsPushout f g h k ↔
      IsPushout f.left g.left h.left k.left ∧ IsPushout f.right g.right h.right k.right := by
  refine ⟨fun H ↦ ?_, fun ⟨Hl, Hr⟩ ↦ ?_⟩
  · obtain ⟨_, _, _, H₁, HL₁⟩ := hL_cocone f.left g.left
      ⟨PushoutCocone.mk h.left k.left (congrArg CommaMorphism.left H.w)⟩
    obtain ⟨_, _, _, _⟩ := comma_pushout_aux f g H₁ HL₁
    exact ⟨H.map (Comma.fst L R), H.map (Comma.snd L R)⟩
  · obtain ⟨_, _, _, H₁, HL₁⟩ := hL_cocone f.left g.left ⟨PushoutCocone.mk h.left k.left Hl.w⟩
    obtain ⟨_, _, _, _⟩ := comma_pushout_aux f g H₁ HL₁
    have hw : f ≫ h = g ≫ k := by ext <;> simp [Hl.w, Hr.w]
    exact ⟨⟨hw⟩, ⟨Comma.fstSndJointlyReflectColimit
      ((isColimitMapCoconePushoutCoconeEquiv (Comma.fst L R) hw).symm Hl.isColimit)
      ((isColimitMapCoconePushoutCoconeEquiv (Comma.snd L R) hw).symm Hr.isColimit)⟩⟩

/-- Sharp comma-category adhesivity: if `X` and `Y` are respectively `(M, N)`- and
`(M', N')`-adhesive with pullbacks, `Y` has pushouts, `R` preserves pullbacks, and every span in
`X` admitting a cocone admits a pushout preserved by `L`, then `Comma L R` is
`(M ↓ M', N ↓ N')`-adhesive. -/
theorem isMNAdhesive_comma [HasPullbacks X] [HasPullbacks Y] [HasPushouts Y]
    (L : X ⥤ Z) (R : Y ⥤ Z) [PreservesLimitsOfShape WalkingCospan R]
    {M N : MorphismProperty X} (hMN : IsMNAdhesive M N)
    {M' N' : MorphismProperty Y} (hM'N' : IsMNAdhesive M' N')
    (hL_cocone : ∀ {A B C₀ : X} (f : A ⟶ B) (g : A ⟶ C₀), Nonempty (PushoutCocone f g) →
      ∃ (D : X) (inl : B ⟶ D) (inr : C₀ ⟶ D),
        IsPushout f g inl inr ∧ IsPushout (L.map f) (L.map g) (L.map inl) (L.map inr)) :
    IsMNAdhesive (commaMorphismProperty L R M M') (commaMorphismProperty L R N N') := by
  let pL := hMN.preadhesive; let pR := hM'N'.preadhesive
  refine
    { preadhesive :=
        { mono_le := fun _ _ f hf ↦ (comma_mono_iff f).mpr ⟨pL.mono_le _ hf.1, pR.mono_le _ hf.2⟩
          iso_le_left := fun _ _ f hf ↦
            let ⟨hl, hr⟩ := (comma_isIso_iff f).mp hf; ⟨pL.iso_le_left _ hl, pR.iso_le_left _ hr⟩
          iso_le_right := fun _ _ f hf ↦ let ⟨hl, hr⟩ := (comma_isIso_iff f).mp hf
            ⟨pL.iso_le_right _ hl, pR.iso_le_right _ hr⟩
          comp_left := ⟨fun _ _ hf hg ↦
            ⟨pL.comp_left.1 _ _ hf.1 hg.1, pR.comp_left.1 _ _ hf.2 hg.2⟩⟩
          comp_right := ⟨fun _ _ hf hg ↦
            ⟨pL.comp_right.1 _ _ hf.1 hg.1, pR.comp_right.1 _ _ hf.2 hg.2⟩⟩
          decomp_left := ⟨fun _ _ hg hfg ↦
            ⟨pL.decomp_left.1 _ _ hg.1 hfg.1, pR.decomp_left.1 _ _ hg.2 hfg.2⟩⟩
          decomp_right := ⟨fun _ _ hg hfg ↦
            ⟨pL.decomp_right.1 _ _ hg.1 hfg.1, pR.decomp_right.1 _ _ hg.2 hfg.2⟩⟩
          m_decomp_right := ⟨fun _ _ hg hfg ↦
            ⟨pL.m_decomp_right.1 _ _ hg.1 hfg.1, pR.m_decomp_right.1 _ _ hg.2 hfg.2⟩⟩
          pullback_left := ⟨fun sq hg ↦ let ⟨hl, hr⟩ := comma_isPullback_iff.mp sq
            ⟨pL.pullback_left.1 hl hg.1, pR.pullback_left.1 hr hg.2⟩⟩
          pushout_left := ⟨fun sq hf ↦ let ⟨hl, hr⟩ := (comma_isPushout_iff hL_cocone).mp sq
            ⟨pL.pushout_left.1 hl hf.1, pR.pushout_left.1 hr hf.2⟩⟩
          pullback_right := ⟨fun sq hg ↦ let ⟨hl, hr⟩ := comma_isPullback_iff.mp sq
            ⟨pL.pullback_right.1 hl hg.1, pR.pullback_right.1 hr hg.2⟩⟩
          pushout_right := ⟨fun sq hf ↦ let ⟨hl, hr⟩ := (comma_isPushout_iff hL_cocone).mp sq
            ⟨pL.pushout_right.1 hl hf.1, pR.pushout_right.1 hr hf.2⟩⟩ }
      hasPullback_of_mem := fun _ _ _ _ _ _ ↦ inferInstance
      hasPushout_of_mem := fun _ _ _ m n hm hn ↦ by
        have _ := hMN.hasPushout_of_mem m.left n.left hm.1 hn.1
        obtain ⟨_, _, _, H₁, HL₁⟩ := hL_cocone n.left m.left
          ⟨PushoutCocone.mk _ _ pushout.condition⟩
        exact (comma_pushout_aux n m H₁ HL₁).1
      vanKampen_of_mem := by
        intro _ _ _ _ _ _ _ _ hm hn H _ _ _ _ n' m' q' p' a b c d hn' hm' sqq sqp sqtop
        obtain ⟨Hl, Hr⟩ := (comma_isPushout_iff hL_cocone).mp H
        obtain ⟨hnl, hnr⟩ := comma_isPullback_iff.mp hn'
        obtain ⟨hml, hmr⟩ := comma_isPullback_iff.mp hm'
        rw [comma_isPushout_iff hL_cocone, comma_isPullback_iff, comma_isPullback_iff,
          hMN.vanKampen_of_mem hm.1 hn.1 Hl _ _ _ _ _ _ _ _ hnl hml
            ⟨congrArg CommaMorphism.left sqq.w⟩ ⟨congrArg CommaMorphism.left sqp.w⟩
            ⟨congrArg CommaMorphism.left sqtop.w⟩,
          hM'N'.vanKampen_of_mem hm.2 hn.2 Hr _ _ _ _ _ _ _ _ hnr hmr
            ⟨congrArg CommaMorphism.right sqq.w⟩ ⟨congrArg CommaMorphism.right sqp.w⟩
            ⟨congrArg CommaMorphism.right sqtop.w⟩]; tauto }

/-- Repaired statement of Lemma `\label{comma}` (`main.tex:509-516`): if `X` and `Y` have
all pullbacks and pushouts and are respectively `(M, N)`- and `(M', N')`-adhesive, `L` preserves
all pushouts, and `R` preserves all pullbacks, then `Comma L R` is `(M ↓ M', N ↓ N')`-adhesive.
-/
theorem isMNAdhesive_comma_repaired [HasPullbacks X] [HasPushouts X]
    [HasPullbacks Y] [HasPushouts Y] (L : X ⥤ Z) (R : Y ⥤ Z)
    [PreservesColimitsOfShape WalkingSpan L] [PreservesLimitsOfShape WalkingCospan R]
    {M N : MorphismProperty X} (hMN : IsMNAdhesive M N)
    {M' N' : MorphismProperty Y} (hM'N' : IsMNAdhesive M' N') :
    IsMNAdhesive (commaMorphismProperty L R M M') (commaMorphismProperty L R N N') :=
  isMNAdhesive_comma L R hMN hM'N' fun f g _ ↦
    ⟨pushout f g, pushout.inl f g, pushout.inr f g,
      IsPushout.of_hasPushout f g, (IsPushout.of_hasPushout f g).map L⟩

private noncomputable def commaCounterexampleFunctor : Type 0 ⥤ Type 0 where
  obj A := Nonempty A → Bool
  map {A _} _ := ↾fun φ _ ↦ by classical exact if h : Nonempty A then φ h else true
  map_id _ := by ext φ hA; classical simp [hA]
  map_comp {A B _} f _ := by
    ext φ _; classical
    by_cases hB : Nonempty B <;>
      simp [hB, show ¬ Nonempty B → ¬ Nonempty A from fun h ⟨a⟩ ↦ h ⟨f a⟩]

private lemma type_isMNAdhesive_mono_of {N : MorphismProperty (Type 0)}
    (hiso : MorphismProperty.isomorphisms (Type 0) ≤ N)
    [N.IsStableUnderComposition] [N.HasOfPostcompProperty N]
    [N.HasOfPostcompProperty (MorphismProperty.monomorphisms (Type 0))]
    [N.IsStableUnderBaseChange] [N.IsStableUnderCobaseChange] :
    IsMNAdhesive (MorphismProperty.monomorphisms (Type 0)) N where
  preadhesive := ⟨le_rfl, fun _ _ f (_ : IsIso f) ↦ inferInstance, hiso, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance⟩
  hasPullback_of_mem _ _ _ _ _ _ := inferInstance
  hasPushout_of_mem _ _ _ _ _ _ _ := inferInstance
  vanKampen_of_mem { _ _ _ _ _ _ _ _ } (_ : Mono _) _ H := (Adhesive.van_kampen H.flip).flip

/-- Erratum #1 disproof for Lemma `\label{comma}` (`main.tex:509-516`): there exist
`M, N`-adhesive categories `X, Y` (`Type 0`) with all pullbacks and pushouts, a functor `L`
preserving `(M, N)`-pushouts, and a pullback-preserving functor `R` (`𝟭 (Type 0)`) such that
`Comma L R` fails to be `(M ↓ M', N ↓ N')`-adhesive. -/
theorem not_lemma_comma_literal :
    ∃ (X : Type 1) (_ : Category.{0} X) (Y : Type 1) (_ : Category.{0} Y)
      (Z : Type 1) (_ : Category.{0} Z)
      (L : X ⥤ Z) (R : Y ⥤ Z) (M N : MorphismProperty X) (M' N' : MorphismProperty Y),
      HasPullbacks X ∧ HasPushouts X ∧ HasPullbacks Y ∧ HasPushouts Y ∧
      IsMNAdhesive M N ∧ IsMNAdhesive M' N' ∧
      (∀ ⦃A B C₀ D : X⦄ {n : A ⟶ C₀} {m : A ⟶ B} {q : C₀ ⟶ D} {p : B ⟶ D},
        M m → N n → IsPushout n m q p →
        IsPushout (L.map n) (L.map m) (L.map q) (L.map p)) ∧
      PreservesLimitsOfShape WalkingCospan R ∧
      ¬ IsMNAdhesive (commaMorphismProperty L R M M') (commaMorphismProperty L R N N') := by
  let L := commaCounterexampleFunctor; let R : Type 0 ⥤ Type 0 := 𝟭 (Type 0)
  let M := MorphismProperty.monomorphisms (Type 0); let N := MorphismProperty.isomorphisms (Type 0)
  have _ : N.HasOfPostcompProperty M := ⟨fun f g (hg : Mono g) (hfg : IsIso (f ≫ g)) ↦ by
    have hsg : (inv (f ≫ g) ≫ f) ≫ g = 𝟙 _ := by simp
    have _ : IsIso g := ⟨⟨inv (f ≫ g) ≫ f, (cancel_mono g).mp (by simp [Category.assoc, hsg]), hsg⟩⟩
    change IsIso f; rw [show f = (f ≫ g) ≫ inv g by simp]; infer_instance⟩
  refine ⟨Type 0, inferInstance, Type 0, inferInstance, Type 0, inferInstance,
    L, R, M, N, M, ⊤, inferInstance, inferInstance, inferInstance, inferInstance,
    type_isMNAdhesive_mono_of le_rfl, type_isMNAdhesive_mono_of fun _ _ _ _ ↦ trivial,
    ?_, inferInstance, ?_⟩
  · intro _ _ _ _ n _ _ p _ hn H
    have _ : IsIso n := hn; have _ : IsIso p := H.isIso_inr_of_isIso
    have _ := L.map_isIso n; have _ := L.map_isIso p
    exact IsPushout.of_horiz_isIso (L.map_commSq H.toCommSq)
  · intro hComma
    let A : Comma L R := ⟨Empty, PUnit, ↾fun _ ↦ .unit⟩
    let B : Comma L R := ⟨PUnit, Bool, ↾fun φ ↦ φ ⟨.unit⟩⟩
    let C₀ : Comma L R := ⟨PUnit, PUnit, ↾fun _ ↦ .unit⟩
    let D : Comma L R := ⟨Bool, PUnit, ↾fun _ ↦ .unit⟩
    let g : A ⟶ B := ⟨↾Empty.elim, ↾fun _ ↦ true, by
      ext φ; dsimp [A, B, L, commaCounterexampleFunctor]; exact dite_eq_right fun ⟨e⟩ ↦ e.elim⟩
    let m : A ⟶ C₀ := ⟨↾Empty.elim, ↾fun _ ↦ .unit, rfl⟩
    let q : B ⟶ D := ⟨↾fun _ ↦ true, ↾fun _ ↦ .unit, rfl⟩
    let p : C₀ ⟶ D := ⟨↾fun _ ↦ false, ↾fun _ ↦ .unit, rfl⟩
    have hpo : IsPushout g m q p := by
      refine ⟨⟨by ext x; exact Empty.elim x⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s ↦
        { left := ↾fun b ↦ if b then s.inl.left .unit else s.inr.left .unit
          right := ↾fun _ ↦ s.inr.right .unit
          w := by
            ext ψ; classical
            have hl : L.map (↾fun b ↦ if b then s.inl.left .unit else s.inr.left .unit) ψ =
                L.map s.inr.left (fun _ ↦ ψ ⟨true⟩) := by
              funext _; dsimp [L, commaCounterexampleFunctor]
              simp [show Nonempty D.left from ⟨true⟩, show Nonempty C₀.left from ⟨.unit⟩]; rfl
            exact (congrArg s.pt.hom hl).trans (ConcreteCategory.congr_hom s.inr.w _) }) ?_ ?_ ?_⟩⟩
      · intro s; ext x
        · cases x; simp [q]
        · exact ((ConcreteCategory.congr_hom s.inr.w (fun _ ↦ x)).symm.trans (congrArg s.pt.hom
            (rfl : L.map s.inr.left (fun _ ↦ x) = L.map s.inl.left (fun _ ↦ x)))).trans
            (ConcreteCategory.congr_hom s.inl.w (fun _ ↦ x))
      · intro s; ext x <;> cases x <;> simp [p]
      · intro s u hu1 hu2; ext b
        · cases b <;> [exact ConcreteCategory.congr_hom (congrArg CommaMorphism.left hu2) .unit;
            exact ConcreteCategory.congr_hom (congrArg CommaMorphism.left hu1) .unit]
        · exact ConcreteCategory.congr_hom (congrArg CommaMorphism.right hu2) .unit
    have hm_mem : commaMorphismProperty L R M M m :=
      ⟨(mono_iff_injective _).mpr fun a _ _ ↦ Empty.elim a,
        (mono_iff_injective _).mpr fun _ _ _ ↦ rfl⟩
    exact Bool.false_ne_true (((mono_iff_injective _).mp
      (hComma.preadhesive.pushout_left.of_isPushout hpo hm_mem).2)
      (rfl : q.right false = q.right true))

end CommaCategory

/-! ### 3. Relation with $\mathcal{M}$-Adhesivity and Quasiadhesivity -/

section MAdhesivity

variable {C : Type u} [Category.{v} C]

/-- Any stable system of monomorphisms `M` is closed under right-cancellation by arbitrary
monomorphisms (`f ≫ m ∈ M` with `Mono m` implies `f ∈ M`). -/
theorem hasOfPostcompProperty_monomorphisms_of_isStableSystemOfMonos
    {M : MorphismProperty C} (hM : IsStableSystemOfMonos M) :
    M.HasOfPostcompProperty (MorphismProperty.monomorphisms C) where
  of_postcomp {X Y Z} f m hm hfm := by
    have _ : Mono m := hm
    have hpb : IsPullback (𝟙 X) f (f ≫ m) m :=
      ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst) (fun _ ↦ by simp)
        (fun s ↦ (cancel_mono m).mp (by simp [s.condition]))
        (fun _ _ ht _ ↦ by simpa using ht)⟩⟩
    exact hM.pullback.of_isPullback hpb hfm

/-- Elementwise form of `hasOfPostcompProperty_monomorphisms_of_isStableSystemOfMonos`. -/
theorem mem_of_comp_mono {M : MorphismProperty C} (hM : IsStableSystemOfMonos M)
    {X Y Z : C} {f : X ⟶ Y} {m : Y ⟶ Z} (hm : Mono m) (hfm : M (f ≫ m)) : M f :=
  (hasOfPostcompProperty_monomorphisms_of_isStableSystemOfMonos hM).of_postcomp f m hm hfm

/-- If `C` is $\mathcal{M}$-adhesive and `M` contains all split monomorphisms, then `M` is stable
under pushouts. -/
theorem IsMAdhesive.isStableUnderCobaseChange {M : MorphismProperty C}
    (hM : IsMAdhesive M) (hsplit : splitMonomorphisms C ≤ M) :
    M.IsStableUnderCobaseChange :=
  have _ := hM.stableSystem.pullback
  isStableUnderCobaseChange_of_vanKampen M hM.stableSystem.mono_le hsplit
    hM.hasPushout_of_mem hM.vanKampen_of_mem

/-- A category `C` is adhesive if and only if it is `monomorphisms C`-adhesive. -/
theorem adhesive_iff_isMAdhesive :
    Adhesive C ↔ IsMAdhesive (MorphismProperty.monomorphisms C) where
  mp hAd :=
    { stableSystem :=
        ⟨le_rfl, fun _ _ f (_ : IsIso f) ↦ inferInstance, inferInstance, inferInstance⟩
      hasPullback_of_mem := fun _ _ _ m g (_ : Mono m) ↦ hAd.hasPullback_of_mono_left m g
      hasPushout_of_mem := fun _ _ _ m f (_ : Mono m) ↦
        have _ := hAd.hasPushout_of_mono_left m f; hasPushout_symmetry m f
      vanKampen_of_mem := fun { _ _ _ _ _ _ _ _ } (_ : Mono _) H ↦ (hAd.van_kampen H.flip).flip }
  mpr hM :=
    { hasPullback_of_mono_left := fun f g hf ↦ hM.hasPullback_of_mem f g hf
      hasPushout_of_mono_left := fun f g hf ↦
        have _ := hM.hasPushout_of_mem f g hf; hasPushout_symmetry g f
      van_kampen := fun { _ _ _ _ _ _ _ _ } hf H ↦ (hM.vanKampen_of_mem hf H.flip).flip }

/-- In a category with pullbacks along regular monomorphisms, regular monomorphisms form a stable
system of monos and `C` is `regularMono C`-adhesive if and only if pushouts along regular
monomorphisms exist and are Van Kampen squares. -/
theorem isMAdhesive_regularMono_iff
    (hpb : ∀ ⦃X Y Z : C⦄ (m : X ⟶ Y) (g : Z ⟶ Y),
      MorphismProperty.regularMono C m → HasPullback m g) :
    (IsStableSystemOfMonos (MorphismProperty.regularMono C) ∧
        IsMAdhesive (MorphismProperty.regularMono C)) ↔
      (∀ ⦃X Y Z : C⦄ (m : X ⟶ Y) (f : X ⟶ Z), MorphismProperty.regularMono C m → HasPushout f m) ∧
      (∀ ⦃X Y Z Q : C⦄ {f : X ⟶ Z} {m : X ⟶ Y} {n : Z ⟶ Q} {g : Y ⟶ Q},
        MorphismProperty.regularMono C m → (H : IsPushout f m n g) → H.IsVanKampen) := by
  refine ⟨fun ⟨_, hM⟩ ↦ ⟨hM.hasPushout_of_mem, hM.vanKampen_of_mem⟩, fun ⟨hpo, hvk⟩ ↦ ?_⟩
  let R := MorphismProperty.regularMono C
  have hmono : R ≤ MorphismProperty.monomorphisms C := fun _ _ _ h ↦ h.regularMono.some.mono
  have hiso : MorphismProperty.isomorphisms C ≤ R :=
    fun _ _ f (_ : IsIso f) ↦ ⟨⟨RegularMono.ofIso (asIso f)⟩⟩
  have hpull : R.IsStableUnderBaseChange :=
    ⟨fun sq hr ↦ ⟨⟨regularOfIsPullbackSndOfRegular hr.regularMono.some sq.w sq.isLimit⟩⟩⟩
  have hsplit : splitMonomorphisms C ≤ R := fun _ _ f h ↦ by
    rw [mem_splitMonomorphisms_iff] at h; have _ : IsSplitMono f := h
    exact ⟨⟨RegularMono.ofIsSplitMono f⟩⟩
  have hpush := isStableUnderCobaseChange_of_vanKampen R hmono hsplit hpo hvk
  have hcomp : R.IsStableUnderComposition := ⟨fun {X Y Z} m n hm hn ↦ by
    have _ := hmono _ hm; have _ := hmono _ hn; have _ := hpo m m hm
    let q := pushout.inl m m; let p := pushout.inr m m; have hPQ := IsPushout.of_hasPushout m m
    have hpR := hpush.of_isPushout hPQ.flip hm; have _ := hmono _ hpR; have _ := hpo p n hpR
    let t := pushout.inl n p; let a := pushout.inr n p; have hTA := IsPushout.of_hasPushout n p
    have _ := hpo n q hn; let u := pushout.inl q n; have hSB := IsPushout.of_hasPushout q n
    have huR := hpush.of_isPushout hSB hn; have _ := hmono _ huR; have _ := hpo u a huR
    exact ⟨⟨Fork.IsLimit.regularMono ((((hvk hm hPQ).isPullback_of_mono_right.flip.paste_horiz
      (hvk hpR hTA).isPullback_of_mono_right).paste_vert ((hvk hn hSB).isPullback_of_mono_right
      |>.paste_horiz (hvk huR (IsPushout.of_hasPushout a u)).isPullback_of_mono_right))
      |>.isLimitFork)⟩⟩⟩
  have hsys : IsStableSystemOfMonos R := ⟨hmono, hiso, hcomp, hpull⟩
  exact ⟨hsys, ⟨hsys, hpb, hpo, hvk⟩⟩

/-- For a pushout-stable system of monomorphisms `M`, `C` is `M`-adhesive if and only if `C` is
`M, ⊤`-adhesive. -/
theorem isMAdhesive_iff_isMNAdhesive_top_of_isStableUnderCobaseChange
    {M : MorphismProperty C} (hM : IsStableSystemOfMonos M) [M.IsStableUnderCobaseChange] :
    IsMAdhesive M ↔ IsMNAdhesive M ⊤ where
  mp hMad :=
    { preadhesive := ⟨hM.mono_le, hM.iso_le, fun _ _ _ _ ↦ trivial, hM.comp, inferInstance,
        have _ := hasOfPostcompProperty_monomorphisms_of_isStableSystemOfMonos hM
        MorphismProperty.HasOfPostcompProperty.of_le M _ hM.mono_le,
        inferInstance, inferInstance, hM.pullback, inferInstance, inferInstance, inferInstance⟩
      hasPullback_of_mem := hMad.hasPullback_of_mem
      hasPushout_of_mem := fun _ _ _ m n hm _ ↦ hMad.hasPushout_of_mem m n hm
      vanKampen_of_mem := fun { _ _ _ _ _ _ _ _ } hm _ H ↦ hMad.vanKampen_of_mem hm H }
  mpr hMN :=
    { stableSystem := hM, hasPullback_of_mem := hMN.hasPullback_of_mem,
      hasPushout_of_mem := fun _ _ _ m f hm ↦ hMN.hasPushout_of_mem m f hm trivial,
      vanKampen_of_mem := fun { _ _ _ _ _ _ _ _ } hm H ↦ hMN.vanKampen_of_mem hm trivial H }

/-- For a stable system of monomorphisms `M` containing all split monomorphisms, `C` is
`M`-adhesive if and only if `C` is `M, ⊤`-adhesive. -/
theorem isMAdhesive_iff_isMNAdhesive_top {M : MorphismProperty C}
    (hM : IsStableSystemOfMonos M) (hsplit : splitMonomorphisms C ≤ M) :
    IsMAdhesive M ↔ IsMNAdhesive M ⊤ where
  mp hMad := have _ := hMad.isStableUnderCobaseChange hsplit
    (isMAdhesive_iff_isMNAdhesive_top_of_isStableUnderCobaseChange hM).mp hMad
  mpr hMN := have _ := hMN.preadhesive.pushout_left
    (isMAdhesive_iff_isMNAdhesive_top_of_isStableUnderCobaseChange hM).mpr hMN

/-- A category `C` is adhesive if and only if it is `monomorphisms C, ⊤`-adhesive. -/
theorem adhesive_iff_isMNAdhesive :
    Adhesive C ↔ IsMNAdhesive (MorphismProperty.monomorphisms C) ⊤ :=
  adhesive_iff_isMAdhesive.trans (isMAdhesive_iff_isMNAdhesive_top
    ⟨le_rfl, fun _ _ f (_ : IsIso f) ↦ inferInstance, inferInstance, inferInstance⟩
    fun _ _ f hf ↦ by rw [mem_splitMonomorphisms_iff] at hf; exact hf.mono)

/-- A category `C` is quasiadhesive if and only if it is `regularMono C, ⊤`-adhesive. -/
theorem quasiAdhesive_iff_isMNAdhesive :
    QuasiAdhesive C ↔ IsMNAdhesive (MorphismProperty.regularMono C) ⊤ := by
  refine ⟨fun hQ ↦ ?_, fun hMN ↦ ⟨hMN.hasPullback_of_mem,
    fun _ _ _ m f hm ↦ hMN.hasPushout_of_mem m f hm trivial,
    fun { _ _ _ _ _ _ _ _ } hm H ↦ hMN.vanKampen_of_mem hm trivial H⟩⟩
  obtain ⟨hsys, hMad⟩ := (isMAdhesive_regularMono_iff hQ.hasPullback_of_regularMono).mpr
    ⟨hQ.hasPushout_of_regularMono, hQ.vanKampen_of_regularMono⟩
  exact (isMAdhesive_iff_isMNAdhesive_top hsys fun _ _ f hf ↦ by
    rw [mem_splitMonomorphisms_iff] at hf; exact ⟨⟨RegularMono.ofIsSplitMono f⟩⟩).mp hMad

end MAdhesivity

end Papers.arxiv_2401_12638
