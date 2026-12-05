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
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Equalizers
public import Papers.arxiv_2405_11038.Context

import TauCeti.CategoryTheory.EffectiveEpi.Descent
import PaperLib.CategoryTheory.Logic.ClassifierAlgebra
import PaperLib.CategoryTheory.MorphismProperty.RegularFactorization
import Mathlib.CategoryTheory.Sites.RegularEpi
import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Duals of Elementary Topoi as Non-Pointed Contexts (`arXiv:2405.11038`, Section 3)

This module formalizes the dual-topos class of examples from Section 3 (line 219) of
Andrea Cappelletti and Andrea Montoli, *Homological lemmas in a non-pointed context*
(`arXiv:2405.11038`, `non-pointed_hom_lemmas_revised.tex`):

For an elementary topos $\mathcal{E}$ (more generally, an adhesive category with finite limits and
finite colimits), the opposite category $\mathcal{E}^{\mathrm{op}}$ is a regular,
Bourn-protomodular category in which the canonical zero subcategory
$\mathcal{Z} = \mathrm{regularQuotientsOfInitial}\,\mathcal{E}^{\mathrm{op}}$ consists precisely of
those objects $Z \in \mathcal{E}^{\mathrm{op}}$ admitting a monomorphism $Z \rightarrowtail 1$ in
$\mathcal{E}$. Moreover, the unique morphism $0 \to 1$ in $\mathcal{E}^{\mathrm{op}}$ is a regular
epimorphism whenever $\mathcal{E}$ has monomorphic initial maps (`InitialMonoClass`), and two
objects of $\mathcal{E}^{\mathrm{op}}$ have isomorphic zero parts if and only if they determine the
same truth value (propositional support subobject of $1$, or equivalently classifying morphism
$1 \to \Omega$) in $\mathcal{E}$.

We establish both the general adhesive/topos theorems and concrete unconditional realizations for:
- `(Type u)ᵒᵖ` (the dual of the elementary topos of sets, equivalent to complete atomic Boolean
  algebras),
- `(Dᵒᵖ ⥤ Type w)ᵒᵖ` (duals of presheaf elementary topoi, including the intuitionistic Sierpiński
  presheaf topos `((Fin 2)ᵒᵖ ⥤ Type 0)ᵒᵖ` with three distinct truth values), and
- `(Sheaf J (Type w))ᵒᵖ` (duals of Grothendieck sheaf topoi on essentially small sites).

## Main declarations

- `Papers.arxiv_2405_11038.Adhesive.instRegularOp`,
  `Papers.arxiv_2405_11038.Adhesive.isBournProtomodular_op`,
  `Papers.arxiv_2405_11038.Adhesive.isRegularEpi_op_iff_mono`,
  `Papers.arxiv_2405_11038.Adhesive.isRegularEpi_unop_iff_mono`:
  regularity, Bourn protomodularity, and regular-epimorphism characterizations for `Eᵒᵖ` over an
  adhesive category `E`.
- `Papers.arxiv_2405_11038.mem_regularQuotientsOfInitial_op_iff`,
  `Papers.arxiv_2405_11038.mem_regularQuotientsOfInitial_op_iff_mono_terminal_from`,
  `Papers.arxiv_2405_11038.mem_regularQuotientsOfInitial_op_iff_subsingleton_hom`,
  `Papers.arxiv_2405_11038.isRegularEpi_initial_to_terminal_op`,
  `Papers.arxiv_2405_11038.instIsZeroSubcategoryRegularQuotientsOfInitialOp`:
  characterization of the zero subcategory $\mathcal{Z} = \{Z \in \mathcal{E}^{\mathrm{op}} \mid
  \exists\, Z \rightarrowtail 1\text{ in }\mathcal{E}\}$ and regular epimorphy of $0 \to 1$ in
  $\mathcal{E}^{\mathrm{op}}$.
- `Papers.arxiv_2405_11038.truthValueSubobject`,
  `Papers.arxiv_2405_11038.truthValueHom`,
  `Papers.arxiv_2405_11038.truthValueSubobject_eq_mk_factorisation`,
  `Papers.arxiv_2405_11038.nonempty_zeroPart_op_iso_iff_truthValueSubobject_eq`,
  `Papers.arxiv_2405_11038.nonempty_zeroPart_op_iso_iff_truthValueHom_eq`:
  truth-value subobject in `Subobject (⊤_ E)` (given by the monomorphic part of the regular
  epi-mono factorization of `A ⟶ ⊤_ E`), its classifying morphism `⊤_ E ⟶ Ω`, and the equivalence
  between having isomorphic zero parts in `Eᵒᵖ` and determining the same truth value in `E`.
- `Papers.arxiv_2405_11038.isBournProtomodular_typeOp`,
  `Papers.arxiv_2405_11038.mem_regularQuotientsOfInitial_typeOp_iff_subsingleton`,
  `Papers.arxiv_2405_11038.nonempty_zeroPart_typeOp_iso_iff_nonempty_iff`,
  `Papers.arxiv_2405_11038.isBournProtomodular_presheafOp`,
  `Papers.arxiv_2405_11038.nonempty_zeroPart_presheafOp_iso_iff_truthValueHom_eq`,
  `Papers.arxiv_2405_11038.regular_sheafOp`,
  `Papers.arxiv_2405_11038.isBournProtomodular_sheafOp`,
  `Papers.arxiv_2405_11038.regular_and_isBournProtomodular_sheafOp_of_essentiallySmall`,
  `Papers.arxiv_2405_11038.exists_three_pairwise_nonIso_zeroParts_sierpinskiOp`:
  concrete instantiations on `(Type u)ᵒᵖ`, `(Dᵒᵖ ⥤ Type w)ᵒᵖ`, `(Sheaf J (Type w))ᵒᵖ`, and a
  three-truth-value intuitionistic separation witness in `((Fin 2)ᵒᵖ ⥤ Type 0)ᵒᵖ`.

## Source correspondence

Corresponds to `non-pointed_hom_lemmas_revised.tex`:
- Section 3 ("Examples", line 219): dual categories $\mathcal{E}^{\mathrm{op}}$ of elementary
  topoi, characterization of $\mathcal{Z} = \{Z \in \mathcal{E}^{\mathrm{op}} \mid \exists\,
  Z \rightarrowtail 1\text{ in }\mathcal{E}\}$, and characterization of objects with the same zero
  part via equality of truth values in $\mathcal{E}$.

## Formalization Notes

None.
-/

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite

namespace Papers.arxiv_2405_11038

/-! ### 1. Regularity and Bourn Protomodularity of `Eᵒᵖ` for Adhesive Categories -/

namespace Adhesive

section OppositeRegularAndProtomodular

variable {E : Type u} [Category.{v} E]

/-- In any category in which every monomorphism is regular (such as any adhesive category or any
category admitting a subobject classifier), `f.op` is a regular epimorphism in `Eᵒᵖ` if and only if
`f` is a monomorphism in `E`. -/
theorem isRegularEpi_op_iff_mono [IsRegularMonoCategory E] {X Y : E} (f : X ⟶ Y) :
    IsRegularEpi f.op ↔ Mono f := by
  rw [isRegularEpi_op_iff_isRegularMono]
  exact ⟨fun hf ↦ hf.regularMono.some.mono, fun _ ↦ IsRegularMonoCategory.regularMonoOfMono f⟩

/-- In the opposite `Eᵒᵖ` of any category `E` in which every monomorphism is regular, a morphism
`f : X ⟶ Y` is a regular epimorphism if and only if `f.unop : Y.unop ⟶ X.unop` is a monomorphism in
`E`. -/
theorem isRegularEpi_unop_iff_mono [IsRegularMonoCategory E] {X Y : Eᵒᵖ} (f : X ⟶ Y) :
    IsRegularEpi f ↔ Mono f.unop := by
  rw [← isRegularMono_unop_iff_isRegularEpi]
  exact ⟨fun hf ↦ hf.regularMono.some.mono, fun _ ↦ IsRegularMonoCategory.regularMonoOfMono f.unop⟩

/-- The opposite category `Eᵒᵖ` of any adhesive category `E` with finite limits and finite colimits
is a regular category: finite limits in `Eᵒᵖ` are dual to finite colimits in `E`, coequalizers in
`Eᵒᵖ` are dual to equalizers in `E`, regular epimorphisms in `Eᵒᵖ` are opposites of monomorphisms in
`E`, and pullback stability in `Eᵒᵖ` follows from pushout stability of monomorphisms in `E`. -/
noncomputable scoped instance instRegularOp
    [CategoryTheory.Adhesive E] [HasFiniteLimits E] [HasFiniteColimits E] :
    Regular Eᵒᵖ where
  hasCoequalizer_of_isKernelPair _ := inferInstance
  regularEpiIsStableUnderBaseChange :=
    { of_isPullback {P A B S f g f' g'} sq hg := by
        rw [MorphismProperty.regularEpi_iff] at hg ⊢
        have hg_mono : Mono g.unop := (isRegularEpi_unop_iff_mono g).mp hg
        have hpo : IsPushout f.unop g.unop g'.unop f'.unop := sq.unop
        have hg'_mono : Mono g'.unop :=
          CategoryTheory.Adhesive.mono_of_isPushout_of_mono_right hpo
        exact (isRegularEpi_unop_iff_mono g').mpr hg'_mono }

private lemma isPullback_back_right_of_pushout_iso [CategoryTheory.Adhesive E]
    {B E₀ X Y P₁ P₂ : E} {p : B ⟶ X} {p' : B ⟶ Y} {g : B ⟶ E₀} {v : Y ⟶ X}
    {i₁ : X ⟶ P₁} {i₂ : Y ⟶ P₂} {j₂ : E₀ ⟶ P₂} {vp : P₂ ⟶ P₁}
    [Mono p] [Mono p'] [Mono vp]
    (hpv : p' ≫ v = p) (hvi : v ≫ i₁ = i₂ ≫ vp) (hpo₂ : IsPushout p' g i₂ j₂) :
    IsPullback p' (𝟙 B) v p := by
  have hpb₂ : IsPullback p' g i₂ j₂ :=
    CategoryTheory.Adhesive.isPullback_of_isPushout_of_mono_left hpo₂
  have hcomm : p' ≫ v = 𝟙 B ≫ p := by rw [id_comp, hpv]
  refine IsPullback.of_isLimit' ⟨hcomm⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun s ↦ s.snd) (fun s ↦ ?_) (fun s ↦ comp_id s.snd)
    (fun s m _ hm₂ ↦ by simpa using hm₂)
  let a : s.pt ⟶ Y := s.fst
  let b : s.pt ⟶ B := s.snd
  have hab : a ≫ v = b ≫ p := s.condition
  have hbp : (b ≫ p) ≫ i₁ = b ≫ (p' ≫ v) ≫ i₁ :=
    (assoc b p i₁).trans (congrArg (fun t ↦ b ≫ t ≫ i₁) hpv.symm)
  have h_eq : (a ≫ i₂) ≫ vp = ((b ≫ g) ≫ j₂) ≫ vp := by
    calc
      (a ≫ i₂) ≫ vp = a ≫ (i₂ ≫ vp) := assoc _ _ _
      _ = a ≫ (v ≫ i₁) := by rw [hvi]
      _ = (a ≫ v) ≫ i₁ := (assoc _ _ _).symm
      _ = (b ≫ p) ≫ i₁ := by rw [hab]
      _ = b ≫ (p' ≫ v) ≫ i₁ := hbp
      _ = b ≫ p' ≫ (v ≫ i₁) := by simp only [assoc]
      _ = b ≫ p' ≫ i₂ ≫ vp := by rw [hvi]
      _ = (b ≫ (p' ≫ i₂)) ≫ vp := by simp only [assoc]
      _ = (b ≫ (g ≫ j₂)) ≫ vp := by rw [hpo₂.w]
      _ = ((b ≫ g) ≫ j₂) ≫ vp := by simp only [assoc]
  have h_eq' : a ≫ i₂ = (b ≫ g) ≫ j₂ := (cancel_mono vp).mp h_eq
  let k : s.pt ⟶ B := hpb₂.lift a (b ≫ g) h_eq'
  have hk_fst : k ≫ p' = a := hpb₂.lift_fst _ _ _
  have hk_eq : k = b := by
    apply (cancel_mono p).mp
    calc
      k ≫ p = k ≫ (p' ≫ v) := congrArg (k ≫ ·) hpv.symm
      _ = (k ≫ p') ≫ v := (assoc _ _ _).symm
      _ = a ≫ v := by rw [hk_fst]
      _ = b ≫ p := hab
  change b ≫ p' = a
  rw [← hk_eq, hk_fst]

/-- **Bourn Protomodularity of `Eᵒᵖ` for Adhesive Categories**: if `E` is an adhesive category with
pushouts, then its opposite category `Eᵒᵖ` has pullbacks and is Bourn-protomodular.

In `E`, points over `op B` correspond to split monomorphisms out of `B`, base change along `g.op`
corresponds to pushout along `g`, and the Van Kampen property for pushouts along monomorphisms
implies that an isomorphism between pushouts pulls back to an isomorphism between the domains. -/
theorem isBournProtomodular_op [CategoryTheory.Adhesive E] [HasPushouts E] :
    IsBournProtomodular Eᵒᵖ := by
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
  have hf_pb : IsPullback p' (𝟙 B) v p :=
    isPullback_back_right_of_pushout_iso hpv hvi hpo₂
  have hg_pb : IsPullback g (𝟙 B) (𝟙 E₀) g :=
    IsPullback.of_vert_isIso ⟨by rw [comp_id, id_comp]⟩
  have hh_comm : CommSq i₂ v vp i₁ := ⟨hvi.symm⟩
  have hi_comm : CommSq j₂ (𝟙 E₀) vp j₁ := ⟨by rw [id_comp, hj]⟩
  have hfront : IsPullback i₂ v vp i₁ ∧ IsPullback j₂ (𝟙 E₀) vp j₁ :=
    ((CategoryTheory.Adhesive.van_kampen hpo₁) p' g i₂ j₂ (𝟙 B) v (𝟙 E₀) vp
      hf_pb hg_pb hh_comm hi_comm hpo₂.toCommSq).mp hpo₂
  have hv_iso : IsIso v := hfront.1.flip.isIso_fst_of_isIso
  have hu_hom_iso : IsIso u.hom := by
    have : IsIso v.op := inferInstance
    simpa [v] using this
  exact PtCat.isIso_of_isIso_hom u

end OppositeRegularAndProtomodular

end Adhesive

/-! ### 2. Zero Subcategory and Truth-Value Characterization in `Eᵒᵖ` -/

open scoped Adhesive

section SubterminalZeroSubcategory

variable {E : Type u} [Category.{v} E]

/-- In `Eᵒᵖ`, the canonical initial-to-`Z` morphism `initial.to Z : ⊥_ Eᵒᵖ ⟶ Z` is the opposite of
a morphism `Z.unop ⟶ ⊤_ E` precomposed with the terminal isomorphism `(⊥_ Eᵒᵖ).unop ≅ ⊤_ E`. -/
private lemma isRegularEpi_initial_to_op_iff_isRegularMono_terminal_from [HasTerminal E]
    (Z : Eᵒᵖ) :
    IsRegularEpi (initial.to Z) ↔ IsRegularMono (terminal.from Z.unop) := by
  let hTerm : IsTerminal (⊥_ Eᵒᵖ).unop := terminalUnopOfInitial initialIsInitial
  let eT : ⊤_ E ≅ (⊥_ Eᵒᵖ).unop := terminalIsTerminal.uniqueUpToIso hTerm
  have hcomm : 𝟙 Z.unop ≫ (initial.to Z).unop = terminal.from Z.unop ≫ eT.hom :=
    hTerm.hom_ext _ _
  have hcomm' : 𝟙 Z.unop ≫ terminal.from Z.unop = (initial.to Z).unop ≫ eT.symm.hom :=
    Subsingleton.elim _ _
  rw [← isRegularMono_unop_iff_isRegularEpi]
  exact ⟨fun h ↦ ⟨⟨RegularMono.ofArrowIso
      (Arrow.isoMk (Iso.refl Z.unop) eT.symm hcomm') h.regularMono.some⟩⟩,
    fun h ↦ ⟨⟨RegularMono.ofArrowIso (Arrow.isoMk (Iso.refl Z.unop) eT hcomm)
      h.regularMono.some⟩⟩⟩

/-- In `Eᵒᵖ` over any category `E` with a terminal object in which every monomorphism is regular
(in particular, any elementary topos), the class `regularQuotientsOfInitial Eᵒᵖ` consists precisely
of those objects `Z` admitting a monomorphism `Z.unop ⟶ ⊤_ E` in `E`:
$$\mathcal{Z} = \{Z \in \mathcal{E}^{\mathrm{op}} \mid \exists\, Z \rightarrowtail 1
\text{ in }\mathcal{E}\}.$$ -/
theorem mem_regularQuotientsOfInitial_op_iff [HasTerminal E] [IsRegularMonoCategory E]
    (Z : Eᵒᵖ) :
    regularQuotientsOfInitial Eᵒᵖ Z ↔ ∃ m : Z.unop ⟶ ⊤_ E, Mono m := by
  rw [regularQuotientsOfInitial_iff, isRegularEpi_initial_to_op_iff_isRegularMono_terminal_from]
  constructor
  · intro h
    exact ⟨terminal.from Z.unop, h.regularMono.some.mono⟩
  · rintro ⟨m, hm⟩
    have hm_eq : m = terminal.from Z.unop := Subsingleton.elim _ _
    rw [hm_eq] at hm
    exact IsRegularMonoCategory.regularMonoOfMono (terminal.from Z.unop)

/-- Equivalent characterization: `Z : Eᵒᵖ` lies in `regularQuotientsOfInitial Eᵒᵖ` if and only if
`terminal.from Z.unop : Z.unop ⟶ ⊤_ E` is a monomorphism in `E`. -/
theorem mem_regularQuotientsOfInitial_op_iff_mono_terminal_from [HasTerminal E]
    [IsRegularMonoCategory E] (Z : Eᵒᵖ) :
    regularQuotientsOfInitial Eᵒᵖ Z ↔ Mono (terminal.from Z.unop) := by
  rw [mem_regularQuotientsOfInitial_op_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ Subsingleton.elim m (terminal.from Z.unop) ▸ hm,
    fun hm ↦ ⟨terminal.from Z.unop, hm⟩⟩

/-- Equivalent characterization: `Z : Eᵒᵖ` lies in `regularQuotientsOfInitial Eᵒᵖ` if and only if
`Z.unop` is subterminal (`∀ W : E, Subsingleton (W ⟶ Z.unop)`). -/
theorem mem_regularQuotientsOfInitial_op_iff_subsingleton_hom [HasTerminal E]
    [IsRegularMonoCategory E] (Z : Eᵒᵖ) :
    regularQuotientsOfInitial Eᵒᵖ Z ↔ ∀ W : E, Subsingleton (W ⟶ Z.unop) := by
  rw [mem_regularQuotientsOfInitial_op_iff_mono_terminal_from]
  exact ⟨fun hm W ↦ ⟨fun u v ↦ (cancel_mono (terminal.from Z.unop)).mp (Subsingleton.elim _ _)⟩,
    fun h ↦ ⟨fun {W} u v _ ↦ (h W).elim u v⟩⟩

/-- In `Eᵒᵖ`, when `E` has initial and terminal objects, satisfies `InitialMonoClass E`, and has
every monomorphism regular (as in any elementary topos with an initial object), the canonical
morphism `initial.to (⊤_ Eᵒᵖ) : ⊥_ Eᵒᵖ ⟶ ⊤_ Eᵒᵖ` is a regular epimorphism. -/
theorem isRegularEpi_initial_to_terminal_op [HasInitial E] [HasTerminal E]
    [InitialMonoClass E] [IsRegularMonoCategory E] :
    IsRegularEpi (initial.to (⊤_ Eᵒᵖ)) := by
  have hInit : IsInitial (⊤_ Eᵒᵖ).unop := initialUnopOfTerminal terminalIsTerminal
  have hmono : Mono (terminal.from (⊤_ Eᵒᵖ).unop) := hInit.mono_from _
  exact (regularQuotientsOfInitial_iff (⊤_ Eᵒᵖ)).mp
    ((mem_regularQuotientsOfInitial_op_iff_mono_terminal_from (⊤_ Eᵒᵖ)).mpr hmono)

/-- For any adhesive category `E` with finite limits and finite colimits, the class
`regularQuotientsOfInitial Eᵒᵖ` forms the unique replete zero subcategory of `Eᵒᵖ`. -/
scoped instance instIsZeroSubcategoryRegularQuotientsOfInitialOp
    [CategoryTheory.Adhesive E] [HasFiniteLimits E] [HasFiniteColimits E] :
    IsZeroSubcategory (regularQuotientsOfInitial Eᵒᵖ) :=
  isZeroSubcategory_regularQuotientsOfInitial

end SubterminalZeroSubcategory

section TruthValueCharacterization

variable {E : Type u} [Category.{v} E]

/-- The **truth value** (propositional support subobject in `Subobject (⊤_ E)`) determined by an
object `A : E` in a category with a terminal object and images, defined as
`imageSubobject (terminal.from A)`.

When `E` is regular, `truthValueSubobject A` coincides with the monomorphic part of the regular
epi-mono factorization of `terminal.from A : A ⟶ ⊤_ E`. -/
noncomputable def truthValueSubobject [HasTerminal E] [HasImages E] (A : E) :
    Subobject (⊤_ E) :=
  imageSubobject (terminal.from A)

/-- Definitional unfolding of `truthValueSubobject`. -/
lemma truthValueSubobject_def [HasTerminal E] [HasImages E] (A : E) :
    truthValueSubobject A = imageSubobject (terminal.from A) :=
  rfl

/-- In a regular category `E`, `truthValueSubobject A` equals `Subobject.mk` of the monomorphic
part `(Regular.strongEpiMonoFactorisation (terminal.from A)).m` of the regular epi-mono
factorization of `A ⟶ ⊤_ E`. -/
theorem truthValueSubobject_eq_mk_factorisation [Regular E] (A : E) :
    truthValueSubobject A =
      Subobject.mk (Regular.strongEpiMonoFactorisation (terminal.from A)).m := by
  let F := Regular.strongEpiMonoFactorisation (terminal.from A)
  exact (Subobject.mk_eq_imageSubobject_of_mono F.e F.m F.fac).symm

/-- In a category `E` with finite limits, images, and a subobject classifier `Ω E`, the classifying
morphism `⊤_ E ⟶ HasSubobjectClassifier.Ω E` of `truthValueSubobject A`. -/
noncomputable def truthValueHom [HasFiniteLimits E] [HasImages E] [HasSubobjectClassifier E]
    (A : E) : ⊤_ E ⟶ HasSubobjectClassifier.Ω E :=
  HasSubobjectClassifier.χ (truthValueSubobject A).arrow

/-- Definitional unfolding of `truthValueHom`. -/
lemma truthValueHom_def [HasFiniteLimits E] [HasImages E] [HasSubobjectClassifier E] (A : E) :
    truthValueHom A = HasSubobjectClassifier.χ (truthValueSubobject A).arrow :=
  rfl

/-- Two objects `A, B : E` determine the same truth-value subobject in `Subobject (⊤_ E)` if and
only if their classifying morphisms `truthValueHom A, truthValueHom B : ⊤_ E ⟶ Ω E` are equal. -/
theorem truthValueSubobject_eq_iff_truthValueHom_eq [HasFiniteLimits E] [HasImages E]
    [HasSubobjectClassifier E] (A B : E) :
    truthValueSubobject A = truthValueSubobject B ↔ truthValueHom A = truthValueHom B := by
  let 𝒞 : Subobject.Classifier E := HasSubobjectClassifier.exists_classifier.some
  change truthValueSubobject A = truthValueSubobject B ↔
    (𝒞.predEquiv (⊤_ E)).symm (truthValueSubobject A) =
      (𝒞.predEquiv (⊤_ E)).symm (truthValueSubobject B)
  exact ((𝒞.predEquiv (⊤_ E)).symm.apply_eq_iff_eq).symm

/-- Key bridge lemma: in an adhesive category `E` with finite limits, finite colimits, and images,
for every object `A : E`, the zero part of `op A` in `Eᵒᵖ` un-ops to an object isomorphic to
`image (terminal.from A)` over `⊤_ E`. -/
private lemma zeroPart_op_iso_image [CategoryTheory.Adhesive E] [HasFiniteLimits E]
    [HasFiniteColimits E] [HasImages E] (A : E) :
    ∃ i : ((zeroFunctor (regularQuotientsOfInitial Eᵒᵖ)).obj (op A)).unop ≅
        image (terminal.from A),
      i.hom ≫ image.ι (terminal.from A) =
        terminal.from ((zeroFunctor (regularQuotientsOfInitial Eᵒᵖ)).obj (op A)).unop := by
  let Z0 : ObjectProperty Eᵒᵖ := regularQuotientsOfInitial Eᵒᵖ
  let ZA : E := ((zeroFunctor Z0).obj (op A)).unop
  let εA_op : (zeroFunctor Z0).obj (op A) ⟶ op A := (zeroCounit Z0).app (op A)
  have hmono_ε : Mono εA_op := mono_zeroCounit_app Z0 (op A)
  let q : A ⟶ ZA := εA_op.unop
  have hepi_q : Epi q := inferInstanceAs (Epi εA_op.unop)
  have hstrong_q : StrongEpi q := strongEpi_of_epi q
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

/-- **Truth-Value Characterization of Zero Parts in `Eᵒᵖ`** (`arXiv:2405.11038`, Section 3,
line 219): over an adhesive category `E` with finite limits, finite colimits, and images (in
particular any adhesive elementary topos with finite colimits, such as `Type u`, `Dᵒᵖ ⥤ Type w`, or
`Sheaf J (Type w)`), two objects `op A` and `op B` of `Eᵒᵖ` have isomorphic zero parts if and only
if `A` and `B` determine the same truth-value subobject `truthValueSubobject A =
truthValueSubobject B` in `Subobject (⊤_ E)`. -/
theorem nonempty_zeroPart_op_iso_iff_truthValueSubobject_eq [CategoryTheory.Adhesive E]
    [HasFiniteLimits E] [HasFiniteColimits E] [HasImages E] (A B : E) :
    Nonempty ((zeroFunctor (regularQuotientsOfInitial Eᵒᵖ)).obj (op A) ≅
      (zeroFunctor (regularQuotientsOfInitial Eᵒᵖ)).obj (op B)) ↔
      truthValueSubobject A = truthValueSubobject B := by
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

/-- **Classifier-Morphism Form of the Truth-Value Characterization** (`arXiv:2405.11038`,
Section 3, line 219): over an adhesive elementary topos `E` with finite colimits and images (or
more generally `[CategoryTheory.Adhesive E] [HasFiniteLimits E] [HasFiniteColimits E] [HasImages E]
[HasSubobjectClassifier E]`), two objects `op A` and `op B` of `Eᵒᵖ` have isomorphic zero parts if
and only if `A` and `B` determine the same classifying truth-value morphism
`truthValueHom A = truthValueHom B : ⊤_ E ⟶ Ω E`. -/
theorem nonempty_zeroPart_op_iso_iff_truthValueHom_eq [CategoryTheory.Adhesive E]
    [HasFiniteLimits E] [HasFiniteColimits E] [HasImages E] [HasSubobjectClassifier E] (A B : E) :
    Nonempty ((zeroFunctor (regularQuotientsOfInitial Eᵒᵖ)).obj (op A) ≅
      (zeroFunctor (regularQuotientsOfInitial Eᵒᵖ)).obj (op B)) ↔
      truthValueHom A = truthValueHom B := by
  rw [nonempty_zeroPart_op_iso_iff_truthValueSubobject_eq,
    truthValueSubobject_eq_iff_truthValueHom_eq]

end TruthValueCharacterization

/-! ### 3. Concrete Elementary Topos Dual Realizations -/

section ConcreteToposDuals

/-- `(Type u)ᵒᵖ` (the dual of the elementary topos `Type u` of sets) is Bourn-protomodular
(contrasting with `Type u`, which is not protomodular). -/
theorem isBournProtomodular_typeOp : IsBournProtomodular (Type u)ᵒᵖ :=
  Adhesive.isBournProtomodular_op

/-- In `(Type u)ᵒᵖ`, the unique morphism from the initial object to the terminal object is a
regular epimorphism. -/
theorem isRegularEpi_initial_to_terminal_typeOp :
    IsRegularEpi (initial.to (⊤_ (Type u)ᵒᵖ)) :=
  isRegularEpi_initial_to_terminal_op

/-- An object `Z : (Type u)ᵒᵖ` belongs to the zero subcategory
`regularQuotientsOfInitial (Type u)ᵒᵖ` if and only if the underlying set `Z.unop` is a
`Subsingleton` (i.e., empty or a singleton). -/
theorem mem_regularQuotientsOfInitial_typeOp_iff_subsingleton (Z : (Type u)ᵒᵖ) :
    regularQuotientsOfInitial (Type u)ᵒᵖ Z ↔ Subsingleton Z.unop := by
  rw [mem_regularQuotientsOfInitial_op_iff_subsingleton_hom]
  constructor
  · intro h
    exact ⟨fun x y ↦ ConcreteCategory.congr_hom
      ((h PUnit.{u + 1}).elim (TypeCat.ofHom fun _ ↦ x) (TypeCat.ofHom fun _ ↦ y)) PUnit.unit⟩
  · intro h W
    exact ⟨fun u v ↦ ConcreteCategory.hom_ext _ _ fun w ↦ h.elim (u w) (v w)⟩

/-- Two objects `op A, op B : (Type u)ᵒᵖ` have isomorphic zero parts if and only if `A` and `B`
have the same inhabitation truth value (`Nonempty A ↔ Nonempty B`). -/
theorem nonempty_zeroPart_typeOp_iso_iff_nonempty_iff (A B : Type u) :
    Nonempty ((zeroFunctor (regularQuotientsOfInitial (Type u)ᵒᵖ)).obj (op A) ≅
      (zeroFunctor (regularQuotientsOfInitial (Type u)ᵒᵖ)).obj (op B)) ↔
      (Nonempty A ↔ Nonempty B) := by
  rw [nonempty_zeroPart_op_iso_iff_truthValueSubobject_eq]
  have htop : ∀ {X : Type u}, Nonempty X → truthValueSubobject X = ⊤ := fun {X} ⟨x⟩ ↦ by
    refine top_unique ?_
    let pt : ((⊤ : Subobject (⊤_ (Type u))) : Type u) ⟶ X := TypeCat.ofHom fun _ ↦ x
    have hfac : (truthValueSubobject X).Factors (pt ≫ terminal.from X) := by
      rw [truthValueSubobject_def]
      exact imageSubobject_factors_comp_self (terminal.from X) pt
    have hcomp : pt ≫ terminal.from X = (⊤ : Subobject (⊤_ (Type u))).arrow :=
      Subsingleton.elim _ _
    rw [hcomp] at hfac
    exact Subobject.le_of_factors hfac
  have hbot : ∀ {X : Type u}, ¬ Nonempty X → truthValueSubobject X = ⊥ := fun {X} hX ↦ by
    rw [eq_bot_iff]
    have hsub : IsEmpty (truthValueSubobject X : Type u) := ⟨fun z ↦ by
      have hsurj : Epi (factorThruImageSubobject (terminal.from X)) := inferInstance
      obtain ⟨x, _⟩ := (epi_iff_surjective _).mp hsurj z
      exact hX ⟨x⟩⟩
    have hInit : IsInitial (truthValueSubobject X : Type u) :=
      IsInitial.ofUniqueHom (fun _ ↦ TypeCat.ofHom hsub.elim)
        (fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ hsub.elim z)
    exact Subobject.le_of_comm (hInit.to _) (hInit.hom_ext _ _)
  have hbot_ne_top : (⊥ : Subobject (⊤_ (Type u))) ≠ ⊤ := by
    intro hbt
    have h1 : truthValueSubobject PEmpty.{u + 1} = ⊥ := hbot (fun ⟨x⟩ ↦ x.elim)
    have h2 : truthValueSubobject PUnit.{u + 1} = ⊤ := htop ⟨PUnit.unit⟩
    have heq : truthValueSubobject PEmpty.{u + 1} = truthValueSubobject PUnit.{u + 1} :=
      h1.trans (hbt.trans h2.symm)
    let iso : image (terminal.from PEmpty.{u + 1}) ≅ image (terminal.from PUnit.{u + 1}) :=
      Subobject.isoOfMkEqMk _ _ heq
    let y₀ : image (terminal.from PUnit.{u + 1}) :=
      factorThruImage (terminal.from PUnit.{u + 1}) PUnit.unit
    have hsurj : Epi (factorThruImage (terminal.from PEmpty.{u + 1})) := inferInstance
    obtain ⟨x, _⟩ := (epi_iff_surjective _).mp hsurj (iso.inv y₀)
    exact x.elim
  by_cases hA : Nonempty A <;> by_cases hB : Nonempty B
  · simp [htop hA, htop hB, hA, hB]
  · simp [htop hA, hbot hB, hA, hB, Ne.symm hbot_ne_top]
  · simp [hbot hA, htop hB, hA, hB, hbot_ne_top]
  · simp [hbot hA, hbot hB, hA, hB]

/-- For any category `D`, `(Dᵒᵖ ⥤ Type w)ᵒᵖ` is Bourn-protomodular. -/
theorem isBournProtomodular_presheafOp {D : Type u} [Category.{v} D] :
    IsBournProtomodular (Dᵒᵖ ⥤ Type w)ᵒᵖ :=
  Adhesive.isBournProtomodular_op

/-- On an essentially small category `D`, `(Dᵒᵖ ⥤ Type w)ᵒᵖ` is the dual of the presheaf elementary
topos `Dᵒᵖ ⥤ Type w` and two objects `op F, op G` have isomorphic zero parts if and only if they
determine the same classifying truth-value morphism in `Dᵒᵖ ⥤ Type w`. -/
theorem nonempty_zeroPart_presheafOp_iso_iff_truthValueHom_eq {D : Type u} [Category.{v} D]
    [EssentiallySmall.{w} D] (F G : Dᵒᵖ ⥤ Type w) :
    Nonempty ((zeroFunctor (regularQuotientsOfInitial (Dᵒᵖ ⥤ Type w)ᵒᵖ)).obj (op F) ≅
      (zeroFunctor (regularQuotientsOfInitial (Dᵒᵖ ⥤ Type w)ᵒᵖ)).obj (op G)) ↔
      truthValueHom F = truthValueHom G :=
  nonempty_zeroPart_op_iso_iff_truthValueHom_eq F G

/-- For any Grothendieck site `(D, J)` admitting sheafification in `Type w`, `(Sheaf J (Type w))ᵒᵖ`
is a regular category. -/
theorem regular_sheafOp {D : Type u} [Category.{v} D] (J : GrothendieckTopology D)
    [HasSheafify J (Type w)] : Regular (Sheaf J (Type w))ᵒᵖ :=
  inferInstance

/-- For any Grothendieck site `(D, J)` admitting sheafification in `Type w`, `(Sheaf J (Type w))ᵒᵖ`
is Bourn-protomodular. -/
theorem isBournProtomodular_sheafOp {D : Type u} [Category.{v} D] (J : GrothendieckTopology D)
    [HasSheafify J (Type w)] : IsBournProtomodular (Sheaf J (Type w))ᵒᵖ :=
  Adhesive.isBournProtomodular_op

/-- On any `w`-essentially small Grothendieck site `(D, J)`, `Sheaf J (Type w)` admits
sheafification (`HasSheafify J (Type w)`) and images (`HasImages (Sheaf J (Type w))`), so
`(Sheaf J (Type w))ᵒᵖ` is regular and Bourn-protomodular, `0 ⟶ 1` is a regular epimorphism, its zero
subcategory is `regularQuotientsOfInitial (Sheaf J (Type w))ᵒᵖ`, and two objects `op F, op G` have
isomorphic zero parts if and only if they determine the same classifying truth-value morphism in
`Sheaf J (Type w)`. -/
theorem regular_and_isBournProtomodular_sheafOp_of_essentiallySmall {D : Type u} [Category.{v} D]
    [EssentiallySmall.{w} D] (J : GrothendieckTopology D) :
    ∃ (_ : HasSheafify J (Type w)) (_ : HasImages (Sheaf J (Type w))),
      IsElementaryTopos (Sheaf J (Type w)) ∧
      Regular (Sheaf J (Type w))ᵒᵖ ∧
      IsBournProtomodular (Sheaf J (Type w))ᵒᵖ ∧
      IsRegularEpi (initial.to (⊤_ (Sheaf J (Type w))ᵒᵖ)) ∧
      IsZeroSubcategory (regularQuotientsOfInitial (Sheaf J (Type w))ᵒᵖ) ∧
      ∀ F G : Sheaf J (Type w),
        (Nonempty ((zeroFunctor (regularQuotientsOfInitial (Sheaf J (Type w))ᵒᵖ)).obj (op F) ≅
          (zeroFunctor (regularQuotientsOfInitial (Sheaf J (Type w))ᵒᵖ)).obj (op G)) ↔
          truthValueHom F = truthValueHom G) := by
  let J' : GrothendieckTopology (SmallModel D) :=
    (equivSmallModel D).inverse.inducedTopology J
  let eqv : Sheaf J' (Type w) ≌ Sheaf J (Type w) :=
    ((equivSmallModel D).sheafCongr J J' (Type w)).symm
  let _ : eqv.functor.IsEquivalence := eqv.isEquivalence_functor
  have hsh : HasSheafify J (Type w) := hasSheafifyEssentiallySmallSite J (Type w)
  have _ : HasStrongEpiMonoFactorisations (Sheaf J' (Type w)) :=
    HasStrongEpiMonoFactorisations.mk fun {X Y} f ↦
      let _ : Epi (Sheaf.toImage f) := inferInstance
      let _ : StrongEpi (Sheaf.toImage f) := strongEpi_of_epi _
      { I := Sheaf.image f
        m := Sheaf.imageι f
        e := Sheaf.toImage f
        fac := Sheaf.toImage_ι f }
  have _ : HasStrongEpiMonoFactorisations (Sheaf J (Type w)) :=
    Functor.hasStrongEpiMonoFactorisations_imp_of_isEquivalence eqv.functor
  exact ⟨hsh, inferInstance, inferInstance, inferInstance, Adhesive.isBournProtomodular_op,
    isRegularEpi_initial_to_terminal_op, inferInstance,
    fun F G ↦ nonempty_zeroPart_op_iso_iff_truthValueHom_eq F G⟩

/-- **Intuitionistic Three-Truth-Value Witness**: in the dual `((Fin 2)ᵒᵖ ⥤ Type 0)ᵒᵖ` of the
Sierpiński presheaf elementary topos `(Fin 2)ᵒᵖ ⥤ Type 0`, there exist three objects whose zero
parts are pairwise non-isomorphic (corresponding to the three distinct truth values `0 < 1 < 2` of
`Subobject (⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0)) ≃o Fin 3`). -/
theorem exists_three_pairwise_nonIso_zeroParts_sierpinskiOp :
    ∃ A₀ A₁ A₂ : (Fin 2)ᵒᵖ ⥤ Type 0,
      IsEmpty ((zeroFunctor (regularQuotientsOfInitial ((Fin 2)ᵒᵖ ⥤ Type 0)ᵒᵖ)).obj (op A₀) ≅
        (zeroFunctor (regularQuotientsOfInitial ((Fin 2)ᵒᵖ ⥤ Type 0)ᵒᵖ)).obj (op A₁)) ∧
      IsEmpty ((zeroFunctor (regularQuotientsOfInitial ((Fin 2)ᵒᵖ ⥤ Type 0)ᵒᵖ)).obj (op A₀) ≅
        (zeroFunctor (regularQuotientsOfInitial ((Fin 2)ᵒᵖ ⥤ Type 0)ᵒᵖ)).obj (op A₂)) ∧
      IsEmpty ((zeroFunctor (regularQuotientsOfInitial ((Fin 2)ᵒᵖ ⥤ Type 0)ᵒᵖ)).obj (op A₁) ≅
        (zeroFunctor (regularQuotientsOfInitial ((Fin 2)ᵒᵖ ⥤ Type 0)ᵒᵖ)).obj (op A₂)) := by
  let e := subobjectTerminalSierpinskiOrderIsoFin3
  let S₀ : Subobject (⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0)) := e.symm 0
  let S₁ : Subobject (⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0)) := e.symm 1
  let S₂ : Subobject (⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0)) := e.symm 2
  have htv (S : Subobject (⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0))) :
      truthValueSubobject (S : (Fin 2)ᵒᵖ ⥤ Type 0) = S := by
    have harr : terminal.from (S : (Fin 2)ᵒᵖ ⥤ Type 0) = S.arrow := Subsingleton.elim _ _
    rw [truthValueSubobject_def, harr,
      ← Subobject.mk_eq_imageSubobject_of_mono (𝟙 (S : (Fin 2)ᵒᵖ ⥤ Type 0)) S.arrow (id_comp _),
      Subobject.mk_arrow]
  have hne {i j : Fin 3} (hij : i ≠ j) :
      IsEmpty ((zeroFunctor (regularQuotientsOfInitial ((Fin 2)ᵒᵖ ⥤ Type 0)ᵒᵖ)).obj
          (op (e.symm i : (Fin 2)ᵒᵖ ⥤ Type 0)) ≅
        (zeroFunctor (regularQuotientsOfInitial ((Fin 2)ᵒᵖ ⥤ Type 0)ᵒᵖ)).obj
          (op (e.symm j : (Fin 2)ᵒᵖ ⥤ Type 0))) := by
    rw [← not_nonempty_iff, nonempty_zeroPart_op_iso_iff_truthValueSubobject_eq, htv, htv]
    exact fun h ↦ hij (e.symm.injective h)
  exact ⟨S₀, S₁, S₂, hne (by decide), hne (by decide), hne (by decide)⟩

end ConcreteToposDuals

end Papers.arxiv_2405_11038
