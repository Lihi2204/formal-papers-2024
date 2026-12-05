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

public import Papers.arxiv_2401_12638.Constructions
public import Papers.arxiv_2401_12638.PreadhesiveMorphisms
public import Papers.arxiv_2401_12638.UnionsToAdhesivity

import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Types.Monomorphisms

/-!
# From $\mathcal{M},\mathcal{N}$-Adhesivity to $\mathcal{M},\mathcal{N}$-Unions

This module formalizes Section 5 of `arXiv:2401.12638` (`main.tex:1092-1411`): codiagonals as
coequalizers and kernel equalizers (`rem:coeq`), existence of cokernel pairs and factorizations
(`lem:fact`), closure under $\mathcal{M},\mathcal{N}$-unions (`thm:secondo`), binary suprema in
$\mathcal{M}$-adhesive categories (`cor:made` with Erratum #3), and the characterization
corollaries (`cor:equiv`, `cor:mequiv` with Erratum #4, and `rem:ex`), all under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2401_12638.isColimitCodiagonalCofork`,
  `Papers.arxiv_2401_12638.isEqualizer_of_isPullback_codiagonal`: coequalizer and equalizer
  properties of codiagonals of self-pushouts.
- `Papers.arxiv_2401_12638.hasPushout_self_of_isMNUnion`,
  `Papers.arxiv_2401_12638.exists_epi_mem_factorization_of_isMNUnion`: existence of cokernel
  pairs and epi-$\mathcal{M}\cap\mathcal{N}$ factorizations for $\mathcal{M},\mathcal{N}$-unions.
- `Papers.arxiv_2401_12638.isClosedUnderMNUnions_of_isMNAdhesive`: closure of $\mathcal{M}$
  under $\mathcal{M},\mathcal{N}$-unions in an $\mathcal{M},\mathcal{N}$-adhesive category whose
  $\mathcal{M} \cap \mathcal{N}$ contains split monomorphisms and whose $\mathcal{N}$ contains
  $\mathcal{M},\mathcal{N}$-codiagonals.
- `Papers.arxiv_2401_12638.exists_sup_mem_subobjectPosetM_of_isMAdhesive`,
  `Papers.arxiv_2401_12638.not_cor_made_literal`: sharp repair and literal counterexample for
  binary suprema in $\mathsf{Sub}_{\mathcal{M}}(X)$.
- `Papers.arxiv_2401_12638.isMNAdhesive_iff_le_nadhesive_and_isClosedUnderMNUnions`,
  `Papers.arxiv_2401_12638.exists_sup_subobject_of_le_adhesiveMorphisms`,
  `Papers.arxiv_2401_12638.isMAdhesive_tfae`,
  `Papers.arxiv_2401_12638.not_cor_mequiv_literal`: equivalence characterizations for
  $\mathcal{M},\mathcal{N}$- and $\mathcal{M}$-adhesivity and the literal counterexample when
  $\mathcal{M}$-pushout existence is omitted.

## Source correspondence

- Lemma `\label{rem:coeq}` (`main.tex:1108-1115`): `isColimitCodiagonalCofork`,
  `isLimitForkOfIsPullbackCodiagonal`, `isEqualizer_of_isPullback_codiagonal`,
  `isPullback_and_isEqualizer_of_codiagonal`
- Lemma `\label{lem:fact}` (`main.tex:1137-1246`): `hasPushout_self_of_isMNUnion`,
  `exists_epi_mem_factorization_of_isMNUnion`
- Theorem `\label{thm:secondo}` (`main.tex:1249-1381`): `isClosedUnderMNUnions_of_isMNAdhesive`
- Corollary `\label{cor:made}` (`main.tex:1384-1386`): `not_cor_made_literal`,
  `exists_sup_mem_subobjectPosetM_of_isMAdhesive`
- Corollary `\label{cor:equiv}` (`main.tex:1390-1395`):
  `isMNAdhesive_iff_le_nadhesive_and_isClosedUnderMNUnions`
- Corollary `\label{cor:mequiv}` (`main.tex:1400-1407`) & Remark `\label{rem:ex}`
  (`main.tex:1409-1411`): `not_cor_mequiv_literal`, `isMAdhesive_tfae`,
  `exists_sup_subobject_of_le_adhesiveMorphisms`

## Formalization Notes

- Corollary `\label{cor:made}` (`main.tex:1384-1386`) omits the hypothesis that $\mathcal{M}$
  contains all split monomorphisms (`not_cor_made_literal`); adding
  `splitMonomorphisms C ≤ M` yields `exists_sup_mem_subobjectPosetM_of_isMAdhesive`.
- Corollary `\label{cor:mequiv}` item (2) (`main.tex:1404`) literally requires every existing
  $\mathcal{M}$-pushout to be Van Kampen without requiring $\mathcal{M}$-pushouts to exist
  (`not_cor_mequiv_literal`); adding existence of $\mathcal{M}$-pushouts yields `isMAdhesive_tfae`.
- In the proof of `\label{thm:secondo}` (`main.tex:1257, 1296`), the bottom-left arrow printed as
  $u_2$ stands for $u_1 : N \to U$, the domain of $e_u$ printed as $Y$ stands for $U$, and the
  pullback property of the side squares $(m_1, u_2 \gg e_u, b \gg a, e_1)$ and
  $(m_2, u_2 \gg e_u, b \gg a, e_2)$ is deduced from the Van Kampen cube over
  $(u_1 \gg e_u, u_1 \gg e_u, e_1, e_2)$.
-/

public section

universe v u

namespace Papers.arxiv_2401_12638

open CategoryTheory CategoryTheory.Limits

/-! ### 1. Codiagonals as Coequalizers and Kernel Equalizers -/

section CodiagonalProperties

variable {C : Type u} [Category.{v} C]

/-- The codiagonal `codiagonal H : Q ⟶ Y` of a self-pushout square `H : IsPushout f f y₁ y₂`
is a split epimorphism. -/
theorem isSplitEpi_codiagonal {X Y Q : C} {f : X ⟶ Y} {y₁ y₂ : Y ⟶ Q}
    (H : IsPushout f f y₁ y₂) : IsSplitEpi (codiagonal H) :=
  ⟨⟨{ section_ := y₁, id := inl_codiagonal H }⟩⟩

/-- Every self-pushout codiagonal `codiagonal H : Q ⟶ Y` is a coequalizer of the two coprojections
`y₁, y₂ : Y ⟶ Q`. -/
noncomputable def isColimitCodiagonalCofork {X Y Q : C} {f : X ⟶ Y} {y₁ y₂ : Y ⟶ Q}
    (H : IsPushout f f y₁ y₂) :
    IsColimit (Cofork.ofπ (codiagonal H) ((inl_codiagonal H).trans (inr_codiagonal H).symm)) :=
  Cofork.IsColimit.mk _ (fun s ↦ y₁ ≫ s.π)
    (fun s ↦ H.hom_ext
      (by dsimp; rw [← Category.assoc, inl_codiagonal, Category.id_comp])
      (by dsimp; rw [← Category.assoc, inr_codiagonal, Category.id_comp, ← s.condition]))
    (fun _ m hm ↦ by
      dsimp at hm ⊢; rw [← hm, ← Category.assoc, inl_codiagonal, Category.id_comp])

/-- Any parallel-leg-commuting pair `(e₁, e₂)` into a self-pushout square `(f, f, y₁, y₂)`
satisfies `e₁ = e₂`. -/
theorem eq_of_comp_isPushout_self {X Y Q E : C} {f : X ⟶ Y} {y₁ y₂ : Y ⟶ Q}
    (H : IsPushout f f y₁ y₂) {e₁ e₂ : E ⟶ Y} (hw : e₁ ≫ y₁ = e₂ ≫ y₂) : e₁ = e₂ := by
  calc e₁ = e₁ ≫ y₁ ≫ codiagonal H := by rw [inl_codiagonal, Category.comp_id]
    _ = (e₂ ≫ y₂) ≫ codiagonal H := by rw [← Category.assoc, hw]
    _ = e₂ := by rw [Category.assoc, inr_codiagonal, Category.comp_id]

/-- If `(e₁, e₂)` is a pullback of the coprojections `(y₁, y₂)` of a self-pushout square `H`,
then `e₁` is an equalizer of `y₁` and `y₂`. -/
noncomputable def isLimitForkOfIsPullbackCodiagonal {X Y Q E : C} {f : X ⟶ Y} {y₁ y₂ : Y ⟶ Q}
    (H : IsPushout f f y₁ y₂) {e₁ e₂ : E ⟶ Y} (hpb : IsPullback e₁ e₂ y₁ y₂)
    (hw : e₁ ≫ y₁ = e₁ ≫ y₂ :=
      hpb.w.trans (congrArg (· ≫ y₂) (eq_of_comp_isPushout_self H hpb.w).symm)) :
    IsLimit (Fork.ofι e₁ hw) :=
  Fork.IsLimit.mk _ (fun s ↦ hpb.lift s.ι s.ι s.condition)
    (fun s ↦ hpb.lift_fst _ _ _)
    (fun _ _ hm ↦ by
      dsimp at hm
      exact hpb.hom_ext (hm.trans (hpb.lift_fst _ _ _).symm)
        (by rw [hpb.lift_snd, ← eq_of_comp_isPushout_self H hpb.w, hm]))

/-- If `(e₁, e₂)` is a pullback of the coprojections `(y₁, y₂)` of a self-pushout square
`H : IsPushout f f y₁ y₂`, then `e₁ = e₂`, `(e₁, e₁, y₁, y₂)` is a pullback, and `e₁` equalizes
`y₁` and `y₂`. -/
theorem isEqualizer_of_isPullback_codiagonal {X Y Q E : C} {f : X ⟶ Y} {y₁ y₂ : Y ⟶ Q}
    (H : IsPushout f f y₁ y₂) {e₁ e₂ : E ⟶ Y} (hpb : IsPullback e₁ e₂ y₁ y₂) :
    e₁ = e₂ ∧ IsPullback e₁ e₁ y₁ y₂ ∧
      ∀ (hw : e₁ ≫ y₁ = e₁ ≫ y₂), Nonempty (IsLimit (Fork.ofι e₁ hw)) := by
  have heq := eq_of_comp_isPushout_self H hpb.w
  exact ⟨heq, heq ▸ hpb, fun hw ↦ ⟨isLimitForkOfIsPullbackCodiagonal H hpb hw⟩⟩

/-- Specialization of `isEqualizer_of_isPullback_codiagonal` to the chosen pullback
`pullback y₁ y₂` in a category with pullbacks. -/
theorem isPullback_and_isEqualizer_of_codiagonal [HasPullbacks C]
    {X Y Q : C} {f : X ⟶ Y} {y₁ y₂ : Y ⟶ Q} (H : IsPushout f f y₁ y₂) :
    pullback.fst y₁ y₂ = pullback.snd y₁ y₂ ∧
      IsPullback (pullback.fst y₁ y₂) (pullback.fst y₁ y₂) y₁ y₂ ∧
      ∀ (hw : pullback.fst y₁ y₂ ≫ y₁ = pullback.fst y₁ y₂ ≫ y₂),
        Nonempty (IsLimit (Fork.ofι (pullback.fst y₁ y₂) hw)) :=
  isEqualizer_of_isPullback_codiagonal H (IsPullback.of_hasPullback y₁ y₂)

end CodiagonalProperties

/-! ### 2. Cokernel Pairs and Epi-$\mathcal{M}\cap\mathcal{N}$ Factorizations of Unions -/

section UnionFactorization

variable {C : Type u} [Category.{v} C]

private lemma isMatchingClass_of_isPreadhesiveStructure {M N : MorphismProperty C}
    (hPre : IsPreadhesiveStructure M N) : IsMatchingClass N where
  iso_le := hPre.iso_le_right
  comp := hPre.comp_right
  decomp := hPre.decomp_right
  pullback := hPre.pullback_right
  pushout := hPre.pushout_right

private lemma isPullback_comp_mono {A B C₀ D E : C} {f : A ⟶ B} {g : A ⟶ C₀} {h : B ⟶ D}
    {k : C₀ ⟶ D} (hpb : IsPullback f g h k) (m : D ⟶ E) [Mono m] :
    IsPullback f g (h ≫ m) (k ≫ m) :=
  ⟨⟨by rw [← Category.assoc, ← Category.assoc, hpb.w]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ hpb.lift s.fst s.snd ((cancel_mono m).mp (by
      simpa only [Category.assoc] using s.condition)))
    (fun _ ↦ hpb.lift_fst _ _ _)
    (fun _ ↦ hpb.lift_snd _ _ _)
    (fun _ _ hm₁ hm₂ ↦ hpb.hom_ext (hm₁.trans (hpb.lift_fst _ _ _).symm)
      (hm₂.trans (hpb.lift_snd _ _ _).symm))⟩⟩

private noncomputable def isLimitFork_of_isRegularMono_isPushout {A B Q : C} {f : A ⟶ B}
    {y₁ y₂ : B ⟶ Q} (hf : RegularMono f) (H : IsPushout f f y₁ y₂) :
    IsLimit (Fork.ofι f H.w) := by
  let d : Q ⟶ hf.Z := H.desc hf.left hf.right hf.w
  have hd₁ : y₁ ≫ d = hf.left := H.inl_desc _ _ _
  have hd₂ : y₂ ≫ d = hf.right := H.inr_desc _ _ _
  refine Fork.IsLimit.mk _ (fun s ↦ hf.isLimit.lift (Fork.ofι s.ι (by
    rw [← hd₁, ← hd₂, ← Category.assoc, ← Category.assoc, s.condition])))
    (fun s ↦ hf.isLimit.fac (Fork.ofι s.ι _) WalkingParallelPair.zero)
    (fun s _ hm ↦ have _ := hf.mono; (cancel_mono f).mp
      (hm.trans (hf.isLimit.fac (Fork.ofι s.ι _) WalkingParallelPair.zero).symm))

private lemma epi_of_isPushout_self_eq {A B Q : C} {f : A ⟶ B} {y₁ y₂ : B ⟶ Q}
    (H : IsPushout f f y₁ y₂) (heq : y₁ = y₂) : Epi f :=
  ⟨fun {Z} g₁ g₂ hg ↦ by
    let d : Q ⟶ Z := H.desc g₁ g₂ hg
    calc g₁ = y₁ ≫ d := (H.inl_desc g₁ g₂ hg).symm
      _ = y₂ ≫ d := by rw [heq]
      _ = g₂ := H.inr_desc g₁ g₂ hg⟩

private lemma exists_pushout_of_isMNUnion [HasPullbacks C] {M N : MorphismProperty C}
    (hPre : IsPreadhesiveStructure M N) (hMad : M ≤ nadhesiveMorphisms N)
    {U X : C} {u : U ⟶ X} (hu : IsMNUnion M N u) :
    ∃ (M₀ N₀ P : C) (m : M₀ ⟶ X) (n : N₀ ⟶ X) (p₁ : P ⟶ M₀) (p₂ : P ⟶ N₀)
      (u₁ : N₀ ⟶ U) (u₂ : M₀ ⟶ U),
      M m ∧ M n ∧ N n ∧ Mono m ∧ Mono n ∧ Mono u ∧
      IsPullback p₂ p₁ n m ∧ IsPushout p₂ p₁ u₁ u₂ ∧ u₁ ≫ u = n ∧ u₂ ≫ u = m := by
  obtain ⟨hu_mono, M₀, N₀, m, n, hm_mono, hn_mono, hm, hnM, hnN, hlub_u⟩ :=
    isMNUnion_iff.mp hu
  have hN := isMatchingClass_of_isPreadhesiveStructure hPre
  obtain ⟨U', u₁', u₂', u', _, hpo', hu₁', hu₂', _⟩ :=
    exists_isMNUnion_pushout hN hPre.mono_le hMad hm hnM hnN
  obtain ⟨_, hlub_u'⟩ := mono_and_isLUB_of_isPullback_isPushout hN
    (IsPullback.of_hasPullback m n).flip hpo' hu₁' hu₂' hm_mono (hMad m hm) hn_mono hnN
  have hmk_eq : Subobject.mk u' = Subobject.mk u := hlub_u'.unique hlub_u
  let e : U' ≅ U := Subobject.isoOfMkEqMk u' u hmk_eq
  have he_u : e.hom ≫ u = u' := Subobject.ofMkLEMk_comp hmk_eq.le
  let hpo : IsPushout (pullback.snd m n) (pullback.fst m n) (u₁' ≫ e.hom) (u₂' ≫ e.hom) :=
    IsPushout.of_iso hpo' (Iso.refl _) (Iso.refl _) (Iso.refl _) e
      (by simp) (by simp) (by simp) (by simp)
  exact ⟨M₀, N₀, pullback m n, m, n, pullback.fst m n, pullback.snd m n,
    u₁' ≫ e.hom, u₂' ≫ e.hom, hm, hnM, hnN, hm_mono, hn_mono, hu_mono,
    (IsPullback.of_hasPullback m n).flip, hpo,
    by rw [Category.assoc, he_u, hu₁'], by rw [Category.assoc, he_u, hu₂']⟩

private lemma exists_self_pushout_of_isMNUnion [HasPullbacks C] {M N : MorphismProperty C}
    (hPre : IsPreadhesiveStructure M N) (hMad : M ≤ nadhesiveMorphisms N)
    (hcodiag : isMNCodiagonal M N ≤ N) {U X : C} {u : U ⟶ X} (hu : IsMNUnion M N u) :
    ∃ (Q : C) (y₁ y₂ : X ⟶ Q), IsPushout u u y₁ y₂ := by
  obtain ⟨M₀, N₀, P, m, n, p₁, p₂, u₁, u₂, hm, hnM, hnN, _, _, _, hpb, hpo_u, hu₁, hu₂⟩ :=
    exists_pushout_of_isMNUnion hPre hMad hu
  have hn_np := mem_npreadhesiveMorphisms_iff.mp
    (nadhesiveMorphisms_le_npreadhesiveMorphisms N n (hMad n hnM))
  obtain ⟨Qn, n₁, n₂, Hn, hSn, _⟩ := hn_np n hnN
  let υn := codiagonal Hn
  have hυn_N : N υn := hcodiag υn
    (mem_isMNCodiagonal_iff.mpr ⟨N₀, n, n₁, n₂, hnM, hnN, isCodiagonal_codiagonal Hn⟩)
  let T := pullback m υn
  let t₁ := pullback.fst m υn
  let t₂ := pullback.snd m υn
  have hpbT : IsPullback t₁ t₂ m υn := IsPullback.of_hasPullback m υn
  let l₁ : M₀ ⟶ T := pullback.lift (𝟙 M₀) (m ≫ n₁) (by simp [υn])
  let l₂ : M₀ ⟶ T := pullback.lift (𝟙 M₀) (m ≫ n₂) (by simp [υn])
  have hl₁_1 : l₁ ≫ t₁ = 𝟙 M₀ := pullback.lift_fst _ _ _
  have hl₁_2 : l₁ ≫ t₂ = m ≫ n₁ := pullback.lift_snd _ _ _
  have hl₂_1 : l₂ ≫ t₁ = 𝟙 M₀ := pullback.lift_fst _ _ _
  have hl₂_2 : l₂ ≫ t₂ = m ≫ n₂ := pullback.lift_snd _ _ _
  have hpb_l₁ : IsPullback l₁ m t₂ n₁ := (isPullback_paste_horiz_iff ⟨hl₁_2⟩ hpbT).mp
    (by rw [hl₁_1, inl_codiagonal]; exact IsPullback.of_horiz_isIso ⟨by simp⟩)
  have hpb_l₂ : IsPullback l₂ m t₂ n₂ := (isPullback_paste_horiz_iff ⟨hl₂_2⟩ hpbT).mp
    (by rw [hl₂_1, inr_codiagonal]; exact IsPullback.of_horiz_isIso ⟨by simp⟩)
  have hcomm_l : CommSq p₁ p₁ l₁ l₂ := ⟨hpbT.hom_ext
    (by rw [Category.assoc, hl₁_1, Category.assoc, hl₂_1])
    (by rw [Category.assoc, hl₁_2, Category.assoc, hl₂_2, ← Category.assoc, ← Category.assoc,
          ← hpb.w, Category.assoc, Category.assoc, Hn.w])⟩
  have hpo_top : IsPushout p₁ p₁ l₁ l₂ :=
    (isStablePushout_iff Hn).mp hSn p₁ p₁ l₁ l₂ p₂ m m t₂ hpb.flip hpb.flip hpb_l₁ hpb_l₂ hcomm_l
  have ht₁_eq : t₁ = codiagonal hpo_top := eq_codiagonal_of_isCodiagonal ⟨hpo_top, hl₁_1, hl₂_1⟩
  have ht₁_N : N t₁ := hPre.pullback_right.of_isPullback hpbT.flip hυn_N
  have ht₂_M : M t₂ := hPre.pullback_left.of_isPullback hpbT hm
  obtain ⟨Q, q₁, q₂, HQ, _, _⟩ := (mem_npreadhesiveMorphisms_iff.mp
    (nadhesiveMorphisms_le_npreadhesiveMorphisms N t₂ (hMad t₂ ht₂_M))) t₁ ht₁_N
  have hcomm_u : u ≫ (n₁ ≫ q₂) = u ≫ (n₂ ≫ q₂) := hpo_u.hom_ext
    (by rw [← Category.assoc, hu₁, ← Category.assoc, Hn.w, Category.assoc, ← hu₁, Category.assoc])
    (by
      have h_eq {l : M₀ ⟶ T} {ni : X ⟶ Qn} (h1 : l ≫ t₁ = 𝟙 M₀) (h2 : l ≫ t₂ = m ≫ ni) :
          u₂ ≫ u ≫ ni ≫ q₂ = q₁ := by
        rw [← Category.assoc, hu₂, ← Category.assoc, ← h2, Category.assoc, ← HQ.w,
          ← Category.assoc, h1, Category.id_comp]
      exact (h_eq hl₁_1 hl₁_2).trans (h_eq hl₂_1 hl₂_2).symm)
  let hcol_t₁ := isColimitCodiagonalCofork hpo_top
  have hns : ∀ s : PushoutCocone u u, n ≫ s.inl = n ≫ s.inr := fun s ↦ by
    rw [← hu₁, Category.assoc, s.condition, ← Category.assoc]
  have hlw : ∀ s : PushoutCocone u u,
      l₁ ≫ t₂ ≫ Hn.desc s.inl s.inr (hns s) = l₂ ≫ t₂ ≫ Hn.desc s.inl s.inr (hns s) := fun s ↦ by
    rw [← Category.assoc, hl₁_2, Category.assoc, Hn.inl_desc,
      ← Category.assoc, hl₂_2, Category.assoc, Hn.inr_desc,
      ← hu₂, Category.assoc, s.condition, ← Category.assoc]
  refine ⟨Q, n₁ ≫ q₂, n₂ ≫ q₂, ⟨⟨hcomm_u⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ ?_)
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s z hz₁ hz₂ ↦ ?_)⟩⟩⟩
  · let c := Cofork.ofπ (t₂ ≫ Hn.desc s.inl s.inr (hns s)) (hlw s)
    exact HQ.desc (hcol_t₁.desc c) (Hn.desc s.inl s.inr (hns s))
      ((congrArg (· ≫ _) ht₁_eq).trans (Cofork.IsColimit.π_desc hcol_t₁))
  · rw [Category.assoc, HQ.inr_desc, Hn.inl_desc]
  · rw [Category.assoc, HQ.inr_desc, Hn.inr_desc]
  · have hwz : q₂ ≫ z = Hn.desc s.inl s.inr (hns s) := Hn.hom_ext
      (by rw [← Category.assoc, hz₁, Hn.inl_desc]) (by rw [← Category.assoc, hz₂, Hn.inr_desc])
    have _ : Epi t₁ := by rw [ht₁_eq]; have _ := isSplitEpi_codiagonal hpo_top; infer_instance
    let c := Cofork.ofπ (t₂ ≫ Hn.desc s.inl s.inr (hns s)) (hlw s)
    have hkz : q₁ ≫ z = hcol_t₁.desc c := by
      rw [← cancel_epi t₁, ← Category.assoc, HQ.w, Category.assoc, hwz, ht₁_eq]
      exact (Cofork.IsColimit.π_desc hcol_t₁ (t := c)).symm
    exact HQ.hom_ext ((HQ.inl_desc _ _ _).trans hkz.symm).symm
      ((HQ.inr_desc _ _ _).trans hwz.symm).symm

/-- In a category with pullbacks and a preadhesive structure `(M, N)` such that
`M ≤ nadhesiveMorphisms N` and `isMNCodiagonal M N ≤ N`, every `M, N`-union admits a pushout
along itself. -/
theorem hasPushout_self_of_isMNUnion [HasPullbacks C] {M N : MorphismProperty C}
    (hPre : IsPreadhesiveStructure M N) (hMad : M ≤ nadhesiveMorphisms N)
    (hcodiag : isMNCodiagonal M N ≤ N) {U X : C} {u : U ⟶ X} (hu : IsMNUnion M N u) :
    HasPushout u u :=
  let ⟨_, _, _, H⟩ := exists_self_pushout_of_isMNUnion hPre hMad hcodiag hu
  H.hasPushout

/-- In a category with pullbacks and a preadhesive structure `(M, N)` such that
`M ≤ nadhesiveMorphisms N`, `splitMonomorphisms C ≤ M ⊓ N`, and `isMNCodiagonal M N ≤ N`, every
`M, N`-union factors as an epimorphism followed by a morphism in `M ⊓ N`. -/
theorem exists_epi_mem_factorization_of_isMNUnion [HasPullbacks C] {M N : MorphismProperty C}
    (hPre : IsPreadhesiveStructure M N) (hMad : M ≤ nadhesiveMorphisms N)
    (hsplit : splitMonomorphisms C ≤ M ⊓ N) (hcodiag : isMNCodiagonal M N ≤ N)
    {U X : C} {u : U ⟶ X} (hu : IsMNUnion M N u) :
    ∃ (E : C) (e : U ⟶ E) (m : E ⟶ X), Epi e ∧ M m ∧ N m ∧ e ≫ m = u := by
  obtain ⟨M₀, N₀, P, m, n, p₁, p₂, u₁, u₂, hm, hnM, hnN, _, _, hu_mono, _, hpo_u, hu₁, hu₂⟩ :=
    exists_pushout_of_isMNUnion hPre hMad hu
  obtain ⟨Q, y₁, y₂, Hu⟩ := exists_self_pushout_of_isMNUnion hPre hMad hcodiag hu
  let Eu := pullback y₁ y₂
  let m_u : Eu ⟶ X := pullback.fst y₁ y₂
  obtain ⟨_, (hpb_mu : IsPullback m_u m_u y₁ y₂), hlim_mu_ne⟩ :=
    isPullback_and_isEqualizer_of_codiagonal Hu
  obtain ⟨hlim_mu⟩ := hlim_mu_ne hpb_mu.w
  have hy₁_MN := hsplit y₁ ((mem_splitMonomorphisms_iff).mpr
    ⟨⟨{ retraction := codiagonal Hu, id := inl_codiagonal Hu }⟩⟩)
  have hm_u_M : M m_u := hPre.pullback_left.of_isPullback hpb_mu hy₁_MN.1
  have hm_u_N : N m_u := hPre.pullback_right.of_isPullback hpb_mu hy₁_MN.2
  have _ : Mono m_u := hPre.mono_le m_u hm_u_M
  let e_u : U ⟶ Eu := Fork.IsLimit.lift hlim_mu u Hu.w
  have heu_mu : e_u ≫ m_u = u := Fork.IsLimit.lift_ι hlim_mu
  have _ : Mono e_u := mono_of_mono_fac heu_mu
  have h_u2e_M : M (u₂ ≫ e_u) :=
    hPre.decomp_left.1 _ m_u hm_u_M (by rw [Category.assoc, heu_mu, hu₂]; exact hm)
  have h_u1e_M : M (u₁ ≫ e_u) :=
    hPre.decomp_left.1 _ m_u hm_u_M (by rw [Category.assoc, heu_mu, hu₁]; exact hnM)
  have h_u1e_N : N (u₁ ≫ e_u) :=
    hPre.decomp_right.1 _ m_u hm_u_N (by rw [Category.assoc, heu_mu, hu₁]; exact hnN)
  have _ : Mono (u₂ ≫ e_u) := hPre.mono_le _ h_u2e_M
  have _ : Mono (u₁ ≫ e_u) := hPre.mono_le _ h_u1e_M
  have hu_eu : IsMNUnion M N e_u := by
    refine isMNUnion_iff.mpr ⟨inferInstance, M₀, N₀, u₂ ≫ e_u, u₁ ≫ e_u, inferInstance,
      inferInstance, h_u2e_M, h_u1e_M, h_u1e_N, fun S hS ↦ ?_, fun S hS ↦ ?_⟩
    · rcases hS with rfl | rfl
      exacts [Subobject.mk_le_mk_of_comm u₂ rfl, Subobject.mk_le_mk_of_comm u₁ rfl]
    · let b₁ := Subobject.ofMkLE (u₁ ≫ e_u) S (hS (by simp))
      let b₂ := Subobject.ofMkLE (u₂ ≫ e_u) S (hS (by simp))
      let bhat := hpo_u.desc b₁ b₂ (by
        rw [← cancel_mono S.arrow, Category.assoc, Category.assoc, Subobject.ofMkLE_arrow,
          Subobject.ofMkLE_arrow, ← Category.assoc, ← Category.assoc, hpo_u.w])
      have hbhat : bhat ≫ S.arrow = e_u := hpo_u.hom_ext
        (by rw [← Category.assoc, hpo_u.inl_desc, Subobject.ofMkLE_arrow])
        (by rw [← Category.assoc, hpo_u.inr_desc, Subobject.ofMkLE_arrow])
      simpa [Subobject.mk_arrow] using Subobject.mk_le_mk_of_comm bhat hbhat
  obtain ⟨Qhat, c₁, c₂, Heu⟩ := exists_self_pushout_of_isMNUnion hPre hMad hcodiag hu_eu
  let C₀ := pullback c₁ c₂
  let c : C₀ ⟶ Eu := pullback.fst c₁ c₂
  obtain ⟨_, (hpb_c : IsPullback c c c₁ c₂), hlim_c_ne⟩ :=
    isPullback_and_isEqualizer_of_codiagonal Heu
  obtain ⟨hlim_c⟩ := hlim_c_ne hpb_c.w
  let e : U ⟶ C₀ := Fork.IsLimit.lift hlim_c e_u Heu.w
  have he_c : e ≫ c = e_u := Fork.IsLimit.lift_ι hlim_c
  have hc₁_MN := hsplit c₁ ((mem_splitMonomorphisms_iff).mpr
    ⟨⟨{ retraction := codiagonal Heu, id := inl_codiagonal Heu }⟩⟩)
  have hpo_cm : IsPushout (c ≫ m_u) (c ≫ m_u) y₁ y₂ := by
    refine ⟨⟨by rw [Category.assoc, Category.assoc, hpb_mu.w]⟩, ⟨PushoutCocone.IsColimit.mk _
      (fun s ↦ Hu.desc s.inl s.inr (by
        calc u ≫ s.inl = (e ≫ (c ≫ m_u)) ≫ s.inl := by rw [← Category.assoc, he_c, heu_mu]
          _ = (e ≫ (c ≫ m_u)) ≫ s.inr := by rw [Category.assoc, s.condition, ← Category.assoc]
          _ = u ≫ s.inr := by rw [← Category.assoc, he_c, heu_mu]))
      (fun _ ↦ Hu.inl_desc _ _ _) (fun _ ↦ Hu.inr_desc _ _ _)
      (fun _ _ hm₁ hm₂ ↦ Hu.hom_ext (hm₁.trans (Hu.inl_desc _ _ _).symm)
        (hm₂.trans (Hu.inr_desc _ _ _).symm))⟩⟩
  have hcm_M : M (c ≫ m_u) :=
    hPre.comp_left.comp_mem c m_u (hPre.pullback_left.of_isPullback hpb_c hc₁_MN.1) hm_u_M
  have hcm_N : N (c ≫ m_u) :=
    hPre.comp_right.comp_mem c m_u (hPre.pullback_right.of_isPullback hpb_c hc₁_MN.2) hm_u_N
  have hcm_reg := regularMono_of_mem_of_npreadhesiveMorphisms hcm_N
    (nadhesiveMorphisms_le_npreadhesiveMorphisms N (c ≫ m_u) (hMad (c ≫ m_u) hcm_M))
  have hlim_cm : IsLimit (Fork.ofι (c ≫ m_u) hpo_cm.w) :=
    isLimitFork_of_isRegularMono_isPushout hcm_reg.regularMono.some hpo_cm
  let e_iso : C₀ ≅ Eu := hlim_cm.conePointUniqueUpToIso hlim_mu
  have hc_iso : c = e_iso.hom := by
    rw [← cancel_mono m_u]
    exact (hlim_cm.conePointUniqueUpToIso_hom_comp hlim_mu WalkingParallelPair.zero).symm
  have _ : IsIso c := hc_iso ▸ e_iso.isIso_hom
  exact ⟨Eu, e_u, m_u, epi_of_isPushout_self_eq Heu ((cancel_epi c).mp hpb_c.w),
    hm_u_M, hm_u_N, heu_mu⟩

end UnionFactorization

/-! ### 3. Closure of $\mathcal{M}$ under $\mathcal{M},\mathcal{N}$-Unions -/

section ClosureUnderUnions

variable {C : Type u} [Category.{v} C]

/-- In an `M, N`-adhesive category with pullbacks where `M ⊓ N` contains all split monomorphisms
and `N` contains all `M, N`-codiagonals, `M` is closed under `M, N`-unions. -/
theorem isClosedUnderMNUnions_of_isMNAdhesive [HasPullbacks C] {M N : MorphismProperty C}
    (hMN : IsMNAdhesive M N) (hsplit : splitMonomorphisms C ≤ M ⊓ N)
    (hcodiag : isMNCodiagonal M N ≤ N) :
    IsClosedUnderMNUnions M N := by
  rw [isClosedUnderMNUnions_iff]
  intro U X u hu
  let hPre := hMN.preadhesive
  let hMad := hMN.le_nadhesiveMorphisms
  obtain ⟨M₀, N₀, P, m, n, p₁, p₂, u₁, u₂, hm, hnM, hnN, _, _, hu_mono, hpb_mn, hpo_u,
    hu₁, hu₂⟩ := exists_pushout_of_isMNUnion hPre hMad hu
  have hp₂_M : M p₂ := hPre.pullback_left.of_isPullback hpb_mn.flip hm
  have hp₁_M : M p₁ := hPre.pullback_left.of_isPullback hpb_mn hnM
  have hp₁_N : N p₁ := hPre.pullback_right.of_isPullback hpb_mn hnN
  have hu₁_M : M u₁ := hPre.pushout_left.of_isPushout hpo_u hp₁_M
  have hpb_u : IsPullback p₂ p₁ u₁ u₂ :=
    (hMN.isPullback_of_isPushout hp₂_M hp₁_N hpo_u.flip).flip
  obtain ⟨Eu, e_u, m_u, he_u_epi, hm_u_M, hm_u_N, heu_mu⟩ :=
    exists_epi_mem_factorization_of_isMNUnion hPre hMad hsplit hcodiag hu
  have _ : Mono m_u := hPre.mono_le m_u hm_u_M
  have _ : Mono e_u := mono_of_mono_fac heu_mu
  have h_u2e_M : M (u₂ ≫ e_u) := hPre.decomp_left.1 (u₂ ≫ e_u) m_u hm_u_M (by
    rw [Category.assoc, heu_mu, hu₂]; exact hm)
  have h_u1e_M : M (u₁ ≫ e_u) := hPre.decomp_left.1 (u₁ ≫ e_u) m_u hm_u_M (by
    rw [Category.assoc, heu_mu, hu₁]; exact hnM)
  have h_u1e_N : N (u₁ ≫ e_u) := hPre.decomp_right.1 (u₁ ≫ e_u) m_u hm_u_N (by
    rw [Category.assoc, heu_mu, hu₁]; exact hnN)
  have hpb_u_eu : IsPullback p₂ p₁ (u₁ ≫ e_u) (u₂ ≫ e_u) := isPullback_comp_mono hpb_u e_u
  have _ := hMN.hasPushout_of_mem (u₁ ≫ e_u) (u₁ ≫ e_u) h_u1e_M h_u1e_N
  let Qe := pushout (u₁ ≫ e_u) (u₁ ≫ e_u)
  let e₁ : Eu ⟶ Qe := pushout.inl (u₁ ≫ e_u) (u₁ ≫ e_u)
  let e₂ : Eu ⟶ Qe := pushout.inr (u₁ ≫ e_u) (u₁ ≫ e_u)
  have He : IsPushout (u₁ ≫ e_u) (u₁ ≫ e_u) e₁ e₂ := IsPushout.of_hasPushout _ _
  have hvk_e : He.IsVanKampen := hMN.vanKampen_of_mem h_u1e_M h_u1e_N He
  have hpb_e : IsPullback (u₁ ≫ e_u) (u₁ ≫ e_u) e₁ e₂ :=
    hMN.isPullback_of_isPushout h_u1e_M h_u1e_N He
  have he₂_M : M e₂ := hPre.pushout_left.of_isPushout He.flip h_u1e_M
  have _ : Mono e₂ := hPre.mono_le e₂ he₂_M
  let υe : Qe ⟶ Eu := codiagonal He
  have hυe_N : N υe := hcodiag υe (mem_isMNCodiagonal_iff.mpr
    ⟨N₀, u₁ ≫ e_u, e₁, e₂, h_u1e_M, h_u1e_N, isCodiagonal_codiagonal He⟩)
  have _ := isSplitEpi_codiagonal He
  have _ := hMN.hasPushout_of_mem u₁ (u₁ ≫ e_u) hu₁_M h_u1e_N
  let A := pushout (u₁ ≫ e_u) u₁
  let a₁ : Eu ⟶ A := pushout.inl (u₁ ≫ e_u) u₁
  let a₂ : U ⟶ A := pushout.inr (u₁ ≫ e_u) u₁
  have Ha : IsPushout (u₁ ≫ e_u) u₁ a₁ a₂ := IsPushout.of_hasPushout _ _
  have hSa : IsStablePushout Ha :=
    isStablePushout_of_isVanKampen (hMN.vanKampen_of_mem hu₁_M h_u1e_N Ha)
  have hpb_a : IsPullback (u₁ ≫ e_u) u₁ a₁ a₂ := hMN.isPullback_of_isPushout hu₁_M h_u1e_N Ha
  have ha₂_M : M a₂ := hPre.pushout_left.of_isPushout Ha.flip h_u1e_M
  have _ : Mono a₂ := hPre.mono_le a₂ ha₂_M
  let a : A ⟶ Qe := Ha.desc e₁ (e_u ≫ e₂) (He.w.trans (Category.assoc _ _ _))
  have ha_a₁ : a₁ ≫ a = e₁ := Ha.inl_desc _ _ _
  have ha_a₂ : a₂ ≫ a = e_u ≫ e₂ := Ha.inr_desc _ _ _
  have hpb_eu_a : IsPullback e_u a₂ e₂ a :=
    isPullback_right_of_isStablePushout hSa.flip ⟨ha_a₂.symm⟩ hpb_a.flip
      (ha_a₁.symm ▸ hpb_e.flip) (IsKernelPair.id_of_mono a₂) (by
        rw [Category.id_comp, ha_a₂]
        exact ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.snd)
          (fun s ↦ (cancel_mono e₂).mp (by simpa [Category.assoc] using s.condition.symm))
          (fun _ ↦ by simp) (fun _ _ _ hm₂ ↦ by simpa using hm₂)⟩⟩)
  have _ := hMN.hasPushout_of_mem p₁ p₁ hp₁_M hp₁_N
  let Qp := pushout p₁ p₁
  let m₁ : M₀ ⟶ Qp := pushout.inl p₁ p₁
  let m₂ : M₀ ⟶ Qp := pushout.inr p₁ p₁
  have Hp : IsPushout p₁ p₁ m₁ m₂ := IsPushout.of_hasPushout p₁ p₁
  let υp : Qp ⟶ M₀ := codiagonal Hp
  have hυp_N : N υp := hcodiag υp
    (mem_isMNCodiagonal_iff.mpr ⟨P, p₁, m₁, m₂, hp₁_M, hp₁_N, isCodiagonal_codiagonal Hp⟩)
  have _ := isSplitEpi_codiagonal Hp
  let b : Qp ⟶ A := Hp.desc (u₂ ≫ e_u ≫ a₁) (u₂ ≫ a₂) (by
    rw [← Category.assoc p₁, ← hpo_u.w, Category.assoc, ← Category.assoc u₁, Ha.w,
      ← Category.assoc, hpo_u.w, Category.assoc])
  have hb_m₁ : m₁ ≫ b = u₂ ≫ e_u ≫ a₁ := Hp.inl_desc _ _ _
  have hb_m₂ : m₂ ≫ b = u₂ ≫ a₂ := Hp.inr_desc _ _ _
  have hpo_b : IsPushout (u₂ ≫ e_u) m₁ a₁ b := by
    refine (isPushout_paste_horiz_iff Hp ⟨by rw [Category.assoc, hb_m₁]⟩).mp ?_
    rw [← Category.assoc p₁, ← hpo_u.w, Category.assoc, hb_m₂]
    simpa [Category.assoc] using (hpo_u.flip.paste_vert Ha.flip).flip
  have hb_M : M b := hPre.pushout_left.of_isPushout hpo_b.flip h_u2e_M
  let r : A ⟶ Eu := hpo_b.desc (𝟙 Eu) (υp ≫ u₂ ≫ e_u) (by
    rw [Category.comp_id, ← Category.assoc, inl_codiagonal, Category.id_comp])
  have hr_a₁ : a₁ ≫ r = 𝟙 Eu := hpo_b.inl_desc _ _ _
  have hr_b : b ≫ r = υp ≫ u₂ ≫ e_u := hpo_b.inr_desc _ _ _
  have hpo_lower : IsPushout b υp r (u₂ ≫ e_u) :=
    ((isPushout_paste_horiz_iff hpo_b.flip ⟨hr_b.symm⟩).mp
      (by rw [inl_codiagonal, hr_a₁]; exact IsPushout.of_horiz_isIso ⟨by simp⟩)).flip
  have hpb_lower : IsPullback b υp r (u₂ ≫ e_u) :=
    (hMN.isPullback_of_isPushout hb_M hυp_N hpo_lower.flip).flip
  have hpb_m : IsPullback (𝟙 M₀) (u₂ ≫ e_u) m m_u :=
    ⟨⟨by rw [Category.id_comp, Category.assoc, heu_mu, hu₂]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ s.fst) (fun _ ↦ by simp)
      (fun s ↦ (cancel_mono m_u).mp (by simpa [Category.assoc, heu_mu, hu₂] using s.condition))
      (fun _ _ hm₁ _ ↦ by simpa using hm₁)⟩⟩
  have hsq_right : CommSq m₁ (u₂ ≫ e_u) (b ≫ a) e₁ :=
    ⟨by rw [← Category.assoc, hb_m₁, Category.assoc, Category.assoc, ha_a₁, ← Category.assoc]⟩
  have hsq_front : CommSq m₂ (u₂ ≫ e_u) (b ≫ a) e₂ :=
    ⟨by rw [← Category.assoc, hb_m₂, Category.assoc, ha_a₂, ← Category.assoc]⟩
  obtain ⟨hpb_m₁, hpb_m₂⟩ := (hvk_e p₁ p₁ m₁ m₂ p₂ (u₂ ≫ e_u) (u₂ ≫ e_u) (b ≫ a)
    hpb_u_eu.flip hpb_u_eu.flip hsq_right hsq_front Hp.toCommSq).mp Hp
  have hcomm_mid : CommSq υp (b ≫ a) (u₂ ≫ e_u) υe := ⟨Hp.hom_ext
    (by rw [← Category.assoc, inl_codiagonal, Category.id_comp, ← Category.assoc m₁ (b ≫ a) υe,
          hsq_right.w, Category.assoc, inl_codiagonal, Category.comp_id])
    (by rw [← Category.assoc, inr_codiagonal, Category.id_comp, ← Category.assoc m₂ (b ≫ a) υe,
          hsq_front.w, Category.assoc, inr_codiagonal, Category.comp_id])⟩
  have hpb_outer : IsPullback υp (b ≫ a) m (υe ≫ m_u) := by
    refine isPullback_right_of_isStablePushout (isStablePushout_of_isVanKampen hvk_e)
      ⟨by rw [← Category.assoc (b ≫ a), ← hcomm_mid.w, Category.assoc, Category.assoc, heu_mu,
        hu₂]⟩
      hpb_m₂ ?_ hpb_m₁ ?_
    · rw [inr_codiagonal, ← Category.assoc, inr_codiagonal, Category.id_comp]; exact hpb_m
    · rw [inl_codiagonal, ← Category.assoc, inl_codiagonal, Category.id_comp]; exact hpb_m
  have hpb_mid : IsPullback υp (b ≫ a) (u₂ ≫ e_u) υe :=
    (isPullback_paste_horiz_iff hcomm_mid hpb_m).mp (by simpa using hpb_outer)
  have hba_M : M (b ≫ a) := hPre.pullback_left.of_isPullback hpb_mid h_u2e_M
  have hr_a_ve : a ≫ υe = r := hpo_b.hom_ext
    (by rw [← Category.assoc, ha_a₁, inl_codiagonal, hr_a₁])
    (by rw [← Category.assoc, ← hcomm_mid.w, hr_b])
  have hpb_left_cube : IsPullback (𝟙 Qp) b (b ≫ a) a :=
    (isPullback_paste_horiz_iff ⟨by simp⟩ hpb_mid).mp
      (by rw [Category.id_comp, hr_a_ve]; exact hpb_lower.flip)
  have hve_of_cond : ∀ {Z : C} (inl : M₀ ⟶ Z) (inr : Qe ⟶ Z),
      υp ≫ inl = (b ≫ a) ≫ inr → υe ≫ (e₁ ≫ inr) = inr := fun {Z} inl inr hcond ↦ by
    have hz_eq : e₁ ≫ inr = e₂ ≫ inr := by
      rw [← cancel_epi e_u]
      refine hpo_u.hom_ext (by simp only [← Category.assoc, He.w]) ?_
      calc u₂ ≫ e_u ≫ e₁ ≫ inr
            = (m₁ ≫ b) ≫ a ≫ inr := by
              rw [hb_m₁, Category.assoc, Category.assoc, ← Category.assoc a₁, ha_a₁]
          _ = (m₁ ≫ υp) ≫ inl := by
            rw [Category.assoc, ← Category.assoc b, ← hcond, ← Category.assoc]
          _ = (m₂ ≫ υp) ≫ inl := by rw [inl_codiagonal, inr_codiagonal]
          _ = (m₂ ≫ b) ≫ a ≫ inr := by
            rw [Category.assoc, hcond, Category.assoc b, ← Category.assoc m₂]
          _ = u₂ ≫ e_u ≫ e₂ ≫ inr := by
            rw [hb_m₂, Category.assoc, ← Category.assoc a₂, ha_a₂, Category.assoc]
    exact He.hom_ext (by rw [← Category.assoc, inl_codiagonal, Category.id_comp])
      (by rw [← Category.assoc, inr_codiagonal, Category.id_comp, hz_eq])
  have hpo_bot : IsPushout υp (b ≫ a) (u₂ ≫ e_u) υe :=
    ⟨⟨hcomm_mid.w⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ e₁ ≫ s.inr)
      (fun s ↦ by rw [← cancel_epi υp, ← Category.assoc, hcomm_mid.w, Category.assoc,
        hve_of_cond s.inl s.inr s.condition, s.condition])
      (fun s ↦ hve_of_cond s.inl s.inr s.condition)
      (fun s _ _ hz₂ ↦ by
        rw [← cancel_epi υe, hz₂]; exact (hve_of_cond s.inl s.inr s.condition).symm)⟩⟩
  have hvk_bot := hMN.vanKampen_of_mem hba_M hυp_N hpo_bot
  obtain ⟨_, hpb_front⟩ := (hvk_bot υp b (u₂ ≫ e_u) r (𝟙 Qp) (𝟙 M₀) a (𝟙 Eu)
    (IsPullback.of_vert_isIso ⟨by simp⟩) hpb_left_cube.flip ⟨by simp⟩ ⟨by simp [hr_a_ve]⟩
    hpo_lower.flip.toCommSq).mp hpo_lower.flip
  have _ : IsIso e_u := by
    have hpb_eu_id : IsPullback (a₂ ≫ r) e_u (𝟙 Eu) (e₂ ≫ υe) :=
      hpb_eu_a.flip.paste_horiz hpb_front
    rw [inr_codiagonal] at hpb_eu_id
    exact hpb_eu_id.isIso_snd_of_isIso
  rw [← heu_mu]
  exact hPre.comp_left.comp_mem e_u m_u
    (hPre.iso_le_left e_u ((MorphismProperty.isomorphisms.iff e_u).mpr inferInstance)) hm_u_M

end ClosureUnderUnions

/-! ### 4. Binary Suprema in $\mathcal{M}$-Adhesive Categories and Erratum #3 -/

section SubobjectSuprema

variable {C : Type u} [Category.{v} C]

/-- Repaired statement for binary suprema in `subobjectPosetM`: in an `M`-adhesive category with
pullbacks where `M` contains all split monomorphisms, any two subobjects in `subobjectPosetM M X`
admit a supremum in `Subobject X` belonging to `subobjectPosetM M X`. -/
theorem exists_sup_mem_subobjectPosetM_of_isMAdhesive [HasPullbacks C]
    {M : MorphismProperty C} (hM : IsMAdhesive M) (hsplit : splitMonomorphisms C ≤ M)
    (X : C) (S₁ S₂ : subobjectPosetM M X) :
    ∃ S : subobjectPosetM M X, IsLUB {S₁.1, S₂.1} S.1 := by
  have hMN := (isMAdhesive_iff_isMNAdhesive_top hM.stableSystem hsplit).mp hM
  have hclosed := isClosedUnderMNUnions_of_isMNAdhesive hMN
    (le_inf hsplit fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
  have hS₁ : M S₁.1.arrow := mem_subobjectPosetM_iff.mp S₁.2
  have hS₂ : M S₂.1.arrow := mem_subobjectPosetM_iff.mp S₂.2
  obtain ⟨U, u₁, u₂, u, _, hpo, hu₁, hu₂, hu⟩ := exists_isMNUnion_pushout
    hMN.isMatchingClass_right hMN.preadhesive.mono_le hMN.le_nadhesiveMorphisms hS₁ hS₂ trivial
  obtain ⟨_, hlub⟩ := mono_and_isLUB_of_isPullback_isPushout hMN.isMatchingClass_right
    (IsPullback.of_hasPullback _ _).flip hpo hu₁ hu₂ inferInstance
    (hMN.le_nadhesiveMorphisms _ hS₁) inferInstance trivial
  have _ : M.IsStableUnderComposition := hM.stableSystem.comp
  have _ : M.RespectsIso :=
    MorphismProperty.respectsIso_of_isStableUnderComposition hM.stableSystem.iso_le
  refine ⟨⟨Subobject.mk u, (mk_mem_subobjectPosetM_iff u).mpr
    (isClosedUnderMNUnions_iff.mp hclosed u hu)⟩, ?_⟩
  simpa [Subobject.mk_arrow] using hlub

/-- Erratum #3 disproof: there exist a category `C` with pullbacks (`Discrete Bool ⥤ Type 0`) and
an `M`-adhesive stable system of monomorphisms `M` on `C` together with `X : C` and
`S₁, S₂ ∈ subobjectPosetM M X` whose supremum exists in `Subobject X` yet does not belong to
`subobjectPosetM M X`. -/
theorem not_cor_made_literal :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasPullbacks C) (M : MorphismProperty C),
      IsStableSystemOfMonos M ∧ IsMAdhesive M ∧
      ∃ (X : C) (S₁ S₂ : subobjectPosetM M X),
        (∃ S : Subobject X, IsLUB {S₁.1, S₂.1} S) ∧
        ∀ S : subobjectPosetM M X, ¬ IsLUB {S₁.1, S₂.1} S.1 := by
  let C := Discrete Bool ⥤ Type
  let M : MorphismProperty C := fun F _ η ↦
    Mono η ∧ (IsIso η ∨ ∃ b : Bool, IsEmpty (F.obj ⟨b⟩))
  have hsys : IsStableSystemOfMonos M :=
    { mono_le := fun _ _ _ h ↦ h.1
      iso_le := fun _ _ η (h : IsIso η) ↦ ⟨inferInstance, Or.inl h⟩
      comp := ⟨fun {F _ _} f _ hf hg ↦ ⟨have _ := hf.1; have _ := hg.1; mono_comp f _, by
        rcases hf.2 with _ | ⟨b, hb⟩
        · rcases hg.2 with _ | ⟨b, hb⟩
          · exact Or.inl inferInstance
          · exact Or.inr ⟨b, ⟨fun x ↦ hb.false (f.app ⟨b⟩ x)⟩⟩
        · exact Or.inr ⟨b, hb⟩⟩⟩
      pullback := ⟨fun {_ _ _ _ _ _ f' _} sq hg ↦ by
        have _ := hg.1
        refine ⟨(inferInstance :
          (MorphismProperty.monomorphisms C).IsStableUnderBaseChange).of_isPullback
            sq ((MorphismProperty.monomorphisms.iff _).mpr hg.1), ?_⟩
        rcases hg.2 with _ | ⟨b, hb⟩
        · exact Or.inl sq.isIso_snd_of_isIso
        · exact Or.inr ⟨b, ⟨fun x ↦ hb.false (f'.app ⟨b⟩ x)⟩⟩⟩ }
  have hMN_func := isMNAdhesive_functor (D := Discrete Bool)
    (adhesive_iff_isMNAdhesive.mp (inferInstance : Adhesive Type))
  have hMad : IsMAdhesive M :=
    { stableSystem := hsys
      hasPullback_of_mem := fun _ _ _ _ _ _ ↦ inferInstance
      hasPushout_of_mem := fun _ _ _ _ _ _ ↦ inferInstance
      vanKampen_of_mem := fun {_ _ _ _ _ m _ _} hm H ↦ by
        have hm_mono :
            (MorphismProperty.monomorphisms Type).functorCategory (Discrete Bool) m := by
          rw [MorphismProperty.functorCategory_monomorphisms]; exact hm.1
        exact hMN_func.vanKampen_of_mem hm_mono (fun _ ↦ trivial) H }
  let X := Discrete.functor fun _ : Bool ↦ Bool
  let m : (Discrete.functor fun b : Bool ↦ if b then PUnit else Empty) ⟶ X :=
    Discrete.natTrans fun
      | ⟨false⟩ => TypeCat.ofHom Empty.elim | ⟨true⟩ => TypeCat.ofHom fun _ ↦ true
  let n : (Discrete.functor fun b : Bool ↦ if b then Empty else PUnit) ⟶ X :=
    Discrete.natTrans fun
      | ⟨false⟩ => TypeCat.ofHom fun _ ↦ true | ⟨true⟩ => TypeCat.ofHom Empty.elim
  let u : (Discrete.functor fun _ : Bool ↦ PUnit) ⟶ X :=
    Discrete.natTrans fun _ ↦ TypeCat.ofHom fun _ ↦ true
  have hm_mono : Mono m := (NatTrans.mono_iff_mono_app m).mpr fun
    | ⟨false⟩ => (mono_iff_injective _).mpr fun a _ _ ↦ a.elim
    | ⟨true⟩ => (mono_iff_injective _).mpr fun _ _ _ ↦ rfl
  have hn_mono : Mono n := (NatTrans.mono_iff_mono_app n).mpr fun
    | ⟨false⟩ => (mono_iff_injective _).mpr fun _ _ _ ↦ rfl
    | ⟨true⟩ => (mono_iff_injective _).mpr fun a _ _ ↦ a.elim
  have hu_mono : Mono u := (NatTrans.mono_iff_mono_app u).mpr fun _ ↦
    (mono_iff_injective _).mpr fun _ _ _ ↦ rfl
  have hm_M : M m := ⟨hm_mono, Or.inr ⟨false, ⟨Empty.elim⟩⟩⟩
  have hn_M : M n := ⟨hn_mono, Or.inr ⟨true, ⟨Empty.elim⟩⟩⟩
  have _ : M.IsStableUnderComposition := hsys.comp
  have _ : M.RespectsIso := MorphismProperty.respectsIso_of_isStableUnderComposition hsys.iso_le
  let S₁ : subobjectPosetM M X := ⟨Subobject.mk m, (mk_mem_subobjectPosetM_iff m).mpr hm_M⟩
  let S₂ : subobjectPosetM M X := ⟨Subobject.mk n, (mk_mem_subobjectPosetM_iff n).mpr hn_M⟩
  have hlub : IsLUB {S₁.1, S₂.1} (Subobject.mk u) := by
    refine ⟨fun S hS ↦ ?_, fun S hS ↦ ?_⟩
    · rcases hS with rfl | rfl
      · refine Subobject.mk_le_mk_of_comm (Discrete.natTrans fun
          | ⟨false⟩ => TypeCat.ofHom Empty.elim | ⟨true⟩ => TypeCat.ofHom fun _ ↦ .unit) ?_
        ext j x; rcases j with ⟨_ | _⟩ <;> [exact Empty.elim x; rfl]
      · refine Subobject.mk_le_mk_of_comm (Discrete.natTrans fun
          | ⟨false⟩ => TypeCat.ofHom fun _ ↦ .unit | ⟨true⟩ => TypeCat.ofHom Empty.elim) ?_
        ext j x; rcases j with ⟨_ | _⟩ <;> [rfl; exact Empty.elim x]
    · let k₁ := Subobject.ofMkLE m S (hS (by simp [S₁]))
      let k₂ := Subobject.ofMkLE n S (hS (by simp [S₂]))
      have hk₁ : k₁ ≫ S.arrow = m := Subobject.ofMkLE_arrow _
      have hk₂ : k₂ ≫ S.arrow = n := Subobject.ofMkLE_arrow _
      let h : (Discrete.functor fun _ : Bool ↦ PUnit) ⟶ Subobject.underlying.obj S :=
        Discrete.natTrans fun
          | ⟨false⟩ => TypeCat.ofHom fun _ ↦ ConcreteCategory.hom (k₂.app ⟨false⟩) .unit
          | ⟨true⟩ => TypeCat.ofHom fun _ ↦ ConcreteCategory.hom (k₁.app ⟨true⟩) .unit
      have hh : h ≫ S.arrow = u := by
        ext j _; rcases j with ⟨_ | _⟩
        · simpa [h, u, n] using
            ConcreteCategory.congr_hom (NatTrans.congr_app hk₂ ⟨false⟩) .unit
        · simpa [h, u, m] using
            ConcreteCategory.congr_hom (NatTrans.congr_app hk₁ ⟨true⟩) .unit
      simpa [Subobject.mk_arrow] using Subobject.mk_le_mk_of_comm h hh
  refine ⟨C, inferInstance, inferInstance, M, hsys, hMad, X, S₁, S₂, ⟨Subobject.mk u, hlub⟩,
    fun S hS ↦ ?_⟩
  rcases ((mk_mem_subobjectPosetM_iff u).mp (hS.unique hlub ▸ S.2)).2 with hu_iso | ⟨_, hb⟩
  · have hfalse :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id u) ⟨false⟩) false
    change true = false at hfalse
    exact Bool.false_ne_true hfalse.symm
  · exact hb.false .unit

end SubobjectSuprema

/-! ### 5. Erratum #4: Counterexample to `cor:mequiv(2)` Without Pushout Existence -/

section MEquivCounterexample

private abbrev MEqObj : Type := Bool

private local instance instCategoryMEqObj : Category.{0} MEqObj where
  Hom a b := match a, b with
    | false, _ => PUnit | true, false => Empty | true, true => Bool
  id a := match a with | false => PUnit.unit | true => false
  comp {a b c} f g := match a, b, c with
    | false, false, _ | false, true, true => PUnit.unit
    | false, true, false | true, true, false => Empty.elim g
    | true, false, _ => Empty.elim f
    | true, true, true => xor f g
  id_comp {a b} f := by cases a <;> cases b <;> cases f <;> rfl
  comp_id {a b} f := by cases a <;> cases b <;> cases f <;> rfl
  assoc {a b c d} f g h := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h |
        cases f <;> cases g <;> cases h <;> rfl

private lemma meq_isIso_tt (f : (true : MEqObj) ⟶ true) : IsIso f :=
  ⟨⟨f, by cases f <;> rfl, by cases f <;> rfl⟩⟩

private lemma meq_mono {a b : MEqObj} (f : a ⟶ b) : Mono f :=
  ⟨fun {z} g h hgh ↦ by
    cases z <;> cases a <;> cases b
    all_goals first
      | exact Empty.elim f
      | exact Empty.elim g
      | (have _ := meq_isIso_tt f; exact (cancel_mono f).mp hgh)
      | (cases g; cases h; rfl)⟩

private lemma meq_hom_subsingleton {x y : MEqObj} (hx : x = false) (u v : x ⟶ y) : u = v := by
  subst hx; cases y <;> cases u <;> cases v <;> rfl

private lemma meq_pullback_false_pt {a b c : MEqObj} {f : a ⟶ c} {g : b ⟶ c}
    (fst : (false : MEqObj) ⟶ a) (snd : (false : MEqObj) ⟶ b) (hw : fst ≫ f = snd ≫ g)
    (hno : ∀ s : PullbackCone f g, s.pt = true → False) : IsPullback fst snd f g :=
  have hpt (s : PullbackCone f g) : s.pt = false := by
    cases h : s.pt with | false => rfl | true => exact False.elim (hno s h)
  ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ eqToHom (hpt s))
    (fun s ↦ meq_hom_subsingleton (hpt s) _ _) (fun s ↦ meq_hom_subsingleton (hpt s) _ _)
    (fun s _ _ _ ↦ meq_hom_subsingleton (hpt s) _ _)⟩⟩

private lemma meq_hasPullbacks : HasPullbacks MEqObj := by
  refine @hasPullbacks_of_hasLimit_cospan MEqObj _ fun {a b c} f g ↦ ?_
  let mEqM : (false : MEqObj) ⟶ true := PUnit.unit
  cases c <;> cases a <;> cases b
  · have _ : IsIso f := ⟨⟨𝟙 false, rfl, rfl⟩⟩
    exact (IsPullback.of_vert_isIso (fst := 𝟙 false) (snd := 𝟙 false)
      (f := f) (g := g) ⟨meq_hom_subsingleton rfl _ _⟩).hasPullback
  · exact Empty.elim g
  · exact Empty.elim f
  · exact Empty.elim f
  · exact (meq_pullback_false_pt (𝟙 false) (𝟙 false) rfl fun s h ↦ by
      have sf := s.fst; rw [h] at sf; exact Empty.elim sf).hasPullback
  · exact (meq_pullback_false_pt (𝟙 false) mEqM rfl fun s h ↦ by
      have sf := s.fst; rw [h] at sf; exact Empty.elim sf).hasPullback
  · exact (meq_pullback_false_pt mEqM (𝟙 false) rfl fun s h ↦ by
      have ss := s.snd; rw [h] at ss; exact Empty.elim ss).hasPullback
  · have _ := meq_isIso_tt f; have _ := meq_isIso_tt g
    exact (IsPullback.of_vert_isIso (fst := g ≫ f) (snd := 𝟙 true) (f := f) (g := g)
      ⟨by cases f <;> cases g <;> rfl⟩).hasPullback

private lemma isVanKampen_of_isPushout_isIso {C : Type*} [Category C]
    {A B C₀ D : C} {f : A ⟶ B} {g : A ⟶ C₀} {h : B ⟶ D} {k : C₀ ⟶ D}
    (H : IsPushout f g h k) (hiso : IsIso f ∨ IsIso g) : H.IsVanKampen := by
  suffices key : ∀ {A B C₀ D : C} {f : A ⟶ B} {g : A ⟶ C₀} {h : B ⟶ D} {k : C₀ ⟶ D}
      (H : IsPushout f g h k), IsIso f → H.IsVanKampen by
    rcases hiso with hf | hg
    · exact key H hf
    · exact (key H.flip hg).flip
  intro A B C₀ D f g h k H hf A' B' C' D' f' g' h' k' a₀ b₀ c₀ d₀ hf' hg' _ sq_k sq_top
  have _ : IsIso k := H.isIso_inr_of_isIso
  have _ : IsIso f' := hf'.isIso_fst_of_isIso
  refine ⟨fun htop ↦ ?_, fun ⟨_, hk'⟩ ↦ ?_⟩
  · have _ : IsIso k' := htop.isIso_inr_of_isIso
    exact ⟨IsPullback.of_iso hg' (asIso f') (asIso k') (asIso f) (asIso k)
      sq_top.w.symm hf'.w.symm sq_k.w.symm H.w.symm, IsPullback.of_horiz_isIso sq_k⟩
  · have _ : IsIso k' := hk'.isIso_fst_of_isIso
    exact IsPushout.of_horiz_isIso sq_top

private lemma meq_pushout_has_isIso {a b c d : MEqObj} {f : a ⟶ b} {g : a ⟶ c}
    {h : b ⟶ d} {k : c ⟶ d} (H : IsPushout f g h k) : IsIso f ∨ IsIso g := by
  cases a
  · cases b
    · exact Or.inl (⟨⟨𝟙 false, rfl, rfl⟩⟩ : IsIso (𝟙 false))
    · cases c
      · exact Or.inr (⟨⟨𝟙 false, rfl, rfl⟩⟩ : IsIso (𝟙 false))
      · cases d
        · exact Empty.elim h
        · let mEqS : (true : MEqObj) ⟶ true := true
          have heq : h = k := by
            let z₁ : true ⟶ true := H.desc (𝟙 true) (𝟙 true) rfl
            have _ := meq_isIso_tt z₁
            exact (cancel_mono z₁).mp
              ((H.inl_desc (𝟙 true) (𝟙 true) rfl).trans (H.inr_desc (𝟙 true) (𝟙 true) rfl).symm)
          exact (Bool.false_ne_true ((H.inl_desc (𝟙 true) mEqS rfl).symm.trans
            (heq ▸ H.inr_desc (𝟙 true) mEqS rfl))).elim
  · cases b with | false => exact Empty.elim f | true => exact Or.inl (meq_isIso_tt f)

/-- Erratum #4 disproof: there exist a category `C` with pullbacks and a stable system of
monomorphisms `M` containing all split monomorphisms such that every existing `M`-pushout square
is Van Kampen and every pair in `subobjectPosetM M X` has a supremum in `subobjectPosetM M X`,
yet `C` is not `M`-adhesive (because `M`-pushouts fail to exist). -/
theorem not_cor_mequiv_literal :
    ∃ (C : Type) (_ : Category.{0} C) (_ : HasPullbacks C) (M : MorphismProperty C),
      IsStableSystemOfMonos M ∧ splitMonomorphisms C ≤ M ∧
      (∀ ⦃X Y Z Q : C⦄ {f : X ⟶ Z} {m : X ⟶ Y} {n : Z ⟶ Q} {g : Y ⟶ Q},
        M m → (H : IsPushout f m n g) → H.IsVanKampen) ∧
      (∀ (X : C) (S₁ S₂ : subobjectPosetM M X),
        ∃ S : subobjectPosetM M X, IsLUB {S₁.1, S₂.1} S.1) ∧
      ¬ IsMAdhesive M := by
  let _ : HasPullbacks MEqObj := meq_hasPullbacks
  let M := MorphismProperty.monomorphisms MEqObj
  let mEqM : (false : MEqObj) ⟶ true := PUnit.unit
  have hsys : IsStableSystemOfMonos M :=
    ⟨le_rfl, fun _ _ f (_ : IsIso f) ↦ inferInstance, inferInstance, inferInstance⟩
  refine ⟨MEqObj, instCategoryMEqObj, meq_hasPullbacks, M, hsys,
    fun _ _ f hf ↦ by rw [mem_splitMonomorphisms_iff] at hf; exact hf.mono,
    fun {_ _ _ _ _ _ _ _} _ H ↦ isVanKampen_of_isPushout_isIso H (meq_pushout_has_isIso H),
    fun X S₁ S₂ ↦ ?_, fun hMad ↦ ?_⟩
  · cases X
    · have hsub_false : ∀ S : Subobject (false : MEqObj), S = Subobject.mk (𝟙 false) := by
        intro S
        cases hdom : Subobject.underlying.obj S with
        | true => exact Empty.elim (eqToHom hdom.symm ≫ S.arrow)
        | false =>
          refine (Subobject.mk_arrow S).symm.trans (Subobject.mk_eq_mk_of_comm S.arrow (𝟙 false)
            (eqToIso hdom) (by rw [← cancel_epi (eqToIso hdom).inv]; rfl))
      exact ⟨S₁, fun S _ ↦ ((hsub_false S).trans (hsub_false S₁.1).symm).le,
        fun S hS ↦ hS (by simp)⟩
    · have _ : Mono mEqM := meq_mono mEqM
      have hsub_true : ∀ S : Subobject (true : MEqObj),
          S = Subobject.mk mEqM ∨ S = Subobject.mk (𝟙 true) := by
        intro S
        cases hdom : Subobject.underlying.obj S with
        | false =>
          left
          refine (Subobject.mk_arrow S).symm.trans (Subobject.mk_eq_mk_of_comm S.arrow mEqM
            (eqToIso hdom) (by rw [← cancel_epi (eqToIso hdom).inv]; rfl))
        | true =>
          right
          let f : (true : MEqObj) ⟶ true := eqToHom hdom.symm ≫ S.arrow
          have _ : IsIso f := meq_isIso_tt f
          exact (Subobject.mk_arrow S).symm.trans (Subobject.mk_eq_mk_of_comm S.arrow (𝟙 true)
            (eqToIso hdom ≪≫ asIso f) (by simp [f]))
      have hle_top : ∀ S : Subobject (true : MEqObj), S ≤ Subobject.mk (𝟙 true) := fun S ↦
        (Subobject.mk_arrow S).symm ▸ Subobject.mk_le_mk_of_comm S.arrow (Category.comp_id _)
      rcases hsub_true S₁.1 with h1 | h1
      · rcases hsub_true S₂.1 with h2 | h2
        · exact ⟨S₁, by rintro S (rfl | rfl); exacts [le_rfl, (h2.trans h1.symm).le],
            fun S hS ↦ hS (by simp)⟩
        · exact ⟨S₂, fun S _ ↦ h2 ▸ hle_top S, fun S hS ↦ hS (by simp)⟩
      · exact ⟨S₁, fun S _ ↦ h1 ▸ hle_top S, fun S hS ↦ hS (by simp)⟩
  · have hm_M : M mEqM := (MorphismProperty.monomorphisms.iff mEqM).mpr (meq_mono mEqM)
    have _ := hMad.hasPushout_of_mem mEqM mEqM hm_M
    rcases meq_pushout_has_isIso (IsPushout.of_hasPushout mEqM mEqM) with h | h <;>
      exact Empty.elim (inv mEqM)

end MEquivCounterexample

/-! ### 5. Equivalence Characterizations (`cor:equiv`, `cor:mequiv`, `rem:ex`) -/

section EquivalenceCorollaries

variable {C : Type u} [Category.{v} C]

/-- Corollary `cor:equiv`: let `(M, N)` be a preadhesive structure on a category `C` with
pullbacks such that `M ⊓ N` contains all split monomorphisms and `N` contains all
`M, N`-codiagonals. Then `C` is `M, N`-adhesive if and only if `M ≤ nadhesiveMorphisms N` and
`M` is closed under `M, N`-unions. -/
theorem isMNAdhesive_iff_le_nadhesive_and_isClosedUnderMNUnions [HasPullbacks C]
    {M N : MorphismProperty C} (hPre : IsPreadhesiveStructure M N)
    (hsplit : splitMonomorphisms C ≤ M ⊓ N) (hcodiag : isMNCodiagonal M N ≤ N) :
    (M ≤ nadhesiveMorphisms N ∧ IsClosedUnderMNUnions M N) ↔ IsMNAdhesive M N where
  mp h := isMNAdhesive_of_isClosedUnderMNUnions hPre hsplit h.1 h.2
  mpr hMN :=
    ⟨hMN.le_nadhesiveMorphisms, isClosedUnderMNUnions_of_isMNAdhesive hMN hsplit hcodiag⟩

/-- Remark `rem:ex`: if `M ≤ monomorphisms C` and `M ≤ adhesiveMorphisms C` in a category `C`
with pullbacks, then any two subobjects in `subobjectPosetM M X` admit a supremum in
`(Subobject X, ≤)`. -/
theorem exists_sup_subobject_of_le_adhesiveMorphisms [HasPullbacks C] {M : MorphismProperty C}
    (hM_mono : M ≤ MorphismProperty.monomorphisms C) (hMad : M ≤ adhesiveMorphisms C)
    (X : C) (S₁ S₂ : subobjectPosetM M X) :
    ∃ S : Subobject X, IsLUB {S₁.1, S₂.1} S := by
  have hS₁ : M S₁.1.arrow := mem_subobjectPosetM_iff.mp S₁.2
  have hS₂ : M S₂.1.arrow := mem_subobjectPosetM_iff.mp S₂.2
  obtain ⟨U, u₁, u₂, u, _, hpo, hu₁, hu₂, _⟩ := exists_isMNUnion_pushout
    isMatchingClass_top hM_mono (fun _ _ m hm ↦ mem_adhesiveMorphisms_iff.mp (hMad m hm))
    hS₁ hS₂ trivial
  obtain ⟨_, hlub⟩ := mono_and_isLUB_of_isPullback_isPushout isMatchingClass_top
    (IsPullback.of_hasPullback S₁.1.arrow S₂.1.arrow).flip hpo hu₁ hu₂ inferInstance
    (mem_adhesiveMorphisms_iff.mp (hMad _ hS₁)) inferInstance trivial
  refine ⟨Subobject.mk u, ?_⟩
  simpa [Subobject.mk_arrow] using hlub

/-- Repaired Corollary `cor:mequiv`: let `M` be a stable system of monomorphisms on a category
`C` with pullbacks containing all split monomorphisms. The following are equivalent:
1. `C` is `M`-adhesive;
2. pushouts along morphisms in `M` exist, every `M`-pushout square is Van Kampen, and every
   pair in `subobjectPosetM M X` has a supremum in `Subobject X` belonging to
   `subobjectPosetM M X`;
3. `M` is stable under pushouts, `M ≤ adhesiveMorphisms C`, and every pair in
   `subobjectPosetM M X` has a supremum in `Subobject X` belonging to `subobjectPosetM M X`.

Note: Erratum #4 (`not_cor_mequiv_literal`) shows that omitting existence of `M`-pushouts from
item (2) makes `(2) → (1)` false. -/
theorem isMAdhesive_tfae [HasPullbacks C] {M : MorphismProperty C}
    (hM : IsStableSystemOfMonos M) (hsplit : splitMonomorphisms C ≤ M) :
    [ IsMAdhesive M,
      (∀ ⦃X Y Z : C⦄ (m : X ⟶ Y) (f : X ⟶ Z), M m → HasPushout f m) ∧
        (∀ ⦃X Y Z Q : C⦄ {f : X ⟶ Z} {m : X ⟶ Y} {n : Z ⟶ Q} {g : Y ⟶ Q},
          M m → (H : IsPushout f m n g) → H.IsVanKampen) ∧
        (∀ (X : C) (S₁ S₂ : subobjectPosetM M X),
          ∃ S : subobjectPosetM M X, IsLUB {S₁.1, S₂.1} S.1),
      M.IsStableUnderCobaseChange ∧ M ≤ adhesiveMorphisms C ∧
        (∀ (X : C) (S₁ S₂ : subobjectPosetM M X),
          ∃ S : subobjectPosetM M X, IsLUB {S₁.1, S₂.1} S.1) ].TFAE := by
  tfae_have 1 → 2 := fun hMad ↦
    ⟨hMad.hasPushout_of_mem, hMad.vanKampen_of_mem,
      exists_sup_mem_subobjectPosetM_of_isMAdhesive hMad hsplit⟩
  tfae_have 2 → 3 := fun ⟨hpo, hvk, hjoins⟩ ↦ by
    have hMad : IsMAdhesive M := ⟨hM, fun _ _ _ _ _ _ ↦ inferInstance, hpo, hvk⟩
    have hMN := (isMAdhesive_iff_isMNAdhesive_top hM hsplit).mp hMad
    exact ⟨hMad.isStableUnderCobaseChange hsplit,
      fun _ _ m hm ↦ mem_adhesiveMorphisms_iff.mpr (hMN.le_nadhesiveMorphisms m hm), hjoins⟩
  tfae_have 3 → 1 := fun ⟨hcb, hMad, hjoins⟩ ↦ by
    let _ : M.IsStableUnderCobaseChange := hcb
    exact isMAdhesive_of_closedUnderUnions hM hsplit hjoins hMad
  tfae_finish

end EquivalenceCorollaries

end Papers.arxiv_2401_12638
