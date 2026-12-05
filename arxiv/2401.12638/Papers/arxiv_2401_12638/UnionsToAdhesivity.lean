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

public import PaperLib.CategoryTheory.Logic.ToposExactnessExt
public import PaperLib.CategoryTheory.Logic.SliceTopos
public import Papers.arxiv_2401_12638.Constructions
public import Papers.arxiv_2401_12638.PreadhesiveMorphisms

/-!
# From $\mathcal{M}, \mathcal{N}$-Unions to $\mathcal{M}, \mathcal{N}$-Adhesivity

This module formalizes Section 4 of `arXiv:2401.12638` (`main.tex:860-1091`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`): closure under $\mathcal{M},\mathcal{N}$-unions
from subobject joins, the kernel-pair lemma (`lem:fon`), the three-quarters cube lemmas
(`lem:q3/4`, `lem:3/4`), the main union-to-adhesivity theorem (`thm:primo`), the corollaries for
adhesivity, quasiadhesivity, and $\mathcal{M}$-adhesivity (`cor:qad`, `cor:mads`), and the
application proving that every elementary topos is adhesive (`prop:stab`, `lem:popb`, `cor:topad`).

## Main declarations

- `Papers.arxiv_2401_12638.isClosedUnderMNUnions_of_subobjectSup`: closure under
  $\mathcal{M}, \mathcal{N}$-unions from binary joins in `subobjectPosetM M X`.
- `Papers.arxiv_2401_12638.kernelPairDiag`, `Papers.arxiv_2401_12638.kernelPairMap`,
  `Papers.arxiv_2401_12638.isPushout_and_isPullback_kernelPairFst`,
  `Papers.arxiv_2401_12638.isPushout_and_isPullback_kernelPairSnd`,
  `Papers.arxiv_2401_12638.isPushout_and_isPullback_kernelPairDiag`: kernel-pair diagram
  pullbacks and stable pushouts (`lem:fon`).
- `Papers.arxiv_2401_12638.isPullback_right_of_stablePushout_cube`,
  `Papers.arxiv_2401_12638.isPullback_right_of_nadhesive_cube`: right-face pullback criteria
  (`lem:q3/4`, `lem:3/4`).
- `Papers.arxiv_2401_12638.isMNAdhesive_of_isClosedUnderMNUnions`: $\mathcal{M}, \mathcal{N}$-
  adhesivity from closure under $\mathcal{M}, \mathcal{N}$-unions (`thm:primo`).
- `Papers.arxiv_2401_12638.adhesive_of_monomorphisms_le_adhesiveMorphisms`,
  `Papers.arxiv_2401_12638.quasiAdhesive_of_regularMono_le_adhesiveMorphisms`,
  `Papers.arxiv_2401_12638.isMAdhesive_of_closedUnderUnions`: corollaries `cor:qad`, `cor:mads`.
- `Papers.arxiv_2401_12638.hasFiniteColimits_of_isElementaryTopos`,
  `Papers.arxiv_2401_12638.isStablePushout_of_isElementaryTopos`,
  `Papers.arxiv_2401_12638.isPullback_and_mono_of_isPushout_mono_of_topos`,
  `Papers.arxiv_2401_12638.monomorphisms_le_adhesiveMorphisms_of_isElementaryTopos`,
  `Papers.arxiv_2401_12638.adhesive_of_isElementaryTopos_via_unions`: application to elementary
  toposes (`prop:stab`, `lem:popb`, `cor:topad`).

## Source correspondence

- Remark (`main.tex:1051-1052`): `isClosedUnderMNUnions_of_subobjectSup`
- Lemma `\label{lem:fon}` (`main.tex:872-928`): `isPushout_and_isPullback_kernelPairDiag`,
  `isStablePushout_kernelPairDiag`, `isPushout_and_isPullback_kernelPairFst`,
  `isStablePushout_kernelPairFst`, `isPushout_and_isPullback_kernelPairSnd`,
  `isStablePushout_kernelPairSnd`
- Lemma `\label{lem:q3/4}` (`main.tex:932-941`): `isPullback_right_of_stablePushout_cube`
- Corollary `\label{lem:3/4}` (`main.tex:944-948`): `isPullback_right_of_nadhesive_cube`
- Theorem `\label{thm:primo}` (`main.tex:956-1027`): `isMNAdhesive_of_isClosedUnderMNUnions`
- Corollary `\label{cor:qad}` (`main.tex:1031-1037`):
  `adhesive_of_monomorphisms_le_adhesiveMorphisms`,
  `quasiAdhesive_of_regularMono_le_adhesiveMorphisms`
- Corollary `\label{cor:mads}` (`main.tex:1045-1047`): `isMAdhesive_of_closedUnderUnions`
- Proposition `\label{prop:stab}` (`main.tex:1065-1067`): `hasFiniteColimits_of_isElementaryTopos`,
  `isStablePushout_of_isElementaryTopos`
- Lemma `\label{lem:popb}` (`main.tex:1072-1076`):
  `isPullback_and_mono_of_isPushout_mono_of_topos`
- Corollary (`main.tex:1082-1084`): `monomorphisms_le_adhesiveMorphisms_of_isElementaryTopos`
- Corollary `\label{cor:topad}` (`main.tex:1088-1090`): `adhesive_of_isElementaryTopos_via_unions`

## Formalization Notes

None in this module.
-/

public section

universe v u

namespace Papers.arxiv_2401_12638

open CategoryTheory CategoryTheory.Limits

/-! ### 1. Subobject Join Closure Helpers -/

section SubobjectJoins

variable {C : Type u} [Category.{v} C]

private lemma respectsIso_of_iso_le_comp {M : MorphismProperty C}
    (hiso : MorphismProperty.isomorphisms C ≤ M) (hcomp : M.IsStableUnderComposition) :
    M.RespectsIso where
  precomp i _ _ hm := hcomp.comp_mem i _
    (hiso _ ((MorphismProperty.isomorphisms.iff i).mpr inferInstance)) hm
  postcomp i _ _ hm := hcomp.comp_mem _ i hm
    (hiso _ ((MorphismProperty.isomorphisms.iff i).mpr inferInstance))

/-- If `M` and `N` respect isomorphisms and every pair of subobjects `S₁, S₂ ∈ subobjectPosetM M X`
with `N S₂.1.arrow` admits a least upper bound in `subobjectPosetM M X`, then `M` is closed under
`M, N`-unions. -/
theorem isClosedUnderMNUnions_of_subobjectSup_of_mem {M N : MorphismProperty C}
    [M.RespectsIso] [N.RespectsIso]
    (hjoins : ∀ (X : C) (S₁ S₂ : subobjectPosetM M X), N S₂.1.arrow →
      ∃ S : subobjectPosetM M X, IsLUB {S₁.1, S₂.1} S.1) :
    IsClosedUnderMNUnions M N := by
  rw [isClosedUnderMNUnions_iff]
  intro U X u hu
  rw [isMNUnion_iff] at hu
  obtain ⟨_, M₀, N₀, m, n, _, _, hm, hnM, hnN, hlub⟩ := hu
  let S₁ : subobjectPosetM M X := ⟨Subobject.mk m, (mk_mem_subobjectPosetM_iff m).mpr hm⟩
  let S₂ : subobjectPosetM M X := ⟨Subobject.mk n, (mk_mem_subobjectPosetM_iff n).mpr hnM⟩
  have hn_arrow : N S₂.1.arrow := by
    have h := N.cancel_left_of_respectsIso (Subobject.underlyingIso n).hom n
    simpa [S₂, Subobject.underlyingIso_hom_comp_eq_mk] using h.mpr hnN
  obtain ⟨S, hS⟩ := hjoins X S₁ S₂ hn_arrow
  have heq : Subobject.mk u = S.1 := hlub.unique hS
  exact (mk_mem_subobjectPosetM_iff u).mp (heq ▸ S.2)

/-- If `M` respects isomorphisms and every pair of subobjects in `subobjectPosetM M X` admits a
least upper bound in `subobjectPosetM M X`, then `M` is closed under `M, N`-unions. -/
theorem isClosedUnderMNUnions_of_subobjectSup {M N : MorphismProperty C} [M.RespectsIso]
    (hjoins : ∀ (X : C) (S₁ S₂ : subobjectPosetM M X),
      ∃ S : subobjectPosetM M X, IsLUB {S₁.1, S₂.1} S.1) :
    IsClosedUnderMNUnions M N := by
  rw [isClosedUnderMNUnions_iff]
  intro U X u hu
  rw [isMNUnion_iff] at hu
  obtain ⟨_, M₀, N₀, m, n, _, _, hm, hnM, _, hlub⟩ := hu
  let S₁ : subobjectPosetM M X := ⟨Subobject.mk m, (mk_mem_subobjectPosetM_iff m).mpr hm⟩
  let S₂ : subobjectPosetM M X := ⟨Subobject.mk n, (mk_mem_subobjectPosetM_iff n).mpr hnM⟩
  obtain ⟨S, hS⟩ := hjoins X S₁ S₂
  have heq : Subobject.mk u = S.1 := hlub.unique hS
  exact (mk_mem_subobjectPosetM_iff u).mp (heq ▸ S.2)

end SubobjectJoins

/-! ### 2. Kernel-Pair Diagrams (`lem:fon`) -/

section KernelPairLemma

variable {C : Type u} [Category.{v} C]

private lemma isMatchingClass_of_isPreadhesiveStructure {M N : MorphismProperty C}
    (hPre : IsPreadhesiveStructure M N) : IsMatchingClass N where
  iso_le := hPre.iso_le_right
  comp := hPre.comp_right
  decomp := hPre.decomp_right
  pullback := hPre.pullback_right
  pushout := hPre.pushout_right

private lemma isStablePushout_and_isPullback_of_nadhesive {N : MorphismProperty C}
    {X Y Z W : C} {n : X ⟶ Z} {m : X ⟶ Y} {p : Z ⟶ W} {q : Y ⟶ W}
    (H : IsPushout n m p q) (hn : N n) (hm : nadhesiveMorphisms N m) :
    IsStablePushout H ∧ IsPullback n m p q := by
  obtain ⟨W₀, p₀, q₀, H₀, hS₀, hpb₀⟩ :=
    (mem_npreadhesiveMorphisms_iff.mp (nadhesiveMorphisms_le_npreadhesiveMorphisms N m hm)) n hn
  let e : W₀ ≅ W := H₀.isColimit.coconePointUniqueUpToIso H.isColimit
  have hL : p₀ ≫ e.hom = p :=
    H₀.isColimit.comp_coconePointUniqueUpToIso_hom H.isColimit WalkingSpan.left
  have hR : q₀ ≫ e.hom = q :=
    H₀.isColimit.comp_coconePointUniqueUpToIso_hom H.isColimit WalkingSpan.right
  exact ⟨isStablePushout_of_isPushout hS₀ H,
    IsPullback.of_iso hpb₀ (Iso.refl X) (Iso.refl Z) (Iso.refl Y) e
      (by simp) (by simp) (by simp [hL]) (by simp [hR])⟩

private lemma isPullback_of_mono_comp_id {X Y Z : C} (f : X ⟶ Y) (m : Y ⟶ Z) [Mono m] :
    IsPullback f (𝟙 X) m (f ≫ m) :=
  IsPullback.of_isLimit (c := PullbackCone.mk f (𝟙 X) (by simp))
    (PullbackCone.IsLimit.mk _ (fun s ↦ s.snd)
      (fun s ↦ by rw [← cancel_mono m, Category.assoc]; simpa using s.condition.symm)
      (fun s ↦ by simp) (fun s u _ hu₂ ↦ by simpa using hu₂))

/-- The canonical diagonal `γ_f : X ⟶ pullback f f` into the kernel pair of `f : X ⟶ Y`. -/
noncomputable def kernelPairDiag {X Y : C} (f : X ⟶ Y) [HasPullback f f] : X ⟶ pullback f f :=
  pullback.lift (𝟙 X) (𝟙 X) rfl

lemma kernelPairDiag_def {X Y : C} (f : X ⟶ Y) [HasPullback f f] :
    kernelPairDiag f = pullback.lift (𝟙 X) (𝟙 X) rfl := by rfl

@[reassoc (attr := simp)]
theorem kernelPairDiag_fst {X Y : C} (f : X ⟶ Y) [HasPullback f f] :
    kernelPairDiag f ≫ pullback.fst f f = 𝟙 X :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem kernelPairDiag_snd {X Y : C} (f : X ⟶ Y) [HasPullback f f] :
    kernelPairDiag f ≫ pullback.snd f f = 𝟙 X :=
  pullback.lift_snd _ _ _

/-- The kernel-pair diagonal `kernelPairDiag f` is a split monomorphism. -/
theorem isSplitMono_kernelPairDiag {X Y : C} (f : X ⟶ Y) [HasPullback f f] :
    IsSplitMono (kernelPairDiag f) :=
  ⟨⟨{ retraction := pullback.fst f f, id := kernelPairDiag_fst f }⟩⟩

/-- Given a commutative square `n ≫ p = m ≫ q`, `kernelPairMap` is the induced morphism
`pullback n n ⟶ pullback q q` between kernel pairs. -/
noncomputable def kernelPairMap {X Y Z W : C} {n : X ⟶ Z} {m : X ⟶ Y} {p : Z ⟶ W} {q : Y ⟶ W}
    (H : CommSq n m p q) [HasPullback n n] [HasPullback q q] :
    pullback n n ⟶ pullback q q :=
  pullback.lift (pullback.fst n n ≫ m) (pullback.snd n n ≫ m) (by
    rw [Category.assoc, Category.assoc, ← H.w, ← Category.assoc, pullback.condition,
      Category.assoc])

lemma kernelPairMap_def {X Y Z W : C} {n : X ⟶ Z} {m : X ⟶ Y} {p : Z ⟶ W} {q : Y ⟶ W}
    (H : CommSq n m p q) [HasPullback n n] [HasPullback q q] :
    kernelPairMap H = pullback.lift (pullback.fst n n ≫ m) (pullback.snd n n ≫ m) (by
      rw [Category.assoc, Category.assoc, ← H.w, ← Category.assoc, pullback.condition,
        Category.assoc]) := by rfl

@[reassoc (attr := simp)]
theorem kernelPairMap_fst {X Y Z W : C} {n : X ⟶ Z} {m : X ⟶ Y} {p : Z ⟶ W} {q : Y ⟶ W}
    (H : CommSq n m p q) [HasPullback n n] [HasPullback q q] :
    kernelPairMap H ≫ pullback.fst q q = pullback.fst n n ≫ m :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem kernelPairMap_snd {X Y Z W : C} {n : X ⟶ Z} {m : X ⟶ Y} {p : Z ⟶ W} {q : Y ⟶ W}
    (H : CommSq n m p q) [HasPullback n n] [HasPullback q q] :
    kernelPairMap H ≫ pullback.snd q q = pullback.snd n n ≫ m :=
  pullback.lift_snd _ _ _

/-- Commutativity of the left-hand kernel-pair square `(kernelPairDiag n, m, kernelPairMap H,
kernelPairDiag q)`. -/
theorem kernelPairDiag_comp_kernelPairMap {X Y Z W : C}
    {n : X ⟶ Z} {m : X ⟶ Y} {p : Z ⟶ W} {q : Y ⟶ W}
    (H : CommSq n m p q) [HasPullback n n] [HasPullback q q] :
    kernelPairDiag n ≫ kernelPairMap H = m ≫ kernelPairDiag q := by
  apply pullback.hom_ext <;> simp

private lemma isPullback_kernelPairFst_of_isPullback [HasPullbacks C]
    {X Y Z W : C} {n : X ⟶ Z} {m : X ⟶ Y} {p : Z ⟶ W} {q : Y ⟶ W}
    (hpb : IsPullback n m p q) :
    IsPullback (pullback.fst n n) (kernelPairMap hpb.toCommSq) m (pullback.fst q q) := by
  have hrect : IsPullback (pullback.snd n n ≫ m) (pullback.fst n n) q (n ≫ p) :=
    (IsPullback.of_hasPullback n n).flip.paste_horiz hpb.flip
  have hL : IsPullback (kernelPairMap hpb.toCommSq) (pullback.fst n n) (pullback.fst q q) m :=
    (isPullback_paste_horiz_iff ⟨kernelPairMap_fst hpb.toCommSq⟩
      (IsPullback.of_hasPullback q q).flip).mp (by
        simpa [kernelPairMap_snd, hpb.w] using hrect)
  exact hL.flip

private lemma isPullback_kernelPairSnd_of_isPullback [HasPullbacks C]
    {X Y Z W : C} {n : X ⟶ Z} {m : X ⟶ Y} {p : Z ⟶ W} {q : Y ⟶ W}
    (hpb : IsPullback n m p q) :
    IsPullback (pullback.snd n n) (kernelPairMap hpb.toCommSq) m (pullback.snd q q) := by
  have hrect : IsPullback (pullback.fst n n ≫ m) (pullback.snd n n) q (n ≫ p) :=
    (IsPullback.of_hasPullback n n).paste_horiz hpb.flip
  have hL : IsPullback (kernelPairMap hpb.toCommSq) (pullback.snd n n) (pullback.snd q q) m :=
    (isPullback_paste_horiz_iff ⟨kernelPairMap_snd hpb.toCommSq⟩
      (IsPullback.of_hasPullback q q)).mp (by
        simpa [kernelPairMap_fst, hpb.w] using hrect)
  exact hL.flip

/-- In Lemma `lem:fon`, the induced map `k : pullback n n ⟶ pullback q q` belongs to `M`, while
`pullback.fst n n`, `pullback.snd n n`, `pullback.fst q q`, `pullback.snd q q`, `q` lie in `N`,
`p` lies in `M`, and the kernel-pair diagonals lie in `M ⊓ N`. -/
theorem kernelPair_mem [HasPullbacks C] {M N : MorphismProperty C}
    (hPre : IsPreadhesiveStructure M N) (hMad : M ≤ nadhesiveMorphisms N)
    (hsplit : splitMonomorphisms C ≤ M ⊓ N)
    {X Y Z W : C} {m : X ⟶ Y} {n : X ⟶ Z} {p : Z ⟶ W} {q : Y ⟶ W}
    (hm : M m) (hn : N n) (H : IsPushout n m p q) :
    M (kernelPairMap H.toCommSq) ∧ M p ∧ N q ∧
      N (pullback.fst n n) ∧ N (pullback.snd n n) ∧
      N (pullback.fst q q) ∧ N (pullback.snd q q) ∧
      (M (kernelPairDiag n) ∧ N (kernelPairDiag n)) ∧
      (M (kernelPairDiag q) ∧ N (kernelPairDiag q)) := by
  obtain ⟨_, hpb⟩ := isStablePushout_and_isPullback_of_nadhesive H hn (hMad m hm)
  have hpb1 := isPullback_kernelPairFst_of_isPullback hpb
  have hkM : M (kernelPairMap H.toCommSq) := hPre.pullback_left.of_isPullback hpb1 hm
  have hpM : M p := hPre.pushout_left.of_isPushout H hm
  have hqN : N q := hPre.pushout_right.of_isPushout H.flip hn
  have hx1N : N (pullback.fst n n) :=
    hPre.pullback_right.of_isPullback (IsPullback.of_hasPullback n n).flip hn
  have hx2N : N (pullback.snd n n) :=
    hPre.pullback_right.of_isPullback (IsPullback.of_hasPullback n n) hn
  have hy1N : N (pullback.fst q q) :=
    hPre.pullback_right.of_isPullback (IsPullback.of_hasPullback q q).flip hqN
  have hy2N : N (pullback.snd q q) :=
    hPre.pullback_right.of_isPullback (IsPullback.of_hasPullback q q) hqN
  have hdn : M (kernelPairDiag n) ∧ N (kernelPairDiag n) :=
    hsplit _ ((mem_splitMonomorphisms_iff).mpr (isSplitMono_kernelPairDiag n))
  have hdq : M (kernelPairDiag q) ∧ N (kernelPairDiag q) :=
    hsplit _ ((mem_splitMonomorphisms_iff).mpr (isSplitMono_kernelPairDiag q))
  exact ⟨hkM, hpM, hqN, hx1N, hx2N, hy1N, hy2N, hdn, hdq⟩

/-- Lemma `lem:fon` (first central square): `(pullback.fst n n, kernelPairMap H, m,
pullback.fst q q)` is both a pushout square and a pullback square. -/
theorem isPushout_and_isPullback_kernelPairFst [HasPullbacks C] {M N : MorphismProperty C}
    (hMad : M ≤ nadhesiveMorphisms N) {X Y Z W : C} {m : X ⟶ Y} {n : X ⟶ Z}
    {p : Z ⟶ W} {q : Y ⟶ W} (hm : M m) (hn : N n) (H : IsPushout n m p q) :
    IsPushout (pullback.fst n n) (kernelPairMap H.toCommSq) m (pullback.fst q q) ∧
      IsPullback (pullback.fst n n) (kernelPairMap H.toCommSq) m (pullback.fst q q) := by
  obtain ⟨hS, hpb⟩ := isStablePushout_and_isPullback_of_nadhesive H hn (hMad m hm)
  have hpb1 := isPullback_kernelPairFst_of_isPullback hpb
  have hpb2 := isPullback_kernelPairSnd_of_isPullback hpb
  have hpo := (isStablePushout_iff H).mp hS (pullback.fst n n) (kernelPairMap H.toCommSq)
    m (pullback.fst q q) (pullback.snd n n) n (pullback.snd q q) q
    (IsPullback.of_hasPullback n n) hpb2.flip hpb.flip
    (IsPullback.of_hasPullback q q) ⟨(kernelPairMap_fst H.toCommSq).symm⟩
  exact ⟨hpo, hpb1⟩

/-- Lemma `lem:fon` (stability of the first central square). -/
theorem isStablePushout_kernelPairFst [HasPullbacks C] {M N : MorphismProperty C}
    (hPre : IsPreadhesiveStructure M N) (hMad : M ≤ nadhesiveMorphisms N)
    {X Y Z W : C} {m : X ⟶ Y} {n : X ⟶ Z} {p : Z ⟶ W} {q : Y ⟶ W}
    (hm : M m) (hn : N n) (H : IsPushout n m p q) :
    IsStablePushout (isPushout_and_isPullback_kernelPairFst hMad hm hn H).1 := by
  obtain ⟨hpo, hpb1⟩ := isPushout_and_isPullback_kernelPairFst hMad hm hn H
  have hkM : M (kernelPairMap H.toCommSq) := hPre.pullback_left.of_isPullback hpb1 hm
  have hx1N : N (pullback.fst n n) :=
    hPre.pullback_right.of_isPullback (IsPullback.of_hasPullback n n).flip hn
  exact (isStablePushout_and_isPullback_of_nadhesive hpo hx1N (hMad _ hkM)).1

/-- Lemma `lem:fon` (second central square): `(pullback.snd n n, kernelPairMap H, m,
pullback.snd q q)` is both a pushout square and a pullback square. -/
theorem isPushout_and_isPullback_kernelPairSnd [HasPullbacks C] {M N : MorphismProperty C}
    (hMad : M ≤ nadhesiveMorphisms N) {X Y Z W : C} {m : X ⟶ Y} {n : X ⟶ Z}
    {p : Z ⟶ W} {q : Y ⟶ W} (hm : M m) (hn : N n) (H : IsPushout n m p q) :
    IsPushout (pullback.snd n n) (kernelPairMap H.toCommSq) m (pullback.snd q q) ∧
      IsPullback (pullback.snd n n) (kernelPairMap H.toCommSq) m (pullback.snd q q) := by
  obtain ⟨hS, hpb⟩ := isStablePushout_and_isPullback_of_nadhesive H hn (hMad m hm)
  have hpb1 := isPullback_kernelPairFst_of_isPullback hpb
  have hpb2 := isPullback_kernelPairSnd_of_isPullback hpb
  have hpo := (isStablePushout_iff H).mp hS (pullback.snd n n) (kernelPairMap H.toCommSq)
    m (pullback.snd q q) (pullback.fst n n) n (pullback.fst q q) q
    (IsPullback.of_hasPullback n n).flip hpb1.flip hpb.flip
    (IsPullback.of_hasPullback q q).flip ⟨(kernelPairMap_snd H.toCommSq).symm⟩
  exact ⟨hpo, hpb2⟩

/-- Lemma `lem:fon` (stability of the second central square). -/
theorem isStablePushout_kernelPairSnd [HasPullbacks C] {M N : MorphismProperty C}
    (hPre : IsPreadhesiveStructure M N) (hMad : M ≤ nadhesiveMorphisms N)
    {X Y Z W : C} {m : X ⟶ Y} {n : X ⟶ Z} {p : Z ⟶ W} {q : Y ⟶ W}
    (hm : M m) (hn : N n) (H : IsPushout n m p q) :
    IsStablePushout (isPushout_and_isPullback_kernelPairSnd hMad hm hn H).1 := by
  obtain ⟨hpo, hpb2⟩ := isPushout_and_isPullback_kernelPairSnd hMad hm hn H
  have hkM : M (kernelPairMap H.toCommSq) := hPre.pullback_left.of_isPullback hpb2 hm
  have hx2N : N (pullback.snd n n) :=
    hPre.pullback_right.of_isPullback (IsPullback.of_hasPullback n n) hn
  exact (isStablePushout_and_isPullback_of_nadhesive hpo hx2N (hMad _ hkM)).1

/-- Lemma `lem:fon` (leftmost diagonal square): `(kernelPairDiag n, m, kernelPairMap H,
kernelPairDiag q)` is both a pushout square and a pullback square. -/
theorem isPushout_and_isPullback_kernelPairDiag [HasPullbacks C] {M N : MorphismProperty C}
    (hPre : IsPreadhesiveStructure M N) (hMad : M ≤ nadhesiveMorphisms N)
    (hsplit : splitMonomorphisms C ≤ M ⊓ N) (hclosed : IsClosedUnderMNUnions M N)
    {X Y Z W : C} {m : X ⟶ Y} {n : X ⟶ Z} {p : Z ⟶ W} {q : Y ⟶ W}
    (hm : M m) (hn : N n) (H : IsPushout n m p q) :
    IsPushout (kernelPairDiag n) m (kernelPairMap H.toCommSq) (kernelPairDiag q) ∧
      IsPullback (kernelPairDiag n) m (kernelPairMap H.toCommSq) (kernelPairDiag q) := by
  obtain ⟨hkM, _, _, hx1N, _, _, _, ⟨_, hdnN⟩, ⟨hdqM, hdqN⟩⟩ :=
    kernelPair_mem hPre hMad hsplit hm hn H
  obtain ⟨hpo1, hpb1⟩ := isPushout_and_isPullback_kernelPairFst hMad hm hn H
  have hcomm : CommSq (kernelPairDiag n) m (kernelPairMap H.toCommSq) (kernelPairDiag q) :=
    ⟨kernelPairDiag_comp_kernelPairMap H.toCommSq⟩
  have hpb_id : IsPullback (𝟙 X) m m (𝟙 Y) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have hpb_diag : IsPullback (kernelPairDiag n) m (kernelPairMap H.toCommSq) (kernelPairDiag q) :=
    (isPullback_paste_horiz_iff hcomm hpb1).mp (by simpa using hpb_id)
  obtain ⟨E, p₁, p₂, H_E, _, _⟩ :=
    (mem_npreadhesiveMorphisms_iff.mp (nadhesiveMorphisms_le_npreadhesiveMorphisms N m (hMad m hm)))
      (kernelPairDiag n) hdnN
  let e : E ⟶ pullback q q := H_E.desc (kernelPairMap H.toCommSq) (kernelPairDiag q) hcomm.w
  have he1 : p₁ ≫ e = kernelPairMap H.toCommSq := H_E.inl_desc _ _ _
  have he2 : p₂ ≫ e = kernelPairDiag q := H_E.inr_desc _ _ _
  have hk_mono : Mono (kernelPairMap H.toCommSq) :=
    (MorphismProperty.monomorphisms.iff _).mp (hPre.mono_le _ hkM)
  have hdq_mono : Mono (kernelPairDiag q) :=
    (MorphismProperty.monomorphisms.iff _).mp (hPre.mono_le _ hdqM)
  obtain ⟨he_mono, hlub⟩ := mono_and_isLUB_of_isPullback_isPushout
    (isMatchingClass_of_isPreadhesiveStructure hPre) hpb_diag.flip H_E.flip he2 he1
    hk_mono (hMad _ hkM) hdq_mono hdqN
  have heM : M e := (isClosedUnderMNUnions_iff.mp hclosed) e (isMNUnion_iff.mpr
    ⟨he_mono, pullback n n, Y, kernelPairMap H.toCommSq, kernelPairDiag q,
      hk_mono, hdq_mono, hkM, hdqM, hdqN, hlub⟩)
  let h : E ⟶ Y := H_E.desc (pullback.fst n n ≫ m) (𝟙 Y) (by
    rw [← Category.assoc, kernelPairDiag_fst, Category.id_comp, Category.comp_id])
  have hh1 : p₁ ≫ h = pullback.fst n n ≫ m := H_E.inl_desc _ _ _
  have hh2 : p₂ ≫ h = 𝟙 Y := H_E.inr_desc _ _ _
  have hpo_id : IsPushout (𝟙 X) m m (𝟙 Y) := IsPushout.of_horiz_isIso ⟨by simp⟩
  have hpo_right1 : IsPushout (pullback.fst n n) p₁ m h :=
    (isPushout_paste_horiz_iff H_E ⟨hh1.symm⟩).mp (by simpa [hh2] using hpo_id)
  have hhN : N h := hPre.pushout_right.of_isPushout hpo_right1.flip hx1N
  have hey1 : e ≫ pullback.fst q q = h := H_E.hom_ext
    (by rw [← Category.assoc, he1, kernelPairMap_fst, hh1])
    (by rw [← Category.assoc, he2, kernelPairDiag_fst, hh2])
  have hpo_right2 : IsPushout e h (pullback.fst q q) (𝟙 Y) :=
    (isPushout_paste_horiz_iff hpo_right1.flip ⟨by rw [hey1, Category.comp_id]⟩).mp (by
      simpa [he1] using hpo1.flip)
  obtain ⟨_, hpb_right2⟩ :=
    isStablePushout_and_isPullback_of_nadhesive hpo_right2.flip hhN (hMad _ heM)
  have _ : IsIso e := hpb_right2.isIso_snd_of_isIso
  have hpo_diag : IsPushout (kernelPairDiag n) m (kernelPairMap H.toCommSq) (kernelPairDiag q) :=
    IsPushout.of_iso H_E (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso e)
      (by simp) (by simp) (by simp [he1]) (by simp [he2])
  exact ⟨hpo_diag, hpb_diag⟩

/-- Lemma `lem:fon` (stability of the leftmost diagonal square). -/
theorem isStablePushout_kernelPairDiag [HasPullbacks C] {M N : MorphismProperty C}
    (hPre : IsPreadhesiveStructure M N) (hMad : M ≤ nadhesiveMorphisms N)
    (hsplit : splitMonomorphisms C ≤ M ⊓ N) (hclosed : IsClosedUnderMNUnions M N)
    {X Y Z W : C} {m : X ⟶ Y} {n : X ⟶ Z} {p : Z ⟶ W} {q : Y ⟶ W}
    (hm : M m) (hn : N n) (H : IsPushout n m p q) :
    IsStablePushout
      (isPushout_and_isPullback_kernelPairDiag hPre hMad hsplit hclosed hm hn H).1 := by
  obtain ⟨hpo, _⟩ := isPushout_and_isPullback_kernelPairDiag hPre hMad hsplit hclosed hm hn H
  have hdn : M (kernelPairDiag n) ∧ N (kernelPairDiag n) :=
    hsplit _ ((mem_splitMonomorphisms_iff).mpr (isSplitMono_kernelPairDiag n))
  exact (isStablePushout_and_isPullback_of_nadhesive hpo hdn.2 (hMad _ hm)).1

end KernelPairLemma

/-! ### 3. Three-Quarters Cube Lemmas (`lem:q3/4` and `lem:3/4`) -/

section ThreeQuartersCube

variable {C : Type u} [Category.{v} C]

/-- Lemma `lem:q3/4`: in a category with pullbacks, if a commutative cube has pullbacks as its left,
back, bottom, and top faces, `p` and `p'` are monomorphisms, and the top face is a stable pushout,
then the right face `(p', z, w, p)` is a pullback. -/
theorem isPullback_right_of_stablePushout_cube [HasPullbacks C]
    {X Y Z W X' Y' Z' W' : C}
    {n : X ⟶ Z} {m : X ⟶ Y} {p : Z ⟶ W} {q : Y ⟶ W}
    {n' : X' ⟶ Z'} {m' : X' ⟶ Y'} {p' : Z' ⟶ W'} {q' : Y' ⟶ W'}
    {x : X' ⟶ X} {y : Y' ⟶ Y} {z : Z' ⟶ Z} {w : W' ⟶ W}
    {Htop : IsPushout n' m' p' q'} (hS : IsStablePushout Htop)
    (hpb_top : IsPullback n' m' p' q') (hpb_bot : IsPullback n m p q)
    (hpb_L : IsPullback m' x y m) (hpb_B : IsPullback n' x z n)
    (hcomm_F : CommSq q' y w q) (hcomm_R : CommSq p' z w p)
    [Mono p] [Mono p'] :
    IsPullback p' z w p := by
  have hO1 : IsPullback (n' ≫ z) m' p (q' ≫ w) := by
    rw [hpb_B.w, hcomm_F.w]
    exact hpb_L.flip.paste_horiz hpb_bot
  have hL2 : IsPullback (𝟙 Z') (𝟙 Z') p' p' := by
    simpa using isPullback_of_mono_comp_id (𝟙 Z') p'
  have hO2 : IsPullback (𝟙 Z' ≫ z) (𝟙 Z') p (p' ≫ w) := by
    rw [Category.id_comp, hcomm_R.w]
    exact isPullback_of_mono_comp_id z p
  exact (isPullback_right_of_isStablePushout hS hcomm_R.flip hpb_top hO1 hL2 hO2).flip

/-- Corollary `lem:3/4`: in a category with pullbacks equipped with a preadhesive structure `(M, N)`
satisfying `M ≤ nadhesiveMorphisms N`, if a commutative cube has `m ∈ M`, `n ∈ N`, top and bottom
faces pushouts, and left and back faces pullbacks, then the right face `(p', z, w, p)` is a
pullback. -/
theorem isPullback_right_of_nadhesive_cube [HasPullbacks C]
    {M N : MorphismProperty C} (hPre : IsPreadhesiveStructure M N)
    (hMad : M ≤ nadhesiveMorphisms N)
    {X Y Z W X' Y' Z' W' : C}
    {n : X ⟶ Z} {m : X ⟶ Y} {p : Z ⟶ W} {q : Y ⟶ W}
    {n' : X' ⟶ Z'} {m' : X' ⟶ Y'} {p' : Z' ⟶ W'} {q' : Y' ⟶ W'}
    {x : X' ⟶ X} {y : Y' ⟶ Y} {z : Z' ⟶ Z} {w : W' ⟶ W}
    (hm : M m) (hn : N n)
    (Htop : IsPushout n' m' p' q') (Hbot : IsPushout n m p q)
    (hpb_L : IsPullback m' x y m) (hpb_B : IsPullback n' x z n)
    (hcomm_F : CommSq q' y w q) (hcomm_R : CommSq p' z w p) :
    IsPullback p' z w p := by
  have hm' : M m' := hPre.pullback_left.of_isPullback hpb_L.flip hm
  have hn' : N n' := hPre.pullback_right.of_isPullback hpb_B.flip hn
  obtain ⟨_, hpb_bot⟩ := isStablePushout_and_isPullback_of_nadhesive Hbot hn (hMad m hm)
  obtain ⟨hS_top, hpb_top⟩ := isStablePushout_and_isPullback_of_nadhesive Htop hn' (hMad m' hm')
  have hpM : M p := hPre.pushout_left.of_isPushout Hbot hm
  have hp'M : M p' := hPre.pushout_left.of_isPushout Htop hm'
  have _ : Mono p := (MorphismProperty.monomorphisms.iff p).mp (hPre.mono_le p hpM)
  have _ : Mono p' := (MorphismProperty.monomorphisms.iff p').mp (hPre.mono_le p' hp'M)
  exact isPullback_right_of_stablePushout_cube hS_top hpb_top hpb_bot hpb_L hpb_B hcomm_F hcomm_R

end ThreeQuartersCube

/-! ### 4. Main Union-to-Adhesivity Theorem and Corollaries (`thm:primo`, `cor:qad`, `cor:mads`) -/

section MainTheoremAndCorollaries

variable {C : Type u} [Category.{v} C]

/-- Theorem `thm:primo`: if `(M, N)` is a preadhesive structure on a category `C` with pullbacks
such that `splitMonomorphisms C ≤ M ⊓ N`, `M ≤ nadhesiveMorphisms N`, and `M` is closed under
`M, N`-unions, then `C` is `M, N`-adhesive. -/
theorem isMNAdhesive_of_isClosedUnderMNUnions [HasPullbacks C]
    {M N : MorphismProperty C} (hPre : IsPreadhesiveStructure M N)
    (hsplit : splitMonomorphisms C ≤ M ⊓ N) (hMad : M ≤ nadhesiveMorphisms N)
    (hclosed : IsClosedUnderMNUnions M N) :
    IsMNAdhesive M N where
  preadhesive := hPre
  hasPullback_of_mem _ _ _ _ _ _ := inferInstance
  hasPushout_of_mem _ _ _ m n hm hn := by
    obtain ⟨_, _, _, H, _, _⟩ :=
      (mem_npreadhesiveMorphisms_iff.mp
        (nadhesiveMorphisms_le_npreadhesiveMorphisms N m (hMad m hm))) n hn
    exact H.hasPushout
  vanKampen_of_mem {X Y Z W} n m p q hm hn H := by
    obtain ⟨hS_bot, hpb_bot⟩ := isStablePushout_and_isPullback_of_nadhesive H hn (hMad m hm)
    intro X' Z' Y' W' n' m' p' q' x z y w hn' hm' hp' hq' htop
    refine ⟨fun Htop ↦ ?_, fun ⟨hp_pb, hq_pb⟩ ↦
      (isStablePushout_iff H).mp hS_bot n' m' p' q' x z y w hn' hm' hp_pb hq_pb htop⟩
    have hpb_right := isPullback_right_of_nadhesive_cube hPre hMad hm hn Htop H hm' hn' hq' hp'
    refine ⟨hpb_right, ?_⟩
    have hm'M : M m' := hPre.pullback_left.of_isPullback hm'.flip hm
    have hn'N : N n' := hPre.pullback_right.of_isPullback hn'.flip hn
    obtain ⟨hS_top, hpb_top⟩ := isStablePushout_and_isPullback_of_nadhesive Htop hn'N (hMad m' hm'M)
    obtain ⟨hpo_diag, hpb_diag⟩ :=
      isPushout_and_isPullback_kernelPairDiag hPre hMad hsplit hclosed hm hn H
    have hS_diag := isStablePushout_kernelPairDiag hPre hMad hsplit hclosed hm hn H
    obtain ⟨hpo_diag', hpb_diag'⟩ :=
      isPushout_and_isPullback_kernelPairDiag hPre hMad hsplit hclosed hm'M hn'N Htop
    have hdn : M (kernelPairDiag n) ∧ N (kernelPairDiag n) :=
      hsplit _ ((mem_splitMonomorphisms_iff).mpr (isSplitMono_kernelPairDiag n))
    have _ : Mono (kernelPairDiag q) := (isSplitMono_kernelPairDiag q).mono
    have _ : Mono (kernelPairDiag q') := (isSplitMono_kernelPairDiag q').mono
    let t₁ : pullback n' n' ⟶ pullback n n :=
      pullback.lift (pullback.fst n' n' ≫ x) (pullback.snd n' n' ≫ x) (by
        rw [Category.assoc, Category.assoc, ← hn'.w, ← Category.assoc, pullback.condition,
          Category.assoc, hn'.w])
    have ht₁_1 : t₁ ≫ pullback.fst n n = pullback.fst n' n' ≫ x := pullback.lift_fst _ _ _
    have ht₁_2 : t₁ ≫ pullback.snd n n = pullback.snd n' n' ≫ x := pullback.lift_snd _ _ _
    let t₂ : pullback q' q' ⟶ pullback q q :=
      pullback.lift (pullback.fst q' q' ≫ y) (pullback.snd q' q' ≫ y) (by
        rw [Category.assoc, Category.assoc, ← hq'.w, ← Category.assoc, pullback.condition,
          Category.assoc, hq'.w])
    have ht₂_1 : t₂ ≫ pullback.fst q q = pullback.fst q' q' ≫ y := pullback.lift_fst _ _ _
    have ht₂_2 : t₂ ≫ pullback.snd q q = pullback.snd q' q' ≫ y := pullback.lift_snd _ _ _
    have hpb_t₁_2 : IsPullback t₁ (pullback.snd n' n') (pullback.snd n n) x :=
      isPullback_left_of_cube hn'.toCommSq ⟨ht₁_1.symm⟩ ⟨ht₁_2⟩
        (IsPullback.of_hasPullback n n) hn'.flip (IsPullback.of_hasPullback n' n')
    have hsq_dn : kernelPairDiag n' ≫ t₁ = x ≫ kernelPairDiag n := by
      apply pullback.hom_ext <;> simp [ht₁_1, ht₁_2]
    have hsq_dq : kernelPairDiag q' ≫ t₂ = y ≫ kernelPairDiag q := by
      apply pullback.hom_ext <;> simp [ht₂_1, ht₂_2]
    have hsq_k : kernelPairMap Htop.toCommSq ≫ t₂ = t₁ ≫ kernelPairMap H.toCommSq := by
      apply pullback.hom_ext
      · calc
          (kernelPairMap Htop.toCommSq ≫ t₂) ≫ pullback.fst q q
              = kernelPairMap Htop.toCommSq ≫ pullback.fst q' q' ≫ y := by
                  rw [Category.assoc, ht₂_1]
          _ = pullback.fst n' n' ≫ x ≫ m := by
                  rw [← Category.assoc, kernelPairMap_fst, Category.assoc, hm'.w]
          _ = (t₁ ≫ kernelPairMap H.toCommSq) ≫ pullback.fst q q := by
                  rw [← Category.assoc, ← ht₁_1, Category.assoc, ← kernelPairMap_fst H.toCommSq,
                    ← Category.assoc]
      · calc
          (kernelPairMap Htop.toCommSq ≫ t₂) ≫ pullback.snd q q
              = kernelPairMap Htop.toCommSq ≫ pullback.snd q' q' ≫ y := by
                  rw [Category.assoc, ht₂_2]
          _ = pullback.snd n' n' ≫ x ≫ m := by
                  rw [← Category.assoc, kernelPairMap_snd, Category.assoc, hm'.w]
          _ = (t₁ ≫ kernelPairMap H.toCommSq) ≫ pullback.snd q q := by
                  rw [← Category.assoc, ← ht₁_2, Category.assoc, ← kernelPairMap_snd H.toCommSq,
                    ← Category.assoc]
    have hpb_x : IsPullback (𝟙 X') x x (𝟙 X) := IsPullback.of_horiz_isIso ⟨by simp⟩
    have hpb_dn : IsPullback (kernelPairDiag n') x t₁ (kernelPairDiag n) :=
      (isPullback_paste_horiz_iff ⟨hsq_dn⟩ hpb_t₁_2.flip).mp (by simpa using hpb_x)
    have hS_diag' := isStablePushout_kernelPairDiag hPre hMad hsplit hclosed hm'M hn'N Htop
    have hpb_dq : IsPullback (kernelPairDiag q') y t₂ (kernelPairDiag q) :=
      isPullback_right_of_stablePushout_cube hS_diag'.flip hpb_diag'.flip hpb_diag.flip
        hpb_dn hm' ⟨hsq_k⟩ ⟨hsq_dq⟩
    have hpb_k : IsPullback (kernelPairMap Htop.toCommSq) t₁ t₂ (kernelPairMap H.toCommSq) :=
      isPullback_right_of_nadhesive_cube hPre hMad hm hdn.2 hpo_diag' hpo_diag hm' hpb_dn
        ⟨hsq_dq⟩ ⟨hsq_k⟩
    have hO2_rect : IsPullback (pullback.snd n' n' ≫ m') t₁ y (pullback.snd n n ≫ m) :=
      hpb_t₁_2.flip.paste_horiz hm'
    have hpb_y : IsPullback (𝟙 Y') y y (𝟙 Y) := IsPullback.of_horiz_isIso ⟨by simp⟩
    have hpb_y2 : IsPullback (pullback.snd q' q') t₂ y (pullback.snd q q) :=
      isPullback_right_of_isStablePushout hS_diag ⟨ht₂_2.symm⟩ hpb_dq
        (by simpa using hpb_y) hpb_k (by simpa [kernelPairMap_snd] using hO2_rect)
    have hO1_final : IsPullback (pullback.fst q' q' ≫ y) (pullback.snd q' q') q (q' ≫ w) := by
      rw [← ht₂_1, hq'.w]
      exact hpb_y2.flip.paste_horiz (IsPullback.of_hasPullback q q)
    have hO2_final : IsPullback (m' ≫ y) n' q (p' ≫ w) := by
      rw [hm'.w, hp'.w]
      exact hn'.flip.paste_horiz hpb_bot.flip
    exact (isPullback_right_of_isStablePushout hS_top hq'.flip
      (IsPullback.of_hasPullback q' q') hO1_final hpb_top.flip hO2_final).flip

/-- Corollary `cor:qad(1)`: in a category `C` with pullbacks, if every monomorphism is adhesive
(`monomorphisms C ≤ adhesiveMorphisms C`), then `C` is adhesive. -/
theorem adhesive_of_monomorphisms_le_adhesiveMorphisms [HasPullbacks C]
    (hMad : MorphismProperty.monomorphisms C ≤ adhesiveMorphisms C) :
    Adhesive C := by
  have hEq : MorphismProperty.monomorphisms C = adhesiveMorphisms C :=
    le_antisymm hMad adhesiveMorphisms_le_monomorphisms
  have hPre : IsPreadhesiveStructure (MorphismProperty.monomorphisms C) ⊤ := by
    rw [hEq]
    exact isPreadhesiveStructure_adhesiveMorphisms
  have hsplit : splitMonomorphisms C ≤ MorphismProperty.monomorphisms C ⊓ ⊤ :=
    fun _ _ f hf ↦
      ⟨(MorphismProperty.monomorphisms.iff f).mpr (mem_splitMonomorphisms_iff.mp hf).mono,
        trivial⟩
  have hclosed : IsClosedUnderMNUnions (MorphismProperty.monomorphisms C) ⊤ := by
    rw [isClosedUnderMNUnions_iff]
    intro _ _ u hu
    obtain ⟨hu_mono, _⟩ := isMNUnion_iff.mp hu
    exact (MorphismProperty.monomorphisms.iff u).mpr hu_mono
  exact adhesive_iff_isMNAdhesive.mpr
    (isMNAdhesive_of_isClosedUnderMNUnions hPre hsplit
      (fun _ _ m hm ↦ mem_adhesiveMorphisms_iff.mp (hMad m hm)) hclosed)

/-- Corollary `cor:qad(2)`: in a category `C` with pullbacks, if every regular monomorphism is
adhesive (`regularMono C ≤ adhesiveMorphisms C`) and `subobjectPosetM (regularMono C) X` is
closed under binary joins for every `X : C`, then `C` is quasiadhesive. -/
theorem quasiAdhesive_of_regularMono_le_adhesiveMorphisms [HasPullbacks C]
    (hMad : MorphismProperty.regularMono C ≤ adhesiveMorphisms C)
    (hjoins : ∀ (X : C) (S₁ S₂ : subobjectPosetM (MorphismProperty.regularMono C) X),
      ∃ S : subobjectPosetM (MorphismProperty.regularMono C) X, IsLUB {S₁.1, S₂.1} S.1) :
    QuasiAdhesive C := by
  have hEq : MorphismProperty.regularMono C = adhesiveMorphisms C :=
    le_antisymm hMad adhesiveMorphisms_le_regularMono
  have hPre : IsPreadhesiveStructure (MorphismProperty.regularMono C) ⊤ := by
    rw [hEq]
    exact isPreadhesiveStructure_adhesiveMorphisms
  have hsplit : splitMonomorphisms C ≤ MorphismProperty.regularMono C ⊓ ⊤ :=
    fun _ _ f hf ↦ by
      have _ : IsSplitMono f := mem_splitMonomorphisms_iff.mp hf
      exact ⟨⟨⟨RegularMono.ofIsSplitMono f⟩⟩, trivial⟩
  have _ : (MorphismProperty.regularMono C).RespectsIso :=
    respectsIso_of_iso_le_comp hPre.iso_le_left hPre.comp_left
  have hclosed : IsClosedUnderMNUnions (MorphismProperty.regularMono C) ⊤ :=
    isClosedUnderMNUnions_of_subobjectSup hjoins
  exact quasiAdhesive_iff_isMNAdhesive.mpr
    (isMNAdhesive_of_isClosedUnderMNUnions hPre hsplit
      (fun _ _ m hm ↦ mem_adhesiveMorphisms_iff.mp (hMad m hm)) hclosed)

/-- Corollary `cor:mads`: let `M` be a stable system of monomorphisms in a category `C` with
pullbacks. If `M` is stable under pushouts, contains all split monomorphisms, is closed under
binary joins in `subobjectPosetM M X`, and satisfies `M ≤ adhesiveMorphisms C`, then `C` is
`M`-adhesive. -/
theorem isMAdhesive_of_closedUnderUnions [HasPullbacks C] {M : MorphismProperty C}
    (hM : IsStableSystemOfMonos M) [M.IsStableUnderCobaseChange]
    (hsplit : splitMonomorphisms C ≤ M)
    (hjoins : ∀ (X : C) (S₁ S₂ : subobjectPosetM M X),
      ∃ S : subobjectPosetM M X, IsLUB {S₁.1, S₂.1} S.1)
    (hMad : M ≤ adhesiveMorphisms C) :
    IsMAdhesive M := by
  have hPre : IsPreadhesiveStructure M ⊤ :=
    ⟨hM.mono_le, hM.iso_le, fun _ _ _ _ ↦ trivial, hM.comp, inferInstance,
      have _ := hasOfPostcompProperty_monomorphisms_of_isStableSystemOfMonos hM
      MorphismProperty.HasOfPostcompProperty.of_le M _ hM.mono_le,
      inferInstance, inferInstance, hM.pullback, inferInstance, inferInstance, inferInstance⟩
  have hsplit' : splitMonomorphisms C ≤ M ⊓ ⊤ := fun _ _ f hf ↦ ⟨hsplit f hf, trivial⟩
  have _ : M.RespectsIso := respectsIso_of_iso_le_comp hM.iso_le hM.comp
  have hclosed : IsClosedUnderMNUnions M ⊤ := isClosedUnderMNUnions_of_subobjectSup hjoins
  exact (isMAdhesive_iff_isMNAdhesive_top_of_isStableUnderCobaseChange hM).mpr
    (isMNAdhesive_of_isClosedUnderMNUnions hPre hsplit'
      (fun _ _ m hm ↦ mem_adhesiveMorphisms_iff.mp (hMad m hm)) hclosed)

end MainTheoremAndCorollaries

/-! ### 5. Application to Elementary Toposes (`prop:stab`, `lem:popb`, `cor:topad`) -/

section Toposes

/-- Proposition `prop:stab(1)`: every elementary topos has all finite colimits. -/
theorem hasFiniteColimits_of_isElementaryTopos {C : Type u} [Category.{v} C]
    [IsElementaryTopos C] : HasFiniteColimits C :=
  CategoryTheory.hasFiniteColimits_of_isElementaryTopos

/-- Proposition `prop:stab(2)`: in an elementary topos, every pushout square is stable. -/
theorem isStablePushout_of_isElementaryTopos {C : Type u} [Category.{v} C]
    [IsElementaryTopos C] {A B C₀ D : C} {f : A ⟶ B} {m : A ⟶ C₀} {n : B ⟶ D} {g : C₀ ⟶ D}
    (H : IsPushout f m n g) : IsStablePushout H :=
  (isStablePushout_iff_isUniversalColimit H).mpr
    (isUniversalColimit_of_isElementaryTopos H.isColimit)

/-- Lemma `lem:popb`: in an elementary topos, every pushout square along a monomorphism `m` is also
a pullback square and the opposite morphism `n` is a monomorphism. -/
theorem isPullback_and_mono_of_isPushout_mono_of_topos {C : Type u} [Category.{v} C]
    [IsElementaryTopos C] {A B C₀ D : C} {f : A ⟶ B} {m : A ⟶ C₀} {n : B ⟶ D} {g : C₀ ⟶ D}
    [Mono m] (H : IsPushout f m n g) : IsPullback f m n g ∧ Mono n :=
  isPullback_and_mono_of_isPushout_mono_of_isElementaryTopos H

/-- Corollary (`main.tex:1082-1084`): in any elementary topos `C`, every monomorphism is an
adhesive morphism. -/
theorem monomorphisms_le_adhesiveMorphisms_of_isElementaryTopos
    {C : Type u} [Category.{v} C] [IsElementaryTopos C] :
    MorphismProperty.monomorphisms C ≤ adhesiveMorphisms C := by
  intro X Y m hm
  have _ : HasFiniteColimits C := CategoryTheory.hasFiniteColimits_of_isElementaryTopos
  have _ : Mono m := (MorphismProperty.monomorphisms.iff m).mp hm
  rw [mem_adhesiveMorphisms_iff, mem_nadhesiveMorphisms_iff]
  intro X' Y' g m' f hpb
  have _ : Mono m' := (MorphismProperty.monomorphisms.iff m').mp
    ((inferInstance : (MorphismProperty.monomorphisms C).IsStableUnderBaseChange).of_isPullback
      hpb hm)
  rw [mem_npreadhesiveMorphisms_iff]
  intro Z n _
  have H : IsPushout n m' (pushout.inl n m') (pushout.inr n m') := IsPushout.of_hasPushout n m'
  exact ⟨pushout n m', pushout.inl n m', pushout.inr n m', H,
    isStablePushout_of_isElementaryTopos H,
    (isPullback_and_mono_of_isPushout_mono_of_topos H).1⟩

/-- Corollary `cor:topad`: every elementary topos is an adhesive category. -/
theorem adhesive_of_isElementaryTopos_via_unions {C : Type u} [Category.{v} C]
    [IsElementaryTopos C] : Adhesive C :=
  adhesive_of_monomorphisms_le_adhesiveMorphisms
    monomorphisms_le_adhesiveMorphisms_of_isElementaryTopos

end Toposes

end Papers.arxiv_2401_12638
