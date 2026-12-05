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

public import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Van Kampen Squares, Stable Pushouts, and Diagram Cancellation Lemmas

This module formalizes Subsection 2.1 of `arXiv:2401.12638`: pullback-stable pushout squares (the
"if" half of the Van Kampen condition), isomorphism invariance and chosen-pullback criteria for
stability and Van Kampen pushouts, horizontal pullback/pushout pasting and cancellation, cube
completion and left-face pullback descent, monicity and pullback exactness of Van Kampen pushouts
along monomorphisms, and Garner–Lack pullback left-cancellation along a stable pushout, all under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_12638.IsStablePushout`,
  `Papers.arxiv_2401_12638.isStablePushout_iff_isUniversalColimit`: pullback-stable pushout
  squares and equivalence with `CategoryTheory.IsUniversalColimit`.
- `Papers.arxiv_2401_12638.isStablePushout_of_isPushout`,
  `Papers.arxiv_2401_12638.isVanKampen_of_isPushout`,
  `Papers.arxiv_2401_12638.isStablePushout_of_chosen_pullbacks`,
  `Papers.arxiv_2401_12638.isVanKampen_of_chosen_back_pullback`: isomorphism invariance and
  chosen-pullback criteria for stability and the Van Kampen condition.
- `Papers.arxiv_2401_12638.isPullback_paste_horiz_iff`,
  `Papers.arxiv_2401_12638.existsUnique_cube_pullback_lift`,
  `Papers.arxiv_2401_12638.isPullback_left_of_cube`,
  `Papers.arxiv_2401_12638.isPushout_paste_horiz_iff`,
  `Papers.arxiv_2401_12638.isStablePushout_paste_horiz_iff`,
  `Papers.arxiv_2401_12638.isPullback_and_mono_of_isVanKampen`,
  `Papers.arxiv_2401_12638.isPullback_right_of_isStablePushout`: pullback/pushout pasting,
  cube-filling, Van Kampen monicity, and Garner–Lack pullback left-cancellation.

## Source correspondence

- Section 2.1 Definition (`main.tex:278-287`): `CategoryTheory.IsPushout.IsVanKampen`,
  `IsStablePushout`, `isStablePushout_iff_isUniversalColimit`
- Remark `\label{rem:tec1}` (`main.tex:289-295`): `isStablePushout_of_isPushout`,
  `isVanKampen_of_isPushout`, `isStablePushout_of_chosen_pullbacks`,
  `isVanKampen_of_chosen_back_pullback`
- Lemma `\label{lem:pb1}` (`main.tex:299-303`): `isPullback_paste_horiz_iff`
- Corollary `\label{cor:cube}` (`main.tex:350-354`): `existsUnique_cube_pullback_lift`,
  `isPullback_left_of_cube`
- Lemma `\label{lem:po}` (`main.tex:366-372`): `isPushout_paste_horiz_iff`,
  `isStablePushout_paste_horiz_iff`
- Proposition `\label{prop:pbpo}` (`main.tex:378-381`): `isPullback_and_mono_of_isVanKampen`
- Lemma `\label{lem:pb2}` (`main.tex:389-394`): `isPullback_right_of_isStablePushout`

## Formalization Notes

None in this module.
-/

public section

universe v u

namespace Papers.arxiv_2401_12638

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

/-- A pushout square `H : IsPushout f m n g` is *stable* (pullback-universal) if in every
commutative cube over `(f, m, n, g)` whose four vertical faces are pullbacks, the top face is
again a pushout square. -/
def IsStablePushout {A B C₀ D : C} {f : A ⟶ B} {m : A ⟶ C₀} {n : B ⟶ D} {g : C₀ ⟶ D}
    (_ : IsPushout f m n g) : Prop :=
  ∀ ⦃A' B' C' D' : C⦄ (f' : A' ⟶ B') (m' : A' ⟶ C') (n' : B' ⟶ D') (g' : C' ⟶ D')
    (a : A' ⟶ A) (b : B' ⟶ B) (c : C' ⟶ C₀) (d : D' ⟶ D),
    IsPullback f' a b f → IsPullback m' a c m →
    IsPullback n' b d n → IsPullback g' c d g →
    CommSq f' m' n' g' → IsPushout f' m' n' g'

lemma isStablePushout_def {A B C₀ D : C} {f : A ⟶ B} {m : A ⟶ C₀} {n : B ⟶ D} {g : C₀ ⟶ D}
    (H : IsPushout f m n g) :
    IsStablePushout H =
      ∀ ⦃A' B' C' D' : C⦄ (f' : A' ⟶ B') (m' : A' ⟶ C') (n' : B' ⟶ D') (g' : C' ⟶ D')
        (a : A' ⟶ A) (b : B' ⟶ B) (c : C' ⟶ C₀) (d : D' ⟶ D),
        IsPullback f' a b f → IsPullback m' a c m →
        IsPullback n' b d n → IsPullback g' c d g →
        CommSq f' m' n' g' → IsPushout f' m' n' g' := by rfl

/-- Unfolding characterization of `IsStablePushout`. -/
theorem isStablePushout_iff {A B C₀ D : C} {f : A ⟶ B} {m : A ⟶ C₀} {n : B ⟶ D} {g : C₀ ⟶ D}
    (H : IsPushout f m n g) :
    IsStablePushout H ↔
      ∀ ⦃A' B' C' D' : C⦄ (f' : A' ⟶ B') (m' : A' ⟶ C') (n' : B' ⟶ D') (g' : C' ⟶ D')
        (a : A' ⟶ A) (b : B' ⟶ B) (c : C' ⟶ C₀) (d : D' ⟶ D),
        IsPullback f' a b f → IsPullback m' a c m →
        IsPullback n' b d n → IsPullback g' c d g →
        CommSq f' m' n' g' → IsPushout f' m' n' g' := by
  rw [isStablePushout_def]

/-- Every Van Kampen pushout square is a stable pushout square. -/
theorem isStablePushout_of_isVanKampen {A B C₀ D : C} {f : A ⟶ B} {m : A ⟶ C₀} {n : B ⟶ D}
    {g : C₀ ⟶ D} {H : IsPushout f m n g} (hVK : H.IsVanKampen) : IsStablePushout H := by
  rw [isStablePushout_iff]
  intro A' B' C' D' f' m' n' g' a b c d hf hm hn hg hcomm
  exact (hVK f' m' n' g' a b c d hf hm hn.toCommSq hg.toCommSq hcomm).mpr ⟨hn, hg⟩

/-- Symmetry of pushout stability under transposing a pushout square. -/
theorem IsStablePushout.flip {A B C₀ D : C} {f : A ⟶ B} {m : A ⟶ C₀} {n : B ⟶ D} {g : C₀ ⟶ D}
    {H : IsPushout f m n g} (hS : IsStablePushout H) : IsStablePushout H.flip := by
  rw [isStablePushout_iff] at hS ⊢
  intro A' C' B' D' m' f' g' n' a c b d hm hf hg hn hcomm
  exact (hS f' m' n' g' a b c d hf hm hn hg hcomm.flip).flip

/-- A pushout square `H : IsPushout f m n g` is stable if and only if its associated pushout cocone
is a universal colimit (`CategoryTheory.IsUniversalColimit`). -/
theorem isStablePushout_iff_isUniversalColimit {A B C₀ D : C} {f : A ⟶ B} {m : A ⟶ C₀}
    {n : B ⟶ D} {g : C₀ ⟶ D} (H : IsPushout f m n g) :
    IsStablePushout H ↔ IsUniversalColimit (PushoutCocone.mk n g H.w) := by
  rw [isStablePushout_iff]
  constructor
  · intro hS F' c' α fα eα hα hpb
    have hw : F'.map WalkingSpan.Hom.fst ≫ c'.ι.app WalkingSpan.left =
        F'.map WalkingSpan.Hom.snd ≫ c'.ι.app WalkingSpan.right := by
      simp only [Cocone.w]
    have hpo : IsPushout (F'.map WalkingSpan.Hom.fst) (F'.map WalkingSpan.Hom.snd)
        (c'.ι.app WalkingSpan.left) (c'.ι.app WalkingSpan.right) :=
      hS _ _ _ _ (α.app _) (α.app _) (α.app _) fα
        (hα WalkingSpan.Hom.fst) (hα WalkingSpan.Hom.snd)
        (hpb WalkingSpan.left) (hpb WalkingSpan.right) ⟨hw⟩
    have heq := (IsColimit.equivOfNatIsoOfIso (diagramIsoSpan F') c'
      (PushoutCocone.mk _ _ hw) (Cocone.ext (Iso.refl c'.pt) (by
        rintro (_ | _ | _) <;> dsimp <;> simp [c'.w]))).nonempty_congr
    exact heq.mpr ⟨hpo.isColimit⟩
  · intro hU A' B' C' D' f' m' n' g' a b c d hf hm hn hg hcomm
    let α : span f' m' ⟶ span f m :=
      { app := fun j ↦ match j with | .zero => a | .left => b | .right => c
        naturality := by
          rintro i _ (_ | _ | _)
          · dsimp; simp
          exacts [hf.w, hm.w] }
    have heq : α ≫ (PushoutCocone.mk n g H.w).ι =
        hcomm.cocone.ι ≫ (Functor.const WalkingSpan).map d := by
      ext (_ | _ | _)
      · dsimp [α]; simp [hn.w, hf.w_assoc]
      exacts [hn.w.symm, hg.w.symm]
    have hequif : NatTrans.Equifibered α := by
      rintro i _ (_ | _ | _)
      · change IsPullback ((span f' m').map (𝟙 i)) (α.app i) (α.app i) ((span f m).map (𝟙 i))
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        exact IsPullback.of_horiz_isIso ⟨by simp⟩
      exacts [hf, hm]
    have hpb : ∀ j : WalkingSpan,
        IsPullback (hcomm.cocone.ι.app j) (α.app j) d ((PushoutCocone.mk n g H.w).ι.app j) := by
      rintro (_ | _ | _)
      · dsimp [α]; rw [PushoutCocone.condition_zero]; exact hf.paste_horiz hn
      exacts [hn, hg]
    obtain ⟨hc'⟩ := hU hcomm.cocone α d heq hequif hpb
    exact ⟨hcomm, ⟨hc'⟩⟩

/-- Isomorphism invariance of pushout stability: if one pushout square of `m` along `f` is stable,
then every pushout square of `m` along `f` is stable. -/
theorem isStablePushout_of_isPushout {A B C₀ D₁ D₂ : C} {f : A ⟶ B} {m : A ⟶ C₀}
    {n₁ : B ⟶ D₁} {g₁ : C₀ ⟶ D₁} {n₂ : B ⟶ D₂} {g₂ : C₀ ⟶ D₂}
    {H₁ : IsPushout f m n₁ g₁} (hS : IsStablePushout H₁) (H₂ : IsPushout f m n₂ g₂) :
    IsStablePushout H₂ := by
  rw [isStablePushout_iff_isUniversalColimit] at hS ⊢
  change IsUniversalColimit H₁.cocone at hS
  change IsUniversalColimit H₂.cocone
  exact IsUniversalColimit.of_iso hS
    (Cocone.ext (H₁.isColimit.coconePointUniqueUpToIso H₂.isColimit) fun j ↦
      H₁.isColimit.comp_coconePointUniqueUpToIso_hom H₂.isColimit j)

/-- Isomorphism invariance of the Van Kampen property: if one pushout square of `m` along `f` is
Van Kampen, then every pushout square of `m` along `f` is Van Kampen. -/
theorem isVanKampen_of_isPushout {A B C₀ D₁ D₂ : C} {f : A ⟶ B} {m : A ⟶ C₀}
    {n₁ : B ⟶ D₁} {g₁ : C₀ ⟶ D₁} {n₂ : B ⟶ D₂} {g₂ : C₀ ⟶ D₂}
    {H₁ : IsPushout f m n₁ g₁} (hVK : H₁.IsVanKampen) (H₂ : IsPushout f m n₂ g₂) :
    H₂.IsVanKampen := by
  rw [IsPushout.isVanKampen_iff] at hVK ⊢
  change IsVanKampenColimit H₁.cocone at hVK
  change IsVanKampenColimit H₂.cocone
  exact IsVanKampenColimit.of_iso hVK
    (Cocone.ext (H₁.isColimit.coconePointUniqueUpToIso H₂.isColimit) fun j ↦
      H₁.isColimit.comp_coconePointUniqueUpToIso_hom H₂.isColimit j)

/-- Horizontal pasting and right-cancellation for pullback squares: when the right square is a
pullback, the outer rectangle is a pullback if and only if the left square is a pullback. -/
theorem isPullback_paste_horiz_iff {X Y Z A B C₀ : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {a : X ⟶ A} {b : Y ⟶ B} {c : Z ⟶ C₀} {h : A ⟶ B} {k : B ⟶ C₀}
    (hcomm : CommSq f a b h) (hR : IsPullback g b c k) :
    IsPullback (f ≫ g) a c (h ≫ k) ↔ IsPullback f a b h :=
  ⟨fun hRect ↦ IsPullback.of_right hRect hcomm.w hR, fun hL ↦ hL.paste_horiz hR⟩

/-- In a solid cube whose front face is a pullback, there exists a unique arrow `q' : Y' ⟶ B'`
completing the cube. -/
theorem existsUnique_cube_pullback_lift {Y Z B C₀ Y' Z' B' C' : C}
    {g : Y ⟶ Z} {q : Y ⟶ B} {r : Z ⟶ C₀} {k : B ⟶ C₀}
    {g' : Y' ⟶ Z'} {r' : Z' ⟶ C'} {k' : B' ⟶ C'}
    {y : Y' ⟶ Y} {z : Z' ⟶ Z} {b : B' ⟶ B} {c : C' ⟶ C₀}
    (hbot : CommSq g q r k) (hback : CommSq g' y z g) (hright : CommSq r' z c r)
    (hfront : IsPullback k' b c k) :
    ∃! q' : Y' ⟶ B', q' ≫ k' = g' ≫ r' ∧ q' ≫ b = y ≫ q := by
  have hcond : (g' ≫ r') ≫ c = (y ≫ q) ≫ k := by
    rw [Category.assoc, hright.w, ← Category.assoc, hback.w, Category.assoc, hbot.w,
      Category.assoc]
  refine ⟨hfront.lift (g' ≫ r') (y ≫ q) hcond, ⟨hfront.lift_fst _ _ _, hfront.lift_snd _ _ _⟩,
    fun q' ⟨hq1, hq2⟩ ↦ hfront.hom_ext ?_ ?_⟩
  · rw [hq1, hfront.lift_fst]
  · rw [hq2, hfront.lift_snd]

/-- If the front, right, and back faces of a commutative cube are pullbacks, then the left face is
also a pullback. -/
theorem isPullback_left_of_cube {Y Z B C₀ Y' Z' B' C' : C}
    {g : Y ⟶ Z} {q : Y ⟶ B} {r : Z ⟶ C₀} {k : B ⟶ C₀}
    {g' : Y' ⟶ Z'} {q' : Y' ⟶ B'} {r' : Z' ⟶ C'} {k' : B' ⟶ C'}
    {y : Y' ⟶ Y} {z : Z' ⟶ Z} {b : B' ⟶ B} {c : C' ⟶ C₀}
    (hbot : CommSq g q r k) (htop : CommSq g' q' r' k') (hleft : CommSq q' y b q)
    (hfront : IsPullback k' b c k) (hright : IsPullback r' z c r) (hback : IsPullback g' y z g) :
    IsPullback q' y b q := by
  have hrect : IsPullback (q' ≫ k') y c (q ≫ k) := by
    rw [← htop.w, ← hbot.w]
    exact hback.paste_horiz hright
  exact (isPullback_paste_horiz_iff hleft hfront).mp hrect

/-- Chosen-pullbacks criterion for stability: in a category with pullbacks, to prove that a pushout
square `H : IsPushout f m n g` is stable, it suffices to verify top-face pushouts for cubes formed
by chosen pullbacks along each `d : D' ⟶ D`. -/
theorem isStablePushout_of_chosen_pullbacks [HasPullbacks C]
    {A B C₀ D : C} {f : A ⟶ B} {m : A ⟶ C₀} {n : B ⟶ D} {g : C₀ ⟶ D}
    (H : IsPushout f m n g)
    (hchosen : ∀ ⦃D' : C⦄ (d : D' ⟶ D),
      let m₀ : pullback f (pullback.fst n d) ⟶ pullback g d :=
        pullback.lift (pullback.fst f (pullback.fst n d) ≫ m)
          (pullback.snd f (pullback.fst n d) ≫ pullback.snd n d)
          (by rw [Category.assoc, ← H.w, ← Category.assoc, pullback.condition, Category.assoc,
                pullback.condition, Category.assoc])
      IsPushout (pullback.snd f (pullback.fst n d)) m₀ (pullback.snd n d) (pullback.snd g d)) :
    IsStablePushout H := by
  rw [isStablePushout_iff]
  intro A' B' C' D' f' m' n' g' a b c d hf hm hn hg hcomm
  let eB : B' ≅ pullback n d := hn.flip.isoPullback
  let eC : C' ≅ pullback g d := hg.flip.isoPullback
  have hf_canon : IsPullback (pullback.fst f (pullback.fst n d))
      (pullback.snd f (pullback.fst n d)) f (pullback.fst n d) :=
    IsPullback.of_hasPullback f (pullback.fst n d)
  have hf_trans : IsPullback a (f' ≫ eB.hom) f (pullback.fst n d) := by
    refine IsPullback.of_iso hf.flip (Iso.refl _) (Iso.refl _) eB (Iso.refl _)
      (by simp) (by simp) (by simp) ?_
    simp [eB]
  let eA : A' ≅ pullback f (pullback.fst n d) :=
    IsPullback.isoIsPullback _ _ hf_trans hf_canon
  have hpo := hchosen d
  refine IsPushout.of_iso hpo eA.symm eB.symm eC.symm (Iso.refl D') ?_ ?_ ?_ ?_
  · have h1 : eA.inv ≫ f' ≫ eB.hom = pullback.snd f (pullback.fst n d) :=
      IsPullback.isoIsPullback_inv_snd _ _ hf_trans hf_canon
    dsimp
    rw [← h1, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · dsimp
    apply (cancel_mono eC.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, Category.assoc]
      have h1 : eA.inv ≫ a = pullback.fst f (pullback.fst n d) :=
        IsPullback.isoIsPullback_inv_fst _ _ hf_trans hf_canon
      dsimp [eC]
      rw [IsPullback.isoPullback_hom_fst, hm.w, ← Category.assoc, h1]
    · rw [pullback.lift_snd, Category.assoc, Category.assoc]
      have h1 : eA.inv ≫ f' ≫ eB.hom = pullback.snd f (pullback.fst n d) :=
        IsPullback.isoIsPullback_inv_snd _ _ hf_trans hf_canon
      dsimp [eB, eC]
      rw [IsPullback.isoPullback_hom_snd, ← hcomm.w, ← h1, Category.assoc, Category.assoc]
      dsimp [eB]
      rw [IsPullback.isoPullback_hom_snd]
  · dsimp [eB]
    rw [Category.comp_id, IsPullback.isoPullback_inv_snd]
  · dsimp [eC]
    rw [Category.comp_id, IsPullback.isoPullback_inv_snd]

/-- Chosen-pullback criterion for the Van Kampen property: to verify that `H : IsPushout f m n g`
is Van Kampen, it suffices to check cubes with chosen back-face pullbacks `pullback b f`. -/
theorem isVanKampen_of_chosen_back_pullback
    {A B C₀ D : C} {f : A ⟶ B} {m : A ⟶ C₀} {n : B ⟶ D} {g : C₀ ⟶ D}
    (H : IsPushout f m n g)
    (hchosen : ∀ ⦃B' C' D' : C⦄ (n' : B' ⟶ D') (g' : C' ⟶ D')
      (b : B' ⟶ B) (c : C' ⟶ C₀) (d : D' ⟶ D)
      (_ : CommSq n' b d n) (_ : CommSq g' c d g) [HasPullback b f],
      (∀ (m' : pullback b f ⟶ C'),
        IsPullback m' (pullback.snd b f) c m →
        CommSq (pullback.fst b f) m' n' g' →
        (IsPushout (pullback.fst b f) m' n' g' ↔
          IsPullback n' b d n ∧ IsPullback g' c d g))) :
    H.IsVanKampen := by
  intro A' B' C' D' f' m' n' g' a b c d hf hm sq_n sq_g sq_top
  have _ : HasPullback b f := hf.hasPullback
  let e : pullback b f ≅ A' := IsPullback.isoIsPullback _ _ (IsPullback.of_hasPullback b f) hf
  have hm_pb : IsPullback (e.hom ≫ m') (pullback.snd b f) c m := by
    refine IsPullback.of_iso hm e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) ?_ (by simp) (by simp)
    dsimp [e]
    rw [Category.comp_id, IsPullback.isoIsPullback_inv_snd]
  have hcomm_pb : CommSq (pullback.fst b f) (e.hom ≫ m') n' g' := by
    refine ⟨?_⟩
    have hfst : e.hom ≫ f' = pullback.fst b f :=
      IsPullback.isoIsPullback_hom_fst _ _ (IsPullback.of_hasPullback b f) hf
    rw [← hfst, Category.assoc, sq_top.w, Category.assoc]
  rw [← hchosen n' g' b c d sq_n sq_g (e.hom ≫ m') hm_pb hcomm_pb]
  constructor
  · intro hpo
    refine IsPushout.of_iso hpo e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp)
      (by simp)
    · dsimp [e]
      rw [Category.comp_id, IsPullback.isoIsPullback_inv_fst]
    · simp
  · intro hpo
    refine IsPushout.of_iso hpo e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · dsimp [e]
      rw [IsPullback.isoIsPullback_hom_fst, Category.comp_id]
    · simp

/-- Horizontal pasting and left-cancellation for pushout squares: when the left square is a
pushout, the outer rectangle is a pushout if and only if the right square is a pushout. -/
theorem isPushout_paste_horiz_iff {X Y Z A B C₀ : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {p : X ⟶ A} {q : Y ⟶ B} {r : Z ⟶ C₀} {h : A ⟶ B} {k : B ⟶ C₀}
    (hL : IsPushout f p q h) (hcomm : CommSq g q r k) :
    IsPushout (f ≫ g) p r (h ≫ k) ↔ IsPushout g q r k :=
  ⟨fun hRect ↦ IsPushout.of_left hRect hcomm.w hL, fun hR ↦ hL.paste_horiz hR⟩

/-- In a category with pullbacks, when the left pushout square `hL` is stable, the pasted pushout
rectangle `hL.paste_horiz hR` is stable if and only if the right pushout square `hR` is stable. -/
theorem isStablePushout_paste_horiz_iff [HasPullbacks C]
    {X Y Z A B C₀ : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {p : X ⟶ A} {q : Y ⟶ B} {r : Z ⟶ C₀} {h : A ⟶ B} {k : B ⟶ C₀}
    {hL : IsPushout f p q h} (hLS : IsStablePushout hL) (hR : IsPushout g q r k) :
    IsStablePushout (hL.paste_horiz hR) ↔ IsStablePushout hR := by
  constructor
  · intro hRectS
    rw [isStablePushout_iff]
    intro Y' Z' B' C' g' q' r' k' y z b c hg' hq' hr' hk' hcommR
    let A' := pullback h b
    let a : A' ⟶ A := pullback.fst h b
    let h' : A' ⟶ B' := pullback.snd h b
    have hh' : IsPullback h' a b h := (IsPullback.of_hasPullback h b).flip
    let X' := pullback f y
    let x : X' ⟶ X := pullback.fst f y
    let f' : X' ⟶ Y' := pullback.snd f y
    have hf' : IsPullback f' x y f := (IsPullback.of_hasPullback f y).flip
    let p' : X' ⟶ A' := pullback.lift (x ≫ p) (f' ≫ q') (by
      rw [Category.assoc, ← hL.w, ← Category.assoc, pullback.condition, Category.assoc,
        ← hq'.w, ← Category.assoc])
    have hp'_a : p' ≫ a = x ≫ p := pullback.lift_fst _ _ _
    have hp'_h : p' ≫ h' = f' ≫ q' := pullback.lift_snd _ _ _
    have hp' : IsPullback p' x a p :=
      isPullback_left_of_cube hL.toCommSq ⟨hp'_h.symm⟩ ⟨hp'_a⟩ hh' hq' hf'
    have hpoL : IsPushout f' p' q' h' :=
      hLS f' p' q' h' x y a b hf' hp' hq' hh' ⟨hp'_h.symm⟩
    have hcommRect : CommSq (f' ≫ g') p' r' (h' ≫ k') :=
      ⟨by rw [Category.assoc, hcommR.w, ← Category.assoc, ← hp'_h, Category.assoc]⟩
    have hpoRect : IsPushout (f' ≫ g') p' r' (h' ≫ k') :=
      hRectS (f' ≫ g') p' r' (h' ≫ k') x z a c
        (hf'.paste_horiz hg') hp' hr' (hh'.paste_horiz hk') hcommRect
    exact (isPushout_paste_horiz_iff hpoL hcommR).mp hpoRect
  · intro hRS
    rw [isStablePushout_iff]
    intro X' Z' A' C' fg' p' r' hk₀ x z a c hfg' hp' hr' hhk' hcommRect
    let B' := pullback k c
    let b : B' ⟶ B := pullback.fst k c
    let k' : B' ⟶ C' := pullback.snd k c
    have hk' : IsPullback k' b c k := (IsPullback.of_hasPullback k c).flip
    let h' : A' ⟶ B' := pullback.lift (a ≫ h) hk₀ (by rw [Category.assoc, ← hhk'.w])
    have hh'_b : h' ≫ b = a ≫ h := pullback.lift_fst _ _ _
    have hh'_k : h' ≫ k' = hk₀ := pullback.lift_snd _ _ _
    have hh' : IsPullback h' a b h :=
      (isPullback_paste_horiz_iff ⟨hh'_b⟩ hk').mp (hh'_k.symm ▸ hhk')
    let Y' := pullback q b
    let y : Y' ⟶ Y := pullback.fst q b
    let q' : Y' ⟶ B' := pullback.snd q b
    have hq' : IsPullback q' y b q := (IsPullback.of_hasPullback q b).flip
    obtain ⟨g', ⟨hg'1, hg'2⟩, _⟩ :=
      existsUnique_cube_pullback_lift hR.flip.toCommSq hq'.toCommSq hk'.toCommSq hr'
    have hg' : IsPullback g' y z g :=
      isPullback_left_of_cube hR.flip.toCommSq ⟨hg'1.symm⟩ ⟨hg'2⟩ hr' hk' hq'
    let f' : X' ⟶ Y' := hg'.lift fg' (x ≫ f) (by rw [hfg'.w, Category.assoc])
    have hf'_g : f' ≫ g' = fg' := hg'.lift_fst _ _ _
    have hf'_y : f' ≫ y = x ≫ f := hg'.lift_snd _ _ _
    have hf' : IsPullback f' x y f :=
      (isPullback_paste_horiz_iff ⟨hf'_y⟩ hg').mp (hf'_g.symm ▸ hfg')
    have hcommL : CommSq f' p' q' h' := by
      refine ⟨?_⟩
      apply hk'.hom_ext
      · rw [Category.assoc, ← hg'1, ← Category.assoc, hf'_g, hcommRect.w, ← hh'_k, Category.assoc]
      · rw [Category.assoc, hq'.w, ← Category.assoc, hf'_y, Category.assoc, hL.w,
          ← Category.assoc, ← hp'.w, Category.assoc, Category.assoc, hh'_b]
    have hpoL : IsPushout f' p' q' h' := hLS f' p' q' h' x y a b hf' hp' hq' hh' hcommL
    have hpoR : IsPushout g' q' r' k' := hRS g' q' r' k' y z b c hg' hq' hr' hk' ⟨hg'1⟩
    simpa [hf'_g, hh'_k] using hpoL.paste_horiz hpoR

/-- Every Van Kampen pushout square along a monomorphism `m : A ⟶ C₀` is also a pullback square,
and the opposite morphism `n : B ⟶ D` is a monomorphism. -/
theorem isPullback_and_mono_of_isVanKampen {A B C₀ D : C} {g : A ⟶ B} {m : A ⟶ C₀}
    {n : B ⟶ D} {f : C₀ ⟶ D} [Mono m] {H : IsPushout g m n f} (hVK : H.IsVanKampen) :
    IsPullback g m n f ∧ Mono n :=
  ⟨hVK.isPullback_of_mono_right, hVK.mono_of_mono_right⟩

/-- Garner–Lack pullback left-cancellation along a stable pushout: if `(f₂, f₁, r₂, r₁)` is a
stable pushout square, and both horizontal rectangles `(z₁ ≫ w, x₁, q, r₁ ≫ s)` and
`(z₂ ≫ w, x₂, q, r₂ ≫ s)` together with their left halves `(z₁, x₁, r, r₁)` and
`(z₂, x₂, r, r₂)` are pullbacks, then their common right half `(w, r, q, s)` is a pullback. -/
theorem isPullback_right_of_isStablePushout [HasPullbacks C]
    {Y X₁ X₂ R Z₁ Z₂ W Q' Q : C}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {r₁ : X₁ ⟶ R} {r₂ : X₂ ⟶ R}
    {z₁ : Z₁ ⟶ W} {x₁ : Z₁ ⟶ X₁} {z₂ : Z₂ ⟶ W} {x₂ : Z₂ ⟶ X₂}
    {w : W ⟶ Q'} {r : W ⟶ R} {q : Q' ⟶ Q} {s : R ⟶ Q}
    {hpo : IsPushout f₂ f₁ r₂ r₁} (hS : IsStablePushout hpo)
    (hcommR : CommSq w r q s)
    (hL1 : IsPullback z₁ x₁ r r₁) (hO1 : IsPullback (z₁ ≫ w) x₁ q (r₁ ≫ s))
    (hL2 : IsPullback z₂ x₂ r r₂) (hO2 : IsPullback (z₂ ≫ w) x₂ q (r₂ ≫ s)) :
    IsPullback w r q s := by
  let P := pullback q s
  let pQ' : P ⟶ Q' := pullback.fst q s
  let pR : P ⟶ R := pullback.snd q s
  have hP : IsPullback pQ' pR q s := IsPullback.of_hasPullback q s
  let u : W ⟶ P := pullback.lift w r hcommR.w
  have hu_fst : u ≫ pQ' = w := pullback.lift_fst _ _ _
  have hu_snd : u ≫ pR = r := pullback.lift_snd _ _ _
  have hZ1P : IsPullback (z₁ ≫ u) x₁ pR r₁ := by
    refine (isPullback_paste_horiz_iff ⟨by rw [Category.assoc, hu_snd, hL1.w]⟩ hP).mp ?_
    simpa [Category.assoc, hu_fst] using hO1
  have hZ2P : IsPullback (z₂ ≫ u) x₂ pR r₂ := by
    refine (isPullback_paste_horiz_iff ⟨by rw [Category.assoc, hu_snd, hL2.w]⟩ hP).mp ?_
    simpa [Category.assoc, hu_fst] using hO2
  let Y' := pullback f₁ x₁
  let y : Y' ⟶ Y := pullback.fst f₁ x₁
  let f₁' : Y' ⟶ Z₁ := pullback.snd f₁ x₁
  have hf₁' : IsPullback f₁' y x₁ f₁ := (IsPullback.of_hasPullback f₁ x₁).flip
  obtain ⟨f₂', ⟨hf₂'1, hf₂'2⟩, _⟩ :=
    existsUnique_cube_pullback_lift hpo.flip.toCommSq hf₁'.toCommSq hL1.toCommSq hL2
  have hf₂' : IsPullback f₂' y x₂ f₂ :=
    isPullback_left_of_cube hpo.flip.toCommSq ⟨hf₂'1.symm⟩ ⟨hf₂'2⟩ hL2 hL1 hf₁'
  have hpoW : IsPushout f₂' f₁' z₂ z₁ :=
    hS f₂' f₁' z₂ z₁ y x₂ x₁ r hf₂' hf₁' hL2 hL1 ⟨hf₂'1⟩
  have hpoP : IsPushout f₂' f₁' (z₂ ≫ u) (z₁ ≫ u) :=
    hS f₂' f₁' (z₂ ≫ u) (z₁ ≫ u) y x₂ x₁ pR hf₂' hf₁' hZ2P hZ1P
      ⟨by rw [← Category.assoc, hf₂'1, Category.assoc]⟩
  have hu_eq : u = (hpoW.isColimit.coconePointUniqueUpToIso hpoP.isColimit).hom := by
    refine hpoW.hom_ext ?_ ?_
    · exact (hpoW.isColimit.comp_coconePointUniqueUpToIso_hom hpoP.isColimit WalkingSpan.left).symm
    · exact (hpoW.isColimit.comp_coconePointUniqueUpToIso_hom hpoP.isColimit WalkingSpan.right).symm
  have _ : IsIso u := by rw [hu_eq]; exact Iso.isIso_hom _
  exact IsPullback.of_iso hP (asIso u).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [hu_fst]) (by simp [hu_snd]) (by simp) (by simp)

end Papers.arxiv_2401_12638
