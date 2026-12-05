module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reid Barton, "A short proof of the
   Frobenius property for generic fibrations", arXiv:2402.04227,
   https://arxiv.org/abs/2402.04227, DOI: https://doi.org/10.1017/S0960129525000106. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2402_04227.Defs

import PaperLib.CategoryTheory.Monad.SlicePullback
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.LiftingProperties.Over
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# The Frobenius Property for Generic Fibrations

Formalization of Section 3 of Reid Barton, *"A short proof of the Frobenius property for generic
fibrations"* (`arXiv:2402.04227`): stability of generating trivial cofibrations under pullback
along generic fibrations up to retracts, the slice lifting characterization, the Frobenius
property for pushforwards of generic fibrations, and pullback preservation of all generic
trivial cofibrations.

## Main declarations

- `Papers.arxiv_2402_04227.pullback_gtc_is_retract_of_gtc`,
  `Papers.arxiv_2402_04227.pullback_gtc_mem_genericTrivialCofibrations`,
  `Papers.arxiv_2402_04227.pullback_gtc_over_is_retract_of_gtc`: any pullback of a generating
  trivial cofibration along a generic fibration is a retract of a generating trivial cofibration.
- `Papers.arxiv_2402_04227.isGenericFibration_tfae`,
  `Papers.arxiv_2402_04227.isPullback_overPullback_map`,
  `Papers.arxiv_2402_04227.pullback_generatingTrivialCofibration_mem_genericTrivialCofibrations`
  : three-way TFAE characterization of generic fibrations via slice lifting and pullback
  preservation of generating trivial cofibrations into generic trivial cofibrations.
- `Papers.arxiv_2402_04227.pushforward_obj_isGenericFibration`,
  `Papers.arxiv_2402_04227.pushforward_isGenericFibration`,
  `Papers.arxiv_2402_04227.pushforward_isGenericFibration_of_exponentiable`,
  `Papers.arxiv_2402_04227.frobenius_of_isLocallyCartesianClosed_adj`,
  `Papers.arxiv_2402_04227.frobenius_of_isLocallyCartesianClosed`: the Frobenius property for
  generic fibrations (both pointwise when the pushforward `p_* f` exists, for a slice right
  adjoint, and in locally Cartesian closed categories).
- `Papers.arxiv_2402_04227.pullback_genericTrivialCofibration_of_isPullback_adj`,
  `Papers.arxiv_2402_04227.pullback_genericTrivialCofibration_of_isPullback`,
  `Papers.arxiv_2402_04227.pullback_genericTrivialCofibration_mem_genericTrivialCofibrations`:
  pullback along a generic fibration preserves all generic trivial cofibrations.

## Source correspondence

Formalizes `frob.tex` lines 405-742 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- `\label{thm:pullback-gtc}`: `pullback_gtc_is_retract_of_gtc`,
  `pullback_gtc_mem_genericTrivialCofibrations`.
- `\label{thm:main}`: `pushforward_obj_isGenericFibration`, `pushforward_isGenericFibration`,
  `pushforward_isGenericFibration_of_exponentiable`, `frobenius_of_isLocallyCartesianClosed_adj`,
  `frobenius_of_isLocallyCartesianClosed`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_04227

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open PaperLib.CategoryTheory (IsLocallyCartesianClosed)
open scoped Papers.arxiv_2402_04227

universe v u

section PullbackOfGeneratingTrivialCofibrations

private lemma pullback_gtc_cube_top
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [PullbackPreservesFiniteColimits C] {C' Z I X : C}
    (c : C' ⟶ Z) (i : Z ⟶ I) (p : X ⟶ Z ⨯ I) :
    let oC : Over (Z ⨯ I) := Over.mk (c ≫ prod.lift (𝟙 Z) i)
    let oZ : Over (Z ⨯ I) := Over.mk (prod.lift (𝟙 Z) i)
    let oCI : Over (Z ⨯ I) := Over.mk (prod.map c (𝟙 I))
    let oD : Over (Z ⨯ I) := Over.mk (gtcMap c i)
    let f₁ : oC ⟶ oZ := Over.homMk c rfl
    let f₂ : oC ⟶ oCI := Over.homMk (prod.lift (𝟙 C') (c ≫ i)) (by
      dsimp [oC, oCI]
      ext <;> simp)
    let g₁ : oZ ⟶ oD := Over.homMk (pushout.inl c (prod.lift (𝟙 C') (c ≫ i))) (inl_gtcMap c i)
    let g₂ : oCI ⟶ oD := Over.homMk (pushout.inr c (prod.lift (𝟙 C') (c ≫ i))) (inr_gtcMap c i)
    IsPullback ((Over.pullback p).map f₂).left ((Over.pullback p).map f₁).left
      (pullback.snd (prod.map c (𝟙 I)) p) (pullback.snd (prod.lift (𝟙 Z) i) p) ∧
      IsPushout ((Over.pullback p).map f₁).left ((Over.pullback p).map f₂).left
        ((Over.pullback p).map g₁).left ((Over.pullback p).map g₂).left := by
  intro oC oZ oCI oD f₁ f₂ g₁ g₂
  let oT : Over (Z ⨯ I) := Over.mk (𝟙 (Z ⨯ I))
  let hZ : oZ ⟶ oT := Over.homMk (prod.lift (𝟙 Z) i) (comp_id _)
  let hCI : oCI ⟶ oT := Over.homMk (prod.map c (𝟙 I)) (comp_id _)
  have hpoOver : IsPushout f₁ f₂ g₁ g₂ :=
    IsPushout.of_map_of_faithful (Over.forget (Z ⨯ I))
      (IsPushout.of_hasPushout c (prod.lift (𝟙 C') (c ≫ i)))
  have hpbOver : IsPullback f₂ f₁ hCI hZ :=
    Over.isPullback_of_left (isPullback_gtcSquare c i)
  have hpbPulled : IsPullback ((Over.pullback p).map f₂).left ((Over.pullback p).map f₁).left
      ((Over.pullback p).map hCI).left ((Over.pullback p).map hZ).left :=
    (Over.isPullback_iff_left).mp (hpbOver.map (Over.pullback p))
  have hI_snd : IsIso (pullback.snd (𝟙 (Z ⨯ I)) p) :=
    (IsPullback.of_hasPullback (𝟙 (Z ⨯ I)) p).isIso_snd_of_isIso
  have hpbTop : IsPullback ((Over.pullback p).map f₂).left ((Over.pullback p).map f₁).left
      (pullback.snd (prod.map c (𝟙 I)) p) (pullback.snd (prod.lift (𝟙 Z) i) p) := by
    refine hpbPulled.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (@asIso _ _ _ _ (pullback.snd (𝟙 (Z ⨯ I)) p) hI_snd)
      (by simp) (by simp)
      (by simp [oCI, oT])
      (by simp [oZ, oT])
  have hpoTop : IsPushout ((Over.pullback p).map f₁).left ((Over.pullback p).map f₂).left
      ((Over.pullback p).map g₁).left ((Over.pullback p).map g₂).left :=
    (hpoOver.map (Over.pullback p)).map (Over.forget X)
  exact ⟨hpbTop, hpoTop⟩

private lemma pullback_gtcMap_is_retract
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [PullbackPreservesFiniteColimits C]
    (cof : MorphismProperty C) [InitialMorphismsIn cof]
    {C' Z I X : C} (c : C' ⟶ Z) (i : Z ⟶ I)
    (p : X ⟶ Z ⨯ I) [IsGenericFibration cof I p] :
    Nonempty (RetractArrow (pullback.snd (gtcMap c i) p)
      (gtcMap (pullback.snd (prod.map c (𝟙 I)) p) ((p ≫ prod.fst) ≫ i))) := by
  let z : X ⟶ Z := p ≫ prod.fst
  let t : X ⟶ I := p ≫ prod.snd
  have hp_eq : p = prod.lift z t := by
    ext <;> simp [z, t]
  let a : pullback (prod.lift (𝟙 Z) i) p ⟶ X := pullback.snd (prod.lift (𝟙 Z) i) p
  let a_Z : pullback (prod.lift (𝟙 Z) i) p ⟶ Z := pullback.fst (prod.lift (𝟙 Z) i) p
  let b : pullback (prod.map c (𝟙 I)) p ⟶ X := pullback.snd (prod.map c (𝟙 I)) p
  let b_CI : pullback (prod.map c (𝟙 I)) p ⟶ C' ⨯ I := pullback.fst (prod.map c (𝟙 I)) p
  have ha_cond : a_Z ≫ prod.lift (𝟙 Z) i = a ≫ p := pullback.condition
  have ha_zi : a ≫ z ≫ i = a ≫ t := by
    have hz : a_Z = a ≫ z := by
      have h := congrArg (· ≫ prod.fst) ha_cond
      simpa [z, a_Z, a] using h
    have ht : a_Z ≫ i = a ≫ t := by
      have h := congrArg (· ≫ prod.snd) ha_cond
      simpa [t, a_Z, a] using h
    calc
      a ≫ z ≫ i = (a ≫ z) ≫ i := (assoc _ _ _).symm
      _ = a_Z ≫ i := by rw [hz]
      _ = a ≫ t := ht
  have hb_z : b_CI ≫ prod.fst ≫ c = b ≫ z := by
    have h := congrArg (· ≫ prod.fst) (pullback.condition (f := prod.map c (𝟙 I)) (g := p))
    simpa [z, b_CI, b, assoc] using h
  have hb_t : b_CI ≫ prod.snd = b ≫ t := by
    have h := congrArg (· ≫ prod.snd) (pullback.condition (f := prod.map c (𝟙 I)) (g := p))
    simpa [t, b_CI, b] using h
  have ha_mono : Mono a :=
    (IsPullback.of_hasPullback (prod.lift (𝟙 Z) i) p).mono_snd_of_mono (mono_graph i)
  have hlift : HasLiftingProperty (prod.lift (𝟙 X) t) p :=
    graph_hasLiftingProperty_of_isGenericFibration cof t p
  let sqH : CommSq (𝟙 X) (prod.lift (𝟙 X) t) p (prod.map z (𝟙 I)) :=
    ⟨by
      rw [id_comp, hp_eq]
      ext <;> simp⟩
  let H : X ⨯ I ⟶ X := sqH.lift
  have hH_sec : prod.lift (𝟙 X) t ≫ H = 𝟙 X := sqH.fac_left
  have hH_p : H ≫ p = prod.map z (𝟙 I) := sqH.fac_right
  have hr₁_cond : z ≫ prod.lift (𝟙 Z) i = (prod.lift (𝟙 X) (z ≫ i) ≫ H) ≫ p := by
    rw [Category.assoc _ H p, hH_p]
    dsimp only [z]
    ext <;> simp
  let r₁ : X ⟶ pullback (prod.lift (𝟙 Z) i) p :=
    pullback.lift z (prod.lift (𝟙 X) (z ≫ i) ≫ H) hr₁_cond
  have hr₁_a : r₁ ≫ a = prod.lift (𝟙 X) (z ≫ i) ≫ H := pullback.lift_snd _ _ _
  have ha_lift : a ≫ prod.lift (𝟙 X) (z ≫ i) = a ≫ prod.lift (𝟙 X) t := by
    ext <;> simp [ha_zi]
  have ha_r₁ : a ≫ r₁ = 𝟙 (pullback (prod.lift (𝟙 Z) i) p) := by
    rw [← cancel_mono a, assoc, hr₁_a, ← assoc, ha_lift, assoc, hH_sec, comp_id, id_comp]
  let i₂ : pullback (prod.map c (𝟙 I)) p ⟶ pullback (prod.map c (𝟙 I)) p ⨯ I :=
    prod.lift (𝟙 _) (b ≫ t)
  have hi₂_map : i₂ ≫ prod.map b (𝟙 I) = b ≫ prod.lift (𝟙 X) t := by
    ext <;> simp [i₂]
  have hr₂_cond : prod.map (b_CI ≫ prod.fst) (𝟙 I) ≫ prod.map c (𝟙 I) =
      (prod.map b (𝟙 I) ≫ H) ≫ p := by
    rw [assoc, hH_p]
    ext
    · simp only [prod.map_fst, assoc, prod.map_fst_assoc, hb_z]
    · simp
  let r₂ : pullback (prod.map c (𝟙 I)) p ⨯ I ⟶ pullback (prod.map c (𝟙 I)) p :=
    pullback.lift (prod.map (b_CI ≫ prod.fst) (𝟙 I)) (prod.map b (𝟙 I) ≫ H) hr₂_cond
  have hr₂_b : r₂ ≫ b = prod.map b (𝟙 I) ≫ H := pullback.lift_snd _ _ _
  have hi₂_r₂ : i₂ ≫ r₂ = 𝟙 (pullback (prod.map c (𝟙 I)) p) := by
    apply pullback.hom_ext
    · rw [assoc, pullback.lift_fst, id_comp]
      apply prod.hom_ext
      · simp [i₂, b_CI]
      · simpa [i₂, b_CI, b, t] using hb_t.symm
    · rw [assoc, pullback.lift_snd, ← assoc, hi₂_map, assoc, hH_sec, comp_id, id_comp]
  obtain ⟨hpbTop, hpoTop⟩ := pullback_gtc_cube_top c i p
  let oC : Over (Z ⨯ I) := Over.mk (c ≫ prod.lift (𝟙 Z) i)
  let oZ : Over (Z ⨯ I) := Over.mk (prod.lift (𝟙 Z) i)
  let oCI : Over (Z ⨯ I) := Over.mk (prod.map c (𝟙 I))
  let oD : Over (Z ⨯ I) := Over.mk (gtcMap c i)
  let f₁ : oC ⟶ oZ := Over.homMk c rfl
  let f₂ : oC ⟶ oCI := Over.homMk (prod.lift (𝟙 C') (c ≫ i)) (by
    dsimp [oC, oCI]
    ext <;> simp)
  let g₁ : oZ ⟶ oD := Over.homMk (pushout.inl c (prod.lift (𝟙 C') (c ≫ i))) (inl_gtcMap c i)
  let g₂ : oCI ⟶ oD := Over.homMk (pushout.inr c (prod.lift (𝟙 C') (c ≫ i))) (inr_gtcMap c i)
  let X_C := ((Over.pullback p).obj oC).left
  let m₁ : X_C ⟶ pullback (prod.lift (𝟙 Z) i) p := ((Over.pullback p).map f₁).left
  let m₂ : X_C ⟶ pullback (prod.map c (𝟙 I)) p := ((Over.pullback p).map f₂).left
  let p_inl : pullback (prod.lift (𝟙 Z) i) p ⟶ pullback (gtcMap c i) p :=
    ((Over.pullback p).map g₁).left
  let p_inr : pullback (prod.map c (𝟙 I)) p ⟶ pullback (gtcMap c i) p :=
    ((Over.pullback p).map g₂).left
  let u'_can : pullback (gtcMap c i) p ⟶ X := pullback.snd (gtcMap c i) p
  have hp_inl_u : p_inl ≫ u'_can = a := by
    simp [p_inl, u'_can, a, oZ, oD]
  have hp_inr_u : p_inr ≫ u'_can = b := by
    simp [p_inr, u'_can, b, oCI, oD]
  have hpbTop' : IsPullback m₂ m₁ b a := hpbTop
  have hpoTop' : IsPushout m₁ m₂ p_inl p_inr := hpoTop
  let v := gtcMap b (z ≫ i)
  have hm_zi : m₂ ≫ prod.lift (𝟙 _) (b ≫ z ≫ i) = m₂ ≫ i₂ := by
    have hm_bt : m₂ ≫ b ≫ t = m₂ ≫ b ≫ z ≫ i := by
      calc
        m₂ ≫ b ≫ t = (m₂ ≫ b) ≫ t := (assoc _ _ _).symm
        _ = (m₁ ≫ a) ≫ t := by rw [hpbTop'.w]
        _ = m₁ ≫ a ≫ t := assoc _ _ _
        _ = m₁ ≫ a ≫ z ≫ i := by rw [ha_zi]
        _ = (m₁ ≫ a) ≫ z ≫ i := (assoc _ _ _).symm
        _ = (m₂ ≫ b) ≫ z ≫ i := by rw [← hpbTop'.w]
        _ = m₂ ≫ b ≫ z ≫ i := assoc _ _ _
    dsimp only [i₂]
    ext <;> simp [hm_bt]
  have hi_D_cond : m₁ ≫ a ≫ pushout.inl b (prod.lift (𝟙 _) (b ≫ z ≫ i)) =
      m₂ ≫ i₂ ≫ pushout.inr b (prod.lift (𝟙 _) (b ≫ z ≫ i)) := by
    calc
      m₁ ≫ a ≫ pushout.inl b (prod.lift (𝟙 _) (b ≫ z ≫ i))
          = (m₁ ≫ a) ≫ pushout.inl b (prod.lift (𝟙 _) (b ≫ z ≫ i)) := (assoc _ _ _).symm
      _ = (m₂ ≫ b) ≫ pushout.inl b (prod.lift (𝟙 _) (b ≫ z ≫ i)) := by rw [← hpbTop'.w]
      _ = m₂ ≫ b ≫ pushout.inl b (prod.lift (𝟙 _) (b ≫ z ≫ i)) := assoc _ _ _
      _ = m₂ ≫ prod.lift (𝟙 _) (b ≫ z ≫ i) ≫
            pushout.inr b (prod.lift (𝟙 _) (b ≫ z ≫ i)) := by
          rw [pushout.condition]
      _ = (m₂ ≫ prod.lift (𝟙 _) (b ≫ z ≫ i)) ≫
            pushout.inr b (prod.lift (𝟙 _) (b ≫ z ≫ i)) := (assoc _ _ _).symm
      _ = (m₂ ≫ i₂) ≫ pushout.inr b (prod.lift (𝟙 _) (b ≫ z ≫ i)) := by rw [hm_zi]
      _ = m₂ ≫ i₂ ≫ pushout.inr b (prod.lift (𝟙 _) (b ≫ z ≫ i)) := assoc _ _ _
  let i_D : pullback (gtcMap c i) p ⟶ pushout b (prod.lift (𝟙 _) (b ≫ z ≫ i)) :=
    hpoTop'.desc (a ≫ pushout.inl _ _) (i₂ ≫ pushout.inr _ _) hi_D_cond
  have hi_w : i_D ≫ v = u'_can ≫ prod.lift (𝟙 X) t := by
    apply hpoTop'.hom_ext
    · calc
        p_inl ≫ i_D ≫ v = (p_inl ≫ i_D) ≫ v := (assoc _ _ _).symm
        _ = (a ≫ pushout.inl _ _) ≫ v := by rw [hpoTop'.inl_desc]
        _ = a ≫ (pushout.inl _ _ ≫ v) := assoc _ _ _
        _ = a ≫ prod.lift (𝟙 X) (z ≫ i) := by rw [inl_gtcMap]
        _ = a ≫ prod.lift (𝟙 X) t := ha_lift
        _ = (p_inl ≫ u'_can) ≫ prod.lift (𝟙 X) t := by rw [hp_inl_u]
        _ = p_inl ≫ u'_can ≫ prod.lift (𝟙 X) t := assoc _ _ _
    · calc
        p_inr ≫ i_D ≫ v = (p_inr ≫ i_D) ≫ v := (assoc _ _ _).symm
        _ = (i₂ ≫ pushout.inr _ _) ≫ v := by rw [hpoTop'.inr_desc]
        _ = i₂ ≫ (pushout.inr _ _ ≫ v) := assoc _ _ _
        _ = i₂ ≫ prod.map b (𝟙 I) := by rw [inr_gtcMap]
        _ = b ≫ prod.lift (𝟙 X) t := hi₂_map
        _ = (p_inr ≫ u'_can) ≫ prod.lift (𝟙 X) t := by rw [hp_inr_u]
        _ = p_inr ≫ u'_can ≫ prod.lift (𝟙 X) t := assoc _ _ _
  have hr_D_cond : b ≫ r₁ ≫ p_inl = prod.lift (𝟙 _) (b ≫ z ≫ i) ≫ r₂ ≫ p_inr := by
    have hr₀_cond : (prod.lift (𝟙 _) (b ≫ z ≫ i) ≫ r₂) ≫ b = (b ≫ r₁) ≫ a := by
      calc
        (prod.lift (𝟙 _) (b ≫ z ≫ i) ≫ r₂) ≫ b
            = prod.lift (𝟙 _) (b ≫ z ≫ i) ≫ (r₂ ≫ b) := assoc _ _ _
        _ = prod.lift (𝟙 _) (b ≫ z ≫ i) ≫ prod.map b (𝟙 I) ≫ H := by rw [hr₂_b]
        _ = (prod.lift (𝟙 _) (b ≫ z ≫ i) ≫ prod.map b (𝟙 I)) ≫ H := (assoc _ _ _).symm
        _ = (b ≫ prod.lift (𝟙 X) (z ≫ i)) ≫ H := by
            congr 1
            ext <;> simp
        _ = b ≫ (prod.lift (𝟙 X) (z ≫ i) ≫ H) := assoc _ _ _
        _ = b ≫ (r₁ ≫ a) := by rw [hr₁_a]
        _ = (b ≫ r₁) ≫ a := (assoc _ _ _).symm
    let r₀ := hpbTop'.lift (prod.lift (𝟙 _) (b ≫ z ≫ i) ≫ r₂) (b ≫ r₁) hr₀_cond
    calc
      b ≫ r₁ ≫ p_inl = (b ≫ r₁) ≫ p_inl := (assoc _ _ _).symm
      _ = (r₀ ≫ m₁) ≫ p_inl := by rw [hpbTop'.lift_snd]
      _ = r₀ ≫ (m₁ ≫ p_inl) := assoc _ _ _
      _ = r₀ ≫ (m₂ ≫ p_inr) := by rw [hpoTop'.w]
      _ = (r₀ ≫ m₂) ≫ p_inr := (assoc _ _ _).symm
      _ = (prod.lift (𝟙 _) (b ≫ z ≫ i) ≫ r₂) ≫ p_inr := by rw [hpbTop'.lift_fst]
      _ = prod.lift (𝟙 _) (b ≫ z ≫ i) ≫ r₂ ≫ p_inr := assoc _ _ _
  let r_D : pushout b (prod.lift (𝟙 _) (b ≫ z ≫ i)) ⟶ pullback (gtcMap c i) p :=
    pushout.desc (r₁ ≫ p_inl) (r₂ ≫ p_inr) hr_D_cond
  have hr_w : r_D ≫ u'_can = v ≫ H := by
    apply pushout.hom_ext
    · calc
        pushout.inl _ _ ≫ r_D ≫ u'_can
            = (pushout.inl _ _ ≫ r_D) ≫ u'_can := (assoc _ _ _).symm
        _ = (r₁ ≫ p_inl) ≫ u'_can := by rw [pushout.inl_desc]
        _ = r₁ ≫ (p_inl ≫ u'_can) := assoc _ _ _
        _ = r₁ ≫ a := by rw [hp_inl_u]
        _ = prod.lift (𝟙 X) (z ≫ i) ≫ H := hr₁_a
        _ = (pushout.inl _ _ ≫ v) ≫ H := by rw [inl_gtcMap]
        _ = pushout.inl _ _ ≫ v ≫ H := assoc _ _ _
    · calc
        pushout.inr _ _ ≫ r_D ≫ u'_can
            = (pushout.inr _ _ ≫ r_D) ≫ u'_can := (assoc _ _ _).symm
        _ = (r₂ ≫ p_inr) ≫ u'_can := by rw [pushout.inr_desc]
        _ = r₂ ≫ (p_inr ≫ u'_can) := assoc _ _ _
        _ = r₂ ≫ b := by rw [hp_inr_u]
        _ = prod.map b (𝟙 I) ≫ H := hr₂_b
        _ = (pushout.inr _ _ ≫ v) ≫ H := by rw [inr_gtcMap]
        _ = pushout.inr _ _ ≫ v ≫ H := assoc _ _ _
  refine ⟨⟨Arrow.homMk i_D (prod.lift (𝟙 X) t) (by simpa [v, u'_can, b, z] using hi_w),
    Arrow.homMk r_D H (by simpa [v, u'_can, b, z] using hr_w), ?_⟩⟩
  refine Arrow.hom_ext _ _ ?_ (by simpa using hH_sec)
  simp only [Arrow.comp_left, Arrow.homMk_left, Arrow.id_left]
  apply hpoTop'.hom_ext
  · calc
      p_inl ≫ i_D ≫ r_D = (p_inl ≫ i_D) ≫ r_D := (assoc _ _ _).symm
      _ = (a ≫ pushout.inl _ _) ≫ r_D := by rw [hpoTop.inl_desc]
      _ = a ≫ (pushout.inl _ _ ≫ r_D) := assoc _ _ _
      _ = a ≫ (r₁ ≫ p_inl) := by rw [pushout.inl_desc]
      _ = (a ≫ r₁) ≫ p_inl := (assoc _ _ _).symm
      _ = p_inl := by rw [ha_r₁, id_comp]
      _ = p_inl ≫ 𝟙 _ := (comp_id _).symm
  · calc
      p_inr ≫ i_D ≫ r_D = (p_inr ≫ i_D) ≫ r_D := (assoc _ _ _).symm
      _ = (i₂ ≫ pushout.inr _ _) ≫ r_D := by rw [hpoTop.inr_desc]
      _ = i₂ ≫ (pushout.inr _ _ ≫ r_D) := assoc _ _ _
      _ = i₂ ≫ (r₂ ≫ p_inr) := by rw [pushout.inr_desc]
      _ = (i₂ ≫ r₂) ≫ p_inr := (assoc _ _ _).symm
      _ = p_inr := by rw [hi₂_r₂, id_comp]
      _ = p_inr ≫ 𝟙 _ := (comp_id _).symm

/-- In any category satisfying (H1)-(H3), the pullback of a generating trivial cofibration along
a generic fibration is a retract of a generating trivial cofibration. -/
theorem pullback_gtc_is_retract_of_gtc
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [PullbackPreservesFiniteColimits C]
    (cof : MorphismProperty C) [cof.IsStableUnderBaseChange] [InitialMorphismsIn cof]
    {I : C} {D E X X_D : C} {u : D ⟶ E}
    (hu : generatingTrivialCofibrations cof I u)
    {p : X ⟶ E} [IsGenericFibration cof I p]
    {u' : X_D ⟶ X} {p_D : X_D ⟶ D} (sq : IsPullback u' p_D p u) :
    ∃ (V₁ V₂ : C) (v : V₁ ⟶ V₂),
      generatingTrivialCofibrations cof I v ∧ Nonempty (RetractArrow u' v) := by
  cases hu with
  | @mk C' Z c hc i =>
    have hb_cof : cof (pullback.snd (prod.map c (𝟙 I)) p) :=
      cof.of_isPullback (IsPullback.of_hasPullback (prod.map c (𝟙 I)) p)
        (cof_prod_map_id cof c hc I)
    let v := gtcMap (pullback.snd (prod.map c (𝟙 I)) p) ((p ≫ prod.fst) ≫ i)
    have hv : generatingTrivialCofibrations cof I v :=
      generatingTrivialCofibrations.mk _ hb_cof ((p ≫ prod.fst) ≫ i)
    obtain ⟨hret⟩ := pullback_gtcMap_is_retract cof c i p
    let e : Arrow.mk u' ≅ Arrow.mk (pullback.snd (gtcMap c i) p) :=
      Arrow.isoMk sq.flip.isoPullback (Iso.refl X) (by simp)
    exact ⟨_, _, v, hv, ⟨(Retract.ofIso e).trans hret⟩⟩

/-- Corollary of `pullback_gtc_is_retract_of_gtc`: any pullback of a generating trivial
cofibration along a generic fibration is a generic trivial cofibration. -/
theorem pullback_gtc_mem_genericTrivialCofibrations
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [PullbackPreservesFiniteColimits C]
    (cof : MorphismProperty C) [cof.IsStableUnderBaseChange] [InitialMorphismsIn cof]
    {I : C} {D E X X_D : C} {u : D ⟶ E}
    (hu : generatingTrivialCofibrations cof I u)
    {p : X ⟶ E} [IsGenericFibration cof I p]
    {u' : X_D ⟶ X} {p_D : X_D ⟶ D} (sq : IsPullback u' p_D p u) :
    genericTrivialCofibrations cof I u' := by
  obtain ⟨V₁, V₂, v, hv, ⟨hret⟩⟩ := pullback_gtc_is_retract_of_gtc cof hu sq
  exact (genericTrivialCofibrations cof I).of_retract hret
    (generatingTrivialCofibrations_le_genericTrivialCofibrations cof I v hv)

end PullbackOfGeneratingTrivialCofibrations

section LiftingAndSliceTFAE

/-- Three-way equivalence characterizing generic fibrations `f : X ⟶ Y` via surjectivity of
precomposition `(- ∘ u)` on slice morphisms into `Over.mk f` for generating (resp. all) generic
trivial cofibrations in `Over Y`. -/
theorem isGenericFibration_tfae
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPushouts C]
    (cof : MorphismProperty C) (I : C) {X Y : C} (f : X ⟶ Y) :
    List.TFAE
      [IsGenericFibration cof I f,
       ∀ ⦃A B : Over Y⦄ (u : A ⟶ B), generatingTrivialCofibrations cof I u.left →
         Function.Surjective (fun g : B ⟶ Over.mk f ↦ u ≫ g),
       ∀ ⦃A B : Over Y⦄ (u : A ⟶ B), genericTrivialCofibrations cof I u.left →
         Function.Surjective (fun g : B ⟶ Over.mk f ↦ u ≫ g)] := by
  tfae_have 1 → 3 := by
    intro hf A B u hu g₀
    have hLift : HasLiftingProperty u.left f :=
      (genericTrivialCofibrations_iff cof I u.left).mp hu f hf.mem
    let sq : CommSq g₀.left u.left f B.hom :=
      ⟨by simpa using (Over.w g₀).trans (Over.w u).symm⟩
    have : sq.HasLift := hLift.sq_hasLift sq
    refine ⟨Over.homMk sq.lift sq.fac_right, ?_⟩
    exact Over.OverMorphism.ext sq.fac_left
  tfae_have 3 → 2 := fun h3 A B u hu ↦
    h3 u (generatingTrivialCofibrations_le_genericTrivialCofibrations cof I u.left hu)
  tfae_have 2 → 1 := by
    intro h2
    rw [isGenericFibration_iff_hasLiftingProperty]
    refine fun A' B' u₀ hu₀ ↦ ⟨fun {t b} sq ↦ ?_⟩
    let A : Over Y := Over.mk (u₀ ≫ b)
    let B : Over Y := Over.mk b
    let u : A ⟶ B := Over.homMk u₀ rfl
    let g₀ : A ⟶ Over.mk f := Over.homMk t sq.w
    obtain ⟨g, hg⟩ := h2 u hu₀ g₀
    exact ⟨⟨{
      l := g.left
      fac_left := congrArg Over.Hom.left hg
      fac_right := Over.w g }⟩⟩
  tfae_finish

/-- For any morphism `u : A ⟶ B` in `Over Y` and `p : Y' ⟶ Y`, the underlying morphism of
`(Over.pullback p).map u` fits into a pullback square against `u.left` along
`pullback.fst B.hom p`. -/
lemma isPullback_overPullback_map
    {C : Type u} [Category.{v} C] [HasPullbacks C]
    {Y Y' : C} (p : Y' ⟶ Y) {A B : Over Y} (u : A ⟶ B) :
    IsPullback ((Over.pullback p).map u).left (pullback.fst A.hom p)
      (pullback.fst B.hom p) u.left := by
  have hSnd : ((Over.pullback p).map u).left ≫ pullback.snd B.hom p = pullback.snd A.hom p :=
    Over.w ((Over.pullback p).map u)
  have hFst : ((Over.pullback p).map u).left ≫ pullback.fst B.hom p =
      pullback.fst A.hom p ≫ u.left :=
    pullback.lift_fst _ _ _
  have hOuter : IsPullback
      (((Over.pullback p).map u).left ≫ pullback.snd B.hom p)
      (pullback.fst A.hom p) p (u.left ≫ B.hom) := by
    rw [hSnd, Over.w u]
    exact (IsPullback.of_hasPullback A.hom p).flip
  exact IsPullback.of_right hOuter hFst (IsPullback.of_hasPullback B.hom p).flip

/-- Slice-category pullback along a generic fibration maps generating trivial cofibrations in
`Over Y` to generic trivial cofibrations in `Over Y'`. -/
theorem pullback_gtc_over_is_retract_of_gtc
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [PullbackPreservesFiniteColimits C]
    (cof : MorphismProperty C) [cof.IsStableUnderBaseChange] [InitialMorphismsIn cof]
    {I Y Y' : C} {p : Y' ⟶ Y} [IsGenericFibration cof I p]
    {A B : Over Y} (u : A ⟶ B) (hu : generatingTrivialCofibrations cof I u.left) :
    ∃ (V₁ V₂ : C) (v : V₁ ⟶ V₂),
      generatingTrivialCofibrations cof I v ∧
        Nonempty (RetractArrow ((Over.pullback p).map u).left v) := by
  have hFst : IsGenericFibration cof I (pullback.fst B.hom p) :=
    IsGenericFibration.of_isPullback (hf := ‹IsGenericFibration cof I p›)
      (IsPullback.of_hasPullback B.hom p).flip
  exact pullback_gtc_is_retract_of_gtc cof hu (p := pullback.fst B.hom p)
    (isPullback_overPullback_map p u)

/-- Pulling back a generating trivial cofibration in `Over Y` along a generic fibration yields a
generic trivial cofibration in `Over Y'`. -/
theorem pullback_generatingTrivialCofibration_mem_genericTrivialCofibrations
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [PullbackPreservesFiniteColimits C]
    (cof : MorphismProperty C) [cof.IsStableUnderBaseChange] [InitialMorphismsIn cof]
    {I Y Y' : C} {p : Y' ⟶ Y} [IsGenericFibration cof I p]
    {A B : Over Y} (u : A ⟶ B) (hu : generatingTrivialCofibrations cof I u.left) :
    genericTrivialCofibrations cof I ((Over.pullback p).map u).left := by
  obtain ⟨V₁, V₂, v, hv, ⟨hret⟩⟩ := pullback_gtc_over_is_retract_of_gtc cof (p := p) u hu
  exact (genericTrivialCofibrations cof I).of_retract hret
    (generatingTrivialCofibrations_le_genericTrivialCofibrations cof I v hv)

end LiftingAndSliceTFAE

section FrobeniusProperty

/-- Pointwise pushforward form of the Frobenius property: under (H1)-(H3), if `f : X ⟶ Y`
and `p : Y ⟶ Y'` are generic fibrations and `X' : Over Y'` represents the pushforward `p_* f`
via `(Over.pullback p).op ⋙ yoneda.obj (Over.mk f) ≅ yoneda.obj X'`, then `X'.hom` is a generic
fibration. -/
theorem pushforward_obj_isGenericFibration
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [PullbackPreservesFiniteColimits C]
    (cof : MorphismProperty C) [cof.IsStableUnderBaseChange] [InitialMorphismsIn cof]
    {I X Y Y' : C} {f : X ⟶ Y} {p : Y ⟶ Y'}
    [IsGenericFibration cof I f] [IsGenericFibration cof I p]
    {X' : Over Y'}
    (rep : (Over.pullback p).op ⋙ yoneda.obj (Over.mk f) ≅ yoneda.obj X') :
    IsGenericFibration cof I X'.hom := by
  refine ((isGenericFibration_tfae cof I X'.hom).out 2 1).mp ?_
  intro A B u hu g₀
  let e : X' ≅ Over.mk X'.hom := Over.isoMk (Iso.refl _) (id_comp _)
  have hpu : genericTrivialCofibrations cof I ((Over.pullback p).map u).left :=
    pullback_generatingTrivialCofibration_mem_genericTrivialCofibrations cof u hu
  have hiff := (isGenericFibration_tfae cof I f).out 1 3
  let g₁ : A ⟶ X' := g₀ ≫ e.inv
  obtain ⟨h', hh'⟩ := hiff.mp inferInstance
    ((Over.pullback p).map u) hpu (rep.inv.app (Opposite.op A) g₁)
  dsimp only at hh'
  refine ⟨rep.hom.app (Opposite.op B) h' ≫ e.hom, ?_⟩
  have hnat : u ≫ rep.hom.app (Opposite.op B) h' =
      rep.hom.app (Opposite.op A) ((Over.pullback p).map u ≫ h') := by
    have h := congrArg (fun (φ :
        ((Over.pullback p).op ⋙ yoneda.obj (Over.mk f)).obj (Opposite.op B) ⟶
          (yoneda.obj X').obj (Opposite.op A)) ↦ φ h') (rep.hom.naturality u.op)
    simpa [types_comp_apply] using h.symm
  calc
    u ≫ rep.hom.app (Opposite.op B) h' ≫ e.hom
        = (u ≫ rep.hom.app (Opposite.op B) h') ≫ e.hom := (assoc _ _ _).symm
    _ = rep.hom.app (Opposite.op A) ((Over.pullback p).map u ≫ h') ≫ e.hom := by
        rw [hnat]
    _ = g₁ ≫ e.hom := by rw [hh']; simp
    _ = g₀ := by simp [g₁, e]

/-- Conditional pushforward form of the Frobenius property: under (H1)-(H3), if `f : X ⟶ Y`
and `p : Y ⟶ Y'` are generic fibrations and `Over.pullback p ⊣ R`, then the pushforward
`R.obj (Over.mk f)` is a generic fibration. -/
theorem pushforward_isGenericFibration
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [PullbackPreservesFiniteColimits C]
    (cof : MorphismProperty C) [cof.IsStableUnderBaseChange] [InitialMorphismsIn cof]
    {I X Y Y' : C} {f : X ⟶ Y} {p : Y ⟶ Y'}
    [IsGenericFibration cof I f] [IsGenericFibration cof I p]
    {R : Over Y ⥤ Over Y'} (adj : Over.pullback p ⊣ R) :
    IsGenericFibration cof I (R.obj (Over.mk f)).hom := by
  let rep : (Over.pullback p).op ⋙ yoneda.obj (Over.mk f) ≅ yoneda.obj (R.obj (Over.mk f)) :=
    NatIso.ofComponents (fun A ↦ Equiv.toIso (adj.homEquiv A.unop (Over.mk f))) (fun {A B} φ ↦ by
      ext h
      exact (adj.homEquiv_naturality_left φ.unop h))
  exact pushforward_obj_isGenericFibration cof rep

/-- Pushforward along an exponentiable generic fibration preserves generic fibrations under
(H1)-(H3). -/
theorem pushforward_isGenericFibration_of_exponentiable
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [PullbackPreservesFiniteColimits C] [ChosenPullbacks C]
    (cof : MorphismProperty C) [cof.IsStableUnderBaseChange] [InitialMorphismsIn cof]
    {I X Y Y' : C} {f : X ⟶ Y} {p : Y ⟶ Y'} [ExponentiableMorphism p]
    [IsGenericFibration cof I f] [IsGenericFibration cof I p] :
    IsGenericFibration cof I ((ExponentiableMorphism.pushforward p).obj (Over.mk f)).hom := by
  let e : ChosenPullbacksAlong.pullback p ≅ Over.pullback p :=
    (ChosenPullbacksAlong.mapPullbackAdj p).rightAdjointUniq (Over.mapPullbackAdj p)
  let adj : Over.pullback p ⊣ ExponentiableMorphism.pushforward p :=
    (ExponentiableMorphism.pullbackPushforwardAdj p).ofNatIsoLeft e
  exact pushforward_isGenericFibration cof adj

/-- Frobenius property in a locally Cartesian closed category, formulated for any right adjoint
`R` to `Over.pullback p`. -/
theorem frobenius_of_isLocallyCartesianClosed_adj
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [ChosenPullbacks C] (hLCC : IsLocallyCartesianClosed C)
    (cof : MorphismProperty C) [cof.IsStableUnderBaseChange] [InitialMorphismsIn cof]
    {I X Y Y' : C} {f : X ⟶ Y} {p : Y ⟶ Y'}
    [IsGenericFibration cof I f] [IsGenericFibration cof I p]
    {R : Over Y ⥤ Over Y'} (adj : Over.pullback p ⊣ R) :
    IsGenericFibration cof I (R.obj (Over.mk f)).hom := by
  have : PullbackPreservesFiniteColimits C :=
    pullbackPreservesFiniteColimits_of_isLocallyCartesianClosed hLCC
  exact pushforward_isGenericFibration cof adj

/-- Frobenius property in a locally Cartesian closed category: if `f : X ⟶ Y` and `p : Y ⟶ Y'`
are generic fibrations, then the canonical pushforward `((Over.pullback p).rightAdjoint).obj f`
is a generic fibration. -/
theorem frobenius_of_isLocallyCartesianClosed
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [ChosenPullbacks C] (hLCC : IsLocallyCartesianClosed C)
    (cof : MorphismProperty C) [cof.IsStableUnderBaseChange] [InitialMorphismsIn cof]
    {I X Y Y' : C} {f : X ⟶ Y} {p : Y ⟶ Y'}
    [IsGenericFibration cof I f] [IsGenericFibration cof I p] :
    have : (Over.pullback p).IsLeftAdjoint :=
      isLeftAdjoint_pullback_of_isLocallyCartesianClosed hLCC p
    IsGenericFibration cof I (((Over.pullback p).rightAdjoint).obj (Over.mk f)).hom := by
  have : (Over.pullback p).IsLeftAdjoint :=
    isLeftAdjoint_pullback_of_isLocallyCartesianClosed hLCC p
  exact frobenius_of_isLocallyCartesianClosed_adj hLCC cof
    (Adjunction.ofIsLeftAdjoint (Over.pullback p))

/-- Under (H1)-(H3), if `p : X ⟶ B` is a generic fibration admitting a pushforward
`Over.pullback p ⊣ R`, then pulling back any generic trivial cofibration `u : A ⟶ B` along `p`
yields a generic trivial cofibration. -/
theorem pullback_genericTrivialCofibration_of_isPullback_adj
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [PullbackPreservesFiniteColimits C]
    (cof : MorphismProperty C) [cof.IsStableUnderBaseChange] [InitialMorphismsIn cof]
    {I A B X A' : C} {u : A ⟶ B} {p : X ⟶ B} {u' : A' ⟶ X} {p_A : A' ⟶ A}
    (sq : IsPullback u' p_A p u)
    (hu : genericTrivialCofibrations cof I u) [IsGenericFibration cof I p]
    {R : Over X ⥤ Over B} (adj : Over.pullback p ⊣ R) :
    genericTrivialCofibrations cof I u' := by
  rw [genericTrivialCofibrations_iff]
  intro E Z f hf
  have : IsGenericFibration cof I f := ⟨hf⟩
  refine ⟨fun {s t} csq ↦ ?_⟩
  let P := pullback f t
  let f' : P ⟶ X := pullback.snd f t
  have : IsGenericFibration cof I f' :=
    IsGenericFibration.of_isPullback (hf := ‹IsGenericFibration cof I f›)
      (IsPullback.of_hasPullback f t)
  have : IsGenericFibration cof I (R.obj (Over.mk f')).hom :=
    pushforward_isGenericFibration cof adj
  let u_over : Over.mk u ⟶ Over.mk (𝟙 B) := Over.homMk u (comp_id u)
  let u'_over : Over.mk u' ⟶ Over.mk (𝟙 X) := Over.homMk u' (comp_id u')
  let eA : Over.mk u' ≅ (Over.pullback p).obj (Over.mk u) :=
    Over.isoMk sq.flip.isoPullback (by simp)
  have hI_snd : IsIso (pullback.snd (𝟙 B) p) :=
    (IsPullback.of_hasPullback (𝟙 B) p).isIso_snd_of_isIso
  let eB : (Over.pullback p).obj (Over.mk (𝟙 B)) ≅ Over.mk (𝟙 X) :=
    Over.isoMk (@asIso _ _ _ _ (pullback.snd (𝟙 B) p) hI_snd) (comp_id _)
  have hu'_fac : u'_over = eA.hom ≫ (Over.pullback p).map u_over ≫ eB.hom := by
    ext
    simp only [u'_over, eA, eB, Over.comp_left, Over.homMk_left, Over.isoMk_hom_left, asIso_hom]
    have hw := Over.w ((Over.pullback p).map u_over)
    dsimp [u_over] at hw
    rw [hw]
    exact (sq.flip.isoPullback_hom_snd).symm
  let s' : A' ⟶ P := pullback.lift s u' csq.w
  let g₀ : Over.mk u' ⟶ Over.mk f' := Over.homMk s' (by
    dsimp
    exact pullback.lift_snd _ _ _)
  let h₀ : (Over.pullback p).obj (Over.mk u) ⟶ Over.mk f' := eA.inv ≫ g₀
  let Rf' := R.obj (Over.mk f')
  let eR : Rf' ≅ Over.mk Rf'.hom := Over.isoMk (Iso.refl _) (id_comp _)
  have hiff := (isGenericFibration_tfae cof I Rf'.hom).out 1 3
  obtain ⟨k, hk⟩ := hiff.mp inferInstance
    u_over hu (adj.homEquiv (Over.mk u) (Over.mk f') h₀ ≫ eR.hom)
  dsimp only at hk
  let k' : (Over.pullback p).obj (Over.mk (𝟙 B)) ⟶ Over.mk f' :=
    (adj.homEquiv (Over.mk (𝟙 B)) (Over.mk f')).symm (k ≫ eR.inv)
  have hk' : (Over.pullback p).map u_over ≫ k' = h₀ := by
    apply (adj.homEquiv (Over.mk u) (Over.mk f')).injective
    calc
      adj.homEquiv (Over.mk u) (Over.mk f') ((Over.pullback p).map u_over ≫ k')
          = u_over ≫ adj.homEquiv (Over.mk (𝟙 B)) (Over.mk f') k' :=
          adj.homEquiv_naturality_left _ _
      _ = u_over ≫ k ≫ eR.inv := by
          rw [(adj.homEquiv (Over.mk (𝟙 B)) (Over.mk f')).apply_symm_apply]
      _ = (u_over ≫ k) ≫ eR.inv := (assoc _ _ _).symm
      _ = (adj.homEquiv (Over.mk u) (Over.mk f') h₀ ≫ eR.hom) ≫ eR.inv := by rw [hk]
      _ = adj.homEquiv (Over.mk u) (Over.mk f') h₀ := by rw [assoc, eR.hom_inv_id, comp_id]
  let l_over : Over.mk (𝟙 X) ⟶ Over.mk f' := eB.inv ≫ k'
  have hl_over : u'_over ≫ l_over = g₀ := by
    calc
      u'_over ≫ l_over
          = (eA.hom ≫ (Over.pullback p).map u_over ≫ eB.hom) ≫ eB.inv ≫ k' := by
          rw [hu'_fac]
      _ = eA.hom ≫ ((Over.pullback p).map u_over ≫ (eB.hom ≫ eB.inv) ≫ k') := by
          simp only [assoc]
      _ = eA.hom ≫ (Over.pullback p).map u_over ≫ k' := by rw [eB.hom_inv_id, id_comp]
      _ = eA.hom ≫ h₀ := by rw [hk']
      _ = (eA.hom ≫ eA.inv) ≫ g₀ := by simp only [h₀, assoc]
      _ = g₀ := by rw [eA.hom_inv_id, id_comp]
  exact ⟨⟨{
    l := l_over.left ≫ pullback.fst f t
    fac_left := by
      calc
        u' ≫ l_over.left ≫ pullback.fst f t
            = (u'_over ≫ l_over).left ≫ pullback.fst f t := by simp [u'_over]
        _ = g₀.left ≫ pullback.fst f t := by rw [hl_over]
        _ = s' ≫ pullback.fst f t := rfl
        _ = s := pullback.lift_fst _ _ _
    fac_right := by
      have hw : l_over.left ≫ f' = 𝟙 X := by
        simpa using Over.w l_over
      calc
        (l_over.left ≫ pullback.fst f t) ≫ f
            = l_over.left ≫ (pullback.fst f t ≫ f) := assoc _ _ _
        _ = l_over.left ≫ (pullback.snd f t ≫ t) := by rw [pullback.condition]
        _ = (l_over.left ≫ f') ≫ t := (assoc _ _ _).symm
        _ = 𝟙 X ≫ t := by rw [hw]
        _ = t := id_comp t }⟩⟩

/-- In a locally Cartesian closed category satisfying (H2) and (H3), any pullback of a generic
trivial cofibration along a generic fibration is a generic trivial cofibration. -/
theorem pullback_genericTrivialCofibration_of_isPullback
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [ChosenPullbacks C] (hLCC : IsLocallyCartesianClosed C)
    (cof : MorphismProperty C) [cof.IsStableUnderBaseChange] [InitialMorphismsIn cof]
    {I A B X A' : C} {u : A ⟶ B} {p : X ⟶ B} {u' : A' ⟶ X} {p_A : A' ⟶ A}
    (sq : IsPullback u' p_A p u)
    (hu : genericTrivialCofibrations cof I u) [IsGenericFibration cof I p] :
    genericTrivialCofibrations cof I u' := by
  have : PullbackPreservesFiniteColimits C :=
    pullbackPreservesFiniteColimits_of_isLocallyCartesianClosed hLCC
  have : (Over.pullback p).IsLeftAdjoint :=
    isLeftAdjoint_pullback_of_isLocallyCartesianClosed hLCC p
  exact pullback_genericTrivialCofibration_of_isPullback_adj cof sq hu
    (Adjunction.ofIsLeftAdjoint (Over.pullback p))

/-- In a locally Cartesian closed category satisfying (H2) and (H3), the slice pullback functor
`Over.pullback p : Over Y ⥤ Over Y'` along a generic fibration `p : Y' ⟶ Y` preserves all
generic trivial cofibrations. -/
theorem pullback_genericTrivialCofibration_mem_genericTrivialCofibrations
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    [ChosenPullbacks C] (hLCC : IsLocallyCartesianClosed C)
    (cof : MorphismProperty C) [cof.IsStableUnderBaseChange] [InitialMorphismsIn cof]
    {I Y Y' : C} {p : Y' ⟶ Y} [IsGenericFibration cof I p]
    {A B : Over Y} (u : A ⟶ B) (hu : genericTrivialCofibrations cof I u.left) :
    genericTrivialCofibrations cof I ((Over.pullback p).map u).left := by
  have : IsGenericFibration cof I (pullback.fst B.hom p) :=
    IsGenericFibration.of_isPullback (hf := ‹IsGenericFibration cof I p›)
      (IsPullback.of_hasPullback B.hom p).flip
  exact pullback_genericTrivialCofibration_of_isPullback hLCC cof
    (isPullback_overPullback_map p u) hu

end FrobeniusProperty

end Papers.arxiv_2402_04227
