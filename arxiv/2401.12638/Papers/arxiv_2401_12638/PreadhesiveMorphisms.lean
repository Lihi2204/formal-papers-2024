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

public import Papers.arxiv_2401_12638.Defs

/-!
# $\mathcal{N}$-Preadhesive and $\mathcal{N}$-Adhesive Morphisms

This module formalizes Section 3 of `arXiv:2401.12638` (`main.tex:658-858`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`): `ex:ade`, `prop:dec` (1–6), `cor:rega`,
`cor:stru` (1–2), `lem:adpush` (1–3), `cor:pads`, and `prop:uni`.

## Formalization Notes

Proposition `prop:dec(4)` (`main.tex:692`) omits pullback existence used in its vertical-pasting
cube (`main.tex:722-726`, via `lem:po`); `not_isStableUnderComposition_npreadhesiveMorphisms`
disproves closure under composition without pullbacks via a 12-object poset. Both `prop:dec(4)`
and `prop:dec(6)` (`main.tex:694`) are proved under `[HasPullbacks C]` and under sharp pullback
existence (`*_of_pullbacks`).
-/

public section

universe v u

namespace Papers.arxiv_2401_12638

open CategoryTheory CategoryTheory.Limits

/-! ### 1. Basic Pullback/Pushout Helpers -/

section Helpers

variable {C : Type u} [Category.{v} C]

private lemma isPullback_of_mono_comp {X Y Z : C} (f : X ⟶ Y) (m : Y ⟶ Z) [Mono m] :
    IsPullback f (𝟙 X) m (f ≫ m) :=
  IsPullback.of_isLimit (c := PullbackCone.mk f (𝟙 X) (by simp))
    (PullbackCone.IsLimit.mk _ (fun s ↦ s.snd)
      (fun s ↦ by rw [← cancel_mono m, Category.assoc]; simpa using s.condition.symm)
      (fun s ↦ by simp) (fun s u _ hu₂ ↦ by simpa using hu₂))

private lemma isPullback_of_isPushout_isPullback {A B C₀ D₁ D₂ : C} {f : A ⟶ B} {m : A ⟶ C₀}
    {n₁ : B ⟶ D₁} {g₁ : C₀ ⟶ D₁} {n₂ : B ⟶ D₂} {g₂ : C₀ ⟶ D₂}
    (H₁ : IsPushout f m n₁ g₁) (H₂ : IsPushout f m n₂ g₂) (hpb : IsPullback f m n₁ g₁) :
    IsPullback f m n₂ g₂ := by
  let e : D₁ ≅ D₂ := H₁.isColimit.coconePointUniqueUpToIso H₂.isColimit
  have hL : n₁ ≫ e.hom = n₂ :=
    H₁.isColimit.comp_coconePointUniqueUpToIso_hom H₂.isColimit WalkingSpan.left
  have hR : g₁ ≫ e.hom = g₂ :=
    H₁.isColimit.comp_coconePointUniqueUpToIso_hom H₂.isColimit WalkingSpan.right
  exact IsPullback.of_iso hpb (Iso.refl A) (Iso.refl B) (Iso.refl C₀) e
    (by simp) (by simp) (by simp [hL]) (by simp [hR])

private lemma mono_of_isPullback_self_id {U X : C} {u : U ⟶ X}
    (h : IsPullback (𝟙 U) (𝟙 U) u u) : Mono u :=
  ⟨fun f g hfg ↦ by simpa using (h.lift_fst f g hfg).symm.trans (h.lift_snd f g hfg)⟩

private lemma isPushout_paste_horiz_top_of_middle
    {X Y Z A B C₀ X' Y' Z' A' B' C' : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {p : X ⟶ A} {q : Y ⟶ B} {r : Z ⟶ C₀} {h : A ⟶ B} {k : B ⟶ C₀}
    {hL : IsPushout f p q h} (hLS : IsStablePushout hL)
    {hR : IsPushout g q r k} (hRS : IsStablePushout hR)
    {fg' : X' ⟶ Z'} {p' : X' ⟶ A'} {r' : Z' ⟶ C'} {hk₀ : A' ⟶ C'}
    {x : X' ⟶ X} {z : Z' ⟶ Z} {a : A' ⟶ A} {c : C' ⟶ C₀}
    (hfg' : IsPullback fg' x z (f ≫ g)) (hp' : IsPullback p' x a p)
    (hr' : IsPullback r' z c r) (hhk' : IsPullback hk₀ a c (h ≫ k))
    (hcommRect : CommSq fg' p' r' hk₀)
    {k' : B' ⟶ C'} {b : B' ⟶ B} (hk' : IsPullback k' b c k)
    {q' : Y' ⟶ B'} {y : Y' ⟶ Y} {g' : Y' ⟶ Z'}
    (hq' : IsPullback q' y b q) (hg' : IsPullback g' y z g) (hg'_w : g' ≫ r' = q' ≫ k') :
    IsPushout fg' p' r' hk₀ := by
  let h' := hk'.lift hk₀ (a ≫ h) (by rw [hhk'.w, Category.assoc])
  have hh'_k : h' ≫ k' = hk₀ := hk'.lift_fst _ _ _
  have hh'_b : h' ≫ b = a ≫ h := hk'.lift_snd _ _ _
  have hh' := (isPullback_paste_horiz_iff ⟨hh'_b⟩ hk').mp (hh'_k.symm ▸ hhk')
  let f' := hg'.lift fg' (x ≫ f) (by rw [hfg'.w, Category.assoc])
  have hf'_g : f' ≫ g' = fg' := hg'.lift_fst _ _ _
  have hf'_y : f' ≫ y = x ≫ f := hg'.lift_snd _ _ _
  have hf' := (isPullback_paste_horiz_iff ⟨hf'_y⟩ hg').mp (hf'_g.symm ▸ hfg')
  have hcommL : CommSq f' p' q' h' := by
    refine ⟨hk'.hom_ext ?_ ?_⟩
    · rw [Category.assoc, ← hg'_w, ← Category.assoc, hf'_g, hcommRect.w, ← hh'_k, Category.assoc]
    · rw [Category.assoc, hq'.w, ← Category.assoc, hf'_y, Category.assoc, hL.w,
        ← Category.assoc, ← hp'.w, Category.assoc, Category.assoc, hh'_b]
  have hpoL := (isStablePushout_iff hL).mp hLS f' p' q' h' x y a b hf' hp' hq' hh' hcommL
  have hpoR := (isStablePushout_iff hR).mp hRS g' q' r' k' y z b c hg' hq' hr' hk' ⟨hg'_w⟩
  simpa [hf'_g, hh'_k] using hpoL.paste_horiz hpoR

end Helpers

/-! ### 2. $\mathcal{N}$-Adhesivity in $\mathcal{M},\mathcal{N}$-Adhesive Categories (`ex:ade`) -/

section ExampleAdhesive

variable {C : Type u} [Category.{v} C]

/-- In an `M, N`-adhesive category, `N` is a matching class (`ex:ade`). -/
theorem IsMNAdhesive.isMatchingClass_right {M N : MorphismProperty C} (hMN : IsMNAdhesive M N) :
    IsMatchingClass N where
  iso_le := hMN.preadhesive.iso_le_right
  comp := hMN.preadhesive.comp_right
  decomp := hMN.preadhesive.decomp_right
  pullback := hMN.preadhesive.pullback_right
  pushout := hMN.preadhesive.pushout_right

/-- In an `M, N`-adhesive category, every morphism in `M` is `N`-adhesive (`ex:ade`). -/
theorem IsMNAdhesive.le_nadhesiveMorphisms {M N : MorphismProperty C} (hMN : IsMNAdhesive M N) :
    M ≤ nadhesiveMorphisms N := by
  intro X Y m hm
  rw [mem_nadhesiveMorphisms_iff]
  intro X' Y' g m' f hpb
  have hm' : M m' := hMN.preadhesive.pullback_left.of_isPullback hpb hm
  rw [mem_npreadhesiveMorphisms_iff]
  intro Z n hn
  have _ : HasPushout n m' := hMN.hasPushout_of_mem m' n hm' hn
  exact ⟨pushout n m', pushout.inl n m', pushout.inr n m', IsPushout.of_hasPushout n m',
    isStablePushout_of_isVanKampen (hMN.vanKampen_of_mem hm' hn (IsPushout.of_hasPushout n m')),
    hMN.isPullback_of_isPushout hm' hn (IsPushout.of_hasPushout n m')⟩

end ExampleAdhesive

/-! ### 3. Properties of $\mathcal{N}$-(Pre)Adhesive Morphisms (`prop:dec`) -/

section DecProperties

variable {C : Type u} [Category.{v} C]

/-- Proposition `prop:dec(1)`: every `N`-adhesive morphism is `N`-preadhesive. -/
theorem nadhesiveMorphisms_le_npreadhesiveMorphisms (N : MorphismProperty C) :
    nadhesiveMorphisms N ≤ npreadhesiveMorphisms N := fun X Y m hm ↦
  (mem_nadhesiveMorphisms_iff.mp hm) (𝟙 X) m (𝟙 Y) (IsPullback.of_horiz_isIso ⟨by simp⟩)

/-- Proposition `prop:dec(2)`: every isomorphism is `N`-adhesive. -/
theorem isomorphisms_le_nadhesiveMorphisms (N : MorphismProperty C) :
    MorphismProperty.isomorphisms C ≤ nadhesiveMorphisms N := by
  intro X Y m hm
  rw [MorphismProperty.isomorphisms.iff] at hm
  rw [mem_nadhesiveMorphisms_iff]
  intro X' Y' g m' f hpb
  have _ : IsIso m := hm
  have _ : IsIso m' := hpb.isIso_snd_of_isIso
  rw [mem_npreadhesiveMorphisms_iff]
  intro Z n _
  have hcomm : CommSq n m' (𝟙 Z) (inv m' ≫ n) := ⟨by simp⟩
  refine ⟨Z, 𝟙 Z, inv m' ≫ n, IsPushout.of_vert_isIso hcomm, ?_,
    IsPullback.of_vert_isIso hcomm⟩
  rw [isStablePushout_iff]
  intro A' B' C' D' n'' m'' p'' q'' a b c d _ hmn' hp'' _ hcomm'
  have _ : IsIso m'' := hmn'.isIso_fst_of_isIso
  have _ : IsIso p'' := hp''.isIso_fst_of_isIso
  exact IsPushout.of_vert_isIso hcomm'

/-- Proposition `prop:dec(3)`: every morphism in `N` that is `N`-preadhesive is a regular mono. -/
theorem regularMono_of_mem_of_npreadhesiveMorphisms {N : MorphismProperty C} {X Y : C}
    {n : X ⟶ Y} (hn : N n) (hnp : npreadhesiveMorphisms N n) :
    MorphismProperty.regularMono C n := by
  rw [mem_npreadhesiveMorphisms_iff] at hnp
  obtain ⟨W, p, q, _, _, hpb⟩ := hnp n hn
  exact ⟨⟨⟨W, p, q, hpb.w, Fork.IsLimit.mk _ (fun s ↦ hpb.lift s.ι s.ι s.condition)
    (fun s ↦ hpb.lift_fst _ _ _) (fun s u hu ↦ hpb.hom_ext
      (by simpa [hpb.lift_fst] using hu) (by simpa [hpb.lift_snd] using hu))⟩⟩⟩

/-- Proposition `prop:dec(4)` under sharp pullback existence along `N` and along pushouts of
`N`-preadhesive arrows along `N`. -/
theorem npreadhesiveMorphisms_isStableUnderComposition_of_pullbacks
    {N : MorphismProperty C} (hN : IsMatchingClass N)
    (hpbN : ∀ ⦃A B D : C⦄ (a : A ⟶ B) (g : D ⟶ B), N a → HasPullback a g)
    (hpbPush : ∀ ⦃A B E Q : C⦄ {n : A ⟶ E} {k : A ⟶ B} {q₁ : E ⟶ Q} {q₂ : B ⟶ Q},
      N n → npreadhesiveMorphisms N k → IsPushout n k q₁ q₂ →
        ∀ ⦃Q' : C⦄ (q : Q' ⟶ Q), HasPullback q₁ q) :
    (npreadhesiveMorphisms N).IsStableUnderComposition where
  comp_mem {X Y Z} m k hm hk := by
    rw [mem_npreadhesiveMorphisms_iff]
    intro V n hn
    obtain ⟨P, p₁, p₂, H₁, hS₁, hpb₁⟩ := (mem_npreadhesiveMorphisms_iff.mp hm) n hn
    have hp₂ : N p₂ := hN.pushout.of_isPushout H₁.flip hn
    obtain ⟨Q, q₁, q₂, H₂, hS₂, hpb₂⟩ := (mem_npreadhesiveMorphisms_iff.mp hk) p₂ hp₂
    have hS : IsStablePushout (H₁.flip.paste_horiz H₂.flip) := by
      rw [isStablePushout_iff]
      intro X' Z' V' Q' mk' n' q₂' pq' x z v q hmk' hn' hq₂' hpq' hcommRect
      have _ : HasPullback q₁ q := hpbPush hp₂ hk H₂ q
      have hk_pb := (IsPullback.of_hasPullback q₁ q).flip
      have _ : HasPullback p₂ (pullback.fst q₁ q) := hpbN p₂ (pullback.fst q₁ q) hp₂
      have hq_pb := (IsPullback.of_hasPullback p₂ (pullback.fst q₁ q)).flip
      obtain ⟨k', ⟨hk'1, hk'2⟩, _⟩ :=
        existsUnique_cube_pullback_lift H₂.toCommSq hq_pb.toCommSq hk_pb.toCommSq hq₂'
      have hpb_k' := isPullback_left_of_cube H₂.toCommSq ⟨hk'1.symm⟩ ⟨hk'2⟩ hq₂' hk_pb hq_pb
      exact isPushout_paste_horiz_top_of_middle hS₁.flip hS₂.flip hmk' hn' hq₂' hpq' hcommRect
        hk_pb hq_pb hpb_k' hk'1
    exact ⟨Q, p₁ ≫ q₁, q₂, (H₁.flip.paste_horiz H₂.flip).flip, hS.flip,
      (hpb₁.flip.paste_horiz hpb₂.flip).flip⟩

/-- Proposition `prop:dec(4)` in a category with pullbacks: `npreadhesiveMorphisms N` is closed
under composition. -/
theorem npreadhesiveMorphisms_isStableUnderComposition [HasPullbacks C]
    {N : MorphismProperty C} (hN : IsMatchingClass N) :
    (npreadhesiveMorphisms N).IsStableUnderComposition :=
  npreadhesiveMorphisms_isStableUnderComposition_of_pullbacks hN
    (fun _ _ _ _ ↦ inferInstance) (fun _ _ _ _ _ _ _ _ _ ↦ inferInstance)

/-- Proposition `prop:dec(5)`: `nadhesiveMorphisms N` is stable under pullbacks. -/
theorem nadhesiveMorphisms_isStableUnderBaseChange (N : MorphismProperty C) :
    (nadhesiveMorphisms N).IsStableUnderBaseChange where
  of_isPullback {X Y Y' S f g f' g'} hpb hg := by
    rw [mem_nadhesiveMorphisms_iff] at hg ⊢
    intro A B p r q hpb'
    exact hg (p ≫ f') r (q ≫ f) (hpb'.paste_horiz hpb)

/-- Proposition `prop:dec(6)` under sharp pullback existence along `N`-adhesive morphisms and
along pushouts of `N`-adhesive morphisms along `N`. -/
theorem nadhesiveMorphisms_isStableUnderComposition_of_pullbacks
    {N : MorphismProperty C} (hN : IsMatchingClass N)
    (hpbAd : ∀ ⦃A B D : C⦄ (a : A ⟶ B) (g : D ⟶ B),
      nadhesiveMorphisms N a → HasPullback a g)
    (hpbPush : ∀ ⦃A B E Q : C⦄ {n : A ⟶ E} {k : A ⟶ B} {q₁ : E ⟶ Q} {q₂ : B ⟶ Q},
      N n → nadhesiveMorphisms N k → IsPushout n k q₁ q₂ →
        ∀ ⦃Q' : C⦄ (q : Q' ⟶ Q), HasPullback q₁ q) :
    (nadhesiveMorphisms N).IsStableUnderComposition where
  comp_mem {X Y Z} m₁ m₂ hm₁ hm₂ := by
    rw [mem_nadhesiveMorphisms_iff]
    intro X' Z' x f' z hrect
    have _ : HasPullback m₂ z := hpbAd m₂ z hm₂
    let p₂ := pullback.fst m₂ z
    let p₁ := pullback.snd m₂ z
    have hpbP := IsPullback.of_hasPullback m₂ z
    have hp₁_ad := (nadhesiveMorphisms_isStableUnderBaseChange N).of_isPullback hpbP hm₂
    let q₁ : X' ⟶ pullback m₂ z :=
      pullback.lift (x ≫ m₁) f' (by rw [Category.assoc, ← hrect.w])
    have hq₁_p₂ : q₁ ≫ p₂ = x ≫ m₁ := pullback.lift_fst _ _ _
    have hq₁_p₁ : q₁ ≫ p₁ = f' := pullback.lift_snd _ _ _
    have hpbQ : IsPullback q₁ x p₂ m₁ :=
      (isPullback_paste_horiz_iff ⟨hq₁_p₂⟩ hpbP.flip).mp (hq₁_p₁.symm ▸ hrect.flip)
    have hq₁_ad := (nadhesiveMorphisms_isStableUnderBaseChange N).of_isPullback hpbQ.flip hm₁
    have hq₁_np := mem_npreadhesiveMorphisms_iff.mp
      (nadhesiveMorphisms_le_npreadhesiveMorphisms N q₁ hq₁_ad)
    have hp₁_np := mem_npreadhesiveMorphisms_iff.mp
      (nadhesiveMorphisms_le_npreadhesiveMorphisms N p₁ hp₁_ad)
    rw [← hq₁_p₁, mem_npreadhesiveMorphisms_iff]
    intro V n hn
    obtain ⟨W₁, r₁, r₂, H₁, hS₁, hpb₁⟩ := hq₁_np n hn
    have hr₂ : N r₂ := hN.pushout.of_isPushout H₁.flip hn
    obtain ⟨W₂, s₁, s₂, H₂, hS₂, hpb₂⟩ := hp₁_np r₂ hr₂
    have hS : IsStablePushout (H₁.flip.paste_horiz H₂.flip) := by
      rw [isStablePushout_iff]
      intro A' C' V' W₂' qp' n' s₂' rs' a c v w hqp' hn' hs₂' hrs' hcommRect
      have _ : HasPullback s₁ w := hpbPush hr₂ hp₁_ad H₂ w
      have hs₁' := (IsPullback.of_hasPullback s₁ w).flip
      have _ : HasPullback p₁ c := hpbAd p₁ c hp₁_ad
      have hp₁' := (IsPullback.of_hasPullback p₁ c).flip
      let r₂' : pullback p₁ c ⟶ pullback s₁ w :=
        pullback.lift (pullback.fst p₁ c ≫ r₂) (pullback.snd p₁ c ≫ s₂') (by
          rw [Category.assoc, H₂.w, ← Category.assoc, ← hp₁'.w, Category.assoc,
            ← hs₂'.w, Category.assoc])
      have hr₂'_1 : r₂' ≫ pullback.fst s₁ w = pullback.fst p₁ c ≫ r₂ := pullback.lift_fst _ _ _
      have hr₂'_2 : r₂' ≫ pullback.snd s₁ w = pullback.snd p₁ c ≫ s₂' := pullback.lift_snd _ _ _
      have hr₂' := isPullback_left_of_cube H₂.flip.toCommSq ⟨hr₂'_2.symm⟩ ⟨hr₂'_1⟩ hs₁' hs₂' hp₁'
      exact isPushout_paste_horiz_top_of_middle hS₁.flip hS₂.flip hqp' hn' hs₂' hrs' hcommRect
        hs₁' hr₂' hp₁' hr₂'_2.symm
    exact ⟨W₂, r₁ ≫ s₁, s₂, (H₁.flip.paste_horiz H₂.flip).flip, hS.flip,
      (hpb₁.flip.paste_horiz hpb₂.flip).flip⟩

/-- Proposition `prop:dec(6)` in a category with pullbacks: `nadhesiveMorphisms N` is closed under
composition. -/
theorem nadhesiveMorphisms_isStableUnderComposition [HasPullbacks C]
    {N : MorphismProperty C} (hN : IsMatchingClass N) :
    (nadhesiveMorphisms N).IsStableUnderComposition :=
  nadhesiveMorphisms_isStableUnderComposition_of_pullbacks hN
    (fun _ _ _ _ ↦ inferInstance) (fun _ _ _ _ _ _ _ _ _ ↦ inferInstance)

end DecProperties

/-! ### 4. Finite Counterexample to `prop:dec(4)` Without Pullbacks -/

section PropDec4Counterexample

private abbrev PropDec4Obj : Type := Fin 12

private def propDec4Mask (a : PropDec4Obj) : Nat :=
  match a.1 with
  | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 8 | 4 => 31 | 5 => 4135
  | 6 => 65 | 7 => 193 | 8 => 451 | 9 => 581 | 10 => 1741 | _ => 4095

private def propDec4Le (a b : PropDec4Obj) : Bool :=
  (propDec4Mask a &&& propDec4Mask b) == propDec4Mask a

private local instance instCategoryPropDec4Obj : Category.{0} PropDec4Obj where
  Hom a b := PLift (propDec4Le a b = true)
  id a := PLift.up ((by decide : ∀ x, propDec4Le x x = true) a)
  comp {a b c} f g := PLift.up ((by decide : ∀ x y z,
    propDec4Le x y = true → propDec4Le y z = true → propDec4Le x z = true) a b c f.down g.down)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private abbrev propDec4Hom (a b : PropDec4Obj) (h : propDec4Le a b = true := by decide) : a ⟶ b :=
  PLift.up h

private lemma propDec4Hom_eq {a b : PropDec4Obj} (f g : a ⟶ b) : f = g := by
  cases f; cases g; rfl

private def propDec4All : List PropDec4Obj := List.finRange 12

private def propDec4IsPb (a b c d : PropDec4Obj) : Bool :=
  propDec4Le a b && propDec4Le a c && propDec4Le b d && propDec4Le c d &&
    propDec4All.all fun t ↦ !(propDec4Le t b && propDec4Le t c) || propDec4Le t a

private def propDec4IsPo (a b c d : PropDec4Obj) : Bool :=
  propDec4Le a b && propDec4Le a c && propDec4Le b d && propDec4Le c d &&
    propDec4All.all fun t ↦ !(propDec4Le b t && propDec4Le c t) || propDec4Le d t

private def propDec4IsStablePo (a b c d : PropDec4Obj) : Bool :=
  propDec4IsPo a b c d &&
    (propDec4All.filter (propDec4Le · d)).all fun dp ↦
      (propDec4All.filter (fun bp ↦ propDec4Le bp b && propDec4Le bp dp)).all fun bp ↦
        (propDec4All.filter (fun cp ↦ propDec4Le cp c && propDec4Le cp dp)).all fun cp ↦
          (propDec4All.filter (fun ap ↦
              propDec4Le ap a && propDec4Le ap bp && propDec4Le ap cp)).all fun ap ↦
            !(propDec4IsPb ap bp a b && propDec4IsPb ap cp a c &&
              propDec4IsPb bp dp b d && propDec4IsPb cp dp c d) || propDec4IsPo ap bp cp dp

private lemma propDec4_isPullback_iff {a b c d : PropDec4Obj} {f : a ⟶ b} {g : a ⟶ c}
    {h : b ⟶ d} {k : c ⟶ d} :
    IsPullback f g h k ↔ propDec4IsPb a b c d = true := by
  simp only [propDec4IsPb, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false]
  refine ⟨fun hpb ↦ ⟨⟨⟨⟨f.down, g.down⟩, h.down⟩, k.down⟩, fun t _ ↦ ?_⟩,
    fun hpb ↦ IsPullback.of_isLimit (c := PullbackCone.mk f g (propDec4Hom_eq _ _))
      (PullbackCone.IsLimit.mk _ (fun s ↦ PLift.up ?_) (fun _ ↦ propDec4Hom_eq _ _)
        (fun _ ↦ propDec4Hom_eq _ _) (fun _ _ _ _ ↦ propDec4Hom_eq _ _))⟩
  · cases htb : propDec4Le t b <;> cases htc : propDec4Le t c
    exacts [Or.inl (Or.inl rfl), Or.inl (Or.inl rfl), Or.inl (Or.inr rfl),
      Or.inr (hpb.lift ⟨htb⟩ ⟨htc⟩ (propDec4Hom_eq _ _)).down]
  · rcases hpb.2 s.pt (List.mem_finRange s.pt) with (htb | htc) | hta
    exacts [(Bool.false_ne_true (htb.symm.trans s.fst.down)).elim,
      (Bool.false_ne_true (htc.symm.trans s.snd.down)).elim, hta]

private lemma propDec4_isPushout_iff {a b c d : PropDec4Obj} {f : a ⟶ b} {g : a ⟶ c}
    {h : b ⟶ d} {k : c ⟶ d} :
    IsPushout f g h k ↔ propDec4IsPo a b c d = true := by
  simp only [propDec4IsPo, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false]
  refine ⟨fun hpo ↦ ⟨⟨⟨⟨f.down, g.down⟩, h.down⟩, k.down⟩, fun t _ ↦ ?_⟩,
    fun hpo ↦ IsPushout.of_isColimit (c := PushoutCocone.mk h k (propDec4Hom_eq _ _))
      (PushoutCocone.IsColimit.mk _ (fun s ↦ PLift.up ?_) (fun _ ↦ propDec4Hom_eq _ _)
        (fun _ ↦ propDec4Hom_eq _ _) (fun _ _ _ _ ↦ propDec4Hom_eq _ _))⟩
  · cases hbt : propDec4Le b t <;> cases hct : propDec4Le c t
    exacts [Or.inl (Or.inl rfl), Or.inl (Or.inl rfl), Or.inl (Or.inr rfl),
      Or.inr (hpo.desc ⟨hbt⟩ ⟨hct⟩ (propDec4Hom_eq _ _)).down]
  · rcases hpo.2 s.pt (List.mem_finRange s.pt) with (hbt | hct) | hdt
    exacts [(Bool.false_ne_true (hbt.symm.trans s.inl.down)).elim,
      (Bool.false_ne_true (hct.symm.trans s.inr.down)).elim, hdt]

private lemma propDec4_isStablePushout_of_bool {a b c d : PropDec4Obj} {f : a ⟶ b} {g : a ⟶ c}
    {h : b ⟶ d} {k : c ⟶ d} (H : IsPushout f g h k)
    (hS : propDec4IsStablePo a b c d = true) : IsStablePushout H := by
  simp only [propDec4IsStablePo, Bool.and_eq_true, List.all_eq_true, List.mem_filter,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false] at hS
  rw [isStablePushout_iff]
  intro ap bp cp dp f' g' h' k' ha hb hc hd hpb1 hpb2 hpb3 hpb4 _
  rw [propDec4_isPushout_iff]
  rcases hS.2 dp ⟨List.mem_finRange _, hd.down⟩ bp ⟨List.mem_finRange _, hb.down, h'.down⟩
      cp ⟨List.mem_finRange _, hc.down, k'.down⟩
      ap ⟨List.mem_finRange _, ⟨ha.down, f'.down⟩, g'.down⟩ with
    ((((hbad | hbad) | hbad) | hbad) | hgood)
  exacts [(Bool.false_ne_true (hbad.symm.trans (propDec4_isPullback_iff.mp hpb1))).elim,
    (Bool.false_ne_true (hbad.symm.trans (propDec4_isPullback_iff.mp hpb2))).elim,
    (Bool.false_ne_true (hbad.symm.trans (propDec4_isPullback_iff.mp hpb3))).elim,
    (Bool.false_ne_true (hbad.symm.trans (propDec4_isPullback_iff.mp hpb4))).elim, hgood]

private def propDec4N_bool (a b : PropDec4Obj) : Bool :=
  a == b || (a == 6 && b == 9) || (a == 7 && b == 10) || (a == 8 && b == 11) ||
    (a == 0 && b == 2) || (a == 1 && b == 4)

private def propDec4N : MorphismProperty PropDec4Obj :=
  fun a b _ ↦ propDec4N_bool a b = true

private lemma propDec4N_isMatchingClass : IsMatchingClass propDec4N where
  iso_le := fun a b f hf ↦ by
    rw [MorphismProperty.isomorphisms.iff] at hf
    have heq := (by decide : ∀ x y, propDec4Le x y = true → propDec4Le y x = true → x = y)
      a b f.down (inv f).down
    subst heq; simp [propDec4N, propDec4N_bool]
  comp := ⟨fun {a b c} _ _ hf hg ↦ (by decide : ∀ x y z,
    propDec4N_bool x y = true → propDec4N_bool y z = true → propDec4N_bool x z = true) a b c hf hg⟩
  decomp := ⟨fun {a b c} f g hg hfg ↦ (by decide : ∀ x y z, propDec4Le x y = true →
    propDec4N_bool y z = true → propDec4N_bool x z = true → propDec4N_bool x y = true)
    a b c f.down hg hfg⟩
  pullback := ⟨fun {b c a d} f g h k hpb hk ↦ (by decide : ∀ a' b' c' d',
    propDec4IsPb a' b' c' d' = true → propDec4N_bool c' d' = true → propDec4N_bool a' b' = true)
    a b c d (propDec4_isPullback_iff.mp hpb.flip) hk⟩
  pushout := ⟨fun {a c b d} f g h k hpo hg ↦ (by decide : ∀ a' c' b' d',
    propDec4IsPo a' c' b' d' = true → propDec4N_bool a' c' = true → propDec4N_bool b' d' = true)
    a c b d (propDec4_isPushout_iff.mp hpo.flip) hg⟩

private lemma propDec4_npread_xy : npreadhesiveMorphisms propDec4N (propDec4Hom 6 7) := by
  rw [mem_npreadhesiveMorphisms_iff]
  intro c n hn
  rcases (by decide : ∀ x, propDec4N_bool 6 x = true → x = 6 ∨ x = 9) c hn with rfl | rfl
  · exact ⟨(7 : PropDec4Obj), propDec4Hom 6 7, 𝟙 (7 : PropDec4Obj),
      propDec4_isPushout_iff.mpr (by decide),
      propDec4_isStablePushout_of_bool _ (by decide), propDec4_isPullback_iff.mpr (by decide)⟩
  · exact ⟨(10 : PropDec4Obj), propDec4Hom 9 10, propDec4Hom 7 10,
      propDec4_isPushout_iff.mpr (by decide),
      propDec4_isStablePushout_of_bool _ (by decide), propDec4_isPullback_iff.mpr (by decide)⟩

private lemma propDec4_npread_yz : npreadhesiveMorphisms propDec4N (propDec4Hom 7 8) := by
  rw [mem_npreadhesiveMorphisms_iff]
  intro c n hn
  rcases (by decide : ∀ x, propDec4N_bool 7 x = true → x = 7 ∨ x = 10) c hn with rfl | rfl
  · exact ⟨(8 : PropDec4Obj), propDec4Hom 7 8, 𝟙 (8 : PropDec4Obj),
      propDec4_isPushout_iff.mpr (by decide),
      propDec4_isStablePushout_of_bool _ (by decide), propDec4_isPullback_iff.mpr (by decide)⟩
  · exact ⟨(11 : PropDec4Obj), propDec4Hom 10 11, propDec4Hom 8 11,
      propDec4_isPushout_iff.mpr (by decide),
      propDec4_isStablePushout_of_bool _ (by decide), propDec4_isPullback_iff.mpr (by decide)⟩

private lemma propDec4_not_npread_xz : ¬ npreadhesiveMorphisms propDec4N (propDec4Hom 6 8) := by
  rw [mem_npreadhesiveMorphisms_iff]
  intro h
  obtain ⟨w0, p0, q0, H, hS, _⟩ :=
    h (propDec4Hom 6 9) (by change propDec4N_bool 6 9 = true; decide)
  have hw0 := (by decide : ∀ w, propDec4IsPo 6 9 8 w = true → w = 11) w0
    (propDec4_isPushout_iff.mp H)
  subst hw0
  have htop := (isStablePushout_iff H).mp hS
    (propDec4Hom 0 2) (propDec4Hom 0 1) (propDec4Hom 2 4) (propDec4Hom 1 4)
    (propDec4Hom 0 6) (propDec4Hom 2 9) (propDec4Hom 1 8) (propDec4Hom 4 11)
    (propDec4_isPullback_iff.mpr (by decide)) (propDec4_isPullback_iff.mpr (by decide))
    (propDec4_isPullback_iff.mpr (by decide)) (propDec4_isPullback_iff.mpr (by decide))
    ⟨propDec4Hom_eq _ _⟩
  exact Bool.false_ne_true
    ((by decide : propDec4IsPo 0 2 1 4 = false).symm.trans (propDec4_isPushout_iff.mp htop))

/-- Counterexample showing that Proposition `prop:dec(4)` (`main.tex:692`) fails without
pullback-existence hypotheses on the ambient category. -/
theorem not_isStableUnderComposition_npreadhesiveMorphisms :
    ∃ (C : Type) (_ : Category.{0} C) (N : MorphismProperty C),
      IsMatchingClass N ∧ ¬ (npreadhesiveMorphisms N).IsStableUnderComposition :=
  ⟨PropDec4Obj, instCategoryPropDec4Obj, propDec4N, propDec4N_isMatchingClass, fun hcomp ↦
    propDec4_not_npread_xz (hcomp.comp_mem (propDec4Hom 6 7) (propDec4Hom 7 8)
      propDec4_npread_xy propDec4_npread_yz)⟩

end PropDec4Counterexample

/-! ### 4b. Finite Counterexample to `prop:dec(6)` With Only `N`-Adhesive Pullbacks -/

section PropDec6Counterexample

private abbrev PropDec6Obj : Type := Fin 15

private def propDec6Mask (a : PropDec6Obj) : Nat :=
  match a.1 with
  | 0 => 1 | 1 => 3 | 2 => 4101 | 3 => 4104 | 4 => 4127 | 5 => 4103 | 6 => 65 | 7 => 193
  | 8 => 451 | 9 => 4677 | 10 => 5837 | 11 => 16383 | 12 => 4096 | 13 => 12296 | _ => 20488

private def propDec6Le (a b : PropDec6Obj) : Bool :=
  (propDec6Mask a &&& propDec6Mask b) == propDec6Mask a

private local instance instCategoryPropDec6Obj : Category.{0} PropDec6Obj where
  Hom a b := PLift (propDec6Le a b = true)
  id a := PLift.up ((by decide : ∀ x, propDec6Le x x = true) a)
  comp {a b c} f g := PLift.up ((by decide : ∀ x y z,
    propDec6Le x y = true → propDec6Le y z = true → propDec6Le x z = true) a b c f.down g.down)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private abbrev propDec6Hom (a b : PropDec6Obj) (h : propDec6Le a b = true := by decide) : a ⟶ b :=
  PLift.up h

private lemma propDec6Hom_eq {a b : PropDec6Obj} (f g : a ⟶ b) : f = g := by
  cases f; cases g; rfl

private def propDec6All : List PropDec6Obj := List.finRange 15

private def propDec6IsPb (a b c d : PropDec6Obj) : Bool :=
  propDec6Le a b && propDec6Le a c && propDec6Le b d && propDec6Le c d &&
    propDec6All.all fun t ↦ !(propDec6Le t b && propDec6Le t c) || propDec6Le t a

private def propDec6IsPo (a b c d : PropDec6Obj) : Bool :=
  propDec6Le a b && propDec6Le a c && propDec6Le b d && propDec6Le c d &&
    propDec6All.all fun t ↦ !(propDec6Le b t && propDec6Le c t) || propDec6Le d t

private def propDec6IsStablePo (a b c d : PropDec6Obj) : Bool :=
  propDec6IsPo a b c d &&
    (propDec6All.filter (propDec6Le · d)).all fun dp ↦
      (propDec6All.filter (fun bp ↦ propDec6Le bp b && propDec6Le bp dp)).all fun bp ↦
        (propDec6All.filter (fun cp ↦ propDec6Le cp c && propDec6Le cp dp)).all fun cp ↦
          (propDec6All.filter (fun ap ↦
              propDec6Le ap a && propDec6Le ap bp && propDec6Le ap cp)).all fun ap ↦
            !(propDec6IsPb ap bp a b && propDec6IsPb ap cp a c &&
              propDec6IsPb bp dp b d && propDec6IsPb cp dp c d) || propDec6IsPo ap bp cp dp

private lemma propDec6_isPullback_iff {a b c d : PropDec6Obj} {f : a ⟶ b} {g : a ⟶ c}
    {h : b ⟶ d} {k : c ⟶ d} :
    IsPullback f g h k ↔ propDec6IsPb a b c d = true := by
  simp only [propDec6IsPb, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false]
  refine ⟨fun hpb ↦ ⟨⟨⟨⟨f.down, g.down⟩, h.down⟩, k.down⟩, fun t _ ↦ ?_⟩,
    fun hpb ↦ IsPullback.of_isLimit (c := PullbackCone.mk f g (propDec6Hom_eq _ _))
      (PullbackCone.IsLimit.mk _ (fun s ↦ PLift.up ?_) (fun _ ↦ propDec6Hom_eq _ _)
        (fun _ ↦ propDec6Hom_eq _ _) (fun _ _ _ _ ↦ propDec6Hom_eq _ _))⟩
  · cases htb : propDec6Le t b <;> cases htc : propDec6Le t c
    exacts [Or.inl (Or.inl rfl), Or.inl (Or.inl rfl), Or.inl (Or.inr rfl),
      Or.inr (hpb.lift ⟨htb⟩ ⟨htc⟩ (propDec6Hom_eq _ _)).down]
  · rcases hpb.2 s.pt (List.mem_finRange s.pt) with (htb | htc) | hta
    exacts [(Bool.false_ne_true (htb.symm.trans s.fst.down)).elim,
      (Bool.false_ne_true (htc.symm.trans s.snd.down)).elim, hta]

private lemma propDec6_isPushout_iff {a b c d : PropDec6Obj} {f : a ⟶ b} {g : a ⟶ c}
    {h : b ⟶ d} {k : c ⟶ d} :
    IsPushout f g h k ↔ propDec6IsPo a b c d = true := by
  simp only [propDec6IsPo, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false]
  refine ⟨fun hpo ↦ ⟨⟨⟨⟨f.down, g.down⟩, h.down⟩, k.down⟩, fun t _ ↦ ?_⟩,
    fun hpo ↦ IsPushout.of_isColimit (c := PushoutCocone.mk h k (propDec6Hom_eq _ _))
      (PushoutCocone.IsColimit.mk _ (fun s ↦ PLift.up ?_) (fun _ ↦ propDec6Hom_eq _ _)
        (fun _ ↦ propDec6Hom_eq _ _) (fun _ _ _ _ ↦ propDec6Hom_eq _ _))⟩
  · cases hbt : propDec6Le b t <;> cases hct : propDec6Le c t
    exacts [Or.inl (Or.inl rfl), Or.inl (Or.inl rfl), Or.inl (Or.inr rfl),
      Or.inr (hpo.desc ⟨hbt⟩ ⟨hct⟩ (propDec6Hom_eq _ _)).down]
  · rcases hpo.2 s.pt (List.mem_finRange s.pt) with (hbt | hct) | hdt
    exacts [(Bool.false_ne_true (hbt.symm.trans s.inl.down)).elim,
      (Bool.false_ne_true (hct.symm.trans s.inr.down)).elim, hdt]

private lemma propDec6_isStablePushout_of_bool {a b c d : PropDec6Obj} {f : a ⟶ b} {g : a ⟶ c}
    {h : b ⟶ d} {k : c ⟶ d} (H : IsPushout f g h k)
    (hS : propDec6IsStablePo a b c d = true) : IsStablePushout H := by
  simp only [propDec6IsStablePo, Bool.and_eq_true, List.all_eq_true, List.mem_filter,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false] at hS
  rw [isStablePushout_iff]
  intro ap bp cp dp f' g' h' k' ha hb hc hd hpb1 hpb2 hpb3 hpb4 _
  rw [propDec6_isPushout_iff]
  rcases hS.2 dp ⟨List.mem_finRange _, hd.down⟩ bp ⟨List.mem_finRange _, hb.down, h'.down⟩
      cp ⟨List.mem_finRange _, hc.down, k'.down⟩
      ap ⟨List.mem_finRange _, ⟨ha.down, f'.down⟩, g'.down⟩ with
    ((((hbad | hbad) | hbad) | hbad) | hgood)
  exacts [(Bool.false_ne_true (hbad.symm.trans (propDec6_isPullback_iff.mp hpb1))).elim,
    (Bool.false_ne_true (hbad.symm.trans (propDec6_isPullback_iff.mp hpb2))).elim,
    (Bool.false_ne_true (hbad.symm.trans (propDec6_isPullback_iff.mp hpb3))).elim,
    (Bool.false_ne_true (hbad.symm.trans (propDec6_isPullback_iff.mp hpb4))).elim, hgood]

private def propDec6N_bool (a b : PropDec6Obj) : Bool :=
  a == b || (a == 6 && b == 9) || (a == 7 && b == 10) || (a == 8 && b == 11) ||
    (a == 3 && b == 14) || (a == 0 && b == 2) || (a == 1 && b == 4) || (a == 1 && b == 5) ||
    (a == 5 && b == 4) || (a == 12 && b == 3) || (a == 9 && b == 10) || (a == 6 && b == 7) ||
    (a == 6 && b == 10) || (a == 12 && b == 14)

private def propDec6N : MorphismProperty PropDec6Obj :=
  fun a b _ ↦ propDec6N_bool a b = true

private lemma propDec6N_isMatchingClass : IsMatchingClass propDec6N where
  iso_le := fun a b f hf ↦ by
    rw [MorphismProperty.isomorphisms.iff] at hf
    have heq := (by decide : ∀ x y, propDec6Le x y = true → propDec6Le y x = true → x = y)
      a b f.down (inv f).down
    subst heq; simp [propDec6N, propDec6N_bool]
  comp := ⟨fun {a b c} _ _ hf hg ↦ (by decide : ∀ x y z,
    propDec6N_bool x y = true → propDec6N_bool y z = true → propDec6N_bool x z = true) a b c hf hg⟩
  decomp := ⟨fun {a b c} f g hg hfg ↦ (by decide : ∀ x y z, propDec6Le x y = true →
    propDec6N_bool y z = true → propDec6N_bool x z = true → propDec6N_bool x y = true)
    a b c f.down hg hfg⟩
  pullback := ⟨fun {b c a d} f g h k hpb hk ↦ (by decide : ∀ c' d' a' b',
    propDec6N_bool c' d' = true → propDec6IsPb a' b' c' d' = true → propDec6N_bool a' b' = true)
    c d a b hk (propDec6_isPullback_iff.mp hpb.flip)⟩
  pushout := ⟨fun {a c b d} f g h k hpo hg ↦ by
    have hcases : a = c ∨ (a, c) ∈ ([(6, 9), (7, 10), (8, 11), (3, 14), (0, 2), (1, 4), (1, 5),
        (5, 4), (12, 3), (9, 10), (6, 7), (6, 10), (12, 14)] : List (PropDec6Obj × PropDec6Obj)) :=
      (by decide : ∀ x y, propDec6N_bool x y = true → x = y ∨
        (x, y) ∈ ([(6, 9), (7, 10), (8, 11), (3, 14), (0, 2), (1, 4), (1, 5), (5, 4), (12, 3),
          (9, 10), (6, 7), (6, 10), (12, 14)] : List (PropDec6Obj × PropDec6Obj))) a c hg
    rcases hcases with rfl | hmem
    · have hbd : b = d := (by decide : ∀ x y z, propDec6IsPo x x y z = true → y = z)
        a b d (propDec6_isPushout_iff.mp hpo.flip)
      subst hbd; simp [propDec6N, propDec6N_bool]
    · have hall : (([(6, 9), (7, 10), (8, 11), (3, 14), (0, 2), (1, 4), (1, 5), (5, 4), (12, 3),
          (9, 10), (6, 7), (6, 10), (12, 14)] : List (PropDec6Obj × PropDec6Obj)).all fun p ↦
          propDec6All.all fun b' ↦ propDec6All.all fun d' ↦
            propDec6N_bool b' d' || !propDec6IsPo p.1 p.2 b' d') = true := by decide
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hall
      rcases hall (a, c) hmem b (List.mem_finRange b) d (List.mem_finRange d) with hok | hno
      · exact hok
      · exact (Bool.false_ne_true (hno.symm.trans (propDec6_isPushout_iff.mp hpo.flip))).elim⟩

private def propDec6HasNPoPb (a b : PropDec6Obj) : Bool :=
  propDec6All.all fun c ↦ !propDec6N_bool a c ||
    propDec6All.any fun d ↦ propDec6IsPo a c b d && propDec6IsPb a c b d

private def propDec6WeakNAd (a b : PropDec6Obj) : Bool :=
  propDec6All.all fun ap ↦ propDec6All.all fun bp ↦
    !propDec6IsPb ap bp a b || propDec6HasNPoPb ap bp

private def propDec6HasPb (a d b : PropDec6Obj) : Bool :=
  propDec6All.any fun p ↦ propDec6IsPb p a d b

private lemma propDec6_hasNPoPb_of_npread {a b : PropDec6Obj} {f : a ⟶ b}
    (hf : npreadhesiveMorphisms propDec6N f) : propDec6HasNPoPb a b = true := by
  simp only [propDec6HasNPoPb, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true, Bool.and_eq_true]
  intro c _
  cases hnc : propDec6N_bool a c
  · exact Or.inl rfl
  · have hle : propDec6Le a c = true :=
      (by decide : ∀ x y, propDec6N_bool x y = true → propDec6Le x y = true) a c hnc
    obtain ⟨d, _, _, H, _, hpb⟩ := (mem_npreadhesiveMorphisms_iff.mp hf) ⟨hle⟩ hnc
    exact Or.inr ⟨d, List.mem_finRange d, propDec6_isPushout_iff.mp H,
      propDec6_isPullback_iff.mp hpb⟩

private lemma propDec6_weakNAd_of_nad {a b : PropDec6Obj} {f : a ⟶ b}
    (hf : nadhesiveMorphisms propDec6N f) : propDec6WeakNAd a b = true := by
  simp only [propDec6WeakNAd, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  intro ap _ bp _
  cases hpbB : propDec6IsPb ap bp a b
  · exact Or.inl rfl
  · have hle := (by decide : ∀ p q r s, propDec6IsPb p q r s = true →
      propDec6Le p q = true ∧ propDec6Le p r = true ∧ propDec6Le q s = true) ap bp a b hpbB
    have hpb : IsPullback (PLift.up hle.2.1 : ap ⟶ a) (PLift.up hle.1 : ap ⟶ bp)
        f (PLift.up hle.2.2 : bp ⟶ b) := (propDec6_isPullback_iff.mpr hpbB).flip
    exact Or.inr (propDec6_hasNPoPb_of_npread ((mem_nadhesiveMorphisms_iff.mp hf) _ _ _ hpb))

private lemma propDec6_hasPullback_of_nad {a b d : PropDec6Obj} (f : a ⟶ b) (g : d ⟶ b)
    (hf : nadhesiveMorphisms propDec6N f) : HasPullback f g := by
  have hhas : propDec6HasPb a d b = true := by
    cases h : propDec6HasPb a d b
    · exfalso
      have hfalse := (by decide : ∀ x y z, propDec6Le x y = true → propDec6Le z y = true →
        propDec6HasPb x z y = false → propDec6WeakNAd x y = false) a b d f.down g.down h
      exact Bool.false_ne_true (hfalse.symm.trans (propDec6_weakNAd_of_nad hf))
    · rfl
  simp only [propDec6HasPb, List.any_eq_true] at hhas
  obtain ⟨p, _, hpbB⟩ := hhas
  have hle := (by decide : ∀ p q r s, propDec6IsPb p q r s = true →
    propDec6Le p q = true ∧ propDec6Le p r = true) p a d b hpbB
  have hpb : IsPullback (PLift.up hle.1 : p ⟶ a) (PLift.up hle.2 : p ⟶ d) f g :=
    propDec6_isPullback_iff.mpr hpbB
  exact hpb.hasPullback

private lemma propDec6_npread_id (a : PropDec6Obj) :
    npreadhesiveMorphisms propDec6N (𝟙 a) :=
  nadhesiveMorphisms_le_npreadhesiveMorphisms propDec6N (𝟙 a)
    (isomorphisms_le_nadhesiveMorphisms propDec6N (𝟙 a) (by
      rw [MorphismProperty.isomorphisms.iff]; infer_instance))

private lemma propDec6_npread_from_zero (b d : PropDec6Obj)
    (h0b : propDec6Le 0 b = true := by decide) (h2d : propDec6Le 2 d = true := by decide)
    (hbd : propDec6Le b d = true := by decide) (hpo0 : propDec6IsPo 0 0 b b = true := by decide)
    (hS0 : propDec6IsStablePo 0 0 b b = true := by decide)
    (hpb0 : propDec6IsPb 0 0 b b = true := by decide)
    (hpo2 : propDec6IsPo 0 2 b d = true := by decide)
    (hS2 : propDec6IsStablePo 0 2 b d = true := by decide)
    (hpb2 : propDec6IsPb 0 2 b d = true := by decide) :
    npreadhesiveMorphisms propDec6N (propDec6Hom 0 b h0b) := by
  rw [mem_npreadhesiveMorphisms_iff]
  intro c n hn
  rcases (by decide : ∀ x, propDec6N_bool 0 x = true → x = 0 ∨ x = 2) c hn with rfl | rfl
  · exact ⟨b, propDec6Hom 0 b h0b, 𝟙 b, propDec6_isPushout_iff.mpr hpo0,
      propDec6_isStablePushout_of_bool _ hS0, propDec6_isPullback_iff.mpr hpb0⟩
  · exact ⟨d, propDec6Hom 2 d h2d, propDec6Hom b d hbd, propDec6_isPushout_iff.mpr hpo2,
      propDec6_isStablePushout_of_bool _ hS2, propDec6_isPullback_iff.mpr hpb2⟩

private lemma propDec6_npread_78 : npreadhesiveMorphisms propDec6N (propDec6Hom 7 8) := by
  rw [mem_npreadhesiveMorphisms_iff]
  intro c n hn
  rcases (by decide : ∀ x, propDec6N_bool 7 x = true → x = 7 ∨ x = 10) c hn with rfl | rfl
  · exact ⟨(8 : PropDec6Obj), propDec6Hom 7 8, 𝟙 (8 : PropDec6Obj),
      propDec6_isPushout_iff.mpr (by decide),
      propDec6_isStablePushout_of_bool _ (by decide), propDec6_isPullback_iff.mpr (by decide)⟩
  · exact ⟨(11 : PropDec6Obj), propDec6Hom 10 11, propDec6Hom 8 11,
      propDec6_isPushout_iff.mpr (by decide),
      propDec6_isStablePushout_of_bool _ (by decide), propDec6_isPullback_iff.mpr (by decide)⟩

private lemma propDec6_nad_07 : nadhesiveMorphisms propDec6N (propDec6Hom 0 7) := by
  rw [mem_nadhesiveMorphisms_iff]
  intro ap bp _ m' _ hpb
  rcases (by decide : ∀ x y, propDec6IsPb x y 0 7 = true →
      (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 6) ∨ (x = 0 ∧ y = 7))
      ap bp (propDec6_isPullback_iff.mp hpb.flip) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [propDec6Hom_eq m' (𝟙 (0 : PropDec6Obj))]; exact propDec6_npread_id 0
  · rw [propDec6Hom_eq m' (propDec6Hom 0 6)]; exact propDec6_npread_from_zero 6 9
  · rw [propDec6Hom_eq m' (propDec6Hom 0 7)]; exact propDec6_npread_from_zero 7 10

private lemma propDec6_nad_78 : nadhesiveMorphisms propDec6N (propDec6Hom 7 8) := by
  rw [mem_nadhesiveMorphisms_iff]
  intro ap bp _ m' _ hpb
  rcases (by decide : ∀ x y, propDec6IsPb x y 7 8 = true →
      (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 6 ∧ y = 6) ∨ (x = 7 ∧ y = 7) ∨ (x = 7 ∧ y = 8))
      ap bp (propDec6_isPullback_iff.mp hpb.flip) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [propDec6Hom_eq m' (𝟙 (0 : PropDec6Obj))]; exact propDec6_npread_id 0
  · rw [propDec6Hom_eq m' (propDec6Hom 0 1)]; exact propDec6_npread_from_zero 1 5
  · rw [propDec6Hom_eq m' (𝟙 (6 : PropDec6Obj))]; exact propDec6_npread_id 6
  · rw [propDec6Hom_eq m' (𝟙 (7 : PropDec6Obj))]; exact propDec6_npread_id 7
  · rw [propDec6Hom_eq m' (propDec6Hom 7 8)]; exact propDec6_npread_78

private lemma propDec6_not_nad_08 : ¬ nadhesiveMorphisms propDec6N (propDec6Hom 0 8) := by
  intro h
  have hnp := mem_npreadhesiveMorphisms_iff.mp
    (nadhesiveMorphisms_le_npreadhesiveMorphisms propDec6N (propDec6Hom 0 8) h)
  obtain ⟨w0, p0, q0, H, hS, _⟩ :=
    hnp (propDec6Hom 0 2) (by change propDec6N_bool 0 2 = true; decide)
  have hw0 := (by decide : ∀ w, propDec6IsPo 0 2 8 w = true → w = 11) w0
    (propDec6_isPushout_iff.mp H)
  subst hw0
  have htop := (isStablePushout_iff H).mp hS
    (propDec6Hom 0 2) (propDec6Hom 0 1) (propDec6Hom 2 4) (propDec6Hom 1 4)
    (propDec6Hom 0 0) (propDec6Hom 2 2) (propDec6Hom 1 8) (propDec6Hom 4 11)
    (propDec6_isPullback_iff.mpr (by decide)) (propDec6_isPullback_iff.mpr (by decide))
    (propDec6_isPullback_iff.mpr (by decide)) (propDec6_isPullback_iff.mpr (by decide))
    ⟨propDec6Hom_eq _ _⟩
  exact Bool.false_ne_true
    ((by decide : propDec6IsPo 0 2 1 4 = false).symm.trans (propDec6_isPushout_iff.mp htop))

/-- Counterexample showing that Proposition `prop:dec(6)` (`main.tex:694`) fails when pullbacks
are only assumed along `N`-adhesive morphisms (without pullback existence along pushouts of
`N`-adhesive morphisms along `N`). -/
theorem not_isStableUnderComposition_nadhesiveMorphisms_of_pullbacks :
    ∃ (C : Type) (_ : Category.{0} C) (N : MorphismProperty C),
      IsMatchingClass N ∧
      (∀ ⦃A B D : C⦄ (a : A ⟶ B) (g : D ⟶ B),
        nadhesiveMorphisms N a → HasPullback a g) ∧
      ¬ (nadhesiveMorphisms N).IsStableUnderComposition :=
  ⟨PropDec6Obj, instCategoryPropDec6Obj, propDec6N, propDec6N_isMatchingClass,
    fun _ _ _ a g ha ↦ propDec6_hasPullback_of_nad a g ha, fun hcomp ↦
      propDec6_not_nad_08 (hcomp.comp_mem (propDec6Hom 0 7) (propDec6Hom 7 8)
        propDec6_nad_07 propDec6_nad_78)⟩

end PropDec6Counterexample

/-! ### 5. Corollaries `cor:rega`, `cor:stru` and Lemma `lem:adpush` -/

section CorollariesAndPushoutLemma

variable {C : Type u} [Category.{v} C]

private lemma isStablePushout_and_isPullback_of_nadhesive {N : MorphismProperty C}
    {X Y Z W : C} {n : X ⟶ Z} {m₁ : X ⟶ Y} {m₂ : Z ⟶ W} {g : Y ⟶ W}
    (H : IsPushout n m₁ m₂ g) (hn : N n) (hm₁ : nadhesiveMorphisms N m₁) :
    IsStablePushout H ∧ IsPullback n m₁ m₂ g := by
  obtain ⟨W₀, m₂₀, g₀, H₀, hS₀, hpb₀⟩ :=
    (mem_npreadhesiveMorphisms_iff.mp (nadhesiveMorphisms_le_npreadhesiveMorphisms N m₁ hm₁)) n hn
  exact ⟨isStablePushout_of_isPushout hS₀ H, isPullback_of_isPushout_isPullback H₀ H hpb₀⟩

/-- The maximal morphism property `⊤` is a matching class on any category. -/
theorem isMatchingClass_top : IsMatchingClass (⊤ : MorphismProperty C) where
  iso_le _ _ _ _ := trivial
  comp := ⟨fun _ _ _ _ ↦ trivial⟩
  decomp := ⟨fun _ _ _ _ ↦ trivial⟩
  pullback := ⟨fun _ _ ↦ trivial⟩
  pushout := ⟨fun _ _ ↦ trivial⟩

/-- Corollary `cor:rega`: every adhesive morphism (`adhesiveMorphisms C`) is a regular mono. -/
theorem adhesiveMorphisms_le_regularMono :
    adhesiveMorphisms C ≤ MorphismProperty.regularMono C := fun _ _ m hm ↦
  regularMono_of_mem_of_npreadhesiveMorphisms trivial
    (nadhesiveMorphisms_le_npreadhesiveMorphisms ⊤ m (mem_adhesiveMorphisms_iff.mp hm))

/-- Every adhesive morphism (`adhesiveMorphisms C`) is a monomorphism (`cor:rega`). -/
theorem adhesiveMorphisms_le_monomorphisms :
    adhesiveMorphisms C ≤ MorphismProperty.monomorphisms C := by
  intro _ _ m hm
  have _ : IsRegularMono m := adhesiveMorphisms_le_regularMono m hm
  exact (MorphismProperty.monomorphisms.iff m).mpr inferInstance

/-- Corollary `cor:stru(1)`: in a category with pullbacks, `nadhesiveMorphisms N ⊓ monomorphisms C`
is a stable system of monomorphisms. -/
theorem isStableSystemOfMonos_nadhesive_inf_mono [HasPullbacks C] {N : MorphismProperty C}
    (hN : IsMatchingClass N) :
    IsStableSystemOfMonos (nadhesiveMorphisms N ⊓ MorphismProperty.monomorphisms C) where
  mono_le := inf_le_right
  iso_le := fun _ _ f hf ↦ by
    have _ : IsIso f := (MorphismProperty.isomorphisms.iff f).mp hf
    exact ⟨isomorphisms_le_nadhesiveMorphisms N f hf,
      (MorphismProperty.monomorphisms.iff f).mpr inferInstance⟩
  comp := ⟨fun {_ _ _} f g hf hg ↦ by
    have _ : Mono f := (MorphismProperty.monomorphisms.iff f).mp hf.2
    have _ : Mono g := (MorphismProperty.monomorphisms.iff g).mp hg.2
    exact ⟨(nadhesiveMorphisms_isStableUnderComposition hN).comp_mem f g hf.1 hg.1,
      (MorphismProperty.monomorphisms.iff (f ≫ g)).mpr (mono_comp f g)⟩⟩
  pullback := ⟨fun {_ _ _ _ _ _ _ _} hpb hg ↦
    ⟨(nadhesiveMorphisms_isStableUnderBaseChange N).of_isPullback hpb hg.1,
      (inferInstance : (MorphismProperty.monomorphisms C).IsStableUnderBaseChange).of_isPullback
        hpb hg.2⟩⟩

/-- Corollary `cor:stru(2)`: if `nadhesiveMorphisms N ⊓ monomorphisms C` is stable under pushouts,
then `(nadhesiveMorphisms N ⊓ monomorphisms C, N)` is a preadhesive structure. -/
theorem isPreadhesiveStructure_nadhesive_inf_mono [HasPullbacks C] {N : MorphismProperty C}
    (hN : IsMatchingClass N)
    (hpo : (nadhesiveMorphisms N ⊓ MorphismProperty.monomorphisms C).IsStableUnderCobaseChange) :
    IsPreadhesiveStructure (nadhesiveMorphisms N ⊓ MorphismProperty.monomorphisms C) N := by
  have hS := isStableSystemOfMonos_nadhesive_inf_mono hN
  refine ⟨hS.mono_le, hS.iso_le, hN.iso_le, hS.comp, hN.comp, ⟨fun {_ _ _} f g hg hfg ↦ ?_⟩,
    hN.decomp, ⟨fun {_ _ _} f g hg hfg ↦ ?_⟩, hS.pullback, hpo, hN.pullback, hN.pushout⟩
  · have _ : Mono g := (MorphismProperty.monomorphisms.iff g).mp (hS.mono_le g hg)
    exact hS.pullback.of_isPullback (isPullback_of_mono_comp f g).flip hfg
  · have _ : Mono g := (MorphismProperty.monomorphisms.iff g).mp (hS.mono_le g hg)
    exact hN.pullback.of_isPullback (isPullback_of_mono_comp f g).flip hfg

/-- Lemma `lem:adpush(1)`: in a category with pullbacks, the pushout of an `N`-adhesive mono
along a morphism in `N` is again a monomorphism. -/
theorem mono_of_isPushout_nadhesive [HasPullbacks C] {N : MorphismProperty C}
    {X Y Z W : C} {n : X ⟶ Z} {m₁ : X ⟶ Y} {m₂ : Z ⟶ W} {g : Y ⟶ W}
    (H : IsPushout n m₁ m₂ g) (hn : N n) (hm₁_mono : Mono m₁)
    (hm₁ : nadhesiveMorphisms N m₁) :
    Mono m₂ := by
  obtain ⟨hS, hpbH⟩ := isStablePushout_and_isPullback_of_nadhesive H hn hm₁
  let p := pullback.fst m₂ m₂
  let q := pullback.snd m₂ m₂
  have hpb_pq : IsPullback p q m₂ m₂ := IsPullback.of_hasPullback m₂ m₂
  let h : X ⟶ pullback m₂ m₂ := pullback.lift n n rfl
  have hh_p : h ≫ p = n := pullback.lift_fst _ _ _
  have hh_q : h ≫ q = n := pullback.lift_snd _ _ _
  have hleft_pb : IsPullback (𝟙 X) (𝟙 X) m₁ m₁ := by
    simpa using isPullback_of_mono_comp (𝟙 X) m₁
  have hback_pb : IsPullback h (𝟙 X) q n :=
    (isPullback_paste_horiz_iff ⟨by rw [hh_q, Category.id_comp]⟩ hpb_pq).mp (by
      rw [hh_p, H.w]; simpa using hleft_pb.paste_horiz hpbH)
  have htop_po := (isStablePushout_iff H).mp hS h (𝟙 X) p n (𝟙 X) q m₁ m₂
    hback_pb hleft_pb hpb_pq hpbH ⟨by rw [hh_p, Category.id_comp]⟩
  have _ : IsIso p := htop_po.isIso_inl_of_isIso
  let δ : Z ⟶ pullback m₂ m₂ := pullback.lift (𝟙 Z) (𝟙 Z) rfl
  have hpδ : p ≫ δ = 𝟙 (pullback m₂ m₂) := by
    rw [← cancel_mono p, Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
  have hpq : p = q := by
    calc p = p ≫ (δ ≫ q) := by rw [pullback.lift_snd, Category.comp_id]
      _ = q := by rw [← Category.assoc, hpδ, Category.id_comp]
  exact ⟨fun a b hab ↦ (pullback.lift_fst a b hab).symm.trans
    ((congrArg (pullback.lift a b hab ≫ ·) hpq).trans (pullback.lift_snd a b hab))⟩

/-- Lemma `lem:adpush(2)`: in a category with pullbacks, the pushout of an `N`-adhesive mono
along a morphism in `N` is `N`-preadhesive. -/
theorem npreadhesiveMorphisms_of_isPushout_nadhesive [HasPullbacks C] {N : MorphismProperty C}
    (hN : IsMatchingClass N) {X Y Z W : C} {n : X ⟶ Z} {m₁ : X ⟶ Y} {m₂ : Z ⟶ W} {g : Y ⟶ W}
    (H : IsPushout n m₁ m₂ g) (hn : N n) (hm₁_mono : Mono m₁)
    (hm₁ : nadhesiveMorphisms N m₁) :
    npreadhesiveMorphisms N m₂ := by
  obtain ⟨hS, hpbH⟩ := isStablePushout_and_isPullback_of_nadhesive H hn hm₁
  have _ : Mono m₂ := mono_of_isPushout_nadhesive H hn hm₁_mono hm₁
  have hm₁_np := mem_npreadhesiveMorphisms_iff.mp
    (nadhesiveMorphisms_le_npreadhesiveMorphisms N m₁ hm₁)
  rw [mem_npreadhesiveMorphisms_iff]
  intro Q k hk
  have hnk : N (n ≫ k) := hN.comp.comp_mem n k hn hk
  obtain ⟨S, f, t, H_outer, hS_outer, hpb_outer⟩ := hm₁_np (n ≫ k) hnk
  let s : W ⟶ S := H.desc (k ≫ f) t (by rw [← Category.assoc, H_outer.w])
  have hs_m₂ : m₂ ≫ s = k ≫ f := H.inl_desc _ _ _
  have hs_g : g ≫ s = t := H.inr_desc _ _ _
  have H_R : IsPushout k m₂ f s :=
    (isPushout_paste_horiz_iff H ⟨hs_m₂.symm⟩).mp (by simpa [hs_g] using H_outer)
  have hS_R : IsStablePushout H_R :=
    (isStablePushout_paste_horiz_iff hS H_R).mp (by simpa [hs_g] using hS_outer)
  have _ : Mono f := mono_of_isPushout_nadhesive H_outer hnk hm₁_mono hm₁
  have hpb_rect₂ : IsPullback (𝟙 Z ≫ k) (𝟙 Z) f (m₂ ≫ s) := by
    rw [Category.id_comp, hs_m₂]; exact isPullback_of_mono_comp k f
  have hpb_L₂ : IsPullback (𝟙 Z) (𝟙 Z) m₂ m₂ := by
    simpa using isPullback_of_mono_comp (𝟙 Z) m₂
  exact ⟨S, f, s, H_R, hS_R, isPullback_right_of_isStablePushout hS ⟨hs_m₂.symm⟩ hpbH
    (by simpa [hs_g] using hpb_outer) hpb_L₂ hpb_rect₂⟩

/-- Lemma `lem:adpush(3)`: in a category with pullbacks, the pushout of an `N`-adhesive mono
along a morphism in `N` is `N`-adhesive. -/
theorem nadhesiveMorphisms_of_isPushout_nadhesive [HasPullbacks C] {N : MorphismProperty C}
    (hN : IsMatchingClass N) {X Y Z W : C} {n : X ⟶ Z} {m₁ : X ⟶ Y} {m₂ : Z ⟶ W} {g : Y ⟶ W}
    (H : IsPushout n m₁ m₂ g) (hn : N n) (hm₁_mono : Mono m₁)
    (hm₁ : nadhesiveMorphisms N m₁) :
    nadhesiveMorphisms N m₂ := by
  obtain ⟨hS, _⟩ := isStablePushout_and_isPullback_of_nadhesive H hn hm₁
  rw [mem_nadhesiveMorphisms_iff]
  intro Z' W' z m₂' w hpb_R
  have hpb_F := (IsPullback.of_hasPullback g w).flip
  have hpb_B := (IsPullback.of_hasPullback n z).flip
  obtain ⟨m₁', ⟨hm₁'_1, hm₁'_2⟩, _⟩ :=
    existsUnique_cube_pullback_lift H.toCommSq hpb_B.toCommSq hpb_R.flip.toCommSq hpb_F
  have hpb_L :=
    isPullback_left_of_cube H.toCommSq ⟨hm₁'_1.symm⟩ ⟨hm₁'_2⟩ hpb_F hpb_R.flip hpb_B
  have hpo_top := (isStablePushout_iff H).mp hS _ m₁' m₂' _ _ z _ w
    hpb_B hpb_L hpb_R.flip hpb_F ⟨hm₁'_1.symm⟩
  have hn' : N (pullback.snd n z) := hN.pullback.of_isPullback hpb_B.flip hn
  have hm₁'_mono : Mono m₁' := (MorphismProperty.monomorphisms.iff m₁').mp
    ((inferInstance : (MorphismProperty.monomorphisms C).IsStableUnderBaseChange).of_isPullback
      hpb_L.flip ((MorphismProperty.monomorphisms.iff m₁).mpr hm₁_mono))
  have hm₁'_ad := (nadhesiveMorphisms_isStableUnderBaseChange N).of_isPullback hpb_L.flip hm₁
  exact npreadhesiveMorphisms_of_isPushout_nadhesive hN hpo_top hn' hm₁'_mono hm₁'_ad

/-- Corollary `cor:pads`: in any category with pullbacks, `(adhesiveMorphisms C, ⊤)` is a
preadhesive structure. -/
theorem isPreadhesiveStructure_adhesiveMorphisms [HasPullbacks C] :
    IsPreadhesiveStructure (adhesiveMorphisms C) ⊤ := by
  have h_eq : adhesiveMorphisms C ⊓ MorphismProperty.monomorphisms C = adhesiveMorphisms C :=
    inf_of_le_left adhesiveMorphisms_le_monomorphisms
  have hpo : (nadhesiveMorphisms ⊤ ⊓ MorphismProperty.monomorphisms C).IsStableUnderCobaseChange :=
    { of_isPushout := fun {A A' B B' m₁ n g m₂} H hm₁ ↦ by
        rw [← adhesiveMorphisms_def C, h_eq] at hm₁ ⊢
        have hm₁_mono := (MorphismProperty.monomorphisms.iff m₁).mp
          (adhesiveMorphisms_le_monomorphisms m₁ hm₁)
        rw [mem_adhesiveMorphisms_iff] at hm₁ ⊢
        exact nadhesiveMorphisms_of_isPushout_nadhesive isMatchingClass_top H trivial hm₁_mono
          hm₁ }
  have hP := isPreadhesiveStructure_nadhesive_inf_mono isMatchingClass_top hpo
  rwa [← adhesiveMorphisms_def C, h_eq] at hP

end CorollariesAndPushoutLemma

/-! ### 6. Joins via Pushouts over Pullbacks (`prop:uni`) -/

section Unions

variable {C : Type u} [Category.{v} C]

private lemma isPullback_leg_of_isStablePushout_pullback [HasPullbacks C]
    {X M₀ N₀ P U : C} {m : M₀ ⟶ X} {n : N₀ ⟶ X}
    {p₁ : P ⟶ M₀} {p₂ : P ⟶ N₀} {u₁ : N₀ ⟶ U} {u₂ : M₀ ⟶ U} {u : U ⟶ X}
    (hpb : IsPullback p₂ p₁ n m) (hpo : IsPushout p₂ p₁ u₁ u₂) (hS : IsStablePushout hpo)
    (hu₁ : u₁ ≫ u = n) (hu₂ : u₂ ≫ u = m) [Mono p₁] [Mono n] :
    IsPullback (𝟙 N₀) u₁ n u := by
  let Q := pullback u n
  let q₂ := pullback.fst u n
  let q₁ := pullback.snd u n
  have hpbQ : IsPullback q₁ q₂ n u := (IsPullback.of_hasPullback u n).flip
  let f₁ : N₀ ⟶ Q := pullback.lift u₁ (𝟙 N₀) (by rw [hu₁, Category.id_comp])
  have hf₁_q₂ : f₁ ≫ q₂ = u₁ := pullback.lift_fst _ _ _
  have hf₁_q₁ : f₁ ≫ q₁ = 𝟙 N₀ := pullback.lift_snd _ _ _
  let f₂ : P ⟶ Q := pullback.lift (p₁ ≫ u₂) p₂ (by rw [Category.assoc, hu₂, ← hpb.w])
  have hf₂_q₂ : f₂ ≫ q₂ = p₁ ≫ u₂ := pullback.lift_fst _ _ _
  have hf₂_q₁ : f₂ ≫ q₁ = p₂ := pullback.lift_snd _ _ _
  have hpb_f₁ : IsPullback f₁ (𝟙 N₀) q₂ u₁ :=
    (isPullback_paste_horiz_iff ⟨by rw [hf₁_q₂, Category.id_comp]⟩ hpbQ).mp (by
      rw [hf₁_q₁, hu₁]; simpa using isPullback_of_mono_comp (𝟙 N₀) n)
  have hpb_f₂ : IsPullback f₂ p₁ q₂ u₂ :=
    (isPullback_paste_horiz_iff ⟨hf₂_q₂⟩ hpbQ).mp (by rw [hf₂_q₁, hu₂]; exact hpb)
  have hcomm_top : 𝟙 P ≫ f₂ = p₂ ≫ f₁ := hpbQ.hom_ext
    (by rw [Category.id_comp, hf₂_q₁, Category.assoc, hf₁_q₁, Category.comp_id])
    (by rw [Category.id_comp, hf₂_q₂, Category.assoc, hf₁_q₂, hpo.w])
  have hpo_top := (isStablePushout_iff hpo.flip).mp hS.flip (𝟙 P) p₂ f₂ f₁ (𝟙 P) p₁ (𝟙 N₀) q₂
    (by simpa using isPullback_of_mono_comp (𝟙 P) p₁) (IsPullback.of_vert_isIso ⟨by simp⟩)
    hpb_f₂ hpb_f₁ ⟨hcomm_top⟩
  have _ : IsIso f₁ := hpo_top.isIso_inr_of_isIso
  refine IsPullback.of_iso hpbQ (asIso f₁).symm (Iso.refl N₀) (Iso.refl U) (Iso.refl X)
    ?_ ?_ (by simp) (by simp)
  · dsimp; rw [Category.comp_id, Category.comp_id, ← cancel_epi f₁, hf₁_q₁, IsIso.hom_inv_id]
  · dsimp; rw [Category.comp_id, ← cancel_epi f₁, hf₁_q₂, IsIso.hom_inv_id_assoc]

/-- Proposition `prop:uni`: in a category with pullbacks and a matching class `N`, given an
`N`-adhesive mono `m : M₀ ⟶ X` and a mono `n : N₀ ⟶ X` in `N`, the canonical morphism `u : U ⟶ X`
from the pushout of their pullback `(p₂, p₁)` is a monomorphism and satisfies
`[u] = [m] ∨ [n]` in `(Subobject X, ≤)`. -/
theorem mono_and_isLUB_of_isPullback_isPushout [HasPullbacks C] {N : MorphismProperty C}
    (hN : IsMatchingClass N) {X M₀ N₀ P U : C} {m : M₀ ⟶ X} {n : N₀ ⟶ X}
    {p₁ : P ⟶ M₀} {p₂ : P ⟶ N₀} {u₁ : N₀ ⟶ U} {u₂ : M₀ ⟶ U} {u : U ⟶ X}
    (hpb : IsPullback p₂ p₁ n m) (hpo : IsPushout p₂ p₁ u₁ u₂)
    (hu₁ : u₁ ≫ u = n) (hu₂ : u₂ ≫ u = m)
    (hm_mono : Mono m) (hm : nadhesiveMorphisms N m) (hn_mono : Mono n) (hn : N n) :
    ∃ (_ : Mono u), IsLUB {Subobject.mk m, Subobject.mk n} (Subobject.mk u) := by
  have hp₁ : N p₁ := hN.pullback.of_isPullback hpb hn
  have hp₂_ad := (nadhesiveMorphisms_isStableUnderBaseChange N).of_isPullback hpb.flip hm
  obtain ⟨U₀, u₂₀, u₁₀, H₀, hS₀, _⟩ :=
    (mem_npreadhesiveMorphisms_iff.mp (nadhesiveMorphisms_le_npreadhesiveMorphisms N p₂ hp₂_ad))
      p₁ hp₁
  have hS : IsStablePushout hpo := isStablePushout_of_isPushout hS₀.flip hpo
  have _ : Mono p₁ := (MorphismProperty.monomorphisms.iff p₁).mp
    ((inferInstance : (MorphismProperty.monomorphisms C).IsStableUnderBaseChange).of_isPullback
      hpb ((MorphismProperty.monomorphisms.iff n).mpr hn_mono))
  have _ : Mono p₂ := (MorphismProperty.monomorphisms.iff p₂).mp
    ((inferInstance : (MorphismProperty.monomorphisms C).IsStableUnderBaseChange).of_isPullback
      hpb.flip ((MorphismProperty.monomorphisms.iff m).mpr hm_mono))
  have hpb_u₁ := isPullback_leg_of_isStablePushout_pullback hpb hpo hS hu₁ hu₂
  have hpb_u₂ := isPullback_leg_of_isStablePushout_pullback hpb.flip hpo.flip hS.flip hu₂ hu₁
  have hpb_uu : IsPullback (𝟙 U) (𝟙 U) u u := isPullback_right_of_isStablePushout hS ⟨rfl⟩
    (IsPullback.of_vert_isIso (fst := u₂) (snd := 𝟙 M₀) ⟨by simp⟩)
    (by simpa [hu₂] using hpb_u₂.flip)
    (IsPullback.of_vert_isIso (fst := u₁) (snd := 𝟙 N₀) ⟨by simp⟩)
    (by simpa [hu₁] using hpb_u₁.flip)
  have _ : Mono u := mono_of_isPullback_self_id hpb_uu
  refine ⟨inferInstance, fun S hS_mem ↦ ?_, fun S hS_ub ↦ ?_⟩
  · rcases hS_mem with rfl | rfl
    exacts [Subobject.mk_le_mk_of_comm u₂ hu₂, Subobject.mk_le_mk_of_comm u₁ hu₁]
  · let k₁ := Subobject.ofMkLE m S (hS_ub (by simp))
    let k₂ := Subobject.ofMkLE n S (hS_ub (by simp))
    have hk₁ : k₁ ≫ S.arrow = m := Subobject.ofMkLE_arrow _
    have hk₂ : k₂ ≫ S.arrow = n := Subobject.ofMkLE_arrow _
    let h := hpo.desc k₂ k₁ (by
      rw [← cancel_mono S.arrow, Category.assoc, Category.assoc, hk₂, hk₁, hpb.w])
    have huS : h ≫ S.arrow = u := hpo.hom_ext
      (by rw [← Category.assoc, hpo.inl_desc, hk₂, hu₁])
      (by rw [← Category.assoc, hpo.inr_desc, hk₁, hu₂])
    simpa [Subobject.mk_arrow] using Subobject.mk_le_mk_of_comm h huS

/-- Existence of the canonical pushout-over-pullback presentation for an `M, N`-union `[m] ∨ [n]`
when `M ≤ nadhesiveMorphisms N ⊓ monomorphisms C`. -/
theorem exists_isMNUnion_pushout [HasPullbacks C] {M N : MorphismProperty C}
    (hN : IsMatchingClass N) (hM_mono : M ≤ MorphismProperty.monomorphisms C)
    (hM_ad : M ≤ nadhesiveMorphisms N) {X M₀ N₀ : C} {m : M₀ ⟶ X} {n : N₀ ⟶ X}
    (hm : M m) (hnM : M n) (hnN : N n) :
    ∃ (U : C) (u₁ : N₀ ⟶ U) (u₂ : M₀ ⟶ U) (u : U ⟶ X) (_ : Mono u),
      IsPushout (pullback.snd m n) (pullback.fst m n) u₁ u₂ ∧
      u₁ ≫ u = n ∧ u₂ ≫ u = m ∧ IsMNUnion M N u := by
  have hm_mono := (MorphismProperty.monomorphisms.iff m).mp (hM_mono m hm)
  have hn_mono := (MorphismProperty.monomorphisms.iff n).mp (hM_mono n hnM)
  have hm_ad := hM_ad m hm
  let p₁ := pullback.fst m n
  let p₂ := pullback.snd m n
  have hpb : IsPullback p₂ p₁ n m := (IsPullback.of_hasPullback m n).flip
  have hp₁ : N p₁ := hN.pullback.of_isPullback hpb hnN
  have hp₂_np := mem_npreadhesiveMorphisms_iff.mp (nadhesiveMorphisms_le_npreadhesiveMorphisms N p₂
    ((nadhesiveMorphisms_isStableUnderBaseChange N).of_isPullback hpb.flip hm_ad))
  obtain ⟨U, u₂, u₁, H, _, _⟩ := hp₂_np p₁ hp₁
  let hpo := H.flip
  let u := hpo.desc n m hpb.w
  have hu₁ : u₁ ≫ u = n := hpo.inl_desc _ _ _
  have hu₂ : u₂ ≫ u = m := hpo.inr_desc _ _ _
  obtain ⟨hu_mono, hlub⟩ :=
    mono_and_isLUB_of_isPullback_isPushout hN hpb hpo hu₁ hu₂ hm_mono hm_ad hn_mono hnN
  exact ⟨U, u₁, u₂, u, hu_mono, hpo, hu₁, hu₂,
    isMNUnion_iff.mpr ⟨hu_mono, M₀, N₀, m, n, hm_mono, hn_mono, hm, hnM, hnN, hlub⟩⟩

end Unions

end Papers.arxiv_2401_12638
