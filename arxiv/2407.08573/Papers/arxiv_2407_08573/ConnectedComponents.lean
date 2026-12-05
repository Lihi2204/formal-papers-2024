module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manuel Clementino, Rui Prezado,
   "Effective descent morphisms of ordered families", arXiv:2407.08573,
   https://arxiv.org/abs/2407.08573. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.RegularCategory.DescentMorphism
public import PaperLib.CategoryTheory.RegularCategory.EffectiveDescent
public import Mathlib.Data.Fintype.Order
public import Papers.arxiv_2407_08573.Defs

import Papers.arxiv_2407_08573.Characterization
import Papers.arxiv_2407_08573.ComponentEquiv
import Papers.arxiv_2407_08573.LaxCommaRegularEpi
import Papers.arxiv_2407_08573.PreorderDescent

/-!
# Connected-Component Reduction of Section 4 Theorems and Erratum 3

This module executes the Section 4 connected-component reduction of
*Effective descent morphisms of ordered families* (`arXiv:2407.08573`) via the product equivalence
`laxCommaEquivPi : LaxCommaPreord X ≌ ∀ i, LaxCommaPreord (ComponentFiber X i)` and the
componentwise local-completeness / local-cartesian-closedness results of `ComponentEquiv.lean`,
removing the assumption of a global bottom element in `X` under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2407_08573.thm_stabregepi2_part1_of_hasBinaryMeets`
- `Papers.arxiv_2407_08573.thm_stabregepi2_part1_imp`
- `Papers.arxiv_2407_08573.thm_stabregepi2_part2_descent`
- `Papers.arxiv_2407_08573.thm_stabregepi2_part2_global`
- `Papers.arxiv_2407_08573.thm_stabregepi2_part2_of_hasBinaryMeets`
- `Papers.arxiv_2407_08573.thm_char2`
- `Papers.arxiv_2407_08573.not_printed_thm_char2_part3`
- `Papers.arxiv_2407_08573.sec4_cor_isEffectiveDescent_iff`

## Source correspondence
Matches `main.tex` (`arXiv:2407.08573`):
- Section 4, Theorem `thm:stabregepi.2` (lines 936--958): `thm_stabregepi2_part1_of_hasBinaryMeets`,
  `thm_stabregepi2_part1_imp`, `thm_stabregepi2_part2_descent`, `thm_stabregepi2_part2_global`,
  `thm_stabregepi2_part2_of_hasBinaryMeets`.
- Section 4, Theorem `thm:char.2` (lines 960--991): `thm_char2` (sharpened to the fiberwise join
  `a ∈ f⁻¹(b)` in condition (3)) and `not_printed_thm_char2_part3` (counterexample to the printed
  global join `a ∈ A` in lines 988 and 1097).
- Section 4, Corollary (lines 993--1013): `sec4_cor_isEffectiveDescent_iff`.

## Formalization Notes
- **Section 4, Theorem `thm:char.2` (3)** (`main.tex` line 988) and its posetal restatement in
  Appendix A (`main.tex` line 1097): The printed join ranges over all `a ∈ A` rather than over the
  fiber `a ∈ f⁻¹(b)`. Even for `X = Fin 2` (a finite Boolean algebra / complete linear order) and
  the identity morphism `𝟙 A` on a two-point discrete base with constant weight `1`, a cocycle
  family taking values `0` and `1` violates the printed formula (`not_printed_thm_char2_part3`).
  Restricting the join to `a ∈ f⁻¹(b)` restores the characterization (`thm_char2`).
- **Section 4, Theorem `thm:stabregepi.2` (1)--(2)** (`main.tex` lines 936--958): As in Section 2,
  local joins characterize descent morphisms (`thm_stabregepi2_part2_descent`), whereas
  pullback-stable regular epimorphisms are characterized by global joins
  (`thm_stabregepi2_part2_global`) and coincide with the local-join criteria under global binary
  meets (`thm_stabregepi2_part1_of_hasBinaryMeets`, `thm_stabregepi2_part2_of_hasBinaryMeets`).
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace Papers.arxiv_2407_08573

attribute [local instance] IsCartesianClosedPreorder.hasBinaryMeets
attribute [local instance] IsLocallyCartesianClosed.iic_cartesianClosed
section PrivateHelpers

universe u
variable {X : Type u} [Preorder X]

private lemma antisymmRel_symm {x y : X} (h : AntisymmRel (· ≤ ·) x y) :
    AntisymmRel (· ≤ ·) y x :=
  ⟨h.2, h.1⟩

private lemma antisymmRel_trans {x y z : X} (h₁ : AntisymmRel (· ≤ ·) x y)
    (h₂ : AntisymmRel (· ≤ ·) y z) : AntisymmRel (· ≤ ·) x z :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

private lemma localMeet_antisymmRel [HasLocalBinaryMeets X] {x₁ x₂ y₁ y₂ z₁ z₂ : X}
    (hy₁ : y₁ ≤ x₁) (hz₁ : z₁ ≤ x₁) (hy₂ : y₂ ≤ x₂) (hz₂ : z₂ ≤ x₂)
    (hy : AntisymmRel (· ≤ ·) y₁ y₂) (hz : AntisymmRel (· ≤ ·) z₁ z₂) :
    AntisymmRel (· ≤ ·) (localMeet hy₁ hz₁) (localMeet hy₂ hz₂) :=
  ⟨localMeet_mono hy₁ hz₁ hy₂ hz₂ hy.1 hz.1, localMeet_mono hy₂ hz₂ hy₁ hz₁ hy.2 hz.2⟩

private lemma isLocalLUB_congr_antisymmRel {x w : X} {S T : Set X}
    (hST : ∀ s ∈ S, ∃ t ∈ T, AntisymmRel (· ≤ ·) s t)
    (hTS : ∀ t ∈ T, ∃ s ∈ S, AntisymmRel (· ≤ ·) s t) :
    IsLocalLUB x S w ↔ IsLocalLUB x T w := by
  constructor
  · intro hS
    refine ⟨hS.1, fun t ht ↦ ?_, fun u hux hu ↦ hS.2.2 u hux fun s hs ↦ ?_⟩
    · obtain ⟨s, hs, hst⟩ := hTS t ht
      exact hst.2.trans (hS.2.1 s hs)
    · obtain ⟨t, ht, hst⟩ := hST s hs
      exact hst.1.trans (hu t ht)
  · intro hT
    refine ⟨hT.1, fun s hs ↦ ?_, fun u hux hu ↦ hT.2.2 u hux fun t ht ↦ ?_⟩
    · obtain ⟨t, ht, hst⟩ := hST s hs
      exact hst.1.trans (hT.2.1 t ht)
    · obtain ⟨s, hs, hst⟩ := hTS t ht
      exact hst.2.trans (hu s hs)

private lemma isLUB_congr_antisymmRel {w : X} {S T : Set X}
    (hST : ∀ s ∈ S, ∃ t ∈ T, AntisymmRel (· ≤ ·) s t)
    (hTS : ∀ t ∈ T, ∃ s ∈ S, AntisymmRel (· ≤ ·) s t) :
    IsLUB S w ↔ IsLUB T w := by
  constructor
  · intro hS
    refine ⟨fun t ht ↦ ?_, fun u hu ↦ hS.2 fun s hs ↦ ?_⟩
    · obtain ⟨s, hs, hst⟩ := hTS t ht
      exact hst.2.trans (hS.1 hs)
    · obtain ⟨t, ht, hst⟩ := hST s hs
      exact hst.1.trans (hu ht)
  · intro hT
    refine ⟨fun s hs ↦ ?_, fun u hu ↦ hT.2 fun t ht ↦ ?_⟩
    · obtain ⟨t, ht, hst⟩ := hST s hs
      exact hst.1.trans (hT.1 ht)
    · obtain ⟨s, hs, hst⟩ := hTS t ht
      exact hst.2.trans (hu hs)

private lemma isLUB_componentFiber_iff {i : ConnectedComponent X} {S : Set (ComponentFiber X i)}
    (hS : S.Nonempty) {w : ComponentFiber X i} :
    IsLUB S w ↔ IsLUB (Subtype.val '' S) w.1 := by
  constructor
  · intro hw
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact hw.1 hs
    · obtain ⟨s₀, hs₀⟩ := hS
      have hsu : s₀.1 ≤ u := hu ⟨s₀, hs₀, rfl⟩
      have hu_mem : toConnectedComponent u = i :=
        (toConnectedComponent_eq_of_le hsu).symm.trans s₀.2
      exact hw.2 (show (⟨u, hu_mem⟩ : ComponentFiber X i) ∈ upperBounds S from
        fun s hs ↦ hu ⟨s, hs, rfl⟩)
  · intro hw
    refine ⟨fun s hs ↦ hw.1 ⟨s, hs, rfl⟩, fun u hu ↦ hw.2 ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hu hs

private instance instHasBinaryMeetsComponentFiber [HasBinaryMeets X] (i : ConnectedComponent X) :
    HasBinaryMeets (ComponentFiber X i) where
  exists_isGLB y z := by
    obtain ⟨m, hm⟩ := HasBinaryMeets.exists_isGLB y.1 z.1
    have hm_mem : toConnectedComponent m = i := componentFiber_downset_mem (hm.1 (Or.inl rfl))
    exact ⟨⟨m, hm_mem⟩, isGLB_pair_componentFiber_iff.mpr hm⟩

private lemma preord_isRegularEpi_iff_components {A B : LaxCommaPreord X} (f : A ⟶ B) :
    IsRegularEpi f.hom ↔
      ∀ i : ConnectedComponent X, IsRegularEpi ((laxCommaEquivPi X).functor.map f i).hom := by
  simp_rw [preord_isRegularEpi_iff]
  constructor
  · rintro ⟨hsurj, hrt⟩ i
    refine ⟨fun b ↦ ?_, fun b₀ b₁ hb ↦ ?_⟩
    · obtain ⟨a, ha⟩ := hsurj b.1
      have ha_mem : toConnectedComponent (A.val a) = i :=
        (laxComma_toConnectedComponent_eq_of_hom f a).trans (ha.symm ▸ b.2)
      exact ⟨⟨a, ha_mem⟩, Subtype.ext ha⟩
    · have hchain := hrt b₀.1 b₁.1 hb
      have hstep : ∀ {x y : B.base},
          Relation.ReflTransGen
            (fun u v : B.base ↦ ∃ a₀ a₁ : A.base, a₀ ≤ a₁ ∧ f.hom a₀ = u ∧ f.hom a₁ = v) x y →
          ∀ hx : toConnectedComponent (B.val x) = i,
            ∃ hy : toConnectedComponent (B.val y) = i,
              Relation.ReflTransGen
                (fun u v : ((laxCommaEquivPi X).functor.obj B i).base ↦
                  ∃ a₀ a₁ : ((laxCommaEquivPi X).functor.obj A i).base,
                    a₀ ≤ a₁ ∧
                    ((laxCommaEquivPi X).functor.map f i).hom a₀ = u ∧
                    ((laxCommaEquivPi X).functor.map f i).hom a₁ = v)
                ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y hxy hx
        induction hxy with
        | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
        | @tail p q _ hpq ih =>
          obtain ⟨hp_mem, hpath⟩ := ih
          obtain ⟨a₀, a₁, ha, hp, hq⟩ := hpq
          have ha₀_mem : toConnectedComponent (A.val a₀) = i :=
            (laxComma_toConnectedComponent_eq_of_hom f a₀).trans (hp.symm ▸ hp_mem)
          have ha₁_mem : toConnectedComponent (A.val a₁) = i :=
            (laxComma_toConnectedComponent_eq_of_le ha).symm.trans ha₀_mem
          have hq_mem : toConnectedComponent (B.val q) = i :=
            (hq ▸ (laxComma_toConnectedComponent_eq_of_hom f a₁).symm).trans ha₁_mem
          exact ⟨hq_mem, hpath.tail ⟨⟨a₀, ha₀_mem⟩, ⟨a₁, ha₁_mem⟩, ha,
            Subtype.ext hp, Subtype.ext hq⟩⟩
      obtain ⟨_, hres⟩ := hstep hchain b₀.2
      exact hres
  · intro hcomp
    refine ⟨fun b ↦ ?_, fun b₀ b₁ hb ↦ ?_⟩
    · let i := toConnectedComponent (B.val b)
      obtain ⟨a, ha⟩ := (hcomp i).1 ⟨b, rfl⟩
      exact ⟨a.1, congrArg Subtype.val ha⟩
    · let i := toConnectedComponent (B.val b₀)
      have hb₁_mem : toConnectedComponent (B.val b₁) = i :=
        (laxComma_toConnectedComponent_eq_of_le hb).symm
      have hchain := (hcomp i).2 ⟨b₀, rfl⟩ ⟨b₁, hb₁_mem⟩ hb
      have hproj : ∀ {x y : ((laxCommaEquivPi X).functor.obj B i).base},
          Relation.ReflTransGen
            (fun u v : ((laxCommaEquivPi X).functor.obj B i).base ↦
              ∃ a₀ a₁ : ((laxCommaEquivPi X).functor.obj A i).base,
                a₀ ≤ a₁ ∧
                ((laxCommaEquivPi X).functor.map f i).hom a₀ = u ∧
                ((laxCommaEquivPi X).functor.map f i).hom a₁ = v) x y →
          Relation.ReflTransGen
            (fun u v : B.base ↦ ∃ a₀ a₁ : A.base, a₀ ≤ a₁ ∧ f.hom a₀ = u ∧ f.hom a₁ = v)
            x.1 y.1 := by
        intro x y hxy
        induction hxy with
        | refl => exact Relation.ReflTransGen.refl
        | @tail p q _ hpq ih =>
          obtain ⟨a₀, a₁, ha, hp, hq⟩ := hpq
          exact ih.tail ⟨a₀.1, a₁.1, ha, congrArg Subtype.val hp, congrArg Subtype.val hq⟩
      exact hproj hchain

private lemma preord_isStableRegularEpi_iff_components {A B : LaxCommaPreord X} (f : A ⟶ B) :
    IsStableRegularEpi f.hom ↔
      ∀ i : ConnectedComponent X,
        IsStableRegularEpi ((laxCommaEquivPi X).functor.map f i).hom := by
  simp_rw [preord_isStableRegularEpi_iff]
  constructor
  · intro hf i b₀ b₁ hb
    obtain ⟨a₀, a₁, ha, h₀, h₁⟩ := hf b₀.1 b₁.1 hb
    have ha₀ : toConnectedComponent (A.val a₀) = i :=
      (laxComma_toConnectedComponent_eq_of_hom f a₀).trans (h₀.symm ▸ b₀.2)
    have ha₁ : toConnectedComponent (A.val a₁) = i :=
      (laxComma_toConnectedComponent_eq_of_hom f a₁).trans (h₁.symm ▸ b₁.2)
    exact ⟨⟨a₀, ha₀⟩, ⟨a₁, ha₁⟩, ha, Subtype.ext h₀, Subtype.ext h₁⟩
  · intro hcomp b₀ b₁ hb
    let i := toConnectedComponent (B.val b₀)
    have hb₁ : toConnectedComponent (B.val b₁) = i :=
      (laxComma_toConnectedComponent_eq_of_le hb).symm
    obtain ⟨a₀, a₁, ha, h₀, h₁⟩ := hcomp i ⟨b₀, rfl⟩ ⟨b₁, hb₁⟩ hb
    exact ⟨a₀.1, a₁.1, ha, congrArg Subtype.val h₀, congrArg Subtype.val h₁⟩

private lemma preord_isDescent_iff_components {A B : LaxCommaPreord X} (f : A ⟶ B) :
    IsDescent f.hom ↔
      ∀ i : ConnectedComponent X, IsDescent ((laxCommaEquivPi X).functor.map f i).hom := by
  simp_rw [preord_isDescent_iff_isStableRegularEpi]
  exact preord_isStableRegularEpi_iff_components f

private lemma preord_isEffectiveDescent_iff_components {A B : LaxCommaPreord X} (f : A ⟶ B) :
    IsEffectiveDescent f.hom ↔
      ∀ i : ConnectedComponent X,
        IsEffectiveDescent ((laxCommaEquivPi X).functor.map f i).hom := by
  simp_rw [preord_isEffectiveDescent_iff]
  constructor
  · intro hf i b₀ b₁ b₂ h01 h12
    obtain ⟨a₀, a₁, a₂, ha01, ha12, h0, h1, h2⟩ := hf b₀.1 b₁.1 b₂.1 h01 h12
    have ha₀ : toConnectedComponent (A.val a₀) = i :=
      (laxComma_toConnectedComponent_eq_of_hom f a₀).trans (h0.symm ▸ b₀.2)
    have ha₁ : toConnectedComponent (A.val a₁) = i :=
      (laxComma_toConnectedComponent_eq_of_hom f a₁).trans (h1.symm ▸ b₁.2)
    have ha₂ : toConnectedComponent (A.val a₂) = i :=
      (laxComma_toConnectedComponent_eq_of_hom f a₂).trans (h2.symm ▸ b₂.2)
    exact ⟨⟨a₀, ha₀⟩, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, ha01, ha12,
      Subtype.ext h0, Subtype.ext h1, Subtype.ext h2⟩
  · intro hcomp b₀ b₁ b₂ h01 h12
    let i := toConnectedComponent (B.val b₀)
    have hb₁ : toConnectedComponent (B.val b₁) = i :=
      (laxComma_toConnectedComponent_eq_of_le h01).symm
    have hb₂ : toConnectedComponent (B.val b₂) = i :=
      (laxComma_toConnectedComponent_eq_of_le h12).symm.trans hb₁
    obtain ⟨a₀, a₁, a₂, ha01, ha12, h0, h1, h2⟩ :=
      hcomp i ⟨b₀, rfl⟩ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ h01 h12
    exact ⟨a₀.1, a₁.1, a₂.1, ha01, ha12,
      congrArg Subtype.val h0, congrArg Subtype.val h1, congrArg Subtype.val h2⟩

private lemma part1_localLUB_iff_components {A B : LaxCommaPreord X} (f : A ⟶ B) :
    (∀ (i : ConnectedComponent X) (b : ((laxCommaEquivPi X).functor.obj B i).base),
      IsLocalLUB (((laxCommaEquivPi X).functor.obj B i).val b)
        { x : ComponentFiber X i |
          ∃ a : ((laxCommaEquivPi X).functor.obj A i).base,
            ((laxCommaEquivPi X).functor.map f i).hom a ≤ b ∧
            x = ((laxCommaEquivPi X).functor.obj A i).val a }
        (((laxCommaEquivPi X).functor.obj B i).val b)) ↔
    ∀ b : B.base,
      IsLocalLUB (B.val b) { x : X | ∃ a : A.base, f.hom a ≤ b ∧ x = A.val a } (B.val b) := by
  have hset : ∀ (i : ConnectedComponent X) (b : ((laxCommaEquivPi X).functor.obj B i).base),
      Subtype.val ''
        { x : ComponentFiber X i |
          ∃ a : ((laxCommaEquivPi X).functor.obj A i).base,
            ((laxCommaEquivPi X).functor.map f i).hom a ≤ b ∧
            x = ((laxCommaEquivPi X).functor.obj A i).val a } =
      { x : X | ∃ a : A.base, f.hom a ≤ b.1 ∧ x = A.val a } := by
    intro i b
    ext x
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a.1, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      have ha_mem : toConnectedComponent (A.val a) = i :=
        componentFiber_downset_mem (x := ⟨B.val b.1, b.2⟩) ((f.le_val a).trans (B.val.monotone ha))
      exact ⟨⟨A.val a, ha_mem⟩, ⟨⟨a, ha_mem⟩, ha, rfl⟩, rfl⟩
  constructor
  · intro hcomp b
    let i := toConnectedComponent (B.val b)
    have h := isLocalLUB_componentFiber_iff.mp (hcomp i ⟨b, rfl⟩)
    rwa [hset i ⟨b, rfl⟩] at h
  · intro hX i b
    rw [isLocalLUB_componentFiber_iff, hset i b]
    exact hX b.1

private lemma part2_fiberSets_antisymmRel [HasLocalBinaryMeets X] {A B : LaxCommaPreord X}
    (f : A ⟶ B) (i : ConnectedComponent X) (b : ((laxCommaEquivPi X).functor.obj B i).base)
    (w : ComponentFiber X i) (hw : w ≤ ((laxCommaEquivPi X).functor.obj B i).val b) :
    let fi := (laxCommaEquivPi X).functor.map f i
    let Si : Set X := Subtype.val ''
      { z : ComponentFiber X i |
        ∃ (a : ((laxCommaEquivPi X).functor.obj A i).base) (ha : fi.hom a = b),
          z = localMeet hw ((fi.le_val a).trans_eq
            (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha)) }
    let SX : Set X :=
      { z : X | ∃ (a : A.base) (ha : f.hom a = b.1),
        z = localMeet (x := B.val b.1) hw ((f.le_val a).trans_eq (congrArg B.val ha)) }
    (∀ s ∈ Si, ∃ t ∈ SX, AntisymmRel (· ≤ ·) s t) ∧
    (∀ t ∈ SX, ∃ s ∈ Si, AntisymmRel (· ≤ ·) s t) := by
  intro fi Si SX
  constructor
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨localMeet (x := B.val b.1) hw
      ((f.le_val a.1).trans_eq (congrArg B.val (congrArg Subtype.val ha))),
      ⟨a.1, congrArg Subtype.val ha, rfl⟩, ?_⟩
    exact localMeet_componentFiber_antisymmRel hw
      ((fi.le_val a).trans_eq (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha))
  · rintro _ ⟨a, ha, rfl⟩
    have ha_mem : toConnectedComponent (A.val a) = i :=
      (laxComma_toConnectedComponent_eq_of_hom f a).trans (ha.symm ▸ b.2)
    let a' : ((laxCommaEquivPi X).functor.obj A i).base := ⟨a, ha_mem⟩
    have ha' : fi.hom a' = b := Subtype.ext ha
    refine ⟨(localMeet hw
        ((fi.le_val a').trans_eq (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha'))).1,
      ⟨_, ⟨a', ha', rfl⟩, rfl⟩, ?_⟩
    exact localMeet_componentFiber_antisymmRel hw
      ((fi.le_val a').trans_eq (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha'))

private lemma part2_localLUB_iff_components [HasLocalBinaryMeets X] {A B : LaxCommaPreord X}
    (f : A ⟶ B) :
    (∀ (i : ConnectedComponent X) (b : ((laxCommaEquivPi X).functor.obj B i).base)
      (w : ComponentFiber X i) (hw : w ≤ ((laxCommaEquivPi X).functor.obj B i).val b),
      IsLocalLUB (((laxCommaEquivPi X).functor.obj B i).val b)
        { z : ComponentFiber X i |
          ∃ (a : ((laxCommaEquivPi X).functor.obj A i).base)
            (ha : ((laxCommaEquivPi X).functor.map f i).hom a = b),
            z = localMeet hw ((((laxCommaEquivPi X).functor.map f i).le_val a).trans_eq
              (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha)) } w) ↔
    ∀ (b : B.base) (w : X) (hw : w ≤ B.val b),
      IsLocalLUB (B.val b)
        { z : X | ∃ (a : A.base) (ha : f.hom a = b),
          z = localMeet hw ((f.le_val a).trans_eq (congrArg B.val ha)) } w := by
  constructor
  · intro hcomp b w hw
    let i := toConnectedComponent (B.val b)
    have hw_mem : toConnectedComponent w = i :=
      componentFiber_downset_mem (x := ⟨B.val b, rfl⟩) hw
    have hrel := part2_fiberSets_antisymmRel f i ⟨b, rfl⟩ ⟨w, hw_mem⟩ hw
    exact (isLocalLUB_congr_antisymmRel hrel.1 hrel.2).mp
      (isLocalLUB_componentFiber_iff.mp (hcomp i ⟨b, rfl⟩ ⟨w, hw_mem⟩ hw))
  · intro hX i b w hw
    have hrel := part2_fiberSets_antisymmRel f i b w hw
    exact isLocalLUB_componentFiber_iff.mpr
      ((isLocalLUB_congr_antisymmRel hrel.1 hrel.2).mpr (hX b.1 w.1 hw))

private lemma part2_isLUB_iff_components [HasLocalBinaryMeets X] {A B : LaxCommaPreord X}
    (f : A ⟶ B) (hsurj : Function.Surjective f.hom) :
    (∀ (i : ConnectedComponent X) (b : ((laxCommaEquivPi X).functor.obj B i).base)
      (w : ComponentFiber X i) (hw : w ≤ ((laxCommaEquivPi X).functor.obj B i).val b),
      IsLUB
        { z : ComponentFiber X i |
          ∃ (a : ((laxCommaEquivPi X).functor.obj A i).base)
            (ha : ((laxCommaEquivPi X).functor.map f i).hom a = b),
            z = localMeet hw ((((laxCommaEquivPi X).functor.map f i).le_val a).trans_eq
              (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha)) } w) ↔
    ∀ (b : B.base) (w : X) (hw : w ≤ B.val b),
      IsLUB
        { z : X | ∃ (a : A.base) (ha : f.hom a = b),
          z = localMeet hw ((f.le_val a).trans_eq (congrArg B.val ha)) } w := by
  have hnonempty : ∀ (i : ConnectedComponent X) (b : ((laxCommaEquivPi X).functor.obj B i).base)
      (w : ComponentFiber X i) (hw : w ≤ ((laxCommaEquivPi X).functor.obj B i).val b),
      { z : ComponentFiber X i |
        ∃ (a : ((laxCommaEquivPi X).functor.obj A i).base)
          (ha : ((laxCommaEquivPi X).functor.map f i).hom a = b),
          z = localMeet hw ((((laxCommaEquivPi X).functor.map f i).le_val a).trans_eq
            (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha)) }.Nonempty := by
    intro i b w hw
    obtain ⟨a, ha⟩ := hsurj b.1
    have ha_mem : toConnectedComponent (A.val a) = i :=
      (laxComma_toConnectedComponent_eq_of_hom f a).trans (ha.symm ▸ b.2)
    exact ⟨_, ⟨⟨a, ha_mem⟩, Subtype.ext ha, rfl⟩⟩
  constructor
  · intro hcomp b w hw
    let i := toConnectedComponent (B.val b)
    have hw_mem : toConnectedComponent w = i :=
      componentFiber_downset_mem (x := ⟨B.val b, rfl⟩) hw
    have hrel := part2_fiberSets_antisymmRel f i ⟨b, rfl⟩ ⟨w, hw_mem⟩ hw
    exact (isLUB_congr_antisymmRel hrel.1 hrel.2).mp
      ((isLUB_componentFiber_iff (hnonempty i ⟨b, rfl⟩ ⟨w, hw_mem⟩ hw)).mp
        (hcomp i ⟨b, rfl⟩ ⟨w, hw_mem⟩ hw))
  · intro hX i b w hw
    have hrel := part2_fiberSets_antisymmRel f i b w hw
    exact (isLUB_componentFiber_iff (hnonempty i b w hw)).mpr
      ((isLUB_congr_antisymmRel hrel.1 hrel.2).mpr (hX b.1 w.1 hw))

private lemma char2_cond2_sets_antisymmRel [HasLocalBinaryMeets X] {A B : LaxCommaPreord X}
    (f : A ⟶ B) (i : ConnectedComponent X)
    (b₀ b₁ : ((laxCommaEquivPi X).functor.obj B i).base) (w : ComponentFiber X i)
    (hw : w ≤ ((laxCommaEquivPi X).functor.obj B i).val b₀) :
    let fi := (laxCommaEquivPi X).functor.map f i
    let Si : Set X := Subtype.val ''
      { z : ComponentFiber X i |
        ∃ (a₀ a₁ : ((laxCommaEquivPi X).functor.obj A i).base) (_ : a₀ ≤ a₁)
          (h₀ : fi.hom a₀ = b₀) (_ : fi.hom a₁ = b₁),
          z = localMeet hw ((fi.le_val a₀).trans_eq
            (congrArg ((laxCommaEquivPi X).functor.obj B i).val h₀)) }
    let SX : Set X :=
      { z : X | ∃ (a₀ a₁ : A.base) (_ : a₀ ≤ a₁) (h₀ : f.hom a₀ = b₀.1) (_ : f.hom a₁ = b₁.1),
        z = localMeet (x := B.val b₀.1) hw ((f.le_val a₀).trans_eq (congrArg B.val h₀)) }
    (∀ s ∈ Si, ∃ t ∈ SX, AntisymmRel (· ≤ ·) s t) ∧
    (∀ t ∈ SX, ∃ s ∈ Si, AntisymmRel (· ≤ ·) s t) := by
  intro fi Si SX
  constructor
  · rintro _ ⟨_, ⟨a₀, a₁, ha, h₀, h₁, rfl⟩, rfl⟩
    refine ⟨localMeet (x := B.val b₀.1) hw
      ((f.le_val a₀.1).trans_eq (congrArg B.val (congrArg Subtype.val h₀))),
      ⟨a₀.1, a₁.1, ha, congrArg Subtype.val h₀, congrArg Subtype.val h₁, rfl⟩, ?_⟩
    exact localMeet_componentFiber_antisymmRel hw
      ((fi.le_val a₀).trans_eq (congrArg ((laxCommaEquivPi X).functor.obj B i).val h₀))
  · rintro _ ⟨a₀, a₁, ha, h₀, h₁, rfl⟩
    have ha₀_mem : toConnectedComponent (A.val a₀) = i :=
      (laxComma_toConnectedComponent_eq_of_hom f a₀).trans (h₀.symm ▸ b₀.2)
    have ha₁_mem : toConnectedComponent (A.val a₁) = i :=
      (laxComma_toConnectedComponent_eq_of_hom f a₁).trans (h₁.symm ▸ b₁.2)
    let a₀' : ((laxCommaEquivPi X).functor.obj A i).base := ⟨a₀, ha₀_mem⟩
    let a₁' : ((laxCommaEquivPi X).functor.obj A i).base := ⟨a₁, ha₁_mem⟩
    have h₀' : fi.hom a₀' = b₀ := Subtype.ext h₀
    have h₁' : fi.hom a₁' = b₁ := Subtype.ext h₁
    refine ⟨(localMeet hw
        ((fi.le_val a₀').trans_eq (congrArg ((laxCommaEquivPi X).functor.obj B i).val h₀'))).1,
      ⟨_, ⟨a₀', a₁', ha, h₀', h₁', rfl⟩, rfl⟩, ?_⟩
    exact localMeet_componentFiber_antisymmRel hw
      ((fi.le_val a₀').trans_eq (congrArg ((laxCommaEquivPi X).functor.obj B i).val h₀'))

private lemma char2_cond2_iff_components [HasLocalBinaryMeets X] {A B : LaxCommaPreord X}
    (f : A ⟶ B) :
    (∀ (i : ConnectedComponent X) (b₀ b₁ : ((laxCommaEquivPi X).functor.obj B i).base)
      (_ : b₀ ≤ b₁) (w : ComponentFiber X i)
      (hw : w ≤ ((laxCommaEquivPi X).functor.obj B i).val b₀),
      IsLocalLUB (((laxCommaEquivPi X).functor.obj B i).val b₀)
        { z : ComponentFiber X i |
          ∃ (a₀ a₁ : ((laxCommaEquivPi X).functor.obj A i).base) (_ : a₀ ≤ a₁)
            (h₀ : ((laxCommaEquivPi X).functor.map f i).hom a₀ = b₀)
            (_ : ((laxCommaEquivPi X).functor.map f i).hom a₁ = b₁),
            z = localMeet hw ((((laxCommaEquivPi X).functor.map f i).le_val a₀).trans_eq
              (congrArg ((laxCommaEquivPi X).functor.obj B i).val h₀)) } w) ↔
    ∀ (b₀ b₁ : B.base) (_ : b₀ ≤ b₁) (w : X) (hw : w ≤ B.val b₀),
      IsLocalLUB (B.val b₀)
        { z : X | ∃ (a₀ a₁ : A.base) (_ : a₀ ≤ a₁) (h₀ : f.hom a₀ = b₀) (_ : f.hom a₁ = b₁),
          z = localMeet hw ((f.le_val a₀).trans_eq (congrArg B.val h₀)) } w := by
  constructor
  · intro hcomp b₀ b₁ hb w hw
    let i := toConnectedComponent (B.val b₀)
    have hb₁ : toConnectedComponent (B.val b₁) = i :=
      (laxComma_toConnectedComponent_eq_of_le hb).symm
    have hw_mem : toConnectedComponent w = i :=
      componentFiber_downset_mem (x := ⟨B.val b₀, rfl⟩) hw
    have hrel := char2_cond2_sets_antisymmRel f i ⟨b₀, rfl⟩ ⟨b₁, hb₁⟩ ⟨w, hw_mem⟩ hw
    exact (isLocalLUB_congr_antisymmRel hrel.1 hrel.2).mp
      (isLocalLUB_componentFiber_iff.mp (hcomp i ⟨b₀, rfl⟩ ⟨b₁, hb₁⟩ hb ⟨w, hw_mem⟩ hw))
  · intro hX i b₀ b₁ hb w hw
    have hrel := char2_cond2_sets_antisymmRel f i b₀ b₁ w hw
    exact isLocalLUB_componentFiber_iff.mpr
      ((isLocalLUB_congr_antisymmRel hrel.1 hrel.2).mpr (hX b₀.1 b₁.1 hb w.1 hw))

private lemma char2_cond3_iff_components [IsLocallyComplete X] {A B : LaxCommaPreord X}
    (f : A ⟶ B) :
    (∀ (i : ConnectedComponent X)
      (σ : ((laxCommaEquivPi X).functor.obj A i).base → ComponentFiber X i)
      (hσ : ∀ a, σ a ≤ ((laxCommaEquivPi X).functor.obj A i).val a),
      (∀ (b : ((laxCommaEquivPi X).functor.obj B i).base)
        (a a' : ((laxCommaEquivPi X).functor.obj A i).base)
        (ha : ((laxCommaEquivPi X).functor.map f i).hom a = b)
        (ha' : ((laxCommaEquivPi X).functor.map f i).hom a' = b),
        AntisymmRel (· ≤ ·)
          (localMeet
            ((hσ a').trans ((((laxCommaEquivPi X).functor.map f i).le_val a').trans_eq
              (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha')))
            ((((laxCommaEquivPi X).functor.map f i).le_val a).trans_eq
              (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha)))
          (localMeet
            ((((laxCommaEquivPi X).functor.map f i).le_val a').trans_eq
              (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha'))
            ((hσ a).trans ((((laxCommaEquivPi X).functor.map f i).le_val a).trans_eq
              (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha))))) →
      ∀ (b : ((laxCommaEquivPi X).functor.obj B i).base)
        (a' : ((laxCommaEquivPi X).functor.obj A i).base)
        (ha' : ((laxCommaEquivPi X).functor.map f i).hom a' = b),
        AntisymmRel (· ≤ ·)
          (localMeet
            ((((laxCommaEquivPi X).functor.map f i).le_val a').trans_eq
              (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha'))
            (localSup_le_bound (((laxCommaEquivPi X).functor.obj B i).val b)
              { x : ComponentFiber X i |
                ∃ a : ((laxCommaEquivPi X).functor.obj A i).base,
                  ((laxCommaEquivPi X).functor.map f i).hom a = b ∧ x = σ a }))
          (σ a')) ↔
    ∀ (σ : A.base → X) (hσ : ∀ a, σ a ≤ A.val a),
      (∀ (b : B.base) (a a' : A.base) (ha : f.hom a = b) (ha' : f.hom a' = b),
        AntisymmRel (· ≤ ·)
          (localMeet ((hσ a').trans ((f.le_val a').trans_eq (congrArg B.val ha')))
            ((f.le_val a).trans_eq (congrArg B.val ha)))
          (localMeet ((f.le_val a').trans_eq (congrArg B.val ha'))
            ((hσ a).trans ((f.le_val a).trans_eq (congrArg B.val ha))))) →
      ∀ (b : B.base) (a' : A.base) (ha' : f.hom a' = b),
        AntisymmRel (· ≤ ·)
          (localMeet ((f.le_val a').trans_eq (congrArg B.val ha'))
            (localSup_le_bound (B.val b) { x : X | ∃ a : A.base, f.hom a = b ∧ x = σ a }))
          (σ a') := by
  classical
  constructor
  · intro hcomp σ hσ hCompat b a' ha'
    let i := toConnectedComponent (B.val b)
    let fi := (laxCommaEquivPi X).functor.map f i
    let σi : ((laxCommaEquivPi X).functor.obj A i).base → ComponentFiber X i :=
      fun a ↦ ⟨σ a.1, componentFiber_downset_mem (x := ⟨A.val a.1, a.2⟩) (hσ a.1)⟩
    have hσi : ∀ a, σi a ≤ ((laxCommaEquivPi X).functor.obj A i).val a := fun a ↦ hσ a.1
    have hCompati : ∀ (b₁ : ((laxCommaEquivPi X).functor.obj B i).base)
        (a₁ a₁' : ((laxCommaEquivPi X).functor.obj A i).base)
        (ha₁ : fi.hom a₁ = b₁) (ha₁' : fi.hom a₁' = b₁),
        AntisymmRel (· ≤ ·)
          (localMeet
            ((hσi a₁').trans ((fi.le_val a₁').trans_eq
              (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha₁')))
            ((fi.le_val a₁).trans_eq
              (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha₁)))
          (localMeet
            ((fi.le_val a₁').trans_eq
              (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha₁'))
            ((hσi a₁).trans ((fi.le_val a₁).trans_eq
              (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha₁)))) := by
      intro b₁ a₁ a₁' ha₁ ha₁'
      have hL := localMeet_componentFiber_antisymmRel
        ((hσi a₁').trans ((fi.le_val a₁').trans_eq
          (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha₁')))
        ((fi.le_val a₁).trans_eq (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha₁))
      have hR := localMeet_componentFiber_antisymmRel
        ((fi.le_val a₁').trans_eq (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha₁'))
        ((hσi a₁).trans ((fi.le_val a₁).trans_eq
          (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha₁)))
      have hM := hCompat b₁.1 a₁.1 a₁'.1 (congrArg Subtype.val ha₁) (congrArg Subtype.val ha₁')
      exact (antisymmRel_trans hL (antisymmRel_trans hM (antisymmRel_symm hR)) :
        AntisymmRel (· ≤ ·) _ _)
    have ha'_mem : toConnectedComponent (A.val a') = i :=
      (laxComma_toConnectedComponent_eq_of_hom f a').trans (by rw [ha'])
    have hres := hcomp i σi hσi hCompati ⟨b, rfl⟩ ⟨a', ha'_mem⟩ (Subtype.ext ha')
    let Si : Set (ComponentFiber X i) :=
      { x : ComponentFiber X i |
        ∃ a : ((laxCommaEquivPi X).functor.obj A i).base, fi.hom a = ⟨b, rfl⟩ ∧ x = σi a }
    have hSi_le : ∀ x ∈ Si, x ≤ ((laxCommaEquivPi X).functor.obj B i).val ⟨b, rfl⟩ := by
      rintro x ⟨a, ha, rfl⟩
      exact (hσi a).trans ((fi.le_val a).trans_eq
        (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha))
    have hSi_eq : Subtype.val '' Si = { x : X | ∃ a : A.base, f.hom a = b ∧ x = σ a } := by
      ext x
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a.1, congrArg Subtype.val ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        have ha_mem : toConnectedComponent (A.val a) = i :=
          (laxComma_toConnectedComponent_eq_of_hom f a).trans (by rw [ha])
        exact ⟨σi ⟨a, ha_mem⟩, ⟨⟨a, ha_mem⟩, Subtype.ext ha, rfl⟩, rfl⟩
    have hsup : AntisymmRel (· ≤ ·)
        (localSup (((laxCommaEquivPi X).functor.obj B i).val ⟨b, rfl⟩) Si).1
        (localSup (B.val b) { x : X | ∃ a : A.base, f.hom a = b ∧ x = σ a }) := by
      rw [← hSi_eq]
      exact localSup_componentFiber_antisymmRel hSi_le
    have ha'_fib : fi.hom ⟨a', ha'_mem⟩ = ⟨b, rfl⟩ := Subtype.ext ha'
    have hmeet1 := localMeet_componentFiber_antisymmRel
      ((fi.le_val ⟨a', ha'_mem⟩).trans_eq
        (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha'_fib))
      (localSup_le_bound (((laxCommaEquivPi X).functor.obj B i).val ⟨b, rfl⟩) Si)
    have hmeet2 := localMeet_antisymmRel
      ((f.le_val a').trans_eq (congrArg B.val ha'))
      (localSup_le_bound (B.val b) { x : X | ∃ a : A.base, f.hom a = b ∧ x = σ a })
      ((f.le_val a').trans_eq (congrArg B.val ha'))
      (localSup_le_bound (((laxCommaEquivPi X).functor.obj B i).val ⟨b, rfl⟩) Si)
      ⟨le_rfl, le_rfl⟩ (antisymmRel_symm hsup)
    exact antisymmRel_trans hmeet2 (antisymmRel_trans (antisymmRel_symm hmeet1) hres)
  · intro hX i σi hσi hCompati b a' ha'
    let fi := (laxCommaEquivPi X).functor.map f i
    let σ : A.base → X := fun a ↦
      if h : toConnectedComponent (A.val a) = i then (σi ⟨a, h⟩).1 else A.val a
    have hσ_pos : ∀ (a : A.base) (ha : toConnectedComponent (A.val a) = i),
        σ a = (σi ⟨a, ha⟩).1 := fun a ha ↦ by
      dsimp only [σ]
      split_ifs
      rfl
    have hσ_neg : ∀ (a : A.base) (ha : toConnectedComponent (A.val a) ≠ i),
        σ a = A.val a := fun a ha ↦ by
      dsimp only [σ]
      split_ifs with h
      · exact absurd h ha
      · rfl
    have hσ : ∀ a, σ a ≤ A.val a := fun a ↦ by
      dsimp only [σ]
      split_ifs with h
      · exact hσi ⟨a, h⟩
      · exact le_rfl
    have hCompat : ∀ (b₁ : B.base) (a₁ a₁' : A.base) (ha₁ : f.hom a₁ = b₁) (ha₁' : f.hom a₁' = b₁),
        AntisymmRel (· ≤ ·)
          (localMeet ((hσ a₁').trans ((f.le_val a₁').trans_eq (congrArg B.val ha₁')))
            ((f.le_val a₁).trans_eq (congrArg B.val ha₁)))
          (localMeet ((f.le_val a₁').trans_eq (congrArg B.val ha₁'))
            ((hσ a₁).trans ((f.le_val a₁).trans_eq (congrArg B.val ha₁)))) := by
      intro b₁ a₁ a₁' ha₁ ha₁'
      by_cases hb₁ : toConnectedComponent (B.val b₁) = i
      · have ha₁_mem : toConnectedComponent (A.val a₁) = i :=
          (laxComma_toConnectedComponent_eq_of_hom f a₁).trans (ha₁.symm ▸ hb₁)
        have ha₁'_mem : toConnectedComponent (A.val a₁') = i :=
          (laxComma_toConnectedComponent_eq_of_hom f a₁').trans (ha₁'.symm ▸ hb₁)
        have hσa₁ : σ a₁ = (σi ⟨a₁, ha₁_mem⟩).1 := hσ_pos a₁ ha₁_mem
        have hσa₁' : σ a₁' = (σi ⟨a₁', ha₁'_mem⟩).1 := hσ_pos a₁' ha₁'_mem
        have hL := localMeet_componentFiber_antisymmRel
          ((hσi ⟨a₁', ha₁'_mem⟩).trans ((fi.le_val ⟨a₁', ha₁'_mem⟩).trans_eq
            (congrArg ((laxCommaEquivPi X).functor.obj B i).val
              (Subtype.ext ha₁' : fi.hom ⟨a₁', ha₁'_mem⟩ = ⟨b₁, hb₁⟩))))
          ((fi.le_val ⟨a₁, ha₁_mem⟩).trans_eq
            (congrArg ((laxCommaEquivPi X).functor.obj B i).val
              (Subtype.ext ha₁ : fi.hom ⟨a₁, ha₁_mem⟩ = ⟨b₁, hb₁⟩)))
        have hR := localMeet_componentFiber_antisymmRel
          ((fi.le_val ⟨a₁', ha₁'_mem⟩).trans_eq
            (congrArg ((laxCommaEquivPi X).functor.obj B i).val
              (Subtype.ext ha₁' : fi.hom ⟨a₁', ha₁'_mem⟩ = ⟨b₁, hb₁⟩)))
          ((hσi ⟨a₁, ha₁_mem⟩).trans ((fi.le_val ⟨a₁, ha₁_mem⟩).trans_eq
            (congrArg ((laxCommaEquivPi X).functor.obj B i).val
              (Subtype.ext ha₁ : fi.hom ⟨a₁, ha₁_mem⟩ = ⟨b₁, hb₁⟩))))
        have hM := hCompati ⟨b₁, hb₁⟩ ⟨a₁, ha₁_mem⟩ ⟨a₁', ha₁'_mem⟩
          (Subtype.ext ha₁) (Subtype.ext ha₁')
        have hσi'_le : (σi ⟨a₁', ha₁'_mem⟩).1 ≤ B.val b₁ :=
          LE.le.trans (show (σi ⟨a₁', ha₁'_mem⟩).1 ≤ A.val a₁' from hσi ⟨a₁', ha₁'_mem⟩)
            ((f.le_val a₁').trans_eq (congrArg B.val ha₁'))
        have hσi_le : (σi ⟨a₁, ha₁_mem⟩).1 ≤ B.val b₁ :=
          LE.le.trans (show (σi ⟨a₁, ha₁_mem⟩).1 ≤ A.val a₁ from hσi ⟨a₁, ha₁_mem⟩)
            ((f.le_val a₁).trans_eq (congrArg B.val ha₁))
        have hL' : AntisymmRel (· ≤ ·)
            (localMeet ((hσ a₁').trans ((f.le_val a₁').trans_eq (congrArg B.val ha₁')))
              ((f.le_val a₁).trans_eq (congrArg B.val ha₁)))
            (localMeet (x := B.val b₁) hσi'_le
              ((f.le_val a₁).trans_eq (congrArg B.val ha₁))) :=
          localMeet_antisymmRel _ _ _ _ ⟨le_of_eq hσa₁', le_of_eq hσa₁'.symm⟩ ⟨le_rfl, le_rfl⟩
        have hR' : AntisymmRel (· ≤ ·)
            (localMeet (x := B.val b₁)
              ((f.le_val a₁').trans_eq (congrArg B.val ha₁')) hσi_le)
            (localMeet ((f.le_val a₁').trans_eq (congrArg B.val ha₁'))
              ((hσ a₁).trans ((f.le_val a₁).trans_eq (congrArg B.val ha₁)))) :=
          localMeet_antisymmRel _ _ _ _ ⟨le_rfl, le_rfl⟩ ⟨le_of_eq hσa₁.symm, le_of_eq hσa₁⟩
        exact antisymmRel_trans hL'
          (antisymmRel_trans (antisymmRel_symm hL)
            (antisymmRel_trans hM (antisymmRel_trans hR hR')))
      · have ha₁_nmem : toConnectedComponent (A.val a₁) ≠ i := fun h ↦
          hb₁ ((ha₁ ▸ (laxComma_toConnectedComponent_eq_of_hom f a₁).symm).trans h)
        have ha₁'_nmem : toConnectedComponent (A.val a₁') ≠ i := fun h ↦
          hb₁ ((ha₁' ▸ (laxComma_toConnectedComponent_eq_of_hom f a₁').symm).trans h)
        have hσa₁ : σ a₁ = A.val a₁ := hσ_neg a₁ ha₁_nmem
        have hσa₁' : σ a₁' = A.val a₁' := hσ_neg a₁' ha₁'_nmem
        exact localMeet_antisymmRel _ _ _ _
          ⟨le_of_eq hσa₁', le_of_eq hσa₁'.symm⟩ ⟨le_of_eq hσa₁.symm, le_of_eq hσa₁⟩
    have hres := hX σ hσ hCompat b.1 a'.1 (congrArg Subtype.val ha')
    have hσa' : σ a'.1 = (σi a').1 := hσ_pos a'.1 a'.2
    let Si : Set (ComponentFiber X i) :=
      { x : ComponentFiber X i |
        ∃ a : ((laxCommaEquivPi X).functor.obj A i).base, fi.hom a = b ∧ x = σi a }
    have hSi_le : ∀ x ∈ Si, x ≤ ((laxCommaEquivPi X).functor.obj B i).val b := by
      rintro x ⟨a, ha, rfl⟩
      exact (hσi a).trans ((fi.le_val a).trans_eq
        (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha))
    have hSi_eq : Subtype.val '' Si = { x : X | ∃ a : A.base, f.hom a = b.1 ∧ x = σ a } := by
      ext x
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a.1, congrArg Subtype.val ha, (hσ_pos a.1 a.2).symm⟩
      · rintro ⟨a, ha, rfl⟩
        have ha_mem : toConnectedComponent (A.val a) = i :=
          (laxComma_toConnectedComponent_eq_of_hom f a).trans (ha.symm ▸ b.2)
        exact ⟨σi ⟨a, ha_mem⟩, ⟨⟨a, ha_mem⟩, Subtype.ext ha, rfl⟩, (hσ_pos a ha_mem).symm⟩
    have hsup : AntisymmRel (· ≤ ·)
        (localSup (((laxCommaEquivPi X).functor.obj B i).val b) Si).1
        (localSup (B.val b.1) { x : X | ∃ a : A.base, f.hom a = b.1 ∧ x = σ a }) := by
      rw [← hSi_eq]
      exact localSup_componentFiber_antisymmRel hSi_le
    have hmeet1 := localMeet_componentFiber_antisymmRel
      ((fi.le_val a').trans_eq (congrArg ((laxCommaEquivPi X).functor.obj B i).val ha'))
      (localSup_le_bound (((laxCommaEquivPi X).functor.obj B i).val b) Si)
    have hmeet2 := localMeet_antisymmRel
      ((f.le_val a'.1).trans_eq (congrArg B.val (congrArg Subtype.val ha')))
      (localSup_le_bound (((laxCommaEquivPi X).functor.obj B i).val b) Si)
      ((f.le_val a'.1).trans_eq (congrArg B.val (congrArg Subtype.val ha')))
      (localSup_le_bound (B.val b.1) { x : X | ∃ a : A.base, f.hom a = b.1 ∧ x = σ a })
      ⟨le_rfl, le_rfl⟩ hsup
    exact (antisymmRel_trans hmeet1
      (antisymmRel_trans hmeet2
        (antisymmRel_trans hres ⟨le_of_eq hσa', le_of_eq hσa'.symm⟩)) :
      AntisymmRel (· ≤ ·) _ _)

private lemma cor_cond2_iff_components {A B : LaxCommaPreord X} (f : A ⟶ B) :
    (∀ (i : ConnectedComponent X) (b₀ b₁ : ((laxCommaEquivPi X).functor.obj B i).base)
      (_ : b₀ ≤ b₁),
      IsLocalLUB (((laxCommaEquivPi X).functor.obj B i).val b₀)
        { z : ComponentFiber X i |
          ∃ (a₀ a₁ : ((laxCommaEquivPi X).functor.obj A i).base) (_ : a₀ ≤ a₁),
            ((laxCommaEquivPi X).functor.map f i).hom a₀ = b₀ ∧
            ((laxCommaEquivPi X).functor.map f i).hom a₁ = b₁ ∧
            z = ((laxCommaEquivPi X).functor.obj A i).val a₀ }
        (((laxCommaEquivPi X).functor.obj B i).val b₀)) ↔
    ∀ (b₀ b₁ : B.base) (_ : b₀ ≤ b₁),
      IsLocalLUB (B.val b₀)
        { z : X | ∃ (a₀ a₁ : A.base) (_ : a₀ ≤ a₁),
          f.hom a₀ = b₀ ∧ f.hom a₁ = b₁ ∧ z = A.val a₀ } (B.val b₀) := by
  have hset : ∀ (i : ConnectedComponent X)
      (b₀ b₁ : ((laxCommaEquivPi X).functor.obj B i).base),
      Subtype.val ''
        { z : ComponentFiber X i |
          ∃ (a₀ a₁ : ((laxCommaEquivPi X).functor.obj A i).base) (_ : a₀ ≤ a₁),
            ((laxCommaEquivPi X).functor.map f i).hom a₀ = b₀ ∧
            ((laxCommaEquivPi X).functor.map f i).hom a₁ = b₁ ∧
            z = ((laxCommaEquivPi X).functor.obj A i).val a₀ } =
      { z : X | ∃ (a₀ a₁ : A.base) (_ : a₀ ≤ a₁),
        f.hom a₀ = b₀.1 ∧ f.hom a₁ = b₁.1 ∧ z = A.val a₀ } := by
    intro i b₀ b₁
    ext z
    constructor
    · rintro ⟨_, ⟨a₀, a₁, ha, h₀, h₁, rfl⟩, rfl⟩
      exact ⟨a₀.1, a₁.1, ha, congrArg Subtype.val h₀, congrArg Subtype.val h₁, rfl⟩
    · rintro ⟨a₀, a₁, ha, h₀, h₁, rfl⟩
      have ha₀ : toConnectedComponent (A.val a₀) = i :=
        (laxComma_toConnectedComponent_eq_of_hom f a₀).trans (h₀.symm ▸ b₀.2)
      have ha₁ : toConnectedComponent (A.val a₁) = i :=
        (laxComma_toConnectedComponent_eq_of_hom f a₁).trans (h₁.symm ▸ b₁.2)
      exact ⟨⟨A.val a₀, ha₀⟩,
        ⟨⟨a₀, ha₀⟩, ⟨a₁, ha₁⟩, ha, Subtype.ext h₀, Subtype.ext h₁, rfl⟩, rfl⟩
  constructor
  · intro hcomp b₀ b₁ hb
    let i := toConnectedComponent (B.val b₀)
    have hb₁ : toConnectedComponent (B.val b₁) = i :=
      (laxComma_toConnectedComponent_eq_of_le hb).symm
    have h := isLocalLUB_componentFiber_iff.mp (hcomp i ⟨b₀, rfl⟩ ⟨b₁, hb₁⟩ hb)
    rwa [hset i ⟨b₀, rfl⟩ ⟨b₁, hb₁⟩] at h
  · intro hX i b₀ b₁ hb
    rw [isLocalLUB_componentFiber_iff, hset i b₀ b₁]
    exact hX b₀.1 b₁.1 hb

end PrivateHelpers

section TheoremStabRegEpi2

universe u
variable {X : Type u} [Preorder X]

/-- **Section 4, Theorem `thm:stabregepi.2` (1) (under global binary meets)**:
For a locally complete preorder `X` with global binary meets, a morphism `f : A ⟶ B` in
`LaxCommaPreord X` is a regular epimorphism if and only if `f.hom` is a regular epimorphism in
`Preord` and every `B.val b` is the local least upper bound of `{ A.val a | f.hom a ≤ b }` in
`↓ B.val b`, proved by reduction to connected components via `laxCommaEquivPi`. -/
theorem thm_stabregepi2_part1_of_hasBinaryMeets [IsLocallyComplete X] [HasBinaryMeets X]
    {A B : LaxCommaPreord X} (f : A ⟶ B) :
    IsRegularEpi f ↔
      IsRegularEpi f.hom ∧
        ∀ b : B.base,
          IsLocalLUB (B.val b) { x : X | ∃ a : A.base, f.hom a ≤ b ∧ x = A.val a } (B.val b) := by
  rw [laxComma_isRegularEpi_iff_components]
  have hcomp : ∀ i : ConnectedComponent X,
      IsRegularEpi ((laxCommaEquivPi X).functor.map f i) ↔
        IsRegularEpi ((laxCommaEquivPi X).functor.map f i).hom ∧
          ∀ b : ((laxCommaEquivPi X).functor.obj B i).base,
            IsLocalLUB (((laxCommaEquivPi X).functor.obj B i).val b)
              { x : ComponentFiber X i |
                ∃ a : ((laxCommaEquivPi X).functor.obj A i).base,
                  ((laxCommaEquivPi X).functor.map f i).hom a ≤ b ∧
                  x = ((laxCommaEquivPi X).functor.obj A i).val a }
              (((laxCommaEquivPi X).functor.obj B i).val b) := by
    intro i
    have : HasLocalBinaryMeets (ComponentFiber X i) := instHasLocalBinaryMeetsOfLocallyComplete
    constructor
    · intro hf
      exact ⟨laxComma_isRegularEpi_imp_preord hf, laxComma_isRegularEpi_imp_localLUB hf⟩
    · rintro ⟨hOrd, hLoc⟩
      refine laxComma_isRegularEpi_of_global_isLUB _ hOrd fun b ↦
        (hLoc b).isLUB_of_hasBinaryMeets ?_
      rintro _ ⟨a, ha, rfl⟩
      exact (((laxCommaEquivPi X).functor.map f i).le_val a).trans
        (((laxCommaEquivPi X).functor.obj B i).val.monotone ha)
  simp_rw [hcomp, forall_and]
  exact and_congr (preord_isRegularEpi_iff_components f).symm
    (part1_localLUB_iff_components f)

/-- **Section 4, Theorem `thm:stabregepi.2` (1) (necessity without global binary meets)**:
For any locally complete preorder `X`, every regular epimorphism `f : A ⟶ B` in
`LaxCommaPreord X` has a regular epimorphism `f.hom` in `Preord` and satisfies the local
fiberwise join condition, proved via reduction to connected components. -/
theorem thm_stabregepi2_part1_imp [IsLocallyComplete X] {A B : LaxCommaPreord X} (f : A ⟶ B)
    (hf : IsRegularEpi f) :
    IsRegularEpi f.hom ∧
      ∀ b : B.base,
        IsLocalLUB (B.val b) { x : X | ∃ a : A.base, f.hom a ≤ b ∧ x = A.val a } (B.val b) := by
  have hcomp := (laxComma_isRegularEpi_iff_components f).mp hf
  exact ⟨(preord_isRegularEpi_iff_components f).mpr fun i ↦
      laxComma_isRegularEpi_imp_preord (hcomp i),
    (part1_localLUB_iff_components f).mp fun i ↦
      laxComma_isRegularEpi_imp_localLUB (hcomp i)⟩

/-- **Section 4, Theorem `thm:stabregepi.2` (2) (descent morphisms)**:
For any locally complete preorder `X`, a morphism `f : A ⟶ B` in `LaxCommaPreord X` is a descent
morphism if and only if `f.hom` is a descent morphism in `Preord` and every `w ≤ B.val b` is the
local least upper bound of `{ localMeet w (A.val a) | f.hom a = b }` in `↓ B.val b`, proved by
componentwise transfer along `laxCommaEquivPi`. -/
theorem thm_stabregepi2_part2_descent [IsLocallyComplete X] {A B : LaxCommaPreord X}
    (f : A ⟶ B) :
    IsDescent f ↔
      IsDescent f.hom ∧
        ∀ (b : B.base) (w : X) (hw : w ≤ B.val b),
          IsLocalLUB (B.val b)
            { z : X | ∃ (a : A.base) (ha : f.hom a = b),
              z = localMeet hw ((f.le_val a).trans_eq (congrArg B.val ha)) } w := by
  rw [laxComma_isDescent_iff_components]
  simp_rw [laxComma_isDescent_iff, forall_and]
  exact and_congr (preord_isDescent_iff_components f).symm (part2_localLUB_iff_components f)

/-- **Section 4, Theorem `thm:stabregepi.2` (2) (pullback-stable regular epimorphisms via global
joins)**: For any locally complete preorder `X`, a morphism `f : A ⟶ B` in `LaxCommaPreord X` is a
pullback-stable regular epimorphism if and only if `f.hom` is a pullback-stable regular epimorphism
in `Preord` and every `w ≤ B.val b` is a global least upper bound of
`{ localMeet w (A.val a) | f.hom a = b }`, proved via componentwise transfer. -/
theorem thm_stabregepi2_part2_global [IsLocallyComplete X] {A B : LaxCommaPreord X}
    (f : A ⟶ B) :
    IsStableRegularEpi f ↔
      IsStableRegularEpi f.hom ∧
        ∀ (b : B.base) (w : X) (hw : w ≤ B.val b),
          IsLUB
            { z : X | ∃ (a : A.base) (ha : f.hom a = b),
              z = localMeet hw ((f.le_val a).trans_eq (congrArg B.val ha)) } w := by
  rw [laxComma_isStableRegularEpi_iff_components]
  simp_rw [laxComma_isStableRegularEpi_iff, forall_and]
  rw [← preord_isStableRegularEpi_iff_components f]
  refine and_congr_right fun hOrd ↦ ?_
  have hsurj : Function.Surjective f.hom := fun b ↦
    let ⟨a, _, _, ha, _⟩ := (preord_isStableRegularEpi_iff f.hom).mp hOrd b b le_rfl
    ⟨a, ha⟩
  exact part2_isLUB_iff_components f hsurj

/-- **Section 4, Theorem `thm:stabregepi.2` (2) (under global binary meets)**:
For a locally complete preorder `X` with global binary meets, a morphism `f : A ⟶ B` in
`LaxCommaPreord X` is a pullback-stable regular epimorphism if and only if `f.hom` is a
pullback-stable regular epimorphism in `Preord` and every `w ≤ B.val b` is a local least upper
bound of `{ localMeet w (A.val a) | f.hom a = b }` in `↓ B.val b`. -/
theorem thm_stabregepi2_part2_of_hasBinaryMeets [IsLocallyComplete X] [HasBinaryMeets X]
    {A B : LaxCommaPreord X} (f : A ⟶ B) :
    IsStableRegularEpi f ↔
      IsStableRegularEpi f.hom ∧
        ∀ (b : B.base) (w : X) (hw : w ≤ B.val b),
          IsLocalLUB (B.val b)
            { z : X | ∃ (a : A.base) (ha : f.hom a = b),
              z = localMeet hw ((f.le_val a).trans_eq (congrArg B.val ha)) } w := by
  rw [laxComma_isStableRegularEpi_iff_components]
  simp_rw [laxComma_isStableRegularEpi_iff_of_hasBinaryMeets, forall_and]
  exact and_congr (preord_isStableRegularEpi_iff_components f).symm
    (part2_localLUB_iff_components f)

end TheoremStabRegEpi2

section TheoremChar2

universe u
variable {X : Type u} [Preorder X]

/-- **Section 4, Theorem `thm:char.2` (with fiberwise join in condition (3))**:
For any locally complete preorder `X` (without assuming a global bottom element), a morphism
`f : A ⟶ B` in `LaxCommaPreord X` is an effective descent morphism if and only if:
1. `f.hom` is an effective descent morphism in `Preord`;
2. for all `b₀ ≤ b₁` in `B.base` and `w ≤ B.val b₀`, `w` is a local least upper bound of
   `{ localMeet w (A.val a₀) | a₀ ≤ a₁, f a₀ = b₀, f a₁ = b₁ }` in `↓ B.val b₀`;
3. every cocycle-compatible family `σ ≤ A.val` is recovered by its fiberwise local joins over
   `a ∈ f⁻¹(b)`.

Proved by decomposing along `laxCommaEquivPi` into connected components `ComponentFiber X i`
(each locally complete with a bottom element by `componentFiber_exists_bot`) and applying
`laxComma_isEffectiveDescent_iff` on each component. -/
theorem thm_char2 [IsLocallyComplete X] {A B : LaxCommaPreord X} (f : A ⟶ B) :
    IsEffectiveDescent f ↔
      IsEffectiveDescent f.hom ∧
      (∀ (b₀ b₁ : B.base) (_ : b₀ ≤ b₁) (w : X) (hw : w ≤ B.val b₀),
        IsLocalLUB (B.val b₀)
          { z : X | ∃ (a₀ a₁ : A.base) (_ : a₀ ≤ a₁) (h₀ : f.hom a₀ = b₀) (_ : f.hom a₁ = b₁),
            z = localMeet hw ((f.le_val a₀).trans_eq (congrArg B.val h₀)) } w) ∧
      (∀ (σ : A.base → X) (hσ : ∀ a, σ a ≤ A.val a),
        (∀ (b : B.base) (a a' : A.base) (ha : f.hom a = b) (ha' : f.hom a' = b),
          AntisymmRel (· ≤ ·)
            (localMeet ((hσ a').trans ((f.le_val a').trans_eq (congrArg B.val ha')))
              ((f.le_val a).trans_eq (congrArg B.val ha)))
            (localMeet ((f.le_val a').trans_eq (congrArg B.val ha'))
              ((hσ a).trans ((f.le_val a).trans_eq (congrArg B.val ha))))) →
        ∀ (b : B.base) (a' : A.base) (ha' : f.hom a' = b),
          AntisymmRel (· ≤ ·)
            (localMeet ((f.le_val a').trans_eq (congrArg B.val ha'))
              (localSup_le_bound (B.val b) { x : X | ∃ a : A.base, f.hom a = b ∧ x = σ a }))
            (σ a')) := by
  rw [laxComma_isEffectiveDescent_iff_components]
  simp_rw [laxComma_isEffectiveDescent_iff, forall_and]
  exact and_congr (preord_isEffectiveDescent_iff_components f).symm
    (and_congr (char2_cond2_iff_components f) (char2_cond3_iff_components f))

end TheoremChar2

section ErratumThreeCounterexample

/-- **Erratum 3 counterexample (`main.tex` lines 988 and 1097)**:
On `X = Fin 2` (a finite Boolean algebra / complete linear order) with `A = B` the two-point
discrete preorder on `Bool` weighted constantly by `1 : Fin 2` and `f = 𝟙 A`, the morphism `f` is
an effective descent morphism in `LaxCommaPreord (Fin 2)` and the family `σ` sending `false` to `0`
and `true` to `1` satisfies the descent cocycle condition, yet the printed global join over all
`a ∈ A` (rather than over the fiber `a ∈ f⁻¹(b)`) fails to recover `σ` at `b = false`. -/
theorem not_printed_thm_char2_part3 :
    ∃ (A B : LaxCommaPreord (Fin 2)) (f : A ⟶ B),
      IsEffectiveDescent f ∧
      ∃ (σ : A.base → Fin 2) (hσ : ∀ a, σ a ≤ A.val a),
        (∀ (b : B.base) (a a' : A.base) (ha : f.hom a = b) (ha' : f.hom a' = b),
          AntisymmRel (· ≤ ·)
            (localMeet ((hσ a').trans ((f.le_val a').trans_eq (congrArg B.val ha')))
              ((f.le_val a).trans_eq (congrArg B.val ha)))
            (localMeet ((f.le_val a').trans_eq (congrArg B.val ha'))
              ((hσ a).trans ((f.le_val a).trans_eq (congrArg B.val ha))))) ∧
        ∃ (b : B.base) (a' : A.base) (ha' : f.hom a' = b),
          ¬ AntisymmRel (· ≤ ·)
            (localMeet ((f.le_val a').trans_eq (congrArg B.val ha'))
              (localSup_le_bound (B.val b) { x : Fin 2 | ∃ a : A.base, x = σ a }))
            (σ a') := by
  let discBool : Preorder Bool :=
    { le := (· = ·)
      lt := fun _ _ ↦ False
      le_refl := fun _ ↦ rfl
      le_trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
      lt_iff_le_not_ge := fun a b ↦ ⟨False.elim, fun ⟨h₁, h₂⟩ ↦ h₂ h₁.symm⟩ }
  let A : LaxCommaPreord (Fin 2) :=
    { base := @Preord.of Bool discBool
      val := ⟨fun _ ↦ (1 : Fin 2), fun _ _ _ ↦ le_rfl⟩ }
  let f : A ⟶ A := 𝟙 A
  have hf : IsEffectiveDescent f := IsEffectiveDescent.of_isIso f
  let σ : A.base → Fin 2 := fun b ↦ if b then 1 else 0
  have hσ : ∀ a : A.base, σ a ≤ A.val a := fun a ↦ by
    cases a <;> decide
  have hCompat : ∀ (b : A.base) (a a' : A.base) (ha : f.hom a = b) (ha' : f.hom a' = b),
      AntisymmRel (· ≤ ·)
        (localMeet ((hσ a').trans ((f.le_val a').trans_eq (congrArg A.val ha')))
          ((f.le_val a).trans_eq (congrArg A.val ha)))
        (localMeet ((f.le_val a').trans_eq (congrArg A.val ha'))
          ((hσ a).trans ((f.le_val a).trans_eq (congrArg A.val ha)))) := by
    intro b a a' ha ha'
    have ha_eq : a = b := ha
    have ha'_eq : a' = b := ha'
    subst ha_eq
    subst ha'_eq
    exact localMeet_comm_antisymmRel _ _
  refine ⟨A, A, f, hf, σ, hσ, hCompat, false, false, rfl, fun hrel ↦ ?_⟩
  let S : Set (Fin 2) := { x : Fin 2 | ∃ a : A.base, x = σ a }
  have hS_le : ∀ x ∈ S, x ≤ A.val false := by
    rintro x ⟨a, rfl⟩
    exact hσ a
  have h1_mem : (1 : Fin 2) ∈ S := ⟨true, rfl⟩
  have h1_le_sup : (1 : Fin 2) ≤ localSup (A.val false) S :=
    le_localSup hS_le h1_mem
  have h1_le_meet : (1 : Fin 2) ≤
      localMeet ((f.le_val false).trans_eq (congrArg A.val (rfl : f.hom false = false)))
        (localSup_le_bound (A.val false) S) :=
    le_localMeet _ _ le_rfl h1_le_sup
  have h1_le_0 : (1 : Fin 2) ≤ 0 := h1_le_meet.trans hrel.1
  exact absurd h1_le_0 (by decide)

end ErratumThreeCounterexample

section Section4Corollary

universe u
variable {X : Type u} [Preorder X]

/-- **Section 4, Corollary**:
For any locally complete, locally cartesian closed preorder `X` (without assuming a global bottom
element), a morphism `f : A ⟶ B` in `LaxCommaPreord X` is an effective descent morphism if and only
if `f.hom` is an effective descent morphism in `Preord` and for every `b₀ ≤ b₁` in `B.base`,
`B.val b₀` is a local least upper bound of `{ A.val a₀ | a₀ ≤ a₁, f a₀ = b₀, f a₁ = b₁ }` in
`↓ B.val b₀`, proved by componentwise transfer via `laxCommaEquivPi` and
`instIsLocallyCartesianClosedComponentFiber`. -/
theorem sec4_cor_isEffectiveDescent_iff [IsLocallyComplete X] [IsLocallyCartesianClosed X]
    {A B : LaxCommaPreord X} (f : A ⟶ B) :
    IsEffectiveDescent f ↔
      IsEffectiveDescent f.hom ∧
        ∀ (b₀ b₁ : B.base) (_ : b₀ ≤ b₁),
          IsLocalLUB (B.val b₀)
            { z : X | ∃ (a₀ a₁ : A.base) (_ : a₀ ≤ a₁),
              f.hom a₀ = b₀ ∧ f.hom a₁ = b₁ ∧ z = A.val a₀ } (B.val b₀) := by
  rw [laxComma_isEffectiveDescent_iff_components]
  simp_rw [laxComma_isEffectiveDescent_iff_of_locallyCartesianClosed, forall_and]
  exact and_congr (preord_isEffectiveDescent_iff_components f).symm (cor_cond2_iff_components f)

end Section4Corollary

end Papers.arxiv_2407_08573
