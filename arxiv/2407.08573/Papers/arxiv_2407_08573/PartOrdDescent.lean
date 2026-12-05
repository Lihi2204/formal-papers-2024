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

public import PaperLib.CategoryTheory.RegularCategory.EffectiveDescent
public import PaperLib.CategoryTheory.RegularCategory.DescentMorphism
public import Papers.arxiv_2407_08573.Defs

import Mathlib.Data.Fin.Basic
import Papers.arxiv_2407_08573.FamilialDescent
import Papers.arxiv_2407_08573.PreorderDescent

/-!
# Regular Epimorphisms and Descent in `PartOrd`

This module formalizes regular epimorphisms, pullback-stable regular epimorphisms, descent
morphisms, and effective descent morphisms in `PartOrd.{u}` ($\mathsf{Pos}$), including
Appendix A, Lemma `lem:ap` of *Effective descent morphisms of ordered families*
(`arXiv:2407.08573`), under standard Lean axioms:

1. `partOrd_isRegularEpi_iff`: a monotone map `f : A ⟶ B` in `PartOrd.{u}` is a regular
   epimorphism if and only if it is surjective and the partial order on `B` is the
   reflexive-transitive closure of the image of `≤` on `A`.
2. `partOrd_isStableRegularEpi_iff`, `partOrd_isDescent_iff`, and
   `partOrd_isDescent_iff_isStableRegularEpi`: descent morphisms in `PartOrd.{u}` coincide with
   pullback-stable regular epimorphisms and are characterized by lifting comparable pairs
   `b₀ ≤ b₁`.
3. **Appendix A, Lemma `lem:ap`** (`isEffectiveDescent_partOrd_iff_preord` and
   `partOrd_isEffectiveDescent_iff`): the full embedding `forget₂ PartOrd.{u} Preord.{u}` both
   preserves and reflects effective descent morphisms, so effective descent morphisms in
   `PartOrd.{u}` are precisely the monotone maps lifting every composable chain `b₀ ≤ b₁ ≤ b₂`.

## Main declarations
- `Papers.arxiv_2407_08573.partOrd_isRegularEpi_iff`
- `Papers.arxiv_2407_08573.partOrd_isStableRegularEpi_iff`
- `Papers.arxiv_2407_08573.partOrd_isDescent_iff`
- `Papers.arxiv_2407_08573.partOrd_isDescent_iff_isStableRegularEpi`
- `Papers.arxiv_2407_08573.isEffectiveDescent_partOrd_iff_preord`
- `Papers.arxiv_2407_08573.partOrd_isEffectiveDescent_iff`

## Source correspondence
Matches `main.tex` (`arXiv:2407.08573`):
- Appendix A (lines 1025--1050): Lemma `lem:ap` and the characterization of effective descent
  morphisms in `PartOrd`.

## Formalization Notes
None.
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Functor

namespace Papers.arxiv_2407_08573

open scoped Papers.arxiv_2407_08573

attribute [local instance] IsCartesianClosedPreorder.hasBinaryMeets
attribute [local instance] IsLocallyCartesianClosed.iic_cartesianClosed
section AuxiliaryPosetCarriers

universe u

private structure IndiscreteBool : Type u where
  val : ULift.{u} Bool

private instance : Preorder IndiscreteBool.{u} where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

private structure DoubledPoset (B : Type u) (b₀ : B) : Type u where
  val : B ⊕ ULift.{u} PUnit

private instance {B : Type u} [PartialOrder B] {b₀ : B} : PartialOrder (DoubledPoset B b₀) where
  le p q :=
    match p.val, q.val with
    | Sum.inl x, Sum.inl y => x ≤ y
    | Sum.inl x, Sum.inr _ => x < b₀
    | Sum.inr _, Sum.inl y => b₀ < y
    | Sum.inr _, Sum.inr _ => True
  le_refl p := by
    rcases p with ⟨x | u⟩
    · exact le_rfl
    · trivial
  le_trans p q r hpq hqr := by
    rcases p with ⟨x | u⟩ <;> rcases q with ⟨y | v⟩ <;> rcases r with ⟨z | w⟩
    · exact le_trans hpq hqr
    · exact lt_of_le_of_lt hpq hqr
    · exact le_of_lt (lt_trans hpq hqr)
    · exact hpq
    · exact lt_of_lt_of_le hpq hqr
    · trivial
    · exact hqr
    · trivial
  le_antisymm p q hpq hqp := by
    rcases p with ⟨x | ⟨u⟩⟩ <;> rcases q with ⟨y | ⟨v⟩⟩
    · exact congrArg (fun t ↦ DoubledPoset.mk (Sum.inl t)) (le_antisymm hpq hqp)
    · exact (lt_asymm hpq hqp).elim
    · exact (lt_asymm hqp hpq).elim
    · cases u; cases v; rfl

private structure DiscreteFin2 : Type u where
  val : ULift.{u} (Fin 2)

private instance : PartialOrder DiscreteFin2.{u} where
  le a b := a.val = b.val
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm a b h _ := by cases a; cases b; congr

private structure LinearFin2 : Type u where
  val : ULift.{u} (Fin 2)

private instance : PartialOrder LinearFin2.{u} where
  le a b := a.val.down ≤ b.val.down
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm a b h₁ h₂ := by
    cases a with
    | mk a =>
      cases b with
      | mk b =>
        cases a; cases b
        congr
        exact le_antisymm h₁ h₂

private def fin2Map {B : Type u} (b₀ b₁ : B) (i : Fin 2) : B :=
  match i with
  | ⟨0, _⟩ => b₀
  | ⟨1, _⟩ => b₁

private lemma fin2Map_mono {B : Type u} [Preorder B] {b₀ b₁ : B} (h : b₀ ≤ b₁) :
    Monotone (fun x : LinearFin2.{u} ↦ fin2Map b₀ b₁ x.val.down) := by
  rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ hij
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact h
  · exact absurd hij (by decide)
  · exact le_rfl

private def fin3Map {B : Type u} (b₀ b₁ b₂ : B) (i : Fin 3) : B :=
  match i with
  | ⟨0, _⟩ => b₀
  | ⟨1, _⟩ => b₁
  | ⟨2, _⟩ => b₂

private structure Chain3Carrier {A B : Type u} (f : A → B) (b₀ b₁ b₂ : B) : Type u where
  idx : ULift.{u} (Fin 3)
  pt : A
  eq : fin3Map b₀ b₁ b₂ idx.down = f pt

@[instance_reducible]
private def chain3PartialOrder {A B : Type u} [PartialOrder A] {f : A → B} {b₀ b₁ b₂ : B}
    (hno : ¬ ∃ a₀ a₁ a₂ : A, a₀ ≤ a₁ ∧ a₁ ≤ a₂ ∧ f a₀ = b₀ ∧ f a₁ = b₁ ∧ f a₂ = b₂) :
    PartialOrder (Chain3Carrier f b₀ b₁ b₂) where
  le p q := p.idx.down ≤ q.idx.down ∧ p.pt ≤ q.pt ∧ ¬(p.idx.down = 0 ∧ q.idx.down = 2)
  le_refl p := ⟨le_rfl, le_rfl, fun ⟨h₀, h₂⟩ ↦ by rw [h₀] at h₂; exact absurd h₂ (by decide)⟩
  le_trans p q r hpq hqr := by
    refine ⟨hpq.1.trans hqr.1, hpq.2.1.trans hqr.2.1, fun ⟨hp0, hr2⟩ ↦ ?_⟩
    rcases q with ⟨⟨qi⟩, qa, hqeq⟩
    fin_cases qi
    · exact hqr.2.2 ⟨rfl, hr2⟩
    · refine hno ⟨p.pt, qa, r.pt, hpq.2.1, hqr.2.1, ?_, ?_, ?_⟩
      · rw [← p.eq, hp0]; rfl
      · rw [← hqeq]; rfl
      · rw [← r.eq, hr2]; rfl
    · exact hpq.2.2 ⟨hp0, rfl⟩
  le_antisymm p q hpq hqp := by
    rcases p with ⟨⟨pi⟩, pa, hp⟩
    rcases q with ⟨⟨qi⟩, qa, hq⟩
    have hi : pi = qi := le_antisymm hpq.1 hqp.1
    have ha : pa = qa := le_antisymm hpq.2.1 hqp.2.1
    subst hi; subst ha; rfl

private lemma exists_rel_zero_one_of_reflTransGen
    {R : LinearFin2.{u} → LinearFin2.{u} → Prop}
    (h : Relation.ReflTransGen R ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) : R ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ := by
  have haux : ∀ y : LinearFin2.{u}, Relation.ReflTransGen R ⟨⟨0⟩⟩ y →
      y = ⟨⟨1⟩⟩ → R ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ := fun y hy ↦ by
    induction hy with
    | refl =>
      intro h01
      exact absurd (congrArg (fun z : LinearFin2.{u} ↦ z.val.down) h01) (by decide)
    | @tail b c _ hbc ih =>
      intro hc
      subst hc
      rcases b with ⟨⟨bi⟩⟩
      fin_cases bi
      · exact hbc
      · exact ih rfl
  exact haux ⟨⟨1⟩⟩ h rfl

end AuxiliaryPosetCarriers

section PartOrdDescent

universe u

private lemma partOrd_hom_congr {X Y : PartOrd.{u}} {f g : X ⟶ Y} (h : f = g) (x : X) :
    f x = g x := congrArg (fun k : X ⟶ Y ↦ k x) h

private noncomputable def partOrdPullbackIso {A B C : PartOrd.{u}} (f : A ⟶ B) (g : C ⟶ B) :
    Limits.pullback f g ≅ PartOrd.of { p : A × C // f p.1 = g p.2 } :=
  limit.isoLimitCone ⟨partOrdPullbackCone f g, partOrdIsLimitPullbackCone f g⟩

private lemma partOrdPullbackIso_hom_fst {A B C : PartOrd.{u}} (f : A ⟶ B) (g : C ⟶ B)
    (w : ↥(Limits.pullback f g)) :
    ((partOrdPullbackIso f g).hom w).1.1 = Limits.pullback.fst f g w :=
  partOrd_hom_congr
    (limit.isoLimitCone_hom_π ⟨partOrdPullbackCone f g, partOrdIsLimitPullbackCone f g⟩
      WalkingCospan.left) w

private lemma partOrdPullbackIso_hom_snd {A B C : PartOrd.{u}} (f : A ⟶ B) (g : C ⟶ B)
    (w : ↥(Limits.pullback f g)) :
    ((partOrdPullbackIso f g).hom w).1.2 = Limits.pullback.snd f g w :=
  partOrd_hom_congr
    (limit.isoLimitCone_hom_π ⟨partOrdPullbackCone f g, partOrdIsLimitPullbackCone f g⟩
      WalkingCospan.right) w

private noncomputable def partOrdPullbackMk {A B C : PartOrd.{u}} (f : A ⟶ B) (g : C ⟶ B)
    (a : A) (c : C) (h : f a = g c) : ↥(Limits.pullback f g) :=
  (partOrdPullbackIso f g).inv ⟨(a, c), h⟩

private lemma partOrdPullbackMk_fst {A B C : PartOrd.{u}} (f : A ⟶ B) (g : C ⟶ B)
    (a : A) (c : C) (h : f a = g c) :
    Limits.pullback.fst f g (partOrdPullbackMk f g a c h) = a := by
  rw [← partOrdPullbackIso_hom_fst, partOrdPullbackMk, PartOrd.hom_inv_apply]

private lemma partOrdPullbackMk_snd {A B C : PartOrd.{u}} (f : A ⟶ B) (g : C ⟶ B)
    (a : A) (c : C) (h : f a = g c) :
    Limits.pullback.snd f g (partOrdPullbackMk f g a c h) = c := by
  rw [← partOrdPullbackIso_hom_snd, partOrdPullbackMk, PartOrd.hom_inv_apply]

private lemma partOrdPullback_cond {A B C : PartOrd.{u}} (f : A ⟶ B) (g : C ⟶ B)
    (w : ↥(Limits.pullback f g)) :
    f (Limits.pullback.fst f g w) = g (Limits.pullback.snd f g w) :=
  partOrd_hom_congr (Limits.pullback.condition (f := f) (g := g)) w

private lemma partOrdPullback_le_iff {A B C : PartOrd.{u}} {f : A ⟶ B} {g : C ⟶ B}
    {w₁ w₂ : ↥(Limits.pullback f g)} :
    w₁ ≤ w₂ ↔
      Limits.pullback.fst f g w₁ ≤ Limits.pullback.fst f g w₂ ∧
        Limits.pullback.snd f g w₁ ≤ Limits.pullback.snd f g w₂ := by
  refine ⟨fun h ↦ ⟨(Limits.pullback.fst f g).hom.monotone h,
    (Limits.pullback.snd f g).hom.monotone h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [← PartOrd.inv_hom_apply (partOrdPullbackIso f g) w₁,
    ← PartOrd.inv_hom_apply (partOrdPullbackIso f g) w₂]
  refine (partOrdPullbackIso f g).inv.hom.monotone ⟨?_, ?_⟩
  · rwa [partOrdPullbackIso_hom_fst, partOrdPullbackIso_hom_fst]
  · rwa [partOrdPullbackIso_hom_snd, partOrdPullbackIso_hom_snd]

private lemma partOrd_isRegularEpi_surjective {A B : PartOrd.{u}} (f : A ⟶ B) [IsRegularEpi f] :
    Function.Surjective f := by
  classical
  have : Epi f := (IsRegularEpi.getStruct f).epi
  intro b₀
  by_contra hnot
  let h₁ : B ⟶ PartOrd.of (DoubledPoset B b₀) :=
    PartOrd.ofHom ⟨fun x ↦ ⟨Sum.inl x⟩, fun _ _ h ↦ h⟩
  let h₂ : B ⟶ PartOrd.of (DoubledPoset B b₀) :=
    PartOrd.ofHom
      ⟨fun x ↦ if x = b₀ then ⟨Sum.inr ⟨PUnit.unit⟩⟩ else ⟨Sum.inl x⟩,
        fun x y hxy ↦ by
          by_cases hx : x = b₀ <;> by_cases hy : y = b₀
          · simp [hx, hy]
          · simp only [hx, hy, ↓reduceIte]
            exact lt_of_le_of_ne (hx ▸ hxy) (Ne.symm hy)
          · simp only [hx, hy, ↓reduceIte]
            exact lt_of_le_of_ne (hy ▸ hxy) hx
          · simp only [hx, hy, ↓reduceIte]
            exact hxy⟩
  have heq : h₁ = h₂ := (cancel_epi f).mp (PartOrd.ext fun a ↦ by
    have hne : f a ≠ b₀ := fun h ↦ hnot ⟨a, h⟩
    change (⟨Sum.inl (f a)⟩ : DoubledPoset B b₀) =
      if f a = b₀ then ⟨Sum.inr ⟨PUnit.unit⟩⟩ else ⟨Sum.inl (f a)⟩
    simp [hne])
  have hb := partOrd_hom_congr heq b₀
  change (⟨Sum.inl b₀⟩ : DoubledPoset B b₀) =
    if b₀ = b₀ then ⟨Sum.inr ⟨PUnit.unit⟩⟩ else ⟨Sum.inl b₀⟩ at hb
  simp at hb

private structure ReflTransPoset {B : Type u} [PartialOrder B] {R : B → B → Prop}
    (hR : ∀ {x y : B}, Relation.ReflTransGen R x y → x ≤ y) : Type u where
  val : B

private instance {B : Type u} [PartialOrder B] {R : B → B → Prop}
    {hR : ∀ {x y : B}, Relation.ReflTransGen R x y → x ≤ y} :
    PartialOrder (ReflTransPoset hR) where
  le a b := Relation.ReflTransGen R a.val b.val
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm a b h₁ h₂ := by
    cases a; cases b
    exact congrArg ReflTransPoset.mk (le_antisymm (hR h₁) (hR h₂))

private lemma partOrd_isRegularEpi_reflTransGen {A B : PartOrd.{u}} (f : A ⟶ B) [IsRegularEpi f]
    {b₀ b₁ : B} (hb : b₀ ≤ b₁) :
    Relation.ReflTransGen
      (fun x y : B ↦ ∃ a₀ a₁ : A, a₀ ≤ a₁ ∧ f a₀ = x ∧ f a₁ = y) b₀ b₁ := by
  let R : B → B → Prop := fun x y ↦ ∃ a₀ a₁ : A, a₀ ≤ a₁ ∧ f a₀ = x ∧ f a₁ = y
  have hR_le : ∀ {x y : B}, Relation.ReflTransGen R x y → x ≤ y := fun h ↦ by
    induction h with
    | refl => exact le_rfl
    | @tail u v _ huv ih =>
      obtain ⟨a₀, a₁, ha, hu, hv⟩ := huv
      exact ih.trans (hu ▸ hv ▸ f.hom.monotone ha)
  let B' : PartOrd.{u} := PartOrd.of (ReflTransPoset (R := R) hR_le)
  let f' : A ⟶ B' := PartOrd.ofHom ⟨fun a ↦ ⟨f a⟩, fun a₀ a₁ h ↦
    Relation.ReflTransGen.single ⟨a₀, a₁, h, rfl, rfl⟩⟩
  obtain ⟨hc⟩ := (isRegularEpi_iff_isColimit_kernelPair f).mp inferInstance
  have hcond : Limits.pullback.fst f f ≫ f' = Limits.pullback.snd f f ≫ f' :=
    PartOrd.ext fun w ↦ by
      change (⟨f (Limits.pullback.fst f f w)⟩ : ReflTransPoset (R := R) hR_le) =
        ⟨f (Limits.pullback.snd f f w)⟩
      exact congrArg ReflTransPoset.mk (partOrdPullback_cond f f w)
  let d : B ⟶ B' := Cofork.IsColimit.desc hc f' hcond
  have hd_fac : f ≫ d = f' := Cofork.IsColimit.π_desc hc
  have hsurj : Function.Surjective f := partOrd_isRegularEpi_surjective f
  have hd_id : ∀ b : B, (d b).val = b := fun b ↦ by
    obtain ⟨a, rfl⟩ := hsurj b
    exact congrArg ReflTransPoset.val (partOrd_hom_congr hd_fac a)
  have hmono : Relation.ReflTransGen R (d b₀).val (d b₁).val := d.hom.monotone hb
  rwa [hd_id b₀, hd_id b₁] at hmono

/-- A morphism `f : A ⟶ B` in `PartOrd.{u}` is a regular epimorphism if and only if `f` is
surjective and the partial order on `B` is the reflexive-transitive closure of the image of `≤`
on `A`. -/
theorem partOrd_isRegularEpi_iff {A B : PartOrd.{u}} (f : A ⟶ B) :
    IsRegularEpi f ↔
      Function.Surjective f ∧
        ∀ b₀ b₁ : B, b₀ ≤ b₁ →
          Relation.ReflTransGen
            (fun x y : B ↦ ∃ a₀ a₁ : A, a₀ ≤ a₁ ∧ f a₀ = x ∧ f a₁ = y) b₀ b₁ := by
  constructor
  · intro hf
    exact ⟨partOrd_isRegularEpi_surjective f, fun _ _ h ↦ partOrd_isRegularEpi_reflTransGen f h⟩
  · rintro ⟨hsurj, hrt⟩
    rw [isRegularEpi_iff_isColimit_kernelPair]
    refine ⟨Cofork.IsColimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm ↦ ?_)⟩
    · have hfib : ∀ {a₁ a₂ : A}, f a₁ = f a₂ → s.π a₁ = s.π a₂ := fun {a₁ a₂} heq ↦ by
        have hc := partOrd_hom_congr s.condition (partOrdPullbackMk f f a₁ a₂ heq)
        change s.π (Limits.pullback.fst f f _) = s.π (Limits.pullback.snd f f _) at hc
        rwa [partOrdPullbackMk_fst, partOrdPullbackMk_snd] at hc
      refine PartOrd.ofHom ⟨fun b ↦ s.π (hsurj b).choose, fun b₀ b₁ hle ↦ ?_⟩
      have hchain := hrt b₀ b₁ hle
      clear hle
      induction hchain with
      | refl => exact le_rfl
      | @tail x y _ hxy ih =>
        obtain ⟨a₀, a₁, ha, hx, hy⟩ := hxy
        refine ih.trans ?_
        dsimp only
        rw [hfib ((hsurj x).choose_spec.trans hx.symm), hfib ((hsurj y).choose_spec.trans hy.symm)]
        exact s.π.hom.monotone ha
    · apply PartOrd.ext
      intro a
      have hc := partOrd_hom_congr s.condition
        (partOrdPullbackMk f f (hsurj (f a)).choose a (hsurj (f a)).choose_spec)
      change s.π (Limits.pullback.fst f f _) = s.π (Limits.pullback.snd f f _) at hc
      rwa [partOrdPullbackMk_fst, partOrdPullbackMk_snd] at hc
    · apply PartOrd.ext
      intro b
      obtain ⟨a, rfl⟩ := hsurj b
      have hma := partOrd_hom_congr hm a
      have hc := partOrd_hom_congr s.condition
        (partOrdPullbackMk f f (hsurj (f a)).choose a (hsurj (f a)).choose_spec)
      change s.π (Limits.pullback.fst f f _) = s.π (Limits.pullback.snd f f _) at hc
      rw [partOrdPullbackMk_fst, partOrdPullbackMk_snd] at hc
      exact hma.trans hc.symm

/-- A morphism `f : A ⟶ B` in `PartOrd.{u}` is a pullback-stable regular epimorphism if and only
if every comparable pair `b₀ ≤ b₁` in `B` lifts to a comparable pair `a₀ ≤ a₁` in `A`. -/
theorem partOrd_isStableRegularEpi_iff {A B : PartOrd.{u}} (f : A ⟶ B) :
    IsStableRegularEpi f ↔
      ∀ b₀ b₁ : B, b₀ ≤ b₁ → ∃ a₀ a₁ : A, a₀ ≤ a₁ ∧ f a₀ = b₀ ∧ f a₁ = b₁ := by
  rw [isStableRegularEpi_iff_forall_pullback_fst]
  constructor
  · intro hf b₀ b₁ hb
    let g : PartOrd.of LinearFin2.{u} ⟶ B :=
      PartOrd.ofHom ⟨fun x ↦ fin2Map b₀ b₁ x.val.down, fin2Map_mono hb⟩
    have : IsRegularEpi (Limits.pullback.fst g f) := hf g
    have hrt := partOrd_isRegularEpi_reflTransGen (Limits.pullback.fst g f)
      (show (⟨⟨0⟩⟩ : LinearFin2.{u}) ≤ ⟨⟨1⟩⟩ from by decide)
    obtain ⟨w₀, w₁, hw, h₀, h₁⟩ := exists_rel_zero_one_of_reflTransGen hrt
    refine ⟨Limits.pullback.snd g f w₀, Limits.pullback.snd g f w₁,
      (Limits.pullback.snd g f).hom.monotone hw, ?_, ?_⟩
    · have hc := (partOrdPullback_cond g f w₀).symm
      rw [h₀] at hc; exact hc
    · have hc := (partOrdPullback_cond g f w₁).symm
      rw [h₁] at hc; exact hc
  · intro hf Z g
    have hlift : ∀ z₀ z₁ : Z, z₀ ≤ z₁ →
        ∃ w₀ w₁ : ↥(Limits.pullback g f), w₀ ≤ w₁ ∧
          Limits.pullback.fst g f w₀ = z₀ ∧ Limits.pullback.fst g f w₁ = z₁ := by
      intro z₀ z₁ hz
      obtain ⟨a₀, a₁, ha, h₀, h₁⟩ := hf (g z₀) (g z₁) (g.hom.monotone hz)
      refine ⟨partOrdPullbackMk g f z₀ a₀ h₀.symm, partOrdPullbackMk g f z₁ a₁ h₁.symm,
        partOrdPullback_le_iff.mpr ?_, partOrdPullbackMk_fst _ _ _ _ _,
        partOrdPullbackMk_fst _ _ _ _ _⟩
      rw [partOrdPullbackMk_fst, partOrdPullbackMk_fst, partOrdPullbackMk_snd,
        partOrdPullbackMk_snd]
      exact ⟨hz, ha⟩
    exact (partOrd_isRegularEpi_iff (Limits.pullback.fst g f)).mpr
      ⟨fun z ↦ let ⟨w, _, _, hw, _⟩ := hlift z z le_rfl; ⟨w, hw⟩,
        fun z₀ z₁ hz ↦ Relation.ReflTransGen.single (hlift z₀ z₁ hz)⟩

/-- **Descent morphisms in `PartOrd`**: A morphism `f : A ⟶ B` in `PartOrd.{u}` is a descent
morphism if and only if every comparable pair `b₀ ≤ b₁` in `B` lifts to a comparable pair
`a₀ ≤ a₁` in `A`. -/
theorem partOrd_isDescent_iff {A B : PartOrd.{u}} (f : A ⟶ B) :
    IsDescent f ↔
      ∀ b₀ b₁ : B, b₀ ≤ b₁ → ∃ a₀ a₁ : A, a₀ ≤ a₁ ∧ f a₀ = b₀ ∧ f a₁ = b₁ := by
  constructor
  · intro hDesc
    have hSlice := (isDescent_iff_slice_coequalizer f).mp hDesc
    have hsurj : Function.Surjective f := fun b ↦ by
      by_contra hnot
      let X₀ : Over B := Over.mk (PartOrd.ofHom ⟨fun _ : ULift.{u} PUnit ↦ b, fun _ _ _ ↦ le_rfl⟩)
      let W : Over B := Over.mk (PartOrd.ofHom ⟨fun _ : DiscreteFin2.{u} ↦ b, fun _ _ _ ↦ le_rfl⟩)
      let u₀ : X₀ ⟶ W := Over.homMk
        (PartOrd.ofHom ⟨fun _ ↦ ⟨⟨0⟩⟩, fun _ _ _ ↦ rfl⟩) (PartOrd.ext fun _ ↦ rfl)
      let u₁ : X₀ ⟶ W := Over.homMk
        (PartOrd.ofHom ⟨fun _ ↦ ⟨⟨1⟩⟩, fun _ _ _ ↦ rfl⟩) (PartOrd.ext fun _ ↦ rfl)
      have heq : (Over.mapPullbackAdj f).counit.app X₀ ≫ u₁ =
          (Over.mapPullbackAdj f).counit.app X₀ ≫ u₀ :=
        Over.OverMorphism.ext (PartOrd.ext fun w ↦ by
          exfalso
          exact hnot ⟨Limits.pullback.snd X₀.hom f w, (partOrdPullback_cond X₀.hom f w).symm⟩)
      obtain ⟨_, _, huniq⟩ := hSlice X₀ W ((Over.mapPullbackAdj f).counit.app X₀ ≫ u₀)
        (fun _ _ _ h ↦ by rw [← assoc, h, assoc])
      have hu : u₀ = u₁ := (huniq u₀ rfl).trans (huniq u₁ heq).symm
      have h01 := partOrd_hom_congr (congrArg Over.Hom.left hu) ⟨PUnit.unit⟩
      change (⟨⟨0⟩⟩ : DiscreteFin2.{u}) = ⟨⟨1⟩⟩ at h01
      exact absurd (congrArg (fun x : DiscreteFin2.{u} ↦ x.val.down) h01) (by decide)
    intro b₀ b₁ hb
    by_contra hno
    let Y : Over B := Over.mk (PartOrd.ofHom
      ⟨fun x : LinearFin2.{u} ↦ fin2Map b₀ b₁ x.val.down, fin2Map_mono hb⟩)
    let W : Over B := Over.mk (PartOrd.ofHom
      ⟨fun x : DiscreteFin2.{u} ↦ fin2Map b₀ b₁ x.val.down,
        fun x₁ x₂ h ↦ by
          have heq : x₁.val = x₂.val := h
          dsimp only; rw [heq]⟩)
    have hε : ((Over.mapPullbackAdj f).counit.app Y).left = Limits.pullback.fst Y.hom f := by
      rw [Over.mapPullbackAdj_counit_app]; rfl
    have he_mono : Monotone (fun w : ↥(Limits.pullback Y.hom f) ↦
        (⟨(Limits.pullback.fst Y.hom f w).val⟩ : DiscreteFin2.{u})) := by
      intro w₁ w₂ hw
      have hfst : (Limits.pullback.fst Y.hom f w₁).val.down ≤
          (Limits.pullback.fst Y.hom f w₂).val.down := (Limits.pullback.fst Y.hom f).hom.monotone hw
      have hsnd := (Limits.pullback.snd Y.hom f).hom.monotone hw
      change (Limits.pullback.fst Y.hom f w₁).val = (Limits.pullback.fst Y.hom f w₂).val
      rcases h₁ : (Limits.pullback.fst Y.hom f w₁).val with ⟨i₁⟩
      rcases h₂ : (Limits.pullback.fst Y.hom f w₂).val with ⟨i₂⟩
      rw [h₁, h₂] at hfst
      fin_cases i₁ <;> fin_cases i₂
      · rfl
      · exfalso
        refine hno ⟨Limits.pullback.snd Y.hom f w₁, Limits.pullback.snd Y.hom f w₂, hsnd, ?_, ?_⟩
        · have hc := (partOrdPullback_cond Y.hom f w₁).symm
          change f _ = fin2Map b₀ b₁ (Limits.pullback.fst Y.hom f w₁).val.down at hc
          rw [h₁] at hc; exact hc
        · have hc := (partOrdPullback_cond Y.hom f w₂).symm
          change f _ = fin2Map b₀ b₁ (Limits.pullback.fst Y.hom f w₂).val.down at hc
          rw [h₂] at hc; exact hc
      · exact absurd hfst (by decide)
      · rfl
    let e : (Over.map f).obj ((Over.pullback f).obj Y) ⟶ W :=
      Over.homMk (PartOrd.ofHom ⟨fun w ↦ ⟨(Limits.pullback.fst Y.hom f w).val⟩, he_mono⟩)
        (PartOrd.ext fun w ↦ partOrdPullback_cond Y.hom f w)
    obtain ⟨u, hu, _⟩ := hSlice Y W e (fun Z g₁ g₂ hg ↦ by
      apply Over.OverMorphism.ext
      apply PartOrd.ext
      intro z
      have hgz := partOrd_hom_congr (congrArg Over.Hom.left hg) z
      change ((Over.mapPullbackAdj f).counit.app Y).left (g₁.left z) =
        ((Over.mapPullbackAdj f).counit.app Y).left (g₂.left z) at hgz
      rw [hε] at hgz
      change (⟨(Limits.pullback.fst Y.hom f (g₁.left z)).val⟩ : DiscreteFin2.{u}) =
        ⟨(Limits.pullback.fst Y.hom f (g₂.left z)).val⟩
      rw [hgz])
    obtain ⟨a₀, ha₀⟩ := hsurj b₀
    obtain ⟨a₁, ha₁⟩ := hsurj b₁
    have hu_eq : ∀ w : ↥(Limits.pullback Y.hom f),
        u.left (Limits.pullback.fst Y.hom f w) = ⟨(Limits.pullback.fst Y.hom f w).val⟩ := fun w ↦ by
      have hw := partOrd_hom_congr (congrArg Over.Hom.left hu) w
      change u.left (((Over.mapPullbackAdj f).counit.app Y).left w) = _ at hw
      rwa [hε] at hw
    have hu0 : u.left ⟨⟨0⟩⟩ = ⟨⟨0⟩⟩ := by
      have h := hu_eq (partOrdPullbackMk Y.hom f ⟨⟨0⟩⟩ a₀ ha₀.symm)
      have hfst0 : Limits.pullback.fst Y.hom f (partOrdPullbackMk Y.hom f ⟨⟨0⟩⟩ a₀ ha₀.symm) =
          ⟨⟨0⟩⟩ := partOrdPullbackMk_fst Y.hom f ⟨⟨0⟩⟩ a₀ ha₀.symm
      rw [hfst0] at h
      exact h
    have hu1 : u.left ⟨⟨1⟩⟩ = ⟨⟨1⟩⟩ := by
      have h := hu_eq (partOrdPullbackMk Y.hom f ⟨⟨1⟩⟩ a₁ ha₁.symm)
      have hfst1 : Limits.pullback.fst Y.hom f (partOrdPullbackMk Y.hom f ⟨⟨1⟩⟩ a₁ ha₁.symm) =
          ⟨⟨1⟩⟩ := partOrdPullbackMk_fst Y.hom f ⟨⟨1⟩⟩ a₁ ha₁.symm
      rw [hfst1] at h
      exact h
    have hle : u.left ⟨⟨0⟩⟩ ≤ u.left ⟨⟨1⟩⟩ :=
      u.left.hom.monotone (show (⟨⟨0⟩⟩ : LinearFin2.{u}) ≤ ⟨⟨1⟩⟩ from by decide)
    rw [hu0, hu1] at hle
    exact absurd (congrArg ULift.down hle) (by decide)
  · intro hf
    let F := forget₂ PartOrd.{u} Preord.{u}
    have : F.Full := ⟨fun {X Y} g ↦ ⟨PartOrd.ofHom g.hom, rfl⟩⟩
    have : F.Faithful := ⟨fun h ↦ PartOrd.hom_ext (congrArg Preord.Hom.hom h)⟩
    exact isDescent_of_map_of_fullyFaithful F f ((preord_isDescent_iff (F.map f)).mpr hf)

/-- In `PartOrd.{u}`, descent morphisms coincide with pullback-stable regular epimorphisms. -/
theorem partOrd_isDescent_iff_isStableRegularEpi {A B : PartOrd.{u}} (f : A ⟶ B) :
    IsDescent f ↔ IsStableRegularEpi f :=
  (partOrd_isDescent_iff f).trans (partOrd_isStableRegularEpi_iff f).symm

private noncomputable def partOrdT_fst {A B : PartOrd.{u}} (f : A ⟶ B) (X : Over A) :
    ((Over.mapPullbackAdj f).toMonad.obj X).left ⟶ X.left :=
  Limits.pullback.fst (X.hom ≫ f) f

private noncomputable def partOrdT_snd {A B : PartOrd.{u}} (f : A ⟶ B) (X : Over A) :
    ((Over.mapPullbackAdj f).toMonad.obj X).left ⟶ A :=
  Limits.pullback.snd (X.hom ≫ f) f

private noncomputable def partOrdT_mk {A B : PartOrd.{u}} (f : A ⟶ B) (X : Over A)
    (p : X.left) (a : A) (h : f (X.hom p) = f a) :
    ((Over.mapPullbackAdj f).toMonad.obj X).left :=
  partOrdPullbackMk (X.hom ≫ f) f p a ((PartOrd.comp_apply X.hom f p).trans h)

private lemma partOrdT_mk_fst {A B : PartOrd.{u}} (f : A ⟶ B) (X : Over A)
    (p : X.left) (a : A) (h : f (X.hom p) = f a) :
    partOrdT_fst f X (partOrdT_mk f X p a h) = p :=
  partOrdPullbackMk_fst (X.hom ≫ f) f p a _

private lemma partOrdT_mk_snd {A B : PartOrd.{u}} (f : A ⟶ B) (X : Over A)
    (p : X.left) (a : A) (h : f (X.hom p) = f a) :
    partOrdT_snd f X (partOrdT_mk f X p a h) = a :=
  partOrdPullbackMk_snd (X.hom ≫ f) f p a _

private lemma partOrdT_cond {A B : PartOrd.{u}} (f : A ⟶ B) (X : Over A)
    (z : ((Over.mapPullbackAdj f).toMonad.obj X).left) :
    f (X.hom (partOrdT_fst f X z)) = f (partOrdT_snd f X z) :=
  partOrdPullback_cond (X.hom ≫ f) f z

private lemma partOrd_overMap_pullback_fst {A B : PartOrd.{u}} {f : A ⟶ B} {X Y : Over B}
    (u : X ⟶ Y) (w : ↥(Limits.pullback X.hom f)) :
    Limits.pullback.fst Y.hom f (((Over.pullback f).map u).left w) =
      u.left (Limits.pullback.fst X.hom f w) :=
  partOrd_hom_congr (by simp [Over.pullback_map_left] :
    ((Over.pullback f).map u).left ≫ Limits.pullback.fst Y.hom f =
      Limits.pullback.fst X.hom f ≫ u.left) w

private lemma partOrd_overMap_pullback_snd {A B : PartOrd.{u}} {f : A ⟶ B} {X Y : Over B}
    (u : X ⟶ Y) (w : ↥(Limits.pullback X.hom f)) :
    Limits.pullback.snd Y.hom f (((Over.pullback f).map u).left w) =
      Limits.pullback.snd X.hom f w :=
  partOrd_hom_congr (Over.w ((Over.pullback f).map u)) w

private lemma partOrdT_map_fst {A B : PartOrd.{u}} (f : A ⟶ B) {X Y : Over A} (u : X ⟶ Y)
    (z : ((Over.mapPullbackAdj f).toMonad.obj X).left) :
    partOrdT_fst f Y (((Over.mapPullbackAdj f).toMonad.map u).left z) =
      u.left (partOrdT_fst f X z) :=
  partOrd_overMap_pullback_fst ((Over.map f).map u) z

private lemma partOrdT_map_snd {A B : PartOrd.{u}} (f : A ⟶ B) {X Y : Over A} (u : X ⟶ Y)
    (z : ((Over.mapPullbackAdj f).toMonad.obj X).left) :
    partOrdT_snd f Y (((Over.mapPullbackAdj f).toMonad.map u).left z) =
      partOrdT_snd f X z :=
  partOrd_overMap_pullback_snd ((Over.map f).map u) z

private lemma partOrdT_η_fst {A B : PartOrd.{u}} (f : A ⟶ B) (X : Over A) (x : X.left) :
    partOrdT_fst f X (((Over.mapPullbackAdj f).toMonad.η.app X).left x) = x := by
  have htri : ((Over.mapPullbackAdj f).toMonad.η.app X).left ≫
      ((Over.mapPullbackAdj f).counit.app ((Over.map f).obj X)).left = 𝟙 X.left :=
    congrArg Over.Hom.left ((Over.mapPullbackAdj f).left_triangle_components X)
  have hc : ((Over.mapPullbackAdj f).counit.app ((Over.map f).obj X)).left = partOrdT_fst f X := by
    rw [Over.mapPullbackAdj_counit_app]; rfl
  rw [hc] at htri
  exact partOrd_hom_congr htri x

private lemma partOrdT_η_snd {A B : PartOrd.{u}} (f : A ⟶ B) (X : Over A) (x : X.left) :
    partOrdT_snd f X (((Over.mapPullbackAdj f).toMonad.η.app X).left x) = X.hom x :=
  partOrd_hom_congr (Over.w ((Over.mapPullbackAdj f).toMonad.η.app X)) x

private lemma partOrdT_μ_fst {A B : PartOrd.{u}} (f : A ⟶ B) (X : Over A)
    (z : (((Over.mapPullbackAdj f).toMonad.toFunctor ⋙
      (Over.mapPullbackAdj f).toMonad.toFunctor).obj X).left) :
    partOrdT_fst f X (((Over.mapPullbackAdj f).toMonad.μ.app X).left z) =
      partOrdT_fst f X (partOrdT_fst f ((Over.mapPullbackAdj f).toMonad.obj X) z) := by
  have hc : ((Over.mapPullbackAdj f).counit.app ((Over.map f).obj X)).left = partOrdT_fst f X := by
    rw [Over.mapPullbackAdj_counit_app]; rfl
  have h := partOrd_overMap_pullback_fst
    ((Over.mapPullbackAdj f).counit.app ((Over.map f).obj X)) z
  rwa [hc] at h

private lemma partOrdT_μ_snd {A B : PartOrd.{u}} (f : A ⟶ B) (X : Over A)
    (z : (((Over.mapPullbackAdj f).toMonad.toFunctor ⋙
      (Over.mapPullbackAdj f).toMonad.toFunctor).obj X).left) :
    partOrdT_snd f X (((Over.mapPullbackAdj f).toMonad.μ.app X).left z) =
      partOrdT_snd f ((Over.mapPullbackAdj f).toMonad.obj X) z :=
  partOrd_overMap_pullback_snd ((Over.mapPullbackAdj f).counit.app ((Over.map f).obj X)) z

private noncomputable def partOrdK_fst {A B : PartOrd.{u}} (f : A ⟶ B) (Y : Over B) :
    ((Monad.comparison (Over.mapPullbackAdj f)).obj Y).A.left ⟶ Y.left :=
  Limits.pullback.fst Y.hom f

private noncomputable def partOrdK_snd {A B : PartOrd.{u}} (f : A ⟶ B) (Y : Over B) :
    ((Monad.comparison (Over.mapPullbackAdj f)).obj Y).A.left ⟶ A :=
  Limits.pullback.snd Y.hom f

private lemma partOrdK_le_iff {A B : PartOrd.{u}} (f : A ⟶ B) (Y : Over B)
    {w₁ w₂ : ((Monad.comparison (Over.mapPullbackAdj f)).obj Y).A.left} :
    w₁ ≤ w₂ ↔ partOrdK_fst f Y w₁ ≤ partOrdK_fst f Y w₂ ∧
      partOrdK_snd f Y w₁ ≤ partOrdK_snd f Y w₂ :=
  partOrdPullback_le_iff

private lemma partOrdK_a_fst {A B : PartOrd.{u}} (f : A ⟶ B) (Y : Over B)
    (z : ((Over.mapPullbackAdj f).toMonad.obj
      ((Monad.comparison (Over.mapPullbackAdj f)).obj Y).A).left) :
    partOrdK_fst f Y (((Monad.comparison (Over.mapPullbackAdj f)).obj Y).a.left z) =
      partOrdK_fst f Y (partOrdT_fst f _ z) := by
  have hc : ((Over.mapPullbackAdj f).counit.app Y).left = partOrdK_fst f Y := by
    rw [Over.mapPullbackAdj_counit_app]; rfl
  have h := partOrd_overMap_pullback_fst ((Over.mapPullbackAdj f).counit.app Y) z
  rwa [hc] at h

/-- **Appendix A, Lemma `lem:ap`**: The fully faithful forgetful functor
`forget₂ PartOrd.{u} Preord.{u}` both preserves and reflects effective descent morphisms. -/
theorem isEffectiveDescent_partOrd_iff_preord {A B : PartOrd.{u}} (f : A ⟶ B) :
    IsEffectiveDescent f ↔ IsEffectiveDescent ((forget₂ PartOrd.{u} Preord.{u}).map f) := by
  let F := forget₂ PartOrd.{u} Preord.{u}
  have : F.Full := ⟨fun {X Y} g ↦ ⟨PartOrd.ofHom g.hom, rfl⟩⟩
  have : F.Faithful := ⟨fun h ↦ PartOrd.hom_ext (congrArg Preord.Hom.hom h)⟩
  constructor
  · intro hf
    rw [preord_isEffectiveDescent_iff]
    intro b₀ b₁ b₂ h01 h12
    have hDesc := (partOrd_isDescent_iff f).mp hf.isDescent
    let T := (Over.mapPullbackAdj f).toMonad
    let K := Monad.comparison (Over.mapPullbackAdj f)
    have : K.IsEquivalence := (isEffectiveDescent_iff_isEquivalence_comparison f).mp hf
    by_contra hno
    let instP : PartialOrder (Chain3Carrier f b₀ b₁ b₂) := chain3PartialOrder hno
    let PObj : PartOrd.{u} := @PartOrd.of (Chain3Carrier f b₀ b₁ b₂) instP
    let P : Over A := Over.mk (PartOrd.ofHom ⟨fun p : PObj ↦ p.pt, fun _ _ h ↦
      (show _ ∧ _ ∧ _ from h).2.1⟩)
    let actFun : (T.obj P).left → PObj := fun w ↦
      ⟨(partOrdT_fst f P w).idx, partOrdT_snd f P w,
        (partOrdT_fst f P w).eq.trans (partOrdT_cond f P w)⟩
    let act : T.obj P ⟶ P := Over.homMk
      (PartOrd.ofHom ⟨actFun, fun w₁ w₂ hw ↦ by
        have hfst : _ ∧ _ ∧ _ := (partOrdT_fst f P).hom.monotone hw
        have hsnd := (partOrdT_snd f P).hom.monotone hw
        exact ⟨hfst.1, hsnd, hfst.2.2⟩⟩)
      (PartOrd.ext fun _ ↦ rfl)
    let PAlg : T.Algebra :=
      { A := P
        a := act
        unit := Over.OverMorphism.ext (PartOrd.ext fun p ↦ by
          change actFun ((T.η.app P).left p) = p
          rcases p with ⟨i, a, heq⟩
          dsimp [actFun]
          congr 1
          · exact congrArg Chain3Carrier.idx (partOrdT_η_fst f P ⟨i, a, heq⟩)
          · exact partOrdT_η_snd f P ⟨i, a, heq⟩)
        assoc := Over.OverMorphism.ext (PartOrd.ext fun z ↦ by
          change actFun ((T.μ.app P).left z) = actFun ((T.map act).left z)
          dsimp [actFun]
          congr 1
          · rw [partOrdT_μ_fst, partOrdT_map_fst]; rfl
          · rw [partOrdT_μ_snd, partOrdT_map_snd]) }
    let Y : Over B := K.objPreimage PAlg
    let e : K.obj Y ≅ PAlg := K.objObjPreimageIso PAlg
    let φ : K.obj Y ⟶ PAlg := e.hom
    let ψ : PAlg ⟶ K.obj Y := e.inv
    have hfib : ∀ (i : Fin 3) (a a' : A) (ha : fin3Map b₀ b₁ b₂ i = f a)
        (ha' : fin3Map b₀ b₁ b₂ i = f a'),
        partOrdK_fst f Y (ψ.f.left ⟨⟨i⟩, a', ha'⟩) =
          partOrdK_fst f Y (ψ.f.left ⟨⟨i⟩, a, ha⟩) := by
      intro i a a' ha ha'
      let p : PAlg.A.left := ⟨⟨i⟩, a, ha⟩
      let z : (T.obj PAlg.A).left := partOrdT_mk f PAlg.A p a' (ha.symm.trans ha')
      have hψ := partOrd_hom_congr (congrArg (fun m ↦ m.left ≫ partOrdK_fst f Y) ψ.h) z
      change partOrdK_fst f Y ((K.obj Y).a.left ((T.map ψ.f).left z)) =
        partOrdK_fst f Y (ψ.f.left (actFun z)) at hψ
      rw [partOrdK_a_fst f Y, partOrdT_map_fst f ψ.f z, partOrdT_mk_fst] at hψ
      have hact : actFun z = (⟨⟨i⟩, a', ha'⟩ : PObj) := by
        dsimp [actFun, z]
        congr 1
        · exact congrArg Chain3Carrier.idx (partOrdT_mk_fst f PAlg.A p a' _)
        · exact partOrdT_mk_snd f PAlg.A p a' _
      rw [hact] at hψ
      exact hψ.symm
    obtain ⟨a₀₁, a₁₀, ha01, hf01, hf10⟩ := hDesc b₀ b₁ h01
    obtain ⟨a₁₂, a₂₁, ha12, hf12, hf21⟩ := hDesc b₁ b₂ h12
    obtain ⟨a₀₂, a₂₀, ha02, hf02, hf20⟩ := hDesc b₀ b₂ (h01.trans h12)
    let p₀₁ : PObj := ⟨⟨0⟩, a₀₁, hf01.symm⟩
    let p₁₀ : PObj := ⟨⟨1⟩, a₁₀, hf10.symm⟩
    let p₁₂ : PObj := ⟨⟨1⟩, a₁₂, hf12.symm⟩
    let p₂₁ : PObj := ⟨⟨2⟩, a₂₁, hf21.symm⟩
    let p₀₂ : PObj := ⟨⟨0⟩, a₀₂, hf02.symm⟩
    let p₂₀ : PObj := ⟨⟨2⟩, a₂₀, hf20.symm⟩
    have hp01 : p₀₁ ≤ p₁₀ := by
      change (0 : Fin 3) ≤ 1 ∧ a₀₁ ≤ a₁₀ ∧ ¬((0 : Fin 3) = 0 ∧ (1 : Fin 3) = 2)
      exact ⟨by decide, ha01, by decide⟩
    have hp12 : p₁₂ ≤ p₂₁ := by
      change (1 : Fin 3) ≤ 2 ∧ a₁₂ ≤ a₂₁ ∧ ¬((1 : Fin 3) = 0 ∧ (2 : Fin 3) = 2)
      exact ⟨by decide, ha12, by decide⟩
    have hy01 : partOrdK_fst f Y (ψ.f.left p₀₁) ≤ partOrdK_fst f Y (ψ.f.left p₁₀) :=
      (partOrdK_fst f Y).hom.monotone (ψ.f.left.hom.monotone hp01)
    have hy12 : partOrdK_fst f Y (ψ.f.left p₁₂) ≤ partOrdK_fst f Y (ψ.f.left p₂₁) :=
      (partOrdK_fst f Y).hom.monotone (ψ.f.left.hom.monotone hp12)
    have hy02 : partOrdK_fst f Y (ψ.f.left p₀₂) ≤ partOrdK_fst f Y (ψ.f.left p₂₀) := by
      have h0 : partOrdK_fst f Y (ψ.f.left p₀₂) = partOrdK_fst f Y (ψ.f.left p₀₁) :=
        hfib 0 a₀₁ a₀₂ hf01.symm hf02.symm
      have h1 : partOrdK_fst f Y (ψ.f.left p₁₀) = partOrdK_fst f Y (ψ.f.left p₁₂) :=
        hfib 1 a₁₂ a₁₀ hf12.symm hf10.symm
      have h2 : partOrdK_fst f Y (ψ.f.left p₂₀) = partOrdK_fst f Y (ψ.f.left p₂₁) :=
        hfib 2 a₂₁ a₂₀ hf21.symm hf20.symm
      rw [h0, h2]
      exact hy01.trans (h1 ▸ hy12)
    have hψle : ψ.f.left p₀₂ ≤ ψ.f.left p₂₀ := by
      refine (partOrdK_le_iff f Y).mpr ⟨hy02, ?_⟩
      have hs0 : partOrdK_snd f Y (ψ.f.left p₀₂) = a₀₂ :=
        partOrd_hom_congr (Over.w ψ.f) p₀₂
      have hs2 : partOrdK_snd f Y (ψ.f.left p₂₀) = a₂₀ :=
        partOrd_hom_congr (Over.w ψ.f) p₂₀
      rw [hs0, hs2]
      exact ha02
    have hφψ : φ.f.left (ψ.f.left p₀₂) ≤ φ.f.left (ψ.f.left p₂₀) :=
      φ.f.left.hom.monotone hψle
    have hid : ∀ p : PObj, φ.f.left (ψ.f.left p) = p := fun p ↦
      partOrd_hom_congr (congrArg (fun m : PAlg ⟶ PAlg ↦ m.f.left) e.inv_hom_id) p
    rw [hid p₀₂, hid p₂₀] at hφψ
    exact (show _ ∧ _ ∧ _ from hφψ).2.2 ⟨rfl, rfl⟩
  · intro hf
    rw [isEffectiveDescent_iff_of_fullyFaithful_pullback F f hf]
    intro C E g p₁ p₂ hsq
    have h3 := (preord_isEffectiveDescent_iff (F.map f)).mp hf
    have hanti : ∀ e₁ e₂ : E, e₁ ≤ e₂ → e₂ ≤ e₁ → e₁ = e₂ := fun e₁ e₂ h₁₂ h₂₁ ↦ by
      have hg_eq : g e₁ = g e₂ :=
        @le_antisymm B B.str (g e₁) (g e₂) (g.hom.monotone h₁₂) (g.hom.monotone h₂₁)
      obtain ⟨a, _, _, _, _, ha, _, _⟩ := h3 (g e₁) (g e₁) (g e₁) le_rfl le_rfl
      let s₁ : Preord.of IndiscreteBool.{u} ⟶ E :=
        Preord.ofHom ⟨fun x ↦ if x.val.down then e₂ else e₁, fun x y _ ↦ by
          rcases x with ⟨⟨bx⟩⟩; rcases y with ⟨⟨by_⟩⟩
          cases bx <;> cases by_
          · exact le_rfl
          · exact h₁₂
          · exact h₂₁
          · exact le_rfl⟩
      let s₂ : Preord.of IndiscreteBool.{u} ⟶ F.obj A :=
        Preord.ofHom ⟨fun _ ↦ a, fun _ _ _ ↦ le_rfl⟩
      have hs : s₁ ≫ g = s₂ ≫ F.map f := Preord.ext fun x ↦ by
        rcases x with ⟨⟨b⟩⟩
        cases b
        · exact ha.symm
        · exact hg_eq.symm.trans ha.symm
      let l : Preord.of IndiscreteBool.{u} ⟶ F.obj C := hsq.lift s₁ s₂ hs
      have hlp₁ : l ≫ p₁ = s₁ := hsq.lift_fst s₁ s₂ hs
      have hlc : l ⟨⟨false⟩⟩ = l ⟨⟨true⟩⟩ :=
        @le_antisymm C C.str (l ⟨⟨false⟩⟩) (l ⟨⟨true⟩⟩)
          (l.hom.monotone trivial) (l.hom.monotone trivial)
      have h0 : p₁ (l ⟨⟨false⟩⟩) = e₁ :=
        congrArg (fun k : Preord.of IndiscreteBool.{u} ⟶ E ↦ k ⟨⟨false⟩⟩) hlp₁
      have h1 : p₁ (l ⟨⟨true⟩⟩) = e₂ :=
        congrArg (fun k : Preord.of IndiscreteBool.{u} ⟶ E ↦ k ⟨⟨true⟩⟩) hlp₁
      rw [← h0, ← h1, hlc]
    let instE : PartialOrder E := { E.str with le_antisymm := hanti }
    exact ⟨@PartOrd.of E instE, ⟨Iso.refl E⟩⟩

/-- **Effective descent morphisms in `PartOrd`**: A morphism `f : A ⟶ B` in `PartOrd.{u}` is an
effective descent morphism if and only if every composable triple `b₀ ≤ b₁ ≤ b₂` in `B` lifts to
a composable triple `a₀ ≤ a₁ ≤ a₂` in `A`. -/
theorem partOrd_isEffectiveDescent_iff {A B : PartOrd.{u}} (f : A ⟶ B) :
    IsEffectiveDescent f ↔
      ∀ b₀ b₁ b₂ : B, b₀ ≤ b₁ → b₁ ≤ b₂ →
        ∃ a₀ a₁ a₂ : A, a₀ ≤ a₁ ∧ a₁ ≤ a₂ ∧ f a₀ = b₀ ∧ f a₁ = b₁ ∧ f a₂ = b₂ :=
  (isEffectiveDescent_partOrd_iff_preord f).trans
    (preord_isEffectiveDescent_iff ((forget₂ PartOrd.{u} Preord.{u}).map f))

end PartOrdDescent

end Papers.arxiv_2407_08573
