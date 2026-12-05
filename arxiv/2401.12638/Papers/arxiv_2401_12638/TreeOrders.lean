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

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2401_12638.Constructions

import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Data.Set.Card

/-!
# Tree Orders and Hierarchical Graphs

This module formalizes tree orders (`\catname{Tree}`), their pullbacks, pushouts, and adhesivity,
the pair endofunctor `X ↦ X × X`, and hierarchical graphs `HGraph := Comma treeForget pairFunctor`
(`Example 2.18` / `\label{ex:1}`, `main.tex:526-530`) of `arXiv:2401.12638` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2401_12638.TreeOrder`, `TreeOrderHom`, `treeForget`, `adhesive_treeOrder`:
  the category of tree orders, its forgetful functor to `Type u`, and adhesivity.
- `Papers.arxiv_2401_12638.pairFunctor`, `HGraph`, `adhesive_comma_treeOrder`,
  `adhesive_hGraph`: the pair endofunctor, hierarchical graphs, and adhesivity of
  `Comma treeForget R` for pullback-preserving `R`.

## Source correspondence

- Example `\label{ex:1}` (`main.tex:526-530`): `TreeOrder`, `treeForget`, `adhesive_treeOrder`,
  `pairFunctor`, `HGraph`, `adhesive_hGraph`
-/

public section

universe u

namespace Papers.arxiv_2401_12638

open CategoryTheory CategoryTheory.Limits

/-! ### 1. Tree Orders and Hierarchical Graphs (`Example 2.18` / `\label{ex:1}`) -/

section TreeOrdersAndHGraph

/-- A *tree order* (`\catname{Tree}`, `Example \label{ex:1}`): a partial order `(E, ≤)` in which
every principal downset `{x | x ≤ e}` is finite and totally ordered. -/
structure TreeOrder : Type (u + 1) where
  /-- Underlying carrier set. -/
  carrier : Type u
  /-- Partial order structure on `carrier`. -/
  [partialOrder : PartialOrder carrier]
  /-- Every principal downset `{x | x ≤ e}` is finite. -/
  finite_pred : ∀ e : carrier, ({x : carrier | x ≤ e}).Finite
  /-- Every principal downset `{x | x ≤ e}` is totally ordered. -/
  total_pred : ∀ e : carrier, Std.Total (α := {x : carrier | x ≤ e}) (· ≤ ·)

instance (E : TreeOrder.{u}) : PartialOrder E.carrier := E.partialOrder

/-- A morphism of tree orders: a monotone map whose restriction to each principal downset
`{x | x ≤ e}` is a bijection onto `{y | y ≤ f e}` (hence an order isomorphism). -/
structure TreeOrderHom (E₁ E₂ : TreeOrder.{u}) : Type u where
  /-- Underlying map on elements. -/
  toFun : E₁.carrier → E₂.carrier
  /-- Order preservation. -/
  monotone' : Monotone toFun
  /-- Bijectivity on each principal downset. -/
  bij_pred : ∀ e : E₁.carrier, Function.Bijective
    (fun x : {x : E₁.carrier // x ≤ e} ↦ (⟨toFun x.1, monotone' x.2⟩ : {y // y ≤ toFun e}))

@[ext]
theorem TreeOrderHom.ext {E₁ E₂ : TreeOrder.{u}} {f g : TreeOrderHom E₁ E₂}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; congr

instance : Category (TreeOrder.{u}) where
  Hom := TreeOrderHom
  id _ := ⟨id, monotone_id, fun _ ↦ Function.bijective_id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.monotone'.comp f.monotone',
    fun e ↦ (g.bij_pred (f.toFun e)).comp (f.bij_pred e)⟩

@[simp]
theorem TreeOrderHom.id_apply (E : TreeOrder.{u}) (x : E.carrier) :
    (𝟙 E : E ⟶ E).toFun x = x := rfl

@[simp]
theorem TreeOrderHom.comp_apply {E₁ E₂ E₃ : TreeOrder.{u}} (f : E₁ ⟶ E₂) (g : E₂ ⟶ E₃)
    (x : E₁.carrier) : (f ≫ g).toFun x = g.toFun (f.toFun x) := rfl

/-- The forgetful functor `TreeOrder ⥤ Type u`. -/
@[expose] def treeForget : TreeOrder.{u} ⥤ Type u where
  obj E := E.carrier
  map f := ↾f.toFun
  map_id _ := rfl
  map_comp _ _ := rfl

lemma treeForget_def : treeForget.{u} = { obj := TreeOrder.carrier, map := fun f ↦ ↾f.toFun } :=
  rfl

@[simp]
theorem treeForget_obj (E : TreeOrder.{u}) : treeForget.obj E = E.carrier := rfl

@[simp]
theorem treeForget_map {E₁ E₂ : TreeOrder.{u}} (f : E₁ ⟶ E₂) : treeForget.map f = ↾f.toFun := rfl

instance : (treeForget.{u}).ReflectsIsomorphisms where
  reflects {E₁ E₂} f hf := by
    have hbij := (isIso_iff_bijective (treeForget.map f)).mp hf
    let e := Equiv.ofBijective f.toFun hbij
    have hmono : Monotone e.symm := fun y₁ y₂ hle ↦ by
      obtain ⟨⟨x₁, hx₁⟩, hx1_eq⟩ := (f.bij_pred (e.symm y₂)).2
        ⟨y₁, hle.trans (e.apply_symm_apply y₂).symm.le⟩
      have hx₁' : e.symm y₁ = x₁ := e.symm_apply_eq.mpr (congrArg Subtype.val hx1_eq).symm
      exact hx₁'.symm ▸ hx₁
    have hbij_inv : ∀ y : E₂.carrier, Function.Bijective (fun x : {x : E₂.carrier // x ≤ y} ↦
        (⟨e.symm x.1, hmono x.2⟩ : {x : E₁.carrier // x ≤ e.symm y})) := fun y ↦
      ⟨fun _ _ h ↦ Subtype.ext (e.symm.injective (congrArg Subtype.val h)), fun ⟨x', hx'⟩ ↦
        ⟨⟨f.toFun x', (f.monotone' hx').trans (e.apply_symm_apply y).le⟩,
          Subtype.ext (e.symm_apply_apply x')⟩⟩
    exact ⟨⟨⟨e.symm, hmono, hbij_inv⟩, TreeOrderHom.ext (funext e.symm_apply_apply),
      TreeOrderHom.ext (funext e.apply_symm_apply)⟩⟩

private noncomputable def treePullbackCone {B C₀ A : TreeOrder.{u}} (f : B ⟶ A) (g : C₀ ⟶ A) :
    PullbackCone f g :=
  let P := { p : B.carrier × C₀.carrier // f.toFun p.1 = g.toFun p.2 }
  let _ : PartialOrder P := Subtype.partialOrder _
  let fst_bij (p : P) : Function.Bijective
      (fun q : {q : P // q ≤ p} ↦ (⟨q.1.1.1, q.2.1⟩ : {b' : B.carrier // b' ≤ p.1.1})) := by
    refine ⟨fun q₁ q₂ h ↦ ?_, fun ⟨b', hb'⟩ ↦ ?_⟩
    · have hb : q₁.1.1.1 = q₂.1.1.1 := congrArg Subtype.val h
      have hg : g.toFun q₁.1.1.2 = g.toFun q₂.1.1.2 := q₁.1.2.symm.trans (by rw [hb, q₂.1.2])
      exact Subtype.ext (Subtype.ext (Prod.ext hb (congrArg Subtype.val
        ((g.bij_pred p.1.2).1 (a₁ := ⟨q₁.1.1.2, q₁.2.2⟩) (a₂ := ⟨q₂.1.1.2, q₂.2.2⟩)
          (Subtype.ext hg)))))
    · obtain ⟨⟨c', hc'⟩, hgc⟩ := (g.bij_pred p.1.2).2
        ⟨f.toFun b', (f.monotone' hb').trans p.2.le⟩
      exact ⟨⟨⟨(b', c'), (congrArg Subtype.val hgc).symm⟩, ⟨hb', hc'⟩⟩, rfl⟩
  let snd_bij (p : P) : Function.Bijective
      (fun q : {q : P // q ≤ p} ↦ (⟨q.1.1.2, q.2.2⟩ : {c' : C₀.carrier // c' ≤ p.1.2})) := by
    refine ⟨fun q₁ q₂ h ↦ ?_, fun ⟨c', hc'⟩ ↦ ?_⟩
    · have hc : q₁.1.1.2 = q₂.1.1.2 := congrArg Subtype.val h
      have hf : f.toFun q₁.1.1.1 = f.toFun q₂.1.1.1 := q₁.1.2.trans (by rw [hc, ← q₂.1.2])
      exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val
        ((f.bij_pred p.1.1).1 (a₁ := ⟨q₁.1.1.1, q₁.2.1⟩) (a₂ := ⟨q₂.1.1.1, q₂.2.1⟩)
          (Subtype.ext hf))) hc))
    · obtain ⟨⟨b', hb'⟩, hfb⟩ := (f.bij_pred p.1.1).2
        ⟨g.toFun c', (g.monotone' hc').trans p.2.symm.le⟩
      exact ⟨⟨⟨(b', c'), congrArg Subtype.val hfb⟩, ⟨hb', hc'⟩⟩, rfl⟩
  let P_obj : TreeOrder.{u} :=
    { carrier := P
      finite_pred := fun p ↦ by
        have _ := (B.finite_pred p.1.1).to_subtype
        have _ := Finite.of_injective _ (fst_bij p).1
        exact Set.toFinite _
      total_pred := fun p ↦ ⟨fun q₁ q₂ ↦ by
        have h12 : ∀ a₁ a₂ : {q : P // q ≤ p}, a₁.1.1.1 ≤ a₂.1.1.1 → a₁ ≤ a₂ := fun a₁ a₂ h ↦ by
          refine ⟨h, ?_⟩
          rcases (C₀.total_pred p.1.2).total ⟨a₁.1.1.2, a₁.2.2⟩ ⟨a₂.1.1.2, a₂.2.2⟩ with h' | h'
          · exact h'
          · have hfg : f.toFun a₁.1.1.1 = f.toFun a₂.1.1.1 := le_antisymm (f.monotone' h)
              (a₁.1.2.symm ▸ a₂.1.2.symm ▸ g.monotone' h')
            have hb_eq := congrArg Subtype.val ((f.bij_pred p.1.1).1
              (a₁ := ⟨a₁.1.1.1, a₁.2.1⟩) (a₂ := ⟨a₂.1.1.1, a₂.2.1⟩) (Subtype.ext hfg))
            exact ((fst_bij p).1 (Subtype.ext hb_eq) ▸ le_rfl : a₁.1.1.2 ≤ a₂.1.1.2)
        rcases (B.total_pred p.1.1).total ⟨q₁.1.1.1, q₁.2.1⟩ ⟨q₂.1.1.1, q₂.2.1⟩ with h | h
        · exact Or.inl (h12 q₁ q₂ h)
        · exact Or.inr (h12 q₂ q₁ h)⟩ }
  PullbackCone.mk (W := P_obj) ⟨fun p ↦ p.1.1, fun _ _ h ↦ h.1, fst_bij⟩
    ⟨fun p ↦ p.1.2, fun _ _ h ↦ h.2, snd_bij⟩ (TreeOrderHom.ext (funext fun p ↦ p.2))

private noncomputable def isLimitTreePullbackCone {B C₀ A : TreeOrder.{u}} (f : B ⟶ A)
    (g : C₀ ⟶ A) : IsLimit (treePullbackCone f g) := by
  let c := treePullbackCone f g
  exact PullbackCone.IsLimit.mk c.condition (fun s ↦
    { toFun := fun x ↦ ⟨(s.fst.toFun x, s.snd.toFun x),
        congrArg (fun k : s.pt ⟶ A ↦ k.toFun x) s.condition⟩
      monotone' := fun _ _ h ↦ ⟨s.fst.monotone' h, s.snd.monotone' h⟩
      bij_pred := fun x ↦
        ((Function.Bijective.of_comp_iff' (c.fst.bij_pred _) _).mp (s.fst.bij_pred x)) })
    (fun _ ↦ TreeOrderHom.ext rfl) (fun _ ↦ TreeOrderHom.ext rfl)
    (fun s m hm1 hm2 ↦ TreeOrderHom.ext (funext fun x ↦ Subtype.ext (Prod.ext
      (congrArg (fun k : s.pt ⟶ B ↦ k.toFun x) hm1)
      (congrArg (fun k : s.pt ⟶ C₀ ↦ k.toFun x) hm2))))

instance : HasPullbacks (TreeOrder.{u}) where
  has_limit F := by
    have _ : HasPullback (F.map WalkingCospan.Hom.inl) (F.map WalkingCospan.Hom.inr) :=
      ⟨⟨⟨treePullbackCone _ _, isLimitTreePullbackCone _ _⟩⟩⟩
    exact hasLimit_of_iso (diagramIsoCospan F).symm

instance : PreservesLimitsOfShape WalkingCospan (treeForget.{u}) where
  preservesLimit {K} := by
    let f := K.map WalkingCospan.Hom.inl; let g := K.map WalkingCospan.Hom.inr
    let c := treePullbackCone f g
    have hpb : IsPullback (treeForget.map c.fst) (treeForget.map c.snd)
        (treeForget.map f) (treeForget.map g) := by
      rw [Types.isPullback_iff]
      exact ⟨congrArg treeForget.map c.condition,
        fun _ _ ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext h1 h2),
        fun b c' hbc ↦ ⟨⟨(b, c'), hbc⟩, rfl, rfl⟩⟩
    have _ : PreservesLimit (cospan f g) treeForget :=
      (IsPullback.of_isLimit (isLimitTreePullbackCone f g)).preservesLimit_cospan_iff.mpr hpb
    exact preservesLimit_of_iso_diagram treeForget (diagramIsoCospan K).symm

private lemma treeOrder_eq_of_le_of_ncard {E : TreeOrder.{u}} {x y : E.carrier} (hxy : x ≤ y)
    (hc : ({z : E.carrier | z ≤ x}).ncard = ({z : E.carrier | z ≤ y}).ncard) : x = y := by
  by_contra hne
  have hsub : {z : E.carrier | z ≤ x} ⊂ {z : E.carrier | z ≤ y} :=
    ⟨fun _ hz ↦ hz.trans hxy, fun h ↦ hne (le_antisymm hxy (h le_rfl))⟩
  exact (Set.ncard_lt_ncard hsub (E.finite_pred y)).ne hc

private noncomputable def treePushoutPred {A B C₀ : TreeOrder.{u}} (f : A ⟶ B) (g : A ⟶ C₀) :
    Types.Pushout (treeForget.map f) (treeForget.map g) →
      Set (Types.Pushout (treeForget.map f) (treeForget.map g)) :=
  let inlV : B.carrier → _ := Types.Pushout.inl (treeForget.map f) (treeForget.map g)
  let inrV : C₀.carrier → _ := Types.Pushout.inr (treeForget.map f) (treeForget.map g)
  Quot.lift (Sum.elim (fun b : B.carrier ↦ inlV '' {b' | b' ≤ b})
      (fun c : C₀.carrier ↦ inrV '' {c' | c' ≤ c})) fun _ _ h ↦ by
    cases h with | inl_inr a =>
    let a0 : A.carrier := a
    have hcond (a' : A.carrier) : inlV (f.toFun a') = inrV (g.toFun a') :=
      Quot.sound (Types.Pushout.Rel.inl_inr a')
    ext d
    constructor
    · rintro ⟨b', hb', rfl⟩
      obtain ⟨⟨a', ha'⟩, hfa⟩ := (f.bij_pred a0).2 ⟨b', hb'⟩
      have hfa' : f.toFun a' = b' := congrArg Subtype.val hfa
      exact ⟨g.toFun a', g.monotone' ha', by rw [← hcond, hfa']⟩
    · rintro ⟨c', hc', rfl⟩
      obtain ⟨⟨a', ha'⟩, hga⟩ := (g.bij_pred a0).2 ⟨c', hc'⟩
      have hga' : g.toFun a' = c' := congrArg Subtype.val hga
      exact ⟨f.toFun a', f.monotone' ha', by rw [hcond, hga']⟩

private noncomputable def treePushoutHt {A B C₀ : TreeOrder.{u}} (f : A ⟶ B) (g : A ⟶ C₀) :
    Types.Pushout (treeForget.map f) (treeForget.map g) → ℕ :=
  Quot.lift (Sum.elim (fun b : B.carrier ↦ ({b' : B.carrier | b' ≤ b}).ncard)
      (fun c : C₀.carrier ↦ ({c' : C₀.carrier | c' ≤ c}).ncard)) fun _ _ h ↦ by
    cases h with | inl_inr a =>
    let a0 : A.carrier := a
    let e₁ : ↥{x : A.carrier | x ≤ a0} ≃ ↥{y : B.carrier | y ≤ f.toFun a0} :=
      Equiv.ofBijective _ (f.bij_pred a0)
    let e₂ : ↥{x : A.carrier | x ≤ a0} ≃ ↥{z : C₀.carrier | z ≤ g.toFun a0} :=
      Equiv.ofBijective _ (g.bij_pred a0)
    exact (Set.ncard_congr' e₁).symm.trans (Set.ncard_congr' e₂)

private noncomputable def treePushoutObj {A B C₀ : TreeOrder.{u}} (f : A ⟶ B) (g : A ⟶ C₀) :
    TreeOrder.{u} :=
  let D := Types.Pushout (treeForget.map f) (treeForget.map g)
  let inlV : B.carrier → D := Types.Pushout.inl (treeForget.map f) (treeForget.map g)
  let inrV : C₀.carrier → D := Types.Pushout.inr (treeForget.map f) (treeForget.map g)
  let predD := treePushoutPred f g
  let htD := treePushoutHt f g
  let poD : PartialOrder D :=
    { le := fun x y ↦ x ∈ predD y
      le_refl := fun x ↦ Quot.inductionOn x fun z ↦ by
        cases z with | inl b => exact ⟨b, le_rfl, rfl⟩ | inr c => exact ⟨c, le_rfl, rfl⟩
      le_trans := fun x y z hxy hyz ↦ Quot.inductionOn z (fun w hyz' ↦ by
        cases w with
        | inl b =>
          obtain ⟨b₁, hb₁, rfl⟩ := hyz'; obtain ⟨b₂, hb₂, rfl⟩ := hxy
          exact ⟨b₂, hb₂.trans hb₁, rfl⟩
        | inr c =>
          obtain ⟨c₁, hc₁, rfl⟩ := hyz'; obtain ⟨c₂, hc₂, rfl⟩ := hxy
          exact ⟨c₂, hc₂.trans hc₁, rfl⟩) hyz
      le_antisymm := fun x y hxy hyx ↦ Quot.inductionOn y (fun w hxy' hyx' ↦ by
        cases w with
        | inl b =>
          let b0 : B.carrier := b
          obtain ⟨b₁, hb₁, rfl⟩ := hxy'; obtain ⟨b₂, hb₂, hb2_eq⟩ := hyx'
          have hht_eq : ({z : B.carrier | z ≤ b0}).ncard = ({z : B.carrier | z ≤ b₁}).ncard :=
            le_antisymm
              (le_of_eq_of_le (congrArg htD hb2_eq).symm
                (Set.ncard_le_ncard (fun _ hz ↦ hz.trans hb₂) (B.finite_pred b₁)))
              (Set.ncard_le_ncard (fun _ hz ↦ hz.trans hb₁) (B.finite_pred b0))
          exact congrArg inlV (treeOrder_eq_of_le_of_ncard hb₁ hht_eq.symm)
        | inr c =>
          let c0 : C₀.carrier := c
          obtain ⟨c₁, hc₁, rfl⟩ := hxy'; obtain ⟨c₂, hc₂, hc2_eq⟩ := hyx'
          have hht_eq : ({z : C₀.carrier | z ≤ c0}).ncard = ({z : C₀.carrier | z ≤ c₁}).ncard :=
            le_antisymm
              (le_of_eq_of_le (congrArg htD hc2_eq).symm
                (Set.ncard_le_ncard (fun _ hz ↦ hz.trans hc₂) (C₀.finite_pred c₁)))
              (Set.ncard_le_ncard (fun _ hz ↦ hz.trans hc₁) (C₀.finite_pred c0))
          exact congrArg inrV (treeOrder_eq_of_le_of_ncard hc₁ hht_eq.symm)) hxy hyx }
  { carrier := D
    partialOrder := poD
    finite_pred := fun y ↦ Quot.inductionOn y fun w ↦ by
      cases w with
      | inl b => exact (B.finite_pred b).image inlV
      | inr c => exact (C₀.finite_pred c).image inrV
    total_pred := fun y ↦ Quot.inductionOn y fun w ↦ ⟨fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ by
      cases w with
      | inl b =>
        let b0 : B.carrier := b
        obtain ⟨b₁, hb₁, rfl⟩ := hx₁; obtain ⟨b₂, hb₂, rfl⟩ := hx₂
        rcases (B.total_pred b0).total ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ with h | h
        · exact Or.inl ⟨b₁, h, rfl⟩
        · exact Or.inr ⟨b₂, h, rfl⟩
      | inr c =>
        let c0 : C₀.carrier := c
        obtain ⟨c₁, hc₁, rfl⟩ := hx₁; obtain ⟨c₂, hc₂, rfl⟩ := hx₂
        rcases (C₀.total_pred c0).total ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ with h | h
        · exact Or.inl ⟨c₁, h, rfl⟩
        · exact Or.inr ⟨c₂, h, rfl⟩⟩ }

private noncomputable def treePushoutCocone {A B C₀ : TreeOrder.{u}} (f : A ⟶ B) (g : A ⟶ C₀) :
    PushoutCocone f g :=
  let D_obj := treePushoutObj f g
  let inlV : B.carrier → D_obj.carrier := Types.Pushout.inl (treeForget.map f) (treeForget.map g)
  let inrV : C₀.carrier → D_obj.carrier := Types.Pushout.inr (treeForget.map f) (treeForget.map g)
  let inl : B ⟶ D_obj := ⟨inlV, fun _ _ h ↦ ⟨_, h, rfl⟩, fun b ↦
    ⟨fun ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ h ↦ Subtype.ext (by
      have hhe : treePushoutHt f g (inlV b₁) = treePushoutHt f g (inlV b₂) :=
        congrArg (treePushoutHt f g) (congrArg Subtype.val h)
      rcases (B.total_pred b).total ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ with h12 | h21
      · exact treeOrder_eq_of_le_of_ncard h12 hhe
      · exact (treeOrder_eq_of_le_of_ncard h21 hhe.symm).symm),
    fun ⟨_, b', hb', rfl⟩ ↦ ⟨⟨b', hb'⟩, rfl⟩⟩⟩
  let inr : C₀ ⟶ D_obj := ⟨inrV, fun _ _ h ↦ ⟨_, h, rfl⟩, fun c ↦
    ⟨fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ h ↦ Subtype.ext (by
      have hhe : treePushoutHt f g (inrV c₁) = treePushoutHt f g (inrV c₂) :=
        congrArg (treePushoutHt f g) (congrArg Subtype.val h)
      rcases (C₀.total_pred c).total ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ with h12 | h21
      · exact treeOrder_eq_of_le_of_ncard h12 hhe
      · exact (treeOrder_eq_of_le_of_ncard h21 hhe.symm).symm),
    fun ⟨_, c', hc', rfl⟩ ↦ ⟨⟨c', hc'⟩, rfl⟩⟩⟩
  PushoutCocone.mk inl inr (TreeOrderHom.ext (funext fun a ↦
    Quot.sound (Types.Pushout.Rel.inl_inr a)))

private noncomputable def isColimitTreePushoutCocone {A B C₀ : TreeOrder.{u}} (f : A ⟶ B)
    (g : A ⟶ C₀) : IsColimit (treePushoutCocone f g) := by
  dsimp only [treePushoutCocone]
  let C := treePushoutCocone f g
  let colT := Types.Pushout.isColimitCocone (treeForget.map f) (treeForget.map g)
  let sT (s : PushoutCocone f g) : PushoutCocone (treeForget.map f) (treeForget.map g) :=
    PushoutCocone.mk (treeForget.map s.inl) (treeForget.map s.inr)
      (congrArg treeForget.map s.condition)
  refine PushoutCocone.IsColimit.mk C.condition (fun s ↦
    let uT : C.pt.carrier ⟶ s.pt.carrier := colT.desc (sT s)
    have h1 (b : B.carrier) : uT (C.inl.toFun b) = s.inl.toFun b :=
      ConcreteCategory.congr_hom (colT.fac (sT s) WalkingSpan.left) b
    have h2 (c : C₀.carrier) : uT (C.inr.toFun c) = s.inr.toFun c :=
      ConcreteCategory.congr_hom (colT.fac (sT s) WalkingSpan.right) c
    have hmono : Monotone uT := fun (x y : C.pt.carrier) (hxy : x ≤ y) ↦
      Quot.inductionOn y (fun w (hxy' : x ≤ _) ↦ by
        cases w with
        | inl b =>
          obtain ⟨b', hb', rfl⟩ := hxy'
          exact calc uT (C.inl.toFun b') = s.inl.toFun b' := h1 b'
            _ ≤ s.inl.toFun b := s.inl.monotone' hb'
            _ = uT (C.inl.toFun b) := (h1 b).symm
        | inr c =>
          obtain ⟨c', hc', rfl⟩ := hxy'
          exact calc uT (C.inr.toFun c') = s.inr.toFun c' := h2 c'
            _ ≤ s.inr.toFun c := s.inr.monotone' hc'
            _ = uT (C.inr.toFun c) := (h2 c).symm) hxy
    have hbij_from : ∀ {X : TreeOrder.{u}} (ι : X ⟶ C.pt) (j : X ⟶ s.pt),
        (∀ x, uT (ι.toFun x) = j.toFun x) → ∀ x₀ : X.carrier,
        Function.Bijective (fun x : {x : C.pt.carrier // x ≤ ι.toFun x₀} ↦
          (⟨uT x.1, hmono x.2⟩ : {z : s.pt.carrier // z ≤ uT (ι.toFun x₀)})) := by
      intro X ι j hι x₀
      let e : {z : s.pt.carrier // z ≤ j.toFun x₀} ≃
          {z : s.pt.carrier // z ≤ uT (ι.toFun x₀)} :=
        Equiv.subtypeEquivRight fun z ↦ by rw [hι x₀]
      have hcomp : Function.Bijective ((fun x : {x // x ≤ ι.toFun x₀} ↦
          (⟨uT x.1, hmono x.2⟩ : {z // z ≤ uT (ι.toFun x₀)})) ∘
          (fun x : {x // x ≤ x₀} ↦
            (⟨ι.toFun x.1, ι.monotone' x.2⟩ : {x // x ≤ ι.toFun x₀}))) := by
        have hcomp_eq : ((fun x : {x // x ≤ ι.toFun x₀} ↦
            (⟨uT x.1, hmono x.2⟩ : {z // z ≤ uT (ι.toFun x₀)})) ∘
            (fun x : {x // x ≤ x₀} ↦
              (⟨ι.toFun x.1, ι.monotone' x.2⟩ : {x // x ≤ ι.toFun x₀}))) =
            e ∘ (fun x : {x // x ≤ x₀} ↦ ⟨j.toFun x.1, j.monotone' x.2⟩) :=
          funext fun x ↦ Subtype.ext (hι x.1)
        rw [hcomp_eq]; exact e.bijective.comp (j.bij_pred x₀)
      exact (Function.Bijective.of_comp_iff _ (ι.bij_pred x₀)).mp hcomp
    have hbij (y : C.pt.carrier) : Function.Bijective (fun x : {x : C.pt.carrier // x ≤ y} ↦
        (⟨uT x.1, hmono x.2⟩ : {z : s.pt.carrier // z ≤ uT y})) := Quot.inductionOn y fun w ↦ by
      cases w with
      | inl b => exact hbij_from C.inl s.inl h1 b
      | inr c => exact hbij_from C.inr s.inr h2 c
    ⟨uT, hmono, hbij⟩)
    (fun s ↦ TreeOrderHom.ext (funext (ConcreteCategory.congr_hom (colT.fac (sT s) .left))))
    (fun s ↦ TreeOrderHom.ext (funext (ConcreteCategory.congr_hom (colT.fac (sT s) .right))))
    (fun s m hm1 hm2 ↦ by
      have hm' : treeForget.map m = colT.desc (sT s) := PushoutCocone.IsColimit.hom_ext colT
        (congrArg treeForget.map hm1) (congrArg treeForget.map hm2)
      exact TreeOrderHom.ext (funext (ConcreteCategory.congr_hom hm')))

instance : HasPushouts (TreeOrder.{u}) where
  has_colimit F := by
    have _ : HasPushout (F.map WalkingSpan.Hom.fst) (F.map WalkingSpan.Hom.snd) :=
      ⟨⟨⟨treePushoutCocone _ _, isColimitTreePushoutCocone _ _⟩⟩⟩
    exact hasColimit_of_iso (diagramIsoSpan F)

instance : PreservesColimitsOfShape WalkingSpan (treeForget.{u}) where
  preservesColimit {K} := by
    let f := K.map WalkingSpan.Hom.fst; let g := K.map WalkingSpan.Hom.snd
    let c := treePushoutCocone f g
    have hpo : IsPushout (treeForget.map f) (treeForget.map g)
        (treeForget.map c.inl) (treeForget.map c.inr) :=
      IsPushout.of_isColimit
        (Types.Pushout.isColimitCocone (treeForget.map f) (treeForget.map g))
    have _ : PreservesColimit (span f g) treeForget :=
      (IsPushout.of_isColimit (isColimitTreePushoutCocone f g)).preservesColimit_span_iff.mpr hpo
    exact preservesColimit_of_iso_diagram treeForget (diagramIsoSpan K).symm

/-- The category `TreeOrder` of tree orders is adhesive (`Example \label{ex:1}`). -/
theorem adhesive_treeOrder : Adhesive (TreeOrder.{u}) :=
  adhesive_of_preserves_and_reflects_isomorphism (treeForget.{u})

/-- Endofunctor `X ↦ X × X` on `Type u`. -/
@[expose] def pairFunctor : Type u ⥤ Type u where
  obj X := X × X
  map f := ↾Prod.map f f
  map_id _ := rfl
  map_comp _ _ := rfl

lemma pairFunctor_def : pairFunctor.{u} = { obj := fun X ↦ X × X, map := fun f ↦ ↾Prod.map f f } :=
  rfl

@[simp]
theorem pairFunctor_obj (X : Type u) : pairFunctor.obj X = (X × X) := rfl

@[simp]
theorem pairFunctor_map {X Y : Type u} (f : X ⟶ Y) : pairFunctor.map f = ↾Prod.map f f := rfl

private lemma type_preservesPullbacks_of_isPullback (F : Type u ⥤ Type u)
    (hpb : ∀ ⦃A B C₀ D : Type u⦄ {t : A ⟶ B} {l : A ⟶ C₀} {r : B ⟶ D} {b : C₀ ⟶ D},
      IsPullback t l r b → IsPullback (F.map t) (F.map l) (F.map r) (F.map b)) :
    PreservesLimitsOfShape WalkingCospan F where
  preservesLimit {K} := by
    let f := K.map WalkingCospan.Hom.inl; let g := K.map WalkingCospan.Hom.inr
    have _ : PreservesLimit (cospan f g) F :=
      (IsPullback.of_hasPullback f g).preservesLimit_cospan_iff.mpr
        (hpb (IsPullback.of_hasPullback f g))
    exact preservesLimit_of_iso_diagram F (diagramIsoCospan K).symm

instance : PreservesLimitsOfShape WalkingCospan (pairFunctor.{u}) :=
  type_preservesPullbacks_of_isPullback pairFunctor fun {A B C₀ D t l r b} H ↦ by
    rw [Types.isPullback_iff] at H ⊢
    refine ⟨ConcreteCategory.hom_ext _ _ (fun ⟨x₁, x₂⟩ ↦ by
        simpa using Prod.ext
          (ConcreteCategory.congr_hom H.1 x₁) (ConcreteCategory.congr_hom H.1 x₂)),
      fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ⟨h1, h2⟩ ↦ Prod.ext
        (H.2.1 _ _ ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩)
        (H.2.1 _ _ ⟨congrArg Prod.snd h1, congrArg Prod.snd h2⟩),
      fun ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ hbc ↦
        let ⟨a₁, ha1b, ha1c⟩ := H.2.2 _ _ (congrArg Prod.fst hbc)
        let ⟨a₂, ha2b, ha2c⟩ := H.2.2 _ _ (congrArg Prod.snd hbc)
        ⟨(a₁, a₂), Prod.ext ha1b ha2b, Prod.ext ha1c ha2c⟩⟩

/-- Hierarchical graphs `HGraph := Comma treeForget pairFunctor` (`Example \label{ex:1}`,
`main.tex:527-529`). -/
abbrev HGraph : Type (u + 1) := Comma (treeForget.{u}) (pairFunctor.{u})

private lemma comma_mono_iff_local {X : Type*} [Category X] {Y : Type*} [Category Y]
    {Z : Type*} [Category Z] {L : X ⥤ Z} {R : Y ⥤ Z} [HasPullbacks X] [HasPullbacks Y]
    [PreservesLimitsOfShape WalkingCospan R] {A B : Comma L R} (f : A ⟶ B) :
    Mono f ↔ Mono f.left ∧ Mono f.right := by
  refine ⟨fun _ ↦ ?_, fun ⟨hl, hr⟩ ↦ ⟨fun {W} a b hab ↦ by
    ext <;> [exact hl.right_cancellation _ _ (congrArg CommaMorphism.left hab);
      exact hr.right_cancellation _ _ (congrArg CommaMorphism.right hab)]⟩⟩
  let lim := Comma.coneOfPreservesIsLimit (cospan f f) (limit.isLimit _) (limit.isLimit _)
  have _ : PreservesLimit (cospan f f) (Comma.fst L R) := preservesLimit_of_preserves_limit_cone
    lim (IsLimit.ofIsoLimit (limit.isLimit _) (Cone.ext (Iso.refl _) fun j ↦ by
      change (limit.cone _).π.app j = 𝟙 _ ≫ _; exact (Category.id_comp _).symm))
  have _ : PreservesLimit (cospan f f) (Comma.snd L R) := preservesLimit_of_preserves_limit_cone
    lim (IsLimit.ofIsoLimit (limit.isLimit _) (Cone.ext (Iso.refl _) fun j ↦ by
      change (limit.cone _).π.app j = 𝟙 _ ≫ _; exact (Category.id_comp _).symm))
  exact ⟨IsKernelPair.mono_of_isIso_fst ((IsKernelPair.id_of_mono f).map (Comma.fst L R)),
    IsKernelPair.mono_of_isIso_fst ((IsKernelPair.id_of_mono f).map (Comma.snd L R))⟩

private lemma adhesive_comma_of {X : Type*} [Category X] {Y : Type*} [Category Y]
    {Z : Type*} [Category Z] [HasPullbacks X] [HasPushouts X] [HasPullbacks Y]
    [HasPushouts Y] (L : X ⥤ Z) (R : Y ⥤ Z) [PreservesColimitsOfShape WalkingSpan L]
    [PreservesLimitsOfShape WalkingCospan R] [Adhesive X] [Adhesive Y] :
    Adhesive (Comma L R) := by
  have hC := isMNAdhesive_comma_repaired L R (adhesive_iff_isMNAdhesive.mp inferInstance)
    (adhesive_iff_isMNAdhesive.mp inferInstance)
  have hM : commaMorphismProperty L R (MorphismProperty.monomorphisms X)
      (MorphismProperty.monomorphisms Y) = MorphismProperty.monomorphisms (Comma L R) := by
    ext _ _ f; rw [mem_commaMorphismProperty_iff]; exact (comma_mono_iff_local f).symm
  have hN : commaMorphismProperty L R (⊤ : MorphismProperty X) (⊤ : MorphismProperty Y) = ⊤ := by
    ext _ _ _; simp
  rw [hM, hN] at hC; exact adhesive_iff_isMNAdhesive.mpr hC

/-- Every comma category `Comma treeForget R` with `R` preserving pullbacks is adhesive. -/
theorem adhesive_comma_treeOrder (R : Type u ⥤ Type u) [PreservesLimitsOfShape WalkingCospan R] :
    Adhesive (Comma (treeForget.{u}) R) :=
  have _ := adhesive_treeOrder.{u}; adhesive_comma_of (treeForget.{u}) R

/-- The category `HGraph` of hierarchical graphs is adhesive (`Example \label{ex:1}`,
`main.tex:529`). -/
theorem adhesive_hGraph : Adhesive (HGraph.{u}) :=
  adhesive_comma_treeOrder (pairFunctor.{u})

end TreeOrdersAndHGraph

end Papers.arxiv_2401_12638
