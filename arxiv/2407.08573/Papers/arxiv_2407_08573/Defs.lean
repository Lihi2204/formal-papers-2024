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

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.Order.Category.PartOrd
public import Mathlib.Order.Category.Preord
public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Core Definitions for Ordered Families and Lax Comma Categories

This module defines the order-theoretic hypotheses on a preorder `X` and the categories used
throughout *Effective descent morphisms of ordered families* (`arXiv:2407.08573`):

1. **Order-theoretic properties of preorders**:
   - `HasLocalBinaryMeets X`, `HasBinaryMeets X`, `IsCompletePreorder X`, `IsLocallyComplete X`,
     `IsCartesianClosedPreorder X`, `IsLocallyCartesianClosed X`, `IsLocallyFrame X`.
   - Local greatest lower bounds (`localMeet`), local least upper bounds (`IsLocalLUB`, `localSup`,
     `localBot`), upward invariance of local joins, and local infinite distributivity under
     `IsLocallyCartesianClosed`.
2. **Pullbacks in `Preord`, `PartOrd`, and `FormalCoproduct X`**:
   - Scoped `HasPullbacks` instances for `Preord.{u}`, `PartOrd.{u}`, and thin preorder categories
     `X` with `HasLocalBinaryMeets X` (automatically endowing `FormalCoproduct.{w} X` with
     pullbacks via Mathlib's `FormalCoproduct.instHasPullbacks`).
3. **Lax comma and intermediate fiber-product categories**:
   - `LaxCommaPreord X` ($\mathsf{Ord} // X$), `PreordProdFam X`
     ($\mathsf{Ord} \times_{\mathsf{Set}} \mathsf{Fam}(X)$), and `LaxCommaPartOrd X`
     ($\mathsf{Pos} // X$), together with their pullback constructions, forgetful/projection
     functors, and the fully faithful pullback-preserving embedding
     `laxCommaToProdFam : LaxCommaPreord X ⥤ PreordProdFam X`.

## Main declarations
- `Papers.arxiv_2407_08573.HasLocalBinaryMeets`, `Papers.arxiv_2407_08573.HasBinaryMeets`,
  `Papers.arxiv_2407_08573.IsCompletePreorder`, `Papers.arxiv_2407_08573.IsLocallyComplete`,
  `Papers.arxiv_2407_08573.IsCartesianClosedPreorder`,
  `Papers.arxiv_2407_08573.IsLocallyCartesianClosed`,
  `Papers.arxiv_2407_08573.IsLocallyFrame`
- `Papers.arxiv_2407_08573.IsLocalLUB`, `Papers.arxiv_2407_08573.localMeet`,
  `Papers.arxiv_2407_08573.localSup`, `Papers.arxiv_2407_08573.localBot`
- `Papers.arxiv_2407_08573.LaxCommaPreord`, `Papers.arxiv_2407_08573.PreordProdFam`,
  `Papers.arxiv_2407_08573.LaxCommaPartOrd`
- `Papers.arxiv_2407_08573.laxCommaToPreord`, `Papers.arxiv_2407_08573.laxCommaToFam`,
  `Papers.arxiv_2407_08573.prodFamToPreord`, `Papers.arxiv_2407_08573.prodFamToFam`,
  `Papers.arxiv_2407_08573.laxCommaToProdFam`, `Papers.arxiv_2407_08573.laxCommaPartOrdToPreord`

## Source correspondence
Matches the definitions in `main.tex` (`arXiv:2407.08573`):
- Introduction & Section 1 (lines 128--145, 254--256, 392--421): `LaxCommaPreord`,
  `FormalCoproduct`, `HasLocalBinaryMeets`, `IsCompletePreorder`, `IsLocallyComplete`,
  `IsCartesianClosedPreorder`, `IsLocallyCartesianClosed`.
- Section 3 (lines 631--671): `PreordProdFam`, `prodFamToPreord`, `prodFamToFam`,
  `laxCommaToProdFam`, `essImage_laxCommaToProdFam_iff`.
- Appendix A (lines 1018--1023, 1105--1106): `LaxCommaPartOrd`, `laxCommaPartOrdToPreord`,
  `IsLocallyFrame`.

## Formalization Notes
None.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace Papers.arxiv_2407_08573

section OrderDefinitions

universe u

/-- A preorder `X` *locally has binary meets* if every principal downset `↓ x = Set.Iic x`
admits binary meets (equivalently, `X` viewed as a thin category has pullbacks). -/
class HasLocalBinaryMeets (X : Type u) [Preorder X] : Prop where
  /-- Every pair of elements bounded above by `x` admits a greatest lower bound in `X`. -/
  exists_isGLB : ∀ {x y z : X}, y ≤ x → z ≤ x → ∃ m : X, IsGLB ({y, z} : Set X) m

/-- A preorder `X` *has binary meets* if every pair of elements has a greatest lower bound. -/
class HasBinaryMeets (X : Type u) [Preorder X] : Prop where
  /-- Every pair of elements in `X` admits a greatest lower bound. -/
  exists_isGLB : ∀ (y z : X), ∃ m : X, IsGLB ({y, z} : Set X) m

instance instHasLocalBinaryMeetsOfHasBinaryMeets {X : Type u} [Preorder X] [HasBinaryMeets X] :
    HasLocalBinaryMeets X where
  exists_isGLB _ _ := HasBinaryMeets.exists_isGLB _ _

/-- A preorder `X` is *complete* if every subset admits a least upper bound (equivalently,
every subset admits a greatest lower bound). -/
class IsCompletePreorder (X : Type u) [Preorder X] : Prop where
  /-- Every subset of `X` has a least upper bound. -/
  exists_isLUB : ∀ S : Set X, ∃ s : X, IsLUB S s

/-- A preorder `X` is *locally complete* if every principal downset `↓ x = Set.Iic x` is a
complete preorder. -/
class IsLocallyComplete (X : Type u) [Preorder X] : Prop where
  /-- Every subset of `Set.Iic x` has a least upper bound in `Set.Iic x`. -/
  exists_isLUB : ∀ (x : X) (S : Set (Set.Iic x)), ∃ s : Set.Iic x, IsLUB S s

variable {X : Type u} [Preorder X]

/-- `w` is a *local least upper bound* of `S` in `↓ x` (`Set.Iic x`): `w ≤ x`, `w` is an upper
bound of `S`, and `w ≤ u` for every upper bound `u ≤ x` of `S`. -/
def IsLocalLUB (x : X) (S : Set X) (w : X) : Prop :=
  w ≤ x ∧ (∀ s ∈ S, s ≤ w) ∧ ∀ u : X, u ≤ x → (∀ s ∈ S, s ≤ u) → w ≤ u

/-- Unfolding characterization of `IsLocalLUB`. -/
@[simp, grind =]
lemma isLocalLUB_iff (x : X) (S : Set X) (w : X) :
    IsLocalLUB x S w ↔
      w ≤ x ∧ (∀ s ∈ S, s ≤ w) ∧ ∀ u : X, u ≤ x → (∀ s ∈ S, s ≤ u) → w ≤ u :=
  Iff.rfl

/-- `IsLocalLUB` is invariant under order-isomorphism (`AntisymmRel`) in the join value. -/
lemma IsLocalLUB.of_antisymmRel {x : X} {S : Set X} {w w' : X}
    (hw : IsLocalLUB x S w) (h : AntisymmRel (· ≤ ·) w w') :
    IsLocalLUB x S w' :=
  ⟨h.2.trans hw.1, fun s hs ↦ (hw.2.1 s hs).trans h.1,
    fun u hux hu ↦ h.2.trans (hw.2.2 u hux hu)⟩

/-- Any two local least upper bounds of the same set in `↓ x` are order-isomorphic. -/
lemma IsLocalLUB.antisymmRel {x : X} {S : Set X} {w₁ w₂ : X}
    (h₁ : IsLocalLUB x S w₁) (h₂ : IsLocalLUB x S w₂) :
    AntisymmRel (· ≤ ·) w₁ w₂ :=
  ⟨h₁.2.2 w₂ h₂.1 h₂.2.1, h₂.2.2 w₁ h₁.1 h₁.2.1⟩

/-- If `w` is a global least upper bound of `S` in `X` and `w ≤ x`, then `w` is a local least
upper bound of `S` in `↓ x`. -/
lemma IsLUB.isLocalLUB {x : X} {S : Set X} {w : X} (hw : IsLUB S w) (hwx : w ≤ x) :
    IsLocalLUB x S w :=
  ⟨hwx, fun _ hs ↦ hw.1 hs, fun _ _ hu ↦ hw.2 hu⟩

/-- A complete preorder admits all greatest lower bounds. -/
lemma IsCompletePreorder.exists_isGLB [IsCompletePreorder X] (S : Set X) :
    ∃ m : X, IsGLB S m := by
  obtain ⟨m, hm⟩ := IsCompletePreorder.exists_isLUB (lowerBounds S)
  exact ⟨m, fun _ hs ↦ hm.2 fun _ hu ↦ hu hs, fun _ hu ↦ hm.1 hu⟩

instance instHasBinaryMeetsOfComplete [IsCompletePreorder X] : HasBinaryMeets X where
  exists_isGLB y z := IsCompletePreorder.exists_isGLB {y, z}

instance instIsLocallyCompleteOfComplete [IsCompletePreorder X] : IsLocallyComplete X where
  exists_isLUB x S := by
    obtain ⟨s, hs⟩ := IsCompletePreorder.exists_isLUB (Subtype.val '' S)
    have hsx : s ≤ x := hs.2 fun _ ⟨a, _, ha⟩ ↦ ha ▸ a.2
    refine ⟨⟨s, hsx⟩, fun a ha ↦ hs.1 ⟨a, ha, rfl⟩, fun u hu ↦ hs.2 fun _ ⟨a, ha, ha'⟩ ↦ ?_⟩
    rw [← ha']
    exact hu ha

/-- Every complete lattice is a complete preorder. -/
instance instIsCompletePreorderOfCompleteLattice {L : Type u} [CompleteLattice L] :
    IsCompletePreorder L where
  exists_isLUB S := ⟨sSup S, isLUB_sSup S⟩

/-- Every complete preorder has a bottom element. -/
lemma IsCompletePreorder.exists_bot [IsCompletePreorder X] : ∃ b : X, ∀ x : X, b ≤ x := by
  obtain ⟨b, hb⟩ := IsCompletePreorder.exists_isLUB (∅ : Set X)
  exact ⟨b, fun _ ↦ hb.2 fun _ h ↦ h.elim⟩

/-- In a locally complete preorder, every subset of `↓ x` has a greatest lower bound in `↓ x`. -/
lemma IsLocallyComplete.exists_isGLB_iic [IsLocallyComplete X] (x : X) (S : Set (Set.Iic x)) :
    ∃ m : Set.Iic x, IsGLB S m := by
  obtain ⟨m, hm⟩ := IsLocallyComplete.exists_isLUB x (lowerBounds S)
  exact ⟨m, fun _ hs ↦ hm.2 fun _ hu ↦ hu hs, fun _ hu ↦ hm.1 hu⟩

instance instHasLocalBinaryMeetsOfLocallyComplete [IsLocallyComplete X] :
    HasLocalBinaryMeets X where
  exists_isGLB {x y z} hy hz := by
    let p₁ : Set.Iic x := ⟨y, hy⟩
    let p₂ : Set.Iic x := ⟨z, hz⟩
    obtain ⟨m, hm⟩ := IsLocallyComplete.exists_isGLB_iic x ({p₁, p₂} : Set (Set.Iic x))
    refine ⟨m.1, ?_, ?_⟩
    · rintro u (rfl | rfl)
      · exact hm.1 (Or.inl rfl)
      · exact hm.1 (Or.inr rfl)
    · intro u hu
      have huy : u ≤ y := hu (Or.inl rfl)
      have huz : u ≤ z := hu (Or.inr rfl)
      have hu_mem : (⟨u, huy.trans hy⟩ : Set.Iic x) ∈ lowerBounds ({p₁, p₂} : Set (Set.Iic x)) := by
        rintro v (rfl | rfl)
        · exact huy
        · exact huz
      exact hm.2 hu_mem

/-- Chosen binary meet of `y, z ≤ x` in a preorder with local binary meets. -/
noncomputable def localMeet [HasLocalBinaryMeets X] {x y z : X} (hy : y ≤ x) (hz : z ≤ x) : X :=
  (HasLocalBinaryMeets.exists_isGLB hy hz).choose

/-- `localMeet hy hz` is a greatest lower bound of `{y, z}` in `X`. -/
lemma isGLB_localMeet [HasLocalBinaryMeets X] {x y z : X} (hy : y ≤ x) (hz : z ≤ x) :
    IsGLB ({y, z} : Set X) (localMeet hy hz) :=
  (HasLocalBinaryMeets.exists_isGLB hy hz).choose_spec

/-- Left projection bound `localMeet hy hz ≤ y`. -/
lemma localMeet_le_left [HasLocalBinaryMeets X] {x y z : X} (hy : y ≤ x) (hz : z ≤ x) :
    localMeet hy hz ≤ y :=
  (isGLB_localMeet hy hz).1 (Or.inl rfl)

/-- Right projection bound `localMeet hy hz ≤ z`. -/
lemma localMeet_le_right [HasLocalBinaryMeets X] {x y z : X} (hy : y ≤ x) (hz : z ≤ x) :
    localMeet hy hz ≤ z :=
  (isGLB_localMeet hy hz).1 (Or.inr rfl)

/-- Universal property of `localMeet hy hz`. -/
lemma le_localMeet [HasLocalBinaryMeets X] {x y z w : X} (hy : y ≤ x) (hz : z ≤ x)
    (hwy : w ≤ y) (hwz : w ≤ z) : w ≤ localMeet hy hz :=
  (isGLB_localMeet hy hz).2 (by rintro u (rfl | rfl) <;> assumption)

/-- `localMeet hy hz` is bounded above by `x`. -/
lemma localMeet_le_bound [HasLocalBinaryMeets X] {x y z : X} (hy : y ≤ x) (hz : z ≤ x) :
    localMeet hy hz ≤ x :=
  (localMeet_le_left hy hz).trans hy

/-- Any two greatest lower bounds of `{y, z}` are order-isomorphic. -/
lemma isGLB_pair_antisymmRel {y z m₁ m₂ : X}
    (h₁ : IsGLB ({y, z} : Set X) m₁) (h₂ : IsGLB ({y, z} : Set X) m₂) :
    AntisymmRel (· ≤ ·) m₁ m₂ :=
  ⟨h₂.2 h₁.1, h₁.2 h₂.1⟩

/-- Monotonicity of `localMeet` in both arguments. -/
lemma localMeet_mono [HasLocalBinaryMeets X] {x₁ x₂ y₁ y₂ z₁ z₂ : X}
    (hy₁ : y₁ ≤ x₁) (hz₁ : z₁ ≤ x₁) (hy₂ : y₂ ≤ x₂) (hz₂ : z₂ ≤ x₂)
    (hy : y₁ ≤ y₂) (hz : z₁ ≤ z₂) :
    localMeet hy₁ hz₁ ≤ localMeet hy₂ hz₂ :=
  le_localMeet hy₂ hz₂
    ((localMeet_le_left hy₁ hz₁).trans hy)
    ((localMeet_le_right hy₁ hz₁).trans hz)

/-- Commutativity of `localMeet` up to `AntisymmRel`. -/
lemma localMeet_comm_antisymmRel [HasLocalBinaryMeets X] {x y z : X} (hy : y ≤ x) (hz : z ≤ x) :
    AntisymmRel (· ≤ ·) (localMeet hy hz) (localMeet hz hy) :=
  ⟨le_localMeet hz hy (localMeet_le_right hy hz) (localMeet_le_left hy hz),
    le_localMeet hy hz (localMeet_le_right hz hy) (localMeet_le_left hz hy)⟩

/-- Chosen local join of `S ⊆ ↓ x` in a locally complete preorder. -/
noncomputable def localSup [IsLocallyComplete X] (x : X) (S : Set X) : X :=
  (IsLocallyComplete.exists_isLUB x { y : Set.Iic x | y.1 ∈ S }).choose.1

/-- `localSup x S` is a local least upper bound of `S` in `↓ x` whenever `S ⊆ ↓ x`. -/
lemma isLocalLUB_localSup [IsLocallyComplete X] (x : X) (S : Set X) (hS : ∀ s ∈ S, s ≤ x) :
    IsLocalLUB x S (localSup x S) := by
  let h := (IsLocallyComplete.exists_isLUB x { y : Set.Iic x | y.1 ∈ S }).choose_spec
  refine ⟨(IsLocallyComplete.exists_isLUB x { y : Set.Iic x | y.1 ∈ S }).choose.2,
    fun s hs ↦ h.1 (show (⟨s, hS s hs⟩ : Set.Iic x) ∈ { y : Set.Iic x | y.1 ∈ S } from hs),
    fun u hux hu ↦ h.2 (show (⟨u, hux⟩ : Set.Iic x) ∈ upperBounds { y : Set.Iic x | y.1 ∈ S }
      from fun y hy ↦ hu y.1 hy)⟩

/-- Upper bound property `s ≤ localSup x S` for `s ∈ S` when `S ⊆ ↓ x`. -/
lemma le_localSup [IsLocallyComplete X] {x : X} {S : Set X} (hS : ∀ s ∈ S, s ≤ x)
    {s : X} (hs : s ∈ S) : s ≤ localSup x S :=
  (isLocalLUB_localSup x S hS).2.1 s hs

/-- Universal property of `localSup x S` against upper bounds `u ≤ x`. -/
lemma localSup_le [IsLocallyComplete X] {x u : X} {S : Set X} (hS : ∀ s ∈ S, s ≤ x)
    (hux : u ≤ x) (hu : ∀ s ∈ S, s ≤ u) : localSup x S ≤ u :=
  (isLocalLUB_localSup x S hS).2.2 u hux hu

/-- `localSup x S ≤ x`. -/
lemma localSup_le_bound [IsLocallyComplete X] (x : X) (S : Set X) :
    localSup x S ≤ x :=
  (IsLocallyComplete.exists_isLUB x { y : Set.Iic x | y.1 ∈ S }).choose.2

/-- Chosen bottom element `⊥_x` of the principal downset `↓ x` in a locally complete preorder. -/
noncomputable def localBot [IsLocallyComplete X] (x : X) : X :=
  localSup x ∅

/-- `localBot x ≤ y` for every `y ≤ x`. -/
lemma localBot_le [IsLocallyComplete X] {x y : X} (hy : y ≤ x) : localBot x ≤ y :=
  localSup_le (fun _ h ↦ h.elim) hy (fun _ h ↦ h.elim)

/-- `localBot x ≤ x`. -/
lemma localBot_le_self [IsLocallyComplete X] (x : X) : localBot x ≤ x :=
  localSup_le_bound x ∅

/-- **Upward invariance of local joins**: in a locally complete preorder `X`, if `x₁ ≤ x₂` and
`S ⊆ ↓ x₁`, then `w` is a local least upper bound of `S` in `↓ x₁` if and only if `w ≤ x₁` and
`w` is a local least upper bound of `S` in `↓ x₂`. -/
theorem isLocalLUB_iff_of_le [IsLocallyComplete X] {x₁ x₂ : X} (hx : x₁ ≤ x₂)
    {S : Set X} (hS : ∀ s ∈ S, s ≤ x₁) {w : X} (hw : w ≤ x₁) :
    IsLocalLUB x₁ S w ↔ IsLocalLUB x₂ S w := by
  constructor
  · intro h₁
    refine ⟨hw.trans hx, h₁.2.1, fun u hux₂ hu ↦ ?_⟩
    have hm_le : localMeet hux₂ hx ≤ x₁ := localMeet_le_right hux₂ hx
    have hm_ub : ∀ s ∈ S, s ≤ localMeet hux₂ hx := fun s hs ↦
      le_localMeet hux₂ hx (hu s hs) (hS s hs)
    exact (h₁.2.2 _ hm_le hm_ub).trans (localMeet_le_left hux₂ hx)
  · intro h₂
    exact ⟨hw, h₂.2.1, fun u hux₁ hu ↦ h₂.2.2 u (hux₁.trans hx) hu⟩

end OrderDefinitions

section CartesianClosedAndFrames

universe u

/-- A preorder `X` is *cartesian closed* if it has binary meets and exponentials `z ^ y`
satisfying `x ∧ y ≤ z ↔ x ≤ z ^ y`. -/
class IsCartesianClosedPreorder (X : Type u) [Preorder X] : Prop where
  /-- `X` admits all binary meets. -/
  hasBinaryMeets : HasBinaryMeets X
  /-- For all `y, z : X`, there is an exponential `e` such that `x ∧ y ≤ z ↔ x ≤ e`. -/
  exists_exp : ∀ (y z : X), ∃ e : X, ∀ (x m : X), IsGLB ({x, y} : Set X) m → (m ≤ z ↔ x ≤ e)

attribute [local instance] IsCartesianClosedPreorder.hasBinaryMeets

/-- A preorder `X` is *locally cartesian closed* if every principal downset `↓ x = Set.Iic x`
is a cartesian closed preorder. -/
class IsLocallyCartesianClosed (X : Type u) [Preorder X] : Prop where
  /-- Every principal downset `Set.Iic x` is cartesian closed. -/
  iic_cartesianClosed : ∀ x : X, IsCartesianClosedPreorder (Set.Iic x)

attribute [local instance] IsLocallyCartesianClosed.iic_cartesianClosed

/-- **Local infinite distributivity**: in a locally complete, locally cartesian closed preorder
`X`, local meets distribute over local joins inside every principal downset `↓ x`. -/
theorem IsLocallyCartesianClosed.isLocalLUB_meet {X : Type u} [Preorder X] [IsLocallyComplete X]
    [IsLocallyCartesianClosed X] {x w u : X} (hw : w ≤ x) {S : Set X} (hS : ∀ s ∈ S, s ≤ x)
    (hu : IsLocalLUB x S u) :
    IsLocalLUB x { z : X | ∃ s ∈ S, ∃ (hs : s ≤ x), z = localMeet hw hs }
      (localMeet hw hu.1) := by
  refine ⟨localMeet_le_bound hw hu.1, ?_, ?_⟩
  · rintro z ⟨s, hs, hsx, rfl⟩
    exact localMeet_mono hw hsx hw hu.1 le_rfl (hu.2.1 s hs)
  · intro v hvx hv
    obtain ⟨e, he⟩ :=
      (IsLocallyCartesianClosed.iic_cartesianClosed x).exists_exp ⟨w, hw⟩ ⟨v, hvx⟩
    have hu_le_e : u ≤ e.1 := by
      refine hu.2.2 e.1 e.2 fun s hs ↦ ?_
      have hsx : s ≤ x := hS s hs
      have hGLB_iic : IsGLB ({⟨s, hsx⟩, ⟨w, hw⟩} : Set (Set.Iic x))
          ⟨localMeet hsx hw, localMeet_le_bound hsx hw⟩ := by
        refine ⟨?_, ?_⟩
        · rintro a (rfl | rfl)
          · exact localMeet_le_left hsx hw
          · exact localMeet_le_right hsx hw
        · intro a ha
          exact le_localMeet hsx hw (ha (Or.inl rfl)) (ha (Or.inr rfl))
      have hle_v : localMeet hsx hw ≤ v :=
        (localMeet_comm_antisymmRel hsx hw).1.trans (hv _ ⟨s, hs, hsx, rfl⟩)
      exact (he ⟨s, hsx⟩ ⟨localMeet hsx hw, localMeet_le_bound hsx hw⟩ hGLB_iic).mp hle_v
    have hGLB_u : IsGLB ({⟨u, hu.1⟩, ⟨w, hw⟩} : Set (Set.Iic x))
        ⟨localMeet hu.1 hw, localMeet_le_bound hu.1 hw⟩ := by
      refine ⟨?_, ?_⟩
      · rintro a (rfl | rfl)
        · exact localMeet_le_left hu.1 hw
        · exact localMeet_le_right hu.1 hw
      · intro a ha
        exact le_localMeet hu.1 hw (ha (Or.inl rfl)) (ha (Or.inr rfl))
    have hle : localMeet hu.1 hw ≤ v :=
      (he ⟨u, hu.1⟩ ⟨localMeet hu.1 hw, localMeet_le_bound hu.1 hw⟩ hGLB_u).mpr hu_le_e
    exact (localMeet_comm_antisymmRel hw hu.1).1.trans hle

/-- A partial order `X` is *locally a frame* if every principal downset `↓ x = Set.Iic x`
admits an `Order.Frame` structure whose underlying partial order agrees with the induced
subtype partial order. -/
class IsLocallyFrame (X : Type u) [PartialOrder X] : Prop where
  /-- Every principal downset `Set.Iic x` is a frame for the induced subtype order. -/
  iic_frame : ∀ x : X, ∃ hF : Order.Frame (Set.Iic x),
    hF.toPartialOrder = (inferInstance : PartialOrder (Set.Iic x))

instance instIsLocallyCompleteOfLocallyFrame {P : Type u} [PartialOrder P] [IsLocallyFrame P] :
    IsLocallyComplete P where
  exists_isLUB x S := by
    obtain ⟨hF, hord⟩ := IsLocallyFrame.iic_frame x
    have hle : hF.toCompleteLattice.toCompleteSemilatticeSup.toLE =
        (inferInstance : LE (Set.Iic x)) :=
      congrArg (fun p : PartialOrder (Set.Iic x) ↦ p.toLE) hord
    exact ⟨@sSup _ hF.toSupSet S,
      (congrArg (fun le ↦ @IsLUB (Set.Iic x) le S (@sSup _ hF.toSupSet S)) hle).mp
        (@isLUB_sSup _ hF.toCompleteLattice.toCompleteSemilatticeSup S)⟩

instance instIsLocallyCartesianClosedOfLocallyFrame {P : Type u} [PartialOrder P]
    [IsLocallyFrame P] : IsLocallyCartesianClosed P where
  iic_cartesianClosed x := by
    obtain ⟨hF, hord⟩ := IsLocallyFrame.iic_frame x
    have hle : hF.toPreorder.toLE = (inferInstance : LE (Set.Iic x)) :=
      congrArg (fun p : PartialOrder (Set.Iic x) ↦ p.toLE) hord
    refine ⟨⟨fun y z ↦ ⟨@Min.min _ hF.toMin y z, ?_⟩⟩, fun y z ↦ ?_⟩
    · exact (congrArg (fun le ↦ @IsGLB (Set.Iic x) le {y, z} (@Min.min _ hF.toMin y z)) hle).mp
        (@isGLB_pair _ hF.toSemilatticeInf y z)
    · refine ⟨@HImp.himp _ hF.toHImp y z, fun a m hm ↦ ?_⟩
      have hm' : @IsGLB (Set.Iic x) hF.toPreorder.toLE {a, y} m :=
        (congrArg (fun le ↦ @IsGLB (Set.Iic x) le {a, y} m) hle).mpr hm
      have hGLB := @isGLB_pair _ hF.toSemilatticeInf a y
      have hm_eq : m = @Min.min _ hF.toMin a y :=
        @IsGLB.unique _ hF.toPartialOrder _ _ _ hm' hGLB
      have h_iff := @le_himp_iff _ hF.toHeytingAlgebra.toGeneralizedHeytingAlgebra a y z
      have h_eq : (@LE.le (Set.Iic x) hF.toPreorder.toLE (@Min.min _ hF.toMin a y) z ↔
          @LE.le (Set.Iic x) hF.toPreorder.toLE a (@HImp.himp _ hF.toHImp y z)) =
          ((@Min.min _ hF.toMin a y ≤ z) ↔ (a ≤ @HImp.himp _ hF.toHImp y z)) :=
        congrArg (fun le ↦ @LE.le (Set.Iic x) le (@Min.min _ hF.toMin a y) z ↔
          @LE.le (Set.Iic x) le a (@HImp.himp _ hF.toHImp y z)) hle
      rw [hm_eq]
      exact h_eq ▸ h_iff.symm

/-- Every frame is locally a frame. -/
instance instIsLocallyFrameOfFrame {L : Type u} [Order.Frame L] : IsLocallyFrame L where
  iic_frame x := by
    let instCL : CompleteLattice (Set.Iic x) :=
      { (inferInstance : PartialOrder (Set.Iic x)) with
        sup := fun a b ↦ ⟨a.1 ⊔ b.1, sup_le a.2 b.2⟩
        le_sup_left := fun _ _ ↦ le_sup_left
        le_sup_right := fun _ _ ↦ le_sup_right
        sup_le := fun _ _ _ ha hb ↦ sup_le ha hb
        inf := fun a b ↦ ⟨a.1 ⊓ b.1, inf_le_left.trans a.2⟩
        inf_le_left := fun _ _ ↦ inf_le_left
        inf_le_right := fun _ _ ↦ inf_le_right
        le_inf := fun _ _ _ ha hb ↦ le_inf ha hb
        top := ⟨x, le_rfl⟩
        le_top := fun a ↦ a.2
        bot := ⟨⊥, bot_le⟩
        bot_le := fun _ ↦ bot_le
        sSup := fun S ↦ ⟨sSup (Subtype.val '' S), sSup_le fun _ ⟨a, _, ha⟩ ↦ ha ▸ a.2⟩
        isLUB_sSup := fun S ↦
          ⟨fun a ha ↦ le_sSup ⟨a, ha, rfl⟩,
            fun u hu ↦ sSup_le fun _ ⟨a, ha, ha'⟩ ↦ ha' ▸ hu ha⟩
        sInf := fun S ↦ ⟨x ⊓ sInf (Subtype.val '' S), inf_le_left⟩
        isGLB_sInf := fun S ↦
          ⟨fun a ha ↦ inf_le_right.trans (sInf_le ⟨a, ha, rfl⟩),
            fun u hu ↦ le_inf u.2 (le_sInf fun _ ⟨a, ha, ha'⟩ ↦ ha' ▸ hu ha)⟩ }
    let hF : Order.Frame (Set.Iic x) :=
      @Order.Frame.ofMinimalAxioms (Set.Iic x) instCL
        { inf_sSup_le_iSup_inf := fun a S ↦ by
            let : CompleteLattice (Set.Iic x) := instCL
            change a.1 ⊓ sSup (Subtype.val '' S) ≤ _
            rw [inf_sSup_eq]
            refine iSup_le fun y ↦ iSup_le fun ⟨b, hb, hby⟩ ↦ ?_
            rw [← hby]
            exact le_iSup₂_of_le (α := Set.Iic x) (f := fun b (_ : b ∈ S) ↦ a ⊓ b) b hb le_rfl }
    exact ⟨hF, rfl⟩

/-- In a preorder with global binary meets, every local join of a subset of `↓ x` is a global
join in `X`. -/
lemma IsLocalLUB.isLUB_of_hasBinaryMeets {X : Type u} [Preorder X] [HasBinaryMeets X] {x w : X}
    {S : Set X} (hS : ∀ s ∈ S, s ≤ x) (hw : IsLocalLUB x S w) : IsLUB S w := by
  refine ⟨fun s hs ↦ hw.2.1 s hs, fun u hu ↦ ?_⟩
  obtain ⟨m, hm⟩ := HasBinaryMeets.exists_isGLB u x
  have hmx : m ≤ x := hm.1 (Or.inr rfl)
  have hmu : m ≤ u := hm.1 (Or.inl rfl)
  have hm_ub : ∀ s ∈ S, s ≤ m := fun s hs ↦ hm.2 (by
    rintro v (rfl | rfl)
    · exact hu hs
    · exact hS s hs)
  exact (hw.2.2 m hmx hm_ub).trans hmu

end CartesianClosedAndFrames
attribute [local instance] IsCartesianClosedPreorder.hasBinaryMeets
attribute [local instance] IsLocallyCartesianClosed.iic_cartesianClosed

section PullbacksUpstream

universe u

/-- Explicit pullback cone in `Preord.{u}` with carrier `{ p : A × C // f p.1 = g p.2 }` and
product preorder. -/
def preordPullbackCone {A B C : Preord.{u}} (f : A ⟶ B) (g : C ⟶ B) : PullbackCone f g :=
  PullbackCone.mk
    (W := Preord.of { p : A × C // f p.1 = g p.2 })
    (Preord.ofHom ⟨fun p ↦ p.1.1, fun _ _ h ↦ h.1⟩)
    (Preord.ofHom ⟨fun p ↦ p.1.2, fun _ _ h ↦ h.2⟩)
    (Preord.ext fun p ↦ p.2)

/-- `preordPullbackCone f g` is a limit cone in `Preord.{u}`. -/
def preordIsLimitPullbackCone {A B C : Preord.{u}} (f : A ⟶ B) (g : C ⟶ B) :
    IsLimit (preordPullbackCone f g) :=
  PullbackCone.IsLimit.mk (preordPullbackCone f g).condition
    (fun s ↦ Preord.ofHom
      ⟨fun z ↦ ⟨(s.fst z, s.snd z), congrFun (congrArg (fun k : s.pt ⟶ B ↦ (k : s.pt → B))
        s.condition) z⟩,
        fun _ _ h ↦ ⟨s.fst.hom.monotone h, s.snd.hom.monotone h⟩⟩)
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun s _ h₁ h₂ ↦ Preord.ext fun z ↦ Subtype.ext (Prod.ext
      (congrFun (congrArg (fun k : s.pt ⟶ A ↦ (k : s.pt → A)) h₁) z)
      (congrFun (congrArg (fun k : s.pt ⟶ C ↦ (k : s.pt → C)) h₂) z)))

/-- Scoped `HasPullbacks Preord.{u}` instance. -/
scoped instance instHasPullbacksPreord : HasPullbacks Preord.{u} := by
  have : ∀ {A B C : Preord.{u}} {f : A ⟶ B} {g : C ⟶ B}, HasLimit (cospan f g) :=
    fun {A B C f g} ↦ ⟨⟨preordPullbackCone f g, preordIsLimitPullbackCone f g⟩⟩
  exact hasPullbacks_of_hasLimit_cospan _

/-- Explicit pullback cone in `PartOrd.{u}` with carrier `{ p : A × C // f p.1 = g p.2 }` and
product partial order. -/
def partOrdPullbackCone {A B C : PartOrd.{u}} (f : A ⟶ B) (g : C ⟶ B) : PullbackCone f g :=
  PullbackCone.mk
    (W := PartOrd.of { p : A × C // f p.1 = g p.2 })
    (PartOrd.ofHom ⟨fun p ↦ p.1.1, fun _ _ h ↦ h.1⟩)
    (PartOrd.ofHom ⟨fun p ↦ p.1.2, fun _ _ h ↦ h.2⟩)
    (PartOrd.ext fun p ↦ p.2)

/-- `partOrdPullbackCone f g` is a limit cone in `PartOrd.{u}`. -/
def partOrdIsLimitPullbackCone {A B C : PartOrd.{u}} (f : A ⟶ B) (g : C ⟶ B) :
    IsLimit (partOrdPullbackCone f g) :=
  PullbackCone.IsLimit.mk (partOrdPullbackCone f g).condition
    (fun s ↦ PartOrd.ofHom
      ⟨fun z ↦ ⟨(s.fst z, s.snd z), congrFun (congrArg (fun k : s.pt ⟶ B ↦ (k : s.pt → B))
        s.condition) z⟩,
        fun _ _ h ↦ ⟨s.fst.hom.monotone h, s.snd.hom.monotone h⟩⟩)
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun s _ h₁ h₂ ↦ PartOrd.ext fun z ↦ Subtype.ext (Prod.ext
      (congrFun (congrArg (fun k : s.pt ⟶ A ↦ (k : s.pt → A)) h₁) z)
      (congrFun (congrArg (fun k : s.pt ⟶ C ↦ (k : s.pt → C)) h₂) z)))

/-- Scoped `HasPullbacks PartOrd.{u}` instance. -/
scoped instance instHasPullbacksPartOrd : HasPullbacks PartOrd.{u} := by
  have : ∀ {A B C : PartOrd.{u}} {f : A ⟶ B} {g : C ⟶ B}, HasLimit (cospan f g) :=
    fun {A B C f g} ↦ ⟨⟨partOrdPullbackCone f g, partOrdIsLimitPullbackCone f g⟩⟩
  exact hasPullbacks_of_hasLimit_cospan _

/-- `forget₂ PartOrd.{u} Preord.{u}` preserves pullbacks. -/
scoped instance instPreservesPullbacksForgetPartOrd :
    PreservesLimitsOfShape WalkingCospan (forget₂ PartOrd.{u} Preord.{u}) where
  preservesLimit {K} := by
    let F := forget₂ PartOrd.{u} Preord.{u}
    let f : K.obj WalkingCospan.left ⟶ K.obj WalkingCospan.one := K.map WalkingCospan.Hom.inl
    let g : K.obj WalkingCospan.right ⟶ K.obj WalkingCospan.one := K.map WalkingCospan.Hom.inr
    let e : K ≅ cospan f g := diagramIsoCospan K
    let d := diagramIsoCospan (cospan f g ⋙ F)
    have hc : IsLimit (F.mapCone (partOrdPullbackCone f g)) :=
      (IsLimit.postcomposeHomEquiv d (F.mapCone (partOrdPullbackCone f g))) <|
        IsLimit.ofIsoLimit (preordIsLimitPullbackCone (F.map f) (F.map g))
          (Cone.ext (Iso.refl _) (by
            rintro (_ | _ | _) <;>
              (dsimp [d, F, diagramIsoCospan, preordPullbackCone, partOrdPullbackCone]; simp; rfl)))
    have : PreservesLimit (cospan f g) F :=
      preservesLimit_of_preserves_limit_cone (partOrdIsLimitPullbackCone f g) hc
    exact preservesLimit_of_iso_diagram F e.symm

/-- Scoped `HasPullbacks X` instance for a thin preorder category `X` with local binary meets,
endowing `FormalCoproduct.{w} X` with pullbacks via `FormalCoproduct.instHasPullbacks`. -/
scoped instance instHasPullbacksThinPreorder {X : Type u} [Preorder X] [HasLocalBinaryMeets X] :
    HasPullbacks X := by
  have : ∀ {y z x : X} {f : y ⟶ x} {g : z ⟶ x}, HasLimit (cospan f g) := fun {y z x f g} ↦
    let cone : PullbackCone f g :=
      PullbackCone.mk
        (W := localMeet (leOfHom f) (leOfHom g))
        (homOfLE (localMeet_le_left (leOfHom f) (leOfHom g)))
        (homOfLE (localMeet_le_right (leOfHom f) (leOfHom g)))
        (Subsingleton.elim _ _)
    ⟨⟨cone, PullbackCone.IsLimit.mk cone.condition
      (fun s ↦ homOfLE (le_localMeet (leOfHom f) (leOfHom g) (leOfHom s.fst) (leOfHom s.snd)))
      (fun _ ↦ Subsingleton.elim _ _)
      (fun _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ _ ↦ Subsingleton.elim _ _)⟩⟩
  exact hasPullbacks_of_hasLimit_cospan _

end PullbacksUpstream

section Categories

universe u

/-- Objects of the lax comma category $\mathsf{Ord} // X$: a preorder `base` together with a
monotone map `val : base →o X`. -/
structure LaxCommaPreord (X : Type u) [Preorder X] where
  /-- The underlying preorder. -/
  base : Preord.{u}
  /-- The monotone weighting map into `X`. -/
  val : base →o X

namespace LaxCommaPreord

variable {X : Type u} [Preorder X]

/-- Morphisms in $\mathsf{Ord} // X$: monotone maps `hom : A.base ⟶ B.base` satisfying
`A.val a ≤ B.val (hom a)` for all `a`. -/
@[ext]
structure Hom (A B : LaxCommaPreord X) where
  /-- The underlying monotone map in `Preord`. -/
  hom : A.base ⟶ B.base
  /-- The lax-comma inequality `α(a) ≤ β(f(a))`. -/
  le_val : ∀ a : A.base, A.val a ≤ B.val (hom a)

instance instCategory : Category.{u} (LaxCommaPreord X) where
  Hom := Hom
  id A := ⟨𝟙 A.base, fun _ ↦ le_rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun a ↦ (f.le_val a).trans (g.le_val (f.hom a))⟩

@[simp, grind =]
lemma id_hom (A : LaxCommaPreord X) : (𝟙 A : A ⟶ A).hom = 𝟙 A.base := rfl

@[simp, grind =]
lemma comp_hom {A B C : LaxCommaPreord X} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Construct an isomorphism in `LaxCommaPreord X` from an isomorphism of underlying preorders
preserving `val` up to `AntisymmRel`. -/
def isoMk {A B : LaxCommaPreord X} (e : A.base ≅ B.base)
    (h₁ : ∀ a : A.base, A.val a ≤ B.val (e.hom a))
    (h₂ : ∀ b : B.base, B.val b ≤ A.val (e.inv b)) : A ≅ B where
  hom := ⟨e.hom, h₁⟩
  inv := ⟨e.inv, h₂⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- Explicit pullback cone in `LaxCommaPreord X` for `X` with local binary meets. -/
noncomputable def pullbackCone [HasLocalBinaryMeets X] {A B C : LaxCommaPreord X}
    (f : A ⟶ B) (g : C ⟶ B) : PullbackCone f g :=
  let W : LaxCommaPreord X :=
    { base := Preord.of { p : A.base × C.base // f.hom p.1 = g.hom p.2 }
      val :=
        ⟨fun p ↦ localMeet (f.le_val p.1.1) (p.2 ▸ g.le_val p.1.2),
          fun p q hpq ↦ localMeet_mono (f.le_val p.1.1) (p.2 ▸ g.le_val p.1.2)
            (f.le_val q.1.1) (q.2 ▸ g.le_val q.1.2)
            (A.val.monotone hpq.1) (C.val.monotone hpq.2)⟩ }
  PullbackCone.mk (W := W)
    ⟨Preord.ofHom ⟨fun p ↦ p.1.1, fun _ _ h ↦ h.1⟩,
      fun p ↦ localMeet_le_left (f.le_val p.1.1) (p.2 ▸ g.le_val p.1.2)⟩
    ⟨Preord.ofHom ⟨fun p ↦ p.1.2, fun _ _ h ↦ h.2⟩,
      fun p ↦ localMeet_le_right (f.le_val p.1.1) (p.2 ▸ g.le_val p.1.2)⟩
    (Hom.ext (Preord.ext fun p ↦ p.2))

/-- `pullbackCone f g` is a limit cone in `LaxCommaPreord X`. -/
noncomputable def isLimitPullbackCone [HasLocalBinaryMeets X] {A B C : LaxCommaPreord X}
    (f : A ⟶ B) (g : C ⟶ B) : IsLimit (pullbackCone f g) :=
  PullbackCone.IsLimit.mk (pullbackCone f g).condition
    (fun s ↦
      have hcond (z : s.pt.base) : f.hom (s.fst.hom z) = g.hom (s.snd.hom z) :=
        congrFun (congrArg (fun k : s.pt.base ⟶ B.base ↦ (k : s.pt.base → B.base))
          (congrArg Hom.hom s.condition)) z
      ⟨Preord.ofHom
        ⟨fun z ↦ ⟨(s.fst.hom z, s.snd.hom z), hcond z⟩,
          fun _ _ h ↦ ⟨s.fst.hom.hom.monotone h, s.snd.hom.hom.monotone h⟩⟩,
        fun z ↦ le_localMeet (f.le_val (s.fst.hom z)) (hcond z ▸ g.le_val (s.snd.hom z))
          (s.fst.le_val z) (s.snd.le_val z)⟩)
    (fun _ ↦ Hom.ext rfl)
    (fun _ ↦ Hom.ext rfl)
    (fun s _ h₁ h₂ ↦ Hom.ext (Preord.ext fun z ↦ Subtype.ext (Prod.ext
      (congrFun (congrArg (fun k : s.pt.base ⟶ A.base ↦ (k : s.pt.base → A.base))
        (congrArg Hom.hom h₁)) z)
      (congrFun (congrArg (fun k : s.pt.base ⟶ C.base ↦ (k : s.pt.base → C.base))
        (congrArg Hom.hom h₂)) z))))

instance instHasPullbacks [HasLocalBinaryMeets X] : HasPullbacks (LaxCommaPreord X) := by
  have : ∀ {A B C : LaxCommaPreord X} {f : A ⟶ B} {g : C ⟶ B}, HasLimit (cospan f g) :=
    fun {A B C f g} ↦ ⟨⟨pullbackCone f g, isLimitPullbackCone f g⟩⟩
  exact hasPullbacks_of_hasLimit_cospan _

end LaxCommaPreord

/-- The forgetful functor $\mathsf{Ord} // X \to \mathsf{Ord}$. -/
def laxCommaToPreord (X : Type u) [Preorder X] : LaxCommaPreord X ⥤ Preord.{u} where
  obj A := A.base
  map f := f.hom

@[simp, grind =]
lemma laxCommaToPreord_obj {X : Type u} [Preorder X] (A : LaxCommaPreord X) :
    (laxCommaToPreord X).obj A = A.base := rfl

@[simp, grind =]
lemma laxCommaToPreord_map {X : Type u} [Preorder X] {A B : LaxCommaPreord X} (f : A ⟶ B) :
    (laxCommaToPreord X).map f = f.hom := rfl

/-- The forgetful functor $\mathsf{Ord} // X \to \mathsf{Fam}(X)$. -/
def laxCommaToFam (X : Type u) [Preorder X] :
    LaxCommaPreord X ⥤ FormalCoproduct.{u} X where
  obj A := ⟨A.base, fun a ↦ A.val a⟩
  map f := ⟨fun a ↦ f.hom a, fun a ↦ homOfLE (f.le_val a)⟩
  map_id _ := FormalCoproduct.hom_ext rfl fun _ ↦ Subsingleton.elim _ _
  map_comp _ _ := FormalCoproduct.hom_ext rfl fun _ ↦ Subsingleton.elim _ _

@[simp, grind =]
lemma laxCommaToFam_obj_I {X : Type u} [Preorder X] (A : LaxCommaPreord X) :
    ((laxCommaToFam X).obj A).I = A.base := rfl

@[simp, grind =]
lemma laxCommaToFam_obj_obj {X : Type u} [Preorder X] (A : LaxCommaPreord X) (a : A.base) :
    ((laxCommaToFam X).obj A).obj a = A.val a := rfl

@[simp, grind =]
lemma laxCommaToFam_map_f {X : Type u} [Preorder X] {A B : LaxCommaPreord X} (f : A ⟶ B) :
    ((laxCommaToFam X).map f).f = f.hom := rfl

/-- Objects of the fiber product $\mathsf{Ord} \times_{\mathsf{Set}} \mathsf{Fam}(X)$: a preorder
`base` paired with an arbitrary (not necessarily monotone) map `val : base → X`. -/
structure PreordProdFam (X : Type u) [Preorder X] where
  /-- The underlying preorder. -/
  base : Preord.{u}
  /-- The family of elements of `X` indexed by `base`. -/
  val : base → X

namespace PreordProdFam

variable {X : Type u} [Preorder X]

/-- Morphisms in $\mathsf{Ord} \times_{\mathsf{Set}} \mathsf{Fam}(X)$: monotone maps
`hom : A.base ⟶ B.base` with `A.val a ≤ B.val (hom a)` for all `a`. -/
@[ext]
structure Hom (A B : PreordProdFam X) where
  /-- The underlying monotone map in `Preord`. -/
  hom : A.base ⟶ B.base
  /-- The family inequality `α(a) ≤ β(f(a))`. -/
  le_val : ∀ a : A.base, A.val a ≤ B.val (hom a)

instance instCategory : Category.{u} (PreordProdFam X) where
  Hom := Hom
  id A := ⟨𝟙 A.base, fun _ ↦ le_rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun a ↦ (f.le_val a).trans (g.le_val (f.hom a))⟩

@[simp, grind =]
lemma id_hom (A : PreordProdFam X) : (𝟙 A : A ⟶ A).hom = 𝟙 A.base := rfl

@[simp, grind =]
lemma comp_hom {A B C : PreordProdFam X} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Construct an isomorphism in `PreordProdFam X` from an isomorphism of base preorders
preserving `val` up to `AntisymmRel`. -/
def isoMk {A B : PreordProdFam X} (e : A.base ≅ B.base)
    (h₁ : ∀ a : A.base, A.val a ≤ B.val (e.hom a))
    (h₂ : ∀ b : B.base, B.val b ≤ A.val (e.inv b)) : A ≅ B where
  hom := ⟨e.hom, h₁⟩
  inv := ⟨e.inv, h₂⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- Explicit pullback cone in `PreordProdFam X` for `X` with local binary meets. -/
noncomputable def pullbackCone [HasLocalBinaryMeets X] {A B C : PreordProdFam X}
    (f : A ⟶ B) (g : C ⟶ B) : PullbackCone f g :=
  let W : PreordProdFam X :=
    { base := Preord.of { p : A.base × C.base // f.hom p.1 = g.hom p.2 }
      val := fun p ↦ localMeet (f.le_val p.1.1) (p.2 ▸ g.le_val p.1.2) }
  PullbackCone.mk (W := W)
    ⟨Preord.ofHom ⟨fun p ↦ p.1.1, fun _ _ h ↦ h.1⟩,
      fun p ↦ localMeet_le_left (f.le_val p.1.1) (p.2 ▸ g.le_val p.1.2)⟩
    ⟨Preord.ofHom ⟨fun p ↦ p.1.2, fun _ _ h ↦ h.2⟩,
      fun p ↦ localMeet_le_right (f.le_val p.1.1) (p.2 ▸ g.le_val p.1.2)⟩
    (Hom.ext (Preord.ext fun p ↦ p.2))

/-- `pullbackCone f g` is a limit cone in `PreordProdFam X`. -/
noncomputable def isLimitPullbackCone [HasLocalBinaryMeets X] {A B C : PreordProdFam X}
    (f : A ⟶ B) (g : C ⟶ B) : IsLimit (pullbackCone f g) :=
  PullbackCone.IsLimit.mk (pullbackCone f g).condition
    (fun s ↦
      have hcond (z : s.pt.base) : f.hom (s.fst.hom z) = g.hom (s.snd.hom z) :=
        congrFun (congrArg (fun k : s.pt.base ⟶ B.base ↦ (k : s.pt.base → B.base))
          (congrArg Hom.hom s.condition)) z
      ⟨Preord.ofHom
        ⟨fun z ↦ ⟨(s.fst.hom z, s.snd.hom z), hcond z⟩,
          fun _ _ h ↦ ⟨s.fst.hom.hom.monotone h, s.snd.hom.hom.monotone h⟩⟩,
        fun z ↦ le_localMeet (f.le_val (s.fst.hom z)) (hcond z ▸ g.le_val (s.snd.hom z))
          (s.fst.le_val z) (s.snd.le_val z)⟩)
    (fun _ ↦ Hom.ext rfl)
    (fun _ ↦ Hom.ext rfl)
    (fun s _ h₁ h₂ ↦ Hom.ext (Preord.ext fun z ↦ Subtype.ext (Prod.ext
      (congrFun (congrArg (fun k : s.pt.base ⟶ A.base ↦ (k : s.pt.base → A.base))
        (congrArg Hom.hom h₁)) z)
      (congrFun (congrArg (fun k : s.pt.base ⟶ C.base ↦ (k : s.pt.base → C.base))
        (congrArg Hom.hom h₂)) z))))

instance instHasPullbacks [HasLocalBinaryMeets X] : HasPullbacks (PreordProdFam X) := by
  have : ∀ {A B C : PreordProdFam X} {f : A ⟶ B} {g : C ⟶ B}, HasLimit (cospan f g) :=
    fun {A B C f g} ↦ ⟨⟨pullbackCone f g, isLimitPullbackCone f g⟩⟩
  exact hasPullbacks_of_hasLimit_cospan _

end PreordProdFam

/-- First projection $\rho_1 \colon \mathsf{Ord} \times_{\mathsf{Set}} \mathsf{Fam}(X) \to
\mathsf{Ord}$. -/
def prodFamToPreord (X : Type u) [Preorder X] : PreordProdFam X ⥤ Preord.{u} where
  obj A := A.base
  map f := f.hom

@[simp, grind =]
lemma prodFamToPreord_obj {X : Type u} [Preorder X] (A : PreordProdFam X) :
    (prodFamToPreord X).obj A = A.base := rfl

@[simp, grind =]
lemma prodFamToPreord_map {X : Type u} [Preorder X] {A B : PreordProdFam X} (f : A ⟶ B) :
    (prodFamToPreord X).map f = f.hom := rfl

/-- Second projection $\rho_2 \colon \mathsf{Ord} \times_{\mathsf{Set}} \mathsf{Fam}(X) \to
\mathsf{Fam}(X)$. -/
def prodFamToFam (X : Type u) [Preorder X] : PreordProdFam X ⥤ FormalCoproduct.{u} X where
  obj A := ⟨A.base, A.val⟩
  map f := ⟨fun a ↦ f.hom a, fun a ↦ homOfLE (f.le_val a)⟩
  map_id _ := FormalCoproduct.hom_ext rfl fun _ ↦ Subsingleton.elim _ _
  map_comp _ _ := FormalCoproduct.hom_ext rfl fun _ ↦ Subsingleton.elim _ _

@[simp, grind =]
lemma prodFamToFam_obj_I {X : Type u} [Preorder X] (A : PreordProdFam X) :
    ((prodFamToFam X).obj A).I = A.base := rfl

@[simp, grind =]
lemma prodFamToFam_obj_obj {X : Type u} [Preorder X] (A : PreordProdFam X) (a : A.base) :
    ((prodFamToFam X).obj A).obj a = A.val a := rfl

@[simp, grind =]
lemma prodFamToFam_map_f {X : Type u} [Preorder X] {A B : PreordProdFam X} (f : A ⟶ B) :
    ((prodFamToFam X).map f).f = f.hom := rfl

/-- The canonical embedding $U \colon \mathsf{Ord} // X \to \mathsf{Ord} \times_{\mathsf{Set}}
\mathsf{Fam}(X)$. -/
def laxCommaToProdFam (X : Type u) [Preorder X] : LaxCommaPreord X ⥤ PreordProdFam X where
  obj A := ⟨A.base, fun a ↦ A.val a⟩
  map f := ⟨f.hom, f.le_val⟩

@[simp, grind =]
lemma laxCommaToProdFam_obj_base {X : Type u} [Preorder X] (A : LaxCommaPreord X) :
    ((laxCommaToProdFam X).obj A).base = A.base := rfl

@[simp, grind =]
lemma laxCommaToProdFam_obj_val {X : Type u} [Preorder X] (A : LaxCommaPreord X) (a : A.base) :
    ((laxCommaToProdFam X).obj A).val a = A.val a := rfl

@[simp, grind =]
lemma laxCommaToProdFam_map_hom {X : Type u} [Preorder X] {A B : LaxCommaPreord X} (f : A ⟶ B) :
    ((laxCommaToProdFam X).map f).hom = f.hom := rfl

instance instFullLaxCommaToProdFam (X : Type u) [Preorder X] :
    (laxCommaToProdFam X).Full where
  map_surjective g := ⟨⟨g.hom, g.le_val⟩, rfl⟩

instance instFaithfulLaxCommaToProdFam (X : Type u) [Preorder X] :
    (laxCommaToProdFam X).Faithful where
  map_injective h := LaxCommaPreord.Hom.ext (congrArg PreordProdFam.Hom.hom h)

/-- An object `(C, χ)` of `PreordProdFam X` lies in the essential image of `laxCommaToProdFam X`
if and only if `χ : C → X` is monotone. -/
theorem essImage_laxCommaToProdFam_iff {X : Type u} [Preorder X] (C : PreordProdFam X) :
    (laxCommaToProdFam X).essImage C ↔ Monotone C.val := by
  constructor
  · rintro ⟨A, ⟨e⟩⟩ c₁ c₂ hc
    have h₁ : C.val c₁ ≤ A.val (e.inv.hom c₁) := e.inv.le_val c₁
    have h₂ : A.val (e.inv.hom c₁) ≤ A.val (e.inv.hom c₂) :=
      A.val.monotone (e.inv.hom.hom.monotone hc)
    have h₃ : A.val (e.inv.hom c₂) ≤ C.val (e.hom.hom (e.inv.hom c₂)) := e.hom.le_val _
    have heq : e.hom.hom (e.inv.hom c₂) = c₂ :=
      congrFun (congrArg (fun k : C.base ⟶ C.base ↦ (k : C.base → C.base))
        (congrArg PreordProdFam.Hom.hom e.inv_hom_id)) c₂
    rw [heq] at h₃
    exact h₁.trans (h₂.trans h₃)
  · intro hMono
    exact ⟨⟨C.base, ⟨C.val, hMono⟩⟩, ⟨Iso.refl C⟩⟩

/-- `laxCommaToProdFam X` preserves pullbacks. -/
instance instPreservesPullbacksLaxCommaToProdFam (X : Type u) [Preorder X]
    [HasLocalBinaryMeets X] :
    PreservesLimitsOfShape WalkingCospan (laxCommaToProdFam X) where
  preservesLimit {K} := by
    let F := laxCommaToProdFam X
    let f : K.obj WalkingCospan.left ⟶ K.obj WalkingCospan.one := K.map WalkingCospan.Hom.inl
    let g : K.obj WalkingCospan.right ⟶ K.obj WalkingCospan.one := K.map WalkingCospan.Hom.inr
    let e : K ≅ cospan f g := diagramIsoCospan K
    let d := diagramIsoCospan (cospan f g ⋙ F)
    have hc : IsLimit (F.mapCone (LaxCommaPreord.pullbackCone f g)) :=
      (IsLimit.postcomposeHomEquiv d (F.mapCone (LaxCommaPreord.pullbackCone f g))) <|
        IsLimit.ofIsoLimit (PreordProdFam.isLimitPullbackCone (F.map f) (F.map g))
          (Cone.ext (Iso.refl _) (by
            rintro (_ | _ | _) <;>
              (apply PreordProdFam.Hom.ext; rfl)))
    have : PreservesLimit (cospan f g) F :=
      preservesLimit_of_preserves_limit_cone (LaxCommaPreord.isLimitPullbackCone f g) hc
    exact preservesLimit_of_iso_diagram F e.symm

/-- Objects of the antisymmetric lax comma category $\mathsf{Pos} // X$: a partial order `base`
together with a monotone map `val : base →o X`. -/
structure LaxCommaPartOrd (X : Type u) [PartialOrder X] where
  /-- The underlying partial order. -/
  base : PartOrd.{u}
  /-- The monotone weighting map into `X`. -/
  val : base →o X

namespace LaxCommaPartOrd

variable {X : Type u} [PartialOrder X]

/-- Morphisms in $\mathsf{Pos} // X$: monotone maps `hom : A.base ⟶ B.base` with
`A.val a ≤ B.val (hom a)` for all `a`. -/
@[ext]
structure Hom (A B : LaxCommaPartOrd X) where
  /-- The underlying monotone map in `PartOrd`. -/
  hom : A.base ⟶ B.base
  /-- The lax-comma inequality `α(a) ≤ β(f(a))`. -/
  le_val : ∀ a : A.base, A.val a ≤ B.val (hom a)

instance instCategory : Category.{u} (LaxCommaPartOrd X) where
  Hom := Hom
  id A := ⟨𝟙 A.base, fun _ ↦ le_rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun a ↦ (f.le_val a).trans (g.le_val (f.hom a))⟩

@[simp, grind =]
lemma id_hom (A : LaxCommaPartOrd X) : (𝟙 A : A ⟶ A).hom = 𝟙 A.base := rfl

@[simp, grind =]
lemma comp_hom {A B C : LaxCommaPartOrd X} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Construct an isomorphism in `LaxCommaPartOrd X` from an isomorphism of underlying posets
preserving `val`. -/
def isoMk {A B : LaxCommaPartOrd X} (e : A.base ≅ B.base)
    (h₁ : ∀ a : A.base, A.val a ≤ B.val (e.hom a))
    (h₂ : ∀ b : B.base, B.val b ≤ A.val (e.inv b)) : A ≅ B where
  hom := ⟨e.hom, h₁⟩
  inv := ⟨e.inv, h₂⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- Explicit pullback cone in `LaxCommaPartOrd X` for a poset `X` with local binary meets. -/
noncomputable def pullbackCone [HasLocalBinaryMeets X] {A B C : LaxCommaPartOrd X}
    (f : A ⟶ B) (g : C ⟶ B) : PullbackCone f g :=
  let W : LaxCommaPartOrd X :=
    { base := PartOrd.of { p : A.base × C.base // f.hom p.1 = g.hom p.2 }
      val :=
        ⟨fun p ↦ localMeet (f.le_val p.1.1) (p.2 ▸ g.le_val p.1.2),
          fun p q hpq ↦ localMeet_mono (f.le_val p.1.1) (p.2 ▸ g.le_val p.1.2)
            (f.le_val q.1.1) (q.2 ▸ g.le_val q.1.2)
            (A.val.monotone hpq.1) (C.val.monotone hpq.2)⟩ }
  PullbackCone.mk (W := W)
    ⟨PartOrd.ofHom ⟨fun p ↦ p.1.1, fun _ _ h ↦ h.1⟩,
      fun p ↦ localMeet_le_left (f.le_val p.1.1) (p.2 ▸ g.le_val p.1.2)⟩
    ⟨PartOrd.ofHom ⟨fun p ↦ p.1.2, fun _ _ h ↦ h.2⟩,
      fun p ↦ localMeet_le_right (f.le_val p.1.1) (p.2 ▸ g.le_val p.1.2)⟩
    (Hom.ext (PartOrd.ext fun p ↦ p.2))

/-- `pullbackCone f g` is a limit cone in `LaxCommaPartOrd X`. -/
noncomputable def isLimitPullbackCone [HasLocalBinaryMeets X] {A B C : LaxCommaPartOrd X}
    (f : A ⟶ B) (g : C ⟶ B) : IsLimit (pullbackCone f g) :=
  PullbackCone.IsLimit.mk (pullbackCone f g).condition
    (fun s ↦
      have hcond (z : s.pt.base) : f.hom (s.fst.hom z) = g.hom (s.snd.hom z) :=
        congrFun (congrArg (fun k : s.pt.base ⟶ B.base ↦ (k : s.pt.base → B.base))
          (congrArg Hom.hom s.condition)) z
      ⟨PartOrd.ofHom
        ⟨fun z ↦ ⟨(s.fst.hom z, s.snd.hom z), hcond z⟩,
          fun _ _ h ↦ ⟨s.fst.hom.hom.monotone h, s.snd.hom.hom.monotone h⟩⟩,
        fun z ↦ le_localMeet (f.le_val (s.fst.hom z)) (hcond z ▸ g.le_val (s.snd.hom z))
          (s.fst.le_val z) (s.snd.le_val z)⟩)
    (fun _ ↦ Hom.ext rfl)
    (fun _ ↦ Hom.ext rfl)
    (fun s _ h₁ h₂ ↦ Hom.ext (PartOrd.ext fun z ↦ Subtype.ext (Prod.ext
      (congrFun (congrArg (fun k : s.pt.base ⟶ A.base ↦ (k : s.pt.base → A.base))
        (congrArg Hom.hom h₁)) z)
      (congrFun (congrArg (fun k : s.pt.base ⟶ C.base ↦ (k : s.pt.base → C.base))
        (congrArg Hom.hom h₂)) z))))

instance instHasPullbacks [HasLocalBinaryMeets X] : HasPullbacks (LaxCommaPartOrd X) := by
  have : ∀ {A B C : LaxCommaPartOrd X} {f : A ⟶ B} {g : C ⟶ B}, HasLimit (cospan f g) :=
    fun {A B C f g} ↦ ⟨⟨pullbackCone f g, isLimitPullbackCone f g⟩⟩
  exact hasPullbacks_of_hasLimit_cospan _

end LaxCommaPartOrd

/-- Full embedding $\mathsf{Pos} // X \hookrightarrow \mathsf{Ord} // X$. -/
def laxCommaPartOrdToPreord (X : Type u) [PartialOrder X] :
    LaxCommaPartOrd X ⥤ LaxCommaPreord X where
  obj A := ⟨(forget₂ PartOrd.{u} Preord.{u}).obj A.base, A.val⟩
  map f := ⟨(forget₂ PartOrd.{u} Preord.{u}).map f.hom, f.le_val⟩

@[simp, grind =]
lemma laxCommaPartOrdToPreord_obj_base {X : Type u} [PartialOrder X] (A : LaxCommaPartOrd X) :
    ((laxCommaPartOrdToPreord X).obj A).base = (forget₂ PartOrd.{u} Preord.{u}).obj A.base := rfl

@[simp, grind =]
lemma laxCommaPartOrdToPreord_map_hom {X : Type u} [PartialOrder X] {A B : LaxCommaPartOrd X}
    (f : A ⟶ B) :
    ((laxCommaPartOrdToPreord X).map f).hom = (forget₂ PartOrd.{u} Preord.{u}).map f.hom := rfl

instance instFullLaxCommaPartOrdToPreord (X : Type u) [PartialOrder X] :
    (laxCommaPartOrdToPreord X).Full where
  map_surjective g := ⟨⟨PartOrd.ofHom g.hom.hom, g.le_val⟩, rfl⟩

instance instFaithfulLaxCommaPartOrdToPreord (X : Type u) [PartialOrder X] :
    (laxCommaPartOrdToPreord X).Faithful where
  map_injective h := LaxCommaPartOrd.Hom.ext (PartOrd.hom_ext
    (congrArg Preord.Hom.hom (congrArg LaxCommaPreord.Hom.hom h)))

/-- `laxCommaPartOrdToPreord X` preserves pullbacks. -/
instance instPreservesPullbacksLaxCommaPartOrdToPreord (X : Type u) [PartialOrder X]
    [HasLocalBinaryMeets X] :
    PreservesLimitsOfShape WalkingCospan (laxCommaPartOrdToPreord X) where
  preservesLimit {K} := by
    let F := laxCommaPartOrdToPreord X
    let f : K.obj WalkingCospan.left ⟶ K.obj WalkingCospan.one := K.map WalkingCospan.Hom.inl
    let g : K.obj WalkingCospan.right ⟶ K.obj WalkingCospan.one := K.map WalkingCospan.Hom.inr
    let e : K ≅ cospan f g := diagramIsoCospan K
    let d := diagramIsoCospan (cospan f g ⋙ F)
    have hc : IsLimit (F.mapCone (LaxCommaPartOrd.pullbackCone f g)) :=
      (IsLimit.postcomposeHomEquiv d (F.mapCone (LaxCommaPartOrd.pullbackCone f g))) <|
        IsLimit.ofIsoLimit (LaxCommaPreord.isLimitPullbackCone (F.map f) (F.map g))
          (Cone.ext (Iso.refl _) (by
            rintro (_ | _ | _) <;>
              (apply LaxCommaPreord.Hom.ext; rfl)))
    have : PreservesLimit (cospan f g) F :=
      preservesLimit_of_preserves_limit_cone (LaxCommaPartOrd.isLimitPullbackCone f g) hc
    exact preservesLimit_of_iso_diagram F e.symm

/-- Forgetful functor $\mathsf{Pos} // X \to \mathsf{Pos}$. -/
def laxCommaPartOrdToPartOrd (X : Type u) [PartialOrder X] :
    LaxCommaPartOrd X ⥤ PartOrd.{u} where
  obj A := A.base
  map f := f.hom

/-- Forgetful functor $\mathsf{Pos} // X \to \mathsf{Fam}(X)$. -/
def laxCommaPartOrdToFam (X : Type u) [PartialOrder X] :
    LaxCommaPartOrd X ⥤ FormalCoproduct.{u} X where
  obj A := ⟨A.base, fun a ↦ A.val a⟩
  map f := ⟨fun a ↦ f.hom a, fun a ↦ homOfLE (f.le_val a)⟩
  map_id _ := FormalCoproduct.hom_ext rfl fun _ ↦ Subsingleton.elim _ _
  map_comp _ _ := FormalCoproduct.hom_ext rfl fun _ ↦ Subsingleton.elim _ _

end Categories

end Papers.arxiv_2407_08573
