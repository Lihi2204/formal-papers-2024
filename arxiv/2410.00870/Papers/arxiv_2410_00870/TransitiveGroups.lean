module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcolm Hoong Wai Chen, "Elementary
   characterization of the Galois groups of $x^{12}+ax^6+b$", arXiv:2410.00870,
   https://arxiv.org/abs/2410.00870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.GaloisGroups.SimpleResolvent.PermGroup
public import Mathlib.Data.ZMod.Basic
public import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Basic
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-!
# Reference Transitive Permutation Groups in Degrees 4 and 6

Concrete reference subgroups in `Equiv.Perm (Fin 4)` and `Equiv.Perm (Fin 6)`, the wreath product
subgroup `C_3 ≀ C_2 ≤ Equiv.Perm (Fin 6)`, orders, transitivity, conjugacy of alternative resolvent
branches, and pairwise non-conjugacy invariants.

## Main declarations

- `group4T1`, `group4T2`, `group4T3`: reference subgroups in `Equiv.Perm (Fin 4)`.
- `wreathPerm6`, `wreathGroup6`, `wreathSubgroup6`: wreath-product permutations and subgroups in
  degree `6`.
- `group6T1`, `group6T2`, `group6T3`, `group6T3Alt`, `group6T5`, `group6T9`: degree-`6`
  reference subgroups, with orders, transitivity, `6T3`–`6T3Alt` conjugacy, and pairwise
  non-conjugacy in `Equiv.Perm (Fin 6)`.

## Source correspondence

Corresponds to `dodecics-v2.tex` (`arXiv:2410.00870v3`),
Section `\label{prelim}` (notation `nTj` and Propositions `\label{g4}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_00870

open Equiv Equiv.Perm MulAction

/-! ### Degree-4 reference subgroups -/

/-- Reference subgroup `4T1` (`C_4`) in `Equiv.Perm (Fin 4)`. -/
def group4T1 : Subgroup (Perm (Fin 4)) := TauCeti.referenceSubgroup 4 ⟨0, by simp⟩

theorem group4T1_def : group4T1 = TauCeti.referenceSubgroup 4 ⟨0, by simp⟩ := rfl

/-- Reference subgroup `4T2` (`V_4`) in `Equiv.Perm (Fin 4)`. -/
def group4T2 : Subgroup (Perm (Fin 4)) := TauCeti.referenceSubgroup 4 ⟨1, by simp⟩

theorem group4T2_def : group4T2 = TauCeti.referenceSubgroup 4 ⟨1, by simp⟩ := rfl

/-- Reference subgroup `4T3` (`D_4`) in `Equiv.Perm (Fin 4)`. -/
def group4T3 : Subgroup (Perm (Fin 4)) := TauCeti.referenceSubgroup 4 ⟨2, by simp⟩

theorem group4T3_def : group4T3 = TauCeti.referenceSubgroup 4 ⟨2, by simp⟩ := rfl

theorem isPretransitive_group4T1 : IsPretransitive group4T1 (Fin 4) :=
  TauCeti.isPretransitive_referenceSubgroup 4 ⟨0, by simp⟩

theorem isPretransitive_group4T2 : IsPretransitive group4T2 (Fin 4) :=
  TauCeti.isPretransitive_referenceSubgroup 4 ⟨1, by simp⟩

theorem isPretransitive_group4T3 : IsPretransitive group4T3 (Fin 4) :=
  TauCeti.isPretransitive_referenceSubgroup 4 ⟨2, by simp⟩

/-! ### Wreath permutation constructors in degree 6 -/

/-- Coordinate bound for `wreathStep6`. -/
theorem wreathBound6 (swap : Bool) (x : Fin 6) (j : ZMod 3) :
    3 * (if swap then 1 - x.val / 3 else x.val / 3) + j.val < 6 := by
  have hx := x.isLt
  have hj := j.val_lt
  cases swap <;> simp <;> omega

/-- Underlying coordinate action of `wreathPerm6` on `Fin 6`. -/
def wreathStep6 (kNeg swap : Bool) (u₀ u₁ : ZMod 3) (x : Fin 6) : Fin 6 :=
  let b' := if swap then 1 - x.val / 3 else x.val / 3
  let j' := (if kNeg then (-1 : ZMod 3) else 1) * (x.val : ZMod 3) +
    if x.val / 3 = 0 then u₀ else u₁
  ⟨3 * b' + j'.val, wreathBound6 swap x j'⟩

theorem wreathStep6_def (kNeg swap : Bool) (u₀ u₁ : ZMod 3) (x : Fin 6) :
    wreathStep6 kNeg swap u₀ u₁ x =
      let b' := if swap then 1 - x.val / 3 else x.val / 3
      let j' := (if kNeg then (-1 : ZMod 3) else 1) * (x.val : ZMod 3) +
        if x.val / 3 = 0 then u₀ else u₁
      ⟨3 * b' + j'.val, wreathBound6 swap x j'⟩ := rfl

private theorem wreathStep6_one (x : Fin 6) : wreathStep6 false false 0 0 x = x := by
  fin_cases x <;> decide

private theorem wreathStep6_comp (k₁ s₁ : Bool) (u₁₀ u₁₁ : ZMod 3)
    (k₂ s₂ : Bool) (u₂₀ u₂₁ : ZMod 3) (x : Fin 6) :
    wreathStep6 k₁ s₁ u₁₀ u₁₁ (wreathStep6 k₂ s₂ u₂₀ u₂₁ x) =
      wreathStep6 (xor k₁ k₂) (xor s₁ s₂)
        ((if k₁ then (-1 : ZMod 3) else 1) * u₂₀ + if s₂ then u₁₁ else u₁₀)
        ((if k₁ then (-1 : ZMod 3) else 1) * u₂₁ + if s₂ then u₁₀ else u₁₁) x := by
  ext
  dsimp [wreathStep6]
  have hx : x.val < 6 := x.isLt
  have hlt1 : (((if k₂ then (-1 : ZMod 3) else 1) * (x.val : ZMod 3) +
      if x.val / 3 = 0 then u₂₀ else u₂₁).val) < 3 := ZMod.val_lt _
  have hdiv : (3 * (if s₂ then 1 - x.val / 3 else x.val / 3) +
      ((if k₂ then (-1 : ZMod 3) else 1) * (x.val : ZMod 3) +
        if x.val / 3 = 0 then u₂₀ else u₂₁).val) / 3 =
      if s₂ then 1 - x.val / 3 else x.val / 3 := by
    rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt hlt1, add_zero]
  have hcast : (((3 * (if s₂ then 1 - x.val / 3 else x.val / 3) +
      ((if k₂ then (-1 : ZMod 3) else 1) * (x.val : ZMod 3) +
        if x.val / 3 = 0 then u₂₀ else u₂₁).val : ℕ)) : ZMod 3) =
      (if k₂ then (-1 : ZMod 3) else 1) * (x.val : ZMod 3) +
        if x.val / 3 = 0 then u₂₀ else u₂₁ := by
    push_cast; have h3 : (3 : ZMod 3) = 0 := rfl
    rw [h3, zero_mul, zero_add, ZMod.natCast_zmod_val]
  simp only [hdiv, hcast]
  congr 1
  · congr 1; fin_cases s₁ <;> fin_cases s₂ <;> simp; omega
  · congr 1; fin_cases k₁ <;> fin_cases k₂ <;> fin_cases s₂
    all_goals
      by_cases hb : x.val / 3 = 0
      · simp [hb]; ring
      · have hb1 : 1 - x.val / 3 = 0 := by omega
        simp [hb, hb1]; ring

/-- Permutation in `Equiv.Perm (Fin 6)` acting on two blocks of size `3` (`x / 3 ∈ {0, 1}`) by
optionally swapping blocks (`swap`), inverting fiber indices (`kNeg`), and translating fibers by
`u₀, u₁ : ZMod 3`. -/
def wreathPerm6 (kNeg swap : Bool) (u₀ u₁ : ZMod 3) : Perm (Fin 6) where
  toFun := wreathStep6 kNeg swap u₀ u₁
  invFun := wreathStep6 kNeg swap
    (-((if kNeg then (-1 : ZMod 3) else 1) * if swap then u₁ else u₀))
    (-((if kNeg then (-1 : ZMod 3) else 1) * if swap then u₀ else u₁))
  left_inv x := by
    rw [wreathStep6_comp]
    refine Eq.trans ?_ (wreathStep6_one x)
    congr 1 <;> fin_cases kNeg <;> fin_cases swap <;> simp
  right_inv x := by
    rw [wreathStep6_comp]
    refine Eq.trans ?_ (wreathStep6_one x)
    congr 1 <;> fin_cases kNeg <;> fin_cases swap <;> simp

@[simp]
theorem wreathPerm6_apply (kNeg swap : Bool) (u₀ u₁ : ZMod 3) (x : Fin 6) :
    wreathPerm6 kNeg swap u₀ u₁ x = wreathStep6 kNeg swap u₀ u₁ x := rfl

theorem wreathPerm6_one : wreathPerm6 false false 0 0 = 1 :=
  Perm.ext fun x ↦ wreathStep6_one x

theorem wreathPerm6_mul (k₁ s₁ : Bool) (u₁₀ u₁₁ : ZMod 3) (k₂ s₂ : Bool) (u₂₀ u₂₁ : ZMod 3) :
    wreathPerm6 k₁ s₁ u₁₀ u₁₁ * wreathPerm6 k₂ s₂ u₂₀ u₂₁ =
      wreathPerm6 (xor k₁ k₂) (xor s₁ s₂)
        ((if k₁ then (-1 : ZMod 3) else 1) * u₂₀ + if s₂ then u₁₁ else u₁₀)
        ((if k₁ then (-1 : ZMod 3) else 1) * u₂₁ + if s₂ then u₁₀ else u₁₁) :=
  Perm.ext fun x ↦ wreathStep6_comp k₁ s₁ u₁₀ u₁₁ k₂ s₂ u₂₀ u₂₁ x

private theorem natCast3_mul_add (b : ℕ) (j : ZMod 3) : ((3 * b + j.val : ℕ) : ZMod 3) = j := by
  push_cast; have h3 : (3 : ZMod 3) = 0 := rfl
  rw [h3, zero_mul, zero_add, ZMod.natCast_zmod_val]

theorem wreathPerm6_injective :
    Function.Injective fun p : Bool × Bool × ZMod 3 × ZMod 3 ↦
      wreathPerm6 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  rintro ⟨k₁, s₁, u₁₀, u₁₁⟩ ⟨k₂, s₂, u₂₀, u₂₁⟩ h
  have hblk : ∀ k s u₀ u₁, (wreathPerm6 k s u₀ u₁ 0).val / 3 = if s then 1 else 0 :=
    fun k s u₀ u₁ ↦ by
      rw [wreathPerm6_apply, wreathStep6]; simp only [Fin.val_zero, Nat.zero_div, ↓reduceIte]
      rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt (ZMod.val_lt _), add_zero]
  have hz0 : ∀ k s u₀ u₁, ((wreathPerm6 k s u₀ u₁ 0).val : ZMod 3) = u₀ := fun k s u₀ u₁ ↦ by
    rw [wreathPerm6_apply, wreathStep6, natCast3_mul_add]; simp
  have hz1 : ∀ k s u₀ u₁,
      ((wreathPerm6 k s u₀ u₁ 1).val : ZMod 3) = (if k then (-1 : ZMod 3) else 1) + u₀ :=
    fun k s u₀ u₁ ↦ by rw [wreathPerm6_apply, wreathStep6, natCast3_mul_add]; simp
  have hz3 : ∀ k s u₀ u₁, ((wreathPerm6 k s u₀ u₁ 3).val : ZMod 3) = u₁ := fun k s u₀ u₁ ↦ by
    rw [wreathPerm6_apply, wreathStep6, natCast3_mul_add]
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_ofNat, ite_mul,
      neg_mul, one_mul, Nat.ofNat_pos, Nat.div_self, one_ne_zero, ↓reduceIte, add_eq_right]
    cases k <;> decide
  have hs : s₁ = s₂ := by
    have h0 := congrArg (fun x : Fin 6 ↦ x.val / 3) (DFunLike.congr_fun h 0)
    rw [hblk, hblk] at h0; cases s₁ <;> cases s₂ <;> simp at h0 <;> rfl
  subst hs
  have hu0 : u₁₀ = u₂₀ := by
    have h0 := congrArg (fun x : Fin 6 ↦ (x.val : ZMod 3)) (DFunLike.congr_fun h 0)
    rwa [hz0, hz0] at h0
  subst hu0
  have hk : k₁ = k₂ := by
    have h1 := congrArg (fun x : Fin 6 ↦ (x.val : ZMod 3)) (DFunLike.congr_fun h 1)
    rw [hz1, hz1] at h1; have h1' := add_right_cancel h1
    cases k₁ <;> cases k₂ <;> simp only [Bool.false_eq_true, Bool.true_eq_false] at h1' ⊢
    · exact absurd h1' (by decide)
    · exact absurd h1' (by decide)
  subst hk
  have hu1 : u₁₁ = u₂₁ := by
    have h3 := congrArg (fun x : Fin 6 ↦ (x.val : ZMod 3)) (DFunLike.congr_fun h 3)
    rwa [hz3, hz3] at h3
  subst hu1; rfl

/-! ### Wreath subgroup `wreathGroup6` and degree-6 reference subgroups -/

/-- The `36`-element wreath product subgroup `C_3 ≀ C_2 ≤ Equiv.Perm (Fin 6)`. -/
def wreathGroup6 : Subgroup (Perm (Fin 6)) where
  carrier := {σ | ∃ kNeg swap u₀ u₁, σ = wreathPerm6 kNeg swap u₀ u₁}
  one_mem' := ⟨false, false, 0, 0, wreathPerm6_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨k₁, s₁, u₁₀, u₁₁, rfl⟩ ⟨k₂, s₂, u₂₀, u₂₁, rfl⟩
    exact ⟨_, _, _, _, wreathPerm6_mul k₁ s₁ u₁₀ u₁₁ k₂ s₂ u₂₀ u₂₁⟩
  inv_mem' := by
    rintro _ ⟨k, s, u₀, u₁, rfl⟩
    refine ⟨k, s, -((if k then (-1 : ZMod 3) else 1) * if s then u₁ else u₀),
      -((if k then (-1 : ZMod 3) else 1) * if s then u₀ else u₁), ?_⟩
    rw [inv_eq_iff_mul_eq_one, wreathPerm6_mul]
    cases k <;> cases s <;> simp [wreathPerm6_one]

/-- Explicit bijection `Bool × Bool × ZMod 3 × ZMod 3 ≃ wreathGroup6`. -/
noncomputable def wreathEquiv6 : Bool × Bool × ZMod 3 × ZMod 3 ≃ wreathGroup6 :=
  Equiv.ofBijective
    (fun p ↦ ⟨wreathPerm6 p.1 p.2.1 p.2.2.1 p.2.2.2, ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ wreathPerm6_injective (congrArg Subtype.val h),
     fun ⟨_, k, s, u₀, u₁, hσ⟩ ↦ ⟨(k, s, u₀, u₁), Subtype.ext hσ.symm⟩⟩

theorem natCard_wreathGroup6 : Nat.card wreathGroup6 = 36 := by
  classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr wreathEquiv6]
  simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card]

/-- Subgroup of `Equiv.Perm (Fin 6)` carved out by a closed predicate on wreath coordinates. -/
def wreathSubgroup6 (P : Bool → Bool → ZMod 3 → ZMod 3 → Prop)
    (h1 : P false false 0 0)
    (hmul : ∀ k₁ s₁ u₁₀ u₁₁ k₂ s₂ u₂₀ u₂₁, P k₁ s₁ u₁₀ u₁₁ → P k₂ s₂ u₂₀ u₂₁ →
      P (xor k₁ k₂) (xor s₁ s₂)
        ((if k₁ then (-1 : ZMod 3) else 1) * u₂₀ + if s₂ then u₁₁ else u₁₀)
        ((if k₁ then (-1 : ZMod 3) else 1) * u₂₁ + if s₂ then u₁₀ else u₁₁))
    (hinv : ∀ k s u₀ u₁, P k s u₀ u₁ →
      P k s (-((if k then (-1 : ZMod 3) else 1) * if s then u₁ else u₀))
        (-((if k then (-1 : ZMod 3) else 1) * if s then u₀ else u₁))) :
    Subgroup (Perm (Fin 6)) where
  carrier := {σ | ∃ k s u₀ u₁, P k s u₀ u₁ ∧ σ = wreathPerm6 k s u₀ u₁}
  one_mem' := ⟨false, false, 0, 0, h1, wreathPerm6_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨k₁, s₁, u₁₀, u₁₁, hp₁, rfl⟩ ⟨k₂, s₂, u₂₀, u₂₁, hp₂, rfl⟩
    exact ⟨_, _, _, _, hmul _ _ _ _ _ _ _ _ hp₁ hp₂, wreathPerm6_mul k₁ s₁ u₁₀ u₁₁ k₂ s₂ u₂₀ u₂₁⟩
  inv_mem' := by
    rintro _ ⟨k, s, u₀, u₁, hp, rfl⟩
    refine ⟨k, s, -((if k then (-1 : ZMod 3) else 1) * if s then u₁ else u₀),
      -((if k then (-1 : ZMod 3) else 1) * if s then u₀ else u₁), hinv k s u₀ u₁ hp, ?_⟩
    rw [inv_eq_iff_mul_eq_one, wreathPerm6_mul]
    cases k <;> cases s <;> simp [wreathPerm6_one]

/-- Membership characterization for `wreathSubgroup6`. -/
@[simp]
theorem mem_wreathSubgroup6_iff {P : Bool → Bool → ZMod 3 → ZMod 3 → Prop}
    {h1 hm hi} {σ : Perm (Fin 6)} :
    σ ∈ wreathSubgroup6 P h1 hm hi ↔ ∃ k s u₀ u₁, P k s u₀ u₁ ∧ σ = wreathPerm6 k s u₀ u₁ :=
  Iff.rfl

private abbrev W6Coord := Bool × Bool × ZMod 3 × ZMod 3

private def w6Mul (p q : W6Coord) : W6Coord :=
  (xor p.1 q.1, xor p.2.1 q.2.1,
   (if p.1 then (-1 : ZMod 3) else 1) * q.2.2.1 + if q.2.1 then p.2.2.2 else p.2.2.1,
   (if p.1 then (-1 : ZMod 3) else 1) * q.2.2.2 + if q.2.1 then p.2.2.1 else p.2.2.2)

private theorem wreathPerm6_mul_coord (p q : W6Coord) :
    wreathPerm6 p.1 p.2.1 p.2.2.1 p.2.2.2 * wreathPerm6 q.1 q.2.1 q.2.2.1 q.2.2.2 =
      wreathPerm6 (w6Mul p q).1 (w6Mul p q).2.1 (w6Mul p q).2.2.1 (w6Mul p q).2.2.2 :=
  wreathPerm6_mul p.1 p.2.1 p.2.2.1 p.2.2.2 q.1 q.2.1 q.2.2.1 q.2.2.2

private noncomputable def wreathSubgroup6Equiv (P : Bool → Bool → ZMod 3 → ZMod 3 → Prop)
    {h1 hm hi} :
    {p : W6Coord // P p.1 p.2.1 p.2.2.1 p.2.2.2} ≃
      wreathSubgroup6 P h1 hm hi :=
  Equiv.ofBijective
    (fun p ↦ ⟨wreathPerm6 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2,
      mem_wreathSubgroup6_iff.mpr ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (wreathPerm6_injective (congrArg Subtype.val h)),
     fun ⟨_, hmem⟩ ↦ by
       obtain ⟨k, s, u₀, u₁, hp, hσ⟩ := mem_wreathSubgroup6_iff.mp hmem
       exact ⟨⟨(k, s, u₀, u₁), hp⟩, Subtype.ext hσ.symm⟩⟩

private theorem wreathSubgroup6Equiv_apply (P : Bool → Bool → ZMod 3 → ZMod 3 → Prop)
    {h1 hm hi} (p : {p : W6Coord // P p.1 p.2.1 p.2.2.1 p.2.2.2}) :
    ((wreathSubgroup6Equiv P (h1 := h1) (hm := hm) (hi := hi) p : wreathSubgroup6 P h1 hm hi) :
      Perm (Fin 6)) = wreathPerm6 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 := rfl

private theorem cardW6 (P : Bool → Bool → ZMod 3 → ZMod 3 → Prop)
    [DecidablePred fun p : W6Coord ↦ P p.1 p.2.1 p.2.2.1 p.2.2.2]
    {h1 hm hi} :
    Nat.card (wreathSubgroup6 P h1 hm hi) =
      Fintype.card {p : W6Coord // P p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (wreathSubgroup6Equiv P)]

private theorem centerCardW6 (P : Bool → Bool → ZMod 3 → ZMod 3 → Prop)
    [DecidablePred fun p : W6Coord ↦ P p.1 p.2.1 p.2.2.1 p.2.2.2]
    {h1 hm hi} :
    Nat.card (Subgroup.center (wreathSubgroup6 P h1 hm hi)) =
      Fintype.card {p : {p : W6Coord // P p.1 p.2.1 p.2.2.1 p.2.2.2} //
        ∀ q : {q : W6Coord // P q.1 q.2.1 q.2.2.1 q.2.2.2}, w6Mul p.1 q.1 = w6Mul q.1 p.1} := by
  classical
  let e := wreathSubgroup6Equiv P (h1 := h1) (hm := hm) (hi := hi)
  have hiff : ∀ p : {p : W6Coord // P p.1 p.2.1 p.2.2.1 p.2.2.2},
      (∀ q : {q : W6Coord // P q.1 q.2.1 q.2.2.1 q.2.2.2}, w6Mul p.1 q.1 = w6Mul q.1 p.1) ↔
        e p ∈ Subgroup.center (wreathSubgroup6 P h1 hm hi) := by
    intro p; rw [Subgroup.mem_center_iff]
    constructor
    · intro h g; obtain ⟨q, rfl⟩ := e.surjective g; apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul, wreathSubgroup6Equiv_apply,
        wreathSubgroup6Equiv_apply, wreathPerm6_mul_coord, wreathPerm6_mul_coord]
      exact congrArg (fun r : W6Coord ↦ wreathPerm6 r.1 r.2.1 r.2.2.1 r.2.2.2) (h q).symm
    · intro h q
      have hval : (e q * e p).val = (e p * e q).val := congrArg Subtype.val (h (e q))
      rw [Subgroup.coe_mul, Subgroup.coe_mul, wreathSubgroup6Equiv_apply,
        wreathSubgroup6Equiv_apply, wreathPerm6_mul_coord, wreathPerm6_mul_coord] at hval
      exact (wreathPerm6_injective hval).symm
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.subtypeEquiv e hiff)]

/-- Reference subgroup `6T1` (`C_6`) in `Equiv.Perm (Fin 6)`. -/
def group6T1 : Subgroup (Perm (Fin 6)) :=
  wreathSubgroup6 (fun k _ u₀ u₁ ↦ k = false ∧ u₀ = u₁) ⟨rfl, rfl⟩
    (by rintro _ s₁ _ _ _ s₂ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; cases s₂ <;> simp)
    (by rintro _ s _ _ ⟨rfl, rfl⟩; cases s <;> simp)

/-- Reference subgroup `6T2` (`S_3`) in `Equiv.Perm (Fin 6)`. -/
def group6T2 : Subgroup (Perm (Fin 6)) :=
  wreathSubgroup6 (fun k _ u₀ u₁ ↦ k = false ∧ u₀ + u₁ = 0) ⟨rfl, by simp⟩
    (by rintro _ s₁ _ _ _ s₂ _ _ ⟨rfl, h1⟩ ⟨rfl, h2⟩
        refine ⟨rfl, ?_⟩; cases s₂ <;> simp <;> linear_combination h1 + h2)
    (by rintro _ s _ _ ⟨rfl, h⟩
        refine ⟨rfl, ?_⟩; cases s <;> simp <;> linear_combination -h)

/-- Reference subgroup `6T3` (`D_6`, diagonal translation branch) in `Equiv.Perm (Fin 6)`. -/
def group6T3 : Subgroup (Perm (Fin 6)) :=
  wreathSubgroup6 (fun _ _ u₀ u₁ ↦ u₀ = u₁) rfl
    (by rintro k₁ _ _ _ _ s₂ _ _ rfl rfl; cases s₂ <;> simp)
    (by rintro _ s _ _ rfl; cases s <;> simp)

/-- Conjugate realization `6T3Alt` (`D_6`, anti-diagonal translation branch `u₀ + u₁ = 0`) in
`Equiv.Perm (Fin 6)`. -/
def group6T3Alt : Subgroup (Perm (Fin 6)) :=
  wreathSubgroup6 (fun _ _ u₀ u₁ ↦ u₀ + u₁ = 0) (by simp)
    (by rintro k₁ _ _ _ _ s₂ _ _ h1 h2
        cases k₁ <;> cases s₂ <;>
          simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] <;>
          first | linear_combination h1 + h2 | linear_combination h1 - h2)
    (by rintro k s _ _ h
        cases k <;> cases s <;>
          simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_neg] <;>
          first | linear_combination h | linear_combination -h)

/-- Reference subgroup `6T5` (`C_3^2 ⋊ C_2`) in `Equiv.Perm (Fin 6)`. -/
def group6T5 : Subgroup (Perm (Fin 6)) :=
  wreathSubgroup6 (fun k _ _ _ ↦ k = false) rfl
    (by rintro _ _ _ _ _ _ _ _ rfl rfl; rfl) (by rintro _ _ _ _ rfl; rfl)

/-- Reference subgroup `6T9` (`C_3 ≀ C_2`) in `Equiv.Perm (Fin 6)`. -/
def group6T9 : Subgroup (Perm (Fin 6)) :=
  wreathSubgroup6 (fun _ _ _ _ ↦ True) trivial
    (fun _ _ _ _ _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial)

theorem group6T9_eq_wreathGroup6 : group6T9 = wreathGroup6 := by
  ext σ
  exact ⟨fun ⟨k, s, u₀, u₁, _, h⟩ ↦ ⟨k, s, u₀, u₁, h⟩,
         fun ⟨k, s, u₀, u₁, h⟩ ↦ ⟨k, s, u₀, u₁, trivial, h⟩⟩

@[simp]
theorem mem_wreathGroup6_iff {σ : Perm (Fin 6)} :
    σ ∈ wreathGroup6 ↔ ∃ k s u₀ u₁, σ = wreathPerm6 k s u₀ u₁ := Iff.rfl

@[simp]
theorem mem_group6T1_iff {σ : Perm (Fin 6)} :
    σ ∈ group6T1 ↔ ∃ k s u₀ u₁, (k = false ∧ u₀ = u₁) ∧ σ = wreathPerm6 k s u₀ u₁ := Iff.rfl

@[simp]
theorem mem_group6T2_iff {σ : Perm (Fin 6)} :
    σ ∈ group6T2 ↔ ∃ k s u₀ u₁, (k = false ∧ u₀ + u₁ = 0) ∧ σ = wreathPerm6 k s u₀ u₁ := Iff.rfl

@[simp]
theorem mem_group6T3_iff {σ : Perm (Fin 6)} :
    σ ∈ group6T3 ↔ ∃ k s u₀ u₁, u₀ = u₁ ∧ σ = wreathPerm6 k s u₀ u₁ := Iff.rfl

@[simp]
theorem mem_group6T3Alt_iff {σ : Perm (Fin 6)} :
    σ ∈ group6T3Alt ↔ ∃ k s u₀ u₁, u₀ + u₁ = 0 ∧ σ = wreathPerm6 k s u₀ u₁ := Iff.rfl

@[simp]
theorem mem_group6T5_iff {σ : Perm (Fin 6)} :
    σ ∈ group6T5 ↔ ∃ k s u₀ u₁, k = false ∧ σ = wreathPerm6 k s u₀ u₁ := Iff.rfl

@[simp]
theorem mem_group6T9_iff {σ : Perm (Fin 6)} :
    σ ∈ group6T9 ↔ ∃ k s u₀ u₁, True ∧ σ = wreathPerm6 k s u₀ u₁ := Iff.rfl

theorem natCard_group6T1 : Nat.card group6T1 = 6 := by rw [group6T1, cardW6]; decide
theorem natCard_group6T2 : Nat.card group6T2 = 6 := by rw [group6T2, cardW6]; decide
theorem natCard_group6T3 : Nat.card group6T3 = 12 := by rw [group6T3, cardW6]; decide
theorem natCard_group6T3Alt : Nat.card group6T3Alt = 12 := by rw [group6T3Alt, cardW6]; decide
theorem natCard_group6T5 : Nat.card group6T5 = 18 := by rw [group6T5, cardW6]; decide
theorem natCard_group6T9 : Nat.card group6T9 = 36 := by
  rw [group6T9_eq_wreathGroup6]; exact natCard_wreathGroup6

private theorem isPretransitive_of_wreath6 {G : Subgroup (Perm (Fin 6))}
    (hmem : ∀ (s : Bool) (u₀ : ZMod 3), ∃ u₁, wreathPerm6 false s u₀ u₁ ∈ G) :
    IsPretransitive G (Fin 6) := by
  have horb : ∀ y : Fin 6, ∃ g : G, g • (0 : Fin 6) = y := by
    intro y
    obtain ⟨u₁, hu₁⟩ := hmem (decide (y.val / 3 = 1)) (y.val : ZMod 3)
    refine ⟨⟨_, hu₁⟩, ?_⟩
    ext
    rw [Subgroup.smul_def, Perm.smul_def, wreathPerm6_apply, wreathStep6]
    have hy := y.isLt
    have hmod : ((y.val : ZMod 3)).val = y.val % 3 := ZMod.val_natCast 3 y.val
    by_cases hy3 : y.val / 3 = 1 <;> simp [hy3, hmod] <;> omega
  constructor
  intro x y
  obtain ⟨g₁, hg₁⟩ := horb x
  obtain ⟨g₂, hg₂⟩ := horb y
  exact ⟨g₂ * g₁⁻¹, by rw [mul_smul, ← hg₁, inv_smul_smul, hg₂]⟩

theorem isPretransitive_group6T1 : IsPretransitive group6T1 (Fin 6) :=
  isPretransitive_of_wreath6 fun s u₀ ↦
    ⟨u₀, mem_wreathSubgroup6_iff.mpr ⟨false, s, u₀, u₀, ⟨rfl, rfl⟩, rfl⟩⟩
theorem isPretransitive_group6T2 : IsPretransitive group6T2 (Fin 6) :=
  isPretransitive_of_wreath6 fun s u₀ ↦
    ⟨-u₀, mem_wreathSubgroup6_iff.mpr ⟨false, s, u₀, -u₀, ⟨rfl, add_neg_cancel u₀⟩, rfl⟩⟩
theorem isPretransitive_group6T3 : IsPretransitive group6T3 (Fin 6) :=
  isPretransitive_of_wreath6 fun s u₀ ↦
    ⟨u₀, mem_wreathSubgroup6_iff.mpr ⟨false, s, u₀, u₀, rfl, rfl⟩⟩
theorem isPretransitive_group6T3Alt : IsPretransitive group6T3Alt (Fin 6) :=
  isPretransitive_of_wreath6 fun s u₀ ↦
    ⟨-u₀, mem_wreathSubgroup6_iff.mpr ⟨false, s, u₀, -u₀, add_neg_cancel u₀, rfl⟩⟩
theorem isPretransitive_group6T5 : IsPretransitive group6T5 (Fin 6) :=
  isPretransitive_of_wreath6 fun s u₀ ↦
    ⟨0, mem_wreathSubgroup6_iff.mpr ⟨false, s, u₀, 0, rfl, rfl⟩⟩
theorem isPretransitive_group6T9 : IsPretransitive group6T9 (Fin 6) :=
  isPretransitive_of_wreath6 fun s u₀ ↦
    ⟨0, mem_wreathSubgroup6_iff.mpr ⟨false, s, u₀, 0, trivial, rfl⟩⟩

/-- Negating the fiber index on block `1` (`{3, 4, 5}`) in `Equiv.Perm (Fin 6)`. -/
def flipBlock1_6 : Perm (Fin 6) := Equiv.swap 4 5

private def flipStep6 (x : Fin 6) : Fin 6 :=
  let j := if x.val / 3 = 0 then (x.val : ZMod 3) else -(x.val : ZMod 3)
  ⟨3 * (x.val / 3) + j.val, by have := x.isLt; have := j.val_lt; omega⟩

private theorem flipBlock1_6_apply (x : Fin 6) : flipBlock1_6 x = flipStep6 x := by
  fin_cases x <;> decide

theorem flipBlock1_6_conj_wreathPerm6 (k s : Bool) (u₀ u₁ : ZMod 3) :
    flipBlock1_6 * wreathPerm6 k s u₀ u₁ * flipBlock1_6 =
      wreathPerm6 (xor s k) s (if s then -u₀ else u₀) (if s then u₁ else -u₁) := by
  ext x
  simp only [Perm.mul_apply, flipBlock1_6_apply, wreathPerm6_apply]
  fin_cases k <;> fin_cases s <;> fin_cases x <;>
    dsimp [flipStep6, wreathStep6] <;>
    congr 1 <;> fin_cases u₀ <;> fin_cases u₁ <;> decide

theorem exists_map_conj_group6T3_group6T3Alt :
    ∃ τ : Perm (Fin 6), group6T3.map (MulAut.conj τ).toMonoidHom = group6T3Alt := by
  refine ⟨flipBlock1_6, ?_⟩
  ext σ
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  have hinv : flipBlock1_6⁻¹ = flipBlock1_6 := Equiv.swap_inv 4 5
  constructor
  · rintro ⟨_, hmem, rfl⟩
    obtain ⟨k, s, u₀, _, rfl, rfl⟩ := mem_wreathSubgroup6_iff.mp hmem
    rw [hinv, flipBlock1_6_conj_wreathPerm6]
    refine mem_wreathSubgroup6_iff.mpr ⟨xor s k, s, _, _, ?_, rfl⟩
    cases s <;> simp
  · intro hmem
    obtain ⟨k, s, u₀, u₁, hu, rfl⟩ := mem_wreathSubgroup6_iff.mp hmem
    refine ⟨wreathPerm6 (xor s k) s (if s then -u₀ else u₀) (if s then -u₀ else u₀),
      mem_wreathSubgroup6_iff.mpr ⟨_, _, _, _, rfl, rfl⟩, ?_⟩
    rw [hinv, flipBlock1_6_conj_wreathPerm6]
    have hk : xor s (xor s k) = k := by cases s <;> cases k <;> rfl
    rw [hk]
    congr 1
    · cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_neg]
    · cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        rw [← (ZMod.val_injective 3).eq_iff] at hu ⊢ <;>
        fin_cases u₀ <;> fin_cases u₁ <;> dsimp at hu ⊢ <;> revert hu <;> decide

theorem not_exists_map_conj_of_card_or_center {n : ℕ} {G H : Subgroup (Perm (Fin n))}
    (h : Nat.card G ≠ Nat.card H ∨ Nat.card (Subgroup.center G) ≠ Nat.card (Subgroup.center H)) :
    ¬ ∃ τ : Perm (Fin n), G.map (MulAut.conj τ).toMonoidHom = H := by
  rintro ⟨τ, rfl⟩
  let e : G ≃* G.map (MulAut.conj τ).toMonoidHom := (MulAut.conj τ).subgroupMap G
  rcases h with hcard | hcent
  · exact hcard (Nat.card_congr e.toEquiv)
  · exact hcent (Nat.card_congr (Subgroup.centerCongr e).toEquiv)

theorem natCard_center_group6T1 : Nat.card (Subgroup.center group6T1) = 6 := by
  rw [group6T1, centerCardW6]; decide
theorem natCard_center_group6T2 : Nat.card (Subgroup.center group6T2) = 1 := by
  rw [group6T2, centerCardW6]; decide
theorem natCard_center_group6T3 : Nat.card (Subgroup.center group6T3) = 2 := by
  rw [group6T3, centerCardW6]; decide
theorem natCard_center_group6T5 : Nat.card (Subgroup.center group6T5) = 3 := by
  rw [group6T5, centerCardW6]; decide
theorem natCard_center_group6T9 : Nat.card (Subgroup.center group6T9) = 1 := by
  rw [group6T9, centerCardW6]; decide

theorem not_conj_group6T1_group6T2 :
    ¬ ∃ τ : Perm (Fin 6), group6T1.map (MulAut.conj τ).toMonoidHom = group6T2 :=
  not_exists_map_conj_of_card_or_center
    (Or.inr (by rw [natCard_center_group6T1, natCard_center_group6T2]; decide))
theorem not_conj_group6T1_group6T3 :
    ¬ ∃ τ : Perm (Fin 6), group6T1.map (MulAut.conj τ).toMonoidHom = group6T3 :=
  not_exists_map_conj_of_card_or_center
    (Or.inl (by rw [natCard_group6T1, natCard_group6T3]; decide))
theorem not_conj_group6T1_group6T5 :
    ¬ ∃ τ : Perm (Fin 6), group6T1.map (MulAut.conj τ).toMonoidHom = group6T5 :=
  not_exists_map_conj_of_card_or_center
    (Or.inl (by rw [natCard_group6T1, natCard_group6T5]; decide))
theorem not_conj_group6T1_group6T9 :
    ¬ ∃ τ : Perm (Fin 6), group6T1.map (MulAut.conj τ).toMonoidHom = group6T9 :=
  not_exists_map_conj_of_card_or_center
    (Or.inl (by rw [natCard_group6T1, natCard_group6T9]; decide))
theorem not_conj_group6T2_group6T3 :
    ¬ ∃ τ : Perm (Fin 6), group6T2.map (MulAut.conj τ).toMonoidHom = group6T3 :=
  not_exists_map_conj_of_card_or_center
    (Or.inl (by rw [natCard_group6T2, natCard_group6T3]; decide))
theorem not_conj_group6T2_group6T5 :
    ¬ ∃ τ : Perm (Fin 6), group6T2.map (MulAut.conj τ).toMonoidHom = group6T5 :=
  not_exists_map_conj_of_card_or_center
    (Or.inl (by rw [natCard_group6T2, natCard_group6T5]; decide))
theorem not_conj_group6T2_group6T9 :
    ¬ ∃ τ : Perm (Fin 6), group6T2.map (MulAut.conj τ).toMonoidHom = group6T9 :=
  not_exists_map_conj_of_card_or_center
    (Or.inl (by rw [natCard_group6T2, natCard_group6T9]; decide))
theorem not_conj_group6T3_group6T5 :
    ¬ ∃ τ : Perm (Fin 6), group6T3.map (MulAut.conj τ).toMonoidHom = group6T5 :=
  not_exists_map_conj_of_card_or_center
    (Or.inl (by rw [natCard_group6T3, natCard_group6T5]; decide))
theorem not_conj_group6T3_group6T9 :
    ¬ ∃ τ : Perm (Fin 6), group6T3.map (MulAut.conj τ).toMonoidHom = group6T9 :=
  not_exists_map_conj_of_card_or_center
    (Or.inl (by rw [natCard_group6T3, natCard_group6T9]; decide))
theorem not_conj_group6T5_group6T9 :
    ¬ ∃ τ : Perm (Fin 6), group6T5.map (MulAut.conj τ).toMonoidHom = group6T9 :=
  not_exists_map_conj_of_card_or_center
    (Or.inl (by rw [natCard_group6T5, natCard_group6T9]; decide))

end Papers.arxiv_2410_00870

end
