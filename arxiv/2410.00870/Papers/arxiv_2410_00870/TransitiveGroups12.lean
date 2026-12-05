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

public import Papers.arxiv_2410_00870.TransitiveGroups
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.Tactic.FinCases

/-!
# Reference Transitive Permutation Groups in Degree 12

Concrete wreath-product subgroup `C_6 ≀ C_2 ≤ Equiv.Perm (Fin 12)`, projections onto degrees `4`
and `6`, the sixteen canonical degree-`12` reference subgroups (`12T2`–`12T81`), coordinate-branch
subgroups and conjugacies in `Equiv.Perm (Fin 12)`, orders, parity in `alternatingGroup (Fin 12)`,
transitivity, pairwise non-conjugacy, even-shift conjugation invariants, and `2`-set orbit sizes.

## Main declarations

- `wreathStep12`, `wreathPerm12`, `wreathGroup12`, `wreathSubgroup12`, `proj6OfWreath12`,
  `wreathPerm4`, `proj4OfWreath12`: degree-`12` wreath permutations and degree-`6`/`4` projections.
- `group12T2` .. `group12T81`, `canonicalDegree12Groups`,
  `pairwise_not_conj_canonicalDegree12Groups`, `group12T2Diag` .. `group12T3BranchD`: canonical and
  branch subgroups, conjugacies, orders, parity, transitivity, and non-conjugacy.
- `conj_wreathPerm12_even_left`, `twoSetOrbitSizes12`, `twoSetOrbitSizes12_group12T12`,
  `twoSetOrbitSizes12_group12T13`: even-shift conjugation invariance and `2`-set orbit sizes.

## Source correspondence

Corresponds to `dodecics-v2.tex` (`arXiv:2410.00870v2`),
Sections `\label{G12a}` and `\label{G12b}` (`\label{lem1}`, Tables
`\label{tabley1}`–`\label{tabley3}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_00870

open Equiv Equiv.Perm MulAction
open scoped Pointwise

/-! ### Wreath permutation constructors in degree 12 -/

/-- Coordinate bound for `wreathStep12`. -/
theorem wreathBound12 (swap : Bool) (x : Fin 12) (j : ZMod 6) :
    6 * (if swap then 1 - x.val / 6 else x.val / 6) + j.val < 12 := by
  have hx := x.isLt; have hj := j.val_lt; cases swap <;> simp <;> omega

/-- Underlying coordinate action of `wreathPerm12` on `Fin 12`. -/
@[expose]
def wreathStep12 (kNeg swap : Bool) (u₀ u₁ : ZMod 6) (x : Fin 12) : Fin 12 :=
  let b' := if swap then 1 - x.val / 6 else x.val / 6
  let j' := (if kNeg then (-1 : ZMod 6) else 1) * (x.val : ZMod 6) +
    if x.val / 6 = 0 then u₀ else u₁
  ⟨6 * b' + j'.val, wreathBound12 swap x j'⟩

/-- Unfolding formula for `wreathStep12`. -/
theorem wreathStep12_def (kNeg swap : Bool) (u₀ u₁ : ZMod 6) (x : Fin 12) :
    wreathStep12 kNeg swap u₀ u₁ x =
      let b' := if swap then 1 - x.val / 6 else x.val / 6
      let j' := (if kNeg then (-1 : ZMod 6) else 1) * (x.val : ZMod 6) +
        if x.val / 6 = 0 then u₀ else u₁
      ⟨6 * b' + j'.val, wreathBound12 swap x j'⟩ := rfl

private theorem wreathStep12_one (x : Fin 12) : wreathStep12 false false 0 0 x = x := by
  fin_cases x <;> decide

private theorem wreathStep12_comp (k₁ s₁ : Bool) (u₁₀ u₁₁ : ZMod 6)
    (k₂ s₂ : Bool) (u₂₀ u₂₁ : ZMod 6) (x : Fin 12) :
    wreathStep12 k₁ s₁ u₁₀ u₁₁ (wreathStep12 k₂ s₂ u₂₀ u₂₁ x) =
      wreathStep12 (xor k₁ k₂) (xor s₁ s₂)
        ((if k₁ then (-1 : ZMod 6) else 1) * u₂₀ + if s₂ then u₁₁ else u₁₀)
        ((if k₁ then (-1 : ZMod 6) else 1) * u₂₁ + if s₂ then u₁₀ else u₁₁) x := by
  ext; dsimp [wreathStep12]
  have hx : x.val < 12 := x.isLt
  have hlt1 : (((if k₂ then (-1 : ZMod 6) else 1) * (x.val : ZMod 6) +
      if x.val / 6 = 0 then u₂₀ else u₂₁).val) < 6 := ZMod.val_lt _
  have hdiv : (6 * (if s₂ then 1 - x.val / 6 else x.val / 6) +
      ((if k₂ then (-1 : ZMod 6) else 1) * (x.val : ZMod 6) +
        if x.val / 6 = 0 then u₂₀ else u₂₁).val) / 6 =
      if s₂ then 1 - x.val / 6 else x.val / 6 := by
    rw [Nat.mul_add_div (by decide : 0 < 6), Nat.div_eq_of_lt hlt1, add_zero]
  have hcast : (((6 * (if s₂ then 1 - x.val / 6 else x.val / 6) +
      ((if k₂ then (-1 : ZMod 6) else 1) * (x.val : ZMod 6) +
        if x.val / 6 = 0 then u₂₀ else u₂₁).val : ℕ)) : ZMod 6) =
      (if k₂ then (-1 : ZMod 6) else 1) * (x.val : ZMod 6) +
        if x.val / 6 = 0 then u₂₀ else u₂₁ := by
    push_cast; rw [show (6 : ZMod 6) = 0 from rfl, zero_mul, zero_add, ZMod.natCast_zmod_val]
  simp only [hdiv, hcast]; congr 1
  · congr 1; fin_cases s₁ <;> fin_cases s₂ <;> simp; omega
  · congr 1; fin_cases k₁ <;> fin_cases k₂ <;> fin_cases s₂
    all_goals
      by_cases hb : x.val / 6 = 0
      · simp [hb]; ring
      · have hb1 : 1 - x.val / 6 = 0 := by omega
        simp [hb, hb1]; ring

/-- Permutation in `Equiv.Perm (Fin 12)` acting on two blocks of size `6` (`x / 6 ∈ {0, 1}`) by
swapping blocks (`swap`), inverting fibers (`kNeg`), and translating fibers by `u₀, u₁`. -/
@[expose]
def wreathPerm12 (kNeg swap : Bool) (u₀ u₁ : ZMod 6) : Perm (Fin 12) where
  toFun := wreathStep12 kNeg swap u₀ u₁
  invFun := wreathStep12 kNeg swap
    (-((if kNeg then (-1 : ZMod 6) else 1) * if swap then u₁ else u₀))
    (-((if kNeg then (-1 : ZMod 6) else 1) * if swap then u₀ else u₁))
  left_inv x := by
    rw [wreathStep12_comp]; refine Eq.trans ?_ (wreathStep12_one x)
    congr 1 <;> fin_cases kNeg <;> fin_cases swap <;> simp
  right_inv x := by
    rw [wreathStep12_comp]; refine Eq.trans ?_ (wreathStep12_one x)
    congr 1 <;> fin_cases kNeg <;> fin_cases swap <;> simp

@[simp]
theorem wreathPerm12_apply (kNeg swap : Bool) (u₀ u₁ : ZMod 6) (x : Fin 12) :
    wreathPerm12 kNeg swap u₀ u₁ x = wreathStep12 kNeg swap u₀ u₁ x := rfl

/-- Identity coordinate representation in `wreathPerm12`. -/
theorem wreathPerm12_one : wreathPerm12 false false 0 0 = 1 := Perm.ext wreathStep12_one

/-- Multiplication law for `wreathPerm12` in wreath coordinates. -/
theorem wreathPerm12_mul (k₁ s₁ : Bool) (u₁₀ u₁₁ : ZMod 6) (k₂ s₂ : Bool) (u₂₀ u₂₁ : ZMod 6) :
    wreathPerm12 k₁ s₁ u₁₀ u₁₁ * wreathPerm12 k₂ s₂ u₂₀ u₂₁ =
      wreathPerm12 (xor k₁ k₂) (xor s₁ s₂)
        ((if k₁ then (-1 : ZMod 6) else 1) * u₂₀ + if s₂ then u₁₁ else u₁₀)
        ((if k₁ then (-1 : ZMod 6) else 1) * u₂₁ + if s₂ then u₁₀ else u₁₁) :=
  Perm.ext (wreathStep12_comp k₁ s₁ u₁₀ u₁₁ k₂ s₂ u₂₀ u₂₁)

private def w12OfPerm (σ : Perm (Fin 12)) : Bool × Bool × ZMod 6 × ZMod 6 :=
  (decide (((σ 1).val : ZMod 6) ≠ 1 + ((σ 0).val : ZMod 6)),
   decide ((σ 0).val / 6 = 1), ((σ 0).val : ZMod 6), ((σ 6).val : ZMod 6))

/-- Wreath coordinates uniquely determine `wreathPerm12`. -/
theorem wreathPerm12_injective :
    Function.Injective fun p : Bool × Bool × ZMod 6 × ZMod 6 ↦
      wreathPerm12 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  Function.LeftInverse.injective (g := w12OfPerm) fun ⟨k, s, u₀, u₁⟩ ↦ by
    cases k <;> cases s <;> fin_cases u₀ <;> revert u₁ <;> decide

/-! ### Wreath subgroup `wreathGroup12` and projections to degrees 6 and 4 -/

/-- The `144`-element wreath product subgroup `C_6 ≀ C_2 ≤ Equiv.Perm (Fin 12)`. -/
@[expose]
def wreathGroup12 : Subgroup (Perm (Fin 12)) where
  carrier := {σ | ∃ kNeg swap u₀ u₁, σ = wreathPerm12 kNeg swap u₀ u₁}
  one_mem' := ⟨false, false, 0, 0, wreathPerm12_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨k₁, s₁, u₁₀, u₁₁, rfl⟩ ⟨k₂, s₂, u₂₀, u₂₁, rfl⟩
    exact ⟨_, _, _, _, wreathPerm12_mul k₁ s₁ u₁₀ u₁₁ k₂ s₂ u₂₀ u₂₁⟩
  inv_mem' := by
    rintro _ ⟨k, s, u₀, u₁, rfl⟩
    refine ⟨k, s, -((if k then (-1 : ZMod 6) else 1) * if s then u₁ else u₀),
      -((if k then (-1 : ZMod 6) else 1) * if s then u₀ else u₁), ?_⟩
    rw [inv_eq_iff_mul_eq_one, wreathPerm12_mul]; cases k <;> cases s <;> simp [wreathPerm12_one]

/-- Membership characterization for `wreathGroup12`. -/
@[simp]
theorem mem_wreathGroup12_iff {σ : Perm (Fin 12)} :
    σ ∈ wreathGroup12 ↔ ∃ k s u₀ u₁, σ = wreathPerm12 k s u₀ u₁ := Iff.rfl

/-- Explicit bijection `Bool × Bool × ZMod 6 × ZMod 6 ≃ wreathGroup12`. -/
noncomputable def wreathEquiv12 : Bool × Bool × ZMod 6 × ZMod 6 ≃ wreathGroup12 :=
  Equiv.ofBijective
    (fun p ↦ ⟨wreathPerm12 p.1 p.2.1 p.2.2.1 p.2.2.2, ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ wreathPerm12_injective (congrArg Subtype.val h),
     fun ⟨_, k, s, u₀, u₁, hσ⟩ ↦ ⟨(k, s, u₀, u₁), Subtype.ext hσ.symm⟩⟩

/-- Order of `wreathGroup12`. -/
theorem natCard_wreathGroup12 : Nat.card wreathGroup12 = 144 := by
  classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr wreathEquiv12]
  simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card]

private theorem wreathEquiv12_symm_mk (kNeg swap : Bool) (u₀ u₁ : ZMod 6)
    (h : wreathPerm12 kNeg swap u₀ u₁ ∈ wreathGroup12) :
    wreathEquiv12.symm ⟨wreathPerm12 kNeg swap u₀ u₁, h⟩ = (kNeg, swap, u₀, u₁) :=
  wreathEquiv12.symm_apply_apply (kNeg, swap, u₀, u₁)

/-- Projection homomorphism from `wreathGroup12` onto `wreathGroup6 ≤ Equiv.Perm (Fin 6)`,
corresponding to reducing fiber indices in `ZMod 6` modulo `3`. -/
noncomputable def proj6OfWreath12 : wreathGroup12 →* Perm (Fin 6) where
  toFun g :=
    let p := wreathEquiv12.symm g; let c := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
    wreathPerm6 p.1 p.2.1 (c p.2.2.1) (c p.2.2.2)
  map_one' := by
    rw [show (1 : wreathGroup12) = wreathEquiv12 (false, false, 0, 0) from
      Subtype.ext wreathPerm12_one.symm, wreathEquiv12.symm_apply_apply]
    simp [wreathPerm6_one]
  map_mul' g₁ g₂ := by
    obtain ⟨⟨k₁, s₁, u₁₀, u₁₁⟩, rfl⟩ := wreathEquiv12.surjective g₁
    obtain ⟨⟨k₂, s₂, u₂₀, u₂₁⟩, rfl⟩ := wreathEquiv12.surjective g₂
    have hmul : wreathEquiv12 (k₁, s₁, u₁₀, u₁₁) * wreathEquiv12 (k₂, s₂, u₂₀, u₂₁) =
        wreathEquiv12 (xor k₁ k₂, xor s₁ s₂,
          (if k₁ then (-1 : ZMod 6) else 1) * u₂₀ + if s₂ then u₁₁ else u₁₀,
          (if k₁ then (-1 : ZMod 6) else 1) * u₂₁ + if s₂ then u₁₀ else u₁₁) :=
      Subtype.ext (wreathPerm12_mul k₁ s₁ u₁₀ u₁₁ k₂ s₂ u₂₀ u₂₁)
    rw [hmul, wreathEquiv12.symm_apply_apply, wreathEquiv12.symm_apply_apply,
      wreathEquiv12.symm_apply_apply, wreathPerm6_mul]
    cases k₁ <;> cases s₂ <;> simp [map_add]

@[simp]
theorem proj6OfWreath12_mk (kNeg swap : Bool) (u₀ u₁ : ZMod 6)
    (h : wreathPerm12 kNeg swap u₀ u₁ ∈ wreathGroup12) :
    proj6OfWreath12 ⟨wreathPerm12 kNeg swap u₀ u₁, h⟩ =
      wreathPerm6 kNeg swap (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) u₀)
        (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) u₁) := by
  let g : wreathGroup12 := ⟨wreathPerm12 kNeg swap u₀ u₁, h⟩
  let c := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
  change wreathPerm6 (wreathEquiv12.symm g).1 (wreathEquiv12.symm g).2.1
    (c (wreathEquiv12.symm g).2.2.1) (c (wreathEquiv12.symm g).2.2.2) = _
  rw [wreathEquiv12_symm_mk]

/-- Underlying coordinate action of `wreathPerm4` on `Fin 4`. -/
@[expose]
def wreathStep4 (swap : Bool) (p₀ p₁ : ZMod 2) (x : Fin 4) : Fin 4 :=
  let b' := if swap then 1 - x.val % 2 else x.val % 2
  let q' := (x.val / 2 + if x.val % 2 = 0 then p₀.val else p₁.val) % 2
  ⟨2 * q' + b', by fin_cases x <;> fin_cases swap <;> fin_cases p₀ <;> fin_cases p₁ <;> decide⟩

/-- Unfolding formula for `wreathStep4`. -/
theorem wreathStep4_def (swap : Bool) (p₀ p₁ : ZMod 2) (x : Fin 4) :
    wreathStep4 swap p₀ p₁ x =
      let b' := if swap then 1 - x.val % 2 else x.val % 2
      let q' := (x.val / 2 + if x.val % 2 = 0 then p₀.val else p₁.val) % 2
      ⟨2 * q' + b',
        by fin_cases x <;> fin_cases swap <;> fin_cases p₀ <;> fin_cases p₁ <;> decide⟩ := rfl

/-- Permutation in `Equiv.Perm (Fin 4)` acting on blocks `{0, 2}` and `{1, 3}` (`x % 2`)
by swapping blocks (`swap`) and translating parities (`x / 2 : ZMod 2`) by `p₀, p₁`. -/
@[expose]
def wreathPerm4 (swap : Bool) (p₀ p₁ : ZMod 2) : Perm (Fin 4) where
  toFun := wreathStep4 swap p₀ p₁
  invFun := wreathStep4 swap (if swap then p₁ else p₀) (if swap then p₀ else p₁)
  left_inv x := by fin_cases x <;> fin_cases swap <;> fin_cases p₀ <;> fin_cases p₁ <;> decide
  right_inv x := by fin_cases x <;> fin_cases swap <;> fin_cases p₀ <;> fin_cases p₁ <;> decide

@[simp]
theorem wreathPerm4_apply (swap : Bool) (p₀ p₁ : ZMod 2) (x : Fin 4) :
    wreathPerm4 swap p₀ p₁ x = wreathStep4 swap p₀ p₁ x := rfl

/-- Identity coordinate representation in `wreathPerm4`. -/
theorem wreathPerm4_one : wreathPerm4 false 0 0 = 1 := by ext x; fin_cases x <;> decide

/-- Multiplication law for `wreathPerm4` in wreath coordinates. -/
theorem wreathPerm4_mul (s₁ : Bool) (p₁₀ p₁₁ : ZMod 2) (s₂ : Bool) (p₂₀ p₂₁ : ZMod 2) :
    wreathPerm4 s₁ p₁₀ p₁₁ * wreathPerm4 s₂ p₂₀ p₂₁ =
      wreathPerm4 (xor s₁ s₂) (p₂₀ + if s₂ then p₁₁ else p₁₀)
        (p₂₁ + if s₂ then p₁₀ else p₁₁) := by
  ext x; simp only [Perm.mul_apply]
  fin_cases x <;> fin_cases s₁ <;> fin_cases s₂ <;>
    fin_cases p₁₀ <;> fin_cases p₁₁ <;> fin_cases p₂₀ <;> fin_cases p₂₁ <;>
    dsimp [wreathPerm4, wreathStep4] <;> decide

/-- Projection homomorphism from `wreathGroup12` onto `group4T3 ≤ Equiv.Perm (Fin 4)`,
corresponding to reducing fiber indices in `ZMod 6` modulo `2`. -/
noncomputable def proj4OfWreath12 : wreathGroup12 →* Perm (Fin 4) where
  toFun g :=
    let p := wreathEquiv12.symm g; let c := ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
    wreathPerm4 p.2.1 (c p.2.2.1) (c p.2.2.2)
  map_one' := by
    rw [show (1 : wreathGroup12) = wreathEquiv12 (false, false, 0, 0) from
      Subtype.ext wreathPerm12_one.symm, wreathEquiv12.symm_apply_apply]
    simp [wreathPerm4_one]
  map_mul' g₁ g₂ := by
    obtain ⟨⟨k₁, s₁, u₁₀, u₁₁⟩, rfl⟩ := wreathEquiv12.surjective g₁
    obtain ⟨⟨k₂, s₂, u₂₀, u₂₁⟩, rfl⟩ := wreathEquiv12.surjective g₂
    have hmul : wreathEquiv12 (k₁, s₁, u₁₀, u₁₁) * wreathEquiv12 (k₂, s₂, u₂₀, u₂₁) =
        wreathEquiv12 (xor k₁ k₂, xor s₁ s₂,
          (if k₁ then (-1 : ZMod 6) else 1) * u₂₀ + if s₂ then u₁₁ else u₁₀,
          (if k₁ then (-1 : ZMod 6) else 1) * u₂₁ + if s₂ then u₁₀ else u₁₁) :=
      Subtype.ext (wreathPerm12_mul k₁ s₁ u₁₀ u₁₁ k₂ s₂ u₂₀ u₂₁)
    rw [hmul, wreathEquiv12.symm_apply_apply, wreathEquiv12.symm_apply_apply,
      wreathEquiv12.symm_apply_apply, wreathPerm4_mul]
    cases k₁ <;> cases s₂ <;> simp [map_add]

@[simp]
theorem proj4OfWreath12_mk (kNeg swap : Bool) (u₀ u₁ : ZMod 6)
    (h : wreathPerm12 kNeg swap u₀ u₁ ∈ wreathGroup12) :
    proj4OfWreath12 ⟨wreathPerm12 kNeg swap u₀ u₁, h⟩ =
      wreathPerm4 swap (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) u₀)
        (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) u₁) := by
  let g : wreathGroup12 := ⟨wreathPerm12 kNeg swap u₀ u₁, h⟩
  let c := ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
  change wreathPerm4 (wreathEquiv12.symm g).2.1
    (c (wreathEquiv12.symm g).2.2.1) (c (wreathEquiv12.symm g).2.2.2) = _
  rw [wreathEquiv12_symm_mk]

/-! ### Degree-12 parity, block-1 conjugation, and reference subgroups -/

private theorem sign_wreathPerm12_zero_shift (kNeg swap : Bool) :
    Perm.sign (wreathPerm12 kNeg swap 0 0) = 1 := by fin_cases kNeg <;> fin_cases swap <;> decide
private theorem sign_wreathPerm12_left_shift (u₀ : ZMod 6) :
    Perm.sign (wreathPerm12 false false u₀ 0) = (-1 : ℤˣ) ^ u₀.val := by
  fin_cases u₀ <;> dsimp only <;> decide
private theorem sign_wreathPerm12_right_shift (u₁ : ZMod 6) :
    Perm.sign (wreathPerm12 false false 0 u₁) = (-1 : ℤˣ) ^ u₁.val := by
  fin_cases u₁ <;> dsimp only <;> decide
private theorem neg_one_units_pow_eq_one_iff (n : ℕ) : (-1 : ℤˣ) ^ n = 1 ↔ n % 2 = 0 := by
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1), Nat.even_iff]

/-- Permutation sign of `wreathPerm12 kNeg swap u₀ u₁` equals `(-1) ^ (u₀ + u₁).val`. -/
theorem sign_wreathPerm12 (kNeg swap : Bool) (u₀ u₁ : ZMod 6) :
    Perm.sign (wreathPerm12 kNeg swap u₀ u₁) = (-1 : ℤˣ) ^ (u₀ + u₁).val := by
  let v₀ := if swap then u₁ else u₀; let v₁ := if swap then u₀ else u₁
  have hfac : wreathPerm12 kNeg swap u₀ u₁ =
      wreathPerm12 false false v₀ 0 * wreathPerm12 false false 0 v₁ *
        wreathPerm12 kNeg swap 0 0 := by
    rw [wreathPerm12_mul, wreathPerm12_mul]; dsimp only [v₀, v₁]; cases kNeg <;> cases swap <;> simp
  have hvsum : v₀ + v₁ = u₀ + u₁ := by dsimp only [v₀, v₁]; cases swap <;> simp [add_comm]
  rw [hfac, map_mul, map_mul, sign_wreathPerm12_left_shift, sign_wreathPerm12_right_shift,
    sign_wreathPerm12_zero_shift, mul_one, ← pow_add, ← hvsum, ZMod.val_add]
  have hmod : (v₀.val + v₁.val) % 2 = ((v₀.val + v₁.val) % 6) % 2 :=
    (Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)).symm
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one]
  conv_lhs => rw [neg_one_pow_eq_pow_mod_two, hmod]
  conv_rhs => rw [neg_one_pow_eq_pow_mod_two]

theorem wreathPerm12_mem_alternatingGroup_iff (kNeg swap : Bool) (u₀ u₁ : ZMod 6) :
    wreathPerm12 kNeg swap u₀ u₁ ∈ alternatingGroup (Fin 12) ↔ (u₀ + u₁).val % 2 = 0 := by
  rw [mem_alternatingGroup, sign_wreathPerm12, neg_one_units_pow_eq_one_iff]

/-- Negating the fiber index on block `1` (`{6, 7, 8, 9, 10, 11}`) in `Equiv.Perm (Fin 12)`. -/
def flipBlock1_12 : Perm (Fin 12) := Equiv.swap 7 11 * Equiv.swap 8 10

private def flipStep12 (x : Fin 12) : Fin 12 :=
  let j := if x.val / 6 = 0 then (x.val : ZMod 6) else -(x.val : ZMod 6)
  ⟨6 * (x.val / 6) + j.val, by have := x.isLt; have := j.val_lt; omega⟩
private theorem flipBlock1_12_apply (x : Fin 12) : flipBlock1_12 x = flipStep12 x := by
  fin_cases x <;> decide

/-- Conjugating `wreathPerm12` by `flipBlock1_12` twists `k` by `s` and negates one translation
coordinate according to `s`. -/
theorem flipBlock1_12_conj_wreathPerm12 (k s : Bool) (u₀ u₁ : ZMod 6) :
    flipBlock1_12 * wreathPerm12 k s u₀ u₁ * flipBlock1_12 =
      wreathPerm12 (xor s k) s (if s then -u₀ else u₀) (if s then u₁ else -u₁) := by
  ext x; simp only [Perm.mul_apply, flipBlock1_12_apply, wreathPerm12_apply]
  fin_cases k <;> fin_cases s <;> fin_cases x <;> dsimp [flipStep12, wreathStep12] <;>
    congr 1 <;> fin_cases u₀ <;> fin_cases u₁ <;> dsimp only <;> decide

/-- Subgroup of `Equiv.Perm (Fin 12)` carved out by a closed predicate on wreath coordinates. -/
def wreathSubgroup12 (P : Bool → Bool → ZMod 6 → ZMod 6 → Prop)
    (h1 : P false false 0 0)
    (hmul : ∀ k₁ s₁ u₁₀ u₁₁ k₂ s₂ u₂₀ u₂₁, P k₁ s₁ u₁₀ u₁₁ → P k₂ s₂ u₂₀ u₂₁ →
      P (xor k₁ k₂) (xor s₁ s₂)
        ((if k₁ then (-1 : ZMod 6) else 1) * u₂₀ + if s₂ then u₁₁ else u₁₀)
        ((if k₁ then (-1 : ZMod 6) else 1) * u₂₁ + if s₂ then u₁₀ else u₁₁))
    (hinv : ∀ k s u₀ u₁, P k s u₀ u₁ →
      P k s (-((if k then (-1 : ZMod 6) else 1) * if s then u₁ else u₀))
        (-((if k then (-1 : ZMod 6) else 1) * if s then u₀ else u₁))) :
    Subgroup (Perm (Fin 12)) where
  carrier := {σ | ∃ k s u₀ u₁, P k s u₀ u₁ ∧ σ = wreathPerm12 k s u₀ u₁}
  one_mem' := ⟨false, false, 0, 0, h1, wreathPerm12_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨k₁, s₁, u₁₀, u₁₁, hp₁, rfl⟩ ⟨k₂, s₂, u₂₀, u₂₁, hp₂, rfl⟩
    exact ⟨_, _, _, _, hmul _ _ _ _ _ _ _ _ hp₁ hp₂, wreathPerm12_mul k₁ s₁ u₁₀ u₁₁ k₂ s₂ u₂₀ u₂₁⟩
  inv_mem' := by
    rintro _ ⟨k, s, u₀, u₁, hp, rfl⟩
    refine ⟨k, s, -((if k then (-1 : ZMod 6) else 1) * if s then u₁ else u₀),
      -((if k then (-1 : ZMod 6) else 1) * if s then u₀ else u₁), hinv k s u₀ u₁ hp, ?_⟩
    rw [inv_eq_iff_mul_eq_one, wreathPerm12_mul]; cases k <;> cases s <;> simp [wreathPerm12_one]

private theorem zmod6_mod3_neg_add (a b ε₁ ε₂ : ZMod 6)
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (ha : a.val % 3 = 0) (hb : b.val % 3 = 0) : (ε₁ * a + ε₂ * b).val % 3 = 0 := by
  rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;>
    fin_cases a <;> fin_cases b <;> dsimp only at ha hb ⊢ <;> revert ha hb <;> decide
private theorem zmod6_mod3_neg_mul (a ε : ZMod 6)
    (hε : ε = 1 ∨ ε = -1) (ha : a.val % 3 = 0) : (ε * a).val % 3 = 0 := by
  rcases hε with rfl | rfl <;> fin_cases a <;> dsimp only at ha ⊢ <;> revert ha <;> decide
private theorem mod_three_sum_mul_step (k s : Bool) (u₁₀ u₁₁ u₂₀ u₂₁ : ZMod 6)
    (h1 : (u₁₀ + u₁₁).val % 3 = 0) (h2 : (u₂₀ + u₂₁).val % 3 = 0) :
    (((if k then (-1 : ZMod 6) else 1) * u₂₀ + if s then u₁₁ else u₁₀) +
     ((if k then (-1 : ZMod 6) else 1) * u₂₁ + if s then u₁₀ else u₁₁)).val % 3 = 0 := by
  have hsum : ((if k then (-1 : ZMod 6) else 1) * u₂₀ + if s then u₁₁ else u₁₀) +
      ((if k then (-1 : ZMod 6) else 1) * u₂₁ + if s then u₁₀ else u₁₁) =
      (if k then (-1 : ZMod 6) else 1) * (u₂₀ + u₂₁) + (1 : ZMod 6) * (u₁₀ + u₁₁) := by
    cases k <;> cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  rw [hsum]; exact zmod6_mod3_neg_add _ _ _ _ (by cases k <;> simp) (Or.inl rfl) h2 h1
private theorem mod_three_sum_inv_step (k s : Bool) (u₀ u₁ : ZMod 6)
    (h : (u₀ + u₁).val % 3 = 0) :
    ((-((if k then (-1 : ZMod 6) else 1) * if s then u₁ else u₀)) +
     (-((if k then (-1 : ZMod 6) else 1) * if s then u₀ else u₁))).val % 3 = 0 := by
  have hsum : (-((if k then (-1 : ZMod 6) else 1) * if s then u₁ else u₀)) +
      (-((if k then (-1 : ZMod 6) else 1) * if s then u₀ else u₁)) =
      (if k then (1 : ZMod 6) else -1) * (u₀ + u₁) := by
    cases k <;> cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  rw [hsum]; exact zmod6_mod3_neg_mul _ _ (by cases k <;> simp) h
private theorem mod_three_diff_mul_step (k s : Bool) (u₁₀ u₁₁ u₂₀ u₂₁ : ZMod 6)
    (h1 : (u₁₀ - u₁₁).val % 3 = 0) (h2 : (u₂₀ - u₂₁).val % 3 = 0) :
    (((if k then (-1 : ZMod 6) else 1) * u₂₀ + if s then u₁₁ else u₁₀) -
     ((if k then (-1 : ZMod 6) else 1) * u₂₁ + if s then u₁₀ else u₁₁)).val % 3 = 0 := by
  have hdiff : ((if k then (-1 : ZMod 6) else 1) * u₂₀ + if s then u₁₁ else u₁₀) -
      ((if k then (-1 : ZMod 6) else 1) * u₂₁ + if s then u₁₀ else u₁₁) =
      (if k then (-1 : ZMod 6) else 1) * (u₂₀ - u₂₁) +
      (if s then (-1 : ZMod 6) else 1) * (u₁₀ - u₁₁) := by
    cases k <;> cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  rw [hdiff]; exact zmod6_mod3_neg_add _ _ _ _ (by cases k <;> simp) (by cases s <;> simp) h2 h1
private theorem mod_three_diff_inv_step (k s : Bool) (u₀ u₁ : ZMod 6)
    (h : (u₀ - u₁).val % 3 = 0) :
    ((-((if k then (-1 : ZMod 6) else 1) * if s then u₁ else u₀)) -
     (-((if k then (-1 : ZMod 6) else 1) * if s then u₀ else u₁))).val % 3 = 0 := by
  have hdiff : (-((if k then (-1 : ZMod 6) else 1) * if s then u₁ else u₀)) -
      (-((if k then (-1 : ZMod 6) else 1) * if s then u₀ else u₁)) =
      (if k then (1 : ZMod 6) else -1) * ((if s then (-1 : ZMod 6) else 1) * (u₀ - u₁)) := by
    cases k <;> cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  rw [hdiff]; exact zmod6_mod3_neg_mul _ _ (by cases k <;> simp)
    (zmod6_mod3_neg_mul _ _ (by cases s <;> simp) h)
private theorem bool_xor_toNat (a b : Bool) : (xor a b).toNat = (a.toNat + b.toNat) % 2 := by
  cases a <;> cases b <;> rfl
private theorem zmod6_neg_mul_add_mod2 (k : Bool) (a b : ZMod 6) :
    ((if k then (-1 : ZMod 6) else 1) * a + b).val % 2 = (a.val + b.val) % 2 := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;> dsimp only <;> decide
private theorem zmod6_neg_mul_neg_mod2 (k : Bool) (a : ZMod 6) :
    (-((if k then (-1 : ZMod 6) else 1) * a)).val % 2 = a.val % 2 := by
  fin_cases k <;> fin_cases a <;> dsimp only <;> decide
private theorem mod_two_parity_mul (k s b₁ b₂ : Bool) (u₁₀ u₁₁ u₂₀ u₂₁ : ZMod 6)
    (h1 : (u₁₀ + u₁₁).val % 2 = b₁.toNat) (h2 : (u₂₀ + u₂₁).val % 2 = b₂.toNat) :
    (((if k then (-1 : ZMod 6) else 1) * u₂₀ + if s then u₁₁ else u₁₀) +
     ((if k then (-1 : ZMod 6) else 1) * u₂₁ + if s then u₁₀ else u₁₁)).val % 2 =
      (xor b₁ b₂).toNat := by
  have hsum : ((if k then (-1 : ZMod 6) else 1) * u₂₀ + if s then u₁₁ else u₁₀) +
      ((if k then (-1 : ZMod 6) else 1) * u₂₁ + if s then u₁₀ else u₁₁) =
      (if k then (-1 : ZMod 6) else 1) * (u₂₀ + u₂₁) + (u₁₀ + u₁₁) := by
    cases k <;> cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  rw [hsum, zmod6_neg_mul_add_mod2, Nat.add_mod, h2, h1, Nat.add_comm, ← bool_xor_toNat]
private theorem mod_two_parity_inv (k s b : Bool) (u₀ u₁ : ZMod 6)
    (h : (u₀ + u₁).val % 2 = b.toNat) :
    ((-((if k then (-1 : ZMod 6) else 1) * if s then u₁ else u₀)) +
     (-((if k then (-1 : ZMod 6) else 1) * if s then u₀ else u₁))).val % 2 = b.toNat := by
  have hsum : (-((if k then (-1 : ZMod 6) else 1) * if s then u₁ else u₀)) +
      (-((if k then (-1 : ZMod 6) else 1) * if s then u₀ else u₁)) =
      -((if k then (-1 : ZMod 6) else 1) * (u₀ + u₁)) := by
    cases k <;> cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  rw [hsum, zmod6_neg_mul_neg_mod2, h]

/-- Equal parity of `u₁` and `u₀` in `ZMod 6` when `(u₀ + u₁).val % 2 = 0`. -/
theorem zmod6_u1_mod2_of_sum (u₀ u₁ : ZMod 6) (h : (u₀ + u₁).val % 2 = 0) :
    u₁.val % 2 = u₀.val % 2 := by
  fin_cases u₀ <;> fin_cases u₁ <;> dsimp only at h ⊢ <;> revert h <;> decide

private theorem u0_mod2_mul_step (k₁ s₂ b₁ b₂ : Bool) (u₁₀ u₁₁ u₂₀ : ZMod 6)
    (hsum : (u₁₀ + u₁₁).val % 2 = 0) (h1 : u₁₀.val % 2 = b₁.toNat)
    (h2 : u₂₀.val % 2 = b₂.toNat) :
    ((if k₁ then (-1 : ZMod 6) else 1) * u₂₀ + if s₂ then u₁₁ else u₁₀).val % 2 =
      (xor b₁ b₂).toNat := by
  rw [zmod6_neg_mul_add_mod2, Nat.add_mod, h2]
  have hu : (if s₂ then u₁₁ else u₁₀).val % 2 = b₁.toNat := by
    cases s₂
    · exact h1
    · exact (zmod6_u1_mod2_of_sum u₁₀ u₁₁ hsum).trans h1
  rw [hu, Nat.add_comm, ← bool_xor_toNat]
private theorem u0_mod2_inv_step (k s b : Bool) (u₀ u₁ : ZMod 6)
    (hsum : (u₀ + u₁).val % 2 = 0) (h : u₀.val % 2 = b.toNat) :
    (-((if k then (-1 : ZMod 6) else 1) * if s then u₁ else u₀)).val % 2 = b.toNat := by
  rw [zmod6_neg_mul_neg_mod2]; cases s
  · exact h
  · exact (zmod6_u1_mod2_of_sum u₀ u₁ hsum).trans h
private theorem zmod6_double_mod2 (u : ZMod 6) : (u + u).val % 2 = 0 := by
  fin_cases u <;> dsimp only <;> decide

/-- Membership characterization for `wreathSubgroup12`. -/
@[simp]
theorem mem_wreathSubgroup12_iff {P : Bool → Bool → ZMod 6 → ZMod 6 → Prop}
    {h1 hm hi} {σ : Perm (Fin 12)} :
    σ ∈ wreathSubgroup12 P h1 hm hi ↔ ∃ k s u₀ u₁, P k s u₀ u₁ ∧ σ = wreathPerm12 k s u₀ u₁ :=
  Iff.rfl

private abbrev W12Coord := Bool × Bool × ZMod 6 × ZMod 6
private def w12Mul (p q : W12Coord) : W12Coord :=
  (xor p.1 q.1, xor p.2.1 q.2.1,
   (if p.1 then (-1 : ZMod 6) else 1) * q.2.2.1 + if q.2.1 then p.2.2.2 else p.2.2.1,
   (if p.1 then (-1 : ZMod 6) else 1) * q.2.2.2 + if q.2.1 then p.2.2.1 else p.2.2.2)
private theorem wreathPerm12_mul_coord (p q : W12Coord) :
    wreathPerm12 p.1 p.2.1 p.2.2.1 p.2.2.2 * wreathPerm12 q.1 q.2.1 q.2.2.1 q.2.2.2 =
      wreathPerm12 (w12Mul p q).1 (w12Mul p q).2.1 (w12Mul p q).2.2.1 (w12Mul p q).2.2.2 :=
  wreathPerm12_mul p.1 p.2.1 p.2.2.1 p.2.2.2 q.1 q.2.1 q.2.2.1 q.2.2.2
private noncomputable def wreathSubgroup12Equiv (P : Bool → Bool → ZMod 6 → ZMod 6 → Prop)
    {h1 hm hi} :
    {p : W12Coord // P p.1 p.2.1 p.2.2.1 p.2.2.2} ≃ wreathSubgroup12 P h1 hm hi :=
  Equiv.ofBijective
    (fun p ↦ ⟨wreathPerm12 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2,
      mem_wreathSubgroup12_iff.mpr ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (wreathPerm12_injective (congrArg Subtype.val h)),
     fun ⟨_, hmem⟩ ↦ by
       obtain ⟨k, s, u₀, u₁, hp, hσ⟩ := mem_wreathSubgroup12_iff.mp hmem
       exact ⟨⟨(k, s, u₀, u₁), hp⟩, Subtype.ext hσ.symm⟩⟩
private theorem wreathSubgroup12Equiv_apply (P : Bool → Bool → ZMod 6 → ZMod 6 → Prop)
    {h1 hm hi} (p : {p : W12Coord // P p.1 p.2.1 p.2.2.1 p.2.2.2}) :
    ((wreathSubgroup12Equiv P (h1 := h1) (hm := hm) (hi := hi) p : wreathSubgroup12 P h1 hm hi) :
      Perm (Fin 12)) = wreathPerm12 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 := rfl
private theorem card_subtype_filter_w12 (P Q : W12Coord → Prop)
    [DecidablePred P] [DecidablePred Q] :
    Fintype.card {p : {p : W12Coord // P p} // Q p.1} =
      (Finset.univ.filter fun p : W12Coord ↦ P p ∧ Q p).card := by
  rw [Fintype.card_subtype]
  refine Finset.card_bij (fun p _ ↦ p.1)
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ?_)
  obtain ⟨_, hpP, hpQ⟩ := Finset.mem_filter.mp hp
  exact ⟨⟨p, hpP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpQ⟩, rfl⟩
private theorem cardW12 (P : Bool → Bool → ZMod 6 → ZMod 6 → Prop)
    [DecidablePred fun p : W12Coord ↦ P p.1 p.2.1 p.2.2.1 p.2.2.2] {h1 hm hi} :
    Nat.card (wreathSubgroup12 P h1 hm hi) =
      (Finset.univ.filter fun p : W12Coord ↦ P p.1 p.2.1 p.2.2.1 p.2.2.2).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (wreathSubgroup12Equiv P),
    Fintype.card_subtype]
private theorem subtypeCardW12 (P : Bool → Bool → ZMod 6 → ZMod 6 → Prop) {h1 hm hi}
    (R : wreathSubgroup12 P h1 hm hi → Prop) (Q : W12Coord → Prop)
    [DecidablePred fun p : W12Coord ↦ P p.1 p.2.1 p.2.2.1 p.2.2.2] [DecidablePred Q]
    (hiff : ∀ p : {p : W12Coord // P p.1 p.2.1 p.2.2.1 p.2.2.2},
      Q p.1 ↔ R (wreathSubgroup12Equiv P (h1 := h1) (hm := hm) (hi := hi) p)) :
    Nat.card {g : wreathSubgroup12 P h1 hm hi // R g} =
      (Finset.univ.filter fun p : W12Coord ↦ P p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ Q p).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← @Fintype.card_congr _ _ (Subtype.fintype _) (Subtype.fintype _)
    (Equiv.subtypeEquiv (wreathSubgroup12Equiv P) hiff)]
  exact card_subtype_filter_w12 (fun p : W12Coord ↦ P p.1 p.2.1 p.2.2.1 p.2.2.2) Q
private theorem centerCardW12 (P : Bool → Bool → ZMod 6 → ZMod 6 → Prop)
    [DecidablePred fun p : W12Coord ↦ P p.1 p.2.1 p.2.2.1 p.2.2.2] {h1 hm hi} :
    Nat.card (Subgroup.center (wreathSubgroup12 P h1 hm hi)) =
      (Finset.univ.filter fun p : W12Coord ↦
        P p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
        ∀ (k s : Bool) (u₀ u₁ : ZMod 6),
          (fun q : W12Coord ↦ P q.1 q.2.1 q.2.2.1 q.2.2.2) (k, s, u₀, u₁) →
          w12Mul p (k, s, u₀, u₁) = w12Mul (k, s, u₀, u₁) p).card :=
  subtypeCardW12 P (· ∈ Subgroup.center _) _ fun p ↦ by
    let e := wreathSubgroup12Equiv P (h1 := h1) (hm := hm) (hi := hi)
    rw [Subgroup.mem_center_iff]; refine ⟨fun h g ↦ ?_, fun h k s u₀ u₁ hq ↦ ?_⟩
    · obtain ⟨q, rfl⟩ := e.surjective g; apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul, wreathSubgroup12Equiv_apply,
        wreathSubgroup12Equiv_apply, wreathPerm12_mul_coord, wreathPerm12_mul_coord]
      exact congrArg (fun r : W12Coord ↦ wreathPerm12 r.1 r.2.1 r.2.2.1 r.2.2.2)
        (h q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2).symm
    · have hval : (e ⟨(k, s, u₀, u₁), hq⟩ * e p).val = (e p * e ⟨(k, s, u₀, u₁), hq⟩).val :=
        congrArg Subtype.val (h (e ⟨(k, s, u₀, u₁), hq⟩))
      rw [Subgroup.coe_mul, Subgroup.coe_mul, wreathSubgroup12Equiv_apply,
        wreathSubgroup12Equiv_apply, wreathPerm12_mul_coord, wreathPerm12_mul_coord] at hval
      exact (wreathPerm12_injective hval).symm
private theorem sqCardW12 (P : Bool → Bool → ZMod 6 → ZMod 6 → Prop)
    [DecidablePred fun p : W12Coord ↦ P p.1 p.2.1 p.2.2.1 p.2.2.2] {h1 hm hi} :
    Nat.card {g : wreathSubgroup12 P h1 hm hi // g * g = 1} =
      (Finset.univ.filter fun p : W12Coord ↦
        P p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ w12Mul p p = (false, false, 0, 0)).card :=
  subtypeCardW12 P (fun g ↦ g * g = 1) _ fun p ↦ by
    rw [Subtype.ext_iff, Subgroup.coe_mul, OneMemClass.coe_one, wreathSubgroup12Equiv_apply,
      wreathPerm12_mul_coord, ← wreathPerm12_one]
    exact ⟨fun h ↦ by rw [h], fun h ↦ wreathPerm12_injective h⟩
private def IsClosedW12 (P : Bool → Bool → ZMod 6 → ZMod 6 → Prop) : Prop :=
  P false false 0 0 ∧
  (∀ k₁ s₁ u₁₀ u₁₁ k₂ s₂ u₂₀ u₂₁, P k₁ s₁ u₁₀ u₁₁ → P k₂ s₂ u₂₀ u₂₁ →
    P (xor k₁ k₂) (xor s₁ s₂)
      ((if k₁ then (-1 : ZMod 6) else 1) * u₂₀ + if s₂ then u₁₁ else u₁₀)
      ((if k₁ then (-1 : ZMod 6) else 1) * u₂₁ + if s₂ then u₁₀ else u₁₁)) ∧
  (∀ k s u₀ u₁, P k s u₀ u₁ →
    P k s (-((if k then (-1 : ZMod 6) else 1) * if s then u₁ else u₀))
      (-((if k then (-1 : ZMod 6) else 1) * if s then u₀ else u₁)))
private abbrev mkW12Sub (P : Bool → Bool → ZMod 6 → ZMod 6 → Prop) (h : IsClosedW12 P) :
    Subgroup (Perm (Fin 12)) := wreathSubgroup12 P h.1 h.2.1 h.2.2
private theorem closedW12_and {P Q : Bool → Bool → ZMod 6 → ZMod 6 → Prop}
    (hP : IsClosedW12 P) (hQ : IsClosedW12 Q) :
    IsClosedW12 fun k s u₀ u₁ ↦ P k s u₀ u₁ ∧ Q k s u₀ u₁ :=
  ⟨⟨hP.1, hQ.1⟩, fun _ _ _ _ _ _ _ _ h1 h2 ↦ ⟨hP.2.1 _ _ _ _ _ _ _ _ h1.1 h2.1,
    hQ.2.1 _ _ _ _ _ _ _ _ h1.2 h2.2⟩,
   fun _ _ _ _ h ↦ ⟨hP.2.2 _ _ _ _ h.1, hQ.2.2 _ _ _ _ h.2⟩⟩
private theorem closedW12_k_false : IsClosedW12 fun k _ _ _ ↦ k = false :=
  ⟨rfl, by rintro _ _ _ _ _ _ _ _ rfl rfl; rfl, by rintro _ _ _ _ rfl; rfl⟩
private theorem closedW12_k_eq_s : IsClosedW12 fun k s _ _ ↦ k = s :=
  ⟨rfl, by rintro _ _ _ _ _ _ _ _ rfl rfl; rfl, by rintro _ _ _ _ rfl; rfl⟩
private theorem closedW12_diag : IsClosedW12 fun _ _ u₀ u₁ ↦ u₀ = u₁ :=
  ⟨rfl, by rintro _ _ _ _ _ s₂ _ _ rfl rfl; cases s₂ <;> simp,
   by rintro _ s _ _ rfl; cases s <;> simp⟩
private theorem closedW12_antiDiag : IsClosedW12 fun _ _ u₀ u₁ ↦ u₀ + u₁ = 0 :=
  ⟨by simp,
   fun k₁ _ u₁₀ u₁₁ _ s₂ u₂₀ u₂₁ h1 h2 ↦ by
     cases k₁ <;> cases s₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] <;>
       first | linear_combination h1 + h2 | linear_combination h1 - h2,
   fun k s u₀ u₁ h ↦ by
     cases k <;> cases s <;>
       simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_neg] <;>
       first | linear_combination h | linear_combination -h⟩
private theorem closedW12_sum_mod3 : IsClosedW12 fun _ _ u₀ u₁ ↦ (u₀ + u₁).val % 3 = 0 :=
  ⟨rfl, fun k₁ _ _ _ _ s₂ _ _ ↦ mod_three_sum_mul_step k₁ s₂ _ _ _ _,
   fun k s _ _ ↦ mod_three_sum_inv_step k s _ _⟩
private theorem closedW12_diff_mod3 : IsClosedW12 fun _ _ u₀ u₁ ↦ (u₀ - u₁).val % 3 = 0 :=
  ⟨rfl, fun k₁ _ _ _ _ s₂ _ _ ↦ mod_three_diff_mul_step k₁ s₂ _ _ _ _,
   fun k s _ _ ↦ mod_three_diff_inv_step k s _ _⟩
private theorem closedW12_sum_mod2 {f : Bool → Bool → Bool} (hf0 : f false false = false)
    (hfm : ∀ k₁ s₁ k₂ s₂, f (xor k₁ k₂) (xor s₁ s₂) = xor (f k₁ s₁) (f k₂ s₂)) :
    IsClosedW12 fun k s u₀ u₁ ↦ (u₀ + u₁).val % 2 = (f k s).toNat := by
  refine ⟨?_, fun k₁ s₁ u₁₀ u₁₁ k₂ s₂ u₂₀ u₂₁ h1 h2 ↦ ?_,
    fun k s _ _ h ↦ mod_two_parity_inv k s _ _ _ h⟩
  · change ((0 : ZMod 6) + 0).val % 2 = (f false false).toNat; rw [hf0]; rfl
  · change (((if k₁ then (-1 : ZMod 6) else 1) * u₂₀ + if s₂ then u₁₁ else u₁₀) +
        ((if k₁ then (-1 : ZMod 6) else 1) * u₂₁ + if s₂ then u₁₀ else u₁₁)).val % 2 =
      (f (xor k₁ k₂) (xor s₁ s₂)).toNat
    rw [hfm k₁ s₁ k₂ s₂]; exact mod_two_parity_mul k₁ s₂ _ _ _ _ _ _ h1 h2
private theorem closedW12_even : IsClosedW12 fun _ _ u₀ u₁ ↦ (u₀ + u₁).val % 2 = 0 :=
  closedW12_sum_mod2 (f := fun _ _ ↦ false) rfl (by decide)
private theorem closedW12_sum_mod2_k : IsClosedW12 fun k _ u₀ u₁ ↦ (u₀ + u₁).val % 2 = k.toNat :=
  closedW12_sum_mod2 (f := fun k _ ↦ k) rfl (by decide)
private theorem closedW12_sum_mod2_s : IsClosedW12 fun _ s u₀ u₁ ↦ (u₀ + u₁).val % 2 = s.toNat :=
  closedW12_sum_mod2 (f := fun _ s ↦ s) rfl (by decide)
private theorem closedW12_sum_mod2_sk :
    IsClosedW12 fun k s u₀ u₁ ↦ (u₀ + u₁).val % 2 = (xor s k).toNat :=
  closedW12_sum_mod2 (f := fun k s ↦ xor s k) rfl (by decide)
private theorem closedW12_and_u0_mod2 {P : Bool → Bool → ZMod 6 → ZMod 6 → Prop}
    {f : Bool → Bool → Bool} (hP : IsClosedW12 P)
    (heven : ∀ k s u₀ u₁, P k s u₀ u₁ → (u₀ + u₁).val % 2 = 0) (hf0 : f false false = false)
    (hfm : ∀ k₁ s₁ k₂ s₂, f (xor k₁ k₂) (xor s₁ s₂) = xor (f k₁ s₁) (f k₂ s₂)) :
    IsClosedW12 fun k s u₀ u₁ ↦ P k s u₀ u₁ ∧ u₀.val % 2 = (f k s).toNat := by
  refine ⟨⟨hP.1, ?_⟩, fun k₁ s₁ u₁₀ u₁₁ k₂ s₂ u₂₀ u₂₁ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ↦
    ⟨hP.2.1 _ _ _ _ _ _ _ _ h1a h2a, ?_⟩,
    fun k s u₀ u₁ ⟨ha, hb⟩ ↦
      ⟨hP.2.2 _ _ _ _ ha, u0_mod2_inv_step k s _ u₀ u₁ (heven _ _ _ _ ha) hb⟩⟩
  · rw [hf0]; rfl
  · rw [hfm k₁ s₁ k₂ s₂]
    exact u0_mod2_mul_step k₁ s₂ _ _ u₁₀ u₁₁ u₂₀ (heven _ _ _ _ h1a) h1b h2b

/-- Reference subgroup `12T2` (`C_6 × C_2`) in `Equiv.Perm (Fin 12)`. -/
def group12T2 : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and closedW12_k_false closedW12_diag)
/-- Reference subgroup `12T3` (`D_6`) in `Equiv.Perm (Fin 12)`. -/
def group12T3 : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and closedW12_k_false closedW12_antiDiag)
/-- Reference subgroup `12T10` (`(C_6 × C_2) ⋊ C_2`, anti-diagonal) in `Equiv.Perm (Fin 12)`. -/
def group12T10 : Subgroup (Perm (Fin 12)) := mkW12Sub _ closedW12_antiDiag
/-- Conjugate realization `12T10Alt` (diagonal branch `u₀ = u₁`) in `Equiv.Perm (Fin 12)`. -/
def group12T10Alt : Subgroup (Perm (Fin 12)) := mkW12Sub _ closedW12_diag
/-- Reference subgroup `12T11` (sum-mod-3 branch) in `Equiv.Perm (Fin 12)`. -/
def group12T11 : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and closedW12_sum_mod2_s closedW12_sum_mod3)
/-- Conjugate realization `12T11Alt` (difference-mod-3 branch) in `Equiv.Perm (Fin 12)`. -/
def group12T11Alt : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and closedW12_sum_mod2_s closedW12_diff_mod3)
/-- Reference subgroup `12T12` (sum-mod-3 branch) in `Equiv.Perm (Fin 12)`. -/
def group12T12 : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and closedW12_sum_mod3 closedW12_sum_mod2_k)
/-- Conjugate realization `12T12Alt` (difference-mod-3 branch) in `Equiv.Perm (Fin 12)`. -/
def group12T12Alt : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and closedW12_diff_mod3 closedW12_sum_mod2_sk)
/-- Reference subgroup `12T13` (sum-mod-3 branch) in `Equiv.Perm (Fin 12)`. -/
def group12T13 : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and closedW12_sum_mod3 closedW12_sum_mod2_sk)
/-- Conjugate realization `12T13Alt` (difference-mod-3 branch) in `Equiv.Perm (Fin 12)`. -/
def group12T13Alt : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and closedW12_diff_mod3 closedW12_sum_mod2_k)
/-- Reference subgroup `12T14` in `Equiv.Perm (Fin 12)`. -/
def group12T14 : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and closedW12_k_false closedW12_diff_mod3)
/-- Reference subgroup `12T15` in `Equiv.Perm (Fin 12)`. -/
def group12T15 : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and closedW12_k_false closedW12_sum_mod3)
/-- Reference subgroup `12T16` in `Equiv.Perm (Fin 12)`. -/
def group12T16 : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and_u0_mod2 (f := fun k s ↦ xor s k) closedW12_even
    (fun _ _ _ _ h ↦ h) rfl (by decide))
/-- Reference subgroup `12T18` in `Equiv.Perm (Fin 12)`. -/
def group12T18 : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and closedW12_k_false closedW12_even)
/-- Reference subgroup `12T28` (sum-mod-3 branch) in `Equiv.Perm (Fin 12)`. -/
def group12T28 : Subgroup (Perm (Fin 12)) := mkW12Sub _ closedW12_sum_mod3
/-- Conjugate realization `12T28Alt` (difference-mod-3 branch) in `Equiv.Perm (Fin 12)`. -/
def group12T28Alt : Subgroup (Perm (Fin 12)) := mkW12Sub _ closedW12_diff_mod3
/-- Reference subgroup `12T37` in `Equiv.Perm (Fin 12)`. -/
def group12T37 : Subgroup (Perm (Fin 12)) := mkW12Sub _ closedW12_even
/-- Reference subgroup `12T38` in `Equiv.Perm (Fin 12)`. -/
def group12T38 : Subgroup (Perm (Fin 12)) := mkW12Sub _ closedW12_sum_mod2_k
/-- Conjugate realization `12T38Alt` in `Equiv.Perm (Fin 12)`. -/
def group12T38Alt : Subgroup (Perm (Fin 12)) := mkW12Sub _ closedW12_sum_mod2_sk
/-- Reference subgroup `12T39` in `Equiv.Perm (Fin 12)`. -/
def group12T39 : Subgroup (Perm (Fin 12)) := mkW12Sub _ closedW12_sum_mod2_s
/-- Reference subgroup `12T42` (`C_6^2 ⋊ C_2`) in `Equiv.Perm (Fin 12)`. -/
def group12T42 : Subgroup (Perm (Fin 12)) := mkW12Sub _ closedW12_k_false
/-- Reference subgroup `12T81` (`C_6 ≀ C_2`) in `Equiv.Perm (Fin 12)`. -/
def group12T81 : Subgroup (Perm (Fin 12)) :=
  wreathSubgroup12 (fun _ _ _ _ ↦ True) trivial
    (fun _ _ _ _ _ _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial)
/-- Identification of `group12T81` with the full wreath group `wreathGroup12`. -/
theorem group12T81_eq_wreathGroup12 : group12T81 = wreathGroup12 := by
  ext σ; exact ⟨fun ⟨k, s, u₀, u₁, _, h⟩ ↦ ⟨k, s, u₀, u₁, h⟩,
    fun ⟨k, s, u₀, u₁, h⟩ ↦ ⟨k, s, u₀, u₁, trivial, h⟩⟩
/-- Diagonal-parity branch `12T2Diag` (`k = s ∧ u₀ + u₁ = 0`) conjugate to `group12T2`. -/
def group12T2Diag : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and closedW12_k_eq_s closedW12_antiDiag)
/-- Diagonal-parity branch `12T3Diag` (`k = s ∧ u₀ = u₁`) conjugate to `group12T3`. -/
def group12T3Diag : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and closedW12_k_eq_s closedW12_diag)
/-- Diagonal-parity branch `12T18Diag` (`k = s ∧ (u₀ + u₁).val % 2 = 0`) conjugate to `12T18`. -/
def group12T18Diag : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and closedW12_k_eq_s closedW12_even)
/-- Untwisted coordinate branch `12T16Alt` conjugate to `group12T16`. -/
def group12T16Alt : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and_u0_mod2 (f := fun k _ ↦ k) closedW12_even
    (fun _ _ _ _ h ↦ h) rfl (by decide))
/-- Diagonal-parity sum-mod-3 branch `12T14Diag` conjugate to `group12T14`. -/
def group12T14Diag : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and closedW12_k_eq_s closedW12_sum_mod3)
/-- Diagonal-parity difference-mod-3 branch `12T15Diag` conjugate to `group12T15`. -/
def group12T15Diag : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and closedW12_k_eq_s closedW12_diff_mod3)
/-- Diagonal-parity branch `12T42Diag` (`k = s`) conjugate to `group12T42`. -/
def group12T42Diag : Subgroup (Perm (Fin 12)) := mkW12Sub _ closedW12_k_eq_s
/-- Regular-`D_6` coordinate branch `12T3BranchA` conjugate to `group12T3`. -/
def group12T3BranchA : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and_u0_mod2 (f := fun k _ ↦ k) closedW12_antiDiag
    (fun _ _ _ _ h ↦ by rw [h]; rfl) rfl (by decide))
/-- Regular-`D_6` coordinate branch `12T3BranchB` conjugate to `group12T3`. -/
def group12T3BranchB : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and_u0_mod2 (f := fun k s ↦ xor s k) closedW12_antiDiag
    (fun _ _ _ _ h ↦ by rw [h]; rfl) rfl (by decide))
/-- Regular-`D_6` coordinate branch `12T3BranchC` conjugate to `group12T3`. -/
def group12T3BranchC : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and_u0_mod2 (f := fun k _ ↦ k) closedW12_diag
    (fun _ _ u₀ _ h ↦ h ▸ zmod6_double_mod2 u₀) rfl (by decide))
/-- Regular-`D_6` coordinate branch `12T3BranchD` conjugate to `group12T3`. -/
def group12T3BranchD : Subgroup (Perm (Fin 12)) :=
  mkW12Sub _ (closedW12_and_u0_mod2 (f := fun k s ↦ xor s k) closedW12_diag
    (fun _ _ u₀ _ h ↦ h ▸ zmod6_double_mod2 u₀) rfl (by decide))

/-! ### Membership `@[simp]` API for degree-12 subgroups -/

@[simp] theorem mem_group12T2_iff {σ : Perm (Fin 12)} :
    σ ∈ group12T2 ↔ ∃ k s u₀ u₁, (k = false ∧ u₀ = u₁) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T3_iff {σ : Perm (Fin 12)} :
    σ ∈ group12T3 ↔ ∃ k s u₀ u₁, (k = false ∧ u₀ + u₁ = 0) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T10_iff {σ : Perm (Fin 12)} :
    σ ∈ group12T10 ↔ ∃ k s u₀ u₁, u₀ + u₁ = 0 ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T10Alt_iff {σ : Perm (Fin 12)} :
    σ ∈ group12T10Alt ↔ ∃ k s u₀ u₁, u₀ = u₁ ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T11_iff {σ : Perm (Fin 12)} : σ ∈ group12T11 ↔ ∃ k s u₀ u₁,
    ((u₀ + u₁).val % 2 = s.toNat ∧ (u₀ + u₁).val % 3 = 0) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T11Alt_iff {σ : Perm (Fin 12)} : σ ∈ group12T11Alt ↔ ∃ k s u₀ u₁,
    ((u₀ + u₁).val % 2 = s.toNat ∧ (u₀ - u₁).val % 3 = 0) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T12_iff {σ : Perm (Fin 12)} : σ ∈ group12T12 ↔ ∃ k s u₀ u₁,
    ((u₀ + u₁).val % 3 = 0 ∧ (u₀ + u₁).val % 2 = k.toNat) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T12Alt_iff {σ : Perm (Fin 12)} : σ ∈ group12T12Alt ↔ ∃ k s u₀ u₁,
    ((u₀ - u₁).val % 3 = 0 ∧ (u₀ + u₁).val % 2 = (xor s k).toNat) ∧
      σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T13_iff {σ : Perm (Fin 12)} : σ ∈ group12T13 ↔ ∃ k s u₀ u₁,
    ((u₀ + u₁).val % 3 = 0 ∧ (u₀ + u₁).val % 2 = (xor s k).toNat) ∧
      σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T13Alt_iff {σ : Perm (Fin 12)} : σ ∈ group12T13Alt ↔ ∃ k s u₀ u₁,
    ((u₀ - u₁).val % 3 = 0 ∧ (u₀ + u₁).val % 2 = k.toNat) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T14_iff {σ : Perm (Fin 12)} : σ ∈ group12T14 ↔ ∃ k s u₀ u₁,
    (k = false ∧ (u₀ - u₁).val % 3 = 0) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T15_iff {σ : Perm (Fin 12)} : σ ∈ group12T15 ↔ ∃ k s u₀ u₁,
    (k = false ∧ (u₀ + u₁).val % 3 = 0) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T16_iff {σ : Perm (Fin 12)} : σ ∈ group12T16 ↔ ∃ k s u₀ u₁,
    ((u₀ + u₁).val % 2 = 0 ∧ u₀.val % 2 = (xor s k).toNat) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T18_iff {σ : Perm (Fin 12)} : σ ∈ group12T18 ↔ ∃ k s u₀ u₁,
    (k = false ∧ (u₀ + u₁).val % 2 = 0) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T28_iff {σ : Perm (Fin 12)} :
    σ ∈ group12T28 ↔ ∃ k s u₀ u₁, (u₀ + u₁).val % 3 = 0 ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T28Alt_iff {σ : Perm (Fin 12)} :
    σ ∈ group12T28Alt ↔ ∃ k s u₀ u₁, (u₀ - u₁).val % 3 = 0 ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T37_iff {σ : Perm (Fin 12)} :
    σ ∈ group12T37 ↔ ∃ k s u₀ u₁, (u₀ + u₁).val % 2 = 0 ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T38_iff {σ : Perm (Fin 12)} : σ ∈ group12T38 ↔ ∃ k s u₀ u₁,
    (u₀ + u₁).val % 2 = k.toNat ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T38Alt_iff {σ : Perm (Fin 12)} : σ ∈ group12T38Alt ↔ ∃ k s u₀ u₁,
    (u₀ + u₁).val % 2 = (xor s k).toNat ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T39_iff {σ : Perm (Fin 12)} : σ ∈ group12T39 ↔ ∃ k s u₀ u₁,
    (u₀ + u₁).val % 2 = s.toNat ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T42_iff {σ : Perm (Fin 12)} :
    σ ∈ group12T42 ↔ ∃ k s u₀ u₁, k = false ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T81_iff {σ : Perm (Fin 12)} :
    σ ∈ group12T81 ↔ ∃ k s u₀ u₁, σ = wreathPerm12 k s u₀ u₁ := by
  rw [group12T81_eq_wreathGroup12, mem_wreathGroup12_iff]
@[simp] theorem mem_group12T2Diag_iff {σ : Perm (Fin 12)} :
    σ ∈ group12T2Diag ↔ ∃ k s u₀ u₁, (k = s ∧ u₀ + u₁ = 0) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T3Diag_iff {σ : Perm (Fin 12)} :
    σ ∈ group12T3Diag ↔ ∃ k s u₀ u₁, (k = s ∧ u₀ = u₁) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T18Diag_iff {σ : Perm (Fin 12)} : σ ∈ group12T18Diag ↔ ∃ k s u₀ u₁,
    (k = s ∧ (u₀ + u₁).val % 2 = 0) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T16Alt_iff {σ : Perm (Fin 12)} : σ ∈ group12T16Alt ↔ ∃ k s u₀ u₁,
    ((u₀ + u₁).val % 2 = 0 ∧ u₀.val % 2 = k.toNat) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T14Diag_iff {σ : Perm (Fin 12)} : σ ∈ group12T14Diag ↔ ∃ k s u₀ u₁,
    (k = s ∧ (u₀ + u₁).val % 3 = 0) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T15Diag_iff {σ : Perm (Fin 12)} : σ ∈ group12T15Diag ↔ ∃ k s u₀ u₁,
    (k = s ∧ (u₀ - u₁).val % 3 = 0) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T42Diag_iff {σ : Perm (Fin 12)} :
    σ ∈ group12T42Diag ↔ ∃ k s u₀ u₁, k = s ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T3BranchA_iff {σ : Perm (Fin 12)} : σ ∈ group12T3BranchA ↔ ∃ k s u₀ u₁,
    (u₀ + u₁ = 0 ∧ u₀.val % 2 = k.toNat) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T3BranchB_iff {σ : Perm (Fin 12)} : σ ∈ group12T3BranchB ↔ ∃ k s u₀ u₁,
    (u₀ + u₁ = 0 ∧ u₀.val % 2 = (xor s k).toNat) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T3BranchC_iff {σ : Perm (Fin 12)} : σ ∈ group12T3BranchC ↔ ∃ k s u₀ u₁,
    (u₀ = u₁ ∧ u₀.val % 2 = k.toNat) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl
@[simp] theorem mem_group12T3BranchD_iff {σ : Perm (Fin 12)} : σ ∈ group12T3BranchD ↔ ∃ k s u₀ u₁,
    (u₀ = u₁ ∧ u₀.val % 2 = (xor s k).toNat) ∧ σ = wreathPerm12 k s u₀ u₁ := Iff.rfl

/-! ### Orders of canonical and coordinate-branch degree-12 subgroups -/

theorem natCard_group12T2 : Nat.card group12T2 = 12 := by rw [group12T2, cardW12]; decide
theorem natCard_group12T3 : Nat.card group12T3 = 12 := by rw [group12T3, cardW12]; decide
theorem natCard_group12T10 : Nat.card group12T10 = 24 := by rw [group12T10, cardW12]; decide
theorem natCard_group12T10Alt : Nat.card group12T10Alt = 24 := by
  rw [group12T10Alt, cardW12]; decide
theorem natCard_group12T11 : Nat.card group12T11 = 24 := by rw [group12T11, cardW12]; decide
theorem natCard_group12T11Alt : Nat.card group12T11Alt = 24 := by
  rw [group12T11Alt, cardW12]; decide
theorem natCard_group12T12 : Nat.card group12T12 = 24 := by rw [group12T12, cardW12]; decide
theorem natCard_group12T12Alt : Nat.card group12T12Alt = 24 := by
  rw [group12T12Alt, cardW12]; decide
theorem natCard_group12T13 : Nat.card group12T13 = 24 := by rw [group12T13, cardW12]; decide
theorem natCard_group12T13Alt : Nat.card group12T13Alt = 24 := by
  rw [group12T13Alt, cardW12]; decide
theorem natCard_group12T14 : Nat.card group12T14 = 24 := by rw [group12T14, cardW12]; decide
theorem natCard_group12T15 : Nat.card group12T15 = 24 := by rw [group12T15, cardW12]; decide
theorem natCard_group12T16 : Nat.card group12T16 = 36 := by rw [group12T16, cardW12]; decide
theorem natCard_group12T18 : Nat.card group12T18 = 36 := by rw [group12T18, cardW12]; decide
theorem natCard_group12T28 : Nat.card group12T28 = 48 := by rw [group12T28, cardW12]; decide
theorem natCard_group12T28Alt : Nat.card group12T28Alt = 48 := by
  rw [group12T28Alt, cardW12]; decide
theorem natCard_group12T37 : Nat.card group12T37 = 72 := by rw [group12T37, cardW12]; decide
theorem natCard_group12T38 : Nat.card group12T38 = 72 := by rw [group12T38, cardW12]; decide
theorem natCard_group12T38Alt : Nat.card group12T38Alt = 72 := by
  rw [group12T38Alt, cardW12]; decide
theorem natCard_group12T39 : Nat.card group12T39 = 72 := by rw [group12T39, cardW12]; decide
theorem natCard_group12T42 : Nat.card group12T42 = 72 := by rw [group12T42, cardW12]; decide
theorem natCard_group12T81 : Nat.card group12T81 = 144 := by
  rw [group12T81_eq_wreathGroup12]; exact natCard_wreathGroup12
theorem natCard_group12T2Diag : Nat.card group12T2Diag = 12 := by
  rw [group12T2Diag, cardW12]; decide
theorem natCard_group12T3Diag : Nat.card group12T3Diag = 12 := by
  rw [group12T3Diag, cardW12]; decide
theorem natCard_group12T18Diag : Nat.card group12T18Diag = 36 := by
  rw [group12T18Diag, cardW12]; decide
theorem natCard_group12T16Alt : Nat.card group12T16Alt = 36 := by
  rw [group12T16Alt, cardW12]; decide
theorem natCard_group12T14Diag : Nat.card group12T14Diag = 24 := by
  rw [group12T14Diag, cardW12]; decide
theorem natCard_group12T15Diag : Nat.card group12T15Diag = 24 := by
  rw [group12T15Diag, cardW12]; decide
theorem natCard_group12T42Diag : Nat.card group12T42Diag = 72 := by
  rw [group12T42Diag, cardW12]; decide
theorem natCard_group12T3BranchA : Nat.card group12T3BranchA = 12 := by
  rw [group12T3BranchA, cardW12]; decide
theorem natCard_group12T3BranchB : Nat.card group12T3BranchB = 12 := by
  rw [group12T3BranchB, cardW12]; decide
theorem natCard_group12T3BranchC : Nat.card group12T3BranchC = 12 := by
  rw [group12T3BranchC, cardW12]; decide
theorem natCard_group12T3BranchD : Nat.card group12T3BranchD = 12 := by
  rw [group12T3BranchD, cardW12]; decide

/-! ### Conjugacy of alternative degree-12 resolvent and coordinate branches -/

private theorem flipBlock1_12_inv : flipBlock1_12⁻¹ = flipBlock1_12 := by
  rw [inv_eq_iff_mul_eq_one]; ext x; simp only [Perm.mul_apply, Perm.one_apply]
  fin_cases x <;> decide
private theorem exists_map_conj_flipBlock1_12 {G₁ G₂ : Subgroup (Perm (Fin 12))}
    {P Q : Bool → Bool → ZMod 6 → ZMod 6 → Prop}
    (hG₁ : ∀ {σ}, σ ∈ G₁ ↔ ∃ k s u₀ u₁, P k s u₀ u₁ ∧ σ = wreathPerm12 k s u₀ u₁)
    (hG₂ : ∀ {σ}, σ ∈ G₂ ↔ ∃ k s u₀ u₁, Q k s u₀ u₁ ∧ σ = wreathPerm12 k s u₀ u₁)
    [DecidablePred fun p : W12Coord ↦ P p.1 p.2.1 p.2.2.1 p.2.2.2]
    [DecidablePred fun p : W12Coord ↦
      Q (xor p.2.1 p.1) p.2.1 (if p.2.1 then -p.2.2.1 else p.2.2.1)
        (if p.2.1 then p.2.2.2 else -p.2.2.2)]
    (hcard : (Finset.univ.filter fun p : W12Coord ↦
      ¬ (P p.1 p.2.1 p.2.2.1 p.2.2.2 ↔
        Q (xor p.2.1 p.1) p.2.1 (if p.2.1 then -p.2.2.1 else p.2.2.1)
          (if p.2.1 then p.2.2.2 else -p.2.2.2))).card = 0) :
    ∃ τ : Perm (Fin 12), G₁.map (MulAut.conj τ).toMonoidHom = G₂ := by
  have hiff : ∀ p : W12Coord, P p.1 p.2.1 p.2.2.1 p.2.2.2 ↔
      Q (xor p.2.1 p.1) p.2.1 (if p.2.1 then -p.2.2.1 else p.2.2.1)
        (if p.2.1 then p.2.2.2 else -p.2.2.2) := fun p ↦
    Decidable.of_not_not fun h ↦ Finset.eq_empty_iff_forall_notMem.mp
      (Finset.card_eq_zero.mp hcard) p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  refine ⟨flipBlock1_12, ?_⟩
  ext σ; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hG₁, hG₂]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨k, s, u₀, u₁, hp, rfl⟩, rfl⟩
    exact ⟨xor s k, s, if s then -u₀ else u₀, if s then u₁ else -u₁,
      (hiff (k, s, u₀, u₁)).mp hp, by rw [flipBlock1_12_inv, flipBlock1_12_conj_wreathPerm12]⟩
  · rintro ⟨k, s, u₀, u₁, hq, rfl⟩
    let k' := xor s k; let u₀' := if s then -u₀ else u₀; let u₁' := if s then u₁ else -u₁
    have hk : xor s k' = k := by cases s <;> cases k <;> rfl
    have hu₀ : (if s then -u₀' else u₀') = u₀ := by dsimp [u₀']; cases s <;> simp
    have hu₁ : (if s then u₁' else -u₁') = u₁ := by dsimp [u₁']; cases s <;> simp
    refine ⟨wreathPerm12 k' s u₀' u₁', ⟨k', s, u₀', u₁',
      (hiff (k', s, u₀', u₁')).mpr (by rwa [hk, hu₀, hu₁]), rfl⟩, ?_⟩
    rw [flipBlock1_12_inv, flipBlock1_12_conj_wreathPerm12, hk, hu₀, hu₁]

theorem exists_map_conj_group12T10_group12T10Alt :
    ∃ τ : Perm (Fin 12), group12T10.map (MulAut.conj τ).toMonoidHom = group12T10Alt :=
  exists_map_conj_flipBlock1_12 @mem_group12T10_iff @mem_group12T10Alt_iff (by decide)
theorem exists_map_conj_group12T11_group12T11Alt :
    ∃ τ : Perm (Fin 12), group12T11.map (MulAut.conj τ).toMonoidHom = group12T11Alt :=
  exists_map_conj_flipBlock1_12 @mem_group12T11_iff @mem_group12T11Alt_iff (by decide)
theorem exists_map_conj_group12T12_group12T12Alt :
    ∃ τ : Perm (Fin 12), group12T12.map (MulAut.conj τ).toMonoidHom = group12T12Alt :=
  exists_map_conj_flipBlock1_12 @mem_group12T12_iff @mem_group12T12Alt_iff (by decide)
theorem exists_map_conj_group12T13_group12T13Alt :
    ∃ τ : Perm (Fin 12), group12T13.map (MulAut.conj τ).toMonoidHom = group12T13Alt :=
  exists_map_conj_flipBlock1_12 @mem_group12T13_iff @mem_group12T13Alt_iff (by decide)
theorem exists_map_conj_group12T28_group12T28Alt :
    ∃ τ : Perm (Fin 12), group12T28.map (MulAut.conj τ).toMonoidHom = group12T28Alt :=
  exists_map_conj_flipBlock1_12 @mem_group12T28_iff @mem_group12T28Alt_iff (by decide)
theorem exists_map_conj_group12T38_group12T38Alt :
    ∃ τ : Perm (Fin 12), group12T38.map (MulAut.conj τ).toMonoidHom = group12T38Alt :=
  exists_map_conj_flipBlock1_12 @mem_group12T38_iff @mem_group12T38Alt_iff (by decide)
theorem exists_map_conj_group12T2Diag_group12T2 :
    ∃ τ : Perm (Fin 12), group12T2Diag.map (MulAut.conj τ).toMonoidHom = group12T2 :=
  exists_map_conj_flipBlock1_12 @mem_group12T2Diag_iff @mem_group12T2_iff (by decide)
theorem exists_map_conj_group12T3Diag_group12T3 :
    ∃ τ : Perm (Fin 12), group12T3Diag.map (MulAut.conj τ).toMonoidHom = group12T3 :=
  exists_map_conj_flipBlock1_12 @mem_group12T3Diag_iff @mem_group12T3_iff (by decide)
theorem exists_map_conj_group12T18Diag_group12T18 :
    ∃ τ : Perm (Fin 12), group12T18Diag.map (MulAut.conj τ).toMonoidHom = group12T18 :=
  exists_map_conj_flipBlock1_12 @mem_group12T18Diag_iff @mem_group12T18_iff (by decide)
theorem exists_map_conj_group12T16Alt_group12T16 :
    ∃ τ : Perm (Fin 12), group12T16Alt.map (MulAut.conj τ).toMonoidHom = group12T16 :=
  exists_map_conj_flipBlock1_12 @mem_group12T16Alt_iff @mem_group12T16_iff (by decide)
theorem exists_map_conj_group12T14Diag_group12T14 :
    ∃ τ : Perm (Fin 12), group12T14Diag.map (MulAut.conj τ).toMonoidHom = group12T14 :=
  exists_map_conj_flipBlock1_12 @mem_group12T14Diag_iff @mem_group12T14_iff (by decide)
theorem exists_map_conj_group12T15Diag_group12T15 :
    ∃ τ : Perm (Fin 12), group12T15Diag.map (MulAut.conj τ).toMonoidHom = group12T15 :=
  exists_map_conj_flipBlock1_12 @mem_group12T15Diag_iff @mem_group12T15_iff (by decide)
theorem exists_map_conj_group12T42Diag_group12T42 :
    ∃ τ : Perm (Fin 12), group12T42Diag.map (MulAut.conj τ).toMonoidHom = group12T42 :=
  exists_map_conj_flipBlock1_12 @mem_group12T42Diag_iff @mem_group12T42_iff (by decide)

private def conjBranchA12 : Perm (Fin 12) where
  toFun := ![0, 6, 2, 10, 4, 8, 7, 5, 9, 3, 11, 1]
  invFun := ![0, 11, 2, 9, 4, 7, 1, 6, 5, 8, 3, 10]
  left_inv x := by fin_cases x <;> decide
  right_inv x := by fin_cases x <;> decide
private def conjBranchB12 : Perm (Fin 12) where
  toFun := ![0, 6, 2, 10, 4, 8, 3, 11, 1, 7, 5, 9]
  invFun := ![0, 8, 2, 6, 4, 10, 1, 9, 5, 11, 3, 7]
  left_inv x := by fin_cases x <;> decide
  right_inv x := by fin_cases x <;> decide
private theorem exists_map_conj_trans {G₁ G₂ G₃ : Subgroup (Perm (Fin 12))}
    (h12 : ∃ τ : Perm (Fin 12), G₁.map (MulAut.conj τ).toMonoidHom = G₂)
    (h23 : ∃ τ : Perm (Fin 12), G₂.map (MulAut.conj τ).toMonoidHom = G₃) :
    ∃ τ : Perm (Fin 12), G₁.map (MulAut.conj τ).toMonoidHom = G₃ := by
  obtain ⟨τ₁, rfl⟩ := h12; obtain ⟨τ₂, rfl⟩ := h23
  exact ⟨τ₂ * τ₁, by ext σ; simp [Subgroup.mem_map, MulAut.conj_apply, mul_assoc]⟩

/-- Conjugacy of `group12T3BranchA` with `group12T3` in `Equiv.Perm (Fin 12)`. -/
theorem exists_map_conj_group12T3BranchA_group12T3 :
    ∃ τ : Perm (Fin 12), group12T3BranchA.map (MulAut.conj τ).toMonoidHom = group12T3 := by
  refine ⟨conjBranchA12, Subgroup.eq_of_le_of_card_ge ?_ (by
    rw [Subgroup.card_map_of_injective (MulAut.conj conjBranchA12).injective,
      natCard_group12T3BranchA, natCard_group12T3])⟩
  have htab : ∀ (s : Bool) (u₀ : ZMod 6) (x : Fin 12),
      let g := conjBranchA12 * wreathPerm12 (decide (u₀.val % 2 = 1)) s u₀ (-u₀) * conjBranchA12⁻¹
      g x = wreathPerm12 false (decide ((g 0).val / 6 = 1))
        ((g 0).val : ZMod 6) (-((g 0).val : ZMod 6)) x := by decide
  rintro _ ⟨_, ⟨k, s, u₀, u₁, ⟨hu, hk⟩, rfl⟩, rfl⟩
  have hu1 : u₁ = -u₀ := eq_neg_of_add_eq_zero_right hu
  have hk' : k = decide (u₀.val % 2 = 1) := by cases k <;> simp at hk ⊢ <;> omega
  subst hu1 hk'
  exact mem_group12T3_iff.mpr ⟨false, _, _, _, ⟨rfl, add_neg_cancel _⟩, Perm.ext (htab s u₀)⟩

/-- Conjugacy of `group12T3BranchB` with `group12T3` in `Equiv.Perm (Fin 12)`. -/
theorem exists_map_conj_group12T3BranchB_group12T3 :
    ∃ τ : Perm (Fin 12), group12T3BranchB.map (MulAut.conj τ).toMonoidHom = group12T3 := by
  refine ⟨conjBranchB12, Subgroup.eq_of_le_of_card_ge ?_ (by
    rw [Subgroup.card_map_of_injective (MulAut.conj conjBranchB12).injective,
      natCard_group12T3BranchB, natCard_group12T3])⟩
  have htab : ∀ (s : Bool) (u₀ : ZMod 6) (x : Fin 12),
      let g := conjBranchB12 * wreathPerm12 (xor s (decide (u₀.val % 2 = 1))) s u₀ (-u₀) *
        conjBranchB12⁻¹
      g x = wreathPerm12 false (decide ((g 0).val / 6 = 1))
        ((g 0).val : ZMod 6) (-((g 0).val : ZMod 6)) x := by decide
  rintro _ ⟨_, ⟨k, s, u₀, u₁, ⟨hu, hk⟩, rfl⟩, rfl⟩
  have hu1 : u₁ = -u₀ := eq_neg_of_add_eq_zero_right hu
  have hk' : k = xor s (decide (u₀.val % 2 = 1)) := by
    cases s <;> cases k <;> simp at hk ⊢ <;> omega
  subst hu1 hk'
  exact mem_group12T3_iff.mpr ⟨false, _, _, _, ⟨rfl, add_neg_cancel _⟩, Perm.ext (htab s u₀)⟩

/-- Conjugacy of `group12T3BranchC` with `group12T3` in `Equiv.Perm (Fin 12)`. -/
theorem exists_map_conj_group12T3BranchC_group12T3 :
    ∃ τ : Perm (Fin 12), group12T3BranchC.map (MulAut.conj τ).toMonoidHom = group12T3 :=
  exists_map_conj_trans
    (exists_map_conj_flipBlock1_12 @mem_group12T3BranchC_iff @mem_group12T3BranchB_iff
      (by decide))
    exists_map_conj_group12T3BranchB_group12T3

/-- Conjugacy of `group12T3BranchD` with `group12T3` in `Equiv.Perm (Fin 12)`. -/
theorem exists_map_conj_group12T3BranchD_group12T3 :
    ∃ τ : Perm (Fin 12), group12T3BranchD.map (MulAut.conj τ).toMonoidHom = group12T3 :=
  exists_map_conj_trans
    (exists_map_conj_flipBlock1_12 @mem_group12T3BranchD_iff @mem_group12T3BranchA_iff
      (by decide))
    exists_map_conj_group12T3BranchA_group12T3

/-! ### Parity in `alternatingGroup (Fin 12)`, transitivity, and pairwise non-conjugacy -/

private theorem le_alternatingGroup12_of_even {G : Subgroup (Perm (Fin 12))}
    {P : Bool → Bool → ZMod 6 → ZMod 6 → Prop}
    (hG : ∀ {σ}, σ ∈ G ↔ ∃ k s u₀ u₁, P k s u₀ u₁ ∧ σ = wreathPerm12 k s u₀ u₁)
    (heven : ∀ k s u₀ u₁, P k s u₀ u₁ → (u₀ + u₁).val % 2 = 0) :
    G ≤ alternatingGroup (Fin 12) := by
  intro σ hσ; obtain ⟨k, s, u₀, u₁, hp, rfl⟩ := hG.mp hσ
  exact (wreathPerm12_mem_alternatingGroup_iff k s u₀ u₁).mpr (heven k s u₀ u₁ hp)
private theorem not_le_alternatingGroup12_of_mem {G : Subgroup (Perm (Fin 12))}
    {k s : Bool} {u₀ u₁ : ZMod 6} (hmem : wreathPerm12 k s u₀ u₁ ∈ G)
    (hodd : (u₀ + u₁).val % 2 ≠ 0) : ¬ G ≤ alternatingGroup (Fin 12) :=
  fun hle ↦ hodd ((wreathPerm12_mem_alternatingGroup_iff k s u₀ u₁).mp (hle hmem))

theorem group12T2_le_alternatingGroup : group12T2 ≤ alternatingGroup (Fin 12) :=
  le_alternatingGroup12_of_even @mem_group12T2_iff fun _ _ u₀ _ ⟨_, hu⟩ ↦ hu ▸ zmod6_double_mod2 u₀
theorem group12T3_le_alternatingGroup : group12T3 ≤ alternatingGroup (Fin 12) :=
  le_alternatingGroup12_of_even @mem_group12T3_iff fun _ _ _ _ ⟨_, hu⟩ ↦ by rw [hu]; rfl
theorem group12T10_le_alternatingGroup : group12T10 ≤ alternatingGroup (Fin 12) :=
  le_alternatingGroup12_of_even @mem_group12T10_iff fun _ _ _ _ hu ↦ by rw [hu]; rfl
theorem group12T16_le_alternatingGroup : group12T16 ≤ alternatingGroup (Fin 12) :=
  le_alternatingGroup12_of_even @mem_group12T16_iff fun _ _ _ _ h ↦ h.1
theorem group12T18_le_alternatingGroup : group12T18 ≤ alternatingGroup (Fin 12) :=
  le_alternatingGroup12_of_even @mem_group12T18_iff fun _ _ _ _ h ↦ h.2
theorem group12T37_le_alternatingGroup : group12T37 ≤ alternatingGroup (Fin 12) :=
  le_alternatingGroup12_of_even @mem_group12T37_iff fun _ _ _ _ h ↦ h

theorem not_group12T11_le_alternatingGroup : ¬ group12T11 ≤ alternatingGroup (Fin 12) :=
  not_le_alternatingGroup12_of_mem ⟨false, true, 3, 0, by decide, rfl⟩ (by decide)
theorem not_group12T12_le_alternatingGroup : ¬ group12T12 ≤ alternatingGroup (Fin 12) :=
  not_le_alternatingGroup12_of_mem ⟨true, false, 1, 2, by decide, rfl⟩ (by decide)
theorem not_group12T13_le_alternatingGroup : ¬ group12T13 ≤ alternatingGroup (Fin 12) :=
  not_le_alternatingGroup12_of_mem ⟨true, false, 1, 2, by decide, rfl⟩ (by decide)
theorem not_group12T14_le_alternatingGroup : ¬ group12T14 ≤ alternatingGroup (Fin 12) :=
  not_le_alternatingGroup12_of_mem ⟨false, false, 1, 4, by decide, rfl⟩ (by decide)
theorem not_group12T15_le_alternatingGroup : ¬ group12T15 ≤ alternatingGroup (Fin 12) :=
  not_le_alternatingGroup12_of_mem ⟨false, false, 1, 2, by decide, rfl⟩ (by decide)
theorem not_group12T28_le_alternatingGroup : ¬ group12T28 ≤ alternatingGroup (Fin 12) :=
  not_le_alternatingGroup12_of_mem ⟨false, false, 1, 2, by decide, rfl⟩ (by decide)
theorem not_group12T38_le_alternatingGroup : ¬ group12T38 ≤ alternatingGroup (Fin 12) :=
  not_le_alternatingGroup12_of_mem ⟨true, false, 1, 0, by decide, rfl⟩ (by decide)
theorem not_group12T39_le_alternatingGroup : ¬ group12T39 ≤ alternatingGroup (Fin 12) :=
  not_le_alternatingGroup12_of_mem ⟨false, true, 1, 0, by decide, rfl⟩ (by decide)
theorem not_group12T42_le_alternatingGroup : ¬ group12T42 ≤ alternatingGroup (Fin 12) :=
  not_le_alternatingGroup12_of_mem ⟨false, false, 1, 0, rfl, rfl⟩ (by decide)
theorem not_group12T81_le_alternatingGroup : ¬ group12T81 ≤ alternatingGroup (Fin 12) :=
  not_le_alternatingGroup12_of_mem ⟨false, false, 1, 0, trivial, rfl⟩ (by decide)

private theorem isPretransitive_of_wreath12 {G : Subgroup (Perm (Fin 12))}
    (hmem : ∀ (s : Bool) (u₀ : ZMod 6), ∃ k u₁, wreathPerm12 k s u₀ u₁ ∈ G) :
    IsPretransitive G (Fin 12) := by
  have horb : ∀ y : Fin 12, ∃ g : G, g • (0 : Fin 12) = y := by
    intro y; obtain ⟨k, u₁, hu₁⟩ := hmem (decide (y.val / 6 = 1)) (y.val : ZMod 6)
    refine ⟨⟨_, hu₁⟩, ?_⟩; ext
    rw [Subgroup.smul_def, Perm.smul_def, wreathPerm12_apply, wreathStep12]
    have hy := y.isLt; have hmod : ((y.val : ZMod 6)).val = y.val % 6 := ZMod.val_natCast 6 y.val
    by_cases hy6 : y.val / 6 = 1 <;> simp [hy6, hmod] <;> omega
  constructor; intro x y; obtain ⟨g₁, hg₁⟩ := horb x; obtain ⟨g₂, hg₂⟩ := horb y
  exact ⟨g₂ * g₁⁻¹, by rw [mul_smul, ← hg₁, inv_smul_smul, hg₂]⟩

theorem isPretransitive_group12T2 : IsPretransitive group12T2 (Fin 12) :=
  isPretransitive_of_wreath12 fun s u₀ ↦ ⟨false, u₀, ⟨false, s, u₀, u₀, ⟨rfl, rfl⟩, rfl⟩⟩
theorem isPretransitive_group12T3 : IsPretransitive group12T3 (Fin 12) :=
  isPretransitive_of_wreath12 fun s u₀ ↦
    ⟨false, -u₀, ⟨false, s, u₀, -u₀, ⟨rfl, add_neg_cancel u₀⟩, rfl⟩⟩
theorem isPretransitive_group12T10 : IsPretransitive group12T10 (Fin 12) :=
  isPretransitive_of_wreath12 fun s u₀ ↦ ⟨false, -u₀, ⟨false, s, u₀, -u₀, add_neg_cancel u₀, rfl⟩⟩
theorem isPretransitive_group12T11 : IsPretransitive group12T11 (Fin 12) :=
  isPretransitive_of_wreath12 fun s u₀ ↦ ⟨false, (if s then 3 else 0) - u₀,
    ⟨false, s, u₀, _, by fin_cases s <;> fin_cases u₀ <;> dsimp only <;> decide, rfl⟩⟩
theorem isPretransitive_group12T12 : IsPretransitive group12T12 (Fin 12) :=
  isPretransitive_of_wreath12 fun s u₀ ↦
    ⟨false, -u₀, ⟨false, s, u₀, -u₀, by fin_cases u₀ <;> dsimp only <;> decide, rfl⟩⟩
theorem isPretransitive_group12T13 : IsPretransitive group12T13 (Fin 12) :=
  isPretransitive_of_wreath12 fun s u₀ ↦ ⟨false, (if s then 3 else 0) - u₀,
    ⟨false, s, u₀, _, by fin_cases s <;> fin_cases u₀ <;> dsimp only <;> decide, rfl⟩⟩
theorem isPretransitive_group12T14 : IsPretransitive group12T14 (Fin 12) :=
  isPretransitive_of_wreath12 fun s u₀ ↦ ⟨false, u₀, ⟨false, s, u₀, u₀, ⟨rfl, by simp⟩, rfl⟩⟩
theorem isPretransitive_group12T15 : IsPretransitive group12T15 (Fin 12) :=
  isPretransitive_of_wreath12 fun s u₀ ↦ ⟨false, -u₀, ⟨false, s, u₀, -u₀, ⟨rfl, by simp⟩, rfl⟩⟩
theorem isPretransitive_group12T16 : IsPretransitive group12T16 (Fin 12) :=
  isPretransitive_of_wreath12 fun s u₀ ↦ ⟨decide (u₀.val % 2 ≠ s.toNat), u₀,
    ⟨_, s, u₀, u₀, by fin_cases s <;> fin_cases u₀ <;> dsimp only <;> decide, rfl⟩⟩
theorem isPretransitive_group12T18 : IsPretransitive group12T18 (Fin 12) :=
  isPretransitive_of_wreath12 fun s u₀ ↦
    ⟨false, u₀, ⟨false, s, u₀, u₀, ⟨rfl, zmod6_double_mod2 u₀⟩, rfl⟩⟩
theorem isPretransitive_group12T28 : IsPretransitive group12T28 (Fin 12) :=
  isPretransitive_of_wreath12 fun s u₀ ↦ ⟨false, -u₀, ⟨false, s, u₀, -u₀, by simp, rfl⟩⟩
theorem isPretransitive_group12T37 : IsPretransitive group12T37 (Fin 12) :=
  isPretransitive_of_wreath12 fun s u₀ ↦ ⟨false, u₀, ⟨false, s, u₀, u₀, zmod6_double_mod2 u₀, rfl⟩⟩
theorem isPretransitive_group12T38 : IsPretransitive group12T38 (Fin 12) :=
  isPretransitive_of_wreath12 fun s u₀ ↦ ⟨false, -u₀, ⟨false, s, u₀, -u₀, by simp, rfl⟩⟩
theorem isPretransitive_group12T39 : IsPretransitive group12T39 (Fin 12) :=
  isPretransitive_of_wreath12 fun s u₀ ↦ ⟨false, (if s then 3 else 0) - u₀,
    ⟨false, s, u₀, _, by fin_cases s <;> fin_cases u₀ <;> dsimp only <;> decide, rfl⟩⟩
theorem isPretransitive_group12T42 : IsPretransitive group12T42 (Fin 12) :=
  isPretransitive_of_wreath12 fun s u₀ ↦ ⟨false, 0, ⟨false, s, u₀, 0, rfl, rfl⟩⟩
theorem isPretransitive_group12T81 : IsPretransitive group12T81 (Fin 12) :=
  isPretransitive_of_wreath12 fun s u₀ ↦ ⟨false, 0, ⟨false, s, u₀, 0, trivial, rfl⟩⟩

private theorem not_conj12_of_card {G H : Subgroup (Perm (Fin 12))} (h : Nat.card G ≠ Nat.card H) :
    ¬ ∃ τ : Perm (Fin 12), G.map (MulAut.conj τ).toMonoidHom = H :=
  not_exists_map_conj_of_card_or_center (Or.inl h)
private theorem not_conj12_of_center {G H : Subgroup (Perm (Fin 12))}
    (h : Nat.card (Subgroup.center G) ≠ Nat.card (Subgroup.center H)) :
    ¬ ∃ τ : Perm (Fin 12), G.map (MulAut.conj τ).toMonoidHom = H :=
  not_exists_map_conj_of_card_or_center (Or.inr h)
private theorem not_conj12_of_alt {G H : Subgroup (Perm (Fin 12))}
    (hG : G ≤ alternatingGroup (Fin 12)) (hH : ¬ H ≤ alternatingGroup (Fin 12)) :
    ¬ ∃ τ : Perm (Fin 12), G.map (MulAut.conj τ).toMonoidHom = H := by
  rintro ⟨τ, rfl⟩; apply hH; rintro _ ⟨g, hg, rfl⟩
  rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mem_alternatingGroup, map_mul, map_mul,
    map_inv, mul_comm (Perm.sign τ), mul_assoc, mul_inv_cancel, mul_one]
  exact mem_alternatingGroup.mp (hG hg)
private theorem not_conj12_of_sqOne {G H : Subgroup (Perm (Fin 12))}
    (h : Nat.card {g : G // g * g = 1} ≠ Nat.card {g : H // g * g = 1}) :
    ¬ ∃ τ : Perm (Fin 12), G.map (MulAut.conj τ).toMonoidHom = H := by
  rintro ⟨τ, rfl⟩
  let e : G ≃* G.map (MulAut.conj τ).toMonoidHom := (MulAut.conj τ).subgroupMap G
  exact h (Nat.card_congr (Equiv.subtypeEquiv e.toEquiv (fun g ↦ by
    change g * g = 1 ↔ e g * e g = 1; rw [← map_mul, map_eq_one_iff _ e.injective])))
private theorem not_conj12_of_fix6 {G H : Subgroup (Perm (Fin 12))}
    (h : Nat.card {g : G // Fintype.card {x : Fin 12 // (g : Perm (Fin 12)) x = x} = 6} ≠
         Nat.card {g : H // Fintype.card {x : Fin 12 // (g : Perm (Fin 12)) x = x} = 6}) :
    ¬ ∃ τ : Perm (Fin 12), G.map (MulAut.conj τ).toMonoidHom = H := by
  rintro ⟨τ, rfl⟩
  let e : G ≃* G.map (MulAut.conj τ).toMonoidHom := (MulAut.conj τ).subgroupMap G
  refine h (Nat.card_congr (Equiv.subtypeEquiv e.toEquiv (fun g ↦ ?_)))
  have hfix : Fintype.card {x : Fin 12 // ((e.toEquiv g : Perm (Fin 12)) x = x)} =
      Fintype.card {x : Fin 12 // (g : Perm (Fin 12)) x = x} := by
    refine Fintype.card_congr (Equiv.subtypeEquiv τ.symm (fun x ↦ ?_))
    change (τ * (g : Perm (Fin 12)) * τ⁻¹) x = x ↔ (g : Perm (Fin 12)) (τ.symm x) = τ.symm x
    simp [Perm.mul_apply, Equiv.eq_symm_apply]
  rw [hfix]
private theorem fix6CardW12 (P : Bool → Bool → ZMod 6 → ZMod 6 → Prop)
    [DecidablePred fun p : W12Coord ↦ P p.1 p.2.1 p.2.2.1 p.2.2.2] {h1 hm hi} :
    Nat.card {g : wreathSubgroup12 P h1 hm hi //
        Fintype.card {x : Fin 12 // (g : Perm (Fin 12)) x = x} = 6} =
      (Finset.univ.filter fun p : W12Coord ↦
        P p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
        (Finset.univ.filter fun x : Fin 12 ↦ wreathPerm12 p.1 p.2.1 p.2.2.1 p.2.2.2 x = x).card =
          6).card :=
  subtypeCardW12 P (fun g ↦ Fintype.card {x : Fin 12 // (g : Perm (Fin 12)) x = x} = 6) _ fun p ↦ by
    rw [wreathSubgroup12Equiv_apply, Fintype.card_subtype]

/-- The sixteen canonical transitive degree-`12` reference subgroups arising as Galois groups of
irreducible dodecic trinomials `x^12 + a * x^6 + b`. -/
@[expose]
def canonicalDegree12Groups : List (Subgroup (Perm (Fin 12))) :=
  [group12T2, group12T3, group12T10, group12T11, group12T12, group12T13, group12T14, group12T15,
   group12T16, group12T18, group12T28, group12T37, group12T38, group12T39, group12T42, group12T81]

/-- Pairwise non-conjugacy in `Equiv.Perm (Fin 12)` among the sixteen subgroups in
`canonicalDegree12Groups`. -/
theorem pairwise_not_conj_canonicalDegree12Groups :
    canonicalDegree12Groups.Pairwise
      (fun G H ↦ ¬ ∃ τ : Perm (Fin 12), G.map (MulAut.conj τ).toMonoidHom = H) := by
  have hc2 : Nat.card (Subgroup.center group12T2) = 12 := by rw [group12T2, centerCardW12]; decide
  have hc3 : Nat.card (Subgroup.center group12T3) = 2 := by rw [group12T3, centerCardW12]; decide
  have hc11 : Nat.card (Subgroup.center group12T11) = 4 := by rw [group12T11, centerCardW12]; decide
  have hc12 : Nat.card (Subgroup.center group12T12) = 2 := by rw [group12T12, centerCardW12]; decide
  have hc13 : Nat.card (Subgroup.center group12T13) = 2 := by rw [group12T13, centerCardW12]; decide
  have hc14 : Nat.card (Subgroup.center group12T14) = 6 := by rw [group12T14, centerCardW12]; decide
  have hc15 : Nat.card (Subgroup.center group12T15) = 2 := by rw [group12T15, centerCardW12]; decide
  have hc16 : Nat.card (Subgroup.center group12T16) = 1 := by rw [group12T16, centerCardW12]; decide
  have hc18 : Nat.card (Subgroup.center group12T18) = 6 := by rw [group12T18, centerCardW12]; decide
  have hc38 : Nat.card (Subgroup.center group12T38) = 2 := by rw [group12T38, centerCardW12]; decide
  have hc39 : Nat.card (Subgroup.center group12T39) = 2 := by rw [group12T39, centerCardW12]; decide
  have hc42 : Nat.card (Subgroup.center group12T42) = 6 := by rw [group12T42, centerCardW12]; decide
  have hs12 : Nat.card {g : group12T12 // g * g = 1} = 14 := by rw [group12T12, sqCardW12]; decide
  have hs13 : Nat.card {g : group12T13 // g * g = 1} = 10 := by rw [group12T13, sqCardW12]; decide
  have hs15 : Nat.card {g : group12T15 // g * g = 1} = 10 := by rw [group12T15, sqCardW12]; decide
  have hs38 : Nat.card {g : group12T38 // g * g = 1} = 26 := by rw [group12T38, sqCardW12]; decide
  have hs39 : Nat.card {g : group12T39 // g * g = 1} = 20 := by rw [group12T39, sqCardW12]; decide
  have hf13 : Nat.card {g : group12T13 //
      Fintype.card {x : Fin 12 // (g : Perm (Fin 12)) x = x} = 6} = 0 := by
    rw [group12T13, fix6CardW12]; decide
  have hf15 : Nat.card {g : group12T15 //
      Fintype.card {x : Fin 12 // (g : Perm (Fin 12)) x = x} = 6} = 2 := by
    rw [group12T15, fix6CardW12]; decide
  dsimp only [canonicalDegree12Groups]
  repeat' refine List.Pairwise.cons ?_ ?_
  rotate_right; · exact List.Pairwise.nil
  all_goals
    intro H hH; simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    repeat' rcases hH with rfl | hH
    all_goals
      first
      | exact not_conj12_of_card (by
          simp only [natCard_group12T2, natCard_group12T3, natCard_group12T10,
            natCard_group12T11, natCard_group12T12, natCard_group12T13, natCard_group12T14,
            natCard_group12T15, natCard_group12T16, natCard_group12T18, natCard_group12T28,
            natCard_group12T37, natCard_group12T38, natCard_group12T39, natCard_group12T42,
            natCard_group12T81]; decide)
      | exact not_conj12_of_alt group12T10_le_alternatingGroup not_group12T11_le_alternatingGroup
      | exact not_conj12_of_alt group12T10_le_alternatingGroup not_group12T12_le_alternatingGroup
      | exact not_conj12_of_alt group12T10_le_alternatingGroup not_group12T13_le_alternatingGroup
      | exact not_conj12_of_alt group12T10_le_alternatingGroup not_group12T14_le_alternatingGroup
      | exact not_conj12_of_alt group12T10_le_alternatingGroup not_group12T15_le_alternatingGroup
      | exact not_conj12_of_alt group12T37_le_alternatingGroup not_group12T38_le_alternatingGroup
      | exact not_conj12_of_alt group12T37_le_alternatingGroup not_group12T39_le_alternatingGroup
      | exact not_conj12_of_alt group12T37_le_alternatingGroup not_group12T42_le_alternatingGroup
      | exact not_conj12_of_center (by
          simp only [hc2, hc3, hc11, hc12, hc13, hc14, hc15, hc16, hc18, hc38, hc39, hc42]; decide)
      | exact not_conj12_of_sqOne (by simp only [hs12, hs13, hs15, hs38, hs39]; decide)
      | exact not_conj12_of_fix6 (hf13.trans_ne (hf15 ▸ (by decide : 0 ≠ 2)))

/-! ### Even-shift conjugation on `wreathGroup12` -/

/-- Inverse of a block-`0` fiber shift `wreathPerm12 false false r 0`. -/
theorem wreathPerm12_left_shift_inv (r : ZMod 6) :
    (wreathPerm12 false false r 0)⁻¹ = wreathPerm12 false false (-r) 0 := by
  rw [inv_eq_iff_mul_eq_one, wreathPerm12_mul]; simp [wreathPerm12_one]

/-- Conjugation of `wreathPerm12 k s u₀ u₁` by `wreathPerm12 false false r 0`. -/
theorem wreathPerm12_left_shift_conj (r : ZMod 6) (k s : Bool) (u₀ u₁ : ZMod 6) :
    wreathPerm12 false false r 0 * wreathPerm12 k s u₀ u₁ * (wreathPerm12 false false r 0)⁻¹ =
      wreathPerm12 k s (u₀ - (if k then (-1 : ZMod 6) else 1) * r + if s then 0 else r)
        (u₁ + if s then r else 0) := by
  rw [wreathPerm12_left_shift_inv, wreathPerm12_mul, wreathPerm12_mul]
  cases k <;> cases s <;> simp <;> congr 1 <;> ring

/-- Coordinate membership in `H.map (MulAut.conj (wreathPerm12 false false r 0)).toMonoidHom`. -/
theorem mem_map_conj_wreathPerm12_left_shift_iff {H : Subgroup (Perm (Fin 12))} (r : ZMod 6)
    (k s : Bool) (u₀ u₁ : ZMod 6) :
    wreathPerm12 k s u₀ u₁ ∈ H.map (MulAut.conj (wreathPerm12 false false r 0)).toMonoidHom ↔
      wreathPerm12 k s (u₀ + (if k then (-1 : ZMod 6) else 1) * r - if s then 0 else r)
        (u₁ - if s then r else 0) ∈ H := by
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun ⟨g, hg, heq⟩ ↦ ?_, fun hg ↦ ⟨_, hg, ?_⟩⟩
  · have hg' : g = (wreathPerm12 false false r 0)⁻¹ * wreathPerm12 k s u₀ u₁ *
        ((wreathPerm12 false false r 0)⁻¹)⁻¹ := by
      rw [← heq, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, mul_assoc,
        inv_mul_cancel, mul_one]
    rw [wreathPerm12_left_shift_inv r, wreathPerm12_left_shift_conj (-r)] at hg'
    rw [hg'] at hg; convert hg using 2 <;> cases k <;> cases s <;> simp <;> ring
  · rw [wreathPerm12_left_shift_conj]; congr 1 <;> cases k <;> cases s <;> simp

/-- Conjugating `H ≤ wreathGroup12` by an even left-block shift `wreathPerm12 false false r 0`
(`r.val % 2 = 0`) keeps `H'` inside `wreathGroup12`, preserves `Nat.card`, and preserves all
mod-`2` and `(k, s)` coordinate predicates. -/
theorem conj_wreathPerm12_even_left (r : ZMod 6) (hr : r.val % 2 = 0)
    {H : Subgroup (Perm (Fin 12))} (hH : H ≤ wreathGroup12) :
    let H' := H.map (MulAut.conj (wreathPerm12 false false r 0)).toMonoidHom
    H' ≤ wreathGroup12 ∧
    Nat.card H' = Nat.card H ∧
    (∀ f : Bool → Bool → ℕ,
      (∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H' → (u₀ + u₁).val % 2 = f k s) ↔
        (∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → (u₀ + u₁).val % 2 = f k s)) ∧
    (∀ f : Bool → Bool → ℕ,
      (∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H' → u₀.val % 2 = f k s) ↔
        (∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → u₀.val % 2 = f k s)) ∧
    ((∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H' → k = s) ↔
      (∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → k = s)) ∧
    ((∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H' → k = false) ↔
      (∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → k = false)) := by
  let δ₀ (k s : Bool) : ZMod 6 := (if k then (-1 : ZMod 6) else 1) * r - if s then 0 else r
  let δ₁ (s : Bool) : ZMod 6 := if s then r else 0
  have hmem_iff : ∀ k s x₀ x₁,
      wreathPerm12 k s x₀ x₁ ∈ H.map (MulAut.conj (wreathPerm12 false false r 0)).toMonoidHom ↔
        wreathPerm12 k s (x₀ + δ₀ k s) (x₁ - δ₁ s) ∈ H := fun k s x₀ x₁ ↦ by
    rw [mem_map_conj_wreathPerm12_left_shift_iff]; dsimp only [δ₀, δ₁]; rw [add_sub_assoc]
  have hpred : ∀ Q : Bool → Bool → ZMod 6 → ZMod 6 → Prop,
      (∀ k s u₀ u₁, Q k s (u₀ + δ₀ k s) (u₁ - δ₁ s) ↔ Q k s u₀ u₁) →
      ((∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈
          H.map (MulAut.conj (wreathPerm12 false false r 0)).toMonoidHom → Q k s u₀ u₁) ↔
        (∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → Q k s u₀ u₁)) := fun Q hQ ↦
    ⟨fun h k s u₀ u₁ hg ↦ by
       have hm : wreathPerm12 k s (u₀ - δ₀ k s) (u₁ + δ₁ s) ∈
           H.map (MulAut.conj (wreathPerm12 false false r 0)).toMonoidHom := by
         rw [hmem_iff, sub_add_cancel, add_sub_cancel_right]; exact hg
       have hval := (hQ k s (u₀ - δ₀ k s) (u₁ + δ₁ s)).mpr (h k s _ _ hm)
       rwa [sub_add_cancel, add_sub_cancel_right] at hval,
     fun h k s u₀ u₁ hg ↦ (hQ k s u₀ u₁).mp (h k s _ _ ((hmem_iff k s u₀ u₁).mp hg))⟩
  have hs2 : ∀ (k s : Bool) (u₀ u₁ : ZMod 6),
      ((u₀ + δ₀ k s) + (u₁ - δ₁ s)).val % 2 = (u₀ + u₁).val % 2 := fun k s u₀ u₁ ↦ by
    have hlin : (u₀ + δ₀ k s) + (u₁ - δ₁ s) =
        (u₀ + u₁) + ((if k then (-1 : ZMod 6) else 1) * r - r) := by
      dsimp [δ₀, δ₁]; cases s <;> simp <;> ring
    rw [hlin]; generalize u₀ + u₁ = z
    cases k <;> fin_cases r <;> dsimp only at hr ⊢ <;> revert hr z <;> decide
  have hu2 : ∀ (k s : Bool) (u₀ : ZMod 6), (u₀ + δ₀ k s).val % 2 = u₀.val % 2 := fun k s u₀ ↦ by
    dsimp [δ₀]; cases k <;> cases s <;> fin_cases r <;> dsimp only at hr ⊢ <;>
      revert hr u₀ <;> decide
  refine ⟨?_, Subgroup.card_map_of_injective (MulAut.conj _).injective,
    fun f ↦ hpred _ fun k s u₀ u₁ ↦ by rw [hs2],
    fun f ↦ hpred _ fun k s u₀ _ ↦ by rw [hu2],
    hpred _ fun _ _ _ _ ↦ Iff.rfl, hpred _ fun _ _ _ _ ↦ Iff.rfl⟩
  rintro _ ⟨g, hg, rfl⟩; obtain ⟨k, s, u₀, u₁, rfl⟩ := hH hg
  exact ⟨k, s, _, _, wreathPerm12_left_shift_conj r k s u₀ u₁⟩

/-! ### Orbit sizes on `2`-element subsets of `Fin 12` for `group12T12` and `group12T13` -/

/-- Multiset of orbit cardinalities for the action of `G ≤ Equiv.Perm (Fin 12)` on the `66`-element
set `Set.powersetCard (Fin 12) 2` of `2`-element subsets of `Fin 12`. -/
noncomputable def twoSetOrbitSizes12 (G : Subgroup (Perm (Fin 12))) : Multiset ℕ :=
  (Fintype.ofFinite (MulAction.orbitRel.Quotient G (Set.powersetCard (Fin 12) 2))).elems.val.map
    fun ω ↦ Nat.card ω.orbit

/-- Unfolding formula for `twoSetOrbitSizes12`. -/
theorem twoSetOrbitSizes12_def (G : Subgroup (Perm (Fin 12))) :
    twoSetOrbitSizes12 G =
      (Fintype.ofFinite
        (MulAction.orbitRel.Quotient G (Set.powersetCard (Fin 12) 2))).elems.val.map
        fun ω ↦ Nat.card ω.orbit := by rfl

private theorem pair12_smul_eq_iff (σ : Perm (Fin 12)) {x₁ x₂ y₁ y₂ : Fin 12}
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    σ • (⟨{x₁, x₂}, Finset.card_pair hx⟩ : Set.powersetCard (Fin 12) 2) =
        ⟨{y₁, y₂}, Finset.card_pair hy⟩ ↔
      (σ x₁ = y₁ ∧ σ x₂ = y₂) ∨ (σ x₁ = y₂ ∧ σ x₂ = y₁) := by
  rw [Subtype.ext_iff, Set.powersetCard.coe_smul]
  have himg : σ • ({x₁, x₂} : Finset (Fin 12)) = {σ x₁, σ x₂} := by
    ext z; simp [Finset.mem_smul_finset, Perm.smul_def, eq_comm]
  rw [himg]; change ({σ x₁, σ x₂} : Finset (Fin 12)) = {y₁, y₂} ↔ _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : σ x₁ ∈ ({y₁, y₂} : Finset (Fin 12)) := by rw [← h]; simp
    have h2 : σ x₂ ∈ ({y₁, y₂} : Finset (Fin 12)) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) (σ.injective.ne hx)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) (σ.injective.ne hx)
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Finset.pair_comm (σ x₁) (σ x₂)
private def pairHit12 (p : W12Coord) (x₁ x₂ y₁ y₂ : Fin 12) : Prop :=
  let σ := wreathPerm12 p.1 p.2.1 p.2.2.1 p.2.2.2
  (σ x₁ = y₁ ∧ σ x₂ = y₂) ∨ (σ x₁ = y₂ ∧ σ x₂ = y₁)
private instance instDecidablePairHit12 (p : W12Coord) (x₁ x₂ y₁ y₂ : Fin 12) :
    Decidable (pairHit12 p x₁ x₂ y₁ y₂) := by unfold pairHit12; infer_instance
private theorem twoSetOrbitSizes12_eq_of_reps
    {P : Bool → Bool → ZMod 6 → ZMod 6 → Prop} {h1 hm hi}
    [DecidablePred fun p : W12Coord ↦ P p.1 p.2.1 p.2.2.1 p.2.2.2]
    (hG : Nat.card (wreathSubgroup12 P h1 hm hi) = 24)
    {k : ℕ} (a b : Fin k → Fin 12) (hab : ∀ i, a i ≠ b i) (stabSz orbSz : Fin k → ℕ)
    (hstab : ∀ i : Fin k, (Finset.univ.filter fun p : W12Coord ↦
      P p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ pairHit12 p (a i) (b i) (a i) (b i)).card = stabSz i)
    (hmul : ∀ i : Fin k, orbSz i * stabSz i = 24 ∧ 0 < stabSz i)
    (hdisj : ∀ i j : Fin k, i < j → (Finset.univ.filter fun p : W12Coord ↦
      P p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ pairHit12 p (a j) (b j) (a i) (b i)).card = 0)
    (hsum : ∑ i : Fin k, orbSz i = 66) :
    twoSetOrbitSizes12 (wreathSubgroup12 P h1 hm hi) =
      (Finset.univ : Finset (Fin k)).val.map orbSz := by
  classical
  let G := wreathSubgroup12 P h1 hm hi; let X := Set.powersetCard (Fin 12) 2
  let Q := MulAction.orbitRel.Quotient G X
  let rep : Fin k → X := fun i ↦ ⟨{a i, b i}, Finset.card_pair (hab i)⟩
  let φ : Fin k → Q := fun i ↦ Quotient.mk'' (rep i)
  have hsmul : ∀ (g : G) (s : X), g • s = (g : Perm (Fin 12)) • s := Subgroup.smul_def
  have horb_card : ∀ i : Fin k, Nat.card (φ i).orbit = orbSz i := fun i ↦ by
    rw [MulAction.orbitRel.Quotient.orbit_mk]
    have hst : Nat.card (MulAction.stabilizer G (rep i)) = stabSz i := by
      rw [← hstab i]
      exact subtypeCardW12 P (· ∈ MulAction.stabilizer G (rep i)) _ fun p ↦ by
        rw [MulAction.mem_stabilizer_iff, hsmul, wreathSubgroup12Equiv_apply,
          pair12_smul_eq_iff _ (hab i) (hab i)]; rfl
    let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite (MulAction.orbit G (rep i))
    let _ := Fintype.ofFinite (MulAction.stabilizer G (rep i))
    have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G (rep i)
    simp only [← Nat.card_eq_fintype_card, hst] at hos
    exact Nat.mul_right_cancel (hmul i).2 (hos.trans (hG.trans (hmul i).1.symm))
  have hinj : Function.Injective φ := by
    have hlt : ∀ i j : Fin k, i < j → φ i ≠ φ j := fun i j hij heq ↦ by
      have hmem : rep i ∈ MulAction.orbit G (rep j) := by
        rw [← MulAction.orbitRel.Quotient.orbit_mk]; change rep i ∈ (φ j).orbit
        rw [← heq, MulAction.orbitRel.Quotient.mem_orbit]
      obtain ⟨g, hg⟩ := hmem; obtain ⟨p, rfl⟩ := (wreathSubgroup12Equiv P).surjective g
      dsimp only at hg
      rw [hsmul, wreathSubgroup12Equiv_apply, pair12_smul_eq_iff _ (hab j) (hab i)] at hg
      exact Finset.eq_empty_iff_forall_notMem.mp (Finset.card_eq_zero.mp (hdisj i j hij)) p.1
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2, hg⟩)
    intro i j heq; by_contra hne
    exact (lt_or_gt_of_ne hne).elim (hlt i j · heq) (hlt j i · heq.symm)
  let instQ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype X := Fintype.ofFinite X
  let _ : ∀ ω : Q, Fintype ω.orbit := fun ω ↦ Fintype.ofFinite ω.orbit
  have htot : ∑ ω : Q, Nat.card ω.orbit = 66 := by
    have hX : Nat.card X = 66 := by
      rw [Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
    let eqvSig : (Σ ω : Q, ω.orbit) ≃ X :=
      (Equiv.sigmaCongrRight fun _ ↦
        Equiv.subtypeEquivRight fun _ ↦ MulAction.orbitRel.Quotient.mem_orbit).trans
        (Equiv.sigmaFiberEquiv Quotient.mk'')
    rw [← hX, ← Nat.card_congr eqvSig, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Nat.card_eq_fintype_card]
  have hpos : ∀ ω : Q, 0 < Nat.card ω.orbit := fun ω ↦ by
    have : Nonempty ω.orbit :=
      ⟨⟨ω.out, MulAction.orbitRel.Quotient.mem_orbit.mpr (Quotient.out_eq' ω)⟩⟩
    exact Nat.card_pos
  have hsurj : Function.Surjective φ := fun ω ↦ by
    by_contra hnot
    have hlt := Finset.sum_lt_sum_of_subset (s := Finset.image φ Finset.univ)
      (f := fun q : Q ↦ Nat.card q.orbit) (Finset.subset_univ _) (Finset.mem_univ ω)
      (by simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact hnot) (hpos ω)
      (fun _ _ _ ↦ Nat.zero_le _)
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h), htot] at hlt
    simp only [horb_card, hsum, lt_self_iff_false] at hlt
  let eqv : Fin k ≃ Q := Equiv.ofBijective φ ⟨hinj, hsurj⟩
  have helms : instQ.elems = Finset.univ.map eqv.toEmbedding := by
    ext ω; exact ⟨fun _ ↦ Finset.mem_map.mpr ⟨eqv.symm ω, Finset.mem_univ _,
      eqv.apply_symm_apply ω⟩, fun _ ↦ @Finset.mem_univ Q instQ ω⟩
  rw [twoSetOrbitSizes12_def, show Fintype.ofFinite Q = instQ from Subsingleton.elim _ _, helms,
    Finset.map_val, Multiset.map_map]
  exact congrArg (Multiset.map · Finset.univ.val) (funext horb_card)

/-- The `24`-element subgroup `group12T12` partitions `Set.powersetCard (Fin 12) 2` into `6` orbits
of sizes `{6, 12, 12, 12, 12, 12}`. -/
theorem twoSetOrbitSizes12_group12T12 :
    twoSetOrbitSizes12 group12T12 = {6, 12, 12, 12, 12, 12} := by
  have h24 := natCard_group12T12; rw [group12T12, mkW12Sub] at h24 ⊢
  exact (twoSetOrbitSizes12_eq_of_reps h24 ![0, 0, 0, 0, 0, 0] ![3, 1, 2, 6, 7, 10]
    (by intro i; fin_cases i <;> decide) ![4, 2, 2, 2, 2, 2] ![6, 12, 12, 12, 12, 12]
    (by intro i; fin_cases i <;> decide) (by decide)
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> decide)
    (by decide)).trans (by decide)

/-- The `24`-element subgroup `group12T13` partitions `Set.powersetCard (Fin 12) 2` into `5` orbits
of sizes `{6, 12, 12, 12, 24}`. -/
theorem twoSetOrbitSizes12_group12T13 :
    twoSetOrbitSizes12 group12T13 = {6, 12, 12, 12, 24} := by
  have h24 := natCard_group12T13; rw [group12T13, mkW12Sub] at h24 ⊢
  exact (twoSetOrbitSizes12_eq_of_reps h24 ![0, 0, 0, 0, 0] ![3, 1, 2, 6, 7]
    (by intro i; fin_cases i <;> decide) ![4, 2, 2, 2, 1] ![6, 12, 12, 12, 24]
    (by intro i; fin_cases i <;> decide) (by decide)
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> decide)
    (by decide)).trans (by decide)

end Papers.arxiv_2410_00870

end
