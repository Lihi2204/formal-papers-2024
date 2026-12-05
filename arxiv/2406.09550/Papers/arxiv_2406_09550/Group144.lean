module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew C. Brady, "New Strongly Regular
   Graphs Found via Local Search for Partial Difference Sets", arXiv:2406.09550 (v2),
   https://arxiv.org/abs/2406.09550 (DOI: https://doi.org/10.37236/13296). Dedicated to the
   public domain (2024) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Tactic.Ring

/-!
# Canonical Order-144 Semidirect Product Groups

This module defines and separates the two nonabelian order-`144` groups used in Andrew C. Brady,
*New Strongly Regular Graphs Found via Local Search for Partial Difference Sets*
(`arXiv:2406.09550v2`), under standard Lean axioms:

1. **`SmallGroup144SixtyEight` (`SmallGrp(144, 68)`)**:
   Realized as `((C_4 × C_4) ⋊ C_3) × C_3` via
   `Multiplicative (ZMod 4 × ZMod 4) ⋊[phi144SixtyEight] Multiplicative (ZMod 3 × ZMod 3)`,
   where the first `ZMod 3` coordinate acts by the order-`3` automorphism `step68Aut` induced by
   `(x, y) ↦ (y - x, -x)` and the second coordinate acts trivially.
2. **`SmallGroup144OneTwentySix` (`SmallGrp(144, 126)`)**:
   Realized as `(A_4 × C_3) ⋊ C_4` via
   `SmallGroup144Base36 ⋊[beta144OneTwentySix] Multiplicative (ZMod 4)`, where
   `SmallGroup144Base36` is `Multiplicative (ZMod 2 × ZMod 2) ⋊[alpha144OneTwentySix]
   Multiplicative (ZMod 3 × ZMod 3)` and odd residues in `ZMod 4` act via `invBetaAut`.
3. **Basic invariants and pairwise non-isomorphism**:
   Establishes exact cardinalities `144` (`card_smallGroup144SixtyEight`,
   `card_smallGroup144OneTwentySix`), non-commutativity (`exists_mul_ne_smallGroup144SixtyEight`,
   `exists_mul_ne_smallGroup144OneTwentySix`), and pairwise non-isomorphism
   (`isEmpty_mulEquiv_smallGroup144`).

## Main declarations

- `step68`, `step68_def`, `step68Aut`, `phi144SixtyEight`, `SmallGroup144SixtyEight`,
  `instFintypeSmallGroup144SixtyEight`.
- `stepAlpha`, `stepAlpha_def`, `stepAlphaAut`, `alpha144OneTwentySix`, `SmallGroup144Base36`,
  `instFintypeSmallGroup144Base36`, `invBetaAut`, `beta144OneTwentySix`,
  `SmallGroup144OneTwentySix`, `instFintypeSmallGroup144OneTwentySix`.
- `card_smallGroup144SixtyEight`, `card_smallGroup144OneTwentySix`,
  `exists_mul_ne_smallGroup144SixtyEight`, `exists_mul_ne_smallGroup144OneTwentySix`,
  `isEmpty_mulEquiv_smallGroup144`.

## Source correspondence

- `SRG_paper_tex.tex` (`arXiv:2406.09550v2`):
  - Section `\label{newPDSsec}` (line 131, nonabelian groups of order `144`) and Table
    `\label{newSRG}` (lines 161–162, `SmallGrp(144, 68)` and `SmallGrp(144, 126)` rows):
    `SmallGroup144SixtyEight`, `SmallGroup144OneTwentySix`, `card_smallGroup144SixtyEight`,
    `card_smallGroup144OneTwentySix`, `exists_mul_ne_smallGroup144SixtyEight`,
    `exists_mul_ne_smallGroup144OneTwentySix`, `isEmpty_mulEquiv_smallGroup144`.
-/

@[expose] public section

namespace Papers.arxiv_2406_09550

private lemma pow_mod_eq_of_pow_eq_one {M : Type*} [Monoid M] {g : M} {m : ℕ}
    (hg : g ^ m = 1) (n : ℕ) : g ^ (n % m) = g ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n m]
  rw [pow_add, pow_mul, hg, one_pow, one_mul]

/-- Order-`3` additive endomorphism `(x, y) ↦ (y - x, -x)` of `ZMod 4 × ZMod 4`. -/
def step68 (p : ZMod 4 × ZMod 4) : ZMod 4 × ZMod 4 :=
  (p.2 - p.1, -p.1)

lemma step68_def (p : ZMod 4 × ZMod 4) : step68 p = (p.2 - p.1, -p.1) := rfl

private lemma step68_iter3 (p : ZMod 4 × ZMod 4) : step68 (step68 (step68 p)) = p := by
  ext <;> simp [step68]; ring

/-- Order-`3` multiplicative automorphism of `Multiplicative (ZMod 4 × ZMod 4)` induced by
`step68`. -/
def step68Aut : MulAut (Multiplicative (ZMod 4 × ZMod 4)) where
  toFun x := Multiplicative.ofAdd (step68 (Multiplicative.toAdd x))
  invFun x := Multiplicative.ofAdd (step68 (step68 (Multiplicative.toAdd x)))
  left_inv x := by exact Multiplicative.toAdd.injective (step68_iter3 (Multiplicative.toAdd x))
  right_inv x := by exact Multiplicative.toAdd.injective (step68_iter3 (Multiplicative.toAdd x))
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    ext <;> simp [step68] <;> ring

@[simp, grind =]
lemma step68Aut_apply (x : Multiplicative (ZMod 4 × ZMod 4)) :
    step68Aut x = Multiplicative.ofAdd (step68 (Multiplicative.toAdd x)) := rfl

private lemma step68Aut_pow_three : step68Aut ^ 3 = 1 := by
  apply MulEquiv.ext
  intro x
  apply Multiplicative.toAdd.injective
  change step68 (step68 (step68 (Multiplicative.toAdd x))) = Multiplicative.toAdd x
  exact step68_iter3 (Multiplicative.toAdd x)

/-- Semidirect action of `Multiplicative (ZMod 3 × ZMod 3)` on
`Multiplicative (ZMod 4 × ZMod 4)` iterating `step68Aut` by the first `ZMod 3` coordinate
while the second coordinate acts trivially. -/
def phi144SixtyEight :
    Multiplicative (ZMod 3 × ZMod 3) →* MulAut (Multiplicative (ZMod 4 × ZMod 4)) where
  toFun q := step68Aut ^ (Multiplicative.toAdd q).1.val
  map_one' := rfl
  map_mul' q₁ q₂ := by
    rw [toAdd_mul, Prod.fst_add, ZMod.val_add,
      pow_mod_eq_of_pow_eq_one step68Aut_pow_three, pow_add]

@[simp, grind =]
lemma phi144SixtyEight_apply (q : Multiplicative (ZMod 3 × ZMod 3)) :
    phi144SixtyEight q = step68Aut ^ (Multiplicative.toAdd q).1.val := rfl

/-- Canonical semidirect product group modeling `SmallGrp(144, 68)`, isomorphic to
`((C_4 × C_4) ⋊ C_3) × C_3`. -/
abbrev SmallGroup144SixtyEight : Type :=
  Multiplicative (ZMod 4 × ZMod 4) ⋊[phi144SixtyEight] Multiplicative (ZMod 3 × ZMod 3)

/-- Computable `Fintype` instance on `SmallGroup144SixtyEight`. -/
instance instFintypeSmallGroup144SixtyEight : Fintype SmallGroup144SixtyEight :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

private lemma zmod2_add_self : ∀ x : ZMod 2, x + x = 0 := by
  decide

/-- Order-`3` additive endomorphism `(x, y) ↦ (x + y, x)` of `ZMod 2 × ZMod 2`. -/
def stepAlpha (p : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (p.1 + p.2, p.1)

lemma stepAlpha_def (p : ZMod 2 × ZMod 2) : stepAlpha p = (p.1 + p.2, p.1) := rfl

private lemma stepAlpha_iter3 (p : ZMod 2 × ZMod 2) :
    stepAlpha (stepAlpha (stepAlpha p)) = p := by
  rcases p with ⟨x, y⟩
  ext
  · dsimp [stepAlpha]
    calc
      x + y + x + (x + y) = (x + x) + (y + y) + x := by ring
      _ = x := by rw [zmod2_add_self, zmod2_add_self]; ring
  · dsimp [stepAlpha]
    calc
      x + y + x = (x + x) + y := by ring
      _ = y := by rw [zmod2_add_self, zero_add]

/-- Order-`3` multiplicative automorphism of `Multiplicative (ZMod 2 × ZMod 2)` induced by
`stepAlpha`. -/
def stepAlphaAut : MulAut (Multiplicative (ZMod 2 × ZMod 2)) where
  toFun x := Multiplicative.ofAdd (stepAlpha (Multiplicative.toAdd x))
  invFun x := Multiplicative.ofAdd (stepAlpha (stepAlpha (Multiplicative.toAdd x)))
  left_inv x := by exact Multiplicative.toAdd.injective (stepAlpha_iter3 (Multiplicative.toAdd x))
  right_inv x := by
    exact Multiplicative.toAdd.injective (stepAlpha_iter3 (Multiplicative.toAdd x))
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    ext <;> simp [stepAlpha]; ring

@[simp, grind =]
lemma stepAlphaAut_apply (x : Multiplicative (ZMod 2 × ZMod 2)) :
    stepAlphaAut x = Multiplicative.ofAdd (stepAlpha (Multiplicative.toAdd x)) := rfl

private lemma stepAlphaAut_pow_three : stepAlphaAut ^ 3 = 1 := by
  apply MulEquiv.ext
  intro x
  apply Multiplicative.toAdd.injective
  change stepAlpha (stepAlpha (stepAlpha (Multiplicative.toAdd x))) = Multiplicative.toAdd x
  exact stepAlpha_iter3 (Multiplicative.toAdd x)

/-- Semidirect action of `Multiplicative (ZMod 3 × ZMod 3)` on
`Multiplicative (ZMod 2 × ZMod 2)` iterating `stepAlphaAut` by the first `ZMod 3` coordinate
while the second acts trivially. -/
def alpha144OneTwentySix :
    Multiplicative (ZMod 3 × ZMod 3) →* MulAut (Multiplicative (ZMod 2 × ZMod 2)) where
  toFun q := stepAlphaAut ^ (Multiplicative.toAdd q).1.val
  map_one' := rfl
  map_mul' q₁ q₂ := by
    rw [toAdd_mul, Prod.fst_add, ZMod.val_add,
      pow_mod_eq_of_pow_eq_one stepAlphaAut_pow_three, pow_add]

@[simp, grind =]
lemma alpha144OneTwentySix_apply (q : Multiplicative (ZMod 3 × ZMod 3)) :
    alpha144OneTwentySix q = stepAlphaAut ^ (Multiplicative.toAdd q).1.val := rfl

/-- Normal subgroup of order `36` isomorphic to `A_4 × C_3` inside
`SmallGroup144OneTwentySix`. -/
abbrev SmallGroup144Base36 : Type :=
  Multiplicative (ZMod 2 × ZMod 2) ⋊[alpha144OneTwentySix] Multiplicative (ZMod 3 × ZMod 3)

/-- Computable `Fintype` instance on `SmallGroup144Base36`. -/
instance instFintypeSmallGroup144Base36 : Fintype SmallGroup144Base36 :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

private lemma swap_alpha144OneTwentySix (q : Multiplicative (ZMod 3 × ZMod 3))
    (p : Multiplicative (ZMod 2 × ZMod 2)) :
    Multiplicative.ofAdd (Multiplicative.toAdd (alpha144OneTwentySix q p)).swap =
      alpha144OneTwentySix q⁻¹ (Multiplicative.ofAdd (Multiplicative.toAdd p).swap) := by
  have h12 : ∀ a : ZMod 3, ∀ x y : ZMod 2,
      Multiplicative.ofAdd
          (Multiplicative.toAdd ((stepAlphaAut ^ a.val) (Multiplicative.ofAdd (x, y)))).swap =
        (stepAlphaAut ^ (-a).val) (Multiplicative.ofAdd (y, x)) := by
    decide
  exact h12 (Multiplicative.toAdd q).1 (Multiplicative.toAdd p).1 (Multiplicative.toAdd p).2

/-- Involutive automorphism of `SmallGroup144Base36` swapping `ZMod 2 × ZMod 2` coordinates
and inverting `ZMod 3 × ZMod 3`. -/
def invBetaAut : MulAut SmallGroup144Base36 where
  toFun h := ⟨Multiplicative.ofAdd (Multiplicative.toAdd h.left).swap, h.right⁻¹⟩
  invFun h := ⟨Multiplicative.ofAdd (Multiplicative.toAdd h.left).swap, h.right⁻¹⟩
  left_inv h := by apply SemidirectProduct.ext <;> simp
  right_inv h := by apply SemidirectProduct.ext <;> simp
  map_mul' h₁ h₂ := by
    apply SemidirectProduct.ext
    · dsimp only [SemidirectProduct.mul_left]
      calc
        Multiplicative.ofAdd
            (Multiplicative.toAdd (h₁.left * alpha144OneTwentySix h₁.right h₂.left)).swap
          = Multiplicative.ofAdd (Multiplicative.toAdd h₁.left).swap *
              Multiplicative.ofAdd
                (Multiplicative.toAdd (alpha144OneTwentySix h₁.right h₂.left)).swap := by
              apply Multiplicative.toAdd.injective; ext <;> simp
        _ = Multiplicative.ofAdd (Multiplicative.toAdd h₁.left).swap *
              alpha144OneTwentySix h₁.right⁻¹
                (Multiplicative.ofAdd (Multiplicative.toAdd h₂.left).swap) := by
              rw [swap_alpha144OneTwentySix]
    · exact mul_inv h₁.right h₂.right

@[simp, grind =]
lemma invBetaAut_apply (h : SmallGroup144Base36) :
    invBetaAut h = ⟨Multiplicative.ofAdd (Multiplicative.toAdd h.left).swap, h.right⁻¹⟩ := rfl

private lemma invBetaAut_sq : invBetaAut ^ 2 = 1 := by
  apply MulEquiv.ext
  intro h
  apply SemidirectProduct.ext <;> simp [sq]

/-- Semidirect action of `Multiplicative (ZMod 4)` on `SmallGroup144Base36`, acting trivially
on even residues modulo `2` and by `invBetaAut` on odd residues modulo `2`. -/
def beta144OneTwentySix : Multiplicative (ZMod 4) →* MulAut SmallGroup144Base36 where
  toFun t := invBetaAut ^ ((Multiplicative.toAdd t).val % 2)
  map_one' := rfl
  map_mul' t₁ t₂ := by
    have hmod : (Multiplicative.toAdd (t₁ * t₂)).val % 2 =
        ((Multiplicative.toAdd t₁).val % 2 + (Multiplicative.toAdd t₂).val % 2) % 2 := by
      rw [toAdd_mul, ZMod.val_add]
      omega
    rw [hmod, pow_mod_eq_of_pow_eq_one invBetaAut_sq, pow_add]

@[simp, grind =]
lemma beta144OneTwentySix_apply (t : Multiplicative (ZMod 4)) :
    beta144OneTwentySix t = invBetaAut ^ ((Multiplicative.toAdd t).val % 2) := rfl

/-- Canonical semidirect product group modeling `SmallGrp(144, 126)`, isomorphic to
`(A_4 × C_3) ⋊ C_4`. -/
abbrev SmallGroup144OneTwentySix : Type :=
  SmallGroup144Base36 ⋊[beta144OneTwentySix] Multiplicative (ZMod 4)

/-- Computable `Fintype` instance on `SmallGroup144OneTwentySix`. -/
instance instFintypeSmallGroup144OneTwentySix : Fintype SmallGroup144OneTwentySix :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- The group `SmallGroup144SixtyEight` has cardinality `144`. -/
theorem card_smallGroup144SixtyEight : Fintype.card SmallGroup144SixtyEight = 144 := by
  rw [Fintype.card_congr SemidirectProduct.equivProd, Fintype.card_prod,
    Fintype.card_multiplicative, Fintype.card_multiplicative, Fintype.card_prod,
    Fintype.card_prod, ZMod.card, ZMod.card]

/-- The group `SmallGroup144OneTwentySix` has cardinality `144`. -/
theorem card_smallGroup144OneTwentySix : Fintype.card SmallGroup144OneTwentySix = 144 := by
  rw [Fintype.card_congr SemidirectProduct.equivProd, Fintype.card_prod,
    Fintype.card_congr SemidirectProduct.equivProd, Fintype.card_prod,
    Fintype.card_multiplicative, Fintype.card_multiplicative, Fintype.card_multiplicative,
    Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]

/-- The group `SmallGroup144SixtyEight` is nonabelian. -/
theorem exists_mul_ne_smallGroup144SixtyEight :
    ∃ g h : SmallGroup144SixtyEight, g * h ≠ h * g :=
  ⟨SemidirectProduct.inr (Multiplicative.ofAdd (1, 0)),
    SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)), by decide⟩

/-- The group `SmallGroup144OneTwentySix` is nonabelian. -/
theorem exists_mul_ne_smallGroup144OneTwentySix :
    ∃ g h : SmallGroup144OneTwentySix, g * h ≠ h * g :=
  ⟨SemidirectProduct.inr (Multiplicative.ofAdd 1),
    SemidirectProduct.inl ⟨1, Multiplicative.ofAdd (1, 0)⟩, by decide⟩

/-- The groups `SmallGroup144SixtyEight` and `SmallGroup144OneTwentySix` are not isomorphic:
`SmallGroup144SixtyEight` has a nontrivial central element of order `3`, whereas every central
element of `SmallGroup144OneTwentySix` satisfying `w ^ 3 = 1` is trivial. -/
theorem isEmpty_mulEquiv_smallGroup144 :
    IsEmpty (SmallGroup144SixtyEight ≃* SmallGroup144OneTwentySix) := by
  refine ⟨fun e ↦ ?_⟩
  let z : SmallGroup144SixtyEight := SemidirectProduct.inr (Multiplicative.ofAdd (0, 1))
  have hz_ne : z ≠ 1 := by decide
  have hz_pow : z ^ 3 = 1 := by decide
  have hz_comm : ∀ g : SmallGroup144SixtyEight, z * g = g * z := by
    intro g
    apply SemidirectProduct.ext
    · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left,
        SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_mul, map_one, mul_one,
        phi144SixtyEight_apply]
      change (step68Aut ^ (0 : ZMod 3).val) g.left = g.left
      rw [ZMod.val_zero, pow_zero, MulAut.one_apply]
    · exact mul_comm _ _
  let w : SmallGroup144OneTwentySix := e z
  have hw_ne : w ≠ 1 := by
    intro hw1
    exact hz_ne (e.injective (hw1.trans (map_one e).symm))
  have hw_pow : w ^ 3 = 1 := by rw [← map_pow, hz_pow, map_one]
  have hw_comm : ∀ u : SmallGroup144OneTwentySix, w * u = u * w := fun u ↦ by
    rw [← e.apply_symm_apply u, ← map_mul, ← map_mul, hz_comm]
  have ht_pow : w.right ^ 3 = 1 := by
    rw [← SemidirectProduct.rightHom_eq_right, ← map_pow, hw_pow, map_one]
  have ht1 : w.right = 1 := by
    have h4 : ∀ t : Multiplicative (ZMod 4), t ^ 3 = 1 → t = 1 := by decide
    exact h4 w.right ht_pow
  have hcomm_inr := congrArg SemidirectProduct.left
    (hw_comm (SemidirectProduct.inr (Multiplicative.ofAdd 1)))
  simp only [SemidirectProduct.mul_left, ht1, map_one, SemidirectProduct.left_inr, mul_one,
    SemidirectProduct.right_inr, one_mul] at hcomm_inr
  have hq_inv : w.left.right = w.left.right⁻¹ := by
    have hr := congrArg SemidirectProduct.right hcomm_inr
    rw [beta144OneTwentySix_apply] at hr
    change w.left.right = ((invBetaAut ^ ((1 : ZMod 4).val % 2)) w.left).right at hr
    rwa [show (1 : ZMod 4).val % 2 = 1 from rfl, pow_one, invBetaAut_apply] at hr
  have hq1 : w.left.right = 1 := by
    have h9 : ∀ q : Multiplicative (ZMod 3 × ZMod 3), q = q⁻¹ → q = 1 := by decide
    exact h9 w.left.right hq_inv
  have hp_sq : w.left.left ^ 2 = 1 := by
    have h4 : ∀ p : Multiplicative (ZMod 2 × ZMod 2), p ^ 2 = 1 := by decide
    exact h4 w.left.left
  have hw_eq : w = SemidirectProduct.inl (SemidirectProduct.inl w.left.left) := by
    apply SemidirectProduct.ext
    · apply SemidirectProduct.ext
      · rfl
      · exact hq1
    · exact ht1
  have hw_sq : w ^ 2 = 1 := by
    rw [hw_eq, ← map_pow, ← map_pow, hp_sq, map_one, map_one]
  have hw1 : w = 1 := by
    calc
      w = w ^ 2 * w := by rw [hw_sq, one_mul]
      _ = w ^ 3 := (pow_succ w 2).symm
      _ = 1 := hw_pow
  exact hw_ne hw1

end Papers.arxiv_2406_09550

end
