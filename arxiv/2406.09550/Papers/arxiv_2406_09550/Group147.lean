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

/-!
# Canonical Order-147 Semidirect Product Groups

This module defines and separates the two nonabelian order-`147` groups used in Andrew C. Brady,
*New Strongly Regular Graphs Found via Local Search for Partial Difference Sets*
(`arXiv:2406.09550v2`), under standard Lean axioms:

1. **Canonical semidirect product models `SmallGroup147Three` and `SmallGroup147Four`**:
   Both groups are realized as semidirect products
   `Multiplicative (ZMod 7 × ZMod 7) ⋊[φ] Multiplicative (ZMod 3)`:
   - `phi147Three` and `SmallGroup147Three` (`SmallGrp(147, 3)`): `a ∈ ZMod 3` fixes the first
     `ZMod 7` coordinate and multiplies the second by `4 ^ a.val`.
   - `phi147Four` and `SmallGroup147Four` (`SmallGrp(147, 4)`): `a ∈ ZMod 3` multiplies both
     `ZMod 7` coordinates by `4 ^ a.val`.
2. **Basic invariants and pairwise non-isomorphism**:
   Establishes exact cardinalities `147` (`card_smallGroup147Three`, `card_smallGroup147Four`),
   non-commutativity (`exists_mul_ne_smallGroup147Three`, `exists_mul_ne_smallGroup147Four`),
   nontrivial vs. trivial center (`exists_ne_one_forall_mul_comm_smallGroup147Three`,
   `eq_one_of_forall_mul_comm_smallGroup147Four`), and pairwise non-isomorphism
   (`isEmpty_mulEquiv_smallGroup147`).

## Main declarations

- `phi147Three`, `phi147Three_def`, `phi147Three_ofAdd_apply`, `SmallGroup147Three`,
  `instFintypeSmallGroup147Three`.
- `phi147Four`, `phi147Four_def`, `phi147Four_ofAdd_apply`, `SmallGroup147Four`,
  `instFintypeSmallGroup147Four`.
- `card_smallGroup147Three`, `card_smallGroup147Four`, `exists_mul_ne_smallGroup147Three`,
  `exists_mul_ne_smallGroup147Four`, `exists_ne_one_forall_mul_comm_smallGroup147Three`,
  `eq_one_of_forall_mul_comm_smallGroup147Four`, `isEmpty_mulEquiv_smallGroup147`.

## Source correspondence

- `SRG_paper_tex.tex` (`arXiv:2406.09550v2`):
  - Section `\label{newPDSsec}` (lines 129–131, nonabelian groups of order `147`) and Table
    `\label{newSRG}` (lines 164–165, `SmallGrp(147, 3)` and `SmallGrp(147, 4)` rows):
    `SmallGroup147Three`, `SmallGroup147Four`, `card_smallGroup147Three`,
    `card_smallGroup147Four`, `exists_mul_ne_smallGroup147Three`,
    `exists_mul_ne_smallGroup147Four`, `exists_ne_one_forall_mul_comm_smallGroup147Three`,
    `eq_one_of_forall_mul_comm_smallGroup147Four`, `isEmpty_mulEquiv_smallGroup147`.
-/

public section

namespace Papers.arxiv_2406_09550

private lemma pow_four_zmod_seven_add :
    ∀ a b : ZMod 3,
      (4 : ZMod 7) ^ (a + b).val = (4 : ZMod 7) ^ a.val * (4 : ZMod 7) ^ b.val := by
  decide

private lemma pow_four_zmod_seven_neg_mul :
    ∀ a : ZMod 3, (4 : ZMod 7) ^ (-a).val * (4 : ZMod 7) ^ a.val = 1 := by
  decide

private lemma eq_zero_of_eq_four_mul_zmod_seven : ∀ b : ZMod 7, b = 4 * b → b = 0 := by
  decide

private lemma eq_zero_of_pow_four_eq_one_zmod_three :
    ∀ a : ZMod 3, (4 : ZMod 7) ^ a.val = 1 → a = 0 := by
  decide

/-- Twisting action `Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7 × ZMod 7))` for
`SmallGroup147Three`, sending `Multiplicative.ofAdd a` to `(b, c) ↦ (b, 4 ^ a.val * c)`. -/
@[expose] def phi147Three :
    Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7 × ZMod 7)) where
  toFun g :=
    { toFun := fun x ↦
        Multiplicative.ofAdd ((Multiplicative.toAdd x).1,
          (4 : ZMod 7) ^ (Multiplicative.toAdd g).val * (Multiplicative.toAdd x).2)
      invFun := fun x ↦
        Multiplicative.ofAdd ((Multiplicative.toAdd x).1,
          (4 : ZMod 7) ^ (-Multiplicative.toAdd g).val * (Multiplicative.toAdd x).2)
      left_inv := fun x ↦ by
        apply Multiplicative.toAdd.injective
        simp [← mul_assoc, pow_four_zmod_seven_neg_mul]
      right_inv := fun x ↦ by
        apply Multiplicative.toAdd.injective
        have hmul : (4 : ZMod 7) ^ (Multiplicative.toAdd g).val *
            (4 : ZMod 7) ^ (-Multiplicative.toAdd g).val = 1 := by
          rw [mul_comm, pow_four_zmod_seven_neg_mul]
        simp [← mul_assoc, hmul]
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        simp [toAdd_mul, mul_add] }
  map_one' := by
    refine MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective ?_
    simp
  map_mul' g₁ g₂ := by
    refine MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective ?_
    simp [toAdd_mul, pow_four_zmod_seven_add, mul_assoc]

lemma phi147Three_def (g : Multiplicative (ZMod 3)) (x : Multiplicative (ZMod 7 × ZMod 7)) :
    phi147Three g x =
      Multiplicative.ofAdd ((Multiplicative.toAdd x).1,
        (4 : ZMod 7) ^ (Multiplicative.toAdd g).val * (Multiplicative.toAdd x).2) := rfl

@[simp, grind =]
lemma phi147Three_ofAdd_apply (a : ZMod 3) (b c : ZMod 7) :
    phi147Three (Multiplicative.ofAdd a) (Multiplicative.ofAdd (b, c)) =
      Multiplicative.ofAdd (b, (4 : ZMod 7) ^ a.val * c) := rfl

/-- Canonical semidirect product realization `(ℤ/7ℤ × ℤ/7ℤ) ⋊ ℤ/3ℤ` of `SmallGrp(147, 3)`, in
which `a ∈ ZMod 3` fixes the first `ZMod 7` coordinate and scales the second by `4 ^ a.val`. -/
abbrev SmallGroup147Three : Type :=
  Multiplicative (ZMod 7 × ZMod 7) ⋊[phi147Three] Multiplicative (ZMod 3)

/-- Canonical `Fintype` instance on `SmallGroup147Three` transported along
`SemidirectProduct.equivProd`. -/
instance instFintypeSmallGroup147Three : Fintype SmallGroup147Three :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- Twisting action `Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7 × ZMod 7))` for
`SmallGroup147Four`, sending `Multiplicative.ofAdd a` to
`(b, c) ↦ (4 ^ a.val * b, 4 ^ a.val * c)`. -/
@[expose] def phi147Four :
    Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7 × ZMod 7)) where
  toFun g :=
    { toFun := fun x ↦
        Multiplicative.ofAdd ((4 : ZMod 7) ^ (Multiplicative.toAdd g).val *
            (Multiplicative.toAdd x).1,
          (4 : ZMod 7) ^ (Multiplicative.toAdd g).val * (Multiplicative.toAdd x).2)
      invFun := fun x ↦
        Multiplicative.ofAdd ((4 : ZMod 7) ^ (-Multiplicative.toAdd g).val *
            (Multiplicative.toAdd x).1,
          (4 : ZMod 7) ^ (-Multiplicative.toAdd g).val * (Multiplicative.toAdd x).2)
      left_inv := fun x ↦ by
        apply Multiplicative.toAdd.injective
        simp [← mul_assoc, pow_four_zmod_seven_neg_mul]
      right_inv := fun x ↦ by
        apply Multiplicative.toAdd.injective
        have hmul : (4 : ZMod 7) ^ (Multiplicative.toAdd g).val *
            (4 : ZMod 7) ^ (-Multiplicative.toAdd g).val = 1 := by
          rw [mul_comm, pow_four_zmod_seven_neg_mul]
        simp [← mul_assoc, hmul]
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        simp [toAdd_mul, mul_add] }
  map_one' := by
    refine MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective ?_
    simp
  map_mul' g₁ g₂ := by
    refine MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective ?_
    simp [toAdd_mul, pow_four_zmod_seven_add, mul_assoc]

lemma phi147Four_def (g : Multiplicative (ZMod 3)) (x : Multiplicative (ZMod 7 × ZMod 7)) :
    phi147Four g x =
      Multiplicative.ofAdd ((4 : ZMod 7) ^ (Multiplicative.toAdd g).val *
          (Multiplicative.toAdd x).1,
        (4 : ZMod 7) ^ (Multiplicative.toAdd g).val * (Multiplicative.toAdd x).2) := rfl

@[simp, grind =]
lemma phi147Four_ofAdd_apply (a : ZMod 3) (b c : ZMod 7) :
    phi147Four (Multiplicative.ofAdd a) (Multiplicative.ofAdd (b, c)) =
      Multiplicative.ofAdd ((4 : ZMod 7) ^ a.val * b, (4 : ZMod 7) ^ a.val * c) := rfl

/-- Canonical semidirect product realization `(ℤ/7ℤ × ℤ/7ℤ) ⋊ ℤ/3ℤ` of `SmallGrp(147, 4)`, in
which `a ∈ ZMod 3` scales both `ZMod 7` coordinates by `4 ^ a.val`. -/
abbrev SmallGroup147Four : Type :=
  Multiplicative (ZMod 7 × ZMod 7) ⋊[phi147Four] Multiplicative (ZMod 3)

/-- Canonical `Fintype` instance on `SmallGroup147Four` transported along
`SemidirectProduct.equivProd`. -/
instance instFintypeSmallGroup147Four : Fintype SmallGroup147Four :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- `SmallGroup147Three` has order `147`. -/
theorem card_smallGroup147Three : Fintype.card SmallGroup147Three = 147 := by
  rw [Fintype.card_congr SemidirectProduct.equivProd, Fintype.card_prod,
    Fintype.card_congr Multiplicative.toAdd, Fintype.card_congr Multiplicative.toAdd,
    Fintype.card_prod, ZMod.card, ZMod.card]

/-- `SmallGroup147Four` has order `147`. -/
theorem card_smallGroup147Four : Fintype.card SmallGroup147Four = 147 := by
  rw [Fintype.card_congr SemidirectProduct.equivProd, Fintype.card_prod,
    Fintype.card_congr Multiplicative.toAdd, Fintype.card_congr Multiplicative.toAdd,
    Fintype.card_prod, ZMod.card, ZMod.card]

/-- `SmallGroup147Three` is nonabelian. -/
theorem exists_mul_ne_smallGroup147Three : ∃ x y : SmallGroup147Three, x * y ≠ y * x := by
  refine ⟨SemidirectProduct.inr (Multiplicative.ofAdd 1),
    SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)), ?_⟩
  intro h
  have hleft := congrArg (fun g ↦ (Multiplicative.toAdd g.left).2) h
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, one_mul, map_one,
    mul_one, phi147Three_ofAdd_apply, toAdd_ofAdd] at hleft
  exact absurd hleft (by decide)

/-- `SmallGroup147Four` is nonabelian. -/
theorem exists_mul_ne_smallGroup147Four : ∃ x y : SmallGroup147Four, x * y ≠ y * x := by
  refine ⟨SemidirectProduct.inr (Multiplicative.ofAdd 1),
    SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)), ?_⟩
  intro h
  have hleft := congrArg (fun g ↦ (Multiplicative.toAdd g.left).1) h
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, one_mul, map_one,
    mul_one, phi147Four_ofAdd_apply, toAdd_ofAdd] at hleft
  exact absurd hleft (by decide)

/-- `SmallGroup147Three` contains a non-identity central element (namely `inl (1, 0)`). -/
theorem exists_ne_one_forall_mul_comm_smallGroup147Three :
    ∃ z : SmallGroup147Three, z ≠ 1 ∧ ∀ g : SmallGroup147Three, z * g = g * z := by
  refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)), ?_, fun g ↦ ?_⟩
  · intro h
    have h1 := congrArg (fun x ↦ (Multiplicative.toAdd x.left).1) h
    simp only [SemidirectProduct.left_inl, toAdd_ofAdd, SemidirectProduct.one_left, toAdd_one,
      Prod.fst_zero] at h1
    exact absurd h1 (by decide)
  · rcases g with ⟨n, q⟩
    let b : ZMod 7 := (Multiplicative.toAdd n).1
    let c : ZMod 7 := (Multiplicative.toAdd n).2
    have hn : n = Multiplicative.ofAdd (b, c) := by
      rw [Prod.mk.eta, ofAdd_toAdd]
    rw [hn]
    refine SemidirectProduct.ext ?_ ?_
    · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply, phi147Three_def, toAdd_ofAdd,
        mul_zero, ← ofAdd_add, ← ofAdd_add, Prod.mk_add_mk, Prod.mk_add_mk, zero_add, add_zero,
        add_comm]
    · simp

/-- Every central element of `SmallGroup147Four` is equal to `1`. -/
theorem eq_one_of_forall_mul_comm_smallGroup147Four {w : SmallGroup147Four}
    (hw : ∀ g : SmallGroup147Four, w * g = g * w) : w = 1 := by
  rcases w with ⟨n, q⟩
  let b : ZMod 7 := (Multiplicative.toAdd n).1
  let c : ZMod 7 := (Multiplicative.toAdd n).2
  let a : ZMod 3 := Multiplicative.toAdd q
  have hn : n = Multiplicative.ofAdd (b, c) := by
    rw [Prod.mk.eta, ofAdd_toAdd]
  have hq : q = Multiplicative.ofAdd a := (ofAdd_toAdd q).symm
  have hcomm_inr := congrArg (fun g ↦ Multiplicative.toAdd g.left)
    (hw (SemidirectProduct.inr (Multiplicative.ofAdd 1)))
  rw [hn, hq] at hcomm_inr
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    map_one, mul_one, one_mul, phi147Four_ofAdd_apply, toAdd_ofAdd] at hcomm_inr
  injection hcomm_inr with hb hc
  have hb0 : b = 0 := eq_zero_of_eq_four_mul_zmod_seven b hb
  have hc0 : c = 0 := eq_zero_of_eq_four_mul_zmod_seven c hc
  have hcomm_inl := congrArg (fun g ↦ (Multiplicative.toAdd g.left).1)
    (hw (SemidirectProduct.inl (Multiplicative.ofAdd (1, 0))))
  rw [hn, hq, hb0, hc0] at hcomm_inl
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    phi147Four_ofAdd_apply, map_one, MulAut.one_apply, ← ofAdd_add, toAdd_ofAdd, mul_one,
    Prod.mk_add_mk, zero_add, add_zero] at hcomm_inl
  have ha0 : a = 0 := eq_zero_of_pow_four_eq_one_zmod_three a hcomm_inl
  refine SemidirectProduct.ext ?_ ?_
  · rw [hn, hb0, hc0]
    rfl
  · rw [hq, ha0]
    rfl

/-- `SmallGroup147Three` and `SmallGroup147Four` are non-isomorphic groups. -/
theorem isEmpty_mulEquiv_smallGroup147 : IsEmpty (SmallGroup147Three ≃* SmallGroup147Four) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨z, hz_ne, hz_comm⟩ := exists_ne_one_forall_mul_comm_smallGroup147Three
  have hez_comm : ∀ g : SmallGroup147Four, e z * g = g * e z := by
    intro g
    calc
      e z * g = e z * e (e.symm g) := by rw [e.apply_symm_apply]
      _ = e (z * e.symm g) := (map_mul e z (e.symm g)).symm
      _ = e (e.symm g * z) := by rw [hz_comm]
      _ = e (e.symm g) * e z := map_mul e (e.symm g) z
      _ = g * e z := by rw [e.apply_symm_apply]
  have hez_one : e z = 1 := eq_one_of_forall_mul_comm_smallGroup147Four hez_comm
  exact hz_ne (e.injective (hez_one.trans (map_one e).symm))

end Papers.arxiv_2406_09550

end
