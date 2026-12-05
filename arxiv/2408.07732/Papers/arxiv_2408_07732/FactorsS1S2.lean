module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Müller, "A note about solvable and
   non-solvable finite groups of the same order type", arXiv:2408.07732 (v1),
   https://arxiv.org/abs/2408.07732v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.OrderType
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.Algebra.Field.ZMod

/-!
# Solvable Factors $S_1$ and $S_2$ of $G$ in Müller's Order-Type Counterexample

This module constructs the first two finite solvable building-block groups $S_1$ and $S_2$ in
$G = S_1 \times S_2 \times S_3$ of Peter Müller's counterexample (`arXiv:2408.07732v1`) to John G.
Thompson's order-type solvability question:

1. $S_1 = C_2^3 \rtimes (C_7 \rtimes C_3)$ (`SmallGroup(168, 43)`), realized as
   `TauCeti.AffineGroup (GaloisField 2 3) ⋊[s1Action] Multiplicative (ZMod 3)` under the order-$3$
   Frobenius automorphism $x \mapsto x^2$ of $\mathbb{F}_8$, of order $168$ and exact group
   exponent $42$.
2. $S_2 = C_7 \rtimes (C_3 \times (C_3 \rtimes Q_{16}))$ (`SmallGroup(1008, 289)`), realized as a
   semidirect product of `Multiplicative (ZMod 7)` by `Multiplicative (ZMod 3) × S2RightMid`
   (where `S2RightMid` is the sign-inversion semidirect product of `Multiplicative (ZMod 3)` by
   `QuaternionGroup 4` along `q16Parity`), of order $1008$ and exact group exponent $168$.

## Main declarations

- **Factor $S_1$**: `MullerOrderType.s1FrobRingEquiv`, `MullerOrderType.s1FrobAut`,
  `MullerOrderType.s1FrobAut_pow_three`, `MullerOrderType.s1Action`, `MullerOrderType.S1`,
  `MullerOrderType.instFiniteS1`, `MullerOrderType.s1_natCard`, `MullerOrderType.s1_isSolvable`,
  `MullerOrderType.s1_pow_42`, `MullerOrderType.s1_pow_168`, `MullerOrderType.tableExpS1`,
  `MullerOrderType.s1_exponentType`, `MullerOrderType.s1_exponentType_eq`,
  `MullerOrderType.s1_exponent`.
- **Factor $S_2$**: `MullerOrderType.q16Parity`, `MullerOrderType.S2RightMid`,
  `MullerOrderType.S2Right`, `MullerOrderType.s2ActHom`, `MullerOrderType.S2`,
  `MullerOrderType.instFiniteS2`, `MullerOrderType.s2_natCard`, `MullerOrderType.s2_isSolvable`,
  `MullerOrderType.s2_pow_168`, `MullerOrderType.tableExpS2`, `MullerOrderType.s2_exponentType`,
  `MullerOrderType.s2_exponentType_eq`, `MullerOrderType.s2_exponent`.

## Source correspondence

- `order_type.tex`:
  - Table 1 (lines 67–81), rows $S_1$ and $S_2$: `MullerOrderType.S1`, `MullerOrderType.s1_natCard`,
    `MullerOrderType.S2`, `MullerOrderType.s2_natCard`.
  - Section 2 (lines 100–136), solvability, exact exponents, universal exponent $168$, and exact
    values of $e_{S_1}(d)$ and $e_{S_2}(d)$ across divisors $d \mid 168$:
    `MullerOrderType.s1_isSolvable`, `MullerOrderType.s2_isSolvable`, `MullerOrderType.s1_pow_42`,
    `MullerOrderType.s1_pow_168`, `MullerOrderType.tableExpS1`, `MullerOrderType.s1_exponentType`,
    `MullerOrderType.s1_exponentType_eq`, `MullerOrderType.s1_exponent`,
    `MullerOrderType.s2_pow_168`, `MullerOrderType.tableExpS2`, `MullerOrderType.s2_exponentType`,
    `MullerOrderType.s2_exponentType_eq`, `MullerOrderType.s2_exponent`.

## Formalization Notes

None.
-/

public section

namespace MullerOrderType

/-! ### 1. Shared Counting and Affine-Extension Helpers -/

section Helpers

private lemma dvd_168_cases {d : ℕ} (hd : d ∣ 168) :
    d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 12 ∨
    d = 14 ∨ d = 21 ∨ d = 24 ∨ d = 28 ∨ d = 42 ∨ d = 56 ∨ d = 84 ∨ d = 168 := by
  have hmem : d ∈ ({1, 2, 3, 4, 6, 7, 8, 12, 14, 21, 24, 28, 42, 56, 84, 168} : Finset ℕ) := by
    have hdiv : d ∈ Nat.divisors 168 := Nat.mem_divisors.mpr ⟨hd, by decide⟩
    have heq : Nat.divisors 168 =
        ({1, 2, 3, 4, 6, 7, 8, 12, 14, 21, 24, 28, 42, 56, 84, 168} : Finset ℕ) := by decide
    rwa [heq] at hdiv
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private lemma natCard_multiplicative_zmod (m : ℕ) : Nat.card (Multiplicative (ZMod m)) = m := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma card_filter_eq_natCard {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = Nat.card {x : α // p x} := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
    fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma natCard_subtype_split {α : Type*} [Finite α] (P Q : α → Prop) :
    Nat.card {x : α // P x ∧ Q x} + Nat.card {x : α // P x ∧ ¬ Q x} =
      Nat.card {x : α // P x} := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr
    { toFun := fun | Sum.inl ⟨x, hp, _⟩ => ⟨x, hp⟩ | Sum.inr ⟨x, hp, _⟩ => ⟨x, hp⟩
      invFun := fun ⟨x, hp⟩ ↦ if hq : Q x then Sum.inl ⟨x, hp, hq⟩ else Sum.inr ⟨x, hp, hq⟩
      left_inv := fun | Sum.inl ⟨x, _, hq⟩ => by simp [hq] | Sum.inr ⟨x, _, hq⟩ => by simp [hq]
      right_inv := fun ⟨x, _⟩ ↦ by by_cases hq : Q x <;> simp [hq] }

private lemma isSolvable_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Group.IsSolvable G₁] [Group.IsSolvable G₂] : Group.IsSolvable (G₁ × G₂) :=
  Group.isSolvable_of_ker_le_range (MonoidHom.inl G₁ G₂) (MonoidHom.snd G₁ G₂) fun x hx ↦
    ⟨x.1, Prod.ext rfl hx.symm⟩

private lemma semidirect_inv_fiber_card {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N}
    (h : H) (n : ℕ) : Nat.card {x : N // (⟨x, h⁻¹⟩ : N ⋊[φ] H) ^ n = 1} =
      Nat.card {x : N // (⟨x, h⟩ : N ⋊[φ] H) ^ n = 1} := by
  let invLeft (a : H) (x : N) : N := ((⟨x, a⟩ : N ⋊[φ] H)⁻¹).left
  have hmk (a : H) (x : N) : (⟨invLeft a x, a⁻¹⟩ : N ⋊[φ] H) = (⟨x, a⟩ : N ⋊[φ] H)⁻¹ :=
    SemidirectProduct.ext rfl (SemidirectProduct.inv_right (⟨x, a⟩ : N ⋊[φ] H)).symm
  exact Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨invLeft h⁻¹ x, by
        have hg := hmk h⁻¹ x; rw [inv_inv] at hg; rw [hg, inv_pow, hx, inv_one]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨invLeft h y, by rw [hmk h y, inv_pow, hy, inv_one]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by
        have hg := hmk h⁻¹ x; rw [inv_inv] at hg
        exact congrArg SemidirectProduct.left ((hmk h (invLeft h⁻¹ x)).trans (by rw [hg, inv_inv])))
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by
        have hg := hmk h⁻¹ (invLeft h y); rw [inv_inv] at hg
        exact congrArg SemidirectProduct.left (hg.trans (by rw [hmk h y, inv_inv]))) }

private lemma semidirect_zmod3_exponentType {N : Type*} [Group N] [Finite N]
    (φ : Multiplicative (ZMod 3) →* MulAut N) (n : ℕ) :
    Monoid.exponentType (N ⋊[φ] Multiplicative (ZMod 3)) n = Monoid.exponentType N n +
      2 * Nat.card {x : N //
        (⟨x, Multiplicative.ofAdd (1 : ZMod 3)⟩ : N ⋊[φ] Multiplicative (ZMod 3)) ^ n = 1} := by
  let _ : Fintype (Multiplicative (ZMod 3)) := Fintype.ofEquiv (ZMod 3) Multiplicative.ofAdd
  rw [SemidirectProduct.exponentType_eq_sum_fibers,
    Fintype.sum_equiv Multiplicative.toAdd
      (fun c ↦ Nat.card {x : N // (⟨x, c⟩ : N ⋊[φ] Multiplicative (ZMod 3)) ^ n = 1})
      (fun k ↦ Nat.card {x : N //
        (⟨x, Multiplicative.ofAdd k⟩ : N ⋊[φ] Multiplicative (ZMod 3)) ^ n = 1}) (by simp)]
  change (∑ k : Fin 3, Nat.card {x : N //
      (⟨x, Multiplicative.ofAdd k⟩ : N ⋊[φ] Multiplicative (ZMod 3)) ^ n = 1}) = _
  rw [Fin.sum_univ_three]
  have h0 : Nat.card {x : N //
      (⟨x, Multiplicative.ofAdd (0 : ZMod 3)⟩ : N ⋊[φ] Multiplicative (ZMod 3)) ^ n = 1} =
      Monoid.exponentType N n := by
    rw [Monoid.exponentType_def]
    exact Nat.card_congr
      ⟨fun ⟨x, hx⟩ ↦ ⟨x, by
          change (SemidirectProduct.inl x : N ⋊[φ] Multiplicative (ZMod 3)) ^ n = 1 at hx
          exact SemidirectProduct.inl_injective (by rw [← map_pow] at hx; exact hx)⟩,
       fun ⟨x, hx⟩ ↦ ⟨x, by
          change (SemidirectProduct.inl x : N ⋊[φ] Multiplicative (ZMod 3)) ^ n = 1
          rw [← map_pow, hx, map_one]⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hinv : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd (2 : ZMod 3) := by decide
  have h2 : Nat.card {x : N //
      (⟨x, Multiplicative.ofAdd (2 : ZMod 3)⟩ : N ⋊[φ] Multiplicative (ZMod 3)) ^ n = 1} =
      Nat.card {x : N //
        (⟨x, Multiplicative.ofAdd (1 : ZMod 3)⟩ : N ⋊[φ] Multiplicative (ZMod 3)) ^ n = 1} := by
    rw [← hinv]; exact semidirect_inv_fiber_card (Multiplicative.ofAdd (1 : ZMod 3)) n
  change Nat.card {x : N //
      (⟨x, Multiplicative.ofAdd (0 : ZMod 3)⟩ : N ⋊[φ] Multiplicative (ZMod 3)) ^ n = 1} +
    Nat.card {x : N //
      (⟨x, Multiplicative.ofAdd (1 : ZMod 3)⟩ : N ⋊[φ] Multiplicative (ZMod 3)) ^ n = 1} +
    Nat.card {x : N //
      (⟨x, Multiplicative.ofAdd (2 : ZMod 3)⟩ : N ⋊[φ] Multiplicative (ZMod 3)) ^ n = 1} = _
  rw [h0, h2]; omega

private lemma fieldSemidirect_mul_one_sub_left_toAdd {F K : Type*} [Field F] [Group K]
    (α : K →* Fˣ) (x : Multiplicative F) (k : K) (n : ℕ) :
    (1 - (α k : F)) * (((⟨x, k⟩ :
        Multiplicative F ⋊[(TauCeti.affineAction F).comp α] K) ^ n).left).toAdd =
      (1 - ((α (k ^ n) : Fˣ) : F)) * x.toAdd := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, SemidirectProduct.mul_left, toAdd_mul, SemidirectProduct.pow_right,
      MonoidHom.comp_apply, TauCeti.affineAction_apply_toAdd, mul_add, ih, pow_succ, map_mul,
      Units.val_mul]
    ring

private lemma fieldSemidirect_left_eq_one_of_ne_one {F K : Type*} [Field F] [Group K]
    (α : K →* Fˣ) (x : Multiplicative F) {k : K} (hα : α k ≠ 1) {n : ℕ} (hkn : k ^ n = 1) :
    (((⟨x, k⟩ : Multiplicative F ⋊[(TauCeti.affineAction F).comp α] K) ^ n).left) = 1 := by
  have hmul := fieldSemidirect_mul_one_sub_left_toAdd α x k n
  rw [hkn, map_one, Units.val_one, sub_self, zero_mul] at hmul
  have hne : (1 : F) - (α k : F) ≠ 0 := sub_ne_zero.mpr fun h1 ↦ hα (Units.ext h1.symm)
  exact Multiplicative.toAdd.injective ((mul_eq_zero.mp hmul).resolve_left hne)

private lemma fieldSemidirect_exponentType {F K : Type*} [Field F] [Finite F] [Group K] [Finite K]
    (α : K →* Fˣ) (n : ℕ) :
    Monoid.exponentType (Multiplicative F ⋊[(TauCeti.affineAction F).comp α] K) n =
      Monoid.exponentType (Multiplicative F) n * Nat.card {k : K // k ^ n = 1 ∧ α k = 1} +
      Nat.card F * Nat.card {k : K // k ^ n = 1 ∧ α k ≠ 1} := by
  classical
  let _ := Fintype.ofFinite K
  let G := Multiplicative F ⋊[(TauCeti.affineAction F).comp α] K
  rw [SemidirectProduct.exponentType_eq_sum_fibers,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : K ↦ k ^ n = 1)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : K ↦ ¬ k ^ n = 1),
      Nat.card {x : Multiplicative F // (⟨x, k⟩ : G) ^ n = 1} = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have : IsEmpty {x : Multiplicative F // (⟨x, k⟩ : G) ^ n = 1} :=
        ⟨fun x ↦ (Finset.mem_filter.mp hk).2 ((SemidirectProduct.pow_eq_one_iff _ n).mp x.2).2⟩
      exact Nat.card_of_isEmpty
  rw [hzero, add_zero, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun k : K ↦ k ^ n = 1) (fun k : K ↦ α k = 1)]
  simp only [Finset.filter_filter]; congr 1
  · have hfib1 : ∀ k ∈ Finset.univ.filter (fun k : K ↦ k ^ n = 1 ∧ α k = 1),
        Nat.card {x : Multiplicative F // (⟨x, k⟩ : G) ^ n = 1} =
          Monoid.exponentType (Multiplicative F) n := fun k hk ↦ by
      obtain ⟨hkn, hα⟩ := (Finset.mem_filter.mp hk).2
      have hker (x : Multiplicative F) :
          (⟨x, k⟩ : G).right ∈ ((TauCeti.affineAction F).comp α).ker := by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hα, map_one]
      rw [Monoid.exponentType_def]
      exact Nat.card_congr
        ⟨fun x ↦ ⟨x.1, by
            have hx := ((SemidirectProduct.pow_eq_one_iff ⟨x.1, k⟩ n).mp x.2).1
            rwa [SemidirectProduct.pow_of_mem_ker (hker x.1)] at hx⟩,
         fun x ↦ ⟨x.1, by
            rw [SemidirectProduct.pow_of_mem_ker (hker x.1)]; exact SemidirectProduct.ext x.2 hkn⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Finset.sum_congr rfl hfib1, Finset.sum_const, smul_eq_mul, mul_comm, card_filter_eq_natCard]
  · have hfib2 : ∀ k ∈ Finset.univ.filter (fun k : K ↦ k ^ n = 1 ∧ ¬ α k = 1),
        Nat.card {x : Multiplicative F // (⟨x, k⟩ : G) ^ n = 1} = Nat.card F := fun k hk ↦ by
      obtain ⟨hkn, hα⟩ := (Finset.mem_filter.mp hk).2
      exact (Nat.card_congr ⟨Subtype.val,
        fun x ↦ ⟨x, (SemidirectProduct.pow_eq_one_iff _ n).mpr
          ⟨fieldSemidirect_left_eq_one_of_ne_one α x hα hkn, hkn⟩⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (Nat.card_congr Multiplicative.toAdd)
    rw [Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, mul_comm, card_filter_eq_natCard]

private def units7Two : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

private def zmod3ToUnits7 : Multiplicative (ZMod 3) →* (ZMod 7)ˣ where
  toFun c := units7Two ^ (Multiplicative.toAdd c).val
  map_one' := by simp
  map_mul' c₁ c₂ := by
    have h3 : units7Two ^ 3 = 1 := by decide
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd c₁).val +
      (Multiplicative.toAdd c₂).val) 3]
    rw [pow_add, pow_mul, h3, one_pow, one_mul]

private def zmod2ToUnits7 : Multiplicative (ZMod 2) →* (ZMod 7)ˣ where
  toFun c := (-1 : (ZMod 7)ˣ) ^ (Multiplicative.toAdd c).val
  map_one' := by simp
  map_mul' c₁ c₂ := by
    have h2 : (-1 : (ZMod 7)ˣ) ^ 2 = 1 := by decide
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd c₁).val +
      (Multiplicative.toAdd c₂).val) 2]
    rw [pow_add, pow_mul, h2, one_pow, one_mul]

private lemma zmod3_mul_zmod2_units7_eq_one_iff (c₃ : Multiplicative (ZMod 3))
    (c₂ : Multiplicative (ZMod 2)) :
    zmod3ToUnits7 c₃ * zmod2ToUnits7 c₂ = 1 ↔ c₃ = 1 ∧ c₂ = 1 := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective c₃
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective c₂
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod7Semidirect_pow_eq_one {K : Type*} [Group K] (α : K →* (ZMod 7)ˣ) {E : ℕ}
    (h7 : 7 ∣ E) (hK : ∀ k : K, k ^ E = 1)
    (g : Multiplicative (ZMod 7) ⋊[(TauCeti.affineAction (ZMod 7)).comp α] K) : g ^ E = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rcases g with ⟨x, k⟩
  by_cases hα : α k = 1
  · have hker : (⟨x, k⟩ :
        Multiplicative (ZMod 7) ⋊[(TauCeti.affineAction (ZMod 7)).comp α] K).right ∈
        ((TauCeti.affineAction (ZMod 7)).comp α).ker := by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hα, map_one]
    obtain ⟨m, rfl⟩ := h7
    have hx7 : x ^ 7 = 1 :=
      (congrArg (x ^ ·) (natCard_multiplicative_zmod 7).symm).trans pow_card_eq_one'
    rw [SemidirectProduct.pow_of_mem_ker hker, hK k, pow_mul, hx7, one_pow]; rfl
  · exact (SemidirectProduct.pow_eq_one_iff _ E).mpr
      ⟨fieldSemidirect_left_eq_one_of_ne_one α x hα (hK k), hK k⟩

private lemma zmod7Semidirect_exponentType {K : Type*} [Group K] [Finite K]
    (α : K →* (ZMod 7)ˣ) (n : ℕ) :
    Monoid.exponentType
        (Multiplicative (ZMod 7) ⋊[(TauCeti.affineAction (ZMod 7)).comp α] K) n =
      n.gcd 7 * Nat.card {k : K // k ^ n = 1 ∧ α k = 1} +
      7 * Nat.card {k : K // k ^ n = 1 ∧ α k ≠ 1} := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [fieldSemidirect_exponentType α n, Monoid.exponentType_multiplicative_zmod 7 n, Nat.card_zmod]

end Helpers

/-! ### 2. The Solvable Factor $S_1 = C_2^3 \rtimes (C_7 \rtimes C_3)$ (`SmallGroup(168, 43)`) -/

section FactorS1

private abbrev F8 := GaloisField 2 3

private lemma card_f8 : Nat.card F8 = 8 := by simpa using GaloisField.card 2 3 (by decide)

private lemma f8_add_self (x : F8) : x + x = 0 := CharTwo.add_self_eq_zero x

private lemma f8_add_sq (x y : F8) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := add_pow_char x y 2

private lemma f8_pow_eight (x : F8) : x ^ 8 = x := by
  classical
  let _ := Fintype.ofFinite F8
  have hcard : Fintype.card F8 = 8 := by rw [← Nat.card_eq_fintype_card, card_f8]
  simpa [hcard] using FiniteField.pow_card x

private lemma f8_units_pow_seven (u : F8ˣ) : u ^ 7 = 1 := by
  have hcard : Nat.card F8ˣ = 7 := by rw [Nat.card_units, card_f8]
  simpa [hcard] using pow_card_eq_one' (x := u)

/-- The Frobenius ring automorphism $x \mapsto x^2$ of $\mathbb{F}_8$ (`GaloisField 2 3`), with
inverse $x \mapsto x^4$. -/
noncomputable def s1FrobRingEquiv : GaloisField 2 3 ≃+* GaloisField 2 3 where
  toFun x := x ^ 2
  invFun x := x ^ 4
  left_inv x := by change (x ^ 2) ^ 4 = x; rw [← pow_mul]; exact f8_pow_eight x
  right_inv x := by change (x ^ 4) ^ 2 = x; rw [← pow_mul]; exact f8_pow_eight x
  map_mul' x y := mul_pow x y 2
  map_add' x y := f8_add_sq x y

@[simp, grind =]
theorem s1FrobRingEquiv_apply (x : GaloisField 2 3) : s1FrobRingEquiv x = x ^ 2 := by rfl

@[simp, grind =]
theorem s1FrobRingEquiv_symm_apply (x : GaloisField 2 3) : s1FrobRingEquiv.symm x = x ^ 4 := by rfl

private def affineMap {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    TauCeti.AffineGroup R →* TauCeti.AffineGroup S :=
  SemidirectProduct.map f.toAddMonoidHom.toMultiplicative (Units.map f.toMonoidHom) fun u ↦ by
    ext x; exact Multiplicative.toAdd.injective (by simp)

/-- The order-$3$ Frobenius group automorphism $(b, a) \mapsto (b^2, a^2)$ of
`TauCeti.AffineGroup (GaloisField 2 3)`. -/
noncomputable def s1FrobAut : MulAut (TauCeti.AffineGroup (GaloisField 2 3)) where
  toFun := affineMap s1FrobRingEquiv.toRingHom
  invFun := affineMap s1FrobRingEquiv.symm.toRingHom
  left_inv g := SemidirectProduct.ext
    (Multiplicative.toAdd.injective (by
      simp only [affineMap, SemidirectProduct.map_left, AddMonoidHom.toMultiplicative_apply_apply,
        RingHom.toAddMonoidHom_eq_coe, RingEquiv.toRingHom_eq_coe, toAdd_ofAdd]
      exact s1FrobRingEquiv.symm_apply_apply _))
    (Units.ext (by
      simp only [affineMap, SemidirectProduct.map_right, Units.coe_map, RingEquiv.toRingHom_eq_coe]
      exact s1FrobRingEquiv.symm_apply_apply _))
  right_inv g := SemidirectProduct.ext
    (Multiplicative.toAdd.injective (by
      simp only [affineMap, SemidirectProduct.map_left, AddMonoidHom.toMultiplicative_apply_apply,
        RingHom.toAddMonoidHom_eq_coe, RingEquiv.toRingHom_eq_coe, toAdd_ofAdd]
      exact s1FrobRingEquiv.apply_symm_apply _))
    (Units.ext (by
      simp only [affineMap, SemidirectProduct.map_right, Units.coe_map, RingEquiv.toRingHom_eq_coe]
      exact s1FrobRingEquiv.apply_symm_apply _))
  map_mul' := (affineMap s1FrobRingEquiv.toRingHom).map_mul

/-- Explicit coordinate formula for `s1FrobAut`. -/
theorem s1FrobAut_def (g : TauCeti.AffineGroup (GaloisField 2 3)) :
    s1FrobAut g =
      ⟨Multiplicative.ofAdd (g.left.toAdd ^ 2),
        Units.map s1FrobRingEquiv.toRingHom.toMonoidHom g.right⟩ := by rfl

@[simp, grind =]
theorem s1FrobAut_left_toAdd (g : TauCeti.AffineGroup (GaloisField 2 3)) :
    (s1FrobAut g).left.toAdd = g.left.toAdd ^ 2 := by rw [s1FrobAut_def, toAdd_ofAdd]

@[simp, grind =]
theorem s1FrobAut_right_val (g : TauCeti.AffineGroup (GaloisField 2 3)) :
    ((s1FrobAut g).right : GaloisField 2 3) = (g.right : GaloisField 2 3) ^ 2 := by rfl

/-- The Frobenius automorphism `s1FrobAut` satisfies `s1FrobAut ^ 3 = 1`. -/
theorem s1FrobAut_pow_three : s1FrobAut ^ 3 = 1 := by
  ext g
  · apply Multiplicative.toAdd.injective
    have hpow : ∀ n : ℕ, ((s1FrobAut ^ n) g).left.toAdd = g.left.toAdd ^ (2 ^ n) := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ', MulAut.mul_apply, s1FrobAut_left_toAdd, ih, ← pow_mul, pow_succ]
    exact (hpow 3).trans (f8_pow_eight g.left.toAdd)
  · have hpow : ∀ n : ℕ, (((s1FrobAut ^ n) g).right : F8) = (g.right : F8) ^ (2 ^ n) := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ', MulAut.mul_apply, s1FrobAut_right_val, ih, ← pow_mul, pow_succ]
    exact (hpow 3).trans (f8_pow_eight (g.right : F8))

/-- Semidirect action of `Multiplicative (ZMod 3)` on `TauCeti.AffineGroup (GaloisField 2 3)` via
powers of the Frobenius automorphism `s1FrobAut`. -/
noncomputable def s1Action :
    Multiplicative (ZMod 3) →* MulAut (TauCeti.AffineGroup (GaloisField 2 3)) :=
  SemidirectProduct.orderThreeAction (MonoidHom.id _) s1FrobAut s1FrobAut_pow_three

/-- Definitional expansion of `s1Action`. -/
theorem s1Action_def (c : Multiplicative (ZMod 3)) :
    s1Action c = s1FrobAut ^ (Multiplicative.toAdd c).val := by rfl

@[simp, grind =]
theorem s1Action_ofAdd (k : ZMod 3) :
    s1Action (Multiplicative.ofAdd k) = s1FrobAut ^ k.val := by rfl

/-- The solvable group $S_1 = C_2^3 \rtimes (C_7 \rtimes C_3)$ (`SmallGroup(168, 43)`), realized as
`TauCeti.AffineGroup (GaloisField 2 3) ⋊[s1Action] Multiplicative (ZMod 3)`. -/
abbrev S1 : Type :=
  TauCeti.AffineGroup (GaloisField 2 3) ⋊[s1Action] Multiplicative (ZMod 3)

/-- `S1` is a finite group. -/
instance instFiniteS1 : Finite S1 := by
  have : Finite (TauCeti.AffineGroup (GaloisField 2 3)) :=
    Finite.of_equiv (Multiplicative (GaloisField 2 3) × (GaloisField 2 3)ˣ)
      SemidirectProduct.equivProd.symm
  exact Finite.of_equiv
    (TauCeti.AffineGroup (GaloisField 2 3) × Multiplicative (ZMod 3))
    SemidirectProduct.equivProd.symm

/-- The group `S1` has natural cardinality $168$. -/
theorem s1_natCard : Nat.card S1 = 168 := by
  rw [SemidirectProduct.card, TauCeti.card_affineGroup, card_f8, natCard_multiplicative_zmod]

/-- The group `S1` is solvable. -/
theorem s1_isSolvable : Group.IsSolvable S1 := by
  have : Group.IsSolvable (TauCeti.AffineGroup (GaloisField 2 3)) := SemidirectProduct.isSolvable
  exact SemidirectProduct.isSolvable

private lemma multF8_sq (x : Multiplicative F8) : x ^ 2 = 1 :=
  Multiplicative.toAdd.injective (by simp [sq, f8_add_self])

private lemma affineF8_trans_pow_two (b : F8) :
    (SemidirectProduct.inl (Multiplicative.ofAdd b) : TauCeti.AffineGroup F8) ^ 2 = 1 := by
  rw [← map_pow, multF8_sq, map_one]

private lemma affineF8_trans_pow_iff (b : F8) (n : ℕ) :
    (SemidirectProduct.inl (Multiplicative.ofAdd b) : TauCeti.AffineGroup F8) ^ n = 1 ↔
      2 ∣ n ∨ b = 0 := by
  have hpow :
      (SemidirectProduct.inl (Multiplicative.ofAdd b) : TauCeti.AffineGroup F8) ^ n =
        SemidirectProduct.inl (Multiplicative.ofAdd (if 2 ∣ n then 0 else b)) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [ite_eq_left ⟨k, by omega⟩, ← two_mul, pow_mul, affineF8_trans_pow_two, one_pow]; rfl
    · rw [ite_eq_right (by omega : ¬ 2 ∣ 2 * k + 1), pow_add, pow_mul, affineF8_trans_pow_two,
        one_pow, one_mul, pow_one]
  rw [hpow]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hb : (if 2 ∣ n then (0 : F8) else b) = 0 := by
      simpa using congrArg (fun g : TauCeti.AffineGroup F8 ↦ g.left.toAdd) h
    by_cases h2 : 2 ∣ n
    · exact Or.inl h2
    · rw [ite_eq_right h2] at hb; exact Or.inr hb
  · rcases h with h2 | rfl <;> (split_ifs <;> rfl)

private lemma s1_cube_of_right_one (x : TauCeti.AffineGroup F8) :
    (⟨x, Multiplicative.ofAdd (1 : ZMod 3)⟩ : S1) ^ 3 = SemidirectProduct.inl
      (SemidirectProduct.inl (Multiplicative.ofAdd
        (x.left.toAdd + (x.right : F8) * x.left.toAdd ^ 2 +
          (x.right : F8) ^ 3 * x.left.toAdd ^ 4))) := by
  have h1 : s1Action (Multiplicative.ofAdd (1 : ZMod 3)) = s1FrobAut := by
    rw [s1Action_ofAdd, show (1 : ZMod 3).val = 1 from rfl, pow_one]
  have h2 : s1Action (Multiplicative.ofAdd (2 : ZMod 3)) = s1FrobAut ^ 2 := by
    rw [s1Action_ofAdd, show (2 : ZMod 3).val = 2 from rfl]
  have h11 : Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd (1 : ZMod 3) =
      Multiplicative.ofAdd (2 : ZMod 3) := by decide
  have h21 : Multiplicative.ofAdd (2 : ZMod 3) * Multiplicative.ofAdd (1 : ZMod 3) = 1 := by decide
  change (⟨x, Multiplicative.ofAdd (1 : ZMod 3)⟩ : S1) ^ (2 + 1) = _
  rw [pow_succ, sq]
  refine SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) (by simp [h11, h21])
  · apply Multiplicative.toAdd.injective
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, h1, h11, h2, toAdd_mul, TauCeti.affineAction_apply_toAdd,
      s1FrobAut_left_toAdd, s1FrobAut_right_val, Units.val_mul, pow_two, MulAut.mul_apply,
      toAdd_ofAdd]; ring
  · apply Units.ext
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, h1, h11, h2, s1FrobAut_right_val,
      Units.val_mul, Units.val_one, pow_two, MulAut.mul_apply]
    have h7 : (x.right : F8) * ((x.right : F8) * (x.right : F8)) *
        ((x.right : F8) * (x.right : F8) * ((x.right : F8) * (x.right : F8))) =
        (x.right : F8) ^ 7 := by ring
    exact h7.trans (by simpa using congrArg Units.val (f8_units_pow_seven x.right))

private lemma s1_pow6_of_right_one (x : TauCeti.AffineGroup F8) :
    (⟨x, Multiplicative.ofAdd (1 : ZMod 3)⟩ : S1) ^ 6 = 1 := by
  rw [show 6 = 3 * 2 from rfl, pow_mul, s1_cube_of_right_one, ← map_pow, affineF8_trans_pow_two,
    map_one]

/-- Every element of `S1` satisfies $g^{42} = 1$. -/
theorem s1_pow_42 (g : S1) : g ^ 42 = 1 := by
  rcases g with ⟨x, c⟩
  obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective c
  fin_cases k
  · have hx14 : x ^ 14 = 1 := by
      rcases x with ⟨b, a⟩
      have ha14 : a ^ 14 = 1 := by
        rw [show 14 = 7 * 2 from rfl, pow_mul, f8_units_pow_seven, one_pow]
      by_cases ha : a = 1
      · subst ha; change (SemidirectProduct.inl b : TauCeti.AffineGroup F8) ^ 14 = 1
        rw [← map_pow, show 14 = 2 * 7 from rfl, pow_mul, multF8_sq, one_pow, map_one]
      · exact (SemidirectProduct.pow_eq_one_iff _ 14).mpr
          ⟨fieldSemidirect_left_eq_one_of_ne_one (MonoidHom.id F8ˣ) b ha ha14, ha14⟩
    change (SemidirectProduct.inl x : S1) ^ 42 = 1
    rw [← map_pow, show 42 = 14 * 3 from rfl, pow_mul, hx14, one_pow, map_one]
  · change (⟨x, Multiplicative.ofAdd (1 : ZMod 3)⟩ : S1) ^ 42 = 1
    rw [show 42 = 6 * 7 from rfl, pow_mul, s1_pow6_of_right_one, one_pow]
  · change (⟨x, Multiplicative.ofAdd (2 : ZMod 3)⟩ : S1) ^ 42 = 1
    have hinv_right : ((⟨x, Multiplicative.ofAdd (2 : ZMod 3)⟩ : S1)⁻¹).right =
        Multiplicative.ofAdd (1 : ZMod 3) := by simp only [SemidirectProduct.inv_right]; decide
    have hinv_eq : (⟨x, Multiplicative.ofAdd (2 : ZMod 3)⟩ : S1)⁻¹ =
        ⟨((⟨x, Multiplicative.ofAdd (2 : ZMod 3)⟩ : S1)⁻¹).left,
          Multiplicative.ofAdd (1 : ZMod 3)⟩ := SemidirectProduct.ext rfl hinv_right.symm
    have h6 : (⟨x, Multiplicative.ofAdd (2 : ZMod 3)⟩ : S1) ^ 6 = 1 := by
      rw [← inv_eq_one, ← inv_pow, hinv_eq, s1_pow6_of_right_one]
    rw [show 42 = 6 * 7 from rfl, pow_mul, h6, one_pow]

/-- Every element of `S1` satisfies $g^{168} = 1$. -/
theorem s1_pow_168 (g : S1) : g ^ 168 = 1 := by
  rw [show 168 = 42 * 4 from rfl, pow_mul, s1_pow_42, one_pow]

private noncomputable def f8Trace : F8 →+ F8 where
  toFun t := t + t ^ 2 + t ^ 4
  map_zero' := by simp
  map_add' x y := by
    have h4 : (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, f8_add_sq, f8_add_sq, ← pow_mul, ← pow_mul]
    rw [f8_add_sq, h4]; ring

private lemma card_f8Trace_ker : Nat.card f8Trace.ker = 4 := by
  classical
  have h01 : ∀ t : F8, f8Trace t = 0 ∨ f8Trace t = 1 := fun t ↦ by
    have hsq : f8Trace t ^ 2 = f8Trace t := by
      change (t + t ^ 2 + t ^ 4) ^ 2 = t + t ^ 2 + t ^ 4
      rw [f8_add_sq, f8_add_sq, show (t ^ 4) ^ 2 = t by rw [← pow_mul]; exact f8_pow_eight t]; ring
    rcases mul_eq_zero.mp (by rw [mul_sub, mul_one, ← sq, hsq, sub_self] :
        f8Trace t * (f8Trace t - 1) = 0) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have h1 : f8Trace 1 = 1 := by
    change (1 : F8) + 1 ^ 2 + 1 ^ 4 = 1; simp only [one_pow]; rw [f8_add_self, zero_add]
  have hrange : Nat.card f8Trace.range = 2 := by
    refine (Nat.card_congr (β := Bool)
      { toFun := fun ⟨y, _⟩ ↦ decide (y = 1)
        invFun := fun b ↦ if b then ⟨1, ⟨1, h1⟩⟩ else ⟨0, ⟨0, map_zero f8Trace⟩⟩
        left_inv := fun ⟨y, t, ht⟩ ↦ by
          rcases h01 t with h0 | h1'
          · have hy : y = 0 := ht.symm.trans h0; subst hy; exact Subtype.ext (by simp)
          · have hy : y = 1 := ht.symm.trans h1'; subst hy; exact Subtype.ext (by simp)
        right_inv := fun b ↦ by cases b <;> simp }).trans (by simp)
  have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f8Trace.ker
  rw [card_f8, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f8Trace).toEquiv,
    hrange] at hmul; omega

private lemma affineF8_exponentType (d : ℕ) :
    Monoid.exponentType (TauCeti.AffineGroup F8) d =
      (if 2 ∣ d then 8 else 1) + (if 7 ∣ d then 48 else 0) := by
  have : Finite (TauCeti.AffineGroup F8) :=
    Finite.of_equiv (Multiplicative F8 × F8ˣ) SemidirectProduct.equivProd.symm
  have hexp := fieldSemidirect_exponentType (MonoidHom.id F8ˣ) d
  change Monoid.exponentType (TauCeti.AffineGroup F8) d =
    Monoid.exponentType (Multiplicative F8) d * Nat.card {a : F8ˣ // a ^ d = 1 ∧ a = 1} +
    Nat.card F8 * Nat.card {a : F8ˣ // a ^ d = 1 ∧ a ≠ 1} at hexp
  have hm8 : Monoid.exponentType (Multiplicative F8) d = if 2 ∣ d then 8 else 1 := by
    rw [Group.exponentType_of_pow_prime_eq_one Nat.prime_two multF8_sq d,
      Nat.card_congr Multiplicative.toAdd, card_f8]
  have hu_exp : Monoid.exponentType F8ˣ d = if 7 ∣ d then 7 else 1 := by
    rw [Group.exponentType_of_pow_prime_eq_one (by decide : Nat.Prime 7) f8_units_pow_seven d,
      Nat.card_units, card_f8]
  have hu1 : Nat.card {a : F8ˣ // a ^ d = 1 ∧ a = 1} = 1 :=
    (Nat.card_congr ⟨fun _ ↦ (), fun _ ↦ ⟨1, one_pow d, rfl⟩,
      fun ⟨_, _, ha⟩ ↦ Subtype.ext ha.symm, fun _ ↦ rfl⟩).trans Nat.card_unique
  have hsplit := natCard_subtype_split (fun a : F8ˣ ↦ a ^ d = 1) (fun a ↦ a = 1)
  change Nat.card {a : F8ˣ // a ^ d = 1 ∧ a = 1} + Nat.card {a : F8ˣ // a ^ d = 1 ∧ a ≠ 1} =
    Monoid.exponentType F8ˣ d at hsplit
  rw [hu1, hu_exp] at hsplit; rw [hexp, hm8, hu1, card_f8]; split_ifs at hsplit ⊢ <;> omega

private lemma card_s1_right_one_fiber (d : ℕ) :
    Nat.card {x : TauCeti.AffineGroup F8 //
      (⟨x, Multiplicative.ofAdd (1 : ZMod 3)⟩ : S1) ^ d = 1} =
      if 6 ∣ d then 56 else if 3 ∣ d then 28 else 0 := by
  by_cases h3 : 3 ∣ d
  · obtain ⟨m, rfl⟩ := h3
    by_cases h2 : 2 ∣ m
    · have h6 : 6 ∣ 3 * m := by obtain ⟨k, rfl⟩ := h2; exact ⟨k, by ring⟩
      rw [ite_eq_left h6]
      refine (Nat.card_congr ⟨Subtype.val, fun x ↦ ⟨x, by
        obtain ⟨k, rfl⟩ := h2
        rw [show 3 * (2 * k) = 6 * k by ring, pow_mul, s1_pow6_of_right_one, one_pow]⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩).trans ?_
      rw [TauCeti.card_affineGroup, card_f8]
    · have h6 : ¬ 6 ∣ 3 * m := fun ⟨k, hk⟩ ↦ h2 ⟨k, by omega⟩
      rw [ite_eq_right h6, ite_eq_left ⟨m, rfl⟩]
      let e : {x : TauCeti.AffineGroup F8 //
          (⟨x, Multiplicative.ofAdd (1 : ZMod 3)⟩ : S1) ^ (3 * m) = 1} ≃ f8Trace.ker × F8ˣ :=
        { toFun := fun ⟨x, hx⟩ ↦
            ⟨⟨(x.right : F8) * x.left.toAdd, by
              rw [pow_mul, s1_cube_of_right_one, ← map_pow] at hx
              have hsum0 := ((affineF8_trans_pow_iff _ m).mp
                (SemidirectProduct.inl_injective hx)).resolve_left h2
              rw [AddMonoidHom.mem_ker]
              change (x.right : F8) * x.left.toAdd + ((x.right : F8) * x.left.toAdd) ^ 2 +
                ((x.right : F8) * x.left.toAdd) ^ 4 = 0
              calc (x.right : F8) * x.left.toAdd + ((x.right : F8) * x.left.toAdd) ^ 2 +
                    ((x.right : F8) * x.left.toAdd) ^ 4
                  = (x.right : F8) * (x.left.toAdd + (x.right : F8) * x.left.toAdd ^ 2 +
                      (x.right : F8) ^ 3 * x.left.toAdd ^ 4) := by ring
                _ = 0 := by rw [hsum0, mul_zero]⟩, x.right⟩
          invFun := fun ⟨⟨t, ht⟩, a⟩ ↦
            ⟨⟨Multiplicative.ofAdd (((a⁻¹ : F8ˣ) : F8) * t), a⟩, by
              rw [pow_mul, s1_cube_of_right_one]
              have htr : t + t ^ 2 + t ^ 4 = 0 := ht
              have ha_mul : (a : F8) * ((a⁻¹ : F8ˣ) : F8) = 1 := Units.mul_inv a
              have hsum0 : ((a⁻¹ : F8ˣ) : F8) * t + (a : F8) * (((a⁻¹ : F8ˣ) : F8) * t) ^ 2 +
                  (a : F8) ^ 3 * (((a⁻¹ : F8ˣ) : F8) * t) ^ 4 = 0 := by
                calc ((a⁻¹ : F8ˣ) : F8) * t + (a : F8) * (((a⁻¹ : F8ˣ) : F8) * t) ^ 2 +
                      (a : F8) ^ 3 * (((a⁻¹ : F8ˣ) : F8) * t) ^ 4
                    = ((a⁻¹ : F8ˣ) : F8) * t +
                        ((a : F8) * ((a⁻¹ : F8ˣ) : F8)) * ((a⁻¹ : F8ˣ) : F8) * t ^ 2 +
                        ((a : F8) * ((a⁻¹ : F8ˣ) : F8)) ^ 3 * ((a⁻¹ : F8ˣ) : F8) * t ^ 4 := by
                      ring
                  _ = ((a⁻¹ : F8ˣ) : F8) * (t + t ^ 2 + t ^ 4) := by rw [ha_mul]; ring
                  _ = 0 := by rw [htr, mul_zero]
              simp only [toAdd_ofAdd]; rw [hsum0]; exact one_pow m⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (SemidirectProduct.ext
            (Multiplicative.toAdd.injective
              (by simp only [toAdd_ofAdd, ← mul_assoc, Units.inv_mul, one_mul])) rfl)
          right_inv := fun ⟨⟨t, _⟩, a⟩ ↦ Prod.ext (Subtype.ext
            (by simp only [toAdd_ofAdd, ← mul_assoc, Units.mul_inv, one_mul])) rfl }
      rw [Nat.card_congr e, Nat.card_prod, card_f8Trace_ker, Nat.card_units, card_f8]
  · have h6 : ¬ 6 ∣ d := fun ⟨k, hk⟩ ↦ h3 ⟨2 * k, by omega⟩
    rw [ite_eq_right h6, ite_eq_right h3]
    have : IsEmpty {x : TauCeti.AffineGroup F8 //
        (⟨x, Multiplicative.ofAdd (1 : ZMod 3)⟩ : S1) ^ d = 1} :=
      ⟨fun ⟨_, hd⟩ ↦ by
        have hord : orderOf (Multiplicative.ofAdd (1 : ZMod 3)) = 3 := by
          rw [orderOf_ofAdd_eq_addOrderOf]; exact ZMod.addOrderOf_one 3
        exact h3 (hord ▸ orderOf_dvd_of_pow_eq_one
          ((SemidirectProduct.pow_eq_one_iff _ d).mp hd).2)⟩
    exact Nat.card_of_isEmpty

/-- Tabulated exponent type $e_{S_1}(d) = |S_d(S_1)|$ on the sixteen positive divisors of $168$
(returning $0$ when $d$ is not a positive divisor of $168$). -/
@[expose] def tableExpS1 (d : ℕ) : ℕ :=
  match d with
  | 1 => 1 | 2 => 8 | 3 => 57 | 4 => 8 | 6 => 120 | 7 => 49 | 8 => 8 | 12 => 120
  | 14 => 56 | 21 => 105 | 24 => 120 | 28 => 56 | 42 => 168 | 56 => 56 | 84 => 168 | 168 => 168
  | _ => 0

/-- Exact exponent type $e_{S_1}(d) = \mathrm{tableExpS1}(d)$ on every divisor $d \mid 168$. -/
theorem s1_exponentType {d : ℕ} (hd : d ∣ 168) :
    Monoid.exponentType S1 d = tableExpS1 d := by
  have : Finite (TauCeti.AffineGroup F8) :=
    Finite.of_equiv (Multiplicative F8 × F8ˣ) SemidirectProduct.equivProd.symm
  rw [semidirect_zmod3_exponentType s1Action d, affineF8_exponentType d, card_s1_right_one_fiber d]
  rcases dvd_168_cases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact exponent type of `S1` for every $n \in \mathbb{N}$ via $\gcd(n, 168)$. -/
theorem s1_exponentType_eq (n : ℕ) :
    Monoid.exponentType S1 n = tableExpS1 (n.gcd 168) := by
  rw [Monoid.exponentType_eq_gcd_of_forall_pow_eq_one s1_pow_168 n]
  exact s1_exponentType (Nat.gcd_dvd_right n 168)

/-- The group exponent of $S_1 = C_2^3 \rtimes (C_7 \rtimes C_3)$ equals $42$. -/
theorem s1_exponent : Monoid.exponent S1 = 42 := by
  have hEdvd42 : Monoid.exponent S1 ∣ 42 := Monoid.exponent_dvd_of_forall_pow_eq_one s1_pow_42
  have hEdvd : Monoid.exponent S1 ∣ 168 := hEdvd42.trans (by decide : 42 ∣ 168)
  have hEcard : Monoid.exponentType S1 (Monoid.exponent S1) = 168 := by
    rw [Monoid.exponentType_def]
    have huniv : Monoid.powSolSet (Monoid.exponent S1) S1 = Set.univ := by
      ext x
      simp only [Monoid.mem_powSolSet_iff, Set.mem_univ, iff_true]
      exact Monoid.pow_exponent_eq_one x
    rw [huniv, Nat.card_congr (Equiv.Set.univ S1), s1_natCard]
  rw [s1_exponentType hEdvd] at hEcard
  rcases dvd_168_cases hEdvd with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
    | exact h
    | (exfalso; rw [h] at hEdvd42; exact (by decide : ¬ _ ∣ 42) hEdvd42)
    | (exfalso; rw [h] at hEcard; revert hEcard; decide)

end FactorS1

/-! ### 3. The Solvable Factor $S_2 = C_7 \rtimes (C_3 \times (C_3 \rtimes Q_{16}))$
(`SmallGroup(1008, 289)`) -/

section FactorS2

/-- Index-parity homomorphism `QuaternionGroup 4 →* Multiplicative (ZMod 2)` sending both `a i`
and `xa i` to `Multiplicative.ofAdd (i mod 2)`. -/
def q16Parity : QuaternionGroup 4 →* Multiplicative (ZMod 2) where
  toFun
    | .a i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) i)
    | .xa i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) i)
  map_one' := by rw [QuaternionGroup.one_def]; simp
  map_mul' := by
    let π := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
    have hsub (i j : ZMod 8) : π (j - i) = π i + π j := by
      rw [map_sub, sub_eq_add_neg, CharTwo.neg_eq, add_comm]
    have h4 : π (4 : ZMod 8) = 0 := by decide
    rintro (i | i) (j | j)
    · simp only [QuaternionGroup.a_mul_a, ← ofAdd_add, map_add]
    · simp only [QuaternionGroup.a_mul_xa, ← ofAdd_add]
      exact congrArg Multiplicative.ofAdd (hsub i j)
    · simp only [QuaternionGroup.xa_mul_a, ← ofAdd_add, map_add]
    · simp only [QuaternionGroup.xa_mul_xa, ← ofAdd_add]
      refine congrArg Multiplicative.ofAdd ?_
      change π ((4 : ZMod 8) + j - i) = π i + π j
      rw [sub_eq_add_neg, map_add, map_add, map_neg, h4, zero_add, CharTwo.neg_eq, add_comm]

/-- Definitional expansion of `q16Parity`. -/
theorem q16Parity_def (q : QuaternionGroup 4) :
    q16Parity q =
      match q with
      | .a i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) i)
      | .xa i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) i) := by rfl

@[simp, grind =]
theorem q16Parity_a (i : ZMod 8) :
    q16Parity (.a i) = Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) i) := by rfl

@[simp, grind =]
theorem q16Parity_xa (i : ZMod 8) :
    q16Parity (.xa i) = Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) i) := by rfl

/-- The middle factor $C_3 \rtimes Q_{16}$ of order $48$ in $S_2$, with $Q_{16}$ acting on $C_3$
by sign inversion along `q16Parity`. -/
abbrev S2RightMid : Type :=
  Multiplicative (ZMod 3) ⋊[SemidirectProduct.signInvAction q16Parity] QuaternionGroup 4

/-- The right factor $C_3 \times (C_3 \rtimes Q_{16})$ of order $144$ in $S_2$. -/
abbrev S2Right : Type := Multiplicative (ZMod 3) × S2RightMid

/-- Acting unit character `S2Right →* (ZMod 7)ˣ` sending `(c_out, (c_in, q))` to
$2^{c_{\mathrm{out}}} \cdot (-1)^{\mathrm{q16Parity}(q)} \in (\mathbb{Z}/7\mathbb{Z})^\times$. -/
def s2ActHom : S2Right →* (ZMod 7)ˣ :=
  (zmod3ToUnits7.comp (MonoidHom.fst _ _)) *
    (zmod2ToUnits7.comp (q16Parity.comp
      (SemidirectProduct.rightHom.comp (MonoidHom.snd _ _))))

/-- Explicit coordinate formula for `s2ActHom` in `ZMod 7`. -/
theorem s2ActHom_def (k : S2Right) :
    (s2ActHom k : ZMod 7) =
      (2 : ZMod 7) ^ (Multiplicative.toAdd k.1).val *
        (-1 : ZMod 7) ^ (Multiplicative.toAdd (q16Parity k.2.right)).val := by
  simp [s2ActHom, zmod3ToUnits7, zmod2ToUnits7, units7Two]

@[simp, grind =]
theorem s2ActHom_val (cOut : Multiplicative (ZMod 3)) (m : S2RightMid) :
    (s2ActHom (cOut, m) : ZMod 7) =
      (2 : ZMod 7) ^ (Multiplicative.toAdd cOut).val *
        (-1 : ZMod 7) ^ (Multiplicative.toAdd (q16Parity m.right)).val :=
  s2ActHom_def (cOut, m)

/-- The solvable group $S_2 = C_7 \rtimes (C_3 \times (C_3 \rtimes Q_{16}))$
(`SmallGroup(1008, 289)`), of order $1008$. -/
abbrev S2 : Type :=
  Multiplicative (ZMod 7) ⋊[(TauCeti.affineAction (ZMod 7)).comp s2ActHom] S2Right

/-- `S2` is a finite group. -/
instance instFiniteS2 : Finite S2 := by
  have : Finite S2RightMid :=
    Finite.of_equiv (Multiplicative (ZMod 3) × QuaternionGroup 4)
      SemidirectProduct.equivProd.symm
  exact Finite.of_equiv (Multiplicative (ZMod 7) × S2Right)
    SemidirectProduct.equivProd.symm

/-- The group `S2` has natural cardinality $1008$. -/
theorem s2_natCard : Nat.card S2 = 1008 := by
  rw [SemidirectProduct.card, Nat.card_prod, SemidirectProduct.card,
    natCard_multiplicative_zmod 7, natCard_multiplicative_zmod 3,
    Nat.card_eq_fintype_card, QuaternionGroup.card]

private lemma isSolvable_quaternionGroup_four : Group.IsSolvable (QuaternionGroup 4) := by
  let cosetHom : QuaternionGroup 4 →* Multiplicative (ZMod 2) :=
    ⟨⟨fun | .a _ => 1 | .xa _ => Multiplicative.ofAdd 1, rfl⟩, by
      rintro (i | i) (j | j) <;>
        simp only [QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_xa,
          QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa] <;> decide⟩
  have hnot (i : ZMod 8) (h : (.xa i : QuaternionGroup 4) ∈ cosetHom.ker) : False :=
    absurd h (by change Multiplicative.ofAdd (1 : ZMod 2) ≠ 1; decide)
  let rotEquiv : cosetHom.ker ≃* Multiplicative (ZMod 8) :=
    ⟨⟨fun ⟨g, _⟩ ↦ match g with | .a i => Multiplicative.ofAdd i | .xa _ => 1,
      fun x ↦ ⟨.a (Multiplicative.toAdd x), rfl⟩,
      fun | ⟨.a _, _⟩ => rfl | ⟨.xa i, hg⟩ => (hnot i hg).elim, fun _ ↦ rfl⟩,
      fun | ⟨.a i, _⟩, ⟨.a j, _⟩ => ofAdd_add i j | ⟨.a _, _⟩, ⟨.xa j, h₂⟩ => (hnot j h₂).elim
          | ⟨.xa i, h₁⟩, _ => (hnot i h₁).elim⟩
  have : Group.IsSolvable cosetHom.ker :=
    Group.isSolvable_of_isSolvable_injective (f := rotEquiv.toMonoidHom) rotEquiv.injective
  exact Group.isSolvable_of_ker_le_range cosetHom.ker.subtype cosetHom fun g hg ↦ ⟨⟨g, hg⟩, rfl⟩

/-- The group `S2` is solvable. -/
theorem s2_isSolvable : Group.IsSolvable S2 := by
  have : Group.IsSolvable (QuaternionGroup 4) := isSolvable_quaternionGroup_four
  have : Group.IsSolvable S2RightMid := SemidirectProduct.isSolvable
  have : Group.IsSolvable S2Right := isSolvable_prod
  exact SemidirectProduct.isSolvable

private def q16EquivSum : QuaternionGroup 4 ≃ ZMod 8 ⊕ ZMod 8 :=
  ⟨fun | .a i => Sum.inl i | .xa i => Sum.inr i,
   fun | Sum.inl i => .a i | Sum.inr i => .xa i,
   fun | .a _ => rfl | .xa _ => rfl, fun | Sum.inl _ => rfl | Sum.inr _ => rfl⟩

private lemma q16_a_pow (i : ZMod 8) (n : ℕ) : (.a i : QuaternionGroup 4) ^ n = .a (n • i) := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, QuaternionGroup.a_mul_a, succ_nsmul]

private lemma q16_pow_eight (q : QuaternionGroup 4) : q ^ 8 = 1 := by
  rcases q with i | i
  · rw [q16_a_pow, nsmul_eq_mul, show ((8 : ℕ) : ZMod 8) = 0 from rfl, zero_mul,
      QuaternionGroup.a_zero]
  · have h4 : (.xa i : QuaternionGroup 4) ^ 4 = 1 := by
      change (.xa i : QuaternionGroup 4) ^ (2 * 2) = 1
      rw [pow_mul, QuaternionGroup.xa_sq, sq, QuaternionGroup.a_mul_a,
        show ((4 : ℕ) : ZMod (2 * 4)) + ((4 : ℕ) : ZMod (2 * 4)) = 0 by decide,
        QuaternionGroup.a_zero]
    rw [show 8 = 4 * 2 from rfl, pow_mul, h4, one_pow]

private lemma s2Right_pow_24 (k : S2Right) : k ^ 24 = 1 := by
  rcases k with ⟨cOut, ⟨cIn, q⟩⟩
  have hc3 (c : Multiplicative (ZMod 3)) : c ^ 3 = 1 := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective c; fin_cases a <;> decide
  rw [Prod.pow_mk]
  refine (Prod.mk.injEq _ _ _ _).mpr ⟨by rw [show 24 = 3 * 8 from rfl, pow_mul, hc3, one_pow], ?_⟩
  by_cases hq : q16Parity q = 1
  · have hker : (⟨cIn, q⟩ : S2RightMid).right ∈
        (SemidirectProduct.signInvAction (N := Multiplicative (ZMod 3)) q16Parity).ker :=
      MonoidHom.mem_ker.mpr (SemidirectProduct.signInvAction_apply_of_eq_one q16Parity hq)
    rw [SemidirectProduct.pow_of_mem_ker hker]
    exact SemidirectProduct.ext
      (by change cIn ^ 24 = 1; rw [show 24 = 3 * 8 from rfl, pow_mul, hc3, one_pow])
      (by change q ^ 24 = 1; rw [show 24 = 8 * 3 from rfl, pow_mul, q16_pow_eight, one_pow])
  · have hsq : (⟨cIn, q⟩ : S2RightMid) ^ 2 = ⟨1, q ^ 2⟩ := by
      rw [sq]; refine SemidirectProduct.ext ?_ (by simp [sq])
      simp [SemidirectProduct.signInvAction_apply_of_ne_one q16Parity hq]
    have hq2 : q16Parity (q ^ 2) = 1 := by
      rw [map_pow]; obtain ⟨b, hb⟩ := Multiplicative.ofAdd.surjective (q16Parity q)
      rw [← hb]; fin_cases b <;> decide
    have hker2 : (⟨1, q ^ 2⟩ : S2RightMid).right ∈
        (SemidirectProduct.signInvAction (N := Multiplicative (ZMod 3)) q16Parity).ker :=
      MonoidHom.mem_ker.mpr (SemidirectProduct.signInvAction_apply_of_eq_one q16Parity hq2)
    rw [show 24 = 2 * 12 from rfl, pow_mul, hsq, SemidirectProduct.pow_of_mem_ker hker2, one_pow,
      ← pow_mul, show 2 * 12 = 8 * 3 from rfl, pow_mul, q16_pow_eight, one_pow]; rfl

/-- Every element of `S2` satisfies $g^{168} = 1$. -/
theorem s2_pow_168 (g : S2) : g ^ 168 = 1 :=
  zmod7Semidirect_pow_eq_one s2ActHom (by decide)
    (fun k ↦ by rw [show 168 = 24 * 7 from rfl, pow_mul, s2Right_pow_24, one_pow]) g

private def q16SumPowEqOne (n : ℕ) : ZMod 8 ⊕ ZMod 8 → Bool
  | Sum.inl i => decide (n • i = 0)
  | Sum.inr _ => decide (4 ∣ n)

private def q16SumParityZero : ZMod 8 ⊕ ZMod 8 → Bool
  | Sum.inl i => decide (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) i = 0)
  | Sum.inr i => decide (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) i = 0)

private lemma q16_pow_eq_one_iff_sum (q : QuaternionGroup 4) (n : ℕ) :
    q ^ n = 1 ↔ q16SumPowEqOne n (q16EquivSum q) = true := by
  rcases q with i | i
  · rw [q16_a_pow, ← QuaternionGroup.a_zero, QuaternionGroup.a.injEq]
    simp [q16EquivSum, q16SumPowEqOne]
  · rw [← orderOf_dvd_iff_pow_eq_one, QuaternionGroup.orderOf_xa]
    simp [q16EquivSum, q16SumPowEqOne]

private lemma q16Parity_eq_one_iff_sum (q : QuaternionGroup 4) :
    q16Parity q = 1 ↔ q16SumParityZero (q16EquivSum q) = true := by
  rcases q with i | i <;>
    exact ofAdd_eq_one.trans decide_eq_true_iff.symm

private lemma gcd_eight_cases (n : ℕ) :
    n.gcd 8 = 1 ∨ n.gcd 8 = 2 ∨ n.gcd 8 = 4 ∨ n.gcd 8 = 8 := by
  have hdvd : n.gcd 8 ∣ 8 := Nat.gcd_dvd_right n 8
  have hle : n.gcd 8 ≤ 8 := Nat.le_of_dvd (by decide) hdvd
  have hpos : 0 < n.gcd 8 := Nat.gcd_pos_of_pos_right n (by decide)
  interval_cases h : n.gcd 8 <;> omega

private lemma card_q16_pow_parity_eq_one (n : ℕ) :
    Nat.card {q : QuaternionGroup 4 // q ^ n = 1 ∧ q16Parity q = 1} =
      n.gcd 4 + if 4 ∣ n then 4 else 0 := by
  have hgcd (q : QuaternionGroup 4) : q ^ n = 1 ↔ q ^ (n.gcd 8) = 1 :=
    Monoid.mem_powSolSet_iff.symm.trans
      ((Set.ext_iff.mp (Monoid.powSolSet_eq_powSolSet_gcd_of_forall_pow_eq_one q16_pow_eight n)
        q).trans Monoid.mem_powSolSet_iff)
  have heq : Nat.card {q : QuaternionGroup 4 // q ^ n = 1 ∧ q16Parity q = 1} =
      (Finset.univ.filter fun s : ZMod 8 ⊕ ZMod 8 ↦
        q16SumPowEqOne (n.gcd 8) s = true ∧ q16SumParityZero s = true).card := by
    rw [card_filter_eq_natCard]
    exact Nat.card_congr
      ⟨fun ⟨q, hqn, hp⟩ ↦ ⟨q16EquivSum q, (q16_pow_eq_one_iff_sum q _).mp ((hgcd q).mp hqn),
        (q16Parity_eq_one_iff_sum q).mp hp⟩,
       fun ⟨s, hs, hp⟩ ↦ ⟨q16EquivSum.symm s,
        (hgcd _).mpr ((q16_pow_eq_one_iff_sum _ _).mpr (by simpa using hs)),
        (q16Parity_eq_one_iff_sum _).mpr (by simpa using hp)⟩,
       fun ⟨q, _, _⟩ ↦ Subtype.ext (q16EquivSum.symm_apply_apply q),
       fun ⟨s, _, _⟩ ↦ Subtype.ext (q16EquivSum.apply_symm_apply s)⟩
  have h4 : (4 ∣ n) ↔ (4 ∣ n.gcd 8) :=
    ⟨fun h ↦ Nat.dvd_gcd h (by decide), fun h ↦ h.trans (Nat.gcd_dvd_left n 8)⟩
  have hg4 : n.gcd 4 = (n.gcd 8).gcd 4 := by
    rw [Nat.gcd_assoc, show Nat.gcd 8 4 = 4 by decide]
  rw [heq]; simp only [h4, hg4]
  rcases gcd_eight_cases n with h | h | h | h <;> rw [h] <;> decide

private lemma card_q16_pow_parity_ne_one (n : ℕ) :
    Nat.card {q : QuaternionGroup 4 // q ^ n = 1 ∧ q16Parity q ≠ 1} =
      (if 8 ∣ n then 4 else 0) + (if 4 ∣ n then 4 else 0) := by
  have hsum := natCard_subtype_split (fun q : QuaternionGroup 4 ↦ q ^ n = 1)
    (fun q ↦ q16Parity q = 1)
  change Nat.card {q : QuaternionGroup 4 // q ^ n = 1 ∧ q16Parity q = 1} +
    Nat.card {q : QuaternionGroup 4 // q ^ n = 1 ∧ q16Parity q ≠ 1} =
    Monoid.exponentType (QuaternionGroup 4) n at hsum
  rw [QuaternionGroup.exponentType_eq 4 n, card_q16_pow_parity_eq_one n,
    show 2 * 4 = 8 from rfl] at hsum
  have hsplit : n.gcd 8 = n.gcd 4 + if 8 ∣ n then 4 else 0 := by
    have h8 : (8 ∣ n) ↔ n.gcd 8 = 8 :=
      ⟨fun h ↦ Nat.gcd_eq_right h, fun h ↦ h ▸ Nat.gcd_dvd_left n 8⟩
    have hg4 : n.gcd 4 = (n.gcd 8).gcd 4 := by
      rw [Nat.gcd_assoc, show Nat.gcd 8 4 = 4 by decide]
    simp only [h8, hg4]; rcases gcd_eight_cases n with h | h | h | h <;> rw [h] <;> decide
  rw [hsplit] at hsum; split_ifs at hsum ⊢ <;> omega

private lemma card_s2Right_act_eq_one (n : ℕ) :
    Nat.card {k : S2Right // k ^ n = 1 ∧ s2ActHom k = 1} =
      n.gcd 3 * (n.gcd 4 + if 4 ∣ n then 4 else 0) := by
  let e : {k : S2Right // k ^ n = 1 ∧ s2ActHom k = 1} ≃
      Monoid.powSolSet n (Multiplicative (ZMod 3)) ×
        {q : QuaternionGroup 4 // q ^ n = 1 ∧ q16Parity q = 1} :=
    ⟨fun ⟨⟨cOut, ⟨cIn, q⟩⟩, hkn, hact⟩ ↦
      let h12 := (zmod3_mul_zmod2_units7_eq_one_iff cOut (q16Parity q)).mp hact
      have hker : (⟨cIn, q⟩ : S2RightMid).right ∈
          (SemidirectProduct.signInvAction (N := Multiplicative (ZMod 3)) q16Parity).ker :=
        MonoidHom.mem_ker.mpr (SemidirectProduct.signInvAction_apply_of_eq_one q16Parity h12.2)
      have hmid : (⟨cIn, q⟩ : S2RightMid) ^ n = 1 := by simpa using congrArg Prod.snd hkn
      ⟨⟨cIn, by
          have hl := ((SemidirectProduct.pow_eq_one_iff ⟨cIn, q⟩ n).mp hmid).1
          rwa [SemidirectProduct.pow_of_mem_ker hker] at hl⟩,
       ⟨q, ((SemidirectProduct.pow_eq_one_iff ⟨cIn, q⟩ n).mp hmid).2, h12.2⟩⟩,
     fun ⟨⟨cIn, hc⟩, ⟨q, hqn, hqp⟩⟩ ↦ ⟨(1, ⟨cIn, q⟩), by
      rw [Prod.pow_mk]; refine (Prod.mk.injEq _ _ _ _).mpr ⟨one_pow n, ?_⟩
      have hker : (⟨cIn, q⟩ : S2RightMid).right ∈
          (SemidirectProduct.signInvAction (N := Multiplicative (ZMod 3)) q16Parity).ker :=
        MonoidHom.mem_ker.mpr (SemidirectProduct.signInvAction_apply_of_eq_one q16Parity hqp)
      rw [SemidirectProduct.pow_of_mem_ker hker]; exact SemidirectProduct.ext hc hqn,
      (zmod3_mul_zmod2_units7_eq_one_iff 1 (q16Parity q)).mpr ⟨rfl, hqp⟩⟩,
     fun ⟨⟨cOut, ⟨_, q⟩⟩, _, hact⟩ ↦ by
      obtain ⟨rfl, _⟩ := (zmod3_mul_zmod2_units7_eq_one_iff cOut (q16Parity q)).mp hact; rfl,
     fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, ← Monoid.exponentType_def,
    Monoid.exponentType_multiplicative_zmod 3 n, card_q16_pow_parity_eq_one]

/-- Tabulated exponent type $e_{S_2}(d) = |S_d(S_2)|$ on the sixteen positive divisors of $168$
(returning $0$ when $d$ is not a positive divisor of $168$). -/
@[expose] def tableExpS2 (d : ℕ) : ℕ :=
  match d with
  | 1 => 1 | 2 => 2 | 3 => 45 | 4 => 92 | 6 => 90 | 7 => 7 | 8 => 176 | 12 => 612
  | 14 => 14 | 21 => 63 | 24 => 864 | 28 => 140 | 42 => 126 | 56 => 224 | 84 => 756 | 168 => 1008
  | _ => 0

private lemma s2_exponentType_formula (n : ℕ) :
    Monoid.exponentType S2 n =
      let p1 := n.gcd 4 + if 4 ∣ n then 4 else 0
      let p2 := (if 8 ∣ n then 4 else 0) + (if 4 ∣ n then 4 else 0)
      let totK := n.gcd 3 * (n.gcd 3 * p1 + 3 * p2)
      let n1 := n.gcd 3 * p1
      n.gcd 7 * n1 + 7 * (totK - n1) := by
  have : Finite S2RightMid := Finite.of_equiv
    (Multiplicative (ZMod 3) × QuaternionGroup 4) SemidirectProduct.equivProd.symm
  rw [zmod7Semidirect_exponentType s2ActHom n]
  have hsum := natCard_subtype_split (fun k : S2Right ↦ k ^ n = 1) (fun k ↦ s2ActHom k = 1)
  change Nat.card {k : S2Right // k ^ n = 1 ∧ s2ActHom k = 1} +
    Nat.card {k : S2Right // k ^ n = 1 ∧ s2ActHom k ≠ 1} = Monoid.exponentType S2Right n at hsum
  have htot : Monoid.exponentType S2Right n =
      n.gcd 3 * (n.gcd 3 * (n.gcd 4 + if 4 ∣ n then 4 else 0) +
        3 * ((if 8 ∣ n then 4 else 0) + (if 4 ∣ n then 4 else 0))) := by
    rw [Monoid.exponentType_prod, Monoid.exponentType_multiplicative_zmod 3 n,
      SemidirectProduct.exponentType_signInvAction q16Parity n,
      Monoid.exponentType_multiplicative_zmod 3 n, natCard_multiplicative_zmod 3]
    change n.gcd 3 * (n.gcd 3 * Nat.card {q : QuaternionGroup 4 // q ^ n = 1 ∧ q16Parity q = 1} +
      3 * Nat.card {q : QuaternionGroup 4 // q ^ n = 1 ∧ q16Parity q ≠ 1}) = _
    rw [card_q16_pow_parity_eq_one, card_q16_pow_parity_ne_one]
  rw [card_s2Right_act_eq_one n] at hsum ⊢
  rw [htot] at hsum; dsimp only; omega

/-- Exact exponent type $e_{S_2}(d) = \mathrm{tableExpS2}(d)$ on every divisor $d \mid 168$. -/
theorem s2_exponentType {d : ℕ} (hd : d ∣ 168) :
    Monoid.exponentType S2 d = tableExpS2 d := by
  rw [s2_exponentType_formula]
  rcases dvd_168_cases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact exponent type of `S2` for every $n \in \mathbb{N}$ via $\gcd(n, 168)$. -/
theorem s2_exponentType_eq (n : ℕ) :
    Monoid.exponentType S2 n = tableExpS2 (n.gcd 168) := by
  rw [Monoid.exponentType_eq_gcd_of_forall_pow_eq_one s2_pow_168 n]
  exact s2_exponentType (Nat.gcd_dvd_right n 168)

/-- The group exponent of $S_2 = C_7 \rtimes (C_3 \times (C_3 \rtimes Q_{16}))$ equals $168$. -/
theorem s2_exponent : Monoid.exponent S2 = 168 := by
  have hEdvd : Monoid.exponent S2 ∣ 168 := Monoid.exponent_dvd_of_forall_pow_eq_one s2_pow_168
  have hEcard : Monoid.exponentType S2 (Monoid.exponent S2) = 1008 := by
    rw [Monoid.exponentType_def]
    have huniv : Monoid.powSolSet (Monoid.exponent S2) S2 = Set.univ := by
      ext x
      simp only [Monoid.mem_powSolSet_iff, Set.mem_univ, iff_true]
      exact Monoid.pow_exponent_eq_one x
    rw [huniv, Nat.card_congr (Equiv.Set.univ S2), s2_natCard]
  rw [s2_exponentType hEdvd] at hEcard
  rcases dvd_168_cases hEdvd with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first | exact h | (exfalso; rw [h] at hEcard; revert hEcard; decide)

end FactorS2

end MullerOrderType

end
