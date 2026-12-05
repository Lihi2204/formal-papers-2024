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
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.Algebra.Field.ZMod

/-!
# Solvable Factor $S_3$ of $G$ in Müller's Order-Type Counterexample

This module constructs the third finite solvable building-block group
$S_3 = C_7 \rtimes (((C_4 \times D_8) \rtimes C_2) \rtimes C_3)$ (`SmallGroup(1344, 6967)`) in
$G = S_1 \times S_2 \times S_3$ of Peter Müller's counterexample (`arXiv:2408.07732v1`) to John G.
Thompson's order-type solvability question, realized via an involutive automorphism `s3Sigma` on
`Multiplicative (ZMod 4) × DihedralGroup 4`, an order-$3$ automorphism `s3Tau` on the Sylow
$2$-subgroup `S3Sylow2` of order $64$, and an affine unit character `s3ActHom` into
$(\mathbb{Z}/7\mathbb{Z})^\times$, and establishes its cardinality $1344$, solvability, exact group
exponent $84$, universal power bound $g^{168} = 1$, and exact exponent type $e_{S_3}(n)$ for all
$n \in \mathbb{N}$.

## Main declarations

- `MullerOrderType.S3Base`, `MullerOrderType.s3Sigma`, `MullerOrderType.s3Sigma_sq`,
  `MullerOrderType.S3Sylow2`, `MullerOrderType.s3Tau`, `MullerOrderType.s3Tau_cube`,
  `MullerOrderType.S3Right`, `MullerOrderType.s3ActHom`, `MullerOrderType.S3`,
  `MullerOrderType.instFiniteS3`, `MullerOrderType.s3_natCard`, `MullerOrderType.s3_isSolvable`,
  `MullerOrderType.s3_pow_84`, `MullerOrderType.s3_pow_168`, `MullerOrderType.tableExpS3`,
  `MullerOrderType.s3_exponentType`, `MullerOrderType.s3_exponentType_eq`,
  `MullerOrderType.s3_exponent`.

## Source correspondence

- `order_type.tex`:
  - Table 1 (lines 67–81), row $S_3$: `MullerOrderType.S3`, `MullerOrderType.s3_natCard`.
  - Section 2 (lines 100–136), solvability, exact exponent $84$, universal exponent $168$, and exact
    values of $e_{S_3}(d)$ across divisors $d \mid 168$: `MullerOrderType.s3_isSolvable`,
    `MullerOrderType.s3_pow_84`, `MullerOrderType.s3_pow_168`, `MullerOrderType.tableExpS3`,
    `MullerOrderType.s3_exponentType`, `MullerOrderType.s3_exponentType_eq`,
    `MullerOrderType.s3_exponent`.

## Formalization Notes

None.
-/

public section

namespace MullerOrderType

/-! ### 1. Counting and Affine-Extension Helpers -/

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

private lemma zmod2_mul_zmod3_units7_eq_one_iff (c₂ : Multiplicative (ZMod 2))
    (c₃ : Multiplicative (ZMod 3)) :
    zmod2ToUnits7 c₂ * zmod3ToUnits7 c₃ = 1 ↔ c₂ = 1 ∧ c₃ = 1 := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective c₂
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective c₃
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

/-! ### 2. The Solvable Factor $S_3 = C_7 \rtimes (((C_4 \times D_8) \rtimes C_2) \rtimes C_3)$
(`SmallGroup(1344, 6967)`) -/

section FactorS3

/-- Base normal factor $B = C_4 \times D_8$ of order $32$ inside the Sylow $2$-subgroup of $S_3$. -/
abbrev S3Base : Type := Multiplicative (ZMod 4) × DihedralGroup 4

private def s3SigmaFun : S3Base → S3Base
  | (c, .r i) => (c⁻¹, .r (-i))
  | (c, .sr i) => (Multiplicative.ofAdd (2 - Multiplicative.toAdd c), .sr (-i))

private lemma s3SigmaFun_involutive (b : S3Base) : s3SigmaFun (s3SigmaFun b) = b := by
  rcases b with ⟨c, i | i⟩
  · exact Prod.ext (inv_inv c) (congrArg DihedralGroup.r (neg_neg i))
  · exact Prod.ext
      (Multiplicative.toAdd.injective (by change 2 - (2 - Multiplicative.toAdd c) = _; ring))
      (congrArg DihedralGroup.sr (neg_neg i))

/-- Involutive group automorphism $\sigma \in \mathrm{Aut}(C_4 \times D_8)$ sending
`(ofAdd c, r i) ↦ (ofAdd (-c), r (-i))` and `(ofAdd c, sr i) ↦ (ofAdd (2 - c), sr (-i))`. -/
def s3Sigma : MulAut S3Base where
  toFun := s3SigmaFun
  invFun := s3SigmaFun
  left_inv := s3SigmaFun_involutive
  right_inv := s3SigmaFun_involutive
  map_mul' := by
    rintro ⟨c₁, i₁ | i₁⟩ ⟨c₂, i₂ | i₂⟩
    · exact Prod.ext (mul_inv c₁ c₂) (congrArg DihedralGroup.r (neg_add i₁ i₂))
    · refine Prod.ext (Multiplicative.toAdd.injective ?_) (congrArg DihedralGroup.sr (by ring))
      change 2 - (Multiplicative.toAdd c₁ + Multiplicative.toAdd c₂) =
        -Multiplicative.toAdd c₁ + (2 - Multiplicative.toAdd c₂); ring
    · refine Prod.ext (Multiplicative.toAdd.injective ?_)
        (congrArg DihedralGroup.sr (neg_add i₁ i₂))
      change 2 - (Multiplicative.toAdd c₁ + Multiplicative.toAdd c₂) =
        2 - Multiplicative.toAdd c₁ + -Multiplicative.toAdd c₂; ring
    · refine Prod.ext (Multiplicative.toAdd.injective ?_) (congrArg DihedralGroup.r (by ring))
      change -(Multiplicative.toAdd c₁ + Multiplicative.toAdd c₂) =
        2 - Multiplicative.toAdd c₁ + (2 - Multiplicative.toAdd c₂)
      calc -(Multiplicative.toAdd c₁ + Multiplicative.toAdd c₂)
          = (4 : ZMod 4) - (Multiplicative.toAdd c₁ + Multiplicative.toAdd c₂) := by
              rw [show (4 : ZMod 4) = 0 from rfl, zero_sub]
        _ = 2 - Multiplicative.toAdd c₁ + (2 - Multiplicative.toAdd c₂) := by ring

/-- Definitional expansion of `s3Sigma`. -/
theorem s3Sigma_def (b : S3Base) :
    s3Sigma b =
      match b with
      | (c, .r i) => (c⁻¹, .r (-i))
      | (c, .sr i) => (Multiplicative.ofAdd (2 - Multiplicative.toAdd c), .sr (-i)) := by rfl

@[simp, grind =]
theorem s3Sigma_r (c : Multiplicative (ZMod 4)) (i : ZMod 4) :
    s3Sigma (c, .r i) = (c⁻¹, .r (-i)) := by rfl

@[simp, grind =]
theorem s3Sigma_sr (c : Multiplicative (ZMod 4)) (i : ZMod 4) :
    s3Sigma (c, .sr i) = (Multiplicative.ofAdd (2 - Multiplicative.toAdd c), .sr (-i)) := by rfl

/-- The automorphism `s3Sigma` is an involution (`s3Sigma ^ 2 = 1`). -/
theorem s3Sigma_sq : s3Sigma ^ 2 = 1 := by ext b : 1; exact s3SigmaFun_involutive b

/-- The Sylow $2$-subgroup $(C_4 \times D_8) \rtimes C_2$ of order $64$ in $S_3$. -/
abbrev S3Sylow2 : Type :=
  S3Base ⋊[SemidirectProduct.involutionAction (MonoidHom.id _) s3Sigma s3Sigma_sq]
    Multiplicative (ZMod 2)

private abbrev Q16Coord := ZMod 4 × Bool × ZMod 2
private abbrev C64Coord := ZMod 4 × Bool × ZMod 4 × ZMod 2

private def s3Sylow2ToCoord (p : S3Sylow2) : C64Coord :=
  match p.left.2 with
  | .r i => (Multiplicative.toAdd p.left.1, false, i, Multiplicative.toAdd p.right)
  | .sr i => (Multiplicative.toAdd p.left.1, true, i, Multiplicative.toAdd p.right)

private def s3Sylow2OfCoord (x : C64Coord) : S3Sylow2 :=
  ⟨(Multiplicative.ofAdd x.1, if x.2.1 then .sr x.2.2.1 else .r x.2.2.1),
    Multiplicative.ofAdd x.2.2.2⟩

private lemma s3Sylow2OfCoord_toCoord (p : S3Sylow2) :
    s3Sylow2OfCoord (s3Sylow2ToCoord p) = p := by rcases p with ⟨⟨c, i | i⟩, e⟩ <;> rfl

private lemma s3Sylow2ToCoord_ofCoord (x : C64Coord) :
    s3Sylow2ToCoord (s3Sylow2OfCoord x) = x := by rcases x with ⟨c, (_ | _), i, e⟩ <;> rfl

private def s3Sylow2Equiv : S3Sylow2 ≃ C64Coord :=
  ⟨s3Sylow2ToCoord, s3Sylow2OfCoord, s3Sylow2OfCoord_toCoord, s3Sylow2ToCoord_ofCoord⟩

private def qMul (q₁ q₂ : Q16Coord) : Q16Coord :=
  let c₂' : ZMod 4 := if q₁.2.2 = 0 then q₂.1 else if q₂.2.1 then 2 - q₂.1 else -q₂.1
  (q₁.1 + c₂', bne q₁.2.1 q₂.2.1, q₁.2.2 + q₂.2.2)

private def signMul1 (q₂ : Q16Coord) : ZMod 4 := if q₂.2.1 then -1 else 1
private def signMul2 (q₁ : Q16Coord) : ZMod 4 := if q₁.2.2 = 0 then 1 else -1

private def c64Mul (x y : C64Coord) : C64Coord :=
  let q₁ : Q16Coord := (x.1, x.2.1, x.2.2.2)
  let q₂ : Q16Coord := (y.1, y.2.1, y.2.2.2)
  let q := qMul q₁ q₂
  (q.1, q.2.1, signMul1 q₂ * x.2.2.1 + signMul2 q₁ * y.2.2.1, q.2.2)

private lemma s3Sylow2ToCoord_mul (p₁ p₂ : S3Sylow2) :
    s3Sylow2ToCoord (p₁ * p₂) = c64Mul (s3Sylow2ToCoord p₁) (s3Sylow2ToCoord p₂) := by
  rcases p₁ with ⟨⟨c₁, g₁⟩, e₁⟩
  rcases p₂ with ⟨⟨c₂, g₂⟩, e₂⟩
  by_cases he : e₁ = 1
  · subst he
    have hact : SemidirectProduct.involutionAction (MonoidHom.id (Multiplicative (ZMod 2)))
        s3Sigma s3Sigma_sq 1 = 1 :=
      SemidirectProduct.involutionAction_apply_of_eq_one _ _ _ rfl
    rcases g₁ with i₁ | i₁ <;> rcases g₂ with i₂ | i₂ <;>
      simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, hact, MulAut.one_apply,
        Prod.mk_mul_mk, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, s3Sylow2ToCoord, toAdd_mul, toAdd_one, c64Mul, qMul, signMul1,
        signMul2, ↓reduceIte, Bool.false_bne, Bool.true_bne, Bool.false_eq_true] <;>
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by ring) rfl))
  · have hact : SemidirectProduct.involutionAction (MonoidHom.id (Multiplicative (ZMod 2)))
        s3Sigma s3Sigma_sq e₁ = s3Sigma :=
      SemidirectProduct.involutionAction_apply_of_ne_one _ _ _ he
    have he0 : Multiplicative.toAdd e₁ ≠ 0 := fun h ↦ he (Multiplicative.toAdd.injective h)
    rcases g₁ with i₁ | i₁ <;> rcases g₂ with i₂ | i₂ <;>
      simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, hact, s3Sigma_r,
        s3Sigma_sr, Prod.mk_mul_mk, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, s3Sylow2ToCoord, toAdd_mul, toAdd_inv,
        toAdd_ofAdd, c64Mul, qMul, signMul1, signMul2, he0, ↓reduceIte, Bool.false_bne,
        Bool.true_bne, Bool.false_eq_true] <;>
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by ring) rfl))

private def qTau (q : Q16Coord) : Q16Coord :=
  let c := q.1; let t := q.2.1; let e := q.2.2
  let c' : ZMod 4 :=
    if (t.toNat + e.val) % 2 = 0 then c - ((c.val % 2 : ℕ) : ZMod 4) + (t.toNat : ZMod 4)
    else c + ((c.val % 2 : ℕ) : ZMod 4) - (t.toNat : ZMod 4)
  (c', decide ((c.val + e.val) % 2 = 1), ((c.val + t.toNat : ℕ) : ZMod 2))

private def signTau (q : Q16Coord) : ZMod 4 :=
  if (q.1.val + q.2.1.toNat + q.2.2.val) % 2 = 1 then -1 else 1

private def c64Tau (x : C64Coord) : C64Coord :=
  let q : Q16Coord := (x.1, x.2.1, x.2.2.2)
  let q' := qTau q
  (q'.1, q'.2.1, signTau q * x.2.2.1, q'.2.2)

private lemma qTau_cube : ∀ q : Q16Coord, qTau (qTau (qTau q)) = q := by decide

private lemma signTau_cube :
    ∀ q : Q16Coord, signTau (qTau (qTau q)) * (signTau (qTau q) * signTau q) = 1 := by decide

private lemma c64Tau_cube (x : C64Coord) : c64Tau (c64Tau (c64Tau x)) = x := by
  rcases x with ⟨c, t, i, e⟩
  let q : Q16Coord := (c, t, e)
  have hq := qTau_cube q; have hs := signTau_cube q
  dsimp only [c64Tau]
  have hq1 : ((qTau q).1, (qTau q).2.1, (qTau q).2.2) = qTau q := rfl
  have hq2 : ((qTau (qTau q)).1, (qTau (qTau q)).2.1, (qTau (qTau q)).2.2) = qTau (qTau q) := rfl
  rw [hq1, hq2, hq, ← mul_assoc, ← mul_assoc, mul_assoc (signTau (qTau (qTau q))), hs, one_mul]

private lemma qTau_mul (q₁ q₂ : Q16Coord) :
    qTau (qMul q₁ q₂) = qMul (qTau q₁) (qTau q₂) := by
  rcases q₁ with ⟨c₁, t₁, e₁⟩
  fin_cases c₁ <;> fin_cases t₁ <;> fin_cases e₁ <;> revert q₂ <;> decide

private lemma signTau_mul1 (q₁ q₂ : Q16Coord) :
    signTau (qMul q₁ q₂) * signMul1 q₂ = signMul1 (qTau q₂) * signTau q₁ := by
  rcases q₁ with ⟨c₁, t₁, e₁⟩
  fin_cases c₁ <;> fin_cases t₁ <;> fin_cases e₁ <;> revert q₂ <;> decide

private lemma signTau_mul2 (q₁ q₂ : Q16Coord) :
    signTau (qMul q₁ q₂) * signMul2 q₁ = signMul2 (qTau q₁) * signTau q₂ := by
  rcases q₁ with ⟨c₁, t₁, e₁⟩
  fin_cases c₁ <;> fin_cases t₁ <;> fin_cases e₁ <;> revert q₂ <;> decide

private lemma c64Tau_mul (x y : C64Coord) :
    c64Tau (c64Mul x y) = c64Mul (c64Tau x) (c64Tau y) := by
  rcases x with ⟨c₁, t₁, i₁, e₁⟩; rcases y with ⟨c₂, t₂, i₂, e₂⟩
  let q₁ : Q16Coord := (c₁, t₁, e₁); let q₂ : Q16Coord := (c₂, t₂, e₂)
  dsimp only [c64Mul, c64Tau]
  have h1 : ((qMul q₁ q₂).1, (qMul q₁ q₂).2.1, (qMul q₁ q₂).2.2) = qMul q₁ q₂ := rfl
  have h2 : ((qTau q₁).1, (qTau q₁).2.1, (qTau q₁).2.2) = qTau q₁ := rfl
  have h3 : ((qTau q₂).1, (qTau q₂).2.1, (qTau q₂).2.2) = qTau q₂ := rfl
  rw [h1, h2, h3, qTau_mul q₁ q₂]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  calc signTau (qMul q₁ q₂) * (signMul1 q₂ * i₁ + signMul2 q₁ * i₂)
      = (signTau (qMul q₁ q₂) * signMul1 q₂) * i₁ +
          (signTau (qMul q₁ q₂) * signMul2 q₁) * i₂ := by ring
    _ = signMul1 (qTau q₂) * (signTau q₁ * i₁) +
          signMul2 (qTau q₁) * (signTau q₂ * i₂) := by
        rw [signTau_mul1 q₁ q₂, signTau_mul2 q₁ q₂]; ring

private def s3TauFun (p : S3Sylow2) : S3Sylow2 := s3Sylow2OfCoord (c64Tau (s3Sylow2ToCoord p))

private lemma s3TauFun_cube (p : S3Sylow2) : s3TauFun (s3TauFun (s3TauFun p)) = p := by
  simp only [s3TauFun, s3Sylow2ToCoord_ofCoord, c64Tau_cube, s3Sylow2OfCoord_toCoord]

/-- Order-$3$ group automorphism $\tau \in \mathrm{Aut}((C_4 \times D_8) \rtimes C_2)$ (`S3Sylow2`)
satisfying $\tau^3 = 1$. -/
def s3Tau : MulAut S3Sylow2 where
  toFun := s3TauFun
  invFun p := s3TauFun (s3TauFun p)
  left_inv := s3TauFun_cube
  right_inv := s3TauFun_cube
  map_mul' p₁ p₂ := by
    have h (a b : C64Coord) :
        s3Sylow2OfCoord (c64Mul a b) = s3Sylow2OfCoord a * s3Sylow2OfCoord b :=
      s3Sylow2Equiv.injective (by
        change s3Sylow2ToCoord _ = s3Sylow2ToCoord _
        rw [s3Sylow2ToCoord_ofCoord, s3Sylow2ToCoord_mul, s3Sylow2ToCoord_ofCoord,
          s3Sylow2ToCoord_ofCoord])
    simp only [s3TauFun, s3Sylow2ToCoord_mul, c64Tau_mul, h]

private lemma s3Tau_apply_eq (p : S3Sylow2) : s3Tau p = s3TauFun p := rfl

private lemma sign_ite_mul_zmod4 (P : Prop) [Decidable P] (j : ZMod 4) :
    (if P then (-1 : ZMod 4) else 1) * j = if P then -j else j := by
  split_ifs <;> simp

/-- Explicit closed-form coordinate formula for `s3Tau`. -/
theorem s3Tau_def (p : S3Sylow2) :
    s3Tau p =
      let cAdd : ZMod 4 := Multiplicative.toAdd p.left.1
      let cVal : ℕ := cAdd.val
      let t : Bool := match p.left.2 with | .r _ => false | .sr _ => true
      let i : ZMod 4 := match p.left.2 with | .r i => i | .sr i => i
      let eVal : ℕ := (Multiplicative.toAdd p.right).val
      let c' : Multiplicative (ZMod 4) :=
        if (t.toNat + eVal) % 2 = 0 then
          Multiplicative.ofAdd (cAdd - ((cVal % 2 : ℕ) : ZMod 4) + (t.toNat : ZMod 4))
        else
          Multiplicative.ofAdd (cAdd + ((cVal % 2 : ℕ) : ZMod 4) - (t.toNat : ZMod 4))
      let t' : Bool := decide ((cVal + eVal) % 2 = 1)
      let i' : ZMod 4 := if (cVal + t.toNat + eVal) % 2 = 1 then -i else i
      let g' : DihedralGroup 4 := if t' then .sr i' else .r i'
      let e' : Multiplicative (ZMod 2) := Multiplicative.ofAdd (((cVal + t.toNat : ℕ) : ZMod 2))
      ⟨(c', g'), e'⟩ := by
  rw [s3Tau_apply_eq]
  rcases p with ⟨⟨c, i | i⟩, e⟩ <;>
    (dsimp only [s3TauFun, s3Sylow2ToCoord, c64Tau, qTau, signTau, s3Sylow2OfCoord];
     refine SemidirectProduct.ext (Prod.ext (apply_ite Multiplicative.ofAdd _ _ _) ?_) rfl;
     rw [sign_ite_mul_zmod4];
     rfl)

/-- The automorphism `s3Tau` satisfies `s3Tau ^ 3 = 1`. -/
theorem s3Tau_cube : s3Tau ^ 3 = 1 := by
  ext p : 1
  simp only [pow_succ', pow_zero, MulAut.one_apply, MulAut.mul_apply, s3Tau_apply_eq, s3TauFun_cube]

/-- The right factor $(((C_4 \times D_8) \rtimes C_2) \rtimes C_3)$ of order $192$ in $S_3$. -/
abbrev S3Right : Type :=
  S3Sylow2 ⋊[SemidirectProduct.orderThreeAction (MonoidHom.id _) s3Tau s3Tau_cube]
    Multiplicative (ZMod 3)

private def d8IndexParity : DihedralGroup 4 →* Multiplicative (ZMod 2) where
  toFun
    | .r i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i)
    | .sr i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i)
  map_one' := by rw [DihedralGroup.one_def]; simp
  map_mul' := by
    let π := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
    have hsub (i j : ZMod 4) : π (j - i) = π i + π j := by
      rw [map_sub, sub_eq_add_neg, CharTwo.neg_eq, add_comm]
    rintro (i | i) (j | j)
    · simp only [DihedralGroup.r_mul_r, ← ofAdd_add, map_add]
    · simp only [DihedralGroup.r_mul_sr, ← ofAdd_add]
      exact congrArg Multiplicative.ofAdd (hsub i j)
    · simp only [DihedralGroup.sr_mul_r, ← ofAdd_add, map_add]
    · simp only [DihedralGroup.sr_mul_sr, ← ofAdd_add]
      exact congrArg Multiplicative.ofAdd (hsub i j)

private lemma d8IndexParity_ite (b : Bool) (j : ZMod 4) :
    d8IndexParity (if b then .sr j else .r j) =
      Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) j) := by cases b <;> rfl

private lemma d8IndexParity_s3Sigma (b : S3Base) :
    d8IndexParity (s3Sigma b).2 = d8IndexParity b.2 := by
  rcases b with ⟨c, i | i⟩ <;>
    simp only [s3Sigma_r, s3Sigma_sr, d8IndexParity, MonoidHom.coe_mk, OneHom.coe_mk, map_neg,
      CharTwo.neg_eq]

private def s3Sylow2Parity : S3Sylow2 →* Multiplicative (ZMod 2) where
  toFun p := d8IndexParity p.left.2
  map_one' := map_one d8IndexParity
  map_mul' p₁ p₂ := by
    change d8IndexParity (p₁.left.2 *
      ((SemidirectProduct.involutionAction (MonoidHom.id _) s3Sigma s3Sigma_sq p₁.right)
        p₂.left).2) = d8IndexParity p₁.left.2 * d8IndexParity p₂.left.2
    rw [map_mul]; congr 1
    by_cases he : p₁.right = 1
    · rw [SemidirectProduct.involutionAction_apply_of_eq_one _ _ _ he, MulAut.one_apply]
    · rw [SemidirectProduct.involutionAction_apply_of_ne_one _ _ _ he, d8IndexParity_s3Sigma]

private lemma s3Sylow2Parity_ofCoord (x : C64Coord) :
    s3Sylow2Parity (s3Sylow2OfCoord x) =
      Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x.2.2.1) := by
  change d8IndexParity (if x.2.1 then .sr x.2.2.1 else .r x.2.2.1) = _
  exact d8IndexParity_ite x.2.1 x.2.2.1

private lemma s3Sylow2Parity_s3Tau (p : S3Sylow2) :
    s3Sylow2Parity (s3Tau p) = s3Sylow2Parity p := by
  rw [s3Tau_apply_eq, s3TauFun, s3Sylow2Parity_ofCoord]
  conv_rhs => rw [← s3Sylow2OfCoord_toCoord p, s3Sylow2Parity_ofCoord]
  congr 1
  change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
      (signTau ((s3Sylow2ToCoord p).1, (s3Sylow2ToCoord p).2.1, (s3Sylow2ToCoord p).2.2.2) *
        (s3Sylow2ToCoord p).2.2.1) = _
  unfold signTau
  split_ifs <;> simp [CharTwo.neg_eq]

private def s3RightParity : S3Right →* Multiplicative (ZMod 2) where
  toFun g := s3Sylow2Parity g.left
  map_one' := map_one s3Sylow2Parity
  map_mul' g₁ g₂ := by
    have hpow : ∀ n : ℕ, ∀ p : S3Sylow2, s3Sylow2Parity ((s3Tau ^ n) p) = s3Sylow2Parity p :=
      fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih => intro p; rw [pow_succ', MulAut.mul_apply, s3Sylow2Parity_s3Tau, ih]
    change s3Sylow2Parity (g₁.left *
      (SemidirectProduct.orderThreeAction (MonoidHom.id _) s3Tau s3Tau_cube g₁.right) g₂.left) =
      s3Sylow2Parity g₁.left * s3Sylow2Parity g₂.left
    rw [map_mul, SemidirectProduct.orderThreeAction_def, MonoidHom.id_apply, hpow]

/-- Acting unit character `S3Right →* (ZMod 7)ˣ` sending `(p, c₃)` with dihedral index `i : ZMod 4`
to $(-1)^{i \bmod 2} \cdot 2^{c_3} \in (\mathbb{Z}/7\mathbb{Z})^\times$. -/
def s3ActHom : S3Right →* (ZMod 7)ˣ :=
  (zmod2ToUnits7.comp s3RightParity) * (zmod3ToUnits7.comp SemidirectProduct.rightHom)

/-- Explicit coordinate formula for `s3ActHom` in `ZMod 7`. -/
theorem s3ActHom_def (k : S3Right) :
    (s3ActHom k : ZMod 7) =
      (-1 : ZMod 7) ^ ((match k.left.left.2 with | .r i => i | .sr i => i).val % 2) *
        (2 : ZMod 7) ^ (Multiplicative.toAdd k.right).val := by
  have hval : ∀ i : ZMod 4,
      (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i).val = i.val % 2 := by decide
  change ((-1 : (ZMod 7)ˣ) ^ (Multiplicative.toAdd (d8IndexParity k.left.left.2)).val *
    units7Two ^ (Multiplicative.toAdd k.right).val : ZMod 7) = _
  rcases k.left.left.2 with i | i <;>
    (rw [show d8IndexParity _ =
        Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i) from rfl,
      toAdd_ofAdd, hval i]; simp [units7Two])

/-- Coordinate evaluation of `s3ActHom` on a semidirect-product pair `⟨p, c₃⟩`. -/
theorem s3ActHom_val (p : S3Sylow2) (c₃ : Multiplicative (ZMod 3)) :
    (s3ActHom ⟨p, c₃⟩ : ZMod 7) =
      (-1 : ZMod 7) ^ ((match p.left.2 with | .r i => i | .sr i => i).val % 2) *
        (2 : ZMod 7) ^ (Multiplicative.toAdd c₃).val :=
  s3ActHom_def ⟨p, c₃⟩

@[simp, grind =]
theorem s3ActHom_inl_val (p : S3Sylow2) :
    (s3ActHom (SemidirectProduct.inl p) : ZMod 7) =
      (-1 : ZMod 7) ^ ((match p.left.2 with | .r i => i | .sr i => i).val % 2) := by
  rw [show (SemidirectProduct.inl p : S3Right) = ⟨p, 1⟩ from rfl, s3ActHom_val]
  simp

@[simp, grind =]
theorem s3ActHom_inr_val (c₃ : Multiplicative (ZMod 3)) :
    (s3ActHom (SemidirectProduct.inr c₃) : ZMod 7) =
      (2 : ZMod 7) ^ (Multiplicative.toAdd c₃).val := by
  rw [show (SemidirectProduct.inr c₃ : S3Right) = ⟨1, c₃⟩ from rfl, s3ActHom_val]
  have h1 : (1 : S3Sylow2).left.2 = DihedralGroup.r 0 := DihedralGroup.one_def
  rw [h1]
  simp

/-- The solvable group $S_3 = C_7 \rtimes (((C_4 \times D_8) \rtimes C_2) \rtimes C_3)$
(`SmallGroup(1344, 6967)`), of order $1344$. -/
abbrev S3 : Type :=
  Multiplicative (ZMod 7) ⋊[(TauCeti.affineAction (ZMod 7)).comp s3ActHom] S3Right

/-- `S3` is a finite group. -/
instance instFiniteS3 : Finite S3 := by
  have : Finite S3Sylow2 := Finite.of_equiv C64Coord s3Sylow2Equiv.symm
  have : Finite S3Right :=
    Finite.of_equiv (S3Sylow2 × Multiplicative (ZMod 3)) SemidirectProduct.equivProd.symm
  exact Finite.of_equiv (Multiplicative (ZMod 7) × S3Right) SemidirectProduct.equivProd.symm

/-- The group `S3` has natural cardinality $1344$. -/
theorem s3_natCard : Nat.card S3 = 1344 := by
  rw [SemidirectProduct.card, SemidirectProduct.card, SemidirectProduct.card, Nat.card_prod,
    natCard_multiplicative_zmod 7, natCard_multiplicative_zmod 4, DihedralGroup.nat_card,
    natCard_multiplicative_zmod 2, natCard_multiplicative_zmod 3]

private lemma isSolvable_dihedralGroup_four : Group.IsSolvable (DihedralGroup 4) := by
  let reflHom : DihedralGroup 4 →* Multiplicative (ZMod 2) :=
    ⟨⟨fun | .r _ => 1 | .sr _ => Multiplicative.ofAdd 1, rfl⟩, by
      rintro (i | i) (j | j) <;>
        simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
          DihedralGroup.sr_mul_sr] <;> decide⟩
  have hnot (i : ZMod 4) (h : (.sr i : DihedralGroup 4) ∈ reflHom.ker) : False :=
    absurd h (by change Multiplicative.ofAdd (1 : ZMod 2) ≠ 1; decide)
  let rotEquiv : reflHom.ker ≃* Multiplicative (ZMod 4) :=
    ⟨⟨fun ⟨g, _⟩ ↦ match g with | .r i => Multiplicative.ofAdd i | .sr _ => 1,
      fun x ↦ ⟨.r (Multiplicative.toAdd x), rfl⟩,
      fun | ⟨.r _, _⟩ => rfl | ⟨.sr i, hg⟩ => (hnot i hg).elim, fun _ ↦ rfl⟩,
      fun | ⟨.r i, _⟩, ⟨.r j, _⟩ => ofAdd_add i j | ⟨.r _, _⟩, ⟨.sr j, h₂⟩ => (hnot j h₂).elim
          | ⟨.sr i, h₁⟩, _ => (hnot i h₁).elim⟩
  have : Group.IsSolvable reflHom.ker :=
    Group.isSolvable_of_isSolvable_injective (f := rotEquiv.toMonoidHom) rotEquiv.injective
  exact Group.isSolvable_of_ker_le_range reflHom.ker.subtype reflHom fun g hg ↦ ⟨⟨g, hg⟩, rfl⟩

/-- The group `S3` is solvable. -/
theorem s3_isSolvable : Group.IsSolvable S3 := by
  have : Group.IsSolvable (DihedralGroup 4) := isSolvable_dihedralGroup_four
  have : Group.IsSolvable S3Base := isSolvable_prod
  have : Group.IsSolvable S3Sylow2 := SemidirectProduct.isSolvable
  have : Group.IsSolvable S3Right := SemidirectProduct.isSolvable
  exact SemidirectProduct.isSolvable

private def c64One : C64Coord := (0, false, 0, 0)

private def c64Pow (x : C64Coord) : ℕ → C64Coord
  | 0 => c64One
  | n + 1 => c64Mul (c64Pow x n) x

private lemma s3Sylow2ToCoord_pow (p : S3Sylow2) (n : ℕ) :
    s3Sylow2ToCoord (p ^ n) = c64Pow (s3Sylow2ToCoord p) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, s3Sylow2ToCoord_mul, ih]; rfl

private lemma c64Pow_four : ∀ x : C64Coord, c64Pow x 4 = c64One := by decide

private lemma s3Sylow2_pow_four (p : S3Sylow2) : p ^ 4 = 1 :=
  s3Sylow2Equiv.injective ((s3Sylow2ToCoord_pow p 4).trans (c64Pow_four _))

private def s3Norm (p : S3Sylow2) : S3Sylow2 := p * s3Tau p * (s3Tau ^ 2) p

private def c64Norm (x : C64Coord) : C64Coord :=
  c64Mul (c64Mul x (c64Tau x)) (c64Tau (c64Tau x))

private lemma s3Sylow2ToCoord_norm (p : S3Sylow2) :
    s3Sylow2ToCoord (s3Norm p) = c64Norm (s3Sylow2ToCoord p) := by
  have htau (q : S3Sylow2) : s3Sylow2ToCoord (s3Tau q) = c64Tau (s3Sylow2ToCoord q) :=
    s3Sylow2ToCoord_ofCoord _
  simp only [s3Norm, sq, MulAut.mul_apply, s3Sylow2ToCoord_mul, htau, c64Norm]

private lemma s3Right_cube_of_right_one (p : S3Sylow2) :
    (⟨p, Multiplicative.ofAdd (1 : ZMod 3)⟩ : S3Right) ^ 3 = SemidirectProduct.inl (s3Norm p) := by
  have h11 : Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd (1 : ZMod 3) =
      Multiplicative.ofAdd (2 : ZMod 3) := by decide
  have h21 : Multiplicative.ofAdd (2 : ZMod 3) * Multiplicative.ofAdd (1 : ZMod 3) = 1 := by decide
  change (⟨p, Multiplicative.ofAdd (1 : ZMod 3)⟩ : S3Right) ^ (2 + 1) = _
  rw [pow_succ, sq]; refine SemidirectProduct.ext ?_ (by simp [h11, h21])
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.left_inl, h11, SemidirectProduct.orderThreeAction_def, MonoidHom.id_apply,
    toAdd_ofAdd]
  rw [show (1 : ZMod 3).val = 1 from rfl, show (2 : ZMod 3).val = 2 from rfl, pow_one]; rfl

private lemma s3Right_pow_12 (k : S3Right) : k ^ 12 = 1 := by
  rcases k with ⟨p, c₃⟩; obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective c₃; fin_cases a
  · change (SemidirectProduct.inl p : S3Right) ^ 12 = 1
    rw [← map_pow, show 12 = 4 * 3 from rfl, pow_mul, s3Sylow2_pow_four, one_pow, map_one]
  · change (⟨p, Multiplicative.ofAdd (1 : ZMod 3)⟩ : S3Right) ^ 12 = 1
    rw [show 12 = 3 * 4 from rfl, pow_mul, s3Right_cube_of_right_one, ← map_pow,
      s3Sylow2_pow_four, map_one]
  · change (⟨p, Multiplicative.ofAdd (2 : ZMod 3)⟩ : S3Right) ^ 12 = 1
    have hinv_right : ((⟨p, Multiplicative.ofAdd (2 : ZMod 3)⟩ : S3Right)⁻¹).right =
        Multiplicative.ofAdd (1 : ZMod 3) := by simp only [SemidirectProduct.inv_right]; decide
    have hinv_eq : (⟨p, Multiplicative.ofAdd (2 : ZMod 3)⟩ : S3Right)⁻¹ =
        ⟨((⟨p, Multiplicative.ofAdd (2 : ZMod 3)⟩ : S3Right)⁻¹).left,
          Multiplicative.ofAdd (1 : ZMod 3)⟩ := SemidirectProduct.ext rfl hinv_right.symm
    have hinv12 : ((⟨p, Multiplicative.ofAdd (2 : ZMod 3)⟩ : S3Right)⁻¹) ^ 12 = 1 := by
      rw [hinv_eq, show 12 = 3 * 4 from rfl, pow_mul, s3Right_cube_of_right_one, ← map_pow,
        s3Sylow2_pow_four, map_one]
    rwa [inv_pow, inv_eq_one] at hinv12

/-- Every element of `S3` satisfies $g^{84} = 1$. -/
theorem s3_pow_84 (g : S3) : g ^ 84 = 1 :=
  zmod7Semidirect_pow_eq_one s3ActHom (by decide)
    (fun k ↦ by rw [show 84 = 12 * 7 from rfl, pow_mul, s3Right_pow_12, one_pow]) g

/-- Every element of `S3` satisfies $g^{168} = 1$. -/
theorem s3_pow_168 (g : S3) : g ^ 168 = 1 := by
  rw [show 168 = 84 * 2 from rfl, pow_mul, s3_pow_84, one_pow]

private lemma natCard_s3Sylow2_coord_pred (P : S3Sylow2 → Prop) (Q : C64Coord → Prop)
    [DecidablePred Q] (hiff : ∀ p : S3Sylow2, P p ↔ Q (s3Sylow2ToCoord p)) :
    Nat.card {p : S3Sylow2 // P p} = (Finset.univ.filter Q).card := by
  rw [card_filter_eq_natCard]
  exact Nat.card_congr ⟨fun ⟨p, hp⟩ ↦ ⟨s3Sylow2ToCoord p, (hiff p).mp hp⟩,
    fun ⟨x, hx⟩ ↦ ⟨s3Sylow2OfCoord x, (hiff _).mpr (by rwa [s3Sylow2ToCoord_ofCoord])⟩,
    fun ⟨p, _⟩ ↦ Subtype.ext (s3Sylow2OfCoord_toCoord p),
    fun ⟨x, _⟩ ↦ Subtype.ext (s3Sylow2ToCoord_ofCoord x)⟩

private def c64ParityZero (x : C64Coord) : Bool :=
  decide (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x.2.2.1 = 0)

private lemma s3Sylow2_pow_iff_gcd4 (q : S3Sylow2) (n : ℕ) :
    q ^ n = 1 ↔ c64Pow (s3Sylow2ToCoord q) (n.gcd 4) = c64One := by
  have hgcd : q ^ n = 1 ↔ q ^ (n.gcd 4) = 1 :=
    Monoid.mem_powSolSet_iff.symm.trans
      ((Set.ext_iff.mp (Monoid.powSolSet_eq_powSolSet_gcd_of_forall_pow_eq_one s3Sylow2_pow_four n)
        q).trans Monoid.mem_powSolSet_iff)
  rw [hgcd, ← s3Sylow2Equiv.apply_eq_iff_eq]
  exact Iff.of_eq (congrArg (· = c64One) (s3Sylow2ToCoord_pow q _))

private lemma gcd_four_cases (k : ℕ) : k.gcd 4 = 1 ∨ k.gcd 4 = 2 ∨ k.gcd 4 = 4 := by
  have hdvd : k.gcd 4 ∣ 4 := Nat.gcd_dvd_right k 4
  have hle : k.gcd 4 ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hpos : 0 < k.gcd 4 := Nat.gcd_pos_of_pos_right k (by decide)
  interval_cases h : k.gcd 4 <;> omega

private lemma card_s3Sylow2_pow_parity_eq_one (n : ℕ) :
    Nat.card {p : S3Sylow2 // p ^ n = 1 ∧ s3Sylow2Parity p = 1} =
      match n.gcd 4 with | 1 => 1 | 2 => 16 | _ => 32 := by
  have hp_iff (p : S3Sylow2) : s3Sylow2Parity p = 1 ↔ c64ParityZero (s3Sylow2ToCoord p) = true := by
    conv_lhs => rw [← s3Sylow2OfCoord_toCoord p, s3Sylow2Parity_ofCoord]
    exact ofAdd_eq_one.trans decide_eq_true_iff.symm
  rw [natCard_s3Sylow2_coord_pred _
    (fun x : C64Coord ↦ c64Pow x (n.gcd 4) = c64One ∧ c64ParityZero x = true)
    (fun p ↦ and_congr (s3Sylow2_pow_iff_gcd4 p n) (hp_iff p))]
  rcases gcd_four_cases n with h | h | h <;> rw [h] <;> decide

private lemma card_s3Sylow2_pow (n : ℕ) :
    Nat.card {p : S3Sylow2 // p ^ n = 1} = match n.gcd 4 with | 1 => 1 | 2 => 28 | _ => 64 := by
  rw [natCard_s3Sylow2_coord_pred _ (fun x : C64Coord ↦ c64Pow x (n.gcd 4) = c64One)
    (fun p ↦ s3Sylow2_pow_iff_gcd4 p n)]
  rcases gcd_four_cases n with h | h | h <;> rw [h] <;> decide

private lemma card_s3Sylow2_norm_pow (m : ℕ) :
    Nat.card {p : S3Sylow2 // s3Norm p ^ m = 1} =
      match m.gcd 4 with | 1 => 4 | 2 => 16 | _ => 64 := by
  rw [natCard_s3Sylow2_coord_pred _ (fun x : C64Coord ↦ c64Pow (c64Norm x) (m.gcd 4) = c64One)
    (fun p ↦ by rw [s3Sylow2_pow_iff_gcd4 (s3Norm p) m, s3Sylow2ToCoord_norm])]
  rcases gcd_four_cases m with h | h | h <;> rw [h] <;> decide

private lemma card_s3Right_right_one_fiber (n : ℕ) :
    Nat.card {p : S3Sylow2 // (⟨p, Multiplicative.ofAdd (1 : ZMod 3)⟩ : S3Right) ^ n = 1} =
      if 3 ∣ n then (match (n / 3).gcd 4 with | 1 => 4 | 2 => 16 | _ => 64) else 0 := by
  by_cases h3 : 3 ∣ n
  · rw [ite_eq_left h3]; obtain ⟨m, rfl⟩ := h3
    rw [Nat.mul_div_cancel_left m (by decide : 0 < 3), ← card_s3Sylow2_norm_pow m]
    exact Nat.card_congr
      ⟨fun ⟨p, hp⟩ ↦ ⟨p, SemidirectProduct.inl_injective
        (by rw [pow_mul, s3Right_cube_of_right_one, ← map_pow] at hp; exact hp)⟩,
       fun ⟨p, hp⟩ ↦ ⟨p, by rw [pow_mul, s3Right_cube_of_right_one, ← map_pow, hp, map_one]⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rw [ite_eq_right h3]
    have : IsEmpty {p : S3Sylow2 // (⟨p, Multiplicative.ofAdd (1 : ZMod 3)⟩ : S3Right) ^ n = 1} :=
      ⟨fun ⟨_, hpn⟩ ↦ by
        have hord : orderOf (Multiplicative.ofAdd (1 : ZMod 3)) = 3 := by
          rw [orderOf_ofAdd_eq_addOrderOf]; exact ZMod.addOrderOf_one 3
        exact h3 (hord ▸ orderOf_dvd_of_pow_eq_one
          ((SemidirectProduct.pow_eq_one_iff _ n).mp hpn).2)⟩
    exact Nat.card_of_isEmpty

private lemma card_s3Right_act_eq_one (n : ℕ) :
    Nat.card {k : S3Right // k ^ n = 1 ∧ s3ActHom k = 1} =
      match n.gcd 4 with | 1 => 1 | 2 => 16 | _ => 32 := by
  rw [← card_s3Sylow2_pow_parity_eq_one n]
  exact Nat.card_congr
    ⟨fun ⟨k, hkn, hact⟩ ↦
      let h12 := (zmod2_mul_zmod3_units7_eq_one_iff (s3RightParity k) k.right).mp hact
      have hk : (SemidirectProduct.inl k.left : S3Right) = k :=
        SemidirectProduct.ext rfl h12.2.symm
      ⟨k.left, SemidirectProduct.inl_injective (by rw [map_pow, hk, hkn, map_one]), h12.1⟩,
     fun ⟨p, hpn, hp⟩ ↦ ⟨SemidirectProduct.inl p, by rw [← map_pow, hpn, map_one],
      (zmod2_mul_zmod3_units7_eq_one_iff _ _).mpr ⟨hp, rfl⟩⟩,
     fun ⟨k, _, hact⟩ ↦ Subtype.ext (SemidirectProduct.ext rfl
      ((zmod2_mul_zmod3_units7_eq_one_iff (s3RightParity k) k.right).mp hact).2.symm),
     fun _ ↦ rfl⟩

/-- Tabulated exponent type $e_{S_3}(d) = |S_d(S_3)|$ on the sixteen positive divisors of $168$
(returning $0$ when $d$ is not a positive divisor of $168$). -/
@[expose] def tableExpS3 (d : ℕ) : ℕ :=
  match d with
  | 1 => 1 | 2 => 100 | 3 => 57 | 4 => 256 | 6 => 324 | 7 => 7 | 8 => 256 | 12 => 1152
  | 14 => 196 | 21 => 63 | 24 => 1152 | 28 => 448 | 42 => 420 | 56 => 448 | 84 => 1344
  | 168 => 1344 | _ => 0

private lemma s3_exponentType_formula (n : ℕ) :
    Monoid.exponentType S3 n =
      let totK := (match n.gcd 4 with | 1 => 1 | 2 => 28 | _ => 64) +
        2 * (if 3 ∣ n then (match (n / 3).gcd 4 with | 1 => 4 | 2 => 16 | _ => 64) else 0)
      let n1 := match n.gcd 4 with | 1 => 1 | 2 => 16 | _ => 32
      n.gcd 7 * n1 + 7 * (totK - n1) := by
  have : Finite S3Sylow2 := Finite.of_equiv C64Coord s3Sylow2Equiv.symm
  have : Finite S3Right := Finite.of_equiv
    (S3Sylow2 × Multiplicative (ZMod 3)) SemidirectProduct.equivProd.symm
  rw [zmod7Semidirect_exponentType s3ActHom n]
  have hsum := natCard_subtype_split (fun k : S3Right ↦ k ^ n = 1) (fun k ↦ s3ActHom k = 1)
  change Nat.card {k : S3Right // k ^ n = 1 ∧ s3ActHom k = 1} +
    Nat.card {k : S3Right // k ^ n = 1 ∧ s3ActHom k ≠ 1} = Monoid.exponentType S3Right n at hsum
  have htot : Monoid.exponentType S3Right n =
      (match n.gcd 4 with | 1 => 1 | 2 => 28 | _ => 64) +
      2 * (if 3 ∣ n then (match (n / 3).gcd 4 with | 1 => 4 | 2 => 16 | _ => 64) else 0) := by
    rw [semidirect_zmod3_exponentType _ n, Monoid.exponentType_def, ← card_s3Sylow2_pow n,
      card_s3Right_right_one_fiber n]; rfl
  rw [card_s3Right_act_eq_one n] at hsum ⊢; rw [htot] at hsum; dsimp only; omega

/-- Exact exponent type $e_{S_3}(d) = \mathrm{tableExpS3}(d)$ on every divisor $d \mid 168$. -/
theorem s3_exponentType {d : ℕ} (hd : d ∣ 168) :
    Monoid.exponentType S3 d = tableExpS3 d := by
  rw [s3_exponentType_formula]
  rcases dvd_168_cases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact exponent type of `S3` for every $n \in \mathbb{N}$ via $\gcd(n, 168)$. -/
theorem s3_exponentType_eq (n : ℕ) :
    Monoid.exponentType S3 n = tableExpS3 (n.gcd 168) := by
  rw [Monoid.exponentType_eq_gcd_of_forall_pow_eq_one s3_pow_168 n]
  exact s3_exponentType (Nat.gcd_dvd_right n 168)

/-- The group exponent of $S_3 = C_7 \rtimes (((C_4 \times D_8) \rtimes C_2) \rtimes C_3)$
equals $84$. -/
theorem s3_exponent : Monoid.exponent S3 = 84 := by
  have hEdvd84 : Monoid.exponent S3 ∣ 84 := Monoid.exponent_dvd_of_forall_pow_eq_one s3_pow_84
  have hEdvd : Monoid.exponent S3 ∣ 168 := hEdvd84.trans (by decide : 84 ∣ 168)
  have hEcard : Monoid.exponentType S3 (Monoid.exponent S3) = 1344 := by
    rw [Monoid.exponentType_def]
    have huniv : Monoid.powSolSet (Monoid.exponent S3) S3 = Set.univ := by
      ext x
      simp only [Monoid.mem_powSolSet_iff, Set.mem_univ, iff_true]
      exact Monoid.pow_exponent_eq_one x
    rw [huniv, Nat.card_congr (Equiv.Set.univ S3), s3_natCard]
  rw [s3_exponentType hEdvd] at hEcard
  rcases dvd_168_cases hEdvd with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
    | exact h
    | (exfalso; rw [h] at hEdvd84; exact (by decide : ¬ _ ∣ 84) hEdvd84)
    | (exfalso; rw [h] at hEcard; revert hEcard; decide)

end FactorS3

end MullerOrderType

end
