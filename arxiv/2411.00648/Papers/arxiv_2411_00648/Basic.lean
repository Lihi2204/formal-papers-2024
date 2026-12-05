module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Busenhart, "Maximal Circular Point
   Sets over Arbitrary Fields and an Application to Cryptography", arXiv:2411.00648 (v1),
   https://arxiv.org/abs/2411.00648v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.PrimeField

import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Basic Notions, Field Plane Symmetries, and Circular Point Sets

Formalization of Section 2.1 of Chris Busenhart, *Maximal Circular Point Sets over Arbitrary
Fields and an Application to Cryptography* (`arXiv:2411.00648v1`).

## Main declarations

- **Prime & finite fields** (`Subfield.botEquivRat`, `Subfield.botEquivZMod`):
  `FieldPlane.IsPrimeField`, `FieldPlane.isPrimeField_bot`,
  `FieldPlane.isPrimeField_charZero_iff_nonempty_ringEquiv_rat`,
  `FieldPlane.isPrimeField_charP_iff_nonempty_ringEquiv_zmod`, `FieldPlane.primeField_char_cases`,
  `FieldPlane.bot_ringEquiv_zmod_of_finite`, `FieldPlane.finiteField_card_prime_pow`,
  `FieldPlane.exists_finiteField_card_eq`, `FieldPlane.finiteField_ringEquiv_of_card_eq`,
  `FieldPlane.finiteField_embed_iff_dvd`, `FieldPlane.finiteField_embed_iff_dvd_of_card_eq`,
  `FieldPlane.finiteField_not_isSquare_neg_one_iff`.
- **Prime-field squares & plane symmetries**: `FieldPlane.IsPrimeSquare`,
  `FieldPlane.isPrimeSquare_sq_iff_mem_bot`, `FieldPlane.isPrimeSquare_mul_right_iff`,
  `FieldPlane.isPrimeSquare_div_iff`, `FieldPlane.isPrimeSquare_iff_isSquare`,
  `FieldPlane.isPrimeSquare_iff_mem_bot_of_char_two`, `FieldPlane.translation`,
  `FieldPlane.translationSubgroup`, `FieldPlane.isMulCommutative_translationSubgroup`,
  `FieldPlane.translationSubgroup_transitive`, `FieldPlane.rotationOrigin`,
  `FieldPlane.rotationAround`, `FieldPlane.rotationSubgroup`,
  `FieldPlane.isMulCommutative_rotationSubgroup`.
- **Circles, squared distance, & point sets**: `FieldPlane.sqDist`, `FieldPlane.sqDist_translation`,
  `FieldPlane.sqDist_rotationOrigin`, `FieldPlane.sqDist_rotationAround`, `FieldPlane.sqDist_scale`,
  `FieldPlane.circle`, `FieldPlane.circle_nonempty`,
  `FieldPlane.rotationSubgroup_transitive_on_circle`, `FieldPlane.HasRationalSqDist`,
  `FieldPlane.IsRationalPointSet`, `FieldPlane.IsCircularPointSet`,
  `FieldPlane.IsEMaximalCircularPointSet`, `FieldPlane.isEMaximalCircularPointSet_iff_maximal`,
  `FieldPlane.IsCMaximalCircularPointSet`, `FieldPlane.exists_isCMaximalCircularPointSet_of_finite`.
- **`ZMod 7` examples**: `FieldPlane.circle_zero_one_zmod_seven_eq`,
  `FieldPlane.natCard_circle_zero_one_zmod_seven`, `FieldPlane.isSquare_zmod_seven_iff`,
  `FieldPlane.hasRationalSqDist_zmod_seven_example_pos`,
  `FieldPlane.not_hasRationalSqDist_zmod_seven_example_neg`,
  `FieldPlane.isCMaximalCircularPointSet_zmod_seven_example`.

## Source correspondence

- `arXiv:2411.00648v1`, Section 2.1: `\label{fact1_finite_fields}`
  (`FieldPlane.finiteField_card_prime_pow`, `FieldPlane.exists_finiteField_card_eq`,
  `FieldPlane.finiteField_ringEquiv_of_card_eq`); `\label{fact2_finite_fields}`
  (`FieldPlane.finiteField_embed_iff_dvd`, `FieldPlane.finiteField_embed_iff_dvd_of_card_eq`,
  `FieldPlane.finiteField_exists_subfield_ringEquiv_iff_dvd`); `\label{fact3_finite_fields}`
  (`FieldPlane.finiteField_not_isSquare_neg_one_iff`); `\label{CF_7}`
  (`FieldPlane.circle_zero_one_zmod_seven_eq`, `FieldPlane.natCard_circle_zero_one_zmod_seven`);
  `\label{squared_distance_invariant}` (`FieldPlane.sqDist_translation`,
  `FieldPlane.sqDist_rotationOrigin`, `FieldPlane.sqDist_rotationAround`,
  `FieldPlane.sqDist_scale`); `\label{ex_F7}` (`FieldPlane.isSquare_zmod_seven_iff`,
  `FieldPlane.isPrimeSquare_zmod_seven_iff`, `FieldPlane.hasRationalSqDist_zmod_seven_example_pos`,
  `FieldPlane.not_hasRationalSqDist_zmod_seven_example_neg`,
  `FieldPlane.isEMaximalCircularPointSet_zmod_seven_example`,
  `FieldPlane.isCMaximalCircularPointSet_zmod_seven_example`).

## Formalization Notes

None.
-/

@[expose] public section

namespace FieldPlane

/-! ### 1. Prime Fields and Finite Field Preliminaries -/
section PrimeFields

/-- A field `F` is a prime field if it has no proper subfield, equivalently `⊥ = ⊤`. -/
def IsPrimeField (F : Type*) [Field F] : Prop := (⊥ : Subfield F) = ⊤
theorem isPrimeField_def (F : Type*) [Field F] : IsPrimeField F ↔ (⊥ : Subfield F) = ⊤ := Iff.rfl
theorem isPrimeField_iff_subsingleton (F : Type*) [Field F] :
    IsPrimeField F ↔ Subsingleton (Subfield F) := by
  rw [isPrimeField_def, subsingleton_iff_bot_eq_top]
theorem isPrimeField_iff_forall_mem_bot (F : Type*) [Field F] :
    IsPrimeField F ↔ ∀ x : F, x ∈ (⊥ : Subfield F) := by
  rw [isPrimeField_def, SetLike.ext_iff]; simp
theorem isPrimeField_iff_forall_eq_top (F : Type*) [Field F] :
    IsPrimeField F ↔ ∀ S : Subfield F, S = ⊤ := by
  rw [isPrimeField_def]; exact ⟨fun h S ↦ top_le_iff.mp (h ▸ bot_le), fun h ↦ h ⊥⟩
/-- The smallest subfield `(⊥ : Subfield F)` of any field `F` is itself a prime field. -/
theorem isPrimeField_bot (F : Type*) [Field F] : IsPrimeField (⊥ : Subfield F) := by
  rw [isPrimeField_iff_forall_eq_top]; intro S; ext ⟨x, hx⟩; simp only [Subfield.mem_top, iff_true]
  obtain ⟨⟨y, _⟩, hyS, hy_eq⟩ :=
    (bot_le : (⊥ : Subfield F) ≤ Subfield.map (⊥ : Subfield F).subtype S) hx
  change y = x at hy_eq; subst hy_eq; exact hyS

/-- `ℚ` is a prime field. -/
theorem isPrimeField_rat : IsPrimeField ℚ := (isPrimeField_iff_subsingleton ℚ).mpr inferInstance

/-- `ZMod p` is a prime field whenever `p` is prime. -/
theorem isPrimeField_zmod (p : ℕ) [Fact (Nat.Prime p)] : IsPrimeField (ZMod p) :=
  (isPrimeField_iff_subsingleton (ZMod p)).mpr inferInstance

private lemma isPrimeField_of_ringEquiv {F K : Type*} [Field F] [Field K]
    (hK : IsPrimeField K) (e : F ≃+* K) : IsPrimeField F := by
  rw [isPrimeField_iff_forall_mem_bot]; intro x
  have hx : e x ∈ (⊥ : Subfield K) := (isPrimeField_iff_forall_mem_bot K).mp hK _
  have hmem : e.symm (e x) ∈ Subfield.map e.symm.toRingHom ⊥ := ⟨e x, hx, rfl⟩
  rw [Subfield.map_bot, e.symm_apply_apply] at hmem; exact hmem

/-- A field of characteristic zero is a prime field iff it is ring-isomorphic to `ℚ`. -/
theorem isPrimeField_charZero_iff_nonempty_ringEquiv_rat {F : Type*} [Field F] [CharZero F] :
    IsPrimeField F ↔ Nonempty (F ≃+* ℚ) :=
  ⟨fun h ↦ ⟨((Subfield.topEquiv (K := F)).symm.trans
      (RingEquiv.subfieldCongr h.symm)).trans (Subfield.botEquivRat F)⟩,
    fun ⟨e⟩ ↦ isPrimeField_of_ringEquiv isPrimeField_rat e⟩

/-- A field of prime characteristic `p` is a prime field iff it is ring-isomorphic to `ZMod p`. -/
theorem isPrimeField_charP_iff_nonempty_ringEquiv_zmod {F : Type*} [Field F] (p : ℕ)
    [Fact (Nat.Prime p)] [CharP F p] : IsPrimeField F ↔ Nonempty (F ≃+* ZMod p) := by
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ isPrimeField_of_ringEquiv (isPrimeField_zmod p) e⟩
  have _ : Algebra (ZMod p) F := ZMod.algebra F p
  exact ⟨((Subfield.topEquiv (K := F)).symm.trans (RingEquiv.subfieldCongr h.symm)).trans
    (Subfield.botEquivZMod F p)⟩

/-- Every prime field has either char `0` and is isomorphic to `ℚ`, or prime char `p` and is
isomorphic to `ZMod p`. -/
theorem primeField_char_cases {F : Type*} [Field F] (hF : IsPrimeField F) :
    (CharZero F ∧ Nonempty (F ≃+* ℚ)) ∨
      ∃ p : ℕ, Nat.Prime p ∧ CharP F p ∧ Nonempty (F ≃+* ZMod p) := by
  obtain ⟨p, hchar⟩ := CharP.exists F
  rcases CharP.char_is_prime_or_zero F p with hp | rfl
  · right; have _ : Fact (Nat.Prime p) := ⟨hp⟩
    exact ⟨p, hp, hchar, (isPrimeField_charP_iff_nonempty_ringEquiv_zmod p).mp hF⟩
  · left; have _ : CharZero F := CharP.charP_to_charZero F
    exact ⟨inferInstance, isPrimeField_charZero_iff_nonempty_ringEquiv_rat.mp hF⟩

/-- For every finite field `F`, there is a prime `p` with `CharP F p` and
`(⊥ : Subfield F) ≃+* ZMod p`. -/
theorem bot_ringEquiv_zmod_of_finite (F : Type*) [Field F] [Finite F] :
    ∃ p : ℕ, Nat.Prime p ∧ CharP F p ∧ Nonempty ((⊥ : Subfield F) ≃+* ZMod p) := by
  obtain ⟨p, hchar⟩ := CharP.exists F; have hp := CharP.char_is_prime F p
  have _ : Fact (Nat.Prime p) := ⟨hp⟩; have _ : Algebra (ZMod p) F := ZMod.algebra F p
  exact ⟨p, hp, hchar, ⟨Subfield.botEquivZMod F p⟩⟩

end PrimeFields

section FiniteFieldFacts
/-- Any finite field has cardinality `p ^ n` for some prime `p` and positive integer `n`. -/
theorem finiteField_card_prime_pow (F : Type*) [Field F] [Fintype F] :
    ∃ p n : ℕ, Nat.Prime p ∧ 0 < n ∧ Fintype.card F = p ^ n := by
  obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' F; exact ⟨p, n, hp, n.pos, hcard⟩
/-- Conversely, for every prime `p` and `0 < n`, there exists a finite field of card `p ^ n`. -/
theorem exists_finiteField_card_eq {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = p ^ n := by
  have _ : Fact p.Prime := ⟨hp⟩; have _ : Fintype (GaloisField p n) := Fintype.ofFinite _
  exact ⟨GaloisField p n, inferInstance, inferInstance,
    (Nat.card_eq_fintype_card.symm).trans (GaloisField.card p n hn.ne')⟩
/-- Any two finite fields of the same cardinality are ring-isomorphic. -/
theorem finiteField_ringEquiv_of_card_eq {K L : Type*} [Field K] [Fintype K]
    [Field L] [Fintype L] (h : Fintype.card K = Fintype.card L) : Nonempty (K ≃+* L) :=
  ⟨FiniteField.ringEquivOfCardEq h⟩
/-- A finite field of card `p ^ n` embeds into one of card `p ^ m` (`p` prime) iff `n ∣ m`. -/
theorem finiteField_embed_iff_dvd_of_card_eq {K L : Type*} [Field K] [Fintype K]
    [Field L] [Fintype L] {p n m : ℕ} (hp : Nat.Prime p)
    (hK : Fintype.card K = p ^ n) (hL : Fintype.card L = p ^ m) : Nonempty (K →+* L) ↔ n ∣ m := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP K p := charP_of_card_eq_prime_pow hK
  have _ : CharP L p := charP_of_card_eq_prime_pow hL
  have _ : Algebra (ZMod p) K := ZMod.algebra K p; have _ : Algebra (ZMod p) L := ZMod.algebra L p
  have hn := Nat.pow_right_injective hp.one_lt ((FiniteField.pow_finrank_eq_card p K).trans hK)
  have hm := Nat.pow_right_injective hp.one_lt ((FiniteField.pow_finrank_eq_card p L).trans hL)
  have _ : Finite L := Finite.of_fintype L
  rw [← hn, ← hm, ← FiniteField.nonempty_algHom_iff_finrank_dvd (F := ZMod p)]
  refine ⟨fun ⟨f⟩ ↦ ⟨⟨f, fun x ↦ ?_⟩⟩, fun ⟨f⟩ ↦ ⟨f.toRingHom⟩⟩
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective x; simp
/-- A finite field `K` of card `p ^ n` is isomorphic to a subfield of `L` of card `p ^ m`
(`p` prime) iff `n ∣ m`. -/
theorem finiteField_exists_subfield_ringEquiv_iff_dvd {K L : Type*} [Field K] [Fintype K]
    [Field L] [Fintype L] {p n m : ℕ} (hp : Nat.Prime p)
    (hK : Fintype.card K = p ^ n) (hL : Fintype.card L = p ^ m) :
    (∃ E : Subfield L, Nonempty (K ≃+* E)) ↔ n ∣ m := by
  rw [← finiteField_embed_iff_dvd_of_card_eq (K := K) (L := L) hp hK hL]
  exact ⟨fun ⟨E, ⟨e⟩⟩ ↦ ⟨E.subtype.comp e.toRingHom⟩,
    fun ⟨f⟩ ↦ ⟨f.fieldRange, ⟨f.rangeRestrictFieldEquiv⟩⟩⟩
/-- For prime `p` and `0 < n, 0 < m`, `GaloisField p n` embeds into `GaloisField p m` iff
`n ∣ m`. -/
theorem finiteField_embed_iff_dvd {p n m : ℕ} [Fact p.Prime] (hn : 0 < n) (hm : 0 < m) :
    Nonempty (GaloisField p n →+* GaloisField p m) ↔ n ∣ m := by
  have _ : Fintype (GaloisField p n) := Fintype.ofFinite _
  have _ : Fintype (GaloisField p m) := Fintype.ofFinite _
  exact finiteField_embed_iff_dvd_of_card_eq Fact.out
    ((Nat.card_eq_fintype_card.symm).trans (GaloisField.card p n hn.ne'))
    ((Nat.card_eq_fintype_card.symm).trans (GaloisField.card p m hm.ne'))
/-- In a finite field `F`, `-1` is not a square if and only if `Fintype.card F ≡ 3 [MOD 4]`. -/
theorem finiteField_not_isSquare_neg_one_iff (F : Type*) [Field F] [Fintype F] :
    ¬ IsSquare (-1 : F) ↔ Fintype.card F % 4 = 3 := by
  rw [FiniteField.isSquare_neg_one_iff, not_not]
end FiniteFieldFacts

/-! ### 2. Squares in the Prime Subfield -/

section PrimeSquares

variable {F : Type*} [Field F]

/-- `x : F` is a square in the prime subfield of `F` if `x = y ^ 2` for some
`y ∈ (⊥ : Subfield F)`. -/
def IsPrimeSquare (x : F) : Prop := ∃ y : (⊥ : Subfield F), (y : F) ^ 2 = x

theorem isPrimeSquare_def (x : F) :
    IsPrimeSquare x ↔ ∃ y : (⊥ : Subfield F), (y : F) ^ 2 = x := Iff.rfl
theorem isPrimeSquare_iff_exists_mem_bot (x : F) :
    IsPrimeSquare x ↔ ∃ y ∈ (⊥ : Subfield F), y ^ 2 = x :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨y, y.prop, hy⟩, fun ⟨y, hy, hyx⟩ ↦ ⟨⟨y, hy⟩, hyx⟩⟩
@[simp] theorem isPrimeSquare_zero : IsPrimeSquare (0 : F) := ⟨0, by simp⟩
@[simp] theorem isPrimeSquare_one : IsPrimeSquare (1 : F) := ⟨1, by simp⟩
/-- `4 = 2 ^ 2` is a square in the prime subfield of any field. -/
theorem isPrimeSquare_four : IsPrimeSquare (4 : F) :=
  ⟨2, by rw [show ((2 : (⊥ : Subfield F)) : F) = (2 : F) from rfl]; norm_num⟩
/-- Every prime-field square lies in `(⊥ : Subfield F)`. -/
theorem IsPrimeSquare.mem_bot {x : F} (hx : IsPrimeSquare x) : x ∈ (⊥ : Subfield F) := by
  rcases hx with ⟨y, rfl⟩; exact pow_mem y.prop 2
/-- Every prime-field square is a square in `F`. -/
theorem IsPrimeSquare.isSquare {x : F} (hx : IsPrimeSquare x) : IsSquare x := by
  rcases hx with ⟨y, rfl⟩; exact ⟨y, sq (y : F)⟩
/-- Products of prime-field squares are prime-field squares. -/
theorem IsPrimeSquare.mul {a b : F} (ha : IsPrimeSquare a) (hb : IsPrimeSquare b) :
    IsPrimeSquare (a * b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; exact ⟨x * y, by push_cast; ring⟩
/-- Inverses of prime-field squares are prime-field squares. -/
theorem IsPrimeSquare.inv {a : F} (ha : IsPrimeSquare a) : IsPrimeSquare a⁻¹ := by
  rcases ha with ⟨x, rfl⟩; exact ⟨x⁻¹, by push_cast; ring⟩
@[simp] theorem isPrimeSquare_inv_iff {a : F} : IsPrimeSquare a⁻¹ ↔ IsPrimeSquare a :=
  ⟨fun h ↦ by simpa using h.inv, IsPrimeSquare.inv⟩
/-- Quotients of prime-field squares are prime-field squares. -/
theorem IsPrimeSquare.div {a b : F} (ha : IsPrimeSquare a) (hb : IsPrimeSquare b) :
    IsPrimeSquare (a / b) := by rw [div_eq_mul_inv]; exact ha.mul hb.inv
theorem isPrimeSquare_sq_of_mem_bot {x : F} (hx : x ∈ (⊥ : Subfield F)) :
    IsPrimeSquare (x ^ 2) := ⟨⟨x, hx⟩, rfl⟩
@[simp, grind =] theorem isPrimeSquare_sq_iff_mem_bot (x : F) :
    IsPrimeSquare (x ^ 2) ↔ x ∈ (⊥ : Subfield F) := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, isPrimeSquare_sq_of_mem_bot⟩
  rcases mul_eq_zero.mp (by linear_combination -hy : (x - (y : F)) * (x + (y : F)) = 0) with h | h
  · simpa only [sub_eq_zero.mp h] using y.prop
  · simpa only [eq_neg_of_add_eq_zero_left h] using neg_mem y.prop
theorem isPrimeSquare_mul_right_iff {a b : F} (hb : IsPrimeSquare b) (hb₀ : b ≠ 0) :
    IsPrimeSquare (a * b) ↔ IsPrimeSquare a :=
  ⟨fun hab ↦ by simpa [mul_div_cancel_right₀ a hb₀] using hab.div hb, fun ha ↦ ha.mul hb⟩
theorem isPrimeSquare_mul_left_iff {a b : F} (ha : IsPrimeSquare a) (ha₀ : a ≠ 0) :
    IsPrimeSquare (a * b) ↔ IsPrimeSquare b := by
  rw [mul_comm]; exact isPrimeSquare_mul_right_iff ha ha₀
theorem isPrimeSquare_div_iff {a b : F} (hb : IsPrimeSquare b) (hb₀ : b ≠ 0) :
    IsPrimeSquare (a / b) ↔ IsPrimeSquare a := by
  rw [div_eq_mul_inv]; exact isPrimeSquare_mul_right_iff hb.inv (inv_ne_zero hb₀)
theorem isPrimeSquare_mul_sq_iff {a b : F} (hb : b ∈ (⊥ : Subfield F)) (hb₀ : b ≠ 0) :
    IsPrimeSquare (a * b ^ 2) ↔ IsPrimeSquare a :=
  isPrimeSquare_mul_right_iff (isPrimeSquare_sq_of_mem_bot hb) (pow_ne_zero 2 hb₀)
theorem isPrimeSquare_sq_mul_iff {a b : F} (hb : b ∈ (⊥ : Subfield F)) (hb₀ : b ≠ 0) :
    IsPrimeSquare (b ^ 2 * a) ↔ IsPrimeSquare a :=
  isPrimeSquare_mul_left_iff (isPrimeSquare_sq_of_mem_bot hb) (pow_ne_zero 2 hb₀)
theorem isPrimeSquare_div_sq_iff {a b : F} (hb : b ∈ (⊥ : Subfield F)) (hb₀ : b ≠ 0) :
    IsPrimeSquare (a / b ^ 2) ↔ IsPrimeSquare a :=
  isPrimeSquare_div_iff (isPrimeSquare_sq_of_mem_bot hb) (pow_ne_zero 2 hb₀)
/-- Over a prime field, being a prime-field square is equivalent to being a square in `F`. -/
theorem isPrimeSquare_iff_isSquare (hF : IsPrimeField F) {x : F} :
    IsPrimeSquare x ↔ IsSquare x :=
  ⟨IsPrimeSquare.isSquare, fun ⟨y, hy⟩ ↦
    ⟨⟨y, (isPrimeField_iff_forall_mem_bot F).mp hF y⟩, by simpa [sq] using hy.symm⟩⟩
@[simp] theorem isPrimeSquare_rat_iff (x : ℚ) : IsPrimeSquare x ↔ IsSquare x :=
  isPrimeSquare_iff_isSquare isPrimeField_rat
@[simp] theorem isPrimeSquare_zmod_iff {p : ℕ} [Fact (Nat.Prime p)] (x : ZMod p) :
    IsPrimeSquare x ↔ IsSquare x := isPrimeSquare_iff_isSquare (isPrimeField_zmod p)
/-- In characteristic `2`, an element is a prime-field square iff it lies in `(⊥ : Subfield F)`. -/
theorem isPrimeSquare_iff_mem_bot_of_char_two (hchar : ringChar F = 2) {x : F} :
    IsPrimeSquare x ↔ x ∈ (⊥ : Subfield F) := by
  refine ⟨IsPrimeSquare.mem_bot, fun hx ↦ ?_⟩
  have _ : CharP F 2 := ringChar.of_eq hchar; have _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  let e := Subfield.botEquivZMod F 2
  have hsq : (⟨x, hx⟩ : (⊥ : Subfield F)) ^ 2 = ⟨x, hx⟩ :=
    e.injective <| (map_pow e _ 2).trans ((by decide : ∀ z : ZMod 2, z ^ 2 = z) _)
  exact ⟨⟨x, hx⟩, congrArg Subtype.val hsq⟩
/-- In characteristic `2`, the prime-field squares are precisely `0` and `1`. -/
theorem isPrimeSquare_iff_zero_or_one_of_char_two (hchar : ringChar F = 2) {x : F} :
    IsPrimeSquare x ↔ x = 0 ∨ x = 1 := by
  rw [isPrimeSquare_iff_mem_bot_of_char_two hchar]
  refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl); exacts [zero_mem _, one_mem _]⟩
  have _ : CharP F 2 := ringChar.of_eq hchar; have _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  let e := Subfield.botEquivZMod F 2
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (e ⟨x, hx⟩) with h0 | h1
  exacts [Or.inl (congrArg Subtype.val (e.injective (by simpa using h0))),
    Or.inr (congrArg Subtype.val (e.injective (by simpa using h1)))]
/-- Ring homomorphisms preserve prime-field squares. -/
theorem IsPrimeSquare.map_ringHom {K L : Type*} [Field K] [Field L] (f : K →+* L) {x : K}
    (hx : IsPrimeSquare x) : IsPrimeSquare (f x) := by
  rcases hx with ⟨y, rfl⟩
  exact ⟨⟨f (y : K), (bot_le : (⊥ : Subfield K) ≤ Subfield.comap f ⊥) y.prop⟩, by simp⟩
end PrimeSquares

/-! ### 3. Translations and Rotations on the Affine Plane -/

section Symmetries

variable {F : Type*} [Field F]

/-- Translation `τ_Q : F × F → F × F` in direction `Q = (q₁, q₂)`. -/
def translation (Q : F × F) : Equiv.Perm (F × F) where
  toFun P := (P.1 + Q.1, P.2 + Q.2)
  invFun P := (P.1 - Q.1, P.2 - Q.2)
  left_inv P := by ext <;> simp
  right_inv P := by ext <;> simp

theorem translation_def (Q : F × F) :
    ⇑(translation Q) = fun P : F × F ↦ (P.1 + Q.1, P.2 + Q.2) := rfl
@[simp, grind =] theorem translation_apply (Q P : F × F) :
    translation Q P = (P.1 + Q.1, P.2 + Q.2) := rfl
theorem translation_symm_apply (Q P : F × F) :
    (translation Q).symm P = (P.1 - Q.1, P.2 - Q.2) := rfl
@[simp] theorem translation_symm (Q : F × F) : (translation Q).symm = translation (-Q) := by
  ext P <;> simp [translation_symm_apply, sub_eq_add_neg]
@[simp] theorem translation_inv (Q : F × F) : (translation Q)⁻¹ = translation (-Q) :=
  translation_symm Q
@[simp] theorem translation_zero : translation (0 : F × F) = 1 := by ext P <;> simp
@[simp] theorem translation_mul (Q₁ Q₂ : F × F) :
    translation Q₁ * translation Q₂ = translation (Q₁ + Q₂) := by
  ext P <;> simp [Equiv.Perm.mul_apply]; all_goals ring
/-- Translations commute with one another. -/
theorem translation_comm (Q₁ Q₂ : F × F) :
    translation Q₁ * translation Q₂ = translation Q₂ * translation Q₁ := by
  rw [translation_mul, translation_mul, add_comm]
/-- `translation` is injective in the direction vector. -/
theorem translation_injective : Function.Injective (translation (F := F)) := fun _ _ h ↦ by
  simpa using DFunLike.congr_fun h (0, 0)

variable (F) in
/-- The subgroup `T^F` of translations of `F × F`. -/
def translationSubgroup : Subgroup (Equiv.Perm (F × F)) where
  carrier := Set.range (translation (F := F))
  one_mem' := ⟨0, translation_zero⟩
  mul_mem' := by rintro _ _ ⟨Q₁, rfl⟩ ⟨Q₂, rfl⟩; exact ⟨Q₁ + Q₂, (translation_mul Q₁ Q₂).symm⟩
  inv_mem' := by rintro _ ⟨Q, rfl⟩; exact ⟨-Q, (translation_inv Q).symm⟩
theorem translationSubgroup_def :
    (translationSubgroup F : Set (Equiv.Perm (F × F))) = Set.range (translation (F := F)) := rfl
@[simp, grind =] theorem mem_translationSubgroup_iff {σ : Equiv.Perm (F × F)} :
    σ ∈ translationSubgroup F ↔ ∃ Q : F × F, translation Q = σ := Iff.rfl
theorem translation_mem_translationSubgroup (Q : F × F) :
    translation Q ∈ translationSubgroup F := ⟨Q, rfl⟩
/-- The translation group `translationSubgroup F` is commutative. -/
theorem translationSubgroup_mul_comm {σ τ : Equiv.Perm (F × F)}
    (hσ : σ ∈ translationSubgroup F) (hτ : τ ∈ translationSubgroup F) : σ * τ = τ * σ := by
  rcases hσ with ⟨Q₁, rfl⟩; rcases hτ with ⟨Q₂, rfl⟩; exact translation_comm Q₁ Q₂
/-- `translationSubgroup F` is a commutative subgroup of `Equiv.Perm (F × F)`. -/
instance isMulCommutative_translationSubgroup : IsMulCommutative (translationSubgroup F) where
  is_comm := ⟨fun σ τ ↦ Subtype.ext (translationSubgroup_mul_comm σ.prop τ.prop)⟩
/-- For any points `P, Q : F × F`, there exists a translation carrying `P` to `Q`. -/
theorem exists_translation_apply_eq (P Q : F × F) : ∃ R : F × F, translation R P = Q :=
  ⟨(Q.1 - P.1, Q.2 - P.2), by ext <;> simp⟩
/-- The translation subgroup `translationSubgroup F` acts transitively on `F × F`. -/
theorem translationSubgroup_transitive (P Q : F × F) : ∃ σ ∈ translationSubgroup F, σ P = Q := by
  obtain ⟨R, hR⟩ := exists_translation_apply_eq P Q
  exact ⟨translation R, translation_mem_translationSubgroup R, hR⟩
/-- `translationSubgroup F` acts pretransitively on `F × F`. -/
instance isPretransitive_translationSubgroup :
    MulAction.IsPretransitive (translationSubgroup F) (F × F) where
  exists_smul_eq P Q := by
    obtain ⟨σ, hσ, hPQ⟩ := translationSubgroup_transitive P Q; exact ⟨⟨σ, hσ⟩, hPQ⟩

/-- Rotation `θ^{a,b} : F × F → F × F` around the origin with `a ^ 2 + b ^ 2 = 1`. -/
def rotationOrigin (a b : F) (hab : a ^ 2 + b ^ 2 = 1) : Equiv.Perm (F × F) where
  toFun P := (a * P.1 + b * P.2, -b * P.1 + a * P.2)
  invFun P := (a * P.1 - b * P.2, b * P.1 + a * P.2)
  left_inv P := by
    ext <;> dsimp; exacts [by linear_combination P.1 * hab, by linear_combination P.2 * hab]
  right_inv P := by
    ext <;> dsimp; exacts [by linear_combination P.1 * hab, by linear_combination P.2 * hab]

@[simp, grind =] theorem rotationOrigin_apply {a b : F} (hab : a ^ 2 + b ^ 2 = 1) (P : F × F) :
    rotationOrigin a b hab P = (a * P.1 + b * P.2, -b * P.1 + a * P.2) := rfl
theorem rotationOrigin_symm_apply {a b : F} (hab : a ^ 2 + b ^ 2 = 1) (P : F × F) :
    (rotationOrigin a b hab).symm P = (a * P.1 - b * P.2, b * P.1 + a * P.2) := rfl
@[simp] theorem rotationOrigin_symm {a b : F} (hab : a ^ 2 + b ^ 2 = 1) :
    (rotationOrigin a b hab).symm = rotationOrigin a (-b) (by simpa [neg_sq] using hab) := by
  ext P <;> simp [rotationOrigin_symm_apply, sub_eq_add_neg]
@[simp] theorem rotationOrigin_inv {a b : F} (hab : a ^ 2 + b ^ 2 = 1) :
    (rotationOrigin a b hab)⁻¹ = rotationOrigin a (-b) (by simpa [neg_sq] using hab) :=
  rotationOrigin_symm hab
@[simp] theorem rotationOrigin_one_zero (h : (1 : F) ^ 2 + 0 ^ 2 = 1) :
    rotationOrigin (1 : F) 0 h = 1 := by ext P <;> simp
/-- Every rotation around the origin fixes `(0, 0)`. -/
theorem rotationOrigin_zero {a b : F} (hab : a ^ 2 + b ^ 2 = 1) :
    rotationOrigin a b hab (0, 0) = (0, 0) := by simp
/-- Parameter closure identity for composition of plane rotations. -/
lemma rotation_param_mul {a₁ b₁ a₂ b₂ : F}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = 1) (h₂ : a₂ ^ 2 + b₂ ^ 2 = 1) :
    (a₁ * a₂ - b₁ * b₂) ^ 2 + (a₁ * b₂ + b₁ * a₂) ^ 2 = 1 := by
  calc (a₁ * a₂ - b₁ * b₂) ^ 2 + (a₁ * b₂ + b₁ * a₂) ^ 2
      = (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by ring
    _ = 1 := by rw [h₁, h₂, one_mul]
/-- Composition formula for rotations around the origin. -/
theorem rotationOrigin_mul {a₁ b₁ a₂ b₂ : F}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = 1) (h₂ : a₂ ^ 2 + b₂ ^ 2 = 1) :
    rotationOrigin a₁ b₁ h₁ * rotationOrigin a₂ b₂ h₂ =
      rotationOrigin (a₁ * a₂ - b₁ * b₂) (a₁ * b₂ + b₁ * a₂) (rotation_param_mul h₁ h₂) := by
  ext P <;> simp [Equiv.Perm.mul_apply] <;> ring
/-- Rotations around the origin commute. -/
theorem rotationOrigin_comm {a₁ b₁ a₂ b₂ : F}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = 1) (h₂ : a₂ ^ 2 + b₂ ^ 2 = 1) :
    rotationOrigin a₁ b₁ h₁ * rotationOrigin a₂ b₂ h₂ =
      rotationOrigin a₂ b₂ h₂ * rotationOrigin a₁ b₁ h₁ := by
  ext P <;> simp [Equiv.Perm.mul_apply] <;> ring

/-- Rotation `θ_M^{a,b} = τ_M ∘ θ^{a,b} ∘ τ_M⁻¹` around a point `M ∈ F × F`. -/
def rotationAround (M : F × F) (a b : F) (hab : a ^ 2 + b ^ 2 = 1) : Equiv.Perm (F × F) :=
  (translation M).symm.trans ((rotationOrigin a b hab).trans (translation M))

theorem rotationAround_def (M : F × F) (a b : F) (hab : a ^ 2 + b ^ 2 = 1) :
    rotationAround M a b hab =
      (translation M).symm.trans ((rotationOrigin a b hab).trans (translation M)) := rfl
/-- Conjugation representation of `rotationAround` in `Equiv.Perm (F × F)`. -/
theorem rotationAround_eq_conj (M : F × F) (a b : F) (hab : a ^ 2 + b ^ 2 = 1) :
    rotationAround M a b hab = translation M * rotationOrigin a b hab * (translation M)⁻¹ := rfl
@[simp, grind =] theorem rotationAround_apply (M : F × F) {a b : F} (hab : a ^ 2 + b ^ 2 = 1)
    (P : F × F) :
    rotationAround M a b hab P =
      (a * (P.1 - M.1) + b * (P.2 - M.2) + M.1, -b * (P.1 - M.1) + a * (P.2 - M.2) + M.2) := by
  simp [rotationAround, sub_eq_add_neg]
@[simp] theorem rotationAround_zero_eq {a b : F} (hab : a ^ 2 + b ^ 2 = 1) :
    rotationAround (0, 0) a b hab = rotationOrigin a b hab := by ext P <;> simp
/-- Every rotation around `M` fixes `M`. -/
theorem rotationAround_self (M : F × F) {a b : F} (hab : a ^ 2 + b ^ 2 = 1) :
    rotationAround M a b hab M = M := by simp
@[simp] theorem rotationAround_one_zero (M : F × F) (h : (1 : F) ^ 2 + 0 ^ 2 = 1) :
    rotationAround M (1 : F) 0 h = 1 := by ext P <;> simp
@[simp] theorem rotationAround_symm (M : F × F) {a b : F} (hab : a ^ 2 + b ^ 2 = 1) :
    (rotationAround M a b hab).symm = rotationAround M a (-b) (by simpa [neg_sq] using hab) := by
  ext P <;> simp [rotationAround]
@[simp] theorem rotationAround_inv (M : F × F) {a b : F} (hab : a ^ 2 + b ^ 2 = 1) :
    (rotationAround M a b hab)⁻¹ = rotationAround M a (-b) (by simpa [neg_sq] using hab) :=
  rotationAround_symm M hab
/-- Composition formula for rotations around `M`. -/
theorem rotationAround_mul (M : F × F) {a₁ b₁ a₂ b₂ : F}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = 1) (h₂ : a₂ ^ 2 + b₂ ^ 2 = 1) :
    rotationAround M a₁ b₁ h₁ * rotationAround M a₂ b₂ h₂ =
      rotationAround M (a₁ * a₂ - b₁ * b₂) (a₁ * b₂ + b₁ * a₂) (rotation_param_mul h₁ h₂) := by
  ext P <;> simp [Equiv.Perm.mul_apply] <;> ring
/-- Rotations around a fixed center `M` commute. -/
theorem rotationAround_comm (M : F × F) {a₁ b₁ a₂ b₂ : F}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = 1) (h₂ : a₂ ^ 2 + b₂ ^ 2 = 1) :
    rotationAround M a₁ b₁ h₁ * rotationAround M a₂ b₂ h₂ =
      rotationAround M a₂ b₂ h₂ * rotationAround M a₁ b₁ h₁ := by
  ext P <;> simp [Equiv.Perm.mul_apply] <;> ring

variable (F) in
/-- The subgroup `Θ_M^F` of rotations of `F × F` around a center `M`. -/
def rotationSubgroup (M : F × F) : Subgroup (Equiv.Perm (F × F)) where
  carrier := { σ : Equiv.Perm (F × F) |
    ∃ a b : F, ∃ hab : a ^ 2 + b ^ 2 = 1, rotationAround M a b hab = σ }
  one_mem' := ⟨1, 0, by norm_num, rotationAround_one_zero M _⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, h₁, rfl⟩ ⟨a₂, b₂, h₂, rfl⟩
    exact ⟨_, _, rotation_param_mul h₁ h₂, (rotationAround_mul M h₁ h₂).symm⟩
  inv_mem' := by
    rintro _ ⟨a, b, hab, rfl⟩
    exact ⟨a, -b, by simpa [neg_sq] using hab, (rotationAround_inv M hab).symm⟩
theorem rotationSubgroup_def (M : F × F) :
    (rotationSubgroup F M : Set (Equiv.Perm (F × F))) =
      { σ : Equiv.Perm (F × F) |
        ∃ a b : F, ∃ hab : a ^ 2 + b ^ 2 = 1, rotationAround M a b hab = σ } := rfl
@[simp, grind =] theorem mem_rotationSubgroup_iff {M : F × F} {σ : Equiv.Perm (F × F)} :
    σ ∈ rotationSubgroup F M ↔
      ∃ a b : F, ∃ hab : a ^ 2 + b ^ 2 = 1, rotationAround M a b hab = σ := Iff.rfl
theorem rotationAround_mem_rotationSubgroup (M : F × F) {a b : F}
    (hab : a ^ 2 + b ^ 2 = 1) : rotationAround M a b hab ∈ rotationSubgroup F M := ⟨a, b, hab, rfl⟩
theorem rotationOrigin_mem_rotationSubgroup {a b : F} (hab : a ^ 2 + b ^ 2 = 1) :
    rotationOrigin a b hab ∈ rotationSubgroup F (0, 0) := ⟨a, b, hab, rotationAround_zero_eq hab⟩
/-- The rotation group `rotationSubgroup F M` around any center `M` is commutative. -/
theorem rotationSubgroup_mul_comm {M : F × F} {σ τ : Equiv.Perm (F × F)}
    (hσ : σ ∈ rotationSubgroup F M) (hτ : τ ∈ rotationSubgroup F M) : σ * τ = τ * σ := by
  rcases hσ with ⟨a₁, b₁, h₁, rfl⟩; rcases hτ with ⟨a₂, b₂, h₂, rfl⟩
  exact rotationAround_comm M h₁ h₂
/-- `rotationSubgroup F M` is a commutative subgroup of `Equiv.Perm (F × F)`. -/
instance isMulCommutative_rotationSubgroup (M : F × F) :
    IsMulCommutative (rotationSubgroup F M) where
  is_comm := ⟨fun σ τ ↦ Subtype.ext (rotationSubgroup_mul_comm σ.prop τ.prop)⟩
end Symmetries

/-! ### 4. Circles, Squared Distance, and Invariance -/
section CirclesAndDist
variable {F : Type*} [Field F]

/-- Squared distance `D²(P, Q) = (p₁ - q₁)² + (p₂ - q₂)²` between two points `P, Q : F × F`. -/
def sqDist (P Q : F × F) : F := (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2
theorem sqDist_def (P Q : F × F) : sqDist P Q = (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2 := rfl
@[simp, grind =] theorem sqDist_apply (P Q : F × F) :
    sqDist P Q = (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2 := rfl
/-- Squared distance from a point to itself vanishes. -/
theorem sqDist_self (P : F × F) : sqDist P P = 0 := by simp
/-- Squared distance is symmetric. -/
theorem sqDist_comm (P Q : F × F) : sqDist P Q = sqDist Q P := by simp only [sqDist_apply]; ring
/-- When `-1` is not a square in `F`, two points have squared distance zero iff they are equal. -/
theorem sqDist_eq_zero_iff_of_not_isSquare_neg_one (hns : ¬ IsSquare (-1 : F)) (P Q : F × F) :
    sqDist P Q = 0 ↔ P = Q := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact sqDist_self P⟩
  rw [sqDist_apply] at h
  by_cases h₂ : P.2 - Q.2 = 0
  · rw [h₂, zero_pow (by decide), add_zero, sq_eq_zero_iff] at h; ext <;> exact sub_eq_zero.mp ‹_›
  · exfalso; apply hns; refine ⟨(P.1 - Q.1) / (P.2 - Q.2), ?_⟩
    have hsq : ((P.1 - Q.1) / (P.2 - Q.2)) ^ 2 = -1 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 h₂), neg_one_mul]; linear_combination h
    simpa [sq] using hsq.symm

/-- The circle `C(M, r)_F = { (x, y) ∈ F² | (x - m₁)² + (y - m₂)² = r² }`. -/
def circle (M : F × F) (r : F) : Set (F × F) :=
  { P : F × F | (P.1 - M.1) ^ 2 + (P.2 - M.2) ^ 2 = r ^ 2 }
theorem circle_def (M : F × F) (r : F) :
    circle M r = { P : F × F | (P.1 - M.1) ^ 2 + (P.2 - M.2) ^ 2 = r ^ 2 } := rfl
@[simp, grind =] theorem mem_circle_iff (M : F × F) (r : F) (P : F × F) :
    P ∈ circle M r ↔ (P.1 - M.1) ^ 2 + (P.2 - M.2) ^ 2 = r ^ 2 := Iff.rfl
theorem mem_circle_zero_origin_iff (r : F) (P : F × F) :
    P ∈ circle (0, 0) r ↔ P.1 ^ 2 + P.2 ^ 2 = r ^ 2 := by simp
theorem mem_circle_iff_sqDist (M : F × F) (r : F) (P : F × F) :
    P ∈ circle M r ↔ sqDist P M = r ^ 2 := Iff.rfl
@[simp] theorem circle_neg_radius (M : F × F) (r : F) : circle M (-r) = circle M r := by ext P; simp
/-- `(M.1 + r, M.2)` lies on `circle M r`. -/
theorem add_radius_fst_mem_circle (M : F × F) (r : F) : (M.1 + r, M.2) ∈ circle M r := by simp
/-- `(M.1 - r, M.2)` lies on `circle M r`. -/
theorem sub_radius_fst_mem_circle (M : F × F) (r : F) : (M.1 - r, M.2) ∈ circle M r := by simp
/-- `(M.1, M.2 + r)` lies on `circle M r`. -/
theorem add_radius_snd_mem_circle (M : F × F) (r : F) : (M.1, M.2 + r) ∈ circle M r := by simp
/-- `(M.1, M.2 - r)` lies on `circle M r`. -/
theorem sub_radius_snd_mem_circle (M : F × F) (r : F) : (M.1, M.2 - r) ∈ circle M r := by simp
/-- Every circle `circle M r` is nonempty. -/
theorem circle_nonempty (M : F × F) (r : F) : (circle M r).Nonempty :=
  ⟨(M.1 + r, M.2), add_radius_fst_mem_circle M r⟩
/-- If `-1` is not a square in `F`, the degenerate circle `circle M 0` consists solely of `M`. -/
theorem circle_zero_eq_singleton_of_not_isSquare_neg_one (hns : ¬ IsSquare (-1 : F))
    (M : F × F) : circle M 0 = {M} := by
  ext P; rw [mem_circle_iff_sqDist, zero_pow (by decide),
    sqDist_eq_zero_iff_of_not_isSquare_neg_one hns, Set.mem_singleton_iff]
/-- If `IsSquare (-1 : F)`, then `circle M 0` contains a point distinct from `M`. -/
theorem exists_ne_mem_circle_zero_of_isSquare_neg_one (hsq : IsSquare (-1 : F)) (M : F × F) :
    ∃ P ∈ circle M 0, P ≠ M := by
  rcases hsq with ⟨i, hi⟩
  refine ⟨(M.1 + 1, M.2 + i), ?_,
    fun h ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrArg Prod.fst h)⟩
  simp only [mem_circle_iff, add_sub_cancel_left, one_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [sq, ← hi, add_neg_cancel]
theorem translation_mem_circle_iff (Q M : F × F) (r : F) (P : F × F) :
    translation Q P ∈ circle (translation Q M) r ↔ P ∈ circle M r := by
  simp [add_sub_add_right_eq_sub]
/-- Translations map circles onto translated circles. -/
theorem translation_image_circle (Q M : F × F) (r : F) :
    translation Q '' circle M r = circle (translation Q M) r := by
  ext P; refine ⟨by rintro ⟨R, hR, rfl⟩; exact (translation_mem_circle_iff Q M r R).mpr hR, ?_⟩
  intro hP; refine ⟨(translation Q).symm P, ?_, (translation Q).apply_symm_apply P⟩
  rw [← translation_mem_circle_iff Q M r]; simpa using hP
/-- Squared distance is invariant under translations. -/
theorem sqDist_translation (R P Q : F × F) :
    sqDist (translation R P) (translation R Q) = sqDist P Q := by
  simp only [sqDist_apply, translation_apply]; ring
/-- Squared distance is invariant under rotations around the origin. -/
theorem sqDist_rotationOrigin {a b : F} (hab : a ^ 2 + b ^ 2 = 1) (P Q : F × F) :
    sqDist (rotationOrigin a b hab P) (rotationOrigin a b hab Q) = sqDist P Q := by
  simp only [sqDist_apply, rotationOrigin_apply]
  calc (a * P.1 + b * P.2 - (a * Q.1 + b * Q.2)) ^ 2 +
        (-b * P.1 + a * P.2 - (-b * Q.1 + a * Q.2)) ^ 2
      = (a ^ 2 + b ^ 2) * ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2) := by ring
    _ = (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2 := by rw [hab, one_mul]
/-- Squared distance is invariant under rotations around any center `M`. -/
theorem sqDist_rotationAround (M : F × F) {a b : F} (hab : a ^ 2 + b ^ 2 = 1) (P Q : F × F) :
    sqDist (rotationAround M a b hab P) (rotationAround M a b hab Q) = sqDist P Q := by
  simp only [rotationAround_eq_conj, Equiv.Perm.mul_apply, translation_inv]
  rw [sqDist_translation, sqDist_rotationOrigin hab, sqDist_translation]
/-- Squared distance is invariant under `translationSubgroup F`. -/
theorem sqDist_translationSubgroup {σ : Equiv.Perm (F × F)}
    (hσ : σ ∈ translationSubgroup F) (P Q : F × F) : sqDist (σ P) (σ Q) = sqDist P Q := by
  rcases hσ with ⟨R, rfl⟩; exact sqDist_translation R P Q
/-- Squared distance is invariant under `rotationSubgroup F M`. -/
theorem sqDist_rotationSubgroup {M : F × F} {σ : Equiv.Perm (F × F)}
    (hσ : σ ∈ rotationSubgroup F M) (P Q : F × F) : sqDist (σ P) (σ Q) = sqDist P Q := by
  rcases hσ with ⟨a, b, hab, rfl⟩; exact sqDist_rotationAround M hab P Q
/-- Scaling the plane by `c : F` multiplies squared distances by `c ^ 2`. -/
theorem sqDist_scale (c : F) (P Q : F × F) : sqDist (c • P) (c • Q) = c ^ 2 * sqDist P Q := by
  simp only [sqDist_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
/-- Scaling maps a circle into the scaled circle. -/
theorem smul_mem_circle_of_mem (c : F) {M : F × F} {r : F} {P : F × F} (hP : P ∈ circle M r) :
    c • P ∈ circle (c • M) (c * r) := by
  rw [mem_circle_iff_sqDist, sqDist_scale, (mem_circle_iff_sqDist M r P).mp hP]; ring
theorem smul_mem_circle_iff {c : F} (hc : c ≠ 0) (M : F × F) (r : F) (P : F × F) :
    c • P ∈ circle (c • M) (c * r) ↔ P ∈ circle M r := by
  rw [mem_circle_iff_sqDist, mem_circle_iff_sqDist, sqDist_scale, mul_pow]
  exact mul_right_inj' (pow_ne_zero 2 hc)
theorem rotationOrigin_mem_circle_iff {a b : F} (hab : a ^ 2 + b ^ 2 = 1) (r : F) (P : F × F) :
    rotationOrigin a b hab P ∈ circle (0, 0) r ↔ P ∈ circle (0, 0) r := by
  have hsq : sqDist (rotationOrigin a b hab P) (0, 0) = sqDist P (0, 0) := by
    nth_rw 1 [← rotationOrigin_zero hab]; exact sqDist_rotationOrigin hab P (0, 0)
  rw [mem_circle_iff_sqDist, mem_circle_iff_sqDist, hsq]
theorem rotationAround_mem_circle_iff (M : F × F) {a b : F} (hab : a ^ 2 + b ^ 2 = 1)
    (r : F) (P : F × F) : rotationAround M a b hab P ∈ circle M r ↔ P ∈ circle M r := by
  have hsq : sqDist (rotationAround M a b hab P) M = sqDist P M := by
    nth_rw 2 [← rotationAround_self M hab]; exact sqDist_rotationAround M hab P M
  rw [mem_circle_iff_sqDist, mem_circle_iff_sqDist, hsq]
theorem rotationSubgroup_mem_circle_iff {M : F × F} {σ : Equiv.Perm (F × F)}
    (hσ : σ ∈ rotationSubgroup F M) (r : F) (P : F × F) : σ P ∈ circle M r ↔ P ∈ circle M r := by
  rcases hσ with ⟨a, b, hab, rfl⟩; exact rotationAround_mem_circle_iff M hab r P
/-- Every rotation around `M` maps `circle M r` to itself. -/
theorem rotationSubgroup_mapsTo_circle {M : F × F} {σ : Equiv.Perm (F × F)}
    (hσ : σ ∈ rotationSubgroup F M) (r : F) : Set.MapsTo σ (circle M r) (circle M r) :=
  fun P hP ↦ (rotationSubgroup_mem_circle_iff hσ r P).mpr hP
/-- Every rotation around `M` restricts to a bijection on `circle M r`. -/
theorem rotationSubgroup_bijOn_circle {M : F × F} {σ : Equiv.Perm (F × F)}
    (hσ : σ ∈ rotationSubgroup F M) (r : F) : Set.BijOn σ (circle M r) (circle M r) :=
  ⟨rotationSubgroup_mapsTo_circle hσ r, σ.injective.injOn, fun P hP ↦
    ⟨σ⁻¹ P, (rotationSubgroup_mem_circle_iff (inv_mem hσ) r P).mpr hP, by simp⟩⟩
/-- For `r ≠ 0`, any point on `circle M r` maps to any other point on `circle M r` via a
rotation around `M`. -/
theorem exists_rotationAround_apply_eq {M : F × F} {r : F} (hr : r ≠ 0) {P Q : F × F}
    (hP : P ∈ circle M r) (hQ : Q ∈ circle M r) :
    ∃ a b : F, ∃ hab : a ^ 2 + b ^ 2 = 1, rotationAround M a b hab P = Q := by
  rw [mem_circle_iff] at hP hQ
  set u₁ := P.1 - M.1; set u₂ := P.2 - M.2; set v₁ := Q.1 - M.1; set v₂ := Q.2 - M.2
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  let a := (u₁ * v₁ + u₂ * v₂) / r ^ 2; let b := (u₂ * v₁ - u₁ * v₂) / r ^ 2
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    have hnum : (u₁ * v₁ + u₂ * v₂) ^ 2 + (u₂ * v₁ - u₁ * v₂) ^ 2 =
        (u₁ ^ 2 + u₂ ^ 2) * (v₁ ^ 2 + v₂ ^ 2) := by ring
    rw [div_pow, div_pow, ← add_div, hnum, hP, hQ, ← sq, div_self (pow_ne_zero 2 hr2)]
  refine ⟨a, b, hab, ?_⟩
  ext <;> simp only [rotationAround_apply]
  · calc ((u₁ * v₁ + u₂ * v₂) / r ^ 2) * u₁ + ((u₂ * v₁ - u₁ * v₂) / r ^ 2) * u₂ + M.1
        = (u₁ ^ 2 + u₂ ^ 2) * v₁ / r ^ 2 + M.1 := by ring
      _ = Q.1 := by rw [hP, mul_div_cancel_left₀ _ hr2, sub_add_cancel]
  · calc -((u₂ * v₁ - u₁ * v₂) / r ^ 2) * u₁ + ((u₁ * v₁ + u₂ * v₂) / r ^ 2) * u₂ + M.2
        = (u₁ ^ 2 + u₂ ^ 2) * v₂ / r ^ 2 + M.2 := by ring
      _ = Q.2 := by rw [hP, mul_div_cancel_left₀ _ hr2, sub_add_cancel]
/-- When `r ≠ 0`, `rotationSubgroup F M` acts transitively on `circle M r`. -/
theorem rotationSubgroup_transitive_on_circle {M : F × F} {r : F} (hr : r ≠ 0) {P Q : F × F}
    (hP : P ∈ circle M r) (hQ : Q ∈ circle M r) : ∃ σ ∈ rotationSubgroup F M, σ P = Q := by
  obtain ⟨a, b, hab, hPQ⟩ := exists_rotationAround_apply_eq hr hP hQ
  exact ⟨rotationAround M a b hab, rotationAround_mem_rotationSubgroup M hab, hPQ⟩
end CirclesAndDist

/-! ### 5. Rational Point Sets, Circular Point Sets, and Maximality -/

section PointSets

variable {F : Type*} [Field F]

/-- Two points `P, Q : F × F` have rational squared distance when `sqDist P Q` is a square in
the prime subfield of `F`. -/
def HasRationalSqDist (P Q : F × F) : Prop := IsPrimeSquare (sqDist P Q)
theorem hasRationalSqDist_def (P Q : F × F) :
    HasRationalSqDist P Q ↔ IsPrimeSquare (sqDist P Q) := Iff.rfl
@[simp] theorem hasRationalSqDist_self (P : F × F) : HasRationalSqDist P P := by
  rw [hasRationalSqDist_def, sqDist_self]; exact isPrimeSquare_zero
theorem hasRationalSqDist_comm (P Q : F × F) :
    HasRationalSqDist P Q ↔ HasRationalSqDist Q P := by
  simp only [hasRationalSqDist_def, sqDist_comm]
theorem hasRationalSqDist_translation (R P Q : F × F) :
    HasRationalSqDist (translation R P) (translation R Q) ↔ HasRationalSqDist P Q := by
  simp only [hasRationalSqDist_def, sqDist_translation]
theorem hasRationalSqDist_rotationOrigin {a b : F} (hab : a ^ 2 + b ^ 2 = 1) (P Q : F × F) :
    HasRationalSqDist (rotationOrigin a b hab P) (rotationOrigin a b hab Q) ↔
      HasRationalSqDist P Q := by simp only [hasRationalSqDist_def, sqDist_rotationOrigin]
theorem hasRationalSqDist_rotationAround (M : F × F) {a b : F} (hab : a ^ 2 + b ^ 2 = 1)
    (P Q : F × F) : HasRationalSqDist (rotationAround M a b hab P)
      (rotationAround M a b hab Q) ↔ HasRationalSqDist P Q := by
  simp only [hasRationalSqDist_def, sqDist_rotationAround]
theorem hasRationalSqDist_smul_iff {c : F} (hc : c ∈ (⊥ : Subfield F)) (hc₀ : c ≠ 0)
    (P Q : F × F) : HasRationalSqDist (c • P) (c • Q) ↔ HasRationalSqDist P Q := by
  rw [hasRationalSqDist_def, hasRationalSqDist_def, sqDist_scale, isPrimeSquare_sq_mul_iff hc hc₀]

/-- `S ⊆ F × F` is a rational point set if all pairs in `S` have rational squared distance. -/
def IsRationalPointSet (S : Set (F × F)) : Prop :=
  ∀ ⦃P⦄, P ∈ S → ∀ ⦃Q⦄, Q ∈ S → HasRationalSqDist P Q
theorem isRationalPointSet_def (S : Set (F × F)) :
    IsRationalPointSet S ↔ ∀ ⦃P⦄, P ∈ S → ∀ ⦃Q⦄, Q ∈ S → HasRationalSqDist P Q := Iff.rfl
@[simp] theorem isRationalPointSet_empty : IsRationalPointSet (∅ : Set (F × F)) :=
  fun _ hP ↦ False.elim hP
@[simp] theorem isRationalPointSet_singleton (P : F × F) :
    IsRationalPointSet ({P} : Set (F × F)) := by
  intro A hA B hB; rw [Set.mem_singleton_iff] at hA hB; rw [hA, hB]; exact hasRationalSqDist_self P
/-- Subsets of rational point sets are rational point sets. -/
theorem IsRationalPointSet.mono {S T : Set (F × F)} (hST : S ⊆ T) (hT : IsRationalPointSet T) :
    IsRationalPointSet S := fun _ hP _ hQ ↦ hT (hST hP) (hST hQ)
theorem isRationalPointSet_insert_iff {P : F × F} {S : Set (F × F)} :
    IsRationalPointSet (insert P S) ↔ IsRationalPointSet S ∧ ∀ Q ∈ S, HasRationalSqDist P Q := by
  refine ⟨fun h ↦ ⟨h.mono (Set.subset_insert P S),
    fun Q hQ ↦ h (Set.mem_insert P S) (Set.mem_insert_of_mem P hQ)⟩, ?_⟩
  rintro ⟨hS, hPS⟩ A hA B hB
  rcases Set.mem_insert_iff.mp hA with rfl | hAS <;>
    rcases Set.mem_insert_iff.mp hB with rfl | hBS
  exacts [hasRationalSqDist_self _, hPS B hBS, (hasRationalSqDist_comm B _).mp (hPS A hAS),
    hS hAS hBS]
private lemma isRationalPointSet_image_equiv {σ : Equiv.Perm (F × F)}
    (hσ : ∀ P Q : F × F, HasRationalSqDist (σ P) (σ Q) ↔ HasRationalSqDist P Q)
    (S : Set (F × F)) : IsRationalPointSet (σ '' S) ↔ IsRationalPointSet S :=
  ⟨fun h P hP Q hQ ↦ (hσ P Q).mp (h (Set.mem_image_of_mem σ hP) (Set.mem_image_of_mem σ hQ)),
    by rintro h _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩; exact (hσ P Q).mpr (h hP hQ)⟩
@[simp] theorem isRationalPointSet_image_translation (R : F × F) (S : Set (F × F)) :
    IsRationalPointSet (translation R '' S) ↔ IsRationalPointSet S :=
  isRationalPointSet_image_equiv (hasRationalSqDist_translation R) S
@[simp] theorem isRationalPointSet_image_rotationOrigin {a b : F} (hab : a ^ 2 + b ^ 2 = 1)
    (S : Set (F × F)) : IsRationalPointSet (rotationOrigin a b hab '' S) ↔ IsRationalPointSet S :=
  isRationalPointSet_image_equiv (hasRationalSqDist_rotationOrigin hab) S
theorem isRationalPointSet_image_rotationAround (M : F × F) {a b : F}
    (hab : a ^ 2 + b ^ 2 = 1) (S : Set (F × F)) :
    IsRationalPointSet (rotationAround M a b hab '' S) ↔ IsRationalPointSet S :=
  isRationalPointSet_image_equiv (hasRationalSqDist_rotationAround M hab) S

/-- A circular point set for `circle M r` is a rational point set inside `circle M r`. -/
def IsCircularPointSet (M : F × F) (r : F) (S : Set (F × F)) : Prop :=
  IsRationalPointSet S ∧ S ⊆ circle M r
theorem isCircularPointSet_def (M : F × F) (r : F) (S : Set (F × F)) :
    IsCircularPointSet M r S ↔ IsRationalPointSet S ∧ S ⊆ circle M r := Iff.rfl
@[simp] theorem isCircularPointSet_empty (M : F × F) (r : F) : IsCircularPointSet M r ∅ :=
  ⟨isRationalPointSet_empty, Set.empty_subset _⟩
@[simp] theorem isCircularPointSet_singleton_iff (M : F × F) (r : F) (P : F × F) :
    IsCircularPointSet M r {P} ↔ P ∈ circle M r := by simp [isCircularPointSet_def]
/-- Subsets of circular point sets on `circle M r` are circular point sets. -/
theorem IsCircularPointSet.mono {M : F × F} {r : F} {S T : Set (F × F)}
    (hST : S ⊆ T) (hT : IsCircularPointSet M r T) : IsCircularPointSet M r S :=
  ⟨hT.1.mono hST, hST.trans hT.2⟩
theorem isCircularPointSet_insert_iff {M : F × F} {r : F} {P : F × F} {S : Set (F × F)} :
    IsCircularPointSet M r (insert P S) ↔
      P ∈ circle M r ∧ IsCircularPointSet M r S ∧ ∀ Q ∈ S, HasRationalSqDist P Q := by
  rw [isCircularPointSet_def, isRationalPointSet_insert_iff, Set.insert_subset_iff,
    isCircularPointSet_def]; tauto
private lemma isCircularPointSet_image_equiv {M M' : F × F} {r : F} {σ : Equiv.Perm (F × F)}
    (hdist : ∀ P Q : F × F, HasRationalSqDist (σ P) (σ Q) ↔ HasRationalSqDist P Q)
    (hcir : ∀ P : F × F, σ P ∈ circle M' r ↔ P ∈ circle M r) (S : Set (F × F)) :
    IsCircularPointSet M' r (σ '' S) ↔ IsCircularPointSet M r S := by
  rw [isCircularPointSet_def, isCircularPointSet_def, isRationalPointSet_image_equiv hdist S,
    and_congr_right_iff]
  intro _; exact ⟨fun h P hP ↦ (hcir P).mp (h (Set.mem_image_of_mem σ hP)),
    by rintro h _ ⟨P, hP, rfl⟩; exact (hcir P).mpr (h hP)⟩
theorem isCircularPointSet_image_translation (Q M : F × F) (r : F) (S : Set (F × F)) :
    IsCircularPointSet (translation Q M) r (translation Q '' S) ↔ IsCircularPointSet M r S :=
  isCircularPointSet_image_equiv (hasRationalSqDist_translation Q)
    (translation_mem_circle_iff Q M r) S
theorem isCircularPointSet_image_rotationAround (M : F × F) {a b : F}
    (hab : a ^ 2 + b ^ 2 = 1) (r : F) (S : Set (F × F)) :
    IsCircularPointSet M r (rotationAround M a b hab '' S) ↔ IsCircularPointSet M r S :=
  isCircularPointSet_image_equiv (hasRationalSqDist_rotationAround M hab)
    (rotationAround_mem_circle_iff M hab r) S

/-- `S` is e-maximal for `circle M r` if no point of `circle M r \ S` preserves circularity. -/
def IsEMaximalCircularPointSet (M : F × F) (r : F) (S : Set (F × F)) : Prop :=
  IsCircularPointSet M r S ∧ ∀ P ∈ circle M r, P ∉ S → ¬ IsCircularPointSet M r (insert P S)
theorem isEMaximalCircularPointSet_def (M : F × F) (r : F) (S : Set (F × F)) :
    IsEMaximalCircularPointSet M r S ↔
      IsCircularPointSet M r S ∧ ∀ P ∈ circle M r, P ∉ S → ¬ IsCircularPointSet M r (insert P S) :=
  Iff.rfl
theorem isEMaximalCircularPointSet_iff_forall_mem (M : F × F) (r : F) (S : Set (F × F)) :
    IsEMaximalCircularPointSet M r S ↔
      IsCircularPointSet M r S ∧ ∀ P ∈ circle M r, (∀ Q ∈ S, HasRationalSqDist P Q) → P ∈ S := by
  rw [isEMaximalCircularPointSet_def, and_congr_right_iff]
  intro _; refine forall₂_congr fun P hP ↦ ?_; rw [isCircularPointSet_insert_iff]; tauto
/-- `IsEMaximalCircularPointSet M r` coincides with order-theoretic maximality. -/
theorem isEMaximalCircularPointSet_iff_maximal (M : F × F) (r : F) (S : Set (F × F)) :
    IsEMaximalCircularPointSet M r S ↔ Maximal (IsCircularPointSet M r) S := by
  rw [isEMaximalCircularPointSet_def]
  refine ⟨fun ⟨hS, hmax⟩ ↦ ⟨hS, fun T hT hST P hPT ↦ ?_⟩,
    fun ⟨hS, hmax⟩ ↦ ⟨hS, fun P _ hPS hins ↦
      hPS (hmax hins (Set.subset_insert P S) (Set.mem_insert P S))⟩⟩
  by_contra hPS; exact hmax P (hT.2 hPT) hPS (hT.mono (Set.insert_subset hPT hST))
/-- Every e-maximal circular point set is nonempty because `circle M r` is nonempty. -/
theorem IsEMaximalCircularPointSet.nonempty {M : F × F} {r : F} {S : Set (F × F)}
    (hS : IsEMaximalCircularPointSet M r S) : S.Nonempty := by
  by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
  obtain ⟨P, hP⟩ := circle_nonempty M r
  exact (isEMaximalCircularPointSet_iff_forall_mem M r ∅).mp hS |>.2 P hP fun _ h ↦ False.elim h
/-- Every circular point set on `circle M r` extends to an e-maximal circular point set. -/
theorem exists_isEMaximalCircularPointSet_of_isCircularPointSet {M : F × F} {r : F}
    {S : Set (F × F)} (hS : IsCircularPointSet M r S) :
    ∃ T : Set (F × F), S ⊆ T ∧ IsEMaximalCircularPointSet M r T := by
  let 𝒞 : Set (Set (F × F)) := { T : Set (F × F) | S ⊆ T ∧ IsCircularPointSet M r T }
  have hchain : ∀ c ⊆ 𝒞, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ 𝒞, ∀ T ∈ c, T ⊆ ub := by
    intro c hc hch ⟨T₀, hT₀⟩
    refine ⟨⋃₀ c, ⟨(hc hT₀).1.trans (Set.subset_sUnion_of_mem hT₀), ?_,
      Set.sUnion_subset fun T hT ↦ (hc hT).2.2⟩, fun T hT ↦ Set.subset_sUnion_of_mem hT⟩
    rintro P ⟨T₁, hT₁, hPT₁⟩ Q ⟨T₂, hT₂, hQT₂⟩
    rcases hch.total hT₁ hT₂ with h12 | h21
    exacts [(hc hT₂).2.1 (h12 hPT₁) hQT₂, (hc hT₁).2.1 hPT₁ (h21 hQT₂)]
  obtain ⟨M₀, hSM₀, hM₀_mem, hmax⟩ := zorn_subset_nonempty 𝒞 hchain S ⟨Set.Subset.rfl, hS⟩
  refine ⟨M₀, hSM₀, (isEMaximalCircularPointSet_iff_maximal M r M₀).mpr ⟨hM₀_mem.2, ?_⟩⟩
  exact fun T hT hM₀T ↦ hmax ⟨hSM₀.trans hM₀T, hT⟩ hM₀T
/-- For every center `M` and radius `r`, an e-maximal circular point set exists on `circle M r`. -/
theorem exists_isEMaximalCircularPointSet (M : F × F) (r : F) :
    ∃ S : Set (F × F), IsEMaximalCircularPointSet M r S :=
  let ⟨S, _, hS⟩ := exists_isEMaximalCircularPointSet_of_isCircularPointSet
    (isCircularPointSet_empty M r); ⟨S, hS⟩
private lemma isEMaximalCircularPointSet_image_equiv {M M' : F × F} {r : F}
    {σ : Equiv.Perm (F × F)}
    (hdist : ∀ P Q : F × F, HasRationalSqDist (σ P) (σ Q) ↔ HasRationalSqDist P Q)
    (hcir : ∀ P : F × F, σ P ∈ circle M' r ↔ P ∈ circle M r) (S : Set (F × F)) :
    IsEMaximalCircularPointSet M' r (σ '' S) ↔ IsEMaximalCircularPointSet M r S := by
  rw [isEMaximalCircularPointSet_iff_forall_mem, isEMaximalCircularPointSet_iff_forall_mem,
    isCircularPointSet_image_equiv hdist hcir S, and_congr_right_iff]
  intro _; constructor
  · intro hmax P hP hPQ
    have hmem : σ P ∈ σ '' S := hmax (σ P) ((hcir P).mpr hP) <| by
      rintro _ ⟨Q, hQ, rfl⟩; exact (hdist P Q).mpr (hPQ Q hQ)
    rcases hmem with ⟨Q, hQ, hQP⟩; rw [← σ.injective hQP]; exact hQ
  · intro hmax P hP hPQ
    refine ⟨σ.symm P, hmax (σ.symm P) ((hcir (σ.symm P)).mp (by simpa using hP))
      fun Q hQ ↦ ?_, σ.apply_symm_apply P⟩
    have h := hPQ (σ Q) (Set.mem_image_of_mem σ hQ)
    rwa [← hdist (σ.symm P) Q, σ.apply_symm_apply]
theorem isEMaximalCircularPointSet_image_translation (Q M : F × F) (r : F) (S : Set (F × F)) :
    IsEMaximalCircularPointSet (translation Q M) r (translation Q '' S) ↔
      IsEMaximalCircularPointSet M r S :=
  isEMaximalCircularPointSet_image_equiv (hasRationalSqDist_translation Q)
    (translation_mem_circle_iff Q M r) S
theorem isEMaximalCircularPointSet_image_rotationAround (M : F × F) {a b : F}
    (hab : a ^ 2 + b ^ 2 = 1) (r : F) (S : Set (F × F)) :
    IsEMaximalCircularPointSet M r (rotationAround M a b hab '' S) ↔
      IsEMaximalCircularPointSet M r S :=
  isEMaximalCircularPointSet_image_equiv (hasRationalSqDist_rotationAround M hab)
    (rotationAround_mem_circle_iff M hab r) S

/-- `S` is c-maximal for `circle M r` if it is e-maximal of maximum cardinality among e-maximal
circular point sets on `circle M r`. -/
def IsCMaximalCircularPointSet (M : F × F) (r : F) (S : Set (F × F)) : Prop :=
  IsEMaximalCircularPointSet M r S ∧
    ∀ T : Set (F × F), IsEMaximalCircularPointSet M r T → Cardinal.mk T ≤ Cardinal.mk S
theorem isCMaximalCircularPointSet_def (M : F × F) (r : F) (S : Set (F × F)) :
    IsCMaximalCircularPointSet M r S ↔
      IsEMaximalCircularPointSet M r S ∧
        ∀ T : Set (F × F), IsEMaximalCircularPointSet M r T → Cardinal.mk T ≤ Cardinal.mk S :=
  Iff.rfl
/-- Every c-maximal circular point set is nonempty. -/
theorem IsCMaximalCircularPointSet.nonempty {M : F × F} {r : F} {S : Set (F × F)}
    (hS : IsCMaximalCircularPointSet M r S) : S.Nonempty := hS.1.nonempty
/-- A c-maximal circular point set has cardinality at least that of any circular point set. -/
theorem IsCMaximalCircularPointSet.card_le_of_isCircularPointSet {M : F × F} {r : F}
    {S T : Set (F × F)} (hS : IsCMaximalCircularPointSet M r S)
    (hT : IsCircularPointSet M r T) : Cardinal.mk T ≤ Cardinal.mk S := by
  obtain ⟨T', hTT', hT'⟩ := exists_isEMaximalCircularPointSet_of_isCircularPointSet hT
  exact (Cardinal.mk_le_mk_of_subset hTT').trans (hS.2 T' hT')
/-- A circular point set is c-maximal iff it is e-maximal and dominates all circular point sets. -/
theorem isCMaximalCircularPointSet_iff_isCircularPointSet (M : F × F) (r : F) (S : Set (F × F)) :
    IsCMaximalCircularPointSet M r S ↔
      IsEMaximalCircularPointSet M r S ∧
        ∀ T : Set (F × F), IsCircularPointSet M r T → Cardinal.mk T ≤ Cardinal.mk S :=
  ⟨fun h ↦ ⟨h.1, fun _ hT ↦ h.card_le_of_isCircularPointSet hT⟩,
    fun h ↦ ⟨h.1, fun _ hT ↦ h.2 _ hT.1⟩⟩
/-- Over any finite field `F`, every circle admits a c-maximal circular point set. -/
theorem exists_isCMaximalCircularPointSet_of_finite [Finite F] (M : F × F) (r : F) :
    ∃ S : Set (F × F), IsCMaximalCircularPointSet M r S := by
  classical
  have _ : Fintype (F × F) := Fintype.ofFinite (F × F)
  let 𝒜 : Finset (Finset (F × F)) :=
    Finset.univ.filter fun T : Finset (F × F) ↦ IsEMaximalCircularPointSet M r (T : Set (F × F))
  have h𝒜 : 𝒜.Nonempty := by
    obtain ⟨S₀, hS₀⟩ := exists_isEMaximalCircularPointSet M r
    exact ⟨Set.toFinset S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hS₀⟩⟩
  obtain ⟨S₀, hS₀𝒜, hmax⟩ := Finset.exists_max_image 𝒜 Finset.card h𝒜
  refine ⟨(S₀ : Set (F × F)), (Finset.mem_filter.mp hS₀𝒜).2, fun T hT ↦ ?_⟩
  have hle : (Set.toFinset T).card ≤ S₀.card :=
    hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hT⟩)
  rw [← Set.coe_toFinset T, Cardinal.mk_fintype, Cardinal.mk_fintype]
  exact Nat.cast_le.mpr (by simpa [Fintype.card_coe] using hle)

private lemma isCMaximalCircularPointSet_image_equiv {M M' : F × F} {r : F}
    {σ : Equiv.Perm (F × F)}
    (hdist : ∀ P Q : F × F, HasRationalSqDist (σ P) (σ Q) ↔ HasRationalSqDist P Q)
    (hcir : ∀ P : F × F, σ P ∈ circle M' r ↔ P ∈ circle M r) (S : Set (F × F)) :
    IsCMaximalCircularPointSet M' r (σ '' S) ↔ IsCMaximalCircularPointSet M r S := by
  have heq : ∀ T : Set (F × F), Cardinal.mk (σ '' T) = Cardinal.mk T := fun T ↦
    Cardinal.mk_congr (Equiv.Set.imageOfInjOn σ T σ.injective.injOn).symm
  rw [isCMaximalCircularPointSet_def, isCMaximalCircularPointSet_def,
    isEMaximalCircularPointSet_image_equiv hdist hcir S, heq S, and_congr_right_iff]
  intro _; refine ⟨fun hmax T hT ↦ ?_, fun hmax T hT ↦ ?_⟩
  · rw [← heq T]; exact hmax (σ '' T) ((isEMaximalCircularPointSet_image_equiv hdist hcir T).mpr hT)
  · have hT' : ⇑σ '' (⇑σ.symm '' T) = T := by
      ext x; exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
        fun hx ↦ ⟨σ.symm x, ⟨x, hx, rfl⟩, σ.apply_symm_apply x⟩⟩
    rw [← hT', heq]
    exact hmax (⇑σ.symm '' T)
      ((isEMaximalCircularPointSet_image_equiv hdist hcir (⇑σ.symm '' T)).mp (hT'.symm ▸ hT))

theorem isCMaximalCircularPointSet_image_translation (Q M : F × F) (r : F) (S : Set (F × F)) :
    IsCMaximalCircularPointSet (translation Q M) r (translation Q '' S) ↔
      IsCMaximalCircularPointSet M r S :=
  isCMaximalCircularPointSet_image_equiv (hasRationalSqDist_translation Q)
    (translation_mem_circle_iff Q M r) S
theorem isCMaximalCircularPointSet_image_rotationAround (M : F × F) {a b : F}
    (hab : a ^ 2 + b ^ 2 = 1) (r : F) (S : Set (F × F)) :
    IsCMaximalCircularPointSet M r (rotationAround M a b hab '' S) ↔
      IsCMaximalCircularPointSet M r S :=
  isCMaximalCircularPointSet_image_equiv (hasRationalSqDist_rotationAround M hab)
    (rotationAround_mem_circle_iff M hab r) S

end PointSets

/-! ### 6. Concrete Examples over `ZMod 7` -/
section ZModSevenExamples

/-- Primality of `7` for the `ZMod 7` field instance in concrete examples. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Exact enumeration of the unit circle `C((0, 0), 1)` over `ZMod 7`. -/
theorem circle_zero_one_zmod_seven_eq :
    circle (0, 0) (1 : ZMod 7) =
      {(0, 1), (0, 6), (1, 0), (2, 2), (2, 5), (5, 2), (5, 5), (6, 0)} := by
  ext ⟨x, y⟩
  simp only [mem_circle_zero_origin_iff, one_pow, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases x <;> fin_cases y <;> decide

/-- The unit circle `C((0, 0), 1)` over `ZMod 7` has cardinality `8`. -/
theorem natCard_circle_zero_one_zmod_seven : Nat.card (circle (0, 0) (1 : ZMod 7)) = 8 := by
  let s : Finset (ZMod 7 × ZMod 7) :=
    {(0, 1), (0, 6), (1, 0), (2, 2), (2, 5), (5, 2), (5, 5), (6, 0)}
  have hs : (s : Set (ZMod 7 × ZMod 7)) = circle (0, 0) (1 : ZMod 7) := by
    rw [circle_zero_one_zmod_seven_eq]; simp [s]
  rw [← hs, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide

/-- The squares in `ZMod 7` are precisely `0, 1, 2, 4`. -/
theorem isSquare_zmod_seven_iff (x : ZMod 7) :
    IsSquare x ↔ x ∈ ({0, 1, 2, 4} : Set (ZMod 7)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, ?_⟩
  · subst hy; fin_cases y <;> decide
  · rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, by decide⟩, ⟨2, by decide⟩]

/-- The prime-field squares in `ZMod 7` are precisely `0, 1, 2, 4`. -/
theorem isPrimeSquare_zmod_seven_iff (x : ZMod 7) :
    IsPrimeSquare x ↔ x ∈ ({0, 1, 2, 4} : Set (ZMod 7)) := by
  rw [isPrimeSquare_zmod_iff, isSquare_zmod_seven_iff]

/-- In `ZMod 7`, `(0, 1)` and `(1, 0)` have rational squared distance `2`. -/
theorem hasRationalSqDist_zmod_seven_example_pos :
    HasRationalSqDist ((0 : ZMod 7), 1) (1, 0) := by
  rw [hasRationalSqDist_def, isPrimeSquare_zmod_seven_iff, sqDist_apply]; decide

/-- In `ZMod 7`, `(0, 1)` and `(2, 2)` do not have rational squared distance (`sqDist = 5`). -/
theorem not_hasRationalSqDist_zmod_seven_example_neg :
    ¬ HasRationalSqDist ((0 : ZMod 7), 1) (2, 2) := by
  rw [hasRationalSqDist_def, isPrimeSquare_zmod_seven_iff, sqDist_apply]; decide

/-- The four-point set `{(0, 1), (0, 6), (1, 0), (6, 0)}` is an e-maximal circular point set on
`C((0, 0), 1)` over `ZMod 7`. -/
theorem isEMaximalCircularPointSet_zmod_seven_example :
    IsEMaximalCircularPointSet (0, 0) (1 : ZMod 7) {(0, 1), (0, 6), (1, 0), (6, 0)} := by
  rw [isEMaximalCircularPointSet_iff_forall_mem, isCircularPointSet_def]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro P hP Q hQ; rw [hasRationalSqDist_def, isPrimeSquare_zmod_seven_iff, sqDist_apply]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP hQ
    rcases hP with rfl | rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl | rfl <;> decide
  · intro P hP; rw [circle_zero_one_zmod_seven_eq]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP ⊢; tauto
  · intro P hP hPQ; rw [circle_zero_one_zmod_seven_eq] at hP
    have h01 := hPQ (0, 1) (Set.mem_insert _ _)
    rw [hasRationalSqDist_def, isPrimeSquare_zmod_seven_iff, sqDist_apply] at h01
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP ⊢
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert h01 <;> decide

/-- The four-point set `{(0, 1), (0, 6), (1, 0), (6, 0)}` is c-maximal on `C((0, 0), 1)` over
`ZMod 7`. -/
theorem isCMaximalCircularPointSet_zmod_seven_example :
    IsCMaximalCircularPointSet (0, 0) (1 : ZMod 7) {(0, 1), (0, 6), (1, 0), (6, 0)} := by
  rw [isCMaximalCircularPointSet_iff_isCircularPointSet]
  refine ⟨isEMaximalCircularPointSet_zmod_seven_example, fun T hT ↦ ?_⟩
  let g₁ : Finset (ZMod 7 × ZMod 7) := {(0, 1), (0, 6), (1, 0), (6, 0)}
  let g₂ : Finset (ZMod 7 × ZMod 7) := {(2, 2), (2, 5), (5, 2), (5, 5)}
  have hsub : T ⊆ (g₁ : Set _) ∨ T ⊆ (g₂ : Set _) := by
    by_contra h; push Not at h; rw [Set.not_subset, Set.not_subset] at h
    rcases h with ⟨⟨P, hPT, hPg₁⟩, ⟨Q, hQT, hQg₂⟩⟩
    have hPc := hT.2 hPT; have hQc := hT.2 hQT; rw [circle_zero_one_zmod_seven_eq] at hPc hQc
    have hPQ := hT.1 hPT hQT
    rw [hasRationalSqDist_def, isPrimeSquare_zmod_seven_iff, sqDist_apply] at hPQ
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, g₁, g₂] at hPg₁ hQg₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hPc hQc
    rcases hPc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hQc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      revert hPg₁ hQg₂ hPQ <;> decide
  have hle : ∀ g : Finset (ZMod 7 × ZMod 7), g.card = 4 → T ⊆ (g : Set _) →
      Cardinal.mk T ≤ (4 : Cardinal) := fun g hg hTg ↦ (Cardinal.mk_le_mk_of_subset hTg).trans
    (by rw [Cardinal.mk_fintype]; exact Nat.cast_le.mpr (by simpa [Fintype.card_coe] using hg.le))
  have hc : Cardinal.mk ({(0, 1), (0, 6), (1, 0), (6, 0)} : Set (ZMod 7 × ZMod 7)) = 4 := by
    have hs : (g₁ : Set (ZMod 7 × ZMod 7)) = {(0, 1), (0, 6), (1, 0), (6, 0)} := by simp [g₁]
    rw [← hs, Cardinal.mk_fintype]
    exact Nat.cast_inj.mpr (by simpa [Fintype.card_coe] using (by decide : g₁.card = 4))
  rw [hc]; rcases hsub with h1 | h2; exacts [hle g₁ (by decide) h1, hle g₂ (by decide) h2]

end ZModSevenExamples
end FieldPlane
