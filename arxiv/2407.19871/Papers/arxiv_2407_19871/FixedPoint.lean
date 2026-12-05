module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon Soo Yoo, Mi Yeon Hong, Ji Won Heo,
   Kang Hoon Lee, Ji Won Yoon, "Fast Private Location-based Information Retrieval Over the
   Torus", arXiv:2407.19871, https://arxiv.org/abs/2407.19871. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Signed Fixed-Point GPS Encoding and Bounding Boxes

Formalizes Section 4.1 (`main.tex:271-276`), the MSB sign-flip offset-binary identity used in
Algorithm 2 (`main.tex:289-291,314`), and half-open rectangular GPS bounding boxes from
Section 4.3 (`main.tex:376,408,411`) of `arXiv:2407.19871`.

## Main definitions

* `unsignedVal`, `signedVal`, `flipMsb`, `encodeSigned`: unsigned and signed two's-complement
  values of `l`-bit strings (`Cslib.BitString l`) linked via `Cslib.BitString.equivBitVec`.
* `fixedPointVal`: signed fixed-point real value `signedVal b / 2 ^ fracBits` (`main.tex:273`).
* `BoundingBox`, `BoundingBox.Contains`, `PairwiseDisjoint`: half-open GPS bounding boxes
  `[x₁, x₂) × [y₁, y₂)` and pairwise disjointness (`main.tex:376,408,411`).

## Main results

* `unsignedVal_flipMsb`: flipping the MSB translates signed two's-complement values to unsigned
  integers via `unsignedVal (flipMsb hl b) = signedVal b + 2 ^ (l - 1)`.
* `signedVal_lt_iff_unsignedVal_flipMsb_lt`: signed comparison reduces exactly to unsigned
  comparison after MSB negation (`main.tex:289-291,314`).
* `fixedPointVal_lt_iff`, `gps_range_representable`: order preservation and lossless coverage
  of latitude `[-90, 90]` and longitude `[-180, 180]` for `l ≥ 9` (`main.tex:273`).
-/

public section

namespace Papers.arxiv_2407_19871

/-- Unsigned natural-number value `∑ i, bᵢ · 2ⁱ` of an `l`-bit string (`Cslib.BitString l`). -/
def unsignedVal {l : ℕ} (b : Cslib.BitString l) : ℕ :=
  (Cslib.BitString.equivFin l b : ℕ)

/-- Signed two's-complement integer value of an `l`-bit string (`BitVec.toInt`). -/
def signedVal {l : ℕ} (b : Cslib.BitString l) : ℤ :=
  (Cslib.BitString.equivBitVec b).toInt

/-- Flip the most significant bit (index `l - 1`) of an `l`-bit string (`alg:homcomps`,
`main.tex:289-291`). -/
def flipMsb {l : ℕ} (b : Cslib.BitString l) : Cslib.BitString l :=
  fun i ↦ if i.val = l - 1 then !b i else b i

/-- Pointwise evaluation of `flipMsb`. -/
theorem flipMsb_apply {l : ℕ} (b : Cslib.BitString l) (i : Fin l) :
    flipMsb b i = if i.val = l - 1 then !b i else b i := by
  rfl

/-- Encode a signed integer `z` into its `l`-bit two's-complement representation. -/
def encodeSigned (l : ℕ) (z : ℤ) : Cslib.BitString l :=
  Cslib.BitString.equivBitVec.symm (BitVec.ofInt l z)

/-- Signed fixed-point real value with `fracBits` fractional bits (`main.tex:273`). -/
noncomputable def fixedPointVal (fracBits : ℕ) {l : ℕ} (b : Cslib.BitString l) : ℝ :=
  (signedVal b : ℝ) / (2 : ℝ) ^ fracBits

/-- Unsigned value of a `BitString` matches `BitVec.toNat`. -/
theorem unsignedVal_eq_toNat {l : ℕ} (b : Cslib.BitString l) :
    unsignedVal b = (Cslib.BitString.equivBitVec b).toNat := by
  rw [Cslib.BitString.toNat_equivBitVec_eq_equivFin, unsignedVal]

/-- Decomposition of `unsignedVal` into low bits and MSB. -/
theorem unsignedVal_succ {l : ℕ} (b : Cslib.BitString (l + 1)) :
    unsignedVal b = unsignedVal (Fin.init b) + (b (Fin.last l)).toNat * 2 ^ l := by
  rw [unsignedVal, Cslib.BitString.val_equivFin_succ, unsignedVal]

/-- Unsigned value is strictly bounded by `2 ^ l`. -/
theorem unsignedVal_lt {l : ℕ} (b : Cslib.BitString l) : unsignedVal b < 2 ^ l :=
  (Cslib.BitString.equivFin l b).isLt

/-- All bits below the MSB are unchanged by `flipMsb`. -/
theorem flipMsb_castSucc {k : ℕ} (b : Cslib.BitString (k + 1)) (i : Fin k) :
    flipMsb b i.castSucc = b i.castSucc := by
  simp [flipMsb, Nat.ne_of_lt i.isLt]

/-- `Fin.init` of `flipMsb` equals `Fin.init`. -/
theorem init_flipMsb {k : ℕ} (b : Cslib.BitString (k + 1)) :
    Fin.init (flipMsb b) = Fin.init b := by
  funext i
  exact flipMsb_castSucc b i

/-- `flipMsb` negates the last (MSB) bit. -/
@[simp]
theorem flipMsb_last {k : ℕ} (b : Cslib.BitString (k + 1)) :
    flipMsb b (Fin.last k) = !b (Fin.last k) := by
  simp [flipMsb]

/-- `flipMsb` is an involution. -/
@[simp]
theorem flipMsb_flipMsb {l : ℕ} (b : Cslib.BitString l) :
    flipMsb (flipMsb b) = b := by
  funext i
  by_cases hi : i.val = l - 1 <;> simp [flipMsb, hi]

/-- Explicit signed two's-complement formula in terms of the lower `k` bits and MSB. -/
theorem signedVal_succ {k : ℕ} (b : Cslib.BitString (k + 1)) :
    signedVal b =
      (unsignedVal (Fin.init b) : ℤ) - ((b (Fin.last k)).toNat : ℤ) * (2 : ℤ) ^ k := by
  have htoNat : (Cslib.BitString.equivBitVec b).toNat =
      unsignedVal (Fin.init b) + (b (Fin.last k)).toNat * 2 ^ k := by
    rw [Cslib.BitString.toNat_equivBitVec_eq_equivFin, Cslib.BitString.val_equivFin_succ,
      unsignedVal]
  have hlow : unsignedVal (Fin.init b) < 2 ^ k := unsignedVal_lt (Fin.init b)
  have hpowNat : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  have hpowInt : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ']
  rw [signedVal, BitVec.toInt_eq_toNat_cond, htoNat]
  cases hmsb : b (Fin.last k)
  · simp only [Bool.toNat_false, zero_mul, add_zero, Nat.cast_zero, sub_zero]
    split_ifs <;> omega
  · simp only [Bool.toNat_true, one_mul, Nat.cast_one]
    split_ifs <;> push_cast <;> omega

/-- Offset-binary identity (`main.tex:289-291,314`): flipping the MSB adds `2 ^ (l - 1)` to the
signed two's-complement value, producing the exact unsigned integer in `[0, 2 ^ l)`. -/
theorem unsignedVal_flipMsb {l : ℕ} (hl : 1 ≤ l) (b : Cslib.BitString l) :
    (unsignedVal (flipMsb b) : ℤ) = signedVal b + (2 : ℤ) ^ (l - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hl)
  have hval : unsignedVal (flipMsb b) =
      unsignedVal (Fin.init b) + (!(b (Fin.last k))).toNat * 2 ^ k := by
    rw [unsignedVal, Cslib.BitString.val_equivFin_succ, init_flipMsb, flipMsb_last, unsignedVal]
  rw [hval, signedVal_succ]
  cases b (Fin.last k) <;> simp

/-- Signed two's-complement range bounds for `l ≥ 1`. -/
theorem signedVal_bounds {l : ℕ} (hl : 1 ≤ l) (b : Cslib.BitString l) :
    -(2 : ℤ) ^ (l - 1) ≤ signedVal b ∧ signedVal b < (2 : ℤ) ^ (l - 1) := by
  have h := unsignedVal_flipMsb hl b
  have hlt : unsignedVal (flipMsb b) < 2 ^ l := unsignedVal_lt _
  have hpow : (2 : ℤ) ^ l = 2 * (2 : ℤ) ^ (l - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hl)
    simp [pow_succ']
  have hltz : (unsignedVal (flipMsb b) : ℤ) < (2 : ℤ) ^ l := by exact_mod_cast hlt
  omega

/-- Key order-preservation theorem for Algorithm 2 (`alg:homcomps`, `main.tex:289-291,314`):
signed comparison `x₁ < x₂` is equivalent to unsigned comparison after flipping both MSBs. -/
theorem signedVal_lt_iff_unsignedVal_flipMsb_lt {l : ℕ} (hl : 1 ≤ l)
    (x₁ x₂ : Cslib.BitString l) :
    signedVal x₁ < signedVal x₂ ↔
      unsignedVal (flipMsb x₁) < unsignedVal (flipMsb x₂) := by
  have h₁ := unsignedVal_flipMsb hl x₁
  have h₂ := unsignedVal_flipMsb hl x₂
  omega

/-- Signed `≤` comparison is equivalent to unsigned `≤` after flipping both MSBs. -/
theorem signedVal_le_iff_unsignedVal_flipMsb_le {l : ℕ} (hl : 1 ≤ l)
    (x₁ x₂ : Cslib.BitString l) :
    signedVal x₁ ≤ signedVal x₂ ↔
      unsignedVal (flipMsb x₁) ≤ unsignedVal (flipMsb x₂) := by
  have h₁ := unsignedVal_flipMsb hl x₁
  have h₂ := unsignedVal_flipMsb hl x₂
  omega

/-- Fixed-point scaling preserves strict order for any fractional bit-length `fracBits`. -/
theorem fixedPointVal_lt_iff (fracBits : ℕ) {l : ℕ} (x₁ x₂ : Cslib.BitString l) :
    fixedPointVal fracBits x₁ < fixedPointVal fracBits x₂ ↔ signedVal x₁ < signedVal x₂ := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ fracBits := by positivity
  simp only [fixedPointVal, div_lt_div_iff_of_pos_right hpos, Int.cast_lt]

/-- Fixed-point scaling preserves weak order for any fractional bit-length `fracBits`. -/
theorem fixedPointVal_le_iff (fracBits : ℕ) {l : ℕ} (x₁ x₂ : Cslib.BitString l) :
    fixedPointVal fracBits x₁ ≤ fixedPointVal fracBits x₂ ↔ signedVal x₁ ≤ signedVal x₂ := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ fracBits := by positivity
  simp only [fixedPointVal, div_le_div_iff_of_pos_right hpos, Int.cast_le]

/-- `encodeSigned` round-trips losslessly on every integer in `[-2^(l-1), 2^(l-1))`. -/
theorem signedVal_encodeSigned {l : ℕ} (hl : 1 ≤ l) {z : ℤ}
    (hlo : -(2 : ℤ) ^ (l - 1) ≤ z) (hhi : z < (2 : ℤ) ^ (l - 1)) :
    signedVal (encodeSigned l z) = z := by
  rw [signedVal, encodeSigned, Equiv.apply_symm_apply, BitVec.toInt_ofInt, Int.bmod]
  have hpow : (2 : ℤ) ^ l = 2 * (2 : ℤ) ^ (l - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hl)
    rw [pow_succ']
    rfl
  have hhalf : ((2 : ℤ) ^ l + 1) / 2 = (2 : ℤ) ^ (l - 1) := by omega
  by_cases hz : 0 ≤ z
  · have hmod : z % (2 : ℤ) ^ l = z := Int.emod_eq_of_lt hz (by omega)
    have hlt : z < ((2 : ℤ) ^ l + 1) / 2 := by omega
    simp only [Nat.cast_pow, Nat.cast_ofNat, hmod, hlt, ↓reduceIte]
  · have hmod : z % (2 : ℤ) ^ l = z + (2 : ℤ) ^ l := by
      have h1 : (z + (2 : ℤ) ^ l) % (2 : ℤ) ^ l = z % (2 : ℤ) ^ l := by
        rw [Int.add_emod, Int.emod_self, add_zero, Int.emod_emod]
      rw [← h1]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hnotlt : ¬ z + (2 : ℤ) ^ l < ((2 : ℤ) ^ l + 1) / 2 := by omega
    simp only [Nat.cast_pow, Nat.cast_ofNat, hmod, hnotlt, ↓reduceIte]
    omega

/-- GPS fixed-point range sufficiency (`main.tex:273`): allocating 9 bits for the signed integer
part (`l ≥ 9`, `fracBits = l - 9`) accommodates all latitude (`[-90, 90]`) and longitude
(`[-180, 180]`) dyadic coordinates `z / 2 ^ (l - 9)` losslessly. -/
theorem gps_range_representable {l : ℕ} (hl : 9 ≤ l) {z : ℤ}
    (hlo : -180 * (2 : ℤ) ^ (l - 9) ≤ z) (hhi : z ≤ 180 * (2 : ℤ) ^ (l - 9)) :
    signedVal (encodeSigned l z) = z ∧
      fixedPointVal (l - 9) (encodeSigned l z) = (z : ℝ) / (2 : ℝ) ^ (l - 9) := by
  have hpow : (2 : ℤ) ^ (l - 1) = 256 * (2 : ℤ) ^ (l - 9) := by
    have hexp : l - 1 = 8 + (l - 9) := by omega
    rw [hexp, pow_add]
    norm_num
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (l - 9) := by positivity
  have hs : signedVal (encodeSigned l z) = z :=
    signedVal_encodeSigned (by omega) (by linarith) (by linarith)
  exact ⟨hs, by simp [fixedPointVal, hs]⟩

/-! ### Half-Open GPS Bounding Boxes (`main.tex:376,408,411`) -/

/-- A 2D axis-aligned half-open bounding box `[xMin, xMax) × [yMin, yMax)` encoded in `l`-bit
signed fixed-point coordinates (`main.tex:376,408`). -/
@[ext]
structure BoundingBox (l : ℕ) where
  /-- Lower latitude bound `x_{i,1}` (inclusive). -/
  xMin : Cslib.BitString l
  /-- Upper latitude bound `x_{i,2}` (exclusive). -/
  xMax : Cslib.BitString l
  /-- Lower longitude bound `y_{i,1}` (inclusive). -/
  yMin : Cslib.BitString l
  /-- Upper longitude bound `y_{i,2}` (exclusive). -/
  yMax : Cslib.BitString l

namespace BoundingBox

/-- Membership predicate `(x, y) ∈ [xMin, xMax) × [yMin, yMax)` (`main.tex:376,408`). -/
@[expose]
def Contains {l : ℕ} (box : BoundingBox l) (x y : Cslib.BitString l) : Prop :=
  signedVal box.xMin ≤ signedVal x ∧ signedVal x < signedVal box.xMax ∧
    signedVal box.yMin ≤ signedVal y ∧ signedVal y < signedVal box.yMax

instance instDecidableContains {l : ℕ} (box : BoundingBox l) (x y : Cslib.BitString l) :
    Decidable (box.Contains x y) := by
  unfold Contains
  infer_instance

/-- Characterization of `BoundingBox.Contains` in terms of signed integer bounds. -/
theorem contains_iff {l : ℕ} (box : BoundingBox l) (x y : Cslib.BitString l) :
    box.Contains x y ↔
      signedVal box.xMin ≤ signedVal x ∧ signedVal x < signedVal box.xMax ∧
      signedVal box.yMin ≤ signedVal y ∧ signedVal y < signedVal box.yMax :=
  Iff.rfl

/-- Characterization of `BoundingBox.Contains` in terms of fixed-point real coordinates. -/
theorem contains_iff_fixedPoint (fracBits : ℕ) {l : ℕ} (box : BoundingBox l)
    (x y : Cslib.BitString l) :
    box.Contains x y ↔
      fixedPointVal fracBits box.xMin ≤ fixedPointVal fracBits x ∧
      fixedPointVal fracBits x < fixedPointVal fracBits box.xMax ∧
      fixedPointVal fracBits box.yMin ≤ fixedPointVal fracBits y ∧
      fixedPointVal fracBits y < fixedPointVal fracBits box.yMax := by
  simp only [Contains, fixedPointVal_le_iff, fixedPointVal_lt_iff]

end BoundingBox

/-- Pairwise disjointness of `N` bounding boxes (`main.tex:411`): no GPS coordinate `(x, y)`
belongs to two distinct bounding boxes. -/
def PairwiseDisjoint {N l : ℕ} (boxes : Fin N → BoundingBox l) : Prop :=
  ∀ i j : Fin N, ∀ x y : Cslib.BitString l,
    (boxes i).Contains x y → (boxes j).Contains x y → i = j

/-- Elimination principle for `PairwiseDisjoint`. -/
theorem PairwiseDisjoint.eq_of_contains {N l : ℕ} {boxes : Fin N → BoundingBox l}
    (h : PairwiseDisjoint boxes) {i j : Fin N} {x y : Cslib.BitString l}
    (hi : (boxes i).Contains x y) (hj : (boxes j).Contains x y) : i = j :=
  h i j x y hi hj

/-- Introduction principle for `PairwiseDisjoint`. -/
theorem PairwiseDisjoint.of_forall {N l : ℕ} {boxes : Fin N → BoundingBox l}
    (h : ∀ i j : Fin N, ∀ x y : Cslib.BitString l,
      (boxes i).Contains x y → (boxes j).Contains x y → i = j) :
    PairwiseDisjoint boxes :=
  h

end Papers.arxiv_2407_19871
