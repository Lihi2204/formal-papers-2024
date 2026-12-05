module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Liao, Ye Liu, Yonghua Ding, Le Cai,
   Jianjun Chen, "SFVInt: Simple, Fast and Generic Variable-Length Integer Decoding using Bit
   Manipulation Instructions", arXiv:2403.06898, https://arxiv.org/abs/2403.06898. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06898.BitManipulation

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic LEB128 Varint Operations (Encoding, Basic Decoding, Skipping, Sizing)

Formalizes all four Section 3.1 algorithms of SFVInt
(`arXiv:2403.06898`, `main.tex:318-410`):

1. **LEB128 Integer Encoding** (`main.tex:324-331`)
2. **LEB128 Integer Decoding (Basic Version)** (`main.tex:342-350`) for both `UInt32`
   (`max_shift = 28`, up to 5 bytes) and `UInt64` (`max_shift = 63`, up to 10 bytes)
3. **LEB128 Integer Skipping** (`main.tex:361-372`) using 64-bit SIMD `POPCNT` batching
   (`popcount(~(*w++) & 0x8080808080808080)`) with byte-by-byte fallback
4. **LEB128 Integer Sizing** (`main.tex:384-403`) using the verbatim precomputed lookup tables
   `kLUT32` and `kLUT64` indexed by `BitVec.clz (val ||| 1)`

## Main definitions

- `Papers.arxiv_2403_06898.leb128Encode`, `leb128Encode32`, `leb128Encode64`,
  `leb128EncodeList`: LEB128 variable-length integer encoding.
- `Papers.arxiv_2403_06898.leb128DecodeLoop`, `leb128DecodeBasic32`, `leb128DecodeBasic64`,
  `leb128DecodeListCarry`: basic byte-by-byte LEB128 decoding.
- `Papers.arxiv_2403_06898.leb128Skip`, `leb128SkipFallback`: SIMD `POPCNT` skipping and
  byte-by-byte fallback.
- `Papers.arxiv_2403_06898.kLUT32`, `kLUT64`, `leb128Size32`, `leb128Size64`,
  `leb128TotalSize32`, `leb128TotalSize64`: `LZCNT`+LUT byte-size calculation.

## Main results

- `leb128Encode_length_le_iff`, `leb128Encode32_length_le_five`, `leb128Encode64_length_le_ten`:
  exact byte-length characterization and 5-byte / 10-byte worst-case bounds.
- `leb128DecodeBasic32_encode`, `leb128DecodeBasic64_encode`, `leb128EncodeList_injective`:
  exact round-trip invertibility and prefix-free unique decodability.
- `leb128Skip_eq_fallback`, `leb128Skip_encodeList`, `leb128Skip_inBounds`: exact equivalence
  and buffer-bounds safety of 64-bit `POPCNT` varint skipping.
- `leb128Size32_eq_encode_length`, `leb128Size64_eq_encode_length`,
  `leb128TotalSize32_eq_encodeList_length`, `leb128TotalSize64_eq_encodeList_length`: exact
  correctness of `kLUT32` and `kLUT64` over all 32-bit and 64-bit unsigned integers.
-/

public section

namespace Papers.arxiv_2403_06898

/-! ### Bitwise disjoint-OR arithmetic helper -/

/-- When `a < 2 ^ k`, bitwise OR with `b <<< k` coincides with exact addition `a + b * 2 ^ k`. -/
theorem nat_or_shiftLeft_eq_add {a b k : ℕ} (ha : a < 2 ^ k) :
    a ||| (b <<< k) = a + b * 2 ^ k := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ k ih =>
    rw [Nat.shiftLeft_eq]
    have ha' : a / 2 < 2 ^ k := by
      rw [Nat.pow_succ'] at ha
      omega
    have hmul2 : b * 2 ^ (k + 1) = 2 * (b * 2 ^ k) := by
      rw [Nat.pow_succ']; ring
    have hlow : (a ||| b * 2 ^ (k + 1)) % 2 = a % 2 := by
      have hb := Nat.testBit_or a (b * 2 ^ (k + 1)) 0
      rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at hb
      have heven : (b * 2 ^ (k + 1)) % 2 = 0 := by
        rw [hmul2]
        exact Nat.mul_mod_right 2 (b * 2 ^ k)
      rw [heven] at hb
      simp only [show (0 : ℕ) ≠ 1 by decide, decide_false, Bool.or_false] at hb
      by_cases h : a % 2 = 1
      · have h1 : decide ((a ||| b * 2 ^ (k + 1)) % 2 = 1) = true := by rw [hb]; simp [h]
        have := of_decide_eq_true h1
        omega
      · have h0 : decide ((a ||| b * 2 ^ (k + 1)) % 2 = 1) = false := by rw [hb]; simp [h]
        have := of_decide_eq_false h0
        omega
    have hdiv : (a ||| b * 2 ^ (k + 1)) / 2 = (a / 2) ||| (b * 2 ^ k) := by
      rw [← Nat.shiftRight_eq_div_pow _ 1, Nat.shiftRight_or_distrib,
        Nat.shiftRight_eq_div_pow a 1, Nat.shiftRight_eq_div_pow (b * 2 ^ (k + 1)) 1,
        Nat.pow_one, hmul2, Nat.mul_div_right _ (by decide)]
    have hih := ih ha'
    rw [Nat.shiftLeft_eq] at hih
    omega

private theorem uint8_toNat_ofNat_of_lt {n : ℕ} (hn : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  change (BitVec.ofNat 8 n).toNat = n
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hn

private theorem nat_and_0x7f (val : ℕ) : val &&& 0x7f = val % 128 := by
  have h := Nat.and_two_pow_sub_one_eq_mod val 7
  simpa using h

private theorem nat_or_0x80_of_lt_128 {x : ℕ} (hx : x < 128) : 0x80 ||| x = 128 + x := by
  have h := nat_or_shiftLeft_eq_add (a := x) (b := 1) (k := 7) hx
  rw [Nat.or_comm, Nat.add_comm]
  simpa using h

/-! ### 1. LEB128 Integer Encoding (`main.tex:324-331`) -/

/-- LEB128 variable-length encoding of a natural number (`main.tex:324-331`). Each byte stores 7
payload bits in little-endian order; all bytes except the last have continuation bit `0x80` set. -/
def leb128Encode (val : ℕ) : List UInt8 :=
  if val < 0x80 then
    [UInt8.ofNat val]
  else
    UInt8.ofNat (0x80 ||| (val &&& 0x7f)) :: leb128Encode (val >>> 7)
termination_by val
decreasing_by
  simp only [Nat.shiftRight_eq_div_pow]
  omega

/-- LEB128 encoding specialized to `UInt32`. -/
def leb128Encode32 (val : UInt32) : List UInt8 :=
  leb128Encode val.toNat

/-- LEB128 encoding specialized to `UInt64`. -/
def leb128Encode64 (val : UInt64) : List UInt8 :=
  leb128Encode val.toNat

/-- Stream encoding concatenating the LEB128 encodings of a list of natural numbers. -/
def leb128EncodeList (vals : List ℕ) : List UInt8 :=
  vals.flatMap leb128Encode

theorem leb128Encode32_eq (val : UInt32) : leb128Encode32 val = leb128Encode val.toNat := by
  rw [leb128Encode32]

theorem leb128Encode64_eq (val : UInt64) : leb128Encode64 val = leb128Encode val.toNat := by
  rw [leb128Encode64]

theorem leb128Encode_of_lt {val : ℕ} (h : val < 128) :
    leb128Encode val = [UInt8.ofNat val] := by
  rw [leb128Encode]
  simp [h]

theorem leb128Encode_of_ge {val : ℕ} (h : 128 ≤ val) :
    leb128Encode val = UInt8.ofNat (128 + val % 128) :: leb128Encode (val / 128) := by
  rw [leb128Encode]
  have hnot : ¬(val < 0x80) := by omega
  simp only [hnot, ↓reduceIte, nat_and_0x7f, nat_or_0x80_of_lt_128 (Nat.mod_lt val (by decide)),
    Nat.shiftRight_eq_div_pow]

theorem leb128Encode_length_pos (val : ℕ) : 1 ≤ (leb128Encode val).length := by
  by_cases h : val < 128
  · rw [leb128Encode_of_lt h]; simp
  · rw [leb128Encode_of_ge (by omega)]; simp

theorem leb128Encode_ne_nil (val : ℕ) : leb128Encode val ≠ [] := by
  have h := leb128Encode_length_pos val
  intro hnil
  rw [hnil] at h
  simp at h

@[simp]
theorem leb128EncodeList_nil : leb128EncodeList [] = [] := by
  rw [leb128EncodeList, List.flatMap_nil]

@[simp]
theorem leb128EncodeList_cons (x : ℕ) (xs : List ℕ) :
    leb128EncodeList (x :: xs) = leb128Encode x ++ leb128EncodeList xs := by
  rw [leb128EncodeList, List.flatMap_cons, leb128EncodeList]

theorem leb128EncodeList_append (xs ys : List ℕ) :
    leb128EncodeList (xs ++ ys) = leb128EncodeList xs ++ leb128EncodeList ys := by
  rw [leb128EncodeList, List.flatMap_append, leb128EncodeList, leb128EncodeList]

/-- Exact byte-length threshold characterization of LEB128 encoding: `val` fits in at most `k ≥ 1`
bytes iff `val < 2 ^ (7 * k)`. -/
theorem leb128Encode_length_le_iff (val : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (leb128Encode val).length ≤ k ↔ val < 2 ^ (7 * k) := by
  induction k generalizing val with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      by_cases h : val < 128
      · rw [leb128Encode_of_lt h]; simp; omega
      · rw [leb128Encode_of_ge (by omega), List.length_cons]
        have hpos := leb128Encode_length_pos (val / 128)
        constructor <;> intro h' <;> omega
    | succ k =>
      by_cases h : val < 128
      · rw [leb128Encode_of_lt h]
        have hpow : 128 ≤ 2 ^ (7 * (k + 1 + 1)) := by
          calc (128 : ℕ) = 2 ^ 7 := by decide
            _ ≤ 2 ^ (7 * (k + 1 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
        simp only [List.length_singleton]
        constructor <;> intro _ <;> omega
      · rw [leb128Encode_of_ge (by omega), List.length_cons]
        have hih := ih (val / 128) (by omega)
        have hpow : 2 ^ (7 * (k + 1 + 1)) = 128 * 2 ^ (7 * (k + 1)) := by
          have : 7 * (k + 1 + 1) = 7 + 7 * (k + 1) := by omega
          rw [this, Nat.pow_add]
        rw [hpow]
        constructor
        · intro hle
          have hdiv : val / 128 < 2 ^ (7 * (k + 1)) := hih.mp (by omega)
          omega
        · intro hlt
          have hdiv : val / 128 < 2 ^ (7 * (k + 1)) := by omega
          have := hih.mpr hdiv
          omega

/-- Exact byte-length characterization for multi-byte LEB128 encodings (`k ≥ 2`). -/
theorem leb128Encode_length_eq_iff_of_ge_two (val : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (leb128Encode val).length = k ↔ 2 ^ (7 * (k - 1)) ≤ val ∧ val < 2 ^ (7 * k) := by
  have hle := leb128Encode_length_le_iff val (k := k) (by omega)
  have hprev := leb128Encode_length_le_iff val (k := k - 1) (by omega)
  constructor
  · intro heq
    refine ⟨?_, hle.mp (by omega)⟩
    by_contra hlt
    have : (leb128Encode val).length ≤ k - 1 := hprev.mpr (by omega)
    omega
  · rintro ⟨hlo, hhi⟩
    have h1 := hle.mpr hhi
    have h2 : ¬((leb128Encode val).length ≤ k - 1) := by
      intro hle'
      have := hprev.mp hle'
      omega
    omega

/-- Any `UInt32` encodes to at most 5 LEB128 bytes (`main.tex:354`). -/
theorem leb128Encode32_length_le_five (val : UInt32) : (leb128Encode32 val).length ≤ 5 := by
  rw [leb128Encode32, leb128Encode_length_le_iff val.toNat (by decide)]
  have hlt : val.toNat < 2 ^ 32 := val.toBitVec.isLt
  have h35 : (2 ^ 32 : ℕ) ≤ 2 ^ (7 * 5) := Nat.pow_le_pow_right (by decide) (by decide)
  omega

/-- The maximum 32-bit unsigned integer `2^32 - 1 = 4,294,967,295` requires 5 bytes
(`main.tex:354`). -/
theorem leb128Encode32_max_length :
    (leb128Encode32 (UInt32.ofNat (2 ^ 32 - 1))).length = 5 := by
  rw [leb128Encode32, leb128Encode_length_eq_iff_of_ge_two _ (by decide)]
  decide

/-- Any `UInt64` encodes to at most 10 LEB128 bytes (`main.tex:354`). -/
theorem leb128Encode64_length_le_ten (val : UInt64) : (leb128Encode64 val).length ≤ 10 := by
  rw [leb128Encode64, leb128Encode_length_le_iff val.toNat (by decide)]
  have hlt : val.toNat < 2 ^ 64 := val.toBitVec.isLt
  have h70 : (2 ^ 64 : ℕ) ≤ 2 ^ (7 * 10) := Nat.pow_le_pow_right (by decide) (by decide)
  omega

/-- The maximum 64-bit unsigned integer `2^64 - 1` requires 10 bytes. -/
theorem leb128Encode64_max_length :
    (leb128Encode64 (UInt64.ofNat (2 ^ 64 - 1))).length = 10 := by
  rw [leb128Encode64, leb128Encode_length_eq_iff_of_ge_two _ (by decide)]
  decide

/-! ### Continuation-bit / terminator invariants -/

/-- Predicate checking whether a byte terminates a LEB128 varint (MSB = 0, i.e., `< 128`). -/
def isTerminator (b : UInt8) : Bool :=
  decide (b.toNat < 128)

/-- Number of LEB128 terminating bytes (MSB = 0) in a byte buffer. -/
def countTerminators (bs : List UInt8) : ℕ :=
  bs.countP isTerminator

theorem isTerminator_eq (b : UInt8) : isTerminator b = decide (b.toNat < 128) := by
  rw [isTerminator]

@[simp]
theorem countTerminators_nil : countTerminators [] = 0 := by
  rw [countTerminators, List.countP_nil]

theorem countTerminators_cons (b : UInt8) (bs : List UInt8) :
    countTerminators (b :: bs) = (isTerminator b).toNat + countTerminators bs := by
  simp only [countTerminators, List.countP_cons]
  cases isTerminator b
  · simp
  · simp [Nat.add_comm]

theorem countTerminators_append (bs₁ bs₂ : List UInt8) :
    countTerminators (bs₁ ++ bs₂) = countTerminators bs₁ + countTerminators bs₂ := by
  simp only [countTerminators, List.countP_append]

theorem countTerminators_le_length (bs : List UInt8) : countTerminators bs ≤ bs.length := by
  simpa [countTerminators] using List.countP_le_length (p := isTerminator) (l := bs)

/-- Every single LEB128-encoded integer contains exact 1 terminating byte (its final byte). -/
theorem countTerminators_leb128Encode (val : ℕ) :
    countTerminators (leb128Encode val) = 1 := by
  induction val using Nat.strong_induction_on with
  | ind val ih =>
    by_cases h : val < 128
    · rw [leb128Encode_of_lt h, countTerminators_cons, countTerminators_nil, isTerminator]
      have hto : (UInt8.ofNat val).toNat = val := uint8_toNat_ofNat_of_lt (by omega)
      simp [hto, h]
    · rw [leb128Encode_of_ge (by omega), countTerminators_cons, isTerminator]
      have hto : (UInt8.ofNat (128 + val % 128)).toNat = 128 + val % 128 :=
        uint8_toNat_ofNat_of_lt (by omega)
      have hnot : ¬(128 + val % 128 < 128) := by omega
      simp only [hto, hnot, decide_false, Bool.toNat_false, Nat.zero_add]
      exact ih (val / 128) (by omega)

/-- The number of terminating bytes in `leb128EncodeList vals` equals `vals.length`. -/
theorem countTerminators_leb128EncodeList (vals : List ℕ) :
    countTerminators (leb128EncodeList vals) = vals.length := by
  induction vals with
  | nil => simp
  | cons x xs ih =>
    rw [leb128EncodeList_cons, countTerminators_append, countTerminators_leb128Encode, ih]
    simp [Nat.add_comm]

theorem leb128EncodeList_length_ge (vals : List ℕ) :
    vals.length ≤ (leb128EncodeList vals).length := by
  rw [← countTerminators_leb128EncodeList vals]
  exact countTerminators_le_length _

/-- Bridge connecting `POPCNT(~word & 0x8080808080808080)` to `countTerminators (bs.take 8)`
whenever `bs` has at least 8 bytes (`main.tex:366`). -/
theorem popcount_not_and_msbMask8_eq_countTerminators (bs : List UInt8) (h : 8 ≤ bs.length) :
    popcount (~~~(packBytesLE bs) &&& 0x8080808080808080#64) =
      countTerminators (bs.take 8) := by
  rw [popcount_not_and_msbMask8]
  suffices ∀ (k : ℕ) (l : List UInt8), k ≤ l.length →
      ∑ i ∈ Finset.range k, (decide ((l.getD i 0).toNat < 128)).toNat =
        countTerminators (l.take k) from this 8 bs h
  intro k
  induction k with
  | zero => intro l _; simp
  | succ k ih =>
    intro l hl
    cases l with
    | nil => simp at hl
    | cons b l =>
      rw [Finset.sum_range_succ', List.take_succ_cons, countTerminators_cons, isTerminator]
      have hih := ih l (by simpa using hl)
      rw [← hih]
      simp [Nat.add_comm]

/-! ### 2. LEB128 Integer Decoding (Basic Version) (`main.tex:342-350`) -/

/-- Exact loop of Algorithm `LEB128 Integer Decoding (Basic Version)` (`main.tex:342-350`),
accumulating 7-bit payload groups up to `maxShift` (`28` for `UInt32`, `63` for `UInt64`). -/
def leb128DecodeLoop (maxShift shift res : ℕ) (buf : List UInt8) : ℕ × List UInt8 :=
  if shift ≤ maxShift then
    match buf with
    | [] => (res, [])
    | b :: rest =>
      let res' := res ||| ((b.toNat &&& 0x7f) <<< shift)
      if b.toNat &&& 0x80 == 0 then
        (res', rest)
      else
        leb128DecodeLoop maxShift (shift + 7) res' rest
  else
    (res, buf)
termination_by maxShift + 1 - shift
decreasing_by omega

/-- Basic LEB128 decoding for 32-bit unsigned integers (`max_shift = 28`, `main.tex:345`). -/
def leb128DecodeBasic32 (buf : List UInt8) : UInt32 × List UInt8 :=
  let p := leb128DecodeLoop 28 0 0 buf
  (UInt32.ofNat p.1, p.2)

/-- Basic LEB128 decoding for 64-bit unsigned integers (`max_shift = 63`, `main.tex:345`). -/
def leb128DecodeBasic64 (buf : List UInt8) : UInt64 × List UInt8 :=
  let p := leb128DecodeLoop 63 0 0 buf
  (UInt64.ofNat p.1, p.2)

/-- Unbounded LEB128 decoding starting from an optional partial value `(ptVal, shiftBits)`
(used for cross-boundary fallback after the bulk BMI2 loop). -/
def leb128DecodeNatCarry (ptVal shiftBits : ℕ) : List UInt8 → ℕ × List UInt8
  | [] => (ptVal, [])
  | b :: rest =>
    let res' := ptVal ||| ((b.toNat &&& 0x7f) <<< shiftBits)
    if b.toNat < 128 then
      (res', rest)
    else
      leb128DecodeNatCarry res' (shiftBits + 7) rest

theorem leb128DecodeNatCarry_cons (ptVal shiftBits : ℕ) (b : UInt8) (rest : List UInt8) :
    leb128DecodeNatCarry ptVal shiftBits (b :: rest) =
      let res' := ptVal ||| ((b.toNat % 128) <<< shiftBits)
      if b.toNat < 128 then (res', rest)
      else leb128DecodeNatCarry res' (shiftBits + 7) rest := by
  rw [leb128DecodeNatCarry, nat_and_0x7f]

/-- Sequential decoding of `n` LEB128 integers starting from an initial carry state
`(ptVal, shiftBits)` for the first integer and `(0, 0)` for all subsequent integers. -/
def leb128DecodeListCarry : ℕ → ℕ → ℕ → List UInt8 → List ℕ × List UInt8
  | 0, _, _, buf => ([], buf)
  | n + 1, ptVal, shiftBits, buf =>
    let p := leb128DecodeNatCarry ptVal shiftBits buf
    let q := leb128DecodeListCarry n 0 0 p.2
    (p.1 :: q.1, q.2)

/-- Sequential basic decoding of `n` `UInt32` values (`max_shift = 28`). -/
def leb128DecodeBasicList32 : ℕ → List UInt8 → List UInt32 × List UInt8
  | 0, buf => ([], buf)
  | n + 1, buf =>
    let p := leb128DecodeBasic32 buf
    let q := leb128DecodeBasicList32 n p.2
    (p.1 :: q.1, q.2)

/-- Sequential basic decoding of `n` `UInt64` values (`max_shift = 63`). -/
def leb128DecodeBasicList64 : ℕ → List UInt8 → List UInt64 × List UInt8
  | 0, buf => ([], buf)
  | n + 1, buf =>
    let p := leb128DecodeBasic64 buf
    let q := leb128DecodeBasicList64 n p.2
    (p.1 :: q.1, q.2)

private theorem nat_and_0x80_eq_zero_iff {b : ℕ} (hb : b < 256) :
    (b &&& 0x80 = 0) ↔ b < 128 := by
  have hbit := Nat.testBit_and b 0x80 7
  have h80 : (0x80 : ℕ).testBit 7 = true := by decide
  rw [h80, Bool.and_true] at hbit
  constructor
  · intro h0
    rw [h0, Nat.zero_testBit] at hbit
    have hdiv : b.testBit 7 = decide (b / 2 ^ 7 % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    rw [← hbit] at hdiv
    have hne : b / 2 ^ 7 % 2 ≠ 1 := of_decide_eq_false hdiv.symm
    omega
  · intro hlt
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i = 7
    · subst hi
      have htb : b.testBit 7 = false := Nat.testBit_lt_two_pow (by omega)
      simp [htb]
    · have h80i : (0x80 : ℕ).testBit i = false := by
        have : (0x80 : ℕ) = 2 ^ 7 := rfl
        rw [this, Nat.testBit_two_pow]
        simp [Ne.symm hi]
      simp [h80i]

/-- General invariant for `leb128DecodeLoop`: decodes any `val` whose encoding fits within
`maxShift` steps from `shift`, preserving any disjoint low-order accumulator `res < 2 ^ shift`. -/
theorem leb128DecodeLoop_encode (maxShift shift res val : ℕ) (rest : List UInt8)
    (hres : res < 2 ^ shift)
    (hfit : shift + 7 * ((leb128Encode val).length - 1) ≤ maxShift) :
    leb128DecodeLoop maxShift shift res (leb128Encode val ++ rest) =
      (res + val * 2 ^ shift, rest) := by
  induction val using Nat.strong_induction_on generalizing shift res with
  | ind val ih =>
    by_cases h : val < 128
    · rw [leb128Encode_of_lt h, List.singleton_append, leb128DecodeLoop]
      have hle : shift ≤ maxShift := by omega
      simp only [hle, ↓reduceIte]
      have hto : (UInt8.ofNat val).toNat = val := uint8_toNat_ofNat_of_lt (by omega)
      have h0 : (val &&& 0x80) = 0 := (nat_and_0x80_eq_zero_iff (by omega)).mpr h
      simp only [hto, nat_and_0x7f, Nat.mod_eq_of_lt h, h0, beq_self_eq_true, ↓reduceIte,
        nat_or_shiftLeft_eq_add hres]
    · rw [leb128Encode_of_ge (by omega), List.cons_append, leb128DecodeLoop]
      have hlen_pos := leb128Encode_length_pos (val / 128)
      rw [leb128Encode_of_ge (by omega), List.length_cons] at hfit
      have hle : shift ≤ maxShift := by omega
      simp only [hle, ↓reduceIte]
      have hto : (UInt8.ofNat (128 + val % 128)).toNat = 128 + val % 128 :=
        uint8_toNat_ofNat_of_lt (by omega)
      have hne0 : ((128 + val % 128) &&& 0x80 == 0) = false := by
        rw [beq_eq_false_iff_ne]
        intro h0
        have := (nat_and_0x80_eq_zero_iff (by omega)).mp h0
        omega
      have hmod : (128 + val % 128) % 128 = val % 128 := by omega
      simp only [hto, nat_and_0x7f, hmod, hne0, Bool.false_eq_true, ↓reduceIte,
        nat_or_shiftLeft_eq_add hres]
      have hres' : res + val % 128 * 2 ^ shift < 2 ^ (shift + 7) := by
        rw [Nat.pow_add]
        have hlt128 : val % 128 < 128 := Nat.mod_lt val (by decide)
        have h128 : (2 ^ 7 : ℕ) = 128 := by decide
        rw [h128]
        nlinarith
      have hfit' : shift + 7 + 7 * ((leb128Encode (val / 128)).length - 1) ≤ maxShift := by
        omega
      rw [ih (val / 128) (by omega) (shift + 7) (res + val % 128 * 2 ^ shift) hres' hfit']
      have hval : res + val % 128 * 2 ^ shift + val / 128 * 2 ^ (shift + 7) =
          res + val * 2 ^ shift := by
        rw [Nat.pow_add]
        have h128 : (2 ^ 7 : ℕ) = 128 := by decide
        rw [h128]
        have hdivmod : val = val % 128 + 128 * (val / 128) := by omega
        calc res + val % 128 * 2 ^ shift + val / 128 * (2 ^ shift * 128)
            = res + (val % 128 + 128 * (val / 128)) * 2 ^ shift := by ring
          _ = res + val * 2 ^ shift := by rw [← hdivmod]
      rw [hval]

/-- Exact round-trip theorem for 32-bit basic LEB128 decoding (`max_shift = 28`,
`main.tex:342-354`). -/
theorem leb128DecodeBasic32_encode (x : UInt32) (rest : List UInt8) :
    leb128DecodeBasic32 (leb128Encode32 x ++ rest) = (x, rest) := by
  have hlen := leb128Encode32_length_le_five x
  have hloop := leb128DecodeLoop_encode 28 0 0 x.toNat rest (by decide) (by
    rw [leb128Encode32] at hlen; omega)
  simp only [leb128DecodeBasic32, leb128Encode32, hloop, Nat.zero_add, Nat.pow_zero, Nat.mul_one,
    UInt32.ofNat_toNat]

/-- Exact round-trip theorem for 64-bit basic LEB128 decoding (`max_shift = 63`,
`main.tex:342-354`). -/
theorem leb128DecodeBasic64_encode (x : UInt64) (rest : List UInt8) :
    leb128DecodeBasic64 (leb128Encode64 x ++ rest) = (x, rest) := by
  have hlen := leb128Encode64_length_le_ten x
  have hloop := leb128DecodeLoop_encode 63 0 0 x.toNat rest (by decide) (by
    rw [leb128Encode64] at hlen; omega)
  simp only [leb128DecodeBasic64, leb128Encode64, hloop, Nat.zero_add, Nat.pow_zero, Nat.mul_one,
    UInt64.ofNat_toNat]

/-- Exact stream round-trip for 32-bit basic LEB128 decoding. -/
theorem leb128DecodeBasicList32_encode (xs : List UInt32) (tail : List UInt8) :
    leb128DecodeBasicList32 xs.length (leb128EncodeList (xs.map UInt32.toNat) ++ tail) =
      (xs, tail) := by
  induction xs with
  | nil => simp [leb128DecodeBasicList32]
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, leb128EncodeList_cons, List.append_assoc,
      leb128DecodeBasicList32]
    have hx : leb128DecodeBasic32
        (leb128Encode x.toNat ++ (leb128EncodeList (xs.map UInt32.toNat) ++ tail)) =
        (x, leb128EncodeList (xs.map UInt32.toNat) ++ tail) :=
      leb128DecodeBasic32_encode x _
    rw [hx]
    dsimp only
    rw [ih]

/-- Exact stream round-trip for 64-bit basic LEB128 decoding. -/
theorem leb128DecodeBasicList64_encode (xs : List UInt64) (tail : List UInt8) :
    leb128DecodeBasicList64 xs.length (leb128EncodeList (xs.map UInt64.toNat) ++ tail) =
      (xs, tail) := by
  induction xs with
  | nil => simp [leb128DecodeBasicList64]
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, leb128EncodeList_cons, List.append_assoc,
      leb128DecodeBasicList64]
    have hx : leb128DecodeBasic64
        (leb128Encode x.toNat ++ (leb128EncodeList (xs.map UInt64.toNat) ++ tail)) =
        (x, leb128EncodeList (xs.map UInt64.toNat) ++ tail) :=
      leb128DecodeBasic64_encode x _
    rw [hx]
    dsimp only
    rw [ih]

/-- Unbounded carry-seeded decoding recovers `ptVal + val * 2 ^ shiftBits` on any encoded integer.
-/
theorem leb128DecodeNatCarry_encode (ptVal shiftBits val : ℕ) (rest : List UInt8)
    (hpt : ptVal < 2 ^ shiftBits) :
    leb128DecodeNatCarry ptVal shiftBits (leb128Encode val ++ rest) =
      (ptVal + val * 2 ^ shiftBits, rest) := by
  induction val using Nat.strong_induction_on generalizing ptVal shiftBits with
  | ind val ih =>
    by_cases h : val < 128
    · rw [leb128Encode_of_lt h, List.singleton_append, leb128DecodeNatCarry]
      have hto : (UInt8.ofNat val).toNat = val := uint8_toNat_ofNat_of_lt (by omega)
      simp only [hto, nat_and_0x7f, Nat.mod_eq_of_lt h, h, ↓reduceIte,
        nat_or_shiftLeft_eq_add hpt]
    · rw [leb128Encode_of_ge (by omega), List.cons_append, leb128DecodeNatCarry]
      have hto : (UInt8.ofNat (128 + val % 128)).toNat = 128 + val % 128 :=
        uint8_toNat_ofNat_of_lt (by omega)
      have hnot : ¬(128 + val % 128 < 128) := by omega
      have hmod : (128 + val % 128) % 128 = val % 128 := by omega
      simp only [hto, nat_and_0x7f, hmod, hnot, ↓reduceIte, nat_or_shiftLeft_eq_add hpt]
      have hpt' : ptVal + val % 128 * 2 ^ shiftBits < 2 ^ (shiftBits + 7) := by
        rw [Nat.pow_add]
        have hlt128 : val % 128 < 128 := Nat.mod_lt val (by decide)
        have h128 : (2 ^ 7 : ℕ) = 128 := by decide
        rw [h128]
        nlinarith
      rw [ih (val / 128) (by omega) (ptVal + val % 128 * 2 ^ shiftBits) (shiftBits + 7) hpt']
      have hval : ptVal + val % 128 * 2 ^ shiftBits + val / 128 * 2 ^ (shiftBits + 7) =
          ptVal + val * 2 ^ shiftBits := by
        rw [Nat.pow_add]
        have h128 : (2 ^ 7 : ℕ) = 128 := by decide
        rw [h128]
        have hdivmod : val = val % 128 + 128 * (val / 128) := by omega
        calc ptVal + val % 128 * 2 ^ shiftBits + val / 128 * (2 ^ shiftBits * 128)
            = ptVal + (val % 128 + 128 * (val / 128)) * 2 ^ shiftBits := by ring
          _ = ptVal + val * 2 ^ shiftBits := by rw [← hdivmod]
      rw [hval]

/-- Exact stream round-trip for unbounded `leb128DecodeListCarry`. -/
theorem leb128DecodeListCarry_encodeList (xs : List ℕ) (tail : List UInt8) :
    leb128DecodeListCarry xs.length 0 0 (leb128EncodeList xs ++ tail) = (xs, tail) := by
  induction xs with
  | nil => simp [leb128DecodeListCarry]
  | cons x xs ih =>
    simp only [List.length_cons, leb128EncodeList_cons, List.append_assoc, leb128DecodeListCarry]
    rw [leb128DecodeNatCarry_encode 0 0 x _ (by decide)]
    simp [ih]

/-- Prefix-free injectivity of single-integer LEB128 encoding. -/
theorem leb128Encode_injective : Function.Injective leb128Encode := by
  intro x y h
  have hx := leb128DecodeNatCarry_encode 0 0 x [] (by decide)
  have hy := leb128DecodeNatCarry_encode 0 0 y [] (by decide)
  rw [h] at hx
  have heq := hx.symm.trans hy
  simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one, Prod.mk.injEq] at heq
  exact heq.1

/-- Unique decodability (injectivity) of stream LEB128 encoding on arbitrary lists of natural
numbers. -/
theorem leb128EncodeList_injective : Function.Injective leb128EncodeList := by
  intro xs ys h
  have hlen : xs.length = ys.length := by
    rw [← countTerminators_leb128EncodeList xs, ← countTerminators_leb128EncodeList ys, h]
  have hx := leb128DecodeListCarry_encodeList xs []
  have hy := leb128DecodeListCarry_encodeList ys []
  rw [hlen, h] at hx
  have heq := hx.symm.trans hy
  exact congrArg Prod.fst heq

/-! ### 3. LEB128 Integer Skipping (`main.tex:361-372`) -/

/-- Inner byte-skipping loop `while *buf++ & 0x80 do {;} end while` (`main.tex:370`). -/
def leb128SkipOne : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if b.toNat < 128 then rest else leb128SkipOne rest

/-- Byte-by-byte fallback loop `while n-- do leb128SkipOne` (`main.tex:369-371`). -/
def leb128SkipFallback : ℕ → List UInt8 → List UInt8
  | 0, buf => buf
  | n + 1, buf => leb128SkipFallback n (leb128SkipOne buf)

/-- Algorithm `LEB128 Integer Skipping` (`main.tex:361-372`): while `n ≥ 8`, counts varint
terminations in 64-bit blocks via `POPCNT(~(*w++) & 0x8080808080808080)` and decrements `n`,
then finishes remaining `< 8` integers with the byte-by-byte fallback. -/
def leb128Skip (n : ℕ) (buf : List UInt8) : List UInt8 :=
  if 8 ≤ n ∧ 8 ≤ buf.length then
    let c := popcount (~~~(packBytesLE buf) &&& 0x8080808080808080#64)
    leb128Skip (n - c) (buf.drop 8)
  else
    leb128SkipFallback n buf
termination_by buf.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- Memory-safety predicate for `leb128Skip`: certifies that whenever the loop condition `n ≥ 8`
holds, the remaining buffer contains at least 8 bytes so `*(const uint64_t*)(w)` is strictly in
bounds. -/
def leb128SkipInBounds (n : ℕ) (buf : List UInt8) : Prop :=
  if 8 ≤ n then
    ∃ _ : 8 ≤ buf.length,
      let c := popcount (~~~(packBytesLE buf) &&& 0x8080808080808080#64)
      leb128SkipInBounds (n - c) (buf.drop 8)
  else
    True
termination_by buf.length
decreasing_by
  simp only [List.length_drop]
  omega

private theorem leb128SkipFallback_cons {n : ℕ} (hn : 1 ≤ n) (b : UInt8) (bs : List UInt8) :
    leb128SkipFallback n (b :: bs) =
      if b.toNat < 128 then leb128SkipFallback (n - 1) bs else leb128SkipFallback n bs := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [leb128SkipFallback, leb128SkipOne, Nat.add_sub_cancel]
    split_ifs <;> rfl

private theorem leb128SkipFallback_drop_prefix (k n : ℕ) (buf : List UInt8)
    (hkn : k ≤ n) (hklen : k ≤ buf.length) :
    leb128SkipFallback n buf =
      leb128SkipFallback (n - countTerminators (buf.take k)) (buf.drop k) := by
  induction k generalizing n buf with
  | zero => simp
  | succ k ih =>
    cases buf with
    | nil => simp at hklen
    | cons b bs =>
      rw [leb128SkipFallback_cons (by omega), List.take_succ_cons, List.drop_succ_cons,
        countTerminators_cons, isTerminator]
      split_ifs with hb
      · rw [ih (n - 1) bs (by omega) (by simpa using hklen)]
        simp [hb, Nat.sub_sub]
      · rw [ih n bs (by omega) (by simpa using hklen)]
        simp [hb]

/-- Exact unconditional equivalence between SIMD `POPCNT` skipping (`leb128Skip`) and sequential
byte-by-byte skipping (`leb128SkipFallback`) (`main.tex:361-372`). -/
theorem leb128Skip_eq_fallback (n : ℕ) (buf : List UInt8) :
    leb128Skip n buf = leb128SkipFallback n buf := by
  suffices ∀ m (buf : List UInt8) (n : ℕ), buf.length ≤ m →
      leb128Skip n buf = leb128SkipFallback n buf from this buf.length buf n (le_refl _)
  intro m
  induction m with
  | zero =>
    intro buf n hlen
    rw [leb128Skip]
    have hnot : ¬(8 ≤ n ∧ 8 ≤ buf.length) := by omega
    simp [hnot]
  | succ m ih =>
    intro buf n hlen
    rw [leb128Skip]
    split_ifs with h
    · rcases h with ⟨hn, hlen8⟩
      have hdrop : (buf.drop 8).length ≤ m := by
        simp only [List.length_drop]; omega
      rw [ih (buf.drop 8) _ hdrop]
      rw [popcount_not_and_msbMask8_eq_countTerminators buf hlen8]
      exact (leb128SkipFallback_drop_prefix 8 n buf hn hlen8).symm
    · rfl

private theorem leb128SkipOne_encode (val : ℕ) (rest : List UInt8) :
    leb128SkipOne (leb128Encode val ++ rest) = rest := by
  induction val using Nat.strong_induction_on with
  | ind val ih =>
    by_cases h : val < 128
    · rw [leb128Encode_of_lt h, List.singleton_append, leb128SkipOne]
      have hto : (UInt8.ofNat val).toNat = val := uint8_toNat_ofNat_of_lt (by omega)
      simp [hto, h]
    · rw [leb128Encode_of_ge (by omega), List.cons_append, leb128SkipOne]
      have hto : (UInt8.ofNat (128 + val % 128)).toNat = 128 + val % 128 :=
        uint8_toNat_ofNat_of_lt (by omega)
      have hnot : ¬(128 + val % 128 < 128) := by omega
      simp only [hto, hnot, ↓reduceIte]
      exact ih (val / 128) (by omega)

/-- End-to-end correctness of Algorithm `LEB128 Integer Skipping` (`main.tex:361-372`): skipping
`n ≤ xs.length` varints from `leb128EncodeList xs ++ tail` yields `leb128EncodeList (xs.drop n) ++
tail`. -/
theorem leb128Skip_encodeList (n : ℕ) (xs : List ℕ) (tail : List UInt8) (hn : n ≤ xs.length) :
    leb128Skip n (leb128EncodeList xs ++ tail) = leb128EncodeList (xs.drop n) ++ tail := by
  rw [leb128Skip_eq_fallback]
  induction n generalizing xs with
  | zero => simp [leb128SkipFallback]
  | succ n ih =>
    cases xs with
    | nil => simp at hn
    | cons x xs =>
      simp only [leb128EncodeList_cons, List.append_assoc, leb128SkipFallback,
        leb128SkipOne_encode, List.drop_succ_cons]
      exact ih xs (by simpa using hn)

/-- Memory-safety theorem for `leb128Skip`: whenever `n ≤ countTerminators buf` (in particular,
for any encoded stream `leb128EncodeList xs` with `n ≤ xs.length`), every 64-bit word read in the
`while n >= 8` loop is strictly in bounds of `buf`. -/
theorem leb128Skip_inBounds (n : ℕ) (buf : List UInt8) (hn : n ≤ countTerminators buf) :
    leb128SkipInBounds n buf := by
  suffices ∀ m (buf : List UInt8) (n : ℕ), buf.length ≤ m → n ≤ countTerminators buf →
      leb128SkipInBounds n buf from this buf.length buf n (le_refl _) hn
  intro m
  induction m with
  | zero =>
    intro buf n hlen hct
    have hle := countTerminators_le_length buf
    rw [leb128SkipInBounds]
    have hnot : ¬(8 ≤ n) := by omega
    simp [hnot]
  | succ m ih =>
    intro buf n hlen hct
    rw [leb128SkipInBounds]
    split_ifs with h8
    have hlen8 : 8 ≤ buf.length := le_trans h8 (le_trans hct (countTerminators_le_length buf))
    refine ⟨hlen8, ?_⟩
    have hdrop : (buf.drop 8).length ≤ m := by
      simp only [List.length_drop]; omega
    apply ih (buf.drop 8) _ hdrop
    rw [popcount_not_and_msbMask8_eq_countTerminators buf hlen8]
    have hsplit : countTerminators buf =
        countTerminators (buf.take 8) + countTerminators (buf.drop 8) := by
      rw [← countTerminators_append, List.take_append_drop]
    omega

/-! ### 4. LEB128 Integer Sizing (`main.tex:384-403`) -/

/-- Verbatim 32-entry lookup table `kLUT32` from Algorithm `LEB128 Integer Sizing`
(`main.tex:387-389`). -/
def kLUT32 (i : Fin 32) : ℕ :=
  match i.val with
  | 0 | 1 | 2 | 3 => 5
  | 4 | 5 | 6 | 7 | 8 | 9 | 10 => 4
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 => 3
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 => 2
  | _ => 1

/-- Verbatim 64-entry lookup table `kLUT64` from Algorithm `LEB128 Integer Sizing`
(`main.tex:390-395`). -/
def kLUT64 (i : Fin 64) : ℕ :=
  match i.val with
  | 0 => 10
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 => 9
  | 8 | 9 | 10 | 11 | 12 | 13 | 14 => 8
  | 15 | 16 | 17 | 18 | 19 | 20 | 21 => 7
  | 22 | 23 | 24 | 25 | 26 | 27 | 28 => 6
  | 29 | 30 | 31 | 32 | 33 | 34 | 35 => 5
  | 36 | 37 | 38 | 39 | 40 | 41 | 42 => 4
  | 43 | 44 | 45 | 46 | 47 | 48 | 49 => 3
  | 50 | 51 | 52 | 53 | 54 | 55 | 56 => 2
  | _ => 1

private theorem clzAuxRec_spec {w : ℕ} (hw : 1 ≤ w) (x : BitVec w) (hx0 : x.getLsbD 0 = true)
    (n : ℕ) (hn : n < w) :
    (x.clzAuxRec n).toNat < w ∧ x.getLsbD (w - 1 - (x.clzAuxRec n).toNat) = true := by
  induction n with
  | zero =>
    rw [BitVec.clzAuxRec_zero, hx0]
    simp only [↓reduceIte, BitVec.toNat_ofNat]
    have hmod : (w - 1) % 2 ^ w = w - 1 :=
      Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega) (Nat.le_of_lt (Nat.lt_two_pow_self (n := w))))
    rw [hmod]
    exact ⟨by omega, by simpa [show w - 1 - (w - 1) = 0 by omega] using hx0⟩
  | succ n ih =>
    rw [BitVec.clzAuxRec_succ]
    split_ifs with hbit
    · rw [BitVec.toNat_ofNat]
      have hmod : (w - 1 - (n + 1)) % 2 ^ w = w - 1 - (n + 1) :=
        Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega) (Nat.le_of_lt (Nat.lt_two_pow_self (n := w))))
      rw [hmod]
      refine ⟨by omega, ?_⟩
      have heq : w - 1 - (w - 1 - (n + 1)) = n + 1 := by omega
      rw [heq]
      exact hbit
    · exact ih (by omega)

private theorem getLsbD_or_one_zero {w : ℕ} (hw : 1 ≤ w) (x : BitVec w) :
    (x ||| 1#w).getLsbD 0 = true := by
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ofNat]
  have h0 : (0 : ℕ) < w := by omega
  simp [h0]

/-- For any width `w ≥ 1` and any `x : BitVec w`, `(x ||| 1#w).clz.toNat < w`. -/
theorem clz_or_one_lt {w : ℕ} (hw : 1 ≤ w) (x : BitVec w) :
    (x ||| 1#w).clz.toNat < w :=
  (clzAuxRec_spec hw (x ||| 1#w) (getLsbD_or_one_zero hw x) (w - 1) (by omega)).1

/-- Exact dyadic bracket determined by `BitVec.clz (x ||| 1#w)` for any width `w ≥ 1`. -/
theorem clz_or_one_bracket {w : ℕ} (hw : 1 ≤ w) (x : BitVec w) :
    2 ^ (w - 1 - (x ||| 1#w).clz.toNat) ≤ (x ||| 1#w).toNat ∧
      (x ||| 1#w).toNat < 2 ^ (w - (x ||| 1#w).clz.toNat) := by
  have hspec := clzAuxRec_spec hw (x ||| 1#w) (getLsbD_or_one_zero hw x) (w - 1) (by omega)
  refine ⟨?_, BitVec.toNat_lt_two_pow_sub_clz⟩
  have hbit : (x ||| 1#w).toNat.testBit (w - 1 - (x ||| 1#w).clz.toNat) = true := by
    change (x ||| 1#w).getLsbD (w - 1 - ((x ||| 1#w).clzAuxRec (w - 1)).toNat) = true
    exact hspec.2
  rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
  have hdiv : (x ||| 1#w).toNat / 2 ^ (w - 1 - (x ||| 1#w).clz.toNat) % 2 = 1 :=
    of_decide_eq_true hbit
  have hpos : 1 ≤ (x ||| 1#w).toNat / 2 ^ (w - 1 - (x ||| 1#w).clz.toNat) := by
    generalize (x ||| 1#w).toNat / 2 ^ (w - 1 - (x ||| 1#w).clz.toNat) = q at hdiv ⊢
    omega
  have hle := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp hpos
  rwa [Nat.one_mul] at hle

/-- Single-integer 32-bit varint byte size via `kLUT32[__builtin_clz(val | 1)]`
(`main.tex:399`). -/
def leb128Size32 (val : UInt32) : ℕ :=
  kLUT32 ⟨(val.toBitVec ||| 1#32).clz.toNat, clz_or_one_lt (by decide) val.toBitVec⟩

/-- Single-integer 64-bit varint byte size via `kLUT64[__builtin_clzll(val | 1)]`
(`main.tex:401`). -/
def leb128Size64 (val : UInt64) : ℕ :=
  kLUT64 ⟨(val.toBitVec ||| 1#64).clz.toNat, clz_or_one_lt (by decide) val.toBitVec⟩

/-- Total LEB128 byte size of a `List UInt32` via `kLUT32` (`main.tex:384-403`). -/
def leb128TotalSize32 (vals : List UInt32) : ℕ :=
  (vals.map leb128Size32).sum

/-- Total LEB128 byte size of a `List UInt64` via `kLUT64` (`main.tex:384-403`). -/
def leb128TotalSize64 (vals : List UInt64) : ℕ :=
  (vals.map leb128Size64).sum

private theorem leb128Encode_length_eq_of_clz_or_one {w : ℕ} (hw : 1 ≤ w) (x : BitVec w) :
    (leb128Encode x.toNat).length = (w - 1 - (x ||| 1#w).clz.toNat) / 7 + 1 := by
  set c := (x ||| 1#w).clz.toNat with hc
  have hclt : c < w := clz_or_one_lt hw x
  have hbr := clz_or_one_bracket hw x
  rw [← hc] at hbr
  rcases hbr with ⟨hlo, hhi⟩
  have hor_toNat : (x ||| 1#w).toNat = x.toNat ||| 1 := by
    rw [BitVec.toNat_or, BitVec.toNat_ofNat]
    have h1 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    rw [h1]
  have hor_cases : x.toNat ||| 1 = x.toNat ∨ (x.toNat % 2 = 0 ∧ x.toNat ||| 1 = x.toNat + 1) := by
    by_cases hodd : x.toNat % 2 = 1
    · left
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or]
      cases i with
      | zero => simp [Nat.testBit_zero, hodd]
      | succ i =>
        have h1i : (1 : ℕ).testBit (i + 1) = false := Nat.testBit_lt_two_pow (by
          exact Nat.one_lt_two_pow (by omega))
        simp [h1i]
    · right
      have heven : x.toNat % 2 = 0 := by omega
      refine ⟨heven, ?_⟩
      have hadd := nat_or_shiftLeft_eq_add (a := 1) (b := x.toNat / 2) (k := 1) (by decide)
      rw [Nat.or_comm, Nat.shiftLeft_eq] at hadd
      have h2 : x.toNat / 2 * 2 ^ 1 = x.toNat := by omega
      rw [h2] at hadd
      omega
  set k := (w - 1 - c) / 7 + 1
  by_cases hk1 : k = 1
  · have hwc : w - c ≤ 7 := by omega
    have hxlt : x.toNat < 128 := by
      have hle_or : x.toNat ≤ (x ||| 1#w).toNat := by
        rw [hor_toNat]
        rcases hor_cases with h | ⟨_, h⟩ <;> omega
      have hpow : 2 ^ (w - c) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hwc
      omega
    rw [leb128Encode_of_lt hxlt, hk1]
    rfl
  · have hk2 : 2 ≤ k := by omega
    have hlo_exp : 7 * (k - 1) ≤ w - 1 - c := by omega
    have hhi_exp : w - c ≤ 7 * k := by omega
    have hlo' : 2 ^ (7 * (k - 1)) ≤ x.toNat := by
      have hpow : 2 ^ (7 * (k - 1)) ≤ 2 ^ (w - 1 - c) := Nat.pow_le_pow_right (by decide) hlo_exp
      rw [hor_toNat] at hlo
      rcases hor_cases with h | ⟨heven, h⟩
      · omega
      · have hpos_exp : 1 ≤ 7 * (k - 1) := by omega
        have heven_pow : 2 ^ (7 * (k - 1)) % 2 = 0 := by
          have : 7 * (k - 1) = (7 * (k - 1) - 1) + 1 := by omega
          rw [this, Nat.pow_succ']
          omega
        omega
    have hhi' : x.toNat < 2 ^ (7 * k) := by
      have hpow : 2 ^ (w - c) ≤ 2 ^ (7 * k) := Nat.pow_le_pow_right (by decide) hhi_exp
      rw [hor_toNat] at hhi
      rcases hor_cases with h | ⟨_, h⟩ <;> omega
    exact (leb128Encode_length_eq_iff_of_ge_two x.toNat hk2).mpr ⟨hlo', hhi'⟩

private theorem kLUT32_eq_formula (i : Fin 32) : kLUT32 i = (31 - i.val) / 7 + 1 := by
  have h : ∀ j : Fin 32, kLUT32 j = (31 - j.val) / 7 + 1 := by decide
  exact h i

private theorem kLUT64_eq_formula (i : Fin 64) : kLUT64 i = (63 - i.val) / 7 + 1 := by
  have h : ∀ j : Fin 64, kLUT64 j = (63 - j.val) / 7 + 1 := by decide
  exact h i

/-- Exactness of `kLUT32[__builtin_clz(val | 1)]` for every 32-bit unsigned integer
(`main.tex:387-399`). -/
theorem leb128Size32_eq_encode_length (val : UInt32) :
    leb128Size32 val = (leb128Encode32 val).length := by
  rw [leb128Size32, kLUT32_eq_formula, leb128Encode32]
  exact (leb128Encode_length_eq_of_clz_or_one (by decide) val.toBitVec).symm

/-- Exactness of `kLUT64[__builtin_clzll(val | 1)]` for every 64-bit unsigned integer
(`main.tex:390-401`). -/
theorem leb128Size64_eq_encode_length (val : UInt64) :
    leb128Size64 val = (leb128Encode64 val).length := by
  rw [leb128Size64, kLUT64_eq_formula, leb128Encode64]
  exact (leb128Encode_length_eq_of_clz_or_one (by decide) val.toBitVec).symm

/-- End-to-end correctness of Algorithm `LEB128 Integer Sizing` for `UInt32` vectors
(`main.tex:384-403`). -/
theorem leb128TotalSize32_eq_encodeList_length (vals : List UInt32) :
    leb128TotalSize32 vals = (leb128EncodeList (vals.map UInt32.toNat)).length := by
  induction vals with
  | nil => simp [leb128TotalSize32]
  | cons v vs ih =>
    simp only [leb128TotalSize32, List.map_cons, List.sum_cons, leb128EncodeList_cons,
      List.length_append]
    rw [leb128Size32_eq_encode_length, leb128Encode32]
    exact congrArg ((leb128Encode v.toNat).length + ·) ih

/-- End-to-end correctness of Algorithm `LEB128 Integer Sizing` for `UInt64` vectors
(`main.tex:384-403`). -/
theorem leb128TotalSize64_eq_encodeList_length (vals : List UInt64) :
    leb128TotalSize64 vals = (leb128EncodeList (vals.map UInt64.toNat)).length := by
  induction vals with
  | nil => simp [leb128TotalSize64]
  | cons v vs ih =>
    simp only [leb128TotalSize64, List.map_cons, List.sum_cons, leb128EncodeList_cons,
      List.length_append]
    rw [leb128Size64_eq_encode_length, leb128Encode64]
    exact congrArg ((leb128Encode v.toNat).length + ·) ih

end Papers.arxiv_2403_06898

end
