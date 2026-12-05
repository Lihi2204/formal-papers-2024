module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Klemm, Bo Chen, "Hiding Sensitive
   Information Using PDF Steganography", arXiv:2405.00865, https://arxiv.org/abs/2405.00865.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.Nat.ToDigits
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Dist

import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Adaptive PDF Operator LSB Steganography

This module defines the decimal-string operand representation, adaptive least-significant bit
(LSB) embedding and extraction algorithms, per-operator stream encoding, and literal prefix-digit
tracking variant from Section 4 of Ryan Klemm and Bo Chen, *Hiding Sensitive Information Using
PDF Steganography* (`arXiv:2405.00865`, `main.tex`).

## Main definitions

- `DecimalOperand`: Decimal-string representation `(neg, mantissa, scale)` of a floating-point
  PDF stream operand, together with its rational value `toRat`, real value `toReal`, and exact
  decimal serialization `formatDecimal` (interoperating with `Nat.toDecimal` and `Nat.ofDecimal?`).
- `extendDigit`, `extendDigits`: Step 4 decimal extension multiplying the integer mantissa `O` by
  `10` while incrementing `scale` (`main.tex:179`).
- `lsbInsert`, `lsbMask`, `lsbExtractBits`, `lsbExtract`: Bitwise/arithmetic LSB insertion and
  extraction over `Cslib.BitString n` (`main.tex:166-182`, `227-233`).
- `withinTolerance`, `embedFuel`, `minExtSteps`, `embedOperand`: Total computable formalization
  of the 5-step adaptive LSB embedding algorithm (`main.tex:170-182`).
- `embedOperandLiteralPrefix`: Literal Step 1/5 prefix-digit-tracking variant (`main.tex:173,181`)
  used to exhibit the carry-overflow discrepancy in `Algorithm.lean`.
- `EmbedParam`, `embedStream`, `extractStream`, `streamCapacityBits`: Multi-operand PDF stream
  embedding and extraction with customizable per-operator `(p, n)` parameters (`main.tex:184`).
-/

namespace Papers.arxiv_2405_00865

public section

/-- A decimal-string representation of a numerical PDF stream operand, recording sign,
nonnegative integer mantissa `O` (the digits with the decimal point removed), and fractional
digit count `scale` (`main.tex:170-182`). -/
@[ext]
structure DecimalOperand where
  /-- `true` if the operand carries a leading minus sign (`-`). -/
  neg : Bool
  /-- Nonnegative integer `O` formed by removing the decimal point (`main.tex:173`). -/
  mantissa : ℕ
  /-- Number of decimal digits after the decimal point. -/
  scale : ℕ
  deriving DecidableEq, Repr

/-- Exact rational value represented by a `DecimalOperand`:
`(-1)^neg * mantissa / 10^scale`. -/
def DecimalOperand.toRat (o : DecimalOperand) : ℚ :=
  (if o.neg then -(o.mantissa : ℚ) else (o.mantissa : ℚ)) / (10 : ℚ) ^ o.scale

/-- Exact real value represented by a `DecimalOperand`. -/
def DecimalOperand.toReal (o : DecimalOperand) : ℝ :=
  (o.toRat : ℝ)

theorem DecimalOperand.toRat_eq (o : DecimalOperand) :
    o.toRat =
      (if o.neg then -(o.mantissa : ℚ) else (o.mantissa : ℚ)) / (10 : ℚ) ^ o.scale := by
  rfl

@[simp]
theorem DecimalOperand.toReal_eq_ratCast (o : DecimalOperand) :
    o.toReal = (o.toRat : ℝ) := by
  rfl

theorem DecimalOperand.abs_toRat (o : DecimalOperand) :
    |o.toRat| = (o.mantissa : ℚ) / (10 : ℚ) ^ o.scale := by
  rw [DecimalOperand.toRat_eq, abs_div, abs_of_pos (by positivity : (0 : ℚ) < (10 : ℚ) ^ o.scale)]
  cases o.neg <;> simp

theorem DecimalOperand.abs_toReal (o : DecimalOperand) :
    |o.toReal| = (o.mantissa : ℝ) / (10 : ℝ) ^ o.scale := by
  rw [DecimalOperand.toReal_eq_ratCast, ← Rat.cast_abs, o.abs_toRat,
    Rat.cast_div, Rat.cast_natCast]
  have h10 : (((10 : ℚ) ^ o.scale : ℚ) : ℝ) = (10 : ℝ) ^ o.scale := by
    induction o.scale with
    | zero => simp
    | succ k ih => simp [pow_succ, ih]
  rw [h10]

/-- Unsigned PDF decimal string representation of a mantissa `O` with `scale` fractional digits,
preserving all trailing fractional zeros so that stripping `'.'` recovers `O` (`main.tex:166-182`).
Uses `Nat.toDecimal` from `CslibFrontier.Foundations.Data.Nat.ToDigits`. -/
def formatUnsignedDecimal (mantissa scale : ℕ) : List Char :=
  let ds := Nat.toDecimal mantissa
  if scale = 0 then ds
  else if scale < ds.length then
    ds.take (ds.length - scale) ++ '.' :: ds.drop (ds.length - scale)
  else
    '0' :: '.' :: List.replicate (scale - ds.length) '0' ++ ds

/-- Signed PDF decimal string representation of a `DecimalOperand` (`main.tex:166-182`). -/
def DecimalOperand.formatDecimal (o : DecimalOperand) : List Char :=
  if o.neg then '-' :: formatUnsignedDecimal o.mantissa o.scale
  else formatUnsignedDecimal o.mantissa o.scale

/-- Remove any sign (`'-'`) and decimal point (`'.'`) characters from a PDF decimal token
(`main.tex:173, 231`). -/
def stripDecimalDigits (cs : List Char) : List Char :=
  cs.filter fun c ↦ c ≠ '.' ∧ c ≠ '-'

@[simp]
theorem formatUnsignedDecimal_zero (mantissa : ℕ) :
    formatUnsignedDecimal mantissa 0 = Nat.toDecimal mantissa := by
  simp [formatUnsignedDecimal]

theorem formatUnsignedDecimal_of_lt {mantissa scale : ℕ} (hs : scale ≠ 0)
    (hlt : scale < (Nat.toDecimal mantissa).length) :
    formatUnsignedDecimal mantissa scale =
      (Nat.toDecimal mantissa).take ((Nat.toDecimal mantissa).length - scale) ++
        '.' :: (Nat.toDecimal mantissa).drop ((Nat.toDecimal mantissa).length - scale) := by
  simp [formatUnsignedDecimal, hs, hlt]

theorem formatUnsignedDecimal_of_le {mantissa scale : ℕ} (hs : scale ≠ 0)
    (hle : (Nat.toDecimal mantissa).length ≤ scale) :
    formatUnsignedDecimal mantissa scale =
      '0' :: '.' :: List.replicate (scale - (Nat.toDecimal mantissa).length) '0' ++
        Nat.toDecimal mantissa := by
  have hnot : ¬ scale < (Nat.toDecimal mantissa).length := Nat.not_lt.mpr hle
  simp [formatUnsignedDecimal, hs, hnot]

theorem DecimalOperand.formatDecimal_of_neg_false {o : DecimalOperand} (h : o.neg = false) :
    o.formatDecimal = formatUnsignedDecimal o.mantissa o.scale := by
  simp [DecimalOperand.formatDecimal, h]

theorem DecimalOperand.formatDecimal_of_neg_true {o : DecimalOperand} (h : o.neg = true) :
    o.formatDecimal = '-' :: formatUnsignedDecimal o.mantissa o.scale := by
  simp [DecimalOperand.formatDecimal, h]

@[simp]
theorem stripDecimalDigits_nil : stripDecimalDigits [] = [] := by
  rfl

@[simp]
theorem stripDecimalDigits_cons (c : Char) (cs : List Char) :
    stripDecimalDigits (c :: cs) =
      if c ≠ '.' ∧ c ≠ '-' then c :: stripDecimalDigits cs else stripDecimalDigits cs := by
  unfold stripDecimalDigits
  rw [List.filter_cons]
  by_cases h : c ≠ '.' ∧ c ≠ '-'
  · simp [h]
  · simp [h]

@[simp]
theorem stripDecimalDigits_append (cs₁ cs₂ : List Char) :
    stripDecimalDigits (cs₁ ++ cs₂) = stripDecimalDigits cs₁ ++ stripDecimalDigits cs₂ := by
  unfold stripDecimalDigits
  exact List.filter_append cs₁ cs₂

/-- Step 4 single-digit decimal extension: multiplies `mantissa` by `10` and increments `scale`
by `1`, adding one trailing decimal zero without altering the numeric value (`main.tex:179`). -/
def extendDigit (o : DecimalOperand) : DecimalOperand where
  neg := o.neg
  mantissa := 10 * o.mantissa
  scale := o.scale + 1

@[simp]
theorem extendDigit_neg (o : DecimalOperand) : (extendDigit o).neg = o.neg := by rfl

@[simp]
theorem extendDigit_mantissa (o : DecimalOperand) :
    (extendDigit o).mantissa = 10 * o.mantissa := by rfl

@[simp]
theorem extendDigit_scale (o : DecimalOperand) : (extendDigit o).scale = o.scale + 1 := by rfl

/-- Iterated Step 4 decimal extension by `k` trailing decimal digits (`main.tex:179`). -/
def extendDigits (k : ℕ) (o : DecimalOperand) : DecimalOperand where
  neg := o.neg
  mantissa := 10 ^ k * o.mantissa
  scale := o.scale + k

@[simp]
theorem extendDigits_neg (k : ℕ) (o : DecimalOperand) : (extendDigits k o).neg = o.neg := by rfl

@[simp]
theorem extendDigits_mantissa (k : ℕ) (o : DecimalOperand) :
    (extendDigits k o).mantissa = 10 ^ k * o.mantissa := by rfl

@[simp]
theorem extendDigits_scale (k : ℕ) (o : DecimalOperand) :
    (extendDigits k o).scale = o.scale + k := by rfl

@[simp]
theorem extendDigits_zero (o : DecimalOperand) : extendDigits 0 o = o := by
  ext <;> simp

theorem extendDigits_succ (k : ℕ) (o : DecimalOperand) :
    extendDigits (k + 1) o = extendDigit (extendDigits k o) := by
  ext
  · rfl
  · simp [pow_succ', mul_assoc]
  · simp [Nat.add_assoc]

/-- Binary bitmask of `n` ones, `2^n - 1`, used in Step 1 of Bit Extraction (`main.tex:230`). -/
def lsbMask (n : ℕ) : ℕ :=
  2 ^ n - 1

theorem lsbMask_eq_two_pow_sub_one (n : ℕ) : lsbMask n = 2 ^ n - 1 := by rfl

/-- Insert an `n`-bit payload `s : Cslib.BitString n` into the `n` least-significant bits of a
nonnegative integer `O` (`main.tex:166-177`). -/
def lsbInsert (O n : ℕ) (s : Cslib.BitString n) : ℕ :=
  (O / 2 ^ n) * 2 ^ n + (Cslib.BitString.equivFin n s : ℕ)

theorem lsbInsert_eq_div_mul_add (O n : ℕ) (s : Cslib.BitString n) :
    lsbInsert O n s = (O / 2 ^ n) * 2 ^ n + (Cslib.BitString.equivFin n s : ℕ) := by
  rfl

/-- Extract the `n` least-significant bits of a nonnegative integer `O` via masking with
`lsbMask n` (`main.tex:230-232`). -/
def lsbExtractBits (O n : ℕ) : Cslib.BitString n :=
  (Cslib.BitString.equivFin n).symm
    ⟨O &&& lsbMask n, by
      have hmask : O &&& lsbMask n = O % 2 ^ n := Nat.and_two_pow_sub_one_eq_mod O n
      rw [hmask]
      exact Nat.mod_lt O (Nat.two_pow_pos n)⟩

theorem val_equivFin_lsbExtractBits (O n : ℕ) :
    (Cslib.BitString.equivFin n (lsbExtractBits O n) : ℕ) = O &&& lsbMask n := by
  simp [lsbExtractBits]

/-- Extract the `n` least-significant bits from a `DecimalOperand` (`main.tex:227-233`). -/
def lsbExtract (o : DecimalOperand) (n : ℕ) : Cslib.BitString n :=
  lsbExtractBits o.mantissa n

theorem lsbExtract_eq_bits (o : DecimalOperand) (n : ℕ) :
    lsbExtract o n = lsbExtractBits o.mantissa n := by
  rfl

/-- String-level Bit Extraction (`main.tex:227-233`): strip the decimal point (and sign) from a
PDF decimal token, parse the resulting integer via `Nat.ofDecimal?`, and extract its `n`
least-significant bits. -/
def extractFromChars (cs : List Char) (n : ℕ) : Option (Cslib.BitString n) :=
  (Nat.ofDecimal? (stripDecimalDigits cs)).map (fun O ↦ lsbExtractBits O n)

theorem extractFromChars_eq_map (cs : List Char) (n : ℕ) :
    extractFromChars cs n =
      (Nat.ofDecimal? (stripDecimalDigits cs)).map (fun O ↦ lsbExtractBits O n) := by
  rfl

/-- Step 3 percentage-change acceptance test (`main.tex:177`):
`|O_S - O| ≤ p * O` for unsigned mantissa `O`, payload `s`, and fractional tolerance `p`
(e.g. `p = 1 / 100` for `1%`). -/
def withinTolerance (O n : ℕ) (s : Cslib.BitString n) (p : ℚ) : Prop :=
  (Nat.dist (lsbInsert O n s) O : ℚ) ≤ p * (O : ℚ)

theorem withinTolerance_iff (O n : ℕ) (s : Cslib.BitString n) (p : ℚ) :
    withinTolerance O n s p ↔ (Nat.dist (lsbInsert O n s) O : ℚ) ≤ p * (O : ℚ) := by
  rfl

instance instDecidableWithinTolerance (O n : ℕ) (s : Cslib.BitString n) (p : ℚ) :
    Decidable (withinTolerance O n s p) :=
  decidable_of_iff ((Nat.dist (lsbInsert O n s) O : ℚ) ≤ p * (O : ℚ))
    (withinTolerance_iff O n s p).symm

/-- Explicit computable upper bound on the number of Step 4 decimal extensions required for any
positive mantissa `O > 0` and positive tolerance `p > 0`. -/
def embedFuel (n : ℕ) (p : ℚ) : ℕ :=
  Nat.log 10 (2 ^ n * p.den) + 1

theorem embedFuel_eq (n : ℕ) (p : ℚ) : embedFuel n p = Nat.log 10 (2 ^ n * p.den) + 1 := by
  rfl

private def findMinStepsAux (O n : ℕ) (s : Cslib.BitString n) (p : ℚ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k =>
    if withinTolerance (10 ^ k * O) n s p then k
    else findMinStepsAux O n s p fuel (k + 1)

/-- Minimal number of Step 4 decimal extensions `k ≤ embedFuel n p` needed so that inserting `s`
into the `n` LSBs of `10^k * O` satisfies `withinTolerance` (`main.tex:177-179`). -/
def minExtSteps (O n : ℕ) (s : Cslib.BitString n) (p : ℚ) : ℕ :=
  findMinStepsAux O n s p (embedFuel n p) 0

private theorem findMinStepsAux_le_add (O n : ℕ) (s : Cslib.BitString n) (p : ℚ) :
    ∀ (fuel k : ℕ), findMinStepsAux O n s p fuel k ≤ k + fuel
  | 0, k => by simp [findMinStepsAux]
  | fuel + 1, k => by
    simp only [findMinStepsAux]
    split_ifs
    · omega
    · have ih := findMinStepsAux_le_add O n s p fuel (k + 1)
      omega

private theorem findMinStepsAux_spec (O n : ℕ) (s : Cslib.BitString n) (p : ℚ) :
    ∀ (fuel k : ℕ),
      withinTolerance (10 ^ (k + fuel) * O) n s p →
      withinTolerance (10 ^ findMinStepsAux O n s p fuel k * O) n s p
  | 0, k, h => by simpa [findMinStepsAux] using h
  | fuel + 1, k, h => by
    simp only [findMinStepsAux]
    split_ifs with hcond
    · exact hcond
    · apply findMinStepsAux_spec O n s p fuel (k + 1)
      simpa [Nat.add_assoc, Nat.add_comm 1 fuel] using h

private theorem findMinStepsAux_minimal (O n : ℕ) (s : Cslib.BitString n) (p : ℚ) :
    ∀ (fuel k j : ℕ),
      k ≤ j → j < findMinStepsAux O n s p fuel k →
      ¬ withinTolerance (10 ^ j * O) n s p
  | 0, k, j, hkj, hjlt => by
    simp only [findMinStepsAux] at hjlt
    omega
  | fuel + 1, k, j, hkj, hjlt => by
    simp only [findMinStepsAux] at hjlt
    split_ifs at hjlt with hcond
    · omega
    · rcases eq_or_lt_of_le hkj with rfl | hlt
      · exact hcond
      · exact findMinStepsAux_minimal O n s p fuel (k + 1) j hlt hjlt

/-- `minExtSteps` never exceeds the explicit computable fuel bound `embedFuel`. -/
theorem minExtSteps_le_fuel (O n : ℕ) (s : Cslib.BitString n) (p : ℚ) :
    minExtSteps O n s p ≤ embedFuel n p := by
  simpa [minExtSteps] using findMinStepsAux_le_add O n s p (embedFuel n p) 0

/-- If `embedFuel n p` extensions suffice for `withinTolerance`, then `minExtSteps` does too. -/
theorem minExtSteps_spec_of_fuel {O n : ℕ} {s : Cslib.BitString n} {p : ℚ}
    (hfuel : withinTolerance (10 ^ embedFuel n p * O) n s p) :
    withinTolerance (10 ^ minExtSteps O n s p * O) n s p := by
  simpa [minExtSteps] using findMinStepsAux_spec O n s p (embedFuel n p) 0 (by simpa using hfuel)

/-- Any strictly smaller extension count than `minExtSteps` violates `withinTolerance`. -/
theorem not_withinTolerance_of_lt_minExtSteps {O n j : ℕ} {s : Cslib.BitString n} {p : ℚ}
    (hj : j < minExtSteps O n s p) :
    ¬ withinTolerance (10 ^ j * O) n s p :=
  findMinStepsAux_minimal O n s p (embedFuel n p) 0 j (Nat.zero_le j) hj

/-- `minExtSteps` is at most any extension count `k` satisfying `withinTolerance`. -/
theorem minExtSteps_le_of_withinTolerance {O n k : ℕ} {s : Cslib.BitString n} {p : ℚ}
    (hk : withinTolerance (10 ^ k * O) n s p) :
    minExtSteps O n s p ≤ k := by
  by_contra hnot
  exact not_withinTolerance_of_lt_minExtSteps (Nat.lt_of_not_ge hnot) hk

/-- Semantic characterization pinning `minExtSteps O n s p = k` when `k` is the smallest
extension count satisfying `withinTolerance` and `k ≤ embedFuel n p`. -/
theorem minExtSteps_eq_of_minimal {O n k : ℕ} {s : Cslib.BitString n} {p : ℚ}
    (hfuel : withinTolerance (10 ^ embedFuel n p * O) n s p)
    (hk : withinTolerance (10 ^ k * O) n s p)
    (hmin : ∀ j < k, ¬ withinTolerance (10 ^ j * O) n s p) :
    minExtSteps O n s p = k := by
  apply Nat.le_antisymm
  · exact minExtSteps_le_of_withinTolerance hk
  · by_contra hlt
    exact hmin _ (Nat.lt_of_not_ge hlt) (minExtSteps_spec_of_fuel hfuel)

/-- The 5-step Adaptive LSB Bit Embedding algorithm (`main.tex:170-182`), tracking fractional
digit count `scale + k` so decimal-point restoration is immune to power-of-10 carry overflow. -/
def embedOperand (o : DecimalOperand) (p : ℚ) (n : ℕ) (s : Cslib.BitString n) :
    DecimalOperand :=
  let k := minExtSteps o.mantissa n s p
  ⟨o.neg, lsbInsert (10 ^ k * o.mantissa) n s, o.scale + k⟩

@[simp]
theorem embedOperand_neg (o : DecimalOperand) (p : ℚ) (n : ℕ) (s : Cslib.BitString n) :
    (embedOperand o p n s).neg = o.neg := by rfl

@[simp]
theorem embedOperand_mantissa (o : DecimalOperand) (p : ℚ) (n : ℕ) (s : Cslib.BitString n) :
    (embedOperand o p n s).mantissa =
      lsbInsert (10 ^ minExtSteps o.mantissa n s p * o.mantissa) n s := by rfl

@[simp]
theorem embedOperand_scale (o : DecimalOperand) (p : ℚ) (n : ℕ) (s : Cslib.BitString n) :
    (embedOperand o p n s).scale = o.scale + minExtSteps o.mantissa n s p := by rfl

/-- Literal Step 1 & Step 5 prefix-digit-tracking variant (`main.tex:173, 181`): records the number
of digits *before* the decimal point (`intDigits = (Nat.toDecimal o.mantissa).length - o.scale`)
and restores the decimal point after `intDigits` leading digits of `O_S`. This variant fails
the percentage cutoff when LSB insertion carries across a power of 10 (see `Algorithm.lean`). -/
def embedOperandLiteralPrefix (o : DecimalOperand) (p : ℚ) (n : ℕ) (s : Cslib.BitString n) :
    DecimalOperand :=
  let intDigits := (Nat.toDecimal o.mantissa).length - o.scale
  let k := minExtSteps o.mantissa n s p
  let oS := lsbInsert (10 ^ k * o.mantissa) n s
  ⟨o.neg, oS, (Nat.toDecimal oS).length - intDigits⟩

theorem embedOperandLiteralPrefix_eq (o : DecimalOperand) (p : ℚ) (n : ℕ)
    (s : Cslib.BitString n) :
    embedOperandLiteralPrefix o p n s =
      let intDigits := (Nat.toDecimal o.mantissa).length - o.scale
      let k := minExtSteps o.mantissa n s p
      let oS := lsbInsert (10 ^ k * o.mantissa) n s
      ⟨o.neg, oS, (Nat.toDecimal oS).length - intDigits⟩ := by
  rfl

/-- Per-operator embedding parameters `(tol, bits)` (`main.tex:184`): maximum allowable fractional
change `tol = p` and hidden bits per operand `bits = n`. -/
@[ext]
structure EmbedParam where
  /-- Maximum allowable fractional change `p` (e.g. `1/100` for `1%`). -/
  tol : ℚ
  /-- Number of bits `n` embedded into this operand. -/
  bits : ℕ
  deriving DecidableEq, Repr

/-- Extract the next `n` bits from a message bitstream `List Bool` as a `Cslib.BitString n`
(padding with `false` beyond the end of the list). -/
def bitsOfList (n : ℕ) (msg : List Bool) : Cslib.BitString n :=
  fun i ↦ msg.getD i.val false

theorem ofFn_bitsOfList {n : ℕ} {msg : List Bool} (h : n ≤ msg.length) :
    List.ofFn (bitsOfList n msg) = msg.take n := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn, bitsOfList, List.getElem_take]
    have hi : i < msg.length := lt_of_lt_of_le (by simpa using hi₁) h
    simp [List.getD_eq_getElem?_getD, hi]

theorem bitsOfList_ofFn {n : ℕ} (r : Cslib.BitString n) :
    bitsOfList n (List.ofFn r) = r := by
  funext i
  simp [bitsOfList, List.getD_eq_getElem?_getD, i.isLt]

/-- Total bit capacity of a sequence of per-operand embedding parameters (`main.tex:184`). -/
def streamCapacityBits (params : List EmbedParam) : ℕ :=
  (params.map EmbedParam.bits).sum

@[simp]
theorem streamCapacityBits_nil : streamCapacityBits [] = 0 := by rfl

@[simp]
theorem streamCapacityBits_cons (p : EmbedParam) (ps : List EmbedParam) :
    streamCapacityBits (p :: ps) = p.bits + streamCapacityBits ps := by rfl

/-- Embed a message bitstream `List Bool` across a sequence of `(DecimalOperand, EmbedParam)`
pairs (`main.tex:170-184`). -/
def embedStream : List (DecimalOperand × EmbedParam) → List Bool → List DecimalOperand
  | [], _ => []
  | (o, param) :: rest, msg =>
    embedOperand o param.tol param.bits (bitsOfList param.bits msg) ::
      embedStream rest (msg.drop param.bits)

/-- Extract a message bitstream `List Bool` from a sequence of stego `DecimalOperand`s knowing
only the per-operand bit counts `ns` (`main.tex:184, 227-233`). -/
def extractStream : List DecimalOperand → List ℕ → List Bool
  | [], _ => []
  | _, [] => []
  | o :: ops, n :: ns => List.ofFn (lsbExtract o n) ++ extractStream ops ns

@[simp]
theorem embedStream_nil (msg : List Bool) : embedStream [] msg = [] := by rfl

@[simp]
theorem embedStream_cons (o : DecimalOperand) (param : EmbedParam)
    (rest : List (DecimalOperand × EmbedParam)) (msg : List Bool) :
    embedStream ((o, param) :: rest) msg =
      embedOperand o param.tol param.bits (bitsOfList param.bits msg) ::
        embedStream rest (msg.drop param.bits) := by rfl

@[simp]
theorem extractStream_nil_left (ns : List ℕ) : extractStream [] ns = [] := by rfl

@[simp]
theorem extractStream_nil_right (ops : List DecimalOperand) : extractStream ops [] = [] := by
  cases ops <;> rfl

@[simp]
theorem extractStream_cons (o : DecimalOperand) (ops : List DecimalOperand)
    (n : ℕ) (ns : List ℕ) :
    extractStream (o :: ops) (n :: ns) = List.ofFn (lsbExtract o n) ++ extractStream ops ns := by
  rfl

end

end Papers.arxiv_2405_00865
