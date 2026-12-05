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

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Probability.BitString
public import Papers.arxiv_2405_00865.Defs

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctness, Bounds, Probability, and Discrepancies of Adaptive PDF LSB Steganography

This module formalizes all mathematical and algorithmic properties of the adaptive
least-significant bit (LSB) PDF steganography method in Sections 3–5 of Ryan Klemm and Bo Chen,
*Hiding Sensitive Information Using PDF Steganography* (`arXiv:2405.00865`, `main.tex`).

## Main results

- **Decimal-string serialization & byte overhead** (`main.tex:112, 166-182, 227-233`):
  - `extendDigits_toRat`, `extendDigits_toReal`: Step 4 trailing-zero extension preserves the
    exact rational and real value of the operand.
  - `ofDecimal?_stripDecimal_formatDecimal`: Stripping `'-'` and `'.'` from `formatDecimal o`
    and parsing via `Nat.ofDecimal?` always recovers `o.mantissa`.
  - `length_formatDecimal_extendDigit_of_scale_pos`,
    `length_formatDecimal_extendDigit_of_scale_zero`: Exact byte overhead per Step 4 iteration
    (`+1` byte once a decimal point is present; `+2` bytes on the first extension from an
    integer).
- **LSB insertion & bitwise extraction** (`main.tex:168, 175, 227-233`):
  - `lsbInsert_dist_le`, `lsbInsert_dist_sharp`: Exact sharp bound `|O_S - O| ≤ 2^n - 1`.
  - `testBit_lsbInsert`, `lsbInsert_eq_bitwise`, `lsbExtractBits_lsbInsert`: Equivalence of
    bitmask extraction (`O &&& (2^n - 1)`) and modular arithmetic, plus exact single-operand
    round-trip.
  - `prob_no_change_eq`, `prob_no_change_toReal`, `prob_no_change_embedOperand_eq`,
    `prob_no_change_uniformList`: Exact `1 / 2^n` zero-modification probability under uniform
    `n`-bit payloads (`Cslib.Probability.PMF.uniformOfFintype`, `Cslib.BitString.uniformList`).
- **Termination, minimality, imperceptibility & stream round-trip** (`main.tex:170-184, 227-233`):
  - `minExtSteps_spec`, `minExtSteps_upper_bound`: Guaranteed termination and minimum byte
    overhead for all `O > 0` and `p > 0`.
  - `embedOperand_relError_le`, `embedOperand_toReal_relError_le`: Relative change
    `|v' - v| ≤ p * |v|` for both positive and negative operands.
  - `lsbExtract_embedOperand`, `extractFromChars_formatDecimal_embedOperand`,
    `extractStream_embedStream`, `embedStream_relError_le`: End-to-end string-level and
    heterogeneous multi-operand stream recovery without needing tolerances `p` at extraction.
- **Related-work comparisons & worked examples** (`main.tex:112-118, 166`):
  - Wang et al. Methods 1–2 (`wang_method2_absError_lt`), Sofian et al. `TJ` integer LSB
    (`sofian_integer_lsb_spec`), and concrete worked examples (`98 → 99`, `98.0 → 98.1`,
    adaptive extension `12 → 12.07`).
- **Formalized source discrepancies** (`main.tex:173-181`):
  - `zero_operand_never_terminates`: Literal Step 4 loops indefinitely when `O = 0` and `S ≠ 0`.
  - `step1_prefix_digit_tracking_fails`: Concrete counterexample (`9.9`, `n = 3`, `S = 7`,
    `p = 5%`) where tracking digits *before* the decimal point produces `1.03` (`> 89%` error),
    repaired by scale tracking (`10.3`, `4/99 ≤ 5%`).
  - `negative_signed_tolerance_unsatisfiable`: Literal `|O_S - O| ≤ p * O` has no solution for
    `O < 0` and `p > 0`.
-/

namespace Papers.arxiv_2405_00865

public section

/-! ### Decimal Representation, Value Preservation, and String Serialization -/

/-- Step 4 single-digit extension preserves the exact rational value of a `DecimalOperand`
(`main.tex:112, 179`). -/
theorem extendDigit_toRat (o : DecimalOperand) : (extendDigit o).toRat = o.toRat := by
  rw [DecimalOperand.toRat_eq, DecimalOperand.toRat_eq, extendDigit_neg, extendDigit_mantissa,
    extendDigit_scale]
  have h10 : (10 : ℚ) ≠ 0 := by norm_num
  have hpow : (10 : ℚ) ^ o.scale ≠ 0 := pow_ne_zero o.scale h10
  cases o.neg
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
    field_simp
  · simp only [↓reduceIte, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
    field_simp

/-- Iterated Step 4 decimal extension by `k` trailing zeros preserves the exact rational value
(`main.tex:112, 179`). -/
theorem extendDigits_toRat (k : ℕ) (o : DecimalOperand) : (extendDigits k o).toRat = o.toRat := by
  induction k with
  | zero => simp
  | succ k ih => rw [extendDigits_succ, extendDigit_toRat, ih]

/-- Iterated Step 4 decimal extension by `k` trailing zeros preserves the exact real value
(`main.tex:112, 179`). -/
theorem extendDigits_toReal (k : ℕ) (o : DecimalOperand) :
    (extendDigits k o).toReal = o.toReal := by
  rw [DecimalOperand.toReal_eq_ratCast, DecimalOperand.toReal_eq_ratCast, extendDigits_toRat]

private theorem isDigit_ne_dot_and_minus {c : Char} (hc : c.isDigit = true) :
    c ≠ '.' ∧ c ≠ '-' := by
  constructor
  · intro h
    subst h
    simp [Char.isDigit] at hc
  · intro h
    subst h
    simp [Char.isDigit] at hc

private theorem stripDecimalDigits_eq_self_of_isDigit {cs : List Char}
    (h : ∀ c ∈ cs, c.isDigit = true) : stripDecimalDigits cs = cs := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc : c ≠ '.' ∧ c ≠ '-' := isDigit_ne_dot_and_minus (h c List.mem_cons_self)
    rw [stripDecimalDigits_cons, ite_eq_left hc,
      ih (fun x hx ↦ h x (List.mem_cons_of_mem c hx))]

private theorem stripDecimalDigits_toDecimal (m : ℕ) :
    stripDecimalDigits (Nat.toDecimal m) = Nat.toDecimal m :=
  stripDecimalDigits_eq_self_of_isDigit fun _ hc ↦ Nat.isDigit_of_mem_toDecimal hc

private theorem stripDecimalDigits_replicate_zero (r : ℕ) :
    stripDecimalDigits (List.replicate r '0') = List.replicate r '0' :=
  stripDecimalDigits_eq_self_of_isDigit fun c hc ↦ by
    rw [(List.mem_replicate.mp hc).2]
    decide

private theorem foldl_digitStep_replicate_zero (r : ℕ) :
    (List.replicate r '0').foldl Nat.digitStep 0 = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have hstep : Nat.digitStep 0 '0' = 0 := by decide
    rw [hstep, ih]

private theorem ofDecimal?_replicate_zero_append_toDecimal (r m : ℕ) :
    Nat.ofDecimal? (List.replicate r '0' ++ Nat.toDecimal m) = some m := by
  rw [Nat.ofDecimal?_eq_some_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro hnil
    exact Nat.toDecimal_ne_nil m (List.append_eq_nil_iff.mp hnil).2
  · intro c hc
    rcases List.mem_append.mp hc with hrep | hdec
    · rw [(List.mem_replicate.mp hrep).2]
      decide
    · exact Nat.isDigit_of_mem_toDecimal hdec
  · rw [← Nat.foldl_digitStep_eq_ofDigitChars, List.foldl_append,
      foldl_digitStep_replicate_zero, Nat.foldl_digitStep_eq_ofDigitChars,
      Nat.toDecimal_eq_toDigits, Nat.ofDigitChars_ten_toDigits]

/-- Stripping `'-'` and `'.'` from a formatted `DecimalOperand` and parsing with `Nat.ofDecimal?`
always recovers the exact integer mantissa `o.mantissa` (`main.tex:173, 231`). -/
theorem ofDecimal?_stripDecimal_formatDecimal (o : DecimalOperand) :
    Nat.ofDecimal? (stripDecimalDigits o.formatDecimal) = some o.mantissa := by
  have hstrip : stripDecimalDigits o.formatDecimal =
      stripDecimalDigits (formatUnsignedDecimal o.mantissa o.scale) := by
    cases hneg : o.neg
    · rw [DecimalOperand.formatDecimal_of_neg_false hneg]
    · rw [DecimalOperand.formatDecimal_of_neg_true hneg, stripDecimalDigits_cons]
      simp
  rw [hstrip]
  by_cases hs : o.scale = 0
  · rw [hs, formatUnsignedDecimal_zero, stripDecimalDigits_toDecimal, Nat.ofDecimal?_toDecimal]
  · by_cases hlt : o.scale < (Nat.toDecimal o.mantissa).length
    · rw [formatUnsignedDecimal_of_lt hs hlt, stripDecimalDigits_append, stripDecimalDigits_cons]
      have hdot : ¬ ('.' ≠ '.' ∧ '.' ≠ '-') := by simp
      rw [ite_eq_right hdot, ← stripDecimalDigits_append, List.take_append_drop,
        stripDecimalDigits_toDecimal, Nat.ofDecimal?_toDecimal]
    · have hle : (Nat.toDecimal o.mantissa).length ≤ o.scale := Nat.le_of_not_lt hlt
      rw [formatUnsignedDecimal_of_le hs hle]
      have h0 : ('0' : Char) ≠ '.' ∧ ('0' : Char) ≠ '-' := by decide
      have hdot : ¬ ('.' ≠ '.' ∧ '.' ≠ '-') := by simp
      have hcons :
          stripDecimalDigits
            ('0' :: '.' :: List.replicate (o.scale - (Nat.toDecimal o.mantissa).length) '0' ++
              Nat.toDecimal o.mantissa) =
            List.replicate (o.scale - (Nat.toDecimal o.mantissa).length + 1) '0' ++
              Nat.toDecimal o.mantissa := by
        rw [List.cons_append, List.cons_append, stripDecimalDigits_cons, ite_eq_left h0,
          stripDecimalDigits_cons, ite_eq_right hdot, stripDecimalDigits_append,
          stripDecimalDigits_replicate_zero, stripDecimalDigits_toDecimal, List.replicate_succ,
          List.cons_append]
      rw [hcons, ofDecimal?_replicate_zero_append_toDecimal]

/-- Multiplying a positive integer `m` by `10` appends `'0'` to its decimal digit string. -/
theorem toDecimal_mul_ten {m : ℕ} (hm : 0 < m) :
    Nat.toDecimal (10 * m) = Nat.toDecimal m ++ ['0'] := by
  rw [Nat.toDecimal_eq_toDigits, Nat.toDecimal_eq_toDigits,
    Nat.toDigits_eq_ite (by decide : 1 < 10)]
  have hnotlt : ¬ 10 * m < 10 := by omega
  have hdiv : 10 * m / 10 = m := Nat.mul_div_right m (by decide : 0 < 10)
  have hmod : 10 * m % 10 = 0 := Nat.mul_mod_right 10 m
  simp [hnotlt, hdiv, hmod]

/-- When a decimal point is already present (`0 < o.scale`) and `0 < o.mantissa`, each Step 4
digit extension adds exactly 1 byte (character) to the formatted operand string (`main.tex:179`). -/
theorem length_formatDecimal_extendDigit_of_scale_pos {o : DecimalOperand}
    (hm : 0 < o.mantissa) (hs : 0 < o.scale) :
    (extendDigit o).formatDecimal.length = o.formatDecimal.length + 1 := by
  have hlen10 :
      (Nat.toDecimal (10 * o.mantissa)).length = (Nat.toDecimal o.mantissa).length + 1 := by
    rw [toDecimal_mul_ten hm, List.length_append, List.length_singleton]
  have huns : (formatUnsignedDecimal (10 * o.mantissa) (o.scale + 1)).length =
      (formatUnsignedDecimal o.mantissa o.scale).length + 1 := by
    have hsne : o.scale ≠ 0 := Nat.ne_of_gt hs
    have hs1ne : o.scale + 1 ≠ 0 := Nat.succ_ne_zero o.scale
    by_cases hlt : o.scale < (Nat.toDecimal o.mantissa).length
    · have hlt1 : o.scale + 1 < (Nat.toDecimal (10 * o.mantissa)).length := by omega
      rw [formatUnsignedDecimal_of_lt hsne hlt, formatUnsignedDecimal_of_lt hs1ne hlt1]
      simp only [List.length_append, List.length_cons, List.length_take, List.length_drop, hlen10]
      omega
    · have hle : (Nat.toDecimal o.mantissa).length ≤ o.scale := Nat.le_of_not_lt hlt
      have hle1 : (Nat.toDecimal (10 * o.mantissa)).length ≤ o.scale + 1 := by omega
      rw [formatUnsignedDecimal_of_le hsne hle, formatUnsignedDecimal_of_le hs1ne hle1]
      simp only [List.cons_append, List.length_cons, List.length_append, List.length_replicate,
        hlen10]
      omega
  cases hneg : o.neg
  · rw [DecimalOperand.formatDecimal_of_neg_false (by simp [hneg]),
      DecimalOperand.formatDecimal_of_neg_false hneg, extendDigit_mantissa, extendDigit_scale, huns]
  · rw [DecimalOperand.formatDecimal_of_neg_true (by simp [hneg]),
      DecimalOperand.formatDecimal_of_neg_true hneg, extendDigit_mantissa, extendDigit_scale,
      List.length_cons, List.length_cons, huns]

/-- When an integer operand (`o.scale = 0`, `0 < o.mantissa`) undergoes its first Step 4 decimal
extension, both `'.'` and `'0'` are appended, adding exactly 2 bytes (`main.tex:166, 179`). -/
theorem length_formatDecimal_extendDigit_of_scale_zero {o : DecimalOperand}
    (hm : 0 < o.mantissa) (hs : o.scale = 0) :
    (extendDigit o).formatDecimal.length = o.formatDecimal.length + 2 := by
  have hpos : 0 < (Nat.toDecimal o.mantissa).length :=
    List.length_pos_of_ne_nil (Nat.toDecimal_ne_nil o.mantissa)
  have hlen10 :
      (Nat.toDecimal (10 * o.mantissa)).length = (Nat.toDecimal o.mantissa).length + 1 := by
    rw [toDecimal_mul_ten hm, List.length_append, List.length_singleton]
  have hlt1 : 1 < (Nat.toDecimal (10 * o.mantissa)).length := by omega
  have huns : (formatUnsignedDecimal (10 * o.mantissa) 1).length =
      (formatUnsignedDecimal o.mantissa 0).length + 2 := by
    rw [formatUnsignedDecimal_of_lt (by decide) hlt1, formatUnsignedDecimal_zero]
    simp only [List.length_append, List.length_cons, List.length_take, List.length_drop, hlen10]
    omega
  cases hneg : o.neg
  · rw [DecimalOperand.formatDecimal_of_neg_false (by simp [hneg]),
      DecimalOperand.formatDecimal_of_neg_false hneg, extendDigit_mantissa, extendDigit_scale, hs,
      Nat.zero_add, huns]
  · rw [DecimalOperand.formatDecimal_of_neg_true (by simp [hneg]),
      DecimalOperand.formatDecimal_of_neg_true hneg, extendDigit_mantissa, extendDigit_scale, hs,
      Nat.zero_add, List.length_cons, List.length_cons, huns]

/-- Iterating Step 4 `k` times on a decimal operand (`0 < o.mantissa`, `0 < o.scale`) adds
exact byte overhead `k` (`main.tex:179`). -/
theorem length_formatDecimal_extendDigits {o : DecimalOperand}
    (hm : 0 < o.mantissa) (hs : 0 < o.scale) (k : ℕ) :
    (extendDigits k o).formatDecimal.length = o.formatDecimal.length + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [extendDigits_succ]
    have hm' : 0 < (extendDigits k o).mantissa := by
      rw [extendDigits_mantissa]
      exact Nat.mul_pos (pow_pos (by decide) k) hm
    have hs' : 0 < (extendDigits k o).scale := by
      rw [extendDigits_scale]
      omega
    rw [length_formatDecimal_extendDigit_of_scale_pos hm' hs', ih, Nat.add_assoc]

/-! ### Bitwise LSB Insertion, Extraction, and Sharp `2^n - 1` Bound -/

/-- Masking an integer with `lsbMask n = 2^n - 1` computes its remainder modulo `2^n`
(`main.tex:230-232`). -/
theorem and_lsbMask_eq_mod (O n : ℕ) : O &&& lsbMask n = O % 2 ^ n := by
  rw [lsbMask_eq_two_pow_sub_one]
  exact Nat.and_two_pow_sub_one_eq_mod O n

/-- The numeric value of `lsbExtractBits O n` is `O % 2^n` (`main.tex:230-232`). -/
theorem val_equivFin_lsbExtractBits_eq_mod (O n : ℕ) :
    (Cslib.BitString.equivFin n (lsbExtractBits O n) : ℕ) = O % 2 ^ n := by
  rw [val_equivFin_lsbExtractBits, and_lsbMask_eq_mod]

/-- Connection to `Cslib.BitString.lowBits`: the bit list extracted by `lsbExtractBits O n`
coincides with `Cslib.BitString.lowBits n (O % 2^n)`. -/
theorem ofFn_lsbExtractBits_eq_lowBits (O n : ℕ) :
    List.ofFn (lsbExtractBits O n) = Cslib.BitString.lowBits n (O % 2 ^ n) := by
  have hlt : O % 2 ^ n < 2 ^ n := Nat.mod_lt O (Nat.two_pow_pos n)
  have hfin :
      (⟨O % 2 ^ n, hlt⟩ : Fin (2 ^ n)) = Cslib.BitString.equivFin n (lsbExtractBits O n) := by
    apply Fin.ext
    exact (val_equivFin_lsbExtractBits_eq_mod O n).symm
  rw [Cslib.BitString.lowBits_eq_ofFn_equivFin_symm n ⟨O % 2 ^ n, hlt⟩, hfin,
    Equiv.symm_apply_apply]

/-- Bitwise characterization of `lsbInsert`: the lower `n` bits come from `s` and all bits at
positions `i ≥ n` are preserved unchanged from `O` (`main.tex:166-177`). -/
theorem testBit_lsbInsert (O n : ℕ) (s : Cslib.BitString n) (i : ℕ) :
    (lsbInsert O n s).testBit i = if h : i < n then s ⟨i, h⟩ else O.testBit i := by
  rw [lsbInsert_eq_div_mul_add, Nat.mul_comm]
  have hs : (Cslib.BitString.equivFin n s : ℕ) < 2 ^ n := (Cslib.BitString.equivFin n s).isLt
  rw [Nat.testBit_two_pow_mul_add _ hs]
  split_ifs with h
  · exact Cslib.BitString.testBit_equivFin s ⟨i, h⟩
  · rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel (Nat.le_of_not_lt h)]

/-- Equivalence between arithmetic `lsbInsert` and bitwise clear-and-OR masking
`(O - (O &&& lsbMask n)) ||| s` (`main.tex:177, 230-232`). -/
theorem lsbInsert_eq_bitwise (O n : ℕ) (s : Cslib.BitString n) :
    lsbInsert O n s =
      (O - (O &&& lsbMask n)) ||| (Cslib.BitString.equivFin n s : ℕ) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lsbInsert, Nat.testBit_or]
  have hclear : O - (O &&& lsbMask n) = 2 ^ n * (O / 2 ^ n) := by
    rw [and_lsbMask_eq_mod]
    have hdiv := Nat.div_add_mod O (2 ^ n)
    omega
  rw [hclear, Nat.testBit_two_pow_mul]
  by_cases h : i < n
  · have hfalse : decide (n ≤ i) = false := by
      simp [Nat.not_le.mpr h]
    rw [dite_eq_left h, hfalse, Bool.false_and, Bool.false_or]
    exact (Cslib.BitString.testBit_equivFin s ⟨i, h⟩).symm
  · have hge : n ≤ i := Nat.le_of_not_lt h
    have htrue : decide (n ≤ i) = true := by simp [hge]
    have hs0 : (Cslib.BitString.equivFin n s : ℕ).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (Cslib.BitString.equivFin n s).isLt
        (Nat.pow_le_pow_right (by decide) hge))
    rw [dite_eq_right h, htrue, Bool.true_and, hs0, Bool.or_false, Nat.testBit_div_two_pow,
      Nat.sub_add_cancel hge]

/-- Maximum perturbation bound (`main.tex:168`): inserting `n` bits into the least-significant
positions of `O` changes `O` by at most `2^n - 1`. -/
theorem lsbInsert_dist_le (O n : ℕ) (s : Cslib.BitString n) :
    Nat.dist (lsbInsert O n s) O ≤ 2 ^ n - 1 := by
  rw [lsbInsert_eq_div_mul_add]
  have hdiv : (O / 2 ^ n) * 2 ^ n + O % 2 ^ n = O := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod O (2 ^ n)
  have hmod : O % 2 ^ n < 2 ^ n := Nat.mod_lt O (Nat.two_pow_pos n)
  have hs : (Cslib.BitString.equivFin n s : ℕ) < 2 ^ n := (Cslib.BitString.equivFin n s).isLt
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [Nat.dist]
  omega

/-- Signed-integer form of the maximum perturbation bound `|O_S - O| ≤ 2^n - 1` (`main.tex:168`). -/
theorem abs_sub_lsbInsert_le (O n : ℕ) (s : Cslib.BitString n) :
    |(lsbInsert O n s : ℤ) - (O : ℤ)| ≤ (2 ^ n - 1 : ℤ) := by
  have hdist := lsbInsert_dist_le O n s
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hpow : (2 : ℤ) ^ n = ((2 ^ n : ℕ) : ℤ) := by norm_cast
  rw [Nat.dist] at hdist
  rw [hpow, abs_le]
  omega

/-- Sharpness of the `2^n - 1` bound (`main.tex:168`): inserting the all-ones `n`-bit string into
`2^n` achieves distance `2^n - 1` exactly. -/
theorem lsbInsert_dist_sharp (n : ℕ) :
    Nat.dist (lsbInsert (2 ^ n) n (fun _ ↦ true)) (2 ^ n) = 2 ^ n - 1 := by
  have hall : (Cslib.BitString.equivFin n (fun _ ↦ true) : ℕ) = 2 ^ n - 1 := by
    have hofFn : List.ofFn (fun _ : Fin n ↦ true) = List.replicate n true := by
      apply List.ext_getElem <;> simp
    have hlsb := Cslib.BitString.lsbValue_ofFn (fun _ : Fin n ↦ true)
    rw [hofFn] at hlsb
    have hrep := Cslib.BitString.lsbValue_replicate_true n
    omega
  rw [lsbInsert_eq_div_mul_add, Nat.div_self (Nat.two_pow_pos n), Nat.one_mul, hall, Nat.dist]
  omega

/-- Step 2 exact-match criterion (`main.tex:175`): `lsbInsert O n s = O` holds if and only if
the `n` least-significant bits of `O` already equal `s`. -/
theorem lsbInsert_eq_self_iff (O n : ℕ) (s : Cslib.BitString n) :
    lsbInsert O n s = O ↔ lsbExtractBits O n = s := by
  constructor
  · intro h
    apply (Cslib.BitString.equivFin n).injective
    apply Fin.ext
    rw [val_equivFin_lsbExtractBits_eq_mod]
    rw [lsbInsert_eq_div_mul_add] at h
    have hdiv : (O / 2 ^ n) * 2 ^ n + O % 2 ^ n = O := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod O (2 ^ n)
    omega
  · intro h
    subst h
    rw [lsbInsert_eq_div_mul_add, val_equivFin_lsbExtractBits_eq_mod, Nat.mul_comm]
    exact Nat.div_add_mod O (2 ^ n)

/-- Single-integer round-trip correctness of Bit Extraction after Bit Insertion
(`main.tex:227-233`): extracting the `n` LSBs from `lsbInsert O n s` always recovers `s`. -/
theorem lsbExtractBits_lsbInsert (O n : ℕ) (s : Cslib.BitString n) :
    lsbExtractBits (lsbInsert O n s) n = s := by
  apply (Cslib.BitString.equivFin n).injective
  apply Fin.ext
  rw [val_equivFin_lsbExtractBits_eq_mod, lsbInsert_eq_div_mul_add, Nat.mul_comm,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (Cslib.BitString.equivFin n s).isLt]

/-! ### Exact `1 / 2^n` Zero-Modification Probability (`main.tex:175`) -/

/-- Exact `1 / 2^n` no-change probability (`main.tex:175`) under a uniform `n`-bit payload
`Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString n)`. -/
theorem prob_no_change_eq (O n : ℕ) :
    (Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString n)).toOuterMeasure
      {s | lsbInsert O n s = O} = ((2 ^ n : ℕ) : ENNReal)⁻¹ := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
  have hfilter :
      (Finset.univ.filter fun s : Cslib.BitString n ↦ s ∈ {s | lsbInsert O n s = O}) =
        {lsbExtractBits O n} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_singleton, lsbInsert_eq_self_iff]
    exact eq_comm
  rw [hfilter, Finset.card_singleton, Nat.cast_one, one_mul, Cslib.BitString.card]

/-- Real-valued `1 / 2^n` no-change probability (`main.tex:175`). -/
theorem prob_no_change_toReal (O n : ℕ) :
    ((Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString n)).toOuterMeasure
      {s | lsbInsert O n s = O}).toReal = 1 / (2 : ℝ) ^ n := by
  rw [prob_no_change_eq, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat,
    one_div]

/-- Exact `1 / 2^n` no-change probability phrased via `Cslib.BitString.uniformList n` over
uniform `n`-bit boolean lists (`main.tex:175`). -/
theorem prob_no_change_uniformList (O n : ℕ) :
    ((Cslib.BitString.uniformList n).toOuterMeasure
      {w | w.length = n ∧ lsbInsert O n (bitsOfList n w) = O}).toReal = 1 / (2 : ℝ) ^ n := by
  have hmap := Cslib.BitString.toOuterMeasure_map_uniformList_toReal
    (f := fun w ↦ w) n {w | w.length = n ∧ lsbInsert O n (bitsOfList n w) = O}
  have hid : (Cslib.BitString.uniformList n).map (fun w ↦ w) = Cslib.BitString.uniformList n :=
    PMF.map_id _
  rw [hid] at hmap
  rw [hmap]
  have hcard :
      (Finset.univ.filter fun r : Fin n → Bool ↦
        List.ofFn r ∈ {w | w.length = n ∧ lsbInsert O n (bitsOfList n w) = O}).card = 1 := by
    have heq :
        (Finset.univ.filter fun r : Fin n → Bool ↦
          List.ofFn r ∈ {w | w.length = n ∧ lsbInsert O n (bitsOfList n w) = O}) =
          {lsbExtractBits O n} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        List.length_ofFn, bitsOfList_ofFn, lsbInsert_eq_self_iff, Finset.mem_singleton]
      exact eq_comm
    rw [heq, Finset.card_singleton]
  congr 1
  norm_cast
  convert hcard

/-! ### Termination, Minimality, Imperceptibility, and Stream Recovery (`main.tex:170-184`) -/

/-- Sufficient tolerance criterion: whenever `(2^n - 1) ≤ p * (10^k * O)`, `k` decimal
extensions satisfy `withinTolerance`. -/
theorem withinTolerance_of_bound {O n k : ℕ} {s : Cslib.BitString n} {p : ℚ}
    (hbound : ((2 ^ n - 1 : ℕ) : ℚ) ≤ p * ((10 ^ k * O : ℕ) : ℚ)) :
    withinTolerance (10 ^ k * O) n s p := by
  rw [withinTolerance_iff]
  have hdist :
      (Nat.dist (lsbInsert (10 ^ k * O) n s) (10 ^ k * O) : ℚ) ≤ ((2 ^ n - 1 : ℕ) : ℚ) :=
    Nat.cast_le.mpr (lsbInsert_dist_le (10 ^ k * O) n s)
  exact le_trans hdist hbound

/-- Explicit fuel sufficiency: for every positive mantissa `O > 0` and positive fractional
tolerance `p > 0`, `embedFuel n p` decimal extensions satisfy `withinTolerance`
(`main.tex:177-179`). -/
theorem withinTolerance_embedFuel {O : ℕ} (hO : 0 < O) (n : ℕ) (s : Cslib.BitString n)
    {p : ℚ} (hp : 0 < p) :
    withinTolerance (10 ^ embedFuel n p * O) n s p := by
  apply withinTolerance_of_bound
  have hlog : 2 ^ n * p.den < 10 ^ embedFuel n p := by
    rw [embedFuel_eq]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 10) (2 ^ n * p.den)
  have hden_pos : (0 : ℚ) < (p.den : ℚ) := Nat.cast_pos.mpr p.pos
  have hnum_ge : (1 : ℚ) ≤ (p.num : ℚ) := by
    have hnum_pos : (0 : ℤ) < p.num := Rat.num_pos.mpr hp
    exact_mod_cast (Int.add_one_le_iff.mpr hnum_pos)
  have hp_ge : (1 : ℚ) / (p.den : ℚ) ≤ p :=
    calc (1 : ℚ) / (p.den : ℚ)
      _ ≤ (p.num : ℚ) / (p.den : ℚ) := div_le_div_of_nonneg_right hnum_ge (le_of_lt hden_pos)
      _ = p := Rat.num_div_den p
  have hO_ge : (1 : ℚ) ≤ (O : ℚ) := by exact_mod_cast hO
  have hpow_ge : ((2 ^ n : ℕ) : ℚ) * (p.den : ℚ) ≤ (10 ^ embedFuel n p : ℚ) := by
    have hle : 2 ^ n * p.den ≤ 10 ^ embedFuel n p := le_of_lt hlog
    exact_mod_cast hle
  have hsub : ((2 ^ n - 1 : ℕ) : ℚ) ≤ ((2 ^ n : ℕ) : ℚ) :=
    Nat.cast_le.mpr (Nat.sub_le (2 ^ n) 1)
  have hstep1 : ((2 ^ n : ℕ) : ℚ) ≤ (1 / (p.den : ℚ)) * (10 ^ embedFuel n p : ℚ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hden_pos]
    exact hpow_ge
  have hstep2 : (1 / (p.den : ℚ)) * (10 ^ embedFuel n p : ℚ) ≤ p * (10 ^ embedFuel n p : ℚ) :=
    mul_le_mul_of_nonneg_right hp_ge (by positivity)
  have hstep3 : p * (10 ^ embedFuel n p : ℚ) ≤ p * ((10 ^ embedFuel n p * O : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hmul : (10 : ℚ) ^ embedFuel n p ≤ (10 : ℚ) ^ embedFuel n p * (O : ℚ) :=
      le_mul_of_one_le_right (by positivity) hO_ge
    exact mul_le_mul_of_nonneg_left hmul (le_of_lt hp)
  exact le_trans hsub (le_trans hstep1 (le_trans hstep2 hstep3))

/-- Termination theorem (`main.tex:177-179`): for every `O > 0` and `p > 0`, the minimal step
count `minExtSteps O n s p` satisfies `withinTolerance`. -/
theorem minExtSteps_spec {O : ℕ} (hO : 0 < O) (n : ℕ) (s : Cslib.BitString n)
    {p : ℚ} (hp : 0 < p) :
    withinTolerance (10 ^ minExtSteps O n s p * O) n s p :=
  minExtSteps_spec_of_fuel (withinTolerance_embedFuel hO n s hp)

/-- Step 2 zero-extension theorem (`main.tex:175`): whenever the `n` LSBs of `O` already match
`s` and `0 ≤ p`, `minExtSteps O n s p = 0`. -/
theorem minExtSteps_eq_zero_of_match {O n : ℕ} {s : Cslib.BitString n} {p : ℚ}
    (hp : 0 ≤ p) (hmatch : lsbExtractBits O n = s) :
    minExtSteps O n s p = 0 := by
  have h0 : withinTolerance (10 ^ 0 * O) n s p := by
    rw [pow_zero, Nat.one_mul, withinTolerance_iff,
      (lsbInsert_eq_self_iff O n s).mpr hmatch, Nat.dist_self, Nat.cast_zero]
    exact mul_nonneg hp (Nat.cast_nonneg O)
  exact Nat.eq_zero_of_le_zero (minExtSteps_le_of_withinTolerance h0)

/-- Upper bound on the byte-overhead extension count (`main.tex:179`): if
`(2^n - 1) ≤ p * 10^k * O`, then `minExtSteps O n s p ≤ k`. -/
theorem minExtSteps_upper_bound {O n k : ℕ} {s : Cslib.BitString n} {p : ℚ}
    (hbound : ((2 ^ n - 1 : ℕ) : ℚ) ≤ p * ((10 ^ k * O : ℕ) : ℚ)) :
    minExtSteps O n s p ≤ k :=
  minExtSteps_le_of_withinTolerance (withinTolerance_of_bound hbound)

private theorem abs_natCast_sub_eq_dist (a b : ℕ) : |(a : ℚ) - (b : ℚ)| = (Nat.dist a b : ℚ) := by
  rw [Nat.dist]
  by_cases hab : a ≤ b
  · rw [Nat.sub_eq_zero_of_le hab, Nat.zero_add,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hab)), neg_sub, Nat.cast_sub hab]
  · have hba : b ≤ a := le_of_not_ge hab
    rw [Nat.sub_eq_zero_of_le hba, Nat.add_zero,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hba)), Nat.cast_sub hba]

/-- Relative imperceptibility guarantee (`main.tex:177-181`): for every nonzero operand
(`0 < o.mantissa`) and positive tolerance `p > 0`, the embedded operand satisfies
`|v' - v| ≤ p * |v|` in `ℚ` (for both positive and negative operands). -/
theorem embedOperand_relError_le {o : DecimalOperand} (hm : 0 < o.mantissa)
    {p : ℚ} (hp : 0 < p) (n : ℕ) (s : Cslib.BitString n) :
    |(embedOperand o p n s).toRat - o.toRat| ≤ p * |o.toRat| := by
  set k := minExtSteps o.mantissa n s p
  have htol : (Nat.dist (lsbInsert (10 ^ k * o.mantissa) n s) (10 ^ k * o.mantissa) : ℚ) ≤
      p * ((10 ^ k * o.mantissa : ℕ) : ℚ) :=
    (withinTolerance_iff _ _ _ _).mp (minExtSteps_spec hm n s hp)
  have hext : o.toRat = (extendDigits k o).toRat := (extendDigits_toRat k o).symm
  rw [hext]
  have hden_pos : (0 : ℚ) < (10 : ℚ) ^ (o.scale + k) := by positivity
  have hdiff : |(embedOperand o p n s).toRat - (extendDigits k o).toRat| =
      (Nat.dist (lsbInsert (10 ^ k * o.mantissa) n s) (10 ^ k * o.mantissa) : ℚ) /
        (10 : ℚ) ^ (o.scale + k) := by
    rw [DecimalOperand.toRat_eq, DecimalOperand.toRat_eq, embedOperand_neg,
      embedOperand_mantissa, embedOperand_scale, extendDigits_neg, extendDigits_mantissa,
      extendDigits_scale, ← sub_div, abs_div, abs_of_pos hden_pos]
    congr 1
    cases o.neg
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact abs_natCast_sub_eq_dist (lsbInsert (10 ^ k * o.mantissa) n s) (10 ^ k * o.mantissa)
    · simp only [↓reduceIte, neg_sub_neg]
      rw [abs_sub_comm]
      exact abs_natCast_sub_eq_dist (lsbInsert (10 ^ k * o.mantissa) n s) (10 ^ k * o.mantissa)
  rw [hdiff, DecimalOperand.abs_toRat, extendDigits_mantissa, extendDigits_scale,
    mul_div_assoc']
  exact div_le_div_of_nonneg_right htol (le_of_lt hden_pos)

/-- Real-valued relative imperceptibility guarantee (`main.tex:177-181`):
`|v' - v| ≤ p * |v|` in `ℝ`. -/
theorem embedOperand_toReal_relError_le {o : DecimalOperand} (hm : 0 < o.mantissa)
    {p : ℚ} (hp : 0 < p) (n : ℕ) (s : Cslib.BitString n) :
    |(embedOperand o p n s).toReal - o.toReal| ≤ (p : ℝ) * |o.toReal| := by
  rw [DecimalOperand.toReal_eq_ratCast, DecimalOperand.toReal_eq_ratCast, ← Rat.cast_sub,
    ← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_mul]
  exact Rat.cast_le.mpr (embedOperand_relError_le hm hp n s)

/-- Zero-modification characterization for the full algorithm (`main.tex:175`): for `0 ≤ p`,
`embedOperand o p n s = o` holds if and only if `lsbExtract o n = s`. -/
theorem embedOperand_eq_self_iff {o : DecimalOperand} {p : ℚ} (hp : 0 ≤ p)
    (n : ℕ) (s : Cslib.BitString n) :
    embedOperand o p n s = o ↔ lsbExtract o n = s := by
  constructor
  · intro h
    have hscale : o.scale + minExtSteps o.mantissa n s p = o.scale := by
      have := congrArg DecimalOperand.scale h
      simpa [embedOperand_scale] using this
    have hk : minExtSteps o.mantissa n s p = 0 := by omega
    have hmant : lsbInsert (10 ^ minExtSteps o.mantissa n s p * o.mantissa) n s = o.mantissa := by
      have := congrArg DecimalOperand.mantissa h
      simpa [embedOperand_mantissa] using this
    rw [hk, pow_zero, Nat.one_mul] at hmant
    rw [lsbExtract_eq_bits]
    exact (lsbInsert_eq_self_iff o.mantissa n s).mp hmant
  · intro h
    rw [lsbExtract_eq_bits] at h
    have hk : minExtSteps o.mantissa n s p = 0 := minExtSteps_eq_zero_of_match hp h
    apply DecimalOperand.ext
    · simp
    · rw [embedOperand_mantissa, hk, pow_zero, Nat.one_mul]
      exact (lsbInsert_eq_self_iff o.mantissa n s).mpr h
    · rw [embedOperand_scale, hk, Nat.add_zero]

/-- Exact `1 / 2^n` probability that `embedOperand` leaves the cover operand completely
unchanged (0 bytes added, 0 visual change) (`main.tex:175`). -/
theorem prob_no_change_embedOperand_eq (o : DecimalOperand) {p : ℚ} (hp : 0 ≤ p) (n : ℕ) :
    (Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString n)).toOuterMeasure
      {s | embedOperand o p n s = o} = ((2 ^ n : ℕ) : ENNReal)⁻¹ := by
  have hset : {s | embedOperand o p n s = o} = {s | lsbInsert o.mantissa n s = o.mantissa} := by
    ext s
    simp [embedOperand_eq_self_iff hp, lsbInsert_eq_self_iff, lsbExtract_eq_bits]
  rw [hset, prob_no_change_eq]

/-- Exact single-operand round-trip correctness of Bit Extraction after Bit Embedding
(`main.tex:227-233`). -/
theorem lsbExtract_embedOperand (o : DecimalOperand) (p : ℚ) (n : ℕ) (s : Cslib.BitString n) :
    lsbExtract (embedOperand o p n s) n = s := by
  rw [lsbExtract_eq_bits, embedOperand_mantissa]
  exact lsbExtractBits_lsbInsert _ n s

/-- End-to-end string-level round-trip correctness (`main.tex:170-182, 227-233`): formatting the
stego operand to PDF decimal text, stripping `'-'` and `'.'`, parsing via `Nat.ofDecimal?`, and
extracting the `n` LSBs recovers `some s`. -/
theorem extractFromChars_formatDecimal_embedOperand (o : DecimalOperand) (p : ℚ) (n : ℕ)
    (s : Cslib.BitString n) :
    extractFromChars (embedOperand o p n s).formatDecimal n = some s := by
  rw [extractFromChars_eq_map, ofDecimal?_stripDecimal_formatDecimal, Option.map_some,
    ← lsbExtract_eq_bits, lsbExtract_embedOperand]

/-- Length preservation for multi-operand stream embedding. -/
theorem embedStream_length (items : List (DecimalOperand × EmbedParam)) (msg : List Bool) :
    (embedStream items msg).length = items.length := by
  induction items generalizing msg with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨o, param⟩
    simp [ih]

/-- Multi-operand PDF stream round-trip correctness (`main.tex:184, 227-233`): given only the
per-operand bit counts `n_i` (not the tolerances `p_i`), `extractStream` recovers the exact
embedded message bitstream whenever `msg.length = streamCapacityBits (items.map Prod.snd)`. -/
theorem extractStream_embedStream (items : List (DecimalOperand × EmbedParam)) (msg : List Bool)
    (hlen : msg.length = streamCapacityBits (items.map Prod.snd)) :
    extractStream (embedStream items msg) (items.map fun x ↦ x.2.bits) = msg := by
  induction items generalizing msg with
  | nil =>
    simp only [List.map_nil, streamCapacityBits_nil] at hlen
    simp [List.eq_nil_of_length_eq_zero hlen]
  | cons hd tl ih =>
    rcases hd with ⟨o, param⟩
    simp only [List.map_cons, streamCapacityBits_cons] at hlen ⊢
    rw [embedStream_cons, extractStream_cons, lsbExtract_embedOperand]
    have hle : param.bits ≤ msg.length := by omega
    rw [ofFn_bitsOfList hle]
    have hdrop : (msg.drop param.bits).length = streamCapacityBits (tl.map Prod.snd) := by
      rw [List.length_drop]
      omega
    rw [ih (msg.drop param.bits) hdrop, List.take_append_drop]

/-- Per-operand relative imperceptibility across an entire embedded PDF stream (`main.tex:184`):
every stego operand stays within its own operator's tolerance `param.tol`. -/
theorem embedStream_relError_le (items : List (DecimalOperand × EmbedParam)) (msg : List Bool)
    (hvalid : ∀ x ∈ items, 0 < x.1.mantissa ∧ 0 < x.2.tol)
    (i : ℕ) (hi : i < items.length) :
    |((embedStream items msg)[i]'(by rw [embedStream_length]; exact hi)).toRat -
        (items[i]'hi).1.toRat| ≤ (items[i]'hi).2.tol * |(items[i]'hi).1.toRat| := by
  induction items generalizing msg i with
  | nil => cases hi
  | cons hd tl ih =>
    rcases hd with ⟨o, param⟩
    cases i with
    | zero =>
      simp only [embedStream_cons, List.getElem_cons_zero]
      have h0 := hvalid (o, param) List.mem_cons_self
      exact embedOperand_relError_le h0.1 h0.2 param.bits (bitsOfList param.bits msg)
    | succ j =>
      simp only [embedStream_cons, List.getElem_cons_succ]
      have htl : ∀ x ∈ tl, 0 < x.1.mantissa ∧ 0 < x.2.tol :=
        fun x hx ↦ hvalid x (List.mem_cons_of_mem _ hx)
      exact ih (msg.drop param.bits) htl j (Nat.lt_of_succ_lt_succ hi)

/-! ### Related-Work Comparisons (`main.tex:112-118`) -/

/-- Wang et al. Method 2 (`main.tex:112`): appending two trailing zeros followed by a `k`-digit
decimal payload `payload < 10^k` alters `o.toRat` by strictly less than `1 / 10^(o.scale + 2)`. -/
theorem wang_method2_absError_lt (o : DecimalOperand) (k payload : ℕ) (hpay : payload < 10 ^ k) :
    let o' : DecimalOperand :=
      ⟨o.neg, 10 ^ (k + 2) * o.mantissa + payload, o.scale + (k + 2)⟩
    |o'.toRat - o.toRat| < 1 / (10 : ℚ) ^ (o.scale + 2) := by
  intro o'
  have hext : o.toRat = (extendDigits (k + 2) o).toRat := (extendDigits_toRat (k + 2) o).symm
  rw [hext, DecimalOperand.toRat_eq, DecimalOperand.toRat_eq, extendDigits_neg,
    extendDigits_mantissa, extendDigits_scale]
  have hden_pos : (0 : ℚ) < (10 : ℚ) ^ (o.scale + (k + 2)) := by positivity
  rw [← sub_div, abs_div, abs_of_pos hden_pos]
  have hnum :
      |(if o.neg = true then -((10 ^ (k + 2) * o.mantissa + payload : ℕ) : ℚ)
        else ((10 ^ (k + 2) * o.mantissa + payload : ℕ) : ℚ)) -
       (if o.neg = true then -((10 ^ (k + 2) * o.mantissa : ℕ) : ℚ)
        else ((10 ^ (k + 2) * o.mantissa : ℕ) : ℚ))| = (payload : ℚ) := by
    cases o.neg
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, add_sub_cancel_left]
      exact abs_of_nonneg (Nat.cast_nonneg payload)
    · simp only [↓reduceIte, Nat.cast_add, neg_add_rev]
      have hring : -(payload : ℚ) + -(↑(10 ^ (k + 2) * o.mantissa) : ℚ) -
          -(↑(10 ^ (k + 2) * o.mantissa) : ℚ) = -(payload : ℚ) := by ring
      rw [hring, abs_neg]
      exact abs_of_nonneg (Nat.cast_nonneg payload)
  rw [hnum]
  have hpow_split : (10 : ℚ) ^ (o.scale + (k + 2)) =
      (10 : ℚ) ^ k * (10 : ℚ) ^ (o.scale + 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow_split, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpayq : (payload : ℚ) < (10 : ℚ) ^ k := by exact_mod_cast hpay
  have hpos2 : (0 : ℚ) < (10 : ℚ) ^ (o.scale + 2) := by positivity
  nlinarith

/-- Sofian et al. integer LSB special case (`main.tex:117`): for an integer operand
(`o.scale = 0`) with `1 ≤ p * o.mantissa`, embedding `n = 1` bit performs `0` decimal extensions
(adding `0` bytes) and changes the value by at most `1`. -/
theorem sofian_integer_lsb_spec {o : DecimalOperand} (hs : o.scale = 0)
    {p : ℚ} (h1 : 1 ≤ p * (o.mantissa : ℚ)) (s : Cslib.BitString 1) :
    minExtSteps o.mantissa 1 s p = 0 ∧
      (embedOperand o p 1 s).scale = 0 ∧
      |(embedOperand o p 1 s).toRat - o.toRat| ≤ 1 := by
  have h0 : withinTolerance (10 ^ 0 * o.mantissa) 1 s p :=
    withinTolerance_of_bound (k := 0) (by simpa using h1)
  have hk : minExtSteps o.mantissa 1 s p = 0 :=
    Nat.eq_zero_of_le_zero (minExtSteps_le_of_withinTolerance h0)
  refine ⟨hk, ?_, ?_⟩
  · rw [embedOperand_scale, hs, hk]
  · rw [DecimalOperand.toRat_eq, DecimalOperand.toRat_eq, embedOperand_neg,
      embedOperand_mantissa, embedOperand_scale, hs, hk]
    simp only [pow_zero, Nat.one_mul, Nat.add_zero, div_one]
    have hdist : Nat.dist (lsbInsert o.mantissa 1 s) o.mantissa ≤ 1 := by
      simpa using lsbInsert_dist_le o.mantissa 1 s
    have hsub : |(lsbInsert o.mantissa 1 s : ℚ) - (o.mantissa : ℚ)| ≤ 1 := by
      rw [abs_natCast_sub_eq_dist]
      exact_mod_cast hdist
    cases o.neg
    · simpa using hsub
    · simp only [↓reduceIte, neg_sub_neg]
      rw [abs_sub_comm]
      exact hsub

/-! ### Worked Paper Examples and Non-Degenerate Joint Witnesses (`main.tex:117, 166`) -/

/-- Worked example from Section 3 (`main.tex:117`): embedding bit `1` into `TJ` integer operand
`98` at `15%` cutoff produces `99` with `0` extensions. -/
theorem example_sofian_98_to_99 :
    embedOperand ⟨false, 98, 0⟩ (15 / 100) 1 (fun _ ↦ true) = ⟨false, 99, 0⟩ := by
  have hk : minExtSteps 98 1 (fun _ ↦ true) (15 / 100) = 0 := by
    have h0 : withinTolerance (10 ^ 0 * 98) 1 (fun _ ↦ true) (15 / 100) :=
      withinTolerance_of_bound (k := 0) (by norm_num)
    exact Nat.eq_zero_of_le_zero (minExtSteps_le_of_withinTolerance h0)
  have hs1 : (Cslib.BitString.equivFin 1 (fun _ ↦ true) : ℕ) = 1 := by
    have h := Cslib.BitString.lsbValue_ofFn (fun _ : Fin 1 ↦ true)
    simpa [Cslib.BitString.lsbValue] using h.symm
  apply DecimalOperand.ext
  · simp
  · rw [embedOperand_mantissa, hk, pow_zero, Nat.one_mul, lsbInsert_eq_div_mul_add, hs1]
    norm_num
  · rw [embedOperand_scale, hk]

/-- Worked example from Section 4 (`main.tex:166`): embedding bit `1` into `98.0` at `1%` cutoff
produces `98.1` (`⟨false, 981, 1⟩`), with relative error `1 / 980 ≤ 1 / 100`. -/
theorem example_klemm_98_0_to_98_1 :
    embedOperand ⟨false, 980, 1⟩ (1 / 100) 1 (fun _ ↦ true) = ⟨false, 981, 1⟩ ∧
      extractFromChars (embedOperand ⟨false, 980, 1⟩ (1 / 100) 1 (fun _ ↦ true)).formatDecimal 1 =
        some (fun _ ↦ true) := by
  have hk : minExtSteps 980 1 (fun _ ↦ true) (1 / 100) = 0 := by
    have h0 : withinTolerance (10 ^ 0 * 980) 1 (fun _ ↦ true) (1 / 100) :=
      withinTolerance_of_bound (k := 0) (by norm_num)
    exact Nat.eq_zero_of_le_zero (minExtSteps_le_of_withinTolerance h0)
  have hs1 : (Cslib.BitString.equivFin 1 (fun _ ↦ true) : ℕ) = 1 := by
    have h := Cslib.BitString.lsbValue_ofFn (fun _ : Fin 1 ↦ true)
    simpa [Cslib.BitString.lsbValue] using h.symm
  have heq : embedOperand ⟨false, 980, 1⟩ (1 / 100) 1 (fun _ ↦ true) = ⟨false, 981, 1⟩ := by
    apply DecimalOperand.ext
    · simp
    · rw [embedOperand_mantissa, hk, pow_zero, Nat.one_mul, lsbInsert_eq_div_mul_add, hs1]
      norm_num
    · rw [embedOperand_scale, hk]
  exact ⟨heq, extractFromChars_formatDecimal_embedOperand _ _ _ _⟩

/-- Non-degenerate joint witness exercising Step 4 adaptive extension (`k = 2 > 0`) on a real
PDF `Tf` font-size operand `12` (`main.tex:82, 179`): embedding `3`-bit payload `111₂ = 7` at
`1%` cutoff triggers `2` extensions (`12 → 120 → 1200`), producing `12.07` (`⟨false, 1207, 2⟩`)
with relative error `7 / 1200 ≤ 1 / 100` and exact string-level recovery. -/
theorem witness_adaptive_extension_tf_12 :
    let o : DecimalOperand := ⟨false, 12, 0⟩
    let s : Cslib.BitString 3 := fun _ ↦ true
    minExtSteps 12 3 s (1 / 100) = 2 ∧
      embedOperand o (1 / 100) 3 s = ⟨false, 1207, 2⟩ ∧
      |(embedOperand o (1 / 100) 3 s).toRat - o.toRat| ≤ (1 / 100) * |o.toRat| ∧
      extractFromChars (embedOperand o (1 / 100) 3 s).formatDecimal 3 = some s := by
  intro o s
  have hs7 : (Cslib.BitString.equivFin 3 s : ℕ) = 7 := by
    have h := Cslib.BitString.lsbValue_ofFn s
    have hrep := Cslib.BitString.lsbValue_replicate_true 3
    have hofFn : List.ofFn s = List.replicate 3 true := by
      apply List.ext_getElem <;> simp [s]
    rw [hofFn] at h
    omega
  have hnot0 : ¬ withinTolerance (10 ^ 0 * 12) 3 s (1 / 100) := by
    rw [withinTolerance_iff, lsbInsert_eq_div_mul_add, hs7]
    norm_num [Nat.dist]
  have hnot1 : ¬ withinTolerance (10 ^ 1 * 12) 3 s (1 / 100) := by
    rw [withinTolerance_iff, lsbInsert_eq_div_mul_add, hs7]
    norm_num [Nat.dist]
  have hok2 : withinTolerance (10 ^ 2 * 12) 3 s (1 / 100) := by
    rw [withinTolerance_iff, lsbInsert_eq_div_mul_add, hs7]
    norm_num [Nat.dist]
  have hfuel : withinTolerance (10 ^ embedFuel 3 (1 / 100) * 12) 3 s (1 / 100) :=
    withinTolerance_embedFuel (by decide) 3 s (by norm_num)
  have hk : minExtSteps 12 3 s (1 / 100) = 2 := by
    apply minExtSteps_eq_of_minimal hfuel hok2
    intro j hj
    interval_cases j
    · exact hnot0
    · exact hnot1
  have hemb : embedOperand o (1 / 100) 3 s = ⟨false, 1207, 2⟩ := by
    apply DecimalOperand.ext
    · simp [o]
    · rw [embedOperand_mantissa, hk, lsbInsert_eq_div_mul_add, hs7]
      norm_num [o]
    · rw [embedOperand_scale, hk]
  refine ⟨hk, hemb, embedOperand_relError_le (by decide) (by norm_num) 3 s,
    extractFromChars_formatDecimal_embedOperand o (1 / 100) 3 s⟩

/-! ### Formalized Source Discrepancies (`main.tex:173-181`) -/

/-- **Source Discrepancy 1 (Zero-operand non-termination, `main.tex:177-179`)**:
When `O = 0` (which occurs in valid PDF operands such as `0 0.5 0.5 rg`, `0.5 0 0.5 0.5 k`,
and `1000 0 d0`) and the `n`-bit payload `s` is nonzero, every Step 4 extension yields
`10^k * 0 = 0` and `|O_S - 0| = s > 0 = p * 0`, so the literal loop of Steps 3–4 never
terminates for any rational tolerance `p`. -/
theorem zero_operand_never_terminates (n : ℕ) (s : Cslib.BitString n)
    (hs : (Cslib.BitString.equivFin n s : ℕ) ≠ 0) (p : ℚ) (k : ℕ) :
    ¬ withinTolerance (10 ^ k * 0) n s p := by
  rw [withinTolerance_iff, Nat.mul_zero, lsbInsert_eq_div_mul_add, Nat.zero_div, Nat.zero_mul,
    Nat.zero_add, Nat.dist_zero_right, Nat.cast_zero, mul_zero, not_le]
  exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)

/-- **Source Discrepancy 2 (Decimal-point carry-overflow bug in literal Step 1/5,
`main.tex:173, 181`)**:
Tracking the number of digits *before* the decimal point fails when LSB insertion carries across
a power of `10`. For `v = 9.9` (`⟨false, 99, 1⟩`), `n = 3`, `s = 111₂ = 7`, and `p = 5%`:
- Step 3 accepts `O_S = 103` at `k = 0` (`|103 - 99| = 4 ≤ 4.95`).
- Returning the decimal point after the original `1` integer digit produces `1.03`, violating the
  `5%` cutoff with relative error `887 / 990 > 89%`.
- Tracking fractional digit count `scale + k` (`embedOperand`) produces `10.3`, satisfying the
  `5%` cutoff with relative error `4 / 99 ≤ 5%`. -/
theorem step1_prefix_digit_tracking_fails :
    let o : DecimalOperand := ⟨false, 99, 1⟩
    let s : Cslib.BitString 3 := fun _ ↦ true
    let p : ℚ := 5 / 100
    withinTolerance o.mantissa 3 s p ∧
      embedOperandLiteralPrefix o p 3 s = ⟨false, 103, 2⟩ ∧
      p * |o.toRat| < |(embedOperandLiteralPrefix o p 3 s).toRat - o.toRat| ∧
      embedOperand o p 3 s = ⟨false, 103, 1⟩ ∧
      |(embedOperand o p 3 s).toRat - o.toRat| ≤ p * |o.toRat| := by
  intro o s p
  have hs7 : (Cslib.BitString.equivFin 3 s : ℕ) = 7 := by
    have h := Cslib.BitString.lsbValue_ofFn s
    have hrep := Cslib.BitString.lsbValue_replicate_true 3
    have hofFn : List.ofFn s = List.replicate 3 true := by
      apply List.ext_getElem <;> simp [s]
    rw [hofFn] at h
    omega
  have htol : withinTolerance o.mantissa 3 s p := by
    rw [withinTolerance_iff, lsbInsert_eq_div_mul_add, hs7]
    norm_num [o, p, Nat.dist]
  have hk : minExtSteps o.mantissa 3 s p = 0 := by
    have h0 : withinTolerance (10 ^ 0 * o.mantissa) 3 s p := by
      simpa using htol
    exact Nat.eq_zero_of_le_zero (minExtSteps_le_of_withinTolerance h0)
  have hlen99 : (Nat.toDecimal 99).length = 2 := by decide
  have hlen103 : (Nat.toDecimal 103).length = 3 := by decide
  have hlit : embedOperandLiteralPrefix o p 3 s = ⟨false, 103, 2⟩ := by
    rw [embedOperandLiteralPrefix_eq]
    simp only [o, hk, pow_zero, Nat.one_mul, lsbInsert_eq_div_mul_add, hs7]
    have h103 : 99 / 2 ^ 3 * 2 ^ 3 + 7 = 103 := by norm_num
    rw [h103, hlen99, hlen103]
  have hrep : embedOperand o p 3 s = ⟨false, 103, 1⟩ := by
    apply DecimalOperand.ext
    · simp [o]
    · rw [embedOperand_mantissa, hk, pow_zero, Nat.one_mul, lsbInsert_eq_div_mul_add, hs7]
      norm_num [o]
    · rw [embedOperand_scale, hk]
  refine ⟨htol, hlit, ?_, hrep, embedOperand_relError_le (by decide) (by norm_num) 3 s⟩
  rw [hlit, DecimalOperand.abs_toRat, DecimalOperand.toRat_eq, DecimalOperand.toRat_eq]
  norm_num [o, p]

/-- **Source Discrepancy 3 (Negative-operand sign guard, `main.tex:177`)**:
The literal Step 3 inequality `|O_S - O| ≤ p * O` has no solution whenever `O < 0` and `p > 0`
(e.g. negative operands in `cm`, `Tm`, `TJ`, `d1`), because `p * O < 0 ≤ |O_S - O|`.
Applying tolerance to magnitude `|O|` repairs negative operands uniformly
(see `embedOperand_relError_le`). -/
theorem negative_signed_tolerance_unsatisfiable {O O_S : ℤ} (hO : O < 0)
    {p : ℚ} (hp : 0 < p) :
    ¬ (|(O_S : ℚ) - (O : ℚ)| ≤ p * (O : ℚ)) := by
  have hneg : p * (O : ℚ) < 0 := mul_neg_of_pos_of_neg hp (Int.cast_lt_zero.mpr hO)
  have hnonneg : (0 : ℚ) ≤ |(O_S : ℚ) - (O : ℚ)| := abs_nonneg _
  linarith

end

end Papers.arxiv_2405_00865
