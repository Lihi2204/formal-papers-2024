module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver O'Brien, Christoph Sünderhauf,
   "Quantum state preparation via piecewise QSVT", arXiv:2409.07332,
   https://arxiv.org/abs/2409.07332, DOI: https://doi.org/10.22331/q-2025-07-03-1786. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise QSVT: Dyadic Partitions, Piecewise Polynomials, and Target States

Core definitions for the formalization of O'Brien and Sünderhauf,
"Quantum state preparation via piecewise QSVT" (`arXiv:2409.07332`), Section 2
(`section:piecewise_qsvt`, lines 137–156).

## Main definitions

* `Papers.arxiv_2409_07332.bitsToNat` / `natToBits` / `bitsToNatEquiv`:
  little-endian correspondence between `n`-qubit computational basis bitstrings `Fin n → Bool`
  and integers in `Fin (2 ^ n)`.
* `Papers.arxiv_2409_07332.DyadicSegment`:
  a dyadic segment `[a * 2^l, (a + 1) * 2^l)` capturing Conditions (2) and (3) of Section 2.
* `Papers.arxiv_2409_07332.DyadicPartition`:
  a partition of `{0, ..., 2^n - 1}` into `S` dyadic segments, with segment lookup `segOf`,
  maximum log-length `maxLogLen`, and linear sample point `samplePoint`.
* `Papers.arxiv_2409_07332.PiecewisePoly`:
  a `DyadicPartition n` paired with bounded degree-`≤ d` polynomials satisfying Condition (1).
* `Papers.arxiv_2409_07332.desiredState` and `uniformSuperposition`:
  the unnormalized target state of Eq. (1) (`eq:desired_state`) and the uniform superposition
  on `Cslib.Quantum.Qubits n`.
-/

public section

namespace Papers.arxiv_2409_07332

open Cslib.Quantum

/-! ### Little-endian bitstring encoding -/

/-- Interpret an `n`-bit string `x : Fin n → Bool` as a natural number in little-endian order:
`∑ i, (if x i then 2^i else 0)`. -/
public def bitsToNat {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ (i : ℕ) else 0

/-- Extract the lowest `n` bits of a natural number `k` in little-endian order. -/
public def natToBits (n k : ℕ) : Fin n → Bool :=
  fun i ↦ k.testBit i

@[simp]
public theorem bitsToNat_zero (n : ℕ) : bitsToNat (fun _ : Fin n ↦ false) = 0 := by
  simp [bitsToNat]

private theorem bitsToNat_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    bitsToNat x = (if x 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin n ↦ x i.succ) := by
  unfold bitsToNat
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : x i.succ = true <;> simp [hx, pow_succ']

/-- Every `n`-bit string encodes a natural number strictly smaller than `2 ^ n`. -/
public theorem bitsToNat_lt {n : ℕ} (x : Fin n → Bool) : bitsToNat x < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih =>
    rw [bitsToNat_succ]
    have h1 := ih (fun i : Fin n ↦ x i.succ)
    rw [pow_succ']
    cases x 0 <;> simp <;> omega

/-- Bit `i` of `bitsToNat x` equals `x i` for all `i : Fin n`. -/
public theorem testBit_bitsToNat {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (bitsToNat x).testBit i = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [bitsToNat_succ]
    cases i using Fin.cases with
    | zero =>
      cases hx : x 0 <;> simp [Nat.testBit_zero]
    | succ j =>
      have hdiv : ((if x 0 then 1 else 0) + 2 * bitsToNat (fun k : Fin n ↦ x k.succ)) / 2 =
          bitsToNat (fun k : Fin n ↦ x k.succ) := by
        cases x 0 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
      rw [Fin.val_succ, Nat.testBit_succ, hdiv]
      exact ih (fun k : Fin n ↦ x k.succ) j

/-- Round-trip: `natToBits n (bitsToNat x) = x`. -/
@[simp]
public theorem natToBits_bitsToNat {n : ℕ} (x : Fin n → Bool) :
    natToBits n (bitsToNat x) = x := by
  funext i
  exact testBit_bitsToNat x i

/-- Round-trip: `bitsToNat (natToBits n k) = k` for all `k < 2 ^ n`. -/
public theorem bitsToNat_natToBits {n k : ℕ} (hk : k < 2 ^ n) :
    bitsToNat (natToBits n k) = k := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hk
    simp [bitsToNat, hk]
  | succ n ih =>
    rw [bitsToNat_succ]
    have hdiv : k / 2 < 2 ^ n := by
      rw [pow_succ'] at hk
      omega
    have htail : (fun i : Fin n ↦ natToBits (n + 1) k i.succ) = natToBits n (k / 2) := by
      funext i
      simp [natToBits, Nat.testBit_succ]
    rw [htail, ih hdiv]
    simp only [natToBits, Fin.val_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · rw [h0]
      simp only [Nat.zero_ne_one, decide_false, Bool.false_eq_true, ite_false, zero_add]
      omega
    · rw [h1]
      simp only [decide_true, ite_true]
      omega

/-- Equivalence between `n`-qubit computational basis states `Fin n → Bool` and `Fin (2 ^ n)`. -/
public def bitsToNatEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun x := ⟨bitsToNat x, bitsToNat_lt x⟩
  invFun k := natToBits n k.val
  left_inv := natToBits_bitsToNat
  right_inv k := Fin.ext (bitsToNat_natToBits k.isLt)

@[simp]
public theorem bitsToNatEquiv_apply_val {n : ℕ} (x : Fin n → Bool) :
    (bitsToNatEquiv n x).val = bitsToNat x := by
  rfl

@[simp]
public theorem bitsToNatEquiv_symm_apply {n : ℕ} (k : Fin (2 ^ n)) :
    (bitsToNatEquiv n).symm k = natToBits n k.val := by
  rfl

/-- `bitsToNat x = 0` iff `x` is the all-false bitstring. -/
public theorem bitsToNat_eq_zero_iff {n : ℕ} (x : Fin n → Bool) :
    bitsToNat x = 0 ↔ x = fun _ ↦ false := by
  constructor
  · intro h
    funext i
    rw [← testBit_bitsToNat x i, h]
    simp
  · rintro rfl
    exact bitsToNat_zero n

/-- Reduction modulo `2 ^ l` depends only on the lowest `l` bits. -/
public theorem bitsToNat_mod_two_pow {n : ℕ} (x : Fin n → Bool) (l : ℕ) :
    bitsToNat x % 2 ^ l = ∑ i : Fin n, if (i : ℕ) < l ∧ x i then 2 ^ (i : ℕ) else 0 := by
  induction l with
  | zero =>
    simp [Nat.mod_one]
  | succ l ih =>
    have h_eq : bitsToNat x % 2 ^ (l + 1) =
        bitsToNat x % 2 ^ l + (if (bitsToNat x).testBit l then 2 ^ l else 0) := by
      have htb : (bitsToNat x).testBit l = decide (bitsToNat x / 2 ^ l % 2 = 1) := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdivmod : bitsToNat x % 2 ^ (l + 1) =
          bitsToNat x % 2 ^ l + 2 ^ l * ((bitsToNat x / 2 ^ l) % 2) := by
        have hdm1 := Nat.div_add_mod (bitsToNat x) (2 ^ l)
        have hdm2 := Nat.div_add_mod (bitsToNat x / 2 ^ l) 2
        have hdiv_pow : bitsToNat x / 2 ^ (l + 1) = (bitsToNat x / 2 ^ l) / 2 := by
          rw [pow_succ, Nat.div_div_eq_div_mul]
        have hdm3 := Nat.div_add_mod (bitsToNat x) (2 ^ (l + 1))
        have hpow : 2 ^ (l + 1) = 2 ^ l * 2 := pow_succ 2 l
        have hmul : 2 ^ (l + 1) * (bitsToNat x / 2 ^ (l + 1)) +
            2 ^ l * (bitsToNat x / 2 ^ l % 2) = 2 ^ l * (bitsToNat x / 2 ^ l) := by
          calc 2 ^ (l + 1) * (bitsToNat x / 2 ^ (l + 1)) + 2 ^ l * (bitsToNat x / 2 ^ l % 2)
              = 2 ^ l * (2 * (bitsToNat x / 2 ^ l / 2) + bitsToNat x / 2 ^ l % 2) := by
                rw [hdiv_pow, hpow]; ring
            _ = 2 ^ l * (bitsToNat x / 2 ^ l) := by rw [hdm2]
        omega
      rw [hdivmod, htb]
      rcases Nat.mod_two_eq_zero_or_one (bitsToNat x / 2 ^ l) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [h_eq, ih]
    by_cases hln : l < n
    · let il : Fin n := ⟨l, hln⟩
      have htb_il : (bitsToNat x).testBit l = x il := testBit_bitsToNat x il
      rw [htb_il]
      have hsplit :
          (∑ i : Fin n, if (i : ℕ) < l + 1 ∧ x i then 2 ^ (i : ℕ) else 0) =
            (∑ i : Fin n, if (i : ℕ) < l ∧ x i then 2 ^ (i : ℕ) else 0) +
              (if x il then 2 ^ l else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ il)]
        rw [← Finset.add_sum_erase _
          (fun i : Fin n ↦ if (i : ℕ) < l ∧ x i then 2 ^ (i : ℕ) else 0) (Finset.mem_univ il)]
        have h1 : (if (il : ℕ) < l + 1 ∧ x il then 2 ^ (il : ℕ) else 0) =
            if x il then 2 ^ l else 0 := by simp [il]
        have h2 : (if (il : ℕ) < l ∧ x il then 2 ^ (il : ℕ) else 0) = 0 := by simp [il]
        rw [h1, h2, zero_add, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : (i : ℕ) ≠ l := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hiff : (i : ℕ) < l + 1 ↔ (i : ℕ) < l := by omega
        simp [hiff]
      exact hsplit.symm
    · have hlt : bitsToNat x < 2 ^ l := lt_of_lt_of_le (bitsToNat_lt x)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      have htb0 : (bitsToNat x).testBit l = false := Nat.testBit_lt_two_pow hlt
      rw [htb0]
      simp only [Bool.false_eq_true, ite_false, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : (i : ℕ) < l := lt_of_lt_of_le i.isLt (by omega)
      have hi2 : (i : ℕ) < l + 1 := Nat.lt_succ_of_lt hi1
      simp [hi1, hi2]

/-- Two `n`-bit strings agree on bits `< l` iff their values are congruent modulo `2 ^ l`. -/
public theorem bitsToNat_mod_eq_iff {n : ℕ} (x y : Fin n → Bool) (l : ℕ) :
    bitsToNat x % 2 ^ l = bitsToNat y % 2 ^ l ↔
      ∀ i : Fin n, (i : ℕ) < l → x i = y i := by
  constructor
  · intro h i hi
    have hx := Nat.testBit_mod_two_pow (bitsToNat x) l i
    have hy := Nat.testBit_mod_two_pow (bitsToNat y) l i
    rw [← testBit_bitsToNat x i, ← testBit_bitsToNat y i]
    have hx' : (bitsToNat x % 2 ^ l).testBit i = (bitsToNat x).testBit i := by
      rw [hx]; simp [hi]
    have hy' : (bitsToNat y % 2 ^ l).testBit i = (bitsToNat y).testBit i := by
      rw [hy]; simp [hi]
    rw [← hx', ← hy', h]
  · intro h
    rw [bitsToNat_mod_two_pow, bitsToNat_mod_two_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < l
    · simp [hi, h i hi]
    · simp [hi]

/-! ### Dyadic segments and partitions (Conditions (2) and (3)) -/

/-- A dyadic segment `[offset * 2^logLen, (offset + 1) * 2^logLen)` encoding Conditions (2)
and (3) of Section 2 (`section:piecewise_qsvt`, lines 152–153): its length `2^logLen` is a
power of two, and it starts at an integer multiple of its length. -/
@[ext]
public structure DyadicSegment where
  /-- Integer block index `a ∈ ℕ`. -/
  offset : ℕ
  /-- Exponent `l ∈ ℕ` giving length `L = 2^l`. -/
  logLen : ℕ

namespace DyadicSegment

/-- Length `L = 2^l` of the dyadic segment (Condition (2)). -/
public def length (s : DyadicSegment) : ℕ :=
  2 ^ s.logLen

/-- Left endpoint `a * 2^l` of the dyadic segment (Condition (3)). -/
public def start (s : DyadicSegment) : ℕ :=
  s.offset * 2 ^ s.logLen

/-- Exclusive right endpoint `(a + 1) * 2^l` of the dyadic segment. -/
public def stop (s : DyadicSegment) : ℕ :=
  (s.offset + 1) * 2 ^ s.logLen

/-- Membership `x ∈ [a * 2^l, (a + 1) * 2^l)`. -/
public def mem (s : DyadicSegment) (x : ℕ) : Prop :=
  s.start ≤ x ∧ x < s.stop

/-- Defining formula for `DyadicSegment.length`. -/
public theorem length_eq (s : DyadicSegment) : s.length = 2 ^ s.logLen := by rfl

/-- Defining formula for `DyadicSegment.start`. -/
public theorem start_eq (s : DyadicSegment) : s.start = s.offset * 2 ^ s.logLen := by rfl

/-- Defining formula for `DyadicSegment.stop`. -/
public theorem stop_eq (s : DyadicSegment) : s.stop = (s.offset + 1) * 2 ^ s.logLen := by rfl

/-- Membership characterization `s.mem x ↔ s.start ≤ x ∧ x < s.stop`. -/
public theorem mem_iff (s : DyadicSegment) (x : ℕ) : s.mem x ↔ s.start ≤ x ∧ x < s.stop := by
  rfl

public theorem length_pos (s : DyadicSegment) : 0 < s.length :=
  Nat.two_pow_pos s.logLen

public theorem start_lt_stop (s : DyadicSegment) : s.start < s.stop := by
  simp only [start, stop, add_mul, one_mul]
  exact Nat.lt_add_of_pos_right (Nat.two_pow_pos s.logLen)

public theorem stop_eq_start_add_length (s : DyadicSegment) :
    s.stop = s.start + s.length := by
  simp [start, stop, length, add_mul]

public theorem length_dvd_start (s : DyadicSegment) : s.length ∣ s.start :=
  ⟨s.offset, by simp [start, length, mul_comm]⟩

public theorem length_dvd_stop (s : DyadicSegment) : s.length ∣ s.stop :=
  ⟨s.offset + 1, by simp [stop, length, mul_comm]⟩

/-- Bit-ignoring characterization of dyadic segments: `x ∈ [a * 2^l, (a + 1) * 2^l)` iff
ignoring the lowest `l` bits of `x` yields `a`, i.e., `x / 2^l = a`. -/
public theorem mem_iff_div_eq (s : DyadicSegment) (x : ℕ) :
    s.mem x ↔ x / 2 ^ s.logLen = s.offset := by
  have hpos : 0 < 2 ^ s.logLen := Nat.two_pow_pos s.logLen
  simp only [mem, start, stop]
  constructor
  · rintro ⟨h1, h2⟩
    have hle : s.offset ≤ x / 2 ^ s.logLen :=
      (Nat.le_div_iff_mul_le hpos).mpr h1
    have hlt : x / 2 ^ s.logLen < s.offset + 1 :=
      (Nat.div_lt_iff_lt_mul hpos).mpr h2
    omega
  · intro h
    constructor
    · exact (Nat.le_div_iff_mul_le hpos).mp (le_of_eq h.symm)
    · exact (Nat.div_lt_iff_lt_mul hpos).mp (by omega)

/-- For `x` in segment `s`, `x % s.length = x - s.start`. -/
public theorem mod_length_eq_sub {s : DyadicSegment} {x : ℕ} (hx : s.mem x) :
    x % s.length = x - s.start := by
  have hdiv := (s.mem_iff_div_eq x).mp hx
  have hdm : 2 ^ s.logLen * (x / 2 ^ s.logLen) + x % 2 ^ s.logLen = x :=
    Nat.div_add_mod x (2 ^ s.logLen)
  rw [hdiv, mul_comm] at hdm
  simp only [length, start]
  omega

/-- Two dyadic segments are laminar: either disjoint, or one is contained in the other. -/
public theorem laminar (s t : DyadicSegment) :
    (∀ x, ¬(s.mem x ∧ t.mem x)) ∨
      (∀ x, s.mem x → t.mem x) ∨ (∀ x, t.mem x → s.mem x) := by
  by_cases hinter : ∃ x₀, s.mem x₀ ∧ t.mem x₀
  · rcases hinter with ⟨x₀, hs₀, ht₀⟩
    right
    rcases le_total s.logLen t.logLen with hle | hle
    · left
      intro x hx
      rw [mem_iff_div_eq] at hs₀ ht₀ hx ⊢
      have hpow : 2 ^ t.logLen = 2 ^ s.logLen * 2 ^ (t.logLen - s.logLen) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hpow, ← Nat.div_div_eq_div_mul, hx, ← hs₀, Nat.div_div_eq_div_mul, ← hpow, ht₀]
    · right
      intro x hx
      rw [mem_iff_div_eq] at hs₀ ht₀ hx ⊢
      have hpow : 2 ^ s.logLen = 2 ^ t.logLen * 2 ^ (s.logLen - t.logLen) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hpow, ← Nat.div_div_eq_div_mul, hx, ← ht₀, Nat.div_div_eq_div_mul, ← hpow, hs₀]
  · left
    intro x hx
    exact hinter ⟨x, hx⟩

/-- Inclusion of dyadic segments holds iff the first starts and ends inside the second. -/
public theorem subset_iff_bounds (s t : DyadicSegment) :
    (∀ x, s.mem x → t.mem x) ↔ t.start ≤ s.start ∧ s.stop ≤ t.stop := by
  constructor
  · intro h
    have hlt := s.start_lt_stop
    have h1 := h s.start ⟨le_rfl, hlt⟩
    have h2 := h (s.stop - 1) ⟨by omega, by omega⟩
    exact ⟨h1.1, by have := h2.2; omega⟩
  · rintro ⟨h1, h2⟩ x ⟨hx1, hx2⟩
    exact ⟨le_trans h1 hx1, lt_of_lt_of_le hx2 h2⟩

end DyadicSegment

/-- A partition of `{0, ..., 2^n - 1}` into `S` dyadic segments satisfying Conditions (2)
and (3) of Section 2 (`section:piecewise_qsvt`, lines 144–156). -/
@[ext]
public structure DyadicPartition (n : ℕ) where
  /-- Number of segments `S`. -/
  numSegments : ℕ
  /-- The `S` dyadic segments. -/
  seg : Fin numSegments → DyadicSegment
  /-- Every segment is contained in `[0, 2^n)`. -/
  stop_le : ∀ i, (seg i).stop ≤ 2 ^ n
  /-- Distinct segments are disjoint. -/
  pairwise_disjoint : ∀ i j, i ≠ j → ∀ x, ¬((seg i).mem x ∧ (seg j).mem x)
  /-- Every `x < 2^n` belongs to some segment. -/
  covers : ∀ x < 2 ^ n, ∃ i, (seg i).mem x

namespace DyadicPartition

/-- Every dyadic partition of `{0, ..., 2^n - 1}` has at least one segment. -/
public theorem numSegments_pos {n : ℕ} (P : DyadicPartition n) : 0 < P.numSegments := by
  rcases P.covers 0 (Nat.two_pow_pos n) with ⟨i, _⟩
  exact Nat.pos_of_ne_zero (Fin.pos i).ne'

/-- Unique segment index `s_x ∈ Fin S` containing `x : Fin (2 ^ n)`. -/
public noncomputable def segOf {n : ℕ} (P : DyadicPartition n) (x : Fin (2 ^ n)) :
    Fin P.numSegments :=
  (P.covers x.val x.isLt).choose

/-- `x` belongs to its assigned segment `P.seg (P.segOf x)`. -/
public theorem mem_segOf {n : ℕ} (P : DyadicPartition n) (x : Fin (2 ^ n)) :
    (P.seg (P.segOf x)).mem x.val :=
  (P.covers x.val x.isLt).choose_spec

/-- Uniqueness of the segment containing `x`. -/
public theorem segOf_eq_of_mem {n : ℕ} (P : DyadicPartition n) {x : Fin (2 ^ n)}
    {i : Fin P.numSegments} (h : (P.seg i).mem x.val) : P.segOf x = i := by
  by_contra hne
  exact P.pairwise_disjoint _ _ hne x.val ⟨P.mem_segOf x, h⟩

/-- Segment log-length `l_{s_x}` for basis element `x`. -/
public noncomputable def logLenOf {n : ℕ} (P : DyadicPartition n) (x : Fin (2 ^ n)) : ℕ :=
  (P.seg (P.segOf x)).logLen

/-- Maximum segment log-length `l_max = max_i l_i` across all segments. -/
public def maxLogLen {n : ℕ} (P : DyadicPartition n) : ℕ :=
  Finset.univ.sup (fun i : Fin P.numSegments ↦ (P.seg i).logLen)

/-- Every segment's log-length is bounded by `maxLogLen`. -/
public theorem logLen_le_maxLogLen {n : ℕ} (P : DyadicPartition n) (i : Fin P.numSegments) :
    (P.seg i).logLen ≤ P.maxLogLen :=
  Finset.le_sup (f := fun j : Fin P.numSegments ↦ (P.seg j).logLen) (Finset.mem_univ i)

/-- For every `x`, `l_{s_x} ≤ l_max`. -/
public theorem logLenOf_le_maxLogLen {n : ℕ} (P : DyadicPartition n) (x : Fin (2 ^ n)) :
    P.logLenOf x ≤ P.maxLogLen :=
  P.logLen_le_maxLogLen (P.segOf x)

/-- Every segment's log-length is at most `n`, hence `l_max ≤ n`. -/
public theorem maxLogLen_le {n : ℕ} (P : DyadicPartition n) : P.maxLogLen ≤ n := by
  unfold maxLogLen
  rw [Finset.sup_le_iff]
  intro i _
  have h1 : 2 ^ (P.seg i).logLen ≤ (P.seg i).stop := by
    rw [DyadicSegment.stop_eq_start_add_length, DyadicSegment.length]
    exact Nat.le_add_left _ _
  have h2 := le_trans h1 (P.stop_le i)
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2

/-- The linear diagonal block-encoding value `1 - 2 * (x mod 2^{l_{s_x}}) / 2^{l_{s_x}}`
from Section 2 (`eq:desired_state`, line 141) and Section 2.1 (line 162). -/
public noncomputable def samplePoint {n : ℕ} (P : DyadicPartition n) (x : Fin (2 ^ n)) : ℝ :=
  1 - 2 * ((x.val % 2 ^ P.logLenOf x : ℕ) : ℝ) / (2 ^ P.logLenOf x : ℝ)

/-- Evaluation formula for `samplePoint`. -/
public theorem samplePoint_eq {n : ℕ} (P : DyadicPartition n) (x : Fin (2 ^ n)) :
    P.samplePoint x = 1 - 2 * ((x.val % 2 ^ P.logLenOf x : ℕ) : ℝ) / (2 ^ P.logLenOf x : ℝ) := by
  rfl

/-- Each sample point lies in `(-1, 1]`. -/
public theorem samplePoint_mem_Ioc {n : ℕ} (P : DyadicPartition n) (x : Fin (2 ^ n)) :
    P.samplePoint x ∈ Set.Ioc (-1 : ℝ) 1 := by
  unfold samplePoint
  have hLpos : (0 : ℝ) < (2 ^ P.logLenOf x : ℝ) := by positivity
  have hmod_lt : ((x.val % 2 ^ P.logLenOf x : ℕ) : ℝ) < (2 ^ P.logLenOf x : ℝ) := by
    exact_mod_cast Nat.mod_lt x.val (Nat.two_pow_pos (P.logLenOf x))
  have hmod_nonneg : (0 : ℝ) ≤ ((x.val % 2 ^ P.logLenOf x : ℕ) : ℝ) := by positivity
  constructor
  · have hdiv : 2 * ((x.val % 2 ^ P.logLenOf x : ℕ) : ℝ) / (2 ^ P.logLenOf x : ℝ) < 2 := by
      rw [div_lt_iff₀ hLpos]
      linarith
    linarith
  · have hdiv : 0 ≤ 2 * ((x.val % 2 ^ P.logLenOf x : ℕ) : ℝ) / (2 ^ P.logLenOf x : ℝ) := by
      positivity
    linarith

/-- Each sample point lies in `[-1, 1]`. -/
public theorem samplePoint_mem_Icc {n : ℕ} (P : DyadicPartition n) (x : Fin (2 ^ n)) :
    P.samplePoint x ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioc_subset_Icc_self (P.samplePoint_mem_Ioc x)

/-- The trivial single-segment partition `[0, 2^n)` with `S = 1` and `l_max = n`. -/
public def single (n : ℕ) : DyadicPartition n where
  numSegments := 1
  seg := fun _ ↦ ⟨0, n⟩
  stop_le := fun _ ↦ by simp [DyadicSegment.stop]
  pairwise_disjoint := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
  covers := fun x hx ↦ ⟨0, by simp [DyadicSegment.mem, DyadicSegment.start, DyadicSegment.stop, hx]⟩

/-- Uniform partition of `[0, 2^n)` into `2^(n - l)` segments of equal length `2^l`. -/
public def uniform (n l : ℕ) (hl : l ≤ n) : DyadicPartition n where
  numSegments := 2 ^ (n - l)
  seg := fun i ↦ ⟨i.val, l⟩
  stop_le := fun i ↦ by
    simp only [DyadicSegment.stop]
    calc (i.val + 1) * 2 ^ l ≤ 2 ^ (n - l) * 2 ^ l := Nat.mul_le_mul_right _ i.isLt
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hl]
  pairwise_disjoint := fun i j hij x ⟨hi, hj⟩ ↦ by
    rw [DyadicSegment.mem_iff_div_eq] at hi hj
    exact hij (Fin.ext (hi.symm.trans hj))
  covers := fun x hx ↦ by
    have hdiv : x / 2 ^ l < 2 ^ (n - l) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l), ← pow_add, Nat.sub_add_cancel hl]
      exact hx
    exact ⟨⟨x / 2 ^ l, hdiv⟩, (DyadicSegment.mem_iff_div_eq _ _).mpr rfl⟩

/-- The dyadic cascade partition of `[0, 2^n)` into `n + 1` segments:
segment `0` is `[0, 1)` (length `2^0`), and segment `j + 1` (`0 ≤ j < n`) is `[2^j, 2^(j + 1))`
(length `2^j`), corresponding to the intervals `[2^{-i-1}, 2^{-i}]` and `[0, 2^{-n})` of
Section 3.1.1 (`section:sqrt`). -/
public def dyadicCascade (n : ℕ) : DyadicPartition n where
  numSegments := n + 1
  seg := fun i ↦
    if i.val = 0 then ⟨0, 0⟩ else ⟨1, i.val - 1⟩
  stop_le := fun i ↦ by
    by_cases h0 : i.val = 0
    · simp only [h0, ite_true, DyadicSegment.stop, zero_add, pow_zero, mul_one]
      exact Nat.one_le_two_pow
    · simp only [h0, ite_false, DyadicSegment.stop]
      have hle : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
      have h1 : (1 + 1) * 2 ^ (i.val - 1) = 2 ^ i.val := by
        have hpos : 1 ≤ i.val := Nat.pos_of_ne_zero h0
        calc (1 + 1) * 2 ^ (i.val - 1) = 2 ^ (i.val - 1 + 1) := by rw [pow_succ']
        _ = 2 ^ i.val := by rw [Nat.sub_add_cancel hpos]
      rw [h1]
      exact Nat.pow_le_pow_right (by norm_num) hle
  pairwise_disjoint := fun i j hij x ⟨hi, hj⟩ ↦ by
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact hij (Fin.ext (hi0.trans hj0.symm))
    · simp only [hi0, ite_true, DyadicSegment.mem, DyadicSegment.start, DyadicSegment.stop,
        zero_add, pow_zero, mul_one] at hi
      simp only [hj0, ite_false, DyadicSegment.mem, DyadicSegment.start, one_mul] at hj
      have hpos : 0 < 2 ^ (j.val - 1) := Nat.two_pow_pos _
      omega
    · simp only [hi0, ite_false, DyadicSegment.mem, DyadicSegment.start, one_mul] at hi
      simp only [hj0, ite_true, DyadicSegment.mem, DyadicSegment.start, DyadicSegment.stop,
        zero_add, pow_zero, mul_one] at hj
      have hpos : 0 < 2 ^ (i.val - 1) := Nat.two_pow_pos _
      omega
    · simp only [hi0, hj0, ite_false, DyadicSegment.mem, DyadicSegment.start,
        DyadicSegment.stop, one_mul] at hi hj
      have hi_lt : x < 2 ^ i.val := by
        have hpos : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
        have h2 : (1 + 1) * 2 ^ (i.val - 1) = 2 ^ i.val := by
          calc (1 + 1) * 2 ^ (i.val - 1) = 2 ^ (i.val - 1 + 1) := by rw [pow_succ']
          _ = 2 ^ i.val := by rw [Nat.sub_add_cancel hpos]
        omega
      have hj_lt : x < 2 ^ j.val := by
        have hpos : 1 ≤ j.val := Nat.pos_of_ne_zero hj0
        have h2 : (1 + 1) * 2 ^ (j.val - 1) = 2 ^ j.val := by
          calc (1 + 1) * 2 ^ (j.val - 1) = 2 ^ (j.val - 1 + 1) := by rw [pow_succ']
          _ = 2 ^ j.val := by rw [Nat.sub_add_cancel hpos]
        omega
      have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 2 ^ i.val ≤ 2 ^ (j.val - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have hle : 2 ^ j.val ≤ 2 ^ (i.val - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
  covers := fun x hx ↦ by
    by_cases hx0 : x = 0
    · refine ⟨⟨0, Nat.succ_pos n⟩, ?_⟩
      simp [hx0, DyadicSegment.mem, DyadicSegment.start, DyadicSegment.stop]
    · let k := Nat.log 2 x
      have hkn : k < n := by
        have h1 : 2 ^ k ≤ x := Nat.pow_log_le_self 2 hx0
        have h2 : 2 ^ k < 2 ^ n := lt_of_le_of_lt h1 hx
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
      refine ⟨⟨k + 1, Nat.succ_lt_succ hkn⟩, ?_⟩
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, DyadicSegment.mem,
        DyadicSegment.start, DyadicSegment.stop, one_mul]
      refine ⟨Nat.pow_log_le_self 2 hx0, ?_⟩
      have hlt : x < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
      calc x < 2 ^ (k + 1) := hlt
      _ = (1 + 1) * 2 ^ k := by rw [pow_succ']

end DyadicPartition

/-! ### Piecewise polynomials (Condition (1)) and target states (Eq. 1) -/

/-- A piecewise polynomial specification on `n` qubits: a dyadic partition `P` together with
degree-`≤ d` real polynomials `p_i` satisfying Condition (1) (`|p_i(t)| ≤ 1` for `t ∈ [-1, 1]`)
from Section 2 (`section:piecewise_qsvt`, lines 149–154). -/
@[ext]
public structure PiecewisePoly (n : ℕ) where
  /-- Underlying dyadic partition (Conditions (2) and (3)). -/
  partition : DyadicPartition n
  /-- Degree bound `d` shared across all segments. -/
  deg : ℕ
  /-- Polynomial `p_i` assigned to segment `i`. -/
  poly : Fin partition.numSegments → Polynomial ℝ
  /-- Each segment polynomial has degree at most `deg`. -/
  natDegree_le : ∀ i, (poly i).natDegree ≤ deg
  /-- Condition (1): `|p_i(t)| ≤ 1` on `[-1, 1]`. -/
  abs_eval_le_one : ∀ i, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |(poly i).eval t| ≤ 1

namespace PiecewisePoly

/-- Evaluate the piecewise polynomial at computational basis index `x : Fin (2 ^ n)`:
`p_{s_x}(1 - 2 * (x mod L_{s_x}) / L_{s_x})`. -/
public noncomputable def evalAt {n : ℕ} (F : PiecewisePoly n) (x : Fin (2 ^ n)) : ℝ :=
  (F.poly (F.partition.segOf x)).eval (F.partition.samplePoint x)

/-- Defining formula for `PiecewisePoly.evalAt`. -/
public theorem evalAt_eq {n : ℕ} (F : PiecewisePoly n) (x : Fin (2 ^ n)) :
    F.evalAt x = (F.poly (F.partition.segOf x)).eval (F.partition.samplePoint x) := by
  rfl

/-- Every piecewise amplitude lies in `[-1, 1]`. -/
public theorem abs_evalAt_le_one {n : ℕ} (F : PiecewisePoly n) (x : Fin (2 ^ n)) :
    |F.evalAt x| ≤ 1 :=
  F.abs_eval_le_one (F.partition.segOf x) (F.partition.samplePoint x)
    (F.partition.samplePoint_mem_Icc x)

end PiecewisePoly

/-- The `n`-qubit uniform superposition `N^{-1/2} ∑_x |x⟩` on `Cslib.Quantum.Qubits n`. -/
public noncomputable def uniformSuperposition (n : ℕ) : Qubits n :=
  ∑ x : Fin n → Bool, (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) • ket x

/-- Coordinate formula for the uniform superposition. -/
public theorem uniformSuperposition_apply (n : ℕ) (x : Fin n → Bool) :
    (uniformSuperposition n).ofLp x = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
  unfold uniformSuperposition
  simp [ket_apply]

/-- The uniform superposition is a unit vector (`‖uniformSuperposition n‖ = 1`). -/
public theorem norm_uniformSuperposition (n : ℕ) : ‖uniformSuperposition n‖ = 1 := by
  have hsq : ‖uniformSuperposition n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformSuperposition_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ)), Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    have hne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    exact mul_inv_cancel₀ hne
  nlinarith [norm_nonneg (uniformSuperposition n)]

/-- The target piecewise-polynomial quantum state of Eq. (1) (`eq:desired_state`, line 141):
`(1 / √N) ∑_{x=0}^{N-1} p_{s_x}(1 - 2 * (x mod L_{s_x}) / L_{s_x}) |x⟩` on `Cslib.Quantum.Qubits n`.
-/
public noncomputable def desiredState {n : ℕ} (F : PiecewisePoly n) : Qubits n :=
  ∑ x : Fin n → Bool,
    (((Real.sqrt (2 ^ n : ℝ))⁻¹ * F.evalAt (bitsToNatEquiv n x) : ℝ) : ℂ) • ket x

/-- Coordinate formula for `desiredState F`. -/
public theorem desiredState_apply {n : ℕ} (F : PiecewisePoly n) (x : Fin n → Bool) :
    (desiredState F).ofLp x =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ * F.evalAt (bitsToNatEquiv n x) : ℝ) : ℂ) := by
  unfold desiredState
  simp [ket_apply]

/-- Exact squared norm of `desiredState F`, equal to the post-selection success probability
`(1 / N) ∑_{x=0}^{N-1} [p_{s_x}(1 - 2 * (x mod L_{s_x}) / L_{s_x})]^2` appearing in Eq. (4)
(line 540). -/
public theorem norm_sq_desiredState {n : ℕ} (F : PiecewisePoly n) :
    ‖desiredState F‖ ^ 2 = ((2 ^ n : ℝ)⁻¹) * ∑ x : Fin (2 ^ n), (F.evalAt x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  rw [← Equiv.sum_comp (bitsToNatEquiv n)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [desiredState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ))]

/-- The target state of Eq. (1) is subnormalized (`‖desiredState F‖ ≤ 1`). -/
public theorem norm_desiredState_le_one {n : ℕ} (F : PiecewisePoly n) :
    ‖desiredState F‖ ≤ 1 := by
  have hsq : ‖desiredState F‖ ^ 2 ≤ 1 := by
    rw [norm_sq_desiredState]
    have hsum : ∑ x : Fin (2 ^ n), (F.evalAt x) ^ 2 ≤ (2 ^ n : ℝ) := by
      calc ∑ x : Fin (2 ^ n), (F.evalAt x) ^ 2
          ≤ ∑ _x : Fin (2 ^ n), (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            have h1 : |F.evalAt x| ≤ 1 := F.abs_evalAt_le_one x
            have h2 : |F.evalAt x| ^ 2 ≤ 1 ^ 2 := by gcongr
            rwa [sq_abs, one_pow] at h2
        _ = (2 ^ n : ℝ) := by simp
    have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    calc ((2 ^ n : ℝ)⁻¹) * ∑ x : Fin (2 ^ n), (F.evalAt x) ^ 2
        ≤ ((2 ^ n : ℝ)⁻¹) * (2 ^ n : ℝ) := by gcongr
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (desiredState F)]

end Papers.arxiv_2409_07332
