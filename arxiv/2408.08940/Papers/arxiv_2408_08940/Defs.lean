module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Varun Puram, Ruthvik Rao Bobbili, Johnson P
   Thomas, "Quantum Algorithm for Jaccard Similarity", arXiv:2408.08940,
   https://arxiv.org/abs/2408.08940. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.LocalitySensitiveHash.MinHash
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Jaccard Similarity and Binary Register Encoding

Formalizes the classical definitions and binary counter arithmetic used in Varun Puram, Ruthvik
Rao Bobbili, and Johnson P Thomas, *Quantum Algorithm for Jaccard Similarity* (`arXiv:2408.08940`,
Methodology, Equations (1), (5), and (7)).

## Main definitions

* `Papers.arxiv_2408_08940.support`: the set of `1`-coordinates of a binary vector
  `x : Fin N → Bool`.
* `Papers.arxiv_2408_08940.intersectionCount`, `unionCount`, `xorCount`: counts of `1`-entries
  in `x ∩ y`, `x ∪ y`, and `x ⊕ y` respectively.
* `Papers.arxiv_2408_08940.jaccardSimilarity`: classical Jaccard similarity
  `J(x, y) = Cslib.Probability.jaccard (support x) (support y)` (Equation (1)).
* `Papers.arxiv_2408_08940.counterBits`: canonical counter register width
  `m = Nat.log 2 N + 1 = ⌊log₂ N + 1⌋` (Equation (5)).
* `Papers.arxiv_2408_08940.bitsToNat`, `natToBits`, `incBits`: unsigned `m`-bit binary decoding
  `∑ k, a k * 2^k`, encoding, and modulo-`2^m` carry-chain increment.

## Main results

* `Papers.arxiv_2408_08940.unionCount_eq_intersectionCount_add_xorCount`:
  `#₁(x ∪ y) = #₁(x ∩ y) + #₁(x ⊕ y)`, the combinatorial identity underlying Algorithm 2.
* `Papers.arxiv_2408_08940.jaccardSimilarity_eq_div`: Equation (1),
  `J(x, y) = #₁(x ∩ y) / #₁(x ∪ y)` whenever `0 < #₁(x ∪ y)`.
* `Papers.arxiv_2408_08940.counterBits_eq_floor_log`: `(counterBits N : ℤ) = ⌊log₂ N + 1⌋`
  for `0 < N`, and `lt_two_pow_counterBits`: `N < 2 ^ counterBits N`.
* `Papers.arxiv_2408_08940.bitsToNat_incBits`: the descending-order carry-chain flip increments
  an `m`-bit binary register by `1` modulo `2 ^ m`.
-/

public section

namespace Papers.arxiv_2408_08940

open Finset

/-! ### Supports, bit counts, and classical Jaccard similarity -/

/-- The support `{i : Fin N | x i = true}` of a binary vector `x : Fin N → Bool`. -/
def support {N : ℕ} (x : Fin N → Bool) : Finset (Fin N) :=
  univ.filter fun i ↦ x i = true

@[simp]
theorem mem_support {N : ℕ} (x : Fin N → Bool) (i : Fin N) :
    i ∈ support x ↔ x i = true := by
  simp [support]

/-- Number of `1`-entries in the coordinatewise intersection `x ∩ y`, written `#₁(x ∩ y)`. -/
def intersectionCount {N : ℕ} (x y : Fin N → Bool) : ℕ :=
  (univ.filter fun i ↦ x i = true ∧ y i = true).card

/-- Number of `1`-entries in the coordinatewise union `x ∪ y`, written `#₁(x ∪ y)`. -/
def unionCount {N : ℕ} (x y : Fin N → Bool) : ℕ :=
  (univ.filter fun i ↦ x i = true ∨ y i = true).card

/-- Number of `1`-entries in the coordinatewise XOR `x ⊕ y`, i.e., positions where `x i ≠ y i`. -/
def xorCount {N : ℕ} (x y : Fin N → Bool) : ℕ :=
  (univ.filter fun i ↦ (y i ^^ x i) = true).card

/-- `intersectionCount x y` equals the number of coordinates where `x i && y i = true`. -/
theorem intersectionCount_eq_card_filter_and {N : ℕ} (x y : Fin N → Bool) :
    intersectionCount x y = (univ.filter fun i : Fin N ↦ (x i && y i) = true).card := by
  unfold intersectionCount
  apply congrArg Finset.card
  ext i
  simp

/-- `unionCount x y` equals the number of coordinates where `x i || y i = true`. -/
theorem unionCount_eq_card_filter_or {N : ℕ} (x y : Fin N → Bool) :
    unionCount x y = (univ.filter fun i : Fin N ↦ (x i || y i) = true).card := by
  unfold unionCount
  apply congrArg Finset.card
  ext i
  simp

/-- `intersectionCount x y` equals the cardinality of `support x ∩ support y`. -/
theorem intersectionCount_eq_card_inter {N : ℕ} (x y : Fin N → Bool) :
    intersectionCount x y = (support x ∩ support y).card := by
  unfold intersectionCount
  apply congrArg Finset.card
  ext i
  simp [support]

/-- `unionCount x y` equals the cardinality of `support x ∪ support y`. -/
theorem unionCount_eq_card_union {N : ℕ} (x y : Fin N → Bool) :
    unionCount x y = (support x ∪ support y).card := by
  unfold unionCount
  apply congrArg Finset.card
  ext i
  simp [support]

/-- `xorCount x y` equals the cardinality of the support of `fun i ↦ y i ^^ x i`. -/
theorem xorCount_eq_card_support_xor {N : ℕ} (x y : Fin N → Bool) :
    xorCount x y = (support (fun i ↦ y i ^^ x i)).card := by
  rfl

/-- `intersectionCount` is symmetric. -/
theorem intersectionCount_comm {N : ℕ} (x y : Fin N → Bool) :
    intersectionCount x y = intersectionCount y x := by
  rw [intersectionCount_eq_card_inter, intersectionCount_eq_card_inter, inter_comm]

/-- `unionCount` is symmetric. -/
theorem unionCount_comm {N : ℕ} (x y : Fin N → Bool) :
    unionCount x y = unionCount y x := by
  rw [unionCount_eq_card_union, unionCount_eq_card_union, union_comm]

/-- `intersectionCount x y` is bounded above by the vector length `N`. -/
theorem intersectionCount_le {N : ℕ} (x y : Fin N → Bool) :
    intersectionCount x y ≤ N := by
  unfold intersectionCount
  simpa using (card_filter_le (univ : Finset (Fin N)) fun i ↦ x i = true ∧ y i = true)

/-- `unionCount x y` is bounded above by the vector length `N`. -/
theorem unionCount_le {N : ℕ} (x y : Fin N → Bool) :
    unionCount x y ≤ N := by
  unfold unionCount
  simpa using (card_filter_le (univ : Finset (Fin N)) fun i ↦ x i = true ∨ y i = true)

/-- `intersectionCount x y ≤ unionCount x y`. -/
theorem intersectionCount_le_unionCount {N : ℕ} (x y : Fin N → Bool) :
    intersectionCount x y ≤ unionCount x y := by
  rw [intersectionCount_eq_card_inter, unionCount_eq_card_union]
  exact card_le_card inter_subset_union

/-- The union count splits as the intersection count plus the XOR (symmetric difference) count:
`#₁(x ∪ y) = #₁(x ∩ y) + #₁(x ⊕ y)`. This identity justifies Algorithm 2. -/
theorem unionCount_eq_intersectionCount_add_xorCount {N : ℕ} (x y : Fin N → Bool) :
    unionCount x y = intersectionCount x y + xorCount x y := by
  unfold unionCount intersectionCount xorCount
  rw [← card_union_of_disjoint]
  · apply congrArg Finset.card
    ext i
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy]
  · rw [disjoint_left]
    intro i hi₁ hi₂
    simp only [mem_filter, mem_univ, true_and] at hi₁ hi₂
    simp [hi₁.1, hi₁.2] at hi₂

/-- Positive union count is equivalent to `support x ∪ support y` being nonempty. -/
theorem unionCount_pos_iff_nonempty {N : ℕ} (x y : Fin N → Bool) :
    0 < unionCount x y ↔ (support x ∪ support y).Nonempty := by
  rw [unionCount_eq_card_union, card_pos]

/-- Classical Jaccard similarity of two binary vectors `x, y : Fin N → Bool` (Equation (1)),
defined via `Cslib.Probability.jaccard` on their supports. -/
def jaccardSimilarity {N : ℕ} (x y : Fin N → Bool) : ℚ :=
  Cslib.Probability.jaccard (support x) (support y)

/-- **Equation (1)**: For binary vectors with nonempty union (`0 < unionCount x y`),
`J(x, y) = #₁(x ∩ y) / #₁(x ∪ y)`. -/
theorem jaccardSimilarity_eq_div {N : ℕ} {x y : Fin N → Bool} (h : 0 < unionCount x y) :
    jaccardSimilarity x y = (intersectionCount x y : ℚ) / (unionCount x y : ℚ) := by
  rw [jaccardSimilarity, Cslib.Probability.jaccard_eq_div ((unionCount_pos_iff_nonempty x y).mp h),
    intersectionCount_eq_card_inter, unionCount_eq_card_union]

/-- Jaccard similarity is symmetric. -/
theorem jaccardSimilarity_comm {N : ℕ} (x y : Fin N → Bool) :
    jaccardSimilarity x y = jaccardSimilarity y x :=
  Cslib.Probability.jaccard_comm (support x) (support y)

/-- Jaccard similarity of a vector with itself is `1`. -/
@[simp]
theorem jaccardSimilarity_self {N : ℕ} (x : Fin N → Bool) :
    jaccardSimilarity x x = 1 :=
  Cslib.Probability.jaccard_self (support x)

/-- Jaccard similarity is nonnegative. -/
theorem jaccardSimilarity_nonneg {N : ℕ} (x y : Fin N → Bool) :
    0 ≤ jaccardSimilarity x y :=
  Cslib.Probability.jaccard_nonneg (support x) (support y)

/-- Jaccard similarity is at most `1`. -/
theorem jaccardSimilarity_le_one {N : ℕ} (x y : Fin N → Bool) :
    jaccardSimilarity x y ≤ 1 :=
  Cslib.Probability.jaccard_le_one (support x) (support y)

/-- Jaccard similarity equals `1` if and only if the two binary vectors are equal. -/
theorem jaccardSimilarity_eq_one_iff {N : ℕ} (x y : Fin N → Bool) :
    jaccardSimilarity x y = 1 ↔ x = y := by
  rw [jaccardSimilarity, Cslib.Probability.jaccard_eq_one_iff]
  constructor
  · intro h
    funext i
    have hi : i ∈ support x ↔ i ∈ support y := by rw [h]
    simp only [mem_support] at hi
    cases hx : x i <;> cases hy : y i <;> simp_all
  · intro h
    rw [h]

/-! ### Counter register width `m = ⌊log₂ N + 1⌋` (Equation (5)) -/

/-- Canonical bit-width `m = ⌊log₂ N⌋ + 1` of the output counter register `Q_a` / `Q_b` for
length-`N` binary vectors (Equation (5)). -/
@[expose]
def counterBits (N : ℕ) : ℕ :=
  Nat.log 2 N + 1

/-- Every count up to `N` fits strictly below `2 ^ counterBits N`, so no overflow occurs. -/
theorem lt_two_pow_counterBits (N : ℕ) : N < 2 ^ counterBits N :=
  Nat.lt_pow_succ_log_self (by norm_num) N

/-- For `N > 0`, `counterBits N` is the minimal bit-width able to represent all counts in
`{0, …, N}` without overflow: `2 ^ (counterBits N - 1) ≤ N`. -/
theorem two_pow_counterBits_sub_one_le {N : ℕ} (hN : 0 < N) :
    2 ^ (counterBits N - 1) ≤ N := by
  simpa [counterBits] using Nat.pow_log_le_self 2 (Nat.ne_of_gt hN)

/-- **Equation (5) width formula**: for every `N > 0`, `counterBits N` equals the real floor
`⌊log₂ N + 1⌋`. -/
theorem counterBits_eq_floor_log {N : ℕ} (hN : 0 < N) :
    (counterBits N : ℤ) = ⌊Real.logb 2 (N : ℝ) + 1⌋ := by
  symm
  rw [Int.floor_eq_iff]
  have hlo : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hN)
  have hhi : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog_lo : (Nat.log 2 N : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hNpos, Real.rpow_natCast]
    exact hlo
  have hlog_hi : Real.logb 2 (N : ℝ) < ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hNpos, Real.rpow_natCast]
    exact hhi
  simp only [counterBits, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast,
    Int.cast_one] at hlog_hi ⊢
  constructor <;> linarith

/-- Intersection counts never overflow the canonical `counterBits N`-qubit counter register. -/
theorem intersectionCount_lt_two_pow_counterBits {N : ℕ} (x y : Fin N → Bool) :
    intersectionCount x y < 2 ^ counterBits N :=
  lt_of_le_of_lt (intersectionCount_le x y) (lt_two_pow_counterBits N)

/-- Union counts never overflow the canonical `counterBits N`-qubit counter register. -/
theorem unionCount_lt_two_pow_counterBits {N : ℕ} (x y : Fin N → Bool) :
    unionCount x y < 2 ^ counterBits N :=
  lt_of_le_of_lt (unionCount_le x y) (lt_two_pow_counterBits N)

/-! ### Binary decoding, encoding, and carry-chain increment -/

/-- Unsigned binary value `∑ k < m, a k * 2^k` of an `m`-bit register (Equations (5) and (7)),
with `a 0` as least significant bit and `a (m - 1)` as most significant bit. -/
def bitsToNat {m : ℕ} (a : Fin m → Bool) : ℕ :=
  ∑ k : Fin m, if a k then 2 ^ (k : ℕ) else 0

/-- Unsigned `m`-bit little-endian binary encoding of `n mod 2^m`: bit `k` is `n.testBit k`. -/
def natToBits (m n : ℕ) : Fin m → Bool :=
  fun k ↦ n.testBit k

/-- Bit `k` of `natToBits m n` is `n.testBit k`. -/
theorem natToBits_apply (m n : ℕ) (k : Fin m) : natToBits m n k = n.testBit k := by
  rfl

/-- Carry-chain increment on an `m`-bit register: bit `k` flips iff all lower bits `r < k`
are `true`. This is the exact classical action of the descending-order multi-controlled NOT
cascade in Algorithms 1 and 2. -/
def incBits {m : ℕ} (a : Fin m → Bool) : Fin m → Bool :=
  fun k ↦ a k ^^ decide (∀ r : Fin m, (r : ℕ) < (k : ℕ) → a r = true)

/-- Coordinatewise characterization of `incBits`. -/
theorem incBits_apply {m : ℕ} (a : Fin m → Bool) (k : Fin m) :
    incBits a k = (a k ^^ decide (∀ r : Fin m, (r : ℕ) < (k : ℕ) → a r = true)) := by
  rfl

@[simp]
theorem bitsToNat_zero_width (a : Fin 0 → Bool) : bitsToNat a = 0 := by
  simp [bitsToNat]

/-- Recursive decomposition of `bitsToNat` separating the least significant bit `a 0` from the
upper `m` bits `a ∘ Fin.succ`. -/
theorem bitsToNat_succ {m : ℕ} (a : Fin (m + 1) → Bool) :
    bitsToNat a = (if a 0 then 1 else 0) + 2 * bitsToNat (fun k : Fin m ↦ a k.succ) := by
  unfold bitsToNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', mul_sum]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- Every `m`-bit register decodes to a natural number strictly less than `2 ^ m`. -/
theorem bitsToNat_lt {m : ℕ} (a : Fin m → Bool) : bitsToNat a < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [bitsToNat_succ, pow_succ']
    have hupper := ih (fun k : Fin m ↦ a k.succ)
    cases a 0 <;> simp <;> omega

/-- The all-zero `m`-bit register decodes to `0`. -/
@[simp]
theorem bitsToNat_false (m : ℕ) : bitsToNat (fun _ : Fin m ↦ false) = 0 := by
  simp [bitsToNat]

/-- Encoding `0` produces the all-zero `m`-bit register. -/
@[simp]
theorem natToBits_zero (m : ℕ) : natToBits m 0 = fun _ ↦ false := by
  funext k
  simp [natToBits]

/-- `natToBits m n` depends only on `n % 2 ^ m`. -/
theorem natToBits_mod_two_pow (m n : ℕ) :
    natToBits m (n % 2 ^ m) = natToBits m n := by
  funext k
  simp [natToBits, Nat.testBit_mod_two_pow, k.isLt]

/-- Decoding `natToBits m n` recovers `n % 2 ^ m`. -/
theorem bitsToNat_natToBits (m n : ℕ) : bitsToNat (natToBits m n) = n % 2 ^ m := by
  induction m generalizing n with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [bitsToNat_succ]
    have hshift : (fun k : Fin m ↦ natToBits (m + 1) n k.succ) = natToBits m (n / 2) := by
      funext k
      simp [natToBits, Nat.testBit_succ]
    rw [hshift, ih (n / 2)]
    have h0 : (if natToBits (m + 1) n 0 then 1 else 0) = n % 2 := by
      simp only [natToBits, Fin.val_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [h0, pow_succ']
    have h1 : n % (2 * 2 ^ m) / 2 = n / 2 % 2 ^ m := Nat.mod_mul_right_div_self n 2 (2 ^ m)
    have h2 : n % (2 * 2 ^ m) % 2 = n % 2 := Nat.mod_mul_right_mod n 2 (2 ^ m)
    omega

/-- Decoding `natToBits m n` recovers `n` exactly whenever `n < 2 ^ m`. -/
theorem bitsToNat_natToBits_of_lt {m n : ℕ} (h : n < 2 ^ m) :
    bitsToNat (natToBits m n) = n := by
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt h]

/-- Encoding `bitsToNat a` recovers the bit vector `a`. -/
theorem natToBits_bitsToNat {m : ℕ} (a : Fin m → Bool) :
    natToBits m (bitsToNat a) = a := by
  induction m with
  | zero =>
    funext k
    exact Fin.elim0 k
  | succ m ih =>
    funext k
    refine Fin.cases ?_ ?_ k
    · simp only [natToBits, Fin.val_zero, Nat.testBit_zero, bitsToNat_succ]
      cases a 0 <;> simp
    · intro j
      simp only [natToBits, Fin.val_succ, Nat.testBit_succ, bitsToNat_succ]
      have hdiv : ((if a 0 then 1 else 0) + 2 * bitsToNat (fun r : Fin m ↦ a r.succ)) / 2 =
          bitsToNat (fun r : Fin m ↦ a r.succ) := by
        cases a 0 <;> simp; omega
      rw [hdiv]
      exact congrFun (ih (fun r : Fin m ↦ a r.succ)) j

/-- `bitsToNat` is injective on `Fin m → Bool`. -/
theorem bitsToNat_injective (m : ℕ) : Function.Injective (bitsToNat (m := m)) := by
  intro a b h
  rw [← natToBits_bitsToNat a, ← natToBits_bitsToNat b, h]

/-- Characterization of `bitsToNat a = n` when `n < 2 ^ m`. -/
theorem bitsToNat_eq_iff_eq_natToBits {m n : ℕ} (h : n < 2 ^ m) (a : Fin m → Bool) :
    bitsToNat a = n ↔ a = natToBits m n := by
  constructor
  · intro ha
    rw [← natToBits_bitsToNat a, ha]
  · intro ha
    rw [ha, bitsToNat_natToBits_of_lt h]

/-- **Binary carry-chain increment theorem**: flipping each bit `k` iff all lower bits `r < k` are
`true` increments `bitsToNat a` by `1` modulo `2 ^ m`. -/
theorem bitsToNat_incBits {m : ℕ} (a : Fin m → Bool) :
    bitsToNat (incBits a) = (bitsToNat a + 1) % 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [bitsToNat_succ (incBits a), bitsToNat_succ a]
    have h0 : incBits a 0 = !a 0 := by
      simp [incBits]
    cases ha0 : a 0
    · have hupper : (fun k : Fin m ↦ incBits a k.succ) = fun k : Fin m ↦ a k.succ := by
        funext k
        have hnot : ¬(∀ r : Fin (m + 1), (r : ℕ) < (k.succ : ℕ) → a r = true) := by
          intro hall
          have := hall 0 (Nat.zero_lt_succ k)
          simp [ha0] at this
        rw [incBits, decide_eq_false hnot, Bool.xor_false]
      rw [h0, ha0, hupper]
      have hlt := bitsToNat_lt (fun k : Fin m ↦ a k.succ)
      rw [pow_succ']
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, zero_add]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hupper : (fun k : Fin m ↦ incBits a k.succ) = incBits (fun k : Fin m ↦ a k.succ) := by
        funext k
        have hiff : (∀ r : Fin (m + 1), (r : ℕ) < (k.succ : ℕ) → a r = true) ↔
            ∀ r : Fin m, (r : ℕ) < (k : ℕ) → a r.succ = true := by
          constructor
          · intro hall r hr
            exact hall r.succ (Nat.succ_lt_succ hr)
          · intro hall r hr
            exact Fin.cases (fun _ ↦ ha0) (fun j hj ↦ hall j (Nat.lt_of_succ_lt_succ hj)) r hr
        rw [incBits, incBits, decide_eq_decide.mpr hiff]
      rw [h0, ha0, hupper, ih (fun k : Fin m ↦ a k.succ)]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [pow_succ']
      have hmul : 2 * ((bitsToNat (fun k : Fin m ↦ a k.succ) + 1) % 2 ^ m) =
          (2 * (bitsToNat (fun k : Fin m ↦ a k.succ) + 1)) % (2 * 2 ^ m) := by
        rw [Nat.mul_mod_mul_left]
      rw [hmul]
      congr 1
      omega

/-- On `natToBits m n`, `incBits` produces `natToBits m (n + 1)`. -/
theorem incBits_natToBits (m n : ℕ) :
    incBits (natToBits m n) = natToBits m (n + 1) := by
  apply bitsToNat_injective m
  rw [bitsToNat_incBits, bitsToNat_natToBits, bitsToNat_natToBits, Nat.mod_add_mod]

end Papers.arxiv_2408_08940
