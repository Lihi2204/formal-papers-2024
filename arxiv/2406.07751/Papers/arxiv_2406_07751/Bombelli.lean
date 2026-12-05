module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Romano, "A square root algorithm
   faster than Newton's method for multiprecision numbers, using floating-point arithmetic",
   arXiv:2406.07751 (v1), https://arxiv.org/abs/2406.07751v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bombelli's Shift-and-Subtract Integer Square Root Algorithm

This module formalizes Sections 2 and 3 of Fabio Romano, *"A square root algorithm faster than
Newton's method for multiprecision numbers, using floating-point arithmetic"*
(`arXiv:2406.07751v1`):

1. **Integer square root and remainder** (`intSqrt_spec`, `existsUnique_intSqrt`,
   `nat_sqrt_eq_floor_real_sqrt`, `sqrtRemainder`, `sqrtRemainder_le_two_mul_sqrt`,
   `sqrtRemainder_lt_pow_succ`, `sqrtRemainder_digits_length_le`): the characterizing inequality
   $y^2 \le x < (y + 1)^2$ of the integer square root $\lfloor \sqrt{x} \rfloor$, the remainder
   $x - \lfloor \sqrt{x} \rfloor^2$, the upper bound
   $x - \lfloor \sqrt{x} \rfloor^2 \le 2\lfloor \sqrt{x} \rfloor$, and the $(n + 1)$-digit
   precision bound on the remainder of a $2n$-digit radix-$b$ integer.
2. **Base-$b$ positional slices and two-digit blocks** (`radixPair`, `appendPair`, `radixPrefix`,
   `radixPrefix_step`, `radixPrefix_eq_div`, `radixPrefix_pos_of_top_pos`): canonical
   representation of $(x_{2n-1} \dots x_{2i})_b$ via `Nat.ofDigits b`, the two-digit block
   $(x_{2i+1} x_{2i})_b$, and the shifted remainder block
   $(R_{i+1} x_{2i+1} x_{2i})_b = b^2 R_{i+1} + (x_{2i+1} x_{2i})_b$.
3. **Bombelli's shift-and-subtract algorithm and soundness** (`bombelliCandSet`, `bombelliDigit`,
   `isGreatest_bombelliCandSet`, `bombelli_ineq_iff_sq_le`, `bombelli_lt_iff_lt_sq`,
   `bombelliIter`, `bombelliRootDigit`, `bombelliSqrt`, `bombelli_invariant_at`,
   `bombelliIter_partialRoot_pos`, `bombelliSqrt_sound`): formalization of Algorithm 1 (`Sqrt`),
   the key quadratic equivalence chains, initialization and maintenance of the two loop invariants,
   digit validity $y_i < b$, partial-root positivity when the top digit block is nonzero,
   positional reconstruction $Y_0 = (y_{n-1} \dots y_0)_b$, and the main soundness theorem.

## Main declarations

- `Papers.arxiv_2406_07751.intSqrt_spec`, `Papers.arxiv_2406_07751.existsUnique_intSqrt`,
  `Papers.arxiv_2406_07751.nat_sqrt_eq_floor_real_sqrt`
- `Papers.arxiv_2406_07751.sqrtRemainder`,
  `Papers.arxiv_2406_07751.sqrtRemainder_le_two_mul_sqrt`,
  `Papers.arxiv_2406_07751.sqrtRemainder_lt_pow_succ`,
  `Papers.arxiv_2406_07751.sqrtRemainder_digits_length_le`
- `Papers.arxiv_2406_07751.radixPair`, `Papers.arxiv_2406_07751.appendPair`,
  `Papers.arxiv_2406_07751.radixPrefix`, `Papers.arxiv_2406_07751.radixPrefix_step`,
  `Papers.arxiv_2406_07751.radixPrefix_eq_div`,
  `Papers.arxiv_2406_07751.radixPrefix_pos_of_top_pos`
- `Papers.arxiv_2406_07751.bombelliCandSet`, `Papers.arxiv_2406_07751.bombelliDigit`,
  `Papers.arxiv_2406_07751.isGreatest_bombelliCandSet`,
  `Papers.arxiv_2406_07751.bombelli_ineq_iff_sq_le`,
  `Papers.arxiv_2406_07751.bombelli_lt_iff_lt_sq`
- `Papers.arxiv_2406_07751.bombelliIter`, `Papers.arxiv_2406_07751.bombelliRootDigit`,
  `Papers.arxiv_2406_07751.bombelliSqrt`, `Papers.arxiv_2406_07751.bombelli_invariant_at`,
  `Papers.arxiv_2406_07751.bombelliIter_partialRoot_pos`,
  `Papers.arxiv_2406_07751.bombelli_root_ofDigits_eq`,
  `Papers.arxiv_2406_07751.bombelliSqrt_sound`

## Source correspondence

- `square_root_algorithm.tex`:
  - Section 2, Definition 2.1 (lines 96–101): `intSqrt_spec`, `existsUnique_intSqrt`,
    `nat_sqrt_eq_floor_real_sqrt`.
  - Section 2, Definition 2.2 (lines 103–105): `sqrtRemainder`, `sq_sqrt_add_sqrtRemainder`.
  - Section 2, Proposition 2.1 (`\label{prop:rem_upper_bound}`, lines 107–117) and line 149:
    `sqrtRemainder_le_two_mul_sqrt`, `sqrtRemainder_lt_pow_succ`,
    `sqrtRemainder_digits_length_le`.
  - Section 3, Algorithm 1 (`\label{alg:sqrt}`, lines 121–147): `bombelliCandSet`, `bombelliDigit`,
    `bombelliFirstDigit`, `bombelliStep`, `bombelliIter`, `bombelliRootDigit`, `bombelliSqrt`.
  - Section 3, Equations `\label{eq:equiv_digit_def}`,
    `\label{eq:inv_1_right}` (lines 201–230): `bombelli_ineq_iff_sq_le`, `bombelli_lt_iff_lt_sq`.
  - Section 3, Theorem 3.1 (Soundness, lines 151–282): `bombelli_init_invariant`,
    `bombelli_step_invariant`, `bombelli_invariant_at`, `bombelliIter_partialRoot_pos`,
    `bombelliRootDigit_lt_base`, `bombelli_root_ofDigits_eq`, `bombelliSqrt_sound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_07751

/-! ### Section 2: Integer square root, remainder, and upper bounds -/

section BasicDefinitions

/-- The integer square root `Nat.sqrt x` satisfies the defining inequality
`y ^ 2 ≤ x < (y + 1) ^ 2`. -/
theorem intSqrt_spec (x : ℕ) : (Nat.sqrt x) ^ 2 ≤ x ∧ x < (Nat.sqrt x + 1) ^ 2 :=
  ⟨Nat.sqrt_le' x, Nat.lt_succ_sqrt' x⟩

private lemma eq_sqrt_iff_sq_le_and_lt_succ_sq (x y : ℕ) :
    y = Nat.sqrt x ↔ y ^ 2 ≤ x ∧ x < (y + 1) ^ 2 :=
  Nat.eq_sqrt'

/-- For every `x : ℕ`, there exists a unique `y : ℕ` such that `y ^ 2 ≤ x < (y + 1) ^ 2`. -/
theorem existsUnique_intSqrt (x : ℕ) : ∃! y : ℕ, y ^ 2 ≤ x ∧ x < (y + 1) ^ 2 :=
  ⟨Nat.sqrt x, intSqrt_spec x, fun _ hy ↦ Nat.eq_sqrt'.mpr hy⟩

/-- The natural-number square root `Nat.sqrt x` coincides with the floor `⌊√x⌋₊` of the real
square root. -/
theorem nat_sqrt_eq_floor_real_sqrt (x : ℕ) : Nat.sqrt x = ⌊Real.sqrt (x : ℝ)⌋₊ :=
  Real.nat_floor_real_sqrt_eq_nat_sqrt.symm

/-- Remainder of the integer square root of `x : ℕ`, defined as `x - ⌊√x⌋ ^ 2`. -/
def sqrtRemainder (x : ℕ) : ℕ := x - (Nat.sqrt x) ^ 2

theorem sqrtRemainder_def (x : ℕ) : sqrtRemainder x = x - (Nat.sqrt x) ^ 2 := by rfl

@[simp, grind =] theorem sqrtRemainder_zero : sqrtRemainder 0 = 0 := by
  simp [sqrtRemainder_def]

@[simp, grind =] theorem sqrtRemainder_one : sqrtRemainder 1 = 0 := by
  simp [sqrtRemainder_def]

@[simp, grind =] theorem sqrtRemainder_sq (n : ℕ) : sqrtRemainder (n ^ 2) = 0 := by
  simp [sqrtRemainder_def]

/-- Exact decomposition `⌊√x⌋ ^ 2 + sqrtRemainder x = x`. -/
@[simp, grind =] theorem sq_sqrt_add_sqrtRemainder (x : ℕ) :
    (Nat.sqrt x) ^ 2 + sqrtRemainder x = x :=
  Nat.add_sub_of_le (Nat.sqrt_le' x)

/-- The square root remainder of `x` is zero if and only if `x` is a perfect square. -/
theorem sqrtRemainder_eq_zero_iff (x : ℕ) :
    sqrtRemainder x = 0 ↔ (Nat.sqrt x) ^ 2 = x := by
  rw [sqrtRemainder_def, Nat.sub_eq_zero_iff_le]
  exact ⟨fun h ↦ le_antisymm (Nat.sqrt_le' x) h, fun h ↦ h.ge⟩

/-- For every `x : ℕ`, the remainder `x - ⌊√x⌋ ^ 2` is at most `2 * ⌊√x⌋`. -/
theorem sqrtRemainder_le_two_mul_sqrt (x : ℕ) : sqrtRemainder x ≤ 2 * Nat.sqrt x := by
  have hlt : x < (Nat.sqrt x) ^ 2 + 2 * Nat.sqrt x + 1 := by
    calc x < (Nat.sqrt x + 1) ^ 2 := Nat.lt_succ_sqrt' x
      _ = (Nat.sqrt x) ^ 2 + 2 * Nat.sqrt x + 1 := by ring
  rw [sqrtRemainder_def]
  omega

/-- A pair `(y, r)` satisfies `y ^ 2 ≤ x < (y + 1) ^ 2` and `r = x - y ^ 2` if and only if
`x = y ^ 2 + r` and `r ≤ 2 * y`. -/
theorem sqrt_and_remainder_iff (x y r : ℕ) :
    (y ^ 2 ≤ x ∧ x < (y + 1) ^ 2) ∧ r = x - y ^ 2 ↔ x = y ^ 2 + r ∧ r ≤ 2 * y := by
  have hring : (y + 1) ^ 2 = y ^ 2 + 2 * y + 1 := by ring
  rw [hring]
  constructor
  · rintro ⟨⟨hle, hlt⟩, rfl⟩
    omega
  · rintro ⟨rfl, hr⟩
    omega

/-- If `X < b ^ (2 * n)`, then its integer square root satisfies `⌊√X⌋ < b ^ n`. -/
theorem sqrt_lt_pow_of_lt_pow_two_mul {b n X : ℕ} (hX : X < b ^ (2 * n)) :
    Nat.sqrt X < b ^ n := by
  rw [Nat.sqrt_lt']
  calc X < b ^ (2 * n) := hX
    _ = (b ^ n) ^ 2 := by rw [← pow_mul, mul_comm]

/-- Precision of the square root remainder: for radix `b ≥ 2` and `X < b ^ (2 * n)`, the remainder
`sqrtRemainder X` is strictly less than `2 * b ^ n` and hence strictly less than `b ^ (n + 1)`
(requiring at most `n + 1` base-`b` digits). -/
theorem sqrtRemainder_lt_pow_succ {b n X : ℕ} (hb : 2 ≤ b) (hX : X < b ^ (2 * n)) :
    sqrtRemainder X < b ^ (n + 1) := by
  have hsqrt : Nat.sqrt X < b ^ n := sqrt_lt_pow_of_lt_pow_two_mul hX
  have hrem : sqrtRemainder X ≤ 2 * Nat.sqrt X := sqrtRemainder_le_two_mul_sqrt X
  have hlt2 : sqrtRemainder X < 2 * b ^ n := by omega
  calc sqrtRemainder X < 2 * b ^ n := hlt2
    _ ≤ b * b ^ n := Nat.mul_le_mul_right (b ^ n) hb
    _ = b ^ (n + 1) := by rw [pow_succ']

/-- Base-`b` digit-length precision of the remainder: for `b ≥ 2` and `X < b ^ (2 * n)`, the
base-`b` digit list of `sqrtRemainder X` has length at most `n + 1`. -/
theorem sqrtRemainder_digits_length_le {b n X : ℕ} (hb : 2 ≤ b) (hX : X < b ^ (2 * n)) :
    (Nat.digits b (sqrtRemainder X)).length ≤ n + 1 :=
  (Nat.digits_length_le_iff (by omega : 1 < b) (sqrtRemainder X)).mpr
    (sqrtRemainder_lt_pow_succ hb hX)

end BasicDefinitions

/-! ### Section 3.1: Base-`b` positional prefixes and two-digit blocks -/

section RadixPrefixes

/-- The two-digit base-`b` block `(x_{2i+1} x_{2i})_b = b * x (2 * i + 1) + x (2 * i)`. -/
def radixPair (b : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ :=
  b * x (2 * i + 1) + x (2 * i)

theorem radixPair_def (b : ℕ) (x : ℕ → ℕ) (i : ℕ) :
    radixPair b x i = b * x (2 * i + 1) + x (2 * i) := by rfl

/-- When `d1 < b` and `d0 < b`, the two-digit base-`b` value `b * d1 + d0` is at most
`b * (b - 1) + (b - 1) = b ^ 2 - 1`. -/
theorem pair_le_sq_sub_one {b d1 d0 : ℕ} (hd1 : d1 < b) (hd0 : d0 < b) :
    b * d1 + d0 ≤ b ^ 2 - 1 := by
  rcases b with _ | k
  · omega
  · have hsq : (k + 1) ^ 2 = (k + 1) * k + (k + 1) := by ring
    have hmul : (k + 1) * d1 ≤ (k + 1) * k := Nat.mul_le_mul_left (k + 1) (by omega)
    omega

/-- Any valid two-digit block `(x_{2i+1} x_{2i})_b` with digits `< b` is at most `b ^ 2 - 1`. -/
theorem radixPair_le_sq_sub_one {b : ℕ} {x : ℕ → ℕ} {i : ℕ}
    (h1 : x (2 * i + 1) < b) (h0 : x (2 * i) < b) :
    radixPair b x i ≤ b ^ 2 - 1 :=
  pair_le_sq_sub_one h1 h0

/-- The shifted remainder with appended two-digit block:
`(R x_{2i+1} x_{2i})_b = b ^ 2 * R + (b * d1 + d0)`. -/
def appendPair (b R d1 d0 : ℕ) : ℕ :=
  b ^ 2 * R + (b * d1 + d0)

theorem appendPair_def (b R d1 d0 : ℕ) :
    appendPair b R d1 d0 = b ^ 2 * R + (b * d1 + d0) := by rfl

@[simp, grind =] theorem appendPair_zero_left (b d1 d0 : ℕ) :
    appendPair b 0 d1 d0 = b * d1 + d0 := by
  simp [appendPair_def]

/-- The base-`b` prefix `(x_{2n-1} ... x_{2i})_b`, defined canonically via `Nat.ofDigits b` on the
little-endian slice `[x_{2i}, x_{2i+1}, ..., x_{2n-1}]`. -/
def radixPrefix (b n : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ :=
  Nat.ofDigits b ((List.range (2 * (n - i))).map (fun k ↦ x (2 * i + k)))

theorem radixPrefix_def (b n : ℕ) (x : ℕ → ℕ) (i : ℕ) :
    radixPrefix b n x i =
      Nat.ofDigits b ((List.range (2 * (n - i))).map (fun k ↦ x (2 * i + k))) := by rfl

@[simp, grind =] theorem radixPrefix_self (b n : ℕ) (x : ℕ → ℕ) :
    radixPrefix b n x n = 0 := by
  simp [radixPrefix_def]

theorem radixPrefix_of_le (b : ℕ) {n i : ℕ} (x : ℕ → ℕ) (h : n ≤ i) :
    radixPrefix b n x i = 0 := by
  have hsub : n - i = 0 := Nat.sub_eq_zero_of_le h
  simp [radixPrefix_def, hsub]

@[simp, grind =] theorem radixPrefix_zero (b n : ℕ) (x : ℕ → ℕ) :
    radixPrefix b n x 0 = Nat.ofDigits b ((List.range (2 * n)).map x) := by
  simp [radixPrefix_def]

/-- Two-digit shift recurrence for base-`b` prefixes: for `i < n`,
`(x_{2n-1} ... x_{2i})_b = b ^ 2 * (x_{2n-1} ... x_{2(i+1)})_b + (x_{2i+1} x_{2i})_b`. -/
theorem radixPrefix_step (b : ℕ) {n i : ℕ} (x : ℕ → ℕ) (hi : i < n) :
    radixPrefix b n x i = b ^ 2 * radixPrefix b n x (i + 1) + radixPair b x i := by
  have hlen : 2 * (n - i) = 2 + 2 * (n - (i + 1)) := by omega
  have hrange : List.range (2 + 2 * (n - (i + 1))) =
      0 :: 1 :: (List.range (2 * (n - (i + 1)))).map (fun k ↦ 2 + k) := by
    rw [List.range_add]
    rfl
  rw [radixPrefix_def, hlen, hrange]
  simp only [List.map_cons, Nat.add_zero, List.map_map]
  have hmap : ((fun k ↦ x (2 * i + k)) ∘ fun k ↦ 2 + k) =
      fun k ↦ x (2 * (i + 1) + k) := by
    ext k
    dsimp
    congr 1
    omega
  rw [hmap, Nat.ofDigits_cons, Nat.ofDigits_cons, ← radixPrefix_def, radixPair_def]
  ring

/-- At the top index `i = n - 1` (for `1 ≤ n`), the prefix `(x_{2n-1} x_{2n-2})_b` equals the top
two-digit block `radixPair b x (n - 1)`. -/
theorem radixPrefix_pred (b : ℕ) {n : ℕ} (x : ℕ → ℕ) (hn : 1 ≤ n) :
    radixPrefix b n x (n - 1) = radixPair b x (n - 1) := by
  rw [radixPrefix_step b x (by omega : n - 1 < n),
    show n - 1 + 1 = n by omega, radixPrefix_self, mul_zero, zero_add]

private lemma ofDigits_lt_pow {b : ℕ} (hb : 0 < b) :
    ∀ (L : List ℕ), (∀ d ∈ L, d < b) → Nat.ofDigits b L < b ^ L.length
  | [], _ => by simp
  | d :: L, hL => by
    have hd : d < b := hL d List.mem_cons_self
    have htl : Nat.ofDigits b L < b ^ L.length :=
      ofDigits_lt_pow hb L (fun x hx ↦ hL x (List.mem_cons_of_mem d hx))
    have hle : Nat.ofDigits b L + 1 ≤ b ^ L.length := htl
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ']
    calc d + b * Nat.ofDigits b L < b + b * Nat.ofDigits b L :=
          Nat.add_lt_add_right hd _
      _ = b * (Nat.ofDigits b L + 1) := by ring
      _ ≤ b * b ^ L.length := Nat.mul_le_mul_left b hle

/-- If all digits of `x` below `2 * n` are strictly less than `b`, then
`radixPrefix b n x i < b ^ (2 * (n - i))`. -/
theorem radixPrefix_lt_pow {b n : ℕ} {x : ℕ → ℕ} (hb : 0 < b)
    (hx : ∀ j < 2 * n, x j < b) (i : ℕ) :
    radixPrefix b n x i < b ^ (2 * (n - i)) := by
  rw [radixPrefix_def]
  have hlt := ofDigits_lt_pow hb ((List.range (2 * (n - i))).map (fun k ↦ x (2 * i + k)))
    (fun d hd ↦ by
      rcases List.mem_map.mp hd with ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk
      exact hx (2 * i + k) (by omega))
  simpa using hlt

/-- Exact division characterization of `radixPrefix`: when all digits are `< b`,
`(x_{2n-1} ... x_{2i})_b = (x_{2n-1} ... x_0)_b / b ^ (2 * i)` for all `i ≤ n`. -/
theorem radixPrefix_eq_div {b n : ℕ} {x : ℕ → ℕ} (hb : 0 < b)
    (hx : ∀ j < 2 * n, x j < b) {i : ℕ} (hi : i ≤ n) :
    radixPrefix b n x i = radixPrefix b n x 0 / b ^ (2 * i) := by
  have hsplit : 2 * n = 2 * i + 2 * (n - i) := by omega
  rw [radixPrefix_zero, hsplit, List.range_add, List.map_append, Nat.ofDigits_append]
  have hmap : ((List.map (fun k ↦ 2 * i + k) (List.range (2 * (n - i)))).map x) =
      (List.range (2 * (n - i))).map (fun k ↦ x (2 * i + k)) := by
    rw [List.map_map]; rfl
  rw [hmap, ← radixPrefix_def, List.length_map, List.length_range]
  have hlow : Nat.ofDigits b ((List.range (2 * i)).map x) < b ^ (2 * i) := by
    have hlt := ofDigits_lt_pow hb ((List.range (2 * i)).map x)
      (fun d hd ↦ by
        rcases List.mem_map.mp hd with ⟨k, hk, rfl⟩
        rw [List.mem_range] at hk
        exact hx k (by omega))
    simpa using hlt
  have hpow : 0 < b ^ (2 * i) := Nat.pow_pos hb
  rw [Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hlow, zero_add]

/-- If `0 < b` and the leading two-digit block `radixPair b x (n - 1)` is positive, then every
nonempty prefix `radixPrefix b n x i` (`i < n`) is strictly positive. -/
theorem radixPrefix_pos_of_top_pos {b n : ℕ} {x : ℕ → ℕ} (hb : 0 < b)
    (htop : 0 < radixPair b x (n - 1)) {i : ℕ} (hi : i < n) :
    0 < radixPrefix b n x i := by
  have hn : 1 ≤ n := by omega
  generalize hm : n - 1 - i = m
  induction m generalizing i with
  | zero =>
    have hieq : i = n - 1 := by omega
    subst hieq
    simpa [radixPrefix_pred b x hn] using htop
  | succ m ih =>
    have hlt : i + 1 < n := by omega
    have hih : 0 < radixPrefix b n x (i + 1) := ih hlt (by omega)
    rw [radixPrefix_step b x hi]
    have hb2 : 0 < b ^ 2 := Nat.pow_pos hb
    exact Nat.add_pos_left (Nat.mul_pos hb2 hih) _

end RadixPrefixes

/-! ### Section 3.2: Bombelli's candidate digit set, step equivalences, and Algorithm 1 -/

section BombelliAlgorithm

/-- The set of candidate digits `S = {β ∈ ℕ | 2 * b * Y * β + β ^ 2 ≤ (R d1 d0)_b}` at a single
iteration of Bombelli's shift-and-subtract algorithm. -/
def bombelliCandSet (b Y R d1 d0 : ℕ) : Set ℕ :=
  {β : ℕ | 2 * b * Y * β + β ^ 2 ≤ appendPair b R d1 d0}

theorem bombelliCandSet_def (b Y R d1 d0 : ℕ) :
    bombelliCandSet b Y R d1 d0 =
      {β : ℕ | 2 * b * Y * β + β ^ 2 ≤ appendPair b R d1 d0} := by rfl

@[simp, grind =] theorem mem_bombelliCandSet_iff (b Y R d1 d0 β : ℕ) :
    β ∈ bombelliCandSet b Y R d1 d0 ↔
      2 * b * Y * β + β ^ 2 ≤ appendPair b R d1 d0 := Iff.rfl

/-- Zero always belongs to `bombelliCandSet b Y R d1 d0`. -/
theorem zero_mem_bombelliCandSet (b Y R d1 d0 : ℕ) :
    0 ∈ bombelliCandSet b Y R d1 d0 := by
  simp [bombelliCandSet_def]

/-- `bombelliCandSet b Y R d1 d0` is always nonempty. -/
theorem bombelliCandSet_nonempty (b Y R d1 d0 : ℕ) :
    (bombelliCandSet b Y R d1 d0).Nonempty :=
  ⟨0, zero_mem_bombelliCandSet b Y R d1 d0⟩

/-- Every candidate `β ∈ bombelliCandSet b Y R d1 d0` is bounded above by `appendPair b R d1 d0`. -/
theorem le_appendPair_of_mem_bombelliCandSet {b Y R d1 d0 β : ℕ}
    (hβ : β ∈ bombelliCandSet b Y R d1 d0) :
    β ≤ appendPair b R d1 d0 := by
  rw [mem_bombelliCandSet_iff] at hβ
  have hle : β ≤ β ^ 2 := by
    rw [sq]
    rcases β with _ | k
    · simp
    · exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  omega

/-- `bombelliCandSet b Y R d1 d0` is bounded above in `ℕ`. -/
theorem bombelliCandSet_bddAbove (b Y R d1 d0 : ℕ) :
    BddAbove (bombelliCandSet b Y R d1 d0) :=
  ⟨appendPair b R d1 d0, fun _ hβ ↦ le_appendPair_of_mem_bombelliCandSet hβ⟩

/-- The digit `y_i = max {β ∈ ℕ | 2 * b * Y * β + β ^ 2 ≤ (R d1 d0)_b}` selected by Bombelli's
algorithm. -/
noncomputable def bombelliDigit (b Y R d1 d0 : ℕ) : ℕ :=
  sSup (bombelliCandSet b Y R d1 d0)

theorem bombelliDigit_def (b Y R d1 d0 : ℕ) :
    bombelliDigit b Y R d1 d0 = sSup (bombelliCandSet b Y R d1 d0) := by rfl

/-- `bombelliDigit b Y R d1 d0` is the greatest element of `bombelliCandSet b Y R d1 d0`. -/
theorem isGreatest_bombelliCandSet (b Y R d1 d0 : ℕ) :
    IsGreatest (bombelliCandSet b Y R d1 d0) (bombelliDigit b Y R d1 d0) := by
  rw [bombelliDigit_def]
  exact ⟨Nat.sSup_mem (bombelliCandSet_nonempty b Y R d1 d0)
      (bombelliCandSet_bddAbove b Y R d1 d0),
    fun _ hβ ↦ le_csSup (bombelliCandSet_bddAbove b Y R d1 d0) hβ⟩

/-- `bombelliDigit b Y R d1 d0` satisfies the Bombelli inequality
`2 * b * Y * y_i + y_i ^ 2 ≤ (R d1 d0)_b`. -/
theorem bombelliDigit_spec_le (b Y R d1 d0 : ℕ) :
    2 * b * Y * bombelliDigit b Y R d1 d0 + (bombelliDigit b Y R d1 d0) ^ 2 ≤
      appendPair b R d1 d0 :=
  (isGreatest_bombelliCandSet b Y R d1 d0).1

/-- Any natural number strictly larger than `bombelliDigit b Y R d1 d0` violates the Bombelli
inequality; in particular `appendPair b R d1 d0 < 2 * b * Y * (y_i + 1) + (y_i + 1) ^ 2`. -/
theorem appendPair_lt_of_bombelliDigit_lt {b Y R d1 d0 β : ℕ}
    (h : bombelliDigit b Y R d1 d0 < β) :
    appendPair b R d1 d0 < 2 * b * Y * β + β ^ 2 := by
  by_contra hle
  push Not at hle
  have hmem : β ∈ bombelliCandSet b Y R d1 d0 := hle
  have hle' : β ≤ bombelliDigit b Y R d1 d0 :=
    (isGreatest_bombelliCandSet b Y R d1 d0).2 hmem
  omega

/-- Upper-bound part of the digit specification:
`appendPair b R d1 d0 < 2 * b * Y * (y_i + 1) + (y_i + 1) ^ 2`. -/
theorem bombelliDigit_spec_lt_succ (b Y R d1 d0 : ℕ) :
    appendPair b R d1 d0 <
      2 * b * Y * (bombelliDigit b Y R d1 d0 + 1) + (bombelliDigit b Y R d1 d0 + 1) ^ 2 :=
  appendPair_lt_of_bombelliDigit_lt (Nat.lt_succ_self _)

/-- Monotonicity of `2 * b * Y * β + β ^ 2` characterizes `β ≤ bombelliDigit b Y R d1 d0`. -/
theorem le_bombelliDigit_iff (b Y R d1 d0 β : ℕ) :
    β ≤ bombelliDigit b Y R d1 d0 ↔
      2 * b * Y * β + β ^ 2 ≤ appendPair b R d1 d0 := by
  constructor
  · intro hle
    have hmono : 2 * b * Y * β + β ^ 2 ≤
        2 * b * Y * bombelliDigit b Y R d1 d0 + (bombelliDigit b Y R d1 d0) ^ 2 :=
      Nat.add_le_add (Nat.mul_le_mul_left (2 * b * Y) hle) (Nat.pow_le_pow_left hle 2)
    exact hmono.trans (bombelliDigit_spec_le b Y R d1 d0)
  · intro hmem
    exact (isGreatest_bombelliCandSet b Y R d1 d0).2 hmem

/-- Uniqueness characterization of `bombelliDigit`: `y = bombelliDigit b Y R d1 d0` if and only if
`2 * b * Y * y + y ^ 2 ≤ (R d1 d0)_b < 2 * b * Y * (y + 1) + (y + 1) ^ 2`. -/
theorem eq_bombelliDigit_iff (b Y R d1 d0 y : ℕ) :
    y = bombelliDigit b Y R d1 d0 ↔
      2 * b * Y * y + y ^ 2 ≤ appendPair b R d1 d0 ∧
        appendPair b R d1 d0 < 2 * b * Y * (y + 1) + (y + 1) ^ 2 := by
  rw [← le_bombelliDigit_iff, ← not_le, ← le_bombelliDigit_iff]
  omega

/-- First-iteration digit definition `y_{n-1} = max {β ∈ ℕ | β ^ 2 ≤ (x_{2n-1} x_{2n-2})_b}` of
Bombelli's shift-and-subtract algorithm. -/
noncomputable def bombelliFirstDigit (b d1 d0 : ℕ) : ℕ :=
  sSup {β : ℕ | β ^ 2 ≤ b * d1 + d0}

theorem bombelliFirstDigit_def (b d1 d0 : ℕ) :
    bombelliFirstDigit b d1 d0 = sSup {β : ℕ | β ^ 2 ≤ b * d1 + d0} := by rfl

/-- The first-iteration digit `bombelliFirstDigit b d1 d0` is the `Y = 0, R = 0` specialization of
`bombelliDigit`, and coincides with `Nat.sqrt (b * d1 + d0)`. -/
theorem bombelliFirstDigit_eq_bombelliDigit (b d1 d0 : ℕ) :
    bombelliFirstDigit b d1 d0 = bombelliDigit b 0 0 d1 d0 := by
  simp [bombelliFirstDigit_def, bombelliDigit_def, bombelliCandSet_def]

@[simp, grind =] theorem bombelliDigit_zero_zero (b d1 d0 : ℕ) :
    bombelliDigit b 0 0 d1 d0 = Nat.sqrt (b * d1 + d0) := by
  symm
  rw [eq_bombelliDigit_iff]
  simpa [appendPair_def] using intSqrt_spec (b * d1 + d0)

@[simp, grind =] theorem bombelliFirstDigit_eq_sqrt (b d1 d0 : ℕ) :
    bombelliFirstDigit b d1 d0 = Nat.sqrt (b * d1 + d0) := by
  rw [bombelliFirstDigit_eq_bombelliDigit, bombelliDigit_zero_zero]

/-- Fundamental Bombelli step equivalence: assuming the loop invariants `Y_next ^ 2 ≤ P_next` and
`R_next = P_next - Y_next ^ 2` at step `i + 1`, and `P_curr = b ^ 2 * P_next + (b * d1 + d0)`, we
have `2 * b * Y_next * β + β ^ 2 ≤ appendPair b R_next d1 d0 ↔ (b * Y_next + β) ^ 2 ≤ P_curr`. -/
theorem bombelli_ineq_iff_sq_le {b Y_next R_next P_next P_curr d1 d0 : ℕ}
    (hinv1 : Y_next ^ 2 ≤ P_next) (hinv2 : R_next = P_next - Y_next ^ 2)
    (hstep : P_curr = b ^ 2 * P_next + (b * d1 + d0)) (β : ℕ) :
    2 * b * Y_next * β + β ^ 2 ≤ appendPair b R_next d1 d0 ↔
      (b * Y_next + β) ^ 2 ≤ P_curr := by
  have hP : Y_next ^ 2 + R_next = P_next := by omega
  have hexpand_lhs : (b * Y_next + β) ^ 2 =
      b ^ 2 * Y_next ^ 2 + (2 * b * Y_next * β + β ^ 2) := by ring
  have hexpand_rhs : P_curr = b ^ 2 * Y_next ^ 2 + appendPair b R_next d1 d0 := by
    rw [hstep, ← hP, appendPair_def]
    ring
  rw [hexpand_lhs, hexpand_rhs, Nat.add_le_add_iff_left]

/-- Complementary strict-inequality equivalence: under the loop invariants at step `i + 1`,
`appendPair b R_next d1 d0 < 2 * b * Y_next * β + β ^ 2 ↔ P_curr < (b * Y_next + β) ^ 2`. -/
theorem bombelli_lt_iff_lt_sq {b Y_next R_next P_next P_curr d1 d0 : ℕ}
    (hinv1 : Y_next ^ 2 ≤ P_next) (hinv2 : R_next = P_next - Y_next ^ 2)
    (hstep : P_curr = b ^ 2 * P_next + (b * d1 + d0)) (β : ℕ) :
    appendPair b R_next d1 d0 < 2 * b * Y_next * β + β ^ 2 ↔
      P_curr < (b * Y_next + β) ^ 2 := by
  rw [← not_le, bombelli_ineq_iff_sq_le hinv1 hinv2 hstep, not_le]

/-- Single shift-and-subtract iteration of Bombelli's algorithm: given `(Y_{i+1}, R_{i+1})` and
the next two digits `(x_{2i+1}, x_{2i})`, updates
`y_i = bombelliDigit b Y_{i+1} R_{i+1} x_{2i+1} x_{2i}`,
`Y_i = b * Y_{i+1} + y_i`, and
`R_i = appendPair b R_{i+1} x_{2i+1} x_{2i} - (2 * b * Y_{i+1} * y_i + y_i ^ 2)`. -/
noncomputable def bombelliStep (b Y R d1 d0 : ℕ) : ℕ × ℕ :=
  let y := bombelliDigit b Y R d1 d0
  (b * Y + y, appendPair b R d1 d0 - (2 * b * Y * y + y ^ 2))

theorem bombelliStep_def (b Y R d1 d0 : ℕ) :
    bombelliStep b Y R d1 d0 =
      (b * Y + bombelliDigit b Y R d1 d0,
        appendPair b R d1 d0 -
          (2 * b * Y * bombelliDigit b Y R d1 d0 + (bombelliDigit b Y R d1 d0) ^ 2)) := by rfl

/-- Initialization step of Bombelli's algorithm: from the leading two digits
`(d1, d0) = (x_{2n-1}, x_{2n-2})`, computes `y_{n-1} = bombelliFirstDigit b d1 d0`,
`Y_{n-1} = y_{n-1}`, and `R_{n-1} = (d1 d0)_b - y_{n-1} ^ 2`. -/
noncomputable def bombelliInit (b d1 d0 : ℕ) : ℕ × ℕ :=
  let y := bombelliFirstDigit b d1 d0
  (y, (b * d1 + d0) - y ^ 2)

theorem bombelliInit_def (b d1 d0 : ℕ) :
    bombelliInit b d1 d0 =
      (bombelliFirstDigit b d1 d0, (b * d1 + d0) - (bombelliFirstDigit b d1 d0) ^ 2) := by
  rfl

theorem bombelliInit_eq_bombelliStep (b d1 d0 : ℕ) :
    bombelliInit b d1 d0 = bombelliStep b 0 0 d1 d0 := by
  simp [bombelliInit, bombelliStep_def]

/-- Initialization of the loop invariants: after the first iteration on `(d1, d0)` with `d1 < b`
and `d0 < b`, the partial root `Y = (bombelliInit b d1 d0).1` and remainder
`R = (bombelliInit b d1 d0).2` satisfy `Y ^ 2 ≤ (d1 d0)_b < (Y + 1) ^ 2`, `Y < b`, and
`R = (d1 d0)_b - Y ^ 2`. -/
theorem bombelli_init_invariant {b d1 d0 : ℕ} (hd1 : d1 < b) (hd0 : d0 < b) :
    (bombelliInit b d1 d0).1 ^ 2 ≤ b * d1 + d0 ∧
      b * d1 + d0 < ((bombelliInit b d1 d0).1 + 1) ^ 2 ∧
      (bombelliInit b d1 d0).1 < b ∧
      (bombelliInit b d1 d0).2 = (b * d1 + d0) - (bombelliInit b d1 d0).1 ^ 2 := by
  dsimp [bombelliInit]
  rw [bombelliFirstDigit_eq_sqrt]
  refine ⟨Nat.sqrt_le' _, Nat.lt_succ_sqrt' _, ?_, rfl⟩
  rw [Nat.sqrt_lt']
  have hle := pair_le_sq_sub_one hd1 hd0
  have hbpos : 0 < b ^ 2 := by
    have : 0 < b := lt_of_le_of_lt (Nat.zero_le d0) hd0
    positivity
  omega

/-- Maintenance of the loop invariants: if `(Y_next, R_next)` satisfies the loop invariants for
`P_next` and `d1 < b`, `d0 < b`, then `bombelliStep b Y_next R_next d1 d0` satisfies the loop
invariants for `P_curr = b ^ 2 * P_next + (b * d1 + d0)`, and the new digit
`y = bombelliDigit b Y_next R_next d1 d0` satisfies `y < b`. -/
theorem bombelli_step_invariant {b Y_next R_next P_next P_curr d1 d0 : ℕ}
    (hd1 : d1 < b) (hd0 : d0 < b)
    (hinv1 : Y_next ^ 2 ≤ P_next ∧ P_next < (Y_next + 1) ^ 2)
    (hinv2 : R_next = P_next - Y_next ^ 2)
    (hstep : P_curr = b ^ 2 * P_next + (b * d1 + d0)) :
    let y := bombelliDigit b Y_next R_next d1 d0
    let YR := bombelliStep b Y_next R_next d1 d0
    (YR.1 ^ 2 ≤ P_curr ∧ P_curr < (YR.1 + 1) ^ 2) ∧
      y < b ∧
      YR.2 = P_curr - YR.1 ^ 2 := by
  dsimp only
  set y := bombelliDigit b Y_next R_next d1 d0
  have hle_app : 2 * b * Y_next * y + y ^ 2 ≤ appendPair b R_next d1 d0 :=
    bombelliDigit_spec_le b Y_next R_next d1 d0
  have hlt_app : appendPair b R_next d1 d0 < 2 * b * Y_next * (y + 1) + (y + 1) ^ 2 :=
    bombelliDigit_spec_lt_succ b Y_next R_next d1 d0
  have hsq_le : (b * Y_next + y) ^ 2 ≤ P_curr :=
    (bombelli_ineq_iff_sq_le hinv1.1 hinv2 hstep y).mp hle_app
  have hlt_sq : P_curr < (b * Y_next + (y + 1)) ^ 2 :=
    (bombelli_lt_iff_lt_sq hinv1.1 hinv2 hstep (y + 1)).mp hlt_app
  have hy_lt_b : y < b := by
    have hpair : b * d1 + d0 ≤ b ^ 2 - 1 := pair_le_sq_sub_one hd1 hd0
    have hY1 : (Y_next + 1) ^ 2 = (Y_next ^ 2 + 2 * Y_next) + 1 := by ring
    have hP_le : P_next ≤ Y_next ^ 2 + 2 * Y_next := by omega
    have hbpos : 0 < b ^ 2 := by
      have : 0 < b := lt_of_le_of_lt (Nat.zero_le d0) hd0
      positivity
    have hPcurr_lt : P_curr < (b * Y_next + b) ^ 2 := by
      have h1 : P_curr ≤ b ^ 2 * (Y_next ^ 2 + 2 * Y_next) + (b ^ 2 - 1) := by
        rw [hstep]
        exact Nat.add_le_add (Nat.mul_le_mul_left (b ^ 2) hP_le) hpair
      have h2 : (b * Y_next + b) ^ 2 = b ^ 2 * (Y_next ^ 2 + 2 * Y_next) + b ^ 2 := by ring
      omega
    have hlt_pow : (b * Y_next + y) ^ 2 < (b * Y_next + b) ^ 2 := hsq_le.trans_lt hPcurr_lt
    have hlt_add : b * Y_next + y < b * Y_next + b := by
      by_contra hge
      push Not at hge
      have := Nat.pow_le_pow_left hge 2
      omega
    omega
  have hrem : (bombelliStep b Y_next R_next d1 d0).2 = P_curr - (b * Y_next + y) ^ 2 := by
    rw [bombelliStep_def]
    dsimp only
    have hP : Y_next ^ 2 + R_next = P_next := by omega
    have hPcurr_eq : P_curr = b ^ 2 * Y_next ^ 2 + appendPair b R_next d1 d0 := by
      rw [hstep, ← hP, appendPair_def]
      ring
    have hYsq : (b * Y_next + y) ^ 2 = b ^ 2 * Y_next ^ 2 + (2 * b * Y_next * y + y ^ 2) := by
      ring
    rw [hPcurr_eq, hYsq, Nat.add_sub_add_left]
  refine ⟨⟨hsq_le, ?_⟩, hy_lt_b, hrem⟩
  simpa [bombelliStep_def, Nat.add_assoc] using hlt_sq

/-- State `(Y_i, R_i)` of Bombelli's algorithm after processing the top `n - i` digit pairs
`(x_{2n-1}, x_{2n-2}), ..., (x_{2i+1}, x_{2i})`, indexed from `i = n` down to `i = 0`. -/
noncomputable def bombelliIter (b n : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ × ℕ :=
  if n ≤ i then (0, 0)
  else
    let prev := bombelliIter b n x (i + 1)
    bombelliStep b prev.1 prev.2 (x (2 * i + 1)) (x (2 * i))
termination_by n - i
decreasing_by omega

@[simp, grind =] theorem bombelliIter_self (b n : ℕ) (x : ℕ → ℕ) :
    bombelliIter b n x n = (0, 0) := by
  rw [bombelliIter, ite_eq_left le_rfl]

theorem bombelliIter_of_le (b : ℕ) {n i : ℕ} (x : ℕ → ℕ) (h : n ≤ i) :
    bombelliIter b n x i = (0, 0) := by
  rw [bombelliIter, ite_eq_left h]

theorem bombelliIter_of_lt (b : ℕ) {n i : ℕ} (x : ℕ → ℕ) (hi : i < n) :
    bombelliIter b n x i =
      bombelliStep b (bombelliIter b n x (i + 1)).1 (bombelliIter b n x (i + 1)).2
        (x (2 * i + 1)) (x (2 * i)) := by
  rw [bombelliIter, ite_eq_right (by omega)]

/-- At `i = n - 1` (for `1 ≤ n`), `bombelliIter` executes the first iteration `bombelliInit`. -/
theorem bombelliIter_pred (b : ℕ) {n : ℕ} (x : ℕ → ℕ) (hn : 1 ≤ n) :
    bombelliIter b n x (n - 1) = bombelliInit b (x (2 * n - 1)) (x (2 * n - 2)) := by
  rw [bombelliIter_of_lt b x (by omega : n - 1 < n),
    show n - 1 + 1 = n by omega, bombelliIter_self,
    show 2 * (n - 1) + 1 = 2 * n - 1 by omega,
    show 2 * (n - 1) = 2 * n - 2 by omega,
    bombelliInit_eq_bombelliStep]

/-- The `i`-th root digit `y_i` produced by Bombelli's algorithm for `0 ≤ i < n`. -/
noncomputable def bombelliRootDigit (b n : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ :=
  bombelliDigit b (bombelliIter b n x (i + 1)).1 (bombelliIter b n x (i + 1)).2
    (x (2 * i + 1)) (x (2 * i))

theorem bombelliRootDigit_def (b n : ℕ) (x : ℕ → ℕ) (i : ℕ) :
    bombelliRootDigit b n x i =
      bombelliDigit b (bombelliIter b n x (i + 1)).1 (bombelliIter b n x (i + 1)).2
        (x (2 * i + 1)) (x (2 * i)) := by rfl

/-- Loop invariant theorem for Bombelli's algorithm at every step `i ≤ n`:
`Y_i ^ 2 ≤ (x_{2n-1} ... x_{2i})_b < (Y_i + 1) ^ 2` and
`R_i = (x_{2n-1} ... x_{2i})_b - Y_i ^ 2`. -/
theorem bombelli_invariant_at {b n : ℕ} {x : ℕ → ℕ}
    (hx : ∀ j < 2 * n, x j < b) (i : ℕ) :
    ((bombelliIter b n x i).1 ^ 2 ≤ radixPrefix b n x i ∧
      radixPrefix b n x i < ((bombelliIter b n x i).1 + 1) ^ 2) ∧
      (bombelliIter b n x i).2 = radixPrefix b n x i - (bombelliIter b n x i).1 ^ 2 := by
  by_cases hge : n ≤ i
  · rw [bombelliIter_of_le b x hge, radixPrefix_of_le b x hge]
    simp
  · push Not at hge
    have ih := bombelli_invariant_at hx (i + 1)
    rw [bombelliIter_of_lt b x hge]
    have hd1 : x (2 * i + 1) < b := hx (2 * i + 1) (by omega)
    have hd0 : x (2 * i) < b := hx (2 * i) (by omega)
    have hstep := bombelli_step_invariant hd1 hd0 ih.1 ih.2 (radixPrefix_step b x hge)
    exact ⟨hstep.1, hstep.2.2⟩
termination_by n - i
decreasing_by omega

/-- Every digit `y_i = bombelliRootDigit b n x i` for `i < n` is a valid base-`b` digit
(`y_i < b`). -/
theorem bombelliRootDigit_lt_base {b n : ℕ} {x : ℕ → ℕ}
    (hx : ∀ j < 2 * n, x j < b) {i : ℕ} (hi : i < n) :
    bombelliRootDigit b n x i < b := by
  have ih := bombelli_invariant_at hx (i + 1)
  have hd1 : x (2 * i + 1) < b := hx (2 * i + 1) (by omega)
  have hd0 : x (2 * i) < b := hx (2 * i) (by omega)
  exact (bombelli_step_invariant hd1 hd0 ih.1 ih.2 (radixPrefix_step b x hi)).2.1

/-- When `0 < b` and the leading two-digit block `radixPair b x (n - 1)` is positive, every
partial root `(bombelliIter b n x i).1` for `i < n` is strictly positive. -/
theorem bombelliIter_partialRoot_pos {b n : ℕ} {x : ℕ → ℕ} (hb : 0 < b)
    (hx : ∀ j < 2 * n, x j < b) (htop : 0 < radixPair b x (n - 1)) {i : ℕ} (hi : i < n) :
    0 < (bombelliIter b n x i).1 := by
  have hinv := bombelli_invariant_at hx i
  have hpos := radixPrefix_pos_of_top_pos hb htop hi
  by_contra h0
  have h0' : (bombelliIter b n x i).1 = 0 := by omega
  rw [h0', zero_add, one_pow] at hinv
  omega

/-- When `1 ≤ n` and the leading two-digit block `radixPair b x (n - 1)` is positive, the most
significant root digit `bombelliRootDigit b n x (n - 1)` is strictly positive. -/
theorem bombelliRootDigit_top_pos {b n : ℕ} {x : ℕ → ℕ}
    (htop : 0 < radixPair b x (n - 1)) (hn : 1 ≤ n) :
    0 < bombelliRootDigit b n x (n - 1) := by
  rw [bombelliRootDigit_def, show n - 1 + 1 = n by omega, bombelliIter_self,
    bombelliDigit_zero_zero]
  have htop' : 0 < b * x (2 * (n - 1) + 1) + x (2 * (n - 1)) := by
    simpa [radixPair_def] using htop
  exact Nat.sqrt_pos.mpr htop'

/-- At every step `i ≤ n`, the partial root `Y_i` is the base-`b` evaluation
`(y_{n-1} ... y_i)_b = Nat.ofDigits b [y_i, ..., y_{n-1}]`. -/
theorem bombelli_partialRoot_ofDigits_eq (b n : ℕ) (x : ℕ → ℕ) (i : ℕ) :
    (bombelliIter b n x i).1 =
      Nat.ofDigits b ((List.range (n - i)).map (fun k ↦ bombelliRootDigit b n x (i + k))) := by
  generalize hm : n - i = m
  induction m generalizing i with
  | zero =>
    have hge : n ≤ i := Nat.le_of_sub_eq_zero hm
    rw [bombelliIter_of_le b x hge]
    simp
  | succ m ih =>
    have hlt : i < n := by omega
    have hm' : n - (i + 1) = m := by omega
    have hrec := ih (i + 1) hm'
    rw [bombelliIter_of_lt b x hlt, bombelliStep_def]
    dsimp only
    rw [← bombelliRootDigit_def, show m + 1 = 1 + m by omega, List.range_add, List.range_one,
      List.singleton_append, List.map_cons, Nat.add_zero, List.map_map, Nat.ofDigits_cons]
    have hmap : ((fun k ↦ bombelliRootDigit b n x (i + k)) ∘ fun k ↦ 1 + k) =
        fun k ↦ bombelliRootDigit b n x (i + 1 + k) := by
      ext k
      dsimp
      congr 1
      omega
    rw [hmap, ← hrec, Nat.add_comm]
    rfl

/-- The terminal partial root `Y_0` equals `(y_{n-1} ... y_0)_b`. -/
theorem bombelli_root_ofDigits_eq (b n : ℕ) (x : ℕ → ℕ) :
    (bombelliIter b n x 0).1 =
      Nat.ofDigits b ((List.range n).map (bombelliRootDigit b n x)) := by
  simpa using bombelli_partialRoot_ofDigits_eq b n x 0

/-- Bombelli's shift-and-subtract square-root function `Sqrt(X)`: given radix `b`, half-length `n`,
and a `2n`-place base-`b` digit sequence `x` representing `X = (x_{2n-1} ... x_0)_b`, returns
`(0, 0)` if `X = 0` and otherwise returns `(Y_0, R_0)` after running the first iteration and the
loop from `n - 2` downto `0`. -/
noncomputable def bombelliSqrt (b n : ℕ) (x : ℕ → ℕ) : ℕ × ℕ :=
  if radixPrefix b n x 0 = 0 then (0, 0)
  else bombelliIter b n x 0

theorem bombelliSqrt_def (b n : ℕ) (x : ℕ → ℕ) :
    bombelliSqrt b n x =
      if radixPrefix b n x 0 = 0 then (0, 0) else bombelliIter b n x 0 := by rfl

/-- The `if X = 0` early return in `bombelliSqrt` agrees with `bombelliIter b n x 0`. -/
@[simp, grind =] theorem bombelliSqrt_eq_bombelliIter {b n : ℕ} {x : ℕ → ℕ}
    (hx : ∀ j < 2 * n, x j < b) :
    bombelliSqrt b n x = bombelliIter b n x 0 := by
  rw [bombelliSqrt_def]
  split_ifs with h0
  · have hinv := bombelli_invariant_at hx 0
    rw [h0] at hinv
    have hY : (bombelliIter b n x 0).1 = 0 := by
      have := hinv.1.1
      nlinarith
    have hR : (bombelliIter b n x 0).2 = 0 := by
      rw [hinv.2, hY]
      simp
    exact Prod.ext hY.symm hR.symm
  · rfl

/-- **Soundness of Bombelli's Shift-and-Subtract Algorithm**:
For any radix `b ≥ 2` and any non-negative `2n`-place base-`b` integer
`X = (x_{2n-1} ... x_0)_b = radixPrefix b n x 0` with digits `x_j < b`, the output
`(Y, R) = bombelliSqrt b n x` satisfies:
1. `Y ^ 2 ≤ X ∧ X < (Y + 1) ^ 2` (so `Y = Nat.sqrt X`),
2. `R = X - Y ^ 2` (so `R = sqrtRemainder X`),
3. `Y = (y_{n-1} ... y_0)_b` where each digit `y_i = bombelliRootDigit b n x i < b`,
4. `R ≤ 2 * Y`, `R < b ^ (n + 1)`, and `(Nat.digits b R).length ≤ n + 1`
   (the remainder fits in `n + 1` base-`b` places). -/
theorem bombelliSqrt_sound {b n : ℕ} {x : ℕ → ℕ} (hb : 2 ≤ b)
    (hx : ∀ j < 2 * n, x j < b) :
    let X := radixPrefix b n x 0
    let YR := bombelliSqrt b n x
    (YR.1 ^ 2 ≤ X ∧ X < (YR.1 + 1) ^ 2) ∧
      YR.1 = Nat.sqrt X ∧
      YR.2 = X - YR.1 ^ 2 ∧
      YR.2 = sqrtRemainder X ∧
      YR.1 = Nat.ofDigits b ((List.range n).map (bombelliRootDigit b n x)) ∧
      (∀ i < n, bombelliRootDigit b n x i < b) ∧
      YR.2 < b ^ (n + 1) ∧
      YR.2 ≤ 2 * YR.1 ∧
      (Nat.digits b YR.2).length ≤ n + 1 := by
  have hb0 : 0 < b := by omega
  dsimp only
  rw [bombelliSqrt_eq_bombelliIter hx]
  have hinv := bombelli_invariant_at hx 0
  have hYeq : (bombelliIter b n x 0).1 = Nat.sqrt (radixPrefix b n x 0) :=
    (eq_sqrt_iff_sq_le_and_lt_succ_sq _ _).mpr hinv.1
  have hReq : (bombelliIter b n x 0).2 = sqrtRemainder (radixPrefix b n x 0) := by
    rw [hinv.2, hYeq, sqrtRemainder_def]
  have hXlt : radixPrefix b n x 0 < b ^ (2 * n) := by
    simpa using radixPrefix_lt_pow hb0 hx 0
  refine ⟨hinv.1, hYeq, hinv.2, hReq, bombelli_root_ofDigits_eq b n x,
    fun i hi ↦ bombelliRootDigit_lt_base hx hi, ?_, ?_, ?_⟩
  · rw [hReq]
    exact sqrtRemainder_lt_pow_succ hb hXlt
  · rw [hReq, hYeq]
    exact sqrtRemainder_le_two_mul_sqrt _
  · rw [hReq]
    exact sqrtRemainder_digits_length_le hb hXlt

end BombelliAlgorithm

end Papers.arxiv_2406_07751
