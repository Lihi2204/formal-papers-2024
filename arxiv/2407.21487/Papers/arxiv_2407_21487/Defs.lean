module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Hercher and Karl Fegert, "Triangular Numbers With a Single Repeated Digit",
arXiv:2407.21487v2 (submitted 2024-11-04, updated 2025-06-03), https://arxiv.org/abs/2407.21487,
published in Journal of Integer Sequences, Article 25.2.1, 2025. Original paper copyright (c) 2024
Christian Hercher and Karl Fegert, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or publisher is implied.
See README.md. -/

public import PaperLib.Data.Nat.Repdigit

/-!
# Triangular Numbers with a Single Repeated Digit: Definitions and Reduction

This module formalizes the basic definitions, square-completion reformulation, decimal-digit
characterizations, and verification of the six known solutions for triangular numbers whose decimal
representation consists of a single repeated digit (`T_k = d * (10^i - 1) / 9` with
`d ∈ {1, ..., 9}` and `i ≥ 1`), following Section 2 of Christian Hercher and Karl Fegert,
"Triangular Numbers With a Single Repeated Digit" (`arXiv:2407.21487v2`).

## Main declarations

* `Papers.arxiv_2407_21487.triangularRepdigitD`,
  `Papers.arxiv_2407_21487.triangularRepdigitD_def`:
  the square-completion quantity `D(d, i) = 1 + 8 * d * Nat.repunit 10 i`.
* `Papers.arxiv_2407_21487.triangularRepdigitD_zero`,
  `Papers.arxiv_2407_21487.triangularRepdigitD_one`,
  `Papers.arxiv_2407_21487.triangularRepdigitD_succ`,
  `Papers.arxiv_2407_21487.triangularRepdigitD_eq_div`,
  `Papers.arxiv_2407_21487.nine_mul_triangularRepdigitD`,
  `Papers.arxiv_2407_21487.odd_triangularRepdigitD`,
  `Papers.arxiv_2407_21487.nine_le_triangularRepdigitD`,
  `Papers.arxiv_2407_21487.triangularRepdigitD_modEq_ten`:
  arithmetic, closed-form, parity, lower-bound, and mod-10 properties of `D(d, i)`.
* `Papers.arxiv_2407_21487.polygonalNumber_three_eq_mul_repunit_iff_sq`,
  `Papers.arxiv_2407_21487.triangular_eq_mul_div_iff_sq`,
  `Papers.arxiv_2407_21487.exists_pos_polygonalNumber_three_eq_mul_repunit_iff_isSquare`,
  `Papers.arxiv_2407_21487.isRepdigit_ten_polygonalNumber_three_iff`,
  `Papers.arxiv_2407_21487.isRepdigit_ten_polygonalNumber_three_pos`,
  `Papers.arxiv_2407_21487.digits_ten_polygonalNumber_three_const_iff_isRepdigit`:
  equivalence between triangular decimal repdigits and perfect-square values of `D(d, i)`, and
  bridges to `Nat.IsRepdigit 10` and `Nat.digits 10`.
* `Papers.arxiv_2407_21487.polygonalNumber_three_one`,
  `Papers.arxiv_2407_21487.polygonalNumber_three_two`,
  `Papers.arxiv_2407_21487.polygonalNumber_three_three`,
  `Papers.arxiv_2407_21487.polygonalNumber_three_ten`,
  `Papers.arxiv_2407_21487.polygonalNumber_three_eleven`,
  `Papers.arxiv_2407_21487.polygonalNumber_three_thirtySix`,
  `Papers.arxiv_2407_21487.isRepdigit_ten_polygonalNumber_three_of_mem`,
  `Papers.arxiv_2407_21487.not_isRepdigit_ten_polygonalNumber_three_four`:
  explicit verification of the six known solutions `T_1 = 1`, `T_2 = 3`, `T_3 = 6`, `T_10 = 55`,
  `T_11 = 66`, `T_36 = 666`, together with the negative witness `T_4 = 10`.

## Source correspondence

* Section 2 ("Reduction and reformulation of the problem") of
  `main.tex`:
  * Display `T_k = k(k + 1) / 2 = d * (10^i - 1) / 9 ↔ (2k + 1)^2 = 8d * (10^i - 1) / 9 + 1`:
    `Papers.arxiv_2407_21487.polygonalNumber_three_eq_mul_repunit_iff_sq`,
    `Papers.arxiv_2407_21487.triangular_eq_mul_div_iff_sq`.
  * Definition `D := 1 + 8d * (10^i - 1) / 9` and equivalence with `D` being a perfect square:
    `Papers.arxiv_2407_21487.triangularRepdigitD`,
    `Papers.arxiv_2407_21487.triangularRepdigitD_eq_div`,
    `Papers.arxiv_2407_21487.exists_pos_polygonalNumber_three_eq_mul_repunit_iff_isSquare`.
  * Congruence `D ≡ 1 + 8d (mod 10)`: `Papers.arxiv_2407_21487.triangularRepdigitD_modEq_ten`.
  * Six known solutions `T_1 = 1`, `T_2 = 3`, `T_3 = 6`, `T_10 = 55`, `T_11 = 66`, `T_36 = 666`:
    `Papers.arxiv_2407_21487.polygonalNumber_three_one` through
    `Papers.arxiv_2407_21487.isRepdigit_ten_polygonalNumber_three_of_mem`.
-/

@[expose] public section

namespace Papers.arxiv_2407_21487

/-! ### Polygonal and Triangular Numbers -/

/-- The `k`-th `r`-gonal number, defined as `((r - 2) * k * (k - 1)) / 2 + k`. -/
def polygonalNumber (r k : ℕ) : ℕ :=
  ((r - 2) * k * (k - 1)) / 2 + k

/-- Closed-form identity `polygonalNumber 3 k = k * (k + 1) / 2` for triangular numbers. -/
theorem polygonalNumber_three_left (k : ℕ) :
    polygonalNumber 3 k = k * (k + 1) / 2 := by
  have h32 : 3 - 2 = 1 := rfl
  simp only [polygonalNumber, h32, Nat.one_mul]
  rcases k with _ | k
  · rfl
  · rw [Nat.add_sub_cancel]
    have h : (k + 1) * k + 2 * (k + 1) = (k + 1) * (k + 1 + 1) := by ring
    rw [← h, Nat.add_mul_div_left _ _ (by decide)]

/-! ### The Square-Completion Quantity `D(d, i)` -/

/-- The square-completion quantity `D(d, i) = 1 + 8 * d * Nat.repunit 10 i`, representing
`1 + 8d * (10^i - 1) / 9`. -/
def triangularRepdigitD (d i : ℕ) : ℕ :=
  1 + 8 * d * Nat.repunit 10 i

/-- Definitional expansion of `triangularRepdigitD`. -/
theorem triangularRepdigitD_def (d i : ℕ) :
    triangularRepdigitD d i = 1 + 8 * d * Nat.repunit 10 i :=
  rfl

/-- At length `i = 0`, `triangularRepdigitD d 0 = 1`. -/
@[simp, grind =]
theorem triangularRepdigitD_zero (d : ℕ) : triangularRepdigitD d 0 = 1 := by
  simp [triangularRepdigitD_def]

/-- At length `i = 1`, `triangularRepdigitD d 1 = 1 + 8 * d`. -/
@[simp, grind =]
theorem triangularRepdigitD_one (d : ℕ) : triangularRepdigitD d 1 = 1 + 8 * d := by
  simp [triangularRepdigitD_def]

/-- Horner recurrence for `triangularRepdigitD` upon incrementing the digit count `i`. -/
theorem triangularRepdigitD_succ (d i : ℕ) :
    triangularRepdigitD d (i + 1) = 1 + 8 * d + 80 * d * Nat.repunit 10 i := by
  rw [triangularRepdigitD_def, Nat.repunit_succ']
  ring

/-- Closed-form quotient expression `1 + 8 * d * ((10 ^ i - 1) / 9)` for
`triangularRepdigitD d i`. -/
theorem triangularRepdigitD_eq_div (d i : ℕ) :
    triangularRepdigitD d i = 1 + 8 * d * ((10 ^ i - 1) / 9) := by
  rw [triangularRepdigitD_def, Nat.repunit_eq_pow_sub_one_div (by decide : 2 ≤ 10) i]

/-- Clearing the denominator `9` gives
`9 * triangularRepdigitD d i + 8 * d = 8 * d * 10 ^ i + 9`. -/
theorem nine_mul_triangularRepdigitD (d i : ℕ) :
    9 * triangularRepdigitD d i + 8 * d = 8 * d * 10 ^ i + 9 := by
  have hrep : 9 * Nat.repunit 10 i = 10 ^ i - 1 := Nat.sub_one_mul_repunit 10 i
  have h10 : 1 ≤ 10 ^ i := Nat.one_le_pow i 10 (by decide)
  have hrep' : 9 * Nat.repunit 10 i + 1 = 10 ^ i := by omega
  rw [triangularRepdigitD_def]
  calc
    9 * (1 + 8 * d * Nat.repunit 10 i) + 8 * d
      = 8 * d * (9 * Nat.repunit 10 i + 1) + 9 := by ring
    _ = 8 * d * 10 ^ i + 9 := by rw [hrep']

/-- For every `d, i : ℕ`, `triangularRepdigitD d i` is odd. -/
theorem odd_triangularRepdigitD (d i : ℕ) : Odd (triangularRepdigitD d i) := by
  rw [triangularRepdigitD_def]
  exact ⟨4 * d * Nat.repunit 10 i, by ring⟩

/-- For positive `d` and `i`, `9 ≤ triangularRepdigitD d i`. -/
theorem nine_le_triangularRepdigitD {d i : ℕ} (hd : 1 ≤ d) (hi : 1 ≤ i) :
    9 ≤ triangularRepdigitD d i := by
  have hrep : 1 ≤ Nat.repunit 10 i := Nat.repunit_pos 10 hi
  have hprod : 1 ≤ d * Nat.repunit 10 i := Nat.mul_pos hd hrep
  rw [triangularRepdigitD_def, Nat.mul_assoc]
  omega

/-- For `1 ≤ i`, `triangularRepdigitD d i ≡ 1 + 8 * d [MOD 10]`. -/
theorem triangularRepdigitD_modEq_ten (d : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    triangularRepdigitD d i ≡ 1 + 8 * d [MOD 10] := by
  rw [triangularRepdigitD_def]
  have hrep : Nat.repunit 10 i ≡ 1 [MOD 10] := Nat.repunit_modEq_one hi (dvd_refl 10)
  have hmul : 8 * d * Nat.repunit 10 i ≡ 8 * d * 1 [MOD 10] := hrep.mul_left (8 * d)
  simpa using hmul.add_left 1

/-! ### Square-Completion Reformulation and Digit Characterizations -/

/-- A triangular number `polygonalNumber 3 k` equals `d * Nat.repunit 10 i` if and only if
`(2 * k + 1) ^ 2 = triangularRepdigitD d i`. -/
theorem polygonalNumber_three_eq_mul_repunit_iff_sq (k d i : ℕ) :
    polygonalNumber 3 k = d * Nat.repunit 10 i ↔
      (2 * k + 1) ^ 2 = triangularRepdigitD d i := by
  have h2 : 2 * polygonalNumber 3 k = k * (k + 1) := by
    rw [polygonalNumber_three_left]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have h8 : 8 * polygonalNumber 3 k + 1 = (2 * k + 1) ^ 2 := by
    have h4 : 8 * polygonalNumber 3 k = 4 * (2 * polygonalNumber 3 k) := by ring
    rw [h4, h2]
    ring
  rw [triangularRepdigitD_def, Nat.mul_assoc]
  constructor
  · intro hk
    rw [← h8, hk, Nat.add_comm]
  · intro hsq
    rw [← h8] at hsq
    omega

/-- Quotient form of the square-completion equivalence:
`k * (k + 1) / 2 = d * ((10 ^ i - 1) / 9)` if and only if
`(2 * k + 1) ^ 2 = 1 + 8 * d * ((10 ^ i - 1) / 9)`. -/
theorem triangular_eq_mul_div_iff_sq (k d i : ℕ) :
    k * (k + 1) / 2 = d * ((10 ^ i - 1) / 9) ↔
      (2 * k + 1) ^ 2 = 1 + 8 * d * ((10 ^ i - 1) / 9) := by
  rw [← polygonalNumber_three_left,
    ← Nat.repunit_eq_pow_sub_one_div (by decide : 2 ≤ 10) i,
    ← triangularRepdigitD_def]
  exact polygonalNumber_three_eq_mul_repunit_iff_sq k d i

/-- For `1 ≤ d` and `1 ≤ i`, there exists a positive integer `k` with
`polygonalNumber 3 k = d * Nat.repunit 10 i` if and only if `triangularRepdigitD d i` is a
perfect square. -/
theorem exists_pos_polygonalNumber_three_eq_mul_repunit_iff_isSquare {d i : ℕ}
    (hd : 1 ≤ d) (hi : 1 ≤ i) :
    (∃ k : ℕ, 1 ≤ k ∧ polygonalNumber 3 k = d * Nat.repunit 10 i) ↔
      IsSquare (triangularRepdigitD d i) := by
  constructor
  · rintro ⟨k, -, hk⟩
    have hsq := (polygonalNumber_three_eq_mul_repunit_iff_sq k d i).mp hk
    exact ⟨2 * k + 1, by rw [← sq, hsq]⟩
  · rintro ⟨m, hm⟩
    have hm_sq : m ^ 2 = triangularRepdigitD d i := by rw [sq, ← hm]
    have hodd_sq : Odd (m ^ 2) := hm_sq ▸ odd_triangularRepdigitD d i
    have hodd_m : Odd m := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | hodd_m
      · rcases hodd_sq with ⟨t, ht⟩
        have heven : (r + r) ^ 2 = 2 * (2 * r ^ 2) := by ring
        omega
      · exact hodd_m
    rcases hodd_m with ⟨k, rfl⟩
    have hD9 : 9 ≤ triangularRepdigitD d i := nine_le_triangularRepdigitD hd hi
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      simp at hm_sq
      omega
    exact ⟨k, hk_pos, (polygonalNumber_three_eq_mul_repunit_iff_sq k d i).mpr hm_sq⟩

/-- A triangular number `polygonalNumber 3 k` is a base-`10` repdigit if and only if it equals
`d * Nat.repunit 10 i` for some `1 ≤ d ≤ 9` and `1 ≤ i`. -/
theorem isRepdigit_ten_polygonalNumber_three_iff (k : ℕ) :
    Nat.IsRepdigit 10 (polygonalNumber 3 k) ↔
      ∃ d i : ℕ, 1 ≤ d ∧ d ≤ 9 ∧ 1 ≤ i ∧ polygonalNumber 3 k = d * Nat.repunit 10 i := by
  rw [Nat.isRepdigit_iff]
  constructor
  · rintro ⟨i, d, hi, hd1, hd10, hk⟩
    exact ⟨d, i, hd1, Nat.le_of_lt_succ hd10, hi, hk⟩
  · rintro ⟨d, i, hd1, hd9, hi, hk⟩
    exact ⟨i, d, hi, hd1, Nat.lt_succ_of_le hd9, hk⟩

/-- Every index `k` whose triangular number `polygonalNumber 3 k` is a base-`10` repdigit
satisfies `1 ≤ k`. -/
theorem isRepdigit_ten_polygonalNumber_three_pos {k : ℕ}
    (h : Nat.IsRepdigit 10 (polygonalNumber 3 k)) : 1 ≤ k := by
  have hpos : 0 < polygonalNumber 3 k := h.pos
  rcases k with _ | k
  · simp [polygonalNumber] at hpos
  · exact Nat.succ_pos k

/-- The decimal digit list `Nat.digits 10 (polygonalNumber 3 k)` is nonempty and constant if
and only if `polygonalNumber 3 k` is a base-`10` repdigit. -/
theorem digits_ten_polygonalNumber_three_const_iff_isRepdigit (k : ℕ) :
    (Nat.digits 10 (polygonalNumber 3 k) ≠ [] ∧
      ∃ d : ℕ, ∀ x ∈ Nat.digits 10 (polygonalNumber 3 k), x = d) ↔
      Nat.IsRepdigit 10 (polygonalNumber 3 k) :=
  (Nat.isRepdigit_iff_digits_nonempty_forall_eq (by decide : 2 ≤ 10)).symm

/-! ### Verification of the Six Known Solutions and a Negative Witness -/

/-- Evaluation `T_1 = 1`. -/
theorem polygonalNumber_three_one : polygonalNumber 3 1 = 1 := by
  rw [polygonalNumber_three_left]

/-- Evaluation `T_2 = 3`. -/
theorem polygonalNumber_three_two : polygonalNumber 3 2 = 3 := by
  rw [polygonalNumber_three_left]

/-- Evaluation `T_3 = 6`. -/
theorem polygonalNumber_three_three : polygonalNumber 3 3 = 6 := by
  rw [polygonalNumber_three_left]

/-- Evaluation `T_10 = 55`. -/
theorem polygonalNumber_three_ten : polygonalNumber 3 10 = 55 := by
  rw [polygonalNumber_three_left]

/-- Evaluation `T_11 = 66`. -/
theorem polygonalNumber_three_eleven : polygonalNumber 3 11 = 66 := by
  rw [polygonalNumber_three_left]

/-- Evaluation `T_36 = 666`. -/
theorem polygonalNumber_three_thirtySix : polygonalNumber 3 36 = 666 := by
  rw [polygonalNumber_three_left]

/-- Each of the six indices `k ∈ {1, 2, 3, 10, 11, 36}` is positive and yields a decimal repdigit
triangular number (`1, 3, 6, 55, 66, 666`). -/
theorem isRepdigit_ten_polygonalNumber_three_of_mem {k : ℕ}
    (hk : k ∈ ({1, 2, 3, 10, 11, 36} : Set ℕ)) :
    1 ≤ k ∧ Nat.IsRepdigit 10 (polygonalNumber 3 k) := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, (isRepdigit_ten_polygonalNumber_three_iff 1).mpr
      ⟨1, 1, by decide, by decide, by decide, ?_⟩⟩
    rw [polygonalNumber_three_one, Nat.repunit_one]
  · refine ⟨by decide, (isRepdigit_ten_polygonalNumber_three_iff 2).mpr
      ⟨3, 1, by decide, by decide, by decide, ?_⟩⟩
    rw [polygonalNumber_three_two, Nat.repunit_one]
  · refine ⟨by decide, (isRepdigit_ten_polygonalNumber_three_iff 3).mpr
      ⟨6, 1, by decide, by decide, by decide, ?_⟩⟩
    rw [polygonalNumber_three_three, Nat.repunit_one]
  · refine ⟨by decide, (isRepdigit_ten_polygonalNumber_three_iff 10).mpr
      ⟨5, 2, by decide, by decide, by decide, ?_⟩⟩
    rw [polygonalNumber_three_ten, Nat.repunit_succ', Nat.repunit_one]
  · refine ⟨by decide, (isRepdigit_ten_polygonalNumber_three_iff 11).mpr
      ⟨6, 2, by decide, by decide, by decide, ?_⟩⟩
    rw [polygonalNumber_three_eleven, Nat.repunit_succ', Nat.repunit_one]
  · refine ⟨by decide, (isRepdigit_ten_polygonalNumber_three_iff 36).mpr
      ⟨6, 3, by decide, by decide, by decide, ?_⟩⟩
    rw [polygonalNumber_three_thirtySix, Nat.repunit_succ', Nat.repunit_succ', Nat.repunit_one]

/-- Negative witness: `T_4 = 10` is not a base-`10` repdigit. -/
theorem not_isRepdigit_ten_polygonalNumber_three_four :
    ¬ Nat.IsRepdigit 10 (polygonalNumber 3 4) := by
  rw [← digits_ten_polygonalNumber_three_const_iff_isRepdigit 4]
  have hT4 : polygonalNumber 3 4 = 10 := by
    rw [polygonalNumber_three_left]
  rw [hT4]
  rintro ⟨-, d, hd⟩
  have h0 : 0 ∈ Nat.digits 10 10 := by decide
  have h1 : 1 ∈ Nat.digits 10 10 := by decide
  have hd0 := hd 0 h0
  have hd1 := hd 1 h1
  omega

end Papers.arxiv_2407_21487
