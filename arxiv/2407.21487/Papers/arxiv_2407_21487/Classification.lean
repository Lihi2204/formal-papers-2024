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

public import Papers.arxiv_2407_21487.PellCases
public import Papers.arxiv_2407_21487.Reduction

/-!
# Triangular Numbers with a Single Repeated Digit: Main Classification and Two-Digit Blocks

This module combines the modular eliminations of Section 2 (`Reduction`) and the Pell-equation
eliminations for `d ∈ {1, 5, 6}` of Section 3 (`PellCases`) to establish the complete
classification of triangular numbers whose base-`10` representation consists of a single repeated
digit (`1, 3, 6, 55, 66, 666`, corresponding to `T_1, T_2, T_3, T_10, T_11, T_36`), together
with explicit table/candidate verifications, compiling source-discrepancy counterexamples, and the
two-digit repeated-block Pell reduction from the concluding Remark of Christian Hercher and Karl
Fegert, "Triangular Numbers With a Single Repeated Digit" (`arXiv:2407.21487v2`).

## Main declarations

* `Papers.arxiv_2407_21487.table_one_residues`,
  `Papers.arxiv_2407_21487.triangularRepdigitD_small_values`,
  `Papers.arxiv_2407_21487.genPell_thirty_neg39_small_candidates`:
  explicit verification of Table 1 (`d = 1`, Case A, mod `5` and `7`), small-index evaluations of
  `D(d, i)` from Section 2, and small-orbit candidates `(X_n, Y_n)` (`n = 1, 2`) for `d = 6`,
  Case B (`x ^ 2 - 30 * y ^ 2 = -39`).
* `Papers.arxiv_2407_21487.not_triangular_repdigit_d_three_at_three`,
  `Papers.arxiv_2407_21487.d_five_case_a_r_one_counterexample`,
  `Papers.arxiv_2407_21487.not_isGenPellSolution_three_13_mul_three`:
  compiling witnesses for the source discrepancies (`T_3` vs `T_2` in `d = 3`, `r = 1` vs `r ≥ 2`
  in `d = 5` Case A, and `y = 3p` vs `y = p` in `d = 6` Case A).
* `Papers.arxiv_2407_21487.polygonalNumber_three_eq_mul_repunit_iff`,
  `Papers.arxiv_2407_21487.triangular_eq_mul_div_iff`,
  `Papers.arxiv_2407_21487.isRepdigit_ten_polygonalNumber_three_iff_mem`,
  `Papers.arxiv_2407_21487.triangular_isRepdigit_ten_iff_mem`,
  `Papers.arxiv_2407_21487.triangular_digits_ten_const_iff_mem`,
  `Papers.arxiv_2407_21487.triangular_repdigit_joint_witness`:
  the main classification theorem across repunit, quotient, `Nat.IsRepdigit 10`, value-set, and
  decimal-digit characterizations, plus joint intended-domain witnesses.
* `Papers.arxiv_2407_21487.polygonalNumber_three_eq_mul_repunit_100_iff_sq`,
  `Papers.arxiv_2407_21487.triangular_eq_mul_div_99_iff_sq`,
  `Papers.arxiv_2407_21487.polygonalNumber_three_eq_mul_repunit_100_iff_thirtyThree`,
  `Papers.arxiv_2407_21487.polygonalNumber_three_eq_mul_repunit_100_iff_genPell`,
  `Papers.arxiv_2407_21487.digits_ten_mul_repunit_100`,
  `Papers.arxiv_2407_21487.kafle_luca_togbe_two_digit_block_witnesses`:
  algebraic equivalences, decimal digit bridge, and concrete witnesses for the two-digit
  repeated-block generalized Pell reduction in the Remark.

## Source correspondence

* Section 1 & Abstract, Section 3 closing summary (`main.tex`):
  `Papers.arxiv_2407_21487.polygonalNumber_three_eq_mul_repunit_iff`,
  `Papers.arxiv_2407_21487.triangular_eq_mul_div_iff`,
  `Papers.arxiv_2407_21487.isRepdigit_ten_polygonalNumber_three_iff_mem`,
  `Papers.arxiv_2407_21487.triangular_isRepdigit_ten_iff_mem`,
  `Papers.arxiv_2407_21487.triangular_digits_ten_const_iff_mem`.
* Section 2 small values (`D = 9, 25, 41, 441, 49, 529, 5329, 65, 705`):
  `Papers.arxiv_2407_21487.triangularRepdigitD_small_values`.
* Section 3, `d = 1` Case A Table 1 (`\label{Tab_1A}`):
  `Papers.arxiv_2407_21487.table_one_residues`.
* Section 3, `d = 6` Case B small `r ≤ 3` candidates (`(x_1, y_1)`, `(x_2, y_2)`):
  `Papers.arxiv_2407_21487.genPell_thirty_neg39_small_candidates`.
* Section 3 Remark (`T_k = c * (100^i - 1) / 99 ↔ x^2 - 22c * y^2 = 1089 - 88c`):
  `Papers.arxiv_2407_21487.polygonalNumber_three_eq_mul_repunit_100_iff_sq`,
  `Papers.arxiv_2407_21487.triangular_eq_mul_div_99_iff_sq`,
  `Papers.arxiv_2407_21487.polygonalNumber_three_eq_mul_repunit_100_iff_thirtyThree`,
  `Papers.arxiv_2407_21487.polygonalNumber_three_eq_mul_repunit_100_iff_genPell`,
  `Papers.arxiv_2407_21487.digits_ten_mul_repunit_100`,
  `Papers.arxiv_2407_21487.kafle_luca_togbe_two_digit_block_witnesses`.
-/

@[expose] public section

namespace Papers.arxiv_2407_21487

/-! ### Auxiliary Evaluations, Table 1, and Small-Orbit Candidates -/

/-- Explicit verification of Table 1 (`d = 1`, Case A) residues modulo `5` and `7` for
`n = 0, ..., 6` along the `(3, 2)` orbit of `x ^ 2 - 2 * y ^ 2 = 1`. -/
theorem table_one_residues :
    List.map (fun n ↦ (Pell.genPellX 2 3 2 3 2 n % 5, Pell.genPellY 2 3 2 3 2 n % 5,
        Pell.genPellX 2 3 2 3 2 n % 7, Pell.genPellY 2 3 2 3 2 n % 7)) [0, 1, 2, 3, 4, 5, 6] =
      [(3, 2, 3, 2), (2, 2, 3, 5), (4, 0, 1, 0), (2, 3, 3, 2),
        (3, 3, 3, 5), (1, 0, 1, 0), (3, 2, 3, 2)] := by
  norm_num [Pell.genPellX_succ, Pell.genPellY_succ]

/-- Small-index evaluations of `triangularRepdigitD d i` across `d ∈ {1, 3, 5, 6, 8}` matching
Section 2 of the source paper. -/
theorem triangularRepdigitD_small_values :
    triangularRepdigitD 1 1 = 3 ^ 2 ∧
    triangularRepdigitD 3 1 = 5 ^ 2 ∧
    triangularRepdigitD 5 1 = 41 ∧
    triangularRepdigitD 5 2 = 21 ^ 2 ∧
    triangularRepdigitD 6 1 = 7 ^ 2 ∧
    triangularRepdigitD 6 2 = 23 ^ 2 ∧
    triangularRepdigitD 6 3 = 73 ^ 2 ∧
    triangularRepdigitD 8 1 = 65 ∧
    triangularRepdigitD 8 2 = 705 := by
  simp only [triangularRepdigitD_def, Nat.repunit_succ']
  decide

/-- Explicit values of `(X_n, Y_n)` at `n = 1, 2` along both orbits `(9, 2)` and `(21, 4)` of
`x ^ 2 - 30 * y ^ 2 = -39`, showing `Y_1, Y_2 ∉ {400, 4000}` and excluding `r ∈ {2, 3}` in
`d = 6`, Case B. -/
theorem genPell_thirty_neg39_small_candidates :
    (Pell.genPellX 30 11 2 9 2 1 = 219 ∧ Pell.genPellY 30 11 2 9 2 1 = 40) ∧
    (Pell.genPellX 30 11 2 9 2 2 = 4809 ∧ Pell.genPellY 30 11 2 9 2 2 = 878) ∧
    (Pell.genPellX 30 11 2 21 4 1 = 471 ∧ Pell.genPellY 30 11 2 21 4 1 = 86) ∧
    (Pell.genPellX 30 11 2 21 4 2 = 10341 ∧ Pell.genPellY 30 11 2 21 4 2 = 1888) := by
  norm_num [Pell.genPellX_succ, Pell.genPellY_succ]

/-! ### Source-Discrepancy Counterexamples -/

/-- Disproof for the `d = 3` index slip in Section 2 ("except for `T_3`"): `T_3 = 6` does not
have repeated decimal digit `3` for any `i ≥ 1`, whereas `T_2 = 3 = 3 * Nat.repunit 10 1`. -/
theorem not_triangular_repdigit_d_three_at_three :
    (∀ i : ℕ, 1 ≤ i → polygonalNumber 3 3 ≠ 3 * Nat.repunit 10 i) ∧
      polygonalNumber 3 2 = 3 * Nat.repunit 10 1 := by
  refine ⟨fun i hi h ↦ ?_, d_three_i_one_eq⟩
  have hki := (triangular_repdigit_d_three_iff hi (by decide : 1 ≤ 3)).mp h
  omega

/-- Counterexample for `d = 5`, Case A (`r ≥ 1` vs `r ≥ 2`): at `r = 1` (`i = 2`),
`2 * 10 ^ 1 = 20` fails `20 ≡ 0 [ZMOD 8]`, and `(p, r) = (21, 1)` yields a genuine solution
`(3 * 21, 2 * 10 ^ 1) = (63, 20)` to `x ^ 2 - 10 * y ^ 2 = -31` giving `T_10 = 55`. -/
theorem d_five_case_a_r_one_counterexample :
    1 ≤ (1 : ℕ) ∧ ¬ ((2 * (10 : ℤ) ^ 1) ≡ 0 [ZMOD 8]) ∧
      (21 : ℤ) ^ 2 = (triangularRepdigitD 5 (2 * 1) : ℤ) ∧
      Pell.IsGenPellSolution 10 (-31) (3 * 21) (2 * 10 ^ 1) ∧
      polygonalNumber 3 10 = 5 * Nat.repunit 10 2 := by
  refine ⟨le_rfl, by decide, ?_, ?_, ?_⟩
  · rw [triangularRepdigitD_def]
    decide
  · rw [Pell.isGenPellSolution_iff]
    decide
  · rw [polygonalNumber_three_ten, Nat.repunit_succ', Nat.repunit_one]

/-- Universal refutation of `y = 3 * p` in `d = 6`, Case A: for every `p ≥ 1` and `r : ℕ` with
`p ^ 2 = D(6, 2 * r)`, `(4 * 10 ^ r, p)` solves `x ^ 2 - 3 * y ^ 2 = 13` while
`(4 * 10 ^ r, 3 * p)` never does. -/
theorem not_isGenPellSolution_three_13_mul_three {p r : ℕ} (hp : 1 ≤ p)
    (hD : (p : ℤ) ^ 2 = (triangularRepdigitD 6 (2 * r) : ℤ)) :
    Pell.IsGenPellSolution 3 13 (4 * 10 ^ r) p ∧
      ¬ Pell.IsGenPellSolution 3 13 (4 * 10 ^ r) (3 * p) := by
  have hsol := (sq_eq_triangularRepdigitD_six_even_iff p r).mp hD
  refine ⟨hsol, fun h3 ↦ ?_⟩
  rw [Pell.isGenPellSolution_iff] at hsol h3
  have hp_pos : (1 : ℤ) ≤ p := by exact_mod_cast hp
  nlinarith

/-! ### Main Classification of Triangular Decimal Repdigits -/

/-- **Main digit-and-length classification**: for `1 ≤ d ≤ 9` and `1 ≤ i`, a triangular number
`Nat.polygonalNumber 3 k` equals `d * Nat.repunit 10 i` if and only if `(k, d, i)` is one of
`(1, 1, 1)`, `(2, 3, 1)`, `(3, 6, 1)`, `(10, 5, 2)`, `(11, 6, 2)`, or `(36, 6, 3)`. -/
theorem polygonalNumber_three_eq_mul_repunit_iff {k d i : ℕ}
    (hd1 : 1 ≤ d) (hd9 : d ≤ 9) (hi : 1 ≤ i) :
    polygonalNumber 3 k = d * Nat.repunit 10 i ↔
      (k = 1 ∧ d = 1 ∧ i = 1) ∨ (k = 2 ∧ d = 3 ∧ i = 1) ∨
      (k = 3 ∧ d = 6 ∧ i = 1) ∨ (k = 10 ∧ d = 5 ∧ i = 2) ∨
      (k = 11 ∧ d = 6 ∧ i = 2) ∨ (k = 36 ∧ d = 6 ∧ i = 3) := by
  constructor
  · intro hk_eq
    have hpos : 0 < polygonalNumber 3 k := by
      rw [hk_eq]
      exact Nat.mul_pos hd1 (Nat.repunit_pos 10 hi)
    have hk1 : 1 ≤ k := by
      rcases k with _ | m
      · rw [polygonalNumber_three_left] at hpos
        simp at hpos
      · exact Nat.succ_pos m
    interval_cases d
    · obtain ⟨rfl, rfl⟩ := (triangular_repdigit_d_one_iff hi hk1).mp hk_eq
      exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact absurd hk_eq
        (no_triangular_repdigit_of_mem_two_four_seven_nine (by simp) hi)
    · obtain ⟨rfl, rfl⟩ := (triangular_repdigit_d_three_iff hi hk1).mp hk_eq
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact absurd hk_eq
        (no_triangular_repdigit_of_mem_two_four_seven_nine (by simp) hi)
    · obtain ⟨rfl, rfl⟩ := (triangular_repdigit_d_five_iff hi hk1).mp hk_eq
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    · rcases (triangular_repdigit_d_six_iff hi hk1).mp hk_eq with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
    · exact absurd hk_eq
        (no_triangular_repdigit_of_mem_two_four_seven_nine (by simp) hi)
    · exact absurd hk_eq (no_triangular_repdigit_d_eight hi k)
    · exact absurd hk_eq
        (no_triangular_repdigit_of_mem_two_four_seven_nine (by simp) hi)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rw [polygonalNumber_three_one, Nat.repunit_one, Nat.one_mul]
    · exact d_three_i_one_eq
    · rw [polygonalNumber_three_three, Nat.repunit_one, Nat.mul_one]
    · rw [polygonalNumber_three_ten, Nat.repunit_succ', Nat.repunit_one]
    · rw [polygonalNumber_three_eleven, Nat.repunit_succ', Nat.repunit_one]
    · rw [polygonalNumber_three_thirtySix, Nat.repunit_succ', Nat.repunit_succ',
        Nat.repunit_one]

/-- Quotient form of the main classification: for `1 ≤ d ≤ 9` and `1 ≤ i`,
`k * (k + 1) / 2 = d * ((10 ^ i - 1) / 9)` holds if and only if `(k, d, i)` is one of the six
solutions `(1, 1, 1)`, `(2, 3, 1)`, `(3, 6, 1)`, `(10, 5, 2)`, `(11, 6, 2)`, or
`(36, 6, 3)`. -/
theorem triangular_eq_mul_div_iff {k d i : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) (hi : 1 ≤ i) :
    k * (k + 1) / 2 = d * ((10 ^ i - 1) / 9) ↔
      (k = 1 ∧ d = 1 ∧ i = 1) ∨ (k = 2 ∧ d = 3 ∧ i = 1) ∨
      (k = 3 ∧ d = 6 ∧ i = 1) ∨ (k = 10 ∧ d = 5 ∧ i = 2) ∨
      (k = 11 ∧ d = 6 ∧ i = 2) ∨ (k = 36 ∧ d = 6 ∧ i = 3) := by
  rw [← polygonalNumber_three_left,
    ← Nat.repunit_eq_pow_sub_one_div (by decide : 2 ≤ 10) i]
  exact polygonalNumber_three_eq_mul_repunit_iff hd1 hd9 hi

/-- **Main index classification**: the triangular number `polygonalNumber 3 k` is a decimal
repdigit (`Nat.IsRepdigit 10`) if and only if `k ∈ ({1, 2, 3, 10, 11, 36} : Set ℕ)`. -/
theorem isRepdigit_ten_polygonalNumber_three_iff_mem (k : ℕ) :
    Nat.IsRepdigit 10 (polygonalNumber 3 k) ↔ k ∈ ({1, 2, 3, 10, 11, 36} : Set ℕ) := by
  constructor
  · intro hk
    rcases (isRepdigit_ten_polygonalNumber_three_iff k).mp hk with ⟨d, i, hd1, hd9, hi, heq⟩
    rcases (polygonalNumber_three_eq_mul_repunit_iff hd1 hd9 hi).mp heq with
      ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;>
      simp
  · intro hk
    exact (isRepdigit_ten_polygonalNumber_three_of_mem hk).2

/-- **Main theorem (value form)**: a natural number `n` is both a positive-index triangular number
(`1 ≤ k`) and a base-`10` repdigit (`Nat.IsRepdigit 10 n`) if and only if
`n ∈ ({1, 3, 6, 55, 66, 666} : Set ℕ)`. -/
theorem triangular_isRepdigit_ten_iff_mem (n : ℕ) :
    (∃ k : ℕ, 1 ≤ k ∧ n = polygonalNumber 3 k) ∧ Nat.IsRepdigit 10 n ↔
      n ∈ ({1, 3, 6, 55, 66, 666} : Set ℕ) := by
  constructor
  · rintro ⟨⟨k, -, rfl⟩, hrep⟩
    have hmem := (isRepdigit_ten_polygonalNumber_three_iff_mem k).mp hrep
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [polygonalNumber_three_one]
    · simp [polygonalNumber_three_two]
    · simp [polygonalNumber_three_three]
    · simp [polygonalNumber_three_ten]
    · simp [polygonalNumber_three_eleven]
    · simp [polygonalNumber_three_thirtySix]
  · intro hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨1, le_rfl, polygonalNumber_three_one.symm⟩,
        polygonalNumber_three_one ▸ (isRepdigit_ten_polygonalNumber_three_of_mem (by simp)).2⟩
    · exact ⟨⟨2, by decide, polygonalNumber_three_two.symm⟩,
        polygonalNumber_three_two ▸ (isRepdigit_ten_polygonalNumber_three_of_mem (by simp)).2⟩
    · exact ⟨⟨3, by decide, polygonalNumber_three_three.symm⟩,
        polygonalNumber_three_three ▸ (isRepdigit_ten_polygonalNumber_three_of_mem (by simp)).2⟩
    · exact ⟨⟨10, by decide, polygonalNumber_three_ten.symm⟩,
        polygonalNumber_three_ten ▸ (isRepdigit_ten_polygonalNumber_three_of_mem (by simp)).2⟩
    · exact ⟨⟨11, by decide, polygonalNumber_three_eleven.symm⟩,
        polygonalNumber_three_eleven ▸ (isRepdigit_ten_polygonalNumber_three_of_mem (by simp)).2⟩
    · exact ⟨⟨36, by decide, polygonalNumber_three_thirtySix.symm⟩,
        polygonalNumber_three_thirtySix ▸ (isRepdigit_ten_polygonalNumber_three_of_mem (by simp)).2⟩

/-- **Main theorem (decimal digit-list form)**: a natural number `n` is a positive-index
triangular number with a nonempty constant list of decimal digits `Nat.digits 10 n` if and only if
`n ∈ ({1, 3, 6, 55, 66, 666} : Set ℕ)`. -/
theorem triangular_digits_ten_const_iff_mem (n : ℕ) :
    (∃ k : ℕ, 1 ≤ k ∧ n = polygonalNumber 3 k) ∧
      Nat.digits 10 n ≠ [] ∧ (∃ d : ℕ, ∀ x ∈ Nat.digits 10 n, x = d) ↔
      n ∈ ({1, 3, 6, 55, 66, 666} : Set ℕ) := by
  rw [(Nat.isRepdigit_iff_digits_nonempty_forall_eq (by decide : 2 ≤ 10)).symm]
  exact triangular_isRepdigit_ten_iff_mem n

/-- Joint intended-domain witness verifying all six triangular decimal repdigits (`1, 3, 6, 55,
66, 666`) alongside positive non-repdigit triangular witnesses (`T_4 = 10`, `T_9 = 45`) and `0`. -/
theorem triangular_repdigit_joint_witness :
    (∀ n ∈ ({1, 3, 6, 55, 66, 666} : Set ℕ),
      (∃ k : ℕ, 1 ≤ k ∧ n = polygonalNumber 3 k) ∧ Nat.IsRepdigit 10 n) ∧
    (¬ Nat.IsRepdigit 10 (polygonalNumber 3 4) ∧
      ¬ Nat.IsRepdigit 10 (polygonalNumber 3 9) ∧
      ¬ Nat.IsRepdigit 10 (polygonalNumber 3 0)) := by
  refine ⟨fun n hn ↦ (triangular_isRepdigit_ten_iff_mem n).mpr hn,
    not_isRepdigit_ten_polygonalNumber_three_four, ?_, ?_⟩
  · rw [isRepdigit_ten_polygonalNumber_three_iff_mem]
    decide
  · rw [isRepdigit_ten_polygonalNumber_three_iff_mem]
    decide

/-! ### Remark: Repeated Two-Digit Blocks -/

/-- First equivalence of the Section 3 Remark: `T_k = c * R_{100}(i)` iff
`(2 * k + 1) ^ 2 = 8 * c * R_{100}(i) + 1`. -/
theorem polygonalNumber_three_eq_mul_repunit_100_iff_sq (k c i : ℕ) :
    polygonalNumber 3 k = c * Nat.repunit 100 i ↔
      (2 * k + 1) ^ 2 = 8 * c * Nat.repunit 100 i + 1 := by
  have h2 : 2 * polygonalNumber 3 k = k * (k + 1) := by
    rw [polygonalNumber_three_left]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have h8 : 8 * polygonalNumber 3 k + 1 = (2 * k + 1) ^ 2 := by
    have h4 : 8 * polygonalNumber 3 k = 4 * (2 * polygonalNumber 3 k) := by ring
    rw [h4, h2]
    ring
  rw [Nat.mul_assoc]
  constructor
  · intro hk
    rw [← h8, hk]
  · intro hsq
    rw [← h8] at hsq
    omega

/-- Quotient form of the first Remark equivalence: `k * (k + 1) / 2 = c * ((100 ^ i - 1) / 99)`
if and only if `(2 * k + 1) ^ 2 = 8 * c * ((100 ^ i - 1) / 99) + 1`. -/
theorem triangular_eq_mul_div_99_iff_sq (k c i : ℕ) :
    k * (k + 1) / 2 = c * ((100 ^ i - 1) / 99) ↔
      (2 * k + 1) ^ 2 = 8 * c * ((100 ^ i - 1) / 99) + 1 := by
  rw [← polygonalNumber_three_left,
    ← Nat.repunit_eq_pow_sub_one_div (by decide : 2 ≤ 100) i]
  exact polygonalNumber_three_eq_mul_repunit_100_iff_sq k c i

private lemma ninetyNine_mul_repunit_100_add_one (i : ℕ) :
    99 * (Nat.repunit 100 i : ℤ) + 1 = (100 : ℤ) ^ i := by
  have hnat : 99 * Nat.repunit 100 i = 100 ^ i - 1 := Nat.sub_one_mul_repunit 100 i
  have h100 : 1 ≤ 100 ^ i := Nat.one_le_pow i 100 (by decide)
  exact_mod_cast (by omega : 99 * Nat.repunit 100 i + 1 = 100 ^ i)

/-- Second equivalence of the Section 3 Remark: `T_k = c * R_{100}(i)` iff
`(33 * (2k + 1)) ^ 2 = 88 * c * 100 ^ i + 1089 - 88 * c`. -/
theorem polygonalNumber_three_eq_mul_repunit_100_iff_thirtyThree (k c i : ℕ) :
    polygonalNumber 3 k = c * Nat.repunit 100 i ↔
      (33 * (2 * (k : ℤ) + 1)) ^ 2 =
        88 * (c : ℤ) * 100 ^ i + 1089 - 88 * (c : ℤ) := by
  rw [polygonalNumber_three_eq_mul_repunit_100_iff_sq]
  have h99 := ninetyNine_mul_repunit_100_add_one i
  constructor
  · intro hnat
    have hz : (2 * (k : ℤ) + 1) ^ 2 = 8 * (c : ℤ) * (Nat.repunit 100 i : ℤ) + 1 := by
      exact_mod_cast hnat
    linear_combination 1089 * hz + 88 * (c : ℤ) * h99
  · intro hz
    have h1089 : 1089 * (2 * (k : ℤ) + 1) ^ 2 =
        1089 * (8 * (c : ℤ) * (Nat.repunit 100 i : ℤ) + 1) := by
      linear_combination hz - 88 * (c : ℤ) * h99
    have hzeq : (2 * (k : ℤ) + 1) ^ 2 = 8 * (c : ℤ) * (Nat.repunit 100 i : ℤ) + 1 := by
      omega
    exact_mod_cast hzeq

/-- Third equivalence of the Section 3 Remark: `T_k = c * R_{100}(i)` iff `(33 * (2k + 1), 2 *
10 ^ i)` solves the generalized Pell equation `x ^ 2 - 22c * y ^ 2 = 1089 - 88c`. -/
theorem polygonalNumber_three_eq_mul_repunit_100_iff_genPell (k c i : ℕ) :
    polygonalNumber 3 k = c * Nat.repunit 100 i ↔
      Pell.IsGenPellSolution (22 * c) (1089 - 88 * c) (33 * (2 * k + 1)) (2 * 10 ^ i) := by
  rw [polygonalNumber_three_eq_mul_repunit_100_iff_thirtyThree, Pell.isGenPellSolution_iff]
  have hpow : (88 : ℤ) * (c : ℤ) * (100 : ℤ) ^ i =
      22 * (c : ℤ) * (2 * (10 : ℤ) ^ i) ^ 2 := by
    rw [show (100 : ℤ) = 10 ^ 2 by norm_num, ← pow_mul, mul_comm 2 i, pow_mul]
    ring
  constructor
  · intro h
    linear_combination h + hpow
  · intro h
    linear_combination h - hpow

/-- Decimal digit expansion of a two-digit repeated block `c * Nat.repunit 100 i` for
`10 ≤ c ≤ 99` and `1 ≤ i`. -/
theorem digits_ten_mul_repunit_100 {c i : ℕ} (hc10 : 10 ≤ c) (hc99 : c ≤ 99) (hi : 1 ≤ i) :
    Nat.digits 10 (c * Nat.repunit 100 i) = (List.replicate i [c % 10, c / 10]).flatten := by
  let L : List ℕ := [c % 10, c / 10]
  have hof : Nat.ofDigits 10 L = c := by
    simp only [L, Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero]
    omega
  have hpow : (10 : ℕ) ^ L.length = 100 := by
    simp [L]
  have hL : L ≠ [] := by simp [L]
  have hLt : ∀ d ∈ L, d < 10 := by
    intro d hd
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> omega
  have hLast : L.getLast hL ≠ 0 := by
    simp only [L, List.getLast_cons_cons, List.getLast_singleton]
    omega
  have hmain := Nat.digits_ofDigits_mul_repunit_pow (b := 10) (i := i) (L := L)
    (by decide) hi hL hLt hLast
  simpa [hof, hpow] using hmain

/-- Concrete witnesses for the two-digit repeated-block Remark (`T_4 = 10`, `T_100 = 5050`,
`T_101 = 5151`, and the generalized Pell solution for `c = 50, i = 2`). -/
theorem kafle_luca_togbe_two_digit_block_witnesses :
    polygonalNumber 3 4 = 10 * Nat.repunit 100 1 ∧
    polygonalNumber 3 100 = 50 * Nat.repunit 100 2 ∧
    polygonalNumber 3 101 = 51 * Nat.repunit 100 2 ∧
    Pell.IsGenPellSolution (22 * 50) (1089 - 88 * 50) (33 * (2 * 100 + 1)) (2 * 10 ^ 2) := by
  have h10 : polygonalNumber 3 4 = 10 * Nat.repunit 100 1 := by
    rw [polygonalNumber_three_left, Nat.repunit_one]
  have h5050 : polygonalNumber 3 100 = 50 * Nat.repunit 100 2 := by
    rw [polygonalNumber_three_left, Nat.repunit_succ', Nat.repunit_one]
  have h5151 : polygonalNumber 3 101 = 51 * Nat.repunit 100 2 := by
    rw [polygonalNumber_three_left, Nat.repunit_succ', Nat.repunit_one]
  refine ⟨h10, h5050, h5151, ?_⟩
  exact (polygonalNumber_three_eq_mul_repunit_100_iff_genPell 100 50 2).mp h5050

end Papers.arxiv_2407_21487
