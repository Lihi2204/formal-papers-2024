module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eudes Antonio Costa and Ronaldo Antônio Santos, "Reverse Divisors and Magic Numbers",
arXiv:2404.06656 (v1), https://arxiv.org/abs/2404.06656v1 (DOI: 10.2478/rmm-2025-0012).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Data.Nat.Repunit
public import Papers.arxiv_2404_06656.Codes
public import Papers.arxiv_2404_06656.Defs
public import Papers.arxiv_2404_06656.ReverseDivisors

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Magic Reverse Divisors

This module formalizes Section 4 ("Magic reverse divisors") of Costa and Santos's paper
"Reverse Divisors and Magic Numbers" (`arXiv:2404.06656v1`) under standard Lean axioms. We prove
that every `9`-multiplier single-block reverse divisor `11 * (10 ^ n - 1)` (`n > 1`) is a Ball
magic number, establish the unconditional `k = 4` obstruction ruling out Ball magic reverse
divisors with multiplier `4` (showing every Ball magic reverse divisor satisfies `B + revNum B =
10 * B`), derive additive and multiplicative Ball-magic decompositions of `11 * (10 ^ n - 1)`
and `11 * (10 ^ (2 ^ n) - 1)`, and characterize the Ball-magic and reverse-divisor properties of
`1089 * undulating n` and `2178 * undulating n`.

## Main declarations

- Magic reverse-divisor family and `k = 4` obstruction:
  `Papers.arxiv_2404_06656.isBallMagic_eleven_mul_pow_sub_one`,
  `Papers.arxiv_2404_06656.isReverseDivisor_and_isBallMagic_eleven_mul_pow_sub_one`,
  `Papers.arxiv_2404_06656.not_isBallMagic_of_isReverseDivisorWith_four`,
  `Papers.arxiv_2404_06656.isReverseDivisorWith_nine_of_isBallMagic_of_isReverseDivisor`,
  `Papers.arxiv_2404_06656.add_revNum_eq_ten_mul_of_isBallMagic_of_isReverseDivisor`,
  `Papers.arxiv_2404_06656.exists_ballMagic_two_mul_eq_twentyTwo_mul_pow_sub_one`.
- Additive decomposition into two Ball magic numbers:
  `Papers.arxiv_2404_06656.ten_dvd_of_isCode`,
  `Papers.arxiv_2404_06656.isBallMagic_of_isCode_div_ten`,
  `Papers.arxiv_2404_06656.ten_dvd_of_isExtendedCode`,
  `Papers.arxiv_2404_06656.exists_ballMagic_add_eq_eleven_mul_pow_sub_one`.
- Dyadic product factorization and Ball-magic divisor lower bound:
  `Papers.arxiv_2404_06656.ten_pow_two_pow_sub_one_eq_nine_mul_prod`,
  `Papers.arxiv_2404_06656.eleven_mul_ten_pow_two_pow_sub_one_eq_99_mul_prod`,
  `Papers.arxiv_2404_06656.exists_ballMagic_divisors_card_ge`.
- Undulating multiples of `1089` and `2178`:
  `Papers.arxiv_2404_06656.isBallMagic_1089_mul_undulating`,
  `Papers.arxiv_2404_06656.isReverseDivisorWith_nine_1089_mul_undulating`,
  `Papers.arxiv_2404_06656.isReverseDivisor_1089_mul_undulating`,
  `Papers.arxiv_2404_06656.isReverseDivisorWith_four_2178_mul_undulating`,
  `Papers.arxiv_2404_06656.isReverseDivisor_2178_mul_undulating`.
- Section 4 worked examples:
  `Papers.arxiv_2404_06656.example_sum_1099989`,
  `Papers.arxiv_2404_06656.example_EDNM`,
  `Papers.arxiv_2404_06656.example_EMult`,
  `Papers.arxiv_2404_06656.example_divisors_1099999989`.

## Source correspondence

- Section 4 (`\ref{SDRM}`):
  - Theorem `\ref{TDRM}`: `isBallMagic_eleven_mul_pow_sub_one`,
    `isReverseDivisor_and_isBallMagic_eleven_mul_pow_sub_one`.
  - First Corollary after `\ref{TDRM}`: `not_isBallMagic_of_isReverseDivisorWith_four`,
    `isReverseDivisorWith_nine_of_isBallMagic_of_isReverseDivisor`,
    `add_revNum_eq_ten_mul_of_isBallMagic_of_isReverseDivisor`.
  - Second Corollary after `\ref{TDRM}`:
    `exists_ballMagic_two_mul_eq_twentyTwo_mul_pow_sub_one`.
  - Additive-decomposition Theorem: `ten_dvd_of_isCode`, `isBallMagic_of_isCode_div_ten`,
    `ten_dvd_of_isExtendedCode`, `exists_ballMagic_add_eq_eleven_mul_pow_sub_one`.
  - Examples (including `\ref{EDNM}` and `\ref{EMult}`): `example_sum_1099989`, `example_EDNM`,
    `example_EMult`.
  - Theorem `\ref{reversomagico}` and following example: `ten_pow_two_pow_sub_one_eq_nine_mul_prod`,
    `eleven_mul_ten_pow_two_pow_sub_one_eq_99_mul_prod`, `exists_ballMagic_divisors_card_ge`,
    `example_divisors_1099999989`.
  - Proposition `\ref{PUZm}`: `isBallMagic_1089_mul_undulating`.
  - Theorem `\ref{TUZ}`: `isReverseDivisorWith_nine_1089_mul_undulating`,
    `isReverseDivisor_1089_mul_undulating`.
  - Final Corollary: `isReverseDivisorWith_four_2178_mul_undulating`,
    `isReverseDivisor_2178_mul_undulating`.

## Formalization Notes

- In the proof of the first Corollary after Theorem `\ref{TDRM}` (`arXiv:2404.06656v1`, lines
  1024–1026), the text assumes every Ball magic reverse divisor belongs to the single-block family
  `11 * (10 ^ n - 1)`. The statement `B + revNum B = 10 * B` nevertheless holds unconditionally for
  every Ball magic reverse divisor, because every `4`-multiplier reverse divisor ends in `78`
  whereas every Ball magic number `99 * m` with binary-digit quotient `m` has residue in
  `{0, 89, 90, 99} (mod 100)` (`not_isBallMagic_of_isReverseDivisorWith_four`,
  `add_revNum_eq_ten_mul_of_isBallMagic_of_isReverseDivisor`).
- In the first worked example of Section 4 (`arXiv:2404.06656v1`, line 1057), the second summand
  is printed as `B_2 = 10989 = 99 × 1110`, missing a trailing zero; the true product is
  `99 * 1110 = 109890`, giving `1099989 = 990099 + 109890` (`example_sum_1099989`).
- In the proof of Theorem `\ref{reversomagico}` (`arXiv:2404.06656v1`, lines 1092 and 1096),
  parentheses are omitted in `11 × 10^{2^n} - 1` and intermediate text writes `(10^{2^n} - 1)`
  and `B_m = 11 × (10^{2^m} - 1)` before stating the intended Ball magic divisors
  `B_m = 99 × (10^{2^m} + 1)` (`0 ≤ m ≤ n - 1`); the theorem statement itself holds as stated
  (`exists_ballMagic_divisors_card_ge`).
-/

public section

namespace Papers.arxiv_2404_06656

/-! ### Part 1: Magic reverse divisors and the `k = 4` obstruction -/

/-- For every `n > 1`, `11 * (10 ^ n - 1)` is a Ball magic number. -/
theorem isBallMagic_eleven_mul_pow_sub_one {n : ℕ} (hn : 1 < n) :
    IsBallMagic (11 * (10 ^ n - 1)) := by
  rw [eleven_mul_pow_sub_one_eq_99_mul_baseRepunit]
  exact isBallMagic_99_mul_repunit (by omega)

/-- For every `n > 1`, `11 * (10 ^ n - 1)` is simultaneously a reverse divisor and a Ball magic
number. -/
theorem isReverseDivisor_and_isBallMagic_eleven_mul_pow_sub_one {n : ℕ} (hn : 1 < n) :
    IsReverseDivisor (11 * (10 ^ n - 1)) ∧ IsBallMagic (11 * (10 ^ n - 1)) :=
  ⟨isReverseDivisor_eleven_mul_pow_sub_one hn, isBallMagic_eleven_mul_pow_sub_one hn⟩

/-- No reverse divisor with multiplier `4` is a Ball magic number. -/
theorem not_isBallMagic_of_isReverseDivisorWith_four {x : ℕ} (h : IsReverseDivisorWith 4 x) :
    ¬ IsBallMagic x := by
  intro hM
  rcases hM.exists_binary_quotient with ⟨m, rfl, hbin⟩
  have h0 : digit m 0 ≤ 1 := hbin 0
  have h1 : digit m 1 ≤ 1 := hbin 1
  have hm100 : m % 100 = 10 * digit m 1 + digit m 0 := by
    rw [digit_def, digit_def]
    omega
  have hx100 : (99 * m) % 100 = 78 := h.mod_hundred_of_four
  have hmod : (99 * m) % 100 = (99 * (m % 100)) % 100 := by
    rw [Nat.mul_mod, Nat.mod_eq_of_lt (by decide : 99 < 100)]
  omega

/-- Every number that is both a Ball magic number and a reverse divisor has multiplier `9`. -/
theorem isReverseDivisorWith_nine_of_isBallMagic_of_isReverseDivisor {B : ℕ} (hM : IsBallMagic B)
    (hR : IsReverseDivisor B) : IsReverseDivisorWith 9 B := by
  rcases (isReverseDivisor_iff B).mp hR with h4 | h9
  · exact absurd hM (not_isBallMagic_of_isReverseDivisorWith_four h4)
  · exact h9

/-- Unconditionally, every number `B` that is both a Ball magic number and a reverse divisor
satisfies `B + revNum B = 10 * B`. -/
theorem add_revNum_eq_ten_mul_of_isBallMagic_of_isReverseDivisor {B : ℕ} (hM : IsBallMagic B)
    (hR : IsReverseDivisor B) : B + revNum B = 10 * B := by
  have h9 := isReverseDivisorWith_nine_of_isBallMagic_of_isReverseDivisor hM hR
  rw [h9.revNum_eq_mul]
  ring

/-- For every `n > 1`, the `4`-multiplier reverse divisor `22 * (10 ^ n - 1)` is twice a Ball magic
number. -/
theorem exists_ballMagic_two_mul_eq_twentyTwo_mul_pow_sub_one {n : ℕ} (hn : 1 < n) :
    ∃ B, IsBallMagic B ∧ 22 * (10 ^ n - 1) = 2 * B :=
  ⟨11 * (10 ^ n - 1), isBallMagic_eleven_mul_pow_sub_one hn, by ring⟩

/-! ### Part 2: Additive decomposition of `11 * (10 ^ n - 1)` into two Ball magic numbers -/

/-- Every borrow code is divisible by `10`. -/
theorem ten_dvd_of_isCode {Z : ℕ} (h : IsCode Z) : 10 ∣ Z := by
  rcases (isCode_def Z).mp h with ⟨z, hz, rfl⟩
  rcases (isWebsterCode_def z).mp hz.isWebsterCode with ⟨hlen, hbin, _, hlast, _, _⟩
  have hlt10 : ∀ d ∈ z, d < 10 := fun d hd ↦ by
    rcases hbin d hd with rfl | rfl <;> decide
  have hdig := digit_fromDigitsMSB hlt10 (i := 0) (by omega)
  have h0 : z[z.length - 1]'(by omega) = 0 := by
    have he := List.getElem?_eq_getElem (by omega : z.length - 1 < z.length)
    rw [hlast] at he
    exact Option.some.inj he.symm
  simp only [Nat.sub_zero, digit_def, pow_zero, Nat.div_one] at hdig
  rw [h0] at hdig
  exact Nat.dvd_of_mod_eq_zero hdig

/-- If `Z` is a borrow code, then `99 * (Z / 10)` is a Ball magic number. -/
theorem isBallMagic_of_isCode_div_ten {Z : ℕ} (h : IsCode Z) : IsBallMagic (99 * (Z / 10)) :=
  isBallMagic_of_isExtendedCode_div_ten h.isExtendedCode

/-- Every extended borrow code is divisible by `10`. -/
theorem ten_dvd_of_isExtendedCode {E : ℕ} (h : IsExtendedCode E) : 10 ∣ E := by
  rcases (isExtendedCode_iff E).mp h with ⟨j, c, hc, rfl⟩
  exact dvd_mul_of_dvd_right (ten_dvd_of_isCode ((isCode_def _).mpr ⟨c, hc, rfl⟩)) (10 ^ j)

/-- For every `n ≥ 2`, `11 * (10 ^ n - 1)` can be written as the sum of two Ball magic numbers. -/
theorem exists_ballMagic_add_eq_eleven_mul_pow_sub_one {n : ℕ} (hn : 2 ≤ n) :
    ∃ B₁ B₂, IsBallMagic B₁ ∧ IsBallMagic B₂ ∧ 11 * (10 ^ n - 1) = B₁ + B₂ := by
  obtain ⟨A, C, hA, hC, hsum⟩ := exists_code_add_extendedCode_repunit hn
  have hA10 : 10 ∣ A := ten_dvd_of_isCode hA
  have hC10 : 10 ∣ C := ten_dvd_of_isExtendedCode hC
  have hdiv : A / 10 + C / 10 = Nat.baseRepunit 10 n := by
    refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 10) ?_
    rw [mul_add, Nat.mul_div_cancel' hA10, Nat.mul_div_cancel' hC10, hsum]
  refine ⟨99 * (A / 10), 99 * (C / 10), isBallMagic_of_isCode_div_ten hA,
    isBallMagic_of_isExtendedCode_div_ten hC, ?_⟩
  rw [eleven_mul_pow_sub_one_eq_99_mul_baseRepunit, ← hdiv, mul_add]

/-! ### Part 3: Dyadic product factorization and Ball-magic divisors of `11 * (10 ^ (2 ^ n) - 1)` -/

/-- Dyadic product factorization `10 ^ (2 ^ n) - 1 = 9 * ∏ m ∈ Finset.range n, (10 ^ (2 ^ m) + 1)`.
-/
theorem ten_pow_two_pow_sub_one_eq_nine_mul_prod (n : ℕ) :
    10 ^ (2 ^ n) - 1 = 9 * ∏ m ∈ Finset.range n, (10 ^ (2 ^ m) + 1) := by
  rw [← Nat.baseRepunit_two_pow 10 n, ← Nat.mul_baseRepunit_eq_pow_sub_one 10 (2 ^ n)]

/-- Dyadic product factorization
`11 * (10 ^ (2 ^ n) - 1) = 99 * ∏ m ∈ Finset.range n, (10 ^ (2 ^ m) + 1)`. -/
theorem eleven_mul_ten_pow_two_pow_sub_one_eq_99_mul_prod (n : ℕ) :
    11 * (10 ^ (2 ^ n) - 1) = 99 * ∏ m ∈ Finset.range n, (10 ^ (2 ^ m) + 1) := by
  rw [ten_pow_two_pow_sub_one_eq_nine_mul_prod n]
  ring

private lemma strictMono_magicDyadicFactor : StrictMono (fun m : ℕ ↦ 99 * (10 ^ (2 ^ m) + 1)) := by
  intro a b hab
  have h2 : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide : 1 < 2) hab
  have h10 : 10 ^ (2 ^ a) < 10 ^ (2 ^ b) := Nat.pow_lt_pow_right (by decide : 1 < 10) h2
  dsimp only
  omega

private lemma magicDyadicFactor_lt_eleven_mul {m n : ℕ} (hn : 2 ≤ n) (hm : m < n) :
    99 * (10 ^ (2 ^ m) + 1) < 11 * (10 ^ (2 ^ n) - 1) := by
  have h2m_le : 2 ^ m ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have h2_ge : 2 ≤ 2 ^ (n - 1) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ n - 1 by omega)
    simpa using h
  have h2n_eq : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]
    omega
  have hexp : 2 ^ m + 2 ≤ 2 ^ n := by omega
  have h10_le : 100 * 10 ^ (2 ^ m) ≤ 10 ^ (2 ^ n) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 10) hexp
    rw [pow_add] at h
    simpa [mul_comm] using h
  have h10m_ge : 10 ≤ 10 ^ (2 ^ m) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.one_le_pow m 2 (by decide))
    simpa using h
  omega

/-- For every `n ≥ 2`, `11 * (10 ^ (2 ^ n) - 1)` admits a finite set of at least `n + 1` distinct
Ball magic divisors. -/
theorem exists_ballMagic_divisors_card_ge {n : ℕ} (hn : 2 ≤ n) :
    ∃ S : Finset ℕ, n + 1 ≤ S.card ∧ ∀ B ∈ S, IsBallMagic B ∧ B ∣ 11 * (10 ^ (2 ^ n) - 1) := by
  let f : ℕ → ℕ := fun m ↦ 99 * (10 ^ (2 ^ m) + 1)
  let D : ℕ := 11 * (10 ^ (2 ^ n) - 1)
  let S : Finset ℕ := insert D ((Finset.range n).image f)
  have hnotmem : D ∉ (Finset.range n).image f := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro m hm heq
    exact Nat.ne_of_lt (magicDyadicFactor_lt_eleven_mul hn hm) heq
  have hcard : S.card = n + 1 := by
    rw [Finset.card_insert_of_notMem hnotmem,
      Finset.card_image_of_injective _ strictMono_magicDyadicFactor.injective, Finset.card_range]
  have h2n_gt : 1 < 2 ^ n := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    omega
  refine ⟨S, by omega, fun B hB ↦ ?_⟩
  rcases Finset.mem_insert.mp hB with rfl | hmem
  · exact ⟨isBallMagic_eleven_mul_pow_sub_one h2n_gt, dvd_rfl⟩
  · rcases Finset.mem_image.mp hmem with ⟨m, hm, rfl⟩
    refine ⟨isBallMagic_99_mul_ten_pow_add_one (Nat.pow_pos (by decide : 0 < 2)), ?_⟩
    rw [eleven_mul_ten_pow_two_pow_sub_one_eq_99_mul_prod n]
    exact mul_dvd_mul_left 99 (Finset.dvd_prod_of_mem (fun k ↦ 10 ^ (2 ^ k) + 1) hm)

/-! ### Part 4: Ball-magic and reverse-divisor multiples of undulating numbers -/

/-- For every `n > 1`, `1089 * undulating n` is a Ball magic number. -/
theorem isBallMagic_1089_mul_undulating {n : ℕ} (hn : 1 < n) :
    IsBallMagic (1089 * undulating n) := by
  have heq : 1089 * undulating n = 99 * (11 * undulating n) := by ring
  rw [heq]
  rcases Nat.even_or_odd n with he | ho
  · exact isBallMagic_of_isExtendedCode
      (isCode_eleven_mul_undulating_of_even (by omega) he).isExtendedCode
  · exact isBallMagic_of_isTruncatedCode (isTruncatedCode_eleven_mul_undulating_of_odd ho)

/-- For every odd `n > 1`, `1089 * undulating n` is a reverse divisor with multiplier `9`. -/
theorem isReverseDivisorWith_nine_1089_mul_undulating {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    IsReverseDivisorWith 9 (1089 * undulating n) := by
  obtain ⟨k, rfl⟩ := ho
  have heq : 1089 * undulating (2 * k + 1) = 11 * (10 ^ (2 * k + 2) - 1) := by
    calc
      1089 * undulating (2 * k + 1) = 99 * (11 * undulating (2 * k + 1)) := by ring
      _ = 99 * Nat.baseRepunit 10 (2 * k + 2) := by rw [eleven_mul_undulating_odd k]
      _ = 11 * (10 ^ (2 * k + 2) - 1) := (eleven_mul_pow_sub_one_eq_99_mul_baseRepunit _).symm
  rw [heq]
  exact isReverseDivisorWith_nine_eleven_mul_pow_sub_one (by omega)

/-- For every odd `n > 1`, `1089 * undulating n` is a reverse divisor. -/
theorem isReverseDivisor_1089_mul_undulating {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    IsReverseDivisor (1089 * undulating n) :=
  (isReverseDivisorWith_nine_1089_mul_undulating hn ho).isReverseDivisor

/-- For every odd `n > 1`, `2178 * undulating n` is a reverse divisor with multiplier `4`. -/
theorem isReverseDivisorWith_four_2178_mul_undulating {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    IsReverseDivisorWith 4 (2178 * undulating n) := by
  obtain ⟨k, rfl⟩ := ho
  have heq : 2178 * undulating (2 * k + 1) = 22 * (10 ^ (2 * k + 2) - 1) := by
    calc
      2178 * undulating (2 * k + 1) = 2 * (99 * (11 * undulating (2 * k + 1))) := by ring
      _ = 2 * (99 * Nat.baseRepunit 10 (2 * k + 2)) := by rw [eleven_mul_undulating_odd k]
      _ = 2 * (11 * (10 ^ (2 * k + 2) - 1)) := by
        rw [← eleven_mul_pow_sub_one_eq_99_mul_baseRepunit]
      _ = 22 * (10 ^ (2 * k + 2) - 1) := by ring
  rw [heq]
  exact isReverseDivisorWith_four_twentyTwo_mul_pow_sub_one (by omega)

/-- For every odd `n > 1`, `2178 * undulating n` is a reverse divisor. -/
theorem isReverseDivisor_2178_mul_undulating {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    IsReverseDivisor (2178 * undulating n) :=
  (isReverseDivisorWith_four_2178_mul_undulating hn ho).isReverseDivisor

/-! ### Part 5: Section 4 worked examples -/

private lemma isCodeList_of_len_eight {z : List ℕ} (hlen : z.length = 8)
    (hbin : ∀ d ∈ z, d = 0 ∨ d = 1) (h0 : z[0]? = some 1) (h7 : z[7]? = some 0)
    (hs1 : ∀ i : Fin 7, z[i.val + 1]? = some 1 → z[i.val]? = some 0 → z[6 - i.val]? = some 0)
    (hs2 : ∀ i : Fin 7, z[i.val + 1]? = some 0 → z[i.val]? = some 1 → z[6 - i.val]? = some 1) :
    IsCodeList z := by
  rw [isCodeList_iff_isWebsterCode, isWebsterCode_def, hlen]
  refine ⟨by decide, hbin, h0, h7, ?_, ?_⟩
  · intro i hi h1 h0'
    rw [show 8 - 1 - i - 1 = 6 - i by omega]
    exact hs1 ⟨i, by omega⟩ h1 h0'
  · intro i hi h0' h1
    rw [show 8 - 1 - i - 1 = 6 - i by omega]
    exact hs2 ⟨i, by omega⟩ h0' h1

/-- Worked additive decomposition: `1099989 = 990099 + 109890` is a sum of two Ball magic numbers
(`990099 = 99 * 10001` and `109890 = 99 * 1110`). -/
theorem example_sum_1099989 :
    IsBallMagic 990099 ∧ IsBallMagic 109890 ∧ 1099989 = 990099 + 109890 := by
  have h1 : IsBallMagic 990099 := by
    simpa using isBallMagic_99_mul_ten_pow_add_one (m := 4) (by decide)
  have h2 : IsBallMagic 109890 := by
    simpa using (isBallMagic_eleven_mul_pow_sub_one (n := 3) (by decide)).mul_ten
  exact ⟨h1, h2, rfl⟩

/-- Worked additive decompositions of `109989` into pairs of Ball magic numbers:
`109989 = 109890 + 99` and `109989 = 99099 + 10890`. -/
theorem example_EDNM :
    IsBallMagic 109890 ∧ IsBallMagic 99 ∧ 109989 = 109890 + 99 ∧
    IsBallMagic 99099 ∧ IsBallMagic 10890 ∧ 109989 = 99099 + 10890 := by
  have h109890 : IsBallMagic 109890 := by
    simpa using (isBallMagic_eleven_mul_pow_sub_one (n := 3) (by decide)).mul_ten
  have h99099 : IsBallMagic 99099 := by
    simpa using isBallMagic_99_mul_ten_pow_add_one (m := 3) (by decide)
  have h10890 : IsBallMagic 10890 := by
    simpa using isBallMagic_1089.mul_ten
  exact ⟨h109890, isBallMagic_99, rfl, h99099, h10890, rfl⟩

/-- Worked multiplicative repunit-factorization example: `99 * 111` (a Ball magic reverse divisor)
and `99 * 1001001` (a Ball magic number) divide the reverse divisor `99 * 111111111`, while
`99 * 101` and `99 * 11` divide `99 * 1111`. -/
theorem example_EMult :
    IsReverseDivisor (99 * 111) ∧ IsBallMagic (99 * 111) ∧ IsBallMagic (99 * 1001001) ∧
    IsReverseDivisor (99 * 111111111) ∧ (99 * 111) ∣ (99 * 111111111) ∧
    (99 * 1001001) ∣ (99 * 111111111) ∧ (99 * 101) ∣ (99 * 1111) ∧ (99 * 11) ∣ (99 * 1111) := by
  have h111 : IsReverseDivisor (99 * 111) ∧ IsBallMagic (99 * 111) := by
    simpa using isReverseDivisor_and_isBallMagic_eleven_mul_pow_sub_one (n := 3) (by decide)
  have h1001001_code : IsCodeList [1, 0, 0, 1, 0, 0, 1, 0] :=
    isCodeList_of_len_eight rfl (by decide) rfl rfl (by decide) (by decide)
  have h1001001 : IsBallMagic (99 * 1001001) := by
    refine isBallMagic_of_isTruncatedCode ((isTruncatedCode_def _).mpr ?_)
    exact ⟨[1, 0, 0, 1, 0, 0, 1, 0], h1001001_code, by rw [fromDigitsMSB_def]; decide⟩
  have h111111111 : IsReverseDivisor (99 * 111111111) := by
    simpa using isReverseDivisor_eleven_mul_pow_sub_one (m := 9) (by decide)
  exact ⟨h111.1, h111.2, h1001001, h111111111, ⟨1001001, by decide⟩, ⟨111, by decide⟩,
    ⟨11, by decide⟩, ⟨101, by decide⟩⟩

/-- Worked divisor example for `1099999989 = 11 * (10 ^ 8 - 1)`: it is divisible by the Ball magic
numbers `990099`, `9999`, `1089`, and `1099999989`. -/
theorem example_divisors_1099999989 :
    1099999989 = 11 * (10 ^ 8 - 1) ∧
    IsBallMagic 990099 ∧ 990099 ∣ 1099999989 ∧
    IsBallMagic 9999 ∧ 9999 ∣ 1099999989 ∧
    IsBallMagic 1089 ∧ 1089 ∣ 1099999989 ∧
    IsBallMagic 1099999989 ∧ 1099999989 ∣ 1099999989 := by
  have h990099 : IsBallMagic 990099 := by
    simpa using isBallMagic_99_mul_ten_pow_add_one (m := 4) (by decide)
  have h9999 : IsBallMagic 9999 := by
    simpa using isBallMagic_99_mul_ten_pow_add_one (m := 2) (by decide)
  have hself : IsBallMagic 1099999989 := by
    simpa using isBallMagic_eleven_mul_pow_sub_one (n := 8) (by decide)
  exact ⟨by decide, h990099, ⟨1111, by decide⟩, h9999, ⟨110011, by decide⟩,
    isBallMagic_1089, ⟨1010101, by decide⟩, hself, dvd_rfl⟩

end Papers.arxiv_2404_06656
