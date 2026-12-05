module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaim Goodman-Strauss, "Remark on Pascal's
   Triangle", arXiv:2405.13060 (v1), https://arxiv.org/abs/2405.13060. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2405_13060.CarriesKummer
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary Stopping Carries and the Sierpiński Structure of Pascal's Triangle Modulo 2

This module formalizes the final section ("Carries in Pascal's Triangle") of Chaim Goodman-Strauss,
*Remark on Pascal's Triangle* (`arXiv:2405.13060v1`, `remarkonpascalstriangle.tex`, lines 279–372):
stopping carries in binary addition (`IsStoppingCarry`), special place positions (`IsSpecialPlace`,
where `i` and `j` have bit `0` and `n` has bit `1`), the Stopping Carry Lemma proving that at
every stopping carry the binary column sum is `0 + 0 = 1` with incoming carry `1`, the impossibility
of the `1`'s place being special, and the fractal characterization proving that `Nat.choose n i`
(`n = i + j`) is even if and only if `(n, i, j)` has at least one special place position `k ≥ 1`.

## Main declarations

* `Papers.«arxiv-2405.13060».IsStoppingCarry`: predicate stating that in the binary addition of `i`
  and `j`, a carry enters place position `k` (`carryAt 2 i j k = 1`) and stops there
  (`carryAt 2 i j (k + 1) = 0`).
* `Papers.«arxiv-2405.13060».IsSpecialPlace`: predicate stating that place position `k` is
  "special" for `(n, i, j)`, i.e. `n_k = 1`, `i_k = 0`, and `j_k = 0` in binary.
* `Papers.«arxiv-2405.13060».exists_stoppingCarry_of_exists_carry`: existence of a stopping carry
  whenever a binary sum has at least one carry.
* `Papers.«arxiv-2405.13060».stoppingCarry_spec`: the Stopping Carry Lemma
  (`remarkonpascalstriangle.tex:299`), showing that at any stopping carry position `k`,
  `1 ≤ k`, `carryAt 2 i j k = 1`, `i_k = 0`, `j_k = 0`, and `n_k = 1`.
* `Papers.«arxiv-2405.13060».not_isSpecialPlace_zero`: the `1`'s place (`k = 0`) is never special
  when `n = i + j` (`remarkonpascalstriangle.tex:335`).
* `Papers.«arxiv-2405.13060».even_choose_iff_exists_specialPlace`: main Sierpiński
  characterization (`remarkonpascalstriangle.tex:371`), proving `Even (Nat.choose n i)` if and
  only if there exists a special place position `k ≥ 1` for `(n, i, j)`.

## Source correspondence

* `remarkonpascalstriangle.tex:290-295`: definition of stopping carry and example
  `1011_2 + 1001_2 = 10100_2` (`11 + 9 = 20`) with stopping carry at the `4`'s place (`k = 2`).
* `remarkonpascalstriangle.tex:299`: Stopping Carry Lemma.
* `remarkonpascalstriangle.tex:303`: definition of "special" place position and equivalence with
  having a carry.
* `remarkonpascalstriangle.tex:333-335`: impossibility of `k = 0` (the `1`'s place) being special.
* `remarkonpascalstriangle.tex:371`: union-of-stripes characterization of even entries in Pascal's
  triangle.
-/

public section

namespace Papers.arxiv_2405_13060

/-- In binary addition of `i` and `j`, place position `k` is a *stopping carry* if a carry enters
position `k` (`carryAt 2 i j k = 1`) and does not propagate to position `k + 1`
(`carryAt 2 i j (k + 1) = 0`) (`remarkonpascalstriangle.tex:295`). -/
@[expose] def IsStoppingCarry (i j k : ℕ) : Prop :=
  carryAt 2 i j k = 1 ∧ carryAt 2 i j (k + 1) = 0

theorem isStoppingCarry_iff (i j k : ℕ) :
    IsStoppingCarry i j k ↔ carryAt 2 i j k = 1 ∧ carryAt 2 i j (k + 1) = 0 :=
  Iff.rfl

/-- Place position `k` is *special* for `(n, i, j)` when in binary `n` has bit `1` at position `k`
while both `i` and `j` have bit `0` at position `k` (`remarkonpascalstriangle.tex:303`). -/
@[expose] def IsSpecialPlace (n i j k : ℕ) : Prop :=
  baseDigit 2 n k = 1 ∧ baseDigit 2 i k = 0 ∧ baseDigit 2 j k = 0

theorem isSpecialPlace_iff (n i j k : ℕ) :
    IsSpecialPlace n i j k ↔ baseDigit 2 n k = 1 ∧ baseDigit 2 i k = 0 ∧ baseDigit 2 j k = 0 :=
  Iff.rfl

/-- Connection between `baseDigit 2 n k` and `Nat.testBit n k`. -/
theorem baseDigit_two_eq_ite_testBit (n k : ℕ) :
    baseDigit 2 n k = if n.testBit k then 1 else 0 := by
  rw [baseDigit_eq_div_mod Nat.one_lt_two, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Equivalence between `IsSpecialPlace n i j k` and `Nat.testBit` conditions. -/
theorem isSpecialPlace_iff_testBit (n i j k : ℕ) :
    IsSpecialPlace n i j k ↔
      n.testBit k = true ∧ i.testBit k = false ∧ j.testBit k = false := by
  simp only [isSpecialPlace_iff, baseDigit_two_eq_ite_testBit]
  cases n.testBit k <;> cases i.testBit k <;> cases j.testBit k <;> simp

/-- If a binary addition `i + j` produces at least one carry, then there exists a stopping carry
position (`remarkonpascalstriangle.tex:299-303`). -/
theorem exists_stoppingCarry_of_exists_carry {i j : ℕ} (hc : ∃ m, carryAt 2 i j (m + 1) = 1) :
    ∃ k, IsStoppingCarry i j k := by
  obtain ⟨m, hm⟩ := hc
  have hex : ∃ d, carryAt 2 i j (m + 1 + d) = 0 := by
    refine ⟨Nat.log 2 (i + j) + 1, carryAt_eq_zero_of_add_lt_pow Nat.one_lt_two ?_⟩
    have hlt : i + j < 2 ^ (Nat.log 2 (i + j) + 1) :=
      Nat.lt_pow_succ_log_self Nat.one_lt_two (i + j)
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
  let d₀ := Nat.find hex
  have hd₀ : carryAt 2 i j (m + 1 + d₀) = 0 := Nat.find_spec hex
  cases hd₀_cases : d₀ with
  | zero =>
    rw [hd₀_cases, add_zero] at hd₀
    omega
  | succ d =>
    refine ⟨m + 1 + d, ?_, ?_⟩
    · have hlt_d : d < d₀ := by omega
      have hne : carryAt 2 i j (m + 1 + d) ≠ 0 := Nat.find_min hex hlt_d
      have hle : carryAt 2 i j (m + 1 + d) ≤ 1 := carryAt_le_one Nat.one_lt_two i j _
      omega
    · simpa [hd₀_cases, Nat.add_assoc] using hd₀

/-- **Stopping Carry Lemma** (`remarkonpascalstriangle.tex:299`): in any binary sum `n = i + j`,
at the place position `k` of any stopping carry, `1 ≤ k`, the incoming carry is `1`, the bits of
`i` and `j` at position `k` are both `0`, and the bit of `n` at position `k` is `1` (`0 + 0 = 1`
with a carried `1`). -/
theorem stoppingCarry_spec {n i j k : ℕ} (hn : n = i + j) (hk : IsStoppingCarry i j k) :
    1 ≤ k ∧ carryAt 2 i j k = 1 ∧
      baseDigit 2 i k = 0 ∧ baseDigit 2 j k = 0 ∧ baseDigit 2 n k = 1 := by
  obtain ⟨hc1, hc0⟩ := hk
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    simp at hc1
  have hcol := baseDigit_add_add_mul_carryAt Nat.one_lt_two i j k
  rw [← hn, hc1, hc0, mul_zero, add_zero] at hcol
  have hi_lt : baseDigit 2 i k < 2 := baseDigit_lt Nat.one_lt_two i k
  have hj_lt : baseDigit 2 j k < 2 := baseDigit_lt Nat.one_lt_two j k
  have hn_lt : baseDigit 2 n k < 2 := baseDigit_lt Nat.one_lt_two n k
  have hno_carry : ¬ 2 ≤ baseDigit 2 i k + baseDigit 2 j k + carryAt 2 i j k := by
    rw [← carryAt_succ_eq_one_iff Nat.one_lt_two, hc0]
    decide
  rw [hc1] at hno_carry
  refine ⟨hk_pos, hc1, ?_, ?_, ?_⟩ <;> omega

/-- Every stopping carry position in `n = i + j` is a special place position. -/
theorem isSpecialPlace_of_isStoppingCarry {n i j k : ℕ} (hn : n = i + j)
    (hk : IsStoppingCarry i j k) : IsSpecialPlace n i j k := by
  obtain ⟨_, _, hi0, hj0, hn1⟩ := stoppingCarry_spec hn hk
  exact ⟨hn1, hi0, hj0⟩

/-- Concrete verification of the paper's binary stopping-carry example
(`remarkonpascalstriangle.tex:290-295`): in `1011_2 + 1001_2 = 10100_2` (`11 + 9 = 20`), the
`4`'s place (`k = 2`) is a stopping carry and a special place. -/
theorem stoppingCarry_example_eleven_nine :
    IsStoppingCarry 11 9 2 ∧ IsSpecialPlace 20 11 9 2 := by
  rw [isStoppingCarry_iff, isSpecialPlace_iff]
  decide

/-- The `1`'s place (`k = 0`) is never special when `n = i + j`
(`remarkonpascalstriangle.tex:333-335`). -/
theorem not_isSpecialPlace_zero {n i j : ℕ} (hn : n = i + j) :
    ¬ IsSpecialPlace n i j 0 := by
  rintro ⟨hn1, hi0, hj0⟩
  have hcol := baseDigit_add_add_mul_carryAt Nat.one_lt_two i j 0
  rw [← hn, hn1, hi0, hj0, carryAt_zero, add_zero, add_zero] at hcol
  omega

/-- Equivalence between having a binary carry in `i + j = n` and having a special place position
(`remarkonpascalstriangle.tex:303`). -/
theorem exists_carry_iff_exists_specialPlace {n i j : ℕ} (hn : n = i + j) :
    (∃ m, carryAt 2 i j (m + 1) = 1) ↔ ∃ k, IsSpecialPlace n i j k := by
  constructor
  · intro hc
    obtain ⟨k, hk⟩ := exists_stoppingCarry_of_exists_carry hc
    exact ⟨k, isSpecialPlace_of_isStoppingCarry hn hk⟩
  · rintro ⟨k, hk⟩
    have hk_ne : k ≠ 0 := by
      rintro rfl
      exact not_isSpecialPlace_zero hn hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    obtain ⟨hn1, hi0, hj0⟩ := hk
    have hcol := baseDigit_add_add_mul_carryAt Nat.one_lt_two i j (k' + 1)
    rw [← hn, hn1, hi0, hj0] at hcol
    have hle : carryAt 2 i j (k' + 1) ≤ 1 := carryAt_le_one Nat.one_lt_two i j (k' + 1)
    refine ⟨k', ?_⟩
    omega

/-- Strengthened version of `exists_carry_iff_exists_specialPlace` explicitly noting `1 ≤ k`. -/
theorem exists_carry_iff_exists_pos_specialPlace {n i j : ℕ} (hn : n = i + j) :
    (∃ m, carryAt 2 i j (m + 1) = 1) ↔ ∃ k, 1 ≤ k ∧ IsSpecialPlace n i j k := by
  rw [exists_carry_iff_exists_specialPlace hn]
  constructor
  · rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact not_isSpecialPlace_zero hn hk
    exact ⟨k, Nat.one_le_iff_ne_zero.mpr hk0, hk⟩
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩

/-- Positivity of `carryCount b i j` is equivalent to the existence of at least one carry
position `m` with `carryAt b i j (m + 1) = 1`. -/
theorem zero_lt_carryCount_iff {b : ℕ} (hb : 1 < b) (i j : ℕ) :
    0 < carryCount b i j ↔ ∃ m, carryAt b i j (m + 1) = 1 := by
  rw [carryCount_eq_card_pos hb, Finset.card_pos]
  constructor
  · rintro ⟨m, hm⟩
    rw [Finset.mem_filter] at hm
    exact ⟨m, hm.2⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hm⟩⟩
    by_contra hge
    rw [not_lt] at hge
    have h0 : carryAt b i j (m + 1) = 0 := by
      apply carryAt_eq_zero_of_add_lt_pow hb
      have hlt : i + j < b ^ (Nat.log b (i + j) + 1) := Nat.lt_pow_succ_log_self hb (i + j)
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    omega

/-- **Main Fractal / Sierpiński Characterization** (`remarkonpascalstriangle.tex:371`): for
`n, i, j ∈ ℕ` with `n = i + j`, the binomial coefficient `Nat.choose n i` is even if and only if
there exists a special place position `k ≥ 1` where `i` and `j` have binary digit `0` and `n` has
binary digit `1`. -/
theorem even_choose_iff_exists_specialPlace {n i j : ℕ} (hn : n = i + j) :
    Even (Nat.choose n i) ↔ ∃ k, 1 ≤ k ∧ IsSpecialPlace n i j k := by
  have hc_ne : Nat.choose n i ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hdvd : 2 ∣ Nat.choose n i ↔ 0 < padicValNat 2 (Nat.choose n i) := by
    rw [← Nat.succ_le_iff, Nat.padicValNat_def]
    conv_lhs => rw [← pow_one 2]
    rw [Nat.pow_dvd_iff_le_multiplicity (by decide) hc_ne]
  rw [even_iff_two_dvd, hdvd,
    padicValNat_choose_eq_carryCount Nat.prime_two hn,
    zero_lt_carryCount_iff Nat.one_lt_two i j,
    exists_carry_iff_exists_pos_specialPlace hn]

/-- Bitwise reformulation of `even_choose_iff_exists_specialPlace` in terms of `Nat.testBit`. -/
theorem even_choose_iff_exists_testBit {n i j : ℕ} (hn : n = i + j) :
    Even (Nat.choose n i) ↔
      ∃ k, 1 ≤ k ∧ n.testBit k = true ∧ i.testBit k = false ∧ j.testBit k = false := by
  rw [even_choose_iff_exists_specialPlace hn]
  simp only [isSpecialPlace_iff_testBit]

end Papers.arxiv_2405_13060
