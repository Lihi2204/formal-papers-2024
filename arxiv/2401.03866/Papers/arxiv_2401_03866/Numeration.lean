module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Bertrand Mathis, "Democratic
   sequences", arXiv:2401.03866, https://arxiv.org/abs/2401.03866. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03866.Convergence
public import Mathlib.Data.Nat.Digits.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Democratic Sequences: Numeration Sequences and Errata Witnesses

This module formalizes Section 2.2 ("Numeration") and compiles concrete non-vacuity and errata
witnesses for Sections 1 and 2.2 of Anne Bertrand Mathis, *"Democratic sequences"*
(`arXiv:2401.03866`), under standard Lean axioms.

## Main declarations

- `trailingZeroCount`, `numerationCarrySeq`, `digitAt`, `digitAt_succ_eq`,
  `numerationCarrySeq_eq_some_iff_digitAt`: base-`b` trailing-zero carry sequence beginning with the
  Joker `none` at `N = 1`, explicit base-`10` prefix checks, and exact `Nat.digits b` carry
  characterization.
- `numerationWord`, `applyMorphism`, `iterMorphism`, `morphismFixedPoint`,
  `numerationCarrySeq_eq_joker_cons_fixedPoint`: automatic substitution `a ↦ 0^(b-1) (a+1)` and
  proof that `numerationCarrySeq b` is `none` followed by the substitution fixed point.
- `numerationWeight`, `isWeightFamily_numerationWeight`,
  `numerationCarrySeq_two_isStrictDemocraticRule`, `numerationCarrySeq_two_eq_democraticSeq`,
  `numerationCarrySeq_two_tendsto_empFreq`: normalized weights `((b : ℝ) - 1) / b ^ (i + 1)` and
  exact equivalence with the deterministic democratic sequence in base `b = 2`.
- `prop4PaperWeight`, `erratum_sec2_prop4_weight_sum`,
  `erratum_sec2_numeration_ne_democratic`, `erratum_sec2_base10_step7`: Section 2.2 errata
  witnesses.
- `nonvacuity_infinite_democraticSeq`, `erratum_alphabet_ordering_infinite_witness`,
  `erratum_lemma1_joker_positive`, `erratum_lemma2_equality_witness`,
  `erratum_lemma4_post_step_exceeds_weight`: infinite-alphabet non-vacuity witness and Section 1
  errata counterexamples.

## Source correspondence

- Base-`b` numeration carry sequence and `Nat.digits` interpretation: Section 2.2
  (`main.tex` lines 497–512).
- Morphism fixed-point description: Section 2.2 (`main.tex` lines 521–528).
- Democratic process vs. numeration sequence and Proposition 4: Section 2.2
  (`main.tex` lines 513–520, 530–535).
- Section 1 errata witnesses: alphabet ordering (`main.tex` lines 60–64, 250–251), Lemma 1 and
  Remark with Joker (`main.tex` lines 110–140, 156–157), Lemma 2 (`main.tex` lines 253–255),
  and Lemma 4 (`main.tex` lines 308–310).

## Formalization Notes

- **Proposition 4 weight normalization (`main.tex` lines 531–532)**: the formula
  `(1 / k ^ n) * (1 - 1 / k)` for `n ≥ 1` has total sum `1 / k ≠ 1` when `k ≥ 2`, so it is not a
  weight family (`erratum_sec2_prop4_weight_sum`). The normalized weights summing to `1` are
  `(k - 1) / k ^ n` (`isWeightFamily_numerationWeight`).
- **Numeration carry sequence vs. democratic rule for `b ≥ 3` (`main.tex` lines 513–520,
  530–535)**: while `numerationCarrySeq 2` coincides with the deterministic democratic sequence for
  `numerationWeight 2` (`numerationCarrySeq_two_eq_democraticSeq`), for every base `b ≥ 3` and
  every starting rank `k ≥ 1`, `numerationCarrySeq b` fails `IsDemocraticRule` for
  `numerationWeight b` at `M = b ^ r - 1 ≥ k` (`erratum_sec2_numeration_ne_democratic`), and
  specifically for `b = 10` at step `M = 6` (`erratum_sec2_base10_step7`, where `u 7 = a_1`
  despite `D_6(a_1) = 1 / 15 < 9 / 100 = D_6(a_2)`).
- **Infinite alphabet ordering (`main.tex` lines 61–64, 250–251)**: `numerationWeight 2` is a
  weight family on `ℕ` admitting no monotone bijection `ℕ ≃ ℕ`, while `Equiv.refl ℕ` is antitone
  (`erratum_alphabet_ordering_infinite_witness`).
- **Lemma 1 with Joker (`main.tex` lines 110–140, 156–157)**: `numerationCarrySeq 2` starts with a
  single Joker `none` and satisfies `IsStrictDemocraticRule`, yet `∑ D_M - ∑ E_M = 1 / M > 0` for
  every `M ≥ 1`, so passing to large ranks does not make the difference vanish
  (`erratum_lemma1_joker_positive`).
- **Lemma 2 (`main.tex` lines 253–255)**: on `Fin 2` with weights `(1 / 2, 1 / 2)` starting at
  `u 1 = 0`, letter `1` has `D_1(1) = λ(1)` rather than `< λ(1)`
  (`erratum_lemma2_equality_witness`).
- **Lemma 4 (`main.tex` lines 308–310)**: on `Fin 2` with weights `(4 / 5, 1 / 5)` starting at
  `u 1 = 0`, letter `1` first appears at `N = 2 > 1`, where `D_2(0) = 3 / 10 > 1 / 5 = λ(1)`
  (`erratum_lemma4_post_step_exceeds_weight`), whereas `D_2(0) ≤ λ(1) + 1 / 2` per
  `lemma4_post_step`.
-/

@[expose] public section

namespace Papers.arxiv_2401_03866

open Filter Finset Function Topology

section CarrySequence

/-- Number of trailing base-`b` zeros of `n` (i.e. the `b`-adic valuation for `2 ≤ b`, `0 < n`),
returning `0` when `b < 2`, `n = 0`, or `¬ b ∣ n`. -/
def trailingZeroCount (b n : ℕ) : ℕ :=
  if h : 2 ≤ b ∧ 0 < n ∧ b ∣ n then 1 + trailingZeroCount b (n / b) else 0
termination_by n
decreasing_by
  exact Nat.div_lt_self h.2.1 h.1

theorem trailingZeroCount_def (b n : ℕ) :
    trailingZeroCount b n =
      if 2 ≤ b ∧ 0 < n ∧ b ∣ n then 1 + trailingZeroCount b (n / b) else 0 := by
  conv_lhs => rw [trailingZeroCount]
  rfl

@[simp]
theorem trailingZeroCount_zero (b : ℕ) : trailingZeroCount b 0 = 0 := by
  rw [trailingZeroCount_def]
  simp

theorem trailingZeroCount_eq_zero_of_not_dvd {b n : ℕ} (h : ¬ b ∣ n) :
    trailingZeroCount b n = 0 := by
  rw [trailingZeroCount_def]
  split_ifs with hcond
  · exact absurd hcond.2.2 h
  · rfl

theorem trailingZeroCount_mul {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    trailingZeroCount b (b * n) = trailingZeroCount b n + 1 := by
  rw [trailingZeroCount_def]
  have hmul_pos : 0 < b * n := Nat.mul_pos (by omega) hn
  have hdvd : b ∣ b * n := dvd_mul_right b n
  split_ifs with hcond
  · rw [Nat.mul_div_right n (by omega), add_comm]
  · exact absurd ⟨hb, hmul_pos, hdvd⟩ hcond

theorem pow_dvd_trailingZeroCount (b n : ℕ) : b ^ trailingZeroCount b n ∣ n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rw [trailingZeroCount_def]
    split_ifs with hcond
    · rcases hcond with ⟨hb, hn, hdvd⟩
      have hdiv_dvd : b ^ trailingZeroCount b (n / b) ∣ n / b :=
        ih (n / b) (Nat.div_lt_self hn hb)
      rw [pow_add, pow_one]
      calc
        b * b ^ trailingZeroCount b (n / b) ∣ b * (n / b) := Nat.mul_dvd_mul_left b hdiv_dvd
        _ = n := Nat.mul_div_cancel' hdvd
    · simp

theorem not_pow_succ_dvd_trailingZeroCount {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    ¬ b ^ (trailingZeroCount b n + 1) ∣ n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rw [trailingZeroCount_def]
    split_ifs with hcond
    · rcases hcond with ⟨_, _, hdvd⟩
      have hdiv_pos : 0 < n / b := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
      have hdiv_ndvd : ¬ b ^ (trailingZeroCount b (n / b) + 1) ∣ n / b :=
        ih (n / b) (Nat.div_lt_self hn hb) hdiv_pos
      intro hdvd_succ
      have heq : b ^ (1 + trailingZeroCount b (n / b) + 1) =
          b * b ^ (trailingZeroCount b (n / b) + 1) := by
        rw [add_assoc, add_comm 1, pow_succ']
      rw [heq] at hdvd_succ
      have hn_eq : n = b * (n / b) := (Nat.mul_div_cancel' hdvd).symm
      conv_rhs at hdvd_succ => rw [hn_eq]
      exact hdiv_ndvd ((Nat.mul_dvd_mul_iff_left (by omega : 0 < b)).mp hdvd_succ)
    · intro hdvd1
      rw [zero_add, pow_one] at hdvd1
      exact hcond ⟨hb, hn, hdvd1⟩

theorem eq_trailingZeroCount_of_pow_dvd {b n k : ℕ} (hb : 2 ≤ b) (hn : 0 < n)
    (hdvd : b ^ k ∣ n) (hndvd : ¬ b ^ (k + 1) ∣ n) :
    k = trailingZeroCount b n := by
  rcases lt_trichotomy k (trailingZeroCount b n) with hlt | rfl | hgt
  · have hpow : b ^ (k + 1) ∣ b ^ trailingZeroCount b n :=
      Nat.pow_dvd_pow b (Nat.succ_le_of_lt hlt)
    exact absurd (hpow.trans (pow_dvd_trailingZeroCount b n)) hndvd
  · rfl
  · have hpow : b ^ (trailingZeroCount b n + 1) ∣ b ^ k :=
      Nat.pow_dvd_pow b (Nat.succ_le_of_lt hgt)
    exact absurd (hpow.trans hdvd) (not_pow_succ_dvd_trailingZeroCount hb hn)

theorem trailingZeroCount_eq_iff {b n k : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    trailingZeroCount b n = k ↔ b ^ k ∣ n ∧ ¬ b ^ (k + 1) ∣ n := by
  constructor
  · rintro rfl
    exact ⟨pow_dvd_trailingZeroCount b n, not_pow_succ_dvd_trailingZeroCount hb hn⟩
  · rintro ⟨h1, h2⟩
    exact (eq_trailingZeroCount_of_pow_dvd hb hn h1 h2).symm

/-- The base-`b` numeration carry sequence `(u_n)_{n≥1}` starting with the Joker `none` at `n = 1`
and recording at `n + 2` the trailing-zero carry index `some (trailingZeroCount b (n + 1))`. -/
def numerationCarrySeq (b : ℕ) : ℕ → Option ℕ
  | 0 => none
  | 1 => none
  | n + 2 => some (trailingZeroCount b (n + 1))

theorem numerationCarrySeq_def (b n : ℕ) :
    numerationCarrySeq b n =
      match n with
      | 0 => none
      | 1 => none
      | k + 2 => some (trailingZeroCount b (k + 1)) := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

@[simp]
theorem numerationCarrySeq_zero (b : ℕ) : numerationCarrySeq b 0 = none := rfl

@[simp]
theorem numerationCarrySeq_one (b : ℕ) : numerationCarrySeq b 1 = none := rfl

@[simp]
theorem numerationCarrySeq_add_two (b n : ℕ) :
    numerationCarrySeq b (n + 2) = some (trailingZeroCount b (n + 1)) := rfl

theorem numerationCarrySeq_succ_of_pos {b M : ℕ} (hM : 1 ≤ M) :
    numerationCarrySeq b (M + 1) = some (trailingZeroCount b M) := by
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
  exact numerationCarrySeq_add_two b K

/-- Explicit prefix checks for the base-`10` numeration carry sequence matching the initial
segment `J, a_1, …, a_1, a_2, a_1, …, a_3, …, a_2, a_1`. -/
theorem numerationCarrySeq_ten_prefix :
    numerationCarrySeq 10 1 = none ∧
      (∀ n, 2 ≤ n → n ≤ 10 → numerationCarrySeq 10 n = some 0) ∧
      numerationCarrySeq 10 11 = some 1 ∧
      numerationCarrySeq 10 12 = some 0 ∧
      numerationCarrySeq 10 101 = some 2 ∧
      numerationCarrySeq 10 111 = some 1 ∧
      numerationCarrySeq 10 112 = some 0 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn2 hn10
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm : m ≤ 8 := by omega
    rw [numerationCarrySeq_add_two]
    congr 1
    exact trailingZeroCount_eq_zero_of_not_dvd (by omega)
  · rw [show (11 : ℕ) = 9 + 2 by rfl, numerationCarrySeq_add_two]
    congr 1
    have h10 : 10 = 10 * 1 := by ring
    rw [show 9 + 1 = 10 * 1 by omega, trailingZeroCount_mul (by omega) Nat.one_pos,
      trailingZeroCount_eq_zero_of_not_dvd (by omega)]
  · rw [show (12 : ℕ) = 10 + 2 by rfl, numerationCarrySeq_add_two]
    congr 1
    exact trailingZeroCount_eq_zero_of_not_dvd (by omega)
  · rw [show (101 : ℕ) = 99 + 2 by rfl, numerationCarrySeq_add_two]
    congr 1
    rw [show 99 + 1 = 10 * 10 by omega, trailingZeroCount_mul (by omega) (by omega),
      show (10 : ℕ) = 10 * 1 by rfl, trailingZeroCount_mul (by omega) Nat.one_pos,
      trailingZeroCount_eq_zero_of_not_dvd (by omega)]
  · rw [show (111 : ℕ) = 109 + 2 by rfl, numerationCarrySeq_add_two]
    congr 1
    rw [show 109 + 1 = 10 * 11 by omega, trailingZeroCount_mul (by omega) (by omega),
      trailingZeroCount_eq_zero_of_not_dvd (by omega)]
  · rw [show (112 : ℕ) = 110 + 2 by rfl, numerationCarrySeq_add_two]
    congr 1
    exact trailingZeroCount_eq_zero_of_not_dvd (by omega)

/-- The `j`-th little-endian base-`b` digit of `n` (with `0` beyond the leading digit). -/
def digitAt (b n j : ℕ) : ℕ :=
  (Nat.digits b n).getD j 0

theorem digitAt_def (b n j : ℕ) : digitAt b n j = (Nat.digits b n).getD j 0 :=
  rfl

theorem digitAt_eq_div_mod {b : ℕ} (hb : 2 ≤ b) (n j : ℕ) :
    digitAt b n j = n / b ^ j % b :=
  Nat.getD_digits n j hb

theorem digitAt_eq_zero_of_length_le {b : ℕ} (hb : 2 ≤ b) {n j : ℕ}
    (hj : (Nat.digits b n).length ≤ j) : digitAt b n j = 0 := by
  rw [digitAt_eq_div_mod hb]
  have hlt : n < b ^ j := (Nat.digits_length_le_iff (by omega) n).mp hj
  rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

theorem length_digits_lt_succ_iff {b : ℕ} (hb : 2 ≤ b) (m : ℕ) :
    (Nat.digits b m).length < (Nat.digits b (m + 1)).length ↔
      (Nat.digits b m).length ≤ trailingZeroCount b (m + 1) := by
  set j := trailingZeroCount b (m + 1)
  have hdvd : b ^ j ∣ m + 1 := pow_dvd_trailingZeroCount b (m + 1)
  have hndvd : ¬ b ^ (j + 1) ∣ m + 1 :=
    not_pow_succ_dvd_trailingZeroCount hb (Nat.succ_pos m)
  constructor
  · intro hlen
    by_contra hlt
    have hj_lt : j < (Nat.digits b m).length := lt_of_not_ge hlt
    have hpow_le : b ^ j ≤ m := (Nat.lt_digits_length_iff (by omega) m).mp hj_lt
    have hlen_lt : (Nat.digits b m).length < (Nat.digits b (m + 1)).length := hlen
    have hpow_m : b ^ (Nat.digits b m).length ≤ m + 1 :=
      (Nat.lt_digits_length_iff (by omega) (m + 1)).mp hlen_lt
    have hm_lt : m < b ^ (Nat.digits b m).length :=
      (Nat.digits_length_le_iff (by omega) m).mp le_rfl
    have heq_pow : m + 1 = b ^ (Nat.digits b m).length := by omega
    rw [heq_pow] at hdvd hndvd
    have hle_exp : j ≤ (Nat.digits b m).length := by
      by_contra hgt
      have hlt_exp : (Nat.digits b m).length < j := lt_of_not_ge hgt
      have hpow_lt : b ^ (Nat.digits b m).length < b ^ j :=
        Nat.pow_lt_pow_right (by omega) hlt_exp
      have hpow_dvd_le : b ^ j ≤ b ^ (Nat.digits b m).length :=
        Nat.le_of_dvd (pow_pos (by omega) _) hdvd
      omega
    have heq_exp : j = (Nat.digits b m).length := by
      rcases eq_or_lt_of_le hle_exp with h | h
      · exact h
      · exact absurd (Nat.pow_dvd_pow b (Nat.succ_le_of_lt h)) hndvd
    omega
  · intro hle
    have hm_lt : m < b ^ j := (Nat.digits_length_le_iff (by omega) m).mp hle
    have hm1_le : m + 1 ≤ b ^ j := Nat.succ_le_of_lt hm_lt
    have hpow_le : b ^ j ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) hdvd
    have heq : m + 1 = b ^ j := le_antisymm hm1_le hpow_le
    have hj_lt : j < (Nat.digits b (m + 1)).length := by
      rw [Nat.lt_digits_length_iff (by omega)]
      exact hpow_le
    exact lt_of_le_of_lt hle hj_lt

/-- Digitwise description of incrementing `m` to `m + 1` in base `b ≥ 2`: every digit strictly
below `j = trailingZeroCount b (m + 1)` carries from `b - 1` to `0`, digit `j` increments by `1`,
and every digit strictly above `j` is unchanged. -/
theorem digitAt_succ_eq {b : ℕ} (hb : 2 ≤ b) (m : ℕ) :
    (∀ t < trailingZeroCount b (m + 1),
        digitAt b m t = b - 1 ∧ digitAt b (m + 1) t = 0) ∧
      digitAt b (m + 1) (trailingZeroCount b (m + 1)) =
        digitAt b m (trailingZeroCount b (m + 1)) + 1 ∧
      ((Nat.digits b m).length ≤ trailingZeroCount b (m + 1) →
        digitAt b m (trailingZeroCount b (m + 1)) = 0) ∧
      (∀ t, trailingZeroCount b (m + 1) < t → digitAt b (m + 1) t = digitAt b m t) := by
  set j := trailingZeroCount b (m + 1)
  have hb0 : 0 < b := by omega
  have hdvd : b ^ j ∣ m + 1 := pow_dvd_trailingZeroCount b (m + 1)
  have hndvd : ¬ b ^ (j + 1) ∣ m + 1 :=
    not_pow_succ_dvd_trailingZeroCount hb (Nat.succ_pos m)
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq_zero : q = 0 := by omega
    rw [hq_zero, mul_zero] at hq
    omega
  have hqb_ndvd : ¬ b ∣ q := by
    intro hdiv
    obtain ⟨r, hr⟩ := hdiv
    apply hndvd
    refine ⟨r, ?_⟩
    rw [hq, hr, pow_succ]
    ring
  have hpj_pos : 0 < b ^ j := pow_pos hb0 j
  have hm_eq : m = b ^ j * (q - 1) + (b ^ j - 1) := by
    have hmul : b ^ j * q = b ^ j * (q - 1) + b ^ j := by
      calc
        b ^ j * q = b ^ j * ((q - 1) + 1) := by rw [Nat.sub_add_cancel hq_pos]
        _ = b ^ j * (q - 1) + b ^ j := by ring
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have hpow_t1 : b ^ (t + 1) ∣ b ^ j := Nat.pow_dvd_pow b (Nat.succ_le_of_lt ht)
    have hdvd_t1 : b ^ (t + 1) ∣ m + 1 := hpow_t1.trans ⟨q, hq⟩
    obtain ⟨s, hs⟩ := hdvd_t1
    have hs_pos : 0 < s := by
      by_contra hs0
      have hs_zero : s = 0 := by omega
      rw [hs_zero, mul_zero] at hs
      omega
    have hpt_pos : 0 < b ^ t := pow_pos hb0 t
    have hm1_div : (m + 1) / b ^ t = b * s := by
      rw [hs, pow_succ, mul_assoc, Nat.mul_div_right _ hpt_pos]
    have hm_t_eq : m = b ^ t * (b * (s - 1) + (b - 1)) + (b ^ t - 1) := by
      have h1 : m + 1 = b ^ t * (b * s) := by
        rw [hs, pow_succ]
        ring
      have h2 : b * s = b * (s - 1) + (b - 1) + 1 := by
        have hmul : b * s = b * ((s - 1) + 1) := by rw [Nat.sub_add_cancel hs_pos]
        rw [mul_add, mul_one] at hmul
        omega
      have h3 : b ^ t * (b * (s - 1) + (b - 1) + 1) =
          b ^ t * (b * (s - 1) + (b - 1)) + b ^ t := by ring
      rw [h2, h3] at h1
      omega
    have hm_div : m / b ^ t = b * (s - 1) + (b - 1) := by
      rw [hm_t_eq, Nat.mul_add_div hpt_pos, Nat.div_eq_of_lt (by omega : b ^ t - 1 < b ^ t),
        add_zero]
    constructor
    · rw [digitAt_eq_div_mod hb, hm_div, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · rw [digitAt_eq_div_mod hb, hm1_div, Nat.mul_mod_right]
  · have hm1_div : (m + 1) / b ^ j = q := by
      rw [hq, Nat.mul_div_right _ hpj_pos]
    have hm_div : m / b ^ j = q - 1 := by
      rw [hm_eq, Nat.mul_add_div hpj_pos, Nat.div_eq_of_lt (by omega : b ^ j - 1 < b ^ j),
        add_zero]
    have hqmod_pos : 0 < q % b := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      exact hqb_ndvd (Nat.dvd_of_mod_eq_zero h0)
    have hqmod_lt : q % b < b := Nat.mod_lt q hb0
    have hq_decomp : q - 1 = b * (q / b) + (q % b - 1) := by
      have hdiv := Nat.div_add_mod q b
      omega
    have hq1_mod : (q - 1) % b = q % b - 1 := by
      rw [hq_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [digitAt_eq_div_mod hb, digitAt_eq_div_mod hb, hm1_div, hm_div, hq1_mod]
    omega
  · exact fun hj ↦ digitAt_eq_zero_of_length_le hb hj
  · intro t ht
    set d := t - j
    have hd_pos : 1 ≤ d := by omega
    have hjt : j + d = t := by omega
    have hpow_t : b ^ t = b ^ j * b ^ d := by rw [← hjt, pow_add]
    have hpd_pos : 0 < b ^ d := pow_pos hb0 d
    have hbd : b ∣ b ^ d := dvd_pow_self b (by omega)
    have hq_rem_ne : q % b ^ d ≠ 0 := by
      intro h0
      exact hqb_ndvd (hbd.trans (Nat.dvd_of_mod_eq_zero h0))
    have hq_rem_lt : q % b ^ d < b ^ d := Nat.mod_lt q hpd_pos
    have hq_decomp : q = b ^ d * (q / b ^ d) + q % b ^ d := (Nat.div_add_mod q (b ^ d)).symm
    have hpt_pos : 0 < b ^ t := pow_pos hb0 t
    have hrem1_lt : b ^ j * (q % b ^ d) < b ^ t := by
      rw [hpow_t]
      exact Nat.mul_lt_mul_of_pos_left hq_rem_lt hpj_pos
    have hrem1_pos : 0 < b ^ j * (q % b ^ d) :=
      Nat.mul_pos hpj_pos (Nat.pos_of_ne_zero hq_rem_ne)
    have hm1_decomp : m + 1 = b ^ t * (q / b ^ d) + b ^ j * (q % b ^ d) := by
      calc
        m + 1 = b ^ j * (b ^ d * (q / b ^ d) + q % b ^ d) := by rw [hq, ← hq_decomp]
        _ = (b ^ j * b ^ d) * (q / b ^ d) + b ^ j * (q % b ^ d) := by ring
        _ = b ^ t * (q / b ^ d) + b ^ j * (q % b ^ d) := by rw [← hpow_t]
    have hm_decomp : m = b ^ t * (q / b ^ d) + (b ^ j * (q % b ^ d) - 1) := by
      omega
    have hm1_div : (m + 1) / b ^ t = q / b ^ d := by
      rw [hm1_decomp, Nat.mul_add_div hpt_pos, Nat.div_eq_of_lt hrem1_lt, add_zero]
    have hm_div : m / b ^ t = q / b ^ d := by
      rw [hm_decomp, Nat.mul_add_div hpt_pos,
        Nat.div_eq_of_lt (by omega : b ^ j * (q % b ^ d) - 1 < b ^ t), add_zero]
    rw [digitAt_eq_div_mod hb, digitAt_eq_div_mod hb, hm1_div, hm_div]

/-- For `b ≥ 2` and `N ≥ 2`, `numerationCarrySeq b N = some j` holds if and only if transitioning
from `N - 2` to `N - 1` increments the `j`-th base-`b` digit by `1`. -/
theorem numerationCarrySeq_eq_some_iff_digitAt {b N j : ℕ} (hb : 2 ≤ b) (hN : 2 ≤ N) :
    numerationCarrySeq b N = some j ↔ digitAt b (N - 1) j = digitAt b (N - 2) j + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  simp only [numerationCarrySeq_add_two, Nat.add_sub_cancel]
  have hm1_eq : m + 2 - 1 = m + 1 := by omega
  rw [hm1_eq, Option.some.injEq]
  have hdigits := digitAt_succ_eq hb m
  set j₀ := trailingZeroCount b (m + 1)
  constructor
  · rintro rfl
    exact hdigits.2.1
  · intro hinc
    rcases lt_trichotomy j j₀ with hlt | rfl | hgt
    · have h0 := (hdigits.1 j hlt).2
      omega
    · rfl
    · have heq := hdigits.2.2.2 j hgt
      omega

end CarrySequence

section Morphism

/-- Morphism image of symbol `a` in base `b`: `(b - 1)` copies of `0` followed by `a + 1`. -/
def numerationWord (b a : ℕ) : List ℕ :=
  List.replicate (b - 1) 0 ++ [a + 1]

/-- Application of the numeration substitution to a finite word. -/
def applyMorphism (b : ℕ) (w : List ℕ) : List ℕ :=
  w.flatMap (numerationWord b)

/-- The `k`-th iterate of `applyMorphism b` starting from the single letter `[0]`. -/
def iterMorphism (b : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => applyMorphism b (iterMorphism b k)

theorem numerationWord_def (b a : ℕ) :
    numerationWord b a = List.replicate (b - 1) 0 ++ [a + 1] :=
  rfl

theorem applyMorphism_def (b : ℕ) (w : List ℕ) :
    applyMorphism b w = w.flatMap (numerationWord b) :=
  rfl

@[simp]
theorem iterMorphism_zero (b : ℕ) : iterMorphism b 0 = [0] :=
  rfl

@[simp]
theorem iterMorphism_succ (b k : ℕ) :
    iterMorphism b (k + 1) = applyMorphism b (iterMorphism b k) :=
  rfl

theorem numerationWord_length {b : ℕ} (hb : 1 ≤ b) (a : ℕ) :
    (numerationWord b a).length = b := by
  rw [numerationWord_def, List.length_append, List.length_replicate, List.length_singleton]
  omega

theorem applyMorphism_length {b : ℕ} (hb : 1 ≤ b) (w : List ℕ) :
    (applyMorphism b w).length = b * w.length := by
  induction w with
  | nil => simp [applyMorphism_def]
  | cons x xs ih =>
    rw [applyMorphism_def, List.flatMap_cons, List.length_append, numerationWord_length hb x,
      ← applyMorphism_def, ih, List.length_cons]
    ring

theorem iterMorphism_length {b : ℕ} (hb : 1 ≤ b) (k : ℕ) :
    (iterMorphism b k).length = b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterMorphism_succ, applyMorphism_length hb, ih, pow_succ']

theorem iterMorphism_isPrefix_succ {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    iterMorphism b k <+: iterMorphism b (k + 1) := by
  induction k with
  | zero =>
    rw [iterMorphism_zero, iterMorphism_succ, iterMorphism_zero, applyMorphism_def,
      List.flatMap_singleton, numerationWord_def]
    obtain ⟨d, hd⟩ : ∃ d, b - 1 = d + 1 := ⟨b - 2, by omega⟩
    rw [hd, List.replicate_succ, List.cons_append]
    exact ⟨List.replicate d 0 ++ [1], rfl⟩
  | succ k ih =>
    rw [iterMorphism_succ, iterMorphism_succ, applyMorphism_def, applyMorphism_def]
    exact ih.flatMap (numerationWord b)

theorem iterMorphism_isPrefix_of_le {b : ℕ} (hb : 2 ≤ b) {k l : ℕ} (hkl : k ≤ l) :
    iterMorphism b k <+: iterMorphism b l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  clear hkl
  induction d with
  | zero => simp
  | succ d ih =>
    exact ih.trans (iterMorphism_isPrefix_succ hb (k + d))

private theorem lt_pow_add_one {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : n < b ^ (n + 1) := by
  have h2 : n < 2 ^ n := Nat.lt_pow_self (by norm_num)
  have h2b : 2 ^ n ≤ b ^ n := Nat.pow_le_pow_left hb n
  have hbpow : b ^ n ≤ b ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ n)
  exact lt_of_lt_of_le (lt_of_lt_of_le h2 h2b) hbpow

/-- The `n`-th (`0`-indexed) letter of the infinite fixed point of `applyMorphism b` starting at
`[0]`. -/
def morphismFixedPoint (b : ℕ) (hb : 2 ≤ b) (n : ℕ) : ℕ :=
  (iterMorphism b (n + 1))[n]'(by
    rw [iterMorphism_length (by omega)]
    exact lt_pow_add_one hb n)

theorem morphismFixedPoint_eq_getElem {b : ℕ} (hb : 2 ≤ b) {k n : ℕ}
    (hn : n < (iterMorphism b k).length) :
    morphismFixedPoint b hb n = (iterMorphism b k)[n]'hn := by
  rw [morphismFixedPoint]
  rcases le_or_gt k (n + 1) with hk | hk
  · exact ((iterMorphism_isPrefix_of_le hb hk).getElem hn).symm
  · exact (iterMorphism_isPrefix_of_le hb hk.le).getElem _

private theorem applyMorphism_getElem_mul_add {b : ℕ} (hb : 2 ≤ b) (w : List ℕ)
    {q r : ℕ} (hq : q < w.length) (hr : r < b)
    (hidx : b * q + r < (applyMorphism b w).length) :
    (applyMorphism b w)[b * q + r]'hidx = if r < b - 1 then 0 else w[q]'hq + 1 := by
  induction w generalizing q with
  | nil => simp at hq
  | cons x xs ih =>
    have hlen_word : (numerationWord b x).length = b := numerationWord_length (by omega) x
    have hcons : applyMorphism b (x :: xs) = numerationWord b x ++ applyMorphism b xs := by
      simp [applyMorphism_def]
    cases q with
    | zero =>
      simp only [mul_zero, zero_add] at hidx ⊢
      have hleft : r < (numerationWord b x).length := by omega
      have hget : (applyMorphism b (x :: xs))[r]'hidx = (numerationWord b x)[r]'hleft := by
        simp_rw [hcons]
        exact List.getElem_append_left hleft
      rw [hget]
      simp only [numerationWord_def]
      by_cases hlt : r < b - 1
      · have hrep : r < (List.replicate (b - 1) 0).length := by simpa using hlt
        rw [List.getElem_append_left hrep, List.getElem_replicate]
        split_ifs
        rfl
      · have hge : (List.replicate (b - 1) 0).length ≤ r := by simpa using not_lt.mp hlt
        have hr_eq : r = b - 1 := by omega
        have hidx_rep : r - (List.replicate (b - 1) 0).length = 0 := by
          rw [List.length_replicate]
          omega
        rw [List.getElem_append_right hge]
        simp only [hidx_rep, List.getElem_cons_zero]
        split_ifs
        rfl
    | succ q' =>
      have hq' : q' < xs.length := by
        simp only [List.length_cons] at hq
        omega
      have hge : (numerationWord b x).length ≤ b * (q' + 1) + r := by
        rw [hlen_word]
        nlinarith
      have hidx_xs : b * q' + r < (applyMorphism b xs).length := by
        rw [applyMorphism_length (by omega)]
        nlinarith
      have hsub : b * (q' + 1) + r - (numerationWord b x).length = b * q' + r := by
        rw [hlen_word]
        ring_nf
        omega
      have hget : (applyMorphism b (x :: xs))[b * (q' + 1) + r]'hidx =
          (applyMorphism b xs)[b * q' + r]'hidx_xs := by
        simp_rw [hcons]
        rw [List.getElem_append_right hge]
        congr 1
      rw [hget, ih hq' hidx_xs]
      rfl

theorem morphismFixedPoint_mul_add_lt {b : ℕ} (hb : 2 ≤ b) (q r : ℕ) (hr : r < b - 1) :
    morphismFixedPoint b hb (b * q + r) = 0 := by
  let w := iterMorphism b (q + 1)
  have hq : q < w.length := by
    rw [iterMorphism_length (by omega)]
    exact lt_pow_add_one hb q
  have hidx : b * q + r < (iterMorphism b (q + 2)).length := by
    rw [iterMorphism_length (by omega), pow_succ']
    calc
      b * q + r < b * q + b := by omega
      _ = b * (q + 1) := by ring
      _ ≤ b * b ^ (q + 1) := Nat.mul_le_mul_left b (lt_pow_add_one hb q)
  rw [morphismFixedPoint_eq_getElem hb hidx]
  change (applyMorphism b w)[b * q + r]'hidx = 0
  rw [applyMorphism_getElem_mul_add hb w hq (by omega) hidx]
  simp [hr]

theorem morphismFixedPoint_mul_add_sub_one {b : ℕ} (hb : 2 ≤ b) (q : ℕ) :
    morphismFixedPoint b hb (b * q + (b - 1)) = morphismFixedPoint b hb q + 1 := by
  let w := iterMorphism b (q + 1)
  have hq : q < w.length := by
    rw [iterMorphism_length (by omega)]
    exact lt_pow_add_one hb q
  have hidx : b * q + (b - 1) < (iterMorphism b (q + 2)).length := by
    rw [iterMorphism_length (by omega), pow_succ']
    calc
      b * q + (b - 1) < b * q + b := by omega
      _ = b * (q + 1) := by ring
      _ ≤ b * b ^ (q + 1) := Nat.mul_le_mul_left b (lt_pow_add_one hb q)
  rw [morphismFixedPoint_eq_getElem hb hidx]
  change (applyMorphism b w)[b * q + (b - 1)]'hidx = morphismFixedPoint b hb q + 1
  rw [applyMorphism_getElem_mul_add hb w hq (by omega) hidx]
  rw [morphismFixedPoint_eq_getElem hb hq]
  split_ifs
  · omega
  · rfl

private theorem trailingZeroCount_succ_eq_morphismFixedPoint {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    trailingZeroCount b (n + 1) = morphismFixedPoint b hb n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    let q := n / b
    let r := n % b
    have hr_lt : r < b := Nat.mod_lt n (by omega)
    have hn_eq : n = b * q + r := (Nat.div_add_mod n b).symm
    rcases lt_or_eq_of_le (Nat.le_pred_of_lt hr_lt) with hlt | heq
    · have hr_lt1 : r < b - 1 := hlt
      have hndvd : ¬ b ∣ (n + 1) := by
        rw [hn_eq]
        intro hdvd
        have hmod : (b * q + r + 1) % b = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
        have hmod2 : (b * q + (r + 1)) % b = r + 1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [add_assoc, hmod2] at hmod
        omega
      rw [trailingZeroCount_eq_zero_of_not_dvd hndvd]
      conv_rhs => rw [hn_eq]
      exact (morphismFixedPoint_mul_add_lt hb q r hr_lt1).symm
    · have hr_eq : r = b - 1 := heq
      have hsucc : n + 1 = b * (q + 1) := by
        rw [hn_eq, hr_eq]
        have hb1 : 1 ≤ b := by omega
        calc
          b * q + (b - 1) + 1 = b * q + ((b - 1) + 1) := by ring
          _ = b * q + b := by rw [Nat.sub_add_cancel hb1]
          _ = b * (q + 1) := by ring
      have hq_lt : q < n := by
        rw [hn_eq, hr_eq]
        nlinarith
      rw [hsucc, trailingZeroCount_mul hb (Nat.succ_pos q), ih q hq_lt]
      conv_rhs => rw [hn_eq, hr_eq]
      exact (morphismFixedPoint_mul_add_sub_one hb q).symm

/-- For every integer base `b ≥ 2`, `numerationCarrySeq b` consists of the Joker `none` at `N = 1`
followed at `N ≥ 2` by `some (morphismFixedPoint b hb (N - 2))`. -/
theorem numerationCarrySeq_eq_joker_cons_fixedPoint {b : ℕ} (hb : 2 ≤ b) :
    ∀ N, 2 ≤ N → numerationCarrySeq b N = some (morphismFixedPoint b hb (N - 2)) := by
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  simp only [numerationCarrySeq_add_two, Nat.add_sub_cancel]
  exact congrArg some (trailingZeroCount_succ_eq_morphismFixedPoint hb n)

end Morphism

section GeometricWeights

/-- Normalized geometric weights `((b : ℝ) - 1) / (b : ℝ) ^ (i + 1)` on `ℕ`. -/
noncomputable def numerationWeight (b i : ℕ) : ℝ :=
  ((b : ℝ) - 1) / (b : ℝ) ^ (i + 1)

theorem numerationWeight_def (b i : ℕ) :
    numerationWeight b i = ((b : ℝ) - 1) / (b : ℝ) ^ (i + 1) :=
  rfl

theorem numerationWeight_pos {b : ℕ} (hb : 2 ≤ b) (i : ℕ) :
    0 < numerationWeight b i := by
  rw [numerationWeight_def]
  have hb_real : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  positivity

theorem hasSum_numerationWeight {b : ℕ} (hb : 2 ≤ b) :
    HasSum (numerationWeight b) 1 := by
  have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hr0 : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
  have hr1 : 1 / (b : ℝ) < 1 := by
    rw [div_lt_one hb_pos]
    linarith
  have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (((b : ℝ) - 1) / (b : ℝ))
  have h1b : 1 - 1 / (b : ℝ) = ((b : ℝ) - 1) / (b : ℝ) := by
    field_simp [hb_pos.ne']
  have hb_sub : (b : ℝ) - 1 ≠ 0 := by linarith
  have hval : ((b : ℝ) - 1) / (b : ℝ) * (1 - 1 / (b : ℝ))⁻¹ = 1 := by
    rw [h1b, inv_div]
    field_simp [hb_pos.ne', hb_sub]
  rw [hval] at hgeom
  refine hgeom.congr_fun fun i ↦ ?_
  rw [numerationWeight_def, pow_succ', one_div, inv_pow]
  field_simp

/-- For every integer base `b ≥ 2`, `numerationWeight b` is a positive weight family summing
to `1`. -/
theorem isWeightFamily_numerationWeight {b : ℕ} (hb : 2 ≤ b) :
    IsWeightFamily (numerationWeight b) :=
  isWeightFamily_iff.mpr ⟨numerationWeight_pos hb, hasSum_numerationWeight hb⟩

private theorem card_filter_dvd_Icc (K d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 K).filter fun m ↦ d ∣ m).card = K / d := by
  have hcard : ((Finset.Icc 1 K).filter fun m ↦ d ∣ m).card = (Finset.Icc 1 (K / d)).card := by
    symm
    refine Finset.card_bij (fun t _ ↦ d * t) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_Icc] at ht
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.mul_pos hd ht.1, ?_⟩, dvd_mul_right d t⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp ht.2
    · intro t₁ _ t₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hd heq
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, hmK⟩, t, rfl⟩ := hm
      have ht1 : 1 ≤ t := by
        by_contra h0
        have ht0 : t = 0 := by omega
        rw [ht0, mul_zero] at hm1
        omega
      refine ⟨t, Finset.mem_Icc.mpr ⟨ht1, (Nat.le_div_iff_mul_le hd).mpr ?_⟩, rfl⟩
      linarith
  rw [hcard]
  simp

/-- Exact occurrence count of `some i` in the first `K + 1` terms of `numerationCarrySeq b` for
`b ≥ 2`: `⌊K / b ^ i⌋ - ⌊K / b ^ (i + 1)⌋`. -/
theorem occCount_numerationCarrySeq {b : ℕ} (hb : 2 ≤ b) (K i : ℕ) :
    occCount (numerationCarrySeq b) (K + 1) (some i) = K / b ^ i - K / b ^ (i + 1) := by
  classical
  rw [occCount_eq_card_filter]
  have hbij : ((Finset.Icc 1 (K + 1)).filter fun n ↦ numerationCarrySeq b n = some i).card =
      ((Finset.Icc 1 K).filter fun m ↦ trailingZeroCount b m = i).card := by
    refine Finset.card_bij (fun n _ ↦ n - 1) ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn1 : n = 1 := by omega
        rw [hn1, numerationCarrySeq_one] at hn
        exact absurd hn.2 (by simp)
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hsucc : (n - 1) + 1 = n := by omega
      have hcarry := numerationCarrySeq_succ_of_pos (b := b) (M := n - 1) (by omega)
      rw [hsucc, hn.2] at hcarry
      exact (Option.some.inj hcarry).symm
    · intro n₁ hn₁ n₂ hn₂ heq
      rw [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
      omega
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      refine ⟨m + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      rw [numerationCarrySeq_succ_of_pos (b := b) hm.1.1, hm.2]
  rw [hbij]
  let S₁ : Finset ℕ := (Finset.Icc 1 K).filter fun m ↦ b ^ i ∣ m
  let S₂ : Finset ℕ := (Finset.Icc 1 K).filter fun m ↦ b ^ (i + 1) ∣ m
  have hset : ((Finset.Icc 1 K).filter fun m ↦ trailingZeroCount b m = i) = S₁ \ S₂ := by
    ext m
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, S₁, S₂]
    constructor
    · rintro ⟨⟨hm1, hmK⟩, hm_tz⟩
      have hiff := (trailingZeroCount_eq_iff hb hm1).mp hm_tz
      exact ⟨⟨⟨hm1, hmK⟩, hiff.1⟩, fun h ↦ hiff.2 h.2⟩
    · rintro ⟨⟨⟨hm1, hmK⟩, hd1⟩, hnd⟩
      refine ⟨⟨hm1, hmK⟩, (trailingZeroCount_eq_iff hb hm1).mpr ⟨hd1, fun hd2 ↦ ?_⟩⟩
      exact hnd ⟨⟨hm1, hmK⟩, hd2⟩
  have hsub : S₂ ⊆ S₁ := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, (Nat.pow_dvd_pow b (Nat.le_succ i)).trans hm.2⟩
  rw [hset, Finset.card_sdiff_of_subset hsub]
  rw [card_filter_dvd_Icc K (b ^ i) (pow_pos (by omega) i),
    card_filter_dvd_Icc K (b ^ (i + 1)) (pow_pos (by omega) (i + 1))]

/-- At every step `M ≥ 1`, `numerationCarrySeq b` has exactly one Joker term (at `n = 1`). -/
theorem jokerCount_numerationCarrySeq (b : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    jokerCount Option.some (numerationCarrySeq b) M = 1 := by
  classical
  rw [jokerCount_def]
  have hset : ((Finset.Icc 1 M).filter fun n ↦ numerationCarrySeq b n ∉ Set.range Option.some) =
      {1} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hn1, _⟩, hnot⟩
      by_contra hne
      have hn2 : 2 ≤ n := by omega
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact hnot ⟨trailingZeroCount b (k + 1), rfl⟩
    · rintro rfl
      refine ⟨⟨le_rfl, hM⟩, ?_⟩
      rintro ⟨x, hx⟩
      rw [numerationCarrySeq_one] at hx
      exact absurd hx (by simp)
  rw [hset, Finset.card_singleton]

end GeometricWeights

section BaseTwoEquivalence

private theorem two_eq_pow_mul_odd {M : ℕ} (hM : 1 ≤ M) :
    ∃ k, M = 2 ^ trailingZeroCount 2 M * (2 * k + 1) := by
  set j := trailingZeroCount 2 M
  have hpow : 2 ^ j ∣ M := pow_dvd_trailingZeroCount 2 M
  have hndvd : ¬ 2 ^ (j + 1) ∣ M := not_pow_succ_dvd_trailingZeroCount le_rfl hM
  obtain ⟨q, hq⟩ := hpow
  have hq_odd : q % 2 = 1 := by
    by_contra hne
    have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨r, rfl⟩ := h2q
    apply hndvd
    refine ⟨r, ?_⟩
    rw [hq, pow_succ]
    ring
  refine ⟨q / 2, ?_⟩
  have hq_eq : q = 2 * (q / 2) + 1 := by omega
  conv_lhs => rw [hq, hq_eq]

private theorem deficit_numerationCarrySeq_two_of_lt {M i : ℕ} (hM : 1 ≤ M)
    (hi : i < trailingZeroCount 2 M) :
    deficit Option.some (numerationWeight 2) (numerationCarrySeq 2) M i = 0 := by
  set j := trailingZeroCount 2 M
  obtain ⟨k, hM_j⟩ := two_eq_pow_mul_odd hM
  let q := 2 * k + 1
  have hq_pos : 0 < q := by omega
  obtain ⟨d, hd⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
  have hM_eq : M = 2 ^ i * (2 ^ (d + 1) * q) := by
    change M = 2 ^ j * q at hM_j
    rw [hM_j, hd, pow_add, mul_assoc]
  let s := 2 ^ (d + 1) * q
  have hM_s : M = 2 ^ i * s := hM_eq
  have hs_pos : 0 < s := Nat.mul_pos (pow_pos (by omega) _) hq_pos
  have hs_even : 2 ∣ s := dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero d)) q
  have hpi_pos : 0 < 2 ^ i := pow_pos (by omega) i
  have hM1_eq : M - 1 = 2 ^ i * (s - 1) + (2 ^ i - 1) := by
    have hmul : 2 ^ i * s = 2 ^ i * (s - 1) + 2 ^ i := by
      calc
        2 ^ i * s = 2 ^ i * ((s - 1) + 1) := by rw [Nat.sub_add_cancel hs_pos]
        _ = 2 ^ i * (s - 1) + 2 ^ i := by ring
    omega
  have hdiv : (M - 1) / 2 ^ i = s - 1 := by
    rw [hM1_eq, Nat.mul_add_div hpi_pos,
      Nat.div_eq_of_lt (by omega : 2 ^ i - 1 < 2 ^ i), add_zero]
  have hocc : occCount (numerationCarrySeq 2) M (some i) = 2 ^ d * q := by
    have hM_succ : M = (M - 1) + 1 := by omega
    conv_lhs => rw [hM_succ, occCount_numerationCarrySeq le_rfl (M - 1) i]
    rw [pow_succ, ← Nat.div_div_eq_div_mul, hdiv]
    obtain ⟨t, ht⟩ := hs_even
    have ht_pos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0, mul_zero] at ht
      omega
    have hsub_div : (s - 1) / 2 = t - 1 := by
      rw [ht]
      omega
    have hs_half : s / 2 = 2 ^ d * q := by
      dsimp only [s]
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by omega)]
    rw [hsub_div]
    omega
  have hocc_mul : 2 ^ (i + 1) * occCount (numerationCarrySeq 2) M (some i) = M := by
    rw [hocc, hM_eq, pow_succ, pow_succ']
    ring
  have hfreq : empFreq (numerationCarrySeq 2) M (some i) = numerationWeight 2 i := by
    rw [empFreq_def, numerationWeight_def]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hcast : (2 : ℝ) ^ (i + 1) * (occCount (numerationCarrySeq 2) M (some i) : ℝ) =
        (M : ℝ) := by
      exact_mod_cast hocc_mul
    rw [div_eq_div_iff hMpos.ne' (by positivity)]
    push_cast
    linarith
  rw [deficit_def, hfreq, sub_self, max_self]

private theorem deficit_numerationCarrySeq_two_self {M : ℕ} (hM : 1 ≤ M) :
    deficit Option.some (numerationWeight 2) (numerationCarrySeq 2) M (trailingZeroCount 2 M) =
      1 / (2 * (M : ℝ)) := by
  set j := trailingZeroCount 2 M
  obtain ⟨k, hM_eq⟩ := two_eq_pow_mul_odd hM
  change M = 2 ^ j * (2 * k + 1) at hM_eq
  have hpj_pos : 0 < 2 ^ j := pow_pos (by omega) j
  have hM1_eq : M - 1 = 2 ^ j * (2 * k) + (2 ^ j - 1) := by
    have h1 : 2 ^ j * (2 * k + 1) = 2 ^ j * (2 * k) + 2 ^ j := by ring
    omega
  have hdiv : (M - 1) / 2 ^ j = 2 * k := by
    rw [hM1_eq, Nat.mul_add_div hpj_pos, Nat.div_eq_of_lt (by omega : 2 ^ j - 1 < 2 ^ j),
      add_zero]
  have hocc : occCount (numerationCarrySeq 2) M (some j) = k := by
    have hM_succ : M = (M - 1) + 1 := by omega
    conv_lhs => rw [hM_succ, occCount_numerationCarrySeq le_rfl (M - 1) j]
    rw [pow_succ, ← Nat.div_div_eq_div_mul, hdiv]
    omega
  have hdiff : numerationWeight 2 j - empFreq (numerationCarrySeq 2) M (some j) =
      1 / (2 * (M : ℝ)) := by
    rw [numerationWeight_def, empFreq_def, hocc]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hcast : (M : ℝ) = (2 : ℝ) ^ j * (2 * (k : ℝ) + 1) := by
      exact_mod_cast hM_eq
    have hpj_real : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    push_cast
    rw [hcast, pow_succ]
    field_simp
    ring
  rw [deficit_def, hdiff, max_eq_left (by positivity)]

private theorem deficit_numerationCarrySeq_two_of_gt {M i : ℕ} (hM : 1 ≤ M)
    (hi : trailingZeroCount 2 M < i) :
    deficit Option.some (numerationWeight 2) (numerationCarrySeq 2) M i <
      1 / (2 * (M : ℝ)) := by
  set j := trailingZeroCount 2 M
  obtain ⟨k, hM_j⟩ := two_eq_pow_mul_odd hM
  obtain ⟨d, hd⟩ : ∃ d, i = j + 1 + d := ⟨i - (j + 1), by omega⟩
  let t := k / 2 ^ d
  let r := k % 2 ^ d
  have hpd_pos : 0 < 2 ^ d := pow_pos (by omega) d
  have hr_lt : r < 2 ^ d := Nat.mod_lt k hpd_pos
  have hk_eq : k = 2 ^ d * t + r := (Nat.div_add_mod k (2 ^ d)).symm
  have hpi_eq : 2 ^ i = 2 ^ j * 2 ^ (d + 1) := by
    rw [hd, pow_add, pow_add, pow_one]
    ring
  have hpj_pos : 0 < 2 ^ j := pow_pos (by omega) j
  have hM_eq : M = 2 ^ i * t + 2 ^ j * (2 * r + 1) := by
    calc
      M = 2 ^ j * (2 * (2 ^ d * t + r) + 1) := by rw [hM_j, hk_eq]
      _ = (2 ^ j * (2 ^ d * 2)) * t + 2 ^ j * (2 * r + 1) := by ring
      _ = 2 ^ i * t + 2 ^ j * (2 * r + 1) := by rw [hpi_eq, pow_succ]
  have hrem1_lt : 2 ^ j * (2 * r) + (2 ^ j - 1) < 2 ^ i := by
    rw [hpi_eq, pow_succ']
    have hr2 : 2 * r + 1 < 2 * 2 ^ d := by omega
    calc
      2 ^ j * (2 * r) + (2 ^ j - 1) < 2 ^ j * (2 * r) + 2 ^ j := by omega
      _ = 2 ^ j * (2 * r + 1) := by ring
      _ < 2 ^ j * (2 * 2 ^ d) := Nat.mul_lt_mul_of_pos_left hr2 hpj_pos
  have hM1_eq : M - 1 = 2 ^ i * t + (2 ^ j * (2 * r) + (2 ^ j - 1)) := by
    have hM_pos : 2 ^ j * (2 * r + 1) = 2 ^ j * (2 * r) + 2 ^ j := by ring
    omega
  have hdiv : (M - 1) / 2 ^ i = t := by
    rw [hM1_eq, Nat.mul_add_div (pow_pos (by omega) i), Nat.div_eq_of_lt hrem1_lt, add_zero]
  have hocc : occCount (numerationCarrySeq 2) M (some i) = (t + 1) / 2 := by
    have hM_succ : M = (M - 1) + 1 := by omega
    conv_lhs => rw [hM_succ, occCount_numerationCarrySeq le_rfl (M - 1) i]
    rw [pow_succ, ← Nat.div_div_eq_div_mul, hdiv]
    have hhalf : ∀ n : ℕ, n - n / 2 = (n + 1) / 2 := fun n ↦ by omega
    exact hhalf t
  have ht_le : t ≤ 2 * occCount (numerationCarrySeq 2) M (some i) := by
    rw [hocc]
    omega
  have hM_lt_nat : M < 2 ^ (i + 1) * occCount (numerationCarrySeq 2) M (some i) + 2 ^ i := by
    have hrem_lt : 2 ^ j * (2 * r + 1) < 2 ^ i := by
      rw [hpi_eq, pow_succ']
      exact Nat.mul_lt_mul_of_pos_left (by omega) hpj_pos
    calc
      M = 2 ^ i * t + 2 ^ j * (2 * r + 1) := hM_eq
      _ < 2 ^ i * t + 2 ^ i := Nat.add_lt_add_left hrem_lt _
      _ ≤ 2 ^ i * (2 * occCount (numerationCarrySeq 2) M (some i)) + 2 ^ i :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ht_le) _
      _ = 2 ^ (i + 1) * occCount (numerationCarrySeq 2) M (some i) + 2 ^ i := by
        rw [pow_succ]
        ring
  have hM_lt : (M : ℝ) <
      (2 : ℝ) ^ (i + 1) * (occCount (numerationCarrySeq 2) M (some i) : ℝ) + (2 : ℝ) ^ i := by
    exact_mod_cast hM_lt_nat
  have hdiff_lt : numerationWeight 2 i - empFreq (numerationCarrySeq 2) M (some i) <
      1 / (2 * (M : ℝ)) := by
    rw [numerationWeight_def, empFreq_def]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hp_pos : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
    have h21 : ((2 : ℝ) - 1) / (2 : ℝ) ^ (i + 1) = 1 / (2 : ℝ) ^ (i + 1) := by ring
    push_cast
    rw [h21, div_sub_div _ _ hp_pos.ne' hMpos.ne',
      div_lt_div_iff₀ (mul_pos hp_pos hMpos) (by positivity)]
    have hexp : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by rw [pow_succ']
    nlinarith
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [deficit_def]
  exact max_lt hdiff_lt (by positivity)

/-- The base-`2` numeration carry sequence obeys the strict democratic rule from step `1` with
tie-breaking `id` and fallback `0`. -/
theorem numerationCarrySeq_two_isStrictDemocraticRule :
    IsStrictDemocraticRule Option.some (numerationWeight 2) (numerationCarrySeq 2) 1 id 0 := by
  rw [isStrictDemocraticRule_iff]
  refine ⟨le_rfl, injective_id, ?_, ?_⟩
  · intro M hM _
    set j := trailingZeroCount 2 M
    refine ⟨j, numerationCarrySeq_succ_of_pos hM, ?_, ?_⟩
    · intro b
      rcases lt_trichotomy b j with hlt | rfl | hgt
      · rw [deficit_numerationCarrySeq_two_of_lt hM hlt, deficit_numerationCarrySeq_two_self hM]
        have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        positivity
      · exact le_rfl
      · exact (deficit_numerationCarrySeq_two_of_gt hM hgt).le.trans_eq
          (deficit_numerationCarrySeq_two_self hM).symm
    · intro b hbd
      rcases lt_trichotomy b j with hlt | rfl | hgt
      · rw [deficit_numerationCarrySeq_two_of_lt hM hlt, deficit_numerationCarrySeq_two_self hM]
          at hbd
        have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        linarith [show (0 : ℝ) < 1 / (2 * (M : ℝ)) by positivity]
      · exact le_rfl
      · have hlt_d := deficit_numerationCarrySeq_two_of_gt hM hgt
        rw [← deficit_numerationCarrySeq_two_self hM] at hlt_d
        linarith
  · intro M hM hzero
    have hself := deficit_numerationCarrySeq_two_self hM
    rw [hzero (trailingZeroCount 2 M)] at hself
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    linarith [show (0 : ℝ) < 1 / (2 * (M : ℝ)) by positivity]

/-- For every `n ≥ 1`, the base-`2` numeration carry sequence agrees with the deterministic
democratic sequence on `ℕ` embedded via `Option.some` starting from the Joker `none`. -/
theorem numerationCarrySeq_two_eq_democraticSeq :
    ∀ n, 1 ≤ n →
      numerationCarrySeq 2 n =
        democraticSeq Option.some (numerationWeight 2) (isWeightFamily_numerationWeight le_rfl)
          id 0 1 (fun _ ↦ none) n := by
  refine democraticSeq_unique (isWeightFamily_numerationWeight le_rfl) injective_id
    numerationCarrySeq_two_isStrictDemocraticRule fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hn1 : n = 1 := by omega
  subst hn1
  rfl

/-- Every letter `i : ℕ` appears in `numerationCarrySeq 2` with asymptotic frequency
`1 / 2 ^ (i + 1)`. -/
theorem numerationCarrySeq_two_tendsto_empFreq :
    ∀ i : ℕ, Filter.Tendsto (fun N ↦ empFreq (numerationCarrySeq 2) N (some i))
      Filter.atTop (𝓝 (numerationWeight 2 i)) :=
  theorem1_tendsto_empFreq (isWeightFamily_numerationWeight le_rfl) (Option.some_injective ℕ)
    numerationCarrySeq_two_isStrictDemocraticRule.isDemocraticRule

end BaseTwoEquivalence

section Section2Errata

/-- Unnormalized geometric weights `(1 / k ^ (i + 1)) * (1 - 1 / k)` on `ℕ`. -/
noncomputable def prop4PaperWeight (k i : ℕ) : ℝ :=
  (1 / (k : ℝ) ^ (i + 1)) * (1 - 1 / (k : ℝ))

theorem prop4PaperWeight_def (k i : ℕ) :
    prop4PaperWeight k i = (1 / (k : ℝ) ^ (i + 1)) * (1 - 1 / (k : ℝ)) :=
  rfl

/-- For every integer `k ≥ 2`, the weights `(1 / k ^ (i + 1)) * (1 - 1 / k)` sum to `1 / k ≠ 1`
and hence do not form a weight family. -/
theorem erratum_sec2_prop4_weight_sum {k : ℕ} (hk : 2 ≤ k) :
    HasSum (prop4PaperWeight k) (1 / (k : ℝ)) ∧
      (∑' i, prop4PaperWeight k i) ≠ 1 ∧ ¬ IsWeightFamily (prop4PaperWeight k) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hr0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  have hr1 : 1 / (k : ℝ) < 1 := by
    rw [div_lt_one hk_pos]
    linarith
  have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((1 / (k : ℝ)) * (1 - 1 / (k : ℝ)))
  have hval : (1 / (k : ℝ)) * (1 - 1 / (k : ℝ)) * (1 - 1 / (k : ℝ))⁻¹ = 1 / (k : ℝ) := by
    have hne : (1 : ℝ) - 1 / (k : ℝ) ≠ 0 := sub_ne_zero.mpr hr1.ne'
    rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
  rw [hval] at hgeom
  have hsum : HasSum (prop4PaperWeight k) (1 / (k : ℝ)) := by
    refine hgeom.congr_fun fun i ↦ ?_
    rw [prop4PaperWeight_def, pow_succ', one_div, mul_inv, one_div]
    ring
  have htsum : ∑' i, prop4PaperWeight k i = 1 / (k : ℝ) := hsum.tsum_eq
  have hne1 : (1 : ℝ) / (k : ℝ) ≠ 1 := by
    intro heq
    have h1 : (1 : ℝ) = (k : ℝ) := by
      field_simp at heq
      linarith
    linarith
  refine ⟨hsum, htsum ▸ hne1, fun hw ↦ ?_⟩
  have h1 : ∑' i, prop4PaperWeight k i = 1 := hw.tsum_eq_one
  exact hne1 (htsum ▸ h1)

/-- For every integer base `b ≥ 3` and every starting rank `k ≥ 1`, `numerationCarrySeq b` does
not obey `IsDemocraticRule` for `numerationWeight b` from step `k`. -/
theorem erratum_sec2_numeration_ne_democratic {b : ℕ} (hb : 3 ≤ b) :
    ∀ k, 1 ≤ k → ¬ IsDemocraticRule Option.some (numerationWeight b) (numerationCarrySeq b) k := by
  intro k hk hd
  let r := k + 1
  have hr1 : 1 ≤ r := by omega
  have hk_pow : k + 1 < b ^ r := Nat.lt_pow_self (by omega : 1 < b)
  let M := b ^ r - 1
  have hkM : k ≤ M := by omega
  have hM1 : 1 ≤ M := hk.trans hkM
  have hM2 : 2 ≤ M := by
    have h9 : 9 ≤ b ^ r := by
      calc
        9 = 3 ^ 2 := by norm_num
        _ ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
        _ ≤ b ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hb_pow_eq : b ^ r = b * b ^ (r - 1) := by
    have hr_eq : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr_eq, pow_succ']
  have hndvd_M : ¬ b ∣ M := by
    intro hdvd
    have hsub : b ∣ b ^ r - M := Nat.dvd_sub (hb_pow_eq ▸ dvd_mul_right b _) hdvd
    have hone : b ^ r - M = 1 := by omega
    rw [hone] at hsub
    have hle : b ≤ 1 := Nat.le_of_dvd Nat.one_pos hsub
    omega
  have hu_next : numerationCarrySeq b (M + 1) = some 0 := by
    rw [numerationCarrySeq_succ_of_pos hM1, trailingZeroCount_eq_zero_of_not_dvd hndvd_M]
  have hK_eq : M - 1 = b ^ r - 2 := by omega
  have hocc0 : occCount (numerationCarrySeq b) M (some 0) = b ^ r - b ^ (r - 1) - 1 := by
    have hM_succ : M = (M - 1) + 1 := by omega
    conv_lhs => rw [hM_succ, occCount_numerationCarrySeq (by omega) (M - 1) 0]
    rw [pow_zero, pow_one, Nat.div_one, hK_eq]
    have hdiv : (b ^ r - 2) / b = b ^ (r - 1) - 1 := by
      have hp1_pos : 0 < b ^ (r - 1) := pow_pos (by omega) _
      have heq : b ^ r - 2 = b * (b ^ (r - 1) - 1) + (b - 2) := by
        have hmul : b * b ^ (r - 1) = b * (b ^ (r - 1) - 1) + b := by
          calc
            b * b ^ (r - 1) = b * ((b ^ (r - 1) - 1) + 1) := by rw [Nat.sub_add_cancel hp1_pos]
            _ = b * (b ^ (r - 1) - 1) + b := by ring
        omega
      rw [heq, Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt (by omega : b - 2 < b),
        add_zero]
    rw [hdiv]
    have hp1_pos : 0 < b ^ (r - 1) := pow_pos (by omega) _
    have hbr_ge : b ^ (r - 1) + 2 ≤ b ^ r := by
      rw [hb_pow_eq]
      nlinarith
    omega
  have hdef0 : deficit Option.some (numerationWeight b) (numerationCarrySeq b) M 0 =
      1 / ((b : ℝ) * (M : ℝ)) := by
    have hdiff : numerationWeight b 0 - empFreq (numerationCarrySeq b) M (some 0) =
        1 / ((b : ℝ) * (M : ℝ)) := by
      rw [numerationWeight_def, empFreq_def, pow_one, hocc0]
      have hM_real : (M : ℝ) = (b : ℝ) ^ r - 1 := by
        have h1 : 1 ≤ b ^ r := Nat.one_le_pow r b (by omega)
        change ((b ^ r - 1 : ℕ) : ℝ) = (b : ℝ) ^ r - 1
        rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
      have h1 : b ^ (r - 1) ≤ b ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      have hp1_pos : 0 < b ^ (r - 1) := pow_pos (by omega) _
      have hbr_ge : b ^ (r - 1) + 2 ≤ b ^ r := by
        rw [hb_pow_eq]
        nlinarith
      have h2 : 1 ≤ b ^ r - b ^ (r - 1) := by omega
      have hocc_real : ((b ^ r - b ^ (r - 1) - 1 : ℕ) : ℝ) =
          (b : ℝ) ^ r - (b : ℝ) ^ (r - 1) - 1 := by
        rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
      have hb_pow_real : (b : ℝ) ^ r = (b : ℝ) * (b : ℝ) ^ (r - 1) := by
        exact_mod_cast hb_pow_eq
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
      have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      rw [hocc_real, hM_real, hb_pow_real]
      have hM_real' : (b : ℝ) * (b : ℝ) ^ (r - 1) - 1 ≠ 0 := by
        rw [← hb_pow_real, ← hM_real]
        exact hMpos.ne'
      field_simp [hbpos.ne', hM_real']
      ring
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    rw [deficit_def, hdiff, max_eq_left (by positivity)]
  have hocc_r : occCount (numerationCarrySeq b) M (some r) = 0 := by
    have hM_succ : M = (M - 1) + 1 := by omega
    rw [hM_succ, occCount_numerationCarrySeq (by omega) (M - 1) r, hK_eq]
    have hlt1 : b ^ r - 2 < b ^ r := by omega
    have hlt2 : b ^ r - 2 < b ^ (r + 1) :=
      lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) (Nat.le_succ r))
    rw [Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2, Nat.sub_self]
  have hdefr : deficit Option.some (numerationWeight b) (numerationCarrySeq b) M r =
      numerationWeight b r :=
    deficit_eq_weight_of_occCount_eq_zero (numerationWeight_pos (by omega) r).le hocc_r
  have hpos_r : 0 < deficit Option.some (numerationWeight b) (numerationCarrySeq b) M r := by
    rw [hdefr]
    exact numerationWeight_pos (by omega) r
  obtain ⟨_, _, hmax⟩ := isDemocraticRule_iff.mp hd
  obtain ⟨a, ha_eq, ha_max⟩ := hmax M hkM ⟨r, hpos_r⟩
  have ha0 : a = 0 := Option.some.inj (ha_eq.symm.trans hu_next)
  subst ha0
  have hle := ha_max r
  rw [hdef0, hdefr, numerationWeight_def] at hle
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hle
  have hM_real : (M : ℝ) = (b : ℝ) ^ r - 1 := by
    have h1 : 1 ≤ b ^ r := Nat.one_le_pow r b (by omega)
    change ((b ^ r - 1 : ℕ) : ℝ) = (b : ℝ) ^ r - 1
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  have hbr_ge : (b : ℝ) ≤ (b : ℝ) ^ r := by
    exact_mod_cast Nat.le_self_pow (by omega : r ≠ 0) b
  have hb_real : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hpow_exp : (b : ℝ) ^ (r + 1) = (b : ℝ) ^ r * (b : ℝ) := pow_succ (b : ℝ) r
  rw [hM_real, hpow_exp] at hle
  have hmul_b : ((b : ℝ) - 2) * (b : ℝ) ≤ ((b : ℝ) - 2) * (b : ℝ) ^ r :=
    mul_le_mul_of_nonneg_left hbr_ge (by linarith)
  have hmul_sq : (0 : ℝ) ≤ (b : ℝ) * ((b : ℝ) - 3) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Concrete base-`10` falsification at `M = 6` (`u 7 = some 0` while `D_6(0) = 1 / 15 < 9 / 100 =
D_6(1)`). -/
theorem erratum_sec2_base10_step7 :
    numerationCarrySeq 10 7 = some 0 ∧
      deficit Option.some (numerationWeight 10) (numerationCarrySeq 10) 6 0 = 1 / 15 ∧
      deficit Option.some (numerationWeight 10) (numerationCarrySeq 10) 6 1 = 9 / 100 ∧
      deficit Option.some (numerationWeight 10) (numerationCarrySeq 10) 6 0 <
        deficit Option.some (numerationWeight 10) (numerationCarrySeq 10) 6 1 ∧
      ∀ k, 1 ≤ k →
        ¬ IsDemocraticRule Option.some (numerationWeight 10) (numerationCarrySeq 10) k := by
  have hu7 : numerationCarrySeq 10 7 = some 0 := by
    rw [show (7 : ℕ) = 5 + 2 by rfl, numerationCarrySeq_add_two]
    congr 1
    exact trailingZeroCount_eq_zero_of_not_dvd (by omega)
  have hocc0 : occCount (numerationCarrySeq 10) 6 (some 0) = 5 := by
    rw [show (6 : ℕ) = 5 + 1 by rfl, occCount_numerationCarrySeq (by omega) 5 0]
    norm_num
  have hocc1 : occCount (numerationCarrySeq 10) 6 (some 1) = 0 := by
    rw [show (6 : ℕ) = 5 + 1 by rfl, occCount_numerationCarrySeq (by omega) 5 1]
    norm_num
  have hdef0 : deficit Option.some (numerationWeight 10) (numerationCarrySeq 10) 6 0 = 1 / 15 := by
    rw [deficit_def, numerationWeight_def, empFreq_def, hocc0]
    norm_num
  have hdef1 : deficit Option.some (numerationWeight 10) (numerationCarrySeq 10) 6 1 = 9 / 100 := by
    rw [deficit_def, numerationWeight_def, empFreq_def, hocc1]
    norm_num
  refine ⟨hu7, hdef0, hdef1, ?_, erratum_sec2_numeration_ne_democratic (by norm_num)⟩
  rw [hdef0, hdef1]
  norm_num

end Section2Errata

section BenchmarksAndSection1Errata

/-- Non-vacuity witness on the infinite alphabet `ℕ` using `numerationWeight 2`: `democraticSeq`
satisfies `IsStrictDemocraticRule` and every letter's empirical frequency converges to its assigned
weight. -/
theorem nonvacuity_infinite_democraticSeq :
    Infinite ℕ ∧
      IsWeightFamily (numerationWeight 2) ∧
      IsStrictDemocraticRule id (numerationWeight 2)
        (democraticSeq id (numerationWeight 2) (isWeightFamily_numerationWeight le_rfl)
          id 0 1 (fun _ ↦ 0)) 1 id 0 ∧
      ∀ i : ℕ, Filter.Tendsto
        (fun N ↦ empFreq (democraticSeq id (numerationWeight 2)
          (isWeightFamily_numerationWeight le_rfl) id 0 1 (fun _ ↦ 0)) N i)
        Filter.atTop (𝓝 (numerationWeight 2 i)) := by
  have hw := isWeightFamily_numerationWeight le_rfl
  refine ⟨inferInstance, hw,
    democraticSeq_isStrictDemocraticRule hw injective_id 0 le_rfl (fun _ ↦ 0),
    democraticSeq_tendsto injective_id hw injective_id 0 le_rfl (fun _ ↦ 0)⟩

/-- Counterexample to a monotone infinite-alphabet ordering: `numerationWeight 2` is a weight
family on `ℕ` admitting no monotone bijection `ℕ ≃ ℕ`, while `Equiv.refl ℕ` yields an antitone
enumeration. -/
theorem erratum_alphabet_ordering_infinite_witness :
    IsWeightFamily (numerationWeight 2) ∧
      (∀ e : ℕ ≃ ℕ, ¬ Monotone (numerationWeight 2 ∘ e)) ∧
      Antitone (numerationWeight 2 ∘ Equiv.refl ℕ) := by
  have hw := isWeightFamily_numerationWeight le_rfl
  refine ⟨hw, fun e ↦ hw.not_monotone_enum e, fun i j hij ↦ ?_⟩
  simp only [Function.comp_apply, Equiv.refl_apply, numerationWeight_def]
  have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ (j + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hij)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow

/-- Joker-prefix counterexample to the deficit-excess balance identity at all ranks `M ≥ 1`:
`numerationCarrySeq 2` satisfies `IsStrictDemocraticRule` with `numerationWeight 2`, yet
`(∑' a, D_M(a)) - (∑' a, E_M(a)) = 1 / M > 0` for every `M ≥ 1`. -/
theorem erratum_lemma1_joker_positive :
    IsWeightFamily (numerationWeight 2) ∧
      IsStrictDemocraticRule Option.some (numerationWeight 2) (numerationCarrySeq 2) 1 id 0 ∧
      ∀ M : ℕ, 1 ≤ M →
        (∑' a, deficit Option.some (numerationWeight 2) (numerationCarrySeq 2) M a) -
            (∑' a, excess Option.some (numerationWeight 2) (numerationCarrySeq 2) M a) =
          1 / (M : ℝ) ∧
        0 < (∑' a, deficit Option.some (numerationWeight 2) (numerationCarrySeq 2) M a) -
            (∑' a, excess Option.some (numerationWeight 2) (numerationCarrySeq 2) M a) := by
  have hw := isWeightFamily_numerationWeight le_rfl
  refine ⟨hw, numerationCarrySeq_two_isStrictDemocraticRule, fun M hM ↦ ?_⟩
  have hbal := tsum_deficit_sub_tsum_excess hw (Option.some_injective ℕ) (numerationCarrySeq 2) hM
  rw [jokerCount_numerationCarrySeq 2 hM, Nat.cast_one] at hbal
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  exact ⟨hbal, hbal.symm ▸ one_div_pos.mpr hMpos⟩

/-- Counterexample showing `D_M(a) = λ(a)` can occur in a strict democratic sequence when `a` has
not yet appeared: on `Fin 2` with equal weights `1 / 2` and `u 1 = 0`, `D_1(1) = λ(1)`. -/
theorem erratum_lemma2_equality_witness :
    let w : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    ∃ (hw : IsWeightFamily w),
      let u := democraticFinSeq w hw 0
      IsStrictDemocraticRule id w u 1 Fin.val 0 ∧
        deficit id w u 1 1 = w 1 ∧
        ¬ deficit id w u 1 1 < w 1 := by
  let w : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hw : IsWeightFamily w := by
    rw [isWeightFamily_iff]
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    have hsum : ∑ i : Fin 2, w i = 1 := by
      simp only [Fin.sum_univ_two, w]
      norm_num
    rw [← hsum]
    exact hasSum_fintype w
  refine ⟨hw, isStrictDemocraticRule_democraticFinSeq w hw 0, ?_, ?_⟩
  · have hocc : occCount (democraticFinSeq w hw 0) 1 1 = 0 := by
      refine occCount_eq_zero_of_forall_ne fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      have hn1 : n = 1 := by omega
      subst hn1
      rw [democraticFinSeq_one]
      decide
    exact deficit_eq_weight_of_occCount_eq_zero (hw.nonneg 1) hocc
  · have hocc : occCount (democraticFinSeq w hw 0) 1 1 = 0 := by
      refine occCount_eq_zero_of_forall_ne fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      have hn1 : n = 1 := by omega
      subst hn1
      rw [democraticFinSeq_one]
      decide
    rw [deficit_eq_weight_of_occCount_eq_zero (hw.nonneg 1) hocc]
    exact lt_irrefl _

/-- Counterexample showing `D_{N_i}(b) > λ(a_i)` can occur at the first-appearance step `N_i > k`:
on `Fin 2` with weights `(4 / 5, 1 / 5)` starting at `u 1 = 0`, letter `1` first appears at
`N = 2 > 1`, where `D_2(0) = 3 / 10 > 1 / 5 = λ(1)` (consistent with `D_2(0) ≤ λ(1) + 1 / 2`). -/
theorem erratum_lemma4_post_step_exceeds_weight :
    let w : Fin 2 → ℝ := fun i ↦ if i = 0 then (4 / 5 : ℝ) else 1 / 5
    ∃ (hw : IsWeightFamily w),
      let u := democraticFinSeq w hw 0
      IsStrictDemocraticRule id w u 1 Fin.val 0 ∧
        u 1 = 0 ∧ u 2 = 1 ∧
        (∀ n ∈ Finset.Icc 1 1, u n ≠ 1) ∧
        deficit id w u 2 0 = 3 / 10 ∧
        w 1 < deficit id w u 2 0 ∧
        deficit id w u 2 0 ≤ w 1 + 1 / (2 : ℝ) := by
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then (4 / 5 : ℝ) else 1 / 5
  have hw : IsWeightFamily w := by
    rw [isWeightFamily_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [w]
    · have hsum : ∑ i : Fin 2, w i = 1 := by
        simp only [Fin.sum_univ_two, w]
        norm_num
      rw [← hsum]
      exact hasSum_fintype w
  let u := democraticFinSeq w hw 0
  have hsd := isStrictDemocraticRule_democraticFinSeq w hw 0
  have hu1 : u 1 = 0 := democraticFinSeq_one w hw 0
  have hocc1_0 : occCount u 1 0 = 1 := by
    classical
    rw [occCount_one, hu1]
    simp
  have hocc1_1 : occCount u 1 1 = 0 := by
    classical
    rw [occCount_one, hu1]
    simp
  have hdef1_0 : deficit id w u 1 0 = 0 := by
    simp only [deficit_def, empFreq_def, id_eq, hocc1_0]
    norm_num [w]
  have hdef1_1 : deficit id w u 1 1 = 1 / 5 := by
    simp only [deficit_def, empFreq_def, id_eq, hocc1_1]
    norm_num [w]
  have hpos1 : 0 < deficit id w u 1 1 := by
    rw [hdef1_1]
    norm_num
  have hu2 : u 2 = 1 := by
    obtain ⟨_, _, hmax, _⟩ := isStrictDemocraticRule_iff.mp hsd
    obtain ⟨a, ha_eq, ha_max, _⟩ := hmax 1 le_rfl ⟨1, hpos1⟩
    fin_cases a
    · have hle := ha_max 1
      change deficit id w u 1 1 ≤ deficit id w u 1 0 at hle
      rw [hdef1_0, hdef1_1] at hle
      norm_num at hle
    · exact ha_eq
  have hfirst : ∀ n ∈ Finset.Icc 1 1, u n ≠ 1 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn1 : n = 1 := by omega
    rw [hn1, hu1]
    decide
  have hocc2_0 : occCount u 2 0 = 1 := by
    rw [occCount_succ_of_ne (by rw [hu2]; decide), hocc1_0]
  have hdef2_0 : deficit id w u 2 0 = 3 / 10 := by
    simp only [deficit_def, empFreq_def, id_eq, hocc2_0]
    norm_num [w]
  refine ⟨hw, hsd, hu1, hu2, hfirst, hdef2_0, ?_, ?_⟩
  · rw [hdef2_0]
    norm_num [w]
  · exact lemma4_post_step injective_id hsd.isDemocraticRule (hw.pos 1) (by omega) hu2 hfirst 0

end BenchmarksAndSection1Errata

end Papers.arxiv_2401_03866
