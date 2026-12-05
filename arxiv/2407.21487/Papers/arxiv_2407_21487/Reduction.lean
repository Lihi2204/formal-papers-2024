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

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Papers.arxiv_2407_21487.Defs

import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Triangular Numbers with a Single Repeated Digit: Modular Reduction and Hensel Refutation

This module formalizes the modular reduction, decimal digit expansions, elimination of the digits
`d ∈ {2, 3, 4, 7, 8, 9}`, and Hensel-lifting refutation of Ballew and Weger's claim from Section 2
of Christian Hercher and Karl Fegert, "Triangular Numbers With a Single Repeated Digit"
(`arXiv:2407.21487v2`).

## Main declarations

* `Papers.arxiv_2407_21487.not_isSquare_zmod_ten_three_or_seven`,
  `Papers.arxiv_2407_21487.not_isSquare_triangularRepdigitD_of_mem`,
  `Papers.arxiv_2407_21487.no_triangular_repdigit_of_mem_two_four_seven_nine`:
  quadratic nonresiduosity of `3` and `7` modulo `10`, eliminating `d ∈ {2, 4, 7, 9}`.
* `Papers.arxiv_2407_21487.digits_triangularRepdigitD_one`,
  `Papers.arxiv_2407_21487.digits_triangularRepdigitD_three`,
  `Papers.arxiv_2407_21487.triangularRepdigitD_three_modEq_100`,
  `Papers.arxiv_2407_21487.digits_triangularRepdigitD_five`,
  `Papers.arxiv_2407_21487.digits_triangularRepdigitD_six`,
  `Papers.arxiv_2407_21487.digits_triangularRepdigitD_eight`,
  `Papers.arxiv_2407_21487.triangularRepdigitD_eight_modEq_100`:
  exact decimal digit expansions and mod-`100` congruences of `D(d, i)` for `d ∈ {1, 3, 5, 6, 8}`.
* `Papers.arxiv_2407_21487.zmod_100_sq_ne_five_and_ne_65`,
  `Papers.arxiv_2407_21487.d_three_i_one_eq`,
  `Papers.arxiv_2407_21487.triangular_repdigit_d_three_iff`,
  `Papers.arxiv_2407_21487.no_triangular_repdigit_d_eight`:
  elimination of `d = 8` for all `i ≥ 1` and of `d = 3` for all `(k, i) ≠ (2, 1)` via squares
  modulo `100`.
* `Papers.arxiv_2407_21487.ballew_weger_counterexample`,
  `Papers.arxiv_2407_21487.exists_padicInt_two_nine_mul_sq_eq_one_of_mod_eight`,
  `Papers.arxiv_2407_21487.exists_padicInt_five_nine_mul_sq_eq_one_of_mod_five`,
  `Papers.arxiv_2407_21487.exists_sq_modEq_triangularRepdigitD_one`:
  the explicit counterexample `8072917 ^ 2 ≡ 88888889 [MOD 10 ^ 8]` and the Hensel-lifting
  construction over `ℤ_[2]` and `ℤ_[5]` producing squares ending in arbitrarily many digits `8`
  followed by `9`.

## Source correspondence

* Section 2 ("Reduction and reformulation of the problem") of
  `main.tex`:
  * Elimination of `d ∈ {2, 4, 7, 9}` modulo `10`:
    `Papers.arxiv_2407_21487.not_isSquare_zmod_ten_three_or_seven`,
    `Papers.arxiv_2407_21487.not_isSquare_triangularRepdigitD_of_mem`,
    `Papers.arxiv_2407_21487.no_triangular_repdigit_of_mem_two_four_seven_nine`.
  * Decimal forms of `D(d, i)` for `d ∈ {1, 3, 5, 6, 8}`:
    `Papers.arxiv_2407_21487.digits_triangularRepdigitD_one`,
    `Papers.arxiv_2407_21487.digits_triangularRepdigitD_three`,
    `Papers.arxiv_2407_21487.digits_triangularRepdigitD_five`,
    `Papers.arxiv_2407_21487.digits_triangularRepdigitD_six`,
    `Papers.arxiv_2407_21487.digits_triangularRepdigitD_eight`.
  * Elimination of `d = 3` (except `T_2 = 3`) and `d = 8` modulo `100`:
    `Papers.arxiv_2407_21487.triangularRepdigitD_three_modEq_100`,
    `Papers.arxiv_2407_21487.triangularRepdigitD_eight_modEq_100`,
    `Papers.arxiv_2407_21487.zmod_100_sq_ne_five_and_ne_65`,
    `Papers.arxiv_2407_21487.d_three_i_one_eq`,
    `Papers.arxiv_2407_21487.triangular_repdigit_d_three_iff`,
    `Papers.arxiv_2407_21487.no_triangular_repdigit_d_eight`.
* Section 2, "The false statement" (Ballew–Weger refutation & Hensel lifting):
  * Counterexample `8072917 ^ 2 = ...88888889`:
    `Papers.arxiv_2407_21487.ballew_weger_counterexample`.
  * Hensel lifting over `ℤ_[2]` and `ℤ_[5]` and CRT synthesis modulo `10 ^ i`:
    `Papers.arxiv_2407_21487.exists_padicInt_two_nine_mul_sq_eq_one_of_mod_eight`,
    `Papers.arxiv_2407_21487.exists_padicInt_five_nine_mul_sq_eq_one_of_mod_five`,
    `Papers.arxiv_2407_21487.exists_sq_modEq_triangularRepdigitD_one`.
-/

@[expose] public section

namespace Papers.arxiv_2407_21487

/-! ### Mod-10 Elimination (`d ∈ {2, 4, 7, 9}`) -/

/-- Neither `3` nor `7` is a square in `ZMod 10`; equivalently, no `x : ZMod 10` satisfies
`x ^ 2 = 3` or `x ^ 2 = 7`. -/
theorem not_isSquare_zmod_ten_three_or_seven :
    ¬ IsSquare (3 : ZMod 10) ∧ ¬ IsSquare (7 : ZMod 10) := by
  constructor <;> · rintro ⟨x, hx⟩; revert x hx; decide

/-- For `d ∈ {2, 4, 7, 9}` and `1 ≤ i`, `triangularRepdigitD d i` is congruent to `3` or `7`
modulo `10` and therefore is not a perfect square. -/
theorem not_isSquare_triangularRepdigitD_of_mem {d i : ℕ}
    (hd : d ∈ ({2, 4, 7, 9} : Set ℕ)) (hi : 1 ≤ i) :
    ¬ IsSquare (triangularRepdigitD d i) := by
  intro hsq
  have hsq10 : IsSquare ((triangularRepdigitD d i : ℕ) : ZMod 10) :=
    hsq.map (Nat.castRingHom (ZMod 10))
  have hmod : ((triangularRepdigitD d i : ℕ) : ZMod 10) = ((1 + 8 * d : ℕ) : ZMod 10) :=
    (ZMod.natCast_eq_natCast_iff _ _ 10).mpr (triangularRepdigitD_modEq_ten d hi)
  rw [hmod] at hsq10
  rcases hd with rfl | rfl | rfl | rfl
  · rw [show ((1 + 8 * 2 : ℕ) : ZMod 10) = 7 by decide] at hsq10
    exact not_isSquare_zmod_ten_three_or_seven.2 hsq10
  · rw [show ((1 + 8 * 4 : ℕ) : ZMod 10) = 3 by decide] at hsq10
    exact not_isSquare_zmod_ten_three_or_seven.1 hsq10
  · rw [show ((1 + 8 * 7 : ℕ) : ZMod 10) = 7 by decide] at hsq10
    exact not_isSquare_zmod_ten_three_or_seven.2 hsq10
  · rw [show ((1 + 8 * 9 : ℕ) : ZMod 10) = 3 by decide] at hsq10
    exact not_isSquare_zmod_ten_three_or_seven.1 hsq10

/-- No triangular number `polygonalNumber 3 k` equals `d * Nat.repunit 10 i` when
`d ∈ {2, 4, 7, 9}` and `1 ≤ i`. -/
theorem no_triangular_repdigit_of_mem_two_four_seven_nine {d i k : ℕ}
    (hd : d ∈ ({2, 4, 7, 9} : Set ℕ)) (hi : 1 ≤ i) :
    polygonalNumber 3 k ≠ d * Nat.repunit 10 i := by
  intro hk
  have hsq := (polygonalNumber_three_eq_mul_repunit_iff_sq k d i).mp hk
  exact not_isSquare_triangularRepdigitD_of_mem hd hi ⟨2 * k + 1, by rw [← sq, hsq]⟩

/-! ### Decimal Digit Expansions and Mod-100 Eliminations (`d ∈ {1, 3, 5, 6, 8}`) -/

private lemma ten_pow_eq_nine_mul_repunit_add_one (m : ℕ) :
    10 ^ m = 9 * Nat.repunit 10 m + 1 := by
  have hrep : 9 * Nat.repunit 10 m = 10 ^ m - 1 := Nat.sub_one_mul_repunit 10 m
  have h10 : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by decide)
  omega

private lemma digits_ten_of_ofDigits_append_singleton {n c : ℕ} {L : List ℕ}
    (hL : ∀ x ∈ L, x < 10) (hc0 : c ≠ 0) (hc10 : c < 10)
    (hn : n = Nat.ofDigits 10 (L ++ [c])) :
    Nat.digits 10 n = L ++ [c] := by
  rw [hn]
  refine Nat.digits_ofDigits 10 (by decide : 1 < 10) (L ++ [c]) ?_ ?_
  · intro x hx
    rcases List.mem_append.mp hx with hxL | hxc
    · exact hL x hxL
    · rw [List.mem_singleton.mp hxc]
      exact hc10
  · intro _
    rw [List.getLast_append_singleton]
    exact hc0

/-- For `2 ≤ i`, the decimal digits of `triangularRepdigitD 1 i` are `9` followed by `i - 1`
copies of `8` (representing `88...89`). -/
theorem digits_triangularRepdigitD_one {i : ℕ} (hi : 2 ≤ i) :
    Nat.digits 10 (triangularRepdigitD 1 i) = 9 :: List.replicate (i - 1) 8 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = m + 1 := ⟨i - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [Nat.add_sub_cancel, triangularRepdigitD_succ]
  have hval : 1 + 8 * 1 + 80 * 1 * Nat.repunit 10 m = 9 + 10 * (8 * Nat.repunit 10 m) := by ring
  rw [hval, Nat.digits_add 10 (by decide) 9 (8 * Nat.repunit 10 m) (by decide) (Or.inl (by decide)),
    Nat.digits_mul_repunit (by decide) hm (by decide) (by decide)]

/-- For `2 ≤ i`, the decimal digits of `triangularRepdigitD 3 i` are `5`, then `i - 1` copies of
`6`, and leading digit `2` (representing `26...65`). -/
theorem digits_triangularRepdigitD_three {i : ℕ} (hi : 2 ≤ i) :
    Nat.digits 10 (triangularRepdigitD 3 i) = 5 :: List.replicate (i - 1) 6 ++ [2] := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = m + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  refine digits_ten_of_ofDigits_append_singleton ?_ (by decide) (by decide) ?_
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · decide
    · rw [(List.mem_replicate.mp hx').2]
      decide
  · rw [triangularRepdigitD_succ, List.cons_append, Nat.ofDigits_cons, Nat.ofDigits_append,
      Nat.ofDigits_replicate, List.length_replicate, Nat.ofDigits_singleton,
      ten_pow_eq_nine_mul_repunit_add_one m]
    ring

/-- For `2 ≤ i`, `triangularRepdigitD 3 i ≡ 65 [MOD 100]`. -/
theorem triangularRepdigitD_three_modEq_100 {i : ℕ} (hi : 2 ≤ i) :
    triangularRepdigitD 3 i ≡ 65 [MOD 100] := by
  rw [triangularRepdigitD_def]
  have hrep : Nat.repunit 10 i ≡ 11 [MOD 100] :=
    Nat.repunit_modEq_one_add_base hi (dvd_refl (10 ^ 2))
  have hmul : 8 * 3 * Nat.repunit 10 i ≡ 8 * 3 * 11 [MOD 100] := hrep.mul_left (8 * 3)
  exact (hmul.add_left 1).trans (by decide : 1 + 8 * 3 * 11 ≡ 65 [MOD 100])

/-- For `1 ≤ i`, the decimal digits of `triangularRepdigitD 5 i` are `1` followed by `i` copies of
`4` (representing `44...41`). -/
theorem digits_triangularRepdigitD_five {i : ℕ} (hi : 1 ≤ i) :
    Nat.digits 10 (triangularRepdigitD 5 i) = 1 :: List.replicate i 4 := by
  rw [triangularRepdigitD_def]
  have hval : 1 + 8 * 5 * Nat.repunit 10 i = 1 + 10 * (4 * Nat.repunit 10 i) := by ring
  rw [hval, Nat.digits_add 10 (by decide) 1 (4 * Nat.repunit 10 i) (by decide) (Or.inl (by decide)),
    Nat.digits_mul_repunit (by decide) hi (by decide) (by decide)]

/-- For `2 ≤ i`, the decimal digits of `triangularRepdigitD 6 i` are `9`, `2`, then `i - 2` copies
of `3`, and leading digit `5` (representing `53...329`). -/
theorem digits_triangularRepdigitD_six {i : ℕ} (hi : 2 ≤ i) :
    Nat.digits 10 (triangularRepdigitD 6 i) = 9 :: 2 :: List.replicate (i - 2) 3 ++ [5] := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = m + 2 := ⟨i - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  refine digits_ten_of_ofDigits_append_singleton ?_ (by decide) (by decide) ?_
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx1
    · decide
    · rcases List.mem_cons.mp hx1 with rfl | hx2
      · decide
      · rw [(List.mem_replicate.mp hx2).2]
        decide
  · rw [triangularRepdigitD_def, Nat.repunit_succ', Nat.repunit_succ', List.cons_append,
      List.cons_append, Nat.ofDigits_cons, Nat.ofDigits_cons, Nat.ofDigits_append,
      Nat.ofDigits_replicate, List.length_replicate, Nat.ofDigits_singleton,
      ten_pow_eq_nine_mul_repunit_add_one m]
    ring

/-- For `3 ≤ i`, the decimal digits of `triangularRepdigitD 8 i` are `5`, `0`, then `i - 2` copies
of `1`, and leading digit `7` (representing `71...105`). -/
theorem digits_triangularRepdigitD_eight {i : ℕ} (hi : 3 ≤ i) :
    Nat.digits 10 (triangularRepdigitD 8 i) = 5 :: 0 :: List.replicate (i - 2) 1 ++ [7] := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = m + 2 := ⟨i - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  refine digits_ten_of_ofDigits_append_singleton ?_ (by decide) (by decide) ?_
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx1
    · decide
    · rcases List.mem_cons.mp hx1 with rfl | hx2
      · decide
      · rw [(List.mem_replicate.mp hx2).2]
        decide
  · rw [triangularRepdigitD_def, Nat.repunit_succ', Nat.repunit_succ', List.cons_append,
      List.cons_append, Nat.ofDigits_cons, Nat.ofDigits_cons, Nat.ofDigits_append,
      Nat.ofDigits_replicate, List.length_replicate, Nat.ofDigits_singleton,
      ten_pow_eq_nine_mul_repunit_add_one m]
    ring

/-- For `2 ≤ i`, `triangularRepdigitD 8 i ≡ 5 [MOD 100]`. -/
theorem triangularRepdigitD_eight_modEq_100 {i : ℕ} (hi : 2 ≤ i) :
    triangularRepdigitD 8 i ≡ 5 [MOD 100] := by
  rw [triangularRepdigitD_def]
  have hrep : Nat.repunit 10 i ≡ 11 [MOD 100] :=
    Nat.repunit_modEq_one_add_base hi (dvd_refl (10 ^ 2))
  have hmul : 8 * 8 * Nat.repunit 10 i ≡ 8 * 8 * 11 [MOD 100] := hrep.mul_left (8 * 8)
  exact (hmul.add_left 1).trans (by decide : 1 + 8 * 8 * 11 ≡ 5 [MOD 100])

/-- Neither `5` nor `65` is a square in `ZMod 100`. -/
theorem zmod_100_sq_ne_five_and_ne_65 (x : ZMod 100) : x ^ 2 ≠ 5 ∧ x ^ 2 ≠ 65 := by
  revert x
  decide

/-- At `d = 3` and `i = 1`, `T_2 = 3 = 3 * Nat.repunit 10 1`. -/
theorem d_three_i_one_eq : polygonalNumber 3 2 = 3 * Nat.repunit 10 1 := by
  rw [polygonalNumber_three_two, Nat.repunit_one, Nat.mul_one]

/-- For `1 ≤ i` and `1 ≤ k`, the triangular number `polygonalNumber 3 k` equals
`3 * Nat.repunit 10 i` if and only if `k = 2` and `i = 1`. -/
theorem triangular_repdigit_d_three_iff {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) :
    polygonalNumber 3 k = 3 * Nat.repunit 10 i ↔ k = 2 ∧ i = 1 := by
  constructor
  · intro heq
    have hsq := (polygonalNumber_three_eq_mul_repunit_iff_sq k 3 i).mp heq
    by_cases hi2 : 2 ≤ i
    · exfalso
      have hmod : (2 * k + 1) ^ 2 ≡ 65 [MOD 100] :=
        hsq ▸ triangularRepdigitD_three_modEq_100 hi2
      have hz : ((2 * k + 1 : ℕ) : ZMod 100) ^ 2 = (65 : ZMod 100) := by
        simpa [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ 100).mpr hmod
      exact (zmod_100_sq_ne_five_and_ne_65 ((2 * k + 1 : ℕ) : ZMod 100)).2 hz
    · have hi1 : i = 1 := by omega
      subst hi1
      rw [triangularRepdigitD_one] at hsq
      have hk2 : k = 2 := by nlinarith
      exact ⟨hk2, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact d_three_i_one_eq

/-- No triangular number `polygonalNumber 3 k` equals `8 * Nat.repunit 10 i` for any `1 ≤ i`
(ruling out `D = 65` at `i = 1`, `D = 705` at `i = 2`, and `D ≡ 5 [MOD 100]` for all `i ≥ 2`). -/
theorem no_triangular_repdigit_d_eight {i : ℕ} (hi : 1 ≤ i) (k : ℕ) :
    polygonalNumber 3 k ≠ 8 * Nat.repunit 10 i := by
  intro heq
  have hsq := (polygonalNumber_three_eq_mul_repunit_iff_sq k 8 i).mp heq
  by_cases hi2 : 2 ≤ i
  · have hmod : (2 * k + 1) ^ 2 ≡ 5 [MOD 100] :=
      hsq ▸ triangularRepdigitD_eight_modEq_100 hi2
    have hz : ((2 * k + 1 : ℕ) : ZMod 100) ^ 2 = (5 : ZMod 100) := by
      simpa [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ 100).mpr hmod
    exact (zmod_100_sq_ne_five_and_ne_65 ((2 * k + 1 : ℕ) : ZMod 100)).1 hz
  · have hi1 : i = 1 := by omega
    subst hi1
    rw [triangularRepdigitD_one] at hsq
    have hz : ((2 * k + 1 : ℕ) : ZMod 100) ^ 2 = (65 : ZMod 100) := by
      have hcast := congrArg (Nat.cast : ℕ → ZMod 100) hsq
      simpa [Nat.cast_pow] using hcast
    exact (zmod_100_sq_ne_five_and_ne_65 ((2 * k + 1 : ℕ) : ZMod 100)).2 hz

/-! ### Ballew–Weger Refutation and Hensel Lifting -/

private lemma digits_ten_take_eq_nine_cons_replicate_eight {m i : ℕ}
    (hi : 2 ≤ i) (hm_ge : 10 ^ i ≤ m) (hmod : m % 10 ^ i = triangularRepdigitD 1 i) :
    (Nat.digits 10 m).take i = 9 :: List.replicate (i - 1) 8 := by
  have hlen_m : i ≤ (Nat.digits 10 m).length :=
    Nat.le_of_lt ((Nat.lt_digits_length_iff (by decide : 1 < 10) m).mpr hm_ge)
  have hlen_take : ((Nat.digits 10 m).take i).length = i := List.length_take_of_le hlen_m
  have hlen_rhs : (9 :: List.replicate (i - 1) 8).length = i := by
    simp only [List.length_cons, List.length_replicate]
    omega
  refine Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10) (hlen_take.trans hlen_rhs.symm) ?_ ?_ ?_
  · intro x hx
    exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_of_mem_take hx)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · decide
    · rw [(List.mem_replicate.mp hx').2]
      decide
  · rw [← Nat.self_mod_pow_eq_ofDigits_take i m (by decide : 2 ≤ 10), hmod,
      ← digits_triangularRepdigitD_one hi, Nat.ofDigits_digits]

/-- Explicit counterexample to Ballew and Weger's claim that no square ends in more than four
digits `8` followed by `9`: `8072917 ^ 2 = 65171988888889` ends in seven `8`s and a `9`. -/
theorem ballew_weger_counterexample :
    (8072917 ^ 2) % 10 ^ 8 = 88888889 ∧
      (Nat.digits 10 (8072917 ^ 2)).take 8 = 9 :: List.replicate 7 8 := by
  have hmod : (8072917 ^ 2) % 10 ^ 8 = 88888889 := by norm_num
  refine ⟨hmod, ?_⟩
  have hD8 : triangularRepdigitD 1 8 = 88888889 := by
    rw [triangularRepdigitD_eq_div]
    norm_num
  exact digits_ten_take_eq_nine_cons_replicate_eight (by decide : 2 ≤ 8) (by norm_num)
    (hmod.trans hD8.symm)

/-- Hensel lifting over `ℤ_[2]`: any integer solution `a₀` to `9 * a₀ ^ 2 ≡ 1 [ZMOD 8]` lifts
via Hensel's lemma on `F(X) = 9 * X ^ 2 - 1` to a `2`-adic integer `z : ℤ_[2]` satisfying
`9 * z ^ 2 = 1`. -/
theorem exists_padicInt_two_nine_mul_sq_eq_one_of_mod_eight {a₀ : ℤ}
    (h0 : 9 * a₀ ^ 2 ≡ 1 [ZMOD 8]) : ∃ z : ℤ_[2], 9 * z ^ 2 = 1 := by
  let F : Polynomial ℤ := 9 * Polynomial.X ^ 2 - 1
  have hF_eval : ∀ z : ℤ_[2], F.aeval z = 9 * z ^ 2 - 1 := by
    intro z
    simp [F, map_ofNat]
  have hF_deriv : F.derivative = 18 * Polynomial.X := by
    simp [F]
    ring
  have hdvd8 : ((2 : ℤ) ^ 3) ∣ 9 * a₀ ^ 2 - 1 := by
    have h := Int.modEq_iff_dvd.mp h0.symm
    simpa using h
  have hFa_norm : ‖F.aeval (a₀ : ℤ_[2])‖ ≤ (1 / 8 : ℝ) := by
    rw [hF_eval]
    have hle :=
      (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (k := 9 * a₀ ^ 2 - 1) (n := 3)).mpr hdvd8
    norm_num at hle
    exact hle
  have hnotdvd2 : ¬ ((2 : ℤ) ∣ 9 * a₀) := by
    intro h2
    have h2sq : (2 : ℤ) ∣ 9 * a₀ ^ 2 := by
      rw [sq, ← mul_assoc]
      exact dvd_mul_of_dvd_left h2 a₀
    have h2sub : (2 : ℤ) ∣ 9 * a₀ ^ 2 - 1 := dvd_trans (by decide : (2 : ℤ) ∣ 2 ^ 3) hdvd8
    have h2one : (2 : ℤ) ∣ 1 := by
      have hsub := dvd_sub h2sq h2sub
      simp at hsub
    omega
  have hnorm_odd : ‖((9 * a₀ : ℤ) : ℤ_[2])‖ = 1 := by
    have hnotlt : ¬ ‖((9 * a₀ : ℤ) : ℤ_[2])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]
      exact hnotdvd2
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnotlt)
  have hderiv_norm : ‖F.derivative.aeval (a₀ : ℤ_[2])‖ = (1 / 2 : ℝ) := by
    have hcast : F.derivative.aeval (a₀ : ℤ_[2]) = (2 : ℤ_[2]) * ((9 * a₀ : ℤ) : ℤ_[2]) := by
      rw [hF_deriv]
      simp only [map_mul, map_ofNat, Polynomial.aeval_X]
      push_cast
      ring
    rw [hcast, norm_mul, hnorm_odd, mul_one]
    have h2norm : ‖((2 : ℕ) : ℤ_[2])‖ = (2 : ℝ)⁻¹ := PadicInt.norm_p
    simpa [one_div] using h2norm
  have hnorm : ‖F.aeval (a₀ : ℤ_[2])‖ < ‖F.derivative.aeval (a₀ : ℤ_[2])‖ ^ 2 := by
    rw [hderiv_norm]
    linarith
  obtain ⟨z, hz, -, -, -⟩ := hensels_lemma (p := 2) (F := F) (a := (a₀ : ℤ_[2])) hnorm
  refine ⟨z, ?_⟩
  rw [hF_eval] at hz
  exact sub_eq_zero.mp hz

/-- The prime `5` as a `Fact`, allowing `ℤ_[5]` to be written. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Hensel lifting over `ℤ_[5]`: any integer solution `b₀` to `9 * b₀ ^ 2 ≡ 1 [ZMOD 5]` lifts
via Hensel's lemma on `F(X) = 9 * X ^ 2 - 1` to a `5`-adic integer `w : ℤ_[5]` satisfying
`9 * w ^ 2 = 1`. -/
theorem exists_padicInt_five_nine_mul_sq_eq_one_of_mod_five {b₀ : ℤ}
    (h0 : 9 * b₀ ^ 2 ≡ 1 [ZMOD 5]) : ∃ w : ℤ_[5], 9 * w ^ 2 = 1 := by
  let F : Polynomial ℤ := 9 * Polynomial.X ^ 2 - 1
  have hF_eval : ∀ w : ℤ_[5], F.aeval w = 9 * w ^ 2 - 1 := by
    intro w
    simp [F, map_ofNat]
  have hF_deriv : F.derivative = 18 * Polynomial.X := by
    simp [F]
    ring
  have hdvd5 : ((5 : ℤ) ^ 1) ∣ 9 * b₀ ^ 2 - 1 := by
    have h := Int.modEq_iff_dvd.mp h0.symm
    simpa using h
  have hFb_norm : ‖F.aeval (b₀ : ℤ_[5])‖ ≤ (1 / 5 : ℝ) := by
    rw [hF_eval]
    have hle :=
      (PadicInt.norm_int_le_pow_iff_dvd (p := 5) (k := 9 * b₀ ^ 2 - 1) (n := 1)).mpr hdvd5
    norm_num at hle
    exact hle
  have hnotdvd5 : ¬ ((5 : ℤ) ∣ 18 * b₀) := by
    intro h5
    have h5lhs : (5 : ℤ) ∣ (18 * b₀) * b₀ := dvd_mul_of_dvd_left h5 b₀
    have h5rhs : (5 : ℤ) ∣ 2 * (9 * b₀ ^ 2 - 1) := by
      rw [pow_one] at hdvd5
      exact dvd_mul_of_dvd_right hdvd5 2
    have h5two : (5 : ℤ) ∣ 2 := by
      have hsub := dvd_sub h5lhs h5rhs
      have hid : (18 * b₀) * b₀ - 2 * (9 * b₀ ^ 2 - 1) = 2 := by ring
      rwa [hid] at hsub
    omega
  have hderiv_norm : ‖F.derivative.aeval (b₀ : ℤ_[5])‖ = 1 := by
    have hcast : F.derivative.aeval (b₀ : ℤ_[5]) = ((18 * b₀ : ℤ) : ℤ_[5]) := by
      rw [hF_deriv]
      simp only [map_mul, map_ofNat, Polynomial.aeval_X]
      push_cast
      ring
    rw [hcast]
    have hnotlt : ¬ ‖((18 * b₀ : ℤ) : ℤ_[5])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]
      exact hnotdvd5
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnotlt)
  have hnorm : ‖F.aeval (b₀ : ℤ_[5])‖ < ‖F.derivative.aeval (b₀ : ℤ_[5])‖ ^ 2 := by
    rw [hderiv_norm]
    linarith
  obtain ⟨w, hw, -, -, -⟩ := hensels_lemma (p := 5) (F := F) (a := (b₀ : ℤ_[5])) hnorm
  refine ⟨w, ?_⟩
  rw [hF_eval] at hw
  exact sub_eq_zero.mp hw

/-- For every `i ≥ 1`, there exists `p : ℕ` with `p ^ 2 ≡ triangularRepdigitD 1 i [MOD 10 ^ i]`
and `p ^ 2 % 10 ^ i = triangularRepdigitD 1 i`, and when `2 ≤ i`, the last `i` decimal digits of
`p ^ 2` are `i - 1` digits `8` followed by `9`. -/
theorem exists_sq_modEq_triangularRepdigitD_one (i : ℕ) (hi : 1 ≤ i) :
    ∃ p : ℕ, p ^ 2 ≡ triangularRepdigitD 1 i [MOD 10 ^ i] ∧
      p ^ 2 % 10 ^ i = triangularRepdigitD 1 i ∧
      (2 ≤ i → (Nat.digits 10 (p ^ 2)).take i = 9 :: List.replicate (i - 1) 8) := by
  obtain ⟨z, hz⟩ := exists_padicInt_two_nine_mul_sq_eq_one_of_mod_eight (a₀ := 1) (by decide)
  obtain ⟨w, hw⟩ := exists_padicInt_five_nine_mul_sq_eq_one_of_mod_five (b₀ := 2) (by decide)
  let z' : ZMod (2 ^ i) := PadicInt.toZModPow i z
  let w' : ZMod (5 ^ i) := PadicInt.toZModPow i w
  have hz' : (9 : ZMod (2 ^ i)) * z' ^ 2 = 1 := by
    simpa [z', map_ofNat] using congrArg (PadicInt.toZModPow i) hz
  have hw' : (9 : ZMod (5 ^ i)) * w' ^ 2 = 1 := by
    simpa [w', map_ofNat] using congrArg (PadicInt.toZModPow i) hw
  have hcop : Nat.Coprime (2 ^ i) (5 ^ i) := (by decide : Nat.Coprime 2 5).pow i i
  let e1 : ZMod (2 ^ i * 5 ^ i) ≃+* ZMod (2 ^ i) × ZMod (5 ^ i) := ZMod.chineseRemainder hcop
  have h10 : 2 ^ i * 5 ^ i = 10 ^ i := by
    rw [← mul_pow]
    rfl
  let e2 : ZMod (2 ^ i * 5 ^ i) ≃+* ZMod (10 ^ i) := ZMod.ringEquivCongr h10
  let u : ZMod (2 ^ i * 5 ^ i) := e1.symm (z', w')
  have hu : (9 : ZMod (2 ^ i * 5 ^ i)) * u ^ 2 = 1 := by
    apply e1.injective
    simp only [map_mul, map_pow, map_ofNat, map_one, u, RingEquiv.apply_symm_apply]
    ext
    · simpa using hz'
    · simpa using hw'
  let v : ZMod (10 ^ i) := e2 u
  have hv : (9 : ZMod (10 ^ i)) * v ^ 2 = 1 := by
    simpa [v, map_ofNat] using congrArg e2 hu
  have hne : NeZero (10 ^ i) := ⟨by positivity⟩
  let p : ℕ := v.val + 10 ^ i
  have hp_cast : (p : ZMod (10 ^ i)) = v := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  have hp_sq : ((9 : ℕ) : ZMod (10 ^ i)) * ((p ^ 2 : ℕ) : ZMod (10 ^ i)) = 1 := by
    simpa [Nat.cast_pow, hp_cast] using hv
  have hD_sq : ((9 : ℕ) : ZMod (10 ^ i)) * ((triangularRepdigitD 1 i : ℕ) : ZMod (10 ^ i)) = 1 := by
    have hnine := congrArg (Nat.cast : ℕ → ZMod (10 ^ i)) (nine_mul_triangularRepdigitD 1 i)
    simp only [Nat.cast_add, Nat.cast_mul, mul_one, ZMod.natCast_self, mul_zero,
      zero_add] at hnine
    have hsub : ((9 : ℕ) : ZMod (10 ^ i)) * ((triangularRepdigitD 1 i : ℕ) : ZMod (10 ^ i)) + 8 =
        1 + 8 := by
      simpa [show (1 + 8 : ZMod (10 ^ i)) = 9 by norm_num] using hnine
    exact add_right_cancel hsub
  have hcop9 : Nat.Coprime 9 (10 ^ i) := (by decide : Nat.Coprime 9 10).pow_right i
  have hunit9 : IsUnit ((9 : ℕ) : ZMod (10 ^ i)) :=
    (ZMod.isUnit_iff_coprime 9 (10 ^ i)).mpr hcop9
  have hcast_eq :
      ((p ^ 2 : ℕ) : ZMod (10 ^ i)) = ((triangularRepdigitD 1 i : ℕ) : ZMod (10 ^ i)) :=
    hunit9.mul_left_cancel (hp_sq.trans hD_sq.symm)
  have hmodEq : p ^ 2 ≡ triangularRepdigitD 1 i [MOD 10 ^ i] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast_eq
  have hD_lt : triangularRepdigitD 1 i < 10 ^ i := by
    have hnine := nine_mul_triangularRepdigitD 1 i
    have h10_ge : 10 ≤ 10 ^ i := by
      calc
        10 = 10 ^ 1 := (pow_one 10).symm
        _ ≤ 10 ^ i := Nat.pow_le_pow_right (by decide : 0 < 10) hi
    omega
  have hmod_eq : p ^ 2 % 10 ^ i = triangularRepdigitD 1 i :=
    Eq.trans hmodEq (Nat.mod_eq_of_lt hD_lt)
  have hp_sq_ge : 10 ^ i ≤ p ^ 2 := by
    have hp_ge : 10 ^ i ≤ p := Nat.le_add_left _ _
    have h10_pos : 1 ≤ 10 ^ i := Nat.one_le_pow i 10 (by decide)
    nlinarith
  exact ⟨p, hmodEq, hmod_eq, fun hi2 ↦
    digits_ten_take_eq_nine_cons_replicate_eight hi2 hp_sq_ge hmod_eq⟩

end Papers.arxiv_2407_21487
