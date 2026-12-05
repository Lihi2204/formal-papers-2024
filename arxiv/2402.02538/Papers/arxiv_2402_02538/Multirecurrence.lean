module

/- Source paper attribution (adapted work):
   Adapted and modified as an AI-generated Lean 4 formalization from:
   Bruce Fang, Pamela E. Harris, Brian M. Kamau, and David Wang,
   "Vacillating parking functions", arXiv:2402.02538 (v1),
   https://arxiv.org/abs/2402.02538v1.
   Copyright © 2024 Bruce Fang, Pamela E. Harris, Brian M. Kamau, David Wang.
   Source paper license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties; see Section 5 (Disclaimer of Warranties and
   Limitation of Liability) of CC BY 4.0. No endorsement by the original authors
   or licensor is implied. -/

public import Papers.arxiv_2402_02538.RecurrenceDirect
public import Papers.arxiv_2402_02538.RecurrenceShifted

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Coupled Multirecurrence System for Vacillating Parking Functions

This module packages the four coupled recurrence identities enumerating `1`-vacillating parking
functions `\mathrm{VPF}_n` (`Papers.arxiv_2402_02538.vacillatingParkingFunctions n`) via the
last-spot subsets `\mathrm{VPF}_{n, i}` (`Papers.arxiv_2402_02538.vacillatingSpotLast n i`),
direct-preference subsets `\mathrm{VPF}_{n, (i)}` (`vacillatingPrefLast n i`),
and shifted penultimate-preference subsets `\mathrm{VPF}_{n, [i]}`
(`Papers.arxiv_2402_02538.vacillatingPrefPenult n i`), together with concrete evaluations at `n = 4`
and `n = 5` exercising all four equations jointly.

## Main declarations

* `Papers.arxiv_2402_02538.multirecurrence_vacillatingParkingFunctions`,
  `Papers.arxiv_2402_02538.multirecurrence_vacillatingParkingFunctions_rat`:
  coupled four-equation multirecurrence system for `|\mathrm{VPF}_n|`, `|\mathrm{VPF}_{n, i}|`,
  `|\mathrm{VPF}_{n, (i)}|`, and `|\mathrm{VPF}_{n, [i]}|` for `3 ≤ n` in `ℕ` and `ℚ`.
* `Papers.arxiv_2402_02538.card_vacillatingSpotLast_four_one`,
  `Papers.arxiv_2402_02538.card_vacillatingSpotLast_four_two`,
  `Papers.arxiv_2402_02538.card_vacillatingSpotLast_four_three`,
  `Papers.arxiv_2402_02538.card_vacillatingSpotLast_four_four`,
  `Papers.arxiv_2402_02538.card_vacillatingParkingFunctions_four`:
  recurrence evaluations `|\mathrm{VPF}_{4, i}| = 36, 29, 30, 40` (`1 ≤ i ≤ 4`) and
  `|\mathrm{VPF}_4| = 135`.
* `Papers.arxiv_2402_02538.card_vacillatingParkingFunctions_five`:
  recurrence evaluation `|\mathrm{VPF}_5| = 1136` exercising all five summands of the
  penultimate-preference recurrence jointly with the direct-preference and partition equations.

## Source correspondence

* `arXiv:2402.02538v1`, Section 1 (`mythm` 2.1) and Section 2 (`\label{mp 1}`), Theorem 2.1
  (`\label{thm:multirecurrence}`), equations `\label{V1}`–`\label{V4}`:
  `Papers.arxiv_2402_02538.multirecurrence_vacillatingParkingFunctions`,
  `Papers.arxiv_2402_02538.multirecurrence_vacillatingParkingFunctions_rat`.
-/

public section

namespace Papers.arxiv_2402_02538

/-- Coupled four-equation multirecurrence system for `1`-vacillating parking functions of length
`n ≥ 3`: total cardinality `|\mathrm{VPF}_n|` as the sum of last-spot counts
`|\mathrm{VPF}_{n, i}|`, decomposition of `|\mathrm{VPF}_{n, i}|` into direct-preference counts
`|\mathrm{VPF}_{n, (i)}|` and penultimate-preference counts `|\mathrm{VPF}_{n, [i]}|`, and the
recursive formulas for `|\mathrm{VPF}_{n, (i)}|` and `|\mathrm{VPF}_{n, [i]}|` over
`1 ≤ i ≤ n`. -/
theorem multirecurrence_vacillatingParkingFunctions {n : ℕ} (hn : 3 ≤ n) :
    (vacillatingParkingFunctions n).card = ∑ i ∈ Finset.Icc 1 n, (vacillatingSpotLast n i).card ∧
    (∀ i ∈ Finset.Icc 1 n,
      (vacillatingSpotLast n i).card =
        (vacillatingPrefLast n i).card + (vacillatingPrefPenult n i).card) ∧
    (∀ i ∈ Finset.Icc 1 n,
      (vacillatingPrefLast n i).card =
        (vacillatingParkingFunctions (n - 1)).card +
          (n - i) * (vacillatingParkingFunctions (n - 2)).card +
          ∑ ℓ ∈ Finset.Icc i (n - 2), (ℓ + 1 - i) * (vacillatingPrefLast (n - 2) ℓ).card) ∧
    (∀ i ∈ Finset.Icc 1 n,
      (vacillatingPrefPenult n i).card =
        ((i - 1) * (i - 2) / 2) * (vacillatingParkingFunctions (n - 3)).card +
          ∑ ℓ ∈ Finset.Icc 1 (i - 1), (vacillatingPrefPenult (n - 1) ℓ).card +
          (i - 1) * ∑ ℓ ∈ Finset.Icc 1 (i - 2), (vacillatingSpotLast (n - 2) ℓ).card +
          ∑ ℓ ∈ Finset.Icc 1 (i - 3), (ℓ * (ℓ + 1) / 2) * (vacillatingPrefLast (n - 3) ℓ).card +
          ((i - 2) * (i - 1) / 2) *
            ∑ ℓ ∈ Finset.Icc (i - 2) (n - 3), (vacillatingPrefLast (n - 3) ℓ).card) :=
  ⟨card_vacillatingParkingFunctions_eq_sum (by omega),
    fun i _ ↦ card_vacillatingSpotLast_eq_add n i,
    fun _ hi ↦ card_vacillatingPrefLast_recurrence (by omega)
      (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2,
    fun _ hi ↦ card_vacillatingPrefPenult_recurrence hn
      (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2⟩

/-- Companion `ℚ`-valued coupled multirecurrence system for `1`-vacillating parking functions of
length `n ≥ 3`. -/
theorem multirecurrence_vacillatingParkingFunctions_rat {n : ℕ} (hn : 3 ≤ n) :
    ((vacillatingParkingFunctions n).card : ℚ) =
      ∑ i ∈ Finset.Icc 1 n, ((vacillatingSpotLast n i).card : ℚ) ∧
    (∀ i ∈ Finset.Icc 1 n,
      ((vacillatingSpotLast n i).card : ℚ) =
        ((vacillatingPrefLast n i).card : ℚ) + ((vacillatingPrefPenult n i).card : ℚ)) ∧
    (∀ i ∈ Finset.Icc 1 n,
      ((vacillatingPrefLast n i).card : ℚ) =
        ((vacillatingParkingFunctions (n - 1)).card : ℚ) +
          ((n : ℚ) - (i : ℚ)) * ((vacillatingParkingFunctions (n - 2)).card : ℚ) +
          ∑ ℓ ∈ Finset.Icc i (n - 2),
            (((ℓ : ℚ) + 1 - (i : ℚ)) * ((vacillatingPrefLast (n - 2) ℓ).card : ℚ))) ∧
    (∀ i ∈ Finset.Icc 1 n,
      ((vacillatingPrefPenult n i).card : ℚ) =
        (((i : ℚ) - 1) * ((i : ℚ) - 2) / 2) * ((vacillatingParkingFunctions (n - 3)).card : ℚ) +
          ∑ ℓ ∈ Finset.Icc 1 (i - 1), ((vacillatingPrefPenult (n - 1) ℓ).card : ℚ) +
          ((i : ℚ) - 1) * ∑ ℓ ∈ Finset.Icc 1 (i - 2), ((vacillatingSpotLast (n - 2) ℓ).card : ℚ) +
          ∑ ℓ ∈ Finset.Icc 1 (i - 3),
            (((ℓ : ℚ) * ((ℓ : ℚ) + 1) / 2) * ((vacillatingPrefLast (n - 3) ℓ).card : ℚ)) +
          (((i : ℚ) - 2) * ((i : ℚ) - 1) / 2) *
            ∑ ℓ ∈ Finset.Icc (i - 2) (n - 3), ((vacillatingPrefLast (n - 3) ℓ).card : ℚ)) :=
  ⟨by rw [card_vacillatingParkingFunctions_eq_sum (by omega), Nat.cast_sum],
    fun i _ ↦ by rw [card_vacillatingSpotLast_eq_add, Nat.cast_add],
    fun _ hi ↦ card_vacillatingPrefLast_recurrence_rat (by omega)
      (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2,
    fun _ hi ↦ card_vacillatingPrefPenult_recurrence_rat hn
      (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2⟩

/-! ### Coupled recurrence evaluations at `n = 4` and `n = 5` -/

/-- Evaluation `|\mathrm{VPF}_{4, 1}| = 36` from the coupled multirecurrence at `n = 4`. -/
theorem card_vacillatingSpotLast_four_one : (vacillatingSpotLast 4 1).card = 36 := by
  rw [(multirecurrence_vacillatingParkingFunctions (by omega)).2.1 1 (by simp),
    card_vacillatingPrefLast_four_one, card_vacillatingPrefPenult_four_one]

/-- Evaluation `|\mathrm{VPF}_{4, 2}| = 29` from the coupled multirecurrence at `n = 4`. -/
theorem card_vacillatingSpotLast_four_two : (vacillatingSpotLast 4 2).card = 29 := by
  rw [(multirecurrence_vacillatingParkingFunctions (by omega)).2.1 2 (by simp),
    card_vacillatingPrefLast_four_two, card_vacillatingPrefPenult_four_two]

/-- Evaluation `|\mathrm{VPF}_{4, 3}| = 30` from the coupled multirecurrence at `n = 4`. -/
theorem card_vacillatingSpotLast_four_three : (vacillatingSpotLast 4 3).card = 30 := by
  rw [(multirecurrence_vacillatingParkingFunctions (by omega)).2.1 3 (by simp),
    card_vacillatingPrefLast_four_three, card_vacillatingPrefPenult_four_three]

/-- Evaluation `|\mathrm{VPF}_{4, 4}| = 40` from the coupled multirecurrence at `n = 4`. -/
theorem card_vacillatingSpotLast_four_four : (vacillatingSpotLast 4 4).card = 40 := by
  rw [(multirecurrence_vacillatingParkingFunctions (by omega)).2.1 4 (by simp),
    card_vacillatingPrefLast_four_four, card_vacillatingPrefPenult_four_four]

/-- Evaluation `|\mathrm{VPF}_4| = 135` from the coupled multirecurrence at `n = 4`. -/
theorem card_vacillatingParkingFunctions_four : (vacillatingParkingFunctions 4).card = 135 := by
  rw [(multirecurrence_vacillatingParkingFunctions (by omega)).1]
  simp [Finset.sum_Icc_succ_top, card_vacillatingSpotLast_four_one,
    card_vacillatingSpotLast_four_two, card_vacillatingSpotLast_four_three,
    card_vacillatingSpotLast_four_four]

private theorem eval_prefLast_five {i k : ℕ} (hi : i ∈ Finset.Icc 1 5)
    (h : 135 + (5 - i) * 20 +
      ∑ ℓ ∈ Finset.Icc i 3, (ℓ + 1 - i) * (vacillatingPrefLast 3 ℓ).card = k) :
    (vacillatingPrefLast 5 i).card = k := by
  rw [(multirecurrence_vacillatingParkingFunctions (by omega)).2.2.1 i hi,
    show 5 - 1 = 4 from rfl, show 5 - 2 = 3 from rfl, card_vacillatingParkingFunctions_four,
    card_vacillatingParkingFunctions_three]
  exact h

private theorem card_vacillatingPrefLast_five_one : (vacillatingPrefLast 5 1).card = 244 :=
  eval_prefLast_five (by simp) (by simp [Finset.sum_Icc_succ_top,
    card_vacillatingPrefLast_three_one, card_vacillatingPrefLast_three_two,
    card_vacillatingPrefLast_three_three])

private theorem card_vacillatingPrefLast_five_two : (vacillatingPrefLast 5 2).card = 208 :=
  eval_prefLast_five (by simp) (by simp [Finset.sum_Icc_succ_top,
    card_vacillatingPrefLast_three_two, card_vacillatingPrefLast_three_three])

private theorem card_vacillatingPrefLast_five_three : (vacillatingPrefLast 5 3).card = 179 :=
  eval_prefLast_five (by simp) (by simp [card_vacillatingPrefLast_three_three])

private theorem card_vacillatingPrefLast_five_four : (vacillatingPrefLast 5 4).card = 155 :=
  eval_prefLast_five (by simp) (by simp)

private theorem card_vacillatingPrefLast_five_five : (vacillatingPrefLast 5 5).card = 135 :=
  eval_prefLast_five (by simp) (by simp)

private theorem eval_prefPenult_five {i k : ℕ} (hi : i ∈ Finset.Icc 1 5)
    (h : ((i - 1) * (i - 2) / 2) * 4 +
      ∑ ℓ ∈ Finset.Icc 1 (i - 1), (vacillatingPrefPenult 4 ℓ).card +
      (i - 1) * ∑ ℓ ∈ Finset.Icc 1 (i - 2), (vacillatingSpotLast 3 ℓ).card +
      ∑ ℓ ∈ Finset.Icc 1 (i - 3), (ℓ * (ℓ + 1) / 2) * (vacillatingPrefLast 2 ℓ).card +
      ((i - 2) * (i - 1) / 2) *
        ∑ ℓ ∈ Finset.Icc (i - 2) 2, (vacillatingPrefLast 2 ℓ).card = k) :
    (vacillatingPrefPenult 5 i).card = k := by
  rw [(multirecurrence_vacillatingParkingFunctions (by omega)).2.2.2 i hi,
    show 5 - 1 = 4 from rfl, show 5 - 2 = 3 from rfl, show 5 - 3 = 2 from rfl,
    card_vacillatingParkingFunctions_two]
  exact h

private theorem card_vacillatingPrefPenult_five_one : (vacillatingPrefPenult 5 1).card = 0 :=
  eval_prefPenult_five (by simp) (by simp)

private theorem card_vacillatingPrefPenult_five_two : (vacillatingPrefPenult 5 2).card = 0 :=
  eval_prefPenult_five (by simp) (by simp [card_vacillatingPrefPenult_four_one])

private theorem card_vacillatingPrefPenult_five_three : (vacillatingPrefPenult 5 3).card = 21 :=
  eval_prefPenult_five (by simp) (by simp [Finset.sum_Icc_succ_top, card_vacillatingSpotLast_eq_add,
    card_vacillatingPrefPenult_four_one, card_vacillatingPrefPenult_four_two,
    card_vacillatingPrefLast_three_one, card_vacillatingPrefPenult_three_one,
    card_vacillatingPrefLast_two_one, card_vacillatingPrefLast_two_two])

private theorem card_vacillatingPrefPenult_five_four : (vacillatingPrefPenult 5 4).card = 59 :=
  eval_prefPenult_five (by simp) (by simp [Finset.sum_Icc_succ_top, card_vacillatingSpotLast_eq_add,
    card_vacillatingPrefPenult_four_one, card_vacillatingPrefPenult_four_two,
    card_vacillatingPrefPenult_four_three, card_vacillatingPrefLast_three_one,
    card_vacillatingPrefPenult_three_one, card_vacillatingPrefLast_three_two,
    card_vacillatingPrefPenult_three_two, card_vacillatingPrefLast_two_one,
    card_vacillatingPrefLast_two_two])

private theorem card_vacillatingPrefPenult_five_five : (vacillatingPrefPenult 5 5).card = 135 :=
  eval_prefPenult_five (by simp) (by simp [Finset.sum_Icc_succ_top, card_vacillatingSpotLast_eq_add,
    card_vacillatingPrefPenult_four_one, card_vacillatingPrefPenult_four_two,
    card_vacillatingPrefPenult_four_three, card_vacillatingPrefPenult_four_four,
    card_vacillatingPrefLast_three_one, card_vacillatingPrefPenult_three_one,
    card_vacillatingPrefLast_three_two, card_vacillatingPrefPenult_three_two,
    card_vacillatingPrefLast_three_three, card_vacillatingPrefPenult_three_three,
    card_vacillatingPrefLast_two_one, card_vacillatingPrefLast_two_two])

/-- Evaluation `|\mathrm{VPF}_5| = 1136` derived from the coupled four-equation multirecurrence
system at `n = 5` (with `|\mathrm{VPF}_{5, (i)}| = 244, 208, 179, 155, 135` and
`|\mathrm{VPF}_{5, [i]}| = 0, 0, 21, 59, 135` for `1 ≤ i ≤ 5`). -/
theorem card_vacillatingParkingFunctions_five : (vacillatingParkingFunctions 5).card = 1136 := by
  obtain ⟨h₁, h₂, _, _⟩ := multirecurrence_vacillatingParkingFunctions (n := 5) (by omega)
  rw [h₁, Finset.sum_congr rfl h₂]
  simp [Finset.sum_Icc_succ_top, card_vacillatingPrefLast_five_one,
    card_vacillatingPrefLast_five_two, card_vacillatingPrefLast_five_three,
    card_vacillatingPrefLast_five_four, card_vacillatingPrefLast_five_five,
    card_vacillatingPrefPenult_five_one, card_vacillatingPrefPenult_five_two,
    card_vacillatingPrefPenult_five_three, card_vacillatingPrefPenult_five_four,
    card_vacillatingPrefPenult_five_five]

end Papers.arxiv_2402_02538
