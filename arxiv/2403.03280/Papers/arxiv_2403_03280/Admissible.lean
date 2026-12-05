module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Colmenarejo, Aleyah Dawkins, Jennifer
   Elder, Pamela E. Harris, Kimberly J. Harry, Selvi Kara, Dorian Smith, Bridget Eileen Tenner,
   "On the Lucky and Displacement Statistics of Stirling Permutations", arXiv:2403.03280,
   https://arxiv.org/abs/2403.03280. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03280.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Admissible Lucky Sets of Stirling Permutations

This module formalizes Sections 3 and 4 of Colmenarejo, Dawkins, Elder, Harris, Harry, Kara,
Smith, and Tenner, *On the Lucky and Displacement Statistics of Stirling Permutations*
(`arXiv:2403.03280`).

We formalize the stability of admissible lucky sets under order extension (`n → n + 1`),
properties of the second-smallest lucky car, the parity lemma for minimal-prefix first
occurrences, the complete characterization and enumeration `n - 1 + n / 2` of two-element
admissible lucky sets, and both the counterexample (`n = 3`, `133221`) and sharp repaired
characterization (`4 ≤ n`, and `2 ≤ n` via `Even n ∨ n = 3`) for the three-element family
`{0, n - 2, 2 * n - 3}` (one-based `{1, n - 1, 2n - 2}`).

## Main declarations

* `Papers.arxiv_2403_03280.w₃₃₁₄₄₂₂₁`, `Papers.arxiv_2403_03280.isAdmissible_0_2_5`,
  `Papers.arxiv_2403_03280.not_isAdmissible_0_3_7`:
  order-`4` witnesses (`{0, 2, 5}` admissible via `33144221`; `{0, 3, 7}` non-admissible).
* `Papers.arxiv_2403_03280.isAdmissible_castLE_succ`,
  `Papers.arxiv_2403_03280.isAdmissible_insert_two_mul_castLE_succ`,
  `Papers.arxiv_2403_03280.isAdmissible_mono`,
  `Papers.arxiv_2403_03280.admissible_zero_mem_and_last_not_mem`,
  `Papers.arxiv_2403_03280.lucky_penultimate_iff`:
  stability of admissible sets under `n → n + 1`, endpoint membership, and penultimate luck.
* `Papers.arxiv_2403_03280.parkingOutcome_lt_secondLucky`,
  `Papers.arxiv_2403_03280.apply_zero_le_of_lt_secondLucky`,
  `Papers.arxiv_2403_03280.even_firstPos_of_forall_lt_gt`,
  `Papers.arxiv_2403_03280.even_secondLucky_of_le`,
  `Papers.arxiv_2403_03280.secondLucky_le_apply_of_apply_zero`,
  `Papers.arxiv_2403_03280.lucky_le_apply_zero_succ_of_le_secondLucky`:
  initial unlucky parking positions, parity of stubborn first occurrences, and second-lucky
  constraints.
* `Papers.arxiv_2403_03280.isAdmissible_pair_iff`,
  `Papers.arxiv_2403_03280.card_admissible_card_eq_two`:
  exact characterization and enumeration of two-element admissible lucky sets.
* `Papers.arxiv_2403_03280.secondLucky_n_sub_one_specs`,
  `Papers.arxiv_2403_03280.w₁₃₃₂₂₁`,
  `Papers.arxiv_2403_03280.isAdmissible_three_counterexample`,
  `Papers.arxiv_2403_03280.isAdmissible_triple_iff`,
  `Papers.arxiv_2403_03280.isAdmissible_triple_iff_of_two_le`:
  results on three-element admissible sets, the `n = 3` counterexample to the paper's parity
  proposition, and its sharp repair.

## Source correspondence

* `main.tex`:
  - Section 3 (`ex: admissible 1`, `thm:n to n+1 admissible`, `lem:2n_never_lucky`,
    `lem:initial unlucky preferences are forced`, `rk: values of w(i)`, `lem:stubborn stirling`,
    `prop:if second lucky is big, then it's odd`, `lem:second_lucky`, `lem:first preference`,
    `thm:2n-1lucky`): admissible set stability and second-lucky structural lemmas.
  - Section 4.1 (`thm:exactly two lucky cars`, unlabeled enumeration corollary,
    `lem:cardinality_2_with_n`): `isAdmissible_pair_iff`, `card_admissible_card_eq_two`,
    `secondLucky_n_sub_one_specs`.
  - Section 4.2 (`prop:admissible n even`): `w₁₃₃₂₂₁`, `isAdmissible_three_counterexample`,
    `isAdmissible_triple_iff`, `isAdmissible_triple_iff_of_two_le`.

## Formalization Notes

* `prop:admissible n even` (`main.tex`, `arXiv:2403.03280`):
  the proposition states that `{1, n - 1, 2n - 2}` (zero-indexed `{0, n - 2, 2n - 3}`) is
  `n`-admissible if and only if `n` is even. The proof assumes `n > 3` while stating that small
  cases are easy to check, overlooking the odd order `n = 3`: the word `133221` (`w₁₃₃₂₂₁`) has
  lucky set `{1, 2, 4} = {1, 3 - 1, 2 * 3 - 2}` (`isAdmissible_three_counterexample`). The sharp
  repaired characterization is `isAdmissible_triple_iff` (for `4 ≤ n`, admissibility holds iff
  `Even n`) and `isAdmissible_triple_iff_of_two_le` (for `2 ≤ n`, iff `Even n ∨ n = 3`).
-/

public section

namespace Papers.arxiv_2403_03280

open Combinatorics

/-! ### Section 3: Order-4 witness and stability under `n → n + 1` -/

section Stability

/-- The order-`4` Stirling permutation `33144221` from Section 3, represented zero-indexed as
`![2, 2, 0, 3, 3, 1, 1, 0]`. -/
@[expose] def w₃₃₁₄₄₂₂₁ : StirlingPermutation 4 :=
  let f : Fin (2 * 4) → Fin 4 := ![2, 2, 0, 3, 3, 1, 1, 0]
  have hf : IsStirlingPermutation f := by
    rw [isStirlingPermutation_iff]
    refine ⟨fun v ↦ ?_, fun i j k hij hjk hik ↦ ?_⟩
    · fin_cases v <;> decide
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [f]
  ⟨f, (isStirlingPermutation_iff.mp hf).1, (isStirlingPermutation_iff.mp hf).2⟩

/-- Pointwise evaluation of `w₃₃₁₄₄₂₂₁`. -/
@[simp, grind =]
theorem w₃₃₁₄₄₂₂₁_apply (i : Fin (2 * 4)) :
    w₃₃₁₄₄₂₂₁ i = (![2, 2, 0, 3, 3, 1, 1, 0] : Fin (2 * 4) → Fin 4) i :=
  rfl

private theorem parkCar?_w₃₃₁₄₄₂₂₁_eq (i : Fin (2 * 4)) :
    parkingOutcome w₃₃₁₄₄₂₂₁.isParkingFunction_toParking i =
      (![2, 3, 0, 4, 5, 1, 6, 7] : Fin (2 * 4) → Fin (2 * 4)) i := by
  have hpark : parkCar? w₃₃₁₄₄₂₂₁.toParking i =
      some ((![2, 3, 0, 4, 5, 1, 6, 7] : Fin (2 * 4) → Fin (2 * 4)) i) := by
    fin_cases i <;> decide
  rw [parkCar?_eq_some_parkingOutcome w₃₃₁₄₄₂₂₁.isParkingFunction_toParking i, Option.some.injEq]
    at hpark
  exact hpark

/-- The zero-indexed lucky set of `w₃₃₁₄₄₂₂₁` (`33144221`) is `{0, 2, 5}`. -/
theorem luckySet_w₃₃₁₄₄₂₂₁ : luckySet w₃₃₁₄₄₂₂₁ = {0, 2, 5} := by
  ext i
  rw [mem_luckySet_iff_parkingOutcome_eq, parkCar?_w₃₃₁₄₄₂₂₁_eq]
  fin_cases i <;> decide

/-- The one-based lucky set of `w₃₃₁₄₄₂₂₁` (`33144221`) is `{1, 3, 6}`. -/
theorem oneBasedLuckySet_w₃₃₁₄₄₂₂₁ : oneBasedLuckySet w₃₃₁₄₄₂₂₁ = {1, 3, 6} := by
  rw [oneBasedLuckySet_def, luckySet_w₃₃₁₄₄₂₂₁]
  decide

/-- The set `{0, 2, 5}` (one-based `{1, 3, 6}`) is `4`-admissible. -/
theorem isAdmissible_0_2_5 : IsAdmissible 4 ({0, 2, 5} : Finset (Fin (2 * 4))) :=
  ⟨w₃₃₁₄₄₂₂₁, luckySet_w₃₃₁₄₄₂₂₁⟩

/-- The set `{0, 3, 7}` (one-based `{1, 4, 8}`) is not `4`-admissible. -/
theorem not_isAdmissible_0_3_7 : ¬ IsAdmissible 4 ({0, 3, 7} : Finset (Fin (2 * 4))) := by
  rintro ⟨w, hw⟩
  have hnot := last_not_mem_luckySet (n := 4) (by omega) w
  rw [hw] at hnot
  exact hnot (by decide)

private theorem insertPair_last_toParking_eq {n : ℕ} (w : StirlingPermutation n)
    (i : Fin (2 * (n + 1))) :
    (w.insertPair (Fin.last (2 * n))).toParking i =
      if h : i.1 < 2 * n then (w.toParking ⟨i.1, h⟩).castLE (by omega) else ⟨n, by omega⟩ := by
  rw [StirlingPermutation.toParking_apply]
  split_ifs with hi
  · rw [w.insertPair_apply_lt (Fin.last (2 * n)) hi]; ext
    simp [StirlingPermutation.toParking_apply]
  · rcases Nat.eq_or_lt_of_le (not_lt.mp hi) with heq | hlt
    · have hieq : i = ⟨(Fin.last (2 * n)).1, by omega⟩ := Fin.ext heq.symm
      rw [hieq, w.insertPair_apply_fst]; ext; simp
    · have hieq : i = ⟨(Fin.last (2 * n)).1 + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hieq, w.insertPair_apply_snd]; ext; simp

private def extendOutcomePerm {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) :
    Equiv.Perm (Fin (2 * (n + 1))) where
  toFun i := if h : i.1 < 2 * n then (σ ⟨i.1, h⟩).castLE (by omega) else i
  invFun s := if h : s.1 < 2 * n then (σ.symm ⟨s.1, h⟩).castLE (by omega) else s
  left_inv i := by
    dsimp only; by_cases h1 : i.1 < 2 * n
    · have hlt := (σ ⟨i.1, h1⟩).isLt; simp [h1, hlt]
    · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h1)]
  right_inv s := by
    dsimp only; by_cases h1 : s.1 < 2 * n
    · have hlt := (σ.symm ⟨s.1, h1⟩).isLt; simp [h1, hlt]
    · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h1)]

private theorem parkingOutcome_insertPair_last {n : ℕ} (w : StirlingPermutation n) :
    parkingOutcome (w.insertPair (Fin.last (2 * n))).isParkingFunction_toParking =
      extendOutcomePerm (parkingOutcome w.isParkingFunction_toParking) := by
  rw [parkingOutcome_eq_iff]
  refine ⟨fun i ↦ ?_, fun i s his hs ↦ ?_⟩
  · rw [insertPair_last_toParking_eq]; dsimp only [extendOutcomePerm, Equiv.coe_fn_mk]
    split_ifs with hi
    · exact Fin.le_def.mpr (le_parkingOutcome w.isParkingFunction_toParking ⟨i.1, hi⟩)
    · simp only [Fin.le_def]; omega
  · rw [insertPair_last_toParking_eq] at his
    dsimp only [extendOutcomePerm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at hs ⊢
    split_ifs at his hs with hi
    · have hs_lt : s.1 < 2 * n :=
        (Fin.lt_def.mp hs).trans (parkingOutcome w.isParkingFunction_toParking ⟨i.1, hi⟩).isLt
      rw [dite_eq_left_of_eq_true (eq_true hs_lt)]
      exact Fin.lt_def.mpr (parkingOutcome_symm_lt_of_lt w.isParkingFunction_toParking
        (i := ⟨i.1, hi⟩) (s := ⟨s.1, hs_lt⟩) (Fin.le_def.mpr his) (Fin.lt_def.mpr hs))
    · have hs_lt : s.1 < i.1 := hs
      split_ifs with hs2
      · exact Fin.lt_def.mpr (lt_of_lt_of_le
          ((parkingOutcome w.isParkingFunction_toParking).symm ⟨s.1, hs2⟩).isLt (not_lt.mp hi))
      · exact Fin.lt_def.mpr hs_lt

/-- **Stability under `n → n + 1` (part 1)**: if `S` is `n`-admissible with `0 < n`, then the
embedded subset `S.map (Fin.castLE ...)` is `(n + 1)`-admissible. -/
theorem isAdmissible_castLE_succ {n : ℕ} (hn : 0 < n) {S : Finset (Fin (2 * n))}
    (hS : IsAdmissible n S) :
    IsAdmissible (n + 1) (S.map ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩) := by
  rcases hS with ⟨w, hw⟩; refine ⟨w.insertPair (Fin.last (2 * n)), ?_⟩
  ext i
  rw [Finset.mem_map, mem_luckySet_iff_parkingOutcome_eq, parkingOutcome_insertPair_last,
    insertPair_last_toParking_eq]
  dsimp only [extendOutcomePerm, Equiv.coe_fn_mk]
  by_cases hi : i.1 < 2 * n
  · rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hi)]
    refine ⟨fun heq ↦ ⟨⟨i.1, hi⟩, ?_, Fin.ext rfl⟩, ?_⟩
    · rw [← hw, mem_luckySet_iff_parkingOutcome_eq]
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · rintro ⟨j, hj, hji⟩
      rw [← hw, mem_luckySet_iff_parkingOutcome_eq] at hj
      exact hji ▸ congrArg (Fin.castLE (by omega)) hj
  · rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hi)]
    refine ⟨fun heq ↦ by have : i.1 = n := congrArg Fin.val heq; omega,
      fun ⟨j, _, hj⟩ ↦ by have : j.1 = i.1 := congrArg Fin.val hj; omega⟩

private def shiftAppendZeroFun {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * (n + 1))) :
    Fin (n + 1) :=
  if h : i.1 < 2 * n then (w ⟨i.1, h⟩).succ else ⟨0, Nat.zero_lt_succ n⟩

private def shiftAppendZero {n : ℕ} (w : StirlingPermutation n) : StirlingPermutation (n + 1) where
  toFun := shiftAppendZeroFun w
  count_eq_two' v := by
    induction v using Fin.cases with
    | zero =>
      have hfilt : (Finset.univ.filter fun i : Fin (2 * (n + 1)) ↦
          shiftAppendZeroFun w i = 0) = {⟨2 * n, by omega⟩, ⟨2 * n + 1, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, shiftAppendZeroFun, Fin.ext_iff]
        split_ifs with hi
        · simp only [Fin.val_succ, Fin.val_zero]; constructor <;> omega
        · simp only [Fin.val_zero, true_iff]; omega
      rw [hfilt, Finset.card_pair]; simp [Fin.ext_iff]
    | succ u =>
      refine Eq.trans (Finset.card_bij (fun j _ ↦ Fin.castLE (by omega) j) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.castLE_injective _ h) (fun i hi ↦ ?_)).symm (w.count_eq_two u)
      · rw [Finset.mem_filter] at hj ⊢
        have hj_lt : (Fin.castLE (by omega) j : Fin (2 * (n + 1))).1 < 2 * n := j.isLt
        exact ⟨Finset.mem_univ _, by
          dsimp only [shiftAppendZeroFun]
          rw [dite_eq_left_of_eq_true (eq_true hj_lt)]; exact congrArg Fin.succ hj.2⟩
      · have hval : shiftAppendZeroFun w i = u.succ := (Finset.mem_filter.mp hi).2
        simp only [shiftAppendZeroFun] at hval
        split_ifs at hval with hlt
        · exact ⟨⟨i.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_inj.mp hval⟩,
            Fin.ext rfl⟩
        · exact absurd hval (Fin.succ_ne_zero u).symm
  stirling' i₁ i₂ i₃ h₁₂ h₂₃ h₁₃ := by
    change shiftAppendZeroFun w i₁ = shiftAppendZeroFun w i₃ at h₁₃
    by_cases h3 : i₃.1 < 2 * n
    · have h1 : i₁.1 < 2 * n := lt_trans (Fin.lt_def.mp h₁₂) (lt_trans (Fin.lt_def.mp h₂₃) h3)
      have h2 : i₂.1 < 2 * n := lt_trans (Fin.lt_def.mp h₂₃) h3
      simp only [shiftAppendZeroFun, h1, h2, h3, ↓reduceDIte] at h₁₃ ⊢
      exact Fin.succ_lt_succ_iff.mpr (w.stirling h₁₂ h₂₃ (Fin.succ_inj.mp h₁₃))
    · by_cases h1 : i₁.1 < 2 * n
      · simp only [shiftAppendZeroFun, h1, h3, ↓reduceDIte] at h₁₃
        exact absurd h₁₃ (Fin.succ_ne_zero _)
      · exfalso; have := not_lt.mp h1; have : i₁.1 < i₂.1 := h₁₂
        have : i₂.1 < i₃.1 := h₂₃; have := i₃.isLt; omega

private def shiftOutcomePerm {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) :
    Equiv.Perm (Fin (2 * (n + 1))) where
  toFun i :=
    if h : i.1 < 2 * n then ⟨(σ ⟨i.1, h⟩).1 + 1, by omega⟩
    else if i.1 = 2 * n then ⟨0, by omega⟩ else ⟨2 * n + 1, by omega⟩
  invFun s :=
    if hs0 : s.1 = 0 then ⟨2 * n, by omega⟩
    else if hs : s.1 ≤ 2 * n then (σ.symm ⟨s.1 - 1, by omega⟩).castLE (by omega)
    else ⟨2 * n + 1, by omega⟩
  left_inv i := by
    dsimp only; by_cases hi : i.1 < 2 * n
    · have hlt := (σ ⟨i.1, hi⟩).isLt
      have hs0 : ¬ (⟨(σ ⟨i.1, hi⟩).1 + 1, by omega⟩ : Fin (2 * (n + 1))).1 = 0 := by simp
      have hsl : (⟨(σ ⟨i.1, hi⟩).1 + 1, by omega⟩ : Fin (2 * (n + 1))).1 ≤ 2 * n := by
        simp; omega
      rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_right_of_eq_false (eq_false hs0),
        dite_eq_left_of_eq_true (eq_true hsl)]; ext; simp
    · by_cases hi2 : i.1 = 2 * n
      · simp [hi2, Fin.ext_iff]
      · have hilt := i.isLt; have hi_gt : i.1 = 2 * n + 1 := by omega
        simp [Fin.ext_iff, hi_gt]
  right_inv s := by
    dsimp only; by_cases hs0 : s.1 = 0
    · simp [hs0, Fin.ext_iff]
    · by_cases hsl : s.1 ≤ 2 * n
      · have hlt' : ((σ.symm ⟨s.1 - 1, by omega⟩).castLE (by omega) :
            Fin (2 * (n + 1))).1 < 2 * n := (σ.symm ⟨s.1 - 1, by omega⟩).isLt
        simp only [hs0, ↓reduceDIte, hsl, hlt']; ext
        have hσ : (⟨((σ.symm ⟨s.1 - 1, by omega⟩).castLE (by omega) :
            Fin (2 * (n + 1))).1, hlt'⟩ : Fin (2 * n)) = σ.symm ⟨s.1 - 1, by omega⟩ := by ext; simp
        change (σ ⟨((σ.symm ⟨s.1 - 1, by omega⟩).castLE (by omega) :
            Fin (2 * (n + 1))).1, hlt'⟩).1 + 1 = s.1
        rw [hσ, σ.apply_symm_apply]; dsimp only; omega
      · have hslt := s.isLt; have hs_eq : s.1 = 2 * n + 1 := by omega
        simp [Fin.ext_iff, hs_eq]

private theorem parkingOutcome_shiftAppendZero {n : ℕ} (w : StirlingPermutation n) :
    parkingOutcome (shiftAppendZero w).isParkingFunction_toParking =
      shiftOutcomePerm (parkingOutcome w.isParkingFunction_toParking) := by
  rw [parkingOutcome_eq_iff]
  refine ⟨fun i ↦ ?_, fun i s his hs ↦ ?_⟩
  · change (shiftAppendZeroFun w i).1 ≤ (shiftOutcomePerm _ i).1
    by_cases hi : i.1 < 2 * n
    · simp only [shiftAppendZeroFun, shiftOutcomePerm, Equiv.coe_fn_mk, hi, ↓reduceDIte]
      have hle := Fin.le_def.mp (le_parkingOutcome w.isParkingFunction_toParking ⟨i.1, hi⟩)
      rw [StirlingPermutation.toParking_apply, Fin.val_castLE] at hle
      change (w ⟨i.1, hi⟩).1 + 1 ≤ (parkingOutcome w.isParkingFunction_toParking ⟨i.1, hi⟩).1 + 1
      omega
    · by_cases hi2 : i.1 = 2 * n <;> simp [shiftAppendZeroFun, shiftOutcomePerm, hi, hi2]
  · change (shiftAppendZeroFun w i).1 ≤ s.1 at his
    change s.1 < (shiftOutcomePerm _ i).1 at hs
    change ((shiftOutcomePerm (parkingOutcome w.isParkingFunction_toParking)).symm s).1 < i.1
    by_cases hi : i.1 < 2 * n
    · simp only [shiftAppendZeroFun, shiftOutcomePerm, Equiv.coe_fn_mk, hi, ↓reduceDIte] at his hs
      have hs0 : s.1 ≠ 0 := by have : (w ⟨i.1, hi⟩).1 + 1 ≤ s.1 := his; omega
      have hsl : s.1 ≤ 2 * n := by
        have := (parkingOutcome w.isParkingFunction_toParking ⟨i.1, hi⟩).isLt
        have hs' : s.1 < (parkingOutcome w.isParkingFunction_toParking ⟨i.1, hi⟩).1 + 1 := hs; omega
      simp only [shiftOutcomePerm, Equiv.coe_fn_symm_mk, hs0, ↓reduceDIte, hsl, Fin.val_castLE]
      exact parkingOutcome_symm_lt_of_lt w.isParkingFunction_toParking (i := ⟨i.1, hi⟩)
        (s := ⟨s.1 - 1, by omega⟩)
        (Fin.le_def.mpr (by
          change (w ⟨i.1, hi⟩).1 ≤ s.1 - 1
          change (w ⟨i.1, hi⟩).1 + 1 ≤ s.1 at his; omega))
        (Fin.lt_def.mpr (by
          change s.1 - 1 < (parkingOutcome w.isParkingFunction_toParking ⟨i.1, hi⟩).1
          change s.1 < (parkingOutcome w.isParkingFunction_toParking ⟨i.1, hi⟩).1 + 1 at hs; omega))
    · by_cases hi2 : i.1 = 2 * n
      · simp [shiftOutcomePerm, hi2] at hs
      · have hilt := i.isLt; have hi_eq : i.1 = 2 * n + 1 := by omega
        by_cases hs0 : s.1 = 0
        · have hsymm : ((shiftOutcomePerm (parkingOutcome w.isParkingFunction_toParking)).symm
              s).1 = 2 * n := by
            dsimp only [shiftOutcomePerm, Equiv.coe_fn_symm_mk]
            rw [dite_eq_left_of_eq_true (eq_true hs0)]
          rw [hsymm]; omega
        · by_cases hsl : s.1 ≤ 2 * n
          · simp only [shiftOutcomePerm, Equiv.coe_fn_symm_mk, hs0, ↓reduceDIte, hsl,
              Fin.val_castLE]
            have := ((parkingOutcome w.isParkingFunction_toParking).symm ⟨s.1 - 1, by omega⟩).isLt
            omega
          · simp only [shiftOutcomePerm, Equiv.coe_fn_symm_mk, hs0, ↓reduceDIte, hsl]
            change 2 * n + 1 < i.1; omega

/-- **Stability under `n → n + 1` (part 2)**: if `S` is `n`-admissible, then inserting `2 * n` into
the embedded set `S.map (Fin.castLE ...)` produces an `(n + 1)`-admissible set. -/
theorem isAdmissible_insert_two_mul_castLE_succ {n : ℕ} {S : Finset (Fin (2 * n))}
    (hS : IsAdmissible n S) :
    IsAdmissible (n + 1)
      (insert ⟨2 * n, by omega⟩ (S.map ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩)) := by
  rcases hS with ⟨w, hw⟩; refine ⟨shiftAppendZero w, ?_⟩; ext i
  rw [Finset.mem_insert, Finset.mem_map, mem_luckySet_iff_parkingOutcome_eq,
    parkingOutcome_shiftAppendZero]
  have heq_iff : (shiftOutcomePerm (parkingOutcome w.isParkingFunction_toParking) i).1 =
      (shiftAppendZeroFun w i).1 ↔
      (shiftOutcomePerm (parkingOutcome w.isParkingFunction_toParking) i) =
        (shiftAppendZero w).toParking i := by
    simp [Fin.ext_iff, StirlingPermutation.toParking_apply, shiftAppendZero]
  rw [← heq_iff]; by_cases hi : i.1 < 2 * n
  · simp only [shiftOutcomePerm, shiftAppendZeroFun, Equiv.coe_fn_mk, hi, ↓reduceDIte]
    refine ⟨fun heq ↦ Or.inr ⟨⟨i.1, hi⟩, ?_, Fin.ext rfl⟩, ?_⟩
    · rw [← hw, mem_luckySet_iff_parkingOutcome_eq]
      exact Fin.ext (Nat.succ.inj (by simpa [StirlingPermutation.toParking_apply] using heq))
    · rintro (heq | ⟨a, ha, rfl⟩)
      · have : i.1 = 2 * n := congrArg Fin.val heq; omega
      · rw [← hw, mem_luckySet_iff_parkingOutcome_eq] at ha
        exact congrArg Nat.succ (congrArg Fin.val ha)
  · by_cases hi2 : i.1 = 2 * n
    · have hl : (shiftOutcomePerm (parkingOutcome w.isParkingFunction_toParking) i).1 = 0 := by
        simp [shiftOutcomePerm, hi2]
      have hr : (shiftAppendZeroFun w i).1 = 0 := by simp [shiftAppendZeroFun, hi]
      rw [hl, hr]; refine ⟨fun _ ↦ Or.inl (Fin.ext hi2), ?_⟩
      rintro (rfl | ⟨a, _, ha⟩)
      · rfl
      · have := a.isLt; have : a.1 = i.1 := congrArg Fin.val ha; omega
    · have hl :
          (shiftOutcomePerm (parkingOutcome w.isParkingFunction_toParking) i).1 = 2 * n + 1 := by
        simp [shiftOutcomePerm, hi, hi2]
      have hr : (shiftAppendZeroFun w i).1 = 0 := by simp [shiftAppendZeroFun, hi]
      rw [hl, hr]; refine ⟨fun heq ↦ by omega, ?_⟩
      rintro (heq | ⟨a, _, ha⟩)
      · have : i.1 = 2 * n := congrArg Fin.val heq; omega
      · have := a.isLt; have : a.1 = i.1 := congrArg Fin.val ha; omega

/-- **Stability of admissibility**: if `0 < n ≤ m` and `S` is `n`-admissible, then its embedding
into `Fin (2 * m)` is `m`-admissible. -/
theorem isAdmissible_mono {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) {S : Finset (Fin (2 * n))}
    (hS : IsAdmissible n S) :
    IsAdmissible m (S.map ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
    · convert hS using 1; ext i; simp
    · have hnk : n ≤ k := Nat.lt_succ_iff.mp hlt
      have hk := isAdmissible_castLE_succ (lt_of_lt_of_le hn hnk) (ih hnk)
      convert hk using 1; ext i; simp

/-- If `0 < n` and `S` is `n`-admissible, then `0 ∈ S` and `2 * n - 1 ∉ S`. -/
theorem admissible_zero_mem_and_last_not_mem {n : ℕ} (hn : 0 < n) {S : Finset (Fin (2 * n))}
    (hS : IsAdmissible n S) :
    ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩ ∈ S ∧
      ⟨2 * n - 1, Nat.sub_lt (Nat.mul_pos Nat.zero_lt_two hn) Nat.zero_lt_one⟩ ∉ S := by
  rcases hS with ⟨w, rfl⟩
  exact ⟨zero_mem_luckySet hn w, last_not_mem_luckySet hn w⟩

end Stability

/-! ### Section 3: Second lucky car, stubborn first occurrences, and penultimate luck -/

section SecondLucky

private theorem parkingOutcome_and_apply_zero_le_aux {n : ℕ} (w : StirlingPermutation n)
    (x : Fin (2 * n)) (hmin : ∀ y : Fin (2 * n), 0 < y.1 → y < x → y ∉ luckySet w) :
    ∀ y : Fin (2 * n), y < x →
      (parkingOutcome w.isParkingFunction_toParking y).1 =
          (w ⟨0, lt_of_le_of_lt (Nat.zero_le y.1) y.isLt⟩).1 + y.1 ∧
        (0 < y.1 →
          (w ⟨0, lt_of_le_of_lt (Nat.zero_le y.1) y.isLt⟩).1 ≤ (w y).1) := by
  have hn : 0 < n := by
    have hx := x.isLt
    omega
  let z : Fin (2 * n) := ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro hyx
    rcases Nat.eq_zero_or_pos y.1 with hy0 | hypos
    · have hyz : y = z := Fin.ext hy0
      subst hyz
      refine ⟨?_, fun h ↦ absurd h (lt_irrefl 0)⟩
      rw [parkingOutcome_zero w.isParkingFunction_toParking (Nat.mul_pos Nat.zero_lt_two hn)]
      simp [StirlingPermutation.toParking_apply, z]
    · have hunlucky : y ∉ luckySet w := hmin y hypos hyx
      rw [not_mem_luckySet_iff_exists_lt_eq] at hunlucky
      rcases hunlucky with ⟨j, hjy, hjeq⟩
      have hjx : j < x := lt_trans hjy hyx
      have hj_park := (ih j hjy hjx).1
      have hwy : (w y).1 = (w z).1 + j.1 := by
        have hval := congrArg Fin.val hjeq
        rw [hj_park, StirlingPermutation.toParking_apply, Fin.val_castLE] at hval
        exact hval.symm
      have hw_le : (w z).1 ≤ (w y).1 := by omega
      have hy_ge : (w z).1 + y.1 ≤ (parkingOutcome w.isParkingFunction_toParking y).1 := by
        by_contra hlt
        have hlt' : (parkingOutcome w.isParkingFunction_toParking y).1 < (w z).1 + y.1 :=
          not_le.mp hlt
        have hw_le_out : (w y).1 ≤ (parkingOutcome w.isParkingFunction_toParking y).1 :=
          le_parkingOutcome w.isParkingFunction_toParking y
        have hdiff : (parkingOutcome w.isParkingFunction_toParking y).1 - (w z).1 < y.1 := by omega
        let k : Fin (2 * n) :=
          ⟨(parkingOutcome w.isParkingFunction_toParking y).1 - (w z).1, lt_trans hdiff y.isLt⟩
        have hky : k < y := hdiff
        have hkx : k < x := lt_trans hky hyx
        have hk_park := (ih k hky hkx).1
        have heq_out : parkingOutcome w.isParkingFunction_toParking k =
            parkingOutcome w.isParkingFunction_toParking y := by
          ext
          calc
            (parkingOutcome w.isParkingFunction_toParking k).1
                = (w ⟨0, lt_of_le_of_lt (Nat.zero_le k.1) k.isLt⟩).1 + k.1 := hk_park
            _ = (w z).1 + ((parkingOutcome w.isParkingFunction_toParking y).1 - (w z).1) := rfl
            _ = (parkingOutcome w.isParkingFunction_toParking y).1 := by omega
        exact hky.ne ((parkingOutcome w.isParkingFunction_toParking).injective heq_out)
      have hy_lt : (w z).1 + y.1 < 2 * n := by
        have hout_lt := (parkingOutcome w.isParkingFunction_toParking y).isLt
        omega
      let t : Fin (2 * n) := ⟨(w z).1 + y.1, hy_lt⟩
      have hleast := (isLeast_parkingOutcome w.isParkingFunction_toParking y).2
      have ht_le : w.toParking y ≤ t := by
        rw [Fin.le_def, StirlingPermutation.toParking_apply, Fin.val_castLE]
        change (w y).1 ≤ (w z).1 + y.1
        omega
      have ht_ne :
          ∀ k : Fin (2 * n), k < y → parkingOutcome w.isParkingFunction_toParking k ≠ t := by
        intro k hky hkt
        have hk_park := (ih k hky (lt_trans hky hyx)).1
        have hval := congrArg Fin.val hkt
        rw [hk_park] at hval
        change (w z).1 + k.1 = (w z).1 + y.1 at hval
        have : k.1 = y.1 := by omega
        exact hky.ne (Fin.ext this)
      have hy_le : (parkingOutcome w.isParkingFunction_toParking y).1 ≤ (w z).1 + y.1 :=
        Fin.le_def.mp (hleast ⟨ht_le, ht_ne⟩)
      exact ⟨le_antisymm hy_le hy_ge, fun _ ↦ hw_le⟩

/-- **Initial unlucky parking positions**: if `x` is the second-smallest element of `luckySet w`,
then every car `y < x` parks at spot `(w 0).1 + y.1` (in particular, `0 < y < x` parks at
`(w 0).1 + y.1`). -/
theorem parkingOutcome_lt_secondLucky {n : ℕ} (w : StirlingPermutation n) (x : Fin (2 * n))
    (hmin : ∀ y : Fin (2 * n), 0 < y.1 → y < x → y ∉ luckySet w) {y : Fin (2 * n)}
    (hy : y < x) :
    (parkingOutcome w.isParkingFunction_toParking y).1 =
      (w ⟨0, lt_of_le_of_lt (Nat.zero_le y.1) y.isLt⟩).1 + y.1 :=
  (parkingOutcome_and_apply_zero_le_aux w x hmin y hy).1

/-- **Lower bound on initial unlucky preferences**: if `x` is the second-smallest element of
`luckySet w`, then `(w 0).1 ≤ (w y).1` for every `y < x`. -/
theorem apply_zero_le_of_lt_secondLucky {n : ℕ} (w : StirlingPermutation n) (x : Fin (2 * n))
    (hmin : ∀ y : Fin (2 * n), 0 < y.1 → y < x → y ∉ luckySet w) {y : Fin (2 * n)}
    (hy : y < x) :
    (w ⟨0, lt_of_le_of_lt (Nat.zero_le y.1) y.isLt⟩).1 ≤ (w y).1 := by
  rcases Nat.eq_zero_or_pos y.1 with hy0 | hypos
  · have hyz : y = ⟨0, lt_of_le_of_lt (Nat.zero_le y.1) y.isLt⟩ := Fin.ext hy0
    rw [hyz]
  · exact (parkingOutcome_and_apply_zero_le_aux w x hmin y hy).2 hypos

/-- **Parity of minimal-prefix first occurrences**: if `j = w.firstPos k` satisfies
`w j < w i` for every earlier index `i < j`, then `j.1` is even (i.e., `j + 1` is odd in
one-based indexing). -/
theorem even_firstPos_of_forall_lt_gt {n : ℕ} (w : StirlingPermutation n) (k : Fin n)
    (h : ∀ i : Fin (2 * n), i < w.firstPos k → w (w.firstPos k) < w i) :
    Even (w.firstPos k).1 := by
  by_contra hnot_even
  let P : Finset (Fin (2 * n)) := Finset.univ.filter fun i : Fin (2 * n) ↦ i < w.firstPos k
  have hPcard : P.card = (w.firstPos k).1 := by
    rw [← Finset.card_range (w.firstPos k).1]
    exact Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ heq ↦ Fin.ext heq)
      (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) (w.firstPos k).isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  have hsum : ∑ v : Fin n, (P.filter fun i ↦ w i = v).card = (w.firstPos k).1 := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
        (fun v ↦ P.filter fun i ↦ w i = v) := fun v₁ _ v₂ _ hne ↦
      Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
        hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
    have hbi : (Finset.univ : Finset (Fin n)).biUnion (fun v ↦ P.filter fun i ↦ w i = v) = P := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨_, hi, _⟩ ↦ hi, fun hi ↦ ⟨w i, hi, rfl⟩⟩
    rw [← Finset.card_biUnion hdisj, hbi, hPcard]
  obtain ⟨v, hv_not_even⟩ : ∃ v : Fin n, ¬ Even (P.filter fun i ↦ w i = v).card := by
    by_contra halleven; push Not at halleven
    exact hnot_even (hsum ▸ Finset.even_sum _ fun v _ ↦ halleven v)
  have hle_two : (P.filter fun i ↦ w i = v).card ≤ 2 :=
    (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩).trans_eq (w.count_eq_two v)
  have hcard_one : (P.filter fun i ↦ w i = v).card = 1 := by
    rcases Nat.even_or_odd (P.filter fun i ↦ w i = v).card with hev | ⟨m, hm⟩
    · exact absurd hev hv_not_even
    · omega
  obtain ⟨i, hi_mem⟩ := Finset.card_eq_one.mp hcard_one
  have hi_filt : i ∈ P.filter (fun j ↦ w j = v) := hi_mem ▸ Finset.mem_singleton_self i
  have hij : i < w.firstPos k := (Finset.mem_filter.mp (Finset.mem_filter.mp hi_filt).1).2
  have hiv : w i = v := (Finset.mem_filter.mp hi_filt).2
  have hfp_lt : w.firstPos v < w.firstPos k := lt_of_le_of_lt (w.firstPos_le_of_eq hiv) hij
  have hsp_not : w.secondPos v ∉ P := fun hspP ↦ by
    have hsp_mem : w.secondPos v ∈ P.filter (fun j ↦ w j = v) :=
      Finset.mem_filter.mpr ⟨hspP, w.apply_secondPos v⟩
    have hfp_mem : w.firstPos v ∈ P.filter (fun j ↦ w j = v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfp_lt⟩, w.apply_firstPos v⟩
    rw [hi_mem, Finset.mem_singleton] at hsp_mem hfp_mem
    exact (w.firstPos_lt_secondPos v).ne (hfp_mem.trans hsp_mem.symm)
  have hj_le_sp : w.firstPos k ≤ w.secondPos v := by
    rw [Finset.mem_filter] at hsp_not; exact not_lt.mp fun hlt ↦ hsp_not ⟨Finset.mem_univ _, hlt⟩
  have hj_ne_sp : w.firstPos k ≠ w.secondPos v := fun heq ↦ by
    have hlt := h i hij; rw [heq, w.apply_secondPos, hiv] at hlt; exact lt_irrefl v hlt
  exact lt_asymm (w.lt_of_firstPos_lt_lt_secondPos hfp_lt (lt_of_le_of_ne hj_le_sp hj_ne_sp))
    (hiv ▸ h i hij)

/-- **Parity of large second lucky car**: if `x` is the second-smallest element of `luckySet w`
and `n ≤ x.1` (one-based `x > n`), then `Even x.1` (one-based `x` is odd). -/
theorem even_secondLucky_of_le {n : ℕ} (w : StirlingPermutation n) (x : Fin (2 * n))
    (hx : x ∈ luckySet w) (hmin : ∀ y : Fin (2 * n), 0 < y.1 → y < x → y ∉ luckySet w)
    (hxn : n ≤ x.1) :
    Even x.1 := by
  have hn : 0 < n := by have := x.isLt; omega
  have hocc := (StirlingPermutation.isFirstOcc_iff w x).mp (isFirstOcc_of_mem_luckySet hx)
  have hlt0 : w x < w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩ := by
    by_contra hge
    have hle : (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩).1 ≤ (w x).1 := not_lt.mp hge
    have hdiff_lt : (w x).1 - (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩).1 < x.1 := by
      have := (w x).isLt; omega
    let y : Fin (2 * n) :=
      ⟨(w x).1 - (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩).1, lt_trans hdiff_lt x.isLt⟩
    apply (mem_luckySet_iff_forall_lt_ne w x).mp hx y hdiff_lt
    ext; rw [parkingOutcome_lt_secondLucky w x hmin hdiff_lt, StirlingPermutation.toParking_apply,
      Fin.val_castLE]; change (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩).1 + y.1 = (w x).1
    dsimp only [y]; omega
  have hev := even_firstPos_of_forall_lt_gt w (w x) fun i hi ↦ by
    rw [← hocc] at hi ⊢; exact lt_of_lt_of_le hlt0 (apply_zero_le_of_lt_secondLucky w x hmin hi)
  rwa [← hocc] at hev

/-- **Second lucky car preference bound when `w 0 = 0`**: if `0 < n`, `x` is the second-smallest
element of `luckySet w`, and `w ⟨0, _⟩ = ⟨0, hn⟩`, then `x.1 ≤ (w x).1` (so in particular
`x.1 < n`). -/
theorem secondLucky_le_apply_of_apply_zero {n : ℕ} (hn : 0 < n) (w : StirlingPermutation n)
    (x : Fin (2 * n)) (hx : x ∈ luckySet w)
    (hmin : ∀ y : Fin (2 * n), 0 < y.1 → y < x → y ∉ luckySet w)
    (hw0 : w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩ = ⟨0, hn⟩) :
    x.1 ≤ (w x).1 := by
  by_contra hlt
  have hlt' : (w x).1 < x.1 := not_le.mp hlt
  let y : Fin (2 * n) := ⟨(w x).1, lt_trans hlt' x.isLt⟩
  have hyx : y < x := hlt'
  have hypark := parkingOutcome_lt_secondLucky w x hmin hyx
  rw [hw0] at hypark
  apply (mem_luckySet_iff_forall_lt_ne w x).mp hx y hyx
  ext; rw [hypark, StirlingPermutation.toParking_apply, Fin.val_castLE]; simp [y]

/-- **First preference lower bound for `3 ≤ lucky w`**: if `3 ≤ lucky w`, `x` is the
second-smallest element of `luckySet w`, and `n - 1 ≤ x.1` (one-based `x ≥ n`), then
`lucky w ≤ (w 0).1 + 1` and every lucky car parks in a spot `≤ (w 0).1`. -/
theorem lucky_le_apply_zero_succ_of_le_secondLucky {n : ℕ} (w : StirlingPermutation n)
    (hlucky : 3 ≤ lucky w) (x : Fin (2 * n)) (hx : x ∈ luckySet w)
    (hmin : ∀ y : Fin (2 * n), 0 < y.1 → y < x → y ∉ luckySet w) (hxn : n - 1 ≤ x.1) :
    lucky w ≤ (w ⟨0, by have := lucky_le_n w; omega⟩).1 + 1 ∧
      ∀ y ∈ luckySet w,
        (parkingOutcome w.isParkingFunction_toParking y).1 ≤
          (w ⟨0, by have := lucky_le_n w; omega⟩).1 := by
  have hn3 : 3 ≤ n := le_trans hlucky (lucky_le_n w)
  have hn : 0 < n := by omega
  let z : Fin (2 * n) := ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩
  have hnx : n ≤ (w z).1 + x.1 := by
    by_contra hlt
    have hlt' : (w z).1 + x.1 < n := not_le.mp hlt
    have hw0 : w z = ⟨0, hn⟩ := Fin.ext (by dsimp only [Fin.val_mk]; omega)
    have hx_eq : x.1 = n - 1 := by omega
    have hwx_eq : (w x).1 = n - 1 := le_antisymm (Nat.le_pred_of_lt (w x).isLt)
      (hx_eq ▸ secondLucky_le_apply_of_apply_zero hn w x hx hmin hw0)
    have hxpark : (parkingOutcome w.isParkingFunction_toParking x).1 = n - 1 := by
      have hval := congrArg Fin.val ((mem_luckySet_iff_parkingOutcome_eq w x).mp hx)
      rw [StirlingPermutation.toParking_apply, Fin.val_castLE] at hval; exact hval.trans hwx_eq
    have hex_third : ∃ y ∈ luckySet w, y ≠ z ∧ y ≠ x := by
      have hsub : {z, x} ⊂ luckySet w := ssubset_iff_subset_ne.mpr ⟨fun a ha ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> [exact zero_mem_luckySet hn w; exact hx], fun heq ↦ by
        rw [lucky_def, ← heq] at hlucky
        have := Finset.card_le_two (a := z) (b := x); omega⟩
      obtain ⟨y, hy, hy_not⟩ := Finset.exists_of_ssubset hsub
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy_not
      exact ⟨y, hy, hy_not.1, hy_not.2⟩
    rcases hex_third with ⟨y, hy_lucky, hyz, hyx⟩
    have hx_lt_y : x < y := by
      by_contra hle
      exact hmin y (Nat.pos_of_ne_zero fun h0 ↦ hyz (Fin.ext h0))
        (lt_of_le_of_ne (not_lt.mp hle) hyx) hy_lucky
    have hwy_lt : (w y).1 < n := (w y).isLt
    rcases Nat.lt_or_eq_of_le (by omega : (w y).1 ≤ n - 1) with hlt_n | heq_n
    · let k : Fin (2 * n) := ⟨(w y).1, by omega⟩
      have hkx : k < x := by change (w y).1 < x.1; omega
      have hk_park := parkingOutcome_lt_secondLucky w x hmin hkx
      rw [hw0] at hk_park
      apply (mem_luckySet_iff_forall_lt_ne w y).mp hy_lucky k (lt_trans hkx hx_lt_y)
      ext; rw [hk_park, StirlingPermutation.toParking_apply, Fin.val_castLE]; simp [k]
    · apply (mem_luckySet_iff_forall_lt_ne w y).mp hy_lucky x hx_lt_y
      ext; rw [StirlingPermutation.toParking_apply, Fin.val_castLE, hxpark, heq_n]
  have hall : ∀ y ∈ luckySet w, (parkingOutcome w.isParkingFunction_toParking y).1 ≤ (w z).1 := by
    intro y hy
    rcases eq_or_ne y z with rfl | hyz
    · rw [parkingOutcome_zero w.isParkingFunction_toParking (Nat.mul_pos Nat.zero_lt_two hn)]
      simp [StirlingPermutation.toParking_apply, z]
    · have hx_le_y : x ≤ y := by
        by_contra hlt
        exact hmin y (Nat.pos_of_ne_zero fun h0 ↦ hyz (Fin.ext h0)) (not_le.mp hlt) hy
      have hypark : (parkingOutcome w.isParkingFunction_toParking y).1 = (w y).1 := by
        simpa [StirlingPermutation.toParking_apply] using
          congrArg Fin.val ((mem_luckySet_iff_parkingOutcome_eq w y).mp hy)
      rw [hypark]; by_contra hgt
      have hge : (w z).1 < (w y).1 := not_le.mp hgt
      have hdiff_lt : (w y).1 - (w z).1 < x.1 := by have := (w y).isLt; omega
      let k : Fin (2 * n) := ⟨(w y).1 - (w z).1, lt_trans hdiff_lt x.isLt⟩
      apply (mem_luckySet_iff_forall_lt_ne w y).mp hy k (lt_of_lt_of_le hdiff_lt hx_le_y)
      ext; rw [parkingOutcome_lt_secondLucky w x hmin hdiff_lt, StirlingPermutation.toParking_apply,
        Fin.val_castLE]; change (w z).1 + k.1 = (w y).1; dsimp only [k]; omega
  refine ⟨?_, hall⟩
  rw [lucky_def, ← Finset.card_range ((w z).1 + 1)]
  exact Finset.card_le_card_of_injOn (fun y ↦ (parkingOutcome w.isParkingFunction_toParking y).1)
    (fun y hy ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hall y hy)))
    (fun _ _ _ _ heq ↦ (parkingOutcome w.isParkingFunction_toParking).injective (Fin.ext heq))

/-- **Penultimate car luck characterization**: for `0 < n` and `w : StirlingPermutation n`,
car `2 * n - 2` (one-based `2n - 1`) is lucky if and only if `w (2 * n - 2) = 0`
(one-based `w(2n - 1) = 1`). -/
theorem lucky_penultimate_iff {n : ℕ} (hn : 0 < n) (w : StirlingPermutation n) :
    ⟨2 * n - 2, by omega⟩ ∈ luckySet w ↔ w ⟨2 * n - 2, by omega⟩ = ⟨0, hn⟩ := by
  let p : Fin (2 * n) := ⟨2 * n - 2, by omega⟩
  let q : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  constructor
  · intro hp
    have hp_occ := (StirlingPermutation.isFirstOcc_iff w p).mp (isFirstOcc_of_mem_luckySet hp)
    have hq_eq : w q = w p := by
      have hle : p < w.secondPos (w p) := calc
        p = w.firstPos (w p) := hp_occ
        _ < w.secondPos (w p) := w.firstPos_lt_secondPos (w p)
      have hval_le : (w.secondPos (w p)).1 ≤ 2 * n - 1 := Nat.le_pred_of_lt (w.secondPos (w p)).isLt
      have hq_sp : w.secondPos (w p) = q := Fin.ext (by
        have : p.1 = 2 * n - 2 := rfl; have : q.1 = 2 * n - 1 := rfl
        have : p.1 < (w.secondPos (w p)).1 := hle; omega)
      rw [← hq_sp, w.apply_secondPos]
    by_contra hne0
    have hpos : 0 < (w p).1 := Nat.pos_of_ne_zero fun h0 ↦ hne0 (Fin.ext h0)
    let v : Fin n := ⟨(w p).1 - 1, by omega⟩
    let i := w.firstPos v; let j := w.secondPos v
    have hij : i < j := w.firstPos_lt_secondPos v
    have hj_lt_p : j < p := by
      have hne_p : j ≠ p := fun h ↦ by
        have := congrArg Fin.val (show v = w p by rw [← w.apply_secondPos v, ← h])
        dsimp only [v] at this; omega
      have hne_q : j ≠ q := fun h ↦ by
        have := congrArg Fin.val (show v = w q by rw [← w.apply_secondPos v, ← h])
        rw [hq_eq] at *; dsimp only [v] at this; omega
      change j.1 < 2 * n - 2; have := j.isLt
      have : j.1 ≠ 2 * n - 2 := fun h ↦ hne_p (Fin.ext h)
      have : j.1 ≠ 2 * n - 1 := fun h ↦ hne_q (Fin.ext h); omega
    let s : Fin (2 * n) := (w p).castLE (by omega)
    have hs_eq : s = w.toParking p := by ext; simp [s, StirlingPermutation.toParking_apply]
    have hclaim : ∀ m : Fin (2 * n), m < p → (w.toParking m).1 = v.1 →
        (parkingOutcome w.isParkingFunction_toParking m).1 ≠ v.1 →
        ∃ k : Fin (2 * n), k < p ∧
          parkingOutcome w.isParkingFunction_toParking k = w.toParking p := by
      intro m hmp hmpref hmne
      have hm_ge : s ≤ parkingOutcome w.isParkingFunction_toParking m := by
        have hle := Fin.le_def.mp (le_parkingOutcome w.isParkingFunction_toParking m)
        have hvp : v.1 = (w p).1 - 1 := rfl
        rw [hmpref, hvp] at hle; rw [hvp] at hmne
        change (w p).1 ≤ (parkingOutcome w.isParkingFunction_toParking m).1; omega
      rcases eq_or_lt_of_le hm_ge with heq | hlt
      · exact ⟨m, hmp, heq.symm.trans hs_eq⟩
      · have hk := parkingOutcome_symm_lt_of_lt w.isParkingFunction_toParking
          (Fin.le_def.mpr (by rw [hmpref]; change v.1 ≤ (w p).1; dsimp only [v]; omega)) hlt
        exact ⟨_, lt_trans hk hmp,
          ((parkingOutcome w.isParkingFunction_toParking).apply_symm_apply s).trans hs_eq⟩
    have hnot : ∃ k : Fin (2 * n), k < p ∧
        parkingOutcome w.isParkingFunction_toParking k = w.toParking p := by
      by_cases hi_lucky : i ∈ luckySet w
      · have hi_park : (parkingOutcome w.isParkingFunction_toParking i).1 = v.1 := by
          simpa [StirlingPermutation.toParking_apply, i] using
            congrArg Fin.val ((mem_luckySet_iff_parkingOutcome_eq w i).mp hi_lucky)
        exact hclaim j hj_lt_p (by simp [StirlingPermutation.toParking_apply, j]) fun h ↦
          hij.ne' ((parkingOutcome w.isParkingFunction_toParking).injective
            (Fin.ext (h.trans hi_park.symm)))
      · obtain ⟨k, hki, hkeq⟩ := (not_mem_luckySet_iff_exists_lt_eq w i).mp hi_lucky
        have hk_park : (parkingOutcome w.isParkingFunction_toParking k).1 = v.1 := by
          simpa [StirlingPermutation.toParking_apply, i] using congrArg Fin.val hkeq
        exact hclaim i (lt_trans hij hj_lt_p) (by simp [StirlingPermutation.toParking_apply, i])
          fun h ↦ hki.ne' ((parkingOutcome w.isParkingFunction_toParking).injective
            (Fin.ext (h.trans hk_park.symm)))
    exact absurd ((not_mem_luckySet_iff_exists_lt_eq w p).mpr hnot) (not_not.mpr hp)
  · intro hp0
    have hq0 : w q = ⟨0, hn⟩ := by
      by_contra hne
      have hq_sp : w.secondPos (w q) = q :=
        le_antisymm (Fin.le_def.mpr (Nat.le_pred_of_lt (w.secondPos (w q)).isLt))
          (w.le_secondPos_of_eq rfl)
      have hfp_lt_q := hq_sp ▸ w.firstPos_lt_secondPos (w q)
      have hfp_ne_p : w.firstPos (w q) ≠ p := fun heq ↦
        hne (by rw [← w.apply_firstPos (w q), heq, hp0])
      have hfp_lt_p : w.firstPos (w q) < p := by
        change (w.firstPos (w q)).1 < 2 * n - 2; have : (w.firstPos (w q)).1 < 2 * n - 1 := hfp_lt_q
        have : (w.firstPos (w q)).1 ≠ 2 * n - 2 := fun h ↦ hfp_ne_p (Fin.ext h); omega
      have hst := w.lt_of_firstPos_lt_lt_secondPos hfp_lt_p
        (by rw [hq_sp]; change 2 * n - 2 < 2 * n - 1; omega)
      rw [hp0] at hst; exact Nat.not_lt_zero (w q).1 hst
    have hfp : w.firstPos ⟨0, hn⟩ = p := by
      rcases w.eq_firstPos_or_secondPos hp0 with h1 | h2
      · exact h1.symm
      · exfalso
        have hq_sp : w.secondPos ⟨0, hn⟩ = q :=
          le_antisymm (Fin.le_def.mpr (Nat.le_pred_of_lt (w.secondPos ⟨0, hn⟩).isLt))
            (w.le_secondPos_of_eq hq0)
        rw [hq_sp] at h2; have hval := congrArg Fin.val h2; dsimp only [p, q] at hval; omega
    change p ∈ luckySet w; rw [← hfp]; exact firstPos_zero_mem_luckySet hn w

end SecondLucky

/-! ### Section 4.1: Two-element admissible lucky sets and `x₂ = n` -/

section TwoLucky

private def twoLuckyEvenFun (n k : ℕ) (_hk : 1 ≤ k) (hkn : k < n) (p : Fin (2 * n)) : Fin n :=
  if h1 : p.1 < 2 * k then ⟨p.1 / 2 + 1, by omega⟩
  else if h2 : p.1 < 2 * k + 2 then ⟨0, by omega⟩
  else ⟨p.1 / 2, by have := p.isLt; omega⟩

private def twoLuckyEvenPerm {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : StirlingPermutation n where
  toFun := twoLuckyEvenFun n k hk hkn
  count_eq_two' v := by
    have hfilt : (Finset.univ.filter fun p : Fin (2 * n) ↦ twoLuckyEvenFun n k hk hkn p = v) =
        if v.1 = 0 then {⟨2 * k, by omega⟩, ⟨2 * k + 1, by omega⟩}
        else if v.1 ≤ k then {⟨2 * (v.1 - 1), by omega⟩, ⟨2 * (v.1 - 1) + 1, by omega⟩}
        else {⟨2 * v.1, by omega⟩, ⟨2 * v.1 + 1, by omega⟩} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        twoLuckyEvenFun] <;> split_ifs <;> simp <;> omega
    rw [hfilt]
    split_ifs <;> rw [Finset.card_pair] <;> simp [Fin.ext_iff]
  stirling' i j l hij hjl hil := by
    exfalso
    have hval := congrArg Fin.val hil
    have hij' : i.1 < j.1 := hij; have hjl' : j.1 < l.1 := hjl
    simp only [twoLuckyEvenFun] at hval
    split_ifs at hval <;> simp at hval <;> omega

private def twoLuckyEvenOutcome (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    Equiv.Perm (Fin (2 * n)) where
  toFun p :=
    if h1 : p.1 < 2 * k then ⟨p.1 + 1, by omega⟩
    else if h2 : p.1 = 2 * k then ⟨0, by omega⟩ else p
  invFun s :=
    if h1 : s.1 = 0 then ⟨2 * k, by omega⟩
    else if h2 : s.1 ≤ 2 * k then ⟨s.1 - 1, by omega⟩ else s
  left_inv p := by
    dsimp only; by_cases h1 : p.1 < 2 * k
    · have hle : p.1 + 1 ≤ 2 * k := by omega
      simp [h1, hle]
    · by_cases h2 : p.1 = 2 * k
      · simp [h2, Fin.ext_iff]
      · have hne0 : p.1 ≠ 0 := by omega
        have hnle : ¬ p.1 ≤ 2 * k := by omega
        simp [h1, h2, hne0, hnle]
  right_inv s := by
    dsimp only; by_cases h1 : s.1 = 0
    · simp [h1, Fin.ext_iff]
    · by_cases h2 : s.1 ≤ 2 * k
      · have hlt : s.1 - 1 < 2 * k := by omega
        simp [h1, h2, hlt, Fin.ext_iff]; omega
      · have hnlt : ¬ s.1 < 2 * k := by omega
        have hne : s.1 ≠ 2 * k := by omega
        simp [h1, h2, hnlt, hne]

private theorem parkingOutcome_twoLuckyEvenPerm {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    parkingOutcome (twoLuckyEvenPerm hk hkn).isParkingFunction_toParking =
      twoLuckyEvenOutcome n k hk hkn := by
  rw [parkingOutcome_eq_iff]; refine ⟨fun p ↦ ?_, fun p s hps hsp ↦ ?_⟩
  · change (twoLuckyEvenFun n k hk hkn p).1 ≤ (twoLuckyEvenOutcome n k hk hkn p).1
    dsimp only [twoLuckyEvenFun, twoLuckyEvenOutcome, Equiv.coe_fn_mk]; split_ifs <;> simp <;> omega
  · change (twoLuckyEvenFun n k hk hkn p).1 ≤ s.1 at hps
    change s.1 < (twoLuckyEvenOutcome n k hk hkn p).1 at hsp
    change ((twoLuckyEvenOutcome n k hk hkn).symm s).1 < p.1
    dsimp only [twoLuckyEvenFun, twoLuckyEvenOutcome, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      at hps hsp ⊢
    split_ifs at hps hsp ⊢ <;> simp at hps hsp ⊢ <;> omega

private theorem luckySet_twoLuckyEvenPerm {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    luckySet (twoLuckyEvenPerm hk hkn) = {⟨0, by omega⟩, ⟨2 * k, by omega⟩} := by
  ext p; rw [mem_luckySet_iff_parkingOutcome_eq, parkingOutcome_twoLuckyEvenPerm]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
    StirlingPermutation.toParking_apply, Fin.val_castLE]
  change (twoLuckyEvenOutcome n k hk hkn p).1 = (twoLuckyEvenFun n k hk hkn p).1 ↔
    p.1 = 0 ∨ p.1 = 2 * k
  dsimp only [twoLuckyEvenOutcome, twoLuckyEvenFun, Equiv.coe_fn_mk]; split_ifs <;> simp <;> omega

private def twoLuckyOddFun (n m : ℕ) (_hmn : 2 * m + 2 ≤ n) (p : Fin (2 * n)) : Fin n :=
  if h1 : p.1 < 2 * m then ⟨p.1 / 2, by omega⟩
  else if h2 : p.1 = 2 * m then ⟨m, by omega⟩
  else if h3 : p.1 < 2 * m + 3 then ⟨2 * m + 1, by omega⟩
  else if h4 : p.1 < 4 * m + 3 then ⟨(p.1 - 1) / 2, by omega⟩
  else if h5 : p.1 < 2 * n - 1 then ⟨(p.1 + 1) / 2, by omega⟩ else ⟨m, by omega⟩

private theorem twoLuckyOddFun_eq_val_bounds {n m : ℕ} (hmn : 2 * m + 2 ≤ n) (p : Fin (2 * n))
    (v : Fin n) (hp : twoLuckyOddFun n m hmn p = v) :
    (v.1 < m → p.1 = 2 * v.1 ∨ p.1 = 2 * v.1 + 1) ∧
      (v.1 = m → p.1 = 2 * m ∨ p.1 = 2 * n - 1) ∧
      (m < v.1 → v.1 ≤ 2 * m → p.1 = 2 * v.1 + 1 ∨ p.1 = 2 * v.1 + 2) ∧
      (v.1 = 2 * m + 1 → p.1 = 2 * m + 1 ∨ p.1 = 2 * m + 2) ∧
      (2 * m + 1 < v.1 → p.1 = 2 * v.1 - 1 ∨ p.1 = 2 * v.1) := by
  have hval : (twoLuckyOddFun n m hmn p).1 = v.1 := congrArg Fin.val hp; have hplt := p.isLt
  dsimp only [twoLuckyOddFun] at hval
  split_ifs at hval <;> simp at hval <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

private def twoLuckyOddPerm {n m : ℕ} (hmn : 2 * m + 2 ≤ n) : StirlingPermutation n where
  toFun := twoLuckyOddFun n m hmn
  count_eq_two' v := by
    have hfilt : (Finset.univ.filter fun p : Fin (2 * n) ↦ twoLuckyOddFun n m hmn p = v) =
        if h1 : v.1 < m then {⟨2 * v.1, by omega⟩, ⟨2 * v.1 + 1, by omega⟩}
        else if h2 : v.1 = m then {⟨2 * m, by omega⟩, ⟨2 * n - 1, by omega⟩}
        else if h3 : v.1 ≤ 2 * m then {⟨2 * v.1 + 1, by omega⟩, ⟨2 * v.1 + 2, by omega⟩}
        else if h4 : v.1 = 2 * m + 1 then {⟨2 * m + 1, by omega⟩, ⟨2 * m + 2, by omega⟩}
        else {⟨2 * v.1 - 1, by have := v.isLt; omega⟩,
          ⟨2 * v.1, by have := v.isLt; omega⟩} := by
      ext p; rw [Finset.mem_filter]; refine ⟨fun ⟨_, hp⟩ ↦ ?_, fun hp ↦ ?_⟩
      · have hb := twoLuckyOddFun_eq_val_bounds hmn p v hp
        split_ifs with h1 h2 h3 h4 <;>
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        · exact hb.1 h1
        · exact hb.2.1 h2
        · exact hb.2.2.1 (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)) h3
        · exact hb.2.2.2.1 h4
        · exact hb.2.2.2.2 (by omega)
      · split_ifs at hp with h1 h2 h3 h4 <;>
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hp <;>
          rcases hp with hp | hp <;> refine ⟨Finset.mem_univ _, Fin.ext ?_⟩ <;>
          dsimp only [twoLuckyOddFun] <;> split_ifs <;> simp <;> omega
    rw [hfilt]; split_ifs <;> rw [Finset.card_pair] <;> simp [Fin.ext_iff] <;> omega
  stirling' i j l hij hjl hil := by
    have hbi := twoLuckyOddFun_eq_val_bounds hmn i (twoLuckyOddFun n m hmn i) rfl
    have hbl := twoLuckyOddFun_eq_val_bounds hmn l (twoLuckyOddFun n m hmn i) hil.symm
    let v := (twoLuckyOddFun n m hmn i).1
    have hij' : i.1 < j.1 := hij; have hjl' : j.1 < l.1 := hjl
    by_cases hvm : v = m
    · have := hbi.2.1 hvm; have := hbl.2.1 hvm
      change v < (twoLuckyOddFun n m hmn j).1; dsimp only [twoLuckyOddFun]
      split_ifs <;> simp <;> omega
    · exfalso; by_cases h1 : v < m
      · have := hbi.1 h1; have := hbl.1 h1; omega
      · by_cases h2 : v ≤ 2 * m
        · have := hbi.2.2.1 (by omega) h2; have := hbl.2.2.1 (by omega) h2; omega
        · by_cases h3 : v = 2 * m + 1
          · have := hbi.2.2.2.1 h3; have := hbl.2.2.2.1 h3; omega
          · have := hbi.2.2.2.2 (by omega); have := hbl.2.2.2.2 (by omega); omega

private theorem parkingOutcome_twoLuckyOddPerm {n m : ℕ} (hmn : 2 * m + 2 ≤ n) :
    parkingOutcome (twoLuckyOddPerm hmn).isParkingFunction_toParking =
      Equiv.refl (Fin (2 * n)) := by
  refine parkingOutcome_eq_refl_of_le _ fun p ↦ ?_
  rw [Fin.le_def, StirlingPermutation.toParking_apply, Fin.val_castLE]
  change (twoLuckyOddFun n m hmn p).1 ≤ p.1; dsimp only [twoLuckyOddFun]
  split_ifs <;> simp <;> omega

private theorem luckySet_twoLuckyOddPerm {n m : ℕ} (hmn : 2 * m + 2 ≤ n) :
    luckySet (twoLuckyOddPerm hmn) = {⟨0, by omega⟩, ⟨2 * m + 1, by omega⟩} := by
  ext p; rw [mem_luckySet_iff_parkingOutcome_eq, parkingOutcome_twoLuckyOddPerm]
  simp only [Equiv.refl_apply, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
    StirlingPermutation.toParking_apply, Fin.val_castLE]
  change p.1 = (twoLuckyOddFun n m hmn p).1 ↔ p.1 = 0 ∨ p.1 = 2 * m + 1
  dsimp only [twoLuckyOddFun]; split_ifs <;> simp <;> omega

/-- **Two-element admissible lucky sets characterization**: for `0 < n` and distinct
`h < i` in `Fin (2 * n)`, `{h, i}` is `n`-admissible if and only if `h = 0` and either
`n ≤ i` with `Even i.1` (one-based `i` odd) or `i < n`. -/
theorem isAdmissible_pair_iff {n : ℕ} (hn : 0 < n) {h i : Fin (2 * n)} (hhi : h < i) :
    IsAdmissible n {h, i} ↔ h.1 = 0 ∧ ((n ≤ i.1 ∧ Even i.1) ∨ i.1 < n) := by
  constructor
  · rintro ⟨w, hw⟩; have hz := zero_mem_luckySet hn w
    rw [hw, Finset.mem_insert, Finset.mem_singleton] at hz
    have hh0 : h.1 = 0 := hz.elim (fun hzh ↦ congrArg Fin.val hzh.symm) fun hzi ↦ by
      have : h.1 < i.1 := hhi; have : i.1 = 0 := congrArg Fin.val hzi.symm; omega
    refine ⟨hh0, ?_⟩
    by_cases hin : n ≤ i.1
    · refine Or.inl ⟨hin, even_secondLucky_of_le w i (by rw [hw]; simp)
        (fun y hy0 hyi hy_mem ↦ ?_) hin⟩
      rw [hw, Finset.mem_insert, Finset.mem_singleton] at hy_mem
      rcases hy_mem with rfl | rfl <;> [omega; exact lt_irrefl _ hyi]
    · exact Or.inr (not_le.mp hin)
  · rintro ⟨hh0, hcond⟩
    have hh : h = ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩ := Fin.ext hh0
    by_cases hev : Even i.1
    · rcases hev with ⟨k, hk⟩; have hlt : h.1 < i.1 := hhi; have hilt := i.isLt
      have hk1 : 1 ≤ k := by omega
      have hkn : k < n := by omega
      rw [hh, show i = ⟨2 * k, by omega⟩ from Fin.ext (by dsimp only [Fin.val_mk]; omega)]
      exact ⟨twoLuckyEvenPerm hk1 hkn, luckySet_twoLuckyEvenPerm hk1 hkn⟩
    · have hin : i.1 < n := hcond.elim (fun ⟨_, h'⟩ ↦ absurd h' hev) id
      rcases Nat.not_even_iff_odd.mp hev with ⟨m, hm⟩
      have hmn : 2 * m + 2 ≤ n := by omega
      rw [hh, show i = ⟨2 * m + 1, by omega⟩ from Fin.ext hm]
      exact ⟨twoLuckyOddPerm hmn, luckySet_twoLuckyOddPerm hmn⟩

/-- Decidability instance for `IsAdmissible n`. -/
noncomputable instance instDecidableIsAdmissible (n : ℕ) : DecidablePred (IsAdmissible n) :=
  fun _ ↦ Fintype.decidableExistsFintype

/-- **Enumeration of two-element admissible lucky sets**: for `0 < n`, the number of
two-element `n`-admissible lucky sets equals `n - 1 + n / 2` (equivalently
`n - 1 + ⌈(n - 1) / 2⌉`). -/
theorem card_admissible_card_eq_two {n : ℕ} (hn : 0 < n) :
    (Finset.univ.filter fun S : Finset (Fin (2 * n)) ↦ S.card = 2 ∧ IsAdmissible n S).card =
      n - 1 + n / 2 := by
  let z : Fin (2 * n) := ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩
  let T : Finset (Fin (2 * n)) :=
    Finset.univ.filter fun i : Fin (2 * n) ↦ 0 < i.1 ∧ ((n ≤ i.1 ∧ Even i.1) ∨ i.1 < n)
  have hbij :
      (Finset.univ.filter fun S : Finset (Fin (2 * n)) ↦ S.card = 2 ∧ IsAdmissible n S).card =
        T.card := by
    refine (Finset.card_bij (fun i _ ↦ {z, i}) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
      (fun S hS ↦ ?_)).symm
    · have hi' := (Finset.mem_filter.mp hi).2
      have hzi : z < i := hi'.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hzi.ne,
        (isAdmissible_pair_iff hn hzi).mpr ⟨rfl, hi'.2⟩⟩
    · have hzi₁ : z < i₁ := (Finset.mem_filter.mp hi₁).2.1
      have hmem : i₁ ∈ ({z, i₂} : Finset (Fin (2 * n))) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₁)
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.elim (fun h ↦ absurd (h ▸ hzi₁) (lt_irrefl z)) id
    · obtain ⟨_, hcard, hadm⟩ := Finset.mem_filter.mp hS
      obtain ⟨hz, _⟩ := admissible_zero_mem_and_last_not_mem hn hadm
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hz, hcard])
      have hzi : z < i := Nat.pos_of_ne_zero fun h0 ↦
        Finset.ne_of_mem_erase (hi_eq ▸ Finset.mem_singleton_self i) (Fin.ext h0)
      have hSeq : S = {z, i} := by rw [← Finset.insert_erase hz, hi_eq]
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzi,
        ((isAdmissible_pair_iff hn hzi).mp (hSeq ▸ hadm)).2⟩, hSeq.symm⟩
  let T₁ : Finset (Fin (2 * n)) := Finset.univ.filter fun i : Fin (2 * n) ↦ 0 < i.1 ∧ i.1 < n
  let T₂ : Finset (Fin (2 * n)) := Finset.univ.filter fun i : Fin (2 * n) ↦ n ≤ i.1 ∧ Even i.1
  have hT_eq : T = T₁ ∪ T₂ := by
    ext i; simp only [T, T₁, T₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h0, h⟩ ↦ h.elim Or.inr fun h1 ↦ Or.inl ⟨h0, h1⟩, fun h ↦ h.elim
      (fun ⟨h0, h1⟩ ↦ ⟨h0, Or.inr h1⟩) fun ⟨ha, hb⟩ ↦ ⟨lt_of_lt_of_le hn ha, Or.inl ⟨ha, hb⟩⟩⟩
  have hdisj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.1; omega
  have hT₁ : T₁.card = n - 1 := by
    rw [← Nat.card_Ico 1 n]
    exact Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ heq ↦ Fin.ext heq)
      (fun m hm ↦ ⟨⟨m, by have := (Finset.mem_Ico.mp hm).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hm⟩, rfl⟩)
  have hT₂ : T₂.card = n / 2 := by
    have hico : (Finset.Ico ((n + 1) / 2) n).card = n / 2 := by rw [Nat.card_Ico]; omega
    rw [← hico]
    refine (Finset.card_bij
      (fun k hk ↦ (⟨2 * k, by have := (Finset.mem_Ico.mp hk).2; omega⟩ : Fin (2 * n)))
      (fun k hk ↦ ?_)
      (fun k₁ _ k₂ _ heq ↦ by have h := congrArg Fin.val heq; dsimp only [Fin.val_mk] at h; omega)
      (fun i hi ↦ ?_)).symm
    · have hk' := Finset.mem_Ico.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨by dsimp only [Fin.val_mk]; omega, ⟨k, by dsimp only [Fin.val_mk]; omega⟩⟩⟩
    · obtain ⟨hin, k, hk⟩ := (Finset.mem_filter.mp hi).2; have hilt := i.isLt
      exact ⟨k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        Fin.ext (by dsimp only [Fin.val_mk]; omega)⟩
  rw [hbij, hT_eq, Finset.card_union_of_disjoint hdisj, hT₁, hT₂]

/-- **Structure when the second lucky car is `n - 1` (one-based `n`)**: if `2 ≤ n`, `x = n - 1`
is the second-smallest element of `luckySet w`, and either `Even n` or `w 0 = 0`, then
`w 0 = 0`, `w (n - 1) = n - 1`, and `lucky w = 2` (so `luckySet w = {0, n - 1}`). -/
theorem secondLucky_n_sub_one_specs {n : ℕ} (hn : 2 ≤ n) (w : StirlingPermutation n)
    (hx : ⟨n - 1, by omega⟩ ∈ luckySet w)
    (hmin : ∀ y : Fin (2 * n), 0 < y.1 → y.1 < n - 1 → y ∉ luckySet w)
    (hcond : Even n ∨ w ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    w ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      w ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ ∧ lucky w = 2 := by
  let x : Fin (2 * n) := ⟨n - 1, by omega⟩
  have hmin' : ∀ y : Fin (2 * n), 0 < y.1 → y < x → y ∉ luckySet w := fun y hy0 hyx ↦ hmin y hy0 hyx
  have hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    rcases hcond with hev | hw0
    · by_contra hne
      have hw0_pos : 0 < (w ⟨0, by omega⟩).1 :=
        Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext (by dsimp only [Fin.val_mk]; omega))
      have hlt0 : w x < w ⟨0, by omega⟩ := by
        by_contra hge
        have hle : (w ⟨0, by omega⟩).1 ≤ (w x).1 := not_lt.mp hge
        have hdiff : (w x).1 - (w ⟨0, by omega⟩).1 < x.1 := by
          have := (w x).isLt; change (w x).1 - (w ⟨0, by omega⟩).1 < n - 1; omega
        let y : Fin (2 * n) := ⟨(w x).1 - (w ⟨0, by omega⟩).1, lt_trans hdiff x.isLt⟩
        apply (mem_luckySet_iff_forall_lt_ne w x).mp hx y hdiff
        ext
        rw [parkingOutcome_lt_secondLucky w x hmin' hdiff, StirlingPermutation.toParking_apply,
          Fin.val_castLE]
        change (w ⟨0, by omega⟩).1 + y.1 = (w x).1; dsimp only [y]; omega
      have hocc := (StirlingPermutation.isFirstOcc_iff w x).mp (isFirstOcc_of_mem_luckySet hx)
      have hevx := even_firstPos_of_forall_lt_gt w (w x) fun i hi ↦ by
        rw [← hocc] at hi ⊢
        exact lt_of_lt_of_le hlt0 (apply_zero_le_of_lt_secondLucky w x hmin' hi)
      rw [← hocc] at hevx
      change Even (n - 1) at hevx
      rcases hev with ⟨k, hk⟩; rcases hevx with ⟨m, hm⟩; omega
    · exact hw0
  have hwx_ge : n - 1 ≤ (w x).1 := secondLucky_le_apply_of_apply_zero (by omega) w x hx hmin' hw0
  have hwx_eq : w x = ⟨n - 1, by omega⟩ :=
    Fin.ext (le_antisymm (by have := (w x).isLt; dsimp only [Fin.val_mk]; omega) hwx_ge)
  have hlucky_set : luckySet w = {⟨0, by omega⟩, x} := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · by_cases hy0 : y.1 = 0
      · exact Or.inl (Fin.ext hy0)
      · have hx_le_y : x ≤ y := by
          by_contra hlt; exact hmin' y (Nat.pos_of_ne_zero hy0) (not_le.mp hlt) hy
        rcases eq_or_lt_of_le hx_le_y with rfl | hx_lt_y
        · exact Or.inr rfl
        · exfalso
          have hwy := (w y).isLt
          rcases Nat.lt_or_eq_of_le (by omega : (w y).1 ≤ n - 1) with hlt_n | heq_n
          · let k : Fin (2 * n) := ⟨(w y).1, by omega⟩
            have hkx : k < x := hlt_n
            have hk_park := parkingOutcome_lt_secondLucky w x hmin' hkx
            rw [hw0] at hk_park
            apply (mem_luckySet_iff_forall_lt_ne w y).mp hy k (lt_trans hkx hx_lt_y)
            ext; rw [hk_park, StirlingPermutation.toParking_apply, Fin.val_castLE]; simp [k]
          · have hxpark : (parkingOutcome w.isParkingFunction_toParking x).1 = n - 1 := by
              have hval := congrArg Fin.val ((mem_luckySet_iff_parkingOutcome_eq w x).mp hx)
              rwa [StirlingPermutation.toParking_apply, Fin.val_castLE, hwx_eq] at hval
            apply (mem_luckySet_iff_forall_lt_ne w y).mp hy x hx_lt_y
            ext; rw [StirlingPermutation.toParking_apply, Fin.val_castLE, hxpark, heq_n]
    · rcases hy with rfl | rfl
      · exact zero_mem_luckySet (by omega) w
      · exact hx
  refine ⟨hw0, hwx_eq, ?_⟩
  rw [lucky_def, hlucky_set, Finset.card_pair]
  simp only [ne_eq, Fin.ext_iff, x]; omega

end TwoLucky

/-! ### Section 4.2: Three-element admissible family `{1, n - 1, 2n - 2}` and erratum repair -/

section ThreeLucky

/-- Counterexample in order `n = 3` to the unamended parity claim for `{1, n - 1, 2n - 2}`:
the word `133221`, represented zero-indexed as `![0, 2, 2, 1, 1, 0]`. -/
@[expose] def w₁₃₃₂₂₁ : StirlingPermutation 3 :=
  let f : Fin (2 * 3) → Fin 3 := ![0, 2, 2, 1, 1, 0]
  have hf : IsStirlingPermutation f := by
    rw [isStirlingPermutation_iff]
    refine ⟨fun v ↦ ?_, fun i j k hij hjk hik ↦ ?_⟩
    · fin_cases v <;> decide
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [f]
  ⟨f, (isStirlingPermutation_iff.mp hf).1, (isStirlingPermutation_iff.mp hf).2⟩

/-- Pointwise evaluation of `w₁₃₃₂₂₁`. -/
@[simp, grind =]
theorem w₁₃₃₂₂₁_apply (i : Fin (2 * 3)) :
    w₁₃₃₂₂₁ i = (![0, 2, 2, 1, 1, 0] : Fin (2 * 3) → Fin 3) i :=
  rfl

private theorem parkCar?_w₁₃₃₂₂₁_eq (i : Fin (2 * 3)) :
    parkingOutcome w₁₃₃₂₂₁.isParkingFunction_toParking i =
      (![0, 2, 3, 1, 4, 5] : Fin (2 * 3) → Fin (2 * 3)) i := by
  have hpark : parkCar? w₁₃₃₂₂₁.toParking i =
      some ((![0, 2, 3, 1, 4, 5] : Fin (2 * 3) → Fin (2 * 3)) i) := by
    fin_cases i <;> decide
  rwa [parkCar?_eq_some_parkingOutcome w₁₃₃₂₂₁.isParkingFunction_toParking i, Option.some.injEq]
    at hpark

/-- The zero-indexed lucky set of `w₁₃₃₂₂₁` (`133221`) is `{0, 1, 3}`. -/
theorem luckySet_w₁₃₃₂₂₁ : luckySet w₁₃₃₂₂₁ = {0, 1, 3} := by
  ext i
  rw [mem_luckySet_iff_parkingOutcome_eq, parkCar?_w₁₃₃₂₂₁_eq]
  fin_cases i <;> decide

/-- The one-based lucky set of `w₁₃₃₂₂₁` (`133221`) is `{1, 2, 4}`. -/
theorem oneBasedLuckySet_w₁₃₃₂₂₁ : oneBasedLuckySet w₁₃₃₂₂₁ = {1, 2, 4} := by
  rw [oneBasedLuckySet_def, luckySet_w₁₃₃₂₂₁]
  decide

/-- **Source counterexample (`n = 3`)**: the set `{0, 3 - 2, 2 * 3 - 3} = {0, 1, 3}` (one-based
`{1, 2, 4}`) is `3`-admissible via `w₁₃₃₂₂₁` (`133221`), even though `3` is odd. -/
theorem isAdmissible_three_counterexample :
    IsAdmissible 3
        ({⟨0, by omega⟩, ⟨3 - 2, by omega⟩, ⟨2 * 3 - 3, by omega⟩} : Finset (Fin (2 * 3))) ∧
      ¬ Even 3 :=
  ⟨⟨w₁₃₃₂₂₁, by rw [luckySet_w₁₃₃₂₂₁]; decide⟩, by decide⟩

private def evenTripleFun (k : ℕ) (_hk : 1 ≤ k) (p : Fin (2 * (2 * k))) : Fin (2 * k) :=
  if h1 : p.1 < 2 * k - 2 then ⟨p.1 / 2 + 2, by omega⟩
  else if h2 : p.1 = 2 * k - 2 then ⟨0, by omega⟩
  else if h3 : p.1 < 4 * k - 3 then ⟨(p.1 + 3) / 2, by omega⟩
  else if h4 : p.1 < 4 * k - 1 then ⟨1, by omega⟩
  else ⟨0, by omega⟩

private theorem evenTripleFun_eq_val_bounds (k : ℕ) (hk : 1 ≤ k) (p : Fin (2 * (2 * k)))
    (v : Fin (2 * k)) (hp : evenTripleFun k hk p = v) :
    (v.1 = 0 → p.1 = 2 * k - 2 ∨ p.1 = 4 * k - 1) ∧
      (v.1 = 1 → p.1 = 4 * k - 3 ∨ p.1 = 4 * k - 2) ∧
      (2 ≤ v.1 → v.1 ≤ k → p.1 = 2 * v.1 - 4 ∨ p.1 = 2 * v.1 - 3) ∧
      (k < v.1 → p.1 = 2 * v.1 - 3 ∨ p.1 = 2 * v.1 - 2) := by
  have hval : (evenTripleFun k hk p).1 = v.1 := congrArg Fin.val hp
  have hplt : p.1 < 4 * k := by have := p.isLt; omega
  dsimp only [evenTripleFun] at hval
  split_ifs at hval <;> simp at hval <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private def evenTriplePerm {k : ℕ} (hk : 1 ≤ k) : StirlingPermutation (2 * k) where
  toFun := evenTripleFun k hk
  count_eq_two' v := by
    have hvlt := v.isLt
    have hfilt : (Finset.univ.filter fun p : Fin (2 * (2 * k)) ↦ evenTripleFun k hk p = v) =
        if h1 : v.1 = 0 then {⟨2 * k - 2, by omega⟩, ⟨4 * k - 1, by omega⟩}
        else if h2 : v.1 = 1 then {⟨4 * k - 3, by omega⟩, ⟨4 * k - 2, by omega⟩}
        else if h3 : v.1 ≤ k then {⟨2 * v.1 - 4, by omega⟩, ⟨2 * v.1 - 3, by omega⟩}
        else {⟨2 * v.1 - 3, by omega⟩, ⟨2 * v.1 - 2, by omega⟩} := by
      ext p; rw [Finset.mem_filter]
      refine ⟨fun ⟨_, hp⟩ ↦ ?_, fun hp ↦ ?_⟩
      · have hb := evenTripleFun_eq_val_bounds k hk p v hp
        split_ifs with h1 h2 h3 <;>
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        · exact hb.1 h1
        · exact hb.2.1 h2
        · exact hb.2.2.1 (by omega) h3
        · exact hb.2.2.2 (by omega)
      · split_ifs at hp with h1 h2 h3 <;>
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hp <;>
          rcases hp with hp | hp <;> refine ⟨Finset.mem_univ _, Fin.ext ?_⟩ <;>
          dsimp only [evenTripleFun] <;> split_ifs <;> simp <;> omega
    rw [hfilt]; split_ifs <;> rw [Finset.card_pair] <;> simp [Fin.ext_iff] <;> omega
  stirling' i j l hij hjl hil := by
    have hbi := evenTripleFun_eq_val_bounds k hk i (evenTripleFun k hk i) rfl
    have hbl := evenTripleFun_eq_val_bounds k hk l (evenTripleFun k hk i) hil.symm
    let v := (evenTripleFun k hk i).1
    have hij' : i.1 < j.1 := hij; have hjl' : j.1 < l.1 := hjl
    by_cases hv0 : v = 0
    · have := hbi.1 hv0; have := hbl.1 hv0
      change v < (evenTripleFun k hk j).1; dsimp only [evenTripleFun]
      split_ifs <;> simp <;> omega
    · exfalso
      by_cases h1 : v = 1
      · have := hbi.2.1 h1; have := hbl.2.1 h1; omega
      · by_cases h2 : v ≤ k
        · have := hbi.2.2.1 (by omega) h2; have := hbl.2.2.1 (by omega) h2; omega
        · have := hbi.2.2.2 (by omega); have := hbl.2.2.2 (by omega); omega

private def evenTripleOutcome (k : ℕ) (hk : 1 ≤ k) : Equiv.Perm (Fin (2 * (2 * k))) where
  toFun p :=
    if h1 : p.1 < 2 * k - 2 then ⟨p.1 + 2, by omega⟩
    else if h2 : p.1 = 2 * k - 2 then ⟨0, by omega⟩
    else if h3 : p.1 < 4 * k - 3 then ⟨p.1 + 1, by omega⟩
    else if h4 : p.1 = 4 * k - 3 then ⟨1, by omega⟩ else p
  invFun s :=
    if h1 : s.1 = 0 then ⟨2 * k - 2, by omega⟩
    else if h2 : s.1 = 1 then ⟨4 * k - 3, by omega⟩
    else if h3 : s.1 < 2 * k then ⟨s.1 - 2, by omega⟩
    else if h4 : s.1 < 4 * k - 2 then ⟨s.1 - 1, by omega⟩ else s
  left_inv p := by
    dsimp only; ext; by_cases h1 : p.1 < 2 * k - 2
    · rw [dite_eq_left_of_eq_true (eq_true h1),
        dite_eq_right_of_eq_false (eq_false (by dsimp only [Fin.val_mk]; omega)),
        dite_eq_right_of_eq_false (eq_false (by dsimp only [Fin.val_mk]; omega)),
        dite_eq_left_of_eq_true (eq_true (by dsimp only [Fin.val_mk]; omega))]
      dsimp only [Fin.val_mk]; omega
    · rw [dite_eq_right_of_eq_false (eq_false h1)]; by_cases h2 : p.1 = 2 * k - 2
      · rw [dite_eq_left_of_eq_true (eq_true h2),
          dite_eq_left_of_eq_true (eq_true rfl)]; dsimp only [Fin.val_mk]; omega
      · rw [dite_eq_right_of_eq_false (eq_false h2)]; by_cases h3 : p.1 < 4 * k - 3
        · rw [dite_eq_left_of_eq_true (eq_true h3),
            dite_eq_right_of_eq_false (eq_false (by dsimp only [Fin.val_mk]; omega)),
            dite_eq_right_of_eq_false (eq_false (by dsimp only [Fin.val_mk]; omega)),
            dite_eq_right_of_eq_false (eq_false (by dsimp only [Fin.val_mk]; omega)),
            dite_eq_left_of_eq_true (eq_true (by dsimp only [Fin.val_mk]; omega))]
          dsimp only [Fin.val_mk]; omega
        · rw [dite_eq_right_of_eq_false (eq_false h3)]; by_cases h4 : p.1 = 4 * k - 3
          · rw [dite_eq_left_of_eq_true (eq_true h4),
              dite_eq_right_of_eq_false (eq_false (by dsimp only [Fin.val_mk]; omega)),
              dite_eq_left_of_eq_true (eq_true rfl)]; dsimp only [Fin.val_mk]; omega
          · rw [dite_eq_right_of_eq_false (eq_false h4),
              dite_eq_right_of_eq_false (eq_false (by omega)),
              dite_eq_right_of_eq_false (eq_false (by omega)),
              dite_eq_right_of_eq_false (eq_false (by omega)),
              dite_eq_right_of_eq_false (eq_false (by omega))]
  right_inv s := by
    dsimp only; ext; by_cases h1 : s.1 = 0
    · rw [dite_eq_left_of_eq_true (eq_true h1),
        dite_eq_right_of_eq_false (eq_false (by dsimp only [Fin.val_mk]; omega)),
        dite_eq_left_of_eq_true (eq_true rfl)]; dsimp only [Fin.val_mk]; omega
    · rw [dite_eq_right_of_eq_false (eq_false h1)]; by_cases h2 : s.1 = 1
      · rw [dite_eq_left_of_eq_true (eq_true h2),
          dite_eq_right_of_eq_false (eq_false (by dsimp only [Fin.val_mk]; omega)),
          dite_eq_right_of_eq_false (eq_false (by dsimp only [Fin.val_mk]; omega)),
          dite_eq_right_of_eq_false (eq_false (by dsimp only [Fin.val_mk]; omega)),
          dite_eq_left_of_eq_true (eq_true rfl)]; dsimp only [Fin.val_mk]; omega
      · rw [dite_eq_right_of_eq_false (eq_false h2)]; by_cases h3 : s.1 < 2 * k
        · rw [dite_eq_left_of_eq_true (eq_true h3),
            dite_eq_left_of_eq_true (eq_true (by dsimp only [Fin.val_mk]; omega))]
          dsimp only [Fin.val_mk]; omega
        · rw [dite_eq_right_of_eq_false (eq_false h3)]; by_cases h4 : s.1 < 4 * k - 2
          · rw [dite_eq_left_of_eq_true (eq_true h4),
              dite_eq_right_of_eq_false (eq_false (by dsimp only [Fin.val_mk]; omega)),
              dite_eq_right_of_eq_false (eq_false (by dsimp only [Fin.val_mk]; omega)),
              dite_eq_left_of_eq_true (eq_true (by dsimp only [Fin.val_mk]; omega))]
            dsimp only [Fin.val_mk]; omega
          · rw [dite_eq_right_of_eq_false (eq_false h4),
              dite_eq_right_of_eq_false (eq_false (by omega)),
              dite_eq_right_of_eq_false (eq_false (by omega)),
              dite_eq_right_of_eq_false (eq_false (by omega)),
              dite_eq_right_of_eq_false (eq_false (by omega))]

private theorem parkingOutcome_evenTriplePerm {k : ℕ} (hk : 1 ≤ k) :
    parkingOutcome (evenTriplePerm hk).isParkingFunction_toParking = evenTripleOutcome k hk := by
  rw [parkingOutcome_eq_iff]
  refine ⟨fun p ↦ ?_, fun p s hps hsp ↦ ?_⟩
  · change (evenTripleFun k hk p).1 ≤ (evenTripleOutcome k hk p).1
    dsimp only [evenTripleFun, evenTripleOutcome, Equiv.coe_fn_mk]; split_ifs <;> simp <;> omega
  · change (evenTripleFun k hk p).1 ≤ s.1 at hps; change s.1 < (evenTripleOutcome k hk p).1 at hsp
    change ((evenTripleOutcome k hk).symm s).1 < p.1
    dsimp only [evenTripleFun, evenTripleOutcome, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      at hps hsp ⊢
    split_ifs at hps hsp ⊢ <;> simp at hps hsp ⊢ <;> omega

private theorem luckySet_evenTriplePerm {k : ℕ} (hk : 1 ≤ k) :
    luckySet (evenTriplePerm hk) =
      {⟨0, by omega⟩, ⟨2 * k - 2, by omega⟩, ⟨2 * (2 * k) - 3, by omega⟩} := by
  ext p; rw [mem_luckySet_iff_parkingOutcome_eq, parkingOutcome_evenTriplePerm]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
    StirlingPermutation.toParking_apply, Fin.val_castLE]
  change (evenTripleOutcome k hk p).1 = (evenTripleFun k hk p).1 ↔
    p.1 = 0 ∨ p.1 = 2 * k - 2 ∨ p.1 = 2 * (2 * k) - 3
  dsimp only [evenTripleOutcome, evenTripleFun, Equiv.coe_fn_mk]; split_ifs <;> simp <;> omega

private theorem parkingOutcome_eq_of_busy_below {n : ℕ} (w : StirlingPermutation n)
    {m tgt : Fin (2 * n)} (ha : (w m).1 ≤ tgt.1)
    (hb : ∀ k : Fin (2 * n), w.toParking m ≤ k → k < tgt →
      ∃ j < m, parkingOutcome w.isParkingFunction_toParking j = k)
    (hc : ∀ j < m, parkingOutcome w.isParkingFunction_toParking j ≠ tgt) :
    parkingOutcome w.isParkingFunction_toParking m = tgt := by
  refine le_antisymm ((isLeast_parkingOutcome w.isParkingFunction_toParking m).2
    ⟨Fin.le_def.mpr (by simp [StirlingPermutation.toParking_apply, ha]), hc⟩) ?_
  by_contra hlt
  obtain ⟨j, hjm, hj⟩ := hb _ (le_parkingOutcome w.isParkingFunction_toParking m) (not_le.mp hlt)
  exact hjm.ne ((parkingOutcome w.isParkingFunction_toParking).injective hj)

private theorem isAdmissible_triple_even_of_four_le {n : ℕ} (hn : 4 ≤ n)
    (hadm : IsAdmissible n
      ({⟨0, by omega⟩, ⟨n - 2, by omega⟩, ⟨2 * n - 3, by omega⟩} : Finset (Fin (2 * n)))) :
    Even n := by
  rcases hadm with ⟨w, hw⟩
  let p₁ : Fin (2 * n) := ⟨n - 2, by omega⟩; let p₂ : Fin (2 * n) := ⟨2 * n - 3, by omega⟩
  have hp₁v : p₁.1 = n - 2 := rfl; have hp₂v : p₂.1 = 2 * n - 3 := rfl
  let q := w.firstPos ⟨0, by omega⟩
  have hq_mem : q ∈ luckySet w := firstPos_zero_mem_luckySet (by omega) w
  have hq_even : Even q.1 := even_firstPos_of_forall_lt_gt w ⟨0, by omega⟩ fun i hi ↦ by
    by_contra hle; have hle' : (w i).1 ≤ (w (w.firstPos ⟨0, by omega⟩)).1 := not_lt.mp hle
    rw [w.apply_firstPos] at hle'
    exact not_lt_of_ge (w.firstPos_le_of_eq (Fin.ext (Nat.eq_zero_of_le_zero hle'))) hi
  rw [hw, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq_mem
  rcases hq_mem with hq0 | hq1 | hq2
  · exfalso
    have hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩ := by rw [← hq0, w.apply_firstPos]
    have hp₁ : p₁ ∈ luckySet w := by rw [hw]; simp [p₁]
    have hp₂ : p₂ ∈ luckySet w := by rw [hw]; simp [p₂]
    have hmin₁ : ∀ a : Fin (2 * n), 0 < a.1 → a < p₁ → a ∉ luckySet w := fun a ha0 hap₁ ha ↦ by
      rw [hw, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with ha' | ha' | ha' <;> have hval := congrArg Fin.val ha' <;>
        change a.1 < n - 2 at hap₁ <;> dsimp only [Fin.val_mk] at hval <;> omega
    have hlt_p₁ : ∀ j : Fin (2 * n), j < p₁ →
        (parkingOutcome w.isParkingFunction_toParking j).1 = j.1 := fun j hj ↦ by
      have hp := parkingOutcome_lt_secondLucky w p₁ hmin₁ hj; rw [hw0] at hp; simpa using hp
    have hp₁_park : (parkingOutcome w.isParkingFunction_toParking p₁).1 = (w p₁).1 := by
      have hval := congrArg Fin.val ((mem_luckySet_iff_parkingOutcome_eq w p₁).mp hp₁)
      rwa [StirlingPermutation.toParking_apply, Fin.val_castLE] at hval
    have hwx₁_ge : n - 2 ≤ (w p₁).1 :=
      hp₁v ▸ secondLucky_le_apply_of_apply_zero (by omega) w p₁ hp₁ hmin₁ hw0
    have hwx₁_lt : (w p₁).1 < n := (w p₁).isLt
    let y : Fin (2 * n) := ⟨n - 1, by omega⟩; have hyv : y.1 = n - 1 := rfl
    have hy_not : y ∉ luckySet w := fun hy ↦ by
      rw [hw, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy' | hy' | hy' <;> have hval := congrArg Fin.val hy' <;>
        dsimp only [Fin.val_mk] at hval <;> omega
    have hlt_y_ne : ∀ j < y, ∀ t : ℕ, (w p₁).1 ≠ t → t ≥ n - 2 →
        (parkingOutcome w.isParkingFunction_toParking j).1 ≠ t := fun j hj t hwt htn hjt ↦ by
      rcases Nat.lt_or_eq_of_le (by change j.1 < n - 1 at hj; omega : j.1 ≤ n - 2) with hj1 | hj2
      · have := hlt_p₁ j (by change j.1 < n - 2; omega); omega
      · have hjp : j = p₁ := Fin.ext hj2; rw [hjp, hp₁_park] at hjt; exact hwt hjt
    have h_pair : ∃ t₁ < p₂, (parkingOutcome w.isParkingFunction_toParking t₁).1 = n - 2 ∧
        ∃ t₂ < p₂, (parkingOutcome w.isParkingFunction_toParking t₂).1 = n - 1 := by
      rcases Nat.eq_or_lt_of_le hwx₁_ge with hw₁_eq | hw₁_gt
      · have hwy_ne : (w y).1 ≠ n - 1 := fun heq ↦ hy_not ((mem_luckySet_iff_forall_lt_ne w y).mpr
            fun j hj h ↦ hlt_y_ne j hj (n - 1) (by omega) (by omega)
              (by simpa [StirlingPermutation.toParking_apply, heq] using congrArg Fin.val h))
        have hy_park : parkingOutcome w.isParkingFunction_toParking y = ⟨n - 1, by omega⟩ := by
          have := (w y).isLt
          refine parkingOutcome_eq_of_busy_below w (by dsimp only [Fin.val_mk]; omega)
            (fun k _ hk ↦ ?_) (fun j hj h ↦ hlt_y_ne j hj (n - 1) (by omega) (by omega)
              (by simpa using congrArg Fin.val h))
          change k.1 < n - 1 at hk
          rcases Nat.lt_or_eq_of_le (by omega : k.1 ≤ n - 2) with hk1 | hk2
          · exact ⟨⟨k.1, by omega⟩, by change k.1 < n - 1; omega,
              Fin.ext (hlt_p₁ ⟨k.1, by omega⟩ (by change k.1 < n - 2; omega))⟩
          · exact ⟨p₁, by change n - 2 < n - 1; omega,
              Fin.ext (hp₁_park.trans (hw₁_eq.symm.trans hk2.symm))⟩
        exact ⟨p₁, by omega, hp₁_park.trans hw₁_eq.symm, y, by omega, congrArg Fin.val hy_park⟩
      · have hw₁_eq : (w p₁).1 = n - 1 := by omega
        have hwy_ne : (w y).1 ≠ n - 2 := fun heq ↦ hy_not ((mem_luckySet_iff_forall_lt_ne w y).mpr
            fun j hj h ↦ hlt_y_ne j hj (n - 2) (by omega) le_rfl
              (by simpa [StirlingPermutation.toParking_apply, heq] using congrArg Fin.val h))
        rcases Nat.lt_or_eq_of_le (by have := (w y).isLt; omega : (w y).1 ≤ n - 1) with
            hwy_le | hwy_eq
        · have hy_park : parkingOutcome w.isParkingFunction_toParking y = ⟨n - 2, by omega⟩ :=
            parkingOutcome_eq_of_busy_below w (by dsimp only [Fin.val_mk]; omega)
              (fun k _ hk ↦ ⟨⟨k.1, by omega⟩, by change k.1 < n - 1; omega,
                Fin.ext (hlt_p₁ ⟨k.1, by omega⟩ (by change k.1 < n - 2; omega))⟩)
              (fun j hj h ↦ hlt_y_ne j hj (n - 2) (by omega) le_rfl
                (by simpa using congrArg Fin.val h))
          exact ⟨y, by omega, congrArg Fin.val hy_park, p₁, by omega, hp₁_park.trans hw₁_eq⟩
        · have hy_park : parkingOutcome w.isParkingFunction_toParking y = ⟨n, by omega⟩ := by
            refine parkingOutcome_eq_of_busy_below w (by dsimp only [Fin.val_mk]; omega)
              (fun k hwk hk ↦ ?_) (fun j hj h ↦ hlt_y_ne j hj n (by omega) (by omega)
                (by simpa using congrArg Fin.val h))
            have hwk' : n - 1 ≤ k.1 := by
              have hval : (w.toParking y).1 ≤ k.1 := hwk
              rwa [StirlingPermutation.toParking_apply, Fin.val_castLE, hwy_eq] at hval
            have hk_eq : k.1 = n - 1 := by change k.1 < n at hk; omega
            exact ⟨p₁, by change n - 2 < n - 1; omega,
              Fin.ext (hp₁_park.trans (hw₁_eq.trans hk_eq.symm))⟩
          let z : Fin (2 * n) := ⟨n, by omega⟩; have hzv : z.1 = n := rfl
          have hz_not : z ∉ luckySet w := fun hz ↦ by
            rw [hw, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz' | hz' | hz' <;> have hval := congrArg Fin.val hz' <;>
              dsimp only [Fin.val_mk] at hval <;> omega
          have hlt_z_ne : ∀ j < z, (parkingOutcome w.isParkingFunction_toParking j).1 ≠ n - 2 :=
            fun j hj hjt ↦ by
              rcases Nat.lt_or_eq_of_le (by change j.1 < n at hj; omega : j.1 ≤ n - 1) with
                  hj1 | hj2
              · exact hlt_y_ne j (by change j.1 < n - 1; omega) (n - 2) (by omega) le_rfl hjt
              · have hjy : j = y := Fin.ext hj2
                rw [hjy, hy_park] at hjt; dsimp only [Fin.val_mk] at hjt; omega
          have hwz_ne1 : (w z).1 ≠ n - 1 := fun heq ↦ by
            have hcard : ({p₁, y, z} : Finset (Fin (2 * n))).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair]
              · simp [Fin.ext_iff, y, z]; omega
              · simp [Fin.ext_iff, p₁, y, z]; omega
            have hsub : {p₁, y, z} ⊆
                Finset.univ.filter fun a : Fin (2 * n) ↦ w a = ⟨n - 1, by omega⟩ :=
              fun a ha ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
                rcases ha with rfl | rfl | rfl
                · exact hw₁_eq
                · exact hwy_eq
                · exact heq
            have := (Finset.card_le_card hsub).trans_eq (w.count_eq_two ⟨n - 1, by omega⟩); omega
          have hwz_ne2 : (w z).1 ≠ n - 2 := fun heq ↦ hz_not
              ((mem_luckySet_iff_forall_lt_ne w z).mpr fun j hj h ↦ hlt_z_ne j hj
                (by simpa [StirlingPermutation.toParking_apply, heq] using congrArg Fin.val h))
          have hwz_le : (w z).1 ≤ n - 3 := by have := (w z).isLt; omega
          have hz_park : parkingOutcome w.isParkingFunction_toParking z = ⟨n - 2, by omega⟩ :=
            parkingOutcome_eq_of_busy_below w (by dsimp only [Fin.val_mk]; omega)
              (fun k _ hk ↦ ⟨⟨k.1, by omega⟩, by change k.1 < n; omega,
                Fin.ext (hlt_p₁ ⟨k.1, by omega⟩ (by change k.1 < n - 2; omega))⟩)
              (fun j hj h ↦ hlt_z_ne j hj (by simpa using congrArg Fin.val h))
          exact ⟨z, by dsimp only [z, p₂]; omega, congrArg Fin.val hz_park,
            p₁, by dsimp only [p₁, p₂]; omega, hp₁_park.trans hw₁_eq⟩
    obtain ⟨t₁, ht₁, h1, t₂, ht₂, h2⟩ := h_pair
    have h_all : ∃ t < p₂, (parkingOutcome w.isParkingFunction_toParking t).1 = (w p₂).1 := by
      have hw₂ := (w p₂).isLt
      rcases Nat.lt_or_ge (w p₂).1 (n - 2) with hs | hs
      · exact ⟨⟨(w p₂).1, by omega⟩, by rw [Fin.lt_def]; dsimp only [Fin.val_mk]; omega,
          hlt_p₁ ⟨(w p₂).1, by omega⟩ (by rw [Fin.lt_def]; dsimp only [Fin.val_mk]; omega)⟩
      · rcases Nat.eq_or_lt_of_le hs with hs' | hs'
        · exact ⟨t₁, ht₁, h1.trans hs'⟩
        · exact ⟨t₂, ht₂, h2.trans (by omega)⟩
    obtain ⟨j, hjp₂, hj⟩ := h_all
    exact (mem_luckySet_iff_forall_lt_ne w p₂).mp hp₂ j hjp₂
      (Fin.ext (hj.trans (by simp [StirlingPermutation.toParking_apply])))
  · rw [hq1] at hq_even; change Even (n - 2) at hq_even
    rcases hq_even with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  · exfalso; rw [hq2] at hq_even; change Even (2 * n - 3) at hq_even
    rcases hq_even with ⟨k, hk⟩; omega

/-- **Three-element admissible family (`4 ≤ n`, sharp parity characterization)**:
for `4 ≤ n`, the set `{0, n - 2, 2 * n - 3}` (one-based `{1, n - 1, 2n - 2}`) is `n`-admissible
if and only if `n` is even. -/
theorem isAdmissible_triple_iff {n : ℕ} (hn : 4 ≤ n) :
    IsAdmissible n
        ({⟨0, by omega⟩, ⟨n - 2, by omega⟩, ⟨2 * n - 3, by omega⟩} : Finset (Fin (2 * n))) ↔
      Even n := by
  refine ⟨isAdmissible_triple_even_of_four_le hn, fun hev ↦ ?_⟩
  rcases hev with ⟨k, hk⟩
  have hk1 : 1 ≤ k := by omega
  have heq : n = 2 * k := by omega
  subst heq
  exact ⟨evenTriplePerm hk1, by rw [luckySet_evenTriplePerm hk1]⟩

/-- **Complete three-element admissible family (`2 ≤ n`, sharp repair across all orders)**:
for `2 ≤ n`, `{0, n - 2, 2 * n - 3}` (one-based `{1, n - 1, 2n - 2}`) is `n`-admissible if
and only if `Even n ∨ n = 3`. -/
theorem isAdmissible_triple_iff_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    IsAdmissible n
        ({⟨0, by omega⟩, ⟨n - 2, by omega⟩, ⟨2 * n - 3, by omega⟩} : Finset (Fin (2 * n))) ↔
      Even n ∨ n = 3 := by
  rcases Nat.lt_or_ge n 4 with hlt | hge
  · have hn3 : n = 2 ∨ n = 3 := by omega
    rcases hn3 with rfl | rfl
    · simp only [even_two, true_or, iff_true]
      refine ⟨evenTriplePerm (k := 1) le_rfl, ?_⟩
      rw [luckySet_evenTriplePerm (k := 1) le_rfl]
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ isAdmissible_three_counterexample.1⟩
  · rw [isAdmissible_triple_iff hge]
    exact ⟨Or.inl, fun h ↦ h.elim id (fun h3 ↦ by omega)⟩

end ThreeLucky

end Papers.arxiv_2403_03280
