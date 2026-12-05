module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khalid Imam Rahmani, "Rahmani
   Sort: A Novel Variant of Insertion Sort Algorithm with O(nlogn) Complexity",
   arXiv:2402.19107, https://arxiv.org/abs/2402.19107. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2402_19107.InsertionSort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average-Case Analysis and Refutations for `arXiv:2402.19107`

This module formalizes exact uniform-permutation expectations over `Equiv.Perm (Fin n)` for
`RAHMANI-SORT` (Section 4.3 Table 3, Section 4.4.3, `paper.md:332-348, 373-381`) and classical
`INSERTION-SORT` (Section 4.2.3, `paper.md:320-324`).

## Main results

* `averageRahmaniShifts_eq` and `averageInsertionShifts_eq`: both `RAHMANI-SORT` and classical
  `INSERTION-SORT` execute exactly `n(n - 1)/4` shifts in expectation over `Equiv.Perm (Fin n)`.
* `averageInsertionCost_isTheta_sq`: classical `INSERTION-SORT` has `Θ(n²)` average-case time
  (Section 4.2.3, `paper.md:324`).
* `averageRahmaniCost_isTheta_sq` and `not_isBigO_nlogn_averageRahmaniCost`: `RAHMANI-SORT`
  has `Θ(n²)` average-case time (confirming `paper.md:377`) and does NOT run in `O(n log n)`
  average time (refuting the title and Section 6, `paper.md:2, 433`).
* `averageRahmaniUnitInsertCost_isBigO_nlogn`: under the `Tᵢ' = 1` unit-insertion counterfactual
  (`paper.md:379-381`), the average-case cost is `O(n log n)`.
* `averageRahmaniCost_eventually_lt_revInput`: formal disproof of Section 4.4.3 (`paper.md:377`)
  claiming that the average case is slower than the reverse-sorted worst case.
* `rahmaniSortTime_contBranch_eq_recordMaxCount`,
  `rahmaniSortTime_setFirst_eq_recordMinCount`, `averageContBranch_eq_harmonic_sub_one`,
  `averageSetFirst_eq_averageContBranch`, `averageContBranch_four`,
  `averageContBranch_ne_third`, `averageSetFirst_ne_third`, and `averageCheckStart_lt_pred`:
  exact harmonic-number expectations `Hₙ - 1` for lines 3 and 6 of Table 3, formally refuting
  the equal-probability `(n - 1)/3` assumption and `checkStart = n - 1` entry in Table 3 and
  Section 4.4.3 (`paper.md:337-340, 375`) for every `n ≥ 2`.
-/

public section

namespace Papers.arxiv_2402_19107

open Cslib.Algorithms.Lean Filter Asymptotics Finset

/-! ### Uniform-Permutation Average-Case Definitions -/

/-- Uniform average number of shift writes of `RAHMANI-SORT` over `Equiv.Perm (Fin n)`. -/
noncomputable def averageRahmaniShifts (n : ℕ) : ℝ :=
  (∑ π : Equiv.Perm (Fin n), ((rahmaniSortTime (permList π)).time.shiftWrite : ℝ)) /
    (Nat.factorial n : ℝ)

/-- Uniform average weighted total sequential RAM cost of `RAHMANI-SORT` over
`Equiv.Perm (Fin n)`. -/
noncomputable def averageRahmaniCost (w : RahmaniWeights) (n : ℕ) : ℝ :=
  (∑ π : Equiv.Perm (Fin n), ((rahmaniSortTime (permList π)).time.totalCost w : ℝ)) /
    (Nat.factorial n : ℝ)

/-- Uniform average unit-insertion (`Tᵢ' = 1`) cost of `RAHMANI-SORT` over
`Equiv.Perm (Fin n)`. -/
noncomputable def averageRahmaniUnitInsertCost (w : RahmaniWeights) (n : ℕ) : ℝ :=
  (∑ π : Equiv.Perm (Fin n), ((rahmaniSortTime (permList π)).time.unitInsertCost w : ℝ)) /
    (Nat.factorial n : ℝ)

/-- Uniform average execution count of line 3 (`continue`) of `RAHMANI-SORT` over
`Equiv.Perm (Fin n)`. -/
noncomputable def averageContBranch (n : ℕ) : ℝ :=
  (∑ π : Equiv.Perm (Fin n), ((rahmaniSortTime (permList π)).time.contBranch : ℝ)) /
    (Nat.factorial n : ℝ)

/-- Uniform average execution count of line 6 (`j ← 1`) of `RAHMANI-SORT` over
`Equiv.Perm (Fin n)`. -/
noncomputable def averageSetFirst (n : ℕ) : ℝ :=
  (∑ π : Equiv.Perm (Fin n), ((rahmaniSortTime (permList π)).time.setFirst : ℝ)) /
    (Nat.factorial n : ℝ)

/-- Uniform average execution count of line 5 (`if a[i] ≤ a[1]`) of `RAHMANI-SORT` over
`Equiv.Perm (Fin n)`. -/
noncomputable def averageCheckStart (n : ℕ) : ℝ :=
  (∑ π : Equiv.Perm (Fin n), ((rahmaniSortTime (permList π)).time.checkStart : ℝ)) /
    (Nat.factorial n : ℝ)

/-- Uniform average number of shift writes of classical `INSERTION-SORT` over
`Equiv.Perm (Fin n)`. -/
noncomputable def averageInsertionShifts (n : ℕ) : ℝ :=
  (∑ π : Equiv.Perm (Fin n), ((insertionSortTime (permList π)).time.shiftWrite : ℝ)) /
    (Nat.factorial n : ℝ)

/-- Uniform average weighted total sequential RAM cost of classical `INSERTION-SORT` over
`Equiv.Perm (Fin n)`. -/
noncomputable def averageInsertionCost (w : InsertionWeights) (n : ℕ) : ℝ :=
  (∑ π : Equiv.Perm (Fin n), ((insertionSortTime (permList π)).time.totalCost w : ℝ)) /
    (Nat.factorial n : ℝ)

/-! ### Exact Expected Shifts (`n(n - 1)/4`) -/

private def revPermEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun π := Fin.revPerm.trans π
  invFun π := Fin.revPerm.trans π
  left_inv π := by ext i; simp
  right_inv π := by ext i; simp

/-- Twice the sum of `RAHMANI-SORT` shifts over all permutations of `Fin n` equals
`n! * (n * (n - 1) / 2)`. -/
theorem two_mul_sum_rahmaniShifts_perm (n : ℕ) :
    2 * ∑ π : Equiv.Perm (Fin n), (rahmaniSortTime (permList π)).time.shiftWrite =
      Nat.factorial n * (n * (n - 1) / 2) := by
  have hinv : ∀ π : Equiv.Perm (Fin n),
      (rahmaniSortTime (permList π)).time.shiftWrite = inversionCount (permList π) :=
    fun π ↦ rahmaniSortTime_shiftWrite_eq_inversionCount (permList_nodup π)
  simp_rw [hinv]
  have hrev :
      ∑ π : Equiv.Perm (Fin n), inversionCount (permList π) =
        ∑ π : Equiv.Perm (Fin n), inversionCount (permList π).reverse := by
    conv_lhs => rw [← Equiv.sum_comp (revPermEquiv n)]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    simp [revPermEquiv, permList_reverse]
  have hsum :
      2 * ∑ π : Equiv.Perm (Fin n), inversionCount (permList π) =
        ∑ π : Equiv.Perm (Fin n),
          (inversionCount (permList π) + inversionCount (permList π).reverse) := by
    rw [two_mul]
    conv_lhs => rhs; rw [hrev]
    rw [← Finset.sum_add_distrib]
  rw [hsum]
  have hconst : ∀ π : Equiv.Perm (Fin n),
      inversionCount (permList π) + inversionCount (permList π).reverse = n * (n - 1) / 2 := by
    intro π
    simpa [permList_length] using inversionCount_add_reverse (permList_nodup π)
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    smul_eq_mul]

/-- Exact average shift count of `RAHMANI-SORT` over `Equiv.Perm (Fin n)`:
`E[shifts] = n(n - 1)/4` for every `n : ℕ`. -/
theorem averageRahmaniShifts_eq (n : ℕ) :
    averageRahmaniShifts n = (n : ℝ) * ((n : ℝ) - 1) / 4 := by
  unfold averageRahmaniShifts
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hsum_nat := two_mul_sum_rahmaniShifts_perm n
  have hsum_real :
      2 * ∑ π : Equiv.Perm (Fin n), ((rahmaniSortTime (permList π)).time.shiftWrite : ℝ) =
        (Nat.factorial n : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) := by
    have hcast :
        ((2 * ∑ π : Equiv.Perm (Fin n),
          (rahmaniSortTime (permList π)).time.shiftWrite : ℕ) : ℝ) =
        ((Nat.factorial n * (n * (n - 1) / 2) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
    push_cast at hcast
    exact hcast
  have htri : ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    cases n with
    | zero => simp
    | succ k =>
      have heven : 2 ∣ (k + 1) * k := (Nat.even_mul_pred_self (k + 1)).two_dvd
      have hmul : 2 * ((k + 1) * k / 2) = (k + 1) * k := Nat.mul_div_cancel' heven
      have hmulR : (2 : ℝ) * (((k + 1) * k / 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by
        exact_mod_cast hmul
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hmulR ⊢
      linarith
  rw [htri] at hsum_real
  have hne : (Nat.factorial n : ℝ) ≠ 0 := ne_of_gt hfac_pos
  field_simp [hne]
  linarith

/-- Exact average shift count of classical `INSERTION-SORT` over `Equiv.Perm (Fin n)`:
`E[shifts] = n(n - 1)/4` for every `n : ℕ`. -/
theorem averageInsertionShifts_eq (n : ℕ) :
    averageInsertionShifts n = (n : ℝ) * ((n : ℝ) - 1) / 4 := by
  have hEq : averageInsertionShifts n = averageRahmaniShifts n := by
    unfold averageInsertionShifts averageRahmaniShifts
    congr 1
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    exact congrArg Nat.cast
      (rahmaniSortTime_shiftWrite_eq_insertionSortTime_shiftWrite (permList_nodup π)).symm
  rw [hEq, averageRahmaniShifts_eq]

/-! ### Exact Average-Case Cost of Classical `INSERTION-SORT` (Section 4.2.3) -/

/-- Exact average-case weighted running time of classical `INSERTION-SORT` over
`Equiv.Perm (Fin n)` for `n ≥ 1`. -/
theorem averageInsertionCost_eq (w : InsertionWeights) {n : ℕ} (hn : 1 ≤ n) :
    averageInsertionCost w n =
      ((w.c4 : ℝ) + w.c5 + w.c6) * ((n : ℝ) * ((n : ℝ) - 1) / 4) +
        (w.c1 : ℝ) * (n : ℝ) + ((w.c2 : ℝ) + w.c3 + w.c4 + w.c7) * ((n : ℝ) - 1) := by
  have hpt : ∀ π : Equiv.Perm (Fin n),
      ((insertionSortTime (permList π)).time.totalCost w : ℝ) =
        ((w.c4 : ℝ) + w.c5 + w.c6) * ((insertionSortTime (permList π)).time.shiftWrite : ℝ) +
          ((w.c1 : ℝ) * (n : ℝ) + ((w.c2 : ℝ) + w.c3 + w.c4 + w.c7) * ((n : ℝ) - 1)) := by
    intro π
    rw [insertionSortTime_eq_by]
    have hinv := insertionSortByTime_invariants id (a := permList π) (by simpa using hn)
    rcases hinv with ⟨h1, h2, h3, h4, h5, h6, _, _⟩
    simp only [permList_length] at h1 h2 h3 h4 h5 h6
    rw [InsertionStepCounts.totalCost_eq, h1, h2, h3, h4, h5, h6]
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    push_cast
    rw [hsub]
    ring
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hne : (Nat.factorial n : ℝ) ≠ 0 := ne_of_gt hfac_pos
  unfold averageInsertionCost
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [add_div, mul_div_assoc]
  have hs := averageInsertionShifts_eq n
  unfold averageInsertionShifts at hs
  rw [hs]
  field_simp [hne]
  ring

/-- Average-case running time of classical `INSERTION-SORT` is `Θ(n²)` whenever
`C₄ + C₅ + C₆ > 0` (Section 4.2.3, `paper.md:324`). -/
theorem averageInsertionCost_isTheta_sq {w : InsertionWeights}
    (hshift : 0 < w.c4 + w.c5 + w.c6) :
    averageInsertionCost w =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  have hW : (0 : ℝ) < (w.c4 : ℝ) + w.c5 + w.c6 := by exact_mod_cast hshift
  constructor
  · refine IsBigO.of_bound ((w.c1 : ℝ) + w.c2 + w.c3 + 2 * w.c4 + w.c5 + w.c6 + w.c7) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [averageInsertionCost_eq w hn]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnonneg : 0 ≤ ((w.c4 : ℝ) + w.c5 + w.c6) * ((n : ℝ) * ((n : ℝ) - 1) / 4) +
        (w.c1 : ℝ) * (n : ℝ) + ((w.c2 : ℝ) + w.c3 + w.c4 + w.c7) * ((n : ℝ) - 1) := by
      have h1 : 0 ≤ (n : ℝ) - 1 := by linarith
      positivity
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
    have hq1 : (n : ℝ) * ((n : ℝ) - 1) / 4 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hq2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hq3 : (n : ℝ) - 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hm1 : ((w.c4 : ℝ) + w.c5 + w.c6) * ((n : ℝ) * ((n : ℝ) - 1) / 4) ≤
        ((w.c4 : ℝ) + w.c5 + w.c6) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hq1 (by positivity)
    have hm2 : (w.c1 : ℝ) * (n : ℝ) ≤ (w.c1 : ℝ) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hq2 (by positivity)
    have hm3 : ((w.c2 : ℝ) + w.c3 + w.c4 + w.c7) * ((n : ℝ) - 1) ≤
        ((w.c2 : ℝ) + w.c3 + w.c4 + w.c7) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hq3 (by positivity)
    linarith
  · refine IsBigO.of_bound (8 / ((w.c4 : ℝ) + w.c5 + w.c6)) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [averageInsertionCost_eq w (by omega)]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : 0 ≤ (n : ℝ) - 1 := by linarith
    have hnonneg : 0 ≤ ((w.c4 : ℝ) + w.c5 + w.c6) * ((n : ℝ) * ((n : ℝ) - 1) / 4) +
        (w.c1 : ℝ) * (n : ℝ) + ((w.c2 : ℝ) + w.c3 + w.c4 + w.c7) * ((n : ℝ) - 1) := by
      positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnonneg]
    have hq : (n : ℝ) ^ 2 ≤ 8 * ((n : ℝ) * ((n : ℝ) - 1) / 4) := by nlinarith
    have hge : ((w.c4 : ℝ) + w.c5 + w.c6) * ((n : ℝ) * ((n : ℝ) - 1) / 4) ≤
        ((w.c4 : ℝ) + w.c5 + w.c6) * ((n : ℝ) * ((n : ℝ) - 1) / 4) +
          (w.c1 : ℝ) * (n : ℝ) + ((w.c2 : ℝ) + w.c3 + w.c4 + w.c7) * ((n : ℝ) - 1) := by
      linarith [show (0 : ℝ) ≤ (w.c1 : ℝ) * (n : ℝ) +
          ((w.c2 : ℝ) + w.c3 + w.c4 + w.c7) * ((n : ℝ) - 1) by positivity]
    calc (n : ℝ) ^ 2 ≤ 8 * ((n : ℝ) * ((n : ℝ) - 1) / 4) := hq
      _ = (8 / ((w.c4 : ℝ) + w.c5 + w.c6)) *
            (((w.c4 : ℝ) + w.c5 + w.c6) * ((n : ℝ) * ((n : ℝ) - 1) / 4)) := by field_simp
      _ ≤ (8 / ((w.c4 : ℝ) + w.c5 + w.c6)) * _ :=
          mul_le_mul_of_nonneg_left hge (by positivity)

/-! ### Decomposition and Average-Case Complexity of `RAHMANI-SORT` (Section 4.4.3) -/

/-- Exact decomposition of `RAHMANI-SORT` total cost into shifting cost plus unit-insertion
cost for every non-empty list. -/
theorem rahmaniSortByTime_totalCost_eq_shifts_add_unitInsert {α κ : Type*} [LinearOrder κ]
    (key : α → κ) (w : RahmaniWeights) {a : List α} (hn : 1 ≤ a.length) :
    (rahmaniSortByTime key a).time.totalCost w =
      (w.c9 + w.c10 + w.c11) * (rahmaniSortByTime key a).time.shiftWrite +
        (rahmaniSortByTime key a).time.unitInsertCost w := by
  have h := rahmaniSortByTime_invariants key a hn
  rcases h with ⟨_, _, _, _, _, _, _, hwt, hsd, _, _, _⟩
  rw [RahmaniStepCounts.totalCost_eq, RahmaniStepCounts.unitInsertCost_eq, hwt, hsd]
  ring

/-- Pointwise `O(n log n)` upper bound on the unit-insertion cost of `RAHMANI-SORT`. -/
theorem rahmaniSortByTime_unitInsertCost_le {α κ : Type*} [LinearOrder κ]
    (key : α → κ) (w : RahmaniWeights) (a : List α) :
    (rahmaniSortByTime key a).time.unitInsertCost w ≤
      w.c1 + (w.c1 + w.c2 + w.c3 + w.c4 + w.c5 + w.c6 + w.c7 + w.c8 + w.c9 + w.c12) *
        a.length * (Nat.log 2 a.length + 2) := by
  set K := w.c1 + w.c2 + w.c3 + w.c4 + w.c5 + w.c6 + w.c7 + w.c8 + w.c9 + w.c12
  by_cases h0 : a.length = 0
  · rw [rahmaniSortByTime_eq_loop, rahmaniLoopBy_of_ge key a (le_refl 1) (by omega)]
    simp [RahmaniStepCounts.unitInsertCost_eq]
  · have h := rahmaniSortByTime_invariants key a (by omega)
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, _, _, _, h11, _⟩
    set n := a.length
    set B := n * (Nat.log 2 n + 2)
    rw [RahmaniStepCounts.unitInsertCost_eq]
    have hn_le : n ≤ B := Nat.le_mul_of_pos_right n (by omega)
    have hI : (rahmaniSortByTime key a).time.isearchIters ≤ B := by
      have : (n - 1) * (Nat.log 2 n + 1) ≤ B := Nat.mul_le_mul (Nat.sub_le n 1) (by omega)
      omega
    have hm1 : w.c1 * (rahmaniSortByTime key a).time.forTest ≤ w.c1 * B :=
      Nat.mul_le_mul_left _ (by omega)
    have hm2 : w.c2 * (rahmaniSortByTime key a).time.checkEnd ≤ w.c2 * B :=
      Nat.mul_le_mul_left _ (by omega)
    have hm3 : w.c3 * (rahmaniSortByTime key a).time.contBranch ≤ w.c3 * B :=
      Nat.mul_le_mul_left _ (by omega)
    have hm4 : w.c4 * (rahmaniSortByTime key a).time.loadKey ≤ w.c4 * B :=
      Nat.mul_le_mul_left _ (by omega)
    have hm5 : w.c5 * (rahmaniSortByTime key a).time.checkStart ≤ w.c5 * B :=
      Nat.mul_le_mul_left _ (by omega)
    have hm6 : w.c6 * (rahmaniSortByTime key a).time.setFirst ≤ w.c6 * B :=
      Nat.mul_le_mul_left _ (by omega)
    have hm7 : w.c7 * (rahmaniSortByTime key a).time.isearchIters ≤ w.c7 * B :=
      Nat.mul_le_mul_left _ hI
    have hm8 : w.c8 * (rahmaniSortByTime key a).time.initShift ≤ w.c8 * B :=
      Nat.mul_le_mul_left _ (by omega)
    have hm9 : w.c9 * (rahmaniSortByTime key a).time.loadKey ≤ w.c9 * B :=
      Nat.mul_le_mul_left _ (by omega)
    have hm12 : w.c12 * (rahmaniSortByTime key a).time.placeKey ≤ w.c12 * B :=
      Nat.mul_le_mul_left _ (by omega)
    have hK : K * n * (Nat.log 2 n + 2) =
        w.c1 * B + w.c2 * B + w.c3 * B + w.c4 * B + w.c5 * B + w.c6 * B + w.c7 * B +
          w.c8 * B + w.c9 * B + w.c12 * B := by
      dsimp only [K, B]; ring
    linarith [hK, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm12]

/-- Exact average-case decomposition of `RAHMANI-SORT` into expected shift cost
`(C₉ + C₁₀ + C₁₁) · n(n - 1)/4` plus average unit-insertion cost (for `n ≥ 1`). -/
theorem averageRahmaniCost_eq_shifts_add_unitInsert (w : RahmaniWeights) {n : ℕ} (hn : 1 ≤ n) :
    averageRahmaniCost w n =
      ((w.c9 : ℝ) + w.c10 + w.c11) * ((n : ℝ) * ((n : ℝ) - 1) / 4) +
        averageRahmaniUnitInsertCost w n := by
  have hpt : ∀ π : Equiv.Perm (Fin n),
      ((rahmaniSortTime (permList π)).time.totalCost w : ℝ) =
        ((w.c9 : ℝ) + w.c10 + w.c11) * ((rahmaniSortTime (permList π)).time.shiftWrite : ℝ) +
          ((rahmaniSortTime (permList π)).time.unitInsertCost w : ℝ) := by
    intro π
    rw [rahmaniSortTime_eq_by]
    have h := rahmaniSortByTime_totalCost_eq_shifts_add_unitInsert id w (a := permList π)
      (by simpa using hn)
    have hR : (((rahmaniSortByTime id (permList π)).time.totalCost w : ℕ) : ℝ) =
        (((w.c9 + w.c10 + w.c11) * (rahmaniSortByTime id (permList π)).time.shiftWrite +
          (rahmaniSortByTime id (permList π)).time.unitInsertCost w : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hR
    exact hR
  unfold averageRahmaniCost averageRahmaniUnitInsertCost
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_div, mul_div_assoc]
  have hs := averageRahmaniShifts_eq n
  unfold averageRahmaniShifts at hs
  rw [hs]

/-- Pointwise bound on `averageRahmaniUnitInsertCost`: non-negative and bounded by
`C₁ + K · n · (⌊log₂ n⌋ + 2)`. -/
theorem averageRahmaniUnitInsertCost_le (w : RahmaniWeights) (n : ℕ) :
    0 ≤ averageRahmaniUnitInsertCost w n ∧
      averageRahmaniUnitInsertCost w n ≤
        (w.c1 : ℝ) +
          ((w.c1 + w.c2 + w.c3 + w.c4 + w.c5 + w.c6 + w.c7 + w.c8 + w.c9 + w.c12 : ℕ) : ℝ) *
            (n : ℝ) * ((Nat.log 2 n : ℝ) + 2) := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hne : (Nat.factorial n : ℝ) ≠ 0 := ne_of_gt hfac_pos
  unfold averageRahmaniUnitInsertCost
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (le_of_lt hfac_pos)
  · set K := w.c1 + w.c2 + w.c3 + w.c4 + w.c5 + w.c6 + w.c7 + w.c8 + w.c9 + w.c12
    have hle : ∑ π : Equiv.Perm (Fin n),
          ((rahmaniSortTime (permList π)).time.unitInsertCost w : ℝ) ≤
        ∑ _π : Equiv.Perm (Fin n),
          ((w.c1 : ℝ) + (K : ℝ) * (n : ℝ) * ((Nat.log 2 n : ℝ) + 2)) := by
      refine Finset.sum_le_sum fun π _ ↦ ?_
      rw [rahmaniSortTime_eq_by]
      have hnat := rahmaniSortByTime_unitInsertCost_le id w (permList π)
      rw [permList_length] at hnat
      have hR : (((rahmaniSortByTime id (permList π)).time.unitInsertCost w : ℕ) : ℝ) ≤
          ((w.c1 + K * n * (Nat.log 2 n + 2) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hR
      exact hR
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      at hle
    exact (div_le_iff₀ hfac_pos).2 (by linarith)

/-- Under the unit-insertion counterfactual (`Tᵢ' = 1`, `paper.md:379-381`), the average-case
cost of `RAHMANI-SORT` is `O(n log n)`. -/
theorem averageRahmaniUnitInsertCost_isBigO_nlogn (w : RahmaniWeights) :
    averageRahmaniUnitInsertCost w =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log n) := by
  set K := w.c1 + w.c2 + w.c3 + w.c4 + w.c5 + w.c6 + w.c7 + w.c8 + w.c9 + w.c12
  refine IsBigO.of_bound ((w.c1 : ℝ) / Real.log 2 + (K : ℝ) * (3 / Real.log 2)) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le hlog2_pos hlog_ge
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb := averageRahmaniUnitInsertCost_le w n
  rw [Real.norm_of_nonneg hb.1, Real.norm_of_nonneg (by positivity)]
  have hnatlog : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlogp : Real.log ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ Real.log n :=
      Real.log_le_log (by positivity) hpow
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlogp
    exact (le_div_iff₀ hlog2_pos).2 hlogp
  have hlog_two : (Nat.log 2 n : ℝ) + 2 ≤ (3 / Real.log 2) * Real.log n := by
    have h1 : (1 : ℝ) ≤ Real.log n / Real.log 2 := (one_le_div hlog2_pos).2 hlog_ge
    calc (Nat.log 2 n : ℝ) + 2 ≤ Real.log n / Real.log 2 + 2 * (Real.log n / Real.log 2) := by
            linarith
      _ = (3 / Real.log 2) * Real.log n := by ring
  have h1 : (w.c1 : ℝ) ≤ ((w.c1 : ℝ) / Real.log 2) * ((n : ℝ) * Real.log n) := by
    have hdiv : (1 : ℝ) ≤ (n : ℝ) * (Real.log n / Real.log 2) := by
      have h1' : (1 : ℝ) ≤ Real.log n / Real.log 2 := (one_le_div hlog2_pos).2 hlog_ge
      nlinarith
    calc (w.c1 : ℝ) = (w.c1 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (w.c1 : ℝ) * ((n : ℝ) * (Real.log n / Real.log 2)) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = ((w.c1 : ℝ) / Real.log 2) * ((n : ℝ) * Real.log n) := by ring
  have h2 : (K : ℝ) * (n : ℝ) * ((Nat.log 2 n : ℝ) + 2) ≤
      ((K : ℝ) * (3 / Real.log 2)) * ((n : ℝ) * Real.log n) := by
    calc (K : ℝ) * (n : ℝ) * ((Nat.log 2 n : ℝ) + 2)
        ≤ (K : ℝ) * (n : ℝ) * ((3 / Real.log 2) * Real.log n) :=
          mul_le_mul_of_nonneg_left hlog_two (by positivity)
      _ = ((K : ℝ) * (3 / Real.log 2)) * ((n : ℝ) * Real.log n) := by ring
  linarith [hb.2, h1, h2]

/-- Average-case running time of `RAHMANI-SORT` over `Equiv.Perm (Fin n)` is `Θ(n²)` whenever
`C₉ + C₁₀ + C₁₁ > 0` (confirming Section 4.4.3's `Θ(n²)` bound, `paper.md:377`). -/
theorem averageRahmaniCost_isTheta_sq {w : RahmaniWeights} (hw : 0 < w.c9 + w.c10 + w.c11) :
    averageRahmaniCost w =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  have hW : (0 : ℝ) < (w.c9 : ℝ) + w.c10 + w.c11 := by exact_mod_cast hw
  set K := w.c1 + w.c2 + w.c3 + w.c4 + w.c5 + w.c6 + w.c7 + w.c8 + w.c9 + w.c12
  constructor
  · refine IsBigO.of_bound ((w.c9 : ℝ) + w.c10 + w.c11 + w.c1 + 3 * (K : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [averageRahmaniCost_eq_shifts_add_unitInsert w hn]
    have hb := averageRahmaniUnitInsertCost_le w n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnonneg : 0 ≤ ((w.c9 : ℝ) + w.c10 + w.c11) * ((n : ℝ) * ((n : ℝ) - 1) / 4) +
        averageRahmaniUnitInsertCost w n := by
      have : 0 ≤ (n : ℝ) - 1 := by linarith
      linarith [hb.1, show (0 : ℝ) ≤ ((w.c9 : ℝ) + w.c10 + w.c11) *
        ((n : ℝ) * ((n : ℝ) - 1) / 4) by positivity]
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
    have hlog_le : (Nat.log 2 n : ℝ) + 2 ≤ 3 * (n : ℝ) := by
      have hlt : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
      have hltR : (Nat.log 2 n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
      linarith
    have hunit : averageRahmaniUnitInsertCost w n ≤ ((w.c1 : ℝ) + 3 * (K : ℝ)) * (n : ℝ) ^ 2 := by
      have h1 : (w.c1 : ℝ) ≤ (w.c1 : ℝ) * (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        nlinarith [show (0 : ℝ) ≤ (w.c1 : ℝ) by positivity]
      have h2 : (K : ℝ) * (n : ℝ) * ((Nat.log 2 n : ℝ) + 2) ≤ 3 * (K : ℝ) * (n : ℝ) ^ 2 := by
        calc (K : ℝ) * (n : ℝ) * ((Nat.log 2 n : ℝ) + 2)
            ≤ (K : ℝ) * (n : ℝ) * (3 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ = 3 * (K : ℝ) * (n : ℝ) ^ 2 := by ring
      linarith [hb.2]
    have hsh : ((w.c9 : ℝ) + w.c10 + w.c11) * ((n : ℝ) * ((n : ℝ) - 1) / 4) ≤
        ((w.c9 : ℝ) + w.c10 + w.c11) * (n : ℝ) ^ 2 := by
      have : (n : ℝ) * ((n : ℝ) - 1) / 4 ≤ (n : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  · refine IsBigO.of_bound (8 / ((w.c9 : ℝ) + w.c10 + w.c11)) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [averageRahmaniCost_eq_shifts_add_unitInsert w (by omega)]
    have hb := averageRahmaniUnitInsertCost_le w n
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnonneg : 0 ≤ ((w.c9 : ℝ) + w.c10 + w.c11) * ((n : ℝ) * ((n : ℝ) - 1) / 4) +
        averageRahmaniUnitInsertCost w n := by
      have : 0 ≤ (n : ℝ) - 1 := by linarith
      linarith [hb.1, show (0 : ℝ) ≤ ((w.c9 : ℝ) + w.c10 + w.c11) *
        ((n : ℝ) * ((n : ℝ) - 1) / 4) by positivity]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnonneg]
    have hq : (n : ℝ) ^ 2 ≤ 8 * ((n : ℝ) * ((n : ℝ) - 1) / 4) := by nlinarith
    have hge : ((w.c9 : ℝ) + w.c10 + w.c11) * ((n : ℝ) * ((n : ℝ) - 1) / 4) ≤
        ((w.c9 : ℝ) + w.c10 + w.c11) * ((n : ℝ) * ((n : ℝ) - 1) / 4) +
          averageRahmaniUnitInsertCost w n := by linarith [hb.1]
    calc (n : ℝ) ^ 2 ≤ 8 * ((n : ℝ) * ((n : ℝ) - 1) / 4) := hq
      _ = (8 / ((w.c9 : ℝ) + w.c10 + w.c11)) *
            (((w.c9 : ℝ) + w.c10 + w.c11) * ((n : ℝ) * ((n : ℝ) - 1) / 4)) := by field_simp
      _ ≤ (8 / ((w.c9 : ℝ) + w.c10 + w.c11)) * _ :=
          mul_le_mul_of_nonneg_left hge (by positivity)

/-- Disproof of the `O(n log n)` average-case time claim (Title & Section 6,
`paper.md:2, 433`): whenever the shifting loop has positive weight (`C₉ + C₁₀ + C₁₁ > 0`),
the uniform average-case cost of `RAHMANI-SORT` is NOT `O(n log n)`. -/
theorem not_isBigO_nlogn_averageRahmaniCost {w : RahmaniWeights}
    (hw : 0 < w.c9 + w.c10 + w.c11) :
    ¬ averageRahmaniCost w =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log n) := by
  intro hO
  have hsq : (fun n : ℕ ↦ (n : ℝ) ^ 2) =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log n) :=
    (averageRahmaniCost_isTheta_sq hw).symm.isBigO.trans hO
  have hlog : (fun x : ℝ ↦ Real.log x) =o[atTop] (fun x : ℝ ↦ x ^ (1 : ℝ)) :=
    isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)
  have hlogN : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    have hcomp := hlog.comp_tendsto tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, Real.rpow_one] using hcomp
  have hlittle : (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
    have h := (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul_isLittleO hlogN
    simpa [sq] using h
  have hself : (fun n : ℕ ↦ (n : ℝ) ^ 2) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
    hsq.trans_isLittleO hlittle
  rw [Asymptotics.isLittleO_iff] at hself
  have hhalf := hself (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Filter.eventually_atTop] at hhalf
  obtain ⟨N, hN⟩ := hhalf
  have hspec := hN (max N 1) (le_max_left _ _)
  have hpos : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) ^ 2 := by
    have : 1 ≤ max N 1 := le_max_right N 1
    positivity
  rw [Real.norm_of_nonneg (le_of_lt hpos)] at hspec
  linarith

/-! ### Case-2 Refutation of Section 4.4.3 "Average Slower Than Worst" (`paper.md:377`) -/

private theorem linear_plus_mul_log_lt_self (C D : ℕ) :
    ∀ n : ℕ, 2 ^ (2 * (C + 2 * D + 4)) ≤ n → C + D * Nat.log 2 n + 2 ≤ n := by
  intro n hn
  set k₀ := C + 2 * D + 4
  set k := Nat.log 2 n
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hk_ge : 2 * k₀ ≤ k := by
    have hlog := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow (by decide : 1 < 2)] at hlog
  have h2k_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hsplit : k = k₀ + (k - k₀) := by omega
  have hpow_split : 2 ^ k = 2 ^ k₀ * 2 ^ (k - k₀) := by
    conv_lhs => rw [hsplit]
    rw [pow_add]
  have h1 : k₀ ≤ 2 ^ k₀ := le_of_lt Nat.lt_two_pow_self
  have h2 : k - k₀ ≤ 2 ^ (k - k₀) := le_of_lt Nat.lt_two_pow_self
  have hprod : k₀ * (k - k₀) ≤ 2 ^ k := by
    rw [hpow_split]
    exact Nat.mul_le_mul h1 h2
  have hge1 : 1 ≤ k - k₀ := by omega
  have h2half : k ≤ 2 * (k - k₀) := by omega
  have hC : C ≤ C * (k - k₀) := Nat.le_mul_of_pos_right C (by omega)
  have hD : D * k ≤ 2 * D * (k - k₀) := by
    have : D * k ≤ D * (2 * (k - k₀)) := Nat.mul_le_mul_left D h2half
    linarith
  have hdist : k₀ * (k - k₀) = C * (k - k₀) + 2 * D * (k - k₀) + 4 * (k - k₀) := by
    dsimp only [k₀]; ring
  omega

/-- Formal Case-2 disproof of Section 4.4.3 (`paper.md:377`): the claim that `RAHMANI-SORT`
performs slower in the average case than in the reverse-sorted worst case is false for all
sufficiently large `n` under any weights with `C₉ + C₁₀ + C₁₁ > 0` (the average case has
leading quadratic term `(C₉ + C₁₀ + C₁₁)/4 · n²`, strictly half of `revInput n`'s
`(C₉ + C₁₀ + C₁₁)/2 · n²`). -/
theorem averageRahmaniCost_eventually_lt_revInput {w : RahmaniWeights}
    (hw : 0 < w.c9 + w.c10 + w.c11) :
    ∀ᶠ n : ℕ in atTop,
      averageRahmaniCost w n < ((rahmaniSortTime (revInput n)).time.totalCost w : ℝ) := by
  set K := w.c1 + w.c2 + w.c3 + w.c4 + w.c5 + w.c6 + w.c7 + w.c8 + w.c9 + w.c12
  set C := 4 * w.c1 + 8 * K + 1
  set D := 4 * K
  filter_upwards [eventually_ge_atTop (max 2 (2 ^ (2 * (C + 2 * D + 4))))] with n hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnPow : 2 ^ (2 * (C + 2 * D + 4)) ≤ n := le_trans (le_max_right _ _) hn
  have hlin := linear_plus_mul_log_lt_self C D n hnPow
  have hrev_nat := rahmaniSortTime_revInput_totalCost_ge w (n := n) (by omega)
  have hrev_R : (((w.c9 + w.c10 + w.c11) * (n * (n - 1) / 2) : ℕ) : ℝ) ≤
      ((rahmaniSortTime (revInput n)).time.totalCost w : ℝ) := by exact_mod_cast hrev_nat
  have htri : ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have heven : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
    have hmul : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' heven
    have hmulR : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hmul
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hmulR
    linarith
  have hrev_lb :
      ((w.c9 : ℝ) + w.c10 + w.c11) * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤
        ((rahmaniSortTime (revInput n)).time.totalCost w : ℝ) := by
    push_cast at hrev_R
    rw [htri] at hrev_R
    exact hrev_R
  rw [averageRahmaniCost_eq_shifts_add_unitInsert w (by omega)]
  have hunit := (averageRahmaniUnitInsertCost_le w n).2
  have hunit_lt :
      (w.c1 : ℝ) + (K : ℝ) * (n : ℝ) * ((Nat.log 2 n : ℝ) + 2) <
        ((w.c9 : ℝ) + w.c10 + w.c11) * ((n : ℝ) * ((n : ℝ) - 1) / 4) := by
    have hW1 : (1 : ℝ) ≤ (w.c9 : ℝ) + w.c10 + w.c11 := by exact_mod_cast hw
    have h4_nat : 4 * (w.c1 + K * n * (Nat.log 2 n + 2)) < n * (n - 1) := by
      have h1 : C + D * Nat.log 2 n + 1 ≤ n - 1 := by omega
      have h2 : 4 * w.c1 + 4 * K * (Nat.log 2 n + 2) + 1 ≤ n - 1 := by
        dsimp only [C, D] at h1
        have : 4 * K * (Nat.log 2 n + 2) = 8 * K + 4 * K * Nat.log 2 n := by ring
        omega
      have h3 : n * (4 * w.c1 + 4 * K * (Nat.log 2 n + 2) + 1) ≤ n * (n - 1) :=
        Nat.mul_le_mul_left n h2
      have h4 : 4 * w.c1 ≤ n * (4 * w.c1) := Nat.le_mul_of_pos_left _ (by omega)
      have h5 : n * (4 * w.c1 + 4 * K * (Nat.log 2 n + 2) + 1) =
          n * (4 * w.c1) + 4 * (K * n * (Nat.log 2 n + 2)) + n := by ring
      omega
    have h4_R : ((4 * (w.c1 + K * n * (Nat.log 2 n + 2)) : ℕ) : ℝ) <
        ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h4_nat
    push_cast at h4_R
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h4_R
    have hq_pos : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 4 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have : 0 ≤ (n : ℝ) - 1 := by linarith
      positivity
    have hmul : (n : ℝ) * ((n : ℝ) - 1) / 4 ≤
        ((w.c9 : ℝ) + w.c10 + w.c11) * ((n : ℝ) * ((n : ℝ) - 1) / 4) :=
      le_mul_of_one_le_left hq_pos hW1
    linarith
  linarith

/-! ### Exact Harmonic Expectations for Table 3 Lines 3, 5, and 6 -/

/-- Number of strict prefix record maxima at 0-based indices `i ≥ 1` in a list `a`. -/
def recordMaxCount {α : Type*} [LinearOrder α] (a : List α) : ℕ :=
  (Finset.univ.filter fun i : Fin a.length ↦
    1 ≤ i.1 ∧ ∀ m : Fin a.length, m.1 < i.1 → a[m.1] < a[i.1]).card

/-- Number of strict prefix record minima at 0-based indices `i ≥ 1` in a list `a`. -/
def recordMinCount {α : Type*} [LinearOrder α] (a : List α) : ℕ :=
  (Finset.univ.filter fun i : Fin a.length ↦
    1 ≤ i.1 ∧ ∀ m : Fin a.length, m.1 < i.1 → a[i.1] < a[m.1]).card

private def recordMaxFrom {α : Type*} [LinearOrder α] (a : List α) (i₀ : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin a.length ↦
    i₀ ≤ i.1 ∧ ∀ m : Fin a.length, m.1 < i.1 → a[m.1] < a[i.1]).card

private def recordMinFrom {α : Type*} [LinearOrder α] (a : List α) (i₀ : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin a.length ↦
    i₀ ≤ i.1 ∧ ∀ m : Fin a.length, m.1 < i.1 → a[i.1] < a[m.1]).card

private theorem recordMaxFrom_of_ge {α : Type*} [LinearOrder α] (a : List α) {i₀ : ℕ}
    (hge : a.length ≤ i₀) : recordMaxFrom a i₀ = 0 := by
  unfold recordMaxFrom
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ h
  omega

private theorem recordMinFrom_of_ge {α : Type*} [LinearOrder α] (a : List α) {i₀ : ℕ}
    (hge : a.length ≤ i₀) : recordMinFrom a i₀ = 0 := by
  unfold recordMinFrom
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ h
  omega

private theorem recordMaxFrom_step {α : Type*} [LinearOrder α] (a : List α) {i₀ : ℕ}
    (hi : i₀ < a.length) :
    recordMaxFrom a i₀ =
      (if ∀ m : Fin a.length, m.1 < i₀ → a[m.1] < a[i₀] then 1 else 0) +
        recordMaxFrom a (i₀ + 1) := by
  unfold recordMaxFrom
  let P : Fin a.length → Prop := fun i ↦ ∀ m : Fin a.length, m.1 < i.1 → a[m.1] < a[i.1]
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin a.length ↦ i.1 = i₀ ∧ P i)
      (Finset.univ.filter fun i : Fin a.length ↦ i₀ + 1 ≤ i.1 ∧ P i) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    omega
  have hunion :
      (Finset.univ.filter fun i : Fin a.length ↦ i₀ ≤ i.1 ∧ P i) =
        (Finset.univ.filter fun i : Fin a.length ↦ i.1 = i₀ ∧ P i) ∪
          (Finset.univ.filter fun i : Fin a.length ↦ i₀ + 1 ≤ i.1 ∧ P i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hle, hP⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl ⟨rfl, hP⟩
      · exact Or.inr ⟨hlt, hP⟩
    · rintro (⟨rfl, hP⟩ | ⟨hle, hP⟩)
      · exact ⟨le_refl _, hP⟩
      · exact ⟨by omega, hP⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  by_cases hP0 : P ⟨i₀, hi⟩
  · rw [ite_eq_left_iff.2 fun h ↦ absurd hP0 h]
    have hsing :
        (Finset.univ.filter fun i : Fin a.length ↦ i.1 = i₀ ∧ P i) = {⟨i₀, hi⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨heq, _⟩; exact Fin.ext heq
      · rintro rfl; exact ⟨rfl, hP0⟩
    rw [hsing, Finset.card_singleton]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hP0]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ ⟨heq, hPi⟩
    have hi_eq : i = ⟨i₀, hi⟩ := Fin.ext heq
    subst hi_eq
    exact hP0 hPi

private theorem recordMinFrom_step {α : Type*} [LinearOrder α] (a : List α) {i₀ : ℕ}
    (hi : i₀ < a.length) :
    recordMinFrom a i₀ =
      (if ∀ m : Fin a.length, m.1 < i₀ → a[i₀] < a[m.1] then 1 else 0) +
        recordMinFrom a (i₀ + 1) := by
  unfold recordMinFrom
  let P : Fin a.length → Prop := fun i ↦ ∀ m : Fin a.length, m.1 < i.1 → a[i.1] < a[m.1]
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin a.length ↦ i.1 = i₀ ∧ P i)
      (Finset.univ.filter fun i : Fin a.length ↦ i₀ + 1 ≤ i.1 ∧ P i) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    omega
  have hunion :
      (Finset.univ.filter fun i : Fin a.length ↦ i₀ ≤ i.1 ∧ P i) =
        (Finset.univ.filter fun i : Fin a.length ↦ i.1 = i₀ ∧ P i) ∪
          (Finset.univ.filter fun i : Fin a.length ↦ i₀ + 1 ≤ i.1 ∧ P i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hle, hP⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl ⟨rfl, hP⟩
      · exact Or.inr ⟨hlt, hP⟩
    · rintro (⟨rfl, hP⟩ | ⟨hle, hP⟩)
      · exact ⟨le_refl _, hP⟩
      · exact ⟨by omega, hP⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  by_cases hP0 : P ⟨i₀, hi⟩
  · rw [ite_eq_left_iff.2 fun h ↦ absurd hP0 h]
    have hsing :
        (Finset.univ.filter fun i : Fin a.length ↦ i.1 = i₀ ∧ P i) = {⟨i₀, hi⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨heq, _⟩; exact Fin.ext heq
      · rintro rfl; exact ⟨rfl, hP0⟩
    rw [hsing, Finset.card_singleton]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hP0]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ ⟨heq, hPi⟩
    have hi_eq : i = ⟨i₀, hi⟩ := Fin.ext heq
    subst hi_eq
    exact hP0 hPi

private theorem take_perm_of_perm_and_drop_eq {α : Type*} {a b : List α} {k j : ℕ}
    (hp : a.Perm b) (hdrop : a.drop k = b.drop k) (hkj : k ≤ j) :
    (a.take j).Perm (b.take j) := by
  have htake_k : (a.take k).Perm (b.take k) := by
    have h1 : (a.take k ++ a.drop k).Perm (b.take k ++ b.drop k) := by
      simpa [List.take_append_drop] using hp
    rw [hdrop] at h1
    exact (List.perm_append_right_iff (b.drop k)).mp h1
  have ha : a.take j = a.take k ++ (a.drop k).take (j - k) := by
    by_cases hka : k ≤ a.length
    · have h1 : a.take j = (a.take k ++ a.drop k).take j := by rw [List.take_append_drop]
      rw [h1, List.take_append]
      have hlen : (a.take k).length = min k a.length := List.length_take
      rw [List.take_of_length_le (by omega), hlen, min_eq_left hka]
    · simp [List.take_of_length_le (by omega : a.length ≤ j),
        List.take_of_length_le (by omega : a.length ≤ k),
        List.drop_of_length_le (by omega : a.length ≤ k)]
  have hb : b.take j = b.take k ++ (b.drop k).take (j - k) := by
    by_cases hkb : k ≤ b.length
    · have h1 : b.take j = (b.take k ++ b.drop k).take j := by rw [List.take_append_drop]
      rw [h1, List.take_append]
      have hlen : (b.take k).length = min k b.length := List.length_take
      rw [List.take_of_length_le (by omega), hlen, min_eq_left hkb]
    · simp [List.take_of_length_le (by omega : b.length ≤ j),
        List.take_of_length_le (by omega : b.length ≤ k),
        List.drop_of_length_le (by omega : b.length ≤ k)]
  rw [ha, hb, hdrop]
  exact htake_k.append_right _

private theorem getElem_eq_of_drop_eq {α : Type*} {a b : List α} {k j : ℕ}
    (hdrop : a.drop k = b.drop k) (hkj : k ≤ j) (hja : j < a.length) (hjb : j < b.length) :
    a[j]'hja = b[j]'hjb := by
  have h := congrArg (fun l ↦ l[j - k]?) hdrop
  simp only [List.getElem?_drop] at h
  have hadd : k + (j - k) = j := by omega
  rw [hadd, List.getElem?_eq_getElem hja, List.getElem?_eq_getElem hjb] at h
  exact Option.some.inj h

private theorem recordMaxFrom_eq_of_perm_drop {α : Type*} [LinearOrder α] {a b : List α} {k : ℕ}
    (hp : a.Perm b) (hdrop : a.drop k = b.drop k) :
    recordMaxFrom a k = recordMaxFrom b k := by
  have hlen : a.length = b.length := hp.length_eq
  unfold recordMaxFrom
  refine Finset.card_bij (fun i _ ↦ ⟨i.1, hlen ▸ i.2⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨hi.1, fun m hm ↦ ?_⟩
    have hbj : b[i.1]'(hlen ▸ i.2) = a[i.1] :=
      (getElem_eq_of_drop_eq hdrop hi.1 i.2 (hlen ▸ i.2)).symm
    rw [hbj]
    have hmem_b : b[m.1] ∈ b.take i.1 := by
      rw [List.mem_iff_getElem]
      exact ⟨m.1, by simp; omega, by simp⟩
    have hmem_a : b[m.1] ∈ a.take i.1 :=
      (take_perm_of_perm_and_drop_eq hp hdrop hi.1).symm.subset hmem_b
    rw [List.mem_iff_getElem] at hmem_a
    rcases hmem_a with ⟨t, ht, hteq⟩
    simp only [List.length_take] at ht
    rw [List.getElem_take] at hteq
    rw [← hteq]
    exact hi.2 ⟨t, by omega⟩ (by dsimp; omega)
  · intro i₁ _ i₂ _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.1, hlen.symm ▸ j.2⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hj.1, fun m hm ↦ ?_⟩
    have haj : a[j.1]'(hlen.symm ▸ j.2) = b[j.1] :=
      getElem_eq_of_drop_eq hdrop hj.1 (hlen.symm ▸ j.2) j.2
    rw [haj]
    have hmem_a : a[m.1] ∈ a.take j.1 := by
      rw [List.mem_iff_getElem]
      exact ⟨m.1, by simp; omega, by simp⟩
    have hmem_b : a[m.1] ∈ b.take j.1 :=
      (take_perm_of_perm_and_drop_eq hp hdrop hj.1).subset hmem_a
    rw [List.mem_iff_getElem] at hmem_b
    rcases hmem_b with ⟨t, ht, hteq⟩
    simp only [List.length_take] at ht
    rw [List.getElem_take] at hteq
    rw [← hteq]
    exact hj.2 ⟨t, by omega⟩ (by dsimp; omega)

private theorem recordMinFrom_eq_of_perm_drop {α : Type*} [LinearOrder α] {a b : List α} {k : ℕ}
    (hp : a.Perm b) (hdrop : a.drop k = b.drop k) :
    recordMinFrom a k = recordMinFrom b k := by
  have hlen : a.length = b.length := hp.length_eq
  unfold recordMinFrom
  refine Finset.card_bij (fun i _ ↦ ⟨i.1, hlen ▸ i.2⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨hi.1, fun m hm ↦ ?_⟩
    have hbj : b[i.1]'(hlen ▸ i.2) = a[i.1] :=
      (getElem_eq_of_drop_eq hdrop hi.1 i.2 (hlen ▸ i.2)).symm
    rw [hbj]
    have hmem_b : b[m.1] ∈ b.take i.1 := by
      rw [List.mem_iff_getElem]
      exact ⟨m.1, by simp; omega, by simp⟩
    have hmem_a : b[m.1] ∈ a.take i.1 :=
      (take_perm_of_perm_and_drop_eq hp hdrop hi.1).symm.subset hmem_b
    rw [List.mem_iff_getElem] at hmem_a
    rcases hmem_a with ⟨t, ht, hteq⟩
    simp only [List.length_take] at ht
    rw [List.getElem_take] at hteq
    rw [← hteq]
    exact hi.2 ⟨t, by omega⟩ (by dsimp; omega)
  · intro i₁ _ i₂ _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.1, hlen.symm ▸ j.2⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hj.1, fun m hm ↦ ?_⟩
    have haj : a[j.1]'(hlen.symm ▸ j.2) = b[j.1] :=
      getElem_eq_of_drop_eq hdrop hj.1 (hlen.symm ▸ j.2) j.2
    rw [haj]
    have hmem_a : a[m.1] ∈ a.take j.1 := by
      rw [List.mem_iff_getElem]
      exact ⟨m.1, by simp; omega, by simp⟩
    have hmem_b : a[m.1] ∈ b.take j.1 :=
      (take_perm_of_perm_and_drop_eq hp hdrop hj.1).subset hmem_a
    rw [List.mem_iff_getElem] at hmem_b
    rcases hmem_b with ⟨t, ht, hteq⟩
    simp only [List.length_take] at ht
    rw [List.getElem_take] at hteq
    rw [← hteq]
    exact hj.2 ⟨t, by omega⟩ (by dsimp; omega)

private theorem rahmaniLoopBy_contBranch_setFirst {α : Type*} [LinearOrder α] (a : List α)
    {i₀ : ℕ} (h1 : 1 ≤ i₀) (hnd : a.Nodup) (hpref : (a.take i₀).Pairwise (· ≤ ·)) :
    (rahmaniLoopBy id a i₀ h1).time.contBranch = recordMaxFrom a i₀ ∧
      (rahmaniLoopBy id a i₀ h1).time.setFirst = recordMinFrom a i₀ := by
  suffices h : ∀ d, a.length - i₀ = d →
      (rahmaniLoopBy id a i₀ h1).time.contBranch = recordMaxFrom a i₀ ∧
        (rahmaniLoopBy id a i₀ h1).time.setFirst = recordMinFrom a i₀ from h _ rfl
  intro d
  induction d generalizing a i₀ with
  | zero =>
    intro hd
    rw [rahmaniLoopBy_of_ge id a h1 (by omega), recordMaxFrom_of_ge a (by omega),
      recordMinFrom_of_ge a (by omega)]
    simp
  | succ d ih =>
    intro hd
    have hi : i₀ < a.length := by omega
    rw [rahmaniLoopBy_of_lt id a h1 hi]
    have hspec := rahmaniStepBy_spec id a h1 hi hpref
    set a' := (rahmaniStepBy id a i₀ h1 hi).ret
    have hnd' : a'.Nodup := (hspec.1.nodup_iff).2 hnd
    have hlen' : a'.length = a.length := hspec.1.length_eq
    have hrec := ih a' (by omega) hnd' hspec.2.1 (by omega)
    have hmax_eq : recordMaxFrom a' (i₀ + 1) = recordMaxFrom a (i₀ + 1) :=
      recordMaxFrom_eq_of_perm_drop hspec.1 hspec.2.2
    have hmin_eq : recordMinFrom a' (i₀ + 1) = recordMinFrom a (i₀ + 1) :=
      recordMinFrom_eq_of_perm_drop hspec.1 hspec.2.2
    have hpref_mono : ∀ (p q : ℕ), (hp : p < i₀) → (hq : q < i₀) → p ≤ q →
        a[p]'(by omega) ≤ a[q]'(by omega) := by
      intro p q hp hq hpq
      rcases eq_or_lt_of_le hpq with rfl | hlt
      · exact le_refl _
      · have hpw := List.pairwise_iff_getElem.mp hpref p q (by simp; omega) (by simp; omega) hlt
        simpa only [List.getElem_take] using hpw
    have hne_prev : ∀ (m : ℕ) (hm : m < i₀), a[m]'(by omega) ≠ a[i₀] := by
      intro m hm heq
      have hidx := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨m, by omega⟩)
        (a₂ := ⟨i₀, hi⟩) heq
      have : m = i₀ := congrArg Fin.val hidx
      omega
    rw [recordMaxFrom_step a hi, recordMinFrom_step a hi]
    simp only [TimeM.time_bind, TimeM.time_tick, RahmaniStepCounts.add_contBranch,
      RahmaniStepCounts.add_setFirst]
    have hrec1 : (rahmaniLoopBy id (rahmaniStepBy id a i₀ h1 hi).ret (i₀ + 1)
        (by omega)).time.contBranch = recordMaxFrom a (i₀ + 1) := by
      simpa only [a', hmax_eq] using hrec.1
    have hrec2 : (rahmaniLoopBy id (rahmaniStepBy id a i₀ h1 hi).ret (i₀ + 1)
        (by omega)).time.setFirst = recordMinFrom a (i₀ + 1) := by
      simpa only [a', hmin_eq] using hrec.2
    rw [hrec1, hrec2]
    by_cases hle : a[i₀ - 1] ≤ a[i₀]
    · have hst : (rahmaniStepBy id a i₀ h1 hi).time.contBranch = 1 ∧
          (rahmaniStepBy id a i₀ h1 hi).time.setFirst = 0 := by
        rw [rahmaniStepBy_of_le id a h1 hi hle]
        simp
      have hmax : ∀ m : Fin a.length, m.1 < i₀ → a[m.1] < a[i₀] := by
        intro m hm
        exact lt_of_le_of_ne ((hpref_mono m.1 (i₀ - 1) hm (by omega) (by omega)).trans hle)
          (hne_prev m.1 hm)
      have hnmin : ¬ ∀ m : Fin a.length, m.1 < i₀ → a[i₀] < a[m.1] := by
        intro hmin
        have hlt := hmin ⟨i₀ - 1, by omega⟩ (by dsimp; omega)
        exact not_lt_of_ge hle hlt
      rw [hst.1, hst.2, ite_eq_left_iff.2 fun h ↦ absurd hmax h,
        ite_eq_right_iff.2 fun h ↦ absurd h hnmin]
      exact ⟨rfl, rfl⟩
    · by_cases hfirst : a[i₀] ≤ a[0]
      · have hst : (rahmaniStepBy id a i₀ h1 hi).time.contBranch = 0 ∧
            (rahmaniStepBy id a i₀ h1 hi).time.setFirst = 1 := by
          rw [rahmaniStepBy_of_lt_le_first id a h1 hi hle hfirst]
          have hsh := shiftLoop_time a 0 i₀ hi (Nat.zero_le i₀)
          simp [hsh]
        have hnmax : ¬ ∀ m : Fin a.length, m.1 < i₀ → a[m.1] < a[i₀] := by
          intro hmax
          exact hle (le_of_lt (hmax ⟨i₀ - 1, by omega⟩ (by dsimp; omega)))
        have hmin : ∀ m : Fin a.length, m.1 < i₀ → a[i₀] < a[m.1] := by
          intro m hm
          exact lt_of_le_of_ne (hfirst.trans (hpref_mono 0 m.1 (by omega) hm (Nat.zero_le _)))
            (hne_prev m.1 hm).symm
        rw [hst.1, hst.2, ite_eq_right_iff.2 fun h ↦ absurd h hnmax,
          ite_eq_left_iff.2 fun h ↦ absurd hmin h]
        exact ⟨rfl, rfl⟩
      · have hst : (rahmaniStepBy id a i₀ h1 hi).time.contBranch = 0 ∧
            (rahmaniStepBy id a i₀ h1 hi).time.setFirst = 0 := by
          rw [rahmaniStepBy_of_mid id a h1 hi hle hfirst]
          set sr := iSearchLoop id a a[i₀] 1 i₀ (le_refl 1) (by omega)
          have hsr_time := iSearchLoop_time_spec id a a[i₀] 1 i₀ (le_refl 1) (by omega)
          have hsr_bd := iSearchLoop_ret_bounds id a a[i₀] 1 i₀ (le_refl 1) (by omega)
          have hsh := shiftLoop_time a (sr.ret - 1) i₀ hi (by dsimp only [sr]; omega)
          simp [sr, hsr_time.2.2.1, hsr_time.2.2.2.2.2.1, hsh]
        have hnmax : ¬ ∀ m : Fin a.length, m.1 < i₀ → a[m.1] < a[i₀] := by
          intro hmax
          exact hle (le_of_lt (hmax ⟨i₀ - 1, by omega⟩ (by dsimp; omega)))
        have hnmin : ¬ ∀ m : Fin a.length, m.1 < i₀ → a[i₀] < a[m.1] := by
          intro hmin
          exact hfirst (le_of_lt (hmin ⟨0, by omega⟩ (by dsimp; omega)))
        rw [hst.1, hst.2, ite_eq_right_iff.2 fun h ↦ absurd h hnmax,
          ite_eq_right_iff.2 fun h ↦ absurd h hnmin]
        exact ⟨rfl, rfl⟩

/-- On any duplicate-free list `a`, line 3 (`continue`) executes once per strict prefix
record maximum at index `i ≥ 1`. -/
theorem rahmaniSortTime_contBranch_eq_recordMaxCount {α : Type*} [LinearOrder α]
    {a : List α} (hnd : a.Nodup) :
    (rahmaniSortTime a).time.contBranch = recordMaxCount a := by
  rw [rahmaniSortTime_eq_by, rahmaniSortByTime_eq_loop]
  have hpref : (a.take 1).Pairwise (· ≤ ·) := by cases a <;> simp
  exact (rahmaniLoopBy_contBranch_setFirst a (le_refl 1) hnd hpref).1

/-- On any duplicate-free list `a`, line 6 (`j ← 1`) executes once per strict prefix
record minimum at index `i ≥ 1`. -/
theorem rahmaniSortTime_setFirst_eq_recordMinCount {α : Type*} [LinearOrder α]
    {a : List α} (hnd : a.Nodup) :
    (rahmaniSortTime a).time.setFirst = recordMinCount a := by
  rw [rahmaniSortTime_eq_by, rahmaniSortByTime_eq_loop]
  have hpref : (a.take 1).Pairwise (· ≤ ·) := by cases a <;> simp
  exact (rahmaniLoopBy_contBranch_setFirst a (le_refl 1) hnd hpref).2

private def isRecordMaxAt {n : ℕ} (i : Fin n) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ m : Fin n, m < i → π m < π i

private instance {n : ℕ} (i : Fin n) : DecidablePred (isRecordMaxAt i) := fun _ ↦
  Fintype.decidableForallFintype

private def liftPrefix {n : ℕ} (i : Fin n) (k : Fin (i.1 + 1)) : Fin n :=
  ⟨k.1, by omega⟩

private theorem liftPrefix_val {n : ℕ} (i : Fin n) (k : Fin (i.1 + 1)) :
    (liftPrefix i k).1 = k.1 := rfl

private theorem liftPrefix_injective {n : ℕ} (i : Fin n) : Function.Injective (liftPrefix i) := by
  intro a b h
  exact Fin.ext (by simpa [liftPrefix_val] using congrArg Fin.val h)

private noncomputable def prefixArgMax {n : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    Fin (i.1 + 1) :=
  (Finset.exists_max_image (Finset.univ : Finset (Fin (i.1 + 1))) (fun k ↦ σ (liftPrefix i k))
    ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩).choose

private theorem prefixArgMax_max {n : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n))
    (k : Fin (i.1 + 1)) :
    σ (liftPrefix i k) ≤ σ (liftPrefix i (prefixArgMax i σ)) :=
  (Finset.exists_max_image (Finset.univ : Finset (Fin (i.1 + 1))) (fun k ↦ σ (liftPrefix i k))
    ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩).choose_spec.2 k (Finset.mem_univ k)

private theorem prefixArgMax_eq_of_max {n : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n))
    (k₀ : Fin (i.1 + 1))
    (hmax : ∀ k : Fin (i.1 + 1), σ (liftPrefix i k) ≤ σ (liftPrefix i k₀)) :
    prefixArgMax i σ = k₀ := by
  have h1 := prefixArgMax_max i σ k₀
  have h2 := hmax (prefixArgMax i σ)
  exact liftPrefix_injective i (σ.injective (le_antisymm h2 h1))

private noncomputable def recordMaxEquiv {n : ℕ} (i : Fin n) :
    Fin (i.1 + 1) × {π : Equiv.Perm (Fin n) // isRecordMaxAt i π} ≃ Equiv.Perm (Fin n) where
  toFun kp := (Equiv.swap (liftPrefix i kp.1) i).trans kp.2.1
  invFun σ :=
    let k := prefixArgMax i σ
    (k, ⟨(Equiv.swap (liftPrefix i k) i).trans σ, by
      intro m hm
      have hne_i : m ≠ i := ne_of_lt hm
      simp only [Equiv.trans_apply, Equiv.swap_apply_right]
      by_cases hmk : m = liftPrefix i k
      · rw [hmk, Equiv.swap_apply_left]
        have hle := prefixArgMax_max i σ ⟨i.1, Nat.lt_succ_self _⟩
        have hli : liftPrefix i ⟨i.1, Nat.lt_succ_self _⟩ = i := Fin.ext rfl
        rw [hli] at hle
        exact lt_of_le_of_ne hle (fun heq ↦ hne_i (hmk ▸ (σ.injective heq).symm))
      · rw [Equiv.swap_apply_of_ne_of_ne hmk hne_i]
        have hm_lt : m.1 < i.1 + 1 := by omega
        have hle := prefixArgMax_max i σ ⟨m.1, hm_lt⟩
        have hlm : liftPrefix i ⟨m.1, hm_lt⟩ = m := Fin.ext rfl
        rw [hlm] at hle
        exact lt_of_le_of_ne hle (fun heq ↦ hmk (σ.injective heq))⟩)
  left_inv := by
    rintro ⟨k, ⟨π, hπ⟩⟩
    have hmax : ∀ t : Fin (i.1 + 1),
        ((Equiv.swap (liftPrefix i k) i).trans π) (liftPrefix i t) ≤
          ((Equiv.swap (liftPrefix i k) i).trans π) (liftPrefix i k) := by
      intro t
      simp only [Equiv.trans_apply, Equiv.swap_apply_left]
      by_cases htk : t = k
      · subst htk; simp
      · by_cases hti : liftPrefix i t = i
        · rw [hti, Equiv.swap_apply_right]
          by_cases hki : liftPrefix i k = i
          · rw [hki]
          · have hlt : liftPrefix i k < i := by
              rw [Fin.lt_def, liftPrefix_val]
              have : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
              omega
            exact le_of_lt (hπ (liftPrefix i k) hlt)
        · have ht_ne_k : liftPrefix i t ≠ liftPrefix i k :=
            fun h ↦ htk (liftPrefix_injective i h)
          rw [Equiv.swap_apply_of_ne_of_ne ht_ne_k hti]
          have hlt : liftPrefix i t < i := by
            rw [Fin.lt_def, liftPrefix_val]
            have : t.1 ≠ i.1 := fun h ↦ hti (Fin.ext h)
            omega
          exact le_of_lt (hπ (liftPrefix i t) hlt)
    have hk_eq : prefixArgMax i ((Equiv.swap (liftPrefix i k) i).trans π) = k :=
      prefixArgMax_eq_of_max i _ k hmax
    apply Prod.ext
    · exact hk_eq
    · apply Subtype.ext
      dsimp only
      rw [hk_eq]
      ext x
      simp
  right_inv σ := by
    dsimp only
    ext x
    simp

private theorem card_recordMaxAt {n : ℕ} (i : Fin n) :
    (i.1 + 1) * (Finset.univ.filter (isRecordMaxAt i)).card = Nat.factorial n := by
  have hc := Fintype.card_congr (recordMaxEquiv i)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype, Fintype.card_perm] at hc
  exact hc

/-- Exact uniform average of `continue` executions (Table 3, line 3) over `Equiv.Perm (Fin n)`:
`E[contBranch] = ∑_{k=2}^n 1/k = Hₙ - 1`. -/
theorem averageContBranch_eq_harmonic_sub_one (n : ℕ) :
    averageContBranch n = ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / (k : ℝ) := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hne : (Nat.factorial n : ℝ) ≠ 0 := ne_of_gt hfac_pos
  have hrec : ∀ π : Equiv.Perm (Fin n),
      (rahmaniSortTime (permList π)).time.contBranch =
        (Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.1 ∧ isRecordMaxAt i π).card := by
    intro π
    rw [rahmaniSortTime_contBranch_eq_recordMaxCount (permList_nodup π)]
    unfold recordMaxCount
    refine Finset.card_bij (fun i _ ↦ ⟨i.1, by simpa [permList_length] using i.2⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨hi.1, fun m hm ↦ ?_⟩
      have hlt := hi.2 ⟨m.1, by simp [permList_length]⟩ hm
      simpa [permList_getElem] using hlt
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1, by simp [permList_length]⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hj.1, fun m hm ↦ ?_⟩
      have hlt := hj.2 ⟨m.1, by simpa [permList_length] using m.2⟩ hm
      simpa [permList_getElem] using hlt
  unfold averageContBranch
  simp_rw [hrec]
  have hswap :
      (∑ π : Equiv.Perm (Fin n),
          ((Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.1 ∧ isRecordMaxAt i π).card : ℝ)) =
        ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.1),
          ((Finset.univ.filter (isRecordMaxAt i)).card : ℝ) := by
    norm_cast
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : 1 ≤ i.1
    · rw [ite_eq_left_iff.2 fun h ↦ absurd h1 h]
      refine Finset.sum_congr rfl fun π _ ↦ by simp [h1]
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h h1]
      simp [h1]
  rw [hswap, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  have hterm : ∀ i : Fin n,
      ((Finset.univ.filter (isRecordMaxAt i)).card : ℝ) / (Nat.factorial n : ℝ) =
        (1 : ℝ) / ((i.1 + 1 : ℕ) : ℝ) := by
    intro i
    have hc : ((i.1 + 1 : ℕ) : ℝ) * ((Finset.univ.filter (isRecordMaxAt i)).card : ℝ) =
        (Nat.factorial n : ℝ) := by exact_mod_cast card_recordMaxAt i
    have hi_ne : ((i.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne, hi_ne]
    linarith
  simp_rw [hterm]
  refine Finset.sum_bij (fun i _ ↦ i.1 + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_Icc]
    omega
  · intro i₁ _ i₂ _ heq
    exact Fin.ext (by omega)
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨⟨k - 1, by omega⟩, ?_, by dsimp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro i _
    rfl

/-- By value-reversal symmetry (`π ↦ π.trans Fin.revPerm`), `E[setFirst] = E[contBranch] =
Hₙ - 1` for every `n : ℕ`. -/
theorem averageSetFirst_eq_averageContBranch (n : ℕ) :
    averageSetFirst n = averageContBranch n := by
  let flipVal : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun π ↦ π.trans Fin.revPerm
      invFun := fun π ↦ π.trans Fin.revPerm
      left_inv := fun π ↦ by ext i; simp
      right_inv := fun π ↦ by ext i; simp }
  unfold averageSetFirst averageContBranch
  congr 1
  conv_lhs => rw [← Equiv.sum_comp flipVal]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  congr 1
  rw [rahmaniSortTime_setFirst_eq_recordMinCount (permList_nodup _),
    rahmaniSortTime_contBranch_eq_recordMaxCount (permList_nodup _)]
  unfold recordMinCount recordMaxCount
  refine Finset.card_bij
    (fun i _ ↦ ⟨i.1, by simpa [permList_length] using i.2⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨hi.1, fun m hm ↦ ?_⟩
    have hlt := hi.2 ⟨m.1, by simpa [permList_length] using m.2⟩ hm
    simp only [permList_getElem, flipVal, Equiv.coe_fn_mk, Equiv.trans_apply, Fin.revPerm_apply,
      Fin.rev_lt_rev] at hlt ⊢
    exact hlt
  · intro i₁ _ i₂ _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.1, by simpa [permList_length] using j.2⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hj.1, fun m hm ↦ ?_⟩
    have hlt := hj.2 ⟨m.1, by simpa [permList_length] using m.2⟩ hm
    simp only [permList_getElem, flipVal, Equiv.coe_fn_mk, Equiv.trans_apply, Fin.revPerm_apply,
      Fin.rev_lt_rev] at hlt ⊢
    exact hlt

/-- Exact value `E[contBranch] = 13/12` at `n = 4` (contradicting Table 3's `(4 - 1)/3 = 1`,
`paper.md:337, 375`). -/
theorem averageContBranch_four : averageContBranch 4 = 13 / 12 := by
  rw [averageContBranch_eq_harmonic_sub_one]
  have hset : Finset.Icc 2 4 = {2, 3, 4} := by decide
  rw [hset]
  norm_num

/-- Formal Case-2 disproof of the Table 3 and Section 4.4.3 equal-probability `(n - 1)/3`
formula for `continue` (`paper.md:337, 375`): `averageContBranch n ≠ (n - 1)/3` for EVERY
`n ≥ 2` (exact expectation is `Hₙ - 1 = Θ(log n)`, not `(n - 1)/3 = Θ(n)`). -/
theorem averageContBranch_ne_third {n : ℕ} (hn : 2 ≤ n) :
    averageContBranch n ≠ ((n : ℝ) - 1) / 3 := by
  rw [averageContBranch_eq_harmonic_sub_one]
  match n with
  | 2 =>
    have h : Finset.Icc 2 2 = {2} := by decide
    rw [h]; norm_num
  | 3 =>
    have h : Finset.Icc 2 3 = {2, 3} := by decide
    rw [h]; norm_num
  | 4 =>
    have h : Finset.Icc 2 4 = {2, 3, 4} := by decide
    rw [h]; norm_num
  | k + 5 =>
    clear hn
    apply ne_of_lt
    induction k with
    | zero =>
      have h : Finset.Icc 2 5 = {2, 3, 4, 5} := by decide
      rw [h]; norm_num
    | succ m ih =>
      have hstep : Finset.Icc 2 (m + 1 + 5) = insert (m + 1 + 5) (Finset.Icc 2 (m + 5)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 + 5 ∉ Finset.Icc 2 (m + 5) := by simp
      rw [hstep, Finset.sum_insert hnotmem]
      have hfrac : (1 : ℝ) / ((m + 1 + 5 : ℕ) : ℝ) < 1 / 3 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have : (6 : ℝ) ≤ ((m + 1 + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ m + 1 + 5)
        linarith
      push_cast at ih hfrac ⊢
      linarith

/-- Formal Case-2 disproof of the Table 3 and Section 4.4.3 equal-probability `(n - 1)/3`
formula for `j ← 1` (`paper.md:340, 375`): `averageSetFirst n ≠ (n - 1)/3` for EVERY
`n ≥ 2`. -/
theorem averageSetFirst_ne_third {n : ℕ} (hn : 2 ≤ n) :
    averageSetFirst n ≠ ((n : ℝ) - 1) / 3 := by
  rw [averageSetFirst_eq_averageContBranch]
  exact averageContBranch_ne_third hn

/-- Exact identity `E[checkStart] = (n - 1) - E[contBranch]` for `n ≥ 1`. -/
theorem averageCheckStart_eq_sub_averageContBranch {n : ℕ} (hn : 1 ≤ n) :
    averageCheckStart n = ((n : ℝ) - 1) - averageContBranch n := by
  have hpt : ∀ π : Equiv.Perm (Fin n),
      ((rahmaniSortTime (permList π)).time.checkStart : ℝ) =
        ((n : ℝ) - 1) - ((rahmaniSortTime (permList π)).time.contBranch : ℝ) := by
    intro π
    rw [rahmaniSortTime_eq_by]
    have hinv := rahmaniSortByTime_invariants id (permList π) (by simpa using hn)
    rcases hinv with ⟨_, _, h3, h4, _, _, _, _, _, _, _, _⟩
    simp only [permList_length] at h3 h4
    have hnat : (rahmaniSortByTime id (permList π)).time.checkStart +
        (rahmaniSortByTime id (permList π)).time.contBranch = n - 1 := by omega
    have hR : (((rahmaniSortByTime id (permList π)).time.checkStart +
        (rahmaniSortByTime id (permList π)).time.contBranch : ℕ) : ℝ) =
        ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR
    rw [Nat.cast_sub hn, Nat.cast_one] at hR
    linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hne : (Nat.factorial n : ℝ) ≠ 0 := ne_of_gt hfac_pos
  unfold averageCheckStart averageContBranch
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hne]

/-- Formal Case-2 disproof of Table 3 line 5 (`paper.md:339`) listing `n - 1` executions of
`if a[i] ≤ a[1]` in the average case: for EVERY `n ≥ 2`, `averageCheckStart n < n - 1`. -/
theorem averageCheckStart_lt_pred {n : ℕ} (hn : 2 ≤ n) :
    averageCheckStart n < (n : ℝ) - 1 := by
  rw [averageCheckStart_eq_sub_averageContBranch (by omega), averageContBranch_eq_harmonic_sub_one]
  have hpos : (0 : ℝ) < ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / (k : ℝ) := by
    have hmem : 2 ∈ Finset.Icc 2 n := Finset.mem_Icc.2 ⟨le_refl 2, hn⟩
    have hle : (1 : ℝ) / (2 : ℝ) ≤ ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / (k : ℝ) := by
      have h1 := Finset.single_le_sum (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ))
        (fun k _ ↦ by positivity) hmem
      simpa using h1
    linarith
  linarith

end Papers.arxiv_2402_19107

end
