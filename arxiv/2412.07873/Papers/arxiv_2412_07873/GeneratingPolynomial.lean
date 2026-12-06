module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steve Butler, Kimberly Hadaway,
   Victoria Lenius, Preston Martens, and Marshall Moats, "Lucky cars and lucky spots in parking
   functions", arXiv:2412.07873 (v1), https://arxiv.org/abs/2412.07873. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2412_07873.PollakEnumeration

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp

/-!
# Lucky-Car Generating Polynomial and Coefficient Formulas

Formalization of the lucky-car generating polynomial `f(x)`, its derivative and powerset
coefficient formulas `c_k`, and the closed-form evaluations `c_1`, `c_n`, `c_2`, and `c_{n-1}`
from Steve Butler, Kimberly Hadaway, Victoria Lenius, Preston Martens, and Marshall Moats,
*Lucky cars and lucky spots in parking functions* (`lucky.tex`,
`arXiv:2412.07873v1`, Section 2).

## Main declarations

- `Papers.arxiv_2412_07873.luckyCarGenPoly`, `Papers.arxiv_2412_07873.luckyCarGenPoly_def`,
  `Papers.arxiv_2412_07873.luckyCarGenPoly_eq_sum_range`,
  `Papers.arxiv_2412_07873.luckyCarGenPoly_eq_sum_Icc`,
  `Papers.arxiv_2412_07873.coeff_luckyCarGenPoly`,
  `Papers.arxiv_2412_07873.eval_one_luckyCarGenPoly`.
- `Papers.arxiv_2412_07873.luckyCarDistCount_eq_iteratedDeriv_zero`,
  `Papers.arxiv_2412_07873.luckyCarDistCount_eq_sum_powersetCard`,
  `Papers.arxiv_2412_07873.luckyCarDistCount_one`,
  `Papers.arxiv_2412_07873.luckyCarDistCount_self`,
  `Papers.arxiv_2412_07873.luckyCarDistCount_two`,
  `Papers.arxiv_2412_07873.luckyCarDistCount_pred`.

## Source correspondence

Anchored to `lucky.tex` (`arXiv:2412.07873v1`, Section 2, lines 93–115):
- Generating polynomial and coefficient formulas (`Eq. (1)`, lines 93–115):
  `luckyCarGenPoly`, `luckyCarGenPoly_eq_sum_Icc`, `luckyCarDistCount_eq_iteratedDeriv_zero`,
  `luckyCarDistCount_eq_sum_powersetCard`, `luckyCarDistCount_one`, `luckyCarDistCount_self`,
  `luckyCarDistCount_two`, `luckyCarDistCount_pred`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_07873

open Combinatorics Polynomial

/-! ### Lucky-car generating polynomial and coefficient formulas -/

section GeneratingPolynomial

/-- The lucky-car generating polynomial for parking functions of length `n`:
`((n + 1 : ℚ)⁻¹) * ∏ i : Fin n, (C ((n : ℚ) + 1 - i.1) * X + C (i.1 : ℚ))`. -/
@[nolint defsWithUnderscore]
noncomputable def luckyCarGenPoly (n : ℕ) : ℚ[X] :=
  Polynomial.C ((n + 1 : ℚ)⁻¹) *
    ∏ i : Fin n, (Polynomial.C ((n : ℚ) + 1 - (i.1 : ℚ)) * Polynomial.X + Polynomial.C (i.1 : ℚ))

/-- Definitional unfolding of `Papers.arxiv_2412_07873.luckyCarGenPoly`. -/
theorem luckyCarGenPoly_def (n : ℕ) :
    luckyCarGenPoly n =
      Polynomial.C ((n + 1 : ℚ)⁻¹) *
        ∏ i : Fin n,
          (Polynomial.C ((n : ℚ) + 1 - (i.1 : ℚ)) * Polynomial.X + Polynomial.C (i.1 : ℚ)) := by
  rw [luckyCarGenPoly]

private theorem card_pollakSubsetPF_compl (n : ℕ) (S : Finset (Fin n)) :
    ((parkingFunctions n).filter fun x ↦ luckyCars x = S).card =
      (pollakSubsetPF n S (Finset.univ \ S)).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter, mem_pollakSubsetPF, Finset.mem_sdiff, Finset.mem_univ,
    true_and, Finset.ext_iff, mem_luckyCars]
  constructor
  · rintro ⟨hx, hS⟩
    exact ⟨hx, fun i hi ↦ (hS i).mpr hi, fun i hi hL ↦ hi ((hS i).mp hL)⟩
  · rintro ⟨hx, hL, hU⟩
    exact ⟨hx, fun i ↦ ⟨fun hi ↦ by by_contra hnot; exact hU i hnot hi, hL i⟩⟩

private theorem sum_powersetCard_eq_luckyCarDistCount (n k : ℕ) :
    ((n + 1 : ℚ)⁻¹) *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (∏ i ∈ S, ((n : ℚ) + 1 - (i.1 : ℚ))) * (∏ i ∈ Finset.univ \ S, (i.1 : ℚ)) =
      (luckyCarDistCount n k : ℚ) := by
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ((n + 1 : ℚ)⁻¹) *
          ((∏ i ∈ S, ((n : ℚ) + 1 - (i.1 : ℚ))) * (∏ i ∈ Finset.univ \ S, (i.1 : ℚ))) =
        (((parkingFunctions n).filter fun x ↦ luckyCars x = S).card : ℚ) := by
    intro S _
    have hdisj : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
    have hrat := card_pollakSubsetPF_rat hdisj
    have hcard_sum : S.card + (Finset.univ \ S).card = n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
      omega
    have hexp : (n : ℤ) - S.card - (Finset.univ \ S).card - 1 = -1 := by omega
    rw [hexp, zpow_neg_one] at hrat
    rw [card_pollakSubsetPF_compl, hrat]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Nat.cast_sum, luckyCarDistCount_def]
  congr 1
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)).powersetCard k)
      (fun S ↦ (parkingFunctions n).filter fun x ↦ luckyCars x = S) := by
    intro S₁ _ S₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    Finset.mem_filter]
  exact ⟨fun ⟨_, hcard, hx, heq⟩ ↦ ⟨hx, heq.symm ▸ hcard⟩,
    fun ⟨hx, hcard⟩ ↦ ⟨luckyCars x, hcard, hx, rfl⟩⟩

/-- Coefficient expansion of `luckyCarGenPoly n` over `Finset.range (n + 1)` in terms of
`luckyCarDistCount n k`. -/
theorem luckyCarGenPoly_eq_sum_range (n : ℕ) :
    luckyCarGenPoly n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (luckyCarDistCount n k : ℚ) * Polynomial.X ^ k := by
  rw [luckyCarGenPoly_def, Finset.prod_add]
  have hpart :
      (Finset.univ : Finset (Fin n)).powerset =
        (Finset.range (n + 1)).biUnion (Finset.univ : Finset (Fin n)).powersetCard := by
    ext S
    simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, true_and, true_iff]
    exact ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S), rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (n + 1))
      ((Finset.univ : Finset (Fin n)).powersetCard) := by
    intro k₁ _ k₂ _ hne
    exact Finset.disjoint_left.mpr fun S h₁ h₂ ↦
      hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
  rw [hpart, Finset.sum_biUnion hdisj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      Polynomial.C ((n + 1 : ℚ)⁻¹) *
          ((∏ i ∈ S, (Polynomial.C ((n : ℚ) + 1 - (i.1 : ℚ)) * Polynomial.X)) *
            ∏ i ∈ Finset.univ \ S, Polynomial.C (i.1 : ℚ)) =
        Polynomial.C ((n + 1 : ℚ)⁻¹ *
          ((∏ i ∈ S, ((n : ℚ) + 1 - (i.1 : ℚ))) * (∏ i ∈ Finset.univ \ S, (i.1 : ℚ)))) *
          Polynomial.X ^ k := by
    intro S hS
    have hk : S.card = k := (Finset.mem_powersetCard.mp hS).2
    rw [Finset.prod_mul_distrib, Finset.prod_const, hk, ← map_prod, ← map_prod]
    simp only [map_mul]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum,
    ← Finset.mul_sum, sum_powersetCard_eq_luckyCarDistCount]

/-- Coefficient expansion of `luckyCarGenPoly n` over `Finset.Icc 1 n` for `1 ≤ n`. -/
theorem luckyCarGenPoly_eq_sum_Icc {n : ℕ} (hn : 1 ≤ n) :
    luckyCarGenPoly n =
      ∑ k ∈ Finset.Icc 1 n, Polynomial.C (luckyCarDistCount n k : ℚ) * Polynomial.X ^ k := by
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [luckyCarGenPoly_eq_sum_range, hsplit, Finset.sum_insert (by simp),
    luckyCarDistCount_zero_of_pos hn, Nat.cast_zero, map_zero, zero_mul, zero_add]

/-- The `k`-th coefficient of `luckyCarGenPoly n` equals `luckyCarDistCount n k`. -/
@[simp]
theorem coeff_luckyCarGenPoly (n k : ℕ) :
    (luckyCarGenPoly n).coeff k = (luckyCarDistCount n k : ℚ) := by
  rw [luckyCarGenPoly_eq_sum_range, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k ∈ Finset.range (n + 1)
  · rw [Finset.sum_eq_single k (fun b _ hne ↦ ite_eq_right hne.symm) (fun h ↦ absurd hk h)]
    simp
  · rw [Finset.sum_eq_zero (fun b hb ↦ ite_eq_right fun heq : k = b ↦ hk (heq ▸ hb))]
    have hk_gt : n < k := by
      rw [Finset.mem_range, not_lt] at hk
      exact hk
    have hempty : ((parkingFunctions n).filter fun x ↦ (luckyCars x).card = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hcard
      have hle : (luckyCars x).card ≤ n := by simpa using Finset.card_le_univ (luckyCars x)
      omega
    rw [luckyCarDistCount_def, hempty, Finset.card_empty, Nat.cast_zero]

/-- Evaluating `luckyCarGenPoly n` at `1` gives the total number of parking functions of length
`n`. -/
@[simp]
theorem eval_one_luckyCarGenPoly (n : ℕ) :
    (luckyCarGenPoly n).eval 1 = ((parkingFunctions n).card : ℚ) := by
  rw [luckyCarGenPoly_eq_sum_range, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  rw [← Nat.cast_sum, sum_luckyCarDistCount]

/-- Derivative formula at `0` for `luckyCarDistCount n k`:
`(luckyCarDistCount n k : ℚ) = (Polynomial.derivative^[k] (luckyCarGenPoly n)).eval 0 / k!`. -/
theorem luckyCarDistCount_eq_iteratedDeriv_zero (n k : ℕ) :
    (luckyCarDistCount n k : ℚ) =
      (Polynomial.derivative^[k] (luckyCarGenPoly n)).eval 0 / (k.factorial : ℚ) := by
  have hcoeff := Polynomial.coeff_iterate_derivative (k := k) (luckyCarGenPoly n) 0
  rw [zero_add, Nat.descFactorial_self, nsmul_eq_mul, coeff_luckyCarGenPoly] at hcoeff
  have hne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← coeff_zero_eq_eval_zero, hcoeff, mul_div_cancel_left₀ _ hne]

/-- Powerset-sum formula for `luckyCarDistCount n k`. -/
theorem luckyCarDistCount_eq_sum_powersetCard (n k : ℕ) :
    (luckyCarDistCount n k : ℚ) =
      ((n + 1 : ℚ)⁻¹) *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (∏ i ∈ S, ((n : ℚ) + 1 - (i.1 : ℚ))) * (∏ i ∈ Finset.univ \ S, (i.1 : ℚ)) :=
  (sum_powersetCard_eq_luckyCarDistCount n k).symm

private theorem prod_range_add_one_eq_factorial_nat (m : ℕ) :
    ∏ k ∈ Finset.range m, (k + 1) = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

private theorem prod_range_add_two_eq_factorial_succ (m : ℕ) :
    ∏ k ∈ Finset.range m, (k + 2) = (m + 1).factorial := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ (m + 1), mul_comm]

private theorem prod_sdiff_zero_eq_factorial {n : ℕ} (hn : 1 ≤ n) :
    (∏ i ∈ Finset.univ \ ({⟨0, hn⟩} : Finset (Fin n)), (i.1 : ℚ)) = ((n - 1).factorial : ℚ) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hbi : ∏ i ∈ Finset.univ \ ({i₀} : Finset (Fin n)), (i.1 : ℚ) =
      ∏ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℚ) := by
    refine Finset.prod_bij (fun i _ ↦ i.1 - 1) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
      (fun k hk ↦ ?_) (fun i hi ↦ ?_)
    · have hne : i ≠ i₀ := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hi).2
      have hpos : 0 < i.1 := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
      exact Finset.mem_range.mpr (by have := i.isLt; omega)
    · have h1 : 0 < i₁.1 := Nat.pos_of_ne_zero fun h0 ↦
        Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hi₁).2 (Fin.ext h0)
      have h2 : 0 < i₂.1 := Nat.pos_of_ne_zero fun h0 ↦
        Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hi₂).2 (Fin.ext h0)
      exact Fin.ext (by omega)
    · have hk' : k < n - 1 := Finset.mem_range.mp hk
      refine ⟨⟨k + 1, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [Finset.mem_singleton]
      intro h0
      have hv := congrArg Fin.val h0
      dsimp only [i₀] at hv
      omega
    · have hne : i ≠ i₀ := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hi).2
      have hpos : 0 < i.1 := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
      rw [Nat.sub_add_cancel hpos]
  rw [hbi, ← Nat.cast_prod, prod_range_add_one_eq_factorial_nat]

private theorem prod_univ_weights_eq_factorial (n : ℕ) :
    (∏ i : Fin n, ((n : ℚ) + 1 - (i.1 : ℚ))) = ((n + 1).factorial : ℚ) := by
  have hbi : ∏ i : Fin n, ((n : ℚ) + 1 - (i.1 : ℚ)) =
      ∏ k ∈ Finset.range n, ((k + 2 : ℕ) : ℚ) := by
    refine Finset.prod_bij (fun i _ ↦ n - 1 - i.1) (fun i _ ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_)
      (fun k hk ↦ ?_) (fun i _ ↦ ?_)
    · exact Finset.mem_range.mpr (by have := i.isLt; omega)
    · have := i₁.isLt; have := i₂.isLt; exact Fin.ext (by omega)
    · have hk' := Finset.mem_range.mp hk
      exact ⟨⟨n - 1 - k, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · have := i.isLt
      have heq : (n - 1 - i.1) + 2 = n + 1 - i.1 := by omega
      rw [heq, Nat.cast_sub (by omega)]
      push_cast; ring
  rw [hbi, ← Nat.cast_prod, prod_range_add_two_eq_factorial_succ]

/-- For `1 ≤ n`, the number of parking functions of length `n` with exactly `1` lucky car is
`(n - 1)!`. -/
theorem luckyCarDistCount_one {n : ℕ} (hn : 1 ≤ n) :
    luckyCarDistCount n 1 = (n - 1).factorial := by
  have hrat : (luckyCarDistCount n 1 : ℚ) = ((n - 1).factorial : ℚ) := by
    rw [luckyCarDistCount_eq_sum_powersetCard]
    let i₀ : Fin n := ⟨0, hn⟩
    have hmem0 : ({i₀} : Finset (Fin n)) ∈ (Finset.univ : Finset (Fin n)).powersetCard 1 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton i₀⟩
    have hother : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 1, S ≠ {i₀} →
        (∏ i ∈ S, ((n : ℚ) + 1 - (i.1 : ℚ))) * (∏ i ∈ Finset.univ \ S, (i.1 : ℚ)) = 0 := by
      intro S hS hne
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
      have hi₀_not : i₀ ∉ ({j} : Finset (Fin n)) := by
        intro hmem
        rw [Finset.mem_singleton] at hmem
        exact hne (congrArg singleton hmem.symm)
      have hi₀_diff : i₀ ∈ Finset.univ \ ({j} : Finset (Fin n)) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₀_not⟩
      rw [Finset.prod_eq_zero hi₀_diff (by simp [i₀]), mul_zero]
    rw [Finset.sum_eq_single {i₀} hother (fun h ↦ absurd hmem0 h), Finset.prod_singleton,
      prod_sdiff_zero_eq_factorial hn]
    have hi₀_val : (i₀.1 : ℚ) = 0 := by simp [i₀]
    have hne : (n + 1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [hi₀_val, sub_zero, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  exact Nat.cast_injective hrat

/-- The number of parking functions of length `n` in which all `n` cars are lucky is `n!`. -/
theorem luckyCarDistCount_self (n : ℕ) :
    luckyCarDistCount n n = n.factorial := by
  have hrat : (luckyCarDistCount n n : ℚ) = (n.factorial : ℚ) := by
    rw [luckyCarDistCount_eq_sum_powersetCard]
    have hpow : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
      ext S
      rw [Finset.mem_powersetCard, Finset.mem_singleton]
      exact ⟨fun ⟨_, hcard⟩ ↦ Finset.eq_univ_of_card S (by simpa using hcard),
        by rintro rfl; exact ⟨Finset.subset_univ _, by simp⟩⟩
    rw [hpow, Finset.sum_singleton, Finset.sdiff_self, Finset.prod_empty, mul_one,
      prod_univ_weights_eq_factorial, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hne : (n + 1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  exact Nat.cast_injective hrat

/-- For `1 ≤ n`, the number of parking functions of length `n` with exactly `2` lucky cars is
`(n + 1) * (n - 1)! * H_{n - 1} - (n - 1) * (n - 1)!`. -/
theorem luckyCarDistCount_two {n : ℕ} (hn : 1 ≤ n) :
    (luckyCarDistCount n 2 : ℚ) =
      (n + 1 : ℚ) * ((n - 1).factorial : ℚ) * harmonic (n - 1) -
        ((n - 1 : ℕ) : ℚ) * ((n - 1).factorial : ℚ) := by
  rw [luckyCarDistCount_eq_sum_powersetCard]
  let i₀ : Fin n := ⟨0, hn⟩
  have hsum :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
          (∏ i ∈ S, ((n : ℚ) + 1 - (i.1 : ℚ))) * (∏ i ∈ Finset.univ \ S, (i.1 : ℚ)) =
        ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀,
          ((n + 1 : ℚ) * ((n : ℚ) + 1 - (j.1 : ℚ))) *
            (((n - 1).factorial : ℚ) / (j.1 : ℚ)) := by
    let T := ((Finset.univ : Finset (Fin n)).powersetCard 2).filter fun S ↦ i₀ ∈ S
    have hsplit :
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            (∏ i ∈ S, ((n : ℚ) + 1 - (i.1 : ℚ))) * (∏ i ∈ Finset.univ \ S, (i.1 : ℚ)) =
          ∑ S ∈ T,
            (∏ i ∈ S, ((n : ℚ) + 1 - (i.1 : ℚ))) * (∏ i ∈ Finset.univ \ S, (i.1 : ℚ)) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun S hS hSnot ↦ ?_).symm
      have hi₀_not : i₀ ∉ S := fun hmem ↦ hSnot (Finset.mem_filter.mpr ⟨hS, hmem⟩)
      have hi₀_diff : i₀ ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₀_not⟩
      rw [Finset.prod_eq_zero hi₀_diff (by simp [i₀]), mul_zero]
    rw [hsplit]
    refine (Finset.sum_bij (fun j _ ↦ {i₀, j}) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ _ h ↦ ?_)
      (fun S hS ↦ ?_) (fun j hj ↦ ?_)).symm
    · have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair hne.symm⟩, Finset.mem_insert_self _ _⟩
    · have h1 : j₁ ≠ i₀ := (Finset.mem_erase.mp hj₁).1
      have hmem : j₁ ∈ ({i₀, j₂} : Finset (Fin n)) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
      rcases Finset.mem_insert.mp hmem with rfl | hmem2
      · exact absurd rfl h1
      · exact Finset.mem_singleton.mp hmem2
    · obtain ⟨hS2, hi₀S⟩ := Finset.mem_filter.mp hS
      have hcard1 : (S.erase i₀).card = 1 := by
        rw [Finset.card_erase_of_mem hi₀S, (Finset.mem_powersetCard.mp hS2).2]
      obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hcard1
      have hj_mem : j ∈ S.erase i₀ := hj_eq.symm ▸ Finset.mem_singleton_self j
      refine ⟨j, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj_mem).1, Finset.mem_univ _⟩, ?_⟩
      rw [← hj_eq, Finset.insert_erase hi₀S]
    · have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      have hpos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
      have hj_ne0 : (j.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      have hprod1 : (∏ i ∈ ({i₀, j} : Finset (Fin n)), ((n : ℚ) + 1 - (i.1 : ℚ))) =
          (n + 1 : ℚ) * ((n : ℚ) + 1 - (j.1 : ℚ)) := by
        rw [Finset.prod_pair hne.symm]
        simp [i₀]
      have hdiff_eq :
          (Finset.univ \ ({i₀, j} : Finset (Fin n))) =
            (Finset.univ \ ({i₀} : Finset (Fin n))).erase j := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_univ, true_and, not_or]; tauto
      have hprod2 : (∏ i ∈ Finset.univ \ ({i₀, j} : Finset (Fin n)), (i.1 : ℚ)) =
          ((n - 1).factorial : ℚ) / (j.1 : ℚ) := by
        have hj_in : j ∈ Finset.univ \ ({i₀} : Finset (Fin n)) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using hne⟩
        have hmul_j := Finset.mul_prod_erase (Finset.univ \ ({i₀} : Finset (Fin n)))
          (fun i ↦ (i.1 : ℚ)) hj_in
        rw [prod_sdiff_zero_eq_factorial hn, ← hdiff_eq] at hmul_j
        rw [← hmul_j, mul_div_cancel_left₀ _ hj_ne0]
      rw [hprod1, hprod2]
  rw [hsum, Finset.mul_sum]
  have hne : (n + 1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)).erase i₀,
      ((n + 1 : ℚ)⁻¹) * (((n + 1 : ℚ) * ((n : ℚ) + 1 - (j.1 : ℚ))) *
        (((n - 1).factorial : ℚ) / (j.1 : ℚ))) =
      ((n + 1 : ℚ) * ((n - 1).factorial : ℚ)) * (j.1 : ℚ)⁻¹ - ((n - 1).factorial : ℚ) := by
    intro j hj
    have hne0 : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    have hpos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ hne0 (Fin.ext h0)
    have hj0 : (j.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    field_simp [hne, hj0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hharm :
      (∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀, (j.1 : ℚ)⁻¹) = harmonic (n - 1) := by
    rw [harmonic]
    refine Finset.sum_bij (fun j _ ↦ j.1 - 1) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun k hk ↦ ?_) (fun j hj ↦ ?_)
    · have hne0 := (Finset.mem_erase.mp hj).1
      have hpos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ hne0 (Fin.ext h0)
      exact Finset.mem_range.mpr (by have := j.isLt; omega)
    · have hp1 : 0 < j₁.1 := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hj₁).1 (Fin.ext h0)
      have hp2 : 0 < j₂.1 := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hj₂).1 (Fin.ext h0)
      exact Fin.ext (by omega)
    · have hk' := Finset.mem_range.mp hk
      refine ⟨⟨k + 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by simp⟩
      intro h0
      have := congrArg Fin.val h0
      dsimp only [i₀] at this; omega
    · have hpos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      rw [Nat.sub_add_cancel hpos]
  have hcnt : ∑ _j ∈ (Finset.univ : Finset (Fin n)).erase i₀, ((n - 1).factorial : ℚ) =
      ((n - 1 : ℕ) : ℚ) * ((n - 1).factorial : ℚ) := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hharm, hcnt]

/-- For `1 ≤ n`, the number of parking functions of length `n` with exactly `n - 1` lucky cars is
`(n + 1)! * H_n - 2 * n * n!`. -/
theorem luckyCarDistCount_pred {n : ℕ} (hn : 1 ≤ n) :
    (luckyCarDistCount n (n - 1) : ℚ) =
      ((n + 1).factorial : ℚ) * harmonic n - 2 * (n : ℚ) * (n.factorial : ℚ) := by
  rw [luckyCarDistCount_eq_sum_powersetCard]
  have hsum :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 1),
          (∏ i ∈ S, ((n : ℚ) + 1 - (i.1 : ℚ))) * (∏ i ∈ Finset.univ \ S, (i.1 : ℚ)) =
        ∑ j : Fin n,
          (((n + 1).factorial : ℚ) / ((n : ℚ) + 1 - (j.1 : ℚ))) * (j.1 : ℚ) := by
    refine (Finset.sum_bij (fun j _ ↦ Finset.univ.erase j) (fun j _ ↦ ?_)
      (fun j₁ _ j₂ _ h ↦ ?_) (fun S hS ↦ ?_) (fun j _ ↦ ?_)).symm
    · exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _, by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]⟩
    · have h1 : j₁ ∉ Finset.univ.erase j₂ := h ▸ Finset.notMem_erase j₁ Finset.univ
      simpa using h1
    · have hS_card : (Finset.univ \ S).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          (Finset.mem_powersetCard.mp hS).2]
        omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hS_card
      refine ⟨j, Finset.mem_univ _, ?_⟩
      ext i
      have hi : i ∈ Finset.univ \ S ↔ i = j := by rw [hj, Finset.mem_singleton]
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_sdiff, true_and] at hi ⊢
      exact ⟨fun hne ↦ by by_contra hnot; exact hne (hi.mp hnot),
        fun hiS hjeq ↦ hi.mpr hjeq hiS⟩
    · have hdiff : Finset.univ \ Finset.univ.erase j = ({j} : Finset (Fin n)) := by
        ext i; simp
      have hj_ne : (n : ℚ) + 1 - (j.1 : ℚ) ≠ 0 := by
        have : (j.1 : ℚ) < n := Nat.cast_lt.mpr j.isLt
        linarith
      have hmul_j := Finset.mul_prod_erase Finset.univ (fun i : Fin n ↦ ((n : ℚ) + 1 - (i.1 : ℚ)))
        (Finset.mem_univ j)
      rw [prod_univ_weights_eq_factorial] at hmul_j
      rw [hdiff, Finset.prod_singleton, ← hmul_j, mul_div_cancel_left₀ _ hj_ne]
  rw [hsum, Finset.mul_sum]
  have hne : (n + 1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ((n + 1 : ℚ)⁻¹) * ((((n + 1).factorial : ℚ) / ((n : ℚ) + 1 - (j.1 : ℚ))) * (j.1 : ℚ)) =
        (n.factorial : ℚ) * ((n + 1 : ℚ) * ((n : ℚ) + 1 - (j.1 : ℚ))⁻¹ - 1) := by
    intro j _
    have hj_ne : (n : ℚ) + 1 - (j.1 : ℚ) ≠ 0 := by
      have : (j.1 : ℚ) < n := Nat.cast_lt.mpr j.isLt
      linarith
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hne, hj_ne]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hharm :
      (∑ j : Fin n, ((n : ℚ) + 1 - (j.1 : ℚ))⁻¹) = harmonic (n + 1) - 1 := by
    have hbi : ∑ j : Fin n, ((n : ℚ) + 1 - (j.1 : ℚ))⁻¹ =
        ∑ k ∈ Finset.Ico 1 (n + 1), ((k + 1 : ℕ) : ℚ)⁻¹ := by
      refine Finset.sum_bij (fun j _ ↦ n - j.1) (fun j _ ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
        (fun k hk ↦ ?_) (fun j _ ↦ ?_)
      · exact Finset.mem_Ico.mpr ⟨by have := j.isLt; omega, by omega⟩
      · have := j₁.isLt; have := j₂.isLt; exact Fin.ext (by omega)
      · obtain ⟨hk1, hkn⟩ := Finset.mem_Ico.mp hk
        exact ⟨⟨n - k, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · have := j.isLt
        have heq : (n - j.1) + 1 = n + 1 - j.1 := by omega
        rw [heq, Nat.cast_sub (by omega)]
        push_cast; ring
    rw [hbi]
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [harmonic, hsplit, Finset.sum_insert (by simp)]
    simp
  have hcnt : (∑ _j : Fin n, (1 : ℚ)) = (n : ℚ) := by simp
  rw [hharm, hcnt, harmonic_succ]
  have hsimp : (n + 1 : ℚ) * (harmonic n + ((n + 1 : ℕ) : ℚ)⁻¹ - 1) - (n : ℚ) =
      (n + 1 : ℚ) * harmonic n - 2 * (n : ℚ) := by
    push_cast
    field_simp [hne]
    ring
  rw [hsimp, mul_sub, ← mul_assoc]
  have hfact_cast : (n.factorial : ℚ) * (n + 1 : ℚ) = ((n + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfact_cast]
  ring

end GeneratingPolynomial

end Papers.arxiv_2412_07873
