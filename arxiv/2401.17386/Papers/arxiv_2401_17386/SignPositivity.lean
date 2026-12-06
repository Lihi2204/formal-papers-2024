module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Gawron, Maciej Ulas, "Signs behaviour
   of sums of weighted numbers of compositions", arXiv:2401.17386v1,
   https://arxiv.org/abs/2401.17386v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17386.Identities

import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Sign Positivity and Periodicity of Alternating Weighted Composition Sums

This module formalizes the sign-positivity, periodicity, and vanishing results for the alternating
weighted composition sums `altMomentSum A k n` ($S_{A,k}(n)$) from Sections 3 and 4 of
Gawron–Ulas (`arXiv:2401.17386`):

- **Odd part sets**: When every element of `A` is odd, `(-1)^n S_{A,0}(n) = c_A(n)` and
  `(-1)^n S_{A,k}(n) ≥ 0` for all `k, n ∈ ℕ`.
- **Initial intervals `{1, ..., m}`**: Closed-form periodic formulas and `Int.sign` sequences for
  `(-1)^n S_{A,0}(n)` when `A = Set.Icc 1 m` with `m` odd (period `m + 1`, nonnegative for all
  `k, n`) and `m` even (period `2(m + 1)`), plus the open eventual-periodicity conjecture
  `evenIntervalSignConjecture`.
- **Unrestricted positive integers `ℕ₊`**: Explicit evaluation `f_{ℕ₊, n}(t) = t (t + 1)^{n - 1}`
  for `n ≥ 1`, vanishing of `S_{ℕ₊, 0}(n)` for `n ≥ 2`, and sharp vanishing `S_{ℕ₊, k}(n) = 0`
  for `n > k + 1` (and `n > k + 2`).
- **Cofinite sets avoiding evens**: For `E ⊆ 2ℕ₊` and `A = ℕ₊ \ E`,
  `(-1)^n S_{A,0}(n) = c_{E'}(n) + c_{E'}(n - 1)` for `n ≥ 1` where `E' = E ∪ (E + 1)`, so
  `(-1)^n S_{A,k}(n) ≥ 0` for all `k, n ∈ ℕ`.
- **Finite sets with even elements from distinct subset sums**: When `B` is a finite set of odd
  positive integers with distinct nonempty subset sums, `(-1)^n S_{nonemptySubsetSums B, 0}(n)`
  equals the partition count `p_B(n)`, yielding a finite superset `A ⊇ B` containing an even
  element with `(-1)^n S_{A,k}(n) ≥ 0` for all `k, n`.
- **Section 4 optimality and counting bounds**: Optimality of `Set.Icc 1 (m + 1)` for even `m ≥ 1`
  and the lower bound `2^((N + 1) / 2) ≤ nonnegSignSubsetCount N`.

## Main declarations

- `Combinatorics.altMomentSum_zero_of_forall_odd`, `Combinatorics.nonneg_altSign_of_forall_odd`.
- `Combinatorics.one_sub_X_mul_charSeries_Icc_one`,
  `Combinatorics.altSign_Icc_one_of_odd`, `Combinatorics.periodic_altSign_Icc_one_of_odd`,
  `Combinatorics.sign_altSign_Icc_one_of_odd`,
  `Combinatorics.periodic_sign_altSign_Icc_one_of_odd`,
  `Combinatorics.nonneg_altSign_Icc_one_of_odd`,
  `Combinatorics.altSign_Icc_one_of_even`, `Combinatorics.periodic_altSign_Icc_one_of_even`,
  `Combinatorics.sign_altSign_Icc_one_of_even`,
  `Combinatorics.periodic_sign_altSign_Icc_one_of_even`.
- `Combinatorics.evenIntervalSignConjecture`, `Combinatorics.evenIntervalSignConjecture_def`,
  `Combinatorics.evenIntervalSignConjecture_iff`.
- `Combinatorics.one_sub_X_mul_charSeries_Ici_one`, `Combinatorics.compBivarSeries_Ici_one_mul`,
  `Combinatorics.compPoly_Ici_one_of_one_le`, `Combinatorics.altMomentSum_zero_Ici_one_zero`,
  `Combinatorics.altMomentSum_zero_Ici_one_one`,
  `Combinatorics.altMomentSum_zero_Ici_one_of_two_le`,
  `Combinatorics.altMomentSum_Ici_one_eq_zero_of_add_one_lt`,
  `Combinatorics.altMomentSum_Ici_one_eq_zero_of_add_two_lt`.
- `Combinatorics.altSign_sdiff_even_eq_compCount`, `Combinatorics.nonneg_altSign_sdiff_even`.
- `Combinatorics.nonemptySubsetSums`, `Combinatorics.nonemptySubsetSums_def`,
  `Combinatorics.mem_nonemptySubsetSums_iff`,
  `Combinatorics.altSign_nonemptySubsetSums_eq_partCount`,
  `Combinatorics.exists_finite_even_nonneg_altSign_of_odd`,
  `Combinatorics.exists_finite_even_nonneg_altSign_of_odd_set`.
- `Combinatorics.optimal_extension_Icc_of_even`, `Combinatorics.nonnegSignSubsetCount`,
  `Combinatorics.nonnegSignSubsetCount_def`, `Combinatorics.two_pow_le_nonnegSignSubsetCount`.

## Source correspondence

Source file: `main.tex` (`arXiv:2401.17386`),
Section 3 (lines 303–419) and Section 4 (lines 482–516):

- Corollary 3.1 (lines 303–312): `Combinatorics.altMomentSum_zero_of_forall_odd`,
  `Combinatorics.nonneg_altSign_of_forall_odd`.
- Proposition 3.3 (lines 322–361): `Combinatorics.one_sub_X_mul_charSeries_Icc_one`,
  `Combinatorics.altSign_Icc_one_of_odd`, `Combinatorics.periodic_altSign_Icc_one_of_odd`,
  `Combinatorics.sign_altSign_Icc_one_of_odd`,
  `Combinatorics.periodic_sign_altSign_Icc_one_of_odd`,
  `Combinatorics.nonneg_altSign_Icc_one_of_odd`,
  `Combinatorics.altSign_Icc_one_of_even`, `Combinatorics.periodic_altSign_Icc_one_of_even`,
  `Combinatorics.sign_altSign_Icc_one_of_even`,
  `Combinatorics.periodic_sign_altSign_Icc_one_of_even`.
- Line 366: `Combinatorics.evenIntervalSignConjecture`.
- Lines 376–383: `Combinatorics.one_sub_X_mul_charSeries_Ici_one`,
  `Combinatorics.compBivarSeries_Ici_one_mul`, `Combinatorics.compPoly_Ici_one_of_one_le`,
  `Combinatorics.altMomentSum_zero_Ici_one_zero`, `Combinatorics.altMomentSum_zero_Ici_one_one`,
  `Combinatorics.altMomentSum_zero_Ici_one_of_two_le`,
  `Combinatorics.altMomentSum_Ici_one_eq_zero_of_add_one_lt`,
  `Combinatorics.altMomentSum_Ici_one_eq_zero_of_add_two_lt`.
- Theorem 3.7 (lines 389–404): `Combinatorics.altSign_sdiff_even_eq_compCount`,
  `Combinatorics.nonneg_altSign_sdiff_even`.
- Theorem 3.8 (lines 408–419): `Combinatorics.nonemptySubsetSums`,
  `Combinatorics.altSign_nonemptySubsetSums_eq_partCount`,
  `Combinatorics.exists_finite_even_nonneg_altSign_of_odd`,
  `Combinatorics.exists_finite_even_nonneg_altSign_of_odd_set`.
- Line 482: `Combinatorics.optimal_extension_Icc_of_even`.
- Lines 512, 516: `Combinatorics.nonnegSignSubsetCount`,
  `Combinatorics.two_pow_le_nonnegSignSubsetCount`.
-/

public section

open scoped Finset Polynomial PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2401_17386.Combinatorics

private lemma one_add_rescale_neg_one_charSeries_mul_altSignSeries (A : Set ℕ) :
    (1 + PowerSeries.rescale (-1 : ℤ) (charSeries ℤ A)) *
        PowerSeries.mk (fun n ↦ (-1 : ℤ) ^ n * altMomentSum A 0 n) = 1 := by
  have h := one_sub_C_mul_charSeries_mul_map_compBivarSeries ℤ A (-1)
  rw [map_evalRingHom_neg_one_compBivarSeries, map_neg, map_one, neg_mul, one_mul,
    sub_neg_eq_add] at h
  simp only [Int.cast_id] at h
  have hr := congrArg (PowerSeries.rescale (-1 : ℤ)) h
  rw [map_mul, map_add, map_one] at hr
  have hmk :
      PowerSeries.rescale (-1 : ℤ) (PowerSeries.mk fun n ↦ altMomentSum A 0 n) =
        PowerSeries.mk fun n ↦ (-1 : ℤ) ^ n * altMomentSum A 0 n := by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_comm]
  rwa [hmk] at hr

/-! ### Odd sets -/

section OddSets

/-- For any set `A` of odd natural numbers and any `n : ℕ`,
`(-1)^n * S_{A,0}(n) = c_A(n)`. -/
theorem altMomentSum_zero_of_forall_odd {A : Set ℕ} (hA : ∀ a ∈ A, Odd a) (n : ℕ) :
    (-1 : ℤ) ^ n * altMomentSum A 0 n = (compCount A n : ℤ) := by
  have hE : evenPart A = ∅ := by
    ext a
    simp only [mem_evenPart_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨ha, hmod⟩
    obtain ⟨k, hk⟩ := hA a ha
    omega
  have hneg := compPoly_eval_neg_of_evenPart_eq_empty ℤ hE n 1
  rw [← altMomentSum_zero_eq_eval_neg_one (R := ℤ), compPoly_eval_one, Int.cast_id] at hneg
  rw [hneg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- If every element of `A : Set ℕ` is odd, then `(-1)^n * S_{A,k}(n) ≥ 0` for all `k, n`. -/
theorem nonneg_altSign_of_forall_odd {A : Set ℕ} (hA : ∀ a ∈ A, Odd a) (k n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n * altMomentSum A k n :=
  nonneg_altSign_of_forall_zero
    (fun m ↦ by rw [altMomentSum_zero_of_forall_odd hA m]; exact Int.natCast_nonneg _) n k

end OddSets

/-! ### Initial intervals `{1, ..., m}` -/

section InitialIntervals

/-- Characteristic series identity for `Set.Icc 1 m`:
`(1 - X) * charSeries R (Set.Icc 1 m) = X - X ^ (m + 1)`. -/
theorem one_sub_X_mul_charSeries_Icc_one (R : Type*) [Ring R] (m : ℕ) :
    (1 - PowerSeries.X) * charSeries R (Set.Icc 1 m) =
      PowerSeries.X - PowerSeries.X ^ (m + 1) := by
  ext n
  rw [sub_mul, one_mul, map_sub, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  rcases n with _ | _ | j
  · simp [PowerSeries.coeff_zero_X_mul, coeff_charSeries]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_charSeries, sub_zero, coeff_charSeries]
    simp only [Set.mem_Icc, le_refl, true_and, ↓reduceIte]
    split_ifs <;> simp <;> omega
  · rw [PowerSeries.coeff_succ_X_mul, coeff_charSeries, coeff_charSeries]
    simp only [Set.mem_Icc]
    split_ifs <;> simp <;> omega

private lemma gf_Icc_one (m : ℕ) :
    (1 - (-1 : ℤ⟦X⟧) ^ (m + 1) * PowerSeries.X ^ (m + 1)) *
        PowerSeries.mk (fun n ↦ (-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) 0 n) =
      1 + PowerSeries.X := by
  have h1 := congrArg (PowerSeries.rescale (-1 : ℤ)) (one_sub_X_mul_charSeries_Icc_one ℤ m)
  rw [map_mul, map_sub, map_sub, map_one, map_pow, PowerSeries.rescale_X, map_neg, map_one,
    neg_mul, one_mul, sub_neg_eq_add] at h1
  have hpow : (-PowerSeries.X : ℤ⟦X⟧) ^ (m + 1) =
      (-1 : ℤ⟦X⟧) ^ (m + 1) * PowerSeries.X ^ (m + 1) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [hpow] at h1
  have h2 :
      (1 + PowerSeries.X) *
          (1 + PowerSeries.rescale (-1 : ℤ) (charSeries ℤ (Set.Icc 1 m))) =
        1 - (-1 : ℤ⟦X⟧) ^ (m + 1) * PowerSeries.X ^ (m + 1) := by
    rw [mul_add, mul_one, h1]
    ring
  calc
    (1 - (-1 : ℤ⟦X⟧) ^ (m + 1) * PowerSeries.X ^ (m + 1)) *
        PowerSeries.mk (fun n ↦ (-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) 0 n)
      = (1 + PowerSeries.X) *
          ((1 + PowerSeries.rescale (-1 : ℤ) (charSeries ℤ (Set.Icc 1 m))) *
            PowerSeries.mk (fun n ↦ (-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) 0 n)) := by
          rw [← h2, mul_assoc]
    _ = 1 + PowerSeries.X := by
          rw [one_add_rescale_neg_one_charSeries_mul_altSignSeries, mul_one]

private lemma altSign_Icc_one_lt {m s : ℕ} (hs : s < m + 1) :
    (-1 : ℤ) ^ s * altMomentSum (Set.Icc 1 m) 0 s = if s < 2 then 1 else 0 := by
  have hc := congrArg (PowerSeries.coeff s) (gf_Icc_one m)
  rw [sub_mul, one_mul, map_sub, mul_assoc,
    show (-1 : ℤ⟦X⟧) ^ (m + 1) = PowerSeries.C ((-1 : ℤ) ^ (m + 1)) by simp,
    PowerSeries.coeff_C_mul] at hc
  simp only [PowerSeries.coeff_X_pow_mul', ite_eq_right (Nat.not_le_of_gt hs), mul_zero,
    sub_zero, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_mk] at hc
  rw [hc]
  rcases s with _ | _ | s <;> simp

/-- Periodicity of `fun n ↦ (-1)^n * S_{{1,...,m}, 0}(n)` with period `m + 1` when `m` is odd. -/
theorem periodic_altSign_Icc_one_of_odd {m : ℕ} (hm : Odd m) :
    Function.Periodic (fun n ↦ (-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) 0 n) (m + 1) := by
  have hm1 : 1 ≤ m := hm.pos
  have hev : (-1 : ℤ⟦X⟧) ^ (m + 1) = 1 := (hm.add_one).neg_one_pow
  have hgf := gf_Icc_one m
  rw [hev, one_mul] at hgf
  intro n
  have hc := congrArg (PowerSeries.coeff (n + (m + 1))) hgf
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hc
  rw [ite_eq_right (by omega : n + (m + 1) ≠ 0), ite_eq_right (by omega : n + (m + 1) ≠ 1),
    add_zero] at hc
  exact sub_eq_zero.mp hc

/-- Closed-form periodic evaluation of `(-1)^n * S_{{1,...,m}, 0}(n)` when `m` is odd. -/
theorem altSign_Icc_one_of_odd {m : ℕ} (hm : Odd m) (n : ℕ) :
    (-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) 0 n = if n % (m + 1) < 2 then 1 else 0 := by
  have hm1 : 1 ≤ m := hm.pos
  rw [← (periodic_altSign_Icc_one_of_odd hm).map_mod_nat n]
  exact altSign_Icc_one_lt (Nat.mod_lt n (by omega))

/-- Exact sign formula for `(-1)^n * S_{{1,...,m}, 0}(n)` when `m` is odd. -/
theorem sign_altSign_Icc_one_of_odd {m : ℕ} (hm : Odd m) (n : ℕ) :
    Int.sign ((-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) 0 n) =
      if n % (m + 1) < 2 then 1 else 0 := by
  rw [altSign_Icc_one_of_odd hm n]
  split_ifs <;> decide

/-- Periodicity of `fun n ↦ Int.sign ((-1)^n * S_{{1,...,m}, 0}(n))` with period `m + 1` when
`m` is odd. -/
theorem periodic_sign_altSign_Icc_one_of_odd {m : ℕ} (hm : Odd m) :
    Function.Periodic
      (fun n ↦ Int.sign ((-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) 0 n)) (m + 1) :=
  (periodic_altSign_Icc_one_of_odd hm).comp Int.sign

/-- For odd `m` and `A = Set.Icc 1 m`, `(-1)^n * S_{A,k}(n) ≥ 0` for all `k, n : ℕ`. -/
theorem nonneg_altSign_Icc_one_of_odd {m : ℕ} (hm : Odd m) (k n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) k n := by
  refine nonneg_altSign_of_forall_zero (fun r ↦ ?_) n k
  rw [altSign_Icc_one_of_odd hm r]
  split_ifs <;> decide

private lemma antiperiodic_altSign_Icc_one_of_even {m : ℕ} (hm1 : 1 ≤ m) (hm : Even m) (n : ℕ) :
    (-1 : ℤ) ^ (n + (m + 1)) * altMomentSum (Set.Icc 1 m) 0 (n + (m + 1)) =
      -((-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) 0 n) := by
  have hm2 : 2 ≤ m := by rcases hm with ⟨k, rfl⟩; omega
  have hodd : (-1 : ℤ⟦X⟧) ^ (m + 1) = -1 := (hm.add_one).neg_one_pow
  have hgf := gf_Icc_one m
  rw [hodd, neg_mul, one_mul, sub_neg_eq_add] at hgf
  have hc := congrArg (PowerSeries.coeff (n + (m + 1))) hgf
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hc
  rw [ite_eq_right (by omega : n + (m + 1) ≠ 0), ite_eq_right (by omega : n + (m + 1) ≠ 1),
    add_zero] at hc
  exact eq_neg_of_add_eq_zero_left hc

/-- Periodicity of `fun n ↦ (-1)^n * S_{{1,...,m}, 0}(n)` with period `2 * (m + 1)` when `m ≥ 1`
is even. -/
theorem periodic_altSign_Icc_one_of_even {m : ℕ} (hm1 : 1 ≤ m) (hm : Even m) :
    Function.Periodic (fun n ↦ (-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) 0 n) (2 * (m + 1)) := by
  intro n
  dsimp only
  have h2 : n + 2 * (m + 1) = (n + (m + 1)) + (m + 1) := by omega
  rw [h2, antiperiodic_altSign_Icc_one_of_even hm1 hm, antiperiodic_altSign_Icc_one_of_even hm1 hm,
    neg_neg]

/-- Closed-form periodic evaluation of `(-1)^n * S_{{1,...,m}, 0}(n)` when `m ≥ 1` is even. -/
theorem altSign_Icc_one_of_even {m : ℕ} (hm1 : 1 ≤ m) (hm : Even m) (n : ℕ) :
    (-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) 0 n =
      if n % (2 * (m + 1)) < 2 then 1
      else if m + 1 ≤ n % (2 * (m + 1)) ∧ n % (2 * (m + 1)) ≤ m + 2 then -1 else 0 := by
  have hm2 : 2 ≤ m := by rcases hm with ⟨k, rfl⟩; omega
  rw [← (periodic_altSign_Icc_one_of_even hm1 hm).map_mod_nat n]
  set r := n % (2 * (m + 1))
  have hr : r < 2 * (m + 1) := Nat.mod_lt n (by omega)
  by_cases hlt : r < m + 1
  · rw [altSign_Icc_one_lt hlt]
    split_ifs <;> first | rfl | omega
  · have hge : m + 1 ≤ r := Nat.le_of_not_gt hlt
    have hrr : r = (r - (m + 1)) + (m + 1) := by omega
    rw [hrr, antiperiodic_altSign_Icc_one_of_even hm1 hm, ← hrr,
      altSign_Icc_one_lt (by omega : r - (m + 1) < m + 1)]
    rw [ite_eq_right (by omega : ¬ (r < 2))]
    by_cases h2 : r - (m + 1) < 2
    · rw [ite_eq_left h2, ite_eq_left (⟨hge, by omega⟩ : m + 1 ≤ r ∧ r ≤ m + 2)]
    · rw [ite_eq_right h2, ite_eq_right (by omega : ¬ (m + 1 ≤ r ∧ r ≤ m + 2)), neg_zero]

/-- Exact sign formula for `(-1)^n * S_{{1,...,m}, 0}(n)` when `m ≥ 1` is even. -/
theorem sign_altSign_Icc_one_of_even {m : ℕ} (hm1 : 1 ≤ m) (hm : Even m) (n : ℕ) :
    Int.sign ((-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) 0 n) =
      if n % (2 * (m + 1)) < 2 then 1
      else if m + 1 ≤ n % (2 * (m + 1)) ∧ n % (2 * (m + 1)) ≤ m + 2 then -1 else 0 := by
  rw [altSign_Icc_one_of_even hm1 hm n]
  split_ifs <;> decide

/-- Periodicity of `fun n ↦ Int.sign ((-1)^n * S_{{1,...,m}, 0}(n))` with period `2 * (m + 1)`
when `m ≥ 1` is even. -/
theorem periodic_sign_altSign_Icc_one_of_even {m : ℕ} (hm1 : 1 ≤ m) (hm : Even m) :
    Function.Periodic
      (fun n ↦ Int.sign ((-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) 0 n)) (2 * (m + 1)) :=
  (periodic_altSign_Icc_one_of_even hm1 hm).comp Int.sign

end InitialIntervals

/-! ### Open conjecture on eventual sign periodicity for even intervals -/

section EvenIntervalConjecture

/-- Open conjecture on eventual sign periodicity for `A = Set.Icc 1 m` with `1 ≤ m` even:
for every `k : ℕ`, `n ↦ Int.sign ((-1)^n * S_{A,k}(n))` is eventually periodic of period
`2 * (m + 1)`, and for `k ≥ 2 * (m + 1)` eventually equals the repeating block
`(1_{m+1}, (-1)_{m+1})` up to cyclic shift (equivalently, from some threshold `N` onward,
`Int.sign ((-1)^n * S_{A,k}(n)) = if (n - N) % (2 * (m + 1)) < m + 1 then 1 else -1`). -/
@[expose] def evenIntervalSignConjecture (m : ℕ) : Prop :=
  1 ≤ m → Even m → ∀ k : ℕ,
    (∃ N : ℕ, ∀ n, N ≤ n →
      Int.sign ((-1 : ℤ) ^ (n + 2 * (m + 1)) *
          altMomentSum (Set.Icc 1 m) k (n + 2 * (m + 1))) =
        Int.sign ((-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) k n)) ∧
    (2 * (m + 1) ≤ k → ∃ N : ℕ, ∀ n, N ≤ n →
      Int.sign ((-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) k n) =
        if (n - N) % (2 * (m + 1)) < m + 1 then 1 else -1)

/-- Definitional unfolding of `Combinatorics.evenIntervalSignConjecture`. -/
theorem evenIntervalSignConjecture_def (m : ℕ) :
    evenIntervalSignConjecture m =
      (1 ≤ m → Even m → ∀ k : ℕ,
        (∃ N : ℕ, ∀ n, N ≤ n →
          Int.sign ((-1 : ℤ) ^ (n + 2 * (m + 1)) *
              altMomentSum (Set.Icc 1 m) k (n + 2 * (m + 1))) =
            Int.sign ((-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) k n)) ∧
        (2 * (m + 1) ≤ k → ∃ N : ℕ, ∀ n, N ≤ n →
          Int.sign ((-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) k n) =
            if (n - N) % (2 * (m + 1)) < m + 1 then 1 else -1)) :=
  rfl

/-- Logical equivalence unfolding `Combinatorics.evenIntervalSignConjecture`. -/
theorem evenIntervalSignConjecture_iff (m : ℕ) :
    evenIntervalSignConjecture m ↔
      1 ≤ m → Even m → ∀ k : ℕ,
        (∃ N : ℕ, ∀ n, N ≤ n →
          Int.sign ((-1 : ℤ) ^ (n + 2 * (m + 1)) *
              altMomentSum (Set.Icc 1 m) k (n + 2 * (m + 1))) =
            Int.sign ((-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) k n)) ∧
        (2 * (m + 1) ≤ k → ∃ N : ℕ, ∀ n, N ≤ n →
          Int.sign ((-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) k n) =
            if (n - N) % (2 * (m + 1)) < m + 1 then 1 else -1) :=
  Iff.rfl

end EvenIntervalConjecture

/-! ### Unrestricted positive integers `ℕ₊ = Set.Ici 1` -/

section PositiveIntegers

/-- Characteristic series identity for `Set.Ici 1`:
`(1 - X) * charSeries R (Set.Ici 1) = X`. -/
theorem one_sub_X_mul_charSeries_Ici_one (R : Type*) [Ring R] :
    (1 - PowerSeries.X) * charSeries R (Set.Ici 1) = PowerSeries.X := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X]
  rcases n with _ | _ | j
  · simp [PowerSeries.coeff_zero_X_mul, coeff_charSeries]
  · simp [PowerSeries.coeff_succ_X_mul, coeff_charSeries]
  · simp [PowerSeries.coeff_succ_X_mul, coeff_charSeries]

/-- Functional equation for the bivariate generating series of `Set.Ici 1`:
`(1 - C (1 + t) * X) * compBivarSeries R (Set.Ici 1) = 1 - X`. -/
theorem compBivarSeries_Ici_one_mul (R : Type*) [Ring R] :
    (1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X) *
        compBivarSeries R (Set.Ici 1) =
      1 - PowerSeries.X := by
  have h1 :
      (1 - PowerSeries.X : R[X]⟦X⟧) *
          (1 - PowerSeries.C Polynomial.X * charSeries R[X] (Set.Ici 1)) =
        1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X := by
    have hcomm :
        (1 - PowerSeries.X : R[X]⟦X⟧) * PowerSeries.C Polynomial.X =
          PowerSeries.C Polynomial.X * (1 - PowerSeries.X) := by
      rw [sub_mul, one_mul, mul_sub, mul_one, (PowerSeries.commute_X _).eq]
    rw [mul_sub, mul_one, ← mul_assoc, hcomm, mul_assoc,
      one_sub_X_mul_charSeries_Ici_one R[X], map_add, map_one, add_mul, one_mul]
    abel
  calc
    (1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X) *
        compBivarSeries R (Set.Ici 1)
      = (1 - PowerSeries.X) *
          ((1 - PowerSeries.C Polynomial.X * charSeries R[X] (Set.Ici 1)) *
            compBivarSeries R (Set.Ici 1)) := by
          rw [← h1, mul_assoc]
    _ = 1 - PowerSeries.X := by
          rw [one_sub_C_X_mul_compBivarSeries, mul_one]

/-- Explicit closed form of `compPoly R (Set.Ici 1) n` for `1 ≤ n`:
`f_{ℕ₊, n}(t) = t * (t + 1)^(n - 1)`. -/
theorem compPoly_Ici_one_of_one_le (R : Type*) [Ring R] {n : ℕ} (hn : 1 ≤ n) :
    compPoly R (Set.Ici 1) n = Polynomial.X * (Polynomial.X + 1) ^ (n - 1) := by
  let a : R[X] := 1 + Polynomial.X
  let G : R[X]⟦X⟧ := PowerSeries.mk fun k ↦ a ^ k
  have hG : G * (1 - PowerSeries.C a * PowerSeries.X) = 1 :=
    TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one a
  have hseries : compBivarSeries R (Set.Ici 1) = G * (1 - PowerSeries.X) := by
    calc
      compBivarSeries R (Set.Ici 1)
        = (G * (1 - PowerSeries.C a * PowerSeries.X)) * compBivarSeries R (Set.Ici 1) := by
            rw [hG, one_mul]
      _ = G * ((1 - PowerSeries.C a * PowerSeries.X) * compBivarSeries R (Set.Ici 1)) := by
            rw [mul_assoc]
      _ = G * (1 - PowerSeries.X) := by
            rw [compBivarSeries_Ici_one_mul]
  rcases n with _ | m
  · omega
  · have hc := congrArg (PowerSeries.coeff (m + 1)) hseries
    rw [coeff_compBivarSeries, mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X] at hc
    simp only [G, PowerSeries.coeff_mk, a] at hc
    have haX : (Polynomial.X + 1 : R[X]) = 1 + Polynomial.X := add_comm _ _
    have hcomm : Commute (1 + Polynomial.X : R[X]) Polynomial.X :=
      (Polynomial.commute_X (1 + Polynomial.X)).symm
    rw [hc, Nat.add_sub_cancel, pow_succ, mul_add, mul_one, add_sub_cancel_left, haX]
    exact hcomm.pow_left m

/-- Evaluation of `S_{ℕ₊, 0}(0) = 1`. -/
theorem altMomentSum_zero_Ici_one_zero : altMomentSum (Set.Ici 1) 0 0 = 1 := by
  simp

/-- Evaluation of `S_{ℕ₊, 0}(1) = -1`. -/
theorem altMomentSum_zero_Ici_one_one : altMomentSum (Set.Ici 1) 0 1 = -1 := by
  have h := (altMomentSum_zero_eq_eval_neg_one (R := ℤ) (Set.Ici 1) 1).symm
  rw [Int.cast_id] at h
  rw [← h, compPoly_Ici_one_of_one_le ℤ (by decide)]
  simp

/-- Vanishing of `S_{ℕ₊, 0}(n)` for `2 ≤ n`. -/
theorem altMomentSum_zero_Ici_one_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    altMomentSum (Set.Ici 1) 0 n = 0 := by
  have h := (altMomentSum_zero_eq_eval_neg_one (R := ℤ) (Set.Ici 1) n).symm
  rw [Int.cast_id] at h
  rw [← h, compPoly_Ici_one_of_one_le ℤ (by omega)]
  have hne : n - 1 ≠ 0 := by omega
  simp [hne]

/-- Sharp vanishing for `Set.Ici 1`: `S_{ℕ₊, k}(n) = 0` whenever `k + 1 < n`. -/
theorem altMomentSum_Ici_one_eq_zero_of_add_one_lt :
    ∀ {k n : ℕ}, k + 1 < n → altMomentSum (Set.Ici 1) k n = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n hkn
    cases k with
    | zero => exact altMomentSum_zero_Ici_one_of_two_le (by omega)
    | succ k' =>
      rw [altMomentSum_succ_eq_sum_choose]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hjk : j = k'
        · subst hjk
          rw [Nat.sub_zero, ih j (by omega) (by omega), mul_zero, zero_mul]
        · have hne : k' - j ≠ 0 := by omega
          rw [altMomentSum_zero_right, ite_eq_right hne, mul_zero]
      · by_cases hleft : j + 1 < n - i
        · rw [ih j (by omega) hleft, mul_zero, zero_mul]
        · have hright : (k' - j) + 1 < i := by omega
          rw [ih (k' - j) (by omega) hright, mul_zero]

/-- Vanishing for `Set.Ici 1` above `k + 2`: `S_{ℕ₊, k}(n) = 0` whenever `k + 2 < n`. -/
theorem altMomentSum_Ici_one_eq_zero_of_add_two_lt {k n : ℕ} (h : k + 2 < n) :
    altMomentSum (Set.Ici 1) k n = 0 :=
  altMomentSum_Ici_one_eq_zero_of_add_one_lt (by omega)

end PositiveIntegers

/-! ### Cofinite sets avoiding even integers -/

section CofiniteOddSets

private lemma rescale_neg_one_charSeries_of_forall_even {E : Set ℕ}
    (hE : ∀ e ∈ E, 1 ≤ e ∧ Even e) :
    PowerSeries.rescale (-1 : ℤ) (charSeries ℤ E) = charSeries ℤ E := by
  classical
  ext n
  rw [PowerSeries.coeff_rescale, coeff_charSeries]
  split_ifs with hn
  · rw [(hE n hn.2).2.neg_one_pow, one_mul]
  · rw [mul_zero]

private lemma X_mul_charSeries_of_one_le {E : Set ℕ} (hE : ∀ e ∈ E, 1 ≤ e) :
    PowerSeries.X * charSeries ℤ E = charSeries ℤ ((· + 1) '' E) := by
  classical
  ext n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_X_mul, coeff_charSeries]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_charSeries, coeff_charSeries]
    have hiff : (1 ≤ k ∧ k ∈ E) ↔ (1 ≤ k + 1 ∧ k + 1 ∈ (· + 1) '' E) := by
      constructor
      · rintro ⟨_, hk⟩
        exact ⟨by omega, k, hk, rfl⟩
      · rintro ⟨_, e, he, heq⟩
        have hke : k = e := Nat.succ_inj.mp heq.symm
        subst hke
        exact ⟨hE k he, he⟩
    simp [hiff]

/-- Exact composition-count formula for `A = Set.Ici 1 \ E` when `E ⊆ 2ℕ₊`: for `1 ≤ n`,
`(-1)^n * S_{A, 0}(n) = c_{E'}(n) + c_{E'}(n - 1)` with `E' = E ∪ (· + 1) '' E`. -/
theorem altSign_sdiff_even_eq_compCount {E : Set ℕ} (hE : ∀ e ∈ E, 1 ≤ e ∧ Even e)
    {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℤ) ^ n * altMomentSum (Set.Ici 1 \ E) 0 n =
      (compCount (E ∪ (· + 1) '' E) n : ℤ) +
        (compCount (E ∪ (· + 1) '' E) (n - 1) : ℤ) := by
  let E' : Set ℕ := E ∪ (· + 1) '' E
  have hsub : E ⊆ Set.Ici 1 := fun e he ↦ (hE e he).1
  have hIci : (Set.Ici 1 \ E) ∪ E = Set.Ici 1 := Set.sdiff_union_of_subset hsub
  have hchar_sdiff :
      charSeries ℤ (Set.Ici 1 \ E) = charSeries ℤ (Set.Ici 1) - charSeries ℤ E := by
    have hdisj : Disjoint (Set.Ici 1 \ E) E := disjoint_sdiff_self_left
    have hu := charSeries_union_of_disjoint ℤ hdisj
    rw [hIci] at hu
    exact eq_sub_of_add_eq hu.symm
  have hdisjE : Disjoint E ((· + 1) '' E) := by
    refine Set.disjoint_left.mpr fun x hxE hxS ↦ ?_
    rcases hxS with ⟨e, he, rfl⟩
    have hx_ev : Even (e + 1) := (hE (e + 1) hxE).2
    have he_ev : Even e := (hE e he).2
    rcases hx_ev with ⟨a, ha⟩
    rcases he_ev with ⟨b, hb⟩
    omega
  have hchar_E' : charSeries ℤ E' = (1 + PowerSeries.X) * charSeries ℤ E := by
    dsimp only [E']
    rw [charSeries_union_of_disjoint ℤ hdisjE,
      ← X_mul_charSeries_of_one_le (fun e he ↦ (hE e he).1), add_mul, one_mul]
  have hres_Ici :
      (1 + PowerSeries.X) * PowerSeries.rescale (-1 : ℤ) (charSeries ℤ (Set.Ici 1)) =
        -PowerSeries.X := by
    have h := congrArg (PowerSeries.rescale (-1 : ℤ)) (one_sub_X_mul_charSeries_Ici_one ℤ)
    simpa [map_mul, map_sub, map_one, PowerSeries.rescale_X, sub_neg_eq_add] using h
  have hmain :
      (1 + PowerSeries.X) *
          (1 + PowerSeries.rescale (-1 : ℤ) (charSeries ℤ (Set.Ici 1 \ E))) =
        1 - charSeries ℤ E' := by
    rw [hchar_sdiff, map_sub, rescale_neg_one_charSeries_of_forall_even hE, mul_add, mul_one,
      mul_sub, hres_Ici, hchar_E']
    abel
  let U : ℤ⟦X⟧ := PowerSeries.mk fun m ↦ (-1 : ℤ) ^ m * altMomentSum (Set.Ici 1 \ E) 0 m
  have hU : U = (1 + PowerSeries.X) * compSeries ℤ E' := by
    calc
      U = U * 1 := (mul_one U).symm
      _ = U * ((1 - charSeries ℤ E') * compSeries ℤ E') := by
          rw [one_sub_charSeries_mul_compSeries]
      _ = (U * ((1 + PowerSeries.X) *
            (1 + PowerSeries.rescale (-1 : ℤ) (charSeries ℤ (Set.Ici 1 \ E))))) *
            compSeries ℤ E' := by
          rw [hmain, mul_assoc]
      _ = ((1 + PowerSeries.X) *
            ((1 + PowerSeries.rescale (-1 : ℤ) (charSeries ℤ (Set.Ici 1 \ E))) * U)) *
            compSeries ℤ E' := by
          ring
      _ = (1 + PowerSeries.X) * compSeries ℤ E' := by
          rw [one_add_rescale_neg_one_charSeries_mul_altSignSeries, mul_one]
  rcases n with _ | m
  · omega
  · have hc := congrArg (PowerSeries.coeff (m + 1)) hU
    rw [PowerSeries.coeff_mk, add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
      coeff_compSeries, coeff_compSeries] at hc
    simpa only [E', Nat.add_sub_cancel] using hc

/-- If `E ⊆ 2ℕ₊`, then `(-1)^n * S_{ℕ₊ \ E, k}(n) ≥ 0` for all `k, n : ℕ`. -/
theorem nonneg_altSign_sdiff_even {E : Set ℕ} (hE : ∀ e ∈ E, 1 ≤ e ∧ Even e) (k n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n * altMomentSum (Set.Ici 1 \ E) k n := by
  refine nonneg_altSign_of_forall_zero (fun m ↦ ?_) n k
  cases m with
  | zero => simp
  | succ m =>
    rw [altSign_sdiff_even_eq_compCount hE (Nat.succ_pos m)]
    positivity

end CofiniteOddSets

/-! ### Finite sets containing even numbers from distinct subset sums -/

section FiniteOddSubsetSums

/-- The finite set of all sums of nonempty subsets of `B : Finset ℕ`. -/
@[expose] def nonemptySubsetSums (B : Finset ℕ) : Finset ℕ :=
  (B.powerset.filter Finset.Nonempty).image fun s ↦ s.sum id

/-- Definitional unfolding of `Combinatorics.nonemptySubsetSums`. -/
theorem nonemptySubsetSums_def (B : Finset ℕ) :
    nonemptySubsetSums B = (B.powerset.filter Finset.Nonempty).image fun s ↦ s.sum id :=
  rfl

/-- Membership characterization for `nonemptySubsetSums B`: `a` is the sum of a nonempty subset
`s ⊆ B`. -/
@[simp, grind =]
theorem mem_nonemptySubsetSums_iff {B : Finset ℕ} {a : ℕ} :
    a ∈ nonemptySubsetSums B ↔ ∃ s ⊆ B, s.Nonempty ∧ s.sum id = a := by
  rw [nonemptySubsetSums_def, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hs
    exact ⟨s, hs.1, hs.2, rfl⟩
  · rintro ⟨s, hsB, hsne, rfl⟩
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsB, hsne⟩, rfl⟩

private lemma one_le_of_mem_nonemptySubsetSums {B : Finset ℕ} (hB : ∀ b ∈ B, Odd b) {a : ℕ}
    (ha : a ∈ nonemptySubsetSums B) : 1 ≤ a := by
  rw [mem_nonemptySubsetSums_iff] at ha
  rcases ha with ⟨s, hsB, ⟨b, hb⟩, rfl⟩
  have hb1 : 1 ≤ b := (hB b (hsB hb)).pos
  exact hb1.trans (Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hb)

private lemma powerset_eq_insert_empty (B : Finset ℕ) :
    B.powerset = insert ∅ (B.powerset.filter Finset.Nonempty) := by
  ext s
  simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_filter]
  constructor
  · intro hs
    by_cases hne : s.Nonempty
    · exact Or.inr ⟨hs, hne⟩
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
  · rintro (rfl | ⟨hs, _⟩)
    · exact Finset.empty_subset B
    · exact hs

private lemma charSeries_nonemptySubsetSums {B : Finset ℕ} (hB : ∀ b ∈ B, Odd b)
    (hcard : (nonemptySubsetSums B).card = 2 ^ B.card - 1) :
    1 + charSeries ℤ (nonemptySubsetSums B : Set ℕ) =
      ∏ b ∈ B, (1 + PowerSeries.X ^ b : ℤ⟦X⟧) := by
  have hsplit := powerset_eq_insert_empty B
  have hnot : (∅ : Finset ℕ) ∉ B.powerset.filter Finset.Nonempty := by simp
  have hpow_card : (B.powerset.filter Finset.Nonempty).card = 2 ^ B.card - 1 := by
    have hcard_ins := congrArg Finset.card hsplit
    rw [Finset.card_powerset, Finset.card_insert_of_notMem hnot] at hcard_ins
    omega
  have hinj :
      Set.InjOn (fun s : Finset ℕ ↦ s.sum id)
        ((B.powerset.filter Finset.Nonempty : Finset (Finset ℕ)) : Set (Finset ℕ)) :=
    Finset.card_image_iff.mp (by rw [← nonemptySubsetSums_def, hcard, hpow_card])
  have hchar :
      charSeries ℤ (nonemptySubsetSums B : Set ℕ) =
        ∑ a ∈ nonemptySubsetSums B, (PowerSeries.X ^ a : ℤ⟦X⟧) := by
    classical
    ext n
    rw [coeff_charSeries, map_sum]
    simp only [PowerSeries.coeff_X_pow]
    by_cases hn : n ∈ nonemptySubsetSums B
    · have hn1 : 1 ≤ n := one_le_of_mem_nonemptySubsetSums hB hn
      rw [ite_eq_left ⟨hn1, hn⟩, Finset.sum_ite_eq, ite_eq_left hn]
    · have hnot' : ¬ (1 ≤ n ∧ n ∈ (nonemptySubsetSums B : Set ℕ)) := fun h ↦ hn h.2
      rw [ite_eq_right hnot', Finset.sum_ite_eq, ite_eq_right hn]
  have hsum :
      (∑ s ∈ B.powerset.filter Finset.Nonempty, (PowerSeries.X ^ s.sum id : ℤ⟦X⟧)) =
        ∑ a ∈ nonemptySubsetSums B, (PowerSeries.X ^ a : ℤ⟦X⟧) := by
    rw [nonemptySubsetSums_def, Finset.sum_image (fun s hs t ht hst ↦ hinj hs ht hst)]
  have hprod :
      (∏ b ∈ B, (1 + PowerSeries.X ^ b : ℤ⟦X⟧)) =
        ∑ s ∈ B.powerset, (PowerSeries.X ^ s.sum id : ℤ⟦X⟧) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact Finset.prod_pow_eq_pow_sum s id PowerSeries.X
  have hsplit_sum :
      (∑ s ∈ B.powerset, (PowerSeries.X ^ s.sum id : ℤ⟦X⟧)) =
        1 + ∑ s ∈ B.powerset.filter Finset.Nonempty, (PowerSeries.X ^ s.sum id : ℤ⟦X⟧) := by
    conv_lhs => rw [hsplit, Finset.sum_insert hnot]
    simp
  rw [hchar, ← hsum, ← hsplit_sum, hprod]

private lemma prod_one_sub_X_pow_mul_partSeries (B : Finset ℕ) (hB : ∀ b ∈ B, 1 ≤ b) :
    (∏ b ∈ B, (1 - PowerSeries.X ^ b : ℤ⟦X⟧)) * partSeries ℤ (B : Set ℕ) = 1 := by
  classical
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  let g : ℕ → ℤ⟦X⟧ := fun i ↦
    if i + 1 ∈ (B : Set ℕ) then (1 - PowerSeries.X ^ (i + 1) : ℤ⟦X⟧) else 1
  have hf := hasProd_partSeries ℤ (B : Set ℕ)
  let N : ℕ := B.sup id
  have hg_supp : ∀ i ∉ Finset.range (N + 1), g i = 1 := fun i hi ↦ by
    rw [Finset.mem_range, not_lt] at hi
    exact ite_eq_right fun hmem ↦ by
      have hle : i + 1 ≤ N := Finset.le_sup (f := id) hmem
      omega
  have hg : HasProd g (∏ i ∈ Finset.range (N + 1), g i) :=
    hasProd_prod_of_ne_finset_one hg_supp
  have hprod_eq :
      (∏ i ∈ Finset.range (N + 1), g i) = ∏ b ∈ B, (1 - PowerSeries.X ^ b : ℤ⟦X⟧) := by
    dsimp only [g]
    rw [← Finset.prod_filter]
    refine Finset.prod_bij (fun i _ ↦ i + 1) (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ by omega) (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
    have hb1 : 1 ≤ b := hB b hb
    have hbN : b ≤ N := Finset.le_sup (f := id) hb
    refine ⟨b - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    rwa [show b - 1 + 1 = b by omega]
  have hmul_prod := hf.mul hg
  rw [hprod_eq] at hmul_prod
  have hmul_one :
      HasProd (fun _ : ℕ ↦ (1 : ℤ⟦X⟧))
        (partSeries ℤ (B : Set ℕ) * ∏ b ∈ B, (1 - PowerSeries.X ^ b : ℤ⟦X⟧)) := by
    convert hmul_prod using 1
    funext i
    dsimp only [g]
    by_cases hi : i + 1 ∈ (B : Set ℕ)
    · simp only [hi, ↓reduceIte]
      have hconst : PowerSeries.constantCoeff (PowerSeries.X ^ (i + 1) : ℤ⟦X⟧) = 0 := by simp
      simpa only [pow_mul] using
        (PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hconst).symm
    · simp only [hi, ↓reduceIte, mul_one]
  have heq := hmul_one.unique hasProd_one
  rwa [mul_comm] at heq

/-- For a finite set `B` of odd positive integers with distinct nonempty subset sums,
`(-1)^n * S_{nonemptySubsetSums B, 0}(n) = p_B(n)` for every `n : ℕ`. -/
theorem altSign_nonemptySubsetSums_eq_partCount {B : Finset ℕ} (hB : ∀ b ∈ B, Odd b)
    (hcard : (nonemptySubsetSums B).card = 2 ^ B.card - 1) (n : ℕ) :
    (-1 : ℤ) ^ n * altMomentSum (nonemptySubsetSums B : Set ℕ) 0 n =
      (partCount (B : Set ℕ) n : ℤ) := by
  have hres :
      1 + PowerSeries.rescale (-1 : ℤ) (charSeries ℤ (nonemptySubsetSums B : Set ℕ)) =
        ∏ b ∈ B, (1 - PowerSeries.X ^ b : ℤ⟦X⟧) := by
    have h := congrArg (PowerSeries.rescale (-1 : ℤ)) (charSeries_nonemptySubsetSums hB hcard)
    rw [map_add, map_one, map_prod] at h
    rw [h]
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    have hpow : (-PowerSeries.X : ℤ⟦X⟧) ^ b = -PowerSeries.X ^ b := by
      rw [neg_eq_neg_one_mul, mul_pow, (hB b hb).neg_one_pow, neg_mul, one_mul]
    rw [map_add, map_one, map_pow, PowerSeries.rescale_X, map_neg, map_one, neg_mul, one_mul,
      hpow, ← sub_eq_add_neg]
  let U : ℤ⟦X⟧ :=
    PowerSeries.mk fun m ↦ (-1 : ℤ) ^ m * altMomentSum (nonemptySubsetSums B : Set ℕ) 0 m
  have hpart :
      (∏ b ∈ B, (1 - PowerSeries.X ^ b : ℤ⟦X⟧)) * partSeries ℤ (B : Set ℕ) = 1 :=
    prod_one_sub_X_pow_mul_partSeries B fun b hb ↦ (hB b hb).pos
  have hU_eq : U = partSeries ℤ (B : Set ℕ) := by
    calc
      U = U * 1 := (mul_one U).symm
      _ = U * ((∏ b ∈ B, (1 - PowerSeries.X ^ b : ℤ⟦X⟧)) * partSeries ℤ (B : Set ℕ)) := by
          rw [hpart]
      _ = ((1 + PowerSeries.rescale (-1 : ℤ)
            (charSeries ℤ (nonemptySubsetSums B : Set ℕ))) * U) * partSeries ℤ (B : Set ℕ) := by
          rw [hres]; ring
      _ = partSeries ℤ (B : Set ℕ) := by
          rw [one_add_rescale_neg_one_charSeries_mul_altSignSeries, one_mul]
  have hc := congrArg (PowerSeries.coeff n) hU_eq
  simpa only [U, PowerSeries.coeff_mk, coeff_partSeries] using hc

private lemma exists_two_le_odd_superset (B : Finset ℕ) (hB : ∀ b ∈ B, Odd b)
    (hcard : (nonemptySubsetSums B).card = 2 ^ B.card - 1) :
    ∃ B' : Finset ℕ,
      (∀ b ∈ B', Odd b) ∧
      (nonemptySubsetSums B').card = 2 ^ B'.card - 1 ∧
      B ⊆ B' ∧
      2 ≤ B'.card := by
  by_cases h2 : 2 ≤ B.card
  · exact ⟨B, hB, hcard, Finset.Subset.rfl, h2⟩
  · have hlt : B.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlt with h0 | h1
    · obtain rfl := Finset.card_eq_zero.mp h0
      refine ⟨{1, 3}, ?_, ?_, Finset.empty_subset _, by decide⟩
      · intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> decide
      · decide
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h1
      have hbod : Odd b := hB b (Finset.mem_singleton_self b)
      have hb1 : 1 ≤ b := hbod.pos
      let B' : Finset ℕ := {b, b + 2}
      have hne : b ≠ b + 2 := by omega
      have hB'card : B'.card = 2 := Finset.card_pair hne
      have hB'odd : ∀ x ∈ B', Odd x := by
        intro x hx
        simp only [B', Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hbod
        · exact hbod.add_even (by decide)
      have hsub_sums : {b, b + 2, 2 * b + 2} ⊆ nonemptySubsetSums B' := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rw [mem_nonemptySubsetSums_iff]
        rcases ha with ha | ha | ha
        · rw [ha]
          exact ⟨{b}, Finset.singleton_subset_iff.mpr (by simp [B']), ⟨b, by simp⟩, by simp⟩
        · rw [ha]
          exact ⟨{b + 2}, Finset.singleton_subset_iff.mpr (by simp [B']), ⟨b + 2, by simp⟩,
            by simp⟩
        · rw [ha]
          exact ⟨{b, b + 2}, Finset.Subset.rfl, ⟨b, by simp⟩,
            by simp [Finset.sum_pair hne]; omega⟩
      have h13 : b ∉ ({b + 2, 2 * b + 2} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have h23 : b + 2 ∉ ({2 * b + 2} : Finset ℕ) := by
        simp only [Finset.mem_singleton]; omega
      have hle_card : 3 ≤ (nonemptySubsetSums B').card := by
        calc
          3 = ({b, b + 2, 2 * b + 2} : Finset ℕ).card := by
              rw [Finset.card_insert_of_notMem h13, Finset.card_insert_of_notMem h23,
                Finset.card_singleton]
          _ ≤ (nonemptySubsetSums B').card := Finset.card_le_card hsub_sums
      have hsplit := powerset_eq_insert_empty B'
      have hnot : (∅ : Finset ℕ) ∉ B'.powerset.filter Finset.Nonempty := by simp
      have hpow_card : (B'.powerset.filter Finset.Nonempty).card = 3 := by
        have hcard_ins := congrArg Finset.card hsplit
        rw [Finset.card_powerset, Finset.card_insert_of_notMem hnot, hB'card] at hcard_ins
        omega
      have hge_card : (nonemptySubsetSums B').card ≤ 3 :=
        (Finset.card_image_le).trans hpow_card.le
      have hscard : (nonemptySubsetSums B').card = 2 ^ B'.card - 1 := by
        rw [hB'card]
        omega
      exact ⟨B', hB'odd, hscard, Finset.singleton_subset_iff.mpr (by simp [B']), by omega⟩

/-- Existence of a finite set `A : Finset ℕ` extending `B` and containing an even element such that
`(-1)^n * S_{A,k}(n) ≥ 0` for all `k, n : ℕ`, whenever `B` consists of odd integers with distinct
nonempty subset sums. -/
theorem exists_finite_even_nonneg_altSign_of_odd {B : Finset ℕ} (hB : ∀ b ∈ B, Odd b)
    (hcard : (nonemptySubsetSums B).card = 2 ^ B.card - 1) :
    ∃ A : Finset ℕ,
      (∀ a ∈ A, 1 ≤ a) ∧
      B ⊆ A ∧
      (∃ a ∈ A, Even a) ∧
      ∀ k n : ℕ, 0 ≤ (-1 : ℤ) ^ n * altMomentSum (A : Set ℕ) k n := by
  obtain ⟨B', hB'odd, hB'card, hBB', hB'2⟩ := exists_two_le_odd_superset B hB hcard
  refine ⟨nonemptySubsetSums B', ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact one_le_of_mem_nonemptySubsetSums hB'odd ha
  · intro b hb
    rw [mem_nonemptySubsetSums_iff]
    exact ⟨{b}, Finset.singleton_subset_iff.mpr (hBB' hb), ⟨b, Finset.mem_singleton_self b⟩,
      by simp⟩
  · obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B'.card)
    refine ⟨b₁ + b₂, ?_, (hB'odd b₁ hb₁).add_odd (hB'odd b₂ hb₂)⟩
    rw [mem_nonemptySubsetSums_iff]
    exact ⟨{b₁, b₂}, Finset.insert_subset_iff.mpr ⟨hb₁, Finset.singleton_subset_iff.mpr hb₂⟩,
      ⟨b₁, by simp⟩, by simp [Finset.sum_pair hne]⟩
  · intro k n
    refine nonneg_altSign_of_forall_zero (fun m ↦ ?_) n k
    rw [altSign_nonemptySubsetSums_eq_partCount hB'odd hB'card m]
    exact Int.natCast_nonneg _

/-- `Set ℕ` formulation of `exists_finite_even_nonneg_altSign_of_odd`: for any finite set
`B : Set ℕ` of odd numbers whose nonempty subset sums have cardinality `2 ^ #B - 1`, there is a
finite set `A : Set ℕ` of positive integers with `B ⊆ A`, `∃ a ∈ A, Even a`, and
`0 ≤ (-1)^n * S_{A,k}(n)` for all `k, n : ℕ`. -/
theorem exists_finite_even_nonneg_altSign_of_odd_set {B : Set ℕ} (hBfin : B.Finite)
    (hB : ∀ b ∈ B, Odd b)
    (hcard : (nonemptySubsetSums hBfin.toFinset).card = 2 ^ hBfin.toFinset.card - 1) :
    ∃ A : Set ℕ,
      A.Finite ∧
      (∀ a ∈ A, 1 ≤ a) ∧
      B ⊆ A ∧
      (∃ a ∈ A, Even a) ∧
      ∀ k n : ℕ, 0 ≤ (-1 : ℤ) ^ n * altMomentSum A k n := by
  have hBfin_odd : ∀ b ∈ hBfin.toFinset, Odd b := fun b hb ↦
    hB b (hBfin.mem_toFinset.mp hb)
  obtain ⟨A, hA1, hBA, hAev, hAnonneg⟩ := exists_finite_even_nonneg_altSign_of_odd hBfin_odd hcard
  refine ⟨(A : Set ℕ), A.finite_toSet, hA1, fun b hb ↦ ?_, hAev, hAnonneg⟩
  exact hBA (hBfin.mem_toFinset.mpr hb)

end FiniteOddSubsetSums

/-! ### Section 4 optimality and counting bounds -/

section Section4

/-- For even `m ≥ 1`, `A = Set.Icc 1 m` fails sign positivity at infinitely many indices,
whereas `B = Set.Icc 1 (m + 1) = A ∪ {m + 1}` restores sign positivity for all `k, n` while
achieving the minimal added size `#(B \ A) = 1` and minimal element `1`. -/
theorem optimal_extension_Icc_of_even {m : ℕ} (hm : 1 ≤ m) (hmeven : Even m) :
    Set.Infinite {n : ℕ | (-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) 0 n < 0} ∧
    Set.Icc 1 (m + 1) = Set.Icc 1 m ∪ {m + 1} ∧
    Set.Icc 1 m ⊆ Set.Icc 1 (m + 1) ∧
    (∀ b ∈ Set.Icc 1 (m + 1), 1 ≤ b) ∧
    1 ∈ Set.Icc 1 (m + 1) ∧
    (Set.Icc 1 (m + 1) \ Set.Icc 1 m).ncard = 1 ∧
    (∀ k n : ℕ, 0 ≤ (-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 (m + 1)) k n) ∧
    (∀ B' : Set ℕ, Set.Icc 1 m ⊆ B' →
      (∀ k n : ℕ, 0 ≤ (-1 : ℤ) ^ n * altMomentSum B' k n) →
      B' ≠ Set.Icc 1 m ∧ (B' \ Set.Icc 1 m).Nonempty ∧ 1 ∈ B' ∧
        (B'.Finite → 1 ≤ (B' \ Set.Icc 1 m).ncard)) := by
  have hm2 : 2 ≤ m := by
    rcases hmeven with ⟨k, rfl⟩
    omega
  have hval_mod : ∀ n, n % (2 * (m + 1)) = m + 1 →
      (-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) 0 n = -1 := by
    intro n hmod
    rw [altSign_Icc_one_of_even hm hmeven n, hmod]
    have hnot2 : ¬ (m + 1 < 2) := by omega
    have hcond : m + 1 ≤ m + 1 ∧ m + 1 ≤ m + 2 := ⟨le_rfl, by omega⟩
    rw [ite_eq_right hnot2, ite_eq_left hcond]
  have hinf : Set.Infinite {n : ℕ | (-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 m) 0 n < 0} := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    let n : ℕ := (N + 1) * (2 * (m + 1)) + (m + 1)
    have hgt : N < n := by dsimp [n]; nlinarith
    have hmod : n % (2 * (m + 1)) = m + 1 := by
      rw [show n = (m + 1) + (N + 1) * (2 * (m + 1)) by dsimp [n]; ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨n, by simp only [Set.mem_ofPred_eq, hval_mod n hmod]; norm_num, hgt⟩
  have hunion : Set.Icc 1 (m + 1) = Set.Icc 1 m ∪ {m + 1} := by
    ext x
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff]
    omega
  have hsub : Set.Icc 1 m ⊆ Set.Icc 1 (m + 1) := Set.Icc_subset_Icc_right (Nat.le_succ m)
  have hmin_ge : ∀ b ∈ Set.Icc 1 (m + 1), 1 ≤ b := fun _ hb ↦ hb.1
  have h1mem : (1 : ℕ) ∈ Set.Icc 1 (m + 1) := ⟨le_rfl, by omega⟩
  have hsdiff : Set.Icc 1 (m + 1) \ Set.Icc 1 m = {m + 1} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
    omega
  have hncard : (Set.Icc 1 (m + 1) \ Set.Icc 1 m).ncard = 1 := by
    rw [hsdiff, Set.ncard_singleton]
  have hposB : ∀ k n : ℕ, 0 ≤ (-1 : ℤ) ^ n * altMomentSum (Set.Icc 1 (m + 1)) k n :=
    nonneg_altSign_Icc_one_of_odd hmeven.add_one
  refine ⟨hinf, hunion, hsub, hmin_ge, h1mem, hncard, hposB, fun B' hsubB' hposB' ↦ ?_⟩
  have hne : B' ≠ Set.Icc 1 m := by
    rintro rfl
    have hval := hval_mod (m + 1) (Nat.mod_eq_of_lt (by omega))
    linarith [hposB' 0 (m + 1)]
  have hnonempty : (B' \ Set.Icc 1 m).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    rw [Set.sdiff_eq_empty] at hemp
    exact hne (Set.Subset.antisymm hemp hsubB')
  have h1B' : (1 : ℕ) ∈ B' := hsubB' ⟨le_rfl, hm⟩
  refine ⟨hne, hnonempty, h1B', fun hfin ↦ ?_⟩
  exact (Set.ncard_pos hfin.sdiff).mpr hnonempty

/-- The number `F(N)` of subsets `A ⊆ {1, ..., N}` satisfying `0 ≤ (-1)^n * S_{A,k}(n)` for all
`k, n : ℕ`. -/
@[expose] noncomputable def nonnegSignSubsetCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).powerset.filter
    fun (A : Finset ℕ) ↦ ∀ k n : ℕ, 0 ≤ (-1 : ℤ) ^ n * altMomentSum (A : Set ℕ) k n).card

/-- Definitional unfolding of `Combinatorics.nonnegSignSubsetCount`. -/
theorem nonnegSignSubsetCount_def (N : ℕ) :
    nonnegSignSubsetCount N = by
      classical
      exact ((Finset.Icc 1 N).powerset.filter
        fun (A : Finset ℕ) ↦ ∀ k n : ℕ, 0 ≤ (-1 : ℤ) ^ n * altMomentSum (A : Set ℕ) k n).card :=
  rfl

/-- Lower bound `2 ^ ((N + 1) / 2) ≤ F(N)` obtained from subsets of odd integers in
`{1, ..., N}`. -/
theorem two_pow_le_nonnegSignSubsetCount (N : ℕ) :
    2 ^ ((N + 1) / 2) ≤ nonnegSignSubsetCount N := by
  classical
  let O : Finset ℕ := (Finset.Icc 1 N).filter Odd
  have hOcard : O.card = (N + 1) / 2 := by
    rw [← Finset.card_range ((N + 1) / 2)]
    symm
    refine Finset.card_bij (fun i _ ↦ 2 * i + 1) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨i, by omega⟩⟩
    · intro i₁ _ i₂ _ h
      omega
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      rcases ha.2 with ⟨i, rfl⟩
      refine ⟨i, Finset.mem_range.mpr (by omega), by omega⟩
  have hsub : O.powerset ⊆ (Finset.Icc 1 N).powerset.filter
      fun (A : Finset ℕ) ↦ ∀ k n : ℕ, 0 ≤ (-1 : ℤ) ^ n * altMomentSum (A : Set ℕ) k n := by
    intro A hA
    rw [Finset.mem_powerset] at hA
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hA.trans (Finset.filter_subset _ _), fun k n ↦ ?_⟩
    refine nonneg_altSign_of_forall_odd (fun a ha ↦ ?_) k n
    have haO : a ∈ O := hA (Finset.mem_coe.mp ha)
    exact (Finset.mem_filter.mp haO).2
  calc
    2 ^ ((N + 1) / 2) = O.powerset.card := by rw [Finset.card_powerset, hOcard]
    _ ≤ nonnegSignSubsetCount N := by
      rw [nonnegSignSubsetCount_def]
      exact Finset.card_le_card hsub

end Section4

end Papers.arxiv_2401_17386.Combinatorics
