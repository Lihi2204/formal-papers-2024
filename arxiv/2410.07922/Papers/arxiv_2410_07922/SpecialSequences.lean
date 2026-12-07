module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Solutions for $k$-generalized
   Fibonacci numbers using Fuss-Catalan numbers", arXiv:2410.07922 (v4),
   https://arxiv.org/abs/2410.07922v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07922.MultinomialApplications
public import PaperLib.NumberTheory.Real.SupergoldenRatio
public import PaperLib.Combinatorics.Enumerative.Padovan
public import PaperLib.Combinatorics.Enumerative.Perrin

/-!
# Special Recurrence Sequences: Narayana, Padovan, and Perrin Numbers

This module formalizes Sections 9.4--9.6 of S. R. Mane, *Solutions for $k$-generalized Fibonacci
numbers using Fuss-Catalan numbers* (`arXiv:2410.07922v4`):

* **Section 9.4 (Narayana sequence)**: `genRecurrence_narayana_eq`,
  `narayanaSeq`, `narayanaSeq_eq_basis_combo`, `narayanaSeq_eq_basis_last`,
  `narayanaBasis_last_eq_sum_choose`, `narayanaSeq_eq_sum_choose`, and `narayanaSeq_values`.
* **Section 9.5 (Padovan sequence)**:
  `padovanSeq`, canonical bridges `padovanSeq_eq_padovan_add_five` and
  `mk_padovanSeq_eq_padovanSeries` to `Nat.padovan` and `PowerSeries.padovanSeries`,
  `padovanSeq_eq_basis_combo`, `padovanSeq_eq_basis_last`, `basisGenSeq_padovan_eq_multinomial`,
  `padovanSeq_eq_multinomial`, and `padovanSeq_values`.
* **Section 9.6 (Perrin sequence)**: `perrinSeq`, canonical bridges
  `perrinSeq_eq_perrin` and `mk_perrinSeq_eq_perrinSeries` to `Nat.perrin` and
  `PowerSeries.perrinSeries`, `perrinSeq_eq_basis_combo`, `perrinSeq_eq_sub_basis_last`,
  `perrinSeq_eq_padovan_combo`, and `perrinSeq_values`.

## Main declarations

* `Papers.arxiv_2410_07922.narayanaSeq`,
  `Papers.arxiv_2410_07922.narayanaSeq_eq_basis_combo`,
  `Papers.arxiv_2410_07922.narayanaSeq_eq_sum_choose`,
  `Papers.arxiv_2410_07922.padovanSeq`,
  `Papers.arxiv_2410_07922.padovanSeq_eq_padovan_add_five`,
  `Papers.arxiv_2410_07922.mk_padovanSeq_eq_padovanSeries`,
  `Papers.arxiv_2410_07922.padovanSeq_eq_basis_combo`,
  `Papers.arxiv_2410_07922.padovanSeq_eq_multinomial`,
  `Papers.arxiv_2410_07922.perrinSeq`,
  `Papers.arxiv_2410_07922.perrinSeq_eq_perrin`,
  `Papers.arxiv_2410_07922.mk_perrinSeq_eq_perrinSeries`,
  `Papers.arxiv_2410_07922.perrinSeq_eq_padovan_combo`

## Source correspondence

* `\label{eq:Narayana_rec}` (Section 9.4): `genRecurrence_narayana_eq`, `narayanaSeq`,
  `narayanaSeq_eq_basis_combo`, `narayanaSeq_eq_basis_last`, `narayanaSeq_eq_sum_choose`
* `\label{eq:Padovan_rec}`, `\label{eq:F_Padovan}` (Section 9.5): `padovanSeq`,
  `padovanSeq_eq_padovan_add_five`, `mk_padovanSeq_eq_padovanSeries`,
  `padovanSeq_eq_basis_combo`, `padovanSeq_eq_basis_last`, `basisGenSeq_padovan_eq_multinomial`,
  `padovanSeq_eq_multinomial`
* `\label{eq:Perrin_rec}` (Section 9.6): `perrinSeq`, `perrinSeq_eq_perrin`,
  `mk_perrinSeq_eq_perrinSeries`, `perrinSeq_eq_basis_combo`, `perrinSeq_eq_sub_basis_last`,
  `perrinSeq_eq_padovan_combo`

## Formalization Notes

None.
-/

public section

open Finset Polynomial
open scoped Nat PowerSeries

namespace Papers.arxiv_2410_07922

private lemma genRecurrence_three_coeff_sum {R : Type*} [CommSemiring R]
    (b0 b1 b2 : R) (u : ℕ → R) (n : ℕ) :
    ∑ j : Fin 3, (![b0, b1, b2] : Fin 3 → R) j * u (n + 3 - 1 - j.1) =
      b0 * u (n + 2) + b1 * u (n + 1) + b2 * u n := by
  have h0 : (![b0, b1, b2] : Fin 3 → R) 0 = b0 := rfl
  have h1 : (![b0, b1, b2] : Fin 3 → R) 1 = b1 := rfl
  have h2 : (![b0, b1, b2] : Fin 3 → R) 2 = b2 := rfl
  rw [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2,
    show n + 3 - 1 - 0 = n + 2 by omega, show n + 3 - 1 - 1 = n + 1 by omega,
    show n + 3 - 1 - 2 = n by omega]

private lemma genSeq_three_eq_of_init {R : Type*} [CommSemiring R]
    (β γ : Fin 3 → R) (u : ℕ → R)
    (hu : ∀ n : ℕ, u (n + 3) = ∑ j : Fin 3, β j * u (n + 3 - 1 - j.1))
    (h0 : u 0 = γ 0) (h1 : u 1 = γ 1) (h2 : u 2 = γ 2) (n : ℕ) :
    u n = genSeq β γ n := by
  have hu_sol : (genRecurrence β).IsSolution u :=
    (isSolution_genRecurrence_iff β u).mpr hu
  have hinit : ∀ j : Fin (genRecurrence β).order, u j = γ j := fun j ↦ by
    fin_cases j <;> simp [h0, h1, h2]
  rw [genSeq_def]
  exact (genRecurrence β).eq_mk_of_is_sol_of_eq_init hu_sol hinit n

/-! ### 1. Narayana sequence (Section 9.4) -/

section Narayana

/-- The order-3 Narayana recurrence matches `LinearRecurrence.narayanaRec` from
`PaperLib.NumberTheory.Real.SupergoldenRatio`. -/
theorem genRecurrence_narayana_eq (R : Type*) [CommSemiring R] :
    genRecurrence (![1, 0, 1] : Fin 3 → R) = LinearRecurrence.narayanaRec R := by
  have hcoeffs : (fun i : Fin 3 ↦ (![1, 0, 1] : Fin 3 → R) i.rev) = ![1, 0, 1] := by
    ext i; fin_cases i <;> rfl
  rw [genRecurrence_def, LinearRecurrence.narayanaRec_def, hcoeffs]

/-- The Narayana sequence $N(n)$ (`\label{eq:Narayana_rec}` of `arXiv:2410.07922v4`):
$N(0) = N(1) = N(2) = 1$, $N(n) = N(n - 1) + N(n - 3)$ for $n \ge 3$. -/
@[expose]
noncomputable def narayanaSeq (R : Type*) [CommSemiring R] : ℕ → R :=
  (LinearRecurrence.narayanaRec R).mkSol ![1, 1, 1]

/-- Definitional unfolding of `narayanaSeq`. -/
theorem narayanaSeq_def (R : Type*) [CommSemiring R] :
    narayanaSeq R = (LinearRecurrence.narayanaRec R).mkSol ![1, 1, 1] := rfl

/-- Initial values $N(0) = N(1) = N(2) = 1$. -/
@[simp]
theorem narayanaSeq_init (R : Type*) [CommSemiring R] :
    narayanaSeq R 0 = 1 ∧ narayanaSeq R 1 = 1 ∧ narayanaSeq R 2 = 1 := by
  rw [narayanaSeq_def]
  have h0 := (LinearRecurrence.narayanaRec R).mkSol_eq_init ![1, 1, 1] ⟨0, by simp⟩
  have h1 := (LinearRecurrence.narayanaRec R).mkSol_eq_init ![1, 1, 1] ⟨1, by simp⟩
  have h2 := (LinearRecurrence.narayanaRec R).mkSol_eq_init ![1, 1, 1] ⟨2, by simp⟩
  exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩

/-- Recurrence relation $N(n + 3) = N(n + 2) + N(n)$. -/
theorem narayanaSeq_add_three (R : Type*) [CommSemiring R] (n : ℕ) :
    narayanaSeq R (n + 3) = narayanaSeq R (n + 2) + narayanaSeq R n :=
  ((LinearRecurrence.isSolution_narayanaRec_iff _).mp
    ((LinearRecurrence.narayanaRec R).is_sol_mkSol _)) n

/-- `narayanaSeq R` agrees with `genSeq ![1, 0, 1] ![1, 1, 1]`. -/
theorem narayanaSeq_eq_genSeq (R : Type*) [CommSemiring R] :
    narayanaSeq R = genSeq (![1, 0, 1] : Fin 3 → R) ![1, 1, 1] := by
  ext n
  refine genSeq_three_eq_of_init _ _ _ (fun m ↦ ?_)
    (narayanaSeq_init R).1 (narayanaSeq_init R).2.1 (narayanaSeq_init R).2.2 n
  rw [genRecurrence_three_coeff_sum, one_mul, zero_mul, add_zero, one_mul]
  exact narayanaSeq_add_three R m

/-- Narayana basis relation $W_0^N(n + 1) = W_2^N(n)$ (`\label{sec:mult_sum}`, Section 9.4). -/
theorem narayanaBasis_zero_eq (R : Type*) [CommSemiring R] (n : ℕ) :
    basisGenSeq (![1, 0, 1] : Fin 3 → R) 0 (n + 1) =
      basisGenSeq (![1, 0, 1] : Fin 3 → R) 2 n := by
  have hb := basisGenSeq_eq_sum_last (![1, 0, 1] : Fin 3 → R) 0
    (show (0 : Fin 3).1 + 1 ≤ n + 1 by omega)
  simpa using hb

/-- Two-sided Narayana basis relation $W_0^N(n) = W_2^N(n - 1)$ on $\mathbb{Z}$. -/
theorem narayanaBasisInt_zero_eq (R : Type*) [CommRing R] (n : ℤ) :
    basisGenSeqInt (Nat.zero_lt_succ 2) (![1, 0, 1] : Fin 3 → R) isUnit_one 0 n =
      basisGenSeqInt (Nat.zero_lt_succ 2) (![1, 0, 1] : Fin 3 → R) isUnit_one 2 (n - 1) := by
  simpa using
    basisGenSeqInt_eq_sum_last (Nat.zero_lt_succ 2) (![1, 0, 1] : Fin 3 → R) isUnit_one 0 n

/-- Narayana basis relation $W_1^N(n + 2) = W_2^N(n)$ (`\label{sec:mult_sum}`, Section 9.4). -/
theorem narayanaBasis_one_eq (R : Type*) [CommSemiring R] (n : ℕ) :
    basisGenSeq (![1, 0, 1] : Fin 3 → R) 1 (n + 2) =
      basisGenSeq (![1, 0, 1] : Fin 3 → R) 2 n := by
  have hb := basisGenSeq_eq_sum_last (![1, 0, 1] : Fin 3 → R) 1
    (show (1 : Fin 3).1 + 1 ≤ n + 2 by omega)
  simpa [Fin.sum_univ_two] using hb

/-- Two-sided Narayana basis relation $W_1^N(n) = W_2^N(n - 2)$ on $\mathbb{Z}$. -/
theorem narayanaBasisInt_one_eq (R : Type*) [CommRing R] (n : ℤ) :
    basisGenSeqInt (Nat.zero_lt_succ 2) (![1, 0, 1] : Fin 3 → R) isUnit_one 1 n =
      basisGenSeqInt (Nat.zero_lt_succ 2) (![1, 0, 1] : Fin 3 → R) isUnit_one 2 (n - 2) := by
  have hb := basisGenSeqInt_eq_sum_last (Nat.zero_lt_succ 2) (![1, 0, 1] : Fin 3 → R) isUnit_one 1 n
  simpa [Fin.sum_univ_two, sub_sub] using hb

/-- Basis combination $N(n) = W_0^N(n) + W_1^N(n) + W_2^N(n)$
(Section 9.4, eq. (9.6) of `arXiv:2410.07922v4`). -/
theorem narayanaSeq_eq_basis_combo (R : Type*) [CommSemiring R] (n : ℕ) :
    narayanaSeq R n =
      basisGenSeq (![1, 0, 1] : Fin 3 → R) 0 n +
        basisGenSeq (![1, 0, 1] : Fin 3 → R) 1 n +
        basisGenSeq (![1, 0, 1] : Fin 3 → R) 2 n := by
  rw [narayanaSeq_eq_genSeq, genSeq_eq_sum_basisGenSeq, Fin.sum_univ_three]
  simp

/-- Shift identity $N(n) = W_2^N(n + 2)$ (Section 9.4, eq. (9.6) of `arXiv:2410.07922v4`). -/
theorem narayanaSeq_eq_basis_last (R : Type*) [CommSemiring R] (n : ℕ) :
    narayanaSeq R n = basisGenSeq (![1, 0, 1] : Fin 3 → R) 2 (n + 2) := by
  rw [narayanaSeq_eq_genSeq]
  let w := basisGenSeq (![1, 0, 1] : Fin 3 → R) 2
  have hw_rec : ∀ m : ℕ, w (m + 3) = w (m + 2) + w m := fun m ↦ by
    have h := basisGenSeq_add_order (![1, 0, 1] : Fin 3 → R) 2 m
    rw [genRecurrence_three_coeff_sum, one_mul, zero_mul, add_zero, one_mul] at h
    exact h
  have hw0 : w 0 = 0 := by simpa [w] using basisGenSeq_init (![1, 0, 1] : Fin 3 → R) 2 0
  have hw1 : w 1 = 0 := by simpa [w] using basisGenSeq_init (![1, 0, 1] : Fin 3 → R) 2 1
  have hw2 : w 2 = 1 := by simpa [w] using basisGenSeq_init (![1, 0, 1] : Fin 3 → R) 2 2
  have hw3 : w 3 = 1 := by simpa [hw0, hw2] using hw_rec 0
  have hw4 : w 4 = 1 := by simpa [hw1, hw3] using hw_rec 1
  have hshift_rec : ∀ m : ℕ, w (m + 2 + 3) =
      ∑ j : Fin 3, (![1, 0, 1] : Fin 3 → R) j * w (m + 2 + 3 - 1 - j.1) := fun m ↦ by
    rw [genRecurrence_three_coeff_sum, one_mul, zero_mul, add_zero, one_mul]
    exact hw_rec (m + 2)
  exact (genSeq_three_eq_of_init (![1, 0, 1] : Fin 3 → R) ![1, 1, 1] (fun m ↦ w (m + 2))
    hshift_rec hw2 hw3 hw4 n).symm

/-- Pair multinomial and closed binomial sum for $W_2^N(n + 2) = N(n)$
(Section 9.4, eq. (9.7) of `arXiv:2410.07922v4`):
$W_2^N(n + 2) = \sum_{i_1 + 3 i_3 = n} \binom{i_1 + i_3}{i_1, i_3}
= \sum_{i_3 = 0}^{\lfloor n/3 \rfloor} \binom{n - 2 i_3}{i_3}$. -/
theorem narayanaBasis_last_eq_sum_choose (R : Type*) [CommSemiring R] (n : ℕ) :
    basisGenSeq (![1, 0, 1] : Fin 3 → R) 2 (n + 2) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun p ↦ p.1 + 3 * p.2 = n),
        (Nat.multinomial Finset.univ ![p.1, p.2] : R) ∧
      basisGenSeq (![1, 0, 1] : Fin 3 → R) 2 (n + 2) =
        ∑ i₃ ∈ Finset.range (n / 3 + 1), (Nat.choose (n - 2 * i₃) i₃ : R) := by
  have hmult := basisGenSeq_last_eq_multinomial (k := 3) (by omega) (![1, 0, 1] : Fin 3 → R) n
  rw [show (⟨3 - 1, Nat.sub_lt (by omega : 0 < 3) Nat.zero_lt_one⟩ : Fin 3) = 2 from rfl,
    show n + 3 - 1 = n + 2 by omega] at hmult
  have hfilt :
      ∑ a ∈ weightedTuples 3 n,
          (Nat.multinomial Finset.univ a : R) *
            ∏ r : Fin 3, (![1, 0, 1] : Fin 3 → R) r ^ a r =
        ∑ a ∈ (weightedTuples 3 n).filter (fun a ↦ a 1 = 0),
          (Nat.multinomial Finset.univ a : R) := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun a : Fin 3 → ℕ ↦ a 1 = 0) (weightedTuples 3 n))]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha1 : a 1 = 0 := (Finset.mem_filter.mp ha).2
      rw [Fin.prod_univ_three]
      simp [ha1]
    · intro a _ ha_not
      have ha1 : a 1 ≠ 0 := fun h ↦ ha_not (Finset.mem_filter.mpr ⟨‹_›, h⟩)
      rw [Fin.prod_univ_three]
      simp [zero_pow ha1]
  have hbij_pair :
      ∑ a ∈ (weightedTuples 3 n).filter (fun a ↦ a 1 = 0), (Nat.multinomial Finset.univ a : R) =
        ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
            (fun p ↦ p.1 + 3 * p.2 = n),
          (Nat.multinomial Finset.univ ![p.1, p.2] : R) := by
    refine Finset.sum_nbij' (fun a ↦ (a 0, a 2)) (fun p ↦ ![p.1, 0, p.2])
      (fun a ha ↦ ?_) (fun p hp ↦ ?_) (fun a ha ↦ ?_) (fun p _ ↦ rfl) (fun a ha ↦ ?_)
    · simp only [Finset.mem_filter, mem_weightedTuples, Fin.sum_univ_three, Fin.val_zero,
        Fin.val_one, Fin.val_two, Finset.mem_product, Finset.mem_range] at ha ⊢
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_weightedTuples]
        at hp ⊢
      have hsum : ∑ r : Fin 3, (r.1 + 1) * (![p.1, 0, p.2] : Fin 3 → ℕ) r = p.1 + 3 * p.2 := by
        have hv0 : (![p.1, 0, p.2] : Fin 3 → ℕ) 0 = p.1 := rfl
        have hv1 : (![p.1, 0, p.2] : Fin 3 → ℕ) 1 = 0 := rfl
        have hv2 : (![p.1, 0, p.2] : Fin 3 → ℕ) 2 = p.2 := rfl
        rw [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, hv0, hv1, hv2]
        ring
      exact ⟨hsum.trans hp.2, rfl⟩
    · have ha1 : a 1 = 0 := (Finset.mem_filter.mp ha).2
      ext r; fin_cases r <;> simp [ha1]
    · have ha1 : a 1 = 0 := (Finset.mem_filter.mp ha).2
      have ha_eq : a = ![a 0, 0, a 2] := by
        ext r; fin_cases r <;> simp [ha1]
      congr 1
      rw [ha_eq, Nat.multinomial_univ_three, Nat.multinomial_univ_two]
      change (a 0 + 0 + a 2)! / ((a 0)! * 0 ! * (a 2)!) = (a 0 + a 2)! / ((a 0)! * (a 2)!)
      simp
  have hbij_choose :
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun p ↦ p.1 + 3 * p.2 = n),
        (Nat.multinomial Finset.univ ![p.1, p.2] : R) =
      ∑ i₃ ∈ Finset.range (n / 3 + 1), (Nat.choose (n - 2 * i₃) i₃ : R) := by
    refine Finset.sum_nbij' (fun p ↦ p.2) (fun i₃ ↦ (n - 3 * i₃, i₃))
      (fun p hp ↦ ?_) (fun i₃ hi₃ ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl) (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    · simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_product] at hi₃ ⊢
      have h3 : 3 * i₃ ≤ n := by omega
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [Finset.mem_filter] at hp
      exact Prod.ext (by omega) rfl
    · simp only [Finset.mem_filter] at hp
      congr 1
      have hsum_eq : p.1 + p.2 = n - 2 * p.2 := by omega
      have hsub : n - 2 * p.2 - p.2 = p.1 := by omega
      rw [Nat.multinomial_univ_two, Nat.choose_eq_factorial_div_factorial (by omega),
        hsum_eq, hsub, mul_comm p.1 ! p.2 !]
  rw [hmult, hfilt, hbij_pair]
  exact ⟨rfl, hbij_choose⟩

/-- Binomial sum formula for the Narayana sequence (Section 9.4, eq. (9.7)):
$N(n) = \sum_{i_3 = 0}^{\lfloor n/3 \rfloor} \binom{n - 2 i_3}{i_3}$. -/
theorem narayanaSeq_eq_sum_choose (R : Type*) [CommSemiring R] (n : ℕ) :
    narayanaSeq R n = ∑ i₃ ∈ Finset.range (n / 3 + 1), (Nat.choose (n - 2 * i₃) i₃ : R) := by
  rw [narayanaSeq_eq_basis_last]
  exact (narayanaBasis_last_eq_sum_choose R n).2

/-- First ten Narayana values: `1, 1, 1, 2, 3, 4, 6, 9, 13, 19`. -/
theorem narayanaSeq_values :
    List.map (narayanaSeq ℕ) (List.range 10) = [1, 1, 1, 2, 3, 4, 6, 9, 13, 19] := by
  have h0 : narayanaSeq ℕ 0 = 1 := (narayanaSeq_init ℕ).1
  have h1 : narayanaSeq ℕ 1 = 1 := (narayanaSeq_init ℕ).2.1
  have h2 : narayanaSeq ℕ 2 = 1 := (narayanaSeq_init ℕ).2.2
  have h3 : narayanaSeq ℕ 3 = 2 := by rw [narayanaSeq_add_three ℕ 0, h2, h0]
  have h4 : narayanaSeq ℕ 4 = 3 := by rw [narayanaSeq_add_three ℕ 1, h3, h1]
  have h5 : narayanaSeq ℕ 5 = 4 := by rw [narayanaSeq_add_three ℕ 2, h4, h2]
  have h6 : narayanaSeq ℕ 6 = 6 := by rw [narayanaSeq_add_three ℕ 3, h5, h3]
  have h7 : narayanaSeq ℕ 7 = 9 := by rw [narayanaSeq_add_three ℕ 4, h6, h4]
  have h8 : narayanaSeq ℕ 8 = 13 := by rw [narayanaSeq_add_three ℕ 5, h7, h5]
  have h9 : narayanaSeq ℕ 9 = 19 := by rw [narayanaSeq_add_three ℕ 6, h8, h6]
  simp [List.range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

end Narayana

/-! ### 2. Padovan sequence and canonical bridges (Section 9.5) -/

section Padovan

/-- The Padovan sequence $P(n)$ (`\label{eq:Padovan_rec}` of `arXiv:2410.07922v4`):
$P(0) = P(1) = P(2) = 1$, $P(n) = P(n - 2) + P(n - 3)$ for $n \ge 3$. -/
@[expose]
noncomputable def padovanSeq (R : Type*) [CommSemiring R] : ℕ → R :=
  genSeq (![0, 1, 1] : Fin 3 → R) ![1, 1, 1]

/-- Definitional unfolding of `padovanSeq`. -/
theorem padovanSeq_def (R : Type*) [CommSemiring R] :
    padovanSeq R = genSeq (![0, 1, 1] : Fin 3 → R) ![1, 1, 1] := rfl

/-- Initial values $P(0) = P(1) = P(2) = 1$. -/
@[simp]
theorem padovanSeq_init (R : Type*) [CommSemiring R] :
    padovanSeq R 0 = 1 ∧ padovanSeq R 1 = 1 ∧ padovanSeq R 2 = 1 := by
  rw [padovanSeq_def, genSeq_def]
  have h0 := (genRecurrence (![0, 1, 1] : Fin 3 → R)).mkSol_eq_init ![1, 1, 1] ⟨0, by simp⟩
  have h1 := (genRecurrence (![0, 1, 1] : Fin 3 → R)).mkSol_eq_init ![1, 1, 1] ⟨1, by simp⟩
  have h2 := (genRecurrence (![0, 1, 1] : Fin 3 → R)).mkSol_eq_init ![1, 1, 1] ⟨2, by simp⟩
  exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩

/-- Recurrence relation $P(n + 3) = P(n + 1) + P(n)$. -/
theorem padovanSeq_add_three (R : Type*) [CommSemiring R] (n : ℕ) :
    padovanSeq R (n + 3) = padovanSeq R (n + 1) + padovanSeq R n := by
  rw [padovanSeq_def, genSeq_def]
  have h := ((isSolution_genRecurrence_iff (![0, 1, 1] : Fin 3 → R) _).mp
    ((genRecurrence _).is_sol_mkSol ![1, 1, 1])) n
  rw [genRecurrence_three_coeff_sum, zero_mul, zero_add, one_mul, one_mul] at h
  exact h

/-- Canonical bridge identifying Mane's Padovan sequence `padovanSeq R n` (`1, 1, 1, 2, 2, 3, ...`)
with the shifted canonical `Nat.padovan (n +
  5)` (`PaperLib.Combinatorics.Enumerative.Padovan`). -/
theorem padovanSeq_eq_padovan_add_five (R : Type*) [CommSemiring R] (n : ℕ) :
    padovanSeq R n = (Nat.padovan (n + 5) : R) := by
  have hnat : (Nat.padovan (n + 5) : R) =
      genSeq (![0, 1, 1] : Fin 3 → R) ![1, 1, 1] n := by
    refine genSeq_three_eq_of_init (![0, 1, 1] : Fin 3 → R) ![1, 1, 1]
      (fun m ↦ (Nat.padovan (m + 5) : R)) (fun m ↦ ?_) ?_ ?_ ?_ n
    · simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [show m + 3 - 1 - 0 + 5 = m + 7 by omega,
        show m + 3 - 1 - 1 + 5 = (m + 5) + 1 by omega,
        show m + 3 - 1 - 2 + 5 = m + 5 by omega,
        show m + 3 + 5 = (m + 5) + 3 by omega, zero_mul, zero_add, one_mul]
      rw [Nat.padovan_add_three (m + 5), Nat.cast_add]
    · change (Nat.padovan 5 : R) = 1
      rw [Nat.padovan_five, Nat.cast_one]
    · change (Nat.padovan 6 : R) = 1
      rw [Nat.padovan_six, Nat.cast_one]
    · change (Nat.padovan 7 : R) = 1
      rw [Nat.padovan_seven, Nat.cast_one]
  rw [padovanSeq_def, hnat]

/-- Generating series bridge identifying `1 + X ^ 3 + X ^ 5 * PowerSeries.mk (padovanSeq R)`
with the canonical `PowerSeries.padovanSeries R`
(`PaperLib.Combinatorics.Enumerative.Padovan`). -/
theorem mk_padovanSeq_eq_padovanSeries (R : Type*) [CommRing R] :
    1 + PowerSeries.X ^ 3 + PowerSeries.X ^ 5 * PowerSeries.mk (padovanSeq R) =
      PowerSeries.padovanSeries R := by
  ext n
  simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, PowerSeries.coeff_padovanSeries]
  rcases n with _ | _ | _ | _ | _ | m
  · simp
  · simp
  · simp
  · rw [Nat.padovan_three]; simp
  · rw [Nat.padovan_four]; simp
  · rw [show m + 1 + 1 + 1 + 1 + 1 = m + 5 from rfl]
    simp [padovanSeq_eq_padovan_add_five]

/-- Padovan/Perrin basis relation $W_0^P(n + 1) = W_2^P(n)$ (Section 9.5). -/
theorem padovanBasis_zero_eq (R : Type*) [CommSemiring R] (n : ℕ) :
    basisGenSeq (![0, 1, 1] : Fin 3 → R) 0 (n + 1) =
      basisGenSeq (![0, 1, 1] : Fin 3 → R) 2 n := by
  have hb := basisGenSeq_eq_sum_last (![0, 1, 1] : Fin 3 → R) 0
    (show (0 : Fin 3).1 + 1 ≤ n + 1 by omega)
  simpa using hb

/-- Two-sided Padovan/Perrin basis relation $W_0^P(n) = W_2^P(n - 1)$ on $\mathbb{Z}$. -/
theorem padovanBasisInt_zero_eq (R : Type*) [CommRing R] (n : ℤ) :
    basisGenSeqInt (Nat.zero_lt_succ 2) (![0, 1, 1] : Fin 3 → R) isUnit_one 0 n =
      basisGenSeqInt (Nat.zero_lt_succ 2) (![0, 1, 1] : Fin 3 → R) isUnit_one 2 (n - 1) := by
  simpa using
    basisGenSeqInt_eq_sum_last (Nat.zero_lt_succ 2) (![0, 1, 1] : Fin 3 → R) isUnit_one 0 n

/-- Padovan/Perrin basis relation $W_1^P(n + 2) = W_2^P(n + 1) + W_2^P(n)$ (Section 9.5). -/
theorem padovanBasis_one_eq (R : Type*) [CommSemiring R] (n : ℕ) :
    basisGenSeq (![0, 1, 1] : Fin 3 → R) 1 (n + 2) =
      basisGenSeq (![0, 1, 1] : Fin 3 → R) 2 (n + 1) +
        basisGenSeq (![0, 1, 1] : Fin 3 → R) 2 n := by
  have hb := basisGenSeq_eq_sum_last (![0, 1, 1] : Fin 3 → R) 1
    (show (1 : Fin 3).1 + 1 ≤ n + 2 by omega)
  simpa [Fin.sum_univ_two] using hb

/-- Two-sided Padovan/Perrin basis relation $W_1^P(n) = W_2^P(n - 1) + W_2^P(n - 2)$ on
$\mathbb{Z}$. -/
theorem padovanBasisInt_one_eq (R : Type*) [CommRing R] (n : ℤ) :
    basisGenSeqInt (Nat.zero_lt_succ 2) (![0, 1, 1] : Fin 3 → R) isUnit_one 1 n =
      basisGenSeqInt (Nat.zero_lt_succ 2) (![0, 1, 1] : Fin 3 → R) isUnit_one 2 (n - 1) +
        basisGenSeqInt (Nat.zero_lt_succ 2) (![0, 1, 1] : Fin 3 → R) isUnit_one 2 (n - 2) := by
  have hb := basisGenSeqInt_eq_sum_last (Nat.zero_lt_succ 2) (![0, 1, 1] : Fin 3 → R) isUnit_one 1 n
  simpa [Fin.sum_univ_two, sub_sub] using hb

/-- Basis combination $P(n) = W_0^P(n) + W_1^P(n) + W_2^P(n)$
(Section 9.5, eq. (9.9) of `arXiv:2410.07922v4`). -/
theorem padovanSeq_eq_basis_combo (R : Type*) [CommSemiring R] (n : ℕ) :
    padovanSeq R n =
      basisGenSeq (![0, 1, 1] : Fin 3 → R) 0 n +
        basisGenSeq (![0, 1, 1] : Fin 3 → R) 1 n +
        basisGenSeq (![0, 1, 1] : Fin 3 → R) 2 n := by
  rw [padovanSeq_def, genSeq_eq_sum_basisGenSeq, Fin.sum_univ_three]
  simp

/-- Shift identity $P(n) = W_2^P(n + 4)$ (Section 9.5, eq. (9.9) of `arXiv:2410.07922v4`). -/
theorem padovanSeq_eq_basis_last (R : Type*) [CommSemiring R] (n : ℕ) :
    padovanSeq R n = basisGenSeq (![0, 1, 1] : Fin 3 → R) 2 (n + 4) := by
  rw [padovanSeq_def]
  let w := basisGenSeq (![0, 1, 1] : Fin 3 → R) 2
  have hw_rec : ∀ m : ℕ, w (m + 3) = w (m + 1) + w m := fun m ↦ by
    have h := basisGenSeq_add_order (![0, 1, 1] : Fin 3 → R) 2 m
    rw [genRecurrence_three_coeff_sum, zero_mul, zero_add, one_mul, one_mul] at h
    exact h
  have hw0 : w 0 = 0 := by simpa [w] using basisGenSeq_init (![0, 1, 1] : Fin 3 → R) 2 0
  have hw1 : w 1 = 0 := by simpa [w] using basisGenSeq_init (![0, 1, 1] : Fin 3 → R) 2 1
  have hw2 : w 2 = 1 := by simpa [w] using basisGenSeq_init (![0, 1, 1] : Fin 3 → R) 2 2
  have hw3 : w 3 = 0 := by simpa [hw0, hw1] using hw_rec 0
  have hw4 : w 4 = 1 := by simpa [hw1, hw2] using hw_rec 1
  have hw5 : w 5 = 1 := by simpa [hw2, hw3] using hw_rec 2
  have hw6 : w 6 = 1 := by simpa [hw3, hw4] using hw_rec 3
  have hshift_rec : ∀ m : ℕ, w (m + 4 + 3) =
      ∑ j : Fin 3, (![0, 1, 1] : Fin 3 → R) j * w (m + 4 + 3 - 1 - j.1) := fun m ↦ by
    rw [genRecurrence_three_coeff_sum, zero_mul, zero_add, one_mul, one_mul]
    exact hw_rec (m + 4)
  exact (genSeq_three_eq_of_init (![0, 1, 1] : Fin 3 → R) ![1, 1, 1] (fun m ↦ w (m + 4))
    hshift_rec hw4 hw5 hw6 n).symm

/-- Multinomial sum formula for $W_2^P(n + 2)$ (`\label{eq:F_Padovan}`, eq. (9.10) of
`arXiv:2410.07922v4`):
$W_2^P(n + 2) = \sum_{2 i_2 + 3 i_3 = n} \binom{i_2 + i_3}{i_2, i_3}$. -/
theorem basisGenSeq_padovan_eq_multinomial (R : Type*) [CommSemiring R] (n : ℕ) :
    basisGenSeq (![0, 1, 1] : Fin 3 → R) 2 (n + 2) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun p ↦ 2 * p.1 + 3 * p.2 = n),
        (Nat.multinomial Finset.univ ![p.1, p.2] : R) := by
  have hmult := basisGenSeq_last_eq_multinomial (k := 3) (by omega) (![0, 1, 1] : Fin 3 → R) n
  rw [show (⟨3 - 1, Nat.sub_lt (by omega : 0 < 3) Nat.zero_lt_one⟩ : Fin 3) = 2 from rfl,
    show n + 3 - 1 = n + 2 by omega] at hmult
  have hfilt :
      ∑ a ∈ weightedTuples 3 n,
          (Nat.multinomial Finset.univ a : R) *
            ∏ r : Fin 3, (![0, 1, 1] : Fin 3 → R) r ^ a r =
        ∑ a ∈ (weightedTuples 3 n).filter (fun a ↦ a 0 = 0),
          (Nat.multinomial Finset.univ a : R) := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun a : Fin 3 → ℕ ↦ a 0 = 0) (weightedTuples 3 n))]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha0 : a 0 = 0 := (Finset.mem_filter.mp ha).2
      rw [Fin.prod_univ_three]
      simp [ha0]
    · intro a _ ha_not
      have ha0 : a 0 ≠ 0 := fun h ↦ ha_not (Finset.mem_filter.mpr ⟨‹_›, h⟩)
      rw [Fin.prod_univ_three]
      simp [zero_pow ha0]
  rw [hmult, hfilt]
  refine Finset.sum_nbij' (fun a ↦ (a 1, a 2)) (fun p ↦ ![0, p.1, p.2])
    (fun a ha ↦ ?_) (fun p hp ↦ ?_) (fun a ha ↦ ?_) (fun p _ ↦ rfl) (fun a ha ↦ ?_)
  · simp only [Finset.mem_filter, mem_weightedTuples, Fin.sum_univ_three, Fin.val_zero,
      Fin.val_one, Fin.val_two, Finset.mem_product, Finset.mem_range] at ha ⊢
    refine ⟨⟨by omega, by omega⟩, by omega⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_weightedTuples]
      at hp ⊢
    have hsum : ∑ r : Fin 3, (r.1 + 1) * (![0, p.1, p.2] : Fin 3 → ℕ) r = 2 * p.1 + 3 * p.2 := by
      have hv0 : (![0, p.1, p.2] : Fin 3 → ℕ) 0 = 0 := rfl
      have hv1 : (![0, p.1, p.2] : Fin 3 → ℕ) 1 = p.1 := rfl
      have hv2 : (![0, p.1, p.2] : Fin 3 → ℕ) 2 = p.2 := rfl
      rw [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, hv0, hv1, hv2]
      ring
    exact ⟨hsum.trans hp.2, rfl⟩
  · have ha0 : a 0 = 0 := (Finset.mem_filter.mp ha).2
    ext r; fin_cases r <;> simp [ha0]
  · have ha0 : a 0 = 0 := (Finset.mem_filter.mp ha).2
    have ha_eq : a = ![0, a 1, a 2] := by
      ext r; fin_cases r <;> simp [ha0]
    congr 1
    rw [ha_eq, Nat.multinomial_univ_three, Nat.multinomial_univ_two]
    change (0 + a 1 + a 2)! / (0 ! * (a 1)! * (a 2)!) = (a 1 + a 2)! / ((a 1)! * (a 2)!)
    simp

/-- Multinomial sum formula for the Padovan sequence $P(n) = W_2^P(n + 4)$. -/
theorem padovanSeq_eq_multinomial (R : Type*) [CommSemiring R] (n : ℕ) :
    padovanSeq R n =
      ∑ p ∈ (Finset.range (n + 3) ×ˢ Finset.range (n + 3)).filter
          (fun p ↦ 2 * p.1 + 3 * p.2 = n + 2),
        (Nat.multinomial Finset.univ ![p.1, p.2] : R) := by
  rw [padovanSeq_eq_basis_last]
  exact basisGenSeq_padovan_eq_multinomial R (n + 2)

/-- First twelve Padovan values: `1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12, 16`. -/
theorem padovanSeq_values :
    List.map (padovanSeq ℕ) (List.range 12) = [1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12, 16] := by
  have h0 : padovanSeq ℕ 0 = 1 := (padovanSeq_init ℕ).1
  have h1 : padovanSeq ℕ 1 = 1 := (padovanSeq_init ℕ).2.1
  have h2 : padovanSeq ℕ 2 = 1 := (padovanSeq_init ℕ).2.2
  have h3 : padovanSeq ℕ 3 = 2 := by rw [padovanSeq_add_three ℕ 0, h1, h0]
  have h4 : padovanSeq ℕ 4 = 2 := by rw [padovanSeq_add_three ℕ 1, h2, h1]
  have h5 : padovanSeq ℕ 5 = 3 := by rw [padovanSeq_add_three ℕ 2, h3, h2]
  have h6 : padovanSeq ℕ 6 = 4 := by rw [padovanSeq_add_three ℕ 3, h4, h3]
  have h7 : padovanSeq ℕ 7 = 5 := by rw [padovanSeq_add_three ℕ 4, h5, h4]
  have h8 : padovanSeq ℕ 8 = 7 := by rw [padovanSeq_add_three ℕ 5, h6, h5]
  have h9 : padovanSeq ℕ 9 = 9 := by rw [padovanSeq_add_three ℕ 6, h7, h6]
  have h10 : padovanSeq ℕ 10 = 12 := by rw [padovanSeq_add_three ℕ 7, h8, h7]
  have h11 : padovanSeq ℕ 11 = 16 := by rw [padovanSeq_add_three ℕ 8, h9, h8]
  simp [List.range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

end Padovan

/-! ### 3. Perrin sequence and canonical bridges (Section 9.6) -/

section Perrin

/-- The Perrin sequence $Q(n)$ (`\label{eq:Perrin_rec}` of `arXiv:2410.07922v4`):
$Q(0) = 3, Q(1) = 0, Q(2) = 2$, and $Q(n) = Q(n - 2) + Q(n - 3)$ for $n \ge 3$. -/
@[expose]
noncomputable def perrinSeq (R : Type*) [CommSemiring R] : ℕ → R :=
  genSeq (![0, 1, 1] : Fin 3 → R) ![3, 0, 2]

/-- Definitional unfolding of `perrinSeq`. -/
theorem perrinSeq_def (R : Type*) [CommSemiring R] :
    perrinSeq R = genSeq (![0, 1, 1] : Fin 3 → R) ![3, 0, 2] := rfl

/-- Initial values $Q(0) = 3, Q(1) = 0, Q(2) = 2$. -/
@[simp]
theorem perrinSeq_init (R : Type*) [CommSemiring R] :
    perrinSeq R 0 = 3 ∧ perrinSeq R 1 = 0 ∧ perrinSeq R 2 = 2 := by
  rw [perrinSeq_def, genSeq_def]
  have h0 := (genRecurrence (![0, 1, 1] : Fin 3 → R)).mkSol_eq_init ![3, 0, 2] ⟨0, by simp⟩
  have h1 := (genRecurrence (![0, 1, 1] : Fin 3 → R)).mkSol_eq_init ![3, 0, 2] ⟨1, by simp⟩
  have h2 := (genRecurrence (![0, 1, 1] : Fin 3 → R)).mkSol_eq_init ![3, 0, 2] ⟨2, by simp⟩
  exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩

/-- Recurrence relation $Q(n + 3) = Q(n + 1) + Q(n)$. -/
theorem perrinSeq_add_three (R : Type*) [CommSemiring R] (n : ℕ) :
    perrinSeq R (n + 3) = perrinSeq R (n + 1) + perrinSeq R n := by
  rw [perrinSeq_def, genSeq_def]
  have h := ((isSolution_genRecurrence_iff (![0, 1, 1] : Fin 3 → R) _).mp
    ((genRecurrence _).is_sol_mkSol ![3, 0, 2])) n
  rw [genRecurrence_three_coeff_sum, zero_mul, zero_add, one_mul, one_mul] at h
  exact h

/-- Canonical bridge identifying `perrinSeq R n` with `Nat.perrin n`
(`PaperLib.Combinatorics.Enumerative.Perrin`). -/
theorem perrinSeq_eq_perrin (R : Type*) [CommSemiring R] (n : ℕ) :
    perrinSeq R n = (Nat.perrin n : R) := by
  have hnat : (Nat.perrin n : R) = genSeq (![0, 1, 1] : Fin 3 → R) ![3, 0, 2] n := by
    refine genSeq_three_eq_of_init (![0, 1, 1] : Fin 3 → R) ![3, 0, 2]
      (fun m ↦ (Nat.perrin m : R)) (fun m ↦ ?_) ?_ ?_ ?_ n
    · simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [show m + 3 - 1 - 0 = m + 2 by omega, show m + 3 - 1 - 1 = m + 1 by omega,
        show m + 3 - 1 - 2 = m by omega, zero_mul, zero_add, one_mul]
      rw [Nat.perrin_add_three m, Nat.cast_add]
    · simp [Nat.perrin_zero]
    · simp [Nat.perrin_one]
    · simp [Nat.perrin_two]
  rw [perrinSeq_def, hnat]

/-- Generating series bridge identifying `PowerSeries.mk (perrinSeq R)` with the canonical
`PowerSeries.perrinSeries R` (`PaperLib.Combinatorics.Enumerative.Perrin`). -/
theorem mk_perrinSeq_eq_perrinSeries (R : Type*) [CommRing R] :
    PowerSeries.mk (perrinSeq R) = PowerSeries.perrinSeries R := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_perrinSeries, perrinSeq_eq_perrin]

/-- Basis combination $Q(n) = 3 W_0^P(n) + 2 W_2^P(n)$ (Section 9.6). -/
theorem perrinSeq_eq_basis_combo (R : Type*) [CommSemiring R] (n : ℕ) :
    perrinSeq R n =
      3 * basisGenSeq (![0, 1, 1] : Fin 3 → R) 0 n +
        2 * basisGenSeq (![0, 1, 1] : Fin 3 → R) 2 n := by
  rw [perrinSeq_def, genSeq_eq_sum_basisGenSeq, Fin.sum_univ_three]
  simp

/-- Shift identity $Q(n) = 3 W_2^P(n + 2) - W_2^P(n)$ (Section 9.6, eq. (9.12) of
`arXiv:2410.07922v4`). -/
theorem perrinSeq_eq_sub_basis_last (R : Type*) [CommRing R] (n : ℕ) :
    perrinSeq R n =
      3 * basisGenSeq (![0, 1, 1] : Fin 3 → R) 2 (n + 2) -
        basisGenSeq (![0, 1, 1] : Fin 3 → R) 2 n := by
  rw [perrinSeq_def]
  let w := basisGenSeq (![0, 1, 1] : Fin 3 → R) 2
  have hw_rec : ∀ m : ℕ, w (m + 3) = w (m + 1) + w m := fun m ↦ by
    have h := basisGenSeq_add_order (![0, 1, 1] : Fin 3 → R) 2 m
    rw [genRecurrence_three_coeff_sum, zero_mul, zero_add, one_mul, one_mul] at h
    exact h
  have hw0 : w 0 = 0 := by simpa [w] using basisGenSeq_init (![0, 1, 1] : Fin 3 → R) 2 0
  have hw1 : w 1 = 0 := by simpa [w] using basisGenSeq_init (![0, 1, 1] : Fin 3 → R) 2 1
  have hw2 : w 2 = 1 := by simpa [w] using basisGenSeq_init (![0, 1, 1] : Fin 3 → R) 2 2
  have hw3 : w 3 = 0 := by simpa [hw0, hw1] using hw_rec 0
  have hw4 : w 4 = 1 := by simpa [hw1, hw2] using hw_rec 1
  let v : ℕ → R := fun m ↦ 3 * w (m + 2) - w m
  have hv_rec : ∀ m : ℕ, v (m + 3) =
      ∑ j : Fin 3, (![0, 1, 1] : Fin 3 → R) j * v (m + 3 - 1 - j.1) := fun m ↦ by
    rw [genRecurrence_three_coeff_sum, zero_mul, zero_add, one_mul, one_mul]
    dsimp only [v]
    rw [show m + 3 + 2 = (m + 2) + 3 by ring, hw_rec (m + 2), hw_rec m]
    ring
  have hv0 : v 0 = 3 := by dsimp only [v]; rw [hw2, hw0]; ring
  have hv1 : v 1 = 0 := by dsimp only [v]; rw [hw3, hw1]; ring
  have hv2 : v 2 = 2 := by dsimp only [v]; rw [hw4, hw2]; ring
  exact (genSeq_three_eq_of_init (![0, 1, 1] : Fin 3 → R) ![3, 0, 2] v
    hv_rec hv0 hv1 hv2 n).symm

/-- Linear combination expressing Perrin numbers via Padovan numbers
(Section 9.6, line 963 of `arXiv:2410.07922v4`):
$Q(n) = 4 P(n) + 2 P(n + 1) - 3 P(n + 2)$. -/
theorem perrinSeq_eq_padovan_combo (R : Type*) [CommRing R] (n : ℕ) :
    perrinSeq R n =
      4 * padovanSeq R n + 2 * padovanSeq R (n + 1) - 3 * padovanSeq R (n + 2) := by
  rw [perrinSeq_def]
  let v : ℕ → R := fun m ↦
    4 * padovanSeq R m + 2 * padovanSeq R (m + 1) - 3 * padovanSeq R (m + 2)
  have hv_rec : ∀ m : ℕ, v (m + 3) =
      ∑ j : Fin 3, (![0, 1, 1] : Fin 3 → R) j * v (m + 3 - 1 - j.1) := fun m ↦ by
    rw [genRecurrence_three_coeff_sum, zero_mul, zero_add, one_mul, one_mul]
    dsimp only [v]
    rw [show m + 3 + 1 = (m + 1) + 3 by ring, show m + 3 + 2 = (m + 2) + 3 by ring,
      show m + 1 + 1 = m + 2 by ring, show m + 1 + 2 = m + 3 by ring,
      padovanSeq_add_three R (m + 1), padovanSeq_add_three R (m + 2),
      show m + 2 + 1 = m + 3 by ring, padovanSeq_add_three R m]
    ring
  have hp0 : padovanSeq R 0 = 1 := (padovanSeq_init R).1
  have hp1 : padovanSeq R 1 = 1 := (padovanSeq_init R).2.1
  have hp2 : padovanSeq R 2 = 1 := (padovanSeq_init R).2.2
  have hp3 : padovanSeq R 3 = 2 := by rw [padovanSeq_add_three R 0, hp1, hp0]; ring
  have hp4 : padovanSeq R 4 = 2 := by rw [padovanSeq_add_three R 1, hp2, hp1]; ring
  have hv0 : v 0 = 3 := by dsimp only [v]; rw [hp0, hp1, hp2]; ring
  have hv1 : v 1 = 0 := by dsimp only [v]; rw [hp1, hp2, hp3]; ring
  have hv2 : v 2 = 2 := by dsimp only [v]; rw [hp2, hp3, hp4]; ring
  exact (genSeq_three_eq_of_init (![0, 1, 1] : Fin 3 → R) ![3, 0, 2] v
    hv_rec hv0 hv1 hv2 n).symm

/-- First twelve Perrin values: `3, 0, 2, 3, 2, 5, 5, 7, 10, 12, 17, 22`. -/
theorem perrinSeq_values :
    List.map (perrinSeq ℕ) (List.range 12) = [3, 0, 2, 3, 2, 5, 5, 7, 10, 12, 17, 22] := by
  have h0 : perrinSeq ℕ 0 = 3 := (perrinSeq_init ℕ).1
  have h1 : perrinSeq ℕ 1 = 0 := (perrinSeq_init ℕ).2.1
  have h2 : perrinSeq ℕ 2 = 2 := (perrinSeq_init ℕ).2.2
  have h3 : perrinSeq ℕ 3 = 3 := by rw [perrinSeq_add_three ℕ 0, h1, h0]
  have h4 : perrinSeq ℕ 4 = 2 := by rw [perrinSeq_add_three ℕ 1, h2, h1]
  have h5 : perrinSeq ℕ 5 = 5 := by rw [perrinSeq_add_three ℕ 2, h3, h2]
  have h6 : perrinSeq ℕ 6 = 5 := by rw [perrinSeq_add_three ℕ 3, h4, h3]
  have h7 : perrinSeq ℕ 7 = 7 := by rw [perrinSeq_add_three ℕ 4, h5, h4]
  have h8 : perrinSeq ℕ 8 = 10 := by rw [perrinSeq_add_three ℕ 5, h6, h5]
  have h9 : perrinSeq ℕ 9 = 12 := by rw [perrinSeq_add_three ℕ 6, h7, h6]
  have h10 : perrinSeq ℕ 10 = 17 := by rw [perrinSeq_add_three ℕ 7, h8, h7]
  have h11 : perrinSeq ℕ 11 = 22 := by rw [perrinSeq_add_three ℕ 8, h9, h8]
  simp [List.range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

end Perrin

end Papers.arxiv_2410_07922
