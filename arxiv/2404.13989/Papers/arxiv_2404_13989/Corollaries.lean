module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, Chen Zhang, "Three
   Simple Reduction Formulas for the Denumerant Functions", arXiv:2404.13989,
   https://arxiv.org/abs/2404.13989, DOI: https://doi.org/10.1007/s11139-024-00955-x. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius

import PaperLib.NumberTheory.BernoulliPolynomial.BernoulliBarnes
import Mathlib.Tactic.FinCases
import Papers.arxiv_2404_13989.MainTheorems
import Papers.arxiv_2404_13989.RecursiveFormula

/-!
# Explicit Reduction Corollaries and Non-Vacuity Witnesses

This module formalizes all explicit small-$k$ reduction corollaries (`k = 2, 3, 4, 5`) from
Sections 2, 4, and 5 of Liu–Xin–Zhang (`arXiv:2404.13989v1`), together with the Brown–Chou–Shiue
specializations and intended-domain non-vacuity witnesses on coprime prime tuples.

## Main declarations

- `corr23_two`, `corr23_three`: Corollary 2.3.
- `corr45_four`, `corr45_five`: Corollary 2.4.
- `cor_sertoz_two`, `cor_sertozOzluk_three`, `cor_sec4_four`, `cor_sec4_five`: Corollaries
  4.1–4.3 (`k = 2, 3, 4, 5`).
- `corr51`, `brownChouShiue_sum`, `brownChouShiue_sum_add_one`,
  `brownChouShiue_sum_add_one_of_two_le`: Corollary 5.1 and its Section 5 specializations at
  $x = a_1 + a_2 + a_3$ and $x = a_1 + a_2 + a_3 + 1$.
- `witness_coprime_three`, `witness_coprime_four`, `witness_coprime_five`: intended-domain
  joint-satisfiability and evaluation witnesses on `{2, 3, 5}`, `{2, 3, 5, 7}`, and
  `{2, 3, 5, 7, 11}`.

## Source correspondence

- `main.tex` (`arXiv:2404.13989v1`), Corollary 2.3, Corollary 2.4, Corollaries 4.1–4.3, and
  Corollary 5.1 with the Brown–Chou–Shiue specializations.
-/

open scoped Finset

namespace Papers.arxiv_2404_13989

public section

private lemma sum_Ioi_finFive (f : Fin 5 → Fin 5 → ℚ) :
    (∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, f i j) =
      f 0 1 + f 0 2 + f 0 3 + f 0 4 +
        f 1 2 + f 1 3 + f 1 4 +
        f 2 3 + f 2 4 + f 3 4 := by
  have h0 : ∑ j ∈ Finset.Ioi (0 : Fin 5), f 0 j = f 0 1 + f 0 2 + f 0 3 + f 0 4 := by
    rw [show Finset.Ioi (0 : Fin 5) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have h1 : ∑ j ∈ Finset.Ioi (1 : Fin 5), f 1 j = f 1 2 + f 1 3 + f 1 4 := by
    rw [show Finset.Ioi (1 : Fin 5) = {2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have h2 : ∑ j ∈ Finset.Ioi (2 : Fin 5), f 2 j = f 2 3 + f 2 4 := by
    rw [show Finset.Ioi (2 : Fin 5) = {3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
  have h3 : ∑ j ∈ Finset.Ioi (3 : Fin 5), f 3 j = f 3 4 := by
    rw [show Finset.Ioi (3 : Fin 5) = {4} by decide, Finset.sum_singleton]
  have h4 : ∑ j ∈ Finset.Ioi (4 : Fin 5), f 4 j = 0 := by
    rw [show Finset.Ioi (4 : Fin 5) = ∅ by decide, Finset.sum_empty]
  rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
  ring

private lemma bernoulliBarnes_sum_three (a : Fin 3 → ℕ+) (s x : ℚ) :
    let P : ℚ := ((a 0 : ℕ) : ℚ) * ((a 1 : ℕ) : ℚ) * ((a 2 : ℕ) : ℚ)
    let ω : Fin 3 → ℚˣ := fun j ↦
      Units.mk0 ((a j : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (a j).ne_zero)
    (-1 : ℚ) ^ 3 * s *
        ∑ i ∈ Finset.range (3 - 1),
          (((-s) ^ i / (((i + 1).factorial : ℚ) * ((3 - i - 2).factorial : ℚ))) *
            (Polynomial.bernoulliBarnes ω (3 - i - 2)).eval x) =
      -(s / P) * (x - (((a 0 : ℕ) : ℚ) + ((a 1 : ℕ) : ℚ) + ((a 2 : ℕ) : ℚ) + s) / 2) := by
  intro P ω
  have ha0 : ((a 0 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 0).ne_zero
  have ha1 : ((a 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 1).ne_zero
  have ha2 : ((a 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 2).ne_zero
  rw [show (3 - 1 : ℕ) = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.reduceSub, Nat.zero_add, Nat.factorial_one, Nat.reduceAdd,
    Nat.factorial_two, Nat.factorial_zero, pow_zero, pow_one, Polynomial.bernoulliBarnes_one,
    Polynomial.bernoulliBarnes_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Algebra.algebraMap_self, RingHom.id_apply, Fin.prod_univ_three,
    Fin.sum_univ_three, ω, Units.val_inv_eq_inv_val, Units.val_mk0]
  dsimp only [P]
  field_simp [ha0, ha1, ha2]
  ring

private lemma bernoulliBarnes_sum_four (a : Fin 4 → ℕ+) (n r q : ℚ)
    (hnr : n - r = q * (∏ i : Fin 4, ((a i : ℕ) : ℚ))) :
    let ω : Fin 4 → ℚˣ := fun j ↦
      Units.mk0 ((a j : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (a j).ne_zero)
    (-1 : ℚ) ^ 4 * (n - r) *
        ∑ i ∈ Finset.range (4 - 1),
          (((-(n - r)) ^ i / (((i + 1).factorial : ℚ) * ((4 - i - 2).factorial : ℚ))) *
            (Polynomial.bernoulliBarnes ω (4 - i - 2)).eval (-r)) =
      q / 12 *
        (3 * (n + r) * (((a 0 : ℕ) : ℚ) + ((a 1 : ℕ) : ℚ) + ((a 2 : ℕ) : ℚ) + ((a 3 : ℕ) : ℚ)) +
          2 * (n + r) ^ 2 - 2 * n * r +
          (((a 0 : ℕ) : ℚ) + ((a 1 : ℕ) : ℚ) + ((a 2 : ℕ) : ℚ) + ((a 3 : ℕ) : ℚ)) ^ 2 +
          (((a 0 : ℕ) : ℚ) * ((a 1 : ℕ) : ℚ) + ((a 0 : ℕ) : ℚ) * ((a 2 : ℕ) : ℚ) +
            ((a 0 : ℕ) : ℚ) * ((a 3 : ℕ) : ℚ) + ((a 1 : ℕ) : ℚ) * ((a 2 : ℕ) : ℚ) +
            ((a 1 : ℕ) : ℚ) * ((a 3 : ℕ) : ℚ) + ((a 2 : ℕ) : ℚ) * ((a 3 : ℕ) : ℚ))) := by
  intro ω
  have ha0 : ((a 0 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 0).ne_zero
  have ha1 : ((a 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 1).ne_zero
  have ha2 : ((a 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 2).ne_zero
  have ha3 : ((a 3 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 3).ne_zero
  rw [show (4 - 1 : ℕ) = 3 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.reduceSub, Nat.zero_add, Nat.factorial_one, Nat.reduceAdd,
    Nat.factorial_two, Nat.factorial_zero, pow_zero, pow_one, Polynomial.bernoulliBarnes_two,
    Polynomial.bernoulliBarnes_one, Polynomial.bernoulliBarnes_zero, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Algebra.algebraMap_self, RingHom.id_apply]
  simp only [Fin.prod_univ_four, Fin.sum_univ_four, ω, Units.val_inv_eq_inv_val, Units.val_mk0]
    at hnr ⊢
  have hn_eq :
      n = q * (((a 0 : ℕ) : ℚ) * ((a 1 : ℕ) : ℚ) * ((a 2 : ℕ) : ℚ) * ((a 3 : ℕ) : ℚ)) + r := by
    linarith
  rw [hnr, hn_eq]
  field_simp [ha0, ha1, ha2, ha3]
  ring

/-! ### Corollary 2.3 -/

/-- **Corollary 2.3 ($k = 2$):** If $A = \{a_1, a_2\}$ with
$\gcd(a_1, a_2) = 1$ and $n = q a_1 a_2 + r$, then
$$p_A(n) = p_A(r) + \frac{n - r}{a_1 a_2}.$$ -/
theorem corr23_two (a : Fin 2 → ℕ+)
    (ha : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ))
    (n q r : ℕ) (hn : n = q * ((a 0 : ℕ) * (a 1 : ℕ)) + r) :
    (Nat.denumerant (fun i ↦ (a i : ℕ)) (n : ℤ) : ℚ) =
      (Nat.denumerant (fun i ↦ (a i : ℕ)) (r : ℤ) : ℚ) +
        ((n : ℚ) - (r : ℚ)) / (((a 0 : ℕ) : ℚ) * ((a 1 : ℕ) : ℚ)) := by
  have hn' : n = q * (∏ i : Fin 2, (a i : ℕ)) + r := by
    simpa [Fin.prod_univ_two] using hn
  have h := mainThm1 a ha n q r hn'
  have ha0 : ((a 0 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 0).ne_zero
  have ha1 : ((a 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 1).ne_zero
  rw [Fintype.card_fin] at h
  simp only [show (2 - 1 : ℕ) = 1 by decide, Finset.sum_range_one, Nat.zero_add,
    Nat.factorial_one, Nat.sub_zero, Nat.sub_self, Nat.factorial_zero, pow_zero,
    Polynomial.bernoulliBarnes_zero, Polynomial.eval_C, Fin.prod_univ_two,
    Units.val_inv_eq_inv_val, Units.val_mk0] at h
  rw [h]
  field_simp [ha0, ha1]
  ring

/-- **Corollary 2.3 ($k = 3$):** If $A = \{a_1, a_2, a_3\}$ are pairwise
relatively prime and $n = q a_1 a_2 a_3 + r$, then
$$p_A(n) = p_A(r) + \frac{q(n + r + a_1 + a_2 + a_3)}{2}.$$ -/
theorem corr23_three (a : Fin 3 → ℕ+)
    (ha : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ))
    (n q r : ℕ) (hn : n = q * ((a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ)) + r) :
    (Nat.denumerant (fun i ↦ (a i : ℕ)) (n : ℤ) : ℚ) =
      (Nat.denumerant (fun i ↦ (a i : ℕ)) (r : ℤ) : ℚ) +
        (q : ℚ) * ((n : ℚ) + (r : ℚ) +
          ((a 0 : ℕ) : ℚ) + ((a 1 : ℕ) : ℚ) + ((a 2 : ℕ) : ℚ)) / 2 := by
  have hn' : n = q * (∏ i : Fin 3, (a i : ℕ)) + r := by
    simpa [Fin.prod_univ_three] using hn
  have h := mainThm1 a ha n q r hn'
  rw [Fintype.card_fin] at h
  have hneg : ∀ i : ℕ, ((r : ℚ) - (n : ℚ)) ^ i = (-((n : ℚ) - (r : ℚ))) ^ i := fun i ↦ by
    congr 1; ring
  simp_rw [hneg] at h
  rw [bernoulliBarnes_sum_three] at h
  have ha0 : ((a 0 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 0).ne_zero
  have ha1 : ((a 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 1).ne_zero
  have ha2 : ((a 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 2).ne_zero
  have hnr : (n : ℚ) = (q : ℚ) * (((a 0 : ℕ) : ℚ) * ((a 1 : ℕ) : ℚ) * ((a 2 : ℕ) : ℚ)) +
      (r : ℚ) := by
    exact_mod_cast hn
  rw [h, hnr]
  field_simp [ha0, ha1, ha2]
  ring

/-! ### Corollary 2.4 -/

/-- **Corollary 2.4 ($k = 4$):** Explicit reduction formula for
$A = \{a_1, a_2, a_3, a_4\}$ with $n = q a_1 a_2 a_3 a_4 + r$. -/
theorem corr45_four (a : Fin 4 → ℕ+)
    (ha : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ))
    (n q r : ℕ) (hn : n = q * (∏ i : Fin 4, (a i : ℕ)) + r) :
    (Nat.denumerant (fun i ↦ (a i : ℕ)) (n : ℤ) : ℚ) =
      (Nat.denumerant (fun i ↦ (a i : ℕ)) (r : ℤ) : ℚ) +
        (q : ℚ) / 12 *
          (3 * ((n : ℚ) + (r : ℚ)) *
              (((a 0 : ℕ) : ℚ) + ((a 1 : ℕ) : ℚ) + ((a 2 : ℕ) : ℚ) + ((a 3 : ℕ) : ℚ)) +
            2 * ((n : ℚ) + (r : ℚ)) ^ 2 - 2 * (n : ℚ) * (r : ℚ) +
            (((a 0 : ℕ) : ℚ) + ((a 1 : ℕ) : ℚ) + ((a 2 : ℕ) : ℚ) + ((a 3 : ℕ) : ℚ)) ^ 2 +
            (((a 0 : ℕ) : ℚ) * ((a 1 : ℕ) : ℚ) + ((a 0 : ℕ) : ℚ) * ((a 2 : ℕ) : ℚ) +
              ((a 0 : ℕ) : ℚ) * ((a 3 : ℕ) : ℚ) + ((a 1 : ℕ) : ℚ) * ((a 2 : ℕ) : ℚ) +
              ((a 1 : ℕ) : ℚ) * ((a 3 : ℕ) : ℚ) + ((a 2 : ℕ) : ℚ) * ((a 3 : ℕ) : ℚ))) := by
  have h := mainThm1 a ha n q r hn
  rw [Fintype.card_fin] at h
  have hnr : (n : ℚ) - (r : ℚ) = (q : ℚ) * ∏ i : Fin 4, ((a i : ℕ) : ℚ) := by
    have hnQ : (n : ℚ) = (q : ℚ) * ∏ i : Fin 4, ((a i : ℕ) : ℚ) + (r : ℚ) := by
      exact_mod_cast hn
    linarith
  have hbb := bernoulliBarnes_sum_four a (n : ℚ) (r : ℚ) (q : ℚ) hnr
  have hneg : ∀ i : ℕ, ((r : ℚ) - (n : ℚ)) ^ i = (-((n : ℚ) - (r : ℚ))) ^ i := fun i ↦ by
    congr 1; ring
  rw [h]
  simp_rw [hneg]
  rw [hbb]

private lemma bernoulliBarnes_sum_five (a : Fin 5 → ℕ+) (n r q : ℚ)
    (hnr : n - r = q * (∏ i : Fin 5, ((a i : ℕ) : ℚ))) :
    let P : ℚ := ∏ i : Fin 5, ((a i : ℕ) : ℚ)
    let ω : Fin 5 → ℚˣ := fun j ↦
      Units.mk0 ((a j : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (a j).ne_zero)
    (-1 : ℚ) ^ 5 * (n - r) *
        ∑ i ∈ Finset.range (5 - 1),
          (((-(n - r)) ^ i / (((i + 1).factorial : ℚ) * ((5 - i - 2).factorial : ℚ))) *
            (Polynomial.bernoulliBarnes ω (5 - i - 2)).eval (-r)) =
      q / 24 *
        ((n + r) * (n ^ 2 + r ^ 2) +
          (2 * n ^ 2 + 2 * n * r + 2 * r ^ 2) * (∑ i : Fin 5, ((a i : ℕ) : ℚ)) +
          (n + r) * (∑ i : Fin 5, ((a i : ℕ) : ℚ) ^ 2) +
          ∑ i : Fin 5, ((a i : ℕ) : ℚ) ^ 2 *
            ((∑ j : Fin 5, ((a j : ℕ) : ℚ)) - ((a i : ℕ) : ℚ)) +
          3 * (n + r) * (∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, ((a i : ℕ) : ℚ) * ((a j : ℕ) : ℚ)) +
          3 * ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i,
            P / (((a i : ℕ) : ℚ) * ((a j : ℕ) : ℚ))) := by
  intro P ω
  have ha0 : ((a 0 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 0).ne_zero
  have ha1 : ((a 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 1).ne_zero
  have ha2 : ((a 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 2).ne_zero
  have ha3 : ((a 3 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 3).ne_zero
  have ha4 : ((a 4 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 4).ne_zero
  rw [show (5 - 1 : ℕ) = 4 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.reduceSub, Nat.zero_add, Nat.factorial_one, Nat.reduceAdd,
    Nat.factorial_two, show (3 : ℕ).factorial = 6 by decide,
    show (4 : ℕ).factorial = 24 by decide, Nat.factorial_zero, pow_zero, pow_one,
    Polynomial.bernoulliBarnes_three, Polynomial.bernoulliBarnes_two,
    Polynomial.bernoulliBarnes_one, Polynomial.bernoulliBarnes_zero, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Algebra.algebraMap_self, RingHom.id_apply]
  rw [sum_Ioi_finFive, sum_Ioi_finFive]
  simp only [P, Fin.prod_univ_five, Fin.sum_univ_five, ω, Units.val_inv_eq_inv_val, Units.val_mk0]
    at hnr ⊢
  have hn_eq :
      n = q * (((a 0 : ℕ) : ℚ) * ((a 1 : ℕ) : ℚ) * ((a 2 : ℕ) : ℚ) *
        ((a 3 : ℕ) : ℚ) * ((a 4 : ℕ) : ℚ)) + r := by
    linarith
  rw [hnr, hn_eq]
  field_simp [ha0, ha1, ha2, ha3, ha4]
  ring

/-- **Corollary 2.4 ($k = 5$):** Explicit reduction formula for
$A = \{a_1, a_2, a_3, a_4, a_5\}$ with $n = q a_1 a_2 a_3 a_4 a_5 + r$. -/
theorem corr45_five (a : Fin 5 → ℕ+)
    (ha : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ))
    (n q r : ℕ) (hn : n = q * (∏ i : Fin 5, (a i : ℕ)) + r) :
    (Nat.denumerant (fun i ↦ (a i : ℕ)) (n : ℤ) : ℚ) =
      (Nat.denumerant (fun i ↦ (a i : ℕ)) (r : ℤ) : ℚ) +
        (q : ℚ) / 24 *
          (((n : ℚ) + (r : ℚ)) * ((n : ℚ) ^ 2 + (r : ℚ) ^ 2) +
            (2 * (n : ℚ) ^ 2 + 2 * (n : ℚ) * (r : ℚ) + 2 * (r : ℚ) ^ 2) *
              (∑ i : Fin 5, ((a i : ℕ) : ℚ)) +
            ((n : ℚ) + (r : ℚ)) * (∑ i : Fin 5, ((a i : ℕ) : ℚ) ^ 2) +
            ∑ i : Fin 5, ((a i : ℕ) : ℚ) ^ 2 *
              ((∑ j : Fin 5, ((a j : ℕ) : ℚ)) - ((a i : ℕ) : ℚ)) +
            3 * ((n : ℚ) + (r : ℚ)) *
              (∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, ((a i : ℕ) : ℚ) * ((a j : ℕ) : ℚ)) +
            3 * ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i,
              (∏ m : Fin 5, ((a m : ℕ) : ℚ)) / (((a i : ℕ) : ℚ) * ((a j : ℕ) : ℚ))) := by
  have h := mainThm1 a ha n q r hn
  rw [Fintype.card_fin] at h
  have hnr : (n : ℚ) - (r : ℚ) = (q : ℚ) * ∏ i : Fin 5, ((a i : ℕ) : ℚ) := by
    have hnQ : (n : ℚ) = (q : ℚ) * ∏ i : Fin 5, ((a i : ℕ) : ℚ) + (r : ℚ) := by
      exact_mod_cast hn
    linarith
  have hbb := bernoulliBarnes_sum_five a (n : ℚ) (r : ℚ) (q : ℚ) hnr
  have hneg : ∀ i : ℕ, ((r : ℚ) - (n : ℚ)) ^ i = (-((n : ℚ) - (r : ℚ))) ^ i := fun i ↦ by
    congr 1; ring
  rw [h]
  simp_rw [hneg]
  rw [hbb]

/-! ### Section 4 Corollaries -/

/-- **Corollary 4.1 (Sertöz):** Let $A = \{a_1, a_2\}$ with $\gcd(A) = 1$
and $1 \le x \le a_1 + a_2 - 1$. Then $p_A(a_1 a_2 - x) = 1$. -/
theorem cor_sertoz_two (a : Fin 2 → ℕ+) (ha : Nat.Coprime (a 0 : ℕ) (a 1 : ℕ))
    {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ (a 0 : ℕ) + (a 1 : ℕ) - 1) :
    Nat.denumerant (fun i ↦ (a i : ℕ)) (((a 0 : ℕ) * (a 1 : ℕ) - x : ℕ) : ℤ) = 1 := by
  by_cases h01 : a 0 = a 1
  · have hcop : Nat.Coprime (a 0 : ℕ) (a 0 : ℕ) := by simpa [← h01] using ha
    have ha0 : (a 0 : ℕ) = 1 := by simpa [Nat.Coprime] using hcop
    have ha1 : (a 1 : ℕ) = 1 := by simpa [← h01] using ha0
    have hx_eq : x = 1 := by omega
    rw [ha0, ha1, hx_eq]
    simp [Nat.denumerant_zero (fun i ↦ (a i).pos)]
  · have ha_inj : Function.Injective a := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (h01 hij)
      · exact False.elim (h01 hij.symm)
      · rfl
    have ha_pair : Pairwise fun i j : Fin 2 ↦ Nat.Coprime (a i : ℕ) (a j : ℕ) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact ha
      · exact ha.symm
      · exact absurd rfl hij
    have hx2' : x ≤ (∑ i : Fin 2, (a i : ℕ)) - 1 := by
      simpa [Fin.sum_univ_two] using hx2
    have h := mainThm2 a ha_inj ha_pair hx1 hx2'
    have ha0 : ((a 0 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 0).ne_zero
    have ha1 : ((a 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 1).ne_zero
    rw [Fintype.card_fin] at h
    simp only [show (2 - 1 : ℕ) = 1 by decide, Finset.sum_range_one, Nat.zero_add,
      Nat.factorial_one, Nat.sub_zero, Nat.sub_self, Nat.factorial_zero, pow_zero,
      Polynomial.bernoulliBarnes_zero, Polynomial.eval_C, Fin.prod_univ_two,
      Units.val_inv_eq_inv_val, Units.val_mk0] at h
    have hQ :
        (Nat.denumerant (fun i ↦ (a i : ℕ)) (((a 0 : ℕ) * (a 1 : ℕ) - x : ℕ) : ℤ) : ℚ) = 1 := by
      rw [h, Nat.cast_mul]
      field_simp [ha0, ha1]
      push_cast
      ring
    exact_mod_cast hQ

/-- **Corollary 4.2 (Sertöz–Özlük):** Let $A = \{a_1, a_2, a_3\}$ be distinct pairwise
relatively prime positive integers and $1 \le x \le a_1 + a_2 + a_3 - 1$. Then
$$p_A(a_1 a_2 a_3 - x) = \frac{a_1 a_2 a_3 + a_1 + a_2 + a_3}{2} - x.$$ -/
theorem cor_sertozOzluk_three (a : Fin 3 → ℕ+) (ha_inj : Function.Injective a)
    (ha : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ))
    {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ (a 0 : ℕ) + (a 1 : ℕ) + (a 2 : ℕ) - 1) :
    (Nat.denumerant (fun i ↦ (a i : ℕ))
        (((a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) - x : ℕ) : ℤ) : ℚ) =
      (((a 0 : ℕ) : ℚ) * ((a 1 : ℕ) : ℚ) * ((a 2 : ℕ) : ℚ) +
        ((a 0 : ℕ) : ℚ) + ((a 1 : ℕ) : ℚ) + ((a 2 : ℕ) : ℚ)) / 2 - (x : ℚ) := by
  have hx2' : x ≤ (∑ i : Fin 3, (a i : ℕ)) - 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hx2
  have h := mainThm2 a ha_inj ha hx1 hx2'
  rw [Fintype.card_fin] at h
  simp only [Fin.prod_univ_three] at h
  push_cast at h
  rw [bernoulliBarnes_sum_three] at h
  have ha0 : ((a 0 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 0).ne_zero
  have ha1 : ((a 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 1).ne_zero
  have ha2 : ((a 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 2).ne_zero
  rw [h]
  field_simp [ha0, ha1, ha2]
  ring

/-- **Corollary 4.3 ($k = 4$):** Explicit formula for $p_A(a_1 a_2 a_3 a_4 - x)$ when
$1 \le x \le a_1 + a_2 + a_3 + a_4 - 1$, where $n = a_1 a_2 a_3 a_4 - x$. -/
theorem cor_sec4_four (a : Fin 4 → ℕ+) (ha_inj : Function.Injective a)
    (ha : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ))
    {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ (∑ i : Fin 4, (a i : ℕ)) - 1) :
    let n : ℕ := (∏ i : Fin 4, (a i : ℕ)) - x
    (Nat.denumerant (fun i ↦ (a i : ℕ)) (n : ℤ) : ℚ) =
      (1 / 12 : ℚ) *
        (3 * ((n : ℚ) - (x : ℚ)) *
            (((a 0 : ℕ) : ℚ) + ((a 1 : ℕ) : ℚ) + ((a 2 : ℕ) : ℚ) + ((a 3 : ℕ) : ℚ)) +
          2 * ((n : ℚ) - (x : ℚ)) ^ 2 + 2 * (n : ℚ) * (x : ℚ) +
          (((a 0 : ℕ) : ℚ) + ((a 1 : ℕ) : ℚ) + ((a 2 : ℕ) : ℚ) + ((a 3 : ℕ) : ℚ)) ^ 2 +
          (((a 0 : ℕ) : ℚ) * ((a 1 : ℕ) : ℚ) + ((a 0 : ℕ) : ℚ) * ((a 2 : ℕ) : ℚ) +
            ((a 0 : ℕ) : ℚ) * ((a 3 : ℕ) : ℚ) + ((a 1 : ℕ) : ℚ) * ((a 2 : ℕ) : ℚ) +
            ((a 1 : ℕ) : ℚ) * ((a 3 : ℕ) : ℚ) + ((a 2 : ℕ) : ℚ) * ((a 3 : ℕ) : ℚ))) := by
  intro n
  have h := mainThm2 a ha_inj ha hx1 hx2
  rw [Fintype.card_fin] at h
  have hxP : x ≤ ∏ i : Fin 4, (a i : ℕ) :=
    le_trans hx2 (sum_sub_one_le_prod_of_injective a ha_inj)
  have hn_cast : (n : ℚ) = (∏ i : Fin 4, ((a i : ℕ) : ℚ)) - (x : ℚ) := by
    dsimp only [n]
    rw [Nat.cast_sub hxP]
    push_cast
    rfl
  have hnr : (n : ℚ) - (-(x : ℚ)) = 1 * ∏ i : Fin 4, ((a i : ℕ) : ℚ) := by
    rw [hn_cast]
    ring
  have hbb := bernoulliBarnes_sum_four a (n : ℚ) (-(x : ℚ)) 1 hnr
  rw [neg_neg] at hbb
  have hP_cast : ((∏ i : Fin 4, (a i : ℕ) : ℕ) : ℚ) = ∏ i : Fin 4, ((a i : ℕ) : ℚ) := by
    push_cast
    rfl
  have hP_eq : ∏ i : Fin 4, ((a i : ℕ) : ℚ) = (n : ℚ) - (-(x : ℚ)) := by
    rw [hnr, one_mul]
  rw [h, hP_cast, hP_eq, hbb]
  ring

/-- **Corollary 4.3 ($k = 5$):** Explicit formula for $p_A(a_1 a_2 a_3 a_4 a_5 - x)$ when
$1 \le x \le a_1 + a_2 + a_3 + a_4 + a_5 - 1$, where $n = a_1 a_2 a_3 a_4 a_5 - x$. -/
theorem cor_sec4_five (a : Fin 5 → ℕ+) (ha_inj : Function.Injective a)
    (ha : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ))
    {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ (∑ i : Fin 5, (a i : ℕ)) - 1) :
    let n : ℕ := (∏ i : Fin 5, (a i : ℕ)) - x
    (Nat.denumerant (fun i ↦ (a i : ℕ)) (n : ℤ) : ℚ) =
      (1 / 24 : ℚ) *
        (((n : ℚ) - (x : ℚ)) * ((n : ℚ) ^ 2 + (x : ℚ) ^ 2) +
          (2 * (n : ℚ) ^ 2 - 2 * (n : ℚ) * (x : ℚ) + 2 * (x : ℚ) ^ 2) *
            (∑ i : Fin 5, ((a i : ℕ) : ℚ)) +
          ((n : ℚ) - (x : ℚ)) * (∑ i : Fin 5, ((a i : ℕ) : ℚ) ^ 2) +
          ∑ i : Fin 5, ((a i : ℕ) : ℚ) ^ 2 *
            ((∑ j : Fin 5, ((a j : ℕ) : ℚ)) - ((a i : ℕ) : ℚ)) +
          3 * ((n : ℚ) - (x : ℚ)) *
            (∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, ((a i : ℕ) : ℚ) * ((a j : ℕ) : ℚ)) +
          3 * ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i,
            (∏ m : Fin 5, ((a m : ℕ) : ℚ)) / (((a i : ℕ) : ℚ) * ((a j : ℕ) : ℚ))) := by
  intro n
  have h := mainThm2 a ha_inj ha hx1 hx2
  rw [Fintype.card_fin] at h
  have hxP : x ≤ ∏ i : Fin 5, (a i : ℕ) :=
    le_trans hx2 (sum_sub_one_le_prod_of_injective a ha_inj)
  have hn_cast : (n : ℚ) = (∏ i : Fin 5, ((a i : ℕ) : ℚ)) - (x : ℚ) := by
    dsimp only [n]
    rw [Nat.cast_sub hxP]
    push_cast
    rfl
  have hnr : (n : ℚ) - (-(x : ℚ)) = 1 * ∏ i : Fin 5, ((a i : ℕ) : ℚ) := by
    rw [hn_cast]
    ring
  have hbb := bernoulliBarnes_sum_five a (n : ℚ) (-(x : ℚ)) 1 hnr
  rw [neg_neg] at hbb
  have hP_cast : ((∏ i : Fin 5, (a i : ℕ) : ℕ) : ℚ) = ∏ i : Fin 5, ((a i : ℕ) : ℚ) := by
    push_cast
    rfl
  have hP_eq : ∏ i : Fin 5, ((a i : ℕ) : ℚ) = (n : ℚ) - (-(x : ℚ)) := by
    rw [hnr, one_mul]
  dsimp only at hbb
  rw [hP_eq] at hbb
  rw [h, hP_cast, hP_eq, hbb]
  ring

/-! ### Corollary 5.1 and Brown–Chou–Shiue Specializations -/

/-- **Corollary 5.1:** Let $A = \{a_1, a_2, a_3\}$ be pairwise relatively prime
positive integers and $a_1 + a_2 + a_3 \le x \le a_1 a_2 a_3$. Then
$$p_A(a_1 a_2 a_3 - x) - p_A(x - a_1 - a_2 - a_3) =
\frac{a_1 a_2 a_3 + a_1 + a_2 + a_3}{2} - x.$$ -/
theorem corr51 (a : Fin 3 → ℕ+)
    (ha : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ))
    {x : ℕ} (hx1 : (a 0 : ℕ) + (a 1 : ℕ) + (a 2 : ℕ) ≤ x)
    (hx2 : x ≤ (a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ)) :
    (Nat.denumerant (fun i ↦ (a i : ℕ))
          (((a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) - x : ℕ) : ℤ) : ℚ) -
        (Nat.denumerant (fun i ↦ (a i : ℕ))
          ((x - (a 0 : ℕ) - (a 1 : ℕ) - (a 2 : ℕ) : ℕ) : ℤ) : ℚ) =
      (((a 0 : ℕ) : ℚ) * ((a 1 : ℕ) : ℚ) * ((a 2 : ℕ) : ℚ) +
        ((a 0 : ℕ) : ℚ) + ((a 1 : ℕ) : ℚ) + ((a 2 : ℕ) : ℚ)) / 2 - (x : ℚ) := by
  have hx1' : (∑ i : Fin 3, (a i : ℕ)) ≤ x := by
    simpa [Fin.sum_univ_three, add_assoc] using hx1
  have hx2' : x ≤ ∏ i : Fin 3, (a i : ℕ) := by
    simpa [Fin.prod_univ_three] using hx2
  have h := mainThm3 a ha hx1' hx2'
  rw [Fintype.card_fin] at h
  simp only [Fin.prod_univ_three] at h
  push_cast at h
  rw [bernoulliBarnes_sum_three] at h
  have hsub : x - ∑ i : Fin 3, (a i : ℕ) = x - (a 0 : ℕ) - (a 1 : ℕ) - (a 2 : ℕ) := by
    rw [Fin.sum_univ_three]
    omega
  rw [hsub, show ((-1 : ℚ) ^ 3) = -1 by norm_num] at h
  have ha0 : ((a 0 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 0).ne_zero
  have ha1 : ((a 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 1).ne_zero
  have ha2 : ((a 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a 2).ne_zero
  have hlhs :
      (Nat.denumerant (fun i ↦ (a i : ℕ))
            (((a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) - x : ℕ) : ℤ) : ℚ) -
          (Nat.denumerant (fun i ↦ (a i : ℕ))
            ((x - (a 0 : ℕ) - (a 1 : ℕ) - (a 2 : ℕ) : ℕ) : ℤ) : ℚ) =
        (Nat.denumerant (fun i ↦ (a i : ℕ))
            (((a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) - x : ℕ) : ℤ) : ℚ) +
          (-1 : ℚ) *
            (Nat.denumerant (fun i ↦ (a i : ℕ))
              ((x - (a 0 : ℕ) - (a 1 : ℕ) - (a 2 : ℕ) : ℕ) : ℤ) : ℚ) := by
    ring
  rw [hlhs, h]
  field_simp [ha0, ha1, ha2]
  ring

/-- **Brown–Chou–Shiue, $x = a_1 + a_2 + a_3$:**
$$p_A(a_1 a_2 a_3 - a_1 - a_2 - a_3) = \frac{a_1 a_2 a_3 - a_1 - a_2 - a_3}{2} + 1.$$ -/
theorem brownChouShiue_sum (a : Fin 3 → ℕ+)
    (ha : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ))
    (hx : (a 0 : ℕ) + (a 1 : ℕ) + (a 2 : ℕ) ≤ (a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ)) :
    (Nat.denumerant (fun i ↦ (a i : ℕ))
        (((a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) - (a 0 : ℕ) - (a 1 : ℕ) - (a 2 : ℕ) : ℕ) : ℤ) : ℚ) =
      (((a 0 : ℕ) : ℚ) * ((a 1 : ℕ) : ℚ) * ((a 2 : ℕ) : ℚ) -
        ((a 0 : ℕ) : ℚ) - ((a 1 : ℕ) : ℚ) - ((a 2 : ℕ) : ℚ)) / 2 + 1 := by
  have h := corr51 a ha (x := (a 0 : ℕ) + (a 1 : ℕ) + (a 2 : ℕ)) le_rfl hx
  have hzero : (a 0 : ℕ) + (a 1 : ℕ) + (a 2 : ℕ) - (a 0 : ℕ) - (a 1 : ℕ) - (a 2 : ℕ) = 0 := by
    omega
  have hprod :
      (a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) - ((a 0 : ℕ) + (a 1 : ℕ) + (a 2 : ℕ)) =
        (a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) - (a 0 : ℕ) - (a 1 : ℕ) - (a 2 : ℕ) := by
    omega
  rw [hzero, Nat.cast_zero, Nat.denumerant_zero (fun i ↦ (a i).pos), hprod] at h
  push_cast at h ⊢
  linarith

/-- **Brown–Chou–Shiue, $x = a_1 + a_2 + a_3 + 1$:**
$$p_A(a_1 a_2 a_3 - a_1 - a_2 - a_3 - 1) =
p_A(1) + \frac{a_1 a_2 a_3 - a_1 - a_2 - a_3}{2} - 1.$$ -/
theorem brownChouShiue_sum_add_one (a : Fin 3 → ℕ+)
    (ha : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ))
    (hx : (a 0 : ℕ) + (a 1 : ℕ) + (a 2 : ℕ) + 1 ≤ (a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ)) :
    (Nat.denumerant (fun i ↦ (a i : ℕ))
        (((a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) - (a 0 : ℕ) - (a 1 : ℕ) - (a 2 : ℕ) - 1 : ℕ) :
          ℤ) : ℚ) =
      (Nat.denumerant (fun i ↦ (a i : ℕ)) (1 : ℤ) : ℚ) +
        (((a 0 : ℕ) : ℚ) * ((a 1 : ℕ) : ℚ) * ((a 2 : ℕ) : ℚ) -
          ((a 0 : ℕ) : ℚ) - ((a 1 : ℕ) : ℚ) - ((a 2 : ℕ) : ℚ)) / 2 - 1 := by
  have h := corr51 a ha (x := (a 0 : ℕ) + (a 1 : ℕ) + (a 2 : ℕ) + 1) (by omega) hx
  have hone :
      (a 0 : ℕ) + (a 1 : ℕ) + (a 2 : ℕ) + 1 - (a 0 : ℕ) - (a 1 : ℕ) - (a 2 : ℕ) = 1 := by
    omega
  have hprod :
      (a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) - ((a 0 : ℕ) + (a 1 : ℕ) + (a 2 : ℕ) + 1) =
        (a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) - (a 0 : ℕ) - (a 1 : ℕ) - (a 2 : ℕ) - 1 := by
    omega
  rw [hone, Nat.cast_one, hprod] at h
  push_cast at h ⊢
  linarith

/-- Specialization of `brownChouShiue_sum_add_one` when $a_1, a_2, a_3 \ge 2$, where $p_A(1) = 0$
holds automatically (`Section 5` note). -/
theorem brownChouShiue_sum_add_one_of_two_le (a : Fin 3 → ℕ+)
    (ha : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ))
    (ha2 : ∀ i : Fin 3, 2 ≤ (a i : ℕ)) :
    Nat.denumerant (fun i ↦ (a i : ℕ)) (1 : ℤ) = 0 ∧
      (Nat.denumerant (fun i ↦ (a i : ℕ))
          (((a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) - (a 0 : ℕ) - (a 1 : ℕ) - (a 2 : ℕ) - 1 : ℕ) :
            ℤ) : ℚ) =
        (((a 0 : ℕ) : ℚ) * ((a 1 : ℕ) : ℚ) * ((a 2 : ℕ) : ℚ) -
          ((a 0 : ℕ) : ℚ) - ((a 1 : ℕ) : ℚ) - ((a 2 : ℕ) : ℚ)) / 2 - 1 := by
  have hp1 : Nat.denumerant (fun i ↦ (a i : ℕ)) (1 : ℤ) = 0 := by
    rw [Nat.denumerant_def]
    have hemp : Nat.coinRepSet (fun i ↦ (a i : ℕ)) 1 = ∅ := by
      ext x
      simp only [Nat.mem_coinRepSet_iff, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hx0 : ∀ i : Fin 3, x i = 0 := by
        intro i
        have hle : ((a i : ℕ) : ℤ) * (x i : ℤ) ≤ 1 := by
          rw [← hx]
          exact Finset.single_le_sum
            (fun j _ ↦ mul_nonneg (Nat.cast_nonneg (α := ℤ) _) (Nat.cast_nonneg (α := ℤ) _))
            (Finset.mem_univ i)
        have h2 : (2 : ℤ) ≤ (a i : ℕ) := by exact_mod_cast ha2 i
        nlinarith
      have hzero : ∑ i : Fin 3, ((a i : ℕ) : ℤ) * (x i : ℤ) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hx0 i, Nat.cast_zero, mul_zero]
      omega
    rw [hemp, Set.ncard_empty]
  have hle : (a 0 : ℕ) + (a 1 : ℕ) + (a 2 : ℕ) + 1 ≤ (a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) := by
    have h0 : 2 ≤ (a 0 : ℕ) := ha2 0
    have h1 : 2 ≤ (a 1 : ℕ) := ha2 1
    have h2 : 2 ≤ (a 2 : ℕ) := ha2 2
    have h01 : (a 0 : ℕ) + (a 1 : ℕ) ≤ (a 0 : ℕ) * (a 1 : ℕ) := by nlinarith
    have h01_4 : 4 ≤ (a 0 : ℕ) * (a 1 : ℕ) := by nlinarith
    have h012 : (a 0 : ℕ) * (a 1 : ℕ) + (a 2 : ℕ) + 1 ≤ ((a 0 : ℕ) * (a 1 : ℕ)) * (a 2 : ℕ) := by
      nlinarith
    omega
  have hval := brownChouShiue_sum_add_one a ha hle
  rw [hp1, Nat.cast_zero, zero_add] at hval
  exact ⟨hp1, hval⟩

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- Joint intended-domain witness for `k = 3` (`A = {2, 3, 5}`): pairwise coprime, injective,
satisfying `2 ≤ a_i`, instantiating Theorems 1.1–1.3, Section 3 recursion, Corollary 5.1, and
the Brown–Chou–Shiue identities with nontrivial values $p_A(20) = 11$, $p_A(19) = 9$,
$p_A(25) = 15$, $p_A(30) = 21$, and $p_A(60) = 71$. -/
theorem witness_coprime_three :
    let a : Fin 3 → ℕ+ := ![⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]
    Function.Injective a ∧
      (Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ)) ∧
      (∀ i : Fin 3, 2 ≤ (a i : ℕ)) ∧
      Nat.denumerant (fun i ↦ (a i : ℕ)) (20 : ℤ) = 11 ∧
      Nat.denumerant (fun i ↦ (a i : ℕ)) (19 : ℤ) = 9 ∧
      Nat.denumerant (fun i ↦ (a i : ℕ)) (25 : ℤ) = 15 ∧
      Nat.denumerant (fun i ↦ (a i : ℕ)) (30 : ℤ) = 21 ∧
      Nat.denumerant (fun i ↦ (a i : ℕ)) (60 : ℤ) = 71 := by
  intro a
  have hinj : Function.Injective a := by decide
  have hcop : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have ha2 : ∀ i : Fin 3, 2 ≤ (a i : ℕ) := by
    intro i
    fin_cases i <;> simp [a]
  have h20 : Nat.denumerant (fun i ↦ (a i : ℕ)) (20 : ℤ) = 11 := by
    have h := brownChouShiue_sum a hcop (by simp [a])
    have h1 : (a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) - (a 0 : ℕ) - (a 1 : ℕ) - (a 2 : ℕ) = 20 := by
      simp [a]
    rw [h1, Nat.cast_ofNat] at h
    have hQ : (Nat.denumerant (fun i ↦ (a i : ℕ)) (20 : ℤ) : ℚ) = 11 := by
      rw [h]
      simp [a]
      norm_num
    exact_mod_cast hQ
  have h19 : Nat.denumerant (fun i ↦ (a i : ℕ)) (19 : ℤ) = 9 := by
    have h := (brownChouShiue_sum_add_one_of_two_le a hcop ha2).2
    have h1 :
        (a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) - (a 0 : ℕ) - (a 1 : ℕ) - (a 2 : ℕ) - 1 = 19 := by
      simp [a]
    rw [h1, Nat.cast_ofNat] at h
    have hQ : (Nat.denumerant (fun i ↦ (a i : ℕ)) (19 : ℤ) : ℚ) = 9 := by
      rw [h]
      simp [a]
      norm_num
    exact_mod_cast hQ
  have h25 : Nat.denumerant (fun i ↦ (a i : ℕ)) (25 : ℤ) = 15 := by
    have h := cor_sertozOzluk_three a hinj hcop (x := 5) (by decide) (by simp [a])
    have h1 : (a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) - 5 = 25 := by simp [a]
    rw [h1, Nat.cast_ofNat] at h
    have hQ : (Nat.denumerant (fun i ↦ (a i : ℕ)) (25 : ℤ) : ℚ) = 15 := by
      rw [h]
      simp [a]
      norm_num
    exact_mod_cast hQ
  have h30 : Nat.denumerant (fun i ↦ (a i : ℕ)) (30 : ℤ) = 21 := by
    have hn : (30 : ℕ) = 1 * (∏ i : Fin 3, (a i : ℕ)) + 0 := by simp [a, Fin.prod_univ_three]
    have hrec := recursiveFormula a (by simp) hcop 30 1 0 hn
    rw [Fintype.card_fin] at hrec
    dsimp only at hrec
    have hcoeff1 :
        recCoeff (fun i ↦ PowerSeries.coeff i (PowerSeries.derivative (recLogSeries a 30 0))) 1 =
          -20 := by
      rw [recCoeff_succ, Finset.sum_range_one, Nat.sub_zero, recCoeff_zero, one_mul,
        PowerSeries.coeff_derivative, recLogSeries_def, map_add, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X, PowerSeries.coeff_mk]
      simp [a, Fin.sum_univ_three, MvPolynomial.psum, bernoulli'_one]
      norm_num
    rw [show (3 - 2 : ℕ) = 1 by decide, hcoeff1, Nat.cast_zero,
      Nat.denumerant_zero (fun i ↦ (a i).pos), Nat.cast_ofNat] at hrec
    have hQ : (Nat.denumerant (fun i ↦ (a i : ℕ)) (30 : ℤ) : ℚ) = 21 := by
      rw [hrec]
      norm_num
    exact_mod_cast hQ
  have h60 : Nat.denumerant (fun i ↦ (a i : ℕ)) (60 : ℤ) = 71 := by
    have hn : (60 : ℕ) = 2 * ((a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ)) + 0 := by simp [a]
    have h := corr23_three a hcop 60 2 0 hn
    rw [Nat.cast_zero, Nat.denumerant_zero (fun i ↦ (a i).pos), Nat.cast_ofNat] at h
    have hQ : (Nat.denumerant (fun i ↦ (a i : ℕ)) (60 : ℤ) : ℚ) = 71 := by
      rw [h]
      simp [a]
      norm_num
    exact_mod_cast hQ
  exact ⟨hinj, hcop, ha2, h20, h19, h25, h30, h60⟩

/-- Joint intended-domain witness for `k = 4` (`A = {2, 3, 5, 7}`): pairwise coprime, injective,
instantiating `corr45_four`, `cor_sec4_four`, and `mainThm1`–`mainThm3` with exact denumerant
values $p_A(200) = 7190$ and $p_A(210) = 8276$. -/
theorem witness_coprime_four :
    let a : Fin 4 → ℕ+ := ![⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩]
    Function.Injective a ∧
      (Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ)) ∧
      Nat.denumerant (fun i ↦ (a i : ℕ)) (200 : ℤ) = 7190 ∧
      Nat.denumerant (fun i ↦ (a i : ℕ)) (210 : ℤ) = 8276 := by
  intro a
  have hinj : Function.Injective a := by decide
  have hcop : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have h200 : Nat.denumerant (fun i ↦ (a i : ℕ)) (200 : ℤ) = 7190 := by
    have hx2 : (10 : ℕ) ≤ (∑ i : Fin 4, (a i : ℕ)) - 1 := by
      simp [a, Fin.sum_univ_four]
    have h := cor_sec4_four a hinj hcop (x := 10) (by decide) hx2
    have h1 : (∏ i : Fin 4, (a i : ℕ)) - 10 = 200 := by simp [a, Fin.prod_univ_four]
    dsimp only at h
    rw [h1, Nat.cast_ofNat] at h
    have hQ : (Nat.denumerant (fun i ↦ (a i : ℕ)) (200 : ℤ) : ℚ) = 7190 := by
      rw [h]
      simp [a]
      norm_num
    exact_mod_cast hQ
  have h210 : Nat.denumerant (fun i ↦ (a i : ℕ)) (210 : ℤ) = 8276 := by
    have hn : (210 : ℕ) = 1 * (∏ i : Fin 4, (a i : ℕ)) + 0 := by simp [a, Fin.prod_univ_four]
    have h := corr45_four a hcop 210 1 0 hn
    rw [Nat.cast_zero, Nat.denumerant_zero (fun i ↦ (a i).pos), Nat.cast_one,
      Nat.cast_ofNat] at h
    have hQ : (Nat.denumerant (fun i ↦ (a i : ℕ)) (210 : ℤ) : ℚ) = 8276 := by
      rw [h]
      simp [a]
      norm_num
    exact_mod_cast hQ
  exact ⟨hinj, hcop, h200, h210⟩

/-- Joint intended-domain witness for `k = 5` (`A = {2, 3, 5, 7, 11}`): pairwise coprime,
injective, instantiating `corr45_five`, `cor_sec4_five`, and `mainThm1`–`mainThm3` with exact
denumerant values $p_A(2300) = 517156231$ and $p_A(2310) = 526154042$. -/
theorem witness_coprime_five :
    let a : Fin 5 → ℕ+ :=
      ![⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩]
    Function.Injective a ∧
      (Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ)) ∧
      Nat.denumerant (fun i ↦ (a i : ℕ)) (2300 : ℤ) = 517156231 ∧
      Nat.denumerant (fun i ↦ (a i : ℕ)) (2310 : ℤ) = 526154042 := by
  intro a
  have hinj : Function.Injective a := by decide
  have hcop : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have h2300 : Nat.denumerant (fun i ↦ (a i : ℕ)) (2300 : ℤ) = 517156231 := by
    have hx2 : (10 : ℕ) ≤ (∑ i : Fin 5, (a i : ℕ)) - 1 := by
      simp [a, Fin.sum_univ_five]
    have h := cor_sec4_five a hinj hcop (x := 10) (by decide) hx2
    have h1 : (∏ i : Fin 5, (a i : ℕ)) - 10 = 2300 := by simp [a, Fin.prod_univ_five]
    dsimp only at h
    rw [h1, Nat.cast_ofNat] at h
    have hQ : (Nat.denumerant (fun i ↦ (a i : ℕ)) (2300 : ℤ) : ℚ) = 517156231 := by
      rw [h]
      rw [sum_Ioi_finFive, sum_Ioi_finFive]
      simp [a, Fin.sum_univ_five, Fin.prod_univ_five]
      norm_num
    exact_mod_cast hQ
  have h2310 : Nat.denumerant (fun i ↦ (a i : ℕ)) (2310 : ℤ) = 526154042 := by
    have hn : (2310 : ℕ) = 1 * (∏ i : Fin 5, (a i : ℕ)) + 0 := by simp [a, Fin.prod_univ_five]
    have h := corr45_five a hcop 2310 1 0 hn
    rw [Nat.cast_zero, Nat.denumerant_zero (fun i ↦ (a i).pos), Nat.cast_one,
      Nat.cast_ofNat] at h
    have hQ : (Nat.denumerant (fun i ↦ (a i : ℕ)) (2310 : ℤ) : ℚ) = 526154042 := by
      rw [h]
      rw [sum_Ioi_finFive, sum_Ioi_finFive]
      simp [a, Fin.sum_univ_five, Fin.prod_univ_five]
      norm_num
    exact_mod_cast hQ
  exact ⟨hinj, hcop, h2300, h2310⟩

end

end Papers.arxiv_2404_13989
