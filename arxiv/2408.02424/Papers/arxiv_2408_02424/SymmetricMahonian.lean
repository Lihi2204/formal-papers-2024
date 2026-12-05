module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kessouri, Moussa Ahmia, Hasan Arslan,
   Salim Mesbahi, "Combinatorics of $q$-Mahonian numbers of type $B$ and log-concavity",
   arXiv:2408.02424, https://arxiv.org/abs/2408.02424v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BoundedWeakComposition
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_2408_02424.SymmetricInversions
public import Papers.arxiv_2408_02424.SymmetricMajorIndex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-!
# Classical Symmetric-Group Mahonian Numbers and $q$-Analogues

This module formalizes the classical Mahonian numbers $i(n, k)$ and Ghemit–Ahmia $q$-Mahonian
numbers $i_q(n, k)$ from Section 2 of Kessouri, Ahmia, Arslan, and Mesbahi (`arXiv:2408.02424v1`)
on canonical shared carriers (`Combinatorics.boundedWeakCompositions`, `QAnalogue.qInt`,
`QAnalogue.qFactorial`):

- Classical Mahonian numbers `symmMahonian n k` ($i(n, k)$), generating polynomial
  `sum_range_symmMahonian_mul_pow`, and balls-in-boxes interpretation
  `symmMahonian_eq_card_boundedWeakCompositions`.
- Ghemit–Ahmia $q$-Mahonian numbers `qSymmMahonian q n k` ($i_q(n, k)$), polynomial variant
  `polyQSymmMahonian R n k`, specialization `qSymmMahonian_one`, and Theorem
  `\label{qrl1,qrl2,qrl3}` (`qSymmMahonian_sum_rec`, repaired `qSymmMahonian_sub_rec`, and
  `qSymmMahonian_symm`).

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.02424v1`, lines 180–222):
- Classical Mahonian numbers $i(n, k)$, balls-in-boxes, and row GF (lines 180–196):
  `symmInvFinset`, `symmMahonian`, `symmMahonian_eq_card_boundedWeakCompositions`,
  `sum_range_symmMahonian_mul_pow`.
- Ghemit–Ahmia $q$-Mahonian numbers $i_q(n, k)$ and Theorem `\label{qrl1,qrl2,qrl3}`
  (lines 200–222): `qSymmGF`, `qSymmMahonian`, `polyQSymmMahonian`, `qSymmMahonian_one`,
  `qSymmMahonian_sum_rec`, `qSymmMahonian_sub_rec`, `qSymmMahonian_symm`.

## Formalization Notes

Equation `\label{qrl2}` (`paper.tex:216`) prints $i_q(n - 1, k - 1)$ instead of $i_q(n, k - 1)$ in
the middle term; `qSymmMahonian_sub_rec` proves the corrected identity, while `Errata.lean` gives an
explicit refutation of the literal printed equation at $n = 3, k = 2$.
-/

public section

open scoped Finset Polynomial

namespace Papers.arxiv_2408_02424

section MahonianAndGhemitAhmia

/-- Set of permutations in `Equiv.Perm (Fin n)` having `k` inversions. -/
def symmInvFinset (n : ℕ) (k : ℤ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ ↦ (symmInv σ : ℤ) = k

@[simp, grind =] theorem mem_symmInvFinset_iff {n : ℕ} {k : ℤ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ symmInvFinset n k ↔ (symmInv σ : ℤ) = k := by
  simp [symmInvFinset]

/-- The classical Mahonian number $i(n, k) = |\{\sigma \in S_n : \mathrm{inv}(\sigma) = k\}|$. -/
def symmMahonian (n : ℕ) (k : ℤ) : ℕ :=
  #(symmInvFinset n k)

lemma symmMahonian_def (n : ℕ) (k : ℤ) : symmMahonian n k = #(symmInvFinset n k) := by
  rfl

theorem symmMahonian_eq_zero_of_lt_zero {n : ℕ} {k : ℤ} (hk : k < 0) : symmMahonian n k = 0 := by
  rw [symmMahonian_def, Finset.card_eq_zero, symmInvFinset, Finset.filter_eq_empty_iff]
  intro σ _
  omega

theorem symmMahonian_eq_zero_of_choose_two_lt {n : ℕ} {k : ℤ} (hk : (n.choose 2 : ℤ) < k) :
    symmMahonian n k = 0 := by
  rw [symmMahonian_def, Finset.card_eq_zero, symmInvFinset, Finset.filter_eq_empty_iff]
  intro σ _
  have hle : (symmInv σ : ℤ) ≤ (n.choose 2 : ℤ) := by exact_mod_cast symmInv_le_choose_two σ
  omega

/-- Row generating function for classical Mahonian numbers:
$\sum_{k = 0}^{\binom{n}{2}} i(n, k) z^k = \prod_{j = 0}^{n - 1} \sum_{t = 0}^j z^t$. -/
theorem sum_range_symmMahonian_mul_pow {R : Type*} [CommSemiring R] (n : ℕ) (z : R) :
    (∑ k ∈ Finset.range (n.choose 2 + 1), (symmMahonian n k : R) * z ^ k) =
      ∏ j ∈ Finset.range n, ∑ t ∈ Finset.range (j + 1), z ^ t := by
  have hfib : (∑ k ∈ Finset.range (n.choose 2 + 1), (symmMahonian n k : R) * z ^ k) =
      ∑ σ : Equiv.Perm (Fin n), z ^ symmInv σ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) ↦ symmInv σ)
      (t := Finset.range (n.choose 2 + 1))
      (fun σ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (symmInv_le_choose_two σ)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hset : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ symmInv σ = k) =
        symmInvFinset n (k : ℤ) := by
      ext σ; simp
    have hcongr : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ symmInv σ = k),
          z ^ symmInv σ = ∑ _σ ∈ symmInvFinset n (k : ℤ), z ^ k := by
      rw [← hset]
      exact Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, symmMahonian_def]
  rw [hfib, sum_perm_pow_symmInv, QAnalogue.qFactorial_def]
  exact Finset.prod_congr rfl fun j _ ↦ QAnalogue.qInt_def z (j + 1)

/-- Balls-in-boxes interpretation of `symmMahonian n k`: equals the number of ways to distribute
`k` balls among `n` boxes (indexed by `Fin n`) where box `j` holds at most `j` balls. -/
theorem symmMahonian_eq_card_boundedWeakCompositions (n k : ℕ) :
    symmMahonian n k = #(Combinatorics.boundedWeakCompositions (fun j : Fin n ↦ j.1) k) := by
  rw [symmMahonian_def]
  refine Finset.card_bij (fun σ _ j ↦ (lehmerCode n σ j).1) (fun σ hσ ↦ ?_)
    (fun σ₁ _ σ₂ _ h ↦ ?_) (fun x hx ↦ ?_)
  · rw [mem_symmInvFinset_iff] at hσ
    have hk : symmInv σ = k := by exact_mod_cast hσ
    refine Combinatorics.mem_boundedWeakCompositions_iff.mpr ⟨fun j ↦ ?_, ?_⟩
    · exact Nat.le_of_lt_succ (lehmerCode n σ j).2
    · rw [← symmInv_eq_sum_lehmerCode, hk]
  · apply (lehmerCode n).injective
    funext j; ext; exact congrFun h j
  · rcases Combinatorics.mem_boundedWeakCompositions_iff.mp hx with ⟨hle, hsum⟩
    let f : (j : Fin n) → Fin (j.1 + 1) := fun j ↦ ⟨x j, Nat.lt_succ_of_le (hle j)⟩
    refine ⟨(lehmerCode n).symm f, ?_, ?_⟩
    · rw [mem_symmInvFinset_iff, symmInv_eq_sum_lehmerCode]
      have hleft : ∀ j : Fin n, (lehmerCode n ((lehmerCode n).symm f) j).1 = x j := by
        intro j; simp [f]
      simp_rw [hleft, hsum]
    · funext j; simp [f]

/-- Generating polynomial of the Ghemit–Ahmia $q$-Mahonian numbers $i_q(n, k)$:
$\prod_{j = 0}^{n - 1} \sum_{t = 0}^j (q^j Z)^t \in R[Z]$. -/
noncomputable def qSymmGF {R : Type*} [CommSemiring R] (q : R) (n : ℕ) : R[X] :=
  ∏ j ∈ Finset.range n, ∑ t ∈ Finset.range (j + 1), (Polynomial.C q ^ j * Polynomial.X) ^ t

lemma qSymmGF_def {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qSymmGF q n = ∏ j ∈ Finset.range n,
      ∑ t ∈ Finset.range (j + 1), (Polynomial.C q ^ j * Polynomial.X) ^ t := by
  rfl

@[simp] theorem qSymmGF_zero {R : Type*} [CommSemiring R] (q : R) : qSymmGF q 0 = 1 := by
  simp [qSymmGF_def]

@[simp] theorem qSymmGF_one {R : Type*} [CommSemiring R] (q : R) : qSymmGF q 1 = 1 := by
  simp [qSymmGF_def]

theorem qSymmGF_succ {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qSymmGF q (n + 1) =
      qSymmGF q n * ∑ t ∈ Finset.range (n + 1), (Polynomial.C q ^ n * Polynomial.X) ^ t := by
  simp [qSymmGF_def, Finset.prod_range_succ]

/-- The Ghemit–Ahmia $q$-Mahonian number $i_q(n, k)$ for integer `k : ℤ`, defined as the
coefficient of $Z^k$ in `qSymmGF q n` for `k ≥ 0` and `0` for `k < 0`. -/
noncomputable def qSymmMahonian {R : Type*} [CommSemiring R] (q : R) (n : ℕ) (k : ℤ) : R :=
  if 0 ≤ k then (qSymmGF q n).coeff k.toNat else 0

lemma qSymmMahonian_def {R : Type*} [CommSemiring R] (q : R) (n : ℕ) (k : ℤ) :
    qSymmMahonian q n k = if 0 ≤ k then (qSymmGF q n).coeff k.toNat else 0 := by
  rfl

/-- Universal polynomial $q$-Mahonian polynomial $i_X(n, k) \in R[X]$. -/
noncomputable def polyQSymmMahonian (R : Type*) [CommSemiring R] (n : ℕ) (k : ℤ) : R[X] :=
  qSymmMahonian (Polynomial.X : R[X]) n k

@[simp] theorem qSymmMahonian_natCast {R : Type*} [CommSemiring R] (q : R) (n k : ℕ) :
    qSymmMahonian q n (k : ℤ) = (qSymmGF q n).coeff k := by
  simp [qSymmMahonian_def]

theorem qSymmMahonian_eq_zero_of_lt_zero {R : Type*} [CommSemiring R] (q : R) (n : ℕ)
    {k : ℤ} (hk : k < 0) : qSymmMahonian q n k = 0 := by
  simp [qSymmMahonian_def, not_le.mpr hk]

private theorem degree_qSymmGF_le {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (qSymmGF q n).degree ≤ ((n.choose 2 : ℕ) : WithBot ℕ) := by
  induction n with
  | zero => simp [qSymmGF_zero]
  | succ n ih =>
    rw [qSymmGF_succ]
    refine (Polynomial.degree_mul_le _ _).trans ?_
    have hfac : (∑ t ∈ Finset.range (n + 1), (Polynomial.C q ^ n * Polynomial.X) ^ t).degree ≤
        (n : WithBot ℕ) := by
      refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le_iff.mpr fun t ht ↦ ?_)
      rw [mul_pow, ← map_pow, ← map_pow]
      exact (Polynomial.degree_C_mul_X_pow_le t ((q ^ n) ^ t)).trans
        (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))
    refine (add_le_add ih hfac).trans_eq ?_
    norm_cast
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm n]

theorem qSymmMahonian_eq_zero_of_choose_two_lt {R : Type*} [CommSemiring R] (q : R) {n : ℕ}
    {k : ℤ} (hk : (n.choose 2 : ℤ) < k) : qSymmMahonian q n k = 0 := by
  by_cases h0 : 0 ≤ k
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [qSymmMahonian_natCast]
    refine Polynomial.coeff_eq_zero_of_degree_lt ((degree_qSymmGF_le q n).trans_lt ?_)
    exact WithBot.coe_lt_coe.mpr (by exact_mod_cast hk)
  · exact qSymmMahonian_eq_zero_of_lt_zero q n (not_le.mp h0)

/-- Specialization $i_1(n, k) = i(n, k)$ recovering the classical Mahonian number at $q = 1$. -/
theorem qSymmMahonian_one {R : Type*} [CommSemiring R] (n : ℕ) (k : ℤ) :
    qSymmMahonian (1 : R) n k = (symmMahonian n k : R) := by
  by_cases h0 : 0 ≤ k
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [qSymmMahonian_natCast]
    have hgf : qSymmGF (1 : R) n =
        ∑ r ∈ Finset.range (n.choose 2 + 1),
          Polynomial.C (symmMahonian n r : R) * Polynomial.X ^ r := by
      have hsub := sum_range_symmMahonian_mul_pow n (Polynomial.X : R[X])
      have hl : (∑ r ∈ Finset.range (n.choose 2 + 1),
            ((symmMahonian n r : ℕ) : R[X]) * Polynomial.X ^ r) =
          ∑ r ∈ Finset.range (n.choose 2 + 1),
            Polynomial.C (symmMahonian n r : R) * Polynomial.X ^ r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp
      have hr : (∏ j ∈ Finset.range n, ∑ t ∈ Finset.range (j + 1), (Polynomial.X : R[X]) ^ t) =
          qSymmGF (1 : R) n := by
        simp [qSymmGF_def]
      rw [hl, hr] at hsub
      exact hsub.symm
    rw [hgf, ← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m < n.choose 2 + 1
    · rw [Finset.sum_eq_single m]
      · simp
      · intro r _ hrne; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hrne
      · intro hmem; exact absurd (Finset.mem_range.mpr hm) hmem
    · have hlt : (n.choose 2 : ℤ) < (m : ℤ) := by omega
      rw [symmMahonian_eq_zero_of_choose_two_lt hlt, Nat.cast_zero]
      exact Finset.sum_eq_zero fun r hr ↦ by
        have := Finset.mem_range.mp hr
        exact ite_eq_right_iff.mpr fun h ↦ by omega
  · have hlt : k < 0 := not_le.mp h0
    rw [qSymmMahonian_eq_zero_of_lt_zero (1 : R) n hlt, symmMahonian_eq_zero_of_lt_zero hlt,
      Nat.cast_zero]

/-- Ghemit–Ahmia sum recurrence:
$i_q(n + 1, k) = \sum_{j = 0}^n q^{j n} i_q(n, k - j)$ for all `n : ℕ` and `k : ℤ`. -/
theorem qSymmMahonian_sum_rec {R : Type*} [CommSemiring R] (q : R) (n : ℕ) (k : ℤ) :
    qSymmMahonian q (n + 1) k =
      ∑ j ∈ Finset.range (n + 1), q ^ (j * n) * qSymmMahonian q n (k - j) := by
  by_cases h0 : 0 ≤ k
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [qSymmMahonian_natCast, qSymmGF_succ, Finset.mul_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, ← map_pow, ← map_pow, ← pow_mul, mul_comm n j,
      mul_left_comm, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
    split_ifs with hjm
    · have hsub : (m : ℤ) - (j : ℤ) = ((m - j : ℕ) : ℤ) := by omega
      rw [hsub, qSymmMahonian_natCast]
    · have hlt : (m : ℤ) - (j : ℤ) < 0 := by omega
      rw [qSymmMahonian_eq_zero_of_lt_zero q n hlt, mul_zero]
  · have hk : k < 0 := not_le.mp h0
    rw [qSymmMahonian_eq_zero_of_lt_zero q (n + 1) hk]
    symm
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [qSymmMahonian_eq_zero_of_lt_zero q n (by omega), mul_zero]

/-- Four-term recurrence for Ghemit–Ahmia $q$-Mahonian numbers:
$i_q(n + 1, k) = i_q(n, k) + q^n i_q(n + 1, k - 1) - q^{(n + 1) n} i_q(n, k - (n + 1))$. -/
theorem qSymmMahonian_sub_rec {R : Type*} [CommRing R] (q : R) (n : ℕ) (k : ℤ) :
    qSymmMahonian q (n + 1) k =
      qSymmMahonian q n k + q ^ n * qSymmMahonian q (n + 1) (k - 1) -
        q ^ ((n + 1) * n) * qSymmMahonian q n (k - (n + 1 : ℤ)) := by
  have h1 : qSymmMahonian q (n + 1) k =
      qSymmMahonian q n k +
        ∑ j ∈ Finset.range n, q ^ ((j + 1) * n) * qSymmMahonian q n (k - 1 - j) := by
    rw [qSymmMahonian_sum_rec q n k, Finset.sum_range_succ']
    simp only [zero_mul, pow_zero, one_mul, Nat.cast_zero, sub_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2; push_cast; ring
  have h2 : q ^ n * qSymmMahonian q (n + 1) (k - 1) =
      (∑ j ∈ Finset.range n, q ^ ((j + 1) * n) * qSymmMahonian q n (k - 1 - j)) +
        q ^ ((n + 1) * n) * qSymmMahonian q n (k - (n + 1 : ℤ)) := by
    rw [qSymmMahonian_sum_rec q n (k - 1), Finset.mul_sum, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, ← pow_add]; congr 2; ring
    · rw [← mul_assoc, ← pow_add, show n + n * n = (n + 1) * n by ring]
      congr 2; ring
  rw [h1, h2]
  ring

private lemma six_mul_sum_sq (n : ℕ) :
    6 * (∑ j ∈ Finset.range n, j * j) = n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    rcases n with _ | m
    · simp
    · have h1 : m + 1 - 1 = m := by omega
      have h2 : m + 1 + 1 - 1 = m + 1 := by omega
      have h3 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h4 : 2 * (m + 1 + 1) - 1 = 2 * m + 3 := by omega
      rw [h1, h2, h3, h4]
      ring

/-- Inversion-parameter duality for invertible `q : Rˣ`:
$i_q(n, k) = q^{n(n - 1)(2n - 1)/6} i_{q^{-1}}(n, \binom{n}{2} - k)$. -/
theorem qSymmMahonian_symm {R : Type*} [CommSemiring R] (q : Rˣ) (n : ℕ) (k : ℤ) :
    qSymmMahonian (q : R) n k =
      (q : R) ^ (n * (n - 1) * (2 * n - 1) / 6) *
        qSymmMahonian ((q⁻¹ : Rˣ) : R) n ((n.choose 2 : ℤ) - k) := by
  induction n generalizing k with
  | zero =>
    have hch0 : ((0 : ℕ).choose 2 : ℤ) = 0 := by decide
    simp only [Nat.zero_sub, zero_mul, Nat.zero_div, pow_zero, one_mul, hch0, zero_sub]
    by_cases hk : k = 0
    · subst hk; simp [qSymmMahonian_def]
    · rcases lt_or_gt_of_ne hk with h1 | h2
      · rw [qSymmMahonian_eq_zero_of_lt_zero _ 0 h1,
          qSymmMahonian_eq_zero_of_choose_two_lt (q := ((q⁻¹ : Rˣ) : R)) (n := 0) (by omega)]
      · rw [qSymmMahonian_eq_zero_of_choose_two_lt (q := (q : R)) (n := 0) (by omega),
          qSymmMahonian_eq_zero_of_lt_zero _ 0 (by omega)]
  | succ n ih =>
    have hsum_eq : (n + 1) * (n + 1 - 1) * (2 * (n + 1) - 1) / 6 =
        n * (n - 1) * (2 * n - 1) / 6 + n * n := by
      rw [← six_mul_sum_sq (n + 1), ← six_mul_sum_sq n,
        Nat.mul_div_right _ (by decide : 0 < 6), Nat.mul_div_right _ (by decide : 0 < 6),
        Finset.sum_range_succ]
    rw [hsum_eq, pow_add, mul_assoc]
    rw [qSymmMahonian_sum_rec (q : R) n k, qSymmMahonian_sum_rec ((q⁻¹ : Rˣ) : R) n _]
    rw [Finset.mul_sum, Finset.mul_sum]
    have hbij : ∑ j ∈ Finset.range (n + 1),
          (q : R) ^ (n * (n - 1) * (2 * n - 1) / 6) *
            ((q : R) ^ (n * n) * (((q⁻¹ : Rˣ) : R) ^ (j * n) *
              qSymmMahonian ((q⁻¹ : Rˣ) : R) n (((n + 1).choose 2 : ℤ) - k - (j : ℤ)))) =
        ∑ r ∈ Finset.range (n + 1),
          (q : R) ^ (n * (n - 1) * (2 * n - 1) / 6) *
            ((q : R) ^ (n * n) * (((q⁻¹ : Rˣ) : R) ^ ((n - r) * n) *
              qSymmMahonian ((q⁻¹ : Rˣ) : R) n ((n.choose 2 : ℤ) - (k - (r : ℤ))))) := by
      refine Finset.sum_bij (fun j _ ↦ n - j)
        (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
        (fun r hr ↦ ⟨n - r, Finset.mem_range.mpr (by rw [Finset.mem_range] at hr; omega),
          by rw [Finset.mem_range] at hr; omega⟩)
        (fun j hj ↦ ?_)
      rw [Finset.mem_range] at hj
      have hn1 : n - (n - j) = j := by omega
      have hchoose : ((n + 1).choose 2 : ℤ) = (n.choose 2 : ℤ) + (n : ℤ) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_comm]
      rw [hn1, hchoose]
      congr 4
      omega
    rw [hbij]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [ih (k - j)]
    have hmul_pow : (q : R) ^ (n * n) * ((q⁻¹ : Rˣ) : R) ^ ((n - j) * n) = (q : R) ^ (j * n) := by
      have hsplit : n * n = j * n + (n - j) * n := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)]
      rw [hsplit, pow_add, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
    calc (q : R) ^ (j * n) * ((q : R) ^ (n * (n - 1) * (2 * n - 1) / 6) *
          qSymmMahonian ((q⁻¹ : Rˣ) : R) n ((n.choose 2 : ℤ) - (k - j)))
        = (q : R) ^ (n * (n - 1) * (2 * n - 1) / 6) * ((q : R) ^ (j * n) *
            qSymmMahonian ((q⁻¹ : Rˣ) : R) n ((n.choose 2 : ℤ) - (k - j))) := by ring
      _ = (q : R) ^ (n * (n - 1) * (2 * n - 1) / 6) *
            (((q : R) ^ (n * n) * ((q⁻¹ : Rˣ) : R) ^ ((n - j) * n)) *
              qSymmMahonian ((q⁻¹ : Rˣ) : R) n ((n.choose 2 : ℤ) - (k - j))) := by rw [hmul_pow]
      _ = (q : R) ^ (n * (n - 1) * (2 * n - 1) / 6) *
            ((q : R) ^ (n * n) * (((q⁻¹ : Rˣ) : R) ^ ((n - j) * n) *
              qSymmMahonian ((q⁻¹ : Rˣ) : R) n ((n.choose 2 : ℤ) - (k - j)))) := by ring

end MahonianAndGhemitAhmia

end Papers.arxiv_2408_02424
