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

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_2408_02424.PartitionsAndTilings

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $q$-Mahonian Numbers of Type $B$, Recurrences, Generating Functions, and Interpretations

This module formalizes Section 4 of Kessouri, Ahmia, Arslan, and Mesbahi (`arXiv:2408.02424v1`),
introducing the weighted inversion statistic $\omega(\pi)$ on `SignedPerm n` and the $q$-Mahonian
numbers of type $B$, $i_{B_q}(n, k) = \sum_{\pi \in I_B(n, k)} q^{\omega(\pi)}$, together with
their recurrences, Table 2 values, symmetry, row generating function, and combinatorial
interpretations via lattice paths, integer partitions, and linear board tilings.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.02424v1`, lines 917–1231):
- Weighted statistic $\omega(\pi)$ (`\label{statt}`, lines 922–948, 1020–1026):
  `typeBWeight`, `typeBWeight_eq_sum_Icc`, `typeBWeight_typeBInvTableEquiv_symm`,
  `typeBWeight_eq_deleteLast_add`, `coe_typeBWeight_eq_deleteLast`,
  `six_mul_typeBWeight_longestTypeBElem`, `typeBWeight_longestTypeBElem`,
  `typeBWeight_longestTypeBElem_mul_add`.
- $q$-Mahonian numbers, recurrences, Table 2, symmetry, and generating function (`\label{dfq}`,
  lines 930–1053): `qTypeBMahonian`, `polyQTypeBMahonian`, `natPolyQTypeBMahonian`,
  `eval_polyQTypeBMahonian`, `aeval_polyQTypeBMahonian`, `map_eval_natPolyQTypeBMahonian`,
  `qTypeBMahonian_at_one`, `qTypeBMahonian_sum_rec`, `table2_row1`–`table2_row3`,
  `qTypeBMahonian_add_rec`, `qTypeBMahonian_sub_rec`, `qTypeBMahonian_symm`,
  `sum_range_qTypeBMahonian_mul_pow`, `sum_range_qTypeBMahonian_mul_X_pow`.
- Combinatorial interpretations (`\label{fg1}`, lines 1054–1231):
  `weight_signedPermTypeBInvEquivLatticePath`,
  `qTypeBMahonian_eq_sum_latticePath`, `qTypeBMahonian_eq_sum_partition`,
  `coeff_natPolyQTypeBMahonian_eq_card_natPartition`, `qTypeBMahonian_eq_sum_tiling`,
  `figFg1Path_qTypeBMahonian`, `figFf2_qTypeBMahonian`, `figTqq_qTypeBMahonian`.

## Formalization Notes

Equation `\label{qrecb}` (`paper.tex:1009`) prints $q^n i_{B_q}(n - 1, k - 1)$ instead of
$q^n i_{B_q}(n, k - 1)$ in the middle term. Telescoping `\label{rqr}` gives
$i_{B_q}(n, k) = q^n i_{B_q}(n, k - 1) + i_{B_q}(n - 1, k) - q^{2n^2} i_{B_q}(n - 1, k - 2n)$,
proved in `qTypeBMahonian_add_rec`, `qTypeBMahonian_sub_rec`, and
`qTypeBMahonian_sub_rec_of_one_le`.
-/

public section

namespace Papers.arxiv_2408_02424

open scoped Finset Polynomial
open scoped Papers.arxiv_2408_02424

/-! ### 1. Weighted Type-$B$ Inversion Statistic $\omega(\pi)$ -/

section TypeBWeight

variable {n : ℕ}

/-- Weighted type-$B$ inversion statistic
$\omega(\pi) = \sum_{m = 0}^{n - 1} (m + 1) \, \mathrm{inv}_{n - m}(\pi)$ on `SignedPerm n`. -/
def typeBWeight {n : ℕ} (π : SignedPerm n) : ℕ :=
  ∑ m : Fin n, (m.1 + 1) * typeBInvAtPos π m

lemma typeBWeight_def (π : SignedPerm n) :
    typeBWeight π = ∑ m : Fin n, (m.1 + 1) * typeBInvAtPos π m := by rfl

@[simp] theorem typeBWeight_one (n : ℕ) : typeBWeight (1 : SignedPerm n) = 0 := by
  simp [typeBWeight_def]

@[simp] theorem typeBWeight_eq_zero_iff (π : SignedPerm n) : typeBWeight π = 0 ↔ π = 1 := by
  refine ⟨fun h ↦ (typeBInv_eq_zero_iff π).mp ?_, fun h ↦ h ▸ typeBWeight_one n⟩
  have hle : typeBInv π ≤ typeBWeight π := by
    rw [typeBInv_def, typeBWeight_def]
    exact Finset.sum_le_sum fun m _ ↦ Nat.le_mul_of_pos_left _ (Nat.succ_pos m.1)
  omega

/-- One-indexed formula $\omega(\pi) = \sum_{i = 1}^n (n - i + 1) \, \mathrm{inv}_i(\pi)$. -/
theorem typeBWeight_eq_sum_Icc (π : SignedPerm n) :
    typeBWeight π = ∑ i ∈ Finset.Icc 1 n, (n - i + 1) * typeBInvAt π i := by
  rw [typeBWeight_def]; symm
  refine Finset.sum_bij (fun i hi ↦ (⟨n - i, by rw [Finset.mem_Icc] at hi; omega⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_Icc] at hi₁ hi₂
    have hv := congrArg Fin.val heq; dsimp only at hv; omega
  · intro m _
    exact ⟨n - m.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by dsimp; omega)⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi; rw [typeBInvAt_of_mem hi.1 hi.2]

/-- Evaluating `typeBWeight` on `(typeBInvTableEquiv n).symm v` yields
$\sum_{m = 0}^{n - 1} (m + 1) v_m$. -/
@[simp, grind =] theorem typeBWeight_typeBInvTableEquiv_symm
    (v : (m : Fin n) → Fin (2 * m.1 + 2)) :
    typeBWeight ((typeBInvTableEquiv n).symm v) = ∑ m : Fin n, (m.1 + 1) * (v m).1 := by
  simp [typeBWeight_def]

/-- Coset-deletion decomposition $\omega(\pi) = \omega(\mathrm{deleteLast}(\pi)) + (n + 1) \,
\mathrm{inv}_1(\pi)$ on `SignedPerm (n + 1)`. -/
theorem typeBWeight_eq_deleteLast_add (π : SignedPerm (n + 1)) :
    typeBWeight π = typeBWeight (deleteLast π) + (n + 1) * typeBInvAtPos π (Fin.last n) := by
  rw [typeBWeight_def, Fin.sum_univ_castSucc, typeBWeight_def, Fin.val_last]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.val_castSucc, typeBInvAtPos_deleteLast]

@[simp, grind =] theorem typeBWeight_deleteLastEquiv_symm (τ : SignedPerm n)
    (r : Fin (2 * n + 2)) :
    typeBWeight ((deleteLastEquiv n).symm (τ, r)) = typeBWeight τ + (n + 1) * r.1 := by
  rw [typeBWeight_eq_deleteLast_add, deleteLast_deleteLastEquiv_symm,
    typeBInvAtPos_deleteLastEquiv_symm_last]

/-- Coset-deletion formula for `(typeBWeight π : ℤ)` in terms of `π.signedVal (Fin.last n)`. -/
theorem coe_typeBWeight_eq_deleteLast (π : SignedPerm (n + 1)) :
    (typeBWeight π : ℤ) =
      if 0 < π.signedVal (Fin.last n) then
        (n + 1 : ℤ) * ((n + 1 : ℤ) - π.signedVal (Fin.last n)) + typeBWeight (deleteLast π)
      else
        (n + 1 : ℤ) * ((n + 1 : ℤ) - π.signedVal (Fin.last n) - 1) +
          typeBWeight (deleteLast π) := by
  rw [typeBWeight_eq_deleteLast_add, Nat.cast_add, Nat.cast_mul, coe_typeBInvAtPos_last]
  push_cast; split_ifs <;> ring

private lemma six_mul_sum_fin_weighted :
    ∀ d : ℕ, 6 * (∑ m : Fin d, (m.1 + 1) * (2 * m.1 + 1)) = d * (d + 1) * (4 * d - 1)
  | 0 => rfl
  | d + 1 => by
    rw [Fin.sum_univ_castSucc, Nat.mul_add]
    simp only [Fin.val_castSucc, Fin.val_last, six_mul_sum_fin_weighted d]
    rcases d with _ | k
    · rfl
    · rw [show 4 * (k + 1) - 1 = 4 * k + 3 by omega,
        show 4 * (k + 1 + 1) - 1 = 4 * k + 7 by omega]
      ring

/-- Cleared-denominator identity $6 \, \omega(\pi_0) = n (n + 1) (4n - 1)$. -/
theorem six_mul_typeBWeight_longestTypeBElem (n : ℕ) :
    6 * typeBWeight (longestTypeBElem n) = n * (n + 1) * (4 * n - 1) := by
  rw [typeBWeight_def]; simp_rw [typeBInvAtPos_longestTypeBElem]; exact six_mul_sum_fin_weighted n

/-- Closed-form weight $\omega(\pi_0) = n (n + 1) (4n - 1) / 6$. -/
@[simp] theorem typeBWeight_longestTypeBElem (n : ℕ) :
    typeBWeight (longestTypeBElem n) = n * (n + 1) * (4 * n - 1) / 6 := by
  rw [← six_mul_typeBWeight_longestTypeBElem n, Nat.mul_div_right _ (by decide : 0 < 6)]

/-- Additive weight complementation $\omega(\pi_0 \pi) + \omega(\pi) = n (n + 1) (4n - 1) / 6$
under left-multiplication by `longestTypeBElem n`. -/
theorem typeBWeight_longestTypeBElem_mul_add (π : SignedPerm n) :
    typeBWeight (longestTypeBElem n * π) + typeBWeight π = n * (n + 1) * (4 * n - 1) / 6 := by
  rw [← typeBWeight_longestTypeBElem n, typeBWeight_def, typeBWeight_def, typeBWeight_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Nat.mul_add, typeBInvAtPos_longestTypeBElem_mul_add, typeBInvAtPos_longestTypeBElem]

end TypeBWeight

/-! ### 2. $q$-Mahonian Numbers of Type $B$, Recurrences, Symmetry, and Generating Functions -/

/-- The $q$-Mahonian number of type $B$,
$i_{B_q}(n, k) = \sum_{\pi \in I_B(n, k)} q^{\omega(\pi)}$. -/
def qTypeBMahonian {R : Type*} [CommSemiring R] (q : R) (n : ℕ) (k : ℤ) : R :=
  ∑ π ∈ typeBInvSet n k, q ^ typeBWeight π

lemma qTypeBMahonian_def {R : Type*} [CommSemiring R] (q : R) (n : ℕ) (k : ℤ) :
    qTypeBMahonian q n k = ∑ π ∈ typeBInvSet n k, q ^ typeBWeight π := by rfl

/-- Ring homomorphisms commute with `qTypeBMahonian`. -/
theorem map_qTypeBMahonian {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (q : R) (n : ℕ) (k : ℤ) : f (qTypeBMahonian q n k) = qTypeBMahonian (f q) n k := by
  simp [qTypeBMahonian_def]

/-- Universal polynomial $q$-Mahonian number of type $B$, $i_{B_X}(n, k) \in R[X]$. -/
noncomputable def polyQTypeBMahonian (R : Type*) [CommSemiring R] (n : ℕ) (k : ℤ) : R[X] :=
  qTypeBMahonian (Polynomial.X : R[X]) n k

lemma polyQTypeBMahonian_def (R : Type*) [CommSemiring R] (n : ℕ) (k : ℤ) :
    polyQTypeBMahonian R n k = qTypeBMahonian (Polynomial.X : R[X]) n k := by rfl

/-- Natural-coefficient $q$-Mahonian polynomial $i_{B_X}(n, k) \in \mathbb{N}[X]$. -/
noncomputable def natPolyQTypeBMahonian (n : ℕ) (k : ℤ) : ℕ[X] :=
  polyQTypeBMahonian ℕ n k

lemma natPolyQTypeBMahonian_def (n : ℕ) (k : ℤ) :
    natPolyQTypeBMahonian n k = polyQTypeBMahonian ℕ n k := by rfl

/-- Evaluating `polyQTypeBMahonian R n k` at `q : R` recovers `qTypeBMahonian q n k`. -/
@[simp] theorem eval_polyQTypeBMahonian {R : Type*} [CommSemiring R] (q : R) (n : ℕ) (k : ℤ) :
    (polyQTypeBMahonian R n k).eval q = qTypeBMahonian q n k := by
  simpa [polyQTypeBMahonian_def, Polynomial.eval_X] using
    map_qTypeBMahonian (Polynomial.evalRingHom q) (Polynomial.X : R[X]) n k

/-- Algebra evaluation of `polyQTypeBMahonian S n k` at `q : R` recovers `qTypeBMahonian q n k`. -/
@[simp] theorem aeval_polyQTypeBMahonian {S R : Type*} [CommSemiring S] [CommSemiring R]
    [Algebra S R] (q : R) (n : ℕ) (k : ℤ) :
    Polynomial.aeval q (polyQTypeBMahonian S n k) = qTypeBMahonian q n k := by
  simpa [polyQTypeBMahonian_def, Polynomial.aeval_X] using
    map_qTypeBMahonian (Polynomial.aeval q).toRingHom (Polynomial.X : S[X]) n k

@[simp] theorem map_polyQTypeBMahonian {S R : Type*} [CommSemiring S] [CommSemiring R]
    (f : S →+* R) (n : ℕ) (k : ℤ) :
    (polyQTypeBMahonian S n k).map f = polyQTypeBMahonian R n k := by
  simpa [polyQTypeBMahonian_def, Polynomial.map_X] using
    map_qTypeBMahonian (Polynomial.mapRingHom f) (Polynomial.X : S[X]) n k

/-- Evaluating `(natPolyQTypeBMahonian n k).map (Nat.castRingHom R)` at `q` gives
`qTypeBMahonian q n k`. -/
theorem map_eval_natPolyQTypeBMahonian {R : Type*} [CommSemiring R] (q : R) (n : ℕ) (k : ℤ) :
    ((natPolyQTypeBMahonian n k).map (Nat.castRingHom R)).eval q = qTypeBMahonian q n k := by
  rw [natPolyQTypeBMahonian_def, map_polyQTypeBMahonian, eval_polyQTypeBMahonian]

@[simp] theorem aeval_natPolyQTypeBMahonian {R : Type*} [CommSemiring R] (q : R) (n : ℕ) (k : ℤ) :
    Polynomial.aeval q (natPolyQTypeBMahonian n k) = qTypeBMahonian q n k := by
  rw [natPolyQTypeBMahonian_def, aeval_polyQTypeBMahonian]

@[simp] theorem typeBInvSet_sq (n : ℕ) : typeBInvSet n (n ^ 2 : ℤ) = {longestTypeBElem n} := by
  ext π
  simp only [mem_typeBInvSet_iff, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hadd := typeBInv_longestTypeBElem_mul_add π
  have hcast : typeBInv π = n ^ 2 := by exact_mod_cast h
  have hmul : longestTypeBElem n * π = 1 := (typeBInv_eq_zero_iff _).mp (by omega)
  calc
    π = (longestTypeBElem n * longestTypeBElem n) * π := by rw [longestTypeBElem_mul_self, one_mul]
    _ = longestTypeBElem n := by rw [mul_assoc, hmul, mul_one]

section QTypeBIdentities

variable {R : Type*} [CommSemiring R]

/-- `qTypeBMahonian q n k = 0` whenever `k < 0`. -/
theorem qTypeBMahonian_eq_zero_of_lt_zero (q : R) {n : ℕ} {k : ℤ} (hk : k < 0) :
    qTypeBMahonian q n k = 0 := by
  rw [qTypeBMahonian_def, typeBInvSet_eq_empty_of_lt_zero hk, Finset.sum_empty]

/-- `qTypeBMahonian q n k = 0` whenever `n ^ 2 < k`. -/
theorem qTypeBMahonian_eq_zero_of_sq_lt (q : R) {n : ℕ} {k : ℤ} (hk : (n ^ 2 : ℤ) < k) :
    qTypeBMahonian q n k = 0 := by
  rw [qTypeBMahonian_def, typeBInvSet_eq_empty_of_sq_lt hk, Finset.sum_empty]

/-- Every row of the $q$-Mahonian triangle of type $B$ begins with $i_{B_q}(n, 0) = 1$. -/
@[simp] theorem qTypeBMahonian_zero_right (q : R) (n : ℕ) : qTypeBMahonian q n 0 = 1 := by
  rw [qTypeBMahonian_def, typeBInvSet_zero, Finset.sum_singleton, typeBWeight_one, pow_zero]

/-- Row `n = 0` of `qTypeBMahonian` equals `1` at `k = 0` and `0` elsewhere. -/
@[simp] theorem qTypeBMahonian_zero_left (q : R) (k : ℤ) :
    qTypeBMahonian q 0 k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    exact (lt_or_gt_of_ne hk).elim (qTypeBMahonian_eq_zero_of_lt_zero q)
      (fun hgt ↦ qTypeBMahonian_eq_zero_of_sq_lt q (by simpa using hgt))

/-- Top-inversion boundary value $i_{B_q}(n, n^2) = q^{n(n + 1)(4n - 1)/6}$. -/
theorem qTypeBMahonian_sq (q : R) (n : ℕ) :
    qTypeBMahonian q n (n ^ 2 : ℤ) = q ^ (n * (n + 1) * (4 * n - 1) / 6) := by
  rw [qTypeBMahonian_def, typeBInvSet_sq, Finset.sum_singleton, typeBWeight_longestTypeBElem]

/-- Base value $i_{B_q}(1, 0) = 1$. -/
theorem qTypeBMahonian_one_zero (q : R) : qTypeBMahonian q 1 0 = 1 :=
  qTypeBMahonian_zero_right q 1

/-- Base value $i_{B_q}(1, 1) = q$. -/
@[simp] theorem qTypeBMahonian_one_one (q : R) : qTypeBMahonian q 1 1 = q := by
  simpa using qTypeBMahonian_sq q 1

/-- Specializing $q = 1$ in `qTypeBMahonian` recovers `typeBMahonian n k`. -/
@[simp] theorem qTypeBMahonian_at_one (n : ℕ) (k : ℤ) :
    qTypeBMahonian (1 : R) n k = (typeBMahonian n k : R) := by
  simp [qTypeBMahonian_def, typeBMahonian_def]

/-- Upper-row sum recurrence
$i_{B_q}(n + 1, k) = \sum_{j = 0}^{2n + 1} q^{(n + 1) j} i_{B_q}(n, k - j)$. -/
theorem qTypeBMahonian_sum_rec (q : R) (n : ℕ) (k : ℤ) :
    qTypeBMahonian q (n + 1) k =
      ∑ j ∈ Finset.range (2 * (n + 1)), q ^ ((n + 1) * j) * qTypeBMahonian q n (k - j) := by
  rw [qTypeBMahonian_def, typeBInvSet_def, Finset.sum_filter,
    ← Equiv.sum_comp (deleteLastEquiv n).symm, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ r : Fin (2 * n + 2),
      (∑ τ : SignedPerm n,
          if (typeBInv ((deleteLastEquiv n).symm (τ, r)) : ℤ) = k then
            q ^ typeBWeight ((deleteLastEquiv n).symm (τ, r)) else 0) =
        q ^ ((n + 1) * r.1) * qTypeBMahonian q n (k - r.1) := fun r ↦ by
    rw [qTypeBMahonian_def, typeBInvSet_def, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [typeBInv_deleteLastEquiv_symm, typeBWeight_deleteLastEquiv_symm, Nat.cast_add]
    split_ifs with h1 h2
    · rw [add_comm, pow_add]
    · omega
    · omega
    · rw [mul_zero]
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ q ^ ((n + 1) * j) * qTypeBMahonian q n (k - (j : ℤ))) (2 * n + 2),
    show 2 * n + 2 = 2 * (n + 1) by omega]

/-- Polynomial upper-row sum recurrence for `polyQTypeBMahonian S`. -/
theorem polyQTypeBMahonian_sum_rec (S : Type*) [CommSemiring S] (n : ℕ) (k : ℤ) :
    polyQTypeBMahonian S (n + 1) k =
      ∑ j ∈ Finset.range (2 * (n + 1)),
        (Polynomial.X : S[X]) ^ ((n + 1) * j) * polyQTypeBMahonian S n (k - j) :=
  qTypeBMahonian_sum_rec (Polynomial.X : S[X]) n k

/-- Row $n = 1$ of the $q$-Mahonian triangle of type $B$: $i_{B_q}(1, 0) = 1$ and
$i_{B_q}(1, 1) = q$. -/
theorem table2_row1 (q : R) : qTypeBMahonian q 1 0 = 1 ∧ qTypeBMahonian q 1 1 = q :=
  ⟨qTypeBMahonian_one_zero q, qTypeBMahonian_one_one q⟩

/-- Complete row $n = 2$ of the $q$-Mahonian triangle of type $B$. -/
theorem table2_row2 (q : R) :
    qTypeBMahonian q 2 0 = 1 ∧ qTypeBMahonian q 2 1 = q ^ 2 + q ∧
      qTypeBMahonian q 2 2 = q ^ 4 + q ^ 3 ∧ qTypeBMahonian q 2 3 = q ^ 6 + q ^ 5 ∧
      qTypeBMahonian q 2 4 = q ^ 7 := by
  have h12 : qTypeBMahonian q 1 2 = 0 := qTypeBMahonian_eq_zero_of_sq_lt q (by decide)
  have h13 : qTypeBMahonian q 1 3 = 0 := qTypeBMahonian_eq_zero_of_sq_lt q (by decide)
  refine ⟨qTypeBMahonian_zero_right q 2, ?_, ?_, ?_, by simpa using qTypeBMahonian_sq q 2⟩ <;>
    rw [qTypeBMahonian_sum_rec q 1] <;>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] <;>
    norm_num [h12, h13, qTypeBMahonian_eq_zero_of_lt_zero] <;> ring

/-- Row $n = 3$ of the $q$-Mahonian triangle of type $B$ for $0 \le k \le 4$, including the full
degree-$12$ polynomial at $k = 4$. -/
theorem table2_row3 (q : R) :
    qTypeBMahonian q 3 0 = 1 ∧ qTypeBMahonian q 3 1 = q ^ 3 + q ^ 2 + q ∧
      qTypeBMahonian q 3 2 = q ^ 6 + q ^ 5 + 2 * q ^ 4 + q ^ 3 ∧
      qTypeBMahonian q 3 3 = q ^ 9 + q ^ 8 + 2 * q ^ 7 + 2 * q ^ 6 + q ^ 5 ∧
      qTypeBMahonian q 3 4 = q ^ 12 + q ^ 11 + 2 * q ^ 10 + 2 * q ^ 9 + q ^ 8 + q ^ 7 := by
  rcases table2_row2 q with ⟨_, h21, h22, h23, h24⟩
  refine ⟨qTypeBMahonian_zero_right q 3, ?_, ?_, ?_, ?_⟩ <;>
    rw [qTypeBMahonian_sum_rec q 2] <;>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] <;>
    norm_num [h21, h22, h23, h24, qTypeBMahonian_eq_zero_of_lt_zero] <;> ring

/-- Subtraction-free four-term recurrence over any commutative semiring:
$i_{B_q}(n + 1, k) + q^{2(n + 1)^2} i_{B_q}(n, k - 2(n + 1)) =
  q^{n + 1} i_{B_q}(n + 1, k - 1) + i_{B_q}(n, k)$. -/
theorem qTypeBMahonian_add_rec (q : R) (n : ℕ) (k : ℤ) :
    qTypeBMahonian q (n + 1) k +
        q ^ (2 * (n + 1) ^ 2) * qTypeBMahonian q n (k - 2 * (n + 1 : ℤ)) =
      q ^ (n + 1) * qTypeBMahonian q (n + 1) (k - 1) + qTypeBMahonian q n k := by
  have h1 : qTypeBMahonian q (n + 1) k =
      qTypeBMahonian q n k +
        ∑ j ∈ Finset.range (2 * n + 1),
          q ^ ((n + 1) * (j + 1)) * qTypeBMahonian q n (k - 1 - j) := by
    rw [qTypeBMahonian_sum_rec q n k, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      Finset.sum_range_succ']
    simp only [mul_zero, pow_zero, one_mul, Nat.cast_zero, sub_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by congr 2; push_cast; ring
  have h2 : q ^ (n + 1) * qTypeBMahonian q (n + 1) (k - 1) =
      (∑ j ∈ Finset.range (2 * n + 1),
          q ^ ((n + 1) * (j + 1)) * qTypeBMahonian q n (k - 1 - j)) +
        q ^ (2 * (n + 1) ^ 2) * qTypeBMahonian q n (k - 2 * (n + 1 : ℤ)) := by
    rw [qTypeBMahonian_sum_rec q n (k - 1), show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      Finset.mul_sum, Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, ← pow_add]; congr 2; ring
    · rw [← mul_assoc, ← pow_add, show n + 1 + (n + 1) * (2 * n + 1) = 2 * (n + 1) ^ 2 by ring]
      congr 2; push_cast; ring
  rw [h1, h2]; ring

/-- Subtraction-free four-term recurrence in $(n, n - 1)$ form for `1 ≤ n`. -/
theorem qTypeBMahonian_add_rec_of_one_le (q : R) {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    qTypeBMahonian q n k + q ^ (2 * n ^ 2) * qTypeBMahonian q (n - 1) (k - 2 * (n : ℤ)) =
      q ^ n * qTypeBMahonian q n (k - 1) + qTypeBMahonian q (n - 1) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 m]; simpa using qTypeBMahonian_add_rec q m k

/-- Inversion-weight symmetry $i_{B_q}(n, k) = q^{n(n + 1)(4n - 1)/6} i_{B_{q^{-1}}}(n, n^2 - k)$
for any unit `q : Rˣ`, `n : ℕ`, and `k : ℤ`. -/
theorem qTypeBMahonian_symm (q : Rˣ) (n : ℕ) (k : ℤ) :
    qTypeBMahonian (q : R) n k =
      (q : R) ^ (n * (n + 1) * (4 * n - 1) / 6) *
        qTypeBMahonian ((q⁻¹ : Rˣ) : R) n ((n ^ 2 : ℤ) - k) := by
  rw [qTypeBMahonian_def, qTypeBMahonian_def, Finset.mul_sum]
  refine Finset.sum_bij (fun π _ ↦ longestTypeBElem n * π) (fun π hπ ↦ ?_)
    (fun _ _ _ _ h ↦ mul_left_cancel h) (fun σ hσ ↦ ?_) (fun π _ ↦ ?_)
  · rw [mem_typeBInvSet_iff] at hπ ⊢
    have hadd : (typeBInv (longestTypeBElem n * π) : ℤ) + (typeBInv π : ℤ) = (n ^ 2 : ℤ) := by
      exact_mod_cast typeBInv_longestTypeBElem_mul_add π
    omega
  · rw [mem_typeBInvSet_iff] at hσ
    refine ⟨longestTypeBElem n * σ, ?_, by rw [← mul_assoc, longestTypeBElem_mul_self, one_mul]⟩
    rw [mem_typeBInvSet_iff]
    have hadd : (typeBInv (longestTypeBElem n * σ) : ℤ) + (typeBInv σ : ℤ) = (n ^ 2 : ℤ) := by
      exact_mod_cast typeBInv_longestTypeBElem_mul_add σ
    omega
  · rw [← typeBWeight_longestTypeBElem_mul_add π, pow_add]
    calc
      (q : R) ^ typeBWeight π =
          ((q : R) * ((q⁻¹ : Rˣ) : R)) ^ typeBWeight (longestTypeBElem n * π) *
            (q : R) ^ typeBWeight π := by rw [q.mul_inv, one_pow, one_mul]
      _ = ((q : R) ^ typeBWeight (longestTypeBElem n * π) * (q : R) ^ typeBWeight π) *
            ((q⁻¹ : Rˣ) : R) ^ typeBWeight (longestTypeBElem n * π) := by rw [mul_pow]; ring

/-- Row generating function for the $q$-Mahonian numbers of type $B$:
$\sum_{k = 0}^{n^2} i_{B_q}(n, k) z^k = \prod_{j = 1}^n \sum_{t = 0}^{2j - 1} (q^j z)^t$. -/
theorem sum_range_qTypeBMahonian_mul_pow (q z : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n ^ 2 + 1), qTypeBMahonian q n k * z ^ k) =
      ∏ j ∈ Finset.Icc 1 n, ∑ t ∈ Finset.range (2 * j), (q ^ j * z) ^ t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep :
        (∑ k ∈ Finset.range ((n + 1) ^ 2 + 1), qTypeBMahonian q (n + 1) k * z ^ k) =
          ∑ j ∈ Finset.range (2 * (n + 1)),
            ∑ k ∈ Finset.range ((n + 1) ^ 2 + 1),
              q ^ ((n + 1) * j) * qTypeBMahonian q n (k - j) * z ^ k := by
      simp_rw [qTypeBMahonian_sum_rec q n, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hstep]
    have hshift : ∀ j ∈ Finset.range (2 * (n + 1)),
        (∑ k ∈ Finset.range ((n + 1) ^ 2 + 1),
            q ^ ((n + 1) * j) * qTypeBMahonian q n (k - j) * z ^ k) =
          (q ^ (n + 1) * z) ^ j *
            ∑ m ∈ Finset.range (n ^ 2 + 1), qTypeBMahonian q n m * z ^ m := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hsub : Finset.Ico j (n ^ 2 + 1 + j) ⊆ Finset.range ((n + 1) ^ 2 + 1) := fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]
        have : (n + 1) ^ 2 + 1 = n ^ 2 + 2 * n + 2 := by ring
        omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.mul_sum]; symm
        refine Finset.sum_bij (fun m _ ↦ m + j)
          (fun m hm ↦ Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hm; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k - j, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega),
            by rw [Finset.mem_Ico] at hk; omega⟩)
          fun m _ ↦ ?_
        rw [show ((m + j : ℕ) : ℤ) - (j : ℤ) = (m : ℤ) by omega, mul_pow, ← pow_mul, pow_add]
        ring
      · intro k _ hnot
        rw [Finset.mem_Ico, not_and_or] at hnot
        rcases hnot with hlt | hge
        · rw [qTypeBMahonian_eq_zero_of_lt_zero q (by omega)]; simp
        · have hgt : (n ^ 2 : ℤ) < (k : ℤ) - (j : ℤ) := by rw [← Nat.cast_pow]; omega
          rw [qTypeBMahonian_eq_zero_of_sq_lt q hgt]; simp
    rw [Finset.sum_congr rfl hshift, ← Finset.sum_mul, mul_comm, ih,
      Finset.prod_Icc_succ_top (Nat.succ_pos n)]

/-- Row generating function of `qTypeBMahonian` expressed via `QAnalogue.qInt`:
$\sum_{k = 0}^{n^2} i_{B_q}(n, k) z^k = \prod_{j = 1}^n [2j]_{q^j z}$. -/
theorem sum_range_qTypeBMahonian_eq_prod_qInt (q z : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n ^ 2 + 1), qTypeBMahonian q n k * z ^ k) =
      ∏ j ∈ Finset.Icc 1 n, QAnalogue.qInt (q ^ j * z) (2 * j) := by
  rw [sum_range_qTypeBMahonian_mul_pow]
  exact Finset.prod_congr rfl fun j _ ↦ (QAnalogue.qInt_def (q ^ j * z) (2 * j)).symm

/-- Polynomial row generating function in `R[X]`:
$\sum_{k = 0}^{n^2} C(i_{B_q}(n, k)) X^k = \prod_{j = 1}^n \sum_{t = 0}^{2j - 1} (C(q)^j X)^t$. -/
theorem sum_range_qTypeBMahonian_mul_X_pow (q : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n ^ 2 + 1), Polynomial.C (qTypeBMahonian q n k) * Polynomial.X ^ k) =
      ∏ j ∈ Finset.Icc 1 n,
        ∑ t ∈ Finset.range (2 * j), (Polynomial.C q ^ j * Polynomial.X) ^ t := by
  simpa [← map_qTypeBMahonian Polynomial.C q] using
    sum_range_qTypeBMahonian_mul_pow (Polynomial.C q) (Polynomial.X : R[X]) n

end QTypeBIdentities

/-- Four-term difference recurrence over any commutative ring `R`:
$i_{B_q}(n + 1, k) = i_{B_q}(n, k) + q^{n + 1} i_{B_q}(n + 1, k - 1) -
  q^{2(n + 1)^2} i_{B_q}(n, k - 2(n + 1))$. -/
theorem qTypeBMahonian_sub_rec {R : Type*} [CommRing R] (q : R) (n : ℕ) (k : ℤ) :
    qTypeBMahonian q (n + 1) k =
      qTypeBMahonian q n k + q ^ (n + 1) * qTypeBMahonian q (n + 1) (k - 1) -
        q ^ (2 * (n + 1) ^ 2) * qTypeBMahonian q n (k - 2 * (n + 1 : ℤ)) := by
  have h := qTypeBMahonian_add_rec q n k
  calc
    qTypeBMahonian q (n + 1) k =
        (qTypeBMahonian q (n + 1) k +
          q ^ (2 * (n + 1) ^ 2) * qTypeBMahonian q n (k - 2 * (n + 1 : ℤ))) -
          q ^ (2 * (n + 1) ^ 2) * qTypeBMahonian q n (k - 2 * (n + 1 : ℤ)) := by ring
    _ = _ := by rw [h]; ring

/-- Four-term difference recurrence in $(n, n - 1)$ form for `1 ≤ n`:
$i_{B_q}(n, k) = i_{B_q}(n - 1, k) + q^n i_{B_q}(n, k - 1) - q^{2n^2} i_{B_q}(n - 1, k - 2n)$. -/
theorem qTypeBMahonian_sub_rec_of_one_le {R : Type*} [CommRing R] (q : R) {n : ℕ}
    (hn : 1 ≤ n) (k : ℤ) :
    qTypeBMahonian q n k =
      qTypeBMahonian q (n - 1) k + q ^ n * qTypeBMahonian q n (k - 1) -
        q ^ (2 * n ^ 2) * qTypeBMahonian q (n - 1) (k - 2 * (n : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 m]; simpa using qTypeBMahonian_sub_rec q m k

/-! ### 3. Combinatorial $q$-Interpretations (Paths, Partitions, and Tilings) -/

section CombinatorialInterpretations

variable {R : Type*} [CommSemiring R]

/-- The bijection `signedPermTypeBInvEquivLatticePath n k` preserves weights:
$\omega t(P) = \omega(\pi)$. -/
@[simp] theorem weight_signedPermTypeBInvEquivLatticePath {n k : ℕ}
    (π : {π : SignedPerm n // typeBInv π = k}) :
    (signedPermTypeBInvEquivLatticePath n k π).1.weight = typeBWeight π.1 := by
  rw [GridPath.weight_eq_sum, typeBWeight_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [northCountAt_signedPermTypeBInvEquivLatticePath]

@[simp] theorem typeBWeight_signedPermTypeBInvEquivLatticePath_symm {n k : ℕ}
    (P : TypeBLatticePath n k) :
    typeBWeight ((signedPermTypeBInvEquivLatticePath n k).symm P).1 = P.1.weight := by
  simpa using (weight_signedPermTypeBInvEquivLatticePath
    ((signedPermTypeBInvEquivLatticePath n k).symm P)).symm

/-- Lattice-path interpretation of $q$-Mahonian numbers of type $B$:
$i_{B_q}(n, k) = \sum_{P \in \mathcal{P}^B_{n, k}} q^{\omega t(P)}$. -/
theorem qTypeBMahonian_eq_sum_latticePath (q : R) (n k : ℕ) :
    qTypeBMahonian q n k = ∑ P : TypeBLatticePath n k, q ^ P.1.weight := by
  rw [← Equiv.sum_comp (signedPermTypeBInvEquivLatticePath n k)]
  simp_rw [weight_signedPermTypeBInvEquivLatticePath]
  rw [qTypeBMahonian_def]
  exact Finset.sum_subtype (typeBInvSet n k) (fun π ↦ by simp) (fun π ↦ q ^ typeBWeight π)

/-- Universal polynomial lattice-path interpretation of `polyQTypeBMahonian S n k`. -/
theorem polyQTypeBMahonian_eq_sum_latticePath (S : Type*) [CommSemiring S] (n k : ℕ) :
    polyQTypeBMahonian S n k = ∑ P : TypeBLatticePath n k, (Polynomial.X : S[X]) ^ P.1.weight :=
  qTypeBMahonian_eq_sum_latticePath (Polynomial.X : S[X]) n k

/-- Natural-coefficient polynomial lattice-path interpretation of `natPolyQTypeBMahonian n k`. -/
theorem natPolyQTypeBMahonian_eq_sum_latticePath (n k : ℕ) :
    natPolyQTypeBMahonian n k = ∑ P : TypeBLatticePath n k, (Polynomial.X : ℕ[X]) ^ P.1.weight :=
  polyQTypeBMahonian_eq_sum_latticePath ℕ n k

/-- Integer-partition interpretation of $q$-Mahonian numbers of type $B$:
$i_{B_q}(n, k) = \sum_{\lambda \in \mathcal{P}r_{n, k}} q^{|\lambda|}$. -/
theorem qTypeBMahonian_eq_sum_partition (q : R) (n k : ℕ) :
    qTypeBMahonian q n k = ∑ lam : TypeBPartition n k, q ^ partitionWeight lam := by
  rw [qTypeBMahonian_eq_sum_latticePath, ← sum_typeBPartition_weight n k (fun w ↦ q ^ w)]

/-- Coefficient extraction on `natPolyQTypeBMahonian n k` via Mathlib's `Nat.Partition m`: the
`q^m` coefficient counts integer partitions of `m` into `k` parts at most `n` in which each part
`j` appears at most `2 * j - 1` times. -/
theorem coeff_natPolyQTypeBMahonian_eq_card_natPartition (n k m : ℕ) :
    (natPolyQTypeBMahonian n k).coeff m =
      #{p : Nat.Partition m |
        p.parts.card = k ∧ ∀ j ∈ p.parts, j ≤ n ∧ p.parts.count j ≤ 2 * j - 1} := by
  rw [natPolyQTypeBMahonian_def, polyQTypeBMahonian_def, qTypeBMahonian_eq_sum_partition,
    ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  have hcard :
      (∑ lam : TypeBPartition n k, if m = partitionWeight lam then (1 : ℕ) else 0) =
        #{lam : TypeBPartition n k | partitionWeight lam = m} := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    by_cases h : m = partitionWeight lam <;> simp [h, Ne.symm]
  rw [hcard]
  refine Finset.card_bij
    (fun lam hlam ↦ ⟨lam.1, fun {i} hi ↦ (lam.2.2.1 i hi).1,
      by simpa [partitionWeight_def] using (Finset.mem_filter.mp hlam).2⟩)
    (fun lam _ ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg Nat.Partition.parts h))
    (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨lam.2.1, fun j hj ↦ ⟨(lam.2.2.1 j hj).2, lam.2.2.2 j⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨⟨p.parts, hp.1, fun j hj ↦ ⟨p.parts_pos hj, (hp.2 j hj).1⟩, fun j ↦ ?_⟩, ?_,
      by ext1; rfl⟩
    · by_cases hj : j ∈ p.parts
      · exact (hp.2 j hj).2
      · rw [Multiset.count_eq_zero.mpr hj]; exact Nat.zero_le _
    · simp [partitionWeight_def, p.parts_sum]

/-- Linear-board-tiling interpretation of $q$-Mahonian numbers of type $B$:
$i_{B_q}(n, k) = \sum_{T \in \mathcal{T}^B_{n, k}} q^{\omega_T}$. -/
theorem qTypeBMahonian_eq_sum_tiling (q : R) (n k : ℕ) :
    qTypeBMahonian q n k = ∑ T : TypeBTiling n k, q ^ tilingWeight T := by
  rw [qTypeBMahonian_eq_sum_latticePath, ← sum_typeBTiling_weight n k (fun w ↦ q ^ w)]

private lemma sum_erase_weight_eq_three_three {α : Type*} [Fintype α] [DecidableEq α]
    (q : R) (w : α → ℕ) (x₀ : α) (hw : w x₀ = 5)
    (hsumR : qTypeBMahonian q 3 3 = ∑ x : α, q ^ w x)
    (hsumNat : qTypeBMahonian (Polynomial.X : ℕ[X]) 3 3 = ∑ x : α, (Polynomial.X : ℕ[X]) ^ w x) :
    qTypeBMahonian q 3 3 = q ^ 5 + ∑ x ∈ (Finset.univ : Finset α).erase x₀, q ^ w x ∧
      ∑ x ∈ (Finset.univ : Finset α).erase x₀, q ^ w x =
        q ^ 9 + q ^ 8 + 2 * q ^ 7 + 2 * q ^ 6 := by
  refine ⟨by rw [hsumR, ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hw], ?_⟩
  have hnat : ∑ x ∈ (Finset.univ : Finset α).erase x₀, (Polynomial.X : ℕ[X]) ^ w x =
      Polynomial.X ^ 9 + Polynomial.X ^ 8 + 2 * Polynomial.X ^ 7 + 2 * Polynomial.X ^ 6 := by
    have hsplit : qTypeBMahonian (Polynomial.X : ℕ[X]) 3 3 =
        Polynomial.X ^ 5 +
          ∑ x ∈ (Finset.univ : Finset α).erase x₀, (Polynomial.X : ℕ[X]) ^ w x := by
      rw [hsumNat, ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hw]
    ext d
    have hd := congrArg (fun p : ℕ[X] ↦ p.coeff d)
      (hsplit.symm.trans (table2_row3 (Polynomial.X : ℕ[X])).2.2.2.1)
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul] at hd ⊢
    omega
  simpa only [map_sum, map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X] using
    congrArg (Polynomial.aeval q) hnat

/-- Worked witness: `figFg1Path` contributes the monomial $q^{14}$ to $i_{B_q}(3, 6)$. -/
theorem figFg1Path_qTypeBMahonian (q : R) :
    q ^ figFg1Path.1.weight = q ^ 14 ∧
      qTypeBMahonian q 3 6 =
        q ^ 14 + ∑ P ∈ (Finset.univ : Finset (TypeBLatticePath 3 6)).erase figFg1Path,
          q ^ P.1.weight := by
  refine ⟨by rw [figFg1Path_weight], ?_⟩
  have hsum : qTypeBMahonian q 3 6 = ∑ P : TypeBLatticePath 3 6, q ^ P.1.weight := by
    simpa using qTypeBMahonian_eq_sum_latticePath q 3 6
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ figFg1Path), figFg1Path_weight]

/-- Worked witness: `figFgrPartition` ($\lambda = \{2, 2, 1\} \in \mathcal{P}r_{3, 3}$) contributes
$q^5$ in $i_{B_q}(3, 3) = q^9 + q^8 + 2 q^7 + 2 q^6 + q^5$. -/
theorem figFf2_qTypeBMahonian (q : R) :
    q ^ partitionWeight figFgrPartition = q ^ 5 ∧
      qTypeBMahonian q 3 3 =
        q ^ 5 + ∑ lam ∈ (Finset.univ : Finset (TypeBPartition 3 3)).erase figFgrPartition,
          q ^ partitionWeight lam ∧
      ∑ lam ∈ (Finset.univ : Finset (TypeBPartition 3 3)).erase figFgrPartition,
          q ^ partitionWeight lam = q ^ 9 + q ^ 8 + 2 * q ^ 7 + 2 * q ^ 6 :=
  ⟨by rw [figFgr_spec.2.1], sum_erase_weight_eq_three_three q partitionWeight figFgrPartition
    figFgr_spec.2.1 (by simpa using qTypeBMahonian_eq_sum_partition q 3 3)
    (by simpa using qTypeBMahonian_eq_sum_partition (Polynomial.X : ℕ[X]) 3 3)⟩

/-- Worked witness: `figTqqTiling` (`'gogoog'`) contributes $q^5$ in
$i_{B_q}(3, 3) = q^9 + q^8 + 2 q^7 + 2 q^6 + q^5$. -/
theorem figTqq_qTypeBMahonian (q : R) :
    q ^ tilingWeight figTqqTiling = q ^ 5 ∧
      qTypeBMahonian q 3 3 =
        q ^ 5 + ∑ T ∈ (Finset.univ : Finset (TypeBTiling 3 3)).erase figTqqTiling,
          q ^ tilingWeight T ∧
      ∑ T ∈ (Finset.univ : Finset (TypeBTiling 3 3)).erase figTqqTiling,
          q ^ tilingWeight T = q ^ 9 + q ^ 8 + 2 * q ^ 7 + 2 * q ^ 6 :=
  ⟨by rw [figTqqTiling_spec.1], sum_erase_weight_eq_three_three q tilingWeight figTqqTiling
    figTqqTiling_spec.1 (by simpa using qTypeBMahonian_eq_sum_tiling q 3 3)
    (by simpa using qTypeBMahonian_eq_sum_tiling (Polynomial.X : ℕ[X]) 3 3)⟩

end CombinatorialInterpretations

end Papers.arxiv_2408_02424
