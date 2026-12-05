module

/- Source paper attribution (adapted work):
   Adapted from: László Németh and László Szalay, "Explicit solution of system of two
   higher-order recurrences", arXiv:2408.12196v1 (2024-08-22), https://arxiv.org/abs/2408.12196v1.
   Copyright (c) 2024 László Németh and László Szalay, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Data.Complex.Basic
public import Papers.arxiv_2408_12196.BlockCompanion

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Main Theorem for Coupled Two-Sequence Linear Recurrences

This module establishes the main theorem (`th:main`), polynomial determinant identity,
repaired closed-form coefficient formula (Remark 1), Remark 1 errata counterexamples, and an
intended-domain non-vacuity witness over `ℂ` for László Németh and László Szalay, *Explicit
solution of system of two higher-order recurrences* (`arXiv:2408.12196`), staged in
`Recu_2xn_sys_arxiv.tex`.

Combining the block companion characteristic polynomial formula from
`Papers.arxiv_2408_12196.BlockCompanion` with the `2 × 2` sum-of-matrices determinant
expansion and recursive-to-closed-form coefficient equality from
`Papers.arxiv_2408_12196.Defs`, we prove that the `2 × 2` polynomial matrix determinant
`det (X ^ s • 1 - ∑ t, X ^ (s - 1 - t) • (A t).map C)` equals
`(toLinearRecurrence (coupledRecCoeffs hs A)).charPoly`, deduce
`(coupledCompanionMatrix A).charpoly = (toLinearRecurrence (coupledRecCoeffs hs A)).charPoly`,
and apply the Cayley–Hamilton reduction to show that both component sequences `a` and `b`
satisfy the separated scalar recurrence of order `2 * s` with coefficients
`coupledRecCoeffs hs A` (and equivalently `coupledRecCoeffsClosed s A`).

## Main declarations

* `LinearRecurrence.det_polyRecMatrix_eq_charPoly_toLinearRecurrence`:
  identification of `det (X ^ s • 1 - ∑ t, X ^ (s - 1 - t) • (A t).map C)` with
  `(toLinearRecurrence (coupledRecCoeffs hs A)).charPoly` over any commutative ring.
* `LinearRecurrence.charpoly_coupledCompanionMatrix_eq_charPoly_toLinearRecurrence`:
  equality between `(coupledCompanionMatrix A).charpoly` and
  `(toLinearRecurrence (coupledRecCoeffs hs A)).charPoly`.
* `LinearRecurrence.IsCoupledRecurrence.isSolution_coupledRecCoeffs`,
  `LinearRecurrence.IsCoupledRecurrence.eq_sum_coupledRecCoeffs`,
  `LinearRecurrence.IsCoupledRecurrence.eq_sum_coupledRecCoeffs_complex`:
  main theorem (`th:main`) over arbitrary commutative rings and specialized to `ℂ`.
* `LinearRecurrence.IsCoupledRecurrence.isSolution_coupledRecCoeffsClosed`,
  `LinearRecurrence.IsCoupledRecurrence.eq_sum_coupledRecCoeffsClosed`:
  repaired Remark 1 closed-form scalar recurrence theorem valid for all `s ≥ 1`.
* `LinearRecurrence.remark1_row_two_mul_sub_six_counterexample`,
  `LinearRecurrence.remark1_odd_order_middle_row_counterexample`:
  explicit `ℂ`-valued counterexamples witnessing the Remark 1 `2s - 6` and odd-`s` parity
  discrepancies.
* `LinearRecurrence.nonCommComplexMats`,
  `LinearRecurrence.nonCommComplexMats_not_commute`,
  `LinearRecurrence.nonCommComplex_main_witness`:
  intended-domain non-vacuity witness of order `s = 3` with non-commuting `2 × 2` complex
  matrices and nonzero imaginary/off-diagonal entries.

## Source correspondence

* `eq:pk_def` (Section 2):
  `LinearRecurrence.det_polyRecMatrix_eq_charPoly_toLinearRecurrence`,
  `LinearRecurrence.charpoly_coupledCompanionMatrix_eq_charPoly_toLinearRecurrence`
* `th:main`, `eq:z`, `eqvect_recu` (Section 1 and Section 2):
  `LinearRecurrence.IsCoupledRecurrence.isSolution_coupledRecCoeffs`,
  `LinearRecurrence.IsCoupledRecurrence.eq_sum_coupledRecCoeffs`,
  `LinearRecurrence.IsCoupledRecurrence.eq_sum_coupledRecCoeffs_complex`
* Section 1, Remark 1 (repaired explicit closed form):
  `LinearRecurrence.IsCoupledRecurrence.isSolution_coupledRecCoeffsClosed`,
  `LinearRecurrence.IsCoupledRecurrence.eq_sum_coupledRecCoeffsClosed`
-/

@[expose] public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2408_12196

namespace LinearRecurrence

open _root_.LinearRecurrence

private theorem map_crossCol {R S : Type*} (f : R → S) (A B : Matrix (Fin 2) (Fin 2) R) :
    Matrix.crossCol (A.map f) (B.map f) = (Matrix.crossCol A B).map f := by
  ext i j
  fin_cases j <;> simp

section CommRing

variable {R : Type*} [CommRing R]

private theorem map_crossDet {S : Type*} [CommRing S] (f : R →+* S)
    (A B : Matrix (Fin 2) (Fin 2) R) :
    Matrix.crossDet (A.map f) (B.map f) = f (Matrix.crossDet A B) := by
  have hdet (M : Matrix (Fin 2) (Fin 2) R) : (M.map f).det = f M.det := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_det]
  rw [Matrix.crossDet_def, Matrix.crossDet_def, map_crossCol, map_crossCol, hdet, hdet, map_add]

private theorem trace_map {S : Type*} [CommRing S] (f : R →+* S)
    (A : Matrix (Fin 2) (Fin 2) R) :
    (A.map f).trace = f A.trace := by
  simp [Matrix.trace, Matrix.diag]

private theorem sum_coupledRecCoeffsClosed_trace (s : ℕ)
    (A : Fin s → Matrix (Fin 2) (Fin 2) R) :
    (∑ i : Fin (2 * s),
      Polynomial.C (if h : i.1 < s then (A ⟨i.1, h⟩).trace else 0) *
        (Polynomial.X : R[X]) ^ (2 * s - 1 - i.1)) =
      ∑ t : Fin s, Polynomial.C (A t).trace * (Polynomial.X : R[X]) ^ (2 * s - 1 - t.1) := by
  let e : Fin (s + s) ≃ Fin (2 * s) := finCongr (two_mul s).symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have hzero :
      (∑ t : Fin s,
        Polynomial.C
          (if h : (e (Fin.natAdd s t)).1 < s then
            (A ⟨(e (Fin.natAdd s t)).1, h⟩).trace
          else 0) *
          (Polynomial.X : R[X]) ^ (2 * s - 1 - (e (Fin.natAdd s t)).1)) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hnot : ¬ (e (Fin.natAdd s t)).1 < s := by
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      omega
    rw [dite_eq_right hnot, map_zero, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hlt : (e (Fin.castAdd s t)).1 < s := by
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
    exact t.isLt
  have hid : (⟨(e (Fin.castAdd s t)).1, hlt⟩ : Fin s) = t := by
    ext
    simp [e]
  have hval : (e (Fin.castAdd s t)).1 = t.1 := by
    simp [e]
  rw [dite_eq_left hlt, hid, hval]

private theorem sum_coupledRecCoeffsClosed_det (s : ℕ)
    (A : Fin s → Matrix (Fin 2) (Fin 2) R) :
    (∑ i : Fin (2 * s),
      Polynomial.C
        (if he : (i.1 + 1) % 2 = 0 then (A ⟨(i.1 + 1) / 2 - 1, by omega⟩).det else 0) *
        (Polynomial.X : R[X]) ^ (2 * s - 1 - i.1)) =
      ∑ t : Fin s, Polynomial.C (A t).det * (Polynomial.X : R[X]) ^ (2 * (s - 1 - t.1)) := by
  let e : Fin s × Fin 2 ≃ Fin (2 * s) := finProdFinEquiv.trans (finCongr (Nat.mul_comm s 2))
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Fin.sum_univ_two]
  have h0 : (e (t, 0)).1 = 2 * t.1 := by
    simp [e]
  have h1 : (e (t, 1)).1 = 2 * t.1 + 1 := by
    simp [e]
    omega
  have hmod0 : ¬ ((e (t, 0)).1 + 1) % 2 = 0 := by omega
  have hmod1 : ((e (t, 1)).1 + 1) % 2 = 0 := by omega
  rw [dite_eq_right hmod0, map_zero, zero_mul, zero_add, dite_eq_left hmod1]
  have hid : (⟨((e (t, 1)).1 + 1) / 2 - 1, by omega⟩ : Fin s) = t := by
    ext
    simp only [h1]
    omega
  have hexp : 2 * s - 1 - (e (t, 1)).1 = 2 * (s - 1 - t.1) := by
    have ht : t.1 < s := t.isLt
    omega
  rw [hid, hexp]

private theorem sum_coupledRecCoeffsClosed_crossDet (s : ℕ)
    (A : Fin s → Matrix (Fin 2) (Fin 2) R) :
    (∑ i : Fin (2 * s),
      Polynomial.C
        (∑ p : Fin s × Fin s,
          if p.1 < p.2 ∧ p.1.1 + p.2.1 + 1 = i.1 then Matrix.crossDet (A p.1) (A p.2) else 0) *
        (Polynomial.X : R[X]) ^ (2 * s - 1 - i.1)) =
      ∑ p₁ : Fin s, ∑ p₂ ∈ Finset.univ.filter (p₁ < ·),
        Polynomial.C (Matrix.crossDet (A p₁) (A p₂)) *
          (Polynomial.X : R[X]) ^ (2 * s - 1 - (p₁.1 + p₂.1 + 1)) := by
  have hpush :
      (∑ i : Fin (2 * s),
        Polynomial.C
          (∑ p : Fin s × Fin s,
            if p.1 < p.2 ∧ p.1.1 + p.2.1 + 1 = i.1 then Matrix.crossDet (A p.1) (A p.2) else 0) *
          (Polynomial.X : R[X]) ^ (2 * s - 1 - i.1)) =
        ∑ i : Fin (2 * s), ∑ p : Fin s × Fin s,
          if p.1 < p.2 ∧ p.1.1 + p.2.1 + 1 = i.1 then
            Polynomial.C (Matrix.crossDet (A p.1) (A p.2)) *
              (Polynomial.X : R[X]) ^ (2 * s - 1 - i.1)
          else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  rw [hpush, Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  have hinner (p₂ : Fin s) :
      (∑ i : Fin (2 * s),
        if p₁ < p₂ ∧ p₁.1 + p₂.1 + 1 = i.1 then
          Polynomial.C (Matrix.crossDet (A p₁) (A p₂)) *
            (Polynomial.X : R[X]) ^ (2 * s - 1 - i.1)
        else 0) =
        if p₁ < p₂ then
          Polynomial.C (Matrix.crossDet (A p₁) (A p₂)) *
            (Polynomial.X : R[X]) ^ (2 * s - 1 - (p₁.1 + p₂.1 + 1))
        else 0 := by
    by_cases hlt : p₁ < p₂
    · have hlt_val : p₁.1 < p₂.1 := hlt
      have hp2 : p₂.1 < s := p₂.isLt
      have hidx : p₁.1 + p₂.1 + 1 < 2 * s := by omega
      rw [ite_eq_left hlt, Finset.sum_eq_single ⟨p₁.1 + p₂.1 + 1, hidx⟩]
      · simp [hlt]
      · intro i _ hne
        refine ite_eq_right fun h ↦ False.elim (hne (Fin.ext ?_))
        exact h.2.symm
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · rw [ite_eq_right hlt]
      refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ False.elim (hlt h.1)
  simp_rw [hinner, Finset.sum_filter]

/-- The determinant of the `2 × 2` matrix polynomial
`X ^ s • 1 - ∑ t : Fin s, X ^ (s - 1 - t.1) • (A t).map C` equals the characteristic polynomial
of `LinearRecurrence.toLinearRecurrence (coupledRecCoeffs hs A)` over any commutative ring. -/
theorem det_polyRecMatrix_eq_charPoly_toLinearRecurrence {s : ℕ} (hs : 1 ≤ s)
    (A : Fin s → Matrix (Fin 2) (Fin 2) R) :
    ((Polynomial.X : R[X]) ^ s • (1 : Matrix (Fin 2) (Fin 2) R[X]) -
      ∑ t : Fin s, (Polynomial.X : R[X]) ^ (s - 1 - t.1) • (A t).map Polynomial.C).det =
      (toLinearRecurrence (coupledRecCoeffs hs A)).charPoly := by
  let F : Fin (s + 1) → Matrix (Fin 2) (Fin 2) R[X] :=
    Fin.cases ((Polynomial.X : R[X]) ^ s • (1 : Matrix (Fin 2) (Fin 2) R[X]))
      (fun t : Fin s ↦ -((Polynomial.X : R[X]) ^ (s - 1 - t.1) • (A t).map Polynomial.C))
  have hmat :
      (Polynomial.X : R[X]) ^ s • (1 : Matrix (Fin 2) (Fin 2) R[X]) -
        ∑ t : Fin s, (Polynomial.X : R[X]) ^ (s - 1 - t.1) • (A t).map Polynomial.C =
        ∑ i : Fin (s + 1), F i := by
    rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp [F]
  rw [hmat, Matrix.det_sum_fin_two_lt]
  have hdet_sum :
      (∑ i : Fin (s + 1), (F i).det) =
        (Polynomial.X : R[X]) ^ (2 * s) +
          ∑ t : Fin s, Polynomial.C (A t).det * (Polynomial.X : R[X]) ^ (2 * (s - 1 - t.1)) := by
    rw [Fin.sum_univ_succ]
    congr 1
    · simp only [F, Fin.cases_zero, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
        ← pow_mul, mul_comm s 2]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [F, Fin.cases_succ, Matrix.det_neg, Fintype.card_fin]
      rw [show (-1 : R[X]) ^ 2 = 1 by ring, one_mul, Matrix.det_smul, Fintype.card_fin,
        ← RingHom.mapMatrix_apply, RingHom.map_det, ← pow_mul, mul_comm,
        mul_comm (s - 1 - t.1) 2]
  have hcross_sum :
      (∑ i : Fin (s + 1), ∑ j ∈ Finset.univ.filter (i < ·), Matrix.crossDet (F i) (F j)) =
        -(∑ t : Fin s, Polynomial.C (A t).trace * (Polynomial.X : R[X]) ^ (2 * s - 1 - t.1)) +
          ∑ p₁ : Fin s, ∑ p₂ ∈ Finset.univ.filter (p₁ < ·),
            Polynomial.C (Matrix.crossDet (A p₁) (A p₂)) *
              (Polynomial.X : R[X]) ^ (2 * s - 1 - (p₁.1 + p₂.1 + 1)) := by
    rw [Fin.sum_univ_succ]
    congr 1
    · have hfilt0 :
          (Finset.univ.filter ((0 : Fin (s + 1)) < ·)) =
            Finset.univ.map ⟨Fin.succ, Fin.succ_injective s⟩ := by
        ext j
        refine j.cases ?_ ?_
        · simp
        · intro t
          simp [Fin.succ_pos]
      rw [hfilt0, Finset.sum_map, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [Function.Embedding.coeFn_mk, F, Fin.cases_zero, Fin.cases_succ]
      rw [Matrix.crossDet_smul_left, Matrix.crossDet_neg_right, Matrix.crossDet_smul_right,
        Matrix.crossDet_one_left, trace_map]
      have ht : t.1 < s := t.isLt
      have hexp : s + (s - 1 - t.1) = 2 * s - 1 - t.1 := by omega
      rw [mul_neg, neg_inj, ← mul_assoc, ← pow_add, hexp, mul_comm]
    · refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      have hfilts :
          (Finset.univ.filter (p₁.succ < ·)) =
            (Finset.univ.filter (p₁ < ·)).map ⟨Fin.succ, Fin.succ_injective s⟩ := by
        ext j
        refine j.cases ?_ ?_
        · simp
        · intro p₂
          simp [Fin.succ_lt_succ_iff]
      rw [hfilts, Finset.sum_map]
      refine Finset.sum_congr rfl fun p₂ hp₂ ↦ ?_
      have hp12 : p₁.1 < p₂.1 := (Finset.mem_filter.mp hp₂).2
      have hp2s : p₂.1 < s := p₂.isLt
      have hexp : (s - 1 - p₁.1) + (s - 1 - p₂.1) = 2 * s - 1 - (p₁.1 + p₂.1 + 1) := by omega
      simp only [Function.Embedding.coeFn_mk, F, Fin.cases_succ]
      rw [Matrix.crossDet_neg_left, Matrix.crossDet_neg_right, neg_neg,
        Matrix.crossDet_smul_left, Matrix.crossDet_smul_right, map_crossDet,
        ← mul_assoc, ← pow_add, hexp, mul_comm]
  rw [hdet_sum, hcross_sum, charPoly_toLinearRecurrence]
  have hcoeff :
      (∑ i : Fin (2 * s), Polynomial.monomial (2 * s - 1 - i.1) (coupledRecCoeffs hs A i)) =
        (∑ t : Fin s, Polynomial.C (A t).trace * (Polynomial.X : R[X]) ^ (2 * s - 1 - t.1)) -
          (∑ t : Fin s, Polynomial.C (A t).det * (Polynomial.X : R[X]) ^ (2 * (s - 1 - t.1))) -
          ∑ p₁ : Fin s, ∑ p₂ ∈ Finset.univ.filter (p₁ < ·),
            Polynomial.C (Matrix.crossDet (A p₁) (A p₂)) *
              (Polynomial.X : R[X]) ^ (2 * s - 1 - (p₁.1 + p₂.1 + 1)) := by
    simp_rw [coupledRecCoeffs_eq_coupledRecCoeffsClosed, coupledRecCoeffsClosed_def,
      ← Polynomial.C_mul_X_pow_eq_monomial, map_sub, sub_mul, Finset.sum_sub_distrib,
      sum_coupledRecCoeffsClosed_trace, sum_coupledRecCoeffsClosed_det,
      sum_coupledRecCoeffsClosed_crossDet]
  rw [hcoeff]
  ring

/-- The characteristic polynomial of the `2s × 2s` coupled companion matrix equals the
characteristic polynomial of `LinearRecurrence.toLinearRecurrence (coupledRecCoeffs hs A)`. -/
theorem charpoly_coupledCompanionMatrix_eq_charPoly_toLinearRecurrence {s : ℕ} (hs : 1 ≤ s)
    (A : Fin s → Matrix (Fin 2) (Fin 2) R) :
    (coupledCompanionMatrix A).charpoly =
      (toLinearRecurrence (coupledRecCoeffs hs A)).charPoly := by
  rw [charpoly_coupledCompanionMatrix,
    VectorRecurrence.charpoly_companionMatrix (VectorRecurrence.mk s A)
      (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)]
  exact det_polyRecMatrix_eq_charPoly_toLinearRecurrence hs A

/-- **Main theorem (scalar recurrence form)**: if `(a, b)` satisfies
`IsCoupledRecurrence A a b` of order `1 ≤ s` over a commutative ring `R`, then both component
sequences `a` and `b` solve `toLinearRecurrence (coupledRecCoeffs hs A)`. -/
theorem IsCoupledRecurrence.isSolution_coupledRecCoeffs {s : ℕ} (hs : 1 ≤ s)
    {A : Fin s → Matrix (Fin 2) (Fin 2) R} {a b : ℕ → R} (hab : IsCoupledRecurrence A a b) :
    (toLinearRecurrence (coupledRecCoeffs hs A)).IsSolution a ∧
      (toLinearRecurrence (coupledRecCoeffs hs A)).IsSolution b := by
  have hchar :
      (ofMonic (coupledCompanionMatrix A).charpoly).charPoly =
        (toLinearRecurrence (coupledRecCoeffs hs A)).charPoly := by
    rw [charPoly_ofMonic (Matrix.charpoly_monic _),
      charpoly_coupledCompanionMatrix_eq_charPoly_toLinearRecurrence hs A]
  have hdvd := dvd_of_eq hchar
  have hsol := hab.isSolution_ofMonic_charpoly hs
  exact ⟨hsol.1.of_charPoly_dvd hdvd, hsol.2.of_charPoly_dvd hdvd⟩

/-- **Main theorem (summation form)**: if `(a, b)` satisfies
`IsCoupledRecurrence A a b` of order `1 ≤ s` over a commutative ring `R`, then both `a` and `b`
satisfy the order-`2s` linear recurrence with coefficients `coupledRecCoeffs hs A` for `2 * s ≤ n`.
-/
theorem IsCoupledRecurrence.eq_sum_coupledRecCoeffs {s : ℕ} (hs : 1 ≤ s)
    {A : Fin s → Matrix (Fin 2) (Fin 2) R} {a b : ℕ → R} (hab : IsCoupledRecurrence A a b) :
    (∀ n : ℕ, 2 * s ≤ n →
      a n = ∑ i : Fin (2 * s), coupledRecCoeffs hs A i * a (n - (i.1 + 1))) ∧
      (∀ n : ℕ, 2 * s ≤ n →
        b n = ∑ i : Fin (2 * s), coupledRecCoeffs hs A i * b (n - (i.1 + 1))) := by
  have hsol := hab.isSolution_coupledRecCoeffs hs
  exact ⟨(isSolution_toLinearRecurrence_iff _ a).mp hsol.1,
    (isSolution_toLinearRecurrence_iff _ b).mp hsol.2⟩

/-- Closed-form scalar recurrence (`IsSolution` version): both component sequences `a` and `b` of
a coupled recurrence of order `1 ≤ s` solve `toLinearRecurrence (coupledRecCoeffsClosed s A)`. -/
theorem IsCoupledRecurrence.isSolution_coupledRecCoeffsClosed {s : ℕ} (hs : 1 ≤ s)
    {A : Fin s → Matrix (Fin 2) (Fin 2) R} {a b : ℕ → R} (hab : IsCoupledRecurrence A a b) :
    (toLinearRecurrence (coupledRecCoeffsClosed s A)).IsSolution a ∧
      (toLinearRecurrence (coupledRecCoeffsClosed s A)).IsSolution b := by
  have hcoeff : coupledRecCoeffs hs A = coupledRecCoeffsClosed s A :=
    funext (coupledRecCoeffs_eq_coupledRecCoeffsClosed hs A)
  rw [← hcoeff]
  exact hab.isSolution_coupledRecCoeffs hs

/-- Closed-form scalar recurrence (summation version): both component sequences `a` and `b` of a
coupled recurrence of order `1 ≤ s` satisfy the explicit order-`2s` linear recurrence with
coefficients `coupledRecCoeffsClosed s A` for `2 * s ≤ n`. -/
theorem IsCoupledRecurrence.eq_sum_coupledRecCoeffsClosed {s : ℕ} (hs : 1 ≤ s)
    {A : Fin s → Matrix (Fin 2) (Fin 2) R} {a b : ℕ → R} (hab : IsCoupledRecurrence A a b) :
    (∀ n : ℕ, 2 * s ≤ n →
      a n = ∑ i : Fin (2 * s), coupledRecCoeffsClosed s A i * a (n - (i.1 + 1))) ∧
      (∀ n : ℕ, 2 * s ≤ n →
        b n = ∑ i : Fin (2 * s), coupledRecCoeffsClosed s A i * b (n - (i.1 + 1))) := by
  have hsol := hab.isSolution_coupledRecCoeffsClosed hs
  exact ⟨(isSolution_toLinearRecurrence_iff _ a).mp hsol.1,
    (isSolution_toLinearRecurrence_iff _ b).mp hsol.2⟩

end CommRing

section Complex

/-- **Main theorem (complex specialization)**: if `(a, b)` satisfies
`IsCoupledRecurrence A a b` of order `1 ≤ s` over `ℂ`, then both `a` and `b` satisfy the
order-`2s` scalar recurrence with coefficients `coupledRecCoeffs hs A` for `2 * s ≤ n`. -/
theorem IsCoupledRecurrence.eq_sum_coupledRecCoeffs_complex {s : ℕ} (hs : 1 ≤ s)
    {A : Fin s → Matrix (Fin 2) (Fin 2) ℂ} {a b : ℕ → ℂ} (hab : IsCoupledRecurrence A a b) :
    (∀ n : ℕ, 2 * s ≤ n →
      a n = ∑ i : Fin (2 * s), coupledRecCoeffs hs A i * a (n - (i.1 + 1))) ∧
      (∀ n : ℕ, 2 * s ≤ n →
        b n = ∑ i : Fin (2 * s), coupledRecCoeffs hs A i * b (n - (i.1 + 1))) :=
  hab.eq_sum_coupledRecCoeffs hs

/-- Counterexample for the explicit row-`(2s - 6)` formula: for `s = 7` and
`A : Fin 7 → Matrix (Fin 2) (Fin 2) ℂ` given by `A 4 = 1` and `0` elsewhere, the true
`(2s - 6)`-th entry (1-based index `8`, 0-based index `7`) equals `0`, whereas replacing
`-|A_{s-3}|` with `-|A_{s-2}|` evaluates to `-1 ≠ 0`. -/
theorem remark1_row_two_mul_sub_six_counterexample :
    ∃ A : Fin 7 → Matrix (Fin 2) (Fin 2) ℂ,
      coupledRecCoeffs (by decide) A ⟨7, by decide⟩ = 0 ∧
        -(A ⟨7 - 2 - 1, by decide⟩).det -
          Matrix.crossDet (A ⟨7 - 4 - 1, by decide⟩) (A ⟨7 - 2 - 1, by decide⟩) -
          Matrix.crossDet (A ⟨7 - 5 - 1, by decide⟩) (A ⟨7 - 1 - 1, by decide⟩) -
          Matrix.crossDet (A ⟨7 - 6 - 1, by decide⟩) (A ⟨7 - 0 - 1, by decide⟩) = -1 ∧
        coupledRecCoeffs (by decide) A ⟨7, by decide⟩ ≠
          -(A ⟨7 - 2 - 1, by decide⟩).det -
            Matrix.crossDet (A ⟨7 - 4 - 1, by decide⟩) (A ⟨7 - 2 - 1, by decide⟩) -
            Matrix.crossDet (A ⟨7 - 5 - 1, by decide⟩) (A ⟨7 - 1 - 1, by decide⟩) -
            Matrix.crossDet (A ⟨7 - 6 - 1, by decide⟩) (A ⟨7 - 0 - 1, by decide⟩) := by
  let A : Fin 7 → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ if t = 4 then 1 else 0
  have hA_ne : ∀ t : Fin 7, t ≠ 4 → A t = 0 := fun t ht ↦ ite_eq_right ht
  have hA4 : A 4 = 1 := ite_eq_left rfl
  have hcoeff : coupledRecCoeffs (by decide) A ⟨7, by decide⟩ = 0 := by
    rw [coupledRecCoeffs_eq_coupledRecCoeffsClosed, coupledRecCoeffsClosed_def]
    have hlt : ¬ (7 : ℕ) < 7 := lt_irrefl 7
    have hmod : ((7 : ℕ) + 1) % 2 = 0 := by decide
    have hsum :
        (∑ p : Fin 7 × Fin 7,
          if p.1 < p.2 ∧ p.1.1 + p.2.1 + 1 = 7 then Matrix.crossDet (A p.1) (A p.2) else 0) =
          0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      split_ifs with hp
      · have hp12 : p.1.1 < p.2.1 := hp.1
        have hp1_lt : p.1.1 < 3 := by omega
        have hp1_ne4 : p.1 ≠ 4 := fun heq ↦ by
          have hv := congrArg Fin.val heq
          change p.1.1 = 4 at hv
          omega
        rw [hA_ne p.1 hp1_ne4, Matrix.crossDet_zero_left]
      · rfl
    change (if h : (7 : ℕ) < 7 then (A ⟨7, h⟩).trace else 0) -
      (if he : ((7 : ℕ) + 1) % 2 = 0 then (A ⟨(7 + 1) / 2 - 1, by decide⟩).det else 0) -
      (∑ p : Fin 7 × Fin 7,
        if p.1 < p.2 ∧ p.1.1 + p.2.1 + 1 = 7 then Matrix.crossDet (A p.1) (A p.2) else 0) = 0
    have h3 : (⟨(7 + 1) / 2 - 1, by decide⟩ : Fin 7) = 3 := rfl
    rw [dite_eq_right hlt, dite_eq_left hmod, h3, hA_ne 3 (by decide), Matrix.det_zero, hsum]
    norm_num
  have hprinted :
      -(A ⟨7 - 2 - 1, by decide⟩).det -
        Matrix.crossDet (A ⟨7 - 4 - 1, by decide⟩) (A ⟨7 - 2 - 1, by decide⟩) -
        Matrix.crossDet (A ⟨7 - 5 - 1, by decide⟩) (A ⟨7 - 1 - 1, by decide⟩) -
        Matrix.crossDet (A ⟨7 - 6 - 1, by decide⟩) (A ⟨7 - 0 - 1, by decide⟩) = -1 := by
    change -(A 4).det - Matrix.crossDet (A 2) (A 4) -
      Matrix.crossDet (A 1) (A 5) - Matrix.crossDet (A 0) (A 6) = -1
    rw [hA4, hA_ne 2 (by decide), hA_ne 1 (by decide), hA_ne 0 (by decide), Matrix.det_one,
      Matrix.crossDet_zero_left, Matrix.crossDet_zero_left, Matrix.crossDet_zero_left]
    norm_num
  refine ⟨A, hcoeff, hprinted, ?_⟩
  rw [hcoeff, hprinted]
  norm_num

/-- Counterexample for odd-order middle-row determinant terms: for `s = 5` and
`A : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ` given by `A 1 = 1` and `0` elsewhere, the true `s`-th
entry (1-based index `5`, 0-based index `4`) equals `0`, whereas including `-(A ⟨5 / 2 - 1, _⟩).det`
yields `-1 ≠ 0`. -/
theorem remark1_odd_order_middle_row_counterexample :
    ∃ A : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ,
      coupledRecCoeffs (by decide) A ⟨4, by decide⟩ = 0 ∧
        (A ⟨4, by decide⟩).trace - (A ⟨5 / 2 - 1, by decide⟩).det -
          Matrix.crossDet (A ⟨0, by decide⟩) (A ⟨3, by decide⟩) -
          Matrix.crossDet (A ⟨1, by decide⟩) (A ⟨2, by decide⟩) = -1 ∧
        coupledRecCoeffs (by decide) A ⟨4, by decide⟩ ≠
          (A ⟨4, by decide⟩).trace - (A ⟨5 / 2 - 1, by decide⟩).det -
            Matrix.crossDet (A ⟨0, by decide⟩) (A ⟨3, by decide⟩) -
            Matrix.crossDet (A ⟨1, by decide⟩) (A ⟨2, by decide⟩) := by
  let A : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ if t = 1 then 1 else 0
  have hA_ne : ∀ t : Fin 5, t ≠ 1 → A t = 0 := fun t ht ↦ ite_eq_right ht
  have hA1 : A 1 = 1 := ite_eq_left rfl
  have hcoeff : coupledRecCoeffs (by decide) A ⟨4, by decide⟩ = 0 := by
    rw [coupledRecCoeffs_eq_coupledRecCoeffsClosed, coupledRecCoeffsClosed_def]
    have hlt : (4 : ℕ) < 5 := by decide
    have hmod : ¬ (4 + 1 : ℕ) % 2 = 0 := by decide
    have hsum :
        (∑ p : Fin 5 × Fin 5,
          if p.1 < p.2 ∧ p.1.1 + p.2.1 + 1 = 4 then Matrix.crossDet (A p.1) (A p.2) else 0) =
          0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      split_ifs with hp
      · have hp12 : p.1.1 < p.2.1 := hp.1
        have hp2_ge : 2 ≤ p.2.1 := by omega
        have hp2_ne1 : p.2 ≠ 1 := fun heq ↦ by
          have hv := congrArg Fin.val heq
          change p.2.1 = 1 at hv
          omega
        rw [hA_ne p.2 hp2_ne1, Matrix.crossDet_zero_right]
      · rfl
    change (if h : (4 : ℕ) < 5 then (A ⟨4, h⟩).trace else 0) -
      (if he : ((4 : ℕ) + 1) % 2 = 0 then (A ⟨(4 + 1) / 2 - 1, by decide⟩).det else 0) -
      (∑ p : Fin 5 × Fin 5,
        if p.1 < p.2 ∧ p.1.1 + p.2.1 + 1 = 4 then Matrix.crossDet (A p.1) (A p.2) else 0) = 0
    have h4 : (⟨4, hlt⟩ : Fin 5) = 4 := rfl
    rw [dite_eq_left hlt, dite_eq_right hmod, h4, hA_ne 4 (by decide), Matrix.trace_zero, hsum]
    norm_num
  have hprinted :
      (A ⟨4, by decide⟩).trace - (A ⟨5 / 2 - 1, by decide⟩).det -
        Matrix.crossDet (A ⟨0, by decide⟩) (A ⟨3, by decide⟩) -
        Matrix.crossDet (A ⟨1, by decide⟩) (A ⟨2, by decide⟩) = -1 := by
    change (A 4).trace - (A 1).det - Matrix.crossDet (A 0) (A 3) - Matrix.crossDet (A 1) (A 2) =
      -1
    rw [hA_ne 4 (by decide), hA1, hA_ne 0 (by decide), hA_ne 2 (by decide),
      Matrix.trace_zero, Matrix.det_one, Matrix.crossDet_zero_left, Matrix.crossDet_zero_right]
    norm_num
  refine ⟨A, hcoeff, hprinted, ?_⟩
  rw [hcoeff, hprinted]
  norm_num

/-- Non-commuting tuple of three `2 × 2` matrices over `ℂ` with nonzero imaginary and off-diagonal
entries, serving as an intended-domain witness of order `s = 3`. -/
def nonCommComplexMats : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => Complex.I
    | 1, 0 => 0
    | 1, 1 => 3
  | ⟨1, _⟩ => Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => -Complex.I
    | 1, 1 => 1
  | ⟨2, _⟩ => Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Complex.I
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 1

/-- The first two matrices in `LinearRecurrence.nonCommComplexMats` do not commute. -/
theorem nonCommComplexMats_not_commute :
    nonCommComplexMats 0 * nonCommComplexMats 1 ≠ nonCommComplexMats 1 * nonCommComplexMats 0 := by
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
  simp only [nonCommComplexMats, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] at h00
  have h21 : (2 : ℂ) = 1 := by
    calc (2 : ℂ) = 1 * 1 + Complex.I * -Complex.I := by
          rw [mul_neg, Complex.I_mul_I]
          norm_num
      _ = 1 * 1 + 1 * 0 := h00
      _ = 1 := by norm_num
  exact absurd h21 (by norm_num)

/-- Intended-domain non-vacuity witness at order `s = 3` over `ℂ`: instantiating
`LinearRecurrence.mkCoupledSeq` on `LinearRecurrence.nonCommComplexMats` yields a coupled
recurrence solution satisfying `IsCoupledRecurrence.eq_sum_coupledRecCoeffs_complex` and verifies
both the general recurrence and the concrete `n = 6` instance with nonzero values. -/
theorem nonCommComplex_main_witness :
    ∃ a₀ b₀ : Fin 3 → ℂ, ∃ a b : ℕ → ℂ,
      (∀ n : ℕ, (a n, b n) = mkCoupledSeq nonCommComplexMats a₀ b₀ n) ∧
        IsCoupledRecurrence nonCommComplexMats a b ∧
        (∀ n : ℕ, 6 ≤ n →
          a n = ∑ i : Fin 6,
            coupledRecCoeffs (by decide) nonCommComplexMats i * a (n - (i.1 + 1))) ∧
        (∀ n : ℕ, 6 ≤ n →
          b n = ∑ i : Fin 6,
            coupledRecCoeffs (by decide) nonCommComplexMats i * b (n - (i.1 + 1))) ∧
        a 6 = ∑ i : Fin 6,
          coupledRecCoeffs (by decide) nonCommComplexMats i * a (6 - (i.1 + 1)) ∧
        b 6 = ∑ i : Fin 6,
          coupledRecCoeffs (by decide) nonCommComplexMats i * b (6 - (i.1 + 1)) ∧
        a 6 = -40 + 77 * Complex.I ∧ b 6 = 124 + 130 * Complex.I ∧
        a 6 ≠ 0 ∧ b 6 ≠ 0 := by
  let a₀ : Fin 3 → ℂ := fun i ↦ match i with | 0 => 1 | 1 => Complex.I | 2 => 0
  let b₀ : Fin 3 → ℂ := fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => Complex.I
  let a : ℕ → ℂ := fun n ↦ (mkCoupledSeq nonCommComplexMats a₀ b₀ n).1
  let b : ℕ → ℂ := fun n ↦ (mkCoupledSeq nonCommComplexMats a₀ b₀ n).2
  have hab : IsCoupledRecurrence nonCommComplexMats a b :=
    isCoupledRecurrence_mkCoupledSeq nonCommComplexMats a₀ b₀
  have hmain := hab.eq_sum_coupledRecCoeffs_complex (by decide : 1 ≤ 3)
  have ha0 : a 0 = 1 := by simp [a, mkCoupledSeq_lt, a₀]
  have hb0 : b 0 = 0 := by simp [b, mkCoupledSeq_lt, b₀]
  have ha1 : a 1 = Complex.I := by simp [a, mkCoupledSeq_lt, a₀]
  have hb1 : b 1 = 1 := by simp [b, mkCoupledSeq_lt, b₀]
  have ha2 : a 2 = 0 := by simp [a, mkCoupledSeq_lt, a₀]
  have hb2 : b 2 = Complex.I := by simp [b, mkCoupledSeq_lt, b₀]
  have ha3 : a 3 = 2 * Complex.I := by
    have h := (isCoupledRecurrence_iff nonCommComplexMats a b).mp hab 3 (by decide)
    rw [h.1, Fin.sum_univ_three]
    simp [nonCommComplexMats, ha0, hb0, ha1, hb1, ha2, hb2]
    ring
  have hb3 : b 3 = 3 + 3 * Complex.I := by
    have h := (isCoupledRecurrence_iff nonCommComplexMats a b).mp hab 3 (by decide)
    rw [h.2, Fin.sum_univ_three]
    simp [nonCommComplexMats, ha0, hb0, ha1, hb1, ha2, hb2]
    ring
  have ha4 : a 4 = -3 + 6 * Complex.I := by
    have h := (isCoupledRecurrence_iff nonCommComplexMats a b).mp hab 4 (by decide)
    rw [h.1, Fin.sum_univ_three]
    simp [nonCommComplexMats, ha1, hb1, ha2, hb2, ha3, hb3, Complex.ext_iff]
    norm_num
  have hb4 : b 4 = 10 + 11 * Complex.I := by
    have h := (isCoupledRecurrence_iff nonCommComplexMats a b).mp hab 4 (by decide)
    rw [h.2, Fin.sum_univ_three]
    simp [nonCommComplexMats, ha1, hb1, ha2, hb2, ha3, hb3, Complex.ext_iff]
    norm_num
  have ha5 : a 5 = -11 + 22 * Complex.I := by
    have h := (isCoupledRecurrence_iff nonCommComplexMats a b).mp hab 5 (by decide)
    rw [h.1, Fin.sum_univ_three]
    simp [nonCommComplexMats, ha2, hb2, ha3, hb3, ha4, hb4, Complex.ext_iff]
    norm_num
  have hb5 : b 5 = 35 + 37 * Complex.I := by
    have h := (isCoupledRecurrence_iff nonCommComplexMats a b).mp hab 5 (by decide)
    rw [h.2, Fin.sum_univ_three]
    simp [nonCommComplexMats, ha2, hb2, ha3, hb3, ha4, hb4, Complex.ext_iff]
    norm_num
  have ha6 : a 6 = -40 + 77 * Complex.I := by
    have h := (isCoupledRecurrence_iff nonCommComplexMats a b).mp hab 6 (by decide)
    rw [h.1, Fin.sum_univ_three]
    simp [nonCommComplexMats, ha3, hb3, ha4, hb4, ha5, hb5, Complex.ext_iff]
    norm_num
  have hb6 : b 6 = 124 + 130 * Complex.I := by
    have h := (isCoupledRecurrence_iff nonCommComplexMats a b).mp hab 6 (by decide)
    rw [h.2, Fin.sum_univ_three]
    simp [nonCommComplexMats, ha3, hb3, ha4, hb4, ha5, hb5, Complex.ext_iff]
    norm_num
  have ha6_ne : a 6 ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    rw [ha6] at hre
    norm_num at hre
  have hb6_ne : b 6 ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    rw [hb6] at hre
    norm_num at hre
  refine ⟨a₀, b₀, a, b, fun n ↦ rfl, hab, hmain.1, hmain.2, hmain.1 6 (by decide),
    hmain.2 6 (by decide), ha6, hb6, ha6_ne, hb6_ne⟩

end Complex

end LinearRecurrence

end Papers.arxiv_2408_12196
