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

public import Papers.arxiv_2408_12196.DominoTilings
public import Papers.arxiv_2408_12196.MainTheorem

/-!
# Black-and-White Domino Tiling Recurrences, Coefficient Triangle, and Convolution Formulas

This module formalizes the worked example in Section 3.1 of László Németh and László Szalay,
*Explicit solution of system of two higher-order recurrences* (`arXiv:2408.12196`), staged in
`Recu_2xn_sys_arxiv.tex` (lines 589–713).

Specializing the main coupled-recurrence theorem from `Papers.arxiv_2408_12196.MainTheorem` to
the constant transition matrix `Finpartition.bwStepMatrix` (`[[1, 0], [1, 1]]`), we show that the
black-ending (`Finpartition.bwTilingBlack`, `a_{n,k}`) and white-ending
(`Finpartition.bwTilingWhite`, `b_{n,k}`) domino tiling counts satisfy
`LinearRecurrence.IsCoupledRecurrence`, deduce the recursive and closed-form coefficient vector
formulas for the coefficient triangle `C` (Table 1), derive the separated order-`2k` scalar
recurrence for `a_{n,k}`, `b_{n,k}`, and `t_{n,k}`, specialize it to `k = 1, 2, 3`, and prove the
$k$-generalized Fibonacci self-convolution formula `t_{n,k} = ∑ i ≤ n, kFib k i * kFib k (n - i)`
together with concrete OEIS checks for `k = 0..4`.

## Main declarations

* `Finpartition.bwStepMatrix`, `Finpartition.bwStepMatrix_def`, `Finpartition.bwStepMatrix_apply`,
  `Finpartition.bwStepMatrix_det`, `Finpartition.bwStepMatrix_trace`,
  `Finpartition.crossDet_bwStepMatrix`:
  the `2 × 2` transition matrix `[[1, 0], [1, 1]]` and its determinant, trace, and
  cross-determinant.
* `Finpartition.isCoupledRecurrence_bwTiling_cast`, `Finpartition.isCoupledRecurrence_bwTiling`,
  `Finpartition.isCoupledRecurrence_bwTiling_complex`:
  coupled recurrence relation for `(bwTilingBlack · k, bwTilingWhite · k)` when `1 ≤ k`.
* `Finpartition.coupledRecCoeffs_bwStepMatrix_one`,
  `Finpartition.coupledRecCoeffs_bwStepMatrix_succ`,
  `Finpartition.coupledRecCoeffs_bwStepMatrix_eq`:
  recursive and explicit closed-form coefficient vectors for `bwStepMatrix`.
* `Finpartition.table_coef_row_1`, `Finpartition.table_coef_row_2`,
  `Finpartition.table_coef_row_3`, `Finpartition.table_coef_row_4`,
  `Finpartition.table_coef_row_5`, `Finpartition.table_coef_row_6`,
  `Finpartition.table_coef_row_7`:
  explicit verification of rows `k = 1..7` of the coefficient triangle `C` over `ℤ`.
* `Finpartition.bwTiling_isSolution_cast`, `Finpartition.bwTiling_isSolution`,
  `Finpartition.bwTiling_isSolution_complex`, `Finpartition.bwTiling_eq_sum_coupledRecCoeffs`,
  `Finpartition.bwTiling_eq_sum_cast`, `Finpartition.bwTiling_eq_sum`,
  `Finpartition.bwTiling_eq_sum_complex`:
  separated order-`2k` scalar recurrence for `a_{n,k}`, `b_{n,k}`, and `t_{n,k}`.
* `Finpartition.bwTiling_rec_k1`, `Finpartition.bwTiling_rec_k2`, `Finpartition.bwTiling_rec_k3`:
  explicit scalar recurrences for `k = 1, 2, 3`.
* `Finpartition.bwTilingTotal_eq_sum_kFib`, `Finpartition.bwTilingWhite_eq_sum_kFib`,
  `Finpartition.bwTilingWhite_zero_right`, `Finpartition.bwTilingTotal_zero_right`,
  `Finpartition.bwTilingWhite_two_eq_fib_conv`, `Finpartition.bwTilingTotal_two_eq_fib_conv`:
  convolution formulas and OEIS identities for `k = 0..4`.
* `Finpartition.bwTilingTotal_zero_vals`, `Finpartition.bwTilingTotal_one_vals`,
  `Finpartition.bwTilingWhite_two_vals`, `Finpartition.bwTilingTotal_two_vals`,
  `Finpartition.bwTilingBlack_three_vals`, `Finpartition.bwTilingWhite_three_vals`,
  `Finpartition.bwTilingTotal_three_vals`, `Finpartition.bwTilingBlack_four_vals`,
  `Finpartition.bwTilingWhite_four_vals`, `Finpartition.bwTilingTotal_four_vals`,
  `Finpartition.bwTilingTotal_six_two_ne_k3_rec`, `Finpartition.bwTilingTotal_six_three_ne_k2_rec`:
  explicit small-value checks for `k = 0..4` and witnesses for the `k = 3` subscript typo.

## Source correspondence

* `eqsys:example` (Section 3.1): `Finpartition.bwStepMatrix`, `Finpartition.bwStepMatrix_det`,
  `Finpartition.bwStepMatrix_trace`, `Finpartition.crossDet_bwStepMatrix`,
  `Finpartition.isCoupledRecurrence_bwTiling`, `Finpartition.isCoupledRecurrence_bwTiling_complex`.
* `eqvect_recu_example` (Section 3.1): `Finpartition.coupledRecCoeffs_bwStepMatrix_one`,
  `Finpartition.coupledRecCoeffs_bwStepMatrix_succ`.
* `fig:Triangle_coef` (Table 1, Section 3.1): `Finpartition.coupledRecCoeffs_bwStepMatrix_eq`,
  `Finpartition.table_coef_row_1`, ..., `Finpartition.table_coef_row_7`.
* `eq:z-K_vec` and `k = 1, 2, 3` examples (Section 3.1): `Finpartition.bwTiling_isSolution`,
  `Finpartition.bwTiling_eq_sum`, `Finpartition.bwTiling_eq_sum_complex`,
  `Finpartition.bwTiling_rec_k1`, `Finpartition.bwTiling_rec_k2`, `Finpartition.bwTiling_rec_k3`.
* Remark 2 (Section 3.1): `Finpartition.bwTilingTotal_eq_sum_kFib`,
  `Finpartition.bwTilingTotal_two_eq_fib_conv`, `Finpartition.bwTilingWhite_two_eq_fib_conv`,
  `Finpartition.bwTilingWhite_zero_right`, `Finpartition.bwTilingTotal_zero_right`,
  and the small-value verification theorems for `k = 0..4`.
-/

@[expose] public section

open Finset Matrix

namespace Papers.arxiv_2408_12196

namespace Finpartition

/-! ### Transition Matrix `bwStepMatrix` and Coupled System -/

section StepMatrix

/-- Constant `2 × 2` transition matrix `[[1, 0], [1, 1]]` for the black-and-white domino tiling
coupled recurrence system. -/
def bwStepMatrix {R : Type*} [Semiring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1

/-- Definitional formula for `Finpartition.bwStepMatrix`. -/
theorem bwStepMatrix_def {R : Type*} [Semiring R] :
    (bwStepMatrix : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1 :=
  rfl

/-- Entrywise evaluation of `Finpartition.bwStepMatrix`. -/
@[simp, grind =]
theorem bwStepMatrix_apply {R : Type*} [Semiring R] (i j : Fin 2) :
    (bwStepMatrix : Matrix (Fin 2) (Fin 2) R) i j = if i = 0 ∧ j = 1 then 0 else 1 :=
  rfl

/-- Determinant `|bwStepMatrix| = 1` over any commutative ring. -/
@[simp]
theorem bwStepMatrix_det {R : Type*} [CommRing R] :
    (bwStepMatrix : Matrix (Fin 2) (Fin 2) R).det = 1 := by
  simp [Matrix.det_fin_two]

/-- Trace `tr(bwStepMatrix) = 2` over any semiring. -/
@[simp]
theorem bwStepMatrix_trace {R : Type*} [Semiring R] :
    (bwStepMatrix : Matrix (Fin 2) (Fin 2) R).trace = 2 := by
  simp [Matrix.trace_fin_two, one_add_one_eq_two]

/-- Symmetric cross-determinant `crossDet bwStepMatrix bwStepMatrix = 2` over any commutative
ring. -/
@[simp 1100]
theorem crossDet_bwStepMatrix {R : Type*} [CommRing R] :
    Matrix.crossDet (bwStepMatrix : Matrix (Fin 2) (Fin 2) R) bwStepMatrix = 2 := by
  rw [Matrix.crossDet_self, bwStepMatrix_det, mul_one]

/-- For `1 ≤ k`, the black-ending and white-ending tiling counts cast to any semiring `R` satisfy
the coupled recurrence defined by `fun _ : Fin k ↦ bwStepMatrix`. -/
theorem isCoupledRecurrence_bwTiling_cast {R : Type*} [Semiring R] {k : ℕ} (hk : 1 ≤ k) :
    LinearRecurrence.IsCoupledRecurrence
      (fun _ : Fin k ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) R))
      (fun n ↦ (bwTilingBlack n k : R)) (fun n ↦ (bwTilingWhite n k : R)) := by
  rw [LinearRecurrence.isCoupledRecurrence_iff]
  intro n hkn
  have hsum_eq (f : ℕ → R) :
      (∑ t : Fin k, f (n - (t.1 + 1))) = ∑ j ∈ Finset.Icc 1 k, f (n - j) := by
    refine Finset.sum_bij (fun t _ ↦ t.1 + 1) ?_ ?_ ?_ ?_
    · intro t _; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos t.1, t.isLt⟩
    · intro t₁ _ t₂ _ h; exact Fin.ext (by omega)
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
      exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro _ _; rfl
  refine ⟨?_, ?_⟩
  · have ha := congrArg (Nat.cast (R := R)) (bwTilingBlack_eq_sum hkn hk)
    push_cast at ha
    rw [ha, ← hsum_eq (fun m ↦ (bwTilingBlack m k : R))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp
  · have hb := congrArg (Nat.cast (R := R)) (bwTilingWhite_eq_sum hkn hk)
    push_cast at hb
    rw [hb, ← hsum_eq (fun m ↦ (bwTilingBlack m k : R) + (bwTilingWhite m k : R))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp

/-- For `1 ≤ k`, `(fun n ↦ (bwTilingBlack n k : ℤ))` and `(fun n ↦ (bwTilingWhite n k : ℤ))`
satisfy `LinearRecurrence.IsCoupledRecurrence (fun _ : Fin k ↦ bwStepMatrix)`. -/
theorem isCoupledRecurrence_bwTiling {k : ℕ} (hk : 1 ≤ k) :
    LinearRecurrence.IsCoupledRecurrence
      (fun _ : Fin k ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) ℤ))
      (fun n ↦ (bwTilingBlack n k : ℤ)) (fun n ↦ (bwTilingWhite n k : ℤ)) :=
  isCoupledRecurrence_bwTiling_cast hk

/-- Complex specialization of `Finpartition.isCoupledRecurrence_bwTiling` for `1 ≤ k`. -/
theorem isCoupledRecurrence_bwTiling_complex {k : ℕ} (hk : 1 ≤ k) :
    LinearRecurrence.IsCoupledRecurrence
      (fun _ : Fin k ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) ℂ))
      (fun n ↦ (bwTilingBlack n k : ℂ)) (fun n ↦ (bwTilingWhite n k : ℂ)) :=
  isCoupledRecurrence_bwTiling_cast hk

end StepMatrix

/-! ### Coefficient Vector Recurrence and Triangle `C` (Table 1) -/

section CoefficientTriangle

/-- Base case `k = 1` for the separated coefficient vector at `bwStepMatrix`:
`c^{(1)} = (2, -1)^T`. -/
theorem coupledRecCoeffs_bwStepMatrix_one {R : Type*} [CommRing R] (hs : 1 ≤ 1)
    (i : Fin (2 * 1)) :
    LinearRecurrence.coupledRecCoeffs hs
        (fun _ : Fin 1 ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) R)) i =
      if i.1 = 0 then (2 : R) else -1 := by
  rw [LinearRecurrence.coupledRecCoeffs_one, bwStepMatrix_trace, bwStepMatrix_det]

/-- Recursive vector formula for `LinearRecurrence.coupledRecCoeffs` at `fun _ ↦ bwStepMatrix`. -/
theorem coupledRecCoeffs_bwStepMatrix_succ {R : Type*} [CommRing R] {m : ℕ}
    (hm : 1 ≤ m) (hs : 1 ≤ m + 1) (i : Fin (2 * (m + 1))) :
    LinearRecurrence.coupledRecCoeffs hs
        (fun _ : Fin (m + 1) ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) R)) i =
      (if h1 : i.1 < 2 * m then
        LinearRecurrence.coupledRecCoeffs hm
          (fun _ : Fin m ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) R)) ⟨i.1, h1⟩
      else 0) +
      (if i.1 = m then (2 : R)
       else if m < i.1 ∧ i.1 ≤ 2 * m then (-2 : R)
       else if i.1 = 2 * m + 1 then (-1 : R)
       else 0) := by
  rw [LinearRecurrence.coupledRecCoeffs_succ hm hs]
  simp only [bwStepMatrix_trace, crossDet_bwStepMatrix, bwStepMatrix_det]
  split_ifs <;> first | omega | ring

/-- Explicit closed form for `LinearRecurrence.coupledRecCoeffs` at `fun _ : Fin k ↦ bwStepMatrix`:
entry `i` (0-based) equals `3 - (i + 1)` when `i < k` and `(i + 1) - 2k - 1` when `k ≤ i < 2k`. -/
theorem coupledRecCoeffs_bwStepMatrix_eq {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (i : Fin (2 * k)) :
    LinearRecurrence.coupledRecCoeffs hk
        (fun _ : Fin k ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) R)) i =
      if i.1 < k then (3 : R) - ((i.1 : R) + 1) else ((i.1 : R) + 1) - 2 * (k : R) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  induction m with
  | zero =>
    rw [coupledRecCoeffs_bwStepMatrix_one]
    fin_cases i <;> simp <;> norm_num
  | succ m ih =>
    have hm : 1 ≤ m + 1 := Nat.succ_pos m
    rw [coupledRecCoeffs_bwStepMatrix_succ hm hk]
    rcases lt_trichotomy i.1 (m + 1) with hlt | heq | hgt
    · have h1 : i.1 < 2 * (m + 1) := by omega
      have hlt2 : i.1 < m + 2 := by omega
      have hne1 : i.1 ≠ m + 1 := by omega
      have hnot_mid : ¬ (m + 1 < i.1 ∧ i.1 ≤ 2 * (m + 1)) := by omega
      have hne2 : i.1 ≠ 2 * (m + 1) + 1 := by omega
      rw [dite_eq_left h1, ih hm ⟨i.1, h1⟩, ite_eq_left hlt, ite_eq_right hne1,
        ite_eq_right hnot_mid, ite_eq_right hne2, ite_eq_left hlt2, add_zero]
    · have h1 : i.1 < 2 * (m + 1) := by omega
      have hnotlt : ¬ i.1 < m + 1 := by omega
      have hlt2 : i.1 < m + 2 := by omega
      rw [dite_eq_left h1, ih hm ⟨i.1, h1⟩, ite_eq_right hnotlt, ite_eq_left heq, ite_eq_left hlt2,
        heq]
      push_cast
      ring
    · have hlt_fin : i.1 < 2 * (m + 2) := i.isLt
      have hnotlt2 : ¬ i.1 < m + 2 := by omega
      rw [ite_eq_right hnotlt2]
      by_cases h1 : i.1 < 2 * (m + 1)
      · have hnotlt1 : ¬ i.1 < m + 1 := by omega
        have hne1 : i.1 ≠ m + 1 := by omega
        have hmid : m + 1 < i.1 ∧ i.1 ≤ 2 * (m + 1) := ⟨hgt, by omega⟩
        rw [dite_eq_left h1, ih hm ⟨i.1, h1⟩, ite_eq_right hnotlt1, ite_eq_right hne1,
          ite_eq_left hmid]
        push_cast
        ring
      · have hne1 : i.1 ≠ m + 1 := by omega
        rw [dite_eq_right h1, zero_add, ite_eq_right hne1]
        by_cases hlast : i.1 = 2 * (m + 1) + 1
        · have hnot_mid : ¬ (m + 1 < i.1 ∧ i.1 ≤ 2 * (m + 1)) := by omega
          rw [ite_eq_right hnot_mid, ite_eq_left hlast, hlast]
          push_cast
          ring
        · have hmid : m + 1 < i.1 ∧ i.1 ≤ 2 * (m + 1) := by omega
          have heq2m : i.1 = 2 * (m + 1) := by omega
          rw [ite_eq_left hmid, heq2m]
          push_cast
          ring

/-- Explicit coefficient vector for `bwStepMatrix` at `k = 1`: `c^{(1)} = (2, -1)`. -/
theorem table_coef_row_1 :
    LinearRecurrence.coupledRecCoeffs (by decide : 1 ≤ 1)
        (fun _ : Fin 1 ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) ℤ)) =
      ![2, -1] := by
  funext i
  rw [coupledRecCoeffs_bwStepMatrix_eq]
  revert i
  decide

/-- Explicit coefficient vector for `bwStepMatrix` at `k = 2`: `c^{(2)} = (2, 1, -2, -1)`. -/
theorem table_coef_row_2 :
    LinearRecurrence.coupledRecCoeffs (by decide : 1 ≤ 2)
        (fun _ : Fin 2 ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) ℤ)) =
      ![2, 1, -2, -1] := by
  funext i
  rw [coupledRecCoeffs_bwStepMatrix_eq]
  revert i
  decide

/-- Explicit coefficient vector for `bwStepMatrix` at `k = 3`:
`c^{(3)} = (2, 1, 0, -3, -2, -1)`. -/
theorem table_coef_row_3 :
    LinearRecurrence.coupledRecCoeffs (by decide : 1 ≤ 3)
        (fun _ : Fin 3 ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) ℤ)) =
      ![2, 1, 0, -3, -2, -1] := by
  funext i
  rw [coupledRecCoeffs_bwStepMatrix_eq]
  revert i
  decide

/-- Explicit coefficient vector for `bwStepMatrix` at `k = 4`:
`c^{(4)} = (2, 1, 0, -1, -4, -3, -2, -1)`. -/
theorem table_coef_row_4 :
    LinearRecurrence.coupledRecCoeffs (by decide : 1 ≤ 4)
        (fun _ : Fin 4 ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) ℤ)) =
      ![2, 1, 0, -1, -4, -3, -2, -1] := by
  funext i
  rw [coupledRecCoeffs_bwStepMatrix_eq]
  revert i
  decide

/-- Explicit coefficient vector for `bwStepMatrix` at `k = 5`:
`c^{(5)} = (2, 1, 0, -1, -2, -5, -4, -3, -2, -1)`. -/
theorem table_coef_row_5 :
    LinearRecurrence.coupledRecCoeffs (by decide : 1 ≤ 5)
        (fun _ : Fin 5 ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) ℤ)) =
      ![2, 1, 0, -1, -2, -5, -4, -3, -2, -1] := by
  funext i
  rw [coupledRecCoeffs_bwStepMatrix_eq]
  revert i
  decide

/-- Explicit coefficient vector for `bwStepMatrix` at `k = 6`:
`c^{(6)} = (2, 1, 0, -1, -2, -3, -6, -5, -4, -3, -2, -1)`. -/
theorem table_coef_row_6 :
    LinearRecurrence.coupledRecCoeffs (by decide : 1 ≤ 6)
        (fun _ : Fin 6 ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) ℤ)) =
      ![2, 1, 0, -1, -2, -3, -6, -5, -4, -3, -2, -1] := by
  funext i
  rw [coupledRecCoeffs_bwStepMatrix_eq]
  revert i
  decide

/-- Explicit coefficient vector for `bwStepMatrix` at `k = 7`:
`c^{(7)} = (2, 1, 0, -1, -2, -3, -4, -7, -6, -5, -4, -3, -2, -1)`. -/
theorem table_coef_row_7 :
    LinearRecurrence.coupledRecCoeffs (by decide : 1 ≤ 7)
        (fun _ : Fin 7 ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) ℤ)) =
      ![2, 1, 0, -1, -2, -3, -4, -7, -6, -5, -4, -3, -2, -1] := by
  funext i
  rw [coupledRecCoeffs_bwStepMatrix_eq]
  revert i
  decide

end CoefficientTriangle

/-! ### Separated Order-`2k` Scalar Recurrences -/

section SeparatedRecurrence

/-- For `1 ≤ k`, the black-ending, white-ending, and total tiling sequences cast to any
commutative ring `R` solve `toLinearRecurrence (coupledRecCoeffs hk (fun _ ↦ bwStepMatrix))`. -/
theorem bwTiling_isSolution_cast {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (LinearRecurrence.toLinearRecurrence
      (LinearRecurrence.coupledRecCoeffs hk
        (fun _ : Fin k ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) R)))).IsSolution
        (fun n ↦ (bwTilingBlack n k : R)) ∧
    (LinearRecurrence.toLinearRecurrence
      (LinearRecurrence.coupledRecCoeffs hk
        (fun _ : Fin k ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) R)))).IsSolution
        (fun n ↦ (bwTilingWhite n k : R)) ∧
    (LinearRecurrence.toLinearRecurrence
      (LinearRecurrence.coupledRecCoeffs hk
        (fun _ : Fin k ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) R)))).IsSolution
        (fun n ↦ (bwTilingTotal n k : R)) := by
  have hsol := (isCoupledRecurrence_bwTiling_cast (R := R) hk).isSolution_coupledRecCoeffs hk
  refine ⟨hsol.1, hsol.2, ?_⟩
  have htot : (fun n ↦ (bwTilingTotal n k : R)) =
      (fun n ↦ (bwTilingBlack n k : R)) + (fun n ↦ (bwTilingWhite n k : R)) := by
    ext n
    simp [bwTilingTotal_eq_add]
  rw [htot, LinearRecurrence.is_sol_iff_mem_solSpace]
  exact (LinearRecurrence.solSpace _).add_mem
    ((LinearRecurrence.is_sol_iff_mem_solSpace _ _).mp hsol.1)
    ((LinearRecurrence.is_sol_iff_mem_solSpace _ _).mp hsol.2)

/-- For `1 ≤ k`, `a_{n,k}`, `b_{n,k}`, and `t_{n,k}` (cast to `ℤ`) solve
`LinearRecurrence.toLinearRecurrence (LinearRecurrence.coupledRecCoeffs hk (fun _ ↦ bwStepMatrix))`.
-/
theorem bwTiling_isSolution {k : ℕ} (hk : 1 ≤ k) :
    (LinearRecurrence.toLinearRecurrence
      (LinearRecurrence.coupledRecCoeffs hk
        (fun _ : Fin k ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) ℤ)))).IsSolution
        (fun n ↦ (bwTilingBlack n k : ℤ)) ∧
    (LinearRecurrence.toLinearRecurrence
      (LinearRecurrence.coupledRecCoeffs hk
        (fun _ : Fin k ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) ℤ)))).IsSolution
        (fun n ↦ (bwTilingWhite n k : ℤ)) ∧
    (LinearRecurrence.toLinearRecurrence
      (LinearRecurrence.coupledRecCoeffs hk
        (fun _ : Fin k ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) ℤ)))).IsSolution
        (fun n ↦ (bwTilingTotal n k : ℤ)) :=
  bwTiling_isSolution_cast hk

/-- Complex specialization of `Finpartition.bwTiling_isSolution` for `1 ≤ k`. -/
theorem bwTiling_isSolution_complex {k : ℕ} (hk : 1 ≤ k) :
    (LinearRecurrence.toLinearRecurrence
      (LinearRecurrence.coupledRecCoeffs hk
        (fun _ : Fin k ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) ℂ)))).IsSolution
        (fun n ↦ (bwTilingBlack n k : ℂ)) ∧
    (LinearRecurrence.toLinearRecurrence
      (LinearRecurrence.coupledRecCoeffs hk
        (fun _ : Fin k ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) ℂ)))).IsSolution
        (fun n ↦ (bwTilingWhite n k : ℂ)) ∧
    (LinearRecurrence.toLinearRecurrence
      (LinearRecurrence.coupledRecCoeffs hk
        (fun _ : Fin k ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) ℂ)))).IsSolution
        (fun n ↦ (bwTilingTotal n k : ℂ)) :=
  bwTiling_isSolution_cast hk

/-- Separated order-`2k` summation recurrence with coefficients `coupledRecCoeffs` for `a_{n,k}`,
`b_{n,k}`, and `t_{n,k}` over any commutative ring `R` when `1 ≤ k` and `2 * k ≤ n`. -/
theorem bwTiling_eq_sum_coupledRecCoeffs {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (∀ n : ℕ, 2 * k ≤ n →
      (bwTilingBlack n k : R) =
        ∑ i : Fin (2 * k),
          LinearRecurrence.coupledRecCoeffs hk
            (fun _ : Fin k ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) R)) i *
            (bwTilingBlack (n - (i.1 + 1)) k : R)) ∧
    (∀ n : ℕ, 2 * k ≤ n →
      (bwTilingWhite n k : R) =
        ∑ i : Fin (2 * k),
          LinearRecurrence.coupledRecCoeffs hk
            (fun _ : Fin k ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) R)) i *
            (bwTilingWhite (n - (i.1 + 1)) k : R)) ∧
    (∀ n : ℕ, 2 * k ≤ n →
      (bwTilingTotal n k : R) =
        ∑ i : Fin (2 * k),
          LinearRecurrence.coupledRecCoeffs hk
            (fun _ : Fin k ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) R)) i *
            (bwTilingTotal (n - (i.1 + 1)) k : R)) := by
  have hsol := bwTiling_isSolution_cast (R := R) hk
  exact ⟨(LinearRecurrence.isSolution_toLinearRecurrence_iff _ _).mp hsol.1,
    (LinearRecurrence.isSolution_toLinearRecurrence_iff _ _).mp hsol.2.1,
    (LinearRecurrence.isSolution_toLinearRecurrence_iff _ _).mp hsol.2.2⟩

/-- Explicit closed-coefficient summation recurrence of order `2k` for `a_{n,k}`, `b_{n,k}`, and
`t_{n,k}` over any commutative ring `R` when `1 ≤ k` and `2 * k ≤ n`. -/
theorem bwTiling_eq_sum_cast {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (∀ n : ℕ, 2 * k ≤ n →
      (bwTilingBlack n k : R) =
        ∑ i : Fin (2 * k),
          (if i.1 < k then (3 : R) - ((i.1 : R) + 1)
           else ((i.1 : R) + 1) - 2 * (k : R) - 1) *
            (bwTilingBlack (n - (i.1 + 1)) k : R)) ∧
    (∀ n : ℕ, 2 * k ≤ n →
      (bwTilingWhite n k : R) =
        ∑ i : Fin (2 * k),
          (if i.1 < k then (3 : R) - ((i.1 : R) + 1)
           else ((i.1 : R) + 1) - 2 * (k : R) - 1) *
            (bwTilingWhite (n - (i.1 + 1)) k : R)) ∧
    (∀ n : ℕ, 2 * k ≤ n →
      (bwTilingTotal n k : R) =
        ∑ i : Fin (2 * k),
          (if i.1 < k then (3 : R) - ((i.1 : R) + 1)
           else ((i.1 : R) + 1) - 2 * (k : R) - 1) *
            (bwTilingTotal (n - (i.1 + 1)) k : R)) := by
  have hsum := bwTiling_eq_sum_coupledRecCoeffs (R := R) hk
  simp_rw [coupledRecCoeffs_bwStepMatrix_eq hk] at hsum
  exact hsum

/-- Explicit closed-coefficient summation recurrence of order `2k` over `ℤ` for `a_{n,k}`,
`b_{n,k}`, and `t_{n,k}` when `1 ≤ k` and `2 * k ≤ n`. -/
theorem bwTiling_eq_sum {k : ℕ} (hk : 1 ≤ k) :
    (∀ n : ℕ, 2 * k ≤ n →
      (bwTilingBlack n k : ℤ) =
        ∑ i : Fin (2 * k),
          (if i.1 < k then (3 : ℤ) - ((i.1 : ℤ) + 1)
           else ((i.1 : ℤ) + 1) - 2 * (k : ℤ) - 1) *
            (bwTilingBlack (n - (i.1 + 1)) k : ℤ)) ∧
    (∀ n : ℕ, 2 * k ≤ n →
      (bwTilingWhite n k : ℤ) =
        ∑ i : Fin (2 * k),
          (if i.1 < k then (3 : ℤ) - ((i.1 : ℤ) + 1)
           else ((i.1 : ℤ) + 1) - 2 * (k : ℤ) - 1) *
            (bwTilingWhite (n - (i.1 + 1)) k : ℤ)) ∧
    (∀ n : ℕ, 2 * k ≤ n →
      (bwTilingTotal n k : ℤ) =
        ∑ i : Fin (2 * k),
          (if i.1 < k then (3 : ℤ) - ((i.1 : ℤ) + 1)
           else ((i.1 : ℤ) + 1) - 2 * (k : ℤ) - 1) *
            (bwTilingTotal (n - (i.1 + 1)) k : ℤ)) :=
  bwTiling_eq_sum_cast hk

/-- Explicit closed-coefficient summation recurrence of order `2k` over `ℂ` for `a_{n,k}`,
`b_{n,k}`, and `t_{n,k}` when `1 ≤ k` and `2 * k ≤ n`. -/
theorem bwTiling_eq_sum_complex {k : ℕ} (hk : 1 ≤ k) :
    (∀ n : ℕ, 2 * k ≤ n →
      (bwTilingBlack n k : ℂ) =
        ∑ i : Fin (2 * k),
          (if i.1 < k then (3 : ℂ) - ((i.1 : ℂ) + 1)
           else ((i.1 : ℂ) + 1) - 2 * (k : ℂ) - 1) *
            (bwTilingBlack (n - (i.1 + 1)) k : ℂ)) ∧
    (∀ n : ℕ, 2 * k ≤ n →
      (bwTilingWhite n k : ℂ) =
        ∑ i : Fin (2 * k),
          (if i.1 < k then (3 : ℂ) - ((i.1 : ℂ) + 1)
           else ((i.1 : ℂ) + 1) - 2 * (k : ℂ) - 1) *
            (bwTilingWhite (n - (i.1 + 1)) k : ℂ)) ∧
    (∀ n : ℕ, 2 * k ≤ n →
      (bwTilingTotal n k : ℂ) =
        ∑ i : Fin (2 * k),
          (if i.1 < k then (3 : ℂ) - ((i.1 : ℂ) + 1)
           else ((i.1 : ℂ) + 1) - 2 * (k : ℂ) - 1) *
            (bwTilingTotal (n - (i.1 + 1)) k : ℂ)) :=
  bwTiling_eq_sum_cast hk

private lemma rec_k1_of_isSolution {z : ℕ → ℤ}
    (hz : (LinearRecurrence.toLinearRecurrence
      (LinearRecurrence.coupledRecCoeffs (by decide : 1 ≤ 1)
        (fun _ : Fin 1 ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) ℤ)))).IsSolution z)
    {n : ℕ} (hn : 2 ≤ n) :
    z n = 2 * z (n - 1) - z (n - 2) := by
  have h := (LinearRecurrence.isSolution_toLinearRecurrence_iff _ z).mp hz n hn
  rw [h, table_coef_row_1, Fin.sum_univ_two]
  simp
  ring

private lemma rec_k2_of_isSolution {z : ℕ → ℤ}
    (hz : (LinearRecurrence.toLinearRecurrence
      (LinearRecurrence.coupledRecCoeffs (by decide : 1 ≤ 2)
        (fun _ : Fin 2 ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) ℤ)))).IsSolution z)
    {n : ℕ} (hn : 4 ≤ n) :
    z n = 2 * z (n - 1) + z (n - 2) - 2 * z (n - 3) - z (n - 4) := by
  have h := (LinearRecurrence.isSolution_toLinearRecurrence_iff _ z).mp hz n hn
  rw [h, table_coef_row_2, Fin.sum_univ_four]
  simp
  ring

private lemma rec_k3_of_isSolution {z : ℕ → ℤ}
    (hz : (LinearRecurrence.toLinearRecurrence
      (LinearRecurrence.coupledRecCoeffs (by decide : 1 ≤ 3)
        (fun _ : Fin 3 ↦ (bwStepMatrix : Matrix (Fin 2) (Fin 2) ℤ)))).IsSolution z)
    {n : ℕ} (hn : 6 ≤ n) :
    z n = 2 * z (n - 1) + z (n - 2) - 3 * z (n - 4) - 2 * z (n - 5) - z (n - 6) := by
  have h := (LinearRecurrence.isSolution_toLinearRecurrence_iff _ z).mp hz n hn
  rw [h, table_coef_row_3, Fin.sum_univ_six]
  simp
  ring

/-- Explicit separated recurrence for `k = 1` (`2 ≤ n`):
`z_{n,1} = 2 z_{n-1,1} - z_{n-2,1}` for `a_{n,1}`, `b_{n,1}`, and `t_{n,1}`. -/
theorem bwTiling_rec_k1 :
    (∀ n : ℕ, 2 ≤ n →
      (bwTilingBlack n 1 : ℤ) =
        2 * (bwTilingBlack (n - 1) 1 : ℤ) - (bwTilingBlack (n - 2) 1 : ℤ)) ∧
    (∀ n : ℕ, 2 ≤ n →
      (bwTilingWhite n 1 : ℤ) =
        2 * (bwTilingWhite (n - 1) 1 : ℤ) - (bwTilingWhite (n - 2) 1 : ℤ)) ∧
    (∀ n : ℕ, 2 ≤ n →
      (bwTilingTotal n 1 : ℤ) =
        2 * (bwTilingTotal (n - 1) 1 : ℤ) - (bwTilingTotal (n - 2) 1 : ℤ)) := by
  have hsol := bwTiling_isSolution (by decide : 1 ≤ 1)
  exact ⟨fun _ hn ↦ rec_k1_of_isSolution hsol.1 hn,
    fun _ hn ↦ rec_k1_of_isSolution hsol.2.1 hn,
    fun _ hn ↦ rec_k1_of_isSolution hsol.2.2 hn⟩

/-- Explicit separated recurrence for `k = 2` (`4 ≤ n`):
`z_{n,2} = 2 z_{n-1,2} + z_{n-2,2} - 2 z_{n-3,2} - z_{n-4,2}` for `a_{n,2}`, `b_{n,2}`, and
`t_{n,2}`. -/
theorem bwTiling_rec_k2 :
    (∀ n : ℕ, 4 ≤ n →
      (bwTilingBlack n 2 : ℤ) =
        2 * (bwTilingBlack (n - 1) 2 : ℤ) + (bwTilingBlack (n - 2) 2 : ℤ) -
          2 * (bwTilingBlack (n - 3) 2 : ℤ) - (bwTilingBlack (n - 4) 2 : ℤ)) ∧
    (∀ n : ℕ, 4 ≤ n →
      (bwTilingWhite n 2 : ℤ) =
        2 * (bwTilingWhite (n - 1) 2 : ℤ) + (bwTilingWhite (n - 2) 2 : ℤ) -
          2 * (bwTilingWhite (n - 3) 2 : ℤ) - (bwTilingWhite (n - 4) 2 : ℤ)) ∧
    (∀ n : ℕ, 4 ≤ n →
      (bwTilingTotal n 2 : ℤ) =
        2 * (bwTilingTotal (n - 1) 2 : ℤ) + (bwTilingTotal (n - 2) 2 : ℤ) -
          2 * (bwTilingTotal (n - 3) 2 : ℤ) - (bwTilingTotal (n - 4) 2 : ℤ)) := by
  have hsol := bwTiling_isSolution (by decide : 1 ≤ 2)
  exact ⟨fun _ hn ↦ rec_k2_of_isSolution hsol.1 hn,
    fun _ hn ↦ rec_k2_of_isSolution hsol.2.1 hn,
    fun _ hn ↦ rec_k2_of_isSolution hsol.2.2 hn⟩

/-- Explicit separated recurrence for `k = 3` (`6 ≤ n`):
`z_{n,3} = 2 z_{n-1,3} + z_{n-2,3} - 3 z_{n-4,3} - 2 z_{n-5,3} - z_{n-6,3}` for `a_{n,3}`,
`b_{n,3}`, and `t_{n,3}`. -/
theorem bwTiling_rec_k3 :
    (∀ n : ℕ, 6 ≤ n →
      (bwTilingBlack n 3 : ℤ) =
        2 * (bwTilingBlack (n - 1) 3 : ℤ) + (bwTilingBlack (n - 2) 3 : ℤ) -
          3 * (bwTilingBlack (n - 4) 3 : ℤ) - 2 * (bwTilingBlack (n - 5) 3 : ℤ) -
          (bwTilingBlack (n - 6) 3 : ℤ)) ∧
    (∀ n : ℕ, 6 ≤ n →
      (bwTilingWhite n 3 : ℤ) =
        2 * (bwTilingWhite (n - 1) 3 : ℤ) + (bwTilingWhite (n - 2) 3 : ℤ) -
          3 * (bwTilingWhite (n - 4) 3 : ℤ) - 2 * (bwTilingWhite (n - 5) 3 : ℤ) -
          (bwTilingWhite (n - 6) 3 : ℤ)) ∧
    (∀ n : ℕ, 6 ≤ n →
      (bwTilingTotal n 3 : ℤ) =
        2 * (bwTilingTotal (n - 1) 3 : ℤ) + (bwTilingTotal (n - 2) 3 : ℤ) -
          3 * (bwTilingTotal (n - 4) 3 : ℤ) - 2 * (bwTilingTotal (n - 5) 3 : ℤ) -
          (bwTilingTotal (n - 6) 3 : ℤ)) := by
  have hsol := bwTiling_isSolution (by decide : 1 ≤ 3)
  exact ⟨fun _ hn ↦ rec_k3_of_isSolution hsol.1 hn,
    fun _ hn ↦ rec_k3_of_isSolution hsol.2.1 hn,
    fun _ hn ↦ rec_k3_of_isSolution hsol.2.2 hn⟩

end SeparatedRecurrence

/-! ### Self-Convolution Formula and OEIS Sequence Checks (Remark 2) -/

section ConvolutionAndOEIS

/-- Self-convolution identity for total black-and-white domino tilings:
`t_{n,k} = ∑ i ∈ Finset.range (n + 1), kFib k i * kFib k (n - i)` for all `n, k : ℕ`. -/
theorem bwTilingTotal_eq_sum_kFib (n k : ℕ) :
    bwTilingTotal n k = ∑ i ∈ Finset.range (n + 1), kFib k i * kFib k (n - i) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      rw [bwTilingTotal_eq_add, bwTilingBlack_eq_kFib, bwTilingWhite_eq_sum_min hm1]
      have hrec :
          (∑ j ∈ Finset.Icc 1 (min (m + 1) k),
              (bwTilingBlack (m + 1 - j) k + bwTilingWhite (m + 1 - j) k)) =
            ∑ j ∈ Finset.Icc 1 (min (m + 1) k),
              ∑ i ∈ Finset.range (m + 1 - j + 1),
                kFib k i * kFib k (m + 1 - j - i) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [← bwTilingTotal_eq_add]
        exact ih (m + 1 - j) (by omega)
      rw [hrec, Finset.sum_range_succ, Nat.sub_self, kFib_zero, mul_one, add_comm]
      congr 1
      have hinner (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
          kFib k i * kFib k (m + 1 - i) =
            ∑ j ∈ Finset.Icc 1 (min (m + 1) k),
              if j ≤ m + 1 - i then kFib k i * kFib k (m + 1 - j - i) else 0 := by
        have him : i < m + 1 := Finset.mem_range.mp hi
        rw [kFib_eq_sum_min k (by omega : 1 ≤ m + 1 - i)]
        have hIcc :
            Finset.Icc 1 (min (m + 1 - i) k) =
              (Finset.Icc 1 (min (m + 1) k)).filter (fun j ↦ j ≤ m + 1 - i) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_filter, le_min_iff]
          omega
        rw [hIcc, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · rw [Nat.sub_right_comm]
        · rfl
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjm : j ≤ m + 1 := le_trans (Finset.mem_Icc.mp hj).2 (min_le_left _ _)
      rw [← Finset.sum_filter]
      have hfilt :
          (Finset.range (m + 1)).filter (fun i ↦ j ≤ m + 1 - i) =
            Finset.range (m + 1 - j + 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt]

/-- Self-convolution identity for white-ending tilings:
`b_{n,k} = ∑ i ∈ Finset.range n, kFib k i * kFib k (n - i)` for all `n, k : ℕ`. -/
theorem bwTilingWhite_eq_sum_kFib (n k : ℕ) :
    bwTilingWhite n k = ∑ i ∈ Finset.range n, kFib k i * kFib k (n - i) := by
  have htot := bwTilingTotal_eq_sum_kFib n k
  rw [bwTilingTotal_eq_add, bwTilingBlack_eq_kFib, Finset.sum_range_succ, Nat.sub_self, kFib_zero,
    mul_one, add_comm] at htot
  exact Nat.add_right_cancel htot

/-- For `k = 0`, `b_{n,0} = 0` for all `n : ℕ` (OEIS A000004). -/
theorem bwTilingWhite_zero_right (n : ℕ) : bwTilingWhite n 0 = 0 := by
  cases n with
  | zero => simp
  | succ m => simp [bwTilingWhite_eq_sum_min (Nat.succ_pos m)]

/-- For `k = 0`, `t_{n,0} = 1` at `n = 0` and `0` for `n ≥ 1` (OEIS A000007). -/
theorem bwTilingTotal_zero_right (n : ℕ) :
    bwTilingTotal n 0 = if n = 0 then 1 else 0 := by
  rw [bwTilingTotal_eq_add, bwTilingBlack_eq_kFib, kFib_zero_eq, bwTilingWhite_zero_right, add_zero]

/-- For `k = 2`, `b_{n,2} = ∑ i ∈ Finset.range n, Nat.fib (i + 1) * Nat.fib (n - i + 1)`
(OEIS A023610). -/
theorem bwTilingWhite_two_eq_fib_conv (n : ℕ) :
    bwTilingWhite n 2 =
      ∑ i ∈ Finset.range n, Nat.fib (i + 1) * Nat.fib (n - i + 1) := by
  rw [bwTilingWhite_eq_sum_kFib]
  simp [kFib_two_eq_fib]

/-- For `k = 2`, `t_{n,2} = ∑ i ∈ Finset.range (n + 1), Nat.fib (i + 1) * Nat.fib (n - i + 1)`
(shifted OEIS A001629). -/
theorem bwTilingTotal_two_eq_fib_conv (n : ℕ) :
    bwTilingTotal n 2 =
      ∑ i ∈ Finset.range (n + 1), Nat.fib (i + 1) * Nat.fib (n - i + 1) := by
  rw [bwTilingTotal_eq_sum_kFib]
  simp [kFib_two_eq_fib]

private lemma kFib_three_vals :
    kFib 3 0 = 1 ∧ kFib 3 1 = 1 ∧ kFib 3 2 = 2 ∧ kFib 3 3 = 4 ∧
      kFib 3 4 = 7 ∧ kFib 3 5 = 13 ∧ kFib 3 6 = 24 := by
  have h0 : kFib 3 0 = 1 := kFib_zero 3
  have h1 : kFib 3 1 = 1 := by
    rw [kFib_eq_sum_min 3 (by decide)]
    simp [h0]
  have h2 : kFib 3 2 = 2 := by
    rw [kFib_eq_sum_min 3 (by decide), show min 2 3 = 2 by decide,
      show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp [h0, h1]
  have h3 : kFib 3 3 = 4 := by
    rw [kFib_eq_sum 3 (by decide) (by decide),
      show (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} by decide]
    simp [h0, h1, h2]
  have h4 : kFib 3 4 = 7 := by
    rw [kFib_eq_sum 3 (by decide) (by decide),
      show (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} by decide]
    simp [h1, h2, h3]
  have h5 : kFib 3 5 = 13 := by
    rw [kFib_eq_sum 3 (by decide) (by decide),
      show (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} by decide]
    simp [h2, h3, h4]
  have h6 : kFib 3 6 = 24 := by
    rw [kFib_eq_sum 3 (by decide) (by decide),
      show (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} by decide]
    simp [h3, h4, h5]
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

private lemma kFib_four_vals :
    kFib 4 0 = 1 ∧ kFib 4 1 = 1 ∧ kFib 4 2 = 2 ∧ kFib 4 3 = 4 ∧
      kFib 4 4 = 8 ∧ kFib 4 5 = 15 ∧ kFib 4 6 = 29 := by
  have h0 : kFib 4 0 = 1 := kFib_zero 4
  have h1 : kFib 4 1 = 1 := by
    rw [kFib_eq_sum_min 4 (by decide)]
    simp [h0]
  have h2 : kFib 4 2 = 2 := by
    rw [kFib_eq_sum_min 4 (by decide), show min 2 4 = 2 by decide,
      show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp [h0, h1]
  have h3 : kFib 4 3 = 4 := by
    rw [kFib_eq_sum_min 4 (by decide), show min 3 4 = 3 by decide,
      show (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} by decide]
    simp [h0, h1, h2]
  have h4 : kFib 4 4 = 8 := by
    rw [kFib_eq_sum 4 (by decide) (by decide),
      show (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} by decide]
    simp [h0, h1, h2, h3]
  have h5 : kFib 4 5 = 15 := by
    rw [kFib_eq_sum 4 (by decide) (by decide),
      show (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} by decide]
    simp [h1, h2, h3, h4]
  have h6 : kFib 4 6 = 29 := by
    rw [kFib_eq_sum 4 (by decide) (by decide),
      show (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} by decide]
    simp [h2, h3, h4, h5]
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

/-- Small-value verification for `t_{n,0}` (`n = 0..5`, OEIS A000007). -/
theorem bwTilingTotal_zero_vals :
    (bwTilingTotal 0 0, bwTilingTotal 1 0, bwTilingTotal 2 0,
      bwTilingTotal 3 0, bwTilingTotal 4 0, bwTilingTotal 5 0) =
      (1, 0, 0, 0, 0, 0) := by
  simp [bwTilingTotal_zero_right]

/-- Small-value verification for `t_{n,1}` (`n = 0..5`, OEIS A000027). -/
theorem bwTilingTotal_one_vals :
    (bwTilingTotal 0 1, bwTilingTotal 1 1, bwTilingTotal 2 1,
      bwTilingTotal 3 1, bwTilingTotal 4 1, bwTilingTotal 5 1) =
      (1, 2, 3, 4, 5, 6) := by
  simp [bwTilingTotal_one_right]

/-- Small-value verification for `b_{n,2}` (`n = 0..5`, OEIS A023610). -/
theorem bwTilingWhite_two_vals :
    (bwTilingWhite 0 2, bwTilingWhite 1 2, bwTilingWhite 2 2,
      bwTilingWhite 3 2, bwTilingWhite 4 2, bwTilingWhite 5 2) =
      (0, 1, 3, 7, 15, 30) := by
  simp [bwTilingWhite_two_eq_fib_conv, Finset.sum_range_succ, Nat.fib_add_two]

/-- Small-value verification for `t_{n,2}` (`n = 0..5`, shifted OEIS A001629). -/
theorem bwTilingTotal_two_vals :
    (bwTilingTotal 0 2, bwTilingTotal 1 2, bwTilingTotal 2 2,
      bwTilingTotal 3 2, bwTilingTotal 4 2, bwTilingTotal 5 2) =
      (1, 2, 5, 10, 20, 38) := by
  simp [bwTilingTotal_two_eq_fib_conv, Finset.sum_range_succ, Nat.fib_add_two]

/-- Small-value verification for `a_{n,3}` (`n = 0..6`, Tribonacci OEIS A000073). -/
theorem bwTilingBlack_three_vals :
    (bwTilingBlack 0 3, bwTilingBlack 1 3, bwTilingBlack 2 3,
      bwTilingBlack 3 3, bwTilingBlack 4 3, bwTilingBlack 5 3, bwTilingBlack 6 3) =
      (1, 1, 2, 4, 7, 13, 24) := by
  rcases kFib_three_vals with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  simp [bwTilingBlack_eq_kFib, h0, h1, h2, h3, h4, h5, h6]

/-- Small-value verification for `b_{n,3}` (`n = 0..6`). -/
theorem bwTilingWhite_three_vals :
    (bwTilingWhite 0 3, bwTilingWhite 1 3, bwTilingWhite 2 3,
      bwTilingWhite 3 3, bwTilingWhite 4 3, bwTilingWhite 5 3, bwTilingWhite 6 3) =
      (0, 1, 3, 8, 19, 43, 94) := by
  rcases kFib_three_vals with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  simp [bwTilingWhite_eq_sum_kFib, Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6]

/-- Small-value verification for `t_{n,3}` (`n = 0..6`, OEIS A073778). -/
theorem bwTilingTotal_three_vals :
    (bwTilingTotal 0 3, bwTilingTotal 1 3, bwTilingTotal 2 3,
      bwTilingTotal 3 3, bwTilingTotal 4 3, bwTilingTotal 5 3, bwTilingTotal 6 3) =
      (1, 2, 5, 12, 26, 56, 118) := by
  rcases kFib_three_vals with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  simp [bwTilingTotal_eq_sum_kFib, Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6]

/-- Small-value verification for `a_{n,4}` (`n = 0..6`, Tetranacci OEIS A000078). -/
theorem bwTilingBlack_four_vals :
    (bwTilingBlack 0 4, bwTilingBlack 1 4, bwTilingBlack 2 4,
      bwTilingBlack 3 4, bwTilingBlack 4 4, bwTilingBlack 5 4, bwTilingBlack 6 4) =
      (1, 1, 2, 4, 8, 15, 29) := by
  rcases kFib_four_vals with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  simp [bwTilingBlack_eq_kFib, h0, h1, h2, h3, h4, h5, h6]

/-- Small-value verification for `b_{n,4}` (`n = 0..6`). -/
theorem bwTilingWhite_four_vals :
    (bwTilingWhite 0 4, bwTilingWhite 1 4, bwTilingWhite 2 4,
      bwTilingWhite 3 4, bwTilingWhite 4 4, bwTilingWhite 5 4, bwTilingWhite 6 4) =
      (0, 1, 3, 8, 20, 47, 107) := by
  rcases kFib_four_vals with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  simp [bwTilingWhite_eq_sum_kFib, Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6]

/-- Small-value verification for `t_{n,4}` (`n = 0..6`, OEIS A118898). -/
theorem bwTilingTotal_four_vals :
    (bwTilingTotal 0 4, bwTilingTotal 1 4, bwTilingTotal 2 4,
      bwTilingTotal 3 4, bwTilingTotal 4 4, bwTilingTotal 5 4, bwTilingTotal 6 4) =
      (1, 2, 5, 12, 28, 62, 136) := by
  rcases kFib_four_vals with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  simp [bwTilingTotal_eq_sum_kFib, Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6]

/-- At `n = 6`, the `k = 2` sequence `t_{n,2}` does not satisfy the `k = 3` order-`6` recurrence
(`71 ≠ 76`), whereas `t_{n,2}` satisfies `Finpartition.bwTiling_rec_k2`. -/
theorem bwTilingTotal_six_two_ne_k3_rec :
    (bwTilingTotal 6 2 : ℤ) ≠
      2 * (bwTilingTotal 5 2 : ℤ) + (bwTilingTotal 4 2 : ℤ) -
        3 * (bwTilingTotal 2 2 : ℤ) - 2 * (bwTilingTotal 1 2 : ℤ) -
        (bwTilingTotal 0 2 : ℤ) := by
  have h6 : bwTilingTotal 6 2 = 71 := by
    simp [bwTilingTotal_two_eq_fib_conv, Finset.sum_range_succ, Nat.fib_add_two]
  have hvals := bwTilingTotal_two_vals
  simp only [Prod.mk.injEq] at hvals
  rcases hvals with ⟨h0, h1, h2, _, h4, h5⟩
  omega

/-- At `n = 6`, the `k = 3` sequence `t_{n,3}` does not satisfy the `k = 2` recurrence
(`118 ≠ 109`), whereas `t_{n,3}` satisfies `Finpartition.bwTiling_rec_k3`. -/
theorem bwTilingTotal_six_three_ne_k2_rec :
    (bwTilingTotal 6 3 : ℤ) ≠
      2 * (bwTilingTotal 5 3 : ℤ) + (bwTilingTotal 4 3 : ℤ) -
        2 * (bwTilingTotal 3 3 : ℤ) - (bwTilingTotal 2 3 : ℤ) := by
  have hvals := bwTilingTotal_three_vals
  simp only [Prod.mk.injEq] at hvals
  rcases hvals with ⟨_, _, h2, h3, h4, h5, h6⟩
  omega

end ConvolutionAndOEIS

end Finpartition

end Papers.arxiv_2408_12196
