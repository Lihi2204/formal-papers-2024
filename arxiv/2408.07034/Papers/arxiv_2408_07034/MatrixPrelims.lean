module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Keqin Liu, Zhi-Wei Sun, and Li-Yuan Wang, "On a determinant involving linear combinations of
Legendre symbols", arXiv:2408.07034, https://arxiv.org/abs/2408.07034. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Adjugate

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import PaperLib.LinearAlgebra.Determinant.Cauchy
import PaperLib.LinearAlgebra.Determinant.Pfaffian

/-!
# Matrix Determinant Preliminaries for Legendre Symbol Determinants

This module establishes the general commutative-ring and field matrix-determinant identities
underlying the evaluation of determinants involving linear and quadratic combinations of Legendre
symbols in `arXiv:2408.07034`:

1. **Row-zero, column-zero, and cofactor adjugate formulas**: determinants of row-zero updates,
   column-zero updates, and principal `Fin.succ` submatrices expressed as bilinear forms in
   `Matrix.adjugate`, together with the constant-shift determinant reduction
   `det_const_add_eq_det_add_mul`.
2. **Characteristic-free quadratic border reductions**: exact determinant reductions over arbitrary
   commutative rings (without division) for matrices whose initial row and column are scalar
   multiples of a vector `v` with `v 0 = 0`, including `det_add_legendreLinear_zero`,
   `det_border_zero_vecMulVec`, and `det_add_legendreQuad_eq`.
3. **Vsemirnov's Cauchy-sum ratio determinant and bordered specializations**: the cleared
   commutative-ring polynomial identity `det_cauchySumRatio_cleared`, its field division form
   `det_cauchySumRatio`, the symmetric specialization `det_cauchySumRatio_self`, the even-order
   `(1, 0)`- and `0`-bordered specializations `det_borderedOneZero_cauchySumRatio` and
   `det_borderedZero_cauchySumRatio`, and the odd-order bordered skew-ratio identities
   `det_borderedSkewRatio` and `det_borderedRowZeroSkewRatio`.

## Main declarations

* `Papers.arxiv_2408_07034.det_updateRow_zero_eq_dotProduct_adjugate`,
  `Papers.arxiv_2408_07034.det_updateCol_zero_eq_dotProduct_adjugate`,
  `Papers.arxiv_2408_07034.det_submatrix_succ_eq_adjugate_zero_zero`,
  `Papers.arxiv_2408_07034.det_const_add_eq_det_add_mul`
* `Papers.arxiv_2408_07034.det_add_legendreLinear_zero`,
  `Papers.arxiv_2408_07034.det_border_zero_vecMulVec`,
  `Papers.arxiv_2408_07034.det_add_legendreQuad_eq`
* `Papers.arxiv_2408_07034.det_cauchySumRatio_cleared`,
  `Papers.arxiv_2408_07034.det_cauchySumRatio`,
  `Papers.arxiv_2408_07034.det_cauchySumRatio_self`,
  `Papers.arxiv_2408_07034.det_borderedOneZero_cauchySumRatio`,
  `Papers.arxiv_2408_07034.det_borderedZero_cauchySumRatio`,
  `Papers.arxiv_2408_07034.det_borderedSkewRatio`,
  `Papers.arxiv_2408_07034.det_borderedRowZeroSkewRatio`

## Source correspondence

* `\label{Lem2.1}` (`\label{ab}`): `det_const_add_eq_det_add_mul`
* `\label{mdl}` (and Section 5 cofactor-adjugate identities):
  `det_updateRow_zero_eq_dotProduct_adjugate`, `det_updateCol_zero_eq_dotProduct_adjugate`,
  `det_submatrix_succ_eq_adjugate_zero_zero`
* Section 2 algebraic reductions (`\label{linear}`, `\label{-w}`, `\label{no-w}`):
  `det_add_legendreLinear_zero`, `det_border_zero_vecMulVec`, `det_add_legendreQuad_eq`
* `\label{uv}` and Section 5 / Section 3 specializations (`\label{I+J}`, `\label{Mp}`,
  `\label{evil}`): `det_cauchySumRatio_cleared`, `det_cauchySumRatio`, `det_cauchySumRatio_self`,
  `det_borderedOneZero_cauchySumRatio`, `det_borderedZero_cauchySumRatio`, `det_borderedSkewRatio`,
  `det_borderedRowZeroSkewRatio`
-/

public section

namespace Papers.arxiv_2408_07034

open Matrix

/-! ### 1. Row-Zero / Column-Zero Replacement, `(0, 0)`-Cofactor, and Constant-Shift Determinant -/

private def rowZeroSub (m : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then -1 else 0

private lemma det_rowZeroSub (m : ℕ) (R : Type*) [CommRing R] :
    (rowZeroSub m R).det = 1 := by
  have htri : (rowZeroSub m R).IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
    simp [rowZeroSub, hne, hj0]
  rw [det_of_isLowerTriangular _ htri]
  simp [rowZeroSub]

private lemma rowZeroSub_mul_zero {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (j : Fin (m + 1)) :
    (rowZeroSub m R * M) 0 j = M 0 j := by
  change ∑ k : Fin (m + 1), rowZeroSub m R 0 k * M k j = M 0 j
  rw [Finset.sum_eq_single 0]
  · simp [rowZeroSub]
  · intro k _ hk
    simp [rowZeroSub, hk, hk.symm]
  · simp

private lemma rowZeroSub_mul_succ {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (r : Fin m) (j : Fin (m + 1)) :
    (rowZeroSub m R * M) r.succ j = M r.succ j - M 0 j := by
  change ∑ k : Fin (m + 1), rowZeroSub m R r.succ k * M k j = M r.succ j - M 0 j
  rw [Fin.sum_univ_succ,
    Finset.sum_eq_single r (fun k _ hk ↦ by simp [rowZeroSub, Fin.succ_ne_zero, hk.symm])
      (by simp)]
  simp only [rowZeroSub, of_apply, Fin.succ_ne_zero, ↓reduceIte, neg_mul, one_mul]
  ring

private lemma mul_rowZeroSub_transpose_zero {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i : Fin (m + 1)) :
    (M * (rowZeroSub m R)ᵀ) i 0 = M i 0 := by
  change ∑ k : Fin (m + 1), M i k * (rowZeroSub m R)ᵀ k 0 = M i 0
  rw [Finset.sum_eq_single 0]
  · simp [rowZeroSub]
  · intro k _ hk
    simp [rowZeroSub, hk, hk.symm]
  · simp

private lemma mul_rowZeroSub_transpose_succ {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i : Fin (m + 1)) (c : Fin m) :
    (M * (rowZeroSub m R)ᵀ) i c.succ = M i c.succ - M i 0 := by
  change ∑ k : Fin (m + 1), M i k * (rowZeroSub m R)ᵀ k c.succ = M i c.succ - M i 0
  rw [Fin.sum_univ_succ,
    Finset.sum_eq_single c
      (fun k _ hk ↦ by simp [rowZeroSub, Fin.succ_ne_zero, hk.symm]) (by simp)]
  simp only [transpose_apply, rowZeroSub, of_apply, Fin.succ_ne_zero, ↓reduceIte, mul_neg,
    mul_one]
  ring

private lemma det_rowZeroSub_conj {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    (rowZeroSub m R * M * (rowZeroSub m R)ᵀ).det = M.det := by
  rw [det_mul, det_mul, det_transpose, det_rowZeroSub]
  ring

/-- Over any commutative ring `R`, replacing row `0` of an `(n + 1) × (n + 1)` matrix `H` by `v`
evaluates to the dot product `v ⬝ᵥ (H.adjugate *ᵥ Pi.single 0 1)`. -/
theorem det_updateRow_zero_eq_dotProduct_adjugate {n : ℕ} {R : Type*} [CommRing R]
    (H : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (v : Fin (n + 1) → R) :
    (H.updateRow 0 v).det = v ⬝ᵥ (H.adjugate *ᵥ Pi.single 0 1) := by
  have hupd : H.updateRow 0 v = H + vecMulVec (Pi.single 0 1) (v - H 0) := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      change v j = H 0 j + (Pi.single 0 (1 : R) : Fin (n + 1) → R) 0 * (v j - H 0 j)
      have h1 : (Pi.single 0 (1 : R) : Fin (n + 1) → R) 0 = 1 :=
        Pi.single_eq_same (M := fun _ : Fin (n + 1) ↦ R) 0 1
      rw [h1, one_mul]
      ring
    | succ r =>
      simp [vecMulVec_apply, Fin.succ_ne_zero]
  have hrow0 : H 0 ⬝ᵥ (H.adjugate *ᵥ Pi.single 0 1) = H.det := by
    have hmul := congrFun (congrFun (mul_adjugate H) 0) 0
    change ∑ j : Fin (n + 1), H 0 j * H.adjugate j 0 = H.det * (1 : Matrix _ _ R) 0 0 at hmul
    simp only [one_apply_eq, mul_one] at hmul
    rw [← hmul, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · simp
  rw [hupd, det_add_vecMulVec_adjugate, sub_dotProduct, hrow0]
  ring

/-- Over any commutative ring `R`, replacing column `0` of an `(n + 1) × (n + 1)` matrix `H` by `u`
evaluates to `Pi.single 0 1 ⬝ᵥ (H.adjugate *ᵥ u)`. -/
theorem det_updateCol_zero_eq_dotProduct_adjugate {n : ℕ} {R : Type*} [CommRing R]
    (H : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (u : Fin (n + 1) → R) :
    (H.updateCol 0 u).det = Pi.single 0 1 ⬝ᵥ (H.adjugate *ᵥ u) := by
  have hT : (H.updateCol 0 u)ᵀ = Hᵀ.updateRow 0 u := by
    ext i j
    by_cases hi : i = 0
    · subst hi; simp [updateCol_self]
    · simp [hi]
  rw [← det_transpose, hT, det_updateRow_zero_eq_dotProduct_adjugate]
  have hL : u ⬝ᵥ (Hᵀ.adjugate *ᵥ Pi.single 0 1) = ∑ i : Fin (n + 1), u i * Hᵀ.adjugate i 0 := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mulVec, dotProduct, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · simp
  have hR : Pi.single 0 (1 : R) ⬝ᵥ (H.adjugate *ᵥ u) = ∑ j : Fin (n + 1), H.adjugate 0 j * u j := by
    rw [dotProduct, Finset.sum_eq_single 0]
    · simp [mulVec, dotProduct]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · simp
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← adjugate_transpose H, transpose_apply, mul_comm]

/-- Over any commutative ring `R`, the determinant of the `(n × n)` principal submatrix obtained by
deleting row `0` and column `0` of `H` equals the `(0, 0)`-entry of `H.adjugate`, written as
`Pi.single 0 1 ⬝ᵥ (H.adjugate *ᵥ Pi.single 0 1)`. -/
theorem det_submatrix_succ_eq_adjugate_zero_zero {n : ℕ} {R : Type*} [CommRing R]
    (H : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (H.submatrix Fin.succ Fin.succ).det = Pi.single 0 (1 : R) ⬝ᵥ (H.adjugate *ᵥ Pi.single 0 1) := by
  rw [← det_updateRow_zero_eq_dotProduct_adjugate, det_succ_row_zero, Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, updateRow_self, Pi.single_eq_same, mul_one, one_mul,
      Fin.succAbove_zero]
    have hsub : H.submatrix Fin.succ Fin.succ =
        (H.updateRow 0 (Pi.single 0 1)).submatrix Fin.succ Fin.succ := by
      ext r c
      change H r.succ c.succ = H.updateRow 0 (Pi.single 0 1) r.succ c.succ
      rw [updateRow_ne (Fin.succ_ne_zero r)]
    rw [hsub]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- Over any commutative ring `R`, adding a constant `x` to every entry of an `(m + 1) × (m + 1)`
matrix `A` shifts `A.det` by `x` times the determinant of the `m × m` corner-differenced matrix
`A i.succ j.succ - A i.succ 0 - A 0 j.succ + A 0 0`. -/
theorem det_const_add_eq_det_add_mul {m : ℕ} {R : Type*} [CommRing R] (x : R)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    (Matrix.of fun i j ↦ x + A i j).det =
      A.det +
        x * (Matrix.of fun i j : Fin m ↦
          A i.succ j.succ - A i.succ 0 - A 0 j.succ + A 0 0).det := by
  let A' : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun i j ↦ x + A i j
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) R := rowZeroSub m R * A * (rowZeroSub m R)ᵀ
  let B' : Matrix (Fin (m + 1)) (Fin (m + 1)) R := rowZeroSub m R * A' * (rowZeroSub m R)ᵀ
  have hB' : B' = B + vecMulVec (Pi.single 0 x) (Pi.single 0 1) := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · change (rowZeroSub m R * A' * (rowZeroSub m R)ᵀ) 0 0 =
          (rowZeroSub m R * A * (rowZeroSub m R)ᵀ) 0 0 +
            vecMulVec (Pi.single 0 x) (Pi.single 0 1) 0 0
      simp [mul_rowZeroSub_transpose_zero, rowZeroSub_mul_zero, A', vecMulVec_apply]
      ring
    · rename_i c
      change (rowZeroSub m R * A' * (rowZeroSub m R)ᵀ) 0 c.succ =
          (rowZeroSub m R * A * (rowZeroSub m R)ᵀ) 0 c.succ +
            vecMulVec (Pi.single 0 x) (Pi.single 0 1) 0 c.succ
      simp [mul_rowZeroSub_transpose_succ, rowZeroSub_mul_zero, A', vecMulVec_apply,
        Fin.succ_ne_zero]
    · rename_i r
      change (rowZeroSub m R * A' * (rowZeroSub m R)ᵀ) r.succ 0 =
          (rowZeroSub m R * A * (rowZeroSub m R)ᵀ) r.succ 0 +
            vecMulVec (Pi.single 0 x) (Pi.single 0 1) r.succ 0
      simp [mul_rowZeroSub_transpose_zero, rowZeroSub_mul_succ, A', vecMulVec_apply,
        Fin.succ_ne_zero]
    · rename_i r c
      change (rowZeroSub m R * A' * (rowZeroSub m R)ᵀ) r.succ c.succ =
          (rowZeroSub m R * A * (rowZeroSub m R)ᵀ) r.succ c.succ +
            vecMulVec (Pi.single 0 x) (Pi.single 0 1) r.succ c.succ
      simp [mul_rowZeroSub_transpose_succ, rowZeroSub_mul_succ, A', vecMulVec_apply,
        Fin.succ_ne_zero]
  have hsub : B.submatrix Fin.succ Fin.succ =
      Matrix.of fun i j : Fin m ↦ A i.succ j.succ - A i.succ 0 - A 0 j.succ + A 0 0 := by
    ext i j
    simp only [B, submatrix_apply, mul_rowZeroSub_transpose_succ, rowZeroSub_mul_succ, of_apply]
    ring
  have hsingle : (Pi.single 0 x : Fin (m + 1) → R) = x • Pi.single 0 1 := by
    ext i
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]
  calc
    A'.det = B'.det := (det_rowZeroSub_conj A').symm
    _ = B.det + Pi.single 0 (1 : R) ⬝ᵥ (B.adjugate *ᵥ Pi.single 0 x) := by
      rw [hB', det_add_vecMulVec_adjugate]
    _ = A.det + x * (Pi.single 0 (1 : R) ⬝ᵥ (B.adjugate *ᵥ Pi.single 0 1)) := by
      rw [det_rowZeroSub_conj A, hsingle, mulVec_smul, dotProduct_smul, smul_eq_mul]
    _ = A.det +
        x * (Matrix.of fun i j : Fin m ↦
          A i.succ j.succ - A i.succ 0 - A 0 j.succ + A 0 0).det := by
      rw [← det_submatrix_succ_eq_adjugate_zero_zero, hsub]

/-! ### 2. Characteristic-Free Border and Quadratic Reductions -/

/-- Over any commutative ring `R`, if `ε ^ 2 = 1`, `v 0 = 0`, column `0` of `M₀` is `v`, and row
`0` of `M₀` is `ε • v`, then adding `v i * y + v j * z + (v i * v j) * w` to `M₀ i j` scales
`M₀.det` by `(1 + y) * (1 + ε * z)` (independent of `w`). -/
theorem det_add_legendreLinear_zero {m : ℕ} {R : Type*} [CommRing R]
    {M₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) R} {v : Fin (m + 1) → R} {ε : R}
    (hε : ε ^ 2 = 1) (hv0 : v 0 = 0) (hcol : ∀ i, M₀ i 0 = v i) (hrow : ∀ j, M₀ 0 j = ε * v j)
    (y z w : R) :
    (Matrix.of fun i j ↦ M₀ i j + v i * y + v j * z + (v i * v j) * w).det =
      (1 + y) * (1 + ε * z) * M₀.det := by
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i k ↦
      if i = 0 then (if k = 0 then 1 + ε * z else 0)
      else if i = k then 1 else if k = 0 then ε * (z + v i * w) else 0
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun k j ↦
      if j = 0 then (if k = 0 then 1 + y else 0)
      else if k = j then 1 else if k = 0 then y else 0
  have hP_tri : P.IsLowerTriangular := by
    intro i k hik
    have hne : i ≠ k := ne_of_lt hik
    have hk0 : k ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hik)
    by_cases hi0 : i = 0 <;> simp [P, hi0, hne, hk0]
  have hQ_tri : Q.IsUpperTriangular := by
    intro k j hjk
    have hne : k ≠ j := ne_of_gt hjk
    have hk0 : k ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hjk)
    by_cases hj0 : j = 0 <;> simp [Q, hj0, hne, hk0]
  have hP_det : P.det = 1 + ε * z := by
    rw [det_of_isLowerTriangular _ hP_tri, Fin.prod_univ_succ]
    simp [P, Fin.succ_ne_zero]
  have hQ_det : Q.det = 1 + y := by
    rw [det_of_isUpperTriangular hQ_tri, Fin.prod_univ_succ]
    simp [Q, Fin.succ_ne_zero]
  have hPM_zero (k : Fin (m + 1)) : (P * M₀) 0 k = (1 + ε * z) * (ε * v k) := by
    change ∑ l : Fin (m + 1), P 0 l * M₀ l k = (1 + ε * z) * (ε * v k)
    rw [Finset.sum_eq_single 0]
    · simp [P, hrow]
    · intro l _ hl
      simp [P, hl]
    · simp
  have hPM_succ (r : Fin m) (k : Fin (m + 1)) :
      (P * M₀) r.succ k = M₀ r.succ k + (z + v r.succ * w) * v k := by
    change ∑ l : Fin (m + 1), P r.succ l * M₀ l k = M₀ r.succ k + (z + v r.succ * w) * v k
    rw [Fin.sum_univ_succ,
      Finset.sum_eq_single r (fun l _ hl ↦ by simp [P, Fin.succ_ne_zero, hl.symm]) (by simp)]
    simp only [P, of_apply, Fin.succ_ne_zero, ↓reduceIte, hrow, one_mul]
    calc
      ε * (z + v r.succ * w) * (ε * v k) + M₀ r.succ k
          = ε ^ 2 * (z + v r.succ * w) * v k + M₀ r.succ k := by ring
      _ = M₀ r.succ k + (z + v r.succ * w) * v k := by rw [hε]; ring
  have hPMQ : P * M₀ * Q = Matrix.of fun i j ↦ M₀ i j + v i * y + v j * z + (v i * v j) * w := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · change ∑ k : Fin (m + 1), (P * M₀) 0 k * Q k 0 = _
      rw [Finset.sum_eq_single 0]
      · simp [Q, hPM_zero, hv0, hcol 0]
      · intro k _ hk; simp [Q, hk]
      · simp
    · rename_i c
      change ∑ k : Fin (m + 1), (P * M₀) 0 k * Q k c.succ = _
      rw [Fin.sum_univ_succ,
        Finset.sum_eq_single c (fun k _ hk ↦ by simp [Q, Fin.succ_ne_zero, hk]) (by simp)]
      simp only [Q, of_apply, (Fin.succ_ne_zero c).symm, Fin.succ_ne_zero, ↓reduceIte, hPM_zero,
        hv0, mul_zero, zero_mul, zero_add, mul_one]
      calc
        (1 + ε * z) * (ε * v c.succ) = ε * v c.succ + ε ^ 2 * v c.succ * z := by ring
        _ = ε * v c.succ + v c.succ * z := by rw [hε]; ring
        _ = M₀ 0 c.succ + v 0 * y + v c.succ * z + v 0 * v c.succ * w := by
          rw [hrow, hv0]; ring
      rw [hv0]
      ring
    · rename_i r
      change ∑ k : Fin (m + 1), (P * M₀) r.succ k * Q k 0 = _
      rw [Finset.sum_eq_single 0]
      · simp only [Q, of_apply, ↓reduceIte, hPM_succ, hv0, mul_zero, add_zero, zero_mul, hcol]
        ring
      · intro k _ hk; simp [Q, hk]
      · simp
    · rename_i r c
      change ∑ k : Fin (m + 1), (P * M₀) r.succ k * Q k c.succ = _
      rw [Fin.sum_univ_succ,
        Finset.sum_eq_single c (fun k _ hk ↦ by simp [Q, Fin.succ_ne_zero, hk]) (by simp)]
      simp only [Q, of_apply, (Fin.succ_ne_zero c).symm, Fin.succ_ne_zero, ↓reduceIte, hPM_succ,
        hv0, mul_zero, mul_one, hcol]
      ring
  rw [← hPMQ, det_mul, det_mul, hP_det, hQ_det]
  ring

private def finOneSumEquiv (m : ℕ) : Fin 1 ⊕ Fin m ≃ Fin (m + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := by
    rcases x with i | r
    · fin_cases i; rfl
    · rfl
  right_inv i := by
    cases i using Fin.cases <;> rfl

/-- Over any commutative ring `R`, bordering an `m × m` matrix `B₀` by `(0, v)` along row `0` and
column `0` has determinant `-(v ⬝ᵥ (B₀.adjugate *ᵥ v))`. -/
theorem det_border_zero_vecMulVec {m : ℕ} {R : Type*} [CommRing R]
    (v : Fin m → R) (B₀ : Matrix (Fin m) (Fin m) R) :
    (Matrix.of fun i j : Fin (m + 1) ↦
      Fin.cases (Fin.cases (0 : R) v j) (fun r ↦ Fin.cases (v r) (fun c ↦ B₀ r c) j) i).det =
      -(v ⬝ᵥ (B₀.adjugate *ᵥ v)) := by
  let e := finOneSumEquiv m
  let F : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) R :=
    fromBlocks (0 : Matrix (Fin 1) (Fin 1) R) (vecMulVec (fun _ ↦ 1) v)
      (vecMulVec v (fun _ ↦ 1)) B₀
  have hre : reindex e e F = Matrix.of fun i j : Fin (m + 1) ↦
      Fin.cases (Fin.cases (0 : R) v j) (fun r ↦ Fin.cases (v r) (fun c ↦ B₀ r c) j) i := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [e, finOneSumEquiv, F, vecMulVec_apply]
  have hadj1 : (0 : Matrix (Fin 1) (Fin 1) R).adjugate = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [adjugate_fin_one]
  have hdot1 :
      ((fun _ : Fin 1 ↦ (1 : R)) ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) R) *ᵥ fun _ ↦ 1)) = 1 := by
    simp [dotProduct, mulVec]
  rw [← hre, det_reindex_self, det_fromBlocks_vecMulVec, det_fin_one, hadj1, hdot1]
  change (0 : R) * B₀.det - 1 * (v ⬝ᵥ (B₀.adjugate *ᵥ v)) = -(v ⬝ᵥ (B₀.adjugate *ᵥ v))
  ring

/-- Over any commutative ring `R`, if `v 0 = 0` and both row `0` and column `0` of `M₀` equal `v`,
then the determinant of `x + M₀ i j + v i * y + v j * z + (v i * v j) * w` reduces to
`((y + 1) * (z + 1) - w * x) * M₀.det + x * det [M₀ i.succ j.succ - v i.succ - v j.succ]`. -/
theorem det_add_legendreQuad_eq {m : ℕ} {R : Type*} [CommRing R]
    {M₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) R} {v : Fin (m + 1) → R}
    (hv0 : v 0 = 0) (hcol : ∀ i, M₀ i 0 = v i) (hrow : ∀ j, M₀ 0 j = v j) (x y z w : R) :
    (Matrix.of fun i j ↦ x + M₀ i j + v i * y + v j * z + (v i * v j) * w).det =
      ((y + 1) * (z + 1) - w * x) * M₀.det +
        x * (Matrix.of fun i j : Fin m ↦ M₀ i.succ j.succ - v i.succ - v j.succ).det := by
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i j ↦ M₀ i j + v i * y + v j * z + (v i * v j) * w
  have hLHS : (Matrix.of fun i j ↦ x + M₀ i j + v i * y + v j * z + (v i * v j) * w) =
      Matrix.of fun i j ↦ x + A i j := by
    ext i j
    simp only [A, of_apply]
    ring
  have hAdet : A.det = (1 + y) * (1 + z) * M₀.det := by
    simpa only [one_mul] using
      det_add_legendreLinear_zero (ε := (1 : R)) (by ring) hv0 hcol
        (fun j ↦ by simp [hrow j]) y z w
  let v' : Fin m → R := fun r ↦ v r.succ
  let C₀ : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun i j : Fin m ↦ M₀ i.succ j.succ - v i.succ - v j.succ
  have hcorner :
      (Matrix.of fun i j : Fin m ↦ A i.succ j.succ - A i.succ 0 - A 0 j.succ + A 0 0) =
        C₀ + vecMulVec (fun r ↦ w * v' r) v' := by
    ext r c
    change (M₀ r.succ c.succ + v r.succ * y + v c.succ * z + v r.succ * v c.succ * w) -
        (M₀ r.succ 0 + v r.succ * y + v 0 * z + v r.succ * v 0 * w) -
        (M₀ 0 c.succ + v 0 * y + v c.succ * z + v 0 * v c.succ * w) +
        (M₀ 0 0 + v 0 * y + v 0 * z + v 0 * v 0 * w) =
      (M₀ r.succ c.succ - v r.succ - v c.succ) + (w * v r.succ) * v c.succ
    rw [hcol, hrow, hcol, hv0]
    ring
  have hM₀_border :
      rowZeroSub m R * M₀ * (rowZeroSub m R)ᵀ =
        Matrix.of fun i j : Fin (m + 1) ↦
          Fin.cases (Fin.cases (0 : R) v' j)
            (fun r ↦ Fin.cases (v' r) (fun c ↦ C₀ r c) j) i := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [mul_rowZeroSub_transpose_zero, rowZeroSub_mul_zero, hcol 0, hv0]
    · rename_i c
      simp [mul_rowZeroSub_transpose_succ, rowZeroSub_mul_zero, hrow, hv0, v']
    · rename_i r
      simp [mul_rowZeroSub_transpose_zero, rowZeroSub_mul_succ, hcol, hv0, v']
    · rename_i r c
      simp only [mul_rowZeroSub_transpose_succ, rowZeroSub_mul_succ, hcol, hrow, hv0, C₀,
        Fin.cases_succ, of_apply]
      ring
  have hM₀_det : M₀.det = -(v' ⬝ᵥ (C₀.adjugate *ᵥ v')) := by
    rw [← det_rowZeroSub_conj M₀, hM₀_border, det_border_zero_vecMulVec]
  have hw_vec : (fun r ↦ w * v' r) = w • v' := rfl
  rw [hLHS, det_const_add_eq_det_add_mul, hAdet, hcorner, det_add_vecMulVec_adjugate, hw_vec,
    mulVec_smul, dotProduct_smul, smul_eq_mul,
    show v' ⬝ᵥ (C₀.adjugate *ᵥ v') = -M₀.det by linear_combination hM₀_det]
  ring

/-! ### 3. Vsemirnov's Cauchy-Sum Ratio Identity and Bordered Specializations -/

private lemma prod_mul_prod_Ioi_mul {m : ℕ} {M : Type*} [CommMonoid M] (a : Fin m → M) :
    (∏ i : Fin m, a i) * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (a i * a j)) =
      ∏ i : Fin m, a i ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ (n := m), Fin.prod_univ_succ (n := m), Fin.Ioi_zero_eq_map,
      Finset.prod_map]
    simp only [Fin.coe_succEmb, Fin.prod_Ioi_succ]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      a 0 * (∏ i : Fin m, a i.succ) *
          (a 0 ^ m * (∏ x : Fin m, a x.succ) *
            ∏ x : Fin m, ∏ j ∈ Finset.Ioi x, a x.succ * a j.succ)
          = a 0 ^ (m + 1) * (∏ i : Fin m, a i.succ) *
              ((∏ i : Fin m, a i.succ) *
                ∏ x : Fin m, ∏ j ∈ Finset.Ioi x, a x.succ * a j.succ) := by
        rw [pow_succ']
        ac_rfl
      _ = a 0 ^ (m + 1) * (∏ i : Fin m, a i.succ) * (∏ i : Fin m, a i.succ ^ m) := by
        rw [ih (fun i ↦ a i.succ)]
      _ = ∏ i : Fin (m + 1), a i ^ (m + 1) := by
        rw [Fin.prod_univ_succ, mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [pow_succ']

private lemma prod_Ioi_neg_one {m : ℕ} {R : Type*} [CommRing R] :
    (∏ i : Fin m, ∏ _j ∈ Finset.Ioi i, (-1 : R)) = (-1 : R) ^ (m * (m - 1) / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hrest : (∏ x : Fin m, (-1 : R) ^ (Finset.Ioi x.succ).card) =
        ∏ i : Fin m, ∏ _j ∈ Finset.Ioi i, (-1 : R) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hcard : (Finset.Ioi i.succ).card = (Finset.Ioi i).card := by
        rw [← Fin.finsetImage_succ_Ioi, Finset.card_image_of_injective _ (Fin.succ_injective m)]
      simp [hcard, Finset.prod_const]
    rw [hrest, ih, ← pow_add]
    congr 1
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases k with _ | k
      · simp
      · have h1 : (k + 1 + (k + 1)) * (k + 1 + (k + 1) - 1) / 2 = (k + 1) * (2 * (k + 1) - 1) := by
          have hk : 1 ≤ k + 1 := by omega
          have heq : (k + 1 + (k + 1)) * (k + 1 + (k + 1) - 1) =
              2 * ((k + 1) * (2 * (k + 1) - 1)) := by
            have hsub0 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
            have hsub1 : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
            rw [hsub0, hsub1]
            ring
          rw [heq, Nat.mul_div_right _ (by omega)]
        have h2 : (k + 1 + (k + 1) + 1) * (k + 1 + (k + 1)) / 2 =
            (2 * (k + 1) + 1) * (k + 1) := by
          have heq : (k + 1 + (k + 1) + 1) * (k + 1 + (k + 1)) =
              2 * ((2 * (k + 1) + 1) * (k + 1)) := by ring
          rw [heq, Nat.mul_div_right _ (by omega)]
        have hexp' : k + 1 + (k + 1) + (k + 1) * (2 * (k + 1) - 1) =
            (2 * (k + 1) + 1) * (k + 1) := by
          have hsub0 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
          rw [hsub0]
          ring
        have hsub' : k + 1 + (k + 1) + 1 - 1 = k + 1 + (k + 1) := by omega
        rw [h1, hsub', h2, hexp']
    · have h1 : (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k := by
        have hsub1 : 2 * k + 1 - 1 = 2 * k := by omega
        have heq : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
        rw [hsub1, heq, Nat.mul_div_right _ (by omega)]
      have h2 : (2 * k + 1 + 1) * (2 * k + 1) / 2 = (k + 1) * (2 * k + 1) := by
        have heq : (2 * k + 1 + 1) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) := by ring
        rw [heq, Nat.mul_div_right _ (by omega)]
      have hsub : 2 * k + 1 + 1 - 1 = 2 * k + 1 := by omega
      rw [h1, hsub, h2]
      ring

private lemma prod_prod_symm_fin {m : ℕ} {M : Type*} [CommMonoid M] (g : Fin m → Fin m → M)
    (hsym : ∀ i j, g i j = g j i) :
    (∏ i : Fin m, ∏ j : Fin m, g i j) =
      (∏ i : Fin m, g i i) * ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, g i j ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    simp_rw [Fin.prod_univ_succ (n := m)]
    rw [Finset.prod_mul_distrib, ih (fun r s ↦ g r.succ s.succ) (fun r s ↦ hsym r.succ s.succ)]
    have hdiag : (∏ i : Fin (m + 1), g i i) = g 0 0 * ∏ i : Fin m, g i.succ i.succ := by
      rw [Fin.prod_univ_succ]
    have hioi :
        (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, g i j ^ 2) =
          (∏ x : Fin m, g 0 x.succ ^ 2) *
            ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, g i.succ j.succ ^ 2 := by
      rw [Fin.prod_univ_succ (f := fun i : Fin (m + 1) ↦ ∏ j ∈ Finset.Ioi i, g i j ^ 2),
        Fin.Ioi_zero_eq_map, Finset.prod_map]
      simp only [Fin.coe_succEmb, Fin.prod_Ioi_succ]
    have h0 : (∏ x : Fin m, g x.succ 0) = ∏ x : Fin m, g 0 x.succ :=
      Finset.prod_congr rfl fun x _ ↦ hsym x.succ 0
    have hsq : (∏ x : Fin m, g 0 x.succ ^ 2) =
        (∏ x : Fin m, g 0 x.succ) * (∏ x : Fin m, g 0 x.succ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ ↦ sq (g 0 x.succ)
    rw [h0]
    have hlhs :
        (g 0 0 * ∏ i : Fin m, g 0 i.succ) *
            ((∏ x : Fin m, g 0 x.succ) *
              ((∏ i : Fin m, g i.succ i.succ) *
                ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, g i.succ j.succ ^ 2)) =
          (g 0 0 * ∏ i : Fin m, g i.succ i.succ) *
            (((∏ x : Fin m, g 0 x.succ) * ∏ x : Fin m, g 0 x.succ) *
              ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, g i.succ j.succ ^ 2) := by ac_rfl
    rw [hlhs, ← hdiag, ← hsq]
    congr 1
    rw [Fin.Ioi_zero_eq_map, Finset.prod_map]
    simp only [Fin.coe_succEmb, Fin.prod_Ioi_succ]

private lemma det_prod_erase_one_add_mul {m : ℕ} {R : Type*} [CommRing R] (x y : Fin m → R) :
    (Matrix.of fun i j : Fin m ↦ ∏ k ∈ Finset.univ.erase j, (1 + x i * y k)).det =
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j) * (y j - y i) := by
  let A := MvPolynomial (Fin m ⊕ Fin m) ℤ
  let F := FractionRing A
  let ι : A →+* F := algebraMap A F
  let Xv : Fin m → A := fun i ↦ MvPolynomial.X (Sum.inl i)
  let Yv : Fin m → A := fun j ↦ MvPolynomial.X (Sum.inr j)
  let ξ : Fin m → F := fun i ↦ ι (Xv i)
  let η : Fin m → F := fun j ↦ ι (Yv j)
  have hξ_ne (i : Fin m) : ξ i ≠ 0 := by
    intro h0
    have hX0 : Xv i = 0 := IsFractionRing.injective A F (h0.trans (map_zero ι).symm)
    have hev := congrArg (MvPolynomial.eval (fun s ↦ if s = Sum.inl i then (1 : ℤ) else 0)) hX0
    simp [Xv] at hev
  have h1ξη (i j : Fin m) : 1 + ξ i * η j ≠ 0 := by
    intro h0
    have hA0 : 1 + Xv i * Yv j = 0 := by
      apply IsFractionRing.injective A F
      simpa [ξ, η] using h0
    have hc := congrArg MvPolynomial.constantCoeff hA0
    simp [Xv, Yv] at hc
  have hcauchy_ne (i j : Fin m) : (ξ i)⁻¹ + η j ≠ 0 := by
    intro h0
    have hm : ξ i * ((ξ i)⁻¹ + η j) = 0 := by rw [h0, mul_zero]
    rw [mul_add, mul_inv_cancel₀ (hξ_ne i)] at hm
    exact h1ξη i j hm
  let K : Matrix (Fin m) (Fin m) F := Matrix.of fun i j ↦ (1 + ξ i * η j)⁻¹
  have hK_eq : K = Matrix.of fun i j ↦ (ξ i)⁻¹ * cauchyMatrix (fun r ↦ (ξ r)⁻¹) η i j := by
    ext i j
    simp only [K, of_apply, cauchyMatrix_apply]
    have hξi := hξ_ne i
    have h1 := h1ξη i j
    have hc := hcauchy_ne i j
    field_simp
  have hprod_den :
      (∏ i : Fin m, ∏ j : Fin m, (1 + ξ i * η j)) =
        (∏ i : Fin m, ξ i ^ m) * ∏ i : Fin m, ∏ j : Fin m, ((ξ i)⁻¹ + η j) := by
    have hrow (i : Fin m) :
        (∏ j : Fin m, (1 + ξ i * η j)) = ξ i ^ m * ∏ j : Fin m, ((ξ i)⁻¹ + η j) := by
      have hfac (j : Fin m) : 1 + ξ i * η j = ξ i * ((ξ i)⁻¹ + η j) := by
        rw [mul_add, mul_inv_cancel₀ (hξ_ne i)]
      simp_rw [hfac]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hrow, Finset.prod_mul_distrib]
  have hK_det_mul :
      K.det * (∏ i : Fin m, ∏ j : Fin m, (1 + ξ i * η j)) =
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (ξ i - ξ j) * (η j - η i) := by
    rw [hK_eq, det_mul_column, hprod_den]
    calc
      (∏ i : Fin m, (ξ i)⁻¹) * (cauchyMatrix (fun r ↦ (ξ r)⁻¹) η).det *
          ((∏ i : Fin m, ξ i ^ m) * ∏ i : Fin m, ∏ j : Fin m, ((ξ i)⁻¹ + η j))
          = ((∏ i : Fin m, (ξ i)⁻¹) * (∏ i : Fin m, ξ i ^ m)) *
              ((cauchyMatrix (fun r ↦ (ξ r)⁻¹) η).det *
                ∏ i : Fin m, ∏ j : Fin m, ((ξ i)⁻¹ + η j)) := by ring
      _ = (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (ξ i * ξ j)) *
            ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((ξ j)⁻¹ - (ξ i)⁻¹) * (η j - η i) := by
        rw [det_cauchyMatrix_mul_prod hcauchy_ne, ← prod_mul_prod_Ioi_mul ξ, ← mul_assoc,
          ← Finset.prod_mul_distrib]
        have hinv : (∏ x : Fin m, (ξ x)⁻¹ * ξ x) = 1 :=
          Finset.prod_eq_one fun x _ ↦ inv_mul_cancel₀ (hξ_ne x)
        rw [hinv, one_mul]
      _ = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (ξ i - ξ j) * (η j - η i) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hξi := hξ_ne i
        have hξj := hξ_ne j
        field_simp
  let NclF : Matrix (Fin m) (Fin m) F :=
    Matrix.of fun i j ↦ ∏ k ∈ Finset.univ.erase j, (1 + ξ i * η k)
  have hNclF_eq : NclF = Matrix.of fun i j ↦ (∏ k : Fin m, (1 + ξ i * η k)) * K i j := by
    ext i j
    simp only [NclF, K, of_apply]
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ 1 + ξ i * η k) (Finset.mem_univ j)]
    have h1 := h1ξη i j
    field_simp
  have hNclF_det : NclF.det = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (ξ i - ξ j) * (η j - η i) := by
    rw [hNclF_eq, det_mul_column, mul_comm, hK_det_mul]
  let NclA : Matrix (Fin m) (Fin m) A :=
    Matrix.of fun i j ↦ ∏ k ∈ Finset.univ.erase j, (1 + Xv i * Yv k)
  have hNclA_det : NclA.det = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (Xv i - Xv j) * (Yv j - Yv i) := by
    apply IsFractionRing.injective A F
    have hmap : ι.mapMatrix NclA = NclF := by
      ext i j
      simp [NclA, NclF, ξ, η]
    rw [ι.map_det, hmap, hNclF_det, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [map_mul, map_sub]
    rfl
  let ψ : A →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim x y)
  have hψ_X (i : Fin m) : ψ (Xv i) = x i := MvPolynomial.eval₂_X _ _ (Sum.inl i)
  have hψ_Y (j : Fin m) : ψ (Yv j) = y j := MvPolynomial.eval₂_X _ _ (Sum.inr j)
  have h := congrArg ψ hNclA_det
  rw [ψ.map_det] at h
  have hmapR : ψ.mapMatrix NclA =
      Matrix.of fun i j : Fin m ↦ ∏ k ∈ Finset.univ.erase j, (1 + x i * y k) := by
    ext i j
    simp [NclA, hψ_X, hψ_Y]
  rw [hmapR] at h
  simpa [hψ_X, hψ_Y] using h

private lemma det_one_add_mul_inv {m : ℕ} {K : Type*} [Field K] {x y : Fin m → K}
    (hxy : ∀ i j, 1 + x i * y j ≠ 0) :
    (Matrix.of fun i j : Fin m ↦ (1 + x i * y j)⁻¹).det =
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j) * (y j - y i)) /
        (∏ i : Fin m, ∏ j : Fin m, (1 + x i * y j)) := by
  have hden : (∏ i : Fin m, ∏ j : Fin m, (1 + x i * y j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hxy i j
  rw [eq_div_iff hden, mul_comm, ← det_mul_column]
  have hmat :
      (Matrix.of fun i j : Fin m ↦
          (∏ k : Fin m, (1 + x i * y k)) * (Matrix.of fun a b : Fin m ↦ (1 + x a * y b)⁻¹) i j) =
        Matrix.of fun i j : Fin m ↦ ∏ k ∈ Finset.univ.erase j, (1 + x i * y k) := by
    ext i j
    simp only [of_apply]
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ 1 + x i * y k) (Finset.mem_univ j)]
    have h1 := hxy i j
    field_simp
  rw [hmat, det_prod_erase_one_add_mul]

/-- Cleared-denominator polynomial form of Vsemirnov's Cauchy-sum ratio determinant over any
commutative ring `R`:
`2 * det [(x i + y j) * ∏ k ≠ j, (1 + x i * y k)]` equals
`(∏ i, (1 + x i)(1 + y i) + (-1)^m * ∏ i, (1 - x i)(1 - y i)) * ∏ i < j, (x i - x j)(y j - y i)`. -/
theorem det_cauchySumRatio_cleared {m : ℕ} {R : Type*} [CommRing R] (x y : Fin m → R) :
    2 * (Matrix.of fun i j : Fin m ↦
      (x i + y j) * ∏ k ∈ Finset.univ.erase j, (1 + x i * y k)).det =
    (∏ i : Fin m, (1 + x i) * (1 + y i) + (-1 : R) ^ m * ∏ i : Fin m, (1 - x i) * (1 - y i)) *
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j) * (y j - y i)) := by
  let A := MvPolynomial (Fin m ⊕ Fin m) ℤ
  let F := FractionRing A
  let ι : A →+* F := algebraMap A F
  let Xv : Fin m → A := fun i ↦ MvPolynomial.X (Sum.inl i)
  let Yv : Fin m → A := fun j ↦ MvPolynomial.X (Sum.inr j)
  let ξ : Fin m → F := fun i ↦ ι (Xv i)
  let η : Fin m → F := fun j ↦ ι (Yv j)
  have h1ξη (i j : Fin m) : 1 + ξ i * η j ≠ 0 := by
    intro h0
    have hA0 : 1 + Xv i * Yv j = 0 := by
      apply IsFractionRing.injective A F
      simpa [ξ, η] using h0
    have hc := congrArg MvPolynomial.constantCoeff hA0
    simp [Xv, Yv] at hc
  let K : Matrix (Fin m) (Fin m) F := Matrix.of fun i j ↦ (1 + ξ i * η j)⁻¹
  let M : Matrix (Fin m) (Fin m) F := Matrix.of fun i j ↦ (ξ i + η j) / (1 + ξ i * η j)
  have hMp : M + vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) =
      Matrix.of fun i j ↦ (1 + ξ i) * (Matrix.of (fun r c ↦ (1 + η c) * K r c) i j) := by
    ext i j
    change (ξ i + η j) / (1 + ξ i * η j) + 1 * 1 = (1 + ξ i) * ((1 + η j) * (1 + ξ i * η j)⁻¹)
    have h1 := h1ξη i j
    field_simp
    ring
  have hMm : M - vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) =
      Matrix.of fun i j ↦ (-(1 - ξ i)) * (Matrix.of (fun r c ↦ (1 - η c) * K r c) i j) := by
    ext i j
    change (ξ i + η j) / (1 + ξ i * η j) - 1 * 1 = -(1 - ξ i) * ((1 - η j) * (1 + ξ i * η j)⁻¹)
    have h1 := h1ξη i j
    field_simp
    ring
  have hdet_p : (M + vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)).det =
      (∏ i : Fin m, (1 + ξ i) * (1 + η i)) * K.det := by
    rw [hMp, det_mul_column, det_mul_row, ← mul_assoc, Finset.prod_mul_distrib]
  have hdet_m : (M - vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)).det =
      (-1 : F) ^ m * (∏ i : Fin m, (1 - ξ i) * (1 - η i)) * K.det := by
    rw [hMm, det_mul_column, det_mul_row]
    have hneg : (∏ i : Fin m, -(1 - ξ i)) = (-1 : F) ^ m * ∏ i : Fin m, (1 - ξ i) := by
      have hmul (i : Fin m) : -(1 - ξ i) = (-1 : F) * (1 - ξ i) := by ring
      simp_rw [hmul]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hneg, Finset.prod_mul_distrib]
    ring
  have h2M : 2 * M.det =
      (∏ i : Fin m, (1 + ξ i) * (1 + η i) +
        (-1 : F) ^ m * ∏ i : Fin m, (1 - ξ i) * (1 - η i)) * K.det := by
    have hp := det_add_vecMulVec_adjugate M (fun _ ↦ 1) (fun _ ↦ 1)
    have hm := det_sub_vecMulVec_adjugate M (fun _ ↦ 1) (fun _ ↦ 1)
    calc
      2 * M.det = (M.det + (fun _ ↦ 1) ⬝ᵥ (M.adjugate *ᵥ fun _ ↦ 1)) +
          (M.det - (fun _ ↦ 1) ⬝ᵥ (M.adjugate *ᵥ fun _ ↦ 1)) := by ring
      _ = (M + vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)).det +
          (M - vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)).det := by rw [← hp, ← hm]
      _ = (∏ i : Fin m, (1 + ξ i) * (1 + η i) +
          (-1 : F) ^ m * ∏ i : Fin m, (1 - ξ i) * (1 - η i)) * K.det := by
        rw [hdet_p, hdet_m]; ring
  let MclF : Matrix (Fin m) (Fin m) F :=
    Matrix.of fun i j ↦ (ξ i + η j) * ∏ k ∈ Finset.univ.erase j, (1 + ξ i * η k)
  have hMclF_eq : MclF = Matrix.of fun i j ↦ (∏ k : Fin m, (1 + ξ i * η k)) * M i j := by
    ext i j
    simp only [MclF, M, of_apply]
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ 1 + ξ i * η k) (Finset.mem_univ j)]
    have h1 := h1ξη i j
    field_simp
  have hK_mul : K.det * (∏ i : Fin m, ∏ k : Fin m, (1 + ξ i * η k)) =
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (ξ i - ξ j) * (η j - η i) := by
    have hden : (∏ i : Fin m, ∏ k : Fin m, (1 + ξ i * η k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun k _ ↦ h1ξη i k
    rw [show K = Matrix.of fun i j : Fin m ↦ (1 + ξ i * η j)⁻¹ from rfl, det_one_add_mul_inv h1ξη,
      div_mul_cancel₀ _ hden]
  have hMclF_det : 2 * MclF.det =
      (∏ i : Fin m, (1 + ξ i) * (1 + η i) +
        (-1 : F) ^ m * ∏ i : Fin m, (1 - ξ i) * (1 - η i)) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (ξ i - ξ j) * (η j - η i)) := by
    rw [hMclF_eq, det_mul_column, ← mul_assoc, mul_comm 2, mul_assoc, h2M, mul_comm _ (_ * K.det),
      mul_assoc, hK_mul]
  let MclA : Matrix (Fin m) (Fin m) A :=
    Matrix.of fun i j ↦ (Xv i + Yv j) * ∏ k ∈ Finset.univ.erase j, (1 + Xv i * Yv k)
  have hMclA_det : 2 * MclA.det =
      (∏ i : Fin m, (1 + Xv i) * (1 + Yv i) +
        (-1 : A) ^ m * ∏ i : Fin m, (1 - Xv i) * (1 - Yv i)) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (Xv i - Xv j) * (Yv j - Yv i)) := by
    apply IsFractionRing.injective A F
    have hmap : ι.mapMatrix MclA = MclF := by
      ext i j
      simp [MclA, MclF, ξ, η]
    rw [map_mul, map_ofNat, ι.map_det, hmap, hMclF_det, map_mul, map_add, map_mul, map_pow,
      map_neg, map_one, map_prod, map_prod, map_prod]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_; simp only [map_mul, map_add, map_one]; rfl
      · congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_; simp only [map_mul, map_sub, map_one]; rfl
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [map_mul, map_sub]
      rfl
  let ψ : A →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim x y)
  have hψ_X (i : Fin m) : ψ (Xv i) = x i := MvPolynomial.eval₂_X _ _ (Sum.inl i)
  have hψ_Y (j : Fin m) : ψ (Yv j) = y j := MvPolynomial.eval₂_X _ _ (Sum.inr j)
  have h := congrArg ψ hMclA_det
  have hmapR : ψ.mapMatrix MclA = Matrix.of fun i j : Fin m ↦
      (x i + y j) * ∏ k ∈ Finset.univ.erase j, (1 + x i * y k) := by
    ext i j
    simp [MclA, hψ_X, hψ_Y]
  rw [map_mul, map_ofNat, ψ.map_det, hmapR] at h
  simpa [hψ_X, hψ_Y] using h

/-- Over any field `K` with `(2 : K) ≠ 0`, if `1 + x i * y j ≠ 0` for all `i, j : Fin m`, then the
determinant of `(x i + y j) / (1 + x i * y j)` equals
`2⁻¹ * (∏ i, (1 + x i)(1 + y i) + (-1)^m * ∏ i, (1 - x i)(1 - y i)) *`
`(∏ i, ∏ j ∈ Ioi i, (x i - x j)(y j - y i)) * (∏ i, ∏ j, (1 + x i * y j)⁻¹)`. -/
theorem det_cauchySumRatio {m : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {x y : Fin m → K}
    (hxy : ∀ i j, 1 + x i * y j ≠ 0) :
    (Matrix.of fun i j : Fin m ↦ (x i + y j) / (1 + x i * y j)).det =
      (2 : K)⁻¹ *
        (∏ i : Fin m, (1 + x i) * (1 + y i) + (-1 : K) ^ m * ∏ i : Fin m, (1 - x i) * (1 - y i)) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j) * (y j - y i)) *
        (∏ i : Fin m, ∏ j : Fin m, (1 + x i * y j)⁻¹) := by
  have hden : (∏ i : Fin m, ∏ j : Fin m, (1 + x i * y j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hxy i j
  have hmat :
      (Matrix.of fun i j : Fin m ↦
          (∏ k : Fin m, (1 + x i * y k)) *
            (Matrix.of (fun r c : Fin m ↦ (x r + y c) / (1 + x r * y c)) i j)) =
        Matrix.of fun i j : Fin m ↦
          (x i + y j) * ∏ k ∈ Finset.univ.erase j, (1 + x i * y k) := by
    ext i j
    simp only [of_apply]
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ 1 + x i * y k) (Finset.mem_univ j)]
    have h1 := hxy i j
    field_simp
  have hcl := det_cauchySumRatio_cleared x y
  rw [← hmat, det_mul_column] at hcl
  have hinv_prod :
      (∏ i : Fin m, ∏ j : Fin m, (1 + x i * y j)⁻¹) =
        (∏ i : Fin m, ∏ j : Fin m, (1 + x i * y j))⁻¹ := by
    simp [Finset.prod_inv_distrib]
  rw [hinv_prod]
  apply mul_left_cancel₀ h2
  apply mul_left_cancel₀ hden
  calc
    (∏ i : Fin m, ∏ j : Fin m, (1 + x i * y j)) *
        (2 * (Matrix.of fun i j : Fin m ↦ (x i + y j) / (1 + x i * y j)).det)
        = 2 * ((∏ i : Fin m, ∏ j : Fin m, (1 + x i * y j)) *
            (Matrix.of fun i j : Fin m ↦ (x i + y j) / (1 + x i * y j)).det) := by ring
    _ = (∏ i : Fin m, (1 + x i) * (1 + y i) +
          (-1 : K) ^ m * ∏ i : Fin m, (1 - x i) * (1 - y i)) *
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j) * (y j - y i)) := hcl
    _ = (∏ i : Fin m, ∏ j : Fin m, (1 + x i * y j)) *
          (2 * ((2 : K)⁻¹ *
            (∏ i : Fin m, (1 + x i) * (1 + y i) +
              (-1 : K) ^ m * ∏ i : Fin m, (1 - x i) * (1 - y i)) *
            (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j) * (y j - y i)) *
            (∏ i : Fin m, ∏ j : Fin m, (1 + x i * y j))⁻¹)) := by
      field_simp

/-- Symmetric specialization (`y = x`) of `det_cauchySumRatio` over any field `K` with
`(2 : K) ≠ 0` and `1 + x i * x j ≠ 0`. -/
theorem det_cauchySumRatio_self {m : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {x : Fin m → K} (hxx : ∀ i j, 1 + x i * x j ≠ 0) :
    (Matrix.of fun i j : Fin m ↦ (x i + x j) / (1 + x i * x j)).det =
      (-1 : K) ^ (m * (m - 1) / 2) * (2 : K)⁻¹ *
        (∏ i : Fin m, (1 + x i) ^ 2 + (-1 : K) ^ m * ∏ i : Fin m, (1 - x i) ^ 2) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) *
        (∏ i : Fin m, ∏ j : Fin m, (1 + x i * x j)⁻¹) := by
  rw [det_cauchySumRatio h2 hxx]
  have hsq1 : (∏ i : Fin m, (1 + x i) * (1 + x i)) = ∏ i : Fin m, (1 + x i) ^ 2 :=
    Finset.prod_congr rfl fun i _ ↦ (sq (1 + x i)).symm
  have hsq2 : (∏ i : Fin m, (1 - x i) * (1 - x i)) = ∏ i : Fin m, (1 - x i) ^ 2 :=
    Finset.prod_congr rfl fun i _ ↦ (sq (1 - x i)).symm
  have hvand :
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j) * (x j - x i)) =
        (-1 : K) ^ (m * (m - 1) / 2) * ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2 := by
    have hpair (i j : Fin m) : (x i - x j) * (x j - x i) = (-1 : K) * (x i - x j) ^ 2 := by ring
    simp_rw [hpair, Finset.prod_mul_distrib, prod_Ioi_neg_one]
  rw [hsq1, hsq2, hvand]
  ring

/-- Determinant of the `0`-bordered symmetric Cauchy-sum ratio matrix associated with
`u = Fin.cons 0 x` of order `n + 1` for even `n`, over any field `K` with `(2 : K) ≠ 0` and
`1 + x i * x j ≠ 0`. -/
theorem det_borderedZero_cauchySumRatio {n : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (hn : Even n) {x : Fin n → K} (hxx : ∀ i j, 1 + x i * x j ≠ 0) :
    (Matrix.of fun i j : Fin (n + 1) ↦
      ((Fin.cons 0 x : Fin (n + 1) → K) i + (Fin.cons 0 x : Fin (n + 1) → K) j) /
        (1 + (Fin.cons 0 x : Fin (n + 1) → K) i * (Fin.cons 0 x : Fin (n + 1) → K) j)).det =
      (-1 : K) ^ (n / 2) * (2 : K)⁻¹ *
        (∏ i : Fin n, (1 + x i) ^ 2 - ∏ i : Fin n, (1 - x i) ^ 2) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) *
        (∏ i : Fin n, ∏ j : Fin n, (1 + x i * x j)⁻¹) *
        (∏ i : Fin n, x i ^ 2) := by
  let u : Fin (n + 1) → K := Fin.cons 0 x
  have huu : ∀ i j : Fin (n + 1), 1 + u i * u j ≠ 0 := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [u, hxx]
  have hmat :
      (Matrix.of fun i j : Fin (n + 1) ↦
          ((Fin.cons 0 x : Fin (n + 1) → K) i + (Fin.cons 0 x : Fin (n + 1) → K) j) /
            (1 + (Fin.cons 0 x : Fin (n + 1) → K) i * (Fin.cons 0 x : Fin (n + 1) → K) j)) =
        Matrix.of fun i j : Fin (n + 1) ↦ (u i + u j) / (1 + u i * u j) := rfl
  rw [hmat, det_cauchySumRatio_self h2 huu]
  obtain ⟨k, rfl⟩ := hn
  have hsign1 : (-1 : K) ^ ((k + k + 1) * (k + k + 1 - 1) / 2) = (-1 : K) ^ ((k + k) / 2) := by
    have hdiv1 : (k + k + 1) * (k + k + 1 - 1) / 2 = 2 * k * k + k := by
      have hsub : k + k + 1 - 1 = k + k := by omega
      have heq : (k + k + 1) * (k + k) = 2 * (2 * k * k + k) := by ring
      rw [hsub, heq, Nat.mul_div_right _ (by omega)]
    have hdiv2 : (k + k) / 2 = k := by omega
    rw [hdiv1, hdiv2, pow_add, pow_mul, pow_mul, neg_one_sq, one_pow, one_pow, one_mul]
  have hsign2 : (-1 : K) ^ (k + k + 1) = -1 := Odd.neg_one_pow ⟨k, by omega⟩
  have hp1 : (∏ i : Fin (k + k + 1), (1 + u i) ^ 2) = ∏ i : Fin (k + k), (1 + x i) ^ 2 := by
    rw [Fin.prod_univ_succ]; simp [u]
  have hp2 : (∏ i : Fin (k + k + 1), (1 - u i) ^ 2) = ∏ i : Fin (k + k), (1 - x i) ^ 2 := by
    rw [Fin.prod_univ_succ]; simp [u]
  have hvand :
      (∏ i : Fin (k + k + 1), ∏ j ∈ Finset.Ioi i, (u i - u j) ^ 2) =
        (∏ i : Fin (k + k), x i ^ 2) *
          ∏ i : Fin (k + k), ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2 := by
    rw [Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map]
    simp only [Fin.coe_succEmb, Fin.prod_Ioi_succ, u, Fin.cons_zero, Fin.cons_succ, zero_sub,
      neg_sq]
  have hden :
      (∏ i : Fin (k + k + 1), ∏ j : Fin (k + k + 1), (1 + u i * u j)⁻¹) =
        ∏ i : Fin (k + k), ∏ j : Fin (k + k), (1 + x i * x j)⁻¹ := by
    rw [Fin.prod_univ_succ]
    simp_rw [Fin.prod_univ_succ (n := k + k)]
    simp [u]
  rw [hsign1, hsign2, hp1, hp2, hvand, hden]
  ring

/-- Determinant of the `(1, 0)`-bordered symmetric Cauchy-sum ratio matrix associated with
`u = Fin.cons 1 (Fin.cons 0 x)` of order `n + 2` for even `n`, over any field `K` with
`(2 : K) ≠ 0`, `1 + x i ≠ 0`, and `1 + x i * x j ≠ 0`. -/
theorem det_borderedOneZero_cauchySumRatio {n : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (hn : Even n) {x : Fin n → K} (h1x : ∀ i, 1 + x i ≠ 0) (hxx : ∀ i j, 1 + x i * x j ≠ 0) :
    (Matrix.of fun i j : Fin (n + 2) ↦
      ((Fin.cons 1 (Fin.cons 0 x) : Fin (n + 2) → K) i +
          (Fin.cons 1 (Fin.cons 0 x) : Fin (n + 2) → K) j) /
        (1 + (Fin.cons 1 (Fin.cons 0 x) : Fin (n + 2) → K) i *
          (Fin.cons 1 (Fin.cons 0 x) : Fin (n + 2) → K) j)).det =
      (-1 : K) ^ (n / 2 + 1) * (∏ i : Fin n, (1 - x i) ^ 2) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) *
        (∏ i : Fin n, ∏ j : Fin n, (1 + x i * x j)⁻¹) *
        (∏ i : Fin n, x i ^ 2) := by
  let w : Fin (n + 1) → K := Fin.cons 0 x
  let u : Fin (n + 2) → K := Fin.cons 1 w
  have h1w : ∀ j : Fin (n + 1), 1 + w j ≠ 0 := by
    intro j
    cases j using Fin.cases with
    | zero => simp [w]
    | succ r => simpa [w] using h1x r
  have hww : ∀ i j : Fin (n + 1), 1 + w i * w j ≠ 0 := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [w, hxx]
  have huu : ∀ i j : Fin (n + 2), 1 + u i * u j ≠ 0 := by
    intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simpa [u, one_add_one_eq_two] using h2
      | succ s => simpa [u] using h1w s
    | succ r =>
      cases j using Fin.cases with
      | zero => simpa [u] using h1w r
      | succ s => simpa [u] using hww r s
  have hmat :
      (Matrix.of fun i j : Fin (n + 2) ↦
          ((Fin.cons 1 (Fin.cons 0 x) : Fin (n + 2) → K) i +
              (Fin.cons 1 (Fin.cons 0 x) : Fin (n + 2) → K) j) /
            (1 + (Fin.cons 1 (Fin.cons 0 x) : Fin (n + 2) → K) i *
              (Fin.cons 1 (Fin.cons 0 x) : Fin (n + 2) → K) j)) =
        Matrix.of fun i j : Fin (n + 2) ↦ (u i + u j) / (1 + u i * u j) := rfl
  rw [hmat, det_cauchySumRatio_self h2 huu]
  obtain ⟨k, rfl⟩ := hn
  have hsign1 :
      (-1 : K) ^ ((k + k + 2) * (k + k + 2 - 1) / 2) = (-1 : K) ^ ((k + k) / 2 + 1) := by
    have hdiv1 : (k + k + 2) * (k + k + 2 - 1) / 2 = 2 * (k * k + k) + (k + 1) := by
      have hsub : k + k + 2 - 1 = k + k + 1 := by omega
      have heq : (k + k + 2) * (k + k + 1) = 2 * (2 * (k * k + k) + (k + 1)) := by ring
      rw [hsub, heq, Nat.mul_div_right _ (by omega)]
    have hdiv2 : (k + k) / 2 = k := by omega
    rw [hdiv1, hdiv2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have hp1 :
      (∏ i : Fin (k + k + 2), (1 + u i) ^ 2) = 4 * ∏ i : Fin (k + k), (1 + x i) ^ 2 := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [u, w, Fin.cons_zero, Fin.cons_succ]
    ring
  have hp2 : (∏ i : Fin (k + k + 2), (1 - u i) ^ 2) = 0 := by
    rw [Fin.prod_univ_succ]
    simp [u]
  have hvand :
      (∏ i : Fin (k + k + 2), ∏ j ∈ Finset.Ioi i, (u i - u j) ^ 2) =
        (∏ i : Fin (k + k), (1 - x i) ^ 2) * (∏ i : Fin (k + k), x i ^ 2) *
          ∏ i : Fin (k + k), ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2 := by
    rw [Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map]
    simp only [Fin.coe_succEmb, Fin.prod_Ioi_succ, u, Fin.cons_zero, Fin.cons_succ]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map]
    simp only [Fin.coe_succEmb, Fin.prod_Ioi_succ, w, Fin.cons_zero, Fin.cons_succ, sub_zero,
      one_pow, one_mul, zero_sub, neg_sq, mul_assoc]
  have hden :
      (∏ i : Fin (k + k + 2), ∏ j : Fin (k + k + 2), (1 + u i * u j)⁻¹) =
        (2 : K)⁻¹ * (∏ i : Fin (k + k), (1 + x i) ^ 2)⁻¹ *
          ∏ i : Fin (k + k), ∏ j : Fin (k + k), (1 + x i * x j)⁻¹ := by
    rw [Fin.prod_univ_succ]
    simp_rw [Fin.prod_univ_succ (n := k + k + 1)]
    rw [Finset.prod_mul_distrib, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp_rw [Fin.prod_univ_succ (n := k + k)]
    simp only [u, w, Fin.cons_zero, Fin.cons_succ, mul_one, one_mul, mul_zero, zero_mul, add_zero,
      inv_one, Finset.prod_const_one, one_add_one_eq_two]
    have hsq_inv :
        (∏ i : Fin (k + k), (1 + x i)⁻¹) * (∏ i : Fin (k + k), (1 + x i)⁻¹) =
          (∏ i : Fin (k + k), (1 + x i) ^ 2)⁻¹ := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← mul_inv, sq]
    calc
      (2 : K)⁻¹ * (∏ i : Fin (k + k), (1 + x i)⁻¹) *
          ((∏ i : Fin (k + k), (1 + x i)⁻¹) *
            ∏ x_1 : Fin (k + k), ∏ x_2 : Fin (k + k), (1 + x x_1 * x x_2)⁻¹)
          = (2 : K)⁻¹ * ((∏ i : Fin (k + k), (1 + x i)⁻¹) * (∏ i : Fin (k + k), (1 + x i)⁻¹)) *
              ∏ x_1 : Fin (k + k), ∏ x_2 : Fin (k + k), (1 + x x_1 * x x_2)⁻¹ := by ring
      _ = (2 : K)⁻¹ * (∏ i : Fin (k + k), (1 + x i) ^ 2)⁻¹ *
            ∏ i : Fin (k + k), ∏ j : Fin (k + k), (1 + x i * x j)⁻¹ := by rw [hsq_inv]
  have hprod1x : (∏ i : Fin (k + k), (1 + x i) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero 2 (h1x i)
  rw [hsign1, hp1, hp2, mul_zero, add_zero, hvand, hden]
  calc
    (-1 : K) ^ ((k + k) / 2 + 1) * (2 : K)⁻¹ * (4 * ∏ i : Fin (k + k), (1 + x i) ^ 2) *
        ((∏ i : Fin (k + k), (1 - x i) ^ 2) * (∏ i : Fin (k + k), x i ^ 2) *
          ∏ i : Fin (k + k), ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) *
        ((2 : K)⁻¹ * (∏ i : Fin (k + k), (1 + x i) ^ 2)⁻¹ *
          ∏ i : Fin (k + k), ∏ j : Fin (k + k), (1 + x i * x j)⁻¹)
        = ((2 : K)⁻¹ * (2 : K)⁻¹ * 4) *
            ((∏ i : Fin (k + k), (1 + x i) ^ 2) * (∏ i : Fin (k + k), (1 + x i) ^ 2)⁻¹) *
            ((-1 : K) ^ ((k + k) / 2 + 1) * (∏ i : Fin (k + k), (1 - x i) ^ 2) *
              (∏ i : Fin (k + k), ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) *
              (∏ i : Fin (k + k), ∏ j : Fin (k + k), (1 + x i * x j)⁻¹) *
              (∏ i : Fin (k + k), x i ^ 2)) := by ring
    _ = (-1 : K) ^ ((k + k) / 2 + 1) * (∏ i : Fin (k + k), (1 - x i) ^ 2) *
          (∏ i : Fin (k + k), ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) *
          (∏ i : Fin (k + k), ∏ j : Fin (k + k), (1 + x i * x j)⁻¹) *
          (∏ i : Fin (k + k), x i ^ 2) := by
      have h4 : (2 : K)⁻¹ * (2 : K)⁻¹ * 4 = 1 := by
        field_simp
        ring
      rw [h4, mul_inv_cancel₀ hprod1x, one_mul, one_mul]

/-- Determinant of the `(0, -1; 1, A₀)` bordered skew-symmetric ratio matrix of order `n + 1` for
odd `n`, where `A₀ r c = (x c - x r) / (1 - x r * x c)`. -/
theorem det_borderedSkewRatio {n : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (hn : Odd n)
    {x : Fin n → K} (hx_ne : ∀ i, x i ≠ 1) (hxx : ∀ i j, 1 - x i * x j ≠ 0) :
    (Matrix.of fun i j : Fin (n + 1) ↦
      Fin.cases (Fin.cases (0 : K) (fun _ ↦ -1) j)
        (fun r ↦ Fin.cases (1 : K) (fun c ↦ (x c - x r) / (1 - x r * x c)) j) i).det =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((x i - x j) / (1 - x i * x j)) ^ 2 := by
  let A₀ : Matrix (Fin n) (Fin n) K := Matrix.of fun r c ↦ (x c - x r) / (1 - x r * x c)
  let S : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j : Fin (n + 1) ↦
      Fin.cases (Fin.cases (0 : K) (fun _ ↦ -1) j)
        (fun r ↦ Fin.cases (1 : K) (fun c ↦ A₀ r c) j) i
  let Spos : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j : Fin (n + 1) ↦
      Fin.cases (Fin.cases (0 : K) (fun _ ↦ (1 : K)) j)
        (fun r ↦ Fin.cases (1 : K) (fun c ↦ A₀ r c) j) i
  have hS_scale : S = Matrix.of fun i j ↦ Fin.cases (-1 : K) (fun _ ↦ 1) i * Spos i j := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [S, Spos]
  have hS_det : S.det = (fun _ : Fin n ↦ (1 : K)) ⬝ᵥ (A₀.adjugate *ᵥ fun _ ↦ 1) := by
    rw [hS_scale, det_mul_column, Fin.prod_univ_succ, Fin.cases_zero]
    simp only [Fin.cases_succ, Finset.prod_const_one, mul_one, Spos, det_border_zero_vecMulVec]
    ring
  have hA₀_skew : A₀ᵀ = -A₀ := by
    ext r c
    change (x r - x c) / (1 - x c * x r) = -((x c - x r) / (1 - x r * x c))
    rw [mul_comm (x c) (x r)]
    ring
  have hA₀_det : A₀.det = 0 :=
    det_eq_zero_of_transpose_eq_neg_of_odd
      (fun a ha ↦ by rw [← two_mul] at ha; exact (mul_eq_zero.mp ha).resolve_left h2)
      hA₀_skew (by simpa using hn)
  have hadd : (A₀ + vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)).det = S.det := by
    rw [det_add_vecMulVec_adjugate, hA₀_det, zero_add, hS_det]
  have hA₀_one : A₀ + vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) =
      Matrix.of fun r c ↦
        (1 - x r) * (Matrix.of (fun i j : Fin n ↦ (1 + x j) * (1 + x i * (-x j))⁻¹) r c) := by
    ext r c
    change (x c - x r) / (1 - x r * x c) + 1 * 1 =
      (1 - x r) * ((1 + x c) * (1 + x r * (-x c))⁻¹)
    have hrc : 1 - x r * x c ≠ 0 := hxx r c
    have hrc' : 1 + x r * (-x c) = 1 - x r * x c := by ring
    have hrc_sym : 1 - x c * x r ≠ 0 := by simpa [mul_comm] using hrc
    rw [hrc']
    field_simp [hrc, hrc_sym]
    ring
  have h1x_ne (i : Fin n) : 1 - x i ≠ 0 := sub_ne_zero.mpr (hx_ne i).symm
  have h1px_ne (i : Fin n) : 1 + x i ≠ 0 := by
    intro h0
    have hsq : 1 - x i * x i = (1 - x i) * (1 + x i) := by ring
    rw [h0, mul_zero] at hsq
    exact hxx i i hsq
  have hprod_sq :
      (∏ i : Fin n, (1 - x i)) * (∏ i : Fin n, (1 + x i)) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ h1x_ne i)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ h1px_ne i)
  have hxx' : ∀ r c : Fin n, 1 + x r * (-x c) ≠ 0 := by
    intro r c
    simpa [mul_neg, ← sub_eq_add_neg] using hxx r c
  have hinv_det := det_one_add_mul_inv hxx'
  have hden_split :
      (∏ i : Fin n, ∏ j : Fin n, (1 + x i * (-x j))) =
        ((∏ i : Fin n, (1 - x i)) * (∏ i : Fin n, (1 + x i))) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - x i * x j) ^ 2 := by
    have hrew :
        (∏ i : Fin n, ∏ j : Fin n, (1 + x i * (-x j))) =
          ∏ i : Fin n, ∏ j : Fin n, (1 - x i * x j) :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring
    have hdiag : (∏ i : Fin n, (1 - x i * x i)) =
        (∏ i : Fin n, (1 - x i)) * (∏ i : Fin n, (1 + x i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ by ring
    rw [hrew, prod_prod_symm_fin (fun i j ↦ 1 - x i * x j) (fun i j ↦ by ring), hdiag]
  have hnum_eq :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) * (-x j - -x i)) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2 :=
    Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring
  have hrow_fact :
      (Matrix.of fun i j : Fin n ↦ (1 + x j) * (1 + x i * (-x j))⁻¹).det =
        (∏ j : Fin n, (1 + x j)) * (Matrix.of fun i j : Fin n ↦ (1 + x i * (-x j))⁻¹).det :=
    det_mul_row (fun j ↦ 1 + x j) (Matrix.of fun i j : Fin n ↦ (1 + x i * (-x j))⁻¹)
  change S.det = _
  rw [← hadd, hA₀_one, det_mul_column, hrow_fact, hinv_det, hnum_eq, hden_split]
  rw [show ((∏ i : Fin n, (1 - x i)) * ((∏ j : Fin n, (1 + x j)) *
        ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) /
          (((∏ i : Fin n, (1 - x i)) * ∏ i : Fin n, (1 + x i)) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - x i * x j) ^ 2)))) =
      (((∏ i : Fin n, (1 - x i)) * ∏ i : Fin n, (1 + x i)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) /
          (((∏ i : Fin n, (1 - x i)) * ∏ i : Fin n, (1 + x i)) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - x i * x j) ^ 2) by
      ring]
  rw [mul_div_mul_left (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2)
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - x i * x j) ^ 2) hprod_sq]
  simp_rw [div_pow, Finset.prod_div_distrib]

/-- Determinant of the `(1, x; 1, A₀)` bordered skew-symmetric ratio matrix of order `n + 1` for
odd `n` over an arbitrary field `K`, where `A₀ r c = (x c - x r) / (1 - x r * x c)`. -/
theorem det_borderedRowZeroSkewRatio {n : ℕ} {K : Type*} [Field K] (hn : Odd n)
    {x : Fin n → K} (hxx : ∀ i j, 1 - x i * x j ≠ 0) :
    (Matrix.of fun i j : Fin (n + 1) ↦
      Fin.cases (Fin.cases (1 : K) x j)
        (fun r ↦ Fin.cases (1 : K) (fun c ↦ (x c - x r) / (1 - x r * x c)) j) i).det =
      -(∏ i : Fin n, x i) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((x i - x j) / (1 - x i * x j)) ^ 2 := by
  let W : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j : Fin (n + 1) ↦
      Fin.cases (Fin.cases (1 : K) x j)
        (fun r ↦ Fin.cases (1 : K) (fun c ↦ (x c - x r) / (1 - x r * x c)) j) i
  let W' : Matrix (Fin (n + 1)) (Fin (n + 1)) K := rowZeroSub n K * W
  have hW'_det : W'.det = W.det := by
    rw [det_mul, det_rowZeroSub, one_mul]
  have hW'_col0 : (W' 0 0 = 1) ∧ ∀ r : Fin n, W' r.succ 0 = 0 := by
    refine ⟨by simp [W', rowZeroSub_mul_zero, W], fun r ↦ ?_⟩
    simp [W', rowZeroSub_mul_succ, W]
  have hW'_sub :
      W'.submatrix Fin.succ Fin.succ =
        Matrix.of fun r c : Fin n ↦
          (-x r) * (Matrix.of (fun i j : Fin n ↦ (1 - x j ^ 2) * (1 + x i * (-x j))⁻¹) r c) := by
    ext r c
    change W' r.succ c.succ = (-x r) * ((1 - x c ^ 2) * (1 + x r * (-x c))⁻¹)
    simp only [W', rowZeroSub_mul_succ, W, of_apply, Fin.cases_zero, Fin.cases_succ]
    have hrc : 1 - x r * x c ≠ 0 := hxx r c
    have hrc' : 1 + x r * (-x c) = 1 - x r * x c := by ring
    have hrc_sym : 1 - x c * x r ≠ 0 := by simpa [mul_comm] using hrc
    rw [hrc']
    field_simp [hrc, hrc_sym]
    ring
  have hcol_exp : W'.det = (W'.submatrix Fin.succ Fin.succ).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    simp [hW'_col0.1, hW'_col0.2]
  have hneg_x : (∏ r : Fin n, -x r) = -(∏ i : Fin n, x i) := by
    have hmul (r : Fin n) : -x r = (-1 : K) * x r := by ring
    simp_rw [hmul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hn.neg_one_pow, neg_one_mul]
  have hdiag_ne : (∏ c : Fin n, (1 - x c ^ 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c _ ↦ by simpa [sq] using hxx c c
  have hxx' : ∀ r c : Fin n, 1 + x r * (-x c) ≠ 0 := by
    intro r c
    simpa [mul_neg, ← sub_eq_add_neg] using hxx r c
  have hden_split :
      (∏ i : Fin n, ∏ j : Fin n, (1 + x i * (-x j))) =
        (∏ c : Fin n, (1 - x c ^ 2)) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - x i * x j) ^ 2 := by
    have hrew :
        (∏ i : Fin n, ∏ j : Fin n, (1 + x i * (-x j))) =
          ∏ i : Fin n, ∏ j : Fin n, (1 - x i * x j) :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring
    rw [hrew, prod_prod_symm_fin (fun i j ↦ 1 - x i * x j) (fun i j ↦ by ring)]
    congr 1
    exact Finset.prod_congr rfl fun c _ ↦ by ring
  have hnum_eq :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) * (-x j - -x i)) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2 :=
    Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring
  have hrow_fact :
      (Matrix.of fun i j : Fin n ↦ (1 - x j ^ 2) * (1 + x i * (-x j))⁻¹).det =
        (∏ j : Fin n, (1 - x j ^ 2)) * (Matrix.of fun i j : Fin n ↦ (1 + x i * (-x j))⁻¹).det :=
    det_mul_row (fun j ↦ 1 - x j ^ 2) (Matrix.of fun i j : Fin n ↦ (1 + x i * (-x j))⁻¹)
  change W.det = _
  rw [← hW'_det, hcol_exp, hW'_sub, det_mul_column, hrow_fact, hneg_x, det_one_add_mul_inv hxx',
    hnum_eq, hden_split]
  rw [show (-(∏ i : Fin n, x i)) * ((∏ j : Fin n, (1 - x j ^ 2)) *
        ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) /
          ((∏ c : Fin n, (1 - x c ^ 2)) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - x i * x j) ^ 2))) =
      (-(∏ i : Fin n, x i)) *
        (((∏ c : Fin n, (1 - x c ^ 2)) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) /
          ((∏ c : Fin n, (1 - x c ^ 2)) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - x i * x j) ^ 2)) by
      ring]
  rw [mul_div_mul_left (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2)
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - x i * x j) ^ 2) hdiag_ne]
  simp_rw [div_pow, Finset.prod_div_distrib]

end Papers.arxiv_2408_07034
