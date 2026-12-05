/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2404_00281.LGVAndOrthogonal

import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# Biorthogonal Systems and Confluent Mixed Multiple Orthogonal Polynomials

Formalization of the second half of Section 2 of Zong-Jun Yao and Shi-Hao Li,
*Non-intersecting path explanation for block Pfaffians and applications into skew-orthogonal
polynomials* (`arXiv:2404.00281v1`, `stembridge_Mar29.tex`),
covering:

1. **General and Brownian biorthogonal functions (Proposition 2.6)**:
   `NonIntersectingWalks.biorthogonalMomentMatrix`, `NonIntersectingWalks.biorthogonalLeft`,
   `NonIntersectingWalks.biorthogonalRight`, the general biorthogonality relation
   `NonIntersectingWalks.biorthogonal_integral_eq`, and the Brownian-kernel specialization
   `NonIntersectingWalks.brownianBiorthogonalLeft`,
   `NonIntersectingWalks.brownianBiorthogonalRight`,
   `NonIntersectingWalks.brownianBiorthogonal_integral_eq` (with a positive `n = 1` witness).
2. **Confluent mixed multiple orthogonal polynomials (Proposition 2.7)**:
   block-prefix indexing `NonIntersectingWalks.blockSum` and `NonIntersectingWalks.blockOf`,
   multi-weight determinantal functions `NonIntersectingWalks.mixedMultipleOrthoP`
   ($P_{\vec{a}-e_k, \vec{b}}$) and `NonIntersectingWalks.mixedMultipleOrthoQ`
   ($Q_{\vec{a}, \vec{b}-e_l}$), their Brownian-kernel specializations
   `NonIntersectingWalks.brownianMixedOrthoP` and `NonIntersectingWalks.brownianMixedOrthoQ`,
   the repaired mixed orthogonality relations
   `NonIntersectingWalks.mixedMultipleOrthoP_integral_eq_zero`,
   `NonIntersectingWalks.mixedMultipleOrthoQ_integral_eq_zero`,
   `NonIntersectingWalks.brownianMixedOrthoP_integral_eq_zero`,
   `NonIntersectingWalks.brownianMixedOrthoQ_integral_eq_zero`, and explicit Gaussian
   counterexamples `NonIntersectingWalks.mixedMultipleOrthoP_last_ne_zero` and
   `NonIntersectingWalks.mixedMultipleOrthoQ_last_ne_zero`.

## Main declarations

* `NonIntersectingWalks.biorthogonalMomentMatrix`,
  `NonIntersectingWalks.biorthogonalMomentMatrix_def`,
  `NonIntersectingWalks.biorthogonalLeft`, `NonIntersectingWalks.biorthogonalLeft_def`,
  `NonIntersectingWalks.biorthogonalRight`, `NonIntersectingWalks.biorthogonalRight_def`,
  `NonIntersectingWalks.integral_biorthogonalLeft_mul_psi_eq`,
  `NonIntersectingWalks.biorthogonal_integral_eq`,
  `NonIntersectingWalks.brownianBiorthogonalLeft`,
  `NonIntersectingWalks.brownianBiorthogonalLeft_def`,
  `NonIntersectingWalks.brownianBiorthogonalRight`,
  `NonIntersectingWalks.brownianBiorthogonalRight_def`,
  `NonIntersectingWalks.brownianBiorthogonal_integral_eq`,
  `NonIntersectingWalks.brownianBiorthogonal_integral_pos_one`
* `NonIntersectingWalks.blockSum`, `NonIntersectingWalks.blockSum_def`,
  `NonIntersectingWalks.blockSum_zero`, `NonIntersectingWalks.blockSum_succ`,
  `NonIntersectingWalks.blockOf`, `NonIntersectingWalks.blockOf_spec`,
  `NonIntersectingWalks.blockOf_eq_pair`,
  `NonIntersectingWalks.mixedMultipleOrthoP`, `NonIntersectingWalks.mixedMultipleOrthoP_def`,
  `NonIntersectingWalks.mixedMultipleOrthoQ`, `NonIntersectingWalks.mixedMultipleOrthoQ_def`,
  `NonIntersectingWalks.brownianMixedOrthoP`, `NonIntersectingWalks.brownianMixedOrthoP_def`,
  `NonIntersectingWalks.brownianMixedOrthoQ`, `NonIntersectingWalks.brownianMixedOrthoQ_def`,
  `NonIntersectingWalks.mixedMultipleOrthoP_integral_eq_zero`,
  `NonIntersectingWalks.mixedMultipleOrthoQ_integral_eq_zero`,
  `NonIntersectingWalks.brownianMixedOrthoP_integral_eq_zero`,
  `NonIntersectingWalks.brownianMixedOrthoQ_integral_eq_zero`,
  `NonIntersectingWalks.mixedMultipleOrthoP_last_ne_zero`,
  `NonIntersectingWalks.mixedMultipleOrthoQ_last_ne_zero`

## Source correspondence

From `stembridge_Mar29.tex` Section 2:
* Lines 208–242 (Proposition 2.6): `NonIntersectingWalks.biorthogonalLeft`,
  `NonIntersectingWalks.biorthogonalRight`, `NonIntersectingWalks.biorthogonal_integral_eq`,
  `NonIntersectingWalks.brownianBiorthogonal_integral_eq`.
* Lines 244–273 (Proposition 2.7, confluent mixed multiple orthogonal polynomials):
  `NonIntersectingWalks.mixedMultipleOrthoP`, `NonIntersectingWalks.mixedMultipleOrthoQ`,
  `NonIntersectingWalks.brownianMixedOrthoP`, `NonIntersectingWalks.brownianMixedOrthoQ`,
  `NonIntersectingWalks.mixedMultipleOrthoP_integral_eq_zero`,
  `NonIntersectingWalks.mixedMultipleOrthoQ_integral_eq_zero`,
  `NonIntersectingWalks.mixedMultipleOrthoP_last_ne_zero`,
  `NonIntersectingWalks.mixedMultipleOrthoQ_last_ne_zero`.

## Formalization notes

* In Section 2 (lines 250–272), the mixed orthogonality claim prints $P_{\vec{a},\vec{b}}$
  and $Q_{\vec{a},\vec{b}}$ with upper index $p = 0, \dots, a_j - 1$ for all $j = 1, \dots, k$
  (resp. $p = 0, \dots, b_j - 1$ for all $j = 1, \dots, l$). Because the determinantal
  polynomials $P_{\vec{a}-e_k,\vec{b}}$ and $Q_{\vec{a},\vec{b}-e_l}$ have only $a_k - 1$
  rows from block $k$ (resp. $b_l - 1$ columns from block $l$), orthogonality holds for
  $p < a_j$ when $j < k$ and $p < a_k - 1$ when $j = k$ (symmetrically for $Q$), and fails
  at $j = k, p = a_k - 1$ (`NonIntersectingWalks.mixedMultipleOrthoP_last_ne_zero`) and
  $j = l, p = b_l - 1$ (`NonIntersectingWalks.mixedMultipleOrthoQ_last_ne_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2404_00281

open scoped BigOperators Matrix ComplexConjugate Real

namespace NonIntersectingWalks

open MeasureTheory Real

section Biorthogonal

/-- General moment matrix `(m i j)_{i, j : Fin n}` with `m i j = ∫ x, ψ i x * φ j x`. -/
noncomputable def biorthogonalMomentMatrix (ψ φ : ℕ → ℝ → ℝ) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ ∫ x : ℝ, ψ i.val x * φ j.val x

/-- Definitional expansion of `biorthogonalMomentMatrix`. -/
theorem biorthogonalMomentMatrix_def (ψ φ : ℕ → ℝ → ℝ) (n : ℕ) :
    biorthogonalMomentMatrix ψ φ n = Matrix.of fun i j : Fin n ↦ ∫ x : ℝ, ψ i.val x * φ j.val x :=
  rfl

/-- Left determinantal biorthogonal function `P_n(x)` (for `n ≥ 1`), obtained by replacing row
`n - 1` of the `n × n` moment matrix with `(φ 0 x, ..., φ (n - 1) x)`. -/
noncomputable def biorthogonalLeft (ψ φ : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 0
  else
    (Matrix.of fun i j : Fin n ↦
      if i.val + 1 < n then ∫ t : ℝ, ψ i.val t * φ j.val t else φ j.val x).det

/-- Definitional expansion of `biorthogonalLeft` for `n ≥ 1`. -/
theorem biorthogonalLeft_def (ψ φ : ℕ → ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    biorthogonalLeft ψ φ n x =
      (Matrix.of fun i j : Fin n ↦
        if i.val + 1 < n then ∫ t : ℝ, ψ i.val t * φ j.val t else φ j.val x).det :=
  ite_eq_right (by omega)

/-- Right determinantal biorthogonal function `Q_n(x)` (for `n ≥ 1`), obtained by replacing
column `n - 1` of the `n × n` moment matrix with `(ψ 0 x, ..., ψ (n - 1) x)`. -/
noncomputable def biorthogonalRight (ψ φ : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 0
  else
    (Matrix.of fun i j : Fin n ↦
      if j.val + 1 < n then ∫ t : ℝ, ψ i.val t * φ j.val t else ψ i.val x).det

/-- Definitional expansion of `biorthogonalRight` for `n ≥ 1`. -/
theorem biorthogonalRight_def (ψ φ : ℕ → ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    biorthogonalRight ψ φ n x =
      (Matrix.of fun i j : Fin n ↦
        if j.val + 1 < n then ∫ t : ℝ, ψ i.val t * φ j.val t else ψ i.val x).det :=
  ite_eq_right (by omega)

private lemma biorthogonalLeft_eq_det_submatrix_updateRow (ψ φ : ℕ → ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (x : ℝ) :
    biorthogonalLeft ψ φ n x =
      ((biorthogonalMomentMatrix ψ φ n).updateRow ⟨n - 1, by omega⟩
        (fun j : Fin n ↦ φ j.val x)).det := by
  rw [biorthogonalLeft_def ψ φ hn x]
  congr 1
  ext i j
  by_cases hi : i.val + 1 < n
  · have hne : i ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have hval : i.val = n - 1 := congrArg Fin.val h
      omega
    simp [hi, hne, biorthogonalMomentMatrix_def]
  · have heq : i = ⟨n - 1, by omega⟩ := Fin.ext (by have := i.isLt; change i.val = n - 1; omega)
    rw [heq]
    have hupd : ((biorthogonalMomentMatrix ψ φ n).updateRow ⟨n - 1, by omega⟩
        (fun j : Fin n ↦ φ j.val x)) ⟨n - 1, by omega⟩ j = φ j.val x := by
      simp [Matrix.updateRow_self]
    rw [hupd]
    have hnot' : ¬ ((⟨n - 1, by omega⟩ : Fin n).val + 1 < n) := by
      change ¬ (n - 1 + 1 < n); omega
    simp [hnot']

private lemma biorthogonalRight_eq_det_submatrix_updateCol (ψ φ : ℕ → ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (x : ℝ) :
    biorthogonalRight ψ φ n x =
      ((biorthogonalMomentMatrix ψ φ n).updateCol ⟨n - 1, by omega⟩
        (fun i : Fin n ↦ ψ i.val x)).det := by
  rw [biorthogonalRight_def ψ φ hn x]
  congr 1
  ext i j
  by_cases hj : j.val + 1 < n
  · have hne : j ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have hval : j.val = n - 1 := congrArg Fin.val h
      omega
    simp [hj, hne, biorthogonalMomentMatrix_def]
  · have heq : j = ⟨n - 1, by omega⟩ := Fin.ext (by have := j.isLt; change j.val = n - 1; omega)
    rw [heq]
    have hupd : ((biorthogonalMomentMatrix ψ φ n).updateCol ⟨n - 1, by omega⟩
        (fun i : Fin n ↦ ψ i.val x)) i ⟨n - 1, by omega⟩ = ψ i.val x := by
      simp [Matrix.updateCol_self]
    rw [hupd]
    have hnot' : ¬ ((⟨n - 1, by omega⟩ : Fin n).val + 1 < n) := by
      change ¬ (n - 1 + 1 < n); omega
    simp [hnot']

private lemma biorthogonalLeft_mul_psi_eq_sum (ψ φ : ℕ → ℝ → ℝ) {r : ℕ} (k : ℕ) (x : ℝ) :
    biorthogonalLeft ψ φ (r + 1) x * ψ k x =
      ∑ j : Fin (r + 1), ((-1 : ℝ) ^ (r + j.val) *
        ((biorthogonalMomentMatrix ψ φ (r + 1)).submatrix
          (Fin.last r).succAbove j.succAbove).det) * (ψ k x * φ j.val x) := by
  let rowIdx : Fin (r + 1) := Fin.last r
  have hrow : (⟨r.succ - 1, by omega⟩ : Fin (r + 1)) = rowIdx := Fin.ext rfl
  rw [biorthogonalLeft_eq_det_submatrix_updateRow ψ φ (by omega), hrow,
    Matrix.det_succ_row _ rowIdx, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : ((biorthogonalMomentMatrix ψ φ (r + 1)).updateRow rowIdx
      (fun c ↦ φ c.val x)).submatrix rowIdx.succAbove j.succAbove =
      (biorthogonalMomentMatrix ψ φ (r + 1)).submatrix rowIdx.succAbove j.succAbove := by
    ext a b; simp
  have hupd : ((biorthogonalMomentMatrix ψ φ (r + 1)).updateRow rowIdx
      (fun c ↦ φ c.val x)) rowIdx j = φ j.val x := by
    simp [Matrix.updateRow_self]
  rw [hsub, hupd]
  change (-1 : ℝ) ^ (rowIdx.val + j.val) * φ j.val x *
      ((biorthogonalMomentMatrix ψ φ (r + 1)).submatrix rowIdx.succAbove j.succAbove).det *
      ψ k x = _
  rw [Fin.val_last]
  ring

private lemma integrable_biorthogonalLeft_mul_psi (ψ φ : ℕ → ℝ → ℝ)
    (hψφ : ∀ i j : ℕ, Integrable (fun x : ℝ ↦ ψ i x * φ j x)) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Integrable (fun x : ℝ ↦ biorthogonalLeft ψ φ n x * ψ k x) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp_rw [biorthogonalLeft_mul_psi_eq_sum ψ φ k]
  exact integrable_finsetSum _ fun j _ ↦ (hψφ k j.val).const_mul _

private lemma integral_biorthogonalLeft_mul_psi (ψ φ : ℕ → ℝ → ℝ)
    (hψφ : ∀ i j : ℕ, Integrable (fun x : ℝ ↦ ψ i x * φ j x)) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∫ x : ℝ, biorthogonalLeft ψ φ n x * ψ k x =
      ((biorthogonalMomentMatrix ψ φ n).updateRow ⟨n - 1, by omega⟩
        (fun j : Fin n ↦ ∫ x : ℝ, ψ k x * φ j.val x)).det := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let rowIdx : Fin (r + 1) := Fin.last r
  have hrow : (⟨r.succ - 1, by omega⟩ : Fin (r + 1)) = rowIdx := Fin.ext rfl
  simp_rw [biorthogonalLeft_mul_psi_eq_sum ψ φ k]
  rw [integral_finsetSum _ fun j _ ↦ (hψφ k j.val).const_mul _]
  simp_rw [integral_const_mul]
  rw [hrow, Matrix.det_succ_row ((biorthogonalMomentMatrix ψ φ r.succ).updateRow rowIdx
    (fun j ↦ ∫ x : ℝ, ψ k x * φ j.val x)) rowIdx]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub_int : ((biorthogonalMomentMatrix ψ φ (r + 1)).updateRow rowIdx
      (fun c ↦ ∫ t : ℝ, ψ k t * φ c.val t)).submatrix rowIdx.succAbove j.succAbove =
      (biorthogonalMomentMatrix ψ φ (r + 1)).submatrix rowIdx.succAbove j.succAbove := by
    ext a b; simp
  have hupd_int : ((biorthogonalMomentMatrix ψ φ r.succ).updateRow rowIdx
      (fun c ↦ ∫ t : ℝ, ψ k t * φ c.val t)) rowIdx j = ∫ t : ℝ, ψ k t * φ j.val t := by
    simp [Matrix.updateRow_self]
  rw [hsub_int, hupd_int]
  change ((-1 : ℝ) ^ (r + j.val) *
      ((biorthogonalMomentMatrix ψ φ (r + 1)).submatrix rowIdx.succAbove j.succAbove).det) *
      (∫ x : ℝ, ψ k x * φ j.val x) =
    (-1 : ℝ) ^ (rowIdx.val + j.val) * (∫ t : ℝ, ψ k t * φ j.val t) *
      ((biorthogonalMomentMatrix ψ φ r.succ).submatrix rowIdx.succAbove j.succAbove).det
  rw [Fin.val_last]
  ring

/-- Inner product of `biorthogonalLeft ψ φ n` against `ψ k` for `k < n`: vanishes for `k < n - 1`
and equals `(biorthogonalMomentMatrix ψ φ n).det` when `k = n - 1`. -/
theorem integral_biorthogonalLeft_mul_psi_eq {n : ℕ} (ψ φ : ℕ → ℝ → ℝ)
    (hψφ : ∀ i j : ℕ, Integrable (fun x : ℝ ↦ ψ i x * φ j x)) (hn : 1 ≤ n) {k : ℕ}
    (hk : k < n) :
    ∫ x : ℝ, biorthogonalLeft ψ φ n x * ψ k x =
      if k = n - 1 then (biorthogonalMomentMatrix ψ φ n).det else 0 := by
  rw [integral_biorthogonalLeft_mul_psi ψ φ hψφ hn k]
  by_cases hkn : k = n - 1
  · subst hkn
    rw [ite_eq_left rfl]
    congr 1
    ext i j
    by_cases hi : i = ⟨n - 1, by omega⟩
    · rw [hi]; simp [Matrix.updateRow_self, biorthogonalMomentMatrix_def]
    · simp [Matrix.updateRow_ne hi]
  · rw [ite_eq_right hkn]
    have hne : (⟨k, hk⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      intro h; exact hkn (congrArg Fin.val h)
    refine Matrix.det_zero_of_row_eq hne ?_
    ext j
    simp [Matrix.updateRow_ne hne, Matrix.updateRow_self, biorthogonalMomentMatrix_def]

/-- **General Biorthogonality Theorem**:
for `n, m ≥ 1`, `∫ x : ℝ, P_n(x) * Q_m(x) = H_n * (if n = m then 1 else 0)` where
`H_n = (biorthogonalMomentMatrix ψ φ (n - 1)).det * (biorthogonalMomentMatrix ψ φ n).det`. -/
theorem biorthogonal_integral_eq (ψ φ : ℕ → ℝ → ℝ)
    (hψφ : ∀ i j : ℕ, Integrable (fun x : ℝ ↦ ψ i x * φ j x)) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∫ x : ℝ, biorthogonalLeft ψ φ n x * biorthogonalRight ψ φ m x =
      ((biorthogonalMomentMatrix ψ φ (n - 1)).det * (biorthogonalMomentMatrix ψ φ n).det) *
        (if n = m then 1 else 0) := by
  wlog hnm : m ≤ n generalizing n m ψ φ
  · have hmn : n ≤ m := le_of_not_ge hnm
    have hswapL : ∀ (k : ℕ) (hk : 1 ≤ k) (x : ℝ),
        biorthogonalRight ψ φ k x = biorthogonalLeft φ ψ k x := by
      intro k hk x
      rw [biorthogonalRight_def ψ φ hk x, biorthogonalLeft_def φ ψ hk x, ← Matrix.det_transpose]
      congr 1
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      simp_rw [mul_comm (ψ j.val _)]
    have hswapR : ∀ (k : ℕ) (hk : 1 ≤ k) (x : ℝ),
        biorthogonalLeft ψ φ k x = biorthogonalRight φ ψ k x := by
      intro k hk x
      rw [biorthogonalLeft_def ψ φ hk x, biorthogonalRight_def φ ψ hk x, ← Matrix.det_transpose]
      congr 1
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      simp_rw [mul_comm (φ i.val _)]
    have hψφ' : ∀ i j : ℕ, Integrable (fun x : ℝ ↦ φ i x * ψ j x) := fun i j ↦ by
      simpa only [mul_comm] using hψφ j i
    have hsymm := this φ ψ hψφ' hm hn hmn
    have hcongr : ∫ x : ℝ, biorthogonalLeft ψ φ n x * biorthogonalRight ψ φ m x =
        ∫ x : ℝ, biorthogonalLeft φ ψ m x * biorthogonalRight φ ψ n x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hswapL m hm x, hswapR n hn x, mul_comm]
    rw [hcongr, hsymm]
    by_cases heq : n = m
    · subst heq
      simp only [↓reduceIte, mul_one]
      have hdet_eq : ∀ k : ℕ,
          (biorthogonalMomentMatrix φ ψ k).det = (biorthogonalMomentMatrix ψ φ k).det := fun k ↦ by
        rw [← Matrix.det_transpose]
        congr 1
        ext i j
        simp [biorthogonalMomentMatrix_def, mul_comm]
      rw [hdet_eq (n - 1), hdet_eq n]
    · have heq' : m ≠ n := Ne.symm heq
      simp [heq, heq']
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let colIdx : Fin (r + 1) := Fin.last r
  have hcol : (⟨r.succ - 1, by omega⟩ : Fin (r + 1)) = colIdx := Fin.ext rfl
  simp_rw [biorthogonalRight_eq_det_submatrix_updateCol ψ φ hm, hcol]
  have hcol_det : ∀ x : ℝ,
      ((biorthogonalMomentMatrix ψ φ r.succ).updateCol colIdx (fun s ↦ ψ s.val x)).det =
        ∑ i : Fin r.succ, (-1 : ℝ) ^ (i.val + colIdx.val) * ψ i.val x *
          ((biorthogonalMomentMatrix ψ φ r.succ).submatrix i.succAbove colIdx.succAbove).det :=
    fun x ↦ by
      rw [Matrix.det_succ_column _ colIdx]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : ((biorthogonalMomentMatrix ψ φ r.succ).updateCol colIdx
          (fun s ↦ ψ s.val x)).submatrix i.succAbove colIdx.succAbove =
          (biorthogonalMomentMatrix ψ φ r.succ).submatrix i.succAbove colIdx.succAbove := by
        ext a b
        simp
      have hupd : ((biorthogonalMomentMatrix ψ φ r.succ).updateCol colIdx
          (fun s ↦ ψ s.val x)) i colIdx = ψ i.val x := by
        simp [Matrix.updateCol_self]
      rw [hsub, hupd]
  simp_rw [hcol_det, Finset.mul_sum]
  rw [integral_finsetSum]
  · have hterm_int : ∀ i : Fin (r + 1),
        ∫ x : ℝ, biorthogonalLeft ψ φ n x *
          ((-1 : ℝ) ^ (i.val + colIdx.val) * ψ i.val x *
            ((biorthogonalMomentMatrix ψ φ (r + 1)).submatrix
              i.succAbove colIdx.succAbove).det) =
          ((-1 : ℝ) ^ (i.val + colIdx.val) *
            ((biorthogonalMomentMatrix ψ φ (r + 1)).submatrix i.succAbove colIdx.succAbove).det) *
            (if i.val = n - 1 then (biorthogonalMomentMatrix ψ φ n).det else 0) := by
      intro i
      have hfactor : (fun x : ℝ ↦ biorthogonalLeft ψ φ n x *
          ((-1 : ℝ) ^ (i.val + colIdx.val) * ψ i.val x *
            ((biorthogonalMomentMatrix ψ φ r.succ).submatrix
              i.succAbove colIdx.succAbove).det)) =
          fun x : ℝ ↦ ((-1 : ℝ) ^ (i.val + colIdx.val) *
            ((biorthogonalMomentMatrix ψ φ r.succ).submatrix i.succAbove colIdx.succAbove).det) *
            (biorthogonalLeft ψ φ n x * ψ i.val x) := by
        ext x; ring
      rw [hfactor, integral_const_mul,
        integral_biorthogonalLeft_mul_psi_eq ψ φ hψφ hn (lt_of_lt_of_le i.isLt hnm)]
    simp_rw [hterm_int]
    by_cases heq : n = r + 1
    · subst heq
      rw [ite_eq_left rfl, mul_one]
      rw [Finset.sum_eq_single colIdx]
      · simp only [colIdx, Fin.val_last, Nat.add_sub_cancel, ↓reduceIte]
        have hpow : (-1 : ℝ) ^ (r + r) = 1 := by
          rw [← two_mul, pow_mul, neg_one_sq, one_pow]
        have hsub_eq : ((biorthogonalMomentMatrix ψ φ (r + 1)).submatrix
            colIdx.succAbove colIdx.succAbove).det =
            (biorthogonalMomentMatrix ψ φ r).det := by
          congr 1
          ext a b
          simp [colIdx, Matrix.submatrix_apply, biorthogonalMomentMatrix_def]
        rw [hpow, one_mul, hsub_eq, Nat.add_sub_cancel, mul_comm]
      · intro i _ hne
        have hne_val : i.val ≠ r := fun h ↦ hne (Fin.ext h)
        simp [hne_val]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right heq, mul_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hlt : i.val < n - 1 := by have := i.isLt; omega
      simp [hlt.ne]
  · intro i _
    have hfactor : (fun x : ℝ ↦ biorthogonalLeft ψ φ n x *
        ((-1 : ℝ) ^ (i.val + colIdx.val) * ψ i.val x *
          ((biorthogonalMomentMatrix ψ φ r.succ).submatrix i.succAbove colIdx.succAbove).det)) =
        fun x : ℝ ↦ ((-1 : ℝ) ^ (i.val + colIdx.val) *
          ((biorthogonalMomentMatrix ψ φ r.succ).submatrix i.succAbove colIdx.succAbove).det) *
          (biorthogonalLeft ψ φ n x * ψ i.val x) := by
      ext x; ring
    rw [hfactor]
    exact (integrable_biorthogonalLeft_mul_psi ψ φ hψφ hn i.val).const_mul _

/-- Brownian specialization `P_n(x)` with
`ψ_i(x) = brownianKernel (α i) x t` and `φ_j(x) = brownianKernel x (β j) (2 * T - t)`. -/
noncomputable def brownianBiorthogonalLeft (α β : ℕ → ℝ) (t T : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  biorthogonalLeft (fun i y ↦ brownianKernel (α i) y t)
    (fun j y ↦ brownianKernel y (β j) (2 * T - t)) n x

/-- Definitional expansion of `brownianBiorthogonalLeft`. -/
theorem brownianBiorthogonalLeft_def (α β : ℕ → ℝ) (t T : ℝ) (n : ℕ) (x : ℝ) :
    brownianBiorthogonalLeft α β t T n x =
      biorthogonalLeft (fun i y ↦ brownianKernel (α i) y t)
        (fun j y ↦ brownianKernel y (β j) (2 * T - t)) n x := rfl

/-- Brownian specialization `Q_n(x)` with
`ψ_i(x) = brownianKernel (α i) x t` and `φ_j(x) = brownianKernel x (β j) (2 * T - t)`. -/
noncomputable def brownianBiorthogonalRight (α β : ℕ → ℝ) (t T : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  biorthogonalRight (fun i y ↦ brownianKernel (α i) y t)
    (fun j y ↦ brownianKernel y (β j) (2 * T - t)) n x

/-- Definitional expansion of `brownianBiorthogonalRight`. -/
theorem brownianBiorthogonalRight_def (α β : ℕ → ℝ) (t T : ℝ) (n : ℕ) (x : ℝ) :
    brownianBiorthogonalRight α β t T n x =
      biorthogonalRight (fun i y ↦ brownianKernel (α i) y t)
        (fun j y ↦ brownianKernel y (β j) (2 * T - t)) n x := rfl

/-- **Brownian Biorthogonality Theorem**: orthogonality of the Brownian biorthogonal functions
`P_n` and `Q_m` with `H_n = det(p(α_i, β_j; 2T))_{n-1} * det(p(α_i, β_j; 2T))_n`. -/
theorem brownianBiorthogonal_integral_eq (α β : ℕ → ℝ) {t T : ℝ} (ht : 0 < t)
    (htT : t < 2 * T) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∫ x : ℝ, brownianBiorthogonalLeft α β t T n x * brownianBiorthogonalRight α β t T m x =
      ((Matrix.of fun i j : Fin (n - 1) ↦ brownianKernel (α i.val) (β j.val) (2 * T)).det *
        (Matrix.of fun i j : Fin n ↦ brownianKernel (α i.val) (β j.val) (2 * T)).det) *
        (if n = m then 1 else 0) := by
  have h2T : 0 < 2 * T - t := sub_pos.mpr htT
  have h := biorthogonal_integral_eq
    (fun i y ↦ brownianKernel (α i) y t)
    (fun j y ↦ brownianKernel y (β j) (2 * T - t))
    (fun i j ↦ by
      simpa using integrable_pow_mul_brownianKernel_mul_brownianKernel 0 (α i) (β j) ht h2T)
    hn hm
  simp only [brownianBiorthogonalLeft_def, brownianBiorthogonalRight_def]
  rw [h]
  have hmat : ∀ k : ℕ,
      biorthogonalMomentMatrix (fun i y ↦ brownianKernel (α i) y t)
        (fun j y ↦ brownianKernel y (β j) (2 * T - t)) k =
        Matrix.of fun i j : Fin k ↦ brownianKernel (α i.val) (β j.val) (2 * T) := fun k ↦ by
    ext i j
    simp only [biorthogonalMomentMatrix_def, Matrix.of_apply]
    rw [integral_brownianKernel_mul_brownianKernel (α i.val) (β j.val) ht h2T, add_sub_cancel]
  rw [hmat (n - 1), hmat n]

/-- Non-vacuity witness for Brownian biorthogonality: at `n = m = 1`, `t = 1`, `T = 1`, the
normalization constant `H_1` is strictly positive. -/
theorem brownianBiorthogonal_integral_pos_one (α β : ℕ → ℝ) :
    0 < ∫ x : ℝ, brownianBiorthogonalLeft α β 1 1 1 x *
        brownianBiorthogonalRight α β 1 1 1 x := by
  rw [brownianBiorthogonal_integral_eq α β (t := 1) (T := 1) one_pos (by norm_num) le_rfl le_rfl]
  simp only [Matrix.det_unique, Fin.default_eq_zero, Fin.val_zero, Matrix.of_apply,
    ↓reduceIte, mul_one]
  simpa using brownianKernel_pos (α 0) (β 0) (by norm_num)

end Biorthogonal

section MixedMultipleOrthogonal

/-- Prefix sum `∑_{i < k} a i` of block multiplicities. -/
def blockSum (k : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, a i

/-- Definitional equation for `blockSum`. -/
theorem blockSum_def (k : ℕ) (a : ℕ → ℕ) :
    blockSum k a = ∑ i ∈ Finset.range k, a i := rfl

@[simp]
theorem blockSum_zero (a : ℕ → ℕ) : blockSum 0 a = 0 := by simp [blockSum]

theorem blockSum_succ (k : ℕ) (a : ℕ → ℕ) :
    blockSum (k + 1) a = blockSum k a + a k :=
  Finset.sum_range_succ a k

private lemma blockSum_mono {a : ℕ → ℕ} {i j : ℕ} (hij : i ≤ j) :
    blockSum i a ≤ blockSum j a :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hij)

/-- Block-and-offset index `(j, p)` corresponding to flattened index `i < blockSum K a`. -/
def blockOf : ℕ → (ℕ → ℕ) → ℕ → ℕ × ℕ
  | 0, _, i => (0, i)
  | K + 1, a, i =>
    if i < blockSum K a then blockOf K a i
    else (K, i - blockSum K a)

/-- Specification of `blockOf`: for any `i < blockSum K a`, `blockOf K a i = (j, p)` satisfies
`j < K`, `p < a j`, and `i = blockSum j a + p`. -/
theorem blockOf_spec (a : ℕ → ℕ) :
    ∀ (K i : ℕ), i < blockSum K a →
      let p := blockOf K a i
      p.1 < K ∧ p.2 < a p.1 ∧ i = blockSum p.1 a + p.2 := by
  intro K
  induction K with
  | zero => intro i hi; simp at hi
  | succ K ih =>
    intro i hi
    rw [blockSum_succ] at hi
    by_cases hlt : i < blockSum K a
    · have hrec : blockOf (K + 1) a i = blockOf K a i := ite_eq_left hlt
      obtain ⟨h1, h2, h3⟩ := ih i hlt
      rw [hrec]
      exact ⟨by omega, h2, h3⟩
    · have hrec : blockOf (K + 1) a i = (K, i - blockSum K a) := ite_eq_right hlt
      rw [hrec]
      dsimp only
      exact ⟨Nat.lt_succ_self K, by omega, by omega⟩

/-- Inverse evaluation of `blockOf` on block-offset coordinates `(j, p)` with `j < K` and
`p < a j`. -/
theorem blockOf_eq_pair {a : ℕ → ℕ} {K j p : ℕ} (hj : j < K) (hp : p < a j) :
    blockOf K a (blockSum j a + p) = (j, p) := by
  have hlt : blockSum j a + p < blockSum K a := by
    have h1 : blockSum (j + 1) a ≤ blockSum K a := blockSum_mono (by omega)
    rw [blockSum_succ] at h1
    omega
  obtain ⟨_, _, h3⟩ := blockOf_spec a K (blockSum j a + p) hlt
  set q := blockOf K a (blockSum j a + p)
  have hord : q.1 = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt_q | hgt_q
    · have hle : blockSum (q.1 + 1) a ≤ blockSum j a := blockSum_mono (by omega)
      rw [blockSum_succ] at hle
      omega
    · have hle : blockSum (j + 1) a ≤ blockSum q.1 a := blockSum_mono (by omega)
      rw [blockSum_succ] at hle
      omega
  have hsub : q.2 = p := by
    rw [hord] at h3
    omega
  exact Prod.ext hord hsub

/-- Left determinantal confluent mixed multiple orthogonal polynomial
`P_{\vec{a} - e_{k-1}, \vec{b}}(x)` with left weights `wL : ℕ → ℝ → ℝ`, right weights
`wR : ℕ → ℝ → ℝ`, and block multiplicities `a : ℕ → ℕ` (on `0, ..., k - 1`) and `b : ℕ → ℕ`
(on `0, ..., l - 1`). -/
noncomputable def mixedMultipleOrthoP (k l : ℕ) (a b : ℕ → ℕ) (wL wR : ℕ → ℝ → ℝ)
    (x : ℝ) : ℝ :=
  if k = 0 ∨ blockSum k a = 0 then 0
  else
    let N := blockSum k a
    (Matrix.of fun r c : Fin N ↦
      let rc := blockOf l b c.val
      if r.val + 1 < N then
        let rr := blockOf k a r.val
        ∫ t : ℝ, (wL rr.1 t * t ^ rr.2) * (wR rc.1 t * t ^ rc.2)
      else
        wR rc.1 x * x ^ rc.2).det

/-- Definitional expansion of `mixedMultipleOrthoP`. -/
theorem mixedMultipleOrthoP_def (k l : ℕ) (a b : ℕ → ℕ) (wL wR : ℕ → ℝ → ℝ) (x : ℝ) :
    mixedMultipleOrthoP k l a b wL wR x =
      if k = 0 ∨ blockSum k a = 0 then 0
      else
        let N := blockSum k a
        (Matrix.of fun r c : Fin N ↦
          let rc := blockOf l b c.val
          if r.val + 1 < N then
            let rr := blockOf k a r.val
            ∫ t : ℝ, (wL rr.1 t * t ^ rr.2) * (wR rc.1 t * t ^ rc.2)
          else
            wR rc.1 x * x ^ rc.2).det := rfl

/-- Right determinantal confluent mixed multiple orthogonal polynomial
`Q_{\vec{a}, \vec{b} - e_{l-1}}(x)` with column `N - 1` replaced by `(wL j x * x ^ p)` across
the left blocks. -/
noncomputable def mixedMultipleOrthoQ (k l : ℕ) (a b : ℕ → ℕ) (wL wR : ℕ → ℝ → ℝ)
    (x : ℝ) : ℝ :=
  if l = 0 ∨ blockSum l b = 0 then 0
  else
    let N := blockSum l b
    (Matrix.of fun r c : Fin N ↦
      let rr := blockOf k a r.val
      if c.val + 1 < N then
        let rc := blockOf l b c.val
        ∫ t : ℝ, (wL rr.1 t * t ^ rr.2) * (wR rc.1 t * t ^ rc.2)
      else
        wL rr.1 x * x ^ rr.2).det

/-- Definitional expansion of `mixedMultipleOrthoQ`. -/
theorem mixedMultipleOrthoQ_def (k l : ℕ) (a b : ℕ → ℕ) (wL wR : ℕ → ℝ → ℝ) (x : ℝ) :
    mixedMultipleOrthoQ k l a b wL wR x =
      if l = 0 ∨ blockSum l b = 0 then 0
      else
        let N := blockSum l b
        (Matrix.of fun r c : Fin N ↦
          let rr := blockOf k a r.val
          if c.val + 1 < N then
            let rc := blockOf l b c.val
            ∫ t : ℝ, (wL rr.1 t * t ^ rr.2) * (wR rc.1 t * t ^ rc.2)
          else
            wL rr.1 x * x ^ rr.2).det := rfl

/-- Brownian-kernel specialization of `mixedMultipleOrthoP`, taking left weights
`wL j x := brownianKernel (α j) x t` and right weights
`wR m x := brownianKernel x (β m) (2 * T - t)`. -/
noncomputable def brownianMixedOrthoP (k l : ℕ) (a b : ℕ → ℕ) (α β : ℕ → ℝ) (t T : ℝ)
    (x : ℝ) : ℝ :=
  mixedMultipleOrthoP k l a b (fun j y ↦ brownianKernel (α j) y t)
    (fun m y ↦ brownianKernel y (β m) (2 * T - t)) x

/-- Definitional expansion of `brownianMixedOrthoP`. -/
theorem brownianMixedOrthoP_def (k l : ℕ) (a b : ℕ → ℕ) (α β : ℕ → ℝ) (t T x : ℝ) :
    brownianMixedOrthoP k l a b α β t T x =
      mixedMultipleOrthoP k l a b (fun j y ↦ brownianKernel (α j) y t)
        (fun m y ↦ brownianKernel y (β m) (2 * T - t)) x := rfl

/-- Brownian-kernel specialization of `mixedMultipleOrthoQ`. -/
noncomputable def brownianMixedOrthoQ (k l : ℕ) (a b : ℕ → ℕ) (α β : ℕ → ℝ) (t T : ℝ)
    (x : ℝ) : ℝ :=
  mixedMultipleOrthoQ k l a b (fun j y ↦ brownianKernel (α j) y t)
    (fun m y ↦ brownianKernel y (β m) (2 * T - t)) x

/-- Definitional expansion of `brownianMixedOrthoQ`. -/
theorem brownianMixedOrthoQ_def (k l : ℕ) (a b : ℕ → ℕ) (α β : ℕ → ℝ) (t T x : ℝ) :
    brownianMixedOrthoQ k l a b α β t T x =
      mixedMultipleOrthoQ k l a b (fun j y ↦ brownianKernel (α j) y t)
        (fun m y ↦ brownianKernel y (β m) (2 * T - t)) x := rfl

/-- **Repaired left confluent mixed multiple orthogonality**:
when `1 ≤ k`, `1 ≤ blockSum k a`, and `(j, p)` precedes the last row `(k - 1, a (k - 1) - 1)`
(i.e. `j < k - 1 ∧ p < a j`, or `j = k - 1 ∧ p + 1 < a (k - 1)`),
`∫ x : ℝ, mixedMultipleOrthoP k l a b wL wR x * (wL j x * x ^ p) = 0`. -/
theorem mixedMultipleOrthoP_integral_eq_zero {k l : ℕ} (hk : 1 ≤ k) (a b : ℕ → ℕ)
    (hN : 1 ≤ blockSum k a) (wL wR : ℕ → ℝ → ℝ)
    (hw : ∀ j p m q : ℕ, Integrable (fun x : ℝ ↦ (wL j x * x ^ p) * (wR m x * x ^ q)))
    {j p : ℕ} (hj : j < k) (hp : p < a j) (hnotlast : blockSum j a + p + 1 < blockSum k a) :
    ∫ x : ℝ, mixedMultipleOrthoP k l a b wL wR x * (wL j x * x ^ p) = 0 := by
  let ψ : ℕ → ℝ → ℝ := fun r x ↦ let rr := blockOf k a r; wL rr.1 x * x ^ rr.2
  let φ : ℕ → ℝ → ℝ := fun c x ↦ let rc := blockOf l b c; wR rc.1 x * x ^ rc.2
  have hψφ : ∀ r c : ℕ, Integrable (fun x : ℝ ↦ ψ r x * φ c x) := fun r c ↦ hw _ _ _ _
  let N := blockSum k a
  have hP_eq : ∀ x : ℝ, mixedMultipleOrthoP k l a b wL wR x = biorthogonalLeft ψ φ N x := fun x ↦ by
    rw [mixedMultipleOrthoP_def, ite_eq_right (by omega : ¬ (k = 0 ∨ N = 0)),
      biorthogonalLeft_def ψ φ hN x]
  simp_rw [hP_eq]
  have hrow_idx : blockSum j a + p < N := by omega
  have hrow_psi : ∀ x : ℝ, wL j x * x ^ p = ψ (blockSum j a + p) x := fun x ↦ by
    simp [ψ, blockOf_eq_pair hj hp]
  simp_rw [hrow_psi]
  rw [integral_biorthogonalLeft_mul_psi_eq ψ φ hψφ hN hrow_idx]
  exact ite_eq_right (by omega)

/-- **Repaired right confluent mixed multiple orthogonality**:
when `1 ≤ l`, `1 ≤ blockSum l b`, and `(m, q)` precedes the last column `(l - 1, b (l - 1) - 1)`,
`∫ x : ℝ, mixedMultipleOrthoQ k l a b wL wR x * (wR m x * x ^ q) = 0`. -/
theorem mixedMultipleOrthoQ_integral_eq_zero {k l : ℕ} (hl : 1 ≤ l) (a b : ℕ → ℕ)
    (hN : 1 ≤ blockSum l b) (wL wR : ℕ → ℝ → ℝ)
    (hw : ∀ j p m q : ℕ, Integrable (fun x : ℝ ↦ (wL j x * x ^ p) * (wR m x * x ^ q)))
    {m q : ℕ} (hm : m < l) (hq : q < b m) (hnotlast : blockSum m b + q + 1 < blockSum l b) :
    ∫ x : ℝ, mixedMultipleOrthoQ k l a b wL wR x * (wR m x * x ^ q) = 0 := by
  let ψ : ℕ → ℝ → ℝ := fun r x ↦ let rr := blockOf k a r; wL rr.1 x * x ^ rr.2
  let φ : ℕ → ℝ → ℝ := fun c x ↦ let rc := blockOf l b c; wR rc.1 x * x ^ rc.2
  have hφψ : ∀ c r : ℕ, Integrable (fun x : ℝ ↦ φ c x * ψ r x) := fun c r ↦ by
    simpa only [mul_comm] using hw _ _ _ _
  let N := blockSum l b
  have hQ_eq : ∀ x : ℝ, mixedMultipleOrthoQ k l a b wL wR x = biorthogonalLeft φ ψ N x := fun x ↦ by
    rw [mixedMultipleOrthoQ_def, ite_eq_right (by omega : ¬ (l = 0 ∨ N = 0)),
      biorthogonalLeft_def φ ψ hN x, ← Matrix.det_transpose]
    congr 1
    ext c r
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    split_ifs with h1
    · exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ mul_comm _ _)
    · rfl
  simp_rw [hQ_eq]
  have hcol_idx : blockSum m b + q < N := by omega
  have hcol_phi : ∀ x : ℝ, wR m x * x ^ q = φ (blockSum m b + q) x := fun x ↦ by
    simp [φ, blockOf_eq_pair hm hq]
  simp_rw [hcol_phi]
  rw [integral_biorthogonalLeft_mul_psi_eq φ ψ hφψ hN hcol_idx]
  exact ite_eq_right (by omega)

private lemma integrable_brownian_pow_prod (α β : ℕ → ℝ) {t T : ℝ} (ht : 0 < t)
    (htT : t < 2 * T) (j' p' m' q' : ℕ) :
    Integrable (fun x : ℝ ↦ (brownianKernel (α j') x t * x ^ p') *
      (brownianKernel x (β m') (2 * T - t) * x ^ q')) := by
  have heq : (fun x : ℝ ↦ (brownianKernel (α j') x t * x ^ p') *
      (brownianKernel x (β m') (2 * T - t) * x ^ q')) =
      fun x : ℝ ↦ x ^ (p' + q') * brownianKernel (α j') x t *
        brownianKernel x (β m') (2 * T - t) := by
    ext x; rw [pow_add]; ring
  rw [heq]
  exact integrable_pow_mul_brownianKernel_mul_brownianKernel (p' + q') (α j') (β m') ht
    (sub_pos.mpr htT)

/-- Brownian-kernel specialization of `mixedMultipleOrthoP_integral_eq_zero`:
left orthogonality holds unconditionally for all `j, p` preceding the last row when `0 < t < 2 * T`.
-/
theorem brownianMixedOrthoP_integral_eq_zero {k l : ℕ} (hk : 1 ≤ k) (a b : ℕ → ℕ)
    (hN : 1 ≤ blockSum k a) (α β : ℕ → ℝ) {t T : ℝ} (ht : 0 < t) (htT : t < 2 * T)
    {j p : ℕ} (hj : j < k) (hp : p < a j) (hnotlast : blockSum j a + p + 1 < blockSum k a) :
    ∫ x : ℝ, brownianMixedOrthoP k l a b α β t T x *
        (brownianKernel (α j) x t * x ^ p) = 0 := by
  simp_rw [brownianMixedOrthoP_def]
  exact mixedMultipleOrthoP_integral_eq_zero hk a b hN _ _
    (integrable_brownian_pow_prod α β ht htT) hj hp hnotlast

/-- Brownian-kernel specialization of `mixedMultipleOrthoQ_integral_eq_zero`. -/
theorem brownianMixedOrthoQ_integral_eq_zero {k l : ℕ} (hl : 1 ≤ l) (a b : ℕ → ℕ)
    (hN : 1 ≤ blockSum l b) (α β : ℕ → ℝ) {t T : ℝ} (ht : 0 < t) (htT : t < 2 * T)
    {m q : ℕ} (hm : m < l) (hq : q < b m) (hnotlast : blockSum m b + q + 1 < blockSum l b) :
    ∫ x : ℝ, brownianMixedOrthoQ k l a b α β t T x *
        (brownianKernel x (β m) (2 * T - t) * x ^ q) = 0 := by
  simp_rw [brownianMixedOrthoQ_def]
  exact mixedMultipleOrthoQ_integral_eq_zero hl a b hN _ _
    (integrable_brownian_pow_prod α β ht htT) hm hq hnotlast

/-- **Erratum counterexample for `P`**: for `k = 1, l = 1, a 0 = 1, b 0 = 1` and Gaussian weights
`wL _ x = brownianKernel 0 x 1`, `wR _ x = brownianKernel x 0 1`, the source paper's printed
claim that orthogonality holds up to `p = a 0 - 1 = 0` for the last block `j = 0` fails:
the integral against `wL 0 x * x ^ 0` equals `brownianKernel 0 0 2 = (2 * Real.sqrt Real.pi)⁻¹ ≠ 0`.
-/
theorem mixedMultipleOrthoP_last_ne_zero :
    let a : ℕ → ℕ := fun _ ↦ 1
    let b : ℕ → ℕ := fun _ ↦ 1
    let wL : ℕ → ℝ → ℝ := fun _ x ↦ brownianKernel 0 x 1
    let wR : ℕ → ℝ → ℝ := fun _ x ↦ brownianKernel x 0 1
    ∫ x : ℝ, mixedMultipleOrthoP 1 1 a b wL wR x * (wL 0 x * x ^ 0) ≠ 0 := by
  intro a b wL wR
  have hN : blockSum 1 a = 1 := by simp [blockSum, a]
  have hP : ∀ x : ℝ, mixedMultipleOrthoP 1 1 a b wL wR x = brownianKernel x 0 1 := fun x ↦ by
    rw [mixedMultipleOrthoP_def, ite_eq_right (by omega : ¬ (1 = 0 ∨ blockSum 1 a = 0))]
    rw [← Matrix.det_submatrix_equiv_self (finCongr hN).symm]
    rw [Matrix.det_unique]
    simp [hN, blockOf, wR]
  have hfun : (fun x : ℝ ↦ mixedMultipleOrthoP 1 1 a b wL wR x * (wL 0 x * x ^ 0)) =
      fun x : ℝ ↦ brownianKernel 0 x 1 * brownianKernel x 0 1 := by
    ext x
    rw [hP x, pow_zero, mul_one, mul_comm]
  rw [hfun, integral_brownianKernel_mul_brownianKernel 0 0 one_pos one_pos]
  exact (brownianKernel_pos 0 0 (by norm_num)).ne'

/-- **Erratum counterexample for `Q`**: symmetrically, for `k = 1, l = 1, a 0 = 1, b 0 = 1`
and Gaussian weights, orthogonality of `Q` at `m = 0, q = b 0 - 1 = 0` also fails. -/
theorem mixedMultipleOrthoQ_last_ne_zero :
    let a : ℕ → ℕ := fun _ ↦ 1
    let b : ℕ → ℕ := fun _ ↦ 1
    let wL : ℕ → ℝ → ℝ := fun _ x ↦ brownianKernel 0 x 1
    let wR : ℕ → ℝ → ℝ := fun _ x ↦ brownianKernel x 0 1
    ∫ x : ℝ, mixedMultipleOrthoQ 1 1 a b wL wR x * (wR 0 x * x ^ 0) ≠ 0 := by
  intro a b wL wR
  have hN : blockSum 1 b = 1 := by simp [blockSum, b]
  have hQ : ∀ x : ℝ, mixedMultipleOrthoQ 1 1 a b wL wR x = brownianKernel 0 x 1 := fun x ↦ by
    rw [mixedMultipleOrthoQ_def, ite_eq_right (by omega : ¬ (1 = 0 ∨ blockSum 1 b = 0))]
    rw [← Matrix.det_submatrix_equiv_self (finCongr hN).symm]
    rw [Matrix.det_unique]
    simp [hN, blockOf, wL]
  have hfun : (fun x : ℝ ↦ mixedMultipleOrthoQ 1 1 a b wL wR x * (wR 0 x * x ^ 0)) =
      fun x : ℝ ↦ brownianKernel 0 x 1 * brownianKernel x 0 1 := by
    ext x
    rw [hQ x, pow_zero, mul_one]
  rw [hfun, integral_brownianKernel_mul_brownianKernel 0 0 one_pos one_pos]
  exact (brownianKernel_pos 0 0 (by norm_num)).ne'

end MixedMultipleOrthogonal

end NonIntersectingWalks

end Papers.arxiv_2404_00281
