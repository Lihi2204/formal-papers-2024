/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2404_00281.ViciousWalkersOPUC

import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# Unit-Circle Contour Integrals and Orthogonal Polynomials on the Unit Circle

Formalization of Proposition 2.8 (`\label{prop2.8}`, lines 285–309) of Zong-Jun Yao and
Shi-Hao Li, *Non-intersecting path explanation for block Pfaffians and applications into
skew-orthogonal polynomials* (`arXiv:2404.00281v1`,
`stembridge_Mar29.tex`):

1. **Unit-circle contour integral representation of binomial coefficients**:
   `NonIntersectingWalks.binomial_eq_circleIntegral` showing that
   `(2 * π * I)⁻¹ * ∮ z in C(0, 1), (1 + z) ^ (2 * T) * z ^ (-(T : ℤ) - k - 1)` equals
   `Nat.choose (2 * T) ((T : ℤ) + k).toNat` for `0 ≤ (T : ℤ) + k` and `0` otherwise.
2. **Toeplitz moment matrix and OPUC determinantal polynomials**:
   `NonIntersectingWalks.toeplitzMomentMatrix`, `NonIntersectingWalks.opucDetPoly`,
   orthogonality against monomials `star (z ^ k)` (`NonIntersectingWalks.opucDetPoly_integral_eq`),
   Hermitian symmetry for real-valued weights on the unit circle
   (`NonIntersectingWalks.toeplitzMomentMatrix_conjTranspose_eq`), and full OPUC orthogonality
   `NonIntersectingWalks.opucDetPoly_integral_mul_star_eq` yielding
   `(2 * π * I)⁻¹ * ∮ z in C(0, 1), P_n(z) * star (P_m(z)) * ω(z) * z⁻¹ = H_n * δ_{n,m}`
   with `H_n = (toeplitzMomentMatrix ω n).det * (toeplitzMomentMatrix ω (n + 1)).det`.
3. **Vicious-walkers weight specialization (`ω_T(z) = (1 + z) ^ (2 * T) * z ^ (-T)`)**:
   continuity and real-valuedness on `Metric.sphere 0 1`, Toeplitz moment identification with
   `Nat.choose (2 * T) (T + k - j)`, full unit-circle orthogonality
   (`NonIntersectingWalks.opucDetPoly_viciousWalkersWeight_integral_mul_star_eq`), bridge to
   the vicious-walker non-intersecting path count determinant from
   `Papers.arxiv_2404_00281.ViciousWalkersOPUC`, and a concrete `T = 1, n = 1` non-vanishing
   witness (`H_1 = 6 ≠ 0`).

## Main declarations

* `NonIntersectingWalks.binomial_eq_circleIntegral`
* `NonIntersectingWalks.toeplitzMomentMatrix`, `NonIntersectingWalks.toeplitzMomentMatrix_def`,
  `NonIntersectingWalks.toeplitzMomentMatrix_conjTranspose_eq`,
  `NonIntersectingWalks.star_det_toeplitzMomentMatrix`
* `NonIntersectingWalks.opucDetPoly`, `NonIntersectingWalks.opucDetPoly_def`,
  `NonIntersectingWalks.continuous_opucDetPoly`,
  `NonIntersectingWalks.opucDetPoly_integral_eq`,
  `NonIntersectingWalks.opucDetPoly_integral_mul_star_of_le`,
  `NonIntersectingWalks.opucDetPoly_integral_mul_star_eq`
* `NonIntersectingWalks.viciousWalkersWeight`, `NonIntersectingWalks.viciousWalkersWeight_def`,
  `NonIntersectingWalks.continuousOn_viciousWalkersWeight`,
  `NonIntersectingWalks.viciousWalkersWeight_im_eq_zero`,
  `NonIntersectingWalks.toeplitzMoment_viciousWalkersWeight`,
  `NonIntersectingWalks.toeplitzMomentMatrix_viciousWalkersWeight_eq`,
  `NonIntersectingWalks.opucDetPoly_viciousWalkersWeight_integral_mul_star_eq`,
  `NonIntersectingWalks.det_toeplitzMomentMatrix_viciousWalkersWeight_eq_nonIntersecting_count`,
  `NonIntersectingWalks.opuc_viciousWalkersWeight_one_one_ne_zero`

## Source correspondence

From `stembridge_Mar29.tex` Section 2 (`\label{sec2}`,
lines 285–309):
* `NonIntersectingWalks.binomial_eq_circleIntegral`,
  `NonIntersectingWalks.toeplitzMomentMatrix`, `NonIntersectingWalks.opucDetPoly`,
  `NonIntersectingWalks.opucDetPoly_integral_eq`,
  `NonIntersectingWalks.opucDetPoly_integral_mul_star_eq`,
  `NonIntersectingWalks.viciousWalkersWeight`,
  `NonIntersectingWalks.opucDetPoly_viciousWalkersWeight_integral_mul_star_eq`,
  `NonIntersectingWalks.det_toeplitzMomentMatrix_viciousWalkersWeight_eq_nonIntersecting_count`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_00281

open scoped BigOperators Matrix ComplexConjugate Real

/-! ### 2. Unit-Circle Contour Integrals and OPUC -/

namespace NonIntersectingWalks

open Complex

/-- **Unit-circle contour integral representation of binomial coefficients**:
for `T : ℕ` and `k : ℤ`,
`(2 * π * I)⁻¹ * ∮ z in C(0, 1), (1 + z) ^ (2 * T) * z ^ (-(T : ℤ) - k - 1)` equals
`Nat.choose (2 * T) ((T : ℤ) + k).toNat` when `0 ≤ (T : ℤ) + k`, and `0` otherwise. -/
theorem binomial_eq_circleIntegral (T : ℕ) (k : ℤ) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∮ z in C(0, 1), (1 + z) ^ (2 * T) * z ^ (-(T : ℤ) - k - 1) =
      if 0 ≤ (T : ℤ) + k then (Nat.choose (2 * T) ((T : ℤ) + k).toNat : ℂ) else 0 := by
  have hexpand : ∀ z : ℂ, z ≠ 0 →
      (1 + z) ^ (2 * T) * z ^ (-(T : ℤ) - k - 1) =
        ∑ m ∈ Finset.range (2 * T + 1),
          (Nat.choose (2 * T) m : ℂ) * (z - 0) ^ ((m : ℤ) - (T : ℤ) - k - 1) := by
    intro z hz
    rw [add_comm 1 z, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [one_pow, mul_one, sub_zero]
    rw [← zpow_natCast z m, mul_comm (z ^ (m : ℤ)), mul_assoc, ← zpow_add₀ hz]
    ring_nf
  have hcongr : ∮ z in C(0, 1), (1 + z) ^ (2 * T) * z ^ (-(T : ℤ) - k - 1) =
      ∮ z in C(0, 1), ∑ m ∈ Finset.range (2 * T + 1),
        (Nat.choose (2 * T) m : ℂ) * (z - 0) ^ ((m : ℤ) - (T : ℤ) - k - 1) := by
    refine circleIntegral.integral_congr (by norm_num) fun z hz ↦ ?_
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, Metric.mem_sphere, dist_self] at hz; norm_num at hz
    exact hexpand z hz0
  rw [hcongr, circleIntegral.integral_fun_sum]
  · simp_rw [circleIntegral.integral_const_mul]
    have hterm : ∀ m ∈ Finset.range (2 * T + 1),
        (Nat.choose (2 * T) m : ℂ) * ∮ z in C(0, 1), (z - 0) ^ ((m : ℤ) - (T : ℤ) - k - 1) =
          if (m : ℤ) = (T : ℤ) + k then (Nat.choose (2 * T) m : ℂ) * (2 * (Real.pi : ℂ) * I)
          else 0 := fun m _ ↦ by
      by_cases hm : (m : ℤ) = (T : ℤ) + k
      · have hexp : (m : ℤ) - (T : ℤ) - k - 1 = -1 := by omega
        rw [ite_eq_left hm, hexp]
        simp_rw [zpow_neg_one]
        rw [circleIntegral.integral_sub_inv_of_mem_ball (by simp : (0 : ℂ) ∈ Metric.ball 0 1)]
      · have hexp : (m : ℤ) - (T : ℤ) - k - 1 ≠ -1 := by omega
        rw [ite_eq_right hm, circleIntegral.integral_sub_zpow_of_ne hexp 0 0 1, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    by_cases hnonneg : 0 ≤ (T : ℤ) + k
    · rw [ite_eq_left hnonneg]
      by_cases hle : ((T : ℤ) + k).toNat ≤ 2 * T
      · have hm_mem : ((T : ℤ) + k).toNat ∈ Finset.range (2 * T + 1) :=
          Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single ((T : ℤ) + k).toNat]
        · have hm_eq : (((T : ℤ) + k).toNat : ℤ) = (T : ℤ) + k := Int.toNat_of_nonneg hnonneg
          rw [ite_eq_left hm_eq, mul_comm _ (2 * (Real.pi : ℂ) * I),
            ← mul_assoc, inv_mul_cancel₀ h2piI, one_mul]
        · intro m _ hmne; refine ite_eq_right fun heq ↦ hmne ?_; omega
        · intro habs; exact absurd hm_mem habs
      · have hsum0 : ∑ m ∈ Finset.range (2 * T + 1),
            (if (m : ℤ) = (T : ℤ) + k then (Nat.choose (2 * T) m : ℂ) * (2 * (Real.pi : ℂ) * I)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hm_lt := Finset.mem_range.mp hm
          exact ite_eq_right (by omega)
        rw [hsum0, mul_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    · rw [ite_eq_right hnonneg]
      have hsum0 : ∑ m ∈ Finset.range (2 * T + 1),
          (if (m : ℤ) = (T : ℤ) + k then (Nat.choose (2 * T) m : ℂ) * (2 * (Real.pi : ℂ) * I)
          else 0) = 0 := Finset.sum_eq_zero fun m _ ↦ ite_eq_right (by omega)
      rw [hsum0, mul_zero]
  · intro m _
    refine (ContinuousOn.mul continuousOn_const ?_).circleIntegrable (by norm_num)
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h0; have : dist z 0 = 1 := hz; rw [h0, dist_self] at this; norm_num at this
    simp_rw [sub_zero]
    exact (continuousAt_zpow₀ z _ (Or.inl hz0)).continuousWithinAt

/-- Toeplitz moment matrix `M_{i, j}` of size `n × n` where
`M_{i, j} = (2 * π * I)⁻¹ * ∮ z in C(0, 1), ω z * z ^ ((j.val : ℤ) - (i.val : ℤ) - 1)`. -/
noncomputable def toeplitzMomentMatrix (ω : ℂ → ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦
    (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ z in C(0, 1), ω z * z ^ ((j.val : ℤ) - (i.val : ℤ) - 1)

/-- Definitional expansion of `toeplitzMomentMatrix`. -/
theorem toeplitzMomentMatrix_def (ω : ℂ → ℂ) (n : ℕ) :
    toeplitzMomentMatrix ω n =
      Matrix.of fun i j : Fin n ↦
        (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ z in C(0, 1), ω z * z ^ ((j.val : ℤ) - (i.val : ℤ) - 1) :=
  rfl

/-- Determinantal orthogonal polynomial `φ_n(z)` on the unit circle:
for `n : ℕ`, obtained by replacing the last row of the `(n + 1) × (n + 1)` Toeplitz moment
matrix with `(1, z, ..., z^n)`. -/
noncomputable def opucDetPoly (ω : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (Matrix.of fun r c : Fin (n + 1) ↦
    if r.val < n then
      (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ w in C(0, 1), ω w * w ^ ((c.val : ℤ) - (r.val : ℤ) - 1)
    else
      z ^ c.val).det

/-- Definitional expansion of `opucDetPoly`. -/
theorem opucDetPoly_def (ω : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    opucDetPoly ω n z =
      (Matrix.of fun r c : Fin (n + 1) ↦
        if r.val < n then
          (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ w in C(0, 1), ω w * w ^ ((c.val : ℤ) - (r.val : ℤ) - 1)
        else
          z ^ c.val).det := rfl

private lemma opucDetPoly_eq_updateRow (ω : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    opucDetPoly ω n z =
      ((toeplitzMomentMatrix ω (n + 1)).updateRow (Fin.last n) (fun c ↦ z ^ c.val)).det := by
  rw [opucDetPoly_def]
  congr 1; ext r c
  by_cases hr : r.val < n
  · have hne : r ≠ Fin.last n := fun h ↦ by
      have := congrArg Fin.val h; rw [Fin.val_last] at this; omega
    simp [hr, hne, toeplitzMomentMatrix]
  · have heq : r = Fin.last n := Fin.ext (by have := r.isLt; rw [Fin.val_last]; omega)
    rw [heq]; simp [Matrix.updateRow_self]

private lemma opucDetPoly_eq_sum_cofactor (ω : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    opucDetPoly ω n z =
      ∑ c : Fin (n + 1), (-1 : ℂ) ^ (n + c.val) *
        ((toeplitzMomentMatrix ω (n + 1)).submatrix (Fin.last n).succAbove c.succAbove).det *
        z ^ c.val := by
  rw [opucDetPoly_eq_updateRow, Matrix.det_succ_row _ (Fin.last n)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hsub : ((toeplitzMomentMatrix ω (n + 1)).updateRow (Fin.last n)
      (fun c ↦ z ^ c.val)).submatrix (Fin.last n).succAbove c.succAbove =
      (toeplitzMomentMatrix ω (n + 1)).submatrix (Fin.last n).succAbove c.succAbove := by
    ext a b; simp
  have hself : ((toeplitzMomentMatrix ω (n + 1)).updateRow (Fin.last n)
      (fun c ↦ z ^ c.val)) (Fin.last n) c = z ^ c.val := by
    simp [Matrix.updateRow_self]
  rw [hsub, hself, Fin.val_last]
  ring

/-- Every `opucDetPoly ω n` is continuous on `ℂ` as a polynomial in `z`. -/
theorem continuous_opucDetPoly (ω : ℂ → ℂ) (n : ℕ) : Continuous (opucDetPoly ω n) := by
  have heq : opucDetPoly ω n = fun z : ℂ ↦
      ∑ c : Fin (n + 1), (-1 : ℂ) ^ (n + c.val) *
        ((toeplitzMomentMatrix ω (n + 1)).submatrix (Fin.last n).succAbove c.succAbove).det *
        z ^ c.val := funext (opucDetPoly_eq_sum_cofactor ω n)
  rw [heq]
  exact continuous_finsetSum _ fun c _ ↦ continuous_const.mul (continuous_pow c.val)

private lemma star_on_sphere_eq_inv {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    star z = z⁻¹ := by
  have hnorm : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hnormSq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  change conj z = z⁻¹
  rw [Complex.inv_def, hnormSq, inv_one, Complex.ofReal_one, mul_one]

private lemma star_pow_on_sphere {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) (k : ℕ) :
    star (z ^ k) = z ^ (-(k : ℤ)) := by
  rw [star_pow, star_on_sphere_eq_inv hz, ← zpow_neg_one, ← zpow_natCast (z ^ (-1 : ℤ)) k,
    ← zpow_mul]
  simp

private lemma ne_zero_of_mem_sphere {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) : z ≠ 0 := by
  intro h0; rw [h0, Metric.mem_sphere, dist_self] at hz; norm_num at hz

/-- OPUC monomial orthogonality on the unit circle:
for a continuous weight `ω : ℂ → ℂ` on the unit circle,
`(2 * π * I)⁻¹ * ∮ z in C(0, 1), opucDetPoly ω n z * star (z ^ k) * ω z * z⁻¹`
vanishes for `k < n` and equals `det (toeplitzMomentMatrix ω (n + 1))` for `k = n`. -/
theorem opucDetPoly_integral_eq (ω : ℂ → ℂ) (hω : ContinuousOn ω (Metric.sphere 0 1))
    (n k : ℕ) (hk : k ≤ n) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∮ z in C(0, 1), opucDetPoly ω n z * star (z ^ k) * ω z * z⁻¹ =
      if k = n then (toeplitzMomentMatrix ω (n + 1)).det else 0 := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := toeplitzMomentMatrix ω (n + 1)
  let rowIdx : Fin (n + 1) := Fin.last n
  have hcongr : ∮ z in C(0, 1), opucDetPoly ω n z * star (z ^ k) * ω z * z⁻¹ =
      ∮ z in C(0, 1), ∑ c : Fin (n + 1),
        ((-1 : ℂ) ^ (n + c.val) * (M.submatrix rowIdx.succAbove c.succAbove).det) *
          (ω z * z ^ ((c.val : ℤ) - (k : ℤ) - 1)) := by
    refine circleIntegral.integral_congr (by norm_num) fun z hz ↦ ?_
    have hz0 := ne_zero_of_mem_sphere hz
    rw [opucDetPoly_eq_sum_cofactor ω n z, star_pow_on_sphere hz k,
      Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hzpow : z ^ c.val * z ^ (-(k : ℤ)) * z⁻¹ = z ^ ((c.val : ℤ) - (k : ℤ) - 1) := by
      rw [← zpow_natCast z c.val, ← zpow_neg_one z, ← zpow_add₀ hz0, ← zpow_add₀ hz0]
      ring_nf
    calc
      (-1 : ℂ) ^ (n + c.val) * (M.submatrix rowIdx.succAbove c.succAbove).det *
          z ^ c.val * z ^ (-(k : ℤ)) * ω z * z⁻¹
          = ((-1 : ℂ) ^ (n + c.val) * (M.submatrix rowIdx.succAbove c.succAbove).det) *
              (ω z * (z ^ c.val * z ^ (-(k : ℤ)) * z⁻¹)) := by ring
      _ = ((-1 : ℂ) ^ (n + c.val) * (M.submatrix rowIdx.succAbove c.succAbove).det) *
            (ω z * z ^ ((c.val : ℤ) - (k : ℤ) - 1)) := by rw [hzpow]
  rw [hcongr, circleIntegral.integral_fun_sum]
  · simp_rw [circleIntegral.integral_const_mul, Finset.mul_sum]
    have hsum_eq : ∑ c : Fin (n + 1),
        (2 * (Real.pi : ℂ) * I)⁻¹ *
          (((-1 : ℂ) ^ (n + c.val) * (M.submatrix rowIdx.succAbove c.succAbove).det) *
            ∮ z in C(0, 1), ω z * z ^ ((c.val : ℤ) - (k : ℤ) - 1)) =
        (M.updateRow rowIdx (fun c ↦
          (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ z in C(0, 1),
            ω z * z ^ ((c.val : ℤ) - (k : ℤ) - 1))).det := by
      rw [Matrix.det_succ_row _ rowIdx]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hsub : (M.updateRow rowIdx (fun c ↦
          (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ z in C(0, 1),
            ω z * z ^ ((c.val : ℤ) - (k : ℤ) - 1))).submatrix
          rowIdx.succAbove c.succAbove = M.submatrix rowIdx.succAbove c.succAbove := by
        ext a b; simp
      have hself : (M.updateRow rowIdx (fun c ↦
          (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ z in C(0, 1),
            ω z * z ^ ((c.val : ℤ) - (k : ℤ) - 1))) rowIdx c =
          (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ z in C(0, 1),
            ω z * z ^ ((c.val : ℤ) - (k : ℤ) - 1) := by
        simp [Matrix.updateRow_self]
      rw [hsub, hself, Fin.val_last]
      ring
    rw [hsum_eq]
    by_cases hkn : k = n
    · subst hkn; rw [ite_eq_left rfl]
      congr 1; ext r c
      by_cases hr : r = rowIdx
      · rw [hr, Matrix.updateRow_self]; simp [toeplitzMomentMatrix, rowIdx]
      · simp [Matrix.updateRow_ne hr, M]
    · rw [ite_eq_right hkn]
      have hne : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) ≠ rowIdx := fun h ↦ by
        have := congrArg Fin.val h; rw [Fin.val_last] at this; exact hkn this
      refine Matrix.det_zero_of_row_eq hne ?_
      ext c
      simp [Matrix.updateRow_ne hne, Matrix.updateRow_self, M, toeplitzMomentMatrix]
  · intro c _
    refine (ContinuousOn.mul continuousOn_const (hω.mul ?_)).circleIntegrable (by norm_num)
    intro z hz
    exact (continuousAt_zpow₀ _ _ (Or.inl (ne_zero_of_mem_sphere hz))).continuousWithinAt

private lemma two_pi_I_inv_circleIntegral_div_eq (g : ℂ → ℂ) :
    (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ z in C(0, 1), g z * z⁻¹ =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, g (circleMap 0 1 θ) := by
  rw [circleIntegral]
  have hfn : (fun θ : ℝ ↦ deriv (circleMap 0 1) θ • (g (circleMap 0 1 θ) *
      (circleMap 0 1 θ)⁻¹)) = fun θ : ℝ ↦ I * g (circleMap 0 1 θ) := by
    ext θ
    rw [deriv_circleMap, smul_eq_mul]
    have hne : circleMap (0 : ℂ) 1 θ ≠ 0 := circleMap_ne_center one_ne_zero
    calc
      circleMap 0 1 θ * I * (g (circleMap 0 1 θ) * (circleMap 0 1 θ)⁻¹)
          = (circleMap 0 1 θ * (circleMap 0 1 θ)⁻¹) * (I * g (circleMap 0 1 θ)) := by ring
      _ = I * g (circleMap 0 1 θ) := by rw [mul_inv_cancel₀ hne, one_mul]
  rw [hfn, intervalIntegral.integral_const_mul]
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  field_simp

private lemma star_two_pi_I_inv_circleIntegral_div (g : ℂ → ℂ) :
    star ((2 * (Real.pi : ℂ) * I)⁻¹ * ∮ z in C(0, 1), g z * z⁻¹) =
      (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ z in C(0, 1), star (g z) * z⁻¹ := by
  rw [two_pi_I_inv_circleIntegral_div_eq, two_pi_I_inv_circleIntegral_div_eq]
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [star_mul, star_inv₀]
  have h2pi : star (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) := by
    change conj (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ); simp [map_ofNat]
  rw [h2pi, mul_comm]
  congr 1
  change conj (∫ θ in Set.Ioc 0 (2 * Real.pi), g (circleMap 0 1 θ)) =
    ∫ θ in Set.Ioc 0 (2 * Real.pi), conj (g (circleMap 0 1 θ))
  exact (integral_conj (f := fun θ ↦ g (circleMap 0 1 θ))).symm

/-- For a weight `ω : ℂ → ℂ` that is real-valued on the unit circle, the Toeplitz moment matrix
`toeplitzMomentMatrix ω n` is Hermitian (`Mᴴ = M`). -/
theorem toeplitzMomentMatrix_conjTranspose_eq (ω : ℂ → ℂ)
    (hω_real : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (ω z).im = 0) (n : ℕ) :
    (toeplitzMomentMatrix ω n)ᴴ = toeplitzMomentMatrix ω n := by
  ext i j
  simp only [Matrix.conjTranspose_apply, toeplitzMomentMatrix_def, Matrix.of_apply]
  have hcongr1 : ∮ z in C(0, 1), ω z * z ^ ((i.val : ℤ) - (j.val : ℤ) - 1) =
      ∮ z in C(0, 1), (ω z * z ^ ((i.val : ℤ) - (j.val : ℤ))) * z⁻¹ := by
    refine circleIntegral.integral_congr (by norm_num) fun z hz ↦ ?_
    have hz0 := ne_zero_of_mem_sphere hz
    rw [mul_assoc, ← zpow_neg_one z, ← zpow_add₀ hz0]
    ring_nf
  rw [hcongr1, star_two_pi_I_inv_circleIntegral_div]
  congr 1
  refine circleIntegral.integral_congr (by norm_num) fun z hz ↦ ?_
  have hz0 := ne_zero_of_mem_sphere hz
  have hωz : star (ω z) = ω z := Complex.conj_eq_iff_im.mpr (hω_real z hz)
  have hstar_zpow : star (z ^ ((i.val : ℤ) - (j.val : ℤ))) = z ^ ((j.val : ℤ) - (i.val : ℤ)) := by
    rw [star_zpow₀, star_on_sphere_eq_inv hz, ← zpow_neg_one, ← zpow_mul]
    congr 1; ring
  calc
    star (ω z * z ^ ((i.val : ℤ) - (j.val : ℤ))) * z⁻¹
        = ω z * (z ^ ((j.val : ℤ) - (i.val : ℤ)) * z ^ (-1 : ℤ)) := by
            rw [star_mul, hωz, hstar_zpow, zpow_neg_one]; ring
    _ = ω z * z ^ ((j.val : ℤ) - (i.val : ℤ) - 1) := by
            rw [← zpow_add₀ hz0]; ring_nf

/-- For a weight `ω : ℂ → ℂ` real-valued on the unit circle, the determinant of
`toeplitzMomentMatrix ω n` is real (`star det = det`). -/
theorem star_det_toeplitzMomentMatrix (ω : ℂ → ℂ)
    (hω_real : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (ω z).im = 0) (n : ℕ) :
    star (toeplitzMomentMatrix ω n).det = (toeplitzMomentMatrix ω n).det := by
  rw [← Matrix.det_conjTranspose, toeplitzMomentMatrix_conjTranspose_eq ω hω_real n]

/-- One-sided OPUC orthogonality for any continuous complex weight `ω` on `Metric.sphere 0 1`
when `m ≤ n`:
`(2 * π * I)⁻¹ * ∮ z in C(0, 1), opucDetPoly ω n z * star (opucDetPoly ω m z) * ω z * z⁻¹`
equals `0` for `m < n` and
`star (toeplitzMomentMatrix ω n).det * (toeplitzMomentMatrix ω (n + 1)).det` for `n = m`. -/
theorem opucDetPoly_integral_mul_star_of_le (ω : ℂ → ℂ)
    (hω : ContinuousOn ω (Metric.sphere 0 1)) {n m : ℕ} (hmn : m ≤ n) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∮ z in C(0, 1), opucDetPoly ω n z * star (opucDetPoly ω m z) * ω z * z⁻¹ =
      if n = m then
        star (toeplitzMomentMatrix ω n).det * (toeplitzMomentMatrix ω (n + 1)).det
      else 0 := by
  let M_m := toeplitzMomentMatrix ω (m + 1)
  let a : Fin (m + 1) → ℂ := fun k ↦
    (-1 : ℂ) ^ (m + k.val) * (M_m.submatrix (Fin.last m).succAbove k.succAbove).det
  have hstar_m : ∀ z : ℂ,
      star (opucDetPoly ω m z) = ∑ k : Fin (m + 1), star (a k) * star (z ^ k.val) :=
    fun z ↦ by
      rw [opucDetPoly_eq_sum_cofactor ω m z, star_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_mul]; ring
  have hcongr : ∮ z in C(0, 1), opucDetPoly ω n z * star (opucDetPoly ω m z) * ω z * z⁻¹ =
      ∮ z in C(0, 1), ∑ k : Fin (m + 1),
        star (a k) * (opucDetPoly ω n z * star (z ^ k.val) * ω z * z⁻¹) := by
    refine circleIntegral.integral_congr (by norm_num) fun z _ ↦ ?_
    rw [hstar_m z, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcongr, circleIntegral.integral_fun_sum]
  · simp_rw [circleIntegral.integral_const_mul, Finset.mul_sum]
    have hterm : ∀ k : Fin (m + 1),
        (2 * (Real.pi : ℂ) * I)⁻¹ *
          (star (a k) * ∮ z in C(0, 1), opucDetPoly ω n z * star (z ^ k.val) * ω z * z⁻¹) =
          star (a k) * (if k.val = n then (toeplitzMomentMatrix ω (n + 1)).det else 0) := by
      intro k
      have hk_le : k.val ≤ n := Nat.le_trans (Nat.lt_succ_iff.mp k.isLt) hmn
      rw [mul_left_comm, opucDetPoly_integral_eq ω hω n k.val hk_le]
    simp_rw [hterm]
    by_cases heq : n = m
    · subst heq
      rw [ite_eq_left rfl, Finset.sum_eq_single (Fin.last n)]
      · simp only [Fin.val_last, ↓reduceIte]
        have ha_last : a (Fin.last n) = (toeplitzMomentMatrix ω n).det := by
          dsimp only [a, M_m]
          have hpow : (-1 : ℂ) ^ (n + n) = 1 := by
            rw [← two_mul, pow_mul, neg_one_sq, one_pow]
          have hsub : ((toeplitzMomentMatrix ω (n + 1)).submatrix
              (Fin.last n).succAbove (Fin.last n).succAbove).det =
              (toeplitzMomentMatrix ω n).det := by
            congr 1; ext r c
            simp [Matrix.submatrix_apply, toeplitzMomentMatrix_def]
          rw [Fin.val_last, hpow, one_mul, hsub]
        rw [ha_last]
      · intro k _ hk
        rw [ite_eq_right (fun hval ↦ hk (Fin.ext (hval.trans (Fin.val_last n).symm))), mul_zero]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · rw [ite_eq_right heq]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hlt : k.val < n := by have := k.isLt; omega
      simp [hlt.ne]
  · intro k _
    have hcont : ContinuousOn (fun z : ℂ ↦
        star (a k) * (opucDetPoly ω n z * star (z ^ k.val) * ω z * z⁻¹)) (Metric.sphere 0 1) := by
      refine continuousOn_const.mul ?_
      refine (((continuous_opucDetPoly ω n).continuousOn.mul
        (continuous_star.comp (continuous_pow k.val)).continuousOn).mul hω).mul ?_
      exact continuousOn_inv₀.mono fun z hz ↦ ne_zero_of_mem_sphere hz
    exact hcont.circleIntegrable (by norm_num)

/-- **OPUC orthogonality on the unit circle**:
for a weight `ω : ℂ → ℂ` that is continuous and real-valued on `Metric.sphere 0 1`,
and any `n, m : ℕ`,
`(2 * π * I)⁻¹ * ∮ z in C(0, 1), opucDetPoly ω n z * star (opucDetPoly ω m z) * ω z * z⁻¹ =`
`if n = m then (toeplitzMomentMatrix ω n).det * (toeplitzMomentMatrix ω (n + 1)).det else 0`. -/
theorem opucDetPoly_integral_mul_star_eq (ω : ℂ → ℂ)
    (hω : ContinuousOn ω (Metric.sphere 0 1))
    (hω_real : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (ω z).im = 0) (n m : ℕ) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∮ z in C(0, 1), opucDetPoly ω n z * star (opucDetPoly ω m z) * ω z * z⁻¹ =
      if n = m then
        (toeplitzMomentMatrix ω n).det * (toeplitzMomentMatrix ω (n + 1)).det
      else 0 := by
  by_cases hmn : m ≤ n
  · rw [opucDetPoly_integral_mul_star_of_le ω hω hmn,
      star_det_toeplitzMomentMatrix ω hω_real n]
  · have hnm : n ≤ m := Nat.le_of_not_ge hmn
    have hne : n ≠ m := fun h ↦ hmn (le_of_eq h.symm)
    have hne' : m ≠ n := hne.symm
    rw [ite_eq_right hne]
    have hswap : star ((2 * (Real.pi : ℂ) * I)⁻¹ *
        ∮ z in C(0, 1), opucDetPoly ω n z * star (opucDetPoly ω m z) * ω z * z⁻¹) = 0 := by
      have hcongr1 : ∮ z in C(0, 1), opucDetPoly ω n z * star (opucDetPoly ω m z) * ω z * z⁻¹ =
          ∮ z in C(0, 1), (opucDetPoly ω n z * star (opucDetPoly ω m z) * ω z) * z⁻¹ := rfl
      rw [hcongr1, star_two_pi_I_inv_circleIntegral_div]
      have hcongr2 : ∮ z in C(0, 1),
          star (opucDetPoly ω n z * star (opucDetPoly ω m z) * ω z) * z⁻¹ =
          ∮ z in C(0, 1), opucDetPoly ω m z * star (opucDetPoly ω n z) * ω z * z⁻¹ := by
        refine circleIntegral.integral_congr (by norm_num) fun z hz ↦ ?_
        have hωz : star (ω z) = ω z := Complex.conj_eq_iff_im.mpr (hω_real z hz)
        rw [star_mul, star_mul, star_star, hωz]
        ring
      rw [hcongr2, opucDetPoly_integral_mul_star_of_le ω hω hnm, ite_eq_right hne']
    simpa using congrArg star hswap

/-- Vicious-walkers unit-circle Laurent weight `ω_T(z) = (1 + z) ^ (2 * T) * z ^ (-(T : ℤ))`. -/
noncomputable def viciousWalkersWeight (T : ℕ) (z : ℂ) : ℂ :=
  (1 + z) ^ (2 * T) * z ^ (-(T : ℤ))

/-- Definitional expansion of `viciousWalkersWeight`. -/
theorem viciousWalkersWeight_def (T : ℕ) (z : ℂ) :
    viciousWalkersWeight T z = (1 + z) ^ (2 * T) * z ^ (-(T : ℤ)) := rfl

/-- `viciousWalkersWeight T` is continuous on the unit circle `Metric.sphere 0 1`. -/
theorem continuousOn_viciousWalkersWeight (T : ℕ) :
    ContinuousOn (viciousWalkersWeight T) (Metric.sphere 0 1) := by
  intro z hz
  have h1 : ContinuousWithinAt (fun w : ℂ ↦ (1 + w) ^ (2 * T)) (Metric.sphere 0 1) z :=
    ((continuous_const.add continuous_id).pow (2 * T)).continuousWithinAt
  have h2 : ContinuousWithinAt (fun w : ℂ ↦ w ^ (-(T : ℤ))) (Metric.sphere 0 1) z :=
    (continuousAt_zpow₀ z _ (Or.inl (ne_zero_of_mem_sphere hz))).continuousWithinAt
  exact h1.mul h2

/-- `viciousWalkersWeight T` is real-valued on the unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem viciousWalkersWeight_im_eq_zero (T : ℕ) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    (viciousWalkersWeight T z).im = 0 := by
  have hz0 := ne_zero_of_mem_sphere hz
  have hstar_z : star z = z⁻¹ := star_on_sphere_eq_inv hz
  rw [← Complex.conj_eq_iff_im]
  change star (viciousWalkersWeight T z) = viciousWalkersWeight T z
  have h1 : 1 + z⁻¹ = z⁻¹ * (1 + z) := by field_simp; ring
  have hzpow : (z⁻¹) ^ (-(T : ℤ)) = z ^ (T : ℤ) := by rw [inv_zpow, zpow_neg, inv_inv]
  calc
    star (viciousWalkersWeight T z)
        = (z⁻¹) ^ (-(T : ℤ)) * (1 + z⁻¹) ^ (2 * T) := by
            rw [viciousWalkersWeight_def, star_mul, star_pow, star_add, star_one, hstar_z,
              star_zpow₀, hstar_z]
    _ = z ^ (T : ℤ) * ((z⁻¹) ^ (2 * T) * (1 + z) ^ (2 * T)) := by
            rw [hzpow, h1, mul_pow]
    _ = (z ^ (T : ℤ) * z ^ (-((2 * T : ℕ) : ℤ))) * (1 + z) ^ (2 * T) := by
            rw [inv_pow, ← zpow_natCast z (2 * T), ← zpow_neg, mul_assoc]
    _ = z ^ ((T : ℤ) + -((2 * T : ℕ) : ℤ)) * (1 + z) ^ (2 * T) := by
            rw [← zpow_add₀ hz0]
    _ = (1 + z) ^ (2 * T) * z ^ (-(T : ℤ)) := by
            rw [mul_comm, show (T : ℤ) + -((2 * T : ℕ) : ℤ) = -(T : ℤ) by omega]
    _ = viciousWalkersWeight T z := rfl

/-- Contour integral moment of `viciousWalkersWeight T`:
`(2 * π * I)⁻¹ * ∮ z in C(0, 1), viciousWalkersWeight T z * z ^ (-k - 1)` equals
`Nat.choose (2 * T) (T + k)` when `0 ≤ (T : ℤ) + k` and `0` otherwise. -/
theorem toeplitzMoment_viciousWalkersWeight (T : ℕ) (k : ℤ) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∮ z in C(0, 1), viciousWalkersWeight T z * z ^ (-k - 1) =
      if 0 ≤ (T : ℤ) + k then (Nat.choose (2 * T) ((T : ℤ) + k).toNat : ℂ) else 0 := by
  have hcongr : ∮ z in C(0, 1), viciousWalkersWeight T z * z ^ (-k - 1) =
      ∮ z in C(0, 1), (1 + z) ^ (2 * T) * z ^ (-(T : ℤ) - k - 1) := by
    refine circleIntegral.integral_congr (by norm_num) fun z hz ↦ ?_
    have hz0 := ne_zero_of_mem_sphere hz
    rw [viciousWalkersWeight_def, mul_assoc, ← zpow_add₀ hz0]
    ring_nf
  rw [hcongr, binomial_eq_circleIntegral]

private lemma choose_two_mul_symm_int (T : ℕ) (d : ℤ) :
    (if 0 ≤ (T : ℤ) + d then (Nat.choose (2 * T) ((T : ℤ) + d).toNat : ℤ) else 0) =
      if 0 ≤ (T : ℤ) - d then (Nat.choose (2 * T) ((T : ℤ) - d).toNat : ℤ) else 0 := by
  by_cases h1 : 0 ≤ (T : ℤ) + d <;> by_cases h2 : 0 ≤ (T : ℤ) - d
  · rw [ite_eq_left h1, ite_eq_left h2]
    have hsum : ((T : ℤ) + d).toNat + ((T : ℤ) - d).toNat = 2 * T := by omega
    have hle : ((T : ℤ) + d).toNat ≤ 2 * T := by omega
    rw [← Nat.choose_symm hle, show 2 * T - ((T : ℤ) + d).toNat = ((T : ℤ) - d).toNat by omega]
  · rw [ite_eq_left h1, ite_eq_right h2]
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · rw [ite_eq_right h1, ite_eq_left h2]
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · omega

/-- Exact identification of the Toeplitz moment matrix of `viciousWalkersWeight T` with the
binomial matrix `(Nat.choose (2 * T) (T + k - j))_{j,k}`. -/
theorem toeplitzMomentMatrix_viciousWalkersWeight_eq (T n : ℕ) :
    toeplitzMomentMatrix (viciousWalkersWeight T) n =
      Matrix.of fun j k : Fin n ↦
        if 0 ≤ (T : ℤ) + (k.val : ℤ) - (j.val : ℤ) then
          (Nat.choose (2 * T) ((T : ℤ) + (k.val : ℤ) - (j.val : ℤ)).toNat : ℂ)
        else 0 := by
  ext j k
  simp only [toeplitzMomentMatrix_def, Matrix.of_apply]
  have hcongr : ∮ z in C(0, 1), viciousWalkersWeight T z * z ^ ((k.val : ℤ) - (j.val : ℤ) - 1) =
      ∮ z in C(0, 1), viciousWalkersWeight T z * z ^ (-((j.val : ℤ) - (k.val : ℤ)) - 1) := by
    congr 1; ext z; ring_nf
  rw [hcongr, toeplitzMoment_viciousWalkersWeight T ((j.val : ℤ) - (k.val : ℤ))]
  have hsym := congrArg (Int.cast (R := ℂ))
    (choose_two_mul_symm_int T ((j.val : ℤ) - (k.val : ℤ)))
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsym

/-- **OPUC orthogonality for the vicious-walkers Laurent weight**:
the determinantal polynomials `opucDetPoly (viciousWalkersWeight T) n` are mutually orthogonal
on the unit circle against `ω_T(z) * dz / (2πi z)`, with squared norm `H_n` equal to the
product of the `n × n` and `(n + 1) × (n + 1)` binomial Toeplitz determinants. -/
theorem opucDetPoly_viciousWalkersWeight_integral_mul_star_eq (T n m : ℕ) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∮ z in C(0, 1),
          opucDetPoly (viciousWalkersWeight T) n z *
            star (opucDetPoly (viciousWalkersWeight T) m z) *
            viciousWalkersWeight T z * z⁻¹ =
      if n = m then
        (toeplitzMomentMatrix (viciousWalkersWeight T) n).det *
          (toeplitzMomentMatrix (viciousWalkersWeight T) (n + 1)).det
      else 0 :=
  opucDetPoly_integral_mul_star_eq (viciousWalkersWeight T)
    (continuousOn_viciousWalkersWeight T)
    (fun _ hz ↦ viciousWalkersWeight_im_eq_zero T hz) n m

/-- Bridge connecting `(toeplitzMomentMatrix (viciousWalkersWeight T) N).det` to the
non-intersecting path count of `N` discrete-time vicious walkers starting at `(0, 2 * j)` and
ending at `(2 * T, 2 * k)`. -/
theorem det_toeplitzMomentMatrix_viciousWalkersWeight_eq_nonIntersecting_count
    {T N R : ℕ} (hNR : N + T ≤ R) :
    (toeplitzMomentMatrix (viciousWalkersWeight T) N).det =
      (((TauCeti.nonIntersectingFinset
        ((ViciousWalkers.pmWalkLattice (2 * T) (2 * R)).isAcyclic_iff_quiverIsAcyclic.mp
          (ViciousWalkers.pmWalkLattice_isAcyclic (2 * T) (2 * R)))
        (fun j : Fin N ↦ ((0 : Fin (2 * T + 1)),
          ⟨2 * (j.val : ℤ), Set.mem_Icc.mpr (by have hj := j.isLt; omega)⟩))
        (fun k : Fin N ↦ (Fin.last (2 * T),
          ⟨2 * (k.val : ℤ), Set.mem_Icc.mpr (by have hk := k.isLt; omega)⟩)) 1).card : ℤ) : ℂ) := by
  have hx : StrictMono (fun j : Fin N ↦ (j.val : ℤ)) := fun i j hij ↦ Nat.cast_lt.mpr hij
  have hxR : ∀ j : Fin N, -(R : ℤ) + T ≤ (j.val : ℤ) ∧ (j.val : ℤ) + T ≤ R := fun j ↦ by
    have hj := j.isLt; omega
  have hyR : ∀ k : Fin N, -(R : ℤ) ≤ (k.val : ℤ) ∧ (k.val : ℤ) ≤ R := fun k ↦ by
    have hk := k.isLt; omega
  have hcnt := ViciousWalkers.viciousWalkers_count_eq_det_choose hx hx hxR hyR
  have hcast := (congrArg (Int.cast (R := ℂ)) hcnt).trans (Int.cast_det _)
  rw [hcast, toeplitzMomentMatrix_viciousWalkersWeight_eq]
  congr 1; ext j k
  simp only [Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- Non-vacuity and non-degeneracy witness for unit-circle OPUC orthogonality:
for `T = 1` and `n = m = 1`, the vicious-walkers weight `ω_1(z) = (1 + z)^2 * z⁻¹` gives
`H_1 = det(M_1) * det(M_2) = 2 * 3 = 6 ≠ 0`. -/
theorem opuc_viciousWalkersWeight_one_one_ne_zero :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∮ z in C(0, 1),
          opucDetPoly (viciousWalkersWeight 1) 1 z *
            star (opucDetPoly (viciousWalkersWeight 1) 1 z) *
            viciousWalkersWeight 1 z * z⁻¹ = 6 := by
  rw [opucDetPoly_viciousWalkersWeight_integral_mul_star_eq 1 1 1, ite_eq_left rfl,
    toeplitzMomentMatrix_viciousWalkersWeight_eq 1 1,
    toeplitzMomentMatrix_viciousWalkersWeight_eq 1 2]
  rw [Matrix.det_unique, Matrix.det_fin_two]
  norm_num [Nat.choose]

end NonIntersectingWalks

end Papers.arxiv_2404_00281
