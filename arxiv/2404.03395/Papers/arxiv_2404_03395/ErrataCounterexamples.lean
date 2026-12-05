module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guojie Hu, Qingqing Wu, Donghui Xu, Kui Xu,
   Jiangbo Si, Yunlong Cai, Naofal Al-Dhahir, "Movable Antennas-Assisted Secure Transmission
   Without Eavesdroppers' Instantaneous CSI", arXiv:2404.03395 (v1),
   https://arxiv.org/abs/2404.03395. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03395.APGAGradients
public import Papers.arxiv_2404_03395.SecrecyInsights
public import Papers.arxiv_2404_03395.ZeroForcingBenchmark

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Genuine-Carrier Errata Counterexamples

This module formalizes four concrete genuine-carrier counterexamples disproving mathematical
discrepancies in `arXiv:2404.03395v1` (*Movable Antennas-Assisted Secure Transmission Without
Eavesdroppers' Instantaneous CSI*), together with the verified repaired behaviors. All witnesses
satisfy every standing assumption of the paper (`N ≥ 2`, `M ≥ 2`, `0 < dMin`, `(N - 1) * dMin < L`,
`0 < beta0`, `0 < lam`, `∀ i, 0 < K i`, `∀ i, 0 < beta i`, distinct eavesdropper AoDs `theta i`,
`x ∈ movingRegion L dMin`, and `‖w‖ = 1`).

## Main declarations

- `Papers.arxiv_2404_03395.litPGDModel`, `erratum1_pgd_counterexample`: Erratum 1 counterexample
  showing that the literal PGD quadratic model with `-(1 / delta) * ‖y - x‖ ^ 2` accepts an
  oversized step where `zfLoss` strictly increases from `1` to `3`, whereas the repaired
  `pgdQuadModel` rejects it.
- `Papers.arxiv_2404_03395.litTransposeInner`, `litDoubleRealInner`,
  `erratum2_apga_inner_counterexample`: Erratum 2 counterexample showing that the literal
  transpose pairing `2 * Re(uᵀ v)` disagrees with `fderiv ℝ` w.r.t. `w`, that `2 * inner ℝ`
  disagrees with `fderiv ℝ` w.r.t. `x`, and that `2 * inner ℝ` violates the APGA acceptance
  inequality for all arbitrarily small step sizes, whereas `apgaInner` and `inner ℝ` match
  `fderiv ℝ` and accept small steps.
- `Papers.arxiv_2404_03395.erratum3_zero_optimum_counterexample`: Erratum 3 counterexample
  showing that when the optimal value of (P3.4) and (P3.5) equals `0` (`≤ 0`), problem (P3.3)
  is nevertheless feasible by compactness attainment.
- `Papers.arxiv_2404_03395.erratum4_remark2_ineq_counterexample`: Erratum 4 counterexample
  showing that both intermediate strict inequalities in Remark 2 fail (`mid = selfRatio = 1`)
  for a zero-forcing beamformer on Rician channels with `K_i > 0`, while `1 < gammaShape` holds.

## Formalization Notes

- `sourcefile_two_column_revised_v1.tex` (`arXiv:2404.03395v1`):
  - Lines 779, 785, 851 vs. 948 (Algorithm 3 & Eq. (40)): sign reversal `-(1/δ)‖y - x‖²`.
  - Line 665 (Eq. (33)): `⟨x, y⟩ = 2 Re(xᵀ y)` vs. Hermitian `2 Re(xᴴ y)` and real `xᵀ y`.
  - Lines 498, 572: claim that `≤ 0` optimal value of (P3.4)/(P3.5) implies infeasibility of (P3.3).
  - Line 465 (Remark 2, Eq. (26)): strict `>` on non-strict LoS-nulled step and self-ratio `D / D`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_03395

open Real Set
open scoped BigOperators Matrix

private theorem outageThreshold_eq {N : ℕ} (Pa sigmaSq Rs beta0 lam theta0 : ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x =
      (sigmaSq / Pa) *
        (Pa * beamGain (mainChannel beta0 lam theta0 x) w / (sigmaSq * (2 : ℝ) ^ Rs) +
          1 / (2 : ℝ) ^ Rs - 1) := rfl

/-! ### Erratum 1: Algorithm 3 and Eq. (40) quadratic model sign reversal -/

/-- Literal quadratic model written in Eq. (40) and Algorithm 3 with reversed quadratic penalty
sign `-(1 / delta) * ‖y - x‖ ^ 2`. -/
def litPGDModel {N : ℕ} (delta : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (g x y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  f x + inner ℝ g (y - x) - (1 / delta) * ‖y - x‖ ^ 2

/-- Definitional unfolding of `litPGDModel`. -/
theorem litPGDModel_def {N : ℕ} (delta : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (g x y : EuclideanSpace ℝ (Fin N)) :
    litPGDModel delta f g x y =
      f x + inner ℝ g (y - x) - (1 / delta) * ‖y - x‖ ^ 2 := rfl

private def z4 : ℂ := Complex.exp (Complex.I * ↑(Real.pi / 4))

private theorem z4_sq : z4 ^ 2 = Complex.I := by
  rw [z4, ← Complex.exp_nat_mul]
  have h : (2 : ℕ) * (Complex.I * ↑(Real.pi / 4)) = (↑Real.pi / 2) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]

private theorem z4_pow_four : z4 ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, z4_sq, Complex.I_sq]

private theorem z4_pow_eight : z4 ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, z4_pow_four, neg_one_sq]

private theorem star_z4 : star z4 = -Complex.I * z4 := by
  have h1 : star z4 * z4 = 1 := by
    rw [z4, ← starRingEnd_apply, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    rw [Complex.exp_neg, inv_mul_cancel₀ (Complex.exp_ne_zero _)]
  have h2 : (-Complex.I * z4) * z4 = 1 := by
    calc (-Complex.I * z4) * z4 = -Complex.I * z4 ^ 2 := by ring
      _ = -Complex.I * Complex.I := by rw [z4_sq]
      _ = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2.symm)

private theorem inv_z4 : z4⁻¹ = star z4 := by
  refine inv_eq_of_mul_eq_one_left ?_
  rw [z4, ← starRingEnd_apply, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, neg_mul, Complex.exp_neg, inv_mul_cancel₀ (Complex.exp_ne_zero _)]

private theorem cexp_qpi_c {a : ℂ} (n : ℕ) (ha : a = Complex.I * ((n : ℂ) * (↑Real.pi / 4))) :
    Complex.exp a = z4 ^ n := by
  rw [ha, show Complex.I * ((n : ℂ) * (↑Real.pi / 4)) =
      (n : ℕ) * (Complex.I * ↑(Real.pi / 4)) by push_cast; ring,
    Complex.exp_nat_mul, z4]

private theorem cexp_neg_qpi_c {a : ℂ} (n : ℕ)
    (ha : a = -(Complex.I * ((n : ℂ) * (↑Real.pi / 4)))) :
    Complex.exp a = (star z4) ^ n := by
  rw [ha, Complex.exp_neg, cexp_qpi_c n rfl, ← inv_pow, inv_z4]

private theorem conj_z4 : (starRingEnd ℂ) z4 = -Complex.I * z4 := star_z4

private theorem erratum1_eavesMat_x :
    let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 5 / 4, 11 / 4]
    eavesMat 1 theta x = !![-Complex.I, 1; -Complex.I, 1; Complex.I, 1] := by
  intro theta x
  ext n i; fin_cases n <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, eavesMat_apply,
      steeringVec_apply, theta, x, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.sin_pi_div_two, Real.sin_zero,
      mul_one, mul_zero, div_one, Complex.ofReal_zero, Complex.exp_zero, star_one, Complex.star_def]
  · rw [cexp_qpi_c 2 (by push_cast; ring), z4_sq, Complex.conj_I]
  · rw [cexp_qpi_c 10 (by push_cast; ring),
      show z4 ^ 10 = z4 ^ 8 * z4 ^ 2 by ring, z4_pow_eight, z4_sq, one_mul, Complex.conj_I]
  · rw [cexp_qpi_c 22 (by push_cast; ring),
      show z4 ^ 22 = (z4 ^ 8) ^ 2 * z4 ^ 4 * z4 ^ 2 by ring, z4_pow_eight, z4_pow_four,
      z4_sq, one_pow, one_mul, neg_one_mul, map_neg, Complex.conj_I, neg_neg]

private theorem erratum1_gramMat_x :
    let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 5 / 4, 11 / 4]
    zfGramMat 1 theta x = !![3, Complex.I; -Complex.I, 3] := by
  intro theta x; rw [zfGramMat_def, erratum1_eavesMat_x]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem erratum1_gramMat_x_det :
    let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 5 / 4, 11 / 4]
    (zfGramMat 1 theta x).det = 8 := by
  intro theta x; rw [erratum1_gramMat_x, Matrix.det_fin_two]
  simp [Complex.I_mul_I]; norm_num

private theorem erratum1_gramMat_x_inv :
    let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 5 / 4, 11 / 4]
    (zfGramMat 1 theta x)⁻¹ = (1 / 8 : ℂ) • !![3, -Complex.I; Complex.I, 3] := by
  intro theta x
  rw [Matrix.inv_def, erratum1_gramMat_x_det, erratum1_gramMat_x, Ring.inverse_eq_inv']
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

private theorem erratum1_couplingRow_x :
    let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 5 / 4, 11 / 4]
    eavesCouplingRow 1 1 (Real.pi / 6) theta x = !![-z4, Complex.I * z4] := by
  intro theta x
  ext j i; fin_cases j; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, eavesCouplingRow_apply, Fin.sum_univ_three,
      theta, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.of_apply, Real.sin_pi_div_six, Real.sin_pi_div_two, Real.sin_zero,
      Real.sqrt_one, Complex.ofReal_one, one_mul, sub_zero]
  · rw [cexp_neg_qpi_c 1 (by push_cast; ring), cexp_neg_qpi_c 5 (by push_cast; ring),
      cexp_neg_qpi_c 11 (by push_cast; ring), star_z4]
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq, neg_one_sq]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc (-Complex.I * z4) ^ 1 + (-Complex.I * z4) ^ 5 + (-Complex.I * z4) ^ 11
        = -Complex.I * z4 + (-Complex.I) * (Complex.I ^ 4) * (z4 ^ 4 * z4) +
            (-Complex.I) * (Complex.I ^ 2) ^ 5 * (z4 ^ 8 * z4 ^ 2 * z4) := by ring
      _ = -Complex.I * z4 + (-Complex.I) * 1 * (-1 * z4) +
            (-Complex.I) * (-1) ^ 5 * (1 * Complex.I * z4) := by
          rw [hI4, hI2, z4_pow_four, z4_pow_eight, z4_sq]
      _ = Complex.I ^ 2 * z4 := by ring
      _ = -z4 := by rw [hI2]; ring
  · rw [cexp_qpi_c 1 (by push_cast; ring), cexp_qpi_c 5 (by push_cast; ring),
      cexp_qpi_c 11 (by push_cast; ring), pow_one,
      show z4 ^ 5 = z4 ^ 4 * z4 by ring, show z4 ^ 11 = z4 ^ 8 * z4 ^ 2 * z4 by ring,
      z4_pow_four, z4_pow_eight, z4_sq]
    ring

/-- Witness point `x = [1/4, 5/4, 11/4]` lies in `movingRegion (13/4) (1/2)`. -/
theorem erratum1_x_mem_movingRegion :
    WithLp.toLp 2 ![1 / 4, 5 / 4, 11 / 4] ∈ movingRegion (13 / 4) (1 / 2) := by
  rw [mem_movingRegion_iff]
  have hlo : ∀ j, movingLower (N := 3) (13 / 4) (1 / 2) j =
      (13 / 4 - ((3 : ℝ) - 1) * (1 / 2)) / 3 * (j : ℝ) + (j : ℝ) * (1 / 2) := fun _ ↦ rfl
  have hhi : ∀ j, movingUpper (N := 3) (13 / 4) (1 / 2) j =
      (13 / 4 - ((3 : ℝ) - 1) * (1 / 2)) / 3 * ((j : ℝ) + 1) + (j : ℝ) * (1 / 2) := fun _ ↦ rfl
  intro i; fin_cases i <;> norm_num [hlo, hhi]

/-- At `x = [1/4, 5/4, 11/4]` and `theta = [π/2, 0]`, the zero-forcing Gram matrix is
invertible (`det = 8`). -/
theorem erratum1_isUnit_det_x :
    IsUnit (zfGramMat 1 ![Real.pi / 2, 0] (WithLp.toLp 2 ![1 / 4, 5 / 4, 11 / 4])).det := by
  rw [erratum1_gramMat_x_det]; exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- At `x = [1/4, 5/4, 11/4]`, the zero-forcing gain loss equals `1`. -/
theorem erratum1_zfLoss_x :
    zfLoss 1 1 (Real.pi / 6) ![Real.pi / 2, 0] (WithLp.toLp 2 ![1 / 4, 5 / 4, 11 / 4]) = 1 := by
  rw [zfLoss_def, erratum1_couplingRow_x, erratum1_gramMat_x_inv]
  simp only [Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.conjTranspose_apply, smul_eq_mul, Complex.star_def, map_neg, map_mul, Complex.conj_I,
    conj_z4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hz : (-z4 * ((1 / 8 : ℂ) * 3) + Complex.I * z4 * ((1 / 8 : ℂ) * Complex.I)) *
        -(-Complex.I * z4) +
      (-z4 * ((1 / 8 : ℂ) * -Complex.I) + Complex.I * z4 * ((1 / 8 : ℂ) * 3)) *
        (-Complex.I * (-Complex.I * z4)) = 1 := by
    calc _ = (-(3 / 8 : ℂ) + (1 / 8 : ℂ) * Complex.I ^ 2) * Complex.I * z4 ^ 2 +
          ((1 / 8 : ℂ) + (3 / 8 : ℂ)) * Complex.I ^ 3 * z4 ^ 2 := by ring
      _ = (-(3 / 8 : ℂ) + (1 / 8 : ℂ) * (-1)) * Complex.I * Complex.I +
          ((1 / 8 : ℂ) + (3 / 8 : ℂ)) * (Complex.I * (-1)) * Complex.I := by
          rw [z4_sq, show Complex.I ^ 3 = Complex.I * Complex.I ^ 2 by ring, Complex.I_sq]
      _ = -(1 / 2 : ℂ) * Complex.I ^ 2 - (1 / 2 : ℂ) * Complex.I ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  rw [hz, Complex.one_re]

private theorem erratum1_couplingRowDeriv_x0 :
    let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 5 / 4, 11 / 4]
    eavesCouplingRowDeriv 1 1 (Real.pi / 6) theta x 0 =
      !![-(↑Real.pi * z4), ↑Real.pi * Complex.I * z4] := by
  intro theta x
  ext j i; fin_cases j; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, eavesCouplingRowDeriv_apply, theta, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Real.sin_pi_div_six,
      Real.sin_pi_div_two, Real.sin_zero, Real.sqrt_one, Complex.ofReal_one, one_mul, sub_zero,
      div_one]
  · rw [cexp_qpi_c 1 (by push_cast; ring), pow_one]; push_cast; ring
  · rw [cexp_qpi_c 3 (by push_cast; ring), show z4 ^ 3 = z4 ^ 2 * z4 by ring, z4_sq]
    push_cast; ring

private theorem erratum1_couplingRowDeriv_x1 :
    let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 5 / 4, 11 / 4]
    eavesCouplingRowDeriv 1 1 (Real.pi / 6) theta x 1 =
      !![↑Real.pi * z4, -(↑Real.pi * Complex.I * z4)] := by
  intro theta x
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : (-Complex.I) ^ 3 = Complex.I := by
    calc (-Complex.I) ^ 3 = -(Complex.I ^ 2) * Complex.I := by ring
      _ = Complex.I := by rw [hI2]; ring
  ext j i; fin_cases j; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, eavesCouplingRowDeriv_apply, theta, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Real.sin_pi_div_six,
      Real.sin_pi_div_two, Real.sin_zero, Real.sqrt_one, Complex.ofReal_one, one_mul, sub_zero,
      div_one]
  · rw [cexp_neg_qpi_c 3 (by push_cast; ring), star_z4,
      show (-Complex.I * z4) ^ 3 = (-Complex.I) ^ 3 * (z4 ^ 2 * z4) by ring, z4_sq, hI3]
    push_cast
    calc (2 * ↑Real.pi) * (1 / 2 - 1 : ℂ) * (Complex.I * (Complex.I * z4))
        = -(↑Real.pi * (Complex.I ^ 2 * z4)) := by ring
      _ = ↑Real.pi * z4 := by rw [hI2]; ring
  · rw [cexp_qpi_c 7 (by push_cast; ring),
      show z4 ^ 7 = z4 ^ 4 * z4 ^ 2 * z4 by ring, z4_pow_four, z4_sq]
    push_cast; ring

private theorem erratum1_couplingRowDeriv_x2 :
    let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 5 / 4, 11 / 4]
    eavesCouplingRowDeriv 1 1 (Real.pi / 6) theta x 2 =
      !![↑Real.pi * Complex.I * z4, -(↑Real.pi * z4)] := by
  intro theta x
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI9 : (-Complex.I) ^ 9 = -Complex.I := by
    calc (-Complex.I) ^ 9 = (Complex.I ^ 2) ^ 4 * (-Complex.I) := by ring
      _ = -Complex.I := by rw [hI2]; ring
  ext j i; fin_cases j; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, eavesCouplingRowDeriv_apply, theta, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.of_apply, Real.sin_pi_div_six, Real.sin_pi_div_two, Real.sin_zero,
      Real.sqrt_one, Complex.ofReal_one, one_mul, sub_zero, div_one]
  · rw [cexp_neg_qpi_c 9 (by push_cast; ring), star_z4,
      show (-Complex.I * z4) ^ 9 = (-Complex.I) ^ 9 * (z4 ^ 8 * z4) by ring, z4_pow_eight, hI9]
    push_cast; ring
  · rw [cexp_qpi_c 13 (by push_cast; ring),
      show z4 ^ 13 = z4 ^ 8 * z4 ^ 4 * z4 by ring, z4_pow_eight, z4_pow_four]
    push_cast; ring

private theorem erratum1_dG_x (n : Fin 3) :
    let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 5 / 4, 11 / 4]
    (eavesMatDeriv 1 theta x n)ᴴ * eavesMat 1 theta x +
        (eavesMat 1 theta x)ᴴ * eavesMatDeriv 1 theta x n =
      if n = 2 then !![0, (2 * Real.pi : ℂ); (2 * Real.pi : ℂ), 0]
      else !![0, (-2 * Real.pi : ℂ); (-2 * Real.pi : ℂ), 0] := by
  intro theta x
  have hderiv : ∀ m : Fin 3,
      eavesMatDeriv 1 theta x m = Matrix.of fun k i ↦
        if k = m ∧ i = 0 then (if m = 2 then (2 * Real.pi : ℂ) else (-2 * Real.pi : ℂ))
        else 0 := by
    intro m
    ext k i
    by_cases hkm : k = m
    · subst hkm; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, eavesMatDeriv_apply, Matrix.of_apply, ↓reduceIte,
          theta, x, Matrix.cons_val_zero, Real.sin_pi_div_two, mul_one, div_one, true_and]
        fin_cases k
        · rw [cexp_neg_qpi_c 4 (by push_cast; ring), star_z4, mul_pow,
            show (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq, z4_pow_four]
          push_cast; ring
        · rw [cexp_neg_qpi_c 12 (by push_cast; ring), star_z4, mul_pow,
            show (-Complex.I) ^ 12 = (Complex.I ^ 2) ^ 6 by ring, Complex.I_sq,
            show z4 ^ 12 = z4 ^ 8 * z4 ^ 4 by ring, z4_pow_eight, z4_pow_four]
          push_cast; ring
        · rw [cexp_neg_qpi_c 24 (by push_cast; ring), star_z4, mul_pow,
            show (-Complex.I) ^ 24 = (Complex.I ^ 2) ^ 12 by ring, Complex.I_sq,
            show z4 ^ 24 = (z4 ^ 8) ^ 3 by ring, z4_pow_eight]
          push_cast; ring
      · simp [Fin.mk_one, Fin.isValue, eavesMatDeriv_apply, theta]
    · simp [eavesMatDeriv_apply, hkm]
  rw [erratum1_eavesMat_x]
  fin_cases n <;> rw [hderiv _] <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.mul_apply,
      Fin.sum_univ_three, Complex.conj_ofReal, map_ofNat] <;> ring

private theorem erratum1_Ginv_hH :
    let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 5 / 4, 11 / 4]
    (zfGramMat 1 theta x)⁻¹ * (eavesCouplingRow 1 1 (Real.pi / 6) theta x)ᴴ =
      !![(Complex.I / 2) * z4; -(1 / 2 : ℂ) * z4] := by
  intro theta x
  rw [erratum1_gramMat_x_inv, erratum1_couplingRow_x]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul, Complex.star_def, map_neg,
      map_mul, Complex.conj_I, conj_z4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · calc (1 / 8 : ℂ) * 3 * -(-Complex.I * z4) +
          (1 / 8 : ℂ) * -Complex.I * (-Complex.I * (-Complex.I * z4))
        = (3 / 8 : ℂ) * Complex.I * z4 - (1 / 8 : ℂ) * Complex.I ^ 3 * z4 := by ring
      _ = (3 / 8 : ℂ) * Complex.I * z4 - (1 / 8 : ℂ) * (Complex.I * (-1)) * z4 := by
          rw [show Complex.I ^ 3 = Complex.I * Complex.I ^ 2 by ring, Complex.I_sq]
      _ = (Complex.I / 2) * z4 := by ring
  · calc (1 / 8 : ℂ) * Complex.I * -(-Complex.I * z4) +
          (1 / 8 : ℂ) * 3 * (-Complex.I * (-Complex.I * z4))
        = (1 / 2 : ℂ) * Complex.I ^ 2 * z4 := by ring
      _ = -(1 / 2 : ℂ) * z4 := by rw [Complex.I_sq]; ring

private theorem erratum1_h_Ginv :
    let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 5 / 4, 11 / 4]
    eavesCouplingRow 1 1 (Real.pi / 6) theta x * (zfGramMat 1 theta x)⁻¹ =
      !![-(1 / 2 : ℂ) * z4, (Complex.I / 2) * z4] := by
  intro theta x
  rw [erratum1_couplingRow_x, erratum1_gramMat_x_inv]
  ext i j; fin_cases i; fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc -z4 * ((1 / 8 : ℂ) * 3) + Complex.I * z4 * ((1 / 8 : ℂ) * Complex.I)
        = -(3 / 8 : ℂ) * z4 + (1 / 8 : ℂ) * Complex.I ^ 2 * z4 := by ring
      _ = -(1 / 2 : ℂ) * z4 := by rw [Complex.I_sq]; ring
  · simp [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- At `x = [1/4, 5/4, 11/4]`, the closed-form gradient of `zfLoss` equals `[2π, -2π, 0]`. -/
theorem erratum1_gradXZfLoss_x :
    gradXZfLoss 1 1 (Real.pi / 6) ![Real.pi / 2, 0] (WithLp.toLp 2 ![1 / 4, 5 / 4, 11 / 4]) =
      WithLp.toLp 2 ![2 * Real.pi, -2 * Real.pi, 0] := by
  let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 5 / 4, 11 / 4]
  have hmid (n : Fin 3) :
      (eavesCouplingRow 1 1 (Real.pi / 6) theta x * (-(zfGramMat 1 theta x)⁻¹ *
        ((eavesMatDeriv 1 theta x n)ᴴ * eavesMat 1 theta x +
          (eavesMat 1 theta x)ᴴ * eavesMatDeriv 1 theta x n) * (zfGramMat 1 theta x)⁻¹) *
        (eavesCouplingRow 1 1 (Real.pi / 6) theta x)ᴴ) 0 0 = 0 := by
    have hre : (eavesCouplingRow 1 1 (Real.pi / 6) theta x * (-(zfGramMat 1 theta x)⁻¹ *
        ((eavesMatDeriv 1 theta x n)ᴴ * eavesMat 1 theta x +
          (eavesMat 1 theta x)ᴴ * eavesMatDeriv 1 theta x n) * (zfGramMat 1 theta x)⁻¹) *
        (eavesCouplingRow 1 1 (Real.pi / 6) theta x)ᴴ) 0 0 =
        -((eavesCouplingRow 1 1 (Real.pi / 6) theta x * (zfGramMat 1 theta x)⁻¹) *
          ((eavesMatDeriv 1 theta x n)ᴴ * eavesMat 1 theta x +
            (eavesMat 1 theta x)ᴴ * eavesMatDeriv 1 theta x n) *
          ((zfGramMat 1 theta x)⁻¹ * (eavesCouplingRow 1 1 (Real.pi / 6) theta x)ᴴ)) 0 0 := by
      simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_apply]
    rw [hre, erratum1_h_Ginv, erratum1_Ginv_hH, erratum1_dG_x]
    fin_cases n <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
    · calc -(((-(1 / 2 : ℂ) * z4 * 0 + (Complex.I / 2) * z4 * (-2 * ↑Real.pi)) *
              ((Complex.I / 2) * z4) +
            (-(1 / 2 : ℂ) * z4 * (-2 * ↑Real.pi) + (Complex.I / 2) * z4 * 0) *
              (-(1 / 2 : ℂ) * z4)))
          = (Real.pi / 2 : ℂ) * (Complex.I ^ 2 + 1) * z4 ^ 2 := by ring
        _ = 0 := by rw [Complex.I_sq]; ring
    · calc -(((-(1 / 2 : ℂ) * z4 * 0 + (Complex.I / 2) * z4 * (-2 * ↑Real.pi)) *
              ((Complex.I / 2) * z4) +
            (-(1 / 2 : ℂ) * z4 * (-2 * ↑Real.pi) + (Complex.I / 2) * z4 * 0) *
              (-(1 / 2 : ℂ) * z4)))
          = (Real.pi / 2 : ℂ) * (Complex.I ^ 2 + 1) * z4 ^ 2 := by ring
        _ = 0 := by rw [Complex.I_sq]; ring
    · calc -(((-(1 / 2 : ℂ) * z4 * 0 + (Complex.I / 2) * z4 * (2 * ↑Real.pi)) *
              ((Complex.I / 2) * z4) +
            (-(1 / 2 : ℂ) * z4 * (2 * ↑Real.pi) + (Complex.I / 2) * z4 * 0) *
              (-(1 / 2 : ℂ) * z4)))
          = -((Real.pi / 2 : ℂ) * (Complex.I ^ 2 + 1) * z4 ^ 2) := by ring
        _ = 0 := by rw [Complex.I_sq]; ring
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  ext n
  rw [gradXZfLoss_apply, partialZfLoss_def]
  have hassoc : ∀ (A : Matrix (Fin 1) (Fin 2) ℂ),
      (A * (zfGramMat 1 theta x)⁻¹ * (eavesCouplingRow 1 1 (Real.pi / 6) theta x)ᴴ +
        eavesCouplingRow 1 1 (Real.pi / 6) theta x * (zfGramMat 1 theta x)⁻¹ * Aᴴ +
        eavesCouplingRow 1 1 (Real.pi / 6) theta x * (-(zfGramMat 1 theta x)⁻¹ *
          ((eavesMatDeriv 1 theta x n)ᴴ * eavesMat 1 theta x +
            (eavesMat 1 theta x)ᴴ * eavesMatDeriv 1 theta x n) * (zfGramMat 1 theta x)⁻¹) *
          (eavesCouplingRow 1 1 (Real.pi / 6) theta x)ᴴ) 0 0 =
        (A * ((zfGramMat 1 theta x)⁻¹ * (eavesCouplingRow 1 1 (Real.pi / 6) theta x)ᴴ)) 0 0 +
        ((eavesCouplingRow 1 1 (Real.pi / 6) theta x * (zfGramMat 1 theta x)⁻¹) * Aᴴ) 0 0 +
        (eavesCouplingRow 1 1 (Real.pi / 6) theta x * (-(zfGramMat 1 theta x)⁻¹ *
          ((eavesMatDeriv 1 theta x n)ᴴ * eavesMat 1 theta x +
            (eavesMat 1 theta x)ᴴ * eavesMatDeriv 1 theta x n) * (zfGramMat 1 theta x)⁻¹) *
          (eavesCouplingRow 1 1 (Real.pi / 6) theta x)ᴴ) 0 0 := by
    intro A; simp only [Matrix.add_apply, Matrix.mul_assoc]
  rw [hassoc, hmid n, erratum1_Ginv_hH, erratum1_h_Ginv]
  fin_cases n <;> dsimp only
  · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, erratum1_couplingRowDeriv_x0]
    simp only [Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, conj_z4,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    refine (congrArg Complex.re (show _ = (2 * (Real.pi : ℂ)) from ?_)).trans (by simp)
    ring_nf; rw [z4_sq]; ring_nf; simp only [Complex.I_sq]; push_cast; ring
  · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, erratum1_couplingRowDeriv_x1]
    simp only [Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, conj_z4,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    refine (congrArg Complex.re (show _ = (-2 * (Real.pi : ℂ)) from ?_)).trans (by simp)
    ring_nf; rw [z4_sq]; ring_nf; simp only [Complex.I_sq]; push_cast; ring
  · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, erratum1_couplingRowDeriv_x2]
    simp only [Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, conj_z4,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero]
    refine (congrArg Complex.re (show _ = (0 : ℂ) from ?_)).trans (by simp)
    ring_nf; rw [z4_sq]; ring_nf; simp only [hI3]; ring

/-- Projected PGD step at `x = [1/4, 5/4, 11/4]` with `delta = 1 / (2π)` equals
`x' = [0, 2, 11/4]`. -/
theorem erratum1_xNext_eq :
    let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 5 / 4, 11 / 4]
    boxProj (13 / 4) (1 / 2) (x - (1 / (2 * Real.pi)) • gradXZfLoss 1 1 (Real.pi / 6) theta x) =
      WithLp.toLp 2 ![0, 2, 11 / 4] := by
  intro theta x
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hxstep :
      x - (1 / (2 * Real.pi)) • gradXZfLoss 1 1 (Real.pi / 6) theta x =
        WithLp.toLp 2 ![-3 / 4, 9 / 4, 11 / 4] := by
    rw [erratum1_gradXZfLoss_x]
    ext i; fin_cases i <;> simp [Fin.isValue, x] <;> field_simp [hpi] <;> ring
  have hlo : ∀ j, movingLower (N := 3) (13 / 4) (1 / 2) j =
      (13 / 4 - ((3 : ℝ) - 1) * (1 / 2)) / 3 * (j : ℝ) + (j : ℝ) * (1 / 2) := fun _ ↦ rfl
  have hhi : ∀ j, movingUpper (N := 3) (13 / 4) (1 / 2) j =
      (13 / 4 - ((3 : ℝ) - 1) * (1 / 2)) / 3 * ((j : ℝ) + 1) + (j : ℝ) * (1 / 2) := fun _ ↦ rfl
  rw [hxstep]
  ext i; rw [boxProj_apply]
  fin_cases i <;> norm_num [hlo, hhi]

/-- The updated configuration `x' = [0, 2, 11/4]` lies in `movingRegion (13/4) (1/2)`. -/
theorem erratum1_xNext_mem_movingRegion :
    WithLp.toLp 2 ![0, 2, 11 / 4] ∈ movingRegion (13 / 4) (1 / 2) := by
  rw [← erratum1_xNext_eq]; exact boxProj_mem_movingRegion (by norm_num) _

private theorem erratum1_eavesMat_xNext :
    let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let x' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 2, 11 / 4]
    eavesMat 1 theta x' = !![1, 1; 1, 1; Complex.I, 1] := by
  intro theta x'
  ext n i; fin_cases n <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, eavesMat_apply,
      steeringVec_apply, theta, x', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.sin_pi_div_two, Real.sin_zero,
      mul_one, mul_zero, div_one, Complex.ofReal_zero, Complex.exp_zero, star_one, Complex.star_def]
  · rw [cexp_qpi_c 16 (by push_cast; ring),
      show z4 ^ 16 = (z4 ^ 8) ^ 2 by ring, z4_pow_eight, one_pow, map_one]
  · rw [cexp_qpi_c 22 (by push_cast; ring),
      show z4 ^ 22 = (z4 ^ 8) ^ 2 * z4 ^ 4 * z4 ^ 2 by ring, z4_pow_eight, z4_pow_four,
      z4_sq, one_pow, one_mul, neg_one_mul, map_neg, Complex.conj_I, neg_neg]

private theorem erratum1_gramMat_xNext :
    let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let x' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 2, 11 / 4]
    zfGramMat 1 theta x' = !![3, 2 - Complex.I; 2 + Complex.I, 3] := by
  intro theta x'; rw [zfGramMat_def, erratum1_eavesMat_xNext]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem erratum1_gramMat_xNext_det :
    let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let x' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 2, 11 / 4]
    (zfGramMat 1 theta x').det = 4 := by
  intro theta x'; rw [erratum1_gramMat_xNext, Matrix.det_fin_two]
  simp; ring_nf; rw [Complex.I_sq]; norm_num

private theorem erratum1_gramMat_xNext_inv :
    let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let x' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 2, 11 / 4]
    (zfGramMat 1 theta x')⁻¹ = (1 / 4 : ℂ) • !![3, -2 + Complex.I; -2 - Complex.I, 3] := by
  intro theta x'
  rw [Matrix.inv_def, erratum1_gramMat_xNext_det, erratum1_gramMat_xNext, Ring.inverse_eq_inv']
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> ring

private theorem erratum1_couplingRow_xNext :
    let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let x' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 2, 11 / 4]
    eavesCouplingRow 1 1 (Real.pi / 6) theta x' = !![2 - z4, 2 + Complex.I * z4] := by
  intro theta x'
  ext j i; fin_cases j; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, eavesCouplingRow_apply, Fin.sum_univ_three,
      theta, x', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.of_apply, Real.sin_pi_div_six, Real.sin_pi_div_two, Real.sin_zero,
      Real.sqrt_one, Complex.ofReal_one, one_mul, mul_zero, zero_mul, Complex.ofReal_zero,
      Complex.exp_zero, sub_zero]
  · rw [cexp_neg_qpi_c 8 (by push_cast; ring), cexp_neg_qpi_c 11 (by push_cast; ring), star_z4]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc 1 + (-Complex.I * z4) ^ 8 + (-Complex.I * z4) ^ 11
        = 1 + (Complex.I ^ 2) ^ 4 * z4 ^ 8 +
            (-Complex.I) * (Complex.I ^ 2) ^ 5 * (z4 ^ 8 * z4 ^ 2 * z4) := by ring
      _ = 1 + (-1) ^ 4 * 1 + (-Complex.I) * (-1) ^ 5 * (1 * Complex.I * z4) := by
          rw [hI2, z4_pow_eight, z4_sq]
      _ = 2 + Complex.I ^ 2 * z4 := by ring
      _ = 2 - z4 := by rw [hI2]; ring
  · rw [cexp_qpi_c 8 (by push_cast; ring), cexp_qpi_c 11 (by push_cast; ring),
      show z4 ^ 11 = z4 ^ 8 * z4 ^ 2 * z4 by ring, z4_pow_eight, z4_sq]
    ring

/-- At `x' = [0, 2, 11/4]`, the zero-forcing Gram matrix is invertible (`det = 4`). -/
theorem erratum1_isUnit_det_xNext :
    IsUnit (zfGramMat 1 ![Real.pi / 2, 0] (WithLp.toLp 2 ![0, 2, 11 / 4])).det := by
  rw [erratum1_gramMat_xNext_det]; exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- At `x' = [0, 2, 11/4]`, the zero-forcing gain loss equals `3`. -/
theorem erratum1_zfLoss_xNext :
    zfLoss 1 1 (Real.pi / 6) ![Real.pi / 2, 0] (WithLp.toLp 2 ![0, 2, 11 / 4]) = 3 := by
  rw [zfLoss_def, erratum1_couplingRow_xNext, erratum1_gramMat_xNext_inv]
  simp only [Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.conjTranspose_apply, smul_eq_mul, Complex.star_def, map_sub, map_add, map_mul,
    map_ofNat, Complex.conj_I, conj_z4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : (2 - z4) * ((1 / 4 : ℂ) * 3) +
      (2 + Complex.I * z4) * ((1 / 4 : ℂ) * (-2 - Complex.I)) =
      (1 / 4 : ℂ) * ((2 - 2 * Complex.I) - (2 + 2 * Complex.I) * z4) := by
    ring_nf; rw [Complex.I_sq]; ring
  have h2 : (2 - z4) * ((1 / 4 : ℂ) * (-2 + Complex.I)) +
      (2 + Complex.I * z4) * ((1 / 4 : ℂ) * 3) =
      (1 / 4 : ℂ) * ((2 + 2 * Complex.I) + (2 + 2 * Complex.I) * z4) := by ring
  have h3 : 2 + -Complex.I * (-Complex.I * z4) = 2 - z4 := by
    calc 2 + -Complex.I * (-Complex.I * z4) = 2 + Complex.I ^ 2 * z4 := by ring
      _ = 2 - z4 := by rw [Complex.I_sq]; ring
  rw [h1, h2, h3]
  have hz : (1 / 4 : ℂ) * ((2 - 2 * Complex.I) - (2 + 2 * Complex.I) * z4) *
        (2 - -Complex.I * z4) +
      (1 / 4 : ℂ) * ((2 + 2 * Complex.I) + (2 + 2 * Complex.I) * z4) * (2 - z4) = 3 := by
    calc _ = (2 : ℂ) - Complex.I * z4 ^ 2 +
          (Complex.I ^ 2 + 1) * (-1 / 2 : ℂ) * (z4 + z4 ^ 2) := by ring
      _ = (2 : ℂ) - Complex.I * z4 ^ 2 := by rw [Complex.I_sq]; ring
      _ = (3 : ℂ) := by rw [z4_sq, ← sq, Complex.I_sq]; norm_num
  rw [hz]; simp

/-- Erratum 1 genuine-carrier counterexample: at `N = 3, M = 2, L = 13/4, dMin = 1/2`,
`x = [1/4, 5/4, 11/4] ∈ movingRegion`, and `delta = 1 / (2π)`, the literal Algorithm 3 quadratic
model `litPGDModel` accepts the step (`litPGDModel ≤ zfLoss x'`) even though `zfLoss` strictly
increases (`1 < 3`), whereas the repaired `pgdQuadModel` strictly rejects the step
(`pgdQuadModel < zfLoss x'`) while satisfying `pgdQuadModel ≤ zfLoss x`. -/
theorem erratum1_pgd_counterexample :
    let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 5 / 4, 11 / 4]
    let delta : ℝ := 1 / (2 * Real.pi)
    let g := gradXZfLoss 1 1 (Real.pi / 6) theta x
    let x' := boxProj (13 / 4) (1 / 2) (x - delta • g)
    0 < (1 / 2 : ℝ) ∧ ((3 : ℝ) - 1) * (1 / 2) < 13 / 4 ∧ 0 < delta ∧
      theta 0 ≠ theta 1 ∧ x ∈ movingRegion (13 / 4) (1 / 2) ∧
      x' ∈ movingRegion (13 / 4) (1 / 2) ∧
      IsUnit (zfGramMat 1 theta x).det ∧ IsUnit (zfGramMat 1 theta x').det ∧
      litPGDModel delta (zfLoss 1 1 (Real.pi / 6) theta) g x x' ≤
        zfLoss 1 1 (Real.pi / 6) theta x' ∧
      zfLoss 1 1 (Real.pi / 6) theta x < zfLoss 1 1 (Real.pi / 6) theta x' ∧
      pgdQuadModel delta (zfLoss 1 1 (Real.pi / 6) theta) g x x' <
        zfLoss 1 1 (Real.pi / 6) theta x' ∧
      pgdQuadModel delta (zfLoss 1 1 (Real.pi / 6) theta) g x x' ≤
        zfLoss 1 1 (Real.pi / 6) theta x := by
  intro theta x delta g x'
  have hx' : x' = WithLp.toLp 2 ![0, 2, 11 / 4] := erratum1_xNext_eq
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdelta : 0 < delta := div_pos zero_lt_one (mul_pos two_pos hpi)
  have hinner : inner ℝ g (x' - x) = -2 * Real.pi := by
    rw [show g = WithLp.toLp 2 ![2 * Real.pi, -2 * Real.pi, 0] from erratum1_gradXZfLoss_x,
      hx', PiLp.inner_apply, Fin.sum_univ_three]
    simp [x]; ring
  have hnormSq : ‖x' - x‖ ^ 2 = 5 / 8 := by
    rw [hx', EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [x]; norm_num
  have hquad : (1 / delta) * ‖x' - x‖ ^ 2 = 5 * Real.pi / 4 := by
    rw [hnormSq]; dsimp [delta]; field_simp [hpi.ne']; ring
  have hloss_x : zfLoss 1 1 (Real.pi / 6) theta x = 1 := erratum1_zfLoss_x
  have hloss_x' : zfLoss 1 1 (Real.pi / 6) theta x' = 3 := hx' ▸ erratum1_zfLoss_xNext
  have hlit : litPGDModel delta (zfLoss 1 1 (Real.pi / 6) theta) g x x' =
      1 - 13 * Real.pi / 4 := by
    rw [litPGDModel_def, hloss_x, hinner, hquad]; ring
  have hrep : pgdQuadModel delta (zfLoss 1 1 (Real.pi / 6) theta) g x x' =
      1 - 3 * Real.pi / 4 := by
    rw [pgdQuadModel_def, hloss_x, hinner, hquad]; ring
  have hdesc : pgdQuadModel delta (zfLoss 1 1 (Real.pi / 6) theta) g x x' ≤
      zfLoss 1 1 (Real.pi / 6) theta x :=
    pgdQuadModel_le_of_proj hdelta (zfLoss 1 1 (Real.pi / 6) theta) erratum1_x_mem_movingRegion
      fun y hy ↦ inner_sub_boxProj_le_zero _ hy
  refine ⟨by norm_num, by norm_num, hdelta, ?_, erratum1_x_mem_movingRegion,
    hx' ▸ erratum1_xNext_mem_movingRegion, erratum1_isUnit_det_x, hx' ▸ erratum1_isUnit_det_xNext,
    ?_, ?_, ?_, hdesc⟩
  · simp only [theta, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact div_ne_zero hpi.ne' two_ne_zero
  · linarith
  · linarith
  · linarith

/-! ### Erratum 2: Eq. (33) inner product pairing `2 Re(xᵀ y)` -/

/-- Literal complex transpose pairing `2 Re(uᵀ v)` printed in Eq. (33). -/
def litTransposeInner {N : ℕ} (u v : EuclideanSpace ℂ (Fin N)) : ℝ :=
  2 * (∑ n : Fin N, u n * v n).re

/-- Definitional unfolding of `litTransposeInner`. -/
theorem litTransposeInner_def {N : ℕ} (u v : EuclideanSpace ℂ (Fin N)) :
    litTransposeInner u v = 2 * (∑ n : Fin N, u n * v n).re := rfl

/-- Literal doubled real inner product `2 ⟨u, v⟩` obtained by applying Eq. (33) to real position
vectors. -/
def litDoubleRealInner {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) : ℝ :=
  2 * inner ℝ u v

/-- Definitional unfolding of `litDoubleRealInner`. -/
theorem litDoubleRealInner_def {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) :
    litDoubleRealInner u v = 2 * inner ℝ u v := rfl

private theorem erratum2_norm_w :
    ‖WithLp.toLp 2 ![(3 / 5 : ℂ), (4 / 5 : ℂ) * Complex.I]‖ = 1 := by
  let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℂ), (4 / 5 : ℂ) * Complex.I]
  have hsq : ‖w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq (𝕜 := ℂ), Fin.sum_univ_two]
    simp only [w, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [Complex.normSq_apply]
  nlinarith [norm_nonneg w]

private theorem erratum2_x_mem_movingRegion :
    WithLp.toLp 2 ![0, 3 / 2] ∈ movingRegion (N := 2) 2 (1 / 2) := by
  rw [mem_movingRegion_iff]
  have hlo : ∀ j, movingLower (N := 2) 2 (1 / 2) j =
      (2 - ((2 : ℝ) - 1) * (1 / 2)) / 2 * (j : ℝ) + (j : ℝ) * (1 / 2) := fun _ ↦ rfl
  have hhi : ∀ j, movingUpper (N := 2) 2 (1 / 2) j =
      (2 - ((2 : ℝ) - 1) * (1 / 2)) / 2 * ((j : ℝ) + 1) + (j : ℝ) * (1 / 2) := fun _ ↦ rfl
  intro i; fin_cases i <;> norm_num [hlo, hhi]

private theorem erratum2_steeringVec_zero (x : EuclideanSpace ℝ (Fin 2)) :
    steeringVec 1 0 x = fun _ ↦ 1 := by
  ext n; simp [steeringVec_apply]

private theorem erratum2_steeringVec_pi_div_two_x :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 3 / 2]
    steeringVec 1 (Real.pi / 2) x = ![1, -1] := by
  intro x
  ext n; fin_cases n
  · simp [Fin.zero_eta, Fin.isValue, steeringVec_apply, x]
  · simp only [Fin.mk_one, Fin.isValue, steeringVec_apply, x, Matrix.cons_val_one,
      Matrix.cons_val_zero, Real.sin_pi_div_two, mul_one, div_one]
    have h : Complex.I * ↑(2 * Real.pi * (3 / 2)) =
        ↑Real.pi * Complex.I + 2 * ↑Real.pi * Complex.I := by push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I, mul_one]

private theorem erratum2_reVec_w :
    let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℂ), (4 / 5 : ℂ) * Complex.I]
    reVec w = ![3 / 5, 0] := by
  intro w; ext i; fin_cases i
  · simp [Fin.zero_eta, Fin.isValue, reVec_apply, w]
  · simp [Fin.mk_one, Fin.isValue, reVec_apply, w]

private theorem erratum2_imVec_w :
    let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℂ), (4 / 5 : ℂ) * Complex.I]
    imVec w = ![0, 4 / 5] := by
  intro w; ext i; fin_cases i
  · simp [Fin.zero_eta, Fin.isValue, imVec_apply, w]
  · simp [Fin.mk_one, Fin.isValue, imVec_apply, w]

private theorem erratum2_gradWFeasibility_wx :
    let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℂ), (4 / 5 : ℂ) * Complex.I]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 3 / 2]
    gradWFeasibility 1 1 1 1 1 1 (Real.pi / 2) 1 ![1, 1] ![1, 1] ![0, Real.pi / 2] w x =
      WithLp.toLp 2 ![-(12 / 5 : ℂ) - (4 / 5 : ℂ) * Complex.I,
        -(3 / 5 : ℂ) - (16 / 5 : ℂ) * Complex.I] := by
  intro w x
  have hd0 : steeringVec 1 0 x ⬝ᵥ (w : Fin 2 → ℂ) = 3 / 5 + 4 / 5 * Complex.I := by
    rw [erratum2_steeringVec_zero, dotProduct, Fin.sum_univ_two]; simp [w]
  have hd1 : steeringVec 1 (Real.pi / 2) x ⬝ᵥ (w : Fin 2 → ℂ) = 3 / 5 - 4 / 5 * Complex.I := by
    rw [erratum2_steeringVec_pi_div_two_x, dotProduct, Fin.sum_univ_two]; simp [w]; ring
  have hbg0 : beamGain (steeringVec 1 0 x) w = 1 := by
    rw [beamGain_def, hd0, Complex.sq_norm]; norm_num [Complex.normSq_apply]
  have hbg1 : beamGain (steeringVec 1 (Real.pi / 2) x) w = 1 := by
    rw [beamGain_def, hd1, Complex.sq_norm]; norm_num [Complex.normSq_apply]
  have hmain : mainChannel 1 1 (Real.pi / 2) x = steeringVec 1 (Real.pi / 2) x := by
    ext n; simp [mainChannel_apply]
  have hth : outageThreshold 1 1 1 1 1 (Real.pi / 2) w x = 0 := by
    rw [outageThreshold_eq, hmain, hbg1]; norm_num
  ext n
  rw [gradWFeasibility_def]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hbg0, hbg1,
    hth, hmain, Real.rpow_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, gradWBeamGain_apply,
    hd0, hd1]
  rw [erratum2_steeringVec_zero, erratum2_steeringVec_pi_div_two_x]
  fin_cases n <;> simp [Fin.zero_eta, Fin.mk_one] <;> ring

private theorem erratum2_gradXBeamGain_zero (w : EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    gradXBeamGain 1 0 w x = 0 := by
  ext n; simp [gradXBeamGain_apply]

private theorem erratum2_gradXBeamGain_pi_div_two_wx :
    let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℂ), (4 / 5 : ℂ) * Complex.I]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 3 / 2]
    gradXBeamGain 1 (Real.pi / 2) w x = WithLp.toLp 2 ![-48 * Real.pi / 25, 48 * Real.pi / 25] := by
  intro w x
  have hcos : cosSteeringVec 1 (Real.pi / 2) x = ![1, -1] := by
    ext n; fin_cases n
    · simp [Fin.zero_eta, cosSteeringVec_apply, x]
    · simp only [Fin.mk_one, Fin.isValue, cosSteeringVec_apply, x, Matrix.cons_val_one,
        Matrix.cons_val_zero, Real.sin_pi_div_two, mul_one, div_one]
      rw [show 2 * Real.pi * (3 / 2) = Real.pi + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_pi]
  have hsin : negSinSteeringVec 1 (Real.pi / 2) x = ![0, 0] := by
    ext n; fin_cases n
    · simp [Fin.zero_eta, negSinSteeringVec_apply, x]
    · simp only [Fin.mk_one, Fin.isValue, negSinSteeringVec_apply, x, Matrix.cons_val_one,
        Matrix.cons_val_zero, Real.sin_pi_div_two, mul_one, div_one]
      rw [show 2 * Real.pi * (3 / 2) = Real.pi + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_pi, neg_zero]
  have hC : symMatC w = !![9 / 25, 0; 0, 16 / 25] := by
    ext i j; fin_cases i <;> fin_cases j <;> dsimp [w] <;> simp <;> norm_num
  have hD : skewMatD w = !![0, 12 / 25; -12 / 25, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> dsimp [w] <;> simp <;> norm_num
  have hsin3 : Real.sin (Real.pi * 3) = 0 := by
    rw [show Real.pi * 3 = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi]
  have hcos3 : Real.cos (Real.pi * 3) = -1 := by
    rw [show Real.pi * 3 = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  ext n
  rw [gradXBeamGain_apply, hcos, hsin, hC, hD]
  fin_cases n
  · simp [Fin.zero_eta, Fin.isValue, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp only [Fin.mk_one, Fin.isValue, x, Matrix.cons_val_one, Real.sin_pi_div_two, mul_one,
      div_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero]
    rw [show 2 * Real.pi * (3 / 2) = Real.pi * 3 by ring, hsin3, hcos3]
    norm_num; ring

private theorem erratum2_gradXFeasibility_wx :
    let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℂ), (4 / 5 : ℂ) * Complex.I]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 3 / 2]
    gradXFeasibility 1 1 1 1 1 1 (Real.pi / 2) 1 ![1, 1] ![1, 1] ![0, Real.pi / 2] w x =
      WithLp.toLp 2 ![72 * Real.pi / 25, -72 * Real.pi / 25] := by
  intro w x
  have hd0 : steeringVec 1 0 x ⬝ᵥ (w : Fin 2 → ℂ) = 3 / 5 + 4 / 5 * Complex.I := by
    rw [erratum2_steeringVec_zero, dotProduct, Fin.sum_univ_two]; simp [w]
  have hd1 : steeringVec 1 (Real.pi / 2) x ⬝ᵥ (w : Fin 2 → ℂ) = 3 / 5 - 4 / 5 * Complex.I := by
    rw [erratum2_steeringVec_pi_div_two_x, dotProduct, Fin.sum_univ_two]; simp [w]; ring
  have hbg0 : beamGain (steeringVec 1 0 x) w = 1 := by
    rw [beamGain_def, hd0, Complex.sq_norm]; norm_num [Complex.normSq_apply]
  have hbg1 : beamGain (steeringVec 1 (Real.pi / 2) x) w = 1 := by
    rw [beamGain_def, hd1, Complex.sq_norm]; norm_num [Complex.normSq_apply]
  have hmain : mainChannel 1 1 (Real.pi / 2) x = steeringVec 1 (Real.pi / 2) x := by
    ext n; simp [mainChannel_apply]
  have hth : outageThreshold 1 1 1 1 1 (Real.pi / 2) w x = 0 := by
    rw [outageThreshold_eq, hmain, hbg1]; norm_num
  have hgx1 : gradXBeamGain 1 (Real.pi / 2) w x =
      WithLp.toLp 2 ![-48 * Real.pi / 25, 48 * Real.pi / 25] := erratum2_gradXBeamGain_pi_div_two_wx
  ext n
  rw [gradXFeasibility_def]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hbg0, hbg1,
    hth, Real.rpow_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    erratum2_gradXBeamGain_zero, hgx1]
  fin_cases n <;> simp [Fin.zero_eta, Fin.mk_one] <;> ring

private theorem erratum2_feasibilityObj_along_step (t : ℝ) :
    let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℂ), (4 / 5 : ℂ) * Complex.I]
    feasibilityObj 1 1 1 1 1 1 (Real.pi / 2) 1 ![1, 1] ![1, 1] ![0, Real.pi / 2] w
        (WithLp.toLp 2 ![t, 3 / 2 - t]) =
      -(11 / 2 : ℝ) + (36 / 25 : ℝ) * Real.sin (4 * Real.pi * t) := by
  intro w
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 3 / 2 - t]
  have hrew : reVec w = ![3 / 5, 0] := erratum2_reVec_w
  have himw : imVec w = ![0, 4 / 5] := erratum2_imVec_w
  have hbg0 : beamGain (steeringVec 1 0 y) w = 1 := by
    have hd : steeringVec 1 0 y ⬝ᵥ (w : Fin 2 → ℂ) = 3 / 5 + 4 / 5 * Complex.I := by
      rw [erratum2_steeringVec_zero, dotProduct, Fin.sum_univ_two]; simp [w]
    rw [beamGain_def, hd, Complex.sq_norm]; norm_num [Complex.normSq_apply]
  have hcos3 : Real.cos (3 * Real.pi) = -1 := by
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  have hsin3 : Real.sin (3 * Real.pi) = 0 := by
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi]
  have hcos1 : Real.cos (2 * Real.pi * (3 / 2 - t)) = -Real.cos (2 * Real.pi * t) := by
    rw [show 2 * Real.pi * (3 / 2 - t) = 3 * Real.pi - 2 * Real.pi * t by ring,
      Real.cos_sub, hcos3, hsin3]; ring
  have hsin1 : Real.sin (2 * Real.pi * (3 / 2 - t)) = Real.sin (2 * Real.pi * t) := by
    rw [show 2 * Real.pi * (3 / 2 - t) = 3 * Real.pi - 2 * Real.pi * t by ring,
      Real.sin_sub, hcos3, hsin3]; ring
  have hbg1 : beamGain (steeringVec 1 (Real.pi / 2) y) w =
      1 - (24 / 25 : ℝ) * Real.sin (4 * Real.pi * t) := by
    rw [beamGain_steeringVec_eq, Fin.sum_univ_two, Fin.sum_univ_two, hrew, himw]
    simp only [Fin.isValue, cosSteeringVec_apply, negSinSteeringVec_apply, y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_pi_div_two, mul_one, div_one]
    rw [hcos1, hsin1]
    have htrig : Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have h2 : Real.sin (4 * Real.pi * t) =
        2 * Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t) := by
      rw [show (4 * Real.pi * t : ℝ) = 2 * (2 * Real.pi * t) by ring, Real.sin_two_mul]
    nlinarith
  have hmain : beamGain (mainChannel 1 1 (Real.pi / 2) y) w =
      1 - (24 / 25 : ℝ) * Real.sin (4 * Real.pi * t) := by
    rw [beamGain_mainChannel_eq zero_le_one, one_mul, hbg1]
  rw [feasibilityObj_def, outageThreshold_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_one]
  rw [hbg0, hbg1, hmain]; ring

/-- Erratum 2 genuine-carrier counterexample: at `N = 2, M = 2`, `w = [3/5, (4/5)i]` (`‖w‖ = 1`),
and `x = [0, 3/2] ∈ movingRegion 2 (1/2)`:
1. The literal transpose pairing `litTransposeInner` disagrees with `fderiv ℝ` w.r.t. `w`,
   whereas `apgaInner` matches `fderiv ℝ`.
2. The literal doubled real inner product `litDoubleRealInner` disagrees with `fderiv ℝ` w.r.t.
   `x`, whereas `inner ℝ` matches `fderiv ℝ`.
3. For every sufficiently small positive step size `delta ∈ (0, 25 / (288 * π)]`, the projected
   gradient ascent step `x' = boxProj 2 (1/2) (x + delta • gradX)` strictly violates the APGA
   acceptance inequality under `litDoubleRealInner`, whereas the genuine `inner ℝ` quadratic
   minorant satisfies it. -/
theorem erratum2_apga_inner_counterexample :
    let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℂ), (4 / 5 : ℂ) * Complex.I]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 3 / 2]
    let theta : Fin 2 → ℝ := ![0, Real.pi / 2]
    let K : Fin 2 → ℝ := ![1, 1]
    let beta : Fin 2 → ℝ := ![1, 1]
    let f3 := feasibilityObj 1 1 1 1 1 1 (Real.pi / 2) 1 K beta theta
    let gW := gradWFeasibility 1 1 1 1 1 1 (Real.pi / 2) 1 K beta theta w x
    let gX := gradXFeasibility 1 1 1 1 1 1 (Real.pi / 2) 1 K beta theta w x
    let vW : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![Complex.I, 0]
    let vX : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    ‖w‖ = 1 ∧ x ∈ movingRegion (N := 2) 2 (1 / 2) ∧ theta 0 ≠ theta 1 ∧
      litTransposeInner gW vW ≠ fderiv ℝ (fun w' ↦ f3 w' x) w vW ∧
      apgaInner gW vW = fderiv ℝ (fun w' ↦ f3 w' x) w vW ∧
      litDoubleRealInner gX vX ≠ fderiv ℝ (fun x' ↦ f3 w x') x vX ∧
      inner ℝ gX vX = fderiv ℝ (fun x' ↦ f3 w x') x vX ∧
      (∀ delta ∈ Ioc (0 : ℝ) (25 / (288 * Real.pi)),
        let x' := boxProj 2 (1 / 2) (x + delta • gX)
        x' ∈ movingRegion 2 (1 / 2) ∧
          f3 w x' < f3 w x + litDoubleRealInner gX (x' - x) - (1 / delta) * ‖x' - x‖ ^ 2 ∧
          f3 w x + inner ℝ gX (x' - x) - (1 / delta) * ‖x' - x‖ ^ 2 ≤ f3 w x') := by
  intro w x theta K beta f3 gW gX vW vX
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfW : fderiv ℝ (fun w' ↦ f3 w' x) w = apgaInnerLM gW :=
    (hasFDerivAt_feasibilityObj_w zero_lt_one zero_lt_one 1 1 1 1 (Real.pi / 2) 1 K beta theta w
      x).fderiv
  have hfX : fderiv ℝ (fun x' ↦ f3 w x') x = InnerProductSpace.toDual ℝ _ gX :=
    (hasGradientAt_feasibilityObj_x zero_lt_one zero_lt_one zero_le_one 1 1 1 (Real.pi / 2) 1 K
      beta theta w x).hasFDerivAt.fderiv
  have hgW : gW = WithLp.toLp 2 ![-(12 / 5 : ℂ) - (4 / 5 : ℂ) * Complex.I,
      -(3 / 5 : ℂ) - (16 / 5 : ℂ) * Complex.I] := erratum2_gradWFeasibility_wx
  have hgX : gX = WithLp.toLp 2 ![72 * Real.pi / 25, -72 * Real.pi / 25] :=
    erratum2_gradXFeasibility_wx
  have hlitW : litTransposeInner gW vW = 8 / 5 := by
    rw [litTransposeInner_def, hgW, Fin.sum_univ_two]; simp [vW]; norm_num
  have hapgaW : apgaInner gW vW = -(8 / 5) := by
    rw [apgaInner_def, hgW, PiLp.inner_apply, Fin.sum_univ_two]
    simp [vW, ← Complex.star_def]; norm_num
  have hlitX : litDoubleRealInner gX vX = 144 * Real.pi / 25 := by
    rw [litDoubleRealInner_def, hgX, PiLp.inner_apply, Fin.sum_univ_two]; simp [vX]; ring
  have hinnerX : inner ℝ gX vX = 72 * Real.pi / 25 := by
    rw [hgX, PiLp.inner_apply, Fin.sum_univ_two]; simp [vX]
  have hstep : ∀ delta ∈ Ioc (0 : ℝ) (25 / (288 * Real.pi)),
      let x' := boxProj 2 (1 / 2) (x + delta • gX)
      x' ∈ movingRegion 2 (1 / 2) ∧
        f3 w x' < f3 w x + litDoubleRealInner gX (x' - x) - (1 / delta) * ‖x' - x‖ ^ 2 ∧
        f3 w x + inner ℝ gX (x' - x) - (1 / delta) * ‖x' - x‖ ^ 2 ≤ f3 w x' := by
    intro delta ⟨hdp, hdle⟩ x'
    let t : ℝ := 72 * Real.pi / 25 * delta
    have ht_pos : 0 < t := mul_pos (by positivity) hdp
    have ht_le : t ≤ 1 / 4 := by
      have h1 : t ≤ 72 * Real.pi / 25 * (25 / (288 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hdle (by positivity)
      have h2 : 72 * Real.pi / 25 * (25 / (288 * Real.pi)) = 1 / 4 := by
        field_simp [hpi.ne']; norm_num
      linarith
    have hstep_mem : x + delta • gX ∈ movingRegion (N := 2) 2 (1 / 2) := by
      rw [mem_movingRegion_iff]
      have hlo : ∀ j, movingLower (N := 2) 2 (1 / 2) j =
          (2 - ((2 : ℝ) - 1) * (1 / 2)) / 2 * (j : ℝ) + (j : ℝ) * (1 / 2) := fun _ ↦ rfl
      have hhi : ∀ j, movingUpper (N := 2) 2 (1 / 2) j =
          (2 - ((2 : ℝ) - 1) * (1 / 2)) / 2 * ((j : ℝ) + 1) + (j : ℝ) * (1 / 2) := fun _ ↦ rfl
      intro i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hgX, x,
          Matrix.cons_val_zero, zero_add]
        norm_num [hlo, hhi]
        rw [show delta * (72 * Real.pi / 25) = t by dsimp [t]; ring]
        exact ⟨ht_pos.le, by linarith⟩
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hgX, x,
          Matrix.cons_val_one]
        norm_num [hlo, hhi]
        rw [show delta * (-(72 * Real.pi) / 25) = -t by dsimp [t]; ring]
        exact ⟨by linarith, by linarith⟩
    have hx'eq : x' = x + delta • gX := boxProj_eq_self hstep_mem
    have hx'coords : x' = WithLp.toLp 2 ![t, 3 / 2 - t] := by
      ext i; rw [hx'eq]; fin_cases i
      · simp [x, hgX, t, mul_comm]
      · simp [x, hgX, t]; ring
    have hxcoords : x = WithLp.toLp 2 ![0, 3 / 2 - 0] := by
      ext i; fin_cases i <;> simp [x]
    have hf3x : f3 w x = -(11 / 2 : ℝ) := by
      dsimp [f3]; rw [hxcoords, erratum2_feasibilityObj_along_step 0]; simp
    have hf3x' : f3 w x' = -(11 / 2 : ℝ) + (36 / 25 : ℝ) * Real.sin (4 * Real.pi * t) := by
      dsimp [f3]; rw [hx'coords, erratum2_feasibilityObj_along_step t]
    have hnormSq : ‖x' - x‖ ^ 2 = 2 * t ^ 2 := by
      rw [hx'coords, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [x]; ring
    have hinner_step : inner ℝ gX (x' - x) = (1 / delta) * ‖x' - x‖ ^ 2 := by
      rw [hx'eq, add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_of_nonneg hdp.le, mul_pow]
      field_simp [hdp.ne']
    have hinner_val : (1 / delta) * ‖x' - x‖ ^ 2 = (36 / 25 : ℝ) * (4 * Real.pi * t) := by
      rw [hnormSq, show delta = 25 * t / (72 * Real.pi) by dsimp [t]; field_simp [hpi.ne']]
      field_simp [hpi.ne', ht_pos.ne']; ring
    have hsin_lt : Real.sin (4 * Real.pi * t) < 4 * Real.pi * t :=
      Real.sin_lt (mul_pos (mul_pos (by norm_num) hpi) ht_pos)
    have hsin_nonneg : 0 ≤ Real.sin (4 * Real.pi * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_pos (mul_pos (by norm_num) hpi) ht_pos).le
        (by nlinarith)
    refine ⟨hx'eq ▸ hstep_mem, ?_, ?_⟩
    · rw [litDoubleRealInner_def, hinner_step, hf3x, hf3x', hinner_val]; linarith
    · rw [hinner_step, add_sub_cancel_right, hf3x, hf3x']; linarith
  refine ⟨erratum2_norm_w, erratum2_x_mem_movingRegion, ?_, ?_, ?_, ?_, ?_, hstep⟩
  · simp only [theta, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (div_ne_zero hpi.ne' two_ne_zero).symm
  · rw [hfW, apgaInnerLM_apply, hlitW, hapgaW]; norm_num
  · rw [hfW, apgaInnerLM_apply]
  · rw [hfX, InnerProductSpace.toDual_apply_apply, hlitX, hinnerX]; linarith
  · rw [hfX, InnerProductSpace.toDual_apply_apply]

/-! ### Erratum 3: Zero optimal value of (P3.4) and (P3.5) still leaves (P3.3) feasible -/

/-- Erratum 3 genuine-carrier counterexample: on `N = 2, M = 2` positive parameters, choosing the
exact critical threshold `rho₀ = sSup (approxFeasibilityGap 1 0 ... '' feasibleDomain)` makes
the optimal values of both (P3.4) and (P3.5) equal `0` (`≤ 0`), yet `IsFeasibleP33` holds. -/
theorem erratum3_zero_optimum_counterexample :
    let theta : Fin 2 → ℝ := ![0, Real.pi / 2]
    let K : Fin 2 → ℝ := ![1, 1]
    let beta : Fin 2 → ℝ := ![1, 1]
    let S : Set (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      {p | ‖p.1‖ = 1 ∧ p.2 ∈ movingRegion 2 (1 / 2)}
    let rho0 : ℝ := sSup ((fun p : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      approxFeasibilityGap 1 0 1 1 1 1 (Real.pi / 4) 1 K beta theta p.1 p.2) '' S)
    0 < (1 / 2 : ℝ) ∧ ((2 : ℝ) - 1) * (1 / 2) < 2 ∧ theta 0 ≠ theta 1 ∧
      sSup ((fun p : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        approxFeasibilityGap 1 rho0 1 1 1 1 (Real.pi / 4) 1 K beta theta p.1 p.2) '' S) = 0 ∧
      sSup ((fun p : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        feasibilityObj 1 rho0 1 1 1 1 (Real.pi / 4) 1 K beta theta p.1 p.2) '' S) = 0 ∧
      IsFeasibleP33 (N := 2) 2 (1 / 2) 1 rho0 1 1 1 1 (Real.pi / 4) 1 K beta theta := by
  intro theta K beta S rho0
  have hK : ∀ i : Fin 2, 0 ≤ K i := fun i ↦ by fin_cases i <;> norm_num [K]
  have hb : ∀ i : Fin 2, 0 < beta i := fun i ↦ by fin_cases i <;> norm_num [beta]
  obtain ⟨w, x, hw, hx, hmax⟩ := exists_isMaxOn_approxFeasibilityGap (N := 2) (M := 2)
    (by norm_num) (by norm_num) (L := 2) (dMin := 1 / 2) (by norm_num) hK hb
    1 0 1 1 1 1 (Real.pi / 4) 1 theta
  let g0 := fun p : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
    approxFeasibilityGap 1 0 1 1 1 1 (Real.pi / 4) 1 K beta theta p.1 p.2
  have hrho0 : rho0 = g0 (w, x) := IsGreatest.csSup_eq
    ⟨mem_image_of_mem g0 ⟨hw, hx⟩, by rintro _ ⟨q, hq, rfl⟩; exact hmax hq⟩
  have hgap_eq (p : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
      approxFeasibilityGap 1 rho0 1 1 1 1 (Real.pi / 4) 1 K beta theta p.1 p.2 =
        g0 p - rho0 := by
    simp only [g0, approxFeasibilityGap_def]; ring
  have hgap_wx :
      approxFeasibilityGap 1 rho0 1 1 1 1 (Real.pi / 4) 1 K beta theta w x = 0 := by
    rw [hgap_eq (w, x), hrho0, sub_self]
  have hsup_gap :
      sSup ((fun p : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        approxFeasibilityGap 1 rho0 1 1 1 1 (Real.pi / 4) 1 K beta theta p.1 p.2) '' S) = 0 := by
    refine IsGreatest.csSup_eq ⟨⟨(w, x), ⟨hw, hx⟩, hgap_wx⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    dsimp only; rw [hgap_eq q, hrho0, sub_nonpos]
    exact hmax hq
  have hobj_wx :
      feasibilityObj 1 rho0 1 1 1 1 (Real.pi / 4) 1 K beta theta w x = 0 := by
    have hdiv := approxFeasibilityGap_eq_feasibilityObj_div (N := 2) (M := 2) (by norm_num) hK hb
      1 rho0 1 1 1 1 (Real.pi / 4) 1 theta w x
    have hden := gammaDenom_pos (N := 2) (M := 2) (by norm_num) hK hb 1 theta w x
    rw [hgap_wx, eq_comm, div_eq_zero_iff] at hdiv
    rcases hdiv with h | h
    · exact h
    · exact False.elim (hden.ne' h)
  have hsup_obj :
      sSup ((fun p : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        feasibilityObj 1 rho0 1 1 1 1 (Real.pi / 4) 1 K beta theta p.1 p.2) '' S) = 0 := by
    refine IsGreatest.csSup_eq ⟨⟨(w, x), ⟨hw, hx⟩, hobj_wx⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hgle : approxFeasibilityGap 1 rho0 1 1 1 1 (Real.pi / 4) 1 K beta theta q.1 q.2 ≤ 0 := by
      rw [hgap_eq q, hrho0, sub_nonpos]; exact hmax hq
    by_contra hpos
    have hgap_pos := (approxFeasibilityGap_pos_iff (N := 2) (M := 2) (by norm_num) hK hb
      1 rho0 1 1 1 1 (Real.pi / 4) 1 theta q.1 q.2).2 (not_le.mp hpos)
    linarith
  have hfeas : IsFeasibleP33 (N := 2) 2 (1 / 2) 1 rho0 1 1 1 1 (Real.pi / 4) 1 K beta theta :=
    isFeasibleP33_of_sSup_approxFeasibilityGap_eq_zero (N := 2) (M := 2) (by norm_num)
      (by norm_num) (L := 2) (dMin := 1 / 2) (by norm_num) hK hb
      1 rho0 1 1 1 1 (Real.pi / 4) 1 theta hsup_gap
  refine ⟨by norm_num, by norm_num, ?_, hsup_gap, hsup_obj, hfeas⟩
  simp only [theta, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (div_ne_zero Real.pi_ne_zero two_ne_zero).symm

/-! ### Erratum 4: Remark 2 Eq. (26) strict inequality failure under ZF nulling -/

/-- Erratum 4 genuine-carrier counterexample: using the `N = 3, M = 2` Rician setup from
`insight3_nonvacuity_witness` (`K = ![1, 1] > 0`, `beta = ![1, 1] > 0`, distinct AoDs), both
intermediate expressions in Remark 2 Eq. (26) equal `1`, refuting both strict `>` inequalities
while `1 < gammaShape` still holds. -/
theorem erratum4_remark2_ineq_counterexample :
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 2]
    let theta : Fin 2 → ℝ := ![Real.pi / 2, Real.pi / 6]
    let w : EuclideanSpace ℂ (Fin 3) :=
      WithLp.toLp 2 ![1 / 2, (1 + Complex.I) / 2, Complex.I / 2]
    let K : Fin 2 → ℝ := ![1, 1]
    let beta : Fin 2 → ℝ := ![1, 1]
    let mid : ℝ :=
      (∑ i : Fin 2, (beta i / (K i + 1)) ^ 2 *
          (K i * beamGain (steeringVec 2 (theta i) x) w + 1) ^ 2) /
        (∑ i : Fin 2, (beta i / (K i + 1)) ^ 2 *
          (2 * K i * beamGain (steeringVec 2 (theta i) x) w + 1))
    let selfRatio : ℝ :=
      (∑ i : Fin 2, (beta i / (K i + 1)) ^ 2 *
          (2 * K i * beamGain (steeringVec 2 (theta i) x) w + 1)) /
        (∑ i : Fin 2, (beta i / (K i + 1)) ^ 2 *
          (2 * K i * beamGain (steeringVec 2 (theta i) x) w + 1))
    x ∈ movingRegion 2 (1 / 2) ∧ ‖w‖ = 1 ∧ (∀ i : Fin 2, 0 < K i) ∧
      (∀ i : Fin 2, 0 < beta i) ∧ theta 0 ≠ theta 1 ∧
      mid = selfRatio ∧ selfRatio = 1 ∧ ¬ selfRatio < mid ∧ ¬ 1 < selfRatio ∧
      1 < gammaShape K beta 2 theta w x := by
  intro x theta w K beta mid selfRatio
  obtain ⟨hx, hw, horth, _, _⟩ := insight3_nonvacuity_witness
  have hbg : ∀ i : Fin 2, beamGain (steeringVec 2 (theta i) x) w = 0 := fun i ↦ by
    rw [beamGain_def, horth i, norm_zero, sq_eq_zero_iff]
  have hK : ∀ i : Fin 2, 0 < K i := fun i ↦ by fin_cases i <;> norm_num [K]
  have hb : ∀ i : Fin 2, 0 < beta i := fun i ↦ by fin_cases i <;> norm_num [beta]
  have hden : 0 < ∑ i : Fin 2, (beta i / (K i + 1)) ^ 2 *
      (2 * K i * beamGain (steeringVec 2 (theta i) x) w + 1) :=
    gammaDenom_pos (N := 3) (M := 2) (by norm_num) (fun i ↦ (hK i).le) hb 2 theta w x
  have hmid : mid = selfRatio := by
    dsimp [mid, selfRatio]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hbg i]; ring
  have hself : selfRatio = 1 := div_self hden.ne'
  have hshape : 1 < gammaShape K beta 2 theta w x :=
    one_lt_gammaShape (N := 3) (M := 2) le_rfl (fun i ↦ (hK i).le) hb 2 theta w x
  refine ⟨hx, hw, hK, hb, ?_, hmid, hself, ?_, ?_, hshape⟩
  · simp [theta]; linarith [Real.pi_pos]
  · rw [hmid]; exact lt_irrefl _
  · rw [hself]; exact lt_irrefl _

end Papers.arxiv_2404_03395

end

end
