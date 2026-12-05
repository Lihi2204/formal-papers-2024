module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Süleyman Yıldız, Pawan Goyal, Peter Benner,
   "Structure-preserving learning for multi-symplectic PDEs", arXiv:2409.10432 (v1),
   https://arxiv.org/abs/2409.10432. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10432.Defs
public import Papers.arxiv_2409_10432.FullOrderModel
public import Papers.arxiv_2409_10432.KahanHelpers
public import Papers.arxiv_2409_10432.KdVCaseStudy

/-!
# Counterexample to the Preprint KdV Discrete Polarized Energy Formula

This module formalizes an explicit 3-node periodic counterexample refuting the un-repaired
discrete polarized energy formula printed in Section 4.2 (`num.tex`,
line 222, and `\label{eqn:KdV-rom-pol-ener}`, line 238) of Yıldız, Goyal, and Benner
(`arXiv:2409.10432v1`).

## Main declarations

- `kdv_preprint_energy_formula_counterexample`:
  constructs an exact global trajectory `u : ℕ → Fin 3 → ℝ` of the full-order LIGEP / Kahan KdV
  scheme (`η = 2, γ = 1, Δt = 1, Δx = 1`, `D = periodicCentralDiffMat 3 1`) such that the
  repaired functional `kdvPolarizedEnergy` is conserved for all `n : ℕ` while the un-repaired
  preprint formula `kdvPreprintPolarizedEnergy` changes between `n = 0` and `n = 1`.

## Source correspondence

- `num.tex`.

## Formalization Notes

- In `num.tex`, line 222 prints
  `-\gamma^2 (\delta_x^{1/2} u_j^n)^2 + 2 (\delta_x^{1/2} u_j^n)(\delta_x^{1/2} u_j^{n+1}) +`
  `\eta (u_j^n)^2 u_j^{n+1}`, omitting the factor `-\gamma^2` on the cross-term
  `2 (\delta_x^{1/2} u_j^n)(\delta_x^{1/2} u_j^{n+1})`.
  Theorem `kdv_preprint_energy_formula_counterexample` proves this formula is not conserved on a
  genuine 3-node periodic LIGEP trajectory.
-/

public section

namespace Papers.arxiv_2409_10432

open Matrix

noncomputable section

section KdVCounterexample

private def matD3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (![![0, 1 / 2, -(1 / 2)], ![-(1 / 2), 0, 1 / 2], ![1 / 2, -(1 / 2), 0]] :
    Fin 3 → Fin 3 → ℝ)

private def matR3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (![![247 / 283, 114 / 283, -(78 / 283)], ![-(78 / 283), 247 / 283, 114 / 283],
    ![114 / 283, -(78 / 283), 247 / 283]] : Fin 3 → Fin 3 → ℝ)

private def matS3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (![![265 / 283, 57 / 283, -(39 / 283)], ![-(39 / 283), 265 / 283, 57 / 283],
    ![57 / 283, -(39 / 283), 265 / 283]] : Fin 3 → Fin 3 → ℝ)

private def kdvQStep3 (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  matR3 *ᵥ x - matS3 *ᵥ (matD3 *ᵥ (x * (matR3 *ᵥ x)))

private theorem periodicCentralDiffMat3_eq : periodicCentralDiffMat 3 1 = matD3 := by
  ext i j
  have h1 : ((1 : Fin 3) = -1) ↔ False := by decide
  have h2 : ((2 : Fin 3) = -1) ↔ True := by decide
  fin_cases i <;> fin_cases j <;> simp [periodicCentralDiffMat_apply, matD3, h1, h2] <;> norm_num

private theorem matD3_isSkewSymm : IsSkewSymm matD3 := by
  rw [← periodicCentralDiffMat3_eq]
  exact periodicCentralDiffMat_isSkewSymm 3 1

private theorem matD3_cube : matD3 * matD3 * matD3 = -(3 / 4 : ℝ) • matD3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matD3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private theorem mat3_entry_bound {M : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ}
    (hc : ∀ i j, |M i j| ≤ c) (v : Fin 3 → ℝ) (i : Fin 3) :
    |(M *ᵥ v) i| ≤ c * (|v 0| + |v 1| + |v 2|) := by
  simp only [mulVec, dotProduct, Fin.sum_univ_three]
  have h0 := abs_mul (M i 0) (v 0)
  have h1 := abs_mul (M i 1) (v 1)
  have h2 := abs_mul (M i 2) (v 2)
  have hb0 : |M i 0| * |v 0| ≤ c * |v 0| := mul_le_mul_of_nonneg_right (hc i 0) (abs_nonneg _)
  have hb1 : |M i 1| * |v 1| ≤ c * |v 1| := mul_le_mul_of_nonneg_right (hc i 1) (abs_nonneg _)
  have hb2 : |M i 2| * |v 2| ≤ c * |v 2| := mul_le_mul_of_nonneg_right (hc i 2) (abs_nonneg _)
  have htri := abs_add_le (M i 0 * v 0 + M i 1 * v 1) (M i 2 * v 2)
  have htri' := abs_add_le (M i 0 * v 0) (M i 1 * v 1)
  linarith

private theorem matR3_bound (v : Fin 3 → ℝ) (i : Fin 3) :
    |(matR3 *ᵥ v) i| ≤ 2 * (|v 0| + |v 1| + |v 2|) :=
  mat3_entry_bound (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [matR3] <;> norm_num) v i

private theorem matS3_bound (v : Fin 3 → ℝ) (i : Fin 3) :
    |(matS3 *ᵥ v) i| ≤ 2 * (|v 0| + |v 1| + |v 2|) :=
  mat3_entry_bound (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [matS3] <;> norm_num) v i

private theorem matD3_bound (v : Fin 3 → ℝ) (i : Fin 3) :
    |(matD3 *ᵥ v) i| ≤ 1 * (|v 0| + |v 1| + |v 2|) :=
  mat3_entry_bound (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [matD3] <;> norm_num) v i

private theorem matD3_quad_form (x : Fin 3 → ℝ) (hx : x 0 + x 1 + x 2 = 0) :
    ∑ j, (matD3 *ᵥ x) j ^ 2 = (3 / 4 : ℝ) * ∑ j, x j ^ 2 := by
  simp only [matD3, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  linear_combination (-(1 / 4 : ℝ) * (x 0 + x 1 + x 2)) * hx

private theorem matD3_quad_le (x : Fin 3 → ℝ) :
    ∑ j, (matD3 *ᵥ x) j ^ 2 ≤ (3 / 4 : ℝ) * ∑ j, x j ^ 2 := by
  simp only [matD3, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  nlinarith [sq_nonneg (x 0 + x 1 + x 2)]

private theorem matD3_bilinear_form (x y : Fin 3 → ℝ)
    (hx : x 0 + x 1 + x 2 = 0) (hy : y 0 + y 1 + y 2 = 0) :
    ∑ j, (matD3 *ᵥ x) j * (matD3 *ᵥ y) j = (3 / 4 : ℝ) * ∑ j, x j * y j := by
  simp only [matD3, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  linear_combination (-(1 / 4 : ℝ) * (y 0 + y 1 + y 2)) * hx + (0 : ℝ) * hy

private def kdvStepMat3 (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (3 / 8 : ℝ) • matD3 + matD3 * Matrix.diagonal x

private theorem kdvStepMat3_det_ne_zero {x : Fin 3 → ℝ} (hx : ∀ j, |x j| ≤ 1 / 10) :
    (kdvStepMat3 x).det ≠ 0 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hdet : (kdvStepMat3 x).det = 1 +
      ((-3 / 8 + x 0) * (-3 / 8 + x 1) + (-3 / 8 + x 1) * (-3 / 8 + x 2) +
        (-3 / 8 + x 2) * (-3 / 8 + x 0)) / 4 := by
    rw [Matrix.det_fin_three]
    simp only [kdvStepMat3, matD3, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, smul_eq_mul, ↓reduceIte, h01, h02, h10, h12, h20, h21]
    ring
  have hb : ∀ j, |(-3 / 8 : ℝ) + x j| ≤ 1 / 2 := fun j ↦ by
    have := abs_le.mp (hx j)
    rw [abs_le]
    constructor <;> linarith
  have h01' : -1 / 4 ≤ (-3 / 8 + x 0) * (-3 / 8 + x 1) := by
    nlinarith [abs_le.mp (hb 0), abs_le.mp (hb 1)]
  have h12' : -1 / 4 ≤ (-3 / 8 + x 1) * (-3 / 8 + x 2) := by
    nlinarith [abs_le.mp (hb 1), abs_le.mp (hb 2)]
  have h20' : -1 / 4 ≤ (-3 / 8 + x 2) * (-3 / 8 + x 0) := by
    nlinarith [abs_le.mp (hb 2), abs_le.mp (hb 0)]
  linarith

private def kdvStep3 (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (kdvStepMat3 x)⁻¹ *ᵥ ((1 + (3 / 8 : ℝ) • matD3) *ᵥ x)

private theorem kdvStep3_eq {x : Fin 3 → ℝ} (hx : ∀ j, |x j| ≤ 1 / 10) :
    kdvStep3 x - x + matD3 *ᵥ (x * kdvStep3 x) +
      (1 / 2 : ℝ) • ((matD3 * matD3 * matD3) *ᵥ (x + kdvStep3 x)) = 0 := by
  have hunit : IsUnit (kdvStepMat3 x).det := (kdvStepMat3_det_ne_zero hx).isUnit
  have hmul : kdvStepMat3 x *ᵥ kdvStep3 x = (1 + (3 / 8 : ℝ) • matD3) *ᵥ x := by
    simp only [kdvStep3]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  rw [matD3_cube]
  ext i
  have hi := congrFun hmul i
  have hdiag : (matD3 *ᵥ (Matrix.diagonal x *ᵥ kdvStep3 x)) i = (matD3 *ᵥ (x * kdvStep3 x)) i := by
    congr 2
    ext j
    simp [Matrix.mulVec_diagonal]
  simp only [kdvStepMat3, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, hdiag, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
  linarith

private theorem kdvStep3_sum {x : Fin 3 → ℝ} (hx : ∀ j, |x j| ≤ 1 / 10) :
    kdvStep3 x 0 + kdvStep3 x 1 + kdvStep3 x 2 = x 0 + x 1 + x 2 := by
  have heq := kdvStep3_eq hx
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  rw [matD3_cube] at h0 h1 h2
  simp only [matD3, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.zero_apply, Pi.mul_apply, smul_eq_mul] at h0 h1 h2
  linarith

private theorem dot_matD3_mul_bound {x y z : Fin 3 → ℝ} (hx : ∀ j, |x j| ≤ 1 / 10) :
    |∑ j, z j * (matD3 *ᵥ (x * y)) j| ≤ (1 / 20 : ℝ) * (∑ j, z j ^ 2 + ∑ j, y j ^ 2) := by
  have hx0 := abs_le.mp (hx 0)
  have hx1 := abs_le.mp (hx 1)
  have hx2 := abs_le.mp (hx 2)
  have hexp : ∑ j, z j * (matD3 *ᵥ (x * y)) j = (1 / 2 : ℝ) *
      (x 1 * (z 0 * y 1) - x 2 * (z 0 * y 2) + x 2 * (z 1 * y 2) -
        x 0 * (z 1 * y 0) + x 0 * (z 2 * y 0) - x 1 * (z 2 * y 1)) := by
    simp only [matD3, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Pi.mul_apply]
    ring
  rw [hexp, abs_le]
  simp only [Fin.sum_univ_three]
  constructor <;>
    nlinarith [sq_nonneg (z 0 - y 1), sq_nonneg (z 0 + y 1), sq_nonneg (z 0 - y 2),
      sq_nonneg (z 0 + y 2), sq_nonneg (z 1 - y 2), sq_nonneg (z 1 + y 2),
      sq_nonneg (z 1 - y 0), sq_nonneg (z 1 + y 0), sq_nonneg (z 2 - y 0),
      sq_nonneg (z 2 + y 0), sq_nonneg (z 2 - y 1), sq_nonneg (z 2 + y 1)]

private theorem kdvStep3_norm_sq_le {x : Fin 3 → ℝ} (hx : ∀ j, |x j| ≤ 1 / 10) :
    ∑ j, kdvStep3 x j ^ 2 ≤ 4 * ∑ j, x j ^ 2 := by
  set y := kdvStep3 x
  have heq := kdvStep3_eq hx
  rw [matD3_cube] at heq
  have hdot : ∑ j, y j * (y j - x j + (matD3 *ᵥ (x * y)) j +
      (1 / 2 : ℝ) * ((-(3 / 4 : ℝ)) * (matD3 *ᵥ (x + y)) j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hj := congrFun heq j
      simp only [Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] at hj
      rw [hj, mul_zero]
  have hskew := dot_mulVec_skewSymm_self matD3_isSkewSymm y
  have hcubic := abs_le.mp (dot_matD3_mul_bound (y := y) (z := y) hx)
  have hDx := matD3_quad_le x
  have hxy : ∑ j, y j * x j ≤ (1 / 2 : ℝ) * (∑ j, y j ^ 2 + ∑ j, x j ^ 2) := by
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1), sq_nonneg (y 2 - x 2)]
  have hyDx : ∑ j, y j * (matD3 *ᵥ x) j ≤
      (1 / 2 : ℝ) * (∑ j, y j ^ 2 + ∑ j, (matD3 *ᵥ x) j ^ 2) := by
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (y 0 - (matD3 *ᵥ x) 0), sq_nonneg (y 1 - (matD3 *ᵥ x) 1),
      sq_nonneg (y 2 - (matD3 *ᵥ x) 2)]
  have hlin : ∑ j, y j ^ 2 - ∑ j, y j * x j + ∑ j, y j * (matD3 *ᵥ (x * y)) j -
      (3 / 8 : ℝ) * ∑ j, y j * (matD3 *ᵥ x) j - (3 / 8 : ℝ) * ∑ j, y j * (matD3 *ᵥ y) j = 0 := by
    rw [← hdot]
    simp only [Matrix.mulVec_add, Pi.add_apply, Fin.sum_univ_three]
    ring
  linarith

private theorem kdvStep3_energy_coercive {x : Fin 3 → ℝ}
    (hxsum : x 0 + x 1 + x 2 = 0) (hx : ∀ j, |x j| ≤ 1 / 10)
    (hy : ∀ j, |kdvStep3 x j| ≤ 1 / 10) :
    (1 / 4 : ℝ) * ∑ j, x j ^ 2 ≤
      -6 * kdvPolarizedEnergy 1 2 1 matD3 (fun r ↦ if r = 0 then x else kdvStep3 x) 0 ∧
      -6 * kdvPolarizedEnergy 1 2 1 matD3 (fun r ↦ if r = 0 then x else kdvStep3 x) 0 ≤
        4 * ∑ j, x j ^ 2 := by
  set y := kdvStep3 x
  have hysum : y 0 + y 1 + y 2 = 0 := by rw [kdvStep3_sum hx, hxsum]
  have hquadx := matD3_quad_form x hxsum
  have hbilin := matD3_bilinear_form x y hxsum hysum
  have hynorm := kdvStep3_norm_sq_le hx
  have hDy := matD3_quad_le y
  have heq := kdvStep3_eq hx
  rw [matD3_cube] at heq
  have hdotx : ∑ j, x j * (y j - x j + (matD3 *ᵥ (x * y)) j +
      (1 / 2 : ℝ) * ((-(3 / 4 : ℝ)) * (matD3 *ᵥ (x + y)) j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hj := congrFun heq j
      simp only [Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] at hj
      rw [hj, mul_zero]
  have hskewx := dot_mulVec_skewSymm_self matD3_isSkewSymm x
  have hcubic_x := abs_le.mp (dot_matD3_mul_bound (y := y) (z := x) hx)
  have hxDy := abs_le.mp (show |∑ j, x j * (matD3 *ᵥ y) j| ≤
      (1 / 2 : ℝ) * (∑ j, x j ^ 2 + ∑ j, (matD3 *ᵥ y) j ^ 2) by
    rw [abs_le]
    simp only [Fin.sum_univ_three]
    constructor <;>
      nlinarith [sq_nonneg (x 0 - (matD3 *ᵥ y) 0), sq_nonneg (x 0 + (matD3 *ᵥ y) 0),
        sq_nonneg (x 1 - (matD3 *ᵥ y) 1), sq_nonneg (x 1 + (matD3 *ᵥ y) 1),
        sq_nonneg (x 2 - (matD3 *ᵥ y) 2), sq_nonneg (x 2 + (matD3 *ᵥ y) 2)])
  have hlinx : ∑ j, x j * y j - ∑ j, x j ^ 2 + ∑ j, x j * (matD3 *ᵥ (x * y)) j -
      (3 / 8 : ℝ) * ∑ j, x j * (matD3 *ᵥ x) j - (3 / 8 : ℝ) * ∑ j, x j * (matD3 *ᵥ y) j = 0 := by
    rw [← hdotx]
    simp only [Matrix.mulVec_add, Pi.add_apply, Fin.sum_univ_three]
    ring
  have hy0 := abs_le.mp (hy 0)
  have hy1 := abs_le.mp (hy 1)
  have hy2 := abs_le.mp (hy 2)
  have hcub_e : -(1 / 10 : ℝ) * ∑ j, x j ^ 2 ≤ ∑ j, x j ^ 2 * y j ∧
      ∑ j, x j ^ 2 * y j ≤ (1 / 10 : ℝ) * ∑ j, x j ^ 2 := by
    simp only [Fin.sum_univ_three]
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  simp only [kdvPolarizedEnergy_apply, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    one_pow]
  constructor <;> linarith

private theorem kdvStep3_polarized_step {u : ℕ → Fin 3 → ℝ} {k : ℕ}
    (hk : u (k + 1) = kdvStep3 (u k)) (hk2 : u (k + 2) = kdvStep3 (u (k + 1)))
    (hx : ∀ j, |u k j| ≤ 1 / 10) (hy : ∀ j, |u (k + 1) j| ≤ 1 / 10) :
    kdvPolarizedEnergy 1 2 1 matD3 u (k + 1) = kdvPolarizedEnergy 1 2 1 matD3 u k := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := -(matD3 * matD3)
  have hM : M.IsSymm := isSymm_neg_mul_self_of_isSkewSymm matD3_isSkewSymm
  have hstep : ∀ {r : ℕ}, u (r + 1) = kdvStep3 (u r) → (∀ j, |u r j| ≤ 1 / 10) →
      seqDeltaT 1 u r + (2 / 2 : ℝ) • (matD3 *ᵥ fun j ↦ u r j * u (r + 1) j) -
        (matD3 *ᵥ (M *ᵥ seqMuT u r)) = 0 := by
    intro r hr habs
    have hmat : matD3 * M = -(matD3 * matD3 * matD3) := by
      simp only [M, Matrix.mul_neg, Matrix.mul_assoc]
    have hmu : -(matD3 *ᵥ (M *ᵥ seqMuT u r)) =
        (1 / 2 : ℝ) • ((matD3 * matD3 * matD3) *ᵥ (u r + kdvStep3 (u r))) := by
      rw [Matrix.mulVec_mulVec, hmat, Matrix.neg_mulVec, neg_neg, ← Matrix.mulVec_smul]
      congr 1
      ext j
      simp only [seqMuT_apply, hr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have heq := kdvStep3_eq habs
    ext j
    have hj := congrFun heq j
    have hmuj := congrFun hmu j
    have h22 : (2 / 2 : ℝ) = 1 := by norm_num
    simp only [seqDeltaT_apply, hr, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
      Pi.zero_apply, smul_eq_mul, div_one] at hj hmuj ⊢
    rw [sub_eq_add_neg, hmuj, h22, one_mul, ← Pi.mul_def]
    linarith
  have hcons := kahan_polarized_bracket_conserved matD3_isSkewSymm hM one_ne_zero
    (hstep hk hx) (hstep hk2 hy)
  have hform : ∀ a b : Fin 3 → ℝ, symplecticForm M a b = ∑ j, (matD3 *ᵥ a) j * (matD3 *ᵥ b) j := by
    intro a b
    have ha := dot_mulVec_skewSymm_add matD3_isSkewSymm a (matD3 *ᵥ b)
    have hb : matD3 *ᵥ (matD3 *ᵥ b) = (matD3 * matD3) *ᵥ b := Matrix.mulVec_mulVec b matD3 matD3
    have hcomm : ∑ j, (matD3 *ᵥ b) j * (matD3 *ᵥ a) j = ∑ j, (matD3 *ᵥ a) j * (matD3 *ᵥ b) j :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    simp only [M, symplecticForm_apply, Matrix.neg_mulVec, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib]
    rw [← hb]
    linarith
  simp only [kahanPolarizedBracket_apply, hform, sq] at hcons
  simp only [kdvPolarizedEnergy_apply, sq, one_mul]
  linarith

private theorem kdvStep3_quad_approx {x : Fin 3 → ℝ} (hx : ∀ j, |x j| ≤ 1 / 10) :
    ∀ j, (kdvStep3 x j - kdvQStep3 x j) ^ 2 ≤ 15552 * (∑ k, x k ^ 2) ^ 3 := by
  intro j
  set y := kdvStep3 x
  have hSR : matS3 * (1 - (3 / 8 : ℝ) • matD3) = 1 ∧ matS3 * (1 + (3 / 8 : ℝ) • matD3) = matR3 := by
    constructor <;>
      · ext a b
        fin_cases a <;> fin_cases b <;>
          simp [matS3, matR3, matD3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have heq := kdvStep3_eq hx
  rw [matD3_cube] at heq
  have hlin : (1 - (3 / 8 : ℝ) • matD3) *ᵥ y =
      (1 + (3 / 8 : ℝ) • matD3) *ᵥ x - matD3 *ᵥ (x * y) := by
    ext i
    have hi := congrFun heq i
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul] at hi ⊢
    linarith
  have hy_rep : y = matR3 *ᵥ x - matS3 *ᵥ (matD3 *ᵥ (x * y)) := by
    have hmul := congrArg (matS3 *ᵥ ·) hlin
    rw [Matrix.mulVec_mulVec, hSR.1, Matrix.one_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, hSR.2] at hmul
    exact hmul
  have hdiff : y - kdvQStep3 x = matS3 *ᵥ (matD3 *ᵥ (x * (matS3 *ᵥ (matD3 *ᵥ (x * y))))) := by
    have h1 : y - kdvQStep3 x = matS3 *ᵥ (matD3 *ᵥ (x * (matR3 *ᵥ x)) - matD3 *ᵥ (x * y)) := by
      conv_lhs => rw [hy_rep]
      rw [Matrix.mulVec_sub]
      ext i
      simp only [kdvQStep3, Pi.sub_apply]
      ring
    rw [h1]
    congr 2
    rw [← Matrix.mulVec_sub]
    congr 1
    ext i
    have hi := congrFun hy_rep i
    simp only [Pi.mul_apply, Pi.sub_apply] at hi ⊢
    rw [hi]
    ring
  have hynorm := kdvStep3_norm_sq_le hx
  set s := ∑ k, x k ^ 2
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun k _ ↦ sq_nonneg (x k)
  have hxy_sum : |x 0 * y 0| + |x 1 * y 1| + |x 2 * y 2| ≤ 2 * s := by
    simp only [abs_mul]
    have h0 : |x 0| * |y 0| ≤ (1 / 2 : ℝ) * (2 * x 0 ^ 2 + (1 / 2 : ℝ) * y 0 ^ 2) := by
      nlinarith [sq_nonneg (2 * |x 0| - |y 0|), sq_abs (x 0), sq_abs (y 0)]
    have h1 : |x 1| * |y 1| ≤ (1 / 2 : ℝ) * (2 * x 1 ^ 2 + (1 / 2 : ℝ) * y 1 ^ 2) := by
      nlinarith [sq_nonneg (2 * |x 1| - |y 1|), sq_abs (x 1), sq_abs (y 1)]
    have h2 : |x 2| * |y 2| ≤ (1 / 2 : ℝ) * (2 * x 2 ^ 2 + (1 / 2 : ℝ) * y 2 ^ 2) := by
      nlinarith [sq_nonneg (2 * |x 2| - |y 2|), sq_abs (x 2), sq_abs (y 2)]
    simp only [s, Fin.sum_univ_three] at hynorm ⊢
    linarith
  set z := matS3 *ᵥ (matD3 *ᵥ (x * y))
  have hz_bound : ∀ i, |z i| ≤ 12 * s := fun i ↦ by
    have := matS3_bound (matD3 *ᵥ (x * y)) i
    have := matD3_bound (x * y) 0
    have := matD3_bound (x * y) 1
    have := matD3_bound (x * y) 2
    simp only [Pi.mul_apply] at *
    linarith
  have hxz_sum : |x 0 * z 0| + |x 1 * z 1| + |x 2 * z 2| ≤ 12 * s * (|x 0| + |x 1| + |x 2|) := by
    simp only [abs_mul]
    have := hz_bound 0
    have := hz_bound 1
    have := hz_bound 2
    have := abs_nonneg (x 0)
    have := abs_nonneg (x 1)
    have := abs_nonneg (x 2)
    nlinarith
  have hx_sum_sq : (|x 0| + |x 1| + |x 2|) ^ 2 ≤ 3 * s := by
    simp only [s, Fin.sum_univ_three]
    nlinarith [sq_nonneg (|x 0| - |x 1|), sq_nonneg (|x 1| - |x 2|),
      sq_nonneg (|x 2| - |x 0|), sq_abs (x 0), sq_abs (x 1), sq_abs (x 2)]
  have hj_bound : |y j - kdvQStep3 x j| ≤ 72 * s * (|x 0| + |x 1| + |x 2|) := by
    have h1 : (y - kdvQStep3 x) j = y j - kdvQStep3 x j := rfl
    rw [← h1, hdiff]
    have := matS3_bound (matD3 *ᵥ (x * z)) j
    have := matD3_bound (x * z) 0
    have := matD3_bound (x * z) 1
    have := matD3_bound (x * z) 2
    simp only [Pi.mul_apply] at *
    linarith
  have hnonneg : 0 ≤ 72 * s * (|x 0| + |x 1| + |x 2|) := by
    have := abs_nonneg (x 0)
    have := abs_nonneg (x 1)
    have := abs_nonneg (x 2)
    nlinarith
  have hsq1 : (y j - kdvQStep3 x j) ^ 2 ≤ (72 * s * (|x 0| + |x 1| + |x 2|)) ^ 2 := by
    rw [← sq_abs (y j - kdvQStep3 x j)]
    nlinarith [abs_nonneg (y j - kdvQStep3 x j)]
  have hsq2 :
      (72 * s * (|x 0| + |x 1| + |x 2|)) ^ 2 = 5184 * s ^ 2 * (|x 0| + |x 1| + |x 2|) ^ 2 := by
    ring
  have hsq3 : 5184 * s ^ 2 * (|x 0| + |x 1| + |x 2|) ^ 2 ≤ 5184 * s ^ 2 * (3 * s) :=
    mul_le_mul_of_nonneg_left hx_sum_sq (by positivity)
  linarith

private theorem dot3_approx_bound (a b c d : Fin 3 → ℝ) {A B C D : ℝ}
    (ha : ∀ j, |a j| ≤ A) (hb : ∀ j, |b j| ≤ B)
    (hac : ∀ j, |a j - c j| ≤ C) (hbd : ∀ j, |b j - d j| ≤ D)
    (hC : 0 ≤ C) :
    |∑ j, a j * b j - ∑ j, c j * d j| ≤ 3 * (A * D + C * (B + D)) := by
  have hterm : ∀ j, |a j * b j - c j * d j| ≤ A * D + C * (B + D) := fun j ↦ by
    have hid : a j * b j - c j * d j = a j * (b j - d j) + (a j - c j) * d j := by ring
    have hd_b : |d j| ≤ B + D := by
      have := abs_sub_abs_le_abs_sub (d j) (b j)
      rw [abs_sub_comm] at this
      linarith [hb j, hbd j]
    have htri := abs_add_le (a j * (b j - d j)) ((a j - c j) * d j)
    have hm1 : |a j * (b j - d j)| ≤ A * D := by
      rw [abs_mul]
      exact mul_le_mul (ha j) (hbd j) (abs_nonneg _) (le_trans (abs_nonneg _) (ha j))
    have hm2 : |(a j - c j) * d j| ≤ C * (B + D) := by
      rw [abs_mul]
      exact mul_le_mul (hac j) hd_b (abs_nonneg _) hC
    rw [hid]
    linarith
  simp only [Fin.sum_univ_three]
  have htri1 := abs_add_le ((a 0 * b 0 - c 0 * d 0) + (a 1 * b 1 - c 1 * d 1))
    (a 2 * b 2 - c 2 * d 2)
  have htri2 := abs_add_le (a 0 * b 0 - c 0 * d 0) (a 1 * b 1 - c 1 * d 1)
  have h0 := hterm 0
  have h1 := hterm 1
  have h2 := hterm 2
  have hsum : (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) - (c 0 * d 0 + c 1 * d 1 + c 2 * d 2) =
      (a 0 * b 0 - c 0 * d 0) + (a 1 * b 1 - c 1 * d 1) + (a 2 * b 2 - c 2 * d 2) := by ring
  rw [hsum]
  linarith

private def kdvU0 : Fin 3 → ℝ := ![1 / 1000000, -(1 / 1000000), 0]

private def kdvW1 : Fin 3 → ℝ :=
  ![16624981 / 35375000000000, -(40624987 / 35375000000000), 12000003 / 17687500000000]

private theorem kdvQStep3_u0 : kdvQStep3 kdvU0 = kdvW1 := by
  ext i
  rcases i with ⟨_ | _ | _ | _, h⟩
  · simp [kdvQStep3, kdvU0, kdvW1, matR3, matS3, matD3, dotProduct, Fin.sum_univ_three]
    norm_num
  · simp [kdvQStep3, kdvU0, kdvW1, matR3, matS3, matD3, dotProduct, Fin.sum_univ_three]
    norm_num
  · simp [kdvQStep3, kdvU0, kdvW1, matR3, matS3, matD3, dotProduct, Fin.sum_univ_three]
    norm_num
  · omega

private theorem kdv_exact_gap_bound :
    (5 / 10 ^ 19 : ℝ) ≤
      (∑ j, kdvW1 j * kdvQStep3 kdvW1 j) - (∑ j, kdvU0 j * kdvW1 j) := by
  simp [kdvQStep3, kdvW1, kdvU0, matR3, matS3, matD3, dotProduct, Fin.sum_univ_three]
  norm_num

/-- Explicit 3-node periodic counterexample (`η = 2, γ = 1, dt = 1, dx = 1`) showing that the
un-repaired preprint KdV polarized energy formula is not conserved along exact LIGEP
trajectories. -/
theorem kdv_preprint_energy_formula_counterexample :
    ∃ u : ℕ → Fin 3 → ℝ,
      (∀ n,
        seqDeltaT 1 u n +
          (2 / 2 : ℝ) •
            (periodicCentralDiffMat 3 1 *ᵥ fun j ↦ u n j * u (n + 1) j) +
          (1 : ℝ) ^ 2 •
            ((periodicCentralDiffMat 3 1 * periodicCentralDiffMat 3 1 *
              periodicCentralDiffMat 3 1) *ᵥ seqMuT u n) = 0) ∧
      kdvPreprintPolarizedEnergy 1 2 1 (periodicCentralDiffMat 3 1) u 1 ≠
        kdvPreprintPolarizedEnergy 1 2 1 (periodicCentralDiffMat 3 1) u 0 := by
  rw [periodicCentralDiffMat3_eq]
  obtain ⟨u, hu0, hustep⟩ : ∃ u : ℕ → Fin 3 → ℝ, u 0 = kdvU0 ∧ ∀ n, u (n + 1) = kdvStep3 (u n) :=
    ⟨Nat.rec kdvU0 (fun _ prev ↦ kdvStep3 prev), rfl, fun _ ↦ rfl⟩
  have hnorm_abs : ∀ (x : Fin 3 → ℝ), ∑ j, x j ^ 2 ≤ 1 / 100 → ∀ j, |x j| ≤ 1 / 10 := by
    intro x hx j
    have hj := Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ j)
    rw [abs_le]
    constructor <;> nlinarith
  have h0_sum : u 0 0 + u 0 1 + u 0 2 = 0 := by
    rw [hu0]
    simp [kdvU0]
  have h0_norm : ∑ j, kdvU0 j ^ 2 = 2 / 10 ^ 12 := by
    simp [kdvU0, Fin.sum_univ_three]
    norm_num
  have h0_norm' : ∑ j, (u 0 j) ^ 2 = 2 / 10 ^ 12 := by
    rw [hu0]
    exact h0_norm
  have h0_abs : ∀ j, |u 0 j| ≤ 1 / 10 := hnorm_abs (u 0) (by linarith)
  have h1_abs : ∀ j, |u 1 j| ≤ 1 / 10 := hnorm_abs (u 1) (by
    rw [hustep 0]
    have := kdvStep3_norm_sq_le h0_abs
    linarith)
  have hcoer_0 := kdvStep3_energy_coercive h0_sum h0_abs (by rwa [← hustep 0])
  have hE0_eq :
      kdvPolarizedEnergy 1 2 1 matD3 (fun r ↦ if r = 0 then u 0 else kdvStep3 (u 0)) 0 =
        kdvPolarizedEnergy 1 2 1 matD3 u 0 := by
    simp only [kdvPolarizedEnergy_apply, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      hustep 0]
  have hinv : ∀ n, u n 0 + u n 1 + u n 2 = 0 ∧ ∑ j, (u n j) ^ 2 ≤ 1 / 1600 ∧
      kdvPolarizedEnergy 1 2 1 matD3 u n = kdvPolarizedEnergy 1 2 1 matD3 u 0 := by
    intro n
    induction n with
    | zero => exact ⟨h0_sum, by linarith, rfl⟩
    | succ k ih =>
      have hkabs := hnorm_abs (u k) (by linarith [ih.2.1])
      have hsumk1 : u (k + 1) 0 + u (k + 1) 1 + u (k + 1) 2 = 0 := by
        rw [hustep k, kdvStep3_sum hkabs, ih.1]
      have hnk1_sq : ∑ j, (u (k + 1) j) ^ 2 ≤ 1 / 400 := by
        rw [hustep k]
        have := kdvStep3_norm_sq_le hkabs
        linarith [ih.2.1]
      have hk1abs : ∀ j, |u (k + 1) j| ≤ 1 / 10 := hnorm_abs (u (k + 1)) (by linarith)
      have hk2abs : ∀ j, |kdvStep3 (u (k + 1)) j| ≤ 1 / 10 := hnorm_abs (kdvStep3 (u (k + 1))) (by
        have := kdvStep3_norm_sq_le hk1abs
        linarith)
      have hE_k1 : kdvPolarizedEnergy 1 2 1 matD3 u (k + 1) = kdvPolarizedEnergy 1 2 1 matD3 u 0 :=
        (kdvStep3_polarized_step (u := u) (k := k) (hustep k) (hustep (k + 1)) hkabs hk1abs).trans
          ih.2.2
      have hcoer_k1 := kdvStep3_energy_coercive hsumk1 hk1abs hk2abs
      have hEk1_eq : kdvPolarizedEnergy 1 2 1 matD3
          (fun r ↦ if r = 0 then u (k + 1) else kdvStep3 (u (k + 1))) 0 =
            kdvPolarizedEnergy 1 2 1 matD3 u (k + 1) := by
        simp only [kdvPolarizedEnergy_apply, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, hustep (k + 1)]
      exact ⟨hsumk1, by linarith, hE_k1⟩
  refine ⟨u, ?_, ?_⟩
  · intro n
    have hnabs := hnorm_abs (u n) (by linarith [(hinv n).2.1])
    have h1 := hustep n
    have hmu : (matD3 * matD3 * matD3) *ᵥ seqMuT u n =
        (1 / 2 : ℝ) • ((matD3 * matD3 * matD3) *ᵥ (u n + kdvStep3 (u n))) := by
      rw [← Matrix.mulVec_smul]
      congr 1
      ext j
      simp only [seqMuT_apply, h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have heq := kdvStep3_eq hnabs
    ext j
    have hj := congrFun heq j
    have hmuj := congrFun hmu j
    have hprod : (fun i ↦ u n i * u (n + 1) i) = u n * kdvStep3 (u n) := by
      ext i
      simp [h1]
    rw [hprod]
    simp only [seqDeltaT_apply, h1, hmuj, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, div_one, one_pow, one_mul] at hj ⊢
    linarith
  · intro hpre
    have hcons := (hinv 1).2.2
    simp only [kdvPreprintPolarizedEnergy_apply, kdvPolarizedEnergy_apply, one_pow] at hpre hcons
    have hD_eq : ∑ j, (matD3 *ᵥ u 1) j * (matD3 *ᵥ u 2) j =
        ∑ j, (matD3 *ᵥ u 0) j * (matD3 *ᵥ u 1) j := by linarith
    rw [matD3_bilinear_form (u 1) (u 2) (hinv 1).1 (hinv 2).1,
      matD3_bilinear_form (u 0) (u 1) (hinv 0).1 (hinv 1).1] at hD_eq
    have hdot_eq : ∑ j, u 1 j * u 2 j = ∑ j, u 0 j * u 1 j := by linarith
    have h1_norm : ∑ j, (u 1 j) ^ 2 ≤ 8 / 10 ^ 12 := by
      rw [hustep 0]
      have := kdvStep3_norm_sq_le h0_abs
      linarith
    have h0_abs' : ∀ j, |kdvU0 j| ≤ 1 / 10 := by
      rw [← hu0]
      exact h0_abs
    have he1 : ∀ j, |u 1 j - kdvW1 j| ≤ 1 / 10 ^ 15 := fun j ↦ by
      rw [hustep 0, hu0]
      have hsq := kdvStep3_quad_approx h0_abs' j
      have hcube : (∑ k, kdvU0 k ^ 2) ^ 3 ≤ (2 / 10 ^ 12 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by linarith) 3
      rw [kdvQStep3_u0] at hsq
      rw [abs_le]
      constructor <;> nlinarith
    have he2_raw : ∀ j, |u 2 j - kdvQStep3 (u 1) j| ≤ 1 / 10 ^ 14 := fun j ↦ by
      rw [hustep 1]
      have hsq := kdvStep3_quad_approx h1_abs j
      have hcube : (∑ k, (u 1 k) ^ 2) ^ 3 ≤ (8 / 10 ^ 12 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h1_norm 3
      rw [abs_le]
      constructor <;> nlinarith
    have hkdvU0_b : ∀ j, |kdvU0 j| ≤ 1 / 10 ^ 6 := fun j ↦ by
      fin_cases j <;> simp [kdvU0] <;> norm_num
    have hw1_b : ∀ j, |kdvW1 j| ≤ 2 / 10 ^ 6 := fun j ↦ by
      fin_cases j <;> simp [kdvW1] <;> norm_num
    have hu1_b : ∀ j, |u 1 j| ≤ 3 / 10 ^ 6 := fun j ↦ by
      have := abs_le.mp (he1 j)
      have := abs_le.mp (hw1_b j)
      rw [abs_le]
      constructor <;> linarith
    have hq_lip : ∀ j, |kdvQStep3 (u 1) j - kdvQStep3 kdvW1 j| ≤ 1 / 10 ^ 14 := by
      intro j
      set δ : Fin 3 → ℝ := u 1 - kdvW1
      have hδ_b : ∀ k, |δ k| ≤ 1 / 10 ^ 15 := he1
      have hRδ : ∀ i, |(matR3 *ᵥ δ) i| ≤ 6 / 10 ^ 15 := fun i ↦ by
        have := matR3_bound δ i
        linarith [hδ_b 0, hδ_b 1, hδ_b 2]
      have hRu1 : ∀ i, |(matR3 *ᵥ u 1) i| ≤ 18 / 10 ^ 6 := fun i ↦ by
        have := matR3_bound (u 1) i
        linarith [hu1_b 0, hu1_b 1, hu1_b 2]
      set m : Fin 3 → ℝ := u 1 * (matR3 *ᵥ u 1) - kdvW1 * (matR3 *ᵥ kdvW1)
      have hm : ∀ i, |m i| ≤ 1 / 10 ^ 19 := fun i ↦ by
        have hRi := congrFun (Matrix.mulVec_sub matR3 (u 1) kdvW1).symm i
        have hmi : m i = δ i * (matR3 *ᵥ u 1) i + kdvW1 i * (matR3 *ᵥ δ) i := by
          simp only [m, δ, Pi.mul_apply, Pi.sub_apply] at hRi ⊢
          calc u 1 i * (matR3 *ᵥ u 1) i - kdvW1 i * (matR3 *ᵥ kdvW1) i
              = (u 1 i - kdvW1 i) * (matR3 *ᵥ u 1) i +
                  kdvW1 i * ((matR3 *ᵥ u 1) i - (matR3 *ᵥ kdvW1) i) := by ring
            _ = (u 1 i - kdvW1 i) * (matR3 *ᵥ u 1) i +
                  kdvW1 i * (matR3 *ᵥ (u 1 - kdvW1)) i := by rw [hRi]
        rw [hmi]
        have := abs_le.mp (hδ_b i)
        have := abs_le.mp (hRu1 i)
        have := abs_le.mp (hw1_b i)
        have := abs_le.mp (hRδ i)
        rw [abs_le]
        constructor <;> nlinarith
      have hdiff_q : kdvQStep3 (u 1) j - kdvQStep3 kdvW1 j =
          (matR3 *ᵥ δ) j - (matS3 *ᵥ (matD3 *ᵥ m)) j := by
        have h1j := congrFun (Matrix.mulVec_sub matR3 (u 1) kdvW1).symm j
        have h2 : matS3 *ᵥ (matD3 *ᵥ (u 1 * (matR3 *ᵥ u 1))) -
            matS3 *ᵥ (matD3 *ᵥ (kdvW1 * (matR3 *ᵥ kdvW1))) = matS3 *ᵥ (matD3 *ᵥ m) := by
          rw [← Matrix.mulVec_sub, ← Matrix.mulVec_sub]
        have h2j := congrFun h2 j
        simp only [kdvQStep3, Pi.sub_apply] at h1j h2j ⊢
        linarith
      have hSm : |(matS3 *ᵥ (matD3 *ᵥ m)) j| ≤ 18 / 10 ^ 19 := by
        have := matS3_bound (matD3 *ᵥ m) j
        have := matD3_bound m 0
        have := matD3_bound m 1
        have := matD3_bound m 2
        linarith [hm 0, hm 1, hm 2]
      have := abs_le.mp (hRδ j)
      have := abs_le.mp hSm
      rw [hdiff_q, abs_le]
      constructor <;> linarith
    have he2 : ∀ j, |u 2 j - kdvQStep3 kdvW1 j| ≤ 2 / 10 ^ 14 := fun j ↦ by
      have := abs_le.mp (he2_raw j)
      have := abs_le.mp (hq_lip j)
      rw [abs_le]
      constructor <;> linarith
    have hw2_b : ∀ j, |kdvQStep3 kdvW1 j| ≤ 2 / 10 ^ 6 := fun j ↦ by
      fin_cases j <;> simp only [kdvQStep3, kdvW1, matR3, matS3, matD3, mulVec, dotProduct,
        Fin.sum_univ_three, Pi.sub_apply, Pi.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;> norm_num
    have hu2_b : ∀ j, |u 2 j| ≤ 3 / 10 ^ 6 := fun j ↦ by
      have := abs_le.mp (he2 j)
      have := abs_le.mp (hw2_b j)
      rw [abs_le]
      constructor <;> linarith
    have hdiff0 : |∑ j, u 0 j * u 1 j - ∑ j, u 0 j * kdvW1 j| ≤ 1 / 10 ^ 20 := by
      rw [hu0]
      have hb := dot3_approx_bound kdvU0 (u 1) kdvU0 kdvW1
        hkdvU0_b hu1_b (fun _ ↦ by simp : ∀ j, |kdvU0 j - kdvU0 j| ≤ 0) he1 (by norm_num)
      linarith
    have hdiff1 : |∑ j, u 1 j * u 2 j - ∑ j, kdvW1 j * kdvQStep3 kdvW1 j| ≤ 2 / 10 ^ 19 := by
      have hb := dot3_approx_bound (u 1) (u 2) kdvW1 (kdvQStep3 kdvW1)
        hu1_b hu2_b he1 he2 (by norm_num)
      linarith
    have hmain_gap :
        (5 / 10 ^ 19 : ℝ) ≤ (∑ j, kdvW1 j * kdvQStep3 kdvW1 j) - (∑ j, u 0 j * kdvW1 j) := by
      rw [hu0]
      exact kdv_exact_gap_bound
    have hd0 := abs_le.mp hdiff0
    have hd1 := abs_le.mp hdiff1
    linarith only [hd0.1, hd0.2, hd1.1, hd1.2, hdot_eq, hmain_gap]

end KdVCounterexample

end

end Papers.arxiv_2409_10432

end
