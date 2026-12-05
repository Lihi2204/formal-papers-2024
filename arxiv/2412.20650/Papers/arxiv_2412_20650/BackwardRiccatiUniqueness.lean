module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.Defs

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.ODE.Caratheodory

/-!
# Backward LQ Riccati Equations: Resolvent Algebra, Antitone Limits, and Uniqueness

Deterministic matrix resolvent algebra, Loewner order inversion properties, monotone convergence
of symmetric positive semidefinite matrix families, and Carathéodory uniqueness for the coupled
backward LQ Riccati equations `\eqref{eq.RE1}` and `\eqref{eq.RE2}` in Section 3
(`lines 891–933, 950–1035`) of Wencan Wang and Huanjun Zhang, *Indefinite linear quadratic
control of mean-field backward stochastic differential equation* (`arXiv:2412.20650v1`), under
standard Lean axioms.

## Main declarations

- **Resolvent algebra, Loewner inversion, and antitone limits (`lines 891–933, 950–1035`)**:
  `isUnit_one_add_mul_comm`, `isUnit_one_add_mul_swap`, `inv_one_add_mul_mul_comm`,
  `isSymm_inv_one_add_mul_mul`, `isSymm_backwardRiccati1RHS`, `isSymm_backwardRiccati2RHS`,
  `mul_one_add_inv_mul`, `isUnit_add_iff_isUnit_one_add_inv_mul`, `inv_one_add_inv_mul_mul_inv`,
  `inv_one_add_mul_mul_sub`, `posDef_inv_and_posSemidef_inv_sub`, `posDef_inv_and_posDef_inv_sub`,
  `exists_tendsto_posSemidef_of_antitoneOn`.
- **Backward Riccati uniqueness (`lines 917–933`)**:
  `IsPerturbedBackwardRiccati1Sol`, `IsPerturbedBackwardRiccati2Sol`,
  `eqOn_of_isPerturbedBackwardRiccati1Sol`, `eqOn_of_isBackwardRiccati1Sol`,
  `eqOn_of_isPerturbedBackwardRiccati2Sol`, `eqOn_of_isBackwardRiccati2Sol`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`):
  - Section 3 (`\label{eq.RE1}`, `lines 891–933, 950–1035`): resolvent
    identities, Loewner monotonicity of inversion, and Gronwall uniqueness.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory Filter Set
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology MatrixOrder

/-! ### 1. Matrix Resolvent Identities, Loewner Inversion, and Antitone Limits -/

section MatrixAlgebra

/-- Submultiplicative triple product bound in Frobenius norm. -/
theorem norm_mul3_le {n k l p : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin l) ℝ) (C : Matrix (Fin l) (Fin p) ℝ) :
    ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (Matrix.frobenius_norm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))

/-- Squared Frobenius norm as the sum of squared entries. -/
theorem frobenius_norm_sq_eq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin m, (M i j) ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin m, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num [Real.norm_eq_abs, sq_abs]

/-- Frobenius norm is invariant under matrix transpose. -/
theorem frobenius_norm_transpose {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    ‖Mᵀ‖ = ‖M‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq, Finset.sum_comm]; rfl)

/-- Every matrix entry is bounded in absolute value by the Frobenius norm. -/
theorem abs_apply_le_frobenius_norm {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) : |M i j| ≤ ‖M‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, frobenius_norm_sq_eq]
  exact (Finset.single_le_sum (fun b _ ↦ sq_nonneg (M i b)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (M a b))
      (Finset.mem_univ i))

/-- Frobenius norm bound `‖A‖ ≤ n * ‖B‖` for `0 ≤ A ≤ B` in Loewner order. -/
theorem norm_le_of_posSemidef_of_sub_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) : ‖A‖ ≤ (n : ℝ) * ‖B‖ := by
  let e (i : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have heval (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
      ⟪matVecMul M (e j), e i⟫_ℝ = M i j := by
    simp [e, EuclideanSpace.inner_single_right, matVecMul_apply, Matrix.mulVec, dotProduct]
  have hdiag (i : Fin n) : A i i ≤ ‖B‖ := by
    have h := posSemidef_inner_matVecMul_nonneg hBA (e i)
    rw [sub_matVecMul, inner_sub_left, heval B i i, heval A i i] at h
    exact (sub_nonneg.mp h).trans ((le_abs_self _).trans (abs_apply_le_frobenius_norm B i i))
  have hentry (i j : Fin n) : |A i j| ≤ ‖B‖ := by
    have hp := posSemidef_inner_matVecMul_nonneg hA (e j + e i)
    have hm := posSemidef_inner_matVecMul_nonneg hA (e j - e i)
    have hsymm : A j i = A i j := hA.isHermitian.isSymm.apply i j
    simp only [matVecMul_add, matVecMul_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, heval] at hp hm
    exact abs_le.mpr ⟨by linarith [hdiag i, hdiag j], by linarith [hdiag i, hdiag j]⟩
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [frobenius_norm_sq_eq]; calc
    ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 ≤ ∑ _ : Fin n, ∑ _ : Fin n, ‖B‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2
    _ = ((n : ℝ) * ‖B‖) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)

/-- Invertibility of `1 + Υ * R` is symmetric with respect to swapping the two factors. -/
theorem isUnit_one_add_mul_comm {n : ℕ} (Υ R : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit (1 + Υ * R) ↔ IsUnit (1 + R * Υ) := by
  have hdet : (1 + Υ * R).det = (1 + R * Υ).det := by
    simpa only [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add] using
      Matrix.det_one_sub_mul_comm (-Υ) R
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, hdet]

/-- Swapping factors preserves invertibility of `1 + Υ * R`. -/
theorem isUnit_one_add_mul_swap {n : ℕ} {Υ R : Matrix (Fin n) (Fin n) ℝ}
    (h : IsUnit (1 + Υ * R)) : IsUnit (1 + R * Υ) := (isUnit_one_add_mul_comm Υ R).mp h

/-- Push-through identity `(1 + Υ * R)⁻¹ * Υ = Υ * (1 + R * Υ)⁻¹` for square real matrices. -/
theorem inv_one_add_mul_mul_comm {n : ℕ} (Υ R : Matrix (Fin n) (Fin n) ℝ) :
    (1 + Υ * R)⁻¹ * Υ = Υ * (1 + R * Υ)⁻¹ := by
  by_cases h : IsUnit (1 + Υ * R)
  · have hd1 := (Matrix.isUnit_iff_isUnit_det _).mp h
    have hd2 := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_mul_swap h)
    have hcomm : (1 + Υ * R) * Υ = Υ * (1 + R * Υ) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    calc (1 + Υ * R)⁻¹ * Υ = (1 + Υ * R)⁻¹ * (Υ * (1 + R * Υ)) * (1 + R * Υ)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc Υ, Matrix.mul_nonsing_inv _ hd2, Matrix.mul_one]
      _ = ((1 + Υ * R)⁻¹ * (1 + Υ * R)) * Υ * (1 + R * Υ)⁻¹ := by
          rw [← hcomm]; simp only [Matrix.mul_assoc]
      _ = Υ * (1 + R * Υ)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hd1, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _
        (fun hd ↦ h ((Matrix.isUnit_iff_isUnit_det _).mpr hd)),
      Matrix.nonsing_inv_apply_not_isUnit _ (fun hd ↦
        h ((isUnit_one_add_mul_comm Υ R).mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hd))),
      Matrix.zero_mul, Matrix.mul_zero]

/-- When `Υ` and `R` are symmetric, `(1 + Υ * R)⁻¹ * Υ` is symmetric. -/
theorem isSymm_inv_one_add_mul_mul {n : ℕ} {Υ R : Matrix (Fin n) (Fin n) ℝ}
    (hΥ : Υ.IsSymm) (hR : R.IsSymm) : ((1 + Υ * R)⁻¹ * Υ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_add,
    Matrix.transpose_one, Matrix.transpose_mul, hΥ.eq, hR.eq]
  exact (inv_one_add_mul_mul_comm Υ R).symm

/-- Congruence `Mᵀ * S * M` preserves symmetry. -/
theorem isSymm_transpose_mul_mul {n m : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (M : Matrix (Fin n) (Fin m) ℝ) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

/-- Factored form of `backwardRiccati2RHS` isolating the symmetric quadratic terms. -/
theorem backwardRiccati2RHS_factored {n m : ℕ} (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (t : ℝ) (Υ ΥTilde : Matrix (Fin n) (Fin n) ℝ) :
    backwardRiccati2RHS c w t Υ ΥTilde =
      ΥTilde * (c.ATilde t)ᵀ + c.ATilde t * ΥTilde -
        (((c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * ΥTilde)ᵀ * ((1 + Υ * w.R11Tilde t)⁻¹ * Υ) *
            ((c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * ΥTilde) +
          ((c.BTilde t)ᵀ + (w.S2Tilde t)ᵀ * ΥTilde)ᵀ * (w.R22Tilde t)⁻¹ *
            ((c.BTilde t)ᵀ + (w.S2Tilde t)ᵀ * ΥTilde)) := by
  rw [backwardRiccati2RHS_def,
    show Υ * (c.CTilde t)ᵀ + Υ * (w.S1Tilde t)ᵀ * ΥTilde =
      Υ * ((c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * ΥTilde) by rw [Matrix.mul_add, Matrix.mul_assoc]]
  simp only [Matrix.mul_assoc]

/-- Single-population reduction of `backwardRiccati1RHS` as a diagonal `backwardRiccati2RHS`. -/
theorem backwardRiccati1RHS_eq_singlePop {n m : ℕ} (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (t : ℝ) (Υ : Matrix (Fin n) (Fin n) ℝ) :
    backwardRiccati1RHS c w t Υ = backwardRiccati2RHS c.singlePop w.singlePop t Υ Υ := by
  rw [backwardRiccati1RHS_def, backwardRiccati2RHS_def]; simp

/-- Symmetry of `backwardRiccati2RHS c w t Υ ΥTilde`. -/
theorem isSymm_backwardRiccati2RHS {n m : ℕ} (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (t : ℝ) {Υ ΥTilde : Matrix (Fin n) (Fin n) ℝ} (hΥ : Υ.IsSymm) (hΥTilde : ΥTilde.IsSymm)
    (hR11Tilde : (w.R11Tilde t).IsSymm) (hR22Tilde : (w.R22Tilde t).IsSymm) :
    (backwardRiccati2RHS c w t Υ ΥTilde).IsSymm := by
  rw [backwardRiccati2RHS_factored]
  have hlin : (ΥTilde * (c.ATilde t)ᵀ + c.ATilde t * ΥTilde).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hΥTilde.eq, add_comm]
  have hR22_inv : ((w.R22Tilde t)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hR22Tilde.eq]
  exact hlin.sub ((isSymm_transpose_mul_mul (isSymm_inv_one_add_mul_mul hΥ hR11Tilde) _).add
    (isSymm_transpose_mul_mul hR22_inv _))

/-- Symmetry of `backwardRiccati1RHS c w t Υ`. -/
theorem isSymm_backwardRiccati1RHS {n m : ℕ} (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (t : ℝ) {Υ : Matrix (Fin n) (Fin n) ℝ} (hΥ : Υ.IsSymm) (hR11 : (w.R11 t).IsSymm)
    (hR22 : (w.R22 t).IsSymm) : (backwardRiccati1RHS c w t Υ).IsSymm := by
  rw [backwardRiccati1RHS_eq_singlePop]
  exact isSymm_backwardRiccati2RHS c.singlePop w.singlePop t hΥ hΥ (by simpa using hR11)
    (by simpa using hR22)

/-- Factorization `PiMat * (1 + PiMat⁻¹ * R) = PiMat + R` for invertible `PiMat`. -/
theorem mul_one_add_inv_mul {n : ℕ} {PiMat : Matrix (Fin n) (Fin n) ℝ} (hPi : IsUnit PiMat)
    (R : Matrix (Fin n) (Fin n) ℝ) : PiMat * (1 + PiMat⁻¹ * R) = PiMat + R := by
  rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPi), Matrix.one_mul]

/-- Invertibility equivalence `IsUnit (PiMat + R) ↔ IsUnit (1 + PiMat⁻¹ * R)`. -/
theorem isUnit_add_iff_isUnit_one_add_inv_mul {n : ℕ} {PiMat : Matrix (Fin n) (Fin n) ℝ}
    (hPi : IsUnit PiMat) (R : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit (PiMat + R) ↔ IsUnit (1 + PiMat⁻¹ * R) := by
  rw [← mul_one_add_inv_mul hPi R, IsUnit.mul_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hPi, h⟩⟩

/-- Inverse-sum identity `(1 + PiMat⁻¹ * R)⁻¹ * PiMat⁻¹ = (PiMat + R)⁻¹`. -/
theorem inv_one_add_inv_mul_mul_inv {n : ℕ} {PiMat R : Matrix (Fin n) (Fin n) ℝ}
    (hPi : IsUnit PiMat) : (1 + PiMat⁻¹ * R)⁻¹ * PiMat⁻¹ = (PiMat + R)⁻¹ := by
  rw [← mul_one_add_inv_mul hPi R, Matrix.mul_inv_rev]

/-- Resolvent expansion `(1 + R * Υ)⁻¹ = 1 - R * (1 + Υ * R)⁻¹ * Υ`. -/
theorem inv_one_add_mul_swap_eq_sub {n : ℕ} {Υ R : Matrix (Fin n) (Fin n) ℝ}
    (h : IsUnit (1 + Υ * R)) : (1 + R * Υ)⁻¹ = 1 - R * (1 + Υ * R)⁻¹ * Υ := by
  refine Matrix.inv_eq_right_inv ?_
  have h1 : (1 + R * Υ) * (1 - R * (1 + Υ * R)⁻¹ * Υ) =
      1 + R * Υ - R * ((1 + Υ * R) * (1 + Υ * R)⁻¹) * Υ := by
    simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add,
      Matrix.mul_assoc]
  rw [h1, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h), Matrix.mul_one]; abel

/-- Resolvent difference identity
`(1 + Υ₁ * R)⁻¹ * Υ₁ - (1 + Υ₂ * R)⁻¹ * Υ₂ = (1 + Υ₁ * R)⁻¹ * (Υ₁ - Υ₂) * (1 + R * Υ₂)⁻¹`. -/
theorem inv_one_add_mul_mul_sub {n : ℕ} {Υ₁ Υ₂ R : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsUnit (1 + Υ₁ * R)) (h₂ : IsUnit (1 + Υ₂ * R)) :
    (1 + Υ₁ * R)⁻¹ * Υ₁ - (1 + Υ₂ * R)⁻¹ * Υ₂ =
      (1 + Υ₁ * R)⁻¹ * (Υ₁ - Υ₂) * (1 + R * Υ₂)⁻¹ := by
  have hd₁ := (Matrix.isUnit_iff_isUnit_det _).mp h₁
  have hd₂' := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_mul_swap h₂)
  rw [inv_one_add_mul_mul_comm Υ₂ R]
  have hmid : Υ₁ * (1 + R * Υ₂) - (1 + Υ₁ * R) * Υ₂ = Υ₁ - Υ₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    abel
  have hL : (1 + Υ₁ * R)⁻¹ * (Υ₁ * (1 + R * Υ₂)) * (1 + R * Υ₂)⁻¹ = (1 + Υ₁ * R)⁻¹ * Υ₁ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc Υ₁, Matrix.mul_nonsing_inv _ hd₂', Matrix.mul_one]
  have hR : (1 + Υ₁ * R)⁻¹ * ((1 + Υ₁ * R) * Υ₂) * (1 + R * Υ₂)⁻¹ = Υ₂ * (1 + R * Υ₂)⁻¹ := by
    rw [← Matrix.mul_assoc (1 + Υ₁ * R)⁻¹, Matrix.nonsing_inv_mul _ hd₁, Matrix.one_mul]
  rw [← hL, ← hR, ← Matrix.sub_mul, ← Matrix.mul_sub, hmid]

/-- Loewner order antitonicity of matrix inversion on positive definite real matrices. -/
theorem posDef_inv_and_posSemidef_inv_sub {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hBA : (B - A).PosSemidef) :
    A⁻¹.PosDef ∧ B⁻¹.PosDef ∧ (A⁻¹ - B⁻¹).PosSemidef :=
  ⟨hA.inv, hB.inv, Matrix.le_iff.mp (hA.inv_le_inv (Matrix.le_iff.mpr hBA))⟩

/-- Strict Loewner order antitonicity of matrix inversion on positive definite real matrices. -/
theorem posDef_inv_and_posDef_inv_sub {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hBA : (B - A).PosDef) :
    A⁻¹.PosDef ∧ B⁻¹.PosDef ∧ (A⁻¹ - B⁻¹).PosDef := by
  refine ⟨hA.inv, hB.inv, ?_⟩
  have hdA := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hdB := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
  have hBinv_inj : Function.Injective B⁻¹.mulVecLin := fun u v huv ↦ by
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdB,
      Matrix.one_mulVec] using congrArg (B *ᵥ ·) huv
  have hid : (B⁻¹)ᴴ * (B - A) * B⁻¹ + (A⁻¹ - B⁻¹)ᴴ * A * (A⁻¹ - B⁻¹) = A⁻¹ - B⁻¹ := by
    rw [hB.inv.isHermitian.eq, (hA.inv.isHermitian.sub hB.inv.isHermitian).eq]
    calc B⁻¹ * (B - A) * B⁻¹ + (A⁻¹ - B⁻¹) * A * (A⁻¹ - B⁻¹)
        = (B⁻¹ - B⁻¹ * A * B⁻¹) + ((1 - B⁻¹ * A) * (A⁻¹ - B⁻¹)) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
            Matrix.nonsing_inv_mul _ hdB, Matrix.one_mul, Matrix.nonsing_inv_mul _ hdA]
      _ = (B⁻¹ - B⁻¹ * A * B⁻¹) + (A⁻¹ - B⁻¹ - B⁻¹ * (A * A⁻¹) + B⁻¹ * A * B⁻¹) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]; abel
      _ = A⁻¹ - B⁻¹ := by
          rw [Matrix.mul_assoc B⁻¹ A, Matrix.mul_nonsing_inv _ hdA, Matrix.mul_one]; abel
  rw [← hid]
  exact (hBA.conjTranspose_mul_mul_same hBinv_inj).add_posSemidef
    (hA.posSemidef.conjTranspose_mul_mul_same (A⁻¹ - B⁻¹))

/-- Every Loewner-antitone family of positive semidefinite `n × n` real matrices on `[lam₁, +∞)`
converges in norm as `λ → +∞` to a unique symmetric positive semidefinite limit. -/
theorem exists_tendsto_posSemidef_of_antitoneOn {n : ℕ} {F : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {lam₁ : ℝ} (hpsd : ∀ lam ≥ lam₁, (F lam).PosSemidef)
    (hanti : ∀ ⦃μ ν : ℝ⦄, lam₁ ≤ μ → μ ≤ ν → (F μ - F ν).PosSemidef) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ,
      Tendsto F atTop (𝓝 L) ∧ L.IsSymm ∧ L.PosSemidef ∧
        (∀ lam ≥ lam₁, (F lam - L).PosSemidef) ∧
        ∀ L' : Matrix (Fin n) (Fin n) ℝ, Tendsto F atTop (𝓝 L') → L' = L := by
  let q (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : ℝ := ⟪matVecMul (F (max lam lam₁)) x, x⟫_ℝ
  have hq_anti (x : EuclideanSpace ℝ (Fin n)) : Antitone (q x) := fun μ ν hμν ↦ by
    have h := posSemidef_inner_matVecMul_nonneg
      (hanti (le_max_right μ lam₁) (max_le_max_right lam₁ hμν)) x
    rw [sub_matVecMul, inner_sub_left] at h; linarith
  have hq_tend (x : EuclideanSpace ℝ (Fin n)) :
      ∃ l : ℝ, Tendsto (fun lam ↦ ⟪matVecMul (F lam) x, x⟫_ℝ) atTop (𝓝 l) :=
    ⟨⨅ lam, q x lam, (tendsto_atTop_ciInf (hq_anti x) ⟨0, by
      rintro _ ⟨lam, rfl⟩
      exact posSemidef_inner_matVecMul_nonneg (hpsd _ (le_max_right _ _)) x⟩).congr'
      ((eventually_ge_atTop lam₁).mono fun lam hlam ↦ by simp [q, max_eq_left hlam])⟩
  choose qlim hqlim using hq_tend
  have hbilin (x y : EuclideanSpace ℝ (Fin n)) :
      Tendsto (fun lam ↦ ⟪matVecMul (F lam) x, y⟫_ℝ) atTop
        (𝓝 ((qlim (x + y) - qlim (x - y)) / 4)) := by
    have hpol : ∀ᶠ lam in atTop, ⟪matVecMul (F lam) x, y⟫_ℝ =
        (⟪matVecMul (F lam) (x + y), x + y⟫_ℝ - ⟪matVecMul (F lam) (x - y), x - y⟫_ℝ) / 4 := by
      filter_upwards [eventually_ge_atTop lam₁] with lam hlam
      have hxy : ⟪matVecMul (F lam) y, x⟫_ℝ = ⟪matVecMul (F lam) x, y⟫_ℝ := by
        rw [real_inner_comm, inner_matVecMul_symm (hpsd lam hlam).isHermitian.isSymm]
      simp only [matVecMul_add, matVecMul_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, hxy]; ring
    exact (((hqlim (x + y)).sub (hqlim (x - y))).div_const 4).congr' (hpol.mono fun _ h ↦ h.symm)
  let e (i : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let L : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ (qlim (e j + e i) - qlim (e j - e i)) / 4
  have hF_tend : Tendsto F atTop (𝓝 L) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      have heq : (fun lam ↦ F lam i j) = fun lam ↦ ⟪matVecMul (F lam) (e j), e i⟫_ℝ := by
        ext lam
        simp [e, EuclideanSpace.inner_single_right, matVecMul_apply, Matrix.mulVec, dotProduct]
      rw [heq]; exact hbilin (e j) (e i)
  have hL_symm : L.IsSymm :=
    (tendsto_nhds_unique hF_tend (((continuous_id.matrix_transpose.tendsto L).comp hF_tend).congr'
      ((eventually_ge_atTop lam₁).mono fun lam hlam ↦ (hpsd lam hlam).isHermitian.eq))).symm
  have hinner_tend (x : EuclideanSpace ℝ (Fin n)) :
      Tendsto (fun lam ↦ ⟪matVecMul (F lam) x, x⟫_ℝ) atTop (𝓝 ⟪matVecMul L x, x⟫_ℝ) :=
    (((continuous_matVecMul.comp (continuous_id.prodMk continuous_const)).inner
      continuous_const).tendsto L).comp hF_tend
  have hL_psd : L.PosSemidef := (posSemidef_iff_isSymm_and_inner_nonneg L).mpr ⟨hL_symm, fun x ↦
    ge_of_tendsto (hinner_tend x) ((eventually_ge_atTop lam₁).mono fun lam hlam ↦
      posSemidef_inner_matVecMul_nonneg (hpsd lam hlam) x)⟩
  have hFL_psd (lam : ℝ) (hlam : lam ≥ lam₁) : (F lam - L).PosSemidef :=
    (posSemidef_iff_isSymm_and_inner_nonneg (F lam - L)).mpr
      ⟨(hpsd lam hlam).isHermitian.sub hL_symm, fun x ↦ by
        rw [sub_matVecMul, inner_sub_left, sub_nonneg]
        exact le_of_tendsto (hinner_tend x) ((eventually_ge_atTop lam).mono fun ν hν ↦ by
          have h := posSemidef_inner_matVecMul_nonneg (hanti hlam hν) x
          rw [sub_matVecMul, inner_sub_left] at h; linarith)⟩
  exact ⟨L, hF_tend, hL_symm, hL_psd, hFL_psd, fun L' hL' ↦ tendsto_nhds_unique hL' hF_tend⟩

end MatrixAlgebra

/-! ### 2. Perturbed Predicates and Uniqueness of Backward Riccati Solutions -/

section Uniqueness

/-- Regular Carathéodory solution predicate for `\eqref{eq.RE1}` with terminal value `Υ_T`
(`lines 891–899, 1270–1276` of `main.tex`). -/
@[expose] def IsPerturbedBackwardRiccati1Sol {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (Υ_T : Matrix (Fin n) (Fin n) ℝ)
    (Υ : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  AbsolutelyContinuousOnInterval Υ 0 T ∧ (∀ t ∈ Icc (0 : ℝ) T, (Υ t).IsSymm) ∧ Υ T = Υ_T ∧
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), IsUnit (1 + Υ t * w.R11 t)) ∧
    MemDetLinfty T (fun t ↦ (1 + Υ t * w.R11 t)⁻¹) ∧
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt Υ (backwardRiccati1RHS c w t (Υ t)) t

/-- Definitional expansion of `IsPerturbedBackwardRiccati1Sol`. -/
theorem isPerturbedBackwardRiccati1Sol_def {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (Υ_T : Matrix (Fin n) (Fin n) ℝ)
    (Υ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsPerturbedBackwardRiccati1Sol T c w Υ_T Υ = (AbsolutelyContinuousOnInterval Υ 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T, (Υ t).IsSymm) ∧ Υ T = Υ_T ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), IsUnit (1 + Υ t * w.R11 t)) ∧
      MemDetLinfty T (fun t ↦ (1 + Υ t * w.R11 t)⁻¹) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt Υ (backwardRiccati1RHS c w t (Υ t)) t) :=
  rfl

@[simp, grind =] theorem isPerturbedBackwardRiccati1Sol_iff {n m : ℕ} (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (Υ_T : Matrix (Fin n) (Fin n) ℝ)
    (Υ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsPerturbedBackwardRiccati1Sol T c w Υ_T Υ ↔ AbsolutelyContinuousOnInterval Υ 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T, (Υ t).IsSymm) ∧ Υ T = Υ_T ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), IsUnit (1 + Υ t * w.R11 t)) ∧
      MemDetLinfty T (fun t ↦ (1 + Υ t * w.R11 t)⁻¹) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt Υ (backwardRiccati1RHS c w t (Υ t)) t :=
  Iff.rfl

/-- Regular Carathéodory solution predicate for `\eqref{eq.RE2}` coupled to `Υ` with terminal
value `ΥTilde_T` (`lines 901–912, 1280–1288` of `main.tex`). -/
@[expose] def IsPerturbedBackwardRiccati2Sol {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (ΥTilde_T : Matrix (Fin n) (Fin n) ℝ)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  AbsolutelyContinuousOnInterval ΥTilde 0 T ∧ (∀ t ∈ Icc (0 : ℝ) T, (ΥTilde t).IsSymm) ∧
    ΥTilde T = ΥTilde_T ∧
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), IsUnit (1 + Υ t * w.R11Tilde t)) ∧
    MemDetLinfty T (fun t ↦ (1 + Υ t * w.R11Tilde t)⁻¹) ∧
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt ΥTilde (backwardRiccati2RHS c w t (Υ t) (ΥTilde t)) t

/-- Definitional expansion of `IsPerturbedBackwardRiccati2Sol`. -/
theorem isPerturbedBackwardRiccati2Sol_def {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (ΥTilde_T : Matrix (Fin n) (Fin n) ℝ)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsPerturbedBackwardRiccati2Sol T c w ΥTilde_T Υ ΥTilde =
      (AbsolutelyContinuousOnInterval ΥTilde 0 T ∧ (∀ t ∈ Icc (0 : ℝ) T, (ΥTilde t).IsSymm) ∧
        ΥTilde T = ΥTilde_T ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), IsUnit (1 + Υ t * w.R11Tilde t)) ∧
        MemDetLinfty T (fun t ↦ (1 + Υ t * w.R11Tilde t)⁻¹) ∧
        ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
          HasDerivAt ΥTilde (backwardRiccati2RHS c w t (Υ t) (ΥTilde t)) t) := rfl

@[simp, grind =] theorem isPerturbedBackwardRiccati2Sol_iff {n m : ℕ} (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (ΥTilde_T : Matrix (Fin n) (Fin n) ℝ)
    (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsPerturbedBackwardRiccati2Sol T c w ΥTilde_T Υ ΥTilde ↔
      AbsolutelyContinuousOnInterval ΥTilde 0 T ∧ (∀ t ∈ Icc (0 : ℝ) T, (ΥTilde t).IsSymm) ∧
        ΥTilde T = ΥTilde_T ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), IsUnit (1 + Υ t * w.R11Tilde t)) ∧
        MemDetLinfty T (fun t ↦ (1 + Υ t * w.R11Tilde t)⁻¹) ∧
        ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
          HasDerivAt ΥTilde (backwardRiccati2RHS c w t (Υ t) (ΥTilde t)) t := Iff.rfl

/-- Equivalence between `IsPerturbedBackwardRiccati1Sol` and the single-population reduction of
`IsPerturbedBackwardRiccati2Sol`. -/
theorem isPerturbedBackwardRiccati1Sol_iff_singlePop {n m : ℕ} {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {Υ_T : Matrix (Fin n) (Fin n) ℝ}
    {Υ : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsPerturbedBackwardRiccati1Sol T c w Υ_T Υ ↔
      IsPerturbedBackwardRiccati2Sol T c.singlePop w.singlePop Υ_T Υ Υ := by
  simp only [isPerturbedBackwardRiccati1Sol_iff, isPerturbedBackwardRiccati2Sol_iff,
    MeanFieldWeights.singlePop_R11Tilde, backwardRiccati1RHS_eq_singlePop c w]

private lemma norm_quad_sub_le {n k : ℕ} (M₁ M₂ : Matrix (Fin k) (Fin n) ℝ)
    (K₁ K₂ : Matrix (Fin k) (Fin k) ℝ) :
    ‖M₁ᵀ * K₁ * M₁ - M₂ᵀ * K₂ * M₂‖ ≤
      ‖M₁ - M₂‖ * ‖K₁‖ * ‖M₁‖ + ‖M₂‖ * ‖K₁ - K₂‖ * ‖M₁‖ + ‖M₂‖ * ‖K₂‖ * ‖M₁ - M₂‖ := by
  have hid : M₁ᵀ * K₁ * M₁ - M₂ᵀ * K₂ * M₂ =
      ((M₁ - M₂)ᵀ * K₁ * M₁ + M₂ᵀ * (K₁ - K₂) * M₁) + M₂ᵀ * K₂ * (M₁ - M₂) := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  have h1 := (norm_mul3_le (M₁ - M₂)ᵀ K₁ M₁).trans (by rw [frobenius_norm_transpose])
  have h2 := (norm_mul3_le M₂ᵀ (K₁ - K₂) M₁).trans (by rw [frobenius_norm_transpose])
  have h3 := (norm_mul3_le M₂ᵀ K₂ (M₁ - M₂)).trans (by rw [frobenius_norm_transpose])
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)

/-- Explicit local Lipschitz constant for `backwardRiccati2RHS` on Frobenius balls of
radius `B`. -/
def backwardRiccatiLipConst (n : ℕ) (B : ℝ) : ℝ :=
  2 * B + (B + B ^ 2) ^ 2 * B * (‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + B ^ 3) +
    2 * B * (B ^ 2 + B) * (B + B ^ 2)

/-- Nonnegativity of `backwardRiccatiLipConst` when `0 ≤ B`. -/
theorem backwardRiccatiLipConst_nonneg (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ backwardRiccatiLipConst n B := by dsimp [backwardRiccatiLipConst]; positivity

/-- Pointwise Frobenius bound `≤ B` on all coefficients and weights entering
`backwardRiccati2RHS`. -/
@[expose] def CoeffWeightBoundAt {n m : ℕ} (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (B t : ℝ) : Prop :=
  ‖c.ATilde t‖ ≤ B ∧ ‖c.BTilde t‖ ≤ B ∧ ‖c.CTilde t‖ ≤ B ∧ ‖w.S1Tilde t‖ ≤ B ∧
    ‖w.S2Tilde t‖ ≤ B ∧ ‖w.R11Tilde t‖ ≤ B ∧ ‖(w.R22Tilde t)⁻¹‖ ≤ B

/-- Monotonicity of `CoeffWeightBoundAt` in the bound `B`. -/
theorem CoeffWeightBoundAt.mono {n m : ℕ} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {B₁ B₂ t : ℝ}
    (h : CoeffWeightBoundAt c w B₁ t) (hle : B₁ ≤ B₂) : CoeffWeightBoundAt c w B₂ t :=
  ⟨h.1.trans hle, h.2.1.trans hle, h.2.2.1.trans hle, h.2.2.2.1.trans hle,
    h.2.2.2.2.1.trans hle, h.2.2.2.2.2.1.trans hle, h.2.2.2.2.2.2.trans hle⟩

/-- Pointwise Lipschitz bound for `backwardRiccati2RHS` with explicit constant
`backwardRiccatiLipConst n B`. -/
theorem norm_backwardRiccati2RHS_sub_le {n m : ℕ} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {t : ℝ} {Υ₁ Υ₂ X₁ X₂ : Matrix (Fin n) (Fin n) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h1 : IsUnit (1 + Υ₁ * w.R11Tilde t)) (h2 : IsUnit (1 + Υ₂ * w.R11Tilde t))
    (hcw : CoeffWeightBoundAt c w B t)
    (hI1 : ‖(1 + Υ₁ * w.R11Tilde t)⁻¹‖ ≤ B) (hI2 : ‖(1 + Υ₂ * w.R11Tilde t)⁻¹‖ ≤ B)
    (hΥ1 : ‖Υ₁‖ ≤ B) (hΥ2 : ‖Υ₂‖ ≤ B) (hX1 : ‖X₁‖ ≤ B) (hX2 : ‖X₂‖ ≤ B) :
    ‖backwardRiccati2RHS c w t Υ₁ X₁ - backwardRiccati2RHS c w t Υ₂ X₂‖ ≤
      backwardRiccatiLipConst n B * (‖Υ₁ - Υ₂‖ + ‖X₁ - X₂‖) := by
  obtain ⟨hA, hBm, hCm, hS1, hS2, hR11, hR22inv⟩ := hcw
  rw [backwardRiccati2RHS_factored, backwardRiccati2RHS_factored]
  set M₁ := (c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * X₁; set M₂ := (c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * X₂
  set N₁ := (c.BTilde t)ᵀ + (w.S2Tilde t)ᵀ * X₁; set N₂ := (c.BTilde t)ᵀ + (w.S2Tilde t)ᵀ * X₂
  set K₁ := (1 + Υ₁ * w.R11Tilde t)⁻¹ * Υ₁; set K₂ := (1 + Υ₂ * w.R11Tilde t)⁻¹ * Υ₂
  have haff {k : ℕ} (D S : Matrix (Fin n) (Fin k) ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
      (hD : ‖D‖ ≤ B) (hS : ‖S‖ ≤ B) (hX : ‖X‖ ≤ B) : ‖Dᵀ + Sᵀ * X‖ ≤ B + B ^ 2 :=
    (norm_add_le _ _).trans (by
      rw [frobenius_norm_transpose]
      have hm := (Matrix.frobenius_norm_mul Sᵀ X).trans (by rw [frobenius_norm_transpose])
      nlinarith [norm_nonneg S, norm_nonneg X])
  have haff_sub {k : ℕ} (D S : Matrix (Fin n) (Fin k) ℝ) (hS : ‖S‖ ≤ B) :
      ‖(Dᵀ + Sᵀ * X₁) - (Dᵀ + Sᵀ * X₂)‖ ≤ B * ‖X₁ - X₂‖ := by
    rw [show (Dᵀ + Sᵀ * X₁) - (Dᵀ + Sᵀ * X₂) = Sᵀ * (X₁ - X₂) by rw [Matrix.mul_sub]; abel]
    exact (Matrix.frobenius_norm_mul _ _).trans
      (by rw [frobenius_norm_transpose]; exact mul_le_mul_of_nonneg_right hS (norm_nonneg _))
  have hK1 : ‖K₁‖ ≤ B ^ 2 := by
    rw [sq]; exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul hI1 hΥ1 (norm_nonneg _) hB)
  have hK2 : ‖K₂‖ ≤ B ^ 2 := by
    rw [sq]; exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul hI2 hΥ2 (norm_nonneg _) hB)
  have hswap2 : ‖(1 + w.R11Tilde t * Υ₂)⁻¹‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + B ^ 3 := by
    rw [inv_one_add_mul_swap_eq_sub h2]
    have h3 : ‖w.R11Tilde t * (1 + Υ₂ * w.R11Tilde t)⁻¹ * Υ₂‖ ≤ B ^ 3 := calc
      ‖w.R11Tilde t * (1 + Υ₂ * w.R11Tilde t)⁻¹ * Υ₂‖
          ≤ ‖w.R11Tilde t‖ * ‖(1 + Υ₂ * w.R11Tilde t)⁻¹‖ * ‖Υ₂‖ := norm_mul3_le _ _ _
      _ ≤ B * B * B := by gcongr
      _ = B ^ 3 := by ring
    exact (norm_sub_le _ _).trans (add_le_add_right h3 _)
  have hK_sub : ‖K₁ - K₂‖ ≤ B * (‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + B ^ 3) * ‖Υ₁ - Υ₂‖ := by
    dsimp [K₁, K₂]; rw [inv_one_add_mul_mul_sub h1 h2]
    have := norm_mul3_le (1 + Υ₁ * w.R11Tilde t)⁻¹ (Υ₁ - Υ₂) (1 + w.R11Tilde t * Υ₂)⁻¹
    have : ‖(1 + Υ₁ * w.R11Tilde t)⁻¹‖ * ‖Υ₁ - Υ₂‖ * ‖(1 + w.R11Tilde t * Υ₂)⁻¹‖ ≤
        B * ‖Υ₁ - Υ₂‖ * (‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + B ^ 3) := by gcongr
    linarith
  have hlin : ‖(X₁ * (c.ATilde t)ᵀ + c.ATilde t * X₁) -
      (X₂ * (c.ATilde t)ᵀ + c.ATilde t * X₂)‖ ≤ 2 * B * ‖X₁ - X₂‖ := by
    rw [show (X₁ * (c.ATilde t)ᵀ + c.ATilde t * X₁) - (X₂ * (c.ATilde t)ᵀ + c.ATilde t * X₂) =
      (X₁ - X₂) * (c.ATilde t)ᵀ + c.ATilde t * (X₁ - X₂) by
        simp only [Matrix.sub_mul, Matrix.mul_sub]; abel]
    have hm1 := (Matrix.frobenius_norm_mul (X₁ - X₂) (c.ATilde t)ᵀ).trans
      (by rw [frobenius_norm_transpose])
    have hm2 := Matrix.frobenius_norm_mul (c.ATilde t) (X₁ - X₂)
    exact (norm_add_le _ _).trans (by nlinarith [norm_nonneg (X₁ - X₂)])
  have hq1 : ‖M₁ᵀ * K₁ * M₁ - M₂ᵀ * K₂ * M₂‖ ≤
      2 * B * B ^ 2 * (B + B ^ 2) * ‖X₁ - X₂‖ +
        (B + B ^ 2) ^ 2 * B * (‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + B ^ 3) * ‖Υ₁ - Υ₂‖ := by
    have hq := norm_quad_sub_le M₁ M₂ K₁ K₂
    have hM1 := haff _ _ X₁ hCm hS1 hX1; have hM2 := haff _ _ X₂ hCm hS1 hX2
    have hMs := haff_sub (c.CTilde t) (w.S1Tilde t) hS1
    have t1 : ‖M₁ - M₂‖ * ‖K₁‖ * ‖M₁‖ ≤ B * ‖X₁ - X₂‖ * B ^ 2 * (B + B ^ 2) := by gcongr
    have t2 : ‖M₂‖ * ‖K₁ - K₂‖ * ‖M₁‖ ≤
        (B + B ^ 2) * (B * (‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + B ^ 3) * ‖Υ₁ - Υ₂‖) *
          (B + B ^ 2) := by gcongr
    have t3 : ‖M₂‖ * ‖K₂‖ * ‖M₁ - M₂‖ ≤ (B + B ^ 2) * B ^ 2 * (B * ‖X₁ - X₂‖) := by gcongr
    linarith
  have hq2 : ‖N₁ᵀ * (w.R22Tilde t)⁻¹ * N₁ - N₂ᵀ * (w.R22Tilde t)⁻¹ * N₂‖ ≤
      2 * B * B * (B + B ^ 2) * ‖X₁ - X₂‖ := by
    have hq := norm_quad_sub_le N₁ N₂ (w.R22Tilde t)⁻¹ (w.R22Tilde t)⁻¹
    simp only [sub_self, norm_zero, mul_zero, zero_mul, add_zero] at hq
    have hN1 := haff _ _ X₁ hBm hS2 hX1; have hN2 := haff _ _ X₂ hBm hS2 hX2
    have hNs := haff_sub (c.BTilde t) (w.S2Tilde t) hS2
    have t1 : ‖N₁ - N₂‖ * ‖(w.R22Tilde t)⁻¹‖ * ‖N₁‖ ≤ B * ‖X₁ - X₂‖ * B * (B + B ^ 2) := by gcongr
    have t3 : ‖N₂‖ * ‖(w.R22Tilde t)⁻¹‖ * ‖N₁ - N₂‖ ≤
        (B + B ^ 2) * B * (B * ‖X₁ - X₂‖) := by gcongr
    linarith
  have hsplit : (X₁ * (c.ATilde t)ᵀ + c.ATilde t * X₁ -
        (M₁ᵀ * K₁ * M₁ + N₁ᵀ * (w.R22Tilde t)⁻¹ * N₁)) -
      (X₂ * (c.ATilde t)ᵀ + c.ATilde t * X₂ -
        (M₂ᵀ * K₂ * M₂ + N₂ᵀ * (w.R22Tilde t)⁻¹ * N₂)) =
    ((X₁ * (c.ATilde t)ᵀ + c.ATilde t * X₁) - (X₂ * (c.ATilde t)ᵀ + c.ATilde t * X₂)) -
      ((M₁ᵀ * K₁ * M₁ - M₂ᵀ * K₂ * M₂) +
        (N₁ᵀ * (w.R22Tilde t)⁻¹ * N₁ - N₂ᵀ * (w.R22Tilde t)⁻¹ * N₂)) := by abel
  rw [hsplit]
  have htot :=
    (norm_sub_le _ _).trans (add_le_add hlin ((norm_add_le _ _).trans (add_le_add hq1 hq2)))
  set C_Υ := (B + B ^ 2) ^ 2 * B * (‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + B ^ 3)
  set C_X := 2 * B + 2 * B * B ^ 2 * (B + B ^ 2) + 2 * B * B * (B + B ^ 2)
  have hsum : C_Υ * ‖Υ₁ - Υ₂‖ + C_X * ‖X₁ - X₂‖ ≤
      backwardRiccatiLipConst n B * (‖Υ₁ - Υ₂‖ + ‖X₁ - X₂‖) := by
    rw [show backwardRiccatiLipConst n B = C_Υ + C_X by
      dsimp [backwardRiccatiLipConst, C_Υ, C_X]; ring]
    have : 0 ≤ C_Υ := by dsimp [C_Υ]; positivity
    have : 0 ≤ C_X := by dsimp [C_X]; positivity
    nlinarith [norm_nonneg (Υ₁ - Υ₂), norm_nonneg (X₁ - X₂)]
  linarith

/-- Measurability and essential boundedness (`MemDetLinfty T`) of `backwardRiccati2RHS`. -/
theorem memDetLinfty_backwardRiccati2RHS {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hR22Tilde : IsUniformlyPosDefOn T w.R22Tilde)
    (hΥ : MemDetLinfty T Υ) (hΥTilde : MemDetLinfty T ΥTilde)
    (hinv : MemDetLinfty T (fun t ↦ (1 + Υ t * w.R11Tilde t)⁻¹)) :
    MemDetLinfty T (fun t ↦ backwardRiccati2RHS c w t (Υ t) (ΥTilde t)) := by
  have hM := hc.memDetLinfty_CTilde.transpose.add (hw.memDetLinfty_S1Tilde.transpose.mul hΥTilde)
  have hN := hc.memDetLinfty_BTilde.transpose.add (hw.memDetLinfty_S2Tilde.transpose.mul hΥTilde)
  have hR22_inv := hR22Tilde.memDetLinfty_inv hw.memDetLinfty_R22Tilde
  have heq : (fun t ↦ backwardRiccati2RHS c w t (Υ t) (ΥTilde t)) =
      fun t ↦ (ΥTilde t * (c.ATilde t)ᵀ + c.ATilde t * ΥTilde t) -
        (((c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * ΥTilde t)ᵀ * ((1 + Υ t * w.R11Tilde t)⁻¹ * Υ t) *
            ((c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * ΥTilde t) +
          ((c.BTilde t)ᵀ + (w.S2Tilde t)ᵀ * ΥTilde t)ᵀ * (w.R22Tilde t)⁻¹ *
            ((c.BTilde t)ᵀ + (w.S2Tilde t)ᵀ * ΥTilde t)) := by
    ext t i j; rw [backwardRiccati2RHS_factored]
  rw [heq]
  exact ((hΥTilde.mul hc.memDetLinfty_ATilde.transpose).add
    (hc.memDetLinfty_ATilde.mul hΥTilde)).sub
    (((hM.transpose.mul (hinv.mul hΥ)).mul hM).add ((hN.transpose.mul hR22_inv).mul hN))

private lemma exists_common_bound {T : ℝ≥0} {k : ℕ} (f : Fin k → ℝ → ℝ)
    (hf : ∀ i : Fin k, ∃ C ≥ 0, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), f i t ≤ C) :
    ∃ B ≥ 0, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ∀ i : Fin k, f i t ≤ B := by
  choose C hC0 hC using hf
  refine ⟨∑ i : Fin k, C i, Finset.sum_nonneg fun i _ ↦ hC0 i, ?_⟩
  filter_upwards [eventually_all.mpr hC] with t ht i
  exact (ht i).trans (Finset.single_le_sum (fun j _ ↦ hC0 j) (Finset.mem_univ i))

/-- Existence of an almost-everywhere uniform Frobenius bound `CoeffWeightBoundAt c w B t`
under `IsBoundedCoeffs`, `IsBoundedSymmWeights`, and `IsUniformlyPosDefOn T w.R22Tilde`. -/
theorem exists_ae_coeff_weight_bound {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hR22Tilde : IsUniformlyPosDefOn T w.R22Tilde) :
    ∃ B ≥ 0, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), CoeffWeightBoundAt c w B t := by
  let f : Fin 7 → ℝ → ℝ :=
    ![fun t ↦ ‖c.ATilde t‖, fun t ↦ ‖c.BTilde t‖, fun t ↦ ‖c.CTilde t‖,
      fun t ↦ ‖w.S1Tilde t‖, fun t ↦ ‖w.S2Tilde t‖, fun t ↦ ‖w.R11Tilde t‖,
      fun t ↦ ‖(w.R22Tilde t)⁻¹‖]
  obtain ⟨B, hB0, hB⟩ := exists_common_bound f fun i ↦ by
    fin_cases i
    · exact hc.memDetLinfty_ATilde.exists_ae_norm_le
    · exact hc.memDetLinfty_BTilde.exists_ae_norm_le
    · exact hc.memDetLinfty_CTilde.exists_ae_norm_le
    · exact hw.memDetLinfty_S1Tilde.exists_ae_norm_le
    · exact hw.memDetLinfty_S2Tilde.exists_ae_norm_le
    · exact hw.memDetLinfty_R11Tilde.exists_ae_norm_le
    · exact (hR22Tilde.memDetLinfty_inv hw.memDetLinfty_R22Tilde).exists_ae_norm_le
  exact ⟨B, hB0, hB.mono fun _ h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩⟩

private lemma ae_lip_backwardRiccati2RHS {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {Υ₁ Υ₂ X₁ X₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hR22Tilde : IsUniformlyPosDefOn T w.R22Tilde)
    (hu₁ : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), IsUnit (1 + Υ₁ t * w.R11Tilde t))
    (hu₂ : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), IsUnit (1 + Υ₂ t * w.R11Tilde t))
    (hΥ₁ : MemDetLinfty T Υ₁) (hΥ₂ : MemDetLinfty T Υ₂)
    (hX₁ : MemDetLinfty T X₁) (hX₂ : MemDetLinfty T X₂)
    (hinv₁ : MemDetLinfty T (fun t ↦ (1 + Υ₁ t * w.R11Tilde t)⁻¹))
    (hinv₂ : MemDetLinfty T (fun t ↦ (1 + Υ₂ t * w.R11Tilde t)⁻¹)) :
    ∃ L ≥ 0, ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      ‖backwardRiccati2RHS c w s (Υ₁ s) (X₁ s) - backwardRiccati2RHS c w s (Υ₂ s) (X₂ s)‖ ≤
        L * (‖Υ₁ s - Υ₂ s‖ + ‖X₁ s - X₂ s‖) := by
  obtain ⟨B₀, hB₀0, hB₀⟩ := exists_ae_coeff_weight_bound hc hw hR22Tilde
  obtain ⟨C1, hC10, hC1⟩ := hinv₁.exists_ae_norm_le
  obtain ⟨C2, hC20, hC2⟩ := hinv₂.exists_ae_norm_le
  obtain ⟨M1, hM10, hM1⟩ := hΥ₁.exists_ae_norm_le; obtain ⟨M2, hM20, hM2⟩ := hΥ₂.exists_ae_norm_le
  obtain ⟨N1, hN10, hN1⟩ := hX₁.exists_ae_norm_le; obtain ⟨N2, hN20, hN2⟩ := hX₂.exists_ae_norm_le
  let B : ℝ := B₀ + C1 + C2 + M1 + M2 + N1 + N2; have hB0 : 0 ≤ B := by positivity
  refine ⟨backwardRiccatiLipConst n B, backwardRiccatiLipConst_nonneg n hB0, ?_⟩
  filter_upwards [hB₀, hC1, hC2, hM1, hM2, hN1, hN2, hu₁, hu₂] with s hb c1 c2 m1 m2 n1 n2 h1 h2
  exact norm_backwardRiccati2RHS_sub_le hB0 h1 h2 (hb.mono (by dsimp [B]; linarith))
    (c1.trans (by dsimp [B]; linarith)) (c2.trans (by dsimp [B]; linarith))
    (m1.trans (by dsimp [B]; linarith)) (m2.trans (by dsimp [B]; linarith))
    (n1.trans (by dsimp [B]; linarith)) (n2.trans (by dsimp [B]; linarith))

private lemma eqOn_of_backward_ae_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ≥0} {x₁ x₂ g₁ g₂ : ℝ → E} {L : ℝ}
    (hx₁ : AbsolutelyContinuousOnInterval x₁ 0 T) (hx₂ : AbsolutelyContinuousOnInterval x₂ 0 T)
    (hT : x₁ T = x₂ T) (hg₁ : MemDetLinfty T g₁) (hg₂ : MemDetLinfty T g₂)
    (hd₁ : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt x₁ (g₁ t) t)
    (hd₂ : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt x₂ (g₂ t) t)
    (hL0 : 0 ≤ L)
    (hlip : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), ‖g₁ s - g₂ s‖ ≤ L * ‖x₁ s - x₂ s‖) :
    EqOn x₁ x₂ (Icc (0 : ℝ) T) := by
  have hu_cont : ContinuousOn (fun s ↦ ‖x₁ s - x₂ s‖) (Icc (0 : ℝ) T) :=
    ((uIcc_of_le T.coe_nonneg ▸ hx₁.continuousOn).sub
      (uIcc_of_le T.coe_nonneg ▸ hx₂.continuousOn)).norm
  have hint₁ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      T.coe_nonneg hg₁.integrableOn).mp ⟨hx₁, hd₁⟩
  have hint₂ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      T.coe_nonneg hg₂.integrableOn).mp ⟨hx₂, hd₂⟩
  have hdom_int : IntegrableOn (fun s ↦ L * ‖x₁ s - x₂ s‖) (Icc (0 : ℝ) T) :=
    (memDetLinfty_of_continuousOn (continuousOn_const.mul hu_cont)).integrableOn
  have hle : ∀ t ∈ Icc (0 : ℝ) T, ‖x₁ t - x₂ t‖ ≤ 0 + ∫ s in t..(T : ℝ), L * ‖x₁ s - x₂ s‖ := by
    intro t ht
    have hi (g : ℝ → E) (hg : IntegrableOn g (Icc (0 : ℝ) T)) : IntervalIntegrable g volume t T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hg.mono_set (Icc_subset_Icc_left ht.1))
    rw [zero_add, hint₁ t ht, hint₂ t ht, hT,
      show (x₂ T - ∫ s in t..(T : ℝ), g₁ s) - (x₂ T - ∫ s in t..(T : ℝ), g₂ s) =
        -∫ s in t..(T : ℝ), (g₁ s - g₂ s) by
          rw [intervalIntegral.integral_sub (hi g₁ hg₁.integrableOn) (hi g₂ hg₂.integrableOn)]
          abel,
      norm_neg]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.2 ?_
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hdom_int.mono_set (Icc_subset_Icc_left ht.1)))
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hlip] with s hs hst
    exact hs ⟨ht.1.trans hst.1.le, hst.2⟩
  intro t ht
  have h0 := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hu_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (.of_forall fun _ ↦ hL0) hle t ht
  rw [zero_mul] at h0; exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- Uniqueness on `[0, T]` for `IsPerturbedBackwardRiccati2Sol` (`lines 917–933`). -/
theorem eqOn_of_isPerturbedBackwardRiccati2Sol {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {ΥTilde_T : Matrix (Fin n) (Fin n) ℝ}
    {Υ ΥTilde₁ ΥTilde₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hR22Tilde : IsUniformlyPosDefOn T w.R22Tilde) (hΥ : MemDetLinfty T Υ)
    (hsol₁ : IsPerturbedBackwardRiccati2Sol T c w ΥTilde_T Υ ΥTilde₁)
    (hsol₂ : IsPerturbedBackwardRiccati2Sol T c w ΥTilde_T Υ ΥTilde₂) :
    EqOn ΥTilde₁ ΥTilde₂ (Icc (0 : ℝ) T) := by
  have hm₁ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol₁.1.continuousOn)
  have hm₂ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol₂.1.continuousOn)
  obtain ⟨L, hL0, hlip⟩ := ae_lip_backwardRiccati2RHS hc hw hR22Tilde hsol₁.2.2.2.1 hsol₁.2.2.2.1
    hΥ hΥ hm₁ hm₂ hsol₁.2.2.2.2.1 hsol₁.2.2.2.2.1
  refine eqOn_of_backward_ae_lip hsol₁.1 hsol₂.1 (hsol₁.2.2.1.trans hsol₂.2.2.1.symm)
    (memDetLinfty_backwardRiccati2RHS hc hw hR22Tilde hΥ hm₁ hsol₁.2.2.2.2.1)
    (memDetLinfty_backwardRiccati2RHS hc hw hR22Tilde hΥ hm₂ hsol₂.2.2.2.2.1)
    hsol₁.2.2.2.2.2 hsol₂.2.2.2.2.2 hL0 ?_
  filter_upwards [hlip] with s hs; simpa [sub_self, norm_zero, zero_add] using hs

/-- Uniqueness on `[0, T]` for `IsPerturbedBackwardRiccati1Sol` (`lines 917–933`). -/
theorem eqOn_of_isPerturbedBackwardRiccati1Sol {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {Υ_T : Matrix (Fin n) (Fin n) ℝ}
    {Υ₁ Υ₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hR22 : IsUniformlyPosDefOn T w.R22)
    (hsol₁ : IsPerturbedBackwardRiccati1Sol T c w Υ_T Υ₁)
    (hsol₂ : IsPerturbedBackwardRiccati1Sol T c w Υ_T Υ₂) :
    EqOn Υ₁ Υ₂ (Icc (0 : ℝ) T) := by
  have hs₁ := isPerturbedBackwardRiccati1Sol_iff_singlePop.mp hsol₁
  have hs₂ := isPerturbedBackwardRiccati1Sol_iff_singlePop.mp hsol₂
  have hm₁ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hs₁.1.continuousOn)
  have hm₂ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hs₂.1.continuousOn)
  have hR22s : IsUniformlyPosDefOn T w.singlePop.R22Tilde := by simpa using hR22
  obtain ⟨L, hL0, hlip⟩ := ae_lip_backwardRiccati2RHS hc.singlePop hw.singlePop hR22s
    hs₁.2.2.2.1 hs₂.2.2.2.1 hm₁ hm₂ hm₁ hm₂ hs₁.2.2.2.2.1 hs₂.2.2.2.2.1
  refine eqOn_of_backward_ae_lip hs₁.1 hs₂.1 (hs₁.2.2.1.trans hs₂.2.2.1.symm)
    (memDetLinfty_backwardRiccati2RHS hc.singlePop hw.singlePop hR22s hm₁ hm₁ hs₁.2.2.2.2.1)
    (memDetLinfty_backwardRiccati2RHS hc.singlePop hw.singlePop hR22s hm₂ hm₂ hs₂.2.2.2.2.1)
    hs₁.2.2.2.2.2 hs₂.2.2.2.2.2 (mul_nonneg zero_le_two hL0) ?_
  filter_upwards [hlip] with s hs; linarith

/-- Uniqueness on `[0, T]` of `IsBackwardRiccati1Sol` (`lines 917–933`). -/
theorem eqOn_of_isBackwardRiccati1Sol {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {Υ₁ Υ₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hR22 : IsUniformlyPosDefOn T w.R22)
    (hsol₁ : IsBackwardRiccati1Sol T c w Υ₁) (hsol₂ : IsBackwardRiccati1Sol T c w Υ₂) :
    EqOn Υ₁ Υ₂ (Icc (0 : ℝ) T) := eqOn_of_isPerturbedBackwardRiccati1Sol hc hw hR22 hsol₁ hsol₂

/-- Uniqueness on `[0, T]` of `IsBackwardRiccati2Sol` (`lines 917–933`). -/
theorem eqOn_of_isBackwardRiccati2Sol {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {Υ ΥTilde₁ ΥTilde₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hR22Tilde : IsUniformlyPosDefOn T w.R22Tilde) (hΥ : MemDetLinfty T Υ)
    (hsol₁ : IsBackwardRiccati2Sol T c w Υ ΥTilde₁)
    (hsol₂ : IsBackwardRiccati2Sol T c w Υ ΥTilde₂) :
    EqOn ΥTilde₁ ΥTilde₂ (Icc (0 : ℝ) T) :=
  eqOn_of_isPerturbedBackwardRiccati2Sol hc hw hR22Tilde hΥ hsol₁ hsol₂

end Uniqueness

end Papers.arxiv_2412_20650

end
