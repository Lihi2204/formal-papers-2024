module
/- Source paper attribution (adapted work):
   Adapted from: Robert Dyro, Matthew Foutter, Ruolin Li, Luigi Di Lillo, Edward Schmerling,
   Xilin Zhou, and Marco Pavone, "Realistic Extreme Behavior Generation for Improved AV Testing",
   arXiv:2409.10669 (v1), https://arxiv.org/abs/2409.10669v1. Copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Low-Rank, Symmetric, and Positive Semidefinite Matrix Sketching

This module formalizes the deterministic linear-algebraic and variational core of the two-sided
low-rank, symmetric, and positive semidefinite matrix sketching algorithms presented in Section IV-B
and the Sketching Appendix of Robert Dyro, Matthew Foutter, Ruolin Li, Luigi Di Lillo, Edward
Schmerling, Xilin Zhou, and Marco Pavone, *Realistic Extreme Behavior Generation for Improved AV
Testing* (`arXiv:2409.10669v1`), adapted from Tropp, Yurtsever, Udell, and Cevher (2017).

## Main declarations

- **Two-sided low-rank sketch (`Papers.arxiv_2409_10669.lowRankSketchFactor`,
  `Papers.arxiv_2409_10669.lowRankSketchApprox`)**:
  - `lowRankSketchFactor`, `lowRankSketchFactor_eq_inv_mul`: right factor
    $X = T^\dagger (U^\top W)$ and its nonsingular specialization $T^{-1} (U^\top W)$.
  - `lowRankSketchApprox`, `rank_lowRankSketchApprox_le`: rank-$k$
    approximation $Q X$ and its rank bound $\mathrm{rank}(Q X) \le k$.
  - `paperLowRankSketch_counterexample_fin_two`: concrete $2 \times 2$ full-rank
    symmetric positive definite counterexample to the unedited $\mathrm{qr}(\Phi Q)$ step.
  - `lowRankSketchApprox_eq_of_psi_qr`: exact recovery theorem for the repaired
    $\mathrm{qr}(\Psi Q) = U T$ step whenever $\mathrm{range}(A) \subseteq \mathrm{range}(Q)$.
- **Symmetric low-rank sketch (`symSketchCore`, `symSketchApprox`)**:
  - `Papers.arxiv_2409_10669.symSketchCore`, `Papers.arxiv_2409_10669.symSketchApprox`,
    `isSymm_symSketchCore`, `isSymm_symSketchApprox`: symmetrized core
    $S = \frac{1}{2}(T_1 T_2^\top + T_2 T_1^\top)$ and outer approximation $U S U^\top$.
  - `Papers.arxiv_2409_10669.symSketchApprox_eq_symmetrized`,
    `Papers.arxiv_2409_10669.symSketchApprox_eq_of_lowRank_eq`: column-split QR identity
    $U S U^\top = \frac{1}{2}(Q X + X^\top Q^\top)$ and exact recovery of symmetric targets.
  - `Papers.arxiv_2409_10669.frobenius_norm_sub_symSketchApprox_sq_eq`,
    `frobenius_norm_sub_symSketchApprox_le`: exact Frobenius Pythagorean decomposition
    and error reduction over the unsymmetrized factor product $Q X$.
- **Positive semidefinite low-rank sketch and Higham optimality
  (`Papers.arxiv_2409_10669.psdConsolidatedFactor`, `Papers.arxiv_2409_10669.psdClampedDiag`,
  `Papers.arxiv_2409_10669.psdSketchApprox`)**:
  - `Papers.arxiv_2409_10669.transpose_psdConsolidatedFactor_mul_self`,
    `isSymm_psdSketchApprox`, `posSemidef_psdSketchApprox`: orthonormal
    factor consolidation and unconditional symmetry and positive semidefiniteness.
  - `exists_symm_eigendecomp`, `psdSketchApprox_eq_of_posSemidef`:
    orthogonal spectral decomposition of symmetric cores and exact preservation on positive
    semidefinite inputs.
  - `Papers.arxiv_2409_10669.frobenius_norm_sub_psdSketchApprox_le`,
    `Papers.arxiv_2409_10669.frobenius_norm_sub_psdSketchApprox_eq_iff`,
    `frobenius_norm_sub_psdSketchApprox_lt`: Higham global Frobenius optimality and
    strict uniqueness of the eigenvalue-clamped positive semidefinite sketch among all $n \times n$
    positive semidefinite matrices.
  - `exists_psdSketchApprox_indefinite_witness_fin_three`: concrete non-diagonal
    $3 \times 3$ rank-$2$ indefinite witness exhibiting strict Frobenius error reduction.

## Source correspondence

- Section IV-B (*Symmetric Matrix Sketching*, `sections/04_approach.tex`, lines 44--47) and
  Appendix *Sketching* (`\label{sec:appendix-sketching}`, `sections/20_appendix.tex`,
  lines 28--111).
- Algorithm 1 (`\label{alg:low-rank-sketch}`, `sections/20_appendix.tex`, lines 63--77):
  `Papers.arxiv_2409_10669.lowRankSketchFactor`, `Papers.arxiv_2409_10669.lowRankSketchApprox`,
  `lowRankSketchFactor_eq_inv_mul`, `rank_lowRankSketchApprox_le`,
  `Papers.arxiv_2409_10669.paperLowRankSketch_counterexample_fin_two`,
  `Papers.arxiv_2409_10669.lowRankSketchApprox_eq_of_psi_qr`.
- Algorithm 2 (`\label{alg:low-rank-sym-sketch}`, `sections/20_appendix.tex`, lines 79--94):
  `Papers.arxiv_2409_10669.symSketchCore`, `Papers.arxiv_2409_10669.symSketchApprox`,
  `Papers.arxiv_2409_10669.isSymm_symSketchCore`, `Papers.arxiv_2409_10669.isSymm_symSketchApprox`,
  `symSketchApprox_eq_symmetrized`, `symSketchApprox_eq_of_lowRank_eq`,
  `Papers.arxiv_2409_10669.frobenius_norm_sub_symSketchApprox_sq_eq`,
  `Papers.arxiv_2409_10669.frobenius_norm_sub_symSketchApprox_le`.
- Algorithm 3 (`\label{alg:low-rank-psd-sketching}`, `sections/20_appendix.tex`, lines 96--111):
  `Papers.arxiv_2409_10669.psdConsolidatedFactor`, `Papers.arxiv_2409_10669.psdClampedDiag`,
  `psdSketchApprox`, `transpose_psdConsolidatedFactor_mul_self`,
  `isSymm_psdSketchApprox`, `posSemidef_psdSketchApprox`,
  `exists_symm_eigendecomp`, `psdSketchApprox_eq_of_posSemidef`,
  `Papers.arxiv_2409_10669.frobenius_norm_sub_psdSketchApprox_le`,
  `Papers.arxiv_2409_10669.frobenius_norm_sub_psdSketchApprox_eq_iff`,
  `Papers.arxiv_2409_10669.exists_psdSketchApprox_indefinite_witness_fin_three`.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2409_10669

/-! ### Two-sided low-rank matrix sketch -/

section LowRankSketch

/-- Right factor `T.pinv * (Uᵀ * W)` solving the projected left-sketch system via the
Moore–Penrose pseudoinverse of `T`. -/
noncomputable def lowRankSketchFactor {ℓ k n : ℕ}
    (T : Matrix (Fin k) (Fin k) ℝ) (U : Matrix (Fin ℓ) (Fin k) ℝ)
    (W : Matrix (Fin ℓ) (Fin n) ℝ) : Matrix (Fin k) (Fin n) ℝ :=
  T.pinv * (Uᵀ * W)

/-- Definitional unfolding of `Optimization.lowRankSketchFactor`. -/
theorem lowRankSketchFactor_def {ℓ k n : ℕ}
    (T : Matrix (Fin k) (Fin k) ℝ) (U : Matrix (Fin ℓ) (Fin k) ℝ)
    (W : Matrix (Fin ℓ) (Fin n) ℝ) :
    lowRankSketchFactor T U W = T.pinv * (Uᵀ * W) := by
  rfl

@[simp, grind =]
theorem lowRankSketchFactor_zero_left {ℓ k n : ℕ}
    (U : Matrix (Fin ℓ) (Fin k) ℝ) (W : Matrix (Fin ℓ) (Fin n) ℝ) :
    lowRankSketchFactor (0 : Matrix (Fin k) (Fin k) ℝ) U W = 0 := by
  simp [lowRankSketchFactor_def]

@[simp, grind =]
theorem lowRankSketchFactor_zero_mid {ℓ k n : ℕ}
    (T : Matrix (Fin k) (Fin k) ℝ) (W : Matrix (Fin ℓ) (Fin n) ℝ) :
    lowRankSketchFactor T (0 : Matrix (Fin ℓ) (Fin k) ℝ) W = 0 := by
  simp [lowRankSketchFactor_def]

@[simp, grind =]
theorem lowRankSketchFactor_zero_right {ℓ k n : ℕ}
    (T : Matrix (Fin k) (Fin k) ℝ) (U : Matrix (Fin ℓ) (Fin k) ℝ) :
    lowRankSketchFactor T U (0 : Matrix (Fin ℓ) (Fin n) ℝ) = 0 := by
  simp [lowRankSketchFactor_def]

/-- When `T` has invertible determinant, `Optimization.lowRankSketchFactor` coincides with the
nonsingular linear solve `T⁻¹ * (Uᵀ * W)`. -/
theorem lowRankSketchFactor_eq_inv_mul {ℓ k n : ℕ}
    {T : Matrix (Fin k) (Fin k) ℝ} (hT : IsUnit T.det)
    (U : Matrix (Fin ℓ) (Fin k) ℝ) (W : Matrix (Fin ℓ) (Fin n) ℝ) :
    lowRankSketchFactor T U W = T⁻¹ * (Uᵀ * W) := by
  rw [lowRankSketchFactor_def, Matrix.IsUnit.pinv_eq_inv ((Matrix.isUnit_iff_isUnit_det T).mpr hT)]

/-- Two-sided low-rank sketch approximation `Q * lowRankSketchFactor T U W`. -/
noncomputable def lowRankSketchApprox {m ℓ k n : ℕ}
    (Q : Matrix (Fin m) (Fin k) ℝ) (T : Matrix (Fin k) (Fin k) ℝ)
    (U : Matrix (Fin ℓ) (Fin k) ℝ) (W : Matrix (Fin ℓ) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Q * lowRankSketchFactor T U W

/-- Definitional unfolding of `Optimization.lowRankSketchApprox`. -/
theorem lowRankSketchApprox_def {m ℓ k n : ℕ}
    (Q : Matrix (Fin m) (Fin k) ℝ) (T : Matrix (Fin k) (Fin k) ℝ)
    (U : Matrix (Fin ℓ) (Fin k) ℝ) (W : Matrix (Fin ℓ) (Fin n) ℝ) :
    lowRankSketchApprox Q T U W = Q * lowRankSketchFactor T U W := by
  rfl

@[simp, grind =]
theorem lowRankSketchApprox_zero_left {m ℓ k n : ℕ}
    (T : Matrix (Fin k) (Fin k) ℝ) (U : Matrix (Fin ℓ) (Fin k) ℝ)
    (W : Matrix (Fin ℓ) (Fin n) ℝ) :
    lowRankSketchApprox (0 : Matrix (Fin m) (Fin k) ℝ) T U W = 0 := by
  simp [lowRankSketchApprox_def]

@[simp, grind =]
theorem lowRankSketchApprox_zero_right {m ℓ k n : ℕ}
    (Q : Matrix (Fin m) (Fin k) ℝ) (T : Matrix (Fin k) (Fin k) ℝ)
    (U : Matrix (Fin ℓ) (Fin k) ℝ) :
    lowRankSketchApprox Q T U (0 : Matrix (Fin ℓ) (Fin n) ℝ) = 0 := by
  simp [lowRankSketchApprox_def]

/-- Every two-sided low-rank sketch approximation `lowRankSketchApprox Q T U W` has rank at most
the inner dimension `k`. -/
theorem rank_lowRankSketchApprox_le {m ℓ k n : ℕ}
    (Q : Matrix (Fin m) (Fin k) ℝ) (T : Matrix (Fin k) (Fin k) ℝ)
    (U : Matrix (Fin ℓ) (Fin k) ℝ) (W : Matrix (Fin ℓ) (Fin n) ℝ) :
    (lowRankSketchApprox Q T U W).rank ≤ k := by
  rw [lowRankSketchApprox_def]
  exact (Matrix.rank_mul_le_left Q _).trans Q.rank_le_width

/-- Concrete `2 × 2` symmetric positive definite counterexample showing that if `(U_bad, T_bad)` is
an orthonormal QR factorization of `Φ * Q` rather than `Ψ * Q`, then `lowRankSketchApprox` fails to
recover `A = 1` even when `A`, `Φ`, and `Ψ` are square and nonsingular. -/
theorem paperLowRankSketch_counterexample_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Ψ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := A * Φ
    let W : Matrix (Fin 2) (Fin 2) ℝ := Ψ * A
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U_bad : Matrix (Fin 2) (Fin 2) ℝ := 1
    let T_bad : Matrix (Fin 2) (Fin 2) ℝ := 1
    A.PosDef ∧ IsUnit Φ.det ∧ IsUnit Ψ.det ∧
      Qᵀ * Q = 1 ∧ Y = Q * 1 ∧
      U_badᵀ * U_bad = 1 ∧ T_bad.BlockTriangular id ∧ IsUnit T_bad.det ∧
      Φ * Q = U_bad * T_bad ∧
      lowRankSketchApprox Q T_bad U_bad W ≠ A := by
  intro A Φ Ψ Y W Q U_bad T_bad
  refine ⟨Matrix.PosDef.one, by simp [Φ], ?_, by simp [Q], by simp [Y, A, Φ, Q],
    by simp [U_bad], Matrix.blockTriangular_one, by simp [T_bad], by simp [Φ, Q, U_bad, T_bad], ?_⟩
  · rw [isUnit_iff_ne_zero]
    simp [Ψ, Matrix.det_diagonal, Fin.prod_univ_two]
  · intro hEq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hEq
    simp [lowRankSketchApprox_def, lowRankSketchFactor_def, Q, T_bad, U_bad, W, Ψ, A] at h00

/-- **Exact low-rank sketch recovery.** If `Ψ * Q = U * T` where `U` has orthonormal columns
(`Uᵀ * U = 1`) and `T` has invertible determinant (`IsUnit T.det`), then for every matrix `A` whose
column space is contained in the column space of `Q` (`∃ C, A = Q * C`), the two-sided sketch
approximation `lowRankSketchApprox Q T U (Ψ * A)` recovers `A` exactly. -/
theorem lowRankSketchApprox_eq_of_psi_qr {m n k ℓ : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {Ψ : Matrix (Fin ℓ) (Fin m) ℝ}
    {Q : Matrix (Fin m) (Fin k) ℝ} {U : Matrix (Fin ℓ) (Fin k) ℝ}
    {T : Matrix (Fin k) (Fin k) ℝ}
    (hQR : Ψ * Q = U * T) (hU : Uᵀ * U = 1) (hT : IsUnit T.det)
    (hRange : ∃ C : Matrix (Fin k) (Fin n) ℝ, A = Q * C) :
    lowRankSketchApprox Q T U (Ψ * A) = A := by
  obtain ⟨C, rfl⟩ := hRange
  rw [lowRankSketchApprox_def, lowRankSketchFactor_eq_inv_mul hT]
  have hPsi : Ψ * (Q * C) = U * (T * C) := by
    rw [← Matrix.mul_assoc, hQR, Matrix.mul_assoc]
  have hUT : Uᵀ * (Ψ * (Q * C)) = T * C := by
    rw [hPsi, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [hUT, ← Matrix.mul_assoc T⁻¹ T C, T.nonsing_inv_mul hT, Matrix.one_mul]

end LowRankSketch

/-! ### Symmetric low-rank matrix sketch -/

section SymSketch

/-- Symmetrized core `(1 / 2 : ℝ) • (T₁ * T₂ᵀ + T₂ * T₁ᵀ)` formed from the two `r × k` blocks of a
column-concatenated QR factor. -/
noncomputable def symSketchCore {r k : ℕ}
    (T₁ T₂ : Matrix (Fin r) (Fin k) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (1 / 2 : ℝ) • (T₁ * T₂ᵀ + T₂ * T₁ᵀ)

/-- Definitional unfolding of `Optimization.symSketchCore`. -/
theorem symSketchCore_def {r k : ℕ}
    (T₁ T₂ : Matrix (Fin r) (Fin k) ℝ) :
    symSketchCore T₁ T₂ = (1 / 2 : ℝ) • (T₁ * T₂ᵀ + T₂ * T₁ᵀ) := by
  rfl

/-- Symmetry in the two block arguments of `Optimization.symSketchCore`. -/
theorem symSketchCore_comm {r k : ℕ}
    (T₁ T₂ : Matrix (Fin r) (Fin k) ℝ) :
    symSketchCore T₁ T₂ = symSketchCore T₂ T₁ := by
  rw [symSketchCore_def, symSketchCore_def, add_comm]

@[simp, grind =]
theorem symSketchCore_zero_left {r k : ℕ} (T₂ : Matrix (Fin r) (Fin k) ℝ) :
    symSketchCore (0 : Matrix (Fin r) (Fin k) ℝ) T₂ = 0 := by
  simp [symSketchCore_def]

@[simp, grind =]
theorem symSketchCore_zero_right {r k : ℕ} (T₁ : Matrix (Fin r) (Fin k) ℝ) :
    symSketchCore T₁ (0 : Matrix (Fin r) (Fin k) ℝ) = 0 := by
  simp [symSketchCore_def]

@[simp, grind =]
theorem transpose_symSketchCore {r k : ℕ}
    (T₁ T₂ : Matrix (Fin r) (Fin k) ℝ) :
    (symSketchCore T₁ T₂)ᵀ = symSketchCore T₁ T₂ := by
  rw [symSketchCore_def, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, add_comm]

/-- The core matrix `symSketchCore T₁ T₂` is symmetric for all `T₁` and `T₂`. -/
@[simp]
theorem isSymm_symSketchCore {r k : ℕ} (T₁ T₂ : Matrix (Fin r) (Fin k) ℝ) :
    (symSketchCore T₁ T₂).IsSymm :=
  transpose_symSketchCore T₁ T₂

/-- Three-factor symmetric low-rank sketch approximation `U * symSketchCore T₁ T₂ * Uᵀ`. -/
noncomputable def symSketchApprox {n r k : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (T₁ T₂ : Matrix (Fin r) (Fin k) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  U * symSketchCore T₁ T₂ * Uᵀ

/-- Definitional unfolding of `Optimization.symSketchApprox`. -/
theorem symSketchApprox_def {n r k : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (T₁ T₂ : Matrix (Fin r) (Fin k) ℝ) :
    symSketchApprox U T₁ T₂ = U * symSketchCore T₁ T₂ * Uᵀ := by
  rfl

@[simp, grind =]
theorem symSketchApprox_zero_left {n r k : ℕ} (T₁ T₂ : Matrix (Fin r) (Fin k) ℝ) :
    symSketchApprox (0 : Matrix (Fin n) (Fin r) ℝ) T₁ T₂ = 0 := by
  simp [symSketchApprox_def]

@[simp, grind =]
theorem symSketchApprox_zero_mid_left {n r k : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (T₂ : Matrix (Fin r) (Fin k) ℝ) :
    symSketchApprox U (0 : Matrix (Fin r) (Fin k) ℝ) T₂ = 0 := by
  simp [symSketchApprox_def]

@[simp, grind =]
theorem symSketchApprox_zero_mid_right {n r k : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (T₁ : Matrix (Fin r) (Fin k) ℝ) :
    symSketchApprox U T₁ (0 : Matrix (Fin r) (Fin k) ℝ) = 0 := by
  simp [symSketchApprox_def]

@[simp, grind =]
theorem transpose_symSketchApprox {n r k : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (T₁ T₂ : Matrix (Fin r) (Fin k) ℝ) :
    (symSketchApprox U T₁ T₂)ᵀ = symSketchApprox U T₁ T₂ := by
  rw [symSketchApprox_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    transpose_symSketchCore, Matrix.mul_assoc]

/-- The three-factor approximation `symSketchApprox U T₁ T₂` is symmetric for all `U`, `T₁`,
and `T₂`. -/
@[simp]
theorem isSymm_symSketchApprox {n r k : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (T₁ T₂ : Matrix (Fin r) (Fin k) ℝ) :
    (symSketchApprox U T₁ T₂).IsSymm :=
  transpose_symSketchApprox U T₁ T₂

/-- Every symmetric sketch approximation `symSketchApprox U T₁ T₂` has rank at most `r`. -/
theorem rank_symSketchApprox_le {n r k : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (T₁ T₂ : Matrix (Fin r) (Fin k) ℝ) :
    (symSketchApprox U T₁ T₂).rank ≤ r := by
  rw [symSketchApprox_def, Matrix.mul_assoc]
  exact (Matrix.rank_mul_le_left U _).trans U.rank_le_width

/-- **Column-split QR symmetrization identity.** Whenever `Q = U * T₁` and `Xᵀ = U * T₂`, the
three-factor symmetric sketch `symSketchApprox U T₁ T₂` equals the arithmetic symmetrization
`(1 / 2 : ℝ) • (Q * X + Xᵀ * Qᵀ)` of `Q * X`. -/
theorem symSketchApprox_eq_symmetrized {n r k : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} {T₁ T₂ : Matrix (Fin r) (Fin k) ℝ}
    {Q : Matrix (Fin n) (Fin k) ℝ} {X : Matrix (Fin k) (Fin n) ℝ}
    (hQ : Q = U * T₁) (hX : Xᵀ = U * T₂) :
    symSketchApprox U T₁ T₂ = (1 / 2 : ℝ) • (Q * X + Xᵀ * Qᵀ) := by
  have hX' : X = T₂ᵀ * Uᵀ := by
    simpa only [Matrix.transpose_transpose, Matrix.transpose_mul] using
      congrArg Matrix.transpose hX
  have hQT : Qᵀ = T₁ᵀ * Uᵀ := by
    simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose hQ
  have h₁ : U * (T₁ * T₂ᵀ) * Uᵀ = Q * X := by
    rw [hQ, hX']
    simp only [Matrix.mul_assoc]
  have h₂ : U * (T₂ * T₁ᵀ) * Uᵀ = Xᵀ * Qᵀ := by
    rw [hX, hQT]
    simp only [Matrix.mul_assoc]
  rw [symSketchApprox_def, symSketchCore_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, h₁, h₂]

/-- **Exact symmetric sketch recovery.** If `A` is symmetric, `Q = U * T₁`, `Xᵀ = U * T₂`, and the
unsymmetrized low-rank product satisfies `Q * X = A`, then `symSketchApprox U T₁ T₂ = A`. -/
theorem symSketchApprox_eq_of_lowRank_eq {n r k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin r) ℝ}
    {T₁ T₂ : Matrix (Fin r) (Fin k) ℝ} {Q : Matrix (Fin n) (Fin k) ℝ}
    {X : Matrix (Fin k) (Fin n) ℝ}
    (hA : A.IsSymm) (hQ : Q = U * T₁) (hX : Xᵀ = U * T₂) (hQX : Q * X = A) :
    symSketchApprox U T₁ T₂ = A := by
  rw [symSketchApprox_eq_symmetrized hQ hX, ← Matrix.transpose_mul, hQX, hA.eq]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

private lemma frobenius_inner_eq_zero_of_isSymm_of_skew {n : ℕ}
    {D E : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) (hE : Eᵀ = -E) :
    ⟪D, E⟫_ℝ = 0 := by
  have hsum : ⟪D, E⟫_ℝ = -⟪D, E⟫_ℝ := by
    calc ⟪D, E⟫_ℝ
        = ∑ j, ∑ i, D i j * E i j := by
            rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
      _ = ∑ i, ∑ j, Dᵀ i j * Eᵀ i j := by simp only [Matrix.transpose_apply]
      _ = ∑ i, ∑ j, -(D i j * E i j) := by
            simp only [hD.eq, hE, Matrix.neg_apply, mul_neg]
      _ = -⟪D, E⟫_ℝ := by
            rw [Matrix.frobenius_real_inner_eq_sum_mul]
            simp only [Finset.sum_neg_distrib]
  linarith

/-- **Frobenius Pythagorean identity for symmetric sketching.** For every symmetric matrix `A` and
every column-split factorization `Q = U * T₁`, `Xᵀ = U * T₂`, the squared Frobenius error of
`Q * X` decomposes orthogonally into the squared error of `symSketchApprox U T₁ T₂` plus one
quarter of the squared asymmetry `‖Q * X - (Q * X)ᵀ‖ ^ 2`. -/
theorem frobenius_norm_sub_symSketchApprox_sq_eq {n r k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin r) ℝ}
    {T₁ T₂ : Matrix (Fin r) (Fin k) ℝ} {Q : Matrix (Fin n) (Fin k) ℝ}
    {X : Matrix (Fin k) (Fin n) ℝ}
    (hA : A.IsSymm) (hQ : Q = U * T₁) (hX : Xᵀ = U * T₂) :
    ‖A - symSketchApprox U T₁ T₂‖ ^ 2 + (1 / 4 : ℝ) * ‖Q * X - (Q * X)ᵀ‖ ^ 2 =
      ‖A - Q * X‖ ^ 2 := by
  set S : Matrix (Fin n) (Fin n) ℝ := symSketchApprox U T₁ T₂
  set B : Matrix (Fin n) (Fin n) ℝ := Q * X
  set E : Matrix (Fin n) (Fin n) ℝ := B - Bᵀ
  have hS_eq : S = (1 / 2 : ℝ) • (B + Bᵀ) := by
    simpa only [S, B, Matrix.transpose_mul] using symSketchApprox_eq_symmetrized hQ hX
  have hdecomp : A - B = (A - S) - (1 / 2 : ℝ) • E := by
    ext i j
    simp only [hS_eq, E, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hDS : (A - S).IsSymm := hA.sub (isSymm_symSketchApprox U T₁ T₂)
  have hEskew : ((1 / 2 : ℝ) • E)ᵀ = -((1 / 2 : ℝ) • E) := by
    simp only [E, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose,
      neg_sub, ← smul_neg]
  have horth : ⟪A - S, (1 / 2 : ℝ) • E⟫_ℝ = 0 :=
    frobenius_inner_eq_zero_of_isSymm_of_skew hDS hEskew
  have hsmul_sq : ‖(1 / 2 : ℝ) • E‖ ^ 2 = (1 / 4 : ℝ) * ‖E‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have hrhs : ‖A - B‖ ^ 2 = ‖A - S‖ ^ 2 - 2 * ⟪A - S, (1 / 2 : ℝ) • E⟫_ℝ +
      ‖(1 / 2 : ℝ) • E‖ ^ 2 := by
    rw [hdecomp, norm_sub_sq_real]
  rw [hrhs, horth, hsmul_sq]
  ring

/-- **Frobenius error bound for symmetric sketching.** Symmetrizing `Q * X` via
`symSketchApprox U T₁ T₂` never increases the Frobenius approximation error to a symmetric target
matrix `A`. -/
theorem frobenius_norm_sub_symSketchApprox_le {n r k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin r) ℝ}
    {T₁ T₂ : Matrix (Fin r) (Fin k) ℝ} {Q : Matrix (Fin n) (Fin k) ℝ}
    {X : Matrix (Fin k) (Fin n) ℝ}
    (hA : A.IsSymm) (hQ : Q = U * T₁) (hX : Xᵀ = U * T₂) :
    ‖A - symSketchApprox U T₁ T₂‖ ≤ ‖A - Q * X‖ := by
  have hsq : ‖A - symSketchApprox U T₁ T₂‖ ^ 2 ≤ ‖A - Q * X‖ ^ 2 := by
    have hpyth := frobenius_norm_sub_symSketchApprox_sq_eq hA hQ hX
    have hnonneg : 0 ≤ (1 / 4 : ℝ) * ‖Q * X - (Q * X)ᵀ‖ ^ 2 := by positivity
    linarith
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

end SymSketch

/-! ### Positive semidefinite low-rank sketch and Higham Frobenius optimality -/

section PsdSketch

/-- Consolidated factor `U * V` combining an outer basis matrix `U` with an inner eigenvector
matrix `V`. -/
def psdConsolidatedFactor {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin n) (Fin r) ℝ :=
  U * V

/-- Definitional unfolding of `Optimization.psdConsolidatedFactor`. -/
theorem psdConsolidatedFactor_def {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin r) (Fin r) ℝ) :
    psdConsolidatedFactor U V = U * V := by
  rfl

@[simp, grind =]
theorem psdConsolidatedFactor_one_right {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    psdConsolidatedFactor U 1 = U := by
  simp [psdConsolidatedFactor_def]

@[simp, grind =]
theorem psdConsolidatedFactor_one_left {r : ℕ} (V : Matrix (Fin r) (Fin r) ℝ) :
    psdConsolidatedFactor (1 : Matrix (Fin r) (Fin r) ℝ) V = V := by
  simp [psdConsolidatedFactor_def]

@[simp, grind =]
theorem psdConsolidatedFactor_zero_left {n r : ℕ} (V : Matrix (Fin r) (Fin r) ℝ) :
    psdConsolidatedFactor (0 : Matrix (Fin n) (Fin r) ℝ) V = 0 := by
  simp [psdConsolidatedFactor_def]

@[simp, grind =]
theorem psdConsolidatedFactor_zero_right {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    psdConsolidatedFactor U (0 : Matrix (Fin r) (Fin r) ℝ) = 0 := by
  simp [psdConsolidatedFactor_def]

/-- Consolidating two column-orthonormal matrices `U` (`Uᵀ * U = 1`) and `V` (`Vᵀ * V = 1`)
yields `(psdConsolidatedFactor U V)ᵀ * psdConsolidatedFactor U V = 1`. -/
theorem transpose_psdConsolidatedFactor_mul_self {n r : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} {V : Matrix (Fin r) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    (psdConsolidatedFactor U V)ᵀ * psdConsolidatedFactor U V = 1 := by
  rw [psdConsolidatedFactor_def, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᵀ U V, hU, Matrix.one_mul, hV]

/-- Entrywise eigenvalue clamping `i ↦ max (d i) 0` projecting a real diagonal spectrum onto the
nonnegative orthant. -/
def psdClampedDiag {r : ℕ} (d : Fin r → ℝ) : Fin r → ℝ :=
  fun i ↦ max (d i) 0

/-- Definitional unfolding of `Optimization.psdClampedDiag`. -/
theorem psdClampedDiag_def {r : ℕ} (d : Fin r → ℝ) :
    psdClampedDiag d = fun i ↦ max (d i) 0 := by
  rfl

@[simp, grind =]
theorem psdClampedDiag_apply {r : ℕ} (d : Fin r → ℝ) (i : Fin r) :
    psdClampedDiag d i = max (d i) 0 := by
  rfl

@[simp, grind =]
theorem psdClampedDiag_zero {r : ℕ} :
    psdClampedDiag (0 : Fin r → ℝ) = 0 := by
  ext i
  simp

/-- Every entry of `psdClampedDiag d` is nonnegative. -/
theorem psdClampedDiag_nonneg {r : ℕ} (d : Fin r → ℝ) (i : Fin r) :
    0 ≤ psdClampedDiag d i :=
  le_max_right (d i) 0

/-- When all entries of `d` are nonnegative, `psdClampedDiag d` equals `d`. -/
theorem psdClampedDiag_eq_self_of_nonneg {r : ℕ} {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i) :
    psdClampedDiag d = d := by
  ext i
  exact max_eq_left (hd i)

/-- Positive semidefinite low-rank sketch approximation
`psdConsolidatedFactor U V * Matrix.diagonal (psdClampedDiag d) * (psdConsolidatedFactor U V)ᵀ`. -/
def psdSketchApprox {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin r) (Fin r) ℝ) (d : Fin r → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  psdConsolidatedFactor U V * Matrix.diagonal (psdClampedDiag d) * (psdConsolidatedFactor U V)ᵀ

/-- Definitional unfolding of `Optimization.psdSketchApprox`. -/
theorem psdSketchApprox_def {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin r) (Fin r) ℝ) (d : Fin r → ℝ) :
    psdSketchApprox U V d =
      psdConsolidatedFactor U V * Matrix.diagonal (psdClampedDiag d) *
        (psdConsolidatedFactor U V)ᵀ := by
  rfl

@[simp, grind =]
theorem psdSketchApprox_zero_left {n r : ℕ} (V : Matrix (Fin r) (Fin r) ℝ) (d : Fin r → ℝ) :
    psdSketchApprox (0 : Matrix (Fin n) (Fin r) ℝ) V d = 0 := by
  simp [psdSketchApprox_def]

@[simp, grind =]
theorem psdSketchApprox_zero_mid {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ) :
    psdSketchApprox U (0 : Matrix (Fin r) (Fin r) ℝ) d = 0 := by
  simp [psdSketchApprox_def]

@[simp, grind =]
theorem psdSketchApprox_zero_diag {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin r) (Fin r) ℝ) :
    psdSketchApprox U V 0 = 0 := by
  simp [psdSketchApprox_def]

/-- Every positive semidefinite sketch `psdSketchApprox U V d` is positive semidefinite
unconditionally. -/
@[simp]
theorem posSemidef_psdSketchApprox {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin r) (Fin r) ℝ) (d : Fin r → ℝ) :
    (psdSketchApprox U V d).PosSemidef := by
  rw [psdSketchApprox_def]
  have hdiag : (Matrix.diagonal (psdClampedDiag d)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ psdClampedDiag_nonneg d i
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same (psdConsolidatedFactor U V)

@[simp, grind =]
theorem transpose_psdSketchApprox {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin r) (Fin r) ℝ) (d : Fin r → ℝ) :
    (psdSketchApprox U V d)ᵀ = psdSketchApprox U V d := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_psdSketchApprox U V d).isHermitian.eq

/-- Every positive semidefinite sketch `psdSketchApprox U V d` is symmetric unconditionally. -/
@[simp]
theorem isSymm_psdSketchApprox {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin r) (Fin r) ℝ) (d : Fin r → ℝ) :
    (psdSketchApprox U V d).IsSymm :=
  transpose_psdSketchApprox U V d

/-- Every positive semidefinite sketch `psdSketchApprox U V d` has rank at most `r`. -/
theorem rank_psdSketchApprox_le {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin r) (Fin r) ℝ) (d : Fin r → ℝ) :
    (psdSketchApprox U V d).rank ≤ r := by
  rw [psdSketchApprox_def, Matrix.mul_assoc]
  exact (Matrix.rank_mul_le_left (psdConsolidatedFactor U V) _).trans
    (psdConsolidatedFactor U V).rank_le_width

/-- **Orthogonal spectral decomposition of real symmetric matrices.** Every symmetric matrix
`S : Matrix (Fin r) (Fin r) ℝ` admits an orthogonal matrix `V` (`Vᵀ * V = 1` and `V * Vᵀ = 1`) and
real eigenvalues `d : Fin r → ℝ` such that `S = V * Matrix.diagonal d * Vᵀ`. -/
theorem exists_symm_eigendecomp {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.IsSymm) :
    ∃ (V : Matrix (Fin r) (Fin r) ℝ) (d : Fin r → ℝ),
      Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧ S = V * Matrix.diagonal d * Vᵀ := by
  have hH : S.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  let u := hH.eigenvectorUnitary
  refine ⟨(u : Matrix (Fin r) (Fin r) ℝ), hH.eigenvalues, ?_, ?_, ?_⟩
  · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self u
  · simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self u
  · have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    simpa only [u, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.id_comp] using hspec

private lemma consolidated_mul_diagonal_mul_transpose {n r : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} {S V : Matrix (Fin r) (Fin r) ℝ} {d : Fin r → ℝ}
    (hS : S = V * Matrix.diagonal d * Vᵀ) :
    U * S * Uᵀ =
      psdConsolidatedFactor U V * Matrix.diagonal d * (psdConsolidatedFactor U V)ᵀ := by
  rw [hS, psdConsolidatedFactor_def, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- **Exact preservation on positive semidefinite inputs.** If `U` and `V` have orthonormal columns,
`S = V * Matrix.diagonal d * Vᵀ`, and `U * S * Uᵀ` is already positive semidefinite, then
`psdSketchApprox U V d` equals `U * S * Uᵀ`. -/
theorem psdSketchApprox_eq_of_posSemidef {n r : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} {S V : Matrix (Fin r) (Fin r) ℝ} {d : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hS : S = V * Matrix.diagonal d * Vᵀ)
    (hPSD : (U * S * Uᵀ).PosSemidef) :
    psdSketchApprox U V d = U * S * Uᵀ := by
  set W := psdConsolidatedFactor U V
  have hW : Wᵀ * W = 1 := transpose_psdConsolidatedFactor_mul_self hU hV
  have hUS : U * S * Uᵀ = W * Matrix.diagonal d * Wᵀ :=
    consolidated_mul_diagonal_mul_transpose hS
  have hdiagPSD : (Matrix.diagonal d).PosSemidef := by
    have hconj : (Wᵀ * (W * Matrix.diagonal d * Wᵀ) * W).PosSemidef := by
      rw [← hUS]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hPSD.conjTranspose_mul_mul_same W
    have hsimp : Wᵀ * (W * Matrix.diagonal d * Wᵀ) * W = Matrix.diagonal d := by
      calc Wᵀ * (W * Matrix.diagonal d * Wᵀ) * W
          = (Wᵀ * W) * Matrix.diagonal d * (Wᵀ * W) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal d := by rw [hW, Matrix.one_mul, Matrix.mul_one]
    rwa [hsimp] at hconj
  have hd : ∀ i, 0 ≤ d i := Matrix.posSemidef_diagonal_iff.mp hdiagPSD
  rw [psdSketchApprox_def, psdClampedDiag_eq_self_of_nonneg hd, hUS]

/-- Negative-part diagonal `i ↦ max (-d i) 0` used in the Jordan decomposition of `U * S * Uᵀ`. -/
private def psdNegDiag {r : ℕ} (d : Fin r → ℝ) : Fin r → ℝ :=
  fun i ↦ max (-d i) 0

private lemma psdClampedDiag_sub_psdNegDiag {r : ℕ} (d : Fin r → ℝ) :
    psdClampedDiag d - psdNegDiag d = d := by
  ext i
  simp only [Pi.sub_apply, psdClampedDiag_apply, psdNegDiag]
  rcases le_total 0 (d i) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

private lemma psdClampedDiag_mul_psdNegDiag {r : ℕ} (d : Fin r → ℝ) (i : Fin r) :
    psdClampedDiag d i * psdNegDiag d i = 0 := by
  simp only [psdClampedDiag_apply, psdNegDiag]
  rcases le_total 0 (d i) with h | h
  · rw [max_eq_right (neg_nonpos.mpr h), mul_zero]
  · rw [max_eq_right h, zero_mul]

/-- Key Frobenius squared-distance decomposition underlying Higham's nearest positive semidefinite
matrix theorem on factored symmetric sketches `U * S * Uᵀ`. -/
private lemma frobenius_norm_sub_psdSketchApprox_decomp {n r : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} {S V : Matrix (Fin r) (Fin r) ℝ} {d : Fin r → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hS : S = V * Matrix.diagonal d * Vᵀ)
    (hM : M.PosSemidef) :
    ∃ c : ℝ, 0 ≤ c ∧
      ‖U * S * Uᵀ - M‖ ^ 2 =
        ‖M - psdSketchApprox U V d‖ ^ 2 + c + ‖U * S * Uᵀ - psdSketchApprox U V d‖ ^ 2 := by
  set W := psdConsolidatedFactor U V
  set A_pos := psdSketchApprox U V d
  set A_neg := W * Matrix.diagonal (psdNegDiag d) * Wᵀ
  have hW : Wᵀ * W = 1 := transpose_psdConsolidatedFactor_mul_self hU hV
  have hJordan : U * S * Uᵀ = A_pos - A_neg := by
    rw [consolidated_mul_diagonal_mul_transpose hS, ← psdClampedDiag_sub_psdNegDiag d,
      Pi.sub_def, ← Matrix.diagonal_sub, Matrix.mul_sub, Matrix.sub_mul]
    rfl
  have horth : ⟪A_pos, A_neg⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, transpose_psdSketchApprox]
    have hprod : A_pos * A_neg = 0 := by
      have hdiag0 : Matrix.diagonal (psdClampedDiag d) * Matrix.diagonal (psdNegDiag d) = 0 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          rw [Matrix.diagonal_apply_eq, Matrix.zero_apply]
          exact psdClampedDiag_mul_psdNegDiag d i
        · simp [Matrix.diagonal_apply_ne _ hij]
      calc A_pos * A_neg
          = W * (Matrix.diagonal (psdClampedDiag d) * (Wᵀ * W) *
              Matrix.diagonal (psdNegDiag d)) * Wᵀ := by
              simp only [A_pos, A_neg, psdSketchApprox_def, W, Matrix.mul_assoc]
        _ = W * (Matrix.diagonal (psdClampedDiag d) * Matrix.diagonal (psdNegDiag d)) * Wᵀ := by
              rw [hW, Matrix.mul_one]
        _ = 0 := by rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul]
    rw [hprod, Matrix.trace_zero]
  have hMA_nonneg : 0 ≤ ⟪M, A_neg⟫_ℝ := by
    have hMW : (Wᵀ * M * W).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hM.conjTranspose_mul_mul_same W
    have hM_symm : Mᵀ = M := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hM_symm]
    have htr : (M * A_neg).trace = ∑ i : Fin r, (Wᵀ * M * W) i i * psdNegDiag d i := by
      calc (M * A_neg).trace
          = ((M * W * Matrix.diagonal (psdNegDiag d)) * Wᵀ).trace := by
              simp only [A_neg, Matrix.mul_assoc]
        _ = (Wᵀ * (M * W * Matrix.diagonal (psdNegDiag d))).trace :=
              Matrix.trace_mul_comm _ Wᵀ
        _ = ((Wᵀ * M * W) * Matrix.diagonal (psdNegDiag d)).trace := by
              simp only [Matrix.mul_assoc]
        _ = ∑ i : Fin r, (Wᵀ * M * W) i i * psdNegDiag d i := by
              simp [Matrix.trace, Matrix.mul_diagonal]
    rw [htr]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg hMW.diag_nonneg (le_max_right (-d i) 0)
  refine ⟨2 * ⟪M - A_pos, A_neg⟫_ℝ, ?_, ?_⟩
  · rw [inner_sub_left, horth, sub_zero]
    linarith
  · have hdiffM : U * S * Uᵀ - M = -((M - A_pos) + A_neg) := by
      rw [hJordan]
      abel
    have hdiffA : U * S * Uᵀ - A_pos = -A_neg := by
      rw [hJordan]
      abel
    rw [hdiffM, hdiffA, norm_neg, norm_neg, norm_add_sq_real]

/-- **Higham nearest positive semidefinite optimality in Frobenius norm.** When `U` and `V` have
orthonormal columns and `S = V * Matrix.diagonal d * Vᵀ`, the positive semidefinite sketch
`psdSketchApprox U V d` minimizes the Frobenius distance `‖U * S * Uᵀ - M‖` over **all** positive
semidefinite matrices `M : Matrix (Fin n) (Fin n) ℝ` (not merely rank-`r` matrices). -/
theorem frobenius_norm_sub_psdSketchApprox_le {n r : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} {S V : Matrix (Fin r) (Fin r) ℝ} {d : Fin r → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hS : S = V * Matrix.diagonal d * Vᵀ)
    (hM : M.PosSemidef) :
    ‖U * S * Uᵀ - psdSketchApprox U V d‖ ≤ ‖U * S * Uᵀ - M‖ := by
  obtain ⟨c, hc, hdecomp⟩ := frobenius_norm_sub_psdSketchApprox_decomp hU hV hS hM
  have hsq : ‖U * S * Uᵀ - psdSketchApprox U V d‖ ^ 2 ≤ ‖U * S * Uᵀ - M‖ ^ 2 := by
    have hnn : 0 ≤ ‖M - psdSketchApprox U V d‖ ^ 2 := sq_nonneg _
    linarith
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- **Strict uniqueness of the nearest positive semidefinite matrix in Frobenius norm.** Under
`Uᵀ * U = 1`, `Vᵀ * V = 1`, and `S = V * Matrix.diagonal d * Vᵀ`, a positive semidefinite matrix
`M` attains the minimal Frobenius distance to `U * S * Uᵀ` if and only if
`M = psdSketchApprox U V d`. -/
theorem frobenius_norm_sub_psdSketchApprox_eq_iff {n r : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} {S V : Matrix (Fin r) (Fin r) ℝ} {d : Fin r → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hS : S = V * Matrix.diagonal d * Vᵀ)
    (hM : M.PosSemidef) :
    ‖U * S * Uᵀ - M‖ = ‖U * S * Uᵀ - psdSketchApprox U V d‖ ↔ M = psdSketchApprox U V d := by
  refine ⟨fun heq ↦ ?_, fun hEq ↦ by rw [hEq]⟩
  obtain ⟨c, hc, hdecomp⟩ := frobenius_norm_sub_psdSketchApprox_decomp hU hV hS hM
  have heq_sq : ‖U * S * Uᵀ - M‖ ^ 2 = ‖U * S * Uᵀ - psdSketchApprox U V d‖ ^ 2 :=
    congrArg (· ^ 2) heq
  have hnn : 0 ≤ ‖M - psdSketchApprox U V d‖ ^ 2 := sq_nonneg _
  have hzero_sq : ‖M - psdSketchApprox U V d‖ ^ 2 = 0 := by linarith
  have hzero : ‖M - psdSketchApprox U V d‖ = 0 := sq_eq_zero_iff.mp hzero_sq
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Strict Frobenius optimality of `psdSketchApprox U V d` against every distinct positive
semidefinite competitor `M ≠ psdSketchApprox U V d`. -/
theorem frobenius_norm_sub_psdSketchApprox_lt {n r : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} {S V : Matrix (Fin r) (Fin r) ℝ} {d : Fin r → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hS : S = V * Matrix.diagonal d * Vᵀ)
    (hM : M.PosSemidef) (hne : M ≠ psdSketchApprox U V d) :
    ‖U * S * Uᵀ - psdSketchApprox U V d‖ < ‖U * S * Uᵀ - M‖ :=
  lt_of_le_of_ne (frobenius_norm_sub_psdSketchApprox_le hU hV hS hM) fun h ↦
    hne ((frobenius_norm_sub_psdSketchApprox_eq_iff hU hV hS hM).mp h.symm)

/-- Concrete non-degenerate `3 × 3` rank-`2` witness (`n = 3`, `r = 2`) with a non-diagonal
symmetric core `S` having one strictly positive eigenvalue and one strictly negative eigenvalue,
verifying indefiniteness of `U * S * Uᵀ`, nontrivial positive semidefiniteness of
`psdSketchApprox U V d`, and strict Frobenius error reduction over `0`. -/
theorem exists_psdSketchApprox_indefinite_witness_fin_three :
    ∃ (U : Matrix (Fin 3) (Fin 2) ℝ) (S V : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
      Uᵀ * U = 1 ∧ S.IsSymm ∧ Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
        S = V * Matrix.diagonal d * Vᵀ ∧
        0 < d 0 ∧ d 1 < 0 ∧
        ¬ (U * S * Uᵀ).PosSemidef ∧
        (psdSketchApprox U V d).PosSemidef ∧
        psdSketchApprox U V d ≠ 0 ∧
        ‖U * S * Uᵀ - psdSketchApprox U V d‖ < ‖U * S * Uᵀ‖ := by
  let U : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 5 : ℝ), -4 / 5], ![4 / 5, 3 / 5]]
  let d : Fin 2 → ℝ := ![5, -5]
  let S : Matrix (Fin 2) (Fin 2) ℝ := V * Matrix.diagonal d * Vᵀ
  have hU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three]
  have hV₁ : Vᵀ * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hV₂ : V * Vᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hS_symm : S.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, ← Matrix.mul_assoc]
  have hnotPSD : ¬ (U * S * Uᵀ).PosSemidef := by
    intro hPSD
    have h00 := hPSD.diag_nonneg (i := 0)
    have hval : (U * S * Uᵀ) 0 0 = -(7 / 5 : ℝ) := by
      simp [U, S, V, d, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      norm_num
    linarith
  have hne0 : psdSketchApprox U V d ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h0
    have hval : psdSketchApprox U V d 0 0 = (9 / 5 : ℝ) := by
      simp [psdSketchApprox_def, psdConsolidatedFactor_def, U, V, d, Matrix.mul_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      norm_num
    rw [hval] at h00
    norm_num at h00
  have hlt : ‖U * S * Uᵀ - psdSketchApprox U V d‖ < ‖U * S * Uᵀ‖ := by
    simpa only [sub_zero] using
      frobenius_norm_sub_psdSketchApprox_lt hU hV₁ (rfl : S = V * Matrix.diagonal d * Vᵀ)
        Matrix.PosSemidef.zero hne0.symm
  exact ⟨U, S, V, d, hU, hS_symm, hV₁, hV₂, rfl, by simp [d], by simp [d], hnotPSD,
    posSemidef_psdSketchApprox U V d, hne0, hlt⟩

end PsdSketch

end Papers.arxiv_2409_10669
