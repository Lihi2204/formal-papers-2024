module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julianne Chung, Scot M. Miller, Malena
   Sabate Landman, Arvind K. Saibaba, "Efficient hyperparameter estimation in Bayesian inverse
   problems using sample average approximation", arXiv:2412.02773,
   https://arxiv.org/abs/2412.02773v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2412_02773.Lanczos
public import Papers.arxiv_2412_02773.MarginalPosterior
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Parametric Low-Rank Preconditioner and Lanczos-Reused Gradient Estimator

Formalization of Sections 3.3–3.4 and Algorithms 2–3 of Chung–Miller–Sabaté Landman–Saibaba
(`arXiv:2412.02773`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Parametric low-rank preconditioner (Section 3.3, Algorithm 2)**: low-rank marginal
   covariance approximation `approxMarginalCov`, core matrix `precondCoreMatrix` via canonical
   `CFC.sqrt` and `(CFC.sqrt _)⁻¹`, thin/compact SVD Woodbury factorization, both the repaired
   SPD diagonal `precondDiagPos` / `precondMatrixPos` and the literal paper diagonal
   `precondDiagPaper` / `precondMatrixPaper`, exact preconditioning identities, log-determinant
   formulas, and odd-rank negative-determinant theorems and counterexamples.
2. **Gradient trace estimator and Lanczos basis reuse (Section 3.4, Algorithm 3)**: repaired
   symmetric inverse square-root factorization `inv_eq_precond_invSqrt_factorization`, cyclic
   trace identity `trace_inv_mul_eq_precond_symm`, exact and Lanczos-approximated probing vectors
   `zetaExact` and `zetaLanczos`, isotropic unbiasedness `integral_zetaExact_quadForm_eq_trace`,
   repaired Algorithm 3 estimator `saaGradEstimator` and unbiasedness
   `integral_saaGradEstimator_eq`, and uniform polynomial error bounds for `zetaLanczos` and its
   quadratic form.
3. **Genuine-carrier erratum counterexamples**: `Fin 2` SPD counterexamples refuting the literal
   `G⁻ᵀ`/`G⁻¹` inverse factorization, trace identity, and Rademacher unbiasedness in Section 3.4,
   and refuting the missing factor of `2` in Algorithm 3's gradient formula.
-/

public section

namespace Papers.arxiv_2412_02773

open MeasureTheory ProbabilityTheory Polynomial
open scoped Matrix InnerProductSpace MatrixOrder

section Helpers

private lemma transpose_inv_cfc_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ) :
    (CFC.sqrt R)⁻¹ᵀ = (CFC.sqrt R)⁻¹ := by
  have hpsd : (CFC.sqrt R).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)
  have hT : (CFC.sqrt R)ᵀ = CFC.sqrt R := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hpsd.isHermitian.eq
  rw [Matrix.transpose_nonsing_inv, hT]

private lemma det_inv_cfc_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    (CFC.sqrt R)⁻¹.det = R.det ^ (-(1 / 2 : ℝ)) := by
  have hsq : (CFC.sqrt R).det ^ 2 = R.det := by
    rw [sq, ← Matrix.det_mul, CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg]
  have hpos : 0 < (CFC.sqrt R).det := hR.posDef_cfc_sqrt.det_pos
  have hdet : (CFC.sqrt R).det = Real.sqrt R.det := by
    rw [← hsq, Real.sqrt_sq hpos.le]
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hdet,
    Real.rpow_neg hR.det_pos.le, Real.sqrt_eq_rpow]

private lemma posDef_inv_cfc_sqrt_eq_cfc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ = cfc (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) A := by
  refine Matrix.inv_eq_right_inv ?_
  rw [CFC.sqrt_eq_real_sqrt A hA.posSemidef.nonneg,
    cfcₙ_eq_cfc (hf := Real.continuous_sqrt.continuousOn) (hf0 := Real.sqrt_zero),
    ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _)]
  have h1 : cfc (fun x : ℝ ↦ Real.sqrt x * x ^ (-(1 / 2 : ℝ))) A =
      cfc (fun _ : ℝ ↦ (1 : ℝ)) A := by
    refine cfc_congr fun x hx ↦ ?_
    have hx_pos : 0 < x := by
      rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hA.eigenvalues_pos i
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
  rw [h1, cfc_const_one ℝ A hA.isHermitian.isSelfAdjoint]

end Helpers

/-! ### 1. Parametric Low-Rank Preconditioner (Section 3.3, Algorithm 2) -/

section Preconditioner

/-- Low-rank-approximated marginal covariance `Ψ̂ = (A * U) * M * (A * U)ᵀ + R` (`arXiv.tex:215`).
-/
def approxMarginalCov {m n r₀ : Type*} [Fintype n] [Fintype r₀]
    (A : Matrix m n ℝ) (U : Matrix n r₀ ℝ) (M : Matrix r₀ r₀ ℝ) (R : Matrix m m ℝ) :
    Matrix m m ℝ :=
  (A * U) * M * (A * U)ᵀ + R

/-- Unapplied definition of `approxMarginalCov`. -/
theorem approxMarginalCov_def {m n r₀ : Type*} [Fintype n] [Fintype r₀]
    (A : Matrix m n ℝ) (U : Matrix n r₀ ℝ) (M : Matrix r₀ r₀ ℝ) :
    approxMarginalCov A U M = fun R ↦ (A * U) * M * (A * U)ᵀ + R := by rfl

/-- Applied unfolding of `approxMarginalCov`. -/
@[simp, grind =]
theorem approxMarginalCov_apply {m n r₀ : Type*} [Fintype n] [Fintype r₀]
    (A : Matrix m n ℝ) (U : Matrix n r₀ ℝ) (M : Matrix r₀ r₀ ℝ) (R : Matrix m m ℝ) :
    approxMarginalCov A U M R = (A * U) * M * (A * U)ᵀ + R := by rfl

/-- Equivalence between `approxMarginalCov A U M R` and `marginalCovariance A (U * M * Uᵀ) R`
under the low-rank prior approximation `Q ≈ U M Uᵀ` (`arXiv.tex:212, 215`). -/
theorem approxMarginalCov_eq_marginalCovariance {m n r₀ : Type*} [Fintype n] [Fintype r₀]
    (A : Matrix m n ℝ) (U : Matrix n r₀ ℝ) (M : Matrix r₀ r₀ ℝ) (R : Matrix m m ℝ) :
    approxMarginalCov A U M R = marginalCovariance A (U * M * Uᵀ) R := by
  rw [approxMarginalCov_apply, marginalCovariance_apply, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Symmetry (`IsHermitian`) of `approxMarginalCov` when `M` and `R` are symmetric. -/
theorem isHermitian_approxMarginalCov {m n r₀ : Type*} [Fintype n] [Fintype r₀]
    (A : Matrix m n ℝ) (U : Matrix n r₀ ℝ) {M : Matrix r₀ r₀ ℝ} {R : Matrix m m ℝ}
    (hM : M.IsHermitian) (hR : R.IsHermitian) :
    (approxMarginalCov A U M R).IsHermitian := by
  simpa only [approxMarginalCov_apply, marginalCovariance_apply] using
    marginalCovariance_isHermitian (A := A * U) hM hR

/-- Positive definiteness of `approxMarginalCov A U M R` when `M` is positive semidefinite and `R`
is positive definite (`arXiv.tex:214-215`). -/
theorem posDef_approxMarginalCov {m n r₀ : Type*} [Finite m] [Fintype n] [Fintype r₀]
    (A : Matrix m n ℝ) (U : Matrix n r₀ ℝ) {M : Matrix r₀ r₀ ℝ} {R : Matrix m m ℝ}
    (hM : M.PosSemidef) (hR : R.PosDef) :
    (approxMarginalCov A U M R).PosDef := by
  simpa only [approxMarginalCov_apply, marginalCovariance_apply] using
    posDef_marginalCovariance (A := A * U) hM hR

/-- Preconditioned low-rank core matrix `K = R^{-1/2} (A U) M^{1/2}` (`arXiv.tex:219-220`,
Algorithm 2 line 7). -/
noncomputable def precondCoreMatrix {m n r₀ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype r₀] [DecidableEq r₀]
    (A : Matrix m n ℝ) (U : Matrix n r₀ ℝ) (M : Matrix r₀ r₀ ℝ) (R : Matrix m m ℝ) :
    Matrix m r₀ ℝ :=
  (CFC.sqrt R)⁻¹ * (A * U) * CFC.sqrt M

/-- Definitional expansion of `precondCoreMatrix`. -/
theorem precondCoreMatrix_def {m n r₀ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype r₀] [DecidableEq r₀]
    (A : Matrix m n ℝ) (U : Matrix n r₀ ℝ) (M : Matrix r₀ r₀ ℝ) (R : Matrix m m ℝ) :
    precondCoreMatrix A U M R = (CFC.sqrt R)⁻¹ * (A * U) * CFC.sqrt M := by rfl

/-- Canonical ordered thin SVD `W Σ Zᵀ` of `precondCoreMatrix A U M R` (Algorithm 2 line 7). -/
noncomputable def precondThinSVD {m r₀ : ℕ} {n : Type*} [Fintype n]
    (A : Matrix (Fin m) n ℝ) (U : Matrix n (Fin r₀) ℝ)
    (M : Matrix (Fin r₀) (Fin r₀) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.CompactSVD m r₀ (min m r₀) :=
  Matrix.canonicalThinSVD (precondCoreMatrix A U M R)

/-- Definitional expansion of `precondThinSVD`. -/
theorem precondThinSVD_def {m r₀ : ℕ} {n : Type*} [Fintype n]
    (A : Matrix (Fin m) n ℝ) (U : Matrix n (Fin r₀) ℝ)
    (M : Matrix (Fin r₀) (Fin r₀) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    precondThinSVD A U M R = Matrix.canonicalThinSVD (precondCoreMatrix A U M R) := by rfl

/-- `precondThinSVD A U M R` is an ordered thin SVD (hence a compact SVD) of
`precondCoreMatrix A U M R`. -/
theorem isOrderedThinSVD_precondThinSVD {m r₀ : ℕ} {n : Type*} [Fintype n]
    (A : Matrix (Fin m) n ℝ) (U : Matrix n (Fin r₀) ℝ)
    (M : Matrix (Fin r₀) (Fin r₀) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    (precondThinSVD A U M R).IsOrderedThinSVD (precondCoreMatrix A U M R) :=
  Matrix.isOrderedThinSVD_canonicalThinSVD _

/-- Exact SVD whitening factorization of `approxMarginalCov`: for any compact/thin SVD `S` of
`precondCoreMatrix A U M R`, `Ψ̂ = R^{1/2} (W Σ² Wᵀ + I) R^{1/2}` (`arXiv.tex:220-221`). -/
theorem approxMarginalCov_eq_cfc_sqrt_mul_svd {m r₀ k : ℕ} {n : Type*} [Fintype n]
    (A : Matrix (Fin m) n ℝ) (U : Matrix n (Fin r₀) ℝ)
    {M : Matrix (Fin r₀) (Fin r₀) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {S : Matrix.CompactSVD m r₀ k} (hM : M.PosSemidef) (hR : R.PosDef)
    (hS : S.IsCompactSVD (precondCoreMatrix A U M R)) :
    approxMarginalCov A U M R =
      CFC.sqrt R * (S.U * Matrix.diagonal (fun i ↦ S.s i ^ 2) * S.Uᵀ + 1) * CFC.sqrt R := by
  obtain ⟨_, hV, _, hK_eq⟩ := (Matrix.CompactSVD.isCompactSVD_iff S _).mp hS
  have hKKT_svd : precondCoreMatrix A U M R * (precondCoreMatrix A U M R)ᵀ =
      S.U * Matrix.diagonal (fun i ↦ S.s i ^ 2) * S.Uᵀ := by
    rw [hK_eq, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
    calc S.U * Matrix.diagonal S.s * S.Vᵀ * (S.V * (Matrix.diagonal S.s * S.Uᵀ))
        = S.U * (Matrix.diagonal S.s * ((S.Vᵀ * S.V) * Matrix.diagonal S.s)) * S.Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = S.U * Matrix.diagonal (fun i ↦ S.s i ^ 2) * S.Uᵀ := by
            rw [hV, Matrix.one_mul, Matrix.diagonal_mul_diagonal]; simp only [sq]
  have hKKT_core : precondCoreMatrix A U M R * (precondCoreMatrix A U M R)ᵀ =
      (CFC.sqrt R)⁻¹ * ((A * U) * M * (A * U)ᵀ) * (CFC.sqrt R)⁻¹ := by
    have hMT : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
      have hpsd : (CFC.sqrt M).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hpsd.isHermitian.eq
    rw [precondCoreMatrix_def, Matrix.transpose_mul,
      Matrix.transpose_mul (CFC.sqrt R)⁻¹ (A * U), hMT, transpose_inv_cfc_sqrt R]
    calc (CFC.sqrt R)⁻¹ * (A * U) * CFC.sqrt M * (CFC.sqrt M * ((A * U)ᵀ * (CFC.sqrt R)⁻¹))
        = (CFC.sqrt R)⁻¹ * ((A * U) * (CFC.sqrt M * CFC.sqrt M) * (A * U)ᵀ) *
            (CFC.sqrt R)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt R)⁻¹ * ((A * U) * M * (A * U)ᵀ) * (CFC.sqrt R)⁻¹ := by
            rw [CFC.sqrt_mul_sqrt_self M hM.nonneg]
  rw [← hKKT_svd, hKKT_core, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg, approxMarginalCov_apply]
  congr 1
  calc (A * U) * M * (A * U)ᵀ
      = (CFC.sqrt R * (CFC.sqrt R)⁻¹) * ((A * U) * M * (A * U)ᵀ) *
          ((CFC.sqrt R)⁻¹ * CFC.sqrt R) := by
          rw [hR.cfc_sqrt_mul_inv_cfc_sqrt, hR.inv_cfc_sqrt_mul_cfc_sqrt,
            Matrix.one_mul, Matrix.mul_one]
    _ = CFC.sqrt R * ((CFC.sqrt R)⁻¹ * ((A * U) * M * (A * U)ᵀ) * (CFC.sqrt R)⁻¹) *
          CFC.sqrt R := by simp only [Matrix.mul_assoc]

/-- Repaired SPD preconditioner diagonal `D_- = diag(1 - (1 + s_i^2)^{-1/2})`, ensuring
`I - D_- = (I + Σ²)^{-1/2}` is strictly positive definite (`arXiv.tex:222, 239` repaired). -/
noncomputable def precondDiagPos {k : ℕ} (s : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i ↦ 1 - (1 + s i ^ 2) ^ (-(1 / 2 : ℝ))

/-- Definitional expansion of `precondDiagPos`. -/
theorem precondDiagPos_def {k : ℕ} (s : Fin k → ℝ) :
    precondDiagPos s = Matrix.diagonal fun i ↦ 1 - (1 + s i ^ 2) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Repaired low-rank preconditioner `G = (I - W D_- Wᵀ) R^{-1/2}` (`arXiv.tex:222` repaired). -/
noncomputable def precondMatrixPos {m k : ℕ}
    (R : Matrix (Fin m) (Fin m) ℝ) (W : Matrix (Fin m) (Fin k) ℝ) (s : Fin k → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 - W * precondDiagPos s * Wᵀ) * (CFC.sqrt R)⁻¹

/-- Definitional expansion of `precondMatrixPos`. -/
theorem precondMatrixPos_def {m k : ℕ}
    (R : Matrix (Fin m) (Fin m) ℝ) (W : Matrix (Fin m) (Fin k) ℝ) (s : Fin k → ℝ) :
    precondMatrixPos R W s = (1 - W * precondDiagPos s * Wᵀ) * (CFC.sqrt R)⁻¹ := by rfl

/-- Transpose formula `Gᵀ = R^{-1/2} (I - W D_- Wᵀ)` matching `arXiv.tex:222`. -/
theorem transpose_precondMatrixPos {m k : ℕ} (R : Matrix (Fin m) (Fin m) ℝ)
    (W : Matrix (Fin m) (Fin k) ℝ) (s : Fin k → ℝ) :
    (precondMatrixPos R W s)ᵀ = (CFC.sqrt R)⁻¹ * (1 - W * precondDiagPos s * Wᵀ) := by
  rw [precondMatrixPos_def, precondDiagPos_def]
  simp [Matrix.transpose_mul, Matrix.transpose_sub, transpose_inv_cfc_sqrt R, Matrix.mul_assoc]

/-- Literal paper preconditioner diagonal `D_+ = diag(1 + (1 + s_i^2)^{-1/2})` (`arXiv.tex:222`,
Algorithm 2 line 8). -/
noncomputable def precondDiagPaper {k : ℕ} (s : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i ↦ 1 + (1 + s i ^ 2) ^ (-(1 / 2 : ℝ))

/-- Definitional expansion of `precondDiagPaper`. -/
theorem precondDiagPaper_def {k : ℕ} (s : Fin k → ℝ) :
    precondDiagPaper s = Matrix.diagonal fun i ↦ 1 + (1 + s i ^ 2) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Literal paper low-rank preconditioner `G = (I - W D_+ Wᵀ) R^{-1/2}` (`arXiv.tex:222`). -/
noncomputable def precondMatrixPaper {m k : ℕ}
    (R : Matrix (Fin m) (Fin m) ℝ) (W : Matrix (Fin m) (Fin k) ℝ) (s : Fin k → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 - W * precondDiagPaper s * Wᵀ) * (CFC.sqrt R)⁻¹

/-- Definitional expansion of `precondMatrixPaper`. -/
theorem precondMatrixPaper_def {m k : ℕ}
    (R : Matrix (Fin m) (Fin m) ℝ) (W : Matrix (Fin m) (Fin k) ℝ) (s : Fin k → ℝ) :
    precondMatrixPaper R W s = (1 - W * precondDiagPaper s * Wᵀ) * (CFC.sqrt R)⁻¹ := by rfl

/-- Transpose formula `Gᵀ = R^{-1/2} (I - W D_+ Wᵀ)` matching `arXiv.tex:222`. -/
theorem transpose_precondMatrixPaper {m k : ℕ} (R : Matrix (Fin m) (Fin m) ℝ)
    (W : Matrix (Fin m) (Fin k) ℝ) (s : Fin k → ℝ) :
    (precondMatrixPaper R W s)ᵀ = (CFC.sqrt R)⁻¹ * (1 - W * precondDiagPaper s * Wᵀ) := by
  rw [precondMatrixPaper_def, precondDiagPaper_def]
  simp [Matrix.transpose_mul, Matrix.transpose_sub, transpose_inv_cfc_sqrt R, Matrix.mul_assoc]

private lemma one_sub_diagonal_eq {k : ℕ} (d : Fin k → ℝ) :
    (1 : Matrix (Fin k) (Fin k) ℝ) - Matrix.diagonal d = Matrix.diagonal fun i ↦ 1 - d i := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma one_add_orthonormal_diag_mul {m k : ℕ} {W : Matrix (Fin m) (Fin k) ℝ}
    (hW : Wᵀ * W = 1) (u v : Fin k → ℝ) :
    (1 + W * Matrix.diagonal u * Wᵀ) * (1 + W * Matrix.diagonal v * Wᵀ) =
      1 + W * Matrix.diagonal (fun i ↦ u i + v i + u i * v i) * Wᵀ := by
  have hquad : (W * Matrix.diagonal u * Wᵀ) * (W * Matrix.diagonal v * Wᵀ) =
      W * Matrix.diagonal (fun i ↦ u i * v i) * Wᵀ := by
    calc (W * Matrix.diagonal u * Wᵀ) * (W * Matrix.diagonal v * Wᵀ)
        = W * (Matrix.diagonal u * ((Wᵀ * W) * Matrix.diagonal v)) * Wᵀ := by
            simp only [Matrix.mul_assoc]
      _ = W * Matrix.diagonal (fun i ↦ u i * v i) * Wᵀ := by
            rw [hW, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
  have hrhs : W * Matrix.diagonal (fun i ↦ u i + v i + u i * v i) * Wᵀ =
      W * Matrix.diagonal u * Wᵀ + W * Matrix.diagonal v * Wᵀ +
        W * Matrix.diagonal (fun i ↦ u i * v i) * Wᵀ := by
    have hd : Matrix.diagonal (fun i ↦ u i + v i + u i * v i) =
        Matrix.diagonal u + Matrix.diagonal v + Matrix.diagonal (fun i ↦ u i * v i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hquad, hrhs]
  abel

private lemma woodbury_factor_sq_mul_eq_one {m k : ℕ} {W : Matrix (Fin m) (Fin k) ℝ}
    (hW : Wᵀ * W = 1) (s d : Fin k → ℝ) (hd : ∀ i, (1 - d i) ^ 2 = (1 + s i ^ 2)⁻¹) :
    ((1 - W * Matrix.diagonal d * Wᵀ) * (1 - W * Matrix.diagonal d * Wᵀ)) *
        (W * Matrix.diagonal (fun i ↦ s i ^ 2) * Wᵀ + 1) = 1 ∧
      (1 - W * Matrix.diagonal d * Wᵀ) * (W * Matrix.diagonal (fun i ↦ s i ^ 2) * Wᵀ + 1) *
        (1 - W * Matrix.diagonal d * Wᵀ) = 1 := by
  have hsub : 1 - W * Matrix.diagonal d * Wᵀ =
      1 + W * Matrix.diagonal (fun i ↦ -d i) * Wᵀ := by
    have hneg : Matrix.diagonal (fun i ↦ -d i) = -Matrix.diagonal d := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hneg, Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg]
  have hB : W * Matrix.diagonal (fun i ↦ s i ^ 2) * Wᵀ + 1 =
      1 + W * Matrix.diagonal (fun i ↦ s i ^ 2) * Wᵀ := add_comm _ _
  have hsq : (1 - W * Matrix.diagonal d * Wᵀ) * (1 - W * Matrix.diagonal d * Wᵀ) =
      1 + W * Matrix.diagonal (fun i ↦ (1 - d i) ^ 2 - 1) * Wᵀ := by
    rw [hsub, one_add_orthonormal_diag_mul hW]
    have hfun : (fun i : Fin k ↦ -d i + -d i + -d i * -d i) = fun i ↦ (1 - d i) ^ 2 - 1 := by
      ext i; ring
    rw [hfun]
  have h1 : ((1 - W * Matrix.diagonal d * Wᵀ) * (1 - W * Matrix.diagonal d * Wᵀ)) *
      (W * Matrix.diagonal (fun i ↦ s i ^ 2) * Wᵀ + 1) = 1 := by
    rw [hsq, hB, one_add_orthonormal_diag_mul hW]
    have hzero : (fun i : Fin k ↦ ((1 - d i) ^ 2 - 1) + s i ^ 2 +
        ((1 - d i) ^ 2 - 1) * s i ^ 2) = 0 := by
      ext i
      have hpos : (1 : ℝ) + s i ^ 2 ≠ 0 := by positivity
      calc ((1 - d i) ^ 2 - 1) + s i ^ 2 + ((1 - d i) ^ 2 - 1) * s i ^ 2
          = (1 - d i) ^ 2 * (1 + s i ^ 2) - 1 := by ring
        _ = (1 + s i ^ 2)⁻¹ * (1 + s i ^ 2) - 1 := by rw [hd i]
        _ = 0 := by rw [inv_mul_cancel₀ hpos, sub_self]
    rw [hzero]; simp
  have hcomm : (1 - W * Matrix.diagonal d * Wᵀ) *
      (W * Matrix.diagonal (fun i ↦ s i ^ 2) * Wᵀ + 1) =
      (W * Matrix.diagonal (fun i ↦ s i ^ 2) * Wᵀ + 1) * (1 - W * Matrix.diagonal d * Wᵀ) := by
    rw [hsub, hB, one_add_orthonormal_diag_mul hW, one_add_orthonormal_diag_mul hW]
    have hfun : (fun i : Fin k ↦ -d i + s i ^ 2 + -d i * s i ^ 2) =
        fun i ↦ s i ^ 2 + -d i + s i ^ 2 * -d i := by ext i; ring
    rw [hfun]
  exact ⟨h1, by rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, h1]⟩

private lemma one_sub_precondDiagPos_sq {k : ℕ} (s : Fin k → ℝ) (i : Fin k) :
    (1 - (1 - (1 + s i ^ 2) ^ (-(1 / 2 : ℝ)))) ^ 2 = (1 + s i ^ 2)⁻¹ := by
  rw [sub_sub_cancel, sq, ← Real.rpow_add (by positivity)]; norm_num
  exact Real.rpow_neg_one (1 + s i ^ 2)

private lemma one_sub_precondDiagPaper_sq {k : ℕ} (s : Fin k → ℝ) (i : Fin k) :
    (1 - (1 + (1 + s i ^ 2) ^ (-(1 / 2 : ℝ)))) ^ 2 = (1 + s i ^ 2)⁻¹ := by
  have hneg : 1 - (1 + (1 + s i ^ 2) ^ (-(1 / 2 : ℝ))) = -((1 + s i ^ 2) ^ (-(1 / 2 : ℝ))) := by
    ring
  rw [hneg, neg_sq, sq, ← Real.rpow_add (by positivity)]; norm_num
  exact Real.rpow_neg_one (1 + s i ^ 2)

private lemma precond_woodbury_identities {m r₀ k : ℕ} {n : Type*} [Fintype n]
    (A : Matrix (Fin m) n ℝ) (U : Matrix n (Fin r₀) ℝ)
    {M : Matrix (Fin r₀) (Fin r₀) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {S : Matrix.CompactSVD m r₀ k} (hM : M.PosSemidef) (hR : R.PosDef)
    (hS : S.IsCompactSVD (precondCoreMatrix A U M R))
    (d : Fin k → ℝ) (hd : ∀ i, (1 - d i) ^ 2 = (1 + S.s i ^ 2)⁻¹) :
    let G := (1 - S.U * Matrix.diagonal d * S.Uᵀ) * (CFC.sqrt R)⁻¹
    Gᵀ * G = (approxMarginalCov A U M R)⁻¹ ∧ G * approxMarginalCov A U M R * Gᵀ = 1 := by
  intro G
  obtain ⟨hU, _, _, _⟩ := (Matrix.CompactSVD.isCompactSVD_iff S _).mp hS
  obtain ⟨hFF_B, hF_B_F⟩ := woodbury_factor_sq_mul_eq_one hU S.s d hd
  set F : Matrix (Fin m) (Fin m) ℝ := 1 - S.U * Matrix.diagonal d * S.Uᵀ
  set B : Matrix (Fin m) (Fin m) ℝ := S.U * Matrix.diagonal (fun i ↦ S.s i ^ 2) * S.Uᵀ + 1
  have hFT : Fᵀ = F := by
    dsimp [F]; simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_assoc]
  have hGT : Gᵀ = (CFC.sqrt R)⁻¹ * F := by
    dsimp [G]; rw [Matrix.transpose_mul, transpose_inv_cfc_sqrt R, hFT]
  have hΨ := approxMarginalCov_eq_cfc_sqrt_mul_svd A U hM hR hS
  refine ⟨?_, ?_⟩
  · symm
    refine Matrix.inv_eq_left_inv ?_
    rw [hGT, hΨ]; dsimp [G]
    calc ((CFC.sqrt R)⁻¹ * F * (F * (CFC.sqrt R)⁻¹)) * (CFC.sqrt R * B * CFC.sqrt R)
        = (CFC.sqrt R)⁻¹ * (F * F * (((CFC.sqrt R)⁻¹ * CFC.sqrt R) * B)) * CFC.sqrt R := by
            simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt R)⁻¹ * ((F * F) * B) * CFC.sqrt R := by
            rw [hR.inv_cfc_sqrt_mul_cfc_sqrt, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hFF_B, Matrix.mul_one, hR.inv_cfc_sqrt_mul_cfc_sqrt]
  · rw [hGT, hΨ]; dsimp [G]
    calc (F * (CFC.sqrt R)⁻¹) * (CFC.sqrt R * B * CFC.sqrt R) * ((CFC.sqrt R)⁻¹ * F)
        = F * ((CFC.sqrt R)⁻¹ * CFC.sqrt R) * B * (CFC.sqrt R * (CFC.sqrt R)⁻¹) * F := by
            simp only [Matrix.mul_assoc]
      _ = F * B * F := by
            rw [hR.inv_cfc_sqrt_mul_cfc_sqrt, hR.cfc_sqrt_mul_inv_cfc_sqrt,
              Matrix.mul_one, Matrix.mul_one]
      _ = 1 := hF_B_F

/-- Exact Woodbury inverse factorization `(precondMatrixPos R S.U S.s)ᵀ * precondMatrixPos = Ψ̂⁻¹`
for the repaired SPD preconditioner (`arXiv.tex:221`). -/
theorem precondMatrixPos_transpose_mul_self {m r₀ k : ℕ} {n : Type*} [Fintype n]
    (A : Matrix (Fin m) n ℝ) (U : Matrix n (Fin r₀) ℝ)
    {M : Matrix (Fin r₀) (Fin r₀) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {S : Matrix.CompactSVD m r₀ k} (hM : M.PosSemidef) (hR : R.PosDef)
    (hS : S.IsCompactSVD (precondCoreMatrix A U M R)) :
    (precondMatrixPos R S.U S.s)ᵀ * precondMatrixPos R S.U S.s =
      (approxMarginalCov A U M R)⁻¹ := by
  rw [precondMatrixPos_def, precondDiagPos_def]
  exact (precond_woodbury_identities A U hM hR hS _ (one_sub_precondDiagPos_sq S.s)).1

/-- Exact preconditioning `precondMatrixPos * Ψ̂ * (precondMatrixPos)ᵀ = 1` for the repaired SPD
preconditioner (`arXiv.tex:207, 221`). -/
theorem precondMatrixPos_mul_approxMarginalCov_mul_transpose
    {m r₀ k : ℕ} {n : Type*} [Fintype n]
    (A : Matrix (Fin m) n ℝ) (U : Matrix n (Fin r₀) ℝ)
    {M : Matrix (Fin r₀) (Fin r₀) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {S : Matrix.CompactSVD m r₀ k} (hM : M.PosSemidef) (hR : R.PosDef)
    (hS : S.IsCompactSVD (precondCoreMatrix A U M R)) :
    precondMatrixPos R S.U S.s * approxMarginalCov A U M R *
        (precondMatrixPos R S.U S.s)ᵀ = 1 := by
  rw [precondMatrixPos_def, precondDiagPos_def]
  exact (precond_woodbury_identities A U hM hR hS _ (one_sub_precondDiagPos_sq S.s)).2

/-- Exact Woodbury inverse factorization
`(precondMatrixPaper R S.U S.s)ᵀ * precondMatrixPaper = Ψ̂⁻¹` for the literal paper preconditioner
(`arXiv.tex:221`). -/
theorem precondMatrixPaper_transpose_mul_self {m r₀ k : ℕ} {n : Type*} [Fintype n]
    (A : Matrix (Fin m) n ℝ) (U : Matrix n (Fin r₀) ℝ)
    {M : Matrix (Fin r₀) (Fin r₀) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {S : Matrix.CompactSVD m r₀ k} (hM : M.PosSemidef) (hR : R.PosDef)
    (hS : S.IsCompactSVD (precondCoreMatrix A U M R)) :
    (precondMatrixPaper R S.U S.s)ᵀ * precondMatrixPaper R S.U S.s =
      (approxMarginalCov A U M R)⁻¹ := by
  rw [precondMatrixPaper_def, precondDiagPaper_def]
  exact (precond_woodbury_identities A U hM hR hS _ (one_sub_precondDiagPaper_sq S.s)).1

/-- Exact preconditioning `precondMatrixPaper * Ψ̂ * (precondMatrixPaper)ᵀ = 1` for the literal
paper preconditioner (`arXiv.tex:207, 221`). -/
theorem precondMatrixPaper_mul_approxMarginalCov_mul_transpose
    {m r₀ k : ℕ} {n : Type*} [Fintype n]
    (A : Matrix (Fin m) n ℝ) (U : Matrix n (Fin r₀) ℝ)
    {M : Matrix (Fin r₀) (Fin r₀) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {S : Matrix.CompactSVD m r₀ k} (hM : M.PosSemidef) (hR : R.PosDef)
    (hS : S.IsCompactSVD (precondCoreMatrix A U M R)) :
    precondMatrixPaper R S.U S.s * approxMarginalCov A U M R *
        (precondMatrixPaper R S.U S.s)ᵀ = 1 := by
  rw [precondMatrixPaper_def, precondDiagPaper_def]
  exact (precond_woodbury_identities A U hM hR hS _ (one_sub_precondDiagPaper_sq S.s)).2

/-- Weinstein–Aronszajn determinant reduction for an orthonormal-column rank-`k` perturbation:
when `Wᵀ * W = 1`, `det(I - W diag(d) Wᵀ) = det(I - diag(d))`. -/
theorem det_one_sub_mul_diagonal_mul_transpose {m k : ℕ} {W : Matrix (Fin m) (Fin k) ℝ}
    (hW : Wᵀ * W = 1) (d : Fin k → ℝ) :
    (1 - W * Matrix.diagonal d * Wᵀ).det = (1 - Matrix.diagonal d).det := by
  rw [Matrix.det_one_sub_mul_comm (W * Matrix.diagonal d) Wᵀ, ← Matrix.mul_assoc, hW,
    Matrix.one_mul]

/-- Explicit product formula for `det(I - D_-)` (`precondDiagPos`). -/
theorem det_one_sub_precondDiagPos {k : ℕ} (s : Fin k → ℝ) :
    (1 - precondDiagPos s).det = ∏ i : Fin k, (1 + s i ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [precondDiagPos_def, one_sub_diagonal_eq, Matrix.det_diagonal]
  exact Finset.prod_congr rfl fun i _ ↦ by ring

/-- Strict positivity `0 < det(I - D_-)` for all singular-value vectors `s`. -/
theorem det_one_sub_precondDiagPos_pos {k : ℕ} (s : Fin k → ℝ) :
    0 < (1 - precondDiagPos s).det := by
  rw [det_one_sub_precondDiagPos]
  exact Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (by positivity) _

/-- Determinant formula for `precondMatrixPos` (`arXiv.tex:225`). -/
theorem det_precondMatrixPos {m r₀ k : ℕ} {n : Type*} [Fintype n]
    (A : Matrix (Fin m) n ℝ) (U : Matrix n (Fin r₀) ℝ)
    (M : Matrix (Fin r₀) (Fin r₀) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    {S : Matrix.CompactSVD m r₀ k}
    (hR : R.PosDef) (hS : S.IsCompactSVD (precondCoreMatrix A U M R)) :
    (precondMatrixPos R S.U S.s).det =
      (1 - precondDiagPos S.s).det * R.det ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨hU, _, _, _⟩ := (Matrix.CompactSVD.isCompactSVD_iff S _).mp hS
  rw [precondMatrixPos_def, Matrix.det_mul, precondDiagPos_def,
    det_one_sub_mul_diagonal_mul_transpose hU, ← precondDiagPos_def, det_inv_cfc_sqrt hR]

/-- Strict positivity `0 < det(precondMatrixPos R S.U S.s)` for positive-definite `R`. -/
theorem det_precondMatrixPos_pos {m r₀ k : ℕ} {n : Type*} [Fintype n]
    (A : Matrix (Fin m) n ℝ) (U : Matrix n (Fin r₀) ℝ)
    (M : Matrix (Fin r₀) (Fin r₀) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    {S : Matrix.CompactSVD m r₀ k}
    (hR : R.PosDef) (hS : S.IsCompactSVD (precondCoreMatrix A U M R)) :
    0 < (precondMatrixPos R S.U S.s).det := by
  rw [det_precondMatrixPos A U M hR hS]
  exact mul_pos (det_one_sub_precondDiagPos_pos S.s) (Real.rpow_pos_of_pos hR.det_pos _)

/-- Exact log-determinant identity for the repaired SPD preconditioner `precondMatrixPos`
(`arXiv.tex:225-226, 273` with strictly positive arguments inside `Real.log`). -/
theorem log_det_precondMatrixPos {m r₀ k : ℕ} {n : Type*} [Fintype n]
    (A : Matrix (Fin m) n ℝ) (U : Matrix n (Fin r₀) ℝ)
    (M : Matrix (Fin r₀) (Fin r₀) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    {S : Matrix.CompactSVD m r₀ k}
    (hR : R.PosDef) (hS : S.IsCompactSVD (precondCoreMatrix A U M R)) :
    Real.log (precondMatrixPos R S.U S.s).det =
      -(1 / 2) * Real.log R.det + Real.log (1 - precondDiagPos S.s).det := by
  rw [det_precondMatrixPos A U M hR hS,
    Real.log_mul (det_one_sub_precondDiagPos_pos S.s).ne'
      (Real.rpow_pos_of_pos hR.det_pos _).ne',
    Real.log_rpow hR.det_pos]
  ring

/-- Explicit signed product formula for `det(I - D_+)` (`precondDiagPaper`), showing the sign
factor `(-1)^k`. -/
theorem det_one_sub_precondDiagPaper {k : ℕ} (s : Fin k → ℝ) :
    (1 - precondDiagPaper s).det =
      (-1) ^ k * ∏ i : Fin k, (1 + s i ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [precondDiagPaper_def, one_sub_diagonal_eq, Matrix.det_diagonal]
  have hneg : (fun i : Fin k ↦ 1 - (1 + (1 + s i ^ 2) ^ (-(1 / 2 : ℝ)))) =
      fun i ↦ (-1 : ℝ) * (1 + s i ^ 2) ^ (-(1 / 2 : ℝ)) := by ext i; ring
  rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Determinant formula for `precondMatrixPaper`. -/
theorem det_precondMatrixPaper {m r₀ k : ℕ} {n : Type*} [Fintype n]
    (A : Matrix (Fin m) n ℝ) (U : Matrix n (Fin r₀) ℝ)
    (M : Matrix (Fin r₀) (Fin r₀) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    {S : Matrix.CompactSVD m r₀ k}
    (hR : R.PosDef) (hS : S.IsCompactSVD (precondCoreMatrix A U M R)) :
    (precondMatrixPaper R S.U S.s).det =
      (1 - precondDiagPaper S.s).det * R.det ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨hU, _, _, _⟩ := (Matrix.CompactSVD.isCompactSVD_iff S _).mp hS
  rw [precondMatrixPaper_def, Matrix.det_mul, precondDiagPaper_def,
    det_one_sub_mul_diagonal_mul_transpose hU, ← precondDiagPaper_def, det_inv_cfc_sqrt hR]

/-- Nonvanishing of `det(I - D_+)`. -/
theorem det_one_sub_precondDiagPaper_ne_zero {k : ℕ} (s : Fin k → ℝ) :
    (1 - precondDiagPaper s).det ≠ 0 := by
  rw [det_one_sub_precondDiagPaper]
  exact mul_ne_zero (pow_ne_zero k (by norm_num))
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (by positivity) _).ne'

/-- Absolute-value log-determinant identity for `precondMatrixPaper`, valid for both even and odd
SVD rank `k` (`arXiv.tex:152, 225-226` repaired with absolute values). -/
theorem log_abs_det_precondMatrixPaper {m r₀ k : ℕ} {n : Type*} [Fintype n]
    (A : Matrix (Fin m) n ℝ) (U : Matrix n (Fin r₀) ℝ)
    (M : Matrix (Fin r₀) (Fin r₀) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    {S : Matrix.CompactSVD m r₀ k}
    (hR : R.PosDef) (hS : S.IsCompactSVD (precondCoreMatrix A U M R)) :
    Real.log |(precondMatrixPaper R S.U S.s).det| =
      -(1 / 2) * Real.log R.det + Real.log |(1 - precondDiagPaper S.s).det| := by
  have hRpow : 0 < R.det ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hR.det_pos _
  have hDne : |(1 - precondDiagPaper S.s).det| ≠ 0 :=
    abs_ne_zero.mpr (det_one_sub_precondDiagPaper_ne_zero S.s)
  rw [det_precondMatrixPaper A U M hR hS, abs_mul, abs_of_pos hRpow,
    Real.log_mul hDne hRpow.ne', Real.log_rpow hR.det_pos]
  ring

/-- Whenever `Odd k`, `det(I - D_+) < 0`, so `arXiv.tex:225-226, 273` evaluate `\logdet(I - D)` at
a strictly negative determinant. -/
theorem det_one_sub_precondDiagPaper_neg_of_odd {k : ℕ} (hk : Odd k) (s : Fin k → ℝ) :
    (1 - precondDiagPaper s).det < 0 := by
  rw [det_one_sub_precondDiagPaper, hk.neg_one_pow, neg_one_mul, neg_lt_zero]
  exact Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (by positivity) _

/-- Whenever `Odd k`, `det(precondMatrixPaper R S.U S.s) < 0` for positive-definite `R`, so
`arXiv.tex:225` evaluates `\logdet(G)` at a strictly negative determinant. -/
theorem det_precondMatrixPaper_neg_of_odd {m r₀ k : ℕ} {n : Type*} [Fintype n]
    (A : Matrix (Fin m) n ℝ) (U : Matrix n (Fin r₀) ℝ)
    (M : Matrix (Fin r₀) (Fin r₀) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    {S : Matrix.CompactSVD m r₀ k}
    (hR : R.PosDef) (hS : S.IsCompactSVD (precondCoreMatrix A U M R)) (hk : Odd k) :
    (precondMatrixPaper R S.U S.s).det < 0 := by
  rw [det_precondMatrixPaper A U M hR hS]
  exact mul_neg_of_neg_of_pos (det_one_sub_precondDiagPaper_neg_of_odd hk S.s)
    (Real.rpow_pos_of_pos hR.det_pos _)

/-- **Concrete `m = 2, r₀ = 1` erratum counterexample (`arXiv.tex:222, 225-226, 239, 273`)**:
for `A = 1`, `U = Matrix.of ![![1], ![0]]`, `M = 1`, and `R = 1`, all standing SPD assumptions hold
and `S = precondThinSVD A U M R` has odd thin rank `min 2 1 = 1`, causing the literal paper
choice `D_+ = I + (I + Σ²)^{-1/2}` to yield strictly negative determinants `det(I - D_+) < 0` and
`det(G) < 0`, whereas the repaired choice `D_- = I - (I + Σ²)^{-1/2}` yields `0 < det(I - D_-)`
and `0 < det(G)`. -/
theorem precondMatrixPaper_odd_rank_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix.CompactSVD 2 1 (min 2 1) := precondThinSVD A U M R
    M.PosDef ∧ R.PosDef ∧ S.IsOrderedThinSVD (precondCoreMatrix A U M R) ∧ Odd (min 2 1) ∧
      (1 - precondDiagPaper S.s).det < 0 ∧ (precondMatrixPaper R S.U S.s).det < 0 ∧
      0 < (1 - precondDiagPos S.s).det ∧ 0 < (precondMatrixPos R S.U S.s).det := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := 1
  set U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  set M : Matrix (Fin 1) (Fin 1) ℝ := 1
  set R : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hM : M.PosDef := Matrix.PosDef.one
  have hR : R.PosDef := Matrix.PosDef.one
  have hS := isOrderedThinSVD_precondThinSVD A U M R
  have hodd : Odd (min 2 1) := ⟨0, by decide⟩
  exact ⟨hM, hR, hS, hodd, det_one_sub_precondDiagPaper_neg_of_odd hodd _,
    det_precondMatrixPaper_neg_of_odd A U M hR hS.1 hodd,
    det_one_sub_precondDiagPos_pos _, det_precondMatrixPos_pos A U M hR hS.1⟩

end Preconditioner

/-! ### 2. Gradient Trace Estimator and Lanczos Basis Reuse (Section 3.4, Algorithm 3) -/

section GradientAndLanczosReuse

/-- Congruence of positive definiteness `G * Ψ * Gᵀ` for positive-definite `Ψ` and nonsingular
`G`. -/
theorem posDef_precondSymm {m : Type*} [Fintype m] [DecidableEq m]
    {Ψ G : Matrix m m ℝ} (hΨ : Ψ.PosDef) (hG : IsUnit G.det) :
    (G * Ψ * Gᵀ).PosDef := by
  have hGT : IsUnit Gᵀ.det := by rwa [Matrix.det_transpose]
  have hΨT : Ψᵀ = Ψ := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΨ.isHermitian.eq
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_mul, hΨT, Matrix.mul_assoc]
  · rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hGTx : Gᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx (by
      have hinv : (Gᵀ)⁻¹ *ᵥ (Gᵀ *ᵥ x) = x := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Gᵀ hGT, Matrix.one_mulVec]
      rw [← hinv, h0, Matrix.mulVec_zero])
    exact hΨ.dotProduct_mulVec_pos hGTx

/-- **Repaired symmetric inverse square-root factorization** (`arXiv.tex:252` repaired:
`Gᵀ` and `G` in place of `G⁻ᵀ` and `G⁻¹`):
`Ψ⁻¹ = Gᵀ * (G * Ψ * Gᵀ)^{-1/2} * (G * Ψ * Gᵀ)^{-1/2} * G`. -/
theorem inv_eq_precond_invSqrt_factorization {m : Type*} [Fintype m] [DecidableEq m]
    {Ψ G : Matrix m m ℝ} (hΨ : Ψ.PosDef) (hG : IsUnit G.det) :
    Ψ⁻¹ = Gᵀ * (CFC.sqrt (G * Ψ * Gᵀ))⁻¹ * (CFC.sqrt (G * Ψ * Gᵀ))⁻¹ * G := by
  have hΨG : (G * Ψ * Gᵀ).PosDef := posDef_precondSymm hΨ hG
  have hGT : IsUnit Gᵀ.det := by rwa [Matrix.det_transpose]
  have hΨ_unit : IsUnit Ψ.det := isUnit_iff_ne_zero.mpr hΨ.det_pos.ne'
  have hΨG_inv : (G * Ψ * Gᵀ)⁻¹ = (Gᵀ)⁻¹ * Ψ⁻¹ * G⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    calc ((Gᵀ)⁻¹ * Ψ⁻¹ * G⁻¹) * (G * Ψ * Gᵀ)
        = (Gᵀ)⁻¹ * (Ψ⁻¹ * ((G⁻¹ * G) * Ψ)) * Gᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.nonsing_inv_mul G hG, Matrix.one_mul,
              Matrix.nonsing_inv_mul Ψ hΨ_unit, Matrix.mul_one, Matrix.nonsing_inv_mul Gᵀ hGT]
  calc Ψ⁻¹
      = (Gᵀ * (Gᵀ)⁻¹) * Ψ⁻¹ * (G⁻¹ * G) := by
          rw [Matrix.mul_nonsing_inv Gᵀ hGT, Matrix.nonsing_inv_mul G hG,
            Matrix.one_mul, Matrix.mul_one]
    _ = Gᵀ * ((Gᵀ)⁻¹ * Ψ⁻¹ * G⁻¹) * G := by simp only [Matrix.mul_assoc]
    _ = Gᵀ * ((CFC.sqrt (G * Ψ * Gᵀ))⁻¹ * (CFC.sqrt (G * Ψ * Gᵀ))⁻¹) * G := by
          rw [← hΨG_inv, ← hΨG.inv_cfc_sqrt_mul_transpose, hΨG.inv_cfc_sqrt_transpose]
    _ = Gᵀ * (CFC.sqrt (G * Ψ * Gᵀ))⁻¹ * (CFC.sqrt (G * Ψ * Gᵀ))⁻¹ * G := by
          simp only [Matrix.mul_assoc]

/-- **Repaired cyclic trace identity** (`arXiv.tex:254` repaired):
`tr(Ψ⁻¹ dΨ) = tr((G Ψ Gᵀ)^{-1/2} G dΨ Gᵀ (G Ψ Gᵀ)^{-1/2})`. -/
theorem trace_inv_mul_eq_precond_symm {m : Type*} [Fintype m] [DecidableEq m]
    {Ψ G : Matrix m m ℝ} (hΨ : Ψ.PosDef) (hG : IsUnit G.det) (dΨ : Matrix m m ℝ) :
    (Ψ⁻¹ * dΨ).trace =
      ((CFC.sqrt (G * Ψ * Gᵀ))⁻¹ * G * dΨ * Gᵀ * (CFC.sqrt (G * Ψ * Gᵀ))⁻¹).trace := by
  rw [inv_eq_precond_invSqrt_factorization hΨ hG]
  set S := (CFC.sqrt (G * Ψ * Gᵀ))⁻¹
  have h1 : Gᵀ * S * S * G * dΨ = (Gᵀ * S) * (S * G * dΨ) := by simp only [Matrix.mul_assoc]
  have h2 : (S * G * dΨ) * (Gᵀ * S) = S * G * dΨ * Gᵀ * S := by simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, h2]

/-- Exact preconditioned probing vector `ζ = Gᵀ (G Ψ Gᵀ)^{-1/2} w` (`arXiv.tex:258` repaired). -/
noncomputable def zetaExact {m : Type*} [Fintype m] [DecidableEq m]
    (Ψ G : Matrix m m ℝ) (w : m → ℝ) : m → ℝ :=
  Gᵀ *ᵥ ((CFC.sqrt (G * Ψ * Gᵀ))⁻¹ *ᵥ w)

/-- Definitional expansion of `zetaExact`. -/
theorem zetaExact_def {m : Type*} [Fintype m] [DecidableEq m]
    (Ψ G : Matrix m m ℝ) (w : m → ℝ) :
    zetaExact Ψ G w = Gᵀ *ᵥ ((CFC.sqrt (G * Ψ * Gᵀ))⁻¹ *ᵥ w) := by rfl

/-- Lanczos-approximated preconditioned probing vector `ζ̃ = Gᵀ (‖w‖₂ V_s (T_s^{-1/2} e_0))`,
reusing the Lanczos decomposition of `G Ψ Gᵀ` (`arXiv.tex:260, 279` repaired). -/
noncomputable def zetaLanczos {m : Type*} [Fintype m] [DecidableEq m]
    (Ψ G : Matrix m m ℝ) (w : m → ℝ) (k : ℕ) : m → ℝ :=
  Gᵀ *ᵥ lanczosVecApprox (G * Ψ * Gᵀ) w k (fun x ↦ x ^ (-(1 / 2 : ℝ)))

/-- Definitional expansion of `zetaLanczos`. -/
theorem zetaLanczos_def {m : Type*} [Fintype m] [DecidableEq m]
    (Ψ G : Matrix m m ℝ) (w : m → ℝ) (k : ℕ) :
    zetaLanczos Ψ G w k =
      Gᵀ *ᵥ lanczosVecApprox (G * Ψ * Gᵀ) w k (fun x ↦ x ^ (-(1 / 2 : ℝ))) := by rfl

/-- Zero Lanczos steps yield `zetaLanczos Ψ G w 0 = 0`. -/
@[simp, grind =]
theorem zetaLanczos_zero {m : Type*} [Fintype m] [DecidableEq m]
    (Ψ G : Matrix m m ℝ) (w : m → ℝ) : zetaLanczos Ψ G w 0 = 0 := by simp [zetaLanczos_def]

private lemma quadForm_zetaExact_eq {m : Type*} [Fintype m] [DecidableEq m]
    (Ψ G dΨ : Matrix m m ℝ) (v : m → ℝ) :
    zetaExact Ψ G v ⬝ᵥ (dΨ *ᵥ zetaExact Ψ G v) =
      v ⬝ᵥ (((CFC.sqrt (G * Ψ * Gᵀ))⁻¹ * G * dΨ * Gᵀ *
        (CFC.sqrt (G * Ψ * Gᵀ))⁻¹) *ᵥ v) := by
  set S := (CFC.sqrt (G * Ψ * Gᵀ))⁻¹
  have hST : Sᵀ = S := transpose_inv_cfc_sqrt (G * Ψ * Gᵀ)
  rw [zetaExact_def, Matrix.mulVec_mulVec]
  calc ((Gᵀ * S) *ᵥ v) ⬝ᵥ (dΨ *ᵥ ((Gᵀ * S) *ᵥ v))
      = ((dΨ *ᵥ ((Gᵀ * S) *ᵥ v)) ᵥ* (Gᵀ * S)) ⬝ᵥ v := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec]
    _ = v ⬝ᵥ ((S * G * dΨ * Gᵀ * S) *ᵥ v) := by
          rw [← Matrix.mulVec_transpose, dotProduct_comm, Matrix.transpose_mul,
            Matrix.transpose_transpose, hST, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          simp only [Matrix.mul_assoc]

private lemma quadForm_eq_double_sum {m : Type*} [Fintype m] (B : Matrix m m ℝ) (v : m → ℝ) :
    v ⬝ᵥ (B *ᵥ v) = ∑ i : m, ∑ j : m, B i j * (v i * v j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrable_finset_sum_real {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Integrable (f a) P) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω ↦ ∑ b ∈ s, f b ω) P :=
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hadd : Integrable (fun ω ↦ f a ω + ∑ b ∈ s, f b ω) P := h1.add h2
    simpa only [Finset.sum_insert ha] using hadd

private lemma integral_finset_sum_real {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Integrable (f a) P) :
    (∫ ω, ∑ a ∈ s, f a ω ∂P) = ∑ a ∈ s, ∫ ω, f a ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω ↦ ∑ b ∈ s, f b ω) P :=
      integrable_finset_sum_real s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have heq : (fun ω ↦ ∑ b ∈ insert a s, f b ω) = fun ω ↦ f a ω + ∑ b ∈ s, f b ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq, integral_add h1 h2, Finset.sum_insert ha,
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma integrable_quadForm_of_pairwise {m : Type*} [Fintype m]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (B : Matrix m m ℝ) {w : m → Ω → ℝ}
    (hint : ∀ i j, Integrable (fun ω ↦ w i ω * w j ω) P) :
    Integrable (fun ω ↦ (fun i ↦ w i ω) ⬝ᵥ (B *ᵥ fun j ↦ w j ω)) P := by
  have heq : (fun ω ↦ (fun i ↦ w i ω) ⬝ᵥ (B *ᵥ fun j ↦ w j ω)) =
      fun ω ↦ ∑ i : m, ∑ j : m, B i j * (w i ω * w j ω) :=
    funext fun ω ↦ quadForm_eq_double_sum B (fun i ↦ w i ω)
  rw [heq]
  exact integrable_finset_sum_real Finset.univ fun i _ ↦
    integrable_finset_sum_real Finset.univ fun j _ ↦ (hint i j).const_mul (B i j)

private lemma integral_quadForm_eq_trace_of_isotropic {m : Type*} [Fintype m] [DecidableEq m]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (B : Matrix m m ℝ) {w : m → Ω → ℝ}
    (hint : ∀ i j, Integrable (fun ω ↦ w i ω * w j ω) P)
    (hiso : ∀ i j, ∫ ω, w i ω * w j ω ∂P = if i = j then 1 else 0) :
    ∫ ω, (fun i ↦ w i ω) ⬝ᵥ (B *ᵥ fun j ↦ w j ω) ∂P = B.trace := by
  have heq : (fun ω ↦ (fun i ↦ w i ω) ⬝ᵥ (B *ᵥ fun j ↦ w j ω)) =
      fun ω ↦ ∑ i : m, ∑ j : m, B i j * (w i ω * w j ω) :=
    funext fun ω ↦ quadForm_eq_double_sum B (fun i ↦ w i ω)
  rw [heq, integral_finset_sum_real Finset.univ fun i _ ↦
    integrable_finset_sum_real Finset.univ fun j _ ↦ (hint i j).const_mul (B i j)]
  have hrow : ∀ i : m, (∫ ω, ∑ j : m, B i j * (w i ω * w j ω) ∂P) = B i i := fun i ↦ by
    rw [integral_finset_sum_real Finset.univ fun j _ ↦ (hint i j).const_mul (B i j)]
    have hterm : ∀ j : m, ∫ ω, B i j * (w i ω * w j ω) ∂P = if i = j then B i j else 0 :=
      fun j ↦ by rw [integral_const_mul, hiso i j]; split_ifs <;> ring
    simp [hterm]
  simp [hrow, Matrix.trace, Matrix.diag]

/-- Integrability of the quadratic form `zetaExact Ψ G w(ω) ⬝ᵥ dΨ *ᵥ zetaExact Ψ G w(ω)` for
second-moment-integrable random vectors `w`. -/
theorem integrable_zetaExact_quadForm {m : Type*} [Fintype m] [DecidableEq m]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Ψ G dΨ : Matrix m m ℝ) {w : m → Ω → ℝ}
    (hint : ∀ i j, Integrable (fun ω ↦ w i ω * w j ω) P) :
    Integrable (fun ω ↦
      zetaExact Ψ G (fun i ↦ w i ω) ⬝ᵥ (dΨ *ᵥ zetaExact Ψ G (fun i ↦ w i ω))) P := by
  have heq : (fun ω ↦ zetaExact Ψ G (fun i ↦ w i ω) ⬝ᵥ (dΨ *ᵥ zetaExact Ψ G (fun i ↦ w i ω))) =
      fun ω ↦ (fun i ↦ w i ω) ⬝ᵥ (((CFC.sqrt (G * Ψ * Gᵀ))⁻¹ * G * dΨ * Gᵀ *
        (CFC.sqrt (G * Ψ * Gᵀ))⁻¹) *ᵥ fun j ↦ w j ω) :=
    funext fun ω ↦ quadForm_zetaExact_eq Ψ G dΨ (fun i ↦ w i ω)
  rw [heq]; exact integrable_quadForm_of_pairwise _ hint

/-- **Unbiasedness of `zetaExact` quadratic trace estimator** (`arXiv.tex:254-258` repaired):
for any isotropic random vector `w` (`𝔼[w_i w_j] = δ_{ij}`), `𝔼[ζᵀ dΨ ζ] = tr(Ψ⁻¹ dΨ)`. -/
theorem integral_zetaExact_quadForm_eq_trace {m : Type*} [Fintype m] [DecidableEq m]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ψ G : Matrix m m ℝ} (hΨ : Ψ.PosDef) (hG : IsUnit G.det)
    (dΨ : Matrix m m ℝ) {w : m → Ω → ℝ}
    (hint : ∀ i j, Integrable (fun ω ↦ w i ω * w j ω) P)
    (hiso : ∀ i j, ∫ ω, w i ω * w j ω ∂P = if i = j then 1 else 0) :
    ∫ ω, zetaExact Ψ G (fun i ↦ w i ω) ⬝ᵥ (dΨ *ᵥ zetaExact Ψ G (fun i ↦ w i ω)) ∂P =
      (Ψ⁻¹ * dΨ).trace := by
  have heq : (fun ω ↦ zetaExact Ψ G (fun i ↦ w i ω) ⬝ᵥ (dΨ *ᵥ zetaExact Ψ G (fun i ↦ w i ω))) =
      fun ω ↦ (fun i ↦ w i ω) ⬝ᵥ (((CFC.sqrt (G * Ψ * Gᵀ))⁻¹ * G * dΨ * Gᵀ *
        (CFC.sqrt (G * Ψ * Gᵀ))⁻¹) *ᵥ fun j ↦ w j ω) :=
    funext fun ω ↦ quadForm_zetaExact_eq Ψ G dΨ (fun i ↦ w i ω)
  rw [heq, integral_quadForm_eq_trace_of_isotropic _ hint hiso,
    ← trace_inv_mul_eq_precond_symm hΨ hG dΨ]

/-- Repaired Algorithm 3 Monte Carlo gradient estimator (`arXiv.tex:285` with repaired `ζ_t` and
restored factor `2` on `(Aᵀ *ᵥ z) ⬝ᵥ μ'`). -/
noncomputable def saaGradEstimator {m n : Type*} [Fintype m] [Fintype n] {n_mc : ℕ}
    (πHyp πHyp' : ℝ) (A : Matrix m n ℝ) (μ' : n → ℝ)
    (dΨ : Matrix m m ℝ) (z : m → ℝ) (ζ : Fin n_mc → m → ℝ) : ℝ :=
  -(πHyp' / πHyp) + (1 / (2 * (n_mc : ℝ))) * (∑ t : Fin n_mc, ζ t ⬝ᵥ (dΨ *ᵥ ζ t)) -
    (1 / 2) * (z ⬝ᵥ (dΨ *ᵥ z) - 2 * ((Aᵀ *ᵥ z) ⬝ᵥ μ'))

/-- Unapplied definition of `saaGradEstimator`. -/
theorem saaGradEstimator_def {m n : Type*} [Fintype m] [Fintype n] {n_mc : ℕ}
    (πHyp πHyp' : ℝ) (A : Matrix m n ℝ) (μ' : n → ℝ) (dΨ : Matrix m m ℝ) (z : m → ℝ) :
    saaGradEstimator πHyp πHyp' A μ' dΨ z = fun ζ : Fin n_mc → m → ℝ ↦
      -(πHyp' / πHyp) + (1 / (2 * (n_mc : ℝ))) * (∑ t : Fin n_mc, ζ t ⬝ᵥ (dΨ *ᵥ ζ t)) -
        (1 / 2) * (z ⬝ᵥ (dΨ *ᵥ z) - 2 * ((Aᵀ *ᵥ z) ⬝ᵥ μ')) := by rfl

/-- Applied unfolding of `saaGradEstimator`. -/
@[simp, grind =]
theorem saaGradEstimator_apply {m n : Type*} [Fintype m] [Fintype n] {n_mc : ℕ}
    (πHyp πHyp' : ℝ) (A : Matrix m n ℝ) (μ' : n → ℝ)
    (dΨ : Matrix m m ℝ) (z : m → ℝ) (ζ : Fin n_mc → m → ℝ) :
    saaGradEstimator πHyp πHyp' A μ' dΨ z ζ =
      -(πHyp' / πHyp) + (1 / (2 * (n_mc : ℝ))) * (∑ t : Fin n_mc, ζ t ⬝ᵥ (dΨ *ᵥ ζ t)) -
        (1 / 2) * (z ⬝ᵥ (dΨ *ᵥ z) - 2 * ((Aᵀ *ᵥ z) ⬝ᵥ μ')) := by rfl

/-- **Unbiasedness of repaired Algorithm 3 gradient estimator (`saaGradEstimator`)**:
when `0 < n_mc`, `Ψ.PosDef`, `IsUnit G.det`, `Ψ *ᵥ z = A *ᵥ μ - d`, and each `w t` is isotropic,
`𝔼[saaGradEstimator ... (zetaExact Ψ G (w t))] = marginalMAPObjectiveGrad`. -/
theorem integral_saaGradEstimator_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n_mc : ℕ} (hn : 0 < n_mc) (πHyp πHyp' : ℝ) (A : Matrix m n ℝ) (μ μ' : n → ℝ)
    {Ψ G : Matrix m m ℝ} (hΨ : Ψ.PosDef) (hG : IsUnit G.det)
    (dΨ : Matrix m m ℝ) (d z : m → ℝ) (hz : Ψ *ᵥ z = A *ᵥ μ - d)
    {w : Fin n_mc → m → Ω → ℝ}
    (hint : ∀ t i j, Integrable (fun ω ↦ w t i ω * w t j ω) P)
    (hiso : ∀ t i j, ∫ ω, w t i ω * w t j ω ∂P = if i = j then 1 else 0) :
    ∫ ω, saaGradEstimator πHyp πHyp' A μ' dΨ z
        (fun t ↦ zetaExact Ψ G (fun i ↦ w t i ω)) ∂P =
      marginalMAPObjectiveGrad πHyp πHyp' A μ μ' Ψ dΨ d := by
  set q : Fin n_mc → Ω → ℝ := fun t ω ↦
    zetaExact Ψ G (fun i ↦ w t i ω) ⬝ᵥ (dΨ *ᵥ zetaExact Ψ G (fun i ↦ w t i ω))
  have hquad_int : ∀ t : Fin n_mc, Integrable (q t) P :=
    fun t ↦ integrable_zetaExact_quadForm Ψ G dΨ (hint t)
  have hsum_int : Integrable (fun ω ↦ ∑ t : Fin n_mc, q t ω) P :=
    integrable_finset_sum_real Finset.univ fun t _ ↦ hquad_int t
  have hleft_int :
      Integrable (fun ω ↦ -(πHyp' / πHyp) + (1 / (2 * (n_mc : ℝ))) * ∑ t : Fin n_mc, q t ω) P :=
    (integrable_const _).add (hsum_int.const_mul _)
  simp only [saaGradEstimator_apply]
  change (∫ ω, (-(πHyp' / πHyp) + (1 / (2 * (n_mc : ℝ))) * ∑ t : Fin n_mc, q t ω) -
      (1 / 2) * (z ⬝ᵥ (dΨ *ᵥ z) - 2 * ((Aᵀ *ᵥ z) ⬝ᵥ μ')) ∂P) = _
  rw [integral_sub hleft_int (integrable_const _),
    integral_add (integrable_const _) (hsum_int.const_mul _),
    integral_const_mul, integral_finset_sum_real Finset.univ fun t _ ↦ hquad_int t]
  have hq_eq : ∀ t : Fin n_mc, ∫ ω, q t ω ∂P = (Ψ⁻¹ * dΨ).trace :=
    fun t ↦ integral_zetaExact_quadForm_eq_trace hΨ hG dΨ (hint t) (hiso t)
  simp only [integral_const, probReal_univ, one_smul, hq_eq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [marginalMAPObjectiveGrad_eq_solve_form πHyp πHyp' A μ μ' hΨ dΨ d z hz]
  have hn_ne : (n_mc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn_ne]

/-- **Exact Lanczos vector reuse at lucky breakdown**: if `lanczosStopStep (G * Ψ * Gᵀ) w k < k`
(`0 < k`, `w ≠ 0`), then `zetaLanczos Ψ G w k = zetaExact Ψ G w` with zero approximation error. -/
theorem zetaLanczos_eq_zetaExact_of_stopStep_lt {m : Type*} [Fintype m] [DecidableEq m]
    {Ψ G : Matrix m m ℝ} (hΨ : Ψ.PosDef) (hG : IsUnit G.det)
    {w : m → ℝ} (hw : w ≠ 0) {k : ℕ} (hk : 0 < k)
    (hlt : lanczosStopStep (G * Ψ * Gᵀ) w k < k) :
    zetaLanczos Ψ G w k = zetaExact Ψ G w := by
  have hΨG : (G * Ψ * Gᵀ).PosDef := posDef_precondSymm hΨ hG
  rw [zetaLanczos_def, zetaExact_def, posDef_inv_cfc_sqrt_eq_cfc hΨG,
    (lanczos_cfc_exact_of_stopStep_lt hΨG.isHermitian hw hk hlt
      (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)))).1]

/-- **Uniform polynomial error bound for Lanczos vector reuse `zetaLanczos`** (`arXiv.tex:260`
repaired): if `p.natDegree < k` and `|x^{-1/2} - p(x)| ≤ E` on the spectral interval
`[λ_min(G Ψ Gᵀ), λ_max(G Ψ Gᵀ)]`, then
`‖zetaExact Ψ G w - zetaLanczos Ψ G w k‖₂ ≤ 2 * ‖Gᵀ‖₂ * ‖w‖₂ * E`. -/
theorem norm_zetaExact_sub_zetaLanczos_le {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {Ψ G : Matrix m m ℝ} (hΨ : Ψ.PosDef) (hG : IsUnit G.det)
    {w : m → ℝ} (hw : w ≠ 0) {k : ℕ} (hk : 0 < k) {p : ℝ[X]} (hp : p.natDegree < k) {E : ℝ}
    (happrox : ∀ x ∈ Set.Icc (posDef_precondSymm hΨ hG).isHermitian.minEigenvalue
        (posDef_precondSymm hΨ hG).isHermitian.maxEigenvalue,
      |x ^ (-(1 / 2 : ℝ)) - p.eval x| ≤ E) :
    open scoped Matrix.Norms.L2Operator in
    ‖WithLp.toLp 2 (zetaExact Ψ G w - zetaLanczos Ψ G w k)‖ ≤
      2 * ‖Gᵀ‖ * ‖WithLp.toLp 2 w‖ * E := by
  open scoped Matrix.Norms.L2Operator in
  set hΨG_pd : (G * Ψ * Gᵀ).PosDef := posDef_precondSymm hΨ hG
  set hΨG : (G * Ψ * Gᵀ).IsHermitian := hΨG_pd.isHermitian
  obtain ⟨i₀⟩ := ‹Nonempty m›
  have hmin_le_max : hΨG.minEigenvalue ≤ hΨG.maxEigenvalue :=
    (hΨG.minEigenvalue_le_eigenvalues i₀).trans (hΨG.eigenvalues_le_maxEigenvalue i₀)
  have hE : 0 ≤ E := (abs_nonneg _).trans (happrox hΨG.minEigenvalue ⟨le_rfl, hmin_le_max⟩)
  have hvec := norm_cfc_mulVec_sub_lanczosVecApprox_le hΨG hw hk le_rfl le_rfl hE
    (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) hp happrox
  have hsub : zetaExact Ψ G w - zetaLanczos Ψ G w k =
      Gᵀ *ᵥ (cfc (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (G * Ψ * Gᵀ) *ᵥ w -
        lanczosVecApprox (G * Ψ * Gᵀ) w k (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)))) := by
    rw [zetaExact_def, zetaLanczos_def, posDef_inv_cfc_sqrt_eq_cfc hΨG_pd, ← Matrix.mulVec_sub]
  rw [hsub]
  calc ‖WithLp.toLp 2 (Gᵀ *ᵥ (cfc (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (G * Ψ * Gᵀ) *ᵥ w -
          lanczosVecApprox (G * Ψ * Gᵀ) w k (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)))))‖
      ≤ ‖Gᵀ‖ * ‖WithLp.toLp 2 (cfc (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (G * Ψ * Gᵀ) *ᵥ w -
          lanczosVecApprox (G * Ψ * Gᵀ) w k (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))))‖ :=
        Gᵀ.l2_opNorm_mulVec _
    _ ≤ ‖Gᵀ‖ * (2 * ‖WithLp.toLp 2 w‖ * E) := mul_le_mul_of_nonneg_left hvec (norm_nonneg _)
    _ = 2 * ‖Gᵀ‖ * ‖WithLp.toLp 2 w‖ * E := by ring

private lemma abs_quadForm_sub_quadForm_le {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℝ) (u v : m → ℝ) :
    open scoped Matrix.Norms.L2Operator in
    |u ⬝ᵥ (B *ᵥ u) - v ⬝ᵥ (B *ᵥ v)| ≤
      ‖B‖ * (‖WithLp.toLp 2 u‖ + ‖WithLp.toLp 2 v‖) * ‖WithLp.toLp 2 (u - v)‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hsplit : u ⬝ᵥ (B *ᵥ u) - v ⬝ᵥ (B *ᵥ v) = (u - v) ⬝ᵥ (B *ᵥ u) + v ⬝ᵥ (B *ᵥ (u - v)) := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]; ring
  have hcs : ∀ x y : m → ℝ, |x ⬝ᵥ (B *ᵥ y)| ≤ ‖WithLp.toLp 2 x‖ * (‖B‖ * ‖WithLp.toLp 2 y‖) :=
    fun x y ↦ by
      have hinner : x ⬝ᵥ (B *ᵥ y) = ⟪WithLp.toLp 2 x, WithLp.toLp 2 (B *ᵥ y)⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hinner, ← Real.norm_eq_abs]
      calc ‖⟪WithLp.toLp 2 x, WithLp.toLp 2 (B *ᵥ y)⟫_ℝ‖
          ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 (B *ᵥ y)‖ := norm_inner_le_norm _ _
        _ ≤ ‖WithLp.toLp 2 x‖ * (‖B‖ * ‖WithLp.toLp 2 y‖) :=
            mul_le_mul_of_nonneg_left (B.l2_opNorm_mulVec (WithLp.toLp 2 y)) (norm_nonneg _)
  rw [hsplit]
  calc |(u - v) ⬝ᵥ (B *ᵥ u) + v ⬝ᵥ (B *ᵥ (u - v))|
      ≤ |(u - v) ⬝ᵥ (B *ᵥ u)| + |v ⬝ᵥ (B *ᵥ (u - v))| := abs_add_le _ _
    _ ≤ ‖WithLp.toLp 2 (u - v)‖ * (‖B‖ * ‖WithLp.toLp 2 u‖) +
          ‖WithLp.toLp 2 v‖ * (‖B‖ * ‖WithLp.toLp 2 (u - v)‖) :=
        add_le_add (hcs (u - v) u) (hcs v (u - v))
    _ = ‖B‖ * (‖WithLp.toLp 2 u‖ + ‖WithLp.toLp 2 v‖) * ‖WithLp.toLp 2 (u - v)‖ := by ring

/-- **Quadratic-form gradient trace approximation error bound**: bounds
`|ζᵀ dΨ ζ - ζ̃ᵀ dΨ ζ̃|` in terms of the uniform polynomial error `E` on
`[λ_min(G Ψ Gᵀ), λ_max(G Ψ Gᵀ)]`. -/
theorem abs_zetaExact_quadForm_sub_zetaLanczos_le
    {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {Ψ G : Matrix m m ℝ} (hΨ : Ψ.PosDef) (hG : IsUnit G.det)
    (dΨ : Matrix m m ℝ) {w : m → ℝ} (hw : w ≠ 0) {k : ℕ} (hk : 0 < k)
    {p : ℝ[X]} (hp : p.natDegree < k) {E : ℝ}
    (happrox : ∀ x ∈ Set.Icc (posDef_precondSymm hΨ hG).isHermitian.minEigenvalue
        (posDef_precondSymm hΨ hG).isHermitian.maxEigenvalue,
      |x ^ (-(1 / 2 : ℝ)) - p.eval x| ≤ E) :
    open scoped Matrix.Norms.L2Operator in
    |zetaExact Ψ G w ⬝ᵥ (dΨ *ᵥ zetaExact Ψ G w) -
        zetaLanczos Ψ G w k ⬝ᵥ (dΨ *ᵥ zetaLanczos Ψ G w k)| ≤
      2 * ‖dΨ‖ * ‖Gᵀ‖ * ‖WithLp.toLp 2 w‖ *
        (‖WithLp.toLp 2 (zetaExact Ψ G w)‖ + ‖WithLp.toLp 2 (zetaLanczos Ψ G w k)‖) * E := by
  open scoped Matrix.Norms.L2Operator in
  have hvec := norm_zetaExact_sub_zetaLanczos_le hΨ hG hw hk hp happrox
  have hquad := abs_quadForm_sub_quadForm_le dΨ (zetaExact Ψ G w) (zetaLanczos Ψ G w k)
  have hfac_nonneg :
      0 ≤ ‖dΨ‖ * (‖WithLp.toLp 2 (zetaExact Ψ G w)‖ + ‖WithLp.toLp 2 (zetaLanczos Ψ G w k)‖) :=
    mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  calc |zetaExact Ψ G w ⬝ᵥ (dΨ *ᵥ zetaExact Ψ G w) -
          zetaLanczos Ψ G w k ⬝ᵥ (dΨ *ᵥ zetaLanczos Ψ G w k)|
      ≤ (‖dΨ‖ * (‖WithLp.toLp 2 (zetaExact Ψ G w)‖ + ‖WithLp.toLp 2 (zetaLanczos Ψ G w k)‖)) *
          ‖WithLp.toLp 2 (zetaExact Ψ G w - zetaLanczos Ψ G w k)‖ := hquad
    _ ≤ (‖dΨ‖ * (‖WithLp.toLp 2 (zetaExact Ψ G w)‖ + ‖WithLp.toLp 2 (zetaLanczos Ψ G w k)‖)) *
          (2 * ‖Gᵀ‖ * ‖WithLp.toLp 2 w‖ * E) := mul_le_mul_of_nonneg_left hvec hfac_nonneg
    _ = 2 * ‖dΨ‖ * ‖Gᵀ‖ * ‖WithLp.toLp 2 w‖ *
          (‖WithLp.toLp 2 (zetaExact Ψ G w)‖ + ‖WithLp.toLp 2 (zetaLanczos Ψ G w k)‖) * E := by
        ring

end GradientAndLanczosReuse

/-! ### 3. Erratum Counterexamples for Section 3.4 and Algorithm 3 -/

section Counterexamples

private lemma rademacher_pairwise_isotropic {ι : Type*} [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {w : ι → Ω → ℝ} (hindep : iIndepFun w P)
    (hw : ∀ i, HasLaw (w i) TauCeti.Probability.rademacherMeasure P) :
    (∀ i j, Integrable (fun ω ↦ w i ω * w j ω) P) ∧
      ∀ i j, ∫ ω, w i ω * w j ω ∂P = if i = j then 1 else 0 := by
  have hint1 : ∀ i, Integrable (w i) P := fun i ↦
    (hw i).integrable_comp (TauCeti.Probability.integrable_rademacherMeasure id)
  have hmean0 : ∀ i, ∫ ω, w i ω ∂P = 0 := fun i ↦ by
    rw [(hw i).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure]
  have hint_sq : ∀ i, Integrable (fun ω ↦ w i ω * w i ω) P := fun i ↦ by
    simpa only [Function.comp_def, sq] using
      (hw i).integrable_comp (TauCeti.Probability.integrable_pow_rademacherMeasure 2)
  have hint_pair : ∀ i j, Integrable (fun ω ↦ w i ω * w j ω) P := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; exact hint_sq i
    · exact (hindep.indepFun hij).integrable_mul (hint1 i) (hint1 j)
  refine ⟨hint_pair, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hsq : ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ w i) ω ∂P = 1 := by
      rw [(hw i).integral_comp (by fun_prop), TauCeti.Probability.integral_pow_rademacherMeasure 2]
      simp
    simpa only [Function.comp_def, sq] using hsq
  · simp only [hij, ↓reduceIte]
    rw [(hindep.indepFun hij).integral_fun_mul_eq_mul_integral
      (hint1 i).aestronglyMeasurable (hint1 j).aestronglyMeasurable, hmean0 i, zero_mul]

/-- Unbiasedness of `saaGradEstimator` specialized to independent Rademacher probing vectors. -/
theorem integral_saaGradEstimator_rademacher_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n_mc : ℕ} (hn : 0 < n_mc) (πHyp πHyp' : ℝ) (A : Matrix m n ℝ) (μ μ' : n → ℝ)
    {Ψ G : Matrix m m ℝ} (hΨ : Ψ.PosDef) (hG : IsUnit G.det)
    (dΨ : Matrix m m ℝ) (d z : m → ℝ) (hz : Ψ *ᵥ z = A *ᵥ μ - d)
    {w : Fin n_mc → m → Ω → ℝ} (hindep : ∀ t, iIndepFun (w t) P)
    (hw : ∀ t i, HasLaw (w t i) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, saaGradEstimator πHyp πHyp' A μ' dΨ z
        (fun t ↦ zetaExact Ψ G (fun i ↦ w t i ω)) ∂P =
      marginalMAPObjectiveGrad πHyp πHyp' A μ μ' Ψ dΨ d :=
  integral_saaGradEstimator_eq hn πHyp πHyp' A μ μ' hΨ hG dΨ d z hz
    (fun t ↦ (rademacher_pairwise_isotropic (hindep t) (hw t)).1)
    (fun t ↦ (rademacher_pairwise_isotropic (hindep t) (hw t)).2)

/-- **Genuine-carrier `Fin 2` SPD erratum counterexample (`arXiv.tex:252, 254, 258, 260, 279`)**:
on `Ψ = (4 : ℝ) • 1` and exact symmetric preconditioner `G = (1 / 2 : ℝ) • 1` (`Gᵀ * G = Ψ⁻¹`,
`G * Ψ * Gᵀ = 1`, `dΨ = 1`):
1. Literal eq. (252) `(G⁻¹)ᵀ (G Ψ Gᵀ)^{-1/2} (G Ψ Gᵀ)^{-1/2} G⁻¹ = 4 • 1 ≠ (1 / 4) • 1 = Ψ⁻¹`.
2. Literal eq. (254) trace `tr((G Ψ Gᵀ)^{-1/2} G⁻¹ dΨ (G⁻¹)ᵀ (G Ψ Gᵀ)^{-1/2}) = 8 ≠ 1 / 2`.
3. Literal `ζ_t = (G⁻¹)ᵀ (G Ψ Gᵀ)^{-1/2} w_t` (`arXiv.tex:258`) has expectation `8 ≠ 1 / 2` under
   independent Rademacher `w` (biased by factor `16`), whereas repaired `zetaExact` has exact
   expectation `1 / 2 = tr(Ψ⁻¹ dΨ)`. -/
theorem counterexample_literal_inv_factorization :
    let Ψ : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
    let G : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let dΨ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
    let w : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
    Ψ.PosDef ∧ G.PosDef ∧ IsUnit G.det ∧ Gᵀ * G = Ψ⁻¹ ∧ G * Ψ * Gᵀ = 1 ∧
      (G⁻¹)ᵀ * (CFC.sqrt (G * Ψ * Gᵀ))⁻¹ * (CFC.sqrt (G * Ψ * Gᵀ))⁻¹ * G⁻¹ = (4 : ℝ) • 1 ∧
      Ψ⁻¹ = (1 / 4 : ℝ) • 1 ∧
      (G⁻¹)ᵀ * (CFC.sqrt (G * Ψ * Gᵀ))⁻¹ * (CFC.sqrt (G * Ψ * Gᵀ))⁻¹ * G⁻¹ ≠ Ψ⁻¹ ∧
      ((CFC.sqrt (G * Ψ * Gᵀ))⁻¹ * G⁻¹ * dΨ * (G⁻¹)ᵀ * (CFC.sqrt (G * Ψ * Gᵀ))⁻¹).trace = 8 ∧
      (Ψ⁻¹ * dΨ).trace = 1 / 2 ∧
      ((CFC.sqrt (G * Ψ * Gᵀ))⁻¹ * G⁻¹ * dΨ * (G⁻¹)ᵀ * (CFC.sqrt (G * Ψ * Gᵀ))⁻¹).trace ≠
        (Ψ⁻¹ * dΨ).trace ∧
      IsProbabilityMeasure P ∧ iIndepFun w P ∧
      (∀ i, HasLaw (w i) TauCeti.Probability.rademacherMeasure P) ∧
      (∫ ω, ((G⁻¹)ᵀ *ᵥ ((CFC.sqrt (G * Ψ * Gᵀ))⁻¹ *ᵥ fun i ↦ w i ω)) ⬝ᵥ
          (dΨ *ᵥ ((G⁻¹)ᵀ *ᵥ ((CFC.sqrt (G * Ψ * Gᵀ))⁻¹ *ᵥ fun i ↦ w i ω))) ∂P) = 8 ∧
      (∫ ω, ((G⁻¹)ᵀ *ᵥ ((CFC.sqrt (G * Ψ * Gᵀ))⁻¹ *ᵥ fun i ↦ w i ω)) ⬝ᵥ
          (dΨ *ᵥ ((G⁻¹)ᵀ *ᵥ ((CFC.sqrt (G * Ψ * Gᵀ))⁻¹ *ᵥ fun i ↦ w i ω))) ∂P) ≠
        (Ψ⁻¹ * dΨ).trace ∧
      (∫ ω, zetaExact Ψ G (fun i ↦ w i ω) ⬝ᵥ
          (dΨ *ᵥ zetaExact Ψ G (fun i ↦ w i ω)) ∂P) = 1 / 2 := by
  dsimp only
  set Ψ : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
  set G : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  set dΨ : Matrix (Fin 2) (Fin 2) ℝ := 1
  set P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  set w : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  have hΨ_pd : Ψ.PosDef := by
    have hdiag : Ψ = Matrix.diagonal (fun _ : Fin 2 ↦ (4 : ℝ)) := by
      ext i j; by_cases hij : i = j <;> simp [Ψ, hij]
    rw [hdiag]; exact Matrix.PosDef.diagonal fun _ ↦ by norm_num
  have hG_pd : G.PosDef := by
    have hdiag : G = Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
      ext i j; by_cases hij : i = j <;> simp [G, hij]
    rw [hdiag]; exact Matrix.PosDef.diagonal fun _ ↦ by norm_num
  have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'
  have hΨ_inv : Ψ⁻¹ = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ψ, Matrix.mul_apply, Fin.sum_univ_two]
  have hG_inv : G⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply, Fin.sum_univ_two]
  have hGTG : Gᵀ * G = Ψ⁻¹ := by
    rw [hΨ_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hGΨGT : G * Ψ * Gᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G, Ψ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hlit_mat :
      (G⁻¹)ᵀ * (CFC.sqrt (G * Ψ * Gᵀ))⁻¹ * (CFC.sqrt (G * Ψ * Gᵀ))⁻¹ * G⁻¹ = (4 : ℝ) • 1 := by
    rw [hGΨGT, CFC.sqrt_one, inv_one, hG_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hmat_ne : (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ (1 / 4 : ℝ) • 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; norm_num at h00
  have hlit_tr :
      ((CFC.sqrt (G * Ψ * Gᵀ))⁻¹ * G⁻¹ * dΨ * (G⁻¹)ᵀ * (CFC.sqrt (G * Ψ * Gᵀ))⁻¹).trace = 8 := by
    rw [hGΨGT, CFC.sqrt_one, inv_one, hG_inv]
    simp [dΨ, Matrix.trace, Matrix.diag]; norm_num
  have htrue_tr : (Ψ⁻¹ * dΨ).trace = 1 / 2 := by
    rw [hΨ_inv]; simp [dΨ, Matrix.trace, Matrix.diag]; norm_num
  have hind : iIndepFun w P := iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin 2, HasLaw (w i) TauCeti.Probability.rademacherMeasure P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  obtain ⟨hint_w, hiso_w⟩ := rademacher_pairwise_isotropic hind hlaw
  have hlit_int :
      (∫ ω, ((G⁻¹)ᵀ *ᵥ ((CFC.sqrt (G * Ψ * Gᵀ))⁻¹ *ᵥ fun i ↦ w i ω)) ⬝ᵥ
          (dΨ *ᵥ ((G⁻¹)ᵀ *ᵥ ((CFC.sqrt (G * Ψ * Gᵀ))⁻¹ *ᵥ fun i ↦ w i ω))) ∂P) = 8 := by
    have hquad_eq :
        (fun ω : Fin 2 → ℝ ↦
            ((G⁻¹)ᵀ *ᵥ ((CFC.sqrt (G * Ψ * Gᵀ))⁻¹ *ᵥ fun i ↦ w i ω)) ⬝ᵥ
              (dΨ *ᵥ ((G⁻¹)ᵀ *ᵥ ((CFC.sqrt (G * Ψ * Gᵀ))⁻¹ *ᵥ fun i ↦ w i ω)))) =
          fun ω ↦ (fun i ↦ w i ω) ⬝ᵥ (((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
            fun j ↦ w j ω) := by
      ext ω; rw [hGΨGT, CFC.sqrt_one, inv_one, Matrix.one_mulVec, hG_inv]
      simp only [dΨ, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hquad_eq, integral_quadForm_eq_trace_of_isotropic _ hint_w hiso_w]
    simp [Matrix.trace, Matrix.diag]; norm_num
  have hrep_int :
      (∫ ω, zetaExact Ψ G (fun i ↦ w i ω) ⬝ᵥ
          (dΨ *ᵥ zetaExact Ψ G (fun i ↦ w i ω)) ∂P) = 1 / 2 := by
    rw [integral_zetaExact_quadForm_eq_trace hΨ_pd hG_unit dΨ hint_w hiso_w, htrue_tr]
  refine ⟨hΨ_pd, hG_pd, hG_unit, hGTG, hGΨGT, hlit_mat, hΨ_inv, ?_, hlit_tr, htrue_tr, ?_,
    inferInstance, hind, hlaw, hlit_int, ?_, hrep_int⟩
  · rw [hlit_mat, hΨ_inv]; exact hmat_ne
  · rw [hlit_tr, htrue_tr]; norm_num
  · rw [hlit_int, htrue_tr]; norm_num

/-- **Genuine-carrier `Fin 2` SPD erratum counterexample (`arXiv.tex:285`, Algorithm 3 line 19)**:
on `Ψ = 1`, `G = 1`, `A = 1`, `μ = ![1, 0]`, `d = 0`, `z = ![1, 0]`, `μ' = ![1, 0]`, `dΨ = 0`,
`πHyp = 1`, and `πHyp' = 0`, all standing assumptions hold (`0 < πHyp`, `Ψ.PosDef`, `G.PosDef`,
`Ψ *ᵥ z = A *ᵥ μ - d`), yet for any sample count `n_mc` and probing vectors `ζ`, the literal
Algorithm 3 line 19 formula (omitting the factor `2` on `(Aᵀ *ᵥ z) ⬝ᵥ μ'`) evaluates
deterministically to `1 / 2`, whereas `marginalMAPObjectiveGrad` (`eq:gradient`) and the repaired
`saaGradEstimator` equal `1` (`1 / 2 ≠ 1`). -/
theorem counterexample_alg3_missing_factor_two {n_mc : ℕ} (ζ : Fin n_mc → Fin 2 → ℝ) :
    let Ψ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let G : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let μ : Fin 2 → ℝ := ![1, 0]
    let d : Fin 2 → ℝ := 0
    let z : Fin 2 → ℝ := ![1, 0]
    let μ' : Fin 2 → ℝ := ![1, 0]
    let dΨ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let πHyp : ℝ := 1
    let πHyp' : ℝ := 0
    let gradLit : ℝ :=
      -(πHyp' / πHyp) + (1 / (2 * (n_mc : ℝ))) * (∑ t : Fin n_mc, ζ t ⬝ᵥ (dΨ *ᵥ ζ t)) -
        (1 / 2) * (z ⬝ᵥ (dΨ *ᵥ z) - (Aᵀ *ᵥ z) ⬝ᵥ μ')
    0 < πHyp ∧ Ψ.PosDef ∧ G.PosDef ∧ IsUnit G.det ∧ Ψ *ᵥ z = A *ᵥ μ - d ∧
      gradLit = 1 / 2 ∧ marginalMAPObjectiveGrad πHyp πHyp' A μ μ' Ψ dΨ d = 1 ∧
      saaGradEstimator πHyp πHyp' A μ' dΨ z ζ = 1 ∧
      gradLit ≠ marginalMAPObjectiveGrad πHyp πHyp' A μ μ' Ψ dΨ d := by
  dsimp only
  have hΨ : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hz : (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (![1, 0] : Fin 2 → ℝ) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (![1, 0] : Fin 2 → ℝ) - 0 := by simp
  have hlit :
      -((0 : ℝ) / 1) + (1 / (2 * (n_mc : ℝ))) *
          (∑ t : Fin n_mc, ζ t ⬝ᵥ ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ζ t)) -
        (1 / 2) * ((![1, 0] : Fin 2 → ℝ) ⬝ᵥ
            ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (![1, 0] : Fin 2 → ℝ)) -
          (((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ (![1, 0] : Fin 2 → ℝ)) ⬝ᵥ ![1, 0])) = 1 / 2 := by
    simp [dotProduct, Fin.sum_univ_two]
  have htrue :
      marginalMAPObjectiveGrad 1 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![1, 0]
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by
    rw [marginalMAPObjectiveGrad_eq_solve_form 1 0 1 ![1, 0] ![1, 0] hΨ 0 0 ![1, 0] hz]
    simp [dotProduct, Fin.sum_univ_two]
  have hrep : saaGradEstimator 1 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] 0 ![1, 0] ζ = 1 := by
    rw [saaGradEstimator_apply]; simp [dotProduct, Fin.sum_univ_two]
  exact ⟨by norm_num, hΨ, hΨ, isUnit_iff_ne_zero.mpr hΨ.det_pos.ne', hz, hlit, htrue, hrep,
    by rw [hlit, htrue]; norm_num⟩

end Counterexamples

end Papers.arxiv_2412_02773
