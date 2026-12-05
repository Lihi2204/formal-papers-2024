
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna De Magistris, Valentina De Simone,
   Elvira Romano, Gerardo Toraldo, "Roughness regularization for functional data analysis with
   free knots spline estimation", arXiv:2407.05159, https://arxiv.org/abs/2407.05159, DOI:
   https://doi.org/10.1007/s11222-024-10474-w. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.NumericalAnalysis.Approximation.LeastSquares
public import PaperLib.Statistics.LinearModel.MultipleOLS

import Mathlib.Algebra.Order.Star.Real

/-!
# Smoothing Functional Data and Double Roughness Penalty Regularization

This module formalizes Section 2 ("Smoothing Functional Data") and Section 2.1 ("Smoothing
functional data with a roughness penalty") of De Magistris, De Simone, Romano, and Toraldo,
*Roughness regularization for functional data analysis with free knots spline estimation*
(`arXiv:2407.05159v1`):

1. **$L^2(T)$ inner product and finite basis expansion**: the $L^2([a, b])$ inner product
   `l2InnerProduct`, single-curve basis expansion `basisExpansion` (via `MeasureTheory.l2Approx`),
   multi-curve sample expansion `sampleBasisExpansion`, basis evaluation matrix `basisEvalMatrix`
   $\boldsymbol{\Phi} \in \mathbb{R}^{n_{\mathcal{B}} \times h}$, and noisy discrete observation
   matrix $\mathbf{Y} = \boldsymbol{\Phi}^{\mathsf{T}} \mathbf{C} + \boldsymbol{\epsilon}$.
2. **Unpenalized least-squares smoothing (Equations 1–2)**: squared Frobenius matrix norm
   `matrixSqNorm`, least-squares objective `leastSquaresObjective`
   $\|\mathbf{Y} - \boldsymbol{\Phi}^{\mathsf{T}} \mathbf{C}\|_2^2$, full-row-rank characterization
   `(Φ * Φᵀ).PosDef ↔ Function.Injective Φᵀ.mulVec`, dimension bound $n_{\mathcal{B}} \le h$,
   closed-form least-squares coefficient estimator (Equation 1)
   $\hat{\mathbf{C}} =
     (\boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}})^{-1}\boldsymbol{\Phi}\mathbf{Y}$,
   fitted matrix (Equation 2)
   $\hat{\mathbf{Y}} = \boldsymbol{\Phi}^{\mathsf{T}}\hat{\mathbf{C}}$,
   normal equations, Pythagorean excess identity, and strict global minimizer uniqueness.
3. **Order-$m$ and differential-operator roughness penalties (Equations 3–6)**: order-$m$
   derivative roughness penalty $\mathrm{PEN}_m(x) = \int_a^b [D^m x(s)]^2\,ds$ (Equation 3),
   general linear differential operator $L x(t) = \sum_{l < m} \alpha_l(t) D^l x(t) + D^m x(t)$ and
   roughness penalty $\mathrm{PEN}_L(x) = \int_a^b [L x(s)]^2\,ds$ (Equation 4), specialization of
   $\mathrm{PEN}_L$ to $\mathrm{PEN}_m$ when $\alpha_0 = \dots = \alpha_{m-1} = 0$, derivative
   Gram roughness matrices $(r_l)_{ij} = \int_a^b D^l \phi_i(s) D^l \phi_j(s)\,ds$ (Equation 6) via
   `MeasureTheory.gramMatrix`, positive semidefiniteness of $\mathbf{R}_l$, quadratic-form
   discretization identity $\mathbf{c}^{\mathsf{T}} \mathbf{R}_l \mathbf{c} = \mathrm{PEN}_l(x)$,
   combined constant-coefficient penalty matrix $\mathbf{R}_L = \sum_{l=0}^m \alpha_l \mathbf{R}_l$,
   and single-penalty objective (Equation 5).
4. **First- and second-order double roughness penalty (Equations 7–9)**: double-penalized
   least-squares objective (Equation 7), regularized normal-equation matrix
   $\mathbf{H} = \boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}} +
     \lambda_1 \mathbf{R}_1 + \lambda_2 \mathbf{R}_2$,
   closed-form double-penalized coefficient estimator (Equation 8)
   $\hat{\mathbf{C}} = \mathbf{H}^{-1}\boldsymbol{\Phi}\mathbf{Y}$,
   fitted matrix $\hat{\mathbf{Y}}$ (Equation 9), exact completion-of-the-square identity around
   the first-order optimality solution, and strict uniqueness of the global minimizer.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2407_05159

/-! ### Section 2: Functional Basis Representation and Least-Squares Smoothing -/

section BasisRepresentation

variable {n_B h n : ℕ}

/-- The $L^2([a, b])$ inner product $\langle f, g \rangle = \int_a^b f(s) g(s)\,ds$ on a compact
interval $T = [a, b]$ (Section 2, p. 2). -/
noncomputable def l2InnerProduct (a b : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∫ s in a..b, f s * g s

theorem l2InnerProduct_def (a b : ℝ) (f g : ℝ → ℝ) :
    l2InnerProduct a b f g = ∫ s in a..b, f s * g s := rfl

/-- Symmetry of the $L^2([a, b])$ inner product. -/
theorem l2InnerProduct_comm (a b : ℝ) (f g : ℝ → ℝ) :
    l2InnerProduct a b f g = l2InnerProduct a b g f := by
  simp only [l2InnerProduct_def, mul_comm]

/-- Self-inner product $\langle f, f \rangle = \int_a^b f(s)^2\,ds$ is nonnegative for $a \le b$. -/
theorem l2InnerProduct_self_nonneg {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    0 ≤ l2InnerProduct a b f f :=
  intervalIntegral.integral_nonneg hab fun s _ ↦ mul_self_nonneg (f s)

/-- Finite basis expansion $x(t) = \sum_{k=1}^{n_{\mathcal{B}}} c_k \phi_k(t)$ of a single curve
in terms of basis functions $\phi : \mathrm{Fin}\, n_{\mathcal{B}} \to \mathbb{R} \to \mathbb{R}$
and coefficient vector $c \in \mathbb{R}^{n_{\mathcal{B}}}$, expressed via
`MeasureTheory.l2Approx`. -/
def basisExpansion (φ : Fin n_B → ℝ → ℝ) (c : Fin n_B → ℝ) (t : ℝ) : ℝ :=
  MeasureTheory.l2Approx φ c t

theorem basisExpansion_def (φ : Fin n_B → ℝ → ℝ) (c : Fin n_B → ℝ) (t : ℝ) :
    basisExpansion φ c t = ∑ k : Fin n_B, c k * φ k t :=
  MeasureTheory.l2Approx_def φ c t

/-- Sample curve expansion $x_j(t) = \sum_{k=1}^{n_{\mathcal{B}}} c_k^j \phi_k(t)$ for curve index
$j \in \{1, \dots, n\}$ and coefficient matrix
$\mathbf{C} \in \mathbb{R}^{n_{\mathcal{B}} \times n}$ (Section 2, p. 2). -/
def sampleBasisExpansion (φ : Fin n_B → ℝ → ℝ) (C : Matrix (Fin n_B) (Fin n) ℝ)
    (j : Fin n) (t : ℝ) : ℝ :=
  MeasureTheory.l2Approx φ (fun k ↦ C k j) t

theorem sampleBasisExpansion_def (φ : Fin n_B → ℝ → ℝ) (C : Matrix (Fin n_B) (Fin n) ℝ)
    (j : Fin n) (t : ℝ) :
    sampleBasisExpansion φ C j t = ∑ k : Fin n_B, C k j * φ k t :=
  MeasureTheory.l2Approx_def φ (fun k ↦ C k j) t

/-- The basis evaluation matrix $\boldsymbol{\Phi} \in \mathbb{R}^{n_{\mathcal{B}} \times h}$ with
entries $\Phi_{k, i} = \phi_k(t_i)$ at observation time points
$t_1, \dots, t_h \in T$ (Section 2, p. 2). -/
def basisEvalMatrix (φ : Fin n_B → ℝ → ℝ) (t : Fin h → ℝ) :
    Matrix (Fin n_B) (Fin h) ℝ :=
  Matrix.of fun k i ↦ φ k (t i)

@[simp]
theorem basisEvalMatrix_apply (φ : Fin n_B → ℝ → ℝ) (t : Fin h → ℝ)
    (k : Fin n_B) (i : Fin h) :
    basisEvalMatrix φ t k i = φ k (t i) := rfl

/-- Evaluating $(\boldsymbol{\Phi}^{\mathsf{T}} \mathbf{C})_{i, j}$ yields the $j$-th sample basis
expansion $x_j(t_i)$ at observation point $t_i$. -/
theorem transpose_basisEvalMatrix_mul_apply (φ : Fin n_B → ℝ → ℝ) (t : Fin h → ℝ)
    (C : Matrix (Fin n_B) (Fin n) ℝ) (i : Fin h) (j : Fin n) :
    ((basisEvalMatrix φ t)ᵀ * C) i j = sampleBasisExpansion φ C j (t i) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, basisEvalMatrix_apply,
    sampleBasisExpansion_def, mul_comm]

/-- Discrete noisy observation matrix $\mathbf{Y} \in \mathbb{R}^{h \times n}$ with entries
$y_{i, j} = x_j(t_i) + \epsilon_i^j$ (Section 2, p. 2). -/
def observedDataMatrix (φ : Fin n_B → ℝ → ℝ) (t : Fin h → ℝ)
    (C : Matrix (Fin n_B) (Fin n) ℝ) (ε : Matrix (Fin h) (Fin n) ℝ) :
    Matrix (Fin h) (Fin n) ℝ :=
  (basisEvalMatrix φ t)ᵀ * C + ε

@[simp]
theorem observedDataMatrix_apply (φ : Fin n_B → ℝ → ℝ) (t : Fin h → ℝ)
    (C : Matrix (Fin n_B) (Fin n) ℝ) (ε : Matrix (Fin h) (Fin n) ℝ)
    (i : Fin h) (j : Fin n) :
    observedDataMatrix φ t C ε i j = sampleBasisExpansion φ C j (t i) + ε i j := by
  rw [observedDataMatrix, Matrix.add_apply, transpose_basisEvalMatrix_mul_apply]

end BasisRepresentation

/-! ### Equations (1)–(2): Unpenalized Least-Squares Estimation -/

section LeastSquaresEstimation

variable {m n n_B h : ℕ}

/-- Squared Euclidean / Frobenius norm $\|A\|_2^2 = \sum_{i, j} A_{i, j}^2$ of a real matrix. -/
def matrixSqNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, (A i j) ^ 2

theorem matrixSqNorm_def {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    matrixSqNorm A = ∑ i : ι, ∑ j : κ, (A i j) ^ 2 := rfl

/-- Nonnegativity of the squared matrix norm $\|A\|_2^2 \ge 0$. -/
theorem matrixSqNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    0 ≤ matrixSqNorm A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem matrixSqNorm_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    matrixSqNorm (0 : Matrix ι κ ℝ) = 0 := by
  simp [matrixSqNorm_def]

/-- The squared matrix norm vanishes if and only if the matrix is zero. -/
theorem matrixSqNorm_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    matrixSqNorm A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact matrixSqNorm_zero⟩
  ext i j
  have hi : ∑ k : κ, (A i k) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp h i
      (Finset.mem_univ i)
  have hij : (A i j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hi j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hij

/-- Trace representation of the squared Frobenius norm:
$\|A\|_2^2 = \mathrm{tr}(A^{\mathsf{T}} A)$. -/
theorem matrixSqNorm_eq_trace_transpose_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) :
    matrixSqNorm A = Matrix.trace (Aᵀ * A) := by
  rw [matrixSqNorm_def, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.diag_apply, Matrix.mul_apply, sq]

/-- Columnwise decomposition of the squared Frobenius norm:
$\|A\|_2^2 = \sum_j \sum_i A_{i, j}^2$. -/
theorem matrixSqNorm_eq_sum_col {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    matrixSqNorm A = ∑ j : κ, ∑ i : ι, (A i j) ^ 2 :=
  Finset.sum_comm

/-- The unpenalized least-squares objective
$\|\mathbf{Y} - \boldsymbol{\Phi}^{\mathsf{T}} \mathbf{C}\|_2^2$ (Section 2, p. 2). -/
def leastSquaresObjective (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) (C : Matrix (Fin n_B) (Fin n) ℝ) : ℝ :=
  matrixSqNorm (Y - Φᵀ * C)

theorem leastSquaresObjective_def (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) (C : Matrix (Fin n_B) (Fin n) ℝ) :
    leastSquaresObjective Φ Y C = matrixSqNorm (Y - Φᵀ * C) := rfl

theorem leastSquaresObjective_nonneg (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) (C : Matrix (Fin n_B) (Fin n) ℝ) :
    0 ≤ leastSquaresObjective Φ Y C :=
  matrixSqNorm_nonneg _

/-- Columnwise decomposition bridging `leastSquaresObjective` to
`ProbabilityTheory.olsObjective Φᵀ`. -/
theorem leastSquaresObjective_eq_sum_olsObjective (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) (C : Matrix (Fin n_B) (Fin n) ℝ) :
    leastSquaresObjective Φ Y C =
      ∑ j : Fin n, ProbabilityTheory.olsObjective Φᵀ (fun i ↦ Y i j) (fun k ↦ C k j) := by
  rw [leastSquaresObjective_def, matrixSqNorm_eq_sum_col]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Closed-form least-squares coefficient estimator (Equation 1):
$\hat{\mathbf{C}} = (\boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}})^{-1}
  \boldsymbol{\Phi}\mathbf{Y}$. -/
noncomputable def lsCoeffEstimator (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) : Matrix (Fin n_B) (Fin n) ℝ :=
  (Φ * Φᵀ)⁻¹ * Φ * Y

theorem lsCoeffEstimator_def (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) :
    lsCoeffEstimator Φ Y = (Φ * Φᵀ)⁻¹ * Φ * Y := rfl

/-- Closed-form least-squares fitted value matrix (Equation 2):
$\hat{\mathbf{Y}} = \boldsymbol{\Phi}^{\mathsf{T}} \hat{\mathbf{C}}$. -/
noncomputable def lsFittedMatrix (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) : Matrix (Fin h) (Fin n) ℝ :=
  Φᵀ * lsCoeffEstimator Φ Y

/-- Equation (2) expanded form:
$\hat{\mathbf{Y}} = \boldsymbol{\Phi}^{\mathsf{T}} \hat{\mathbf{C}} =
  \boldsymbol{\Phi}^{\mathsf{T}}(\boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}})^{-1}
  \boldsymbol{\Phi}\mathbf{Y}$. -/
theorem lsFittedMatrix_eq (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) :
    lsFittedMatrix Φ Y = Φᵀ * (Φ * Φᵀ)⁻¹ * Φ * Y := by
  simp [lsFittedMatrix, lsCoeffEstimator, Matrix.mul_assoc]

/-- Identity bridging $\boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}}$ to
`ProbabilityTheory.gramMatrix Φᵀ`. -/
private theorem mul_transpose_eq_gramMatrix (Φ : Matrix (Fin n_B) (Fin h) ℝ) :
    Φ * Φᵀ = ProbabilityTheory.gramMatrix Φᵀ := by
  simp [ProbabilityTheory.gramMatrix_def]

/-- For every evaluation matrix $\boldsymbol{\Phi}$,
$\boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}}$ is symmetric (`IsHermitian`). -/
theorem isHermitian_mul_transpose (Φ : Matrix (Fin n_B) (Fin h) ℝ) :
    (Φ * Φᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- For every evaluation matrix $\boldsymbol{\Phi}$,
$\boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}}$ is positive semidefinite. -/
theorem posSemidef_mul_transpose (Φ : Matrix (Fin n_B) (Fin h) ℝ) :
    (Φ * Φᵀ).PosSemidef := by
  rw [mul_transpose_eq_gramMatrix]
  exact ProbabilityTheory.gramMatrix_posSemidef Φᵀ

/-- Full-row-rank equivalence: $\boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}}$ is symmetric
positive definite if and only if $\boldsymbol{\Phi}^{\mathsf{T}}$ has injective `mulVec`
($\mathrm{rank}(\boldsymbol{\Phi}) = n_{\mathcal{B}}$). -/
theorem posDef_mul_transpose_iff_injective (Φ : Matrix (Fin n_B) (Fin h) ℝ) :
    (Φ * Φᵀ).PosDef ↔ Function.Injective Φᵀ.mulVec := by
  rw [mul_transpose_eq_gramMatrix]
  exact ProbabilityTheory.posDef_gramMatrix_iff_injective Φᵀ

/-- Invertibility of $\det(\boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}})$ holds if and only if
$\boldsymbol{\Phi}^{\mathsf{T}}$ has injective `mulVec`. -/
theorem isUnit_det_mul_transpose_iff_injective (Φ : Matrix (Fin n_B) (Fin h) ℝ) :
    IsUnit (Φ * Φᵀ).det ↔ Function.Injective Φᵀ.mulVec := by
  rw [mul_transpose_eq_gramMatrix]
  exact ProbabilityTheory.isUnit_det_gramMatrix_iff_injective Φᵀ

/-- Full row rank $\mathrm{rank}(\boldsymbol{\Phi}) = n_{\mathcal{B}}$
(`Function.Injective Φᵀ.mulVec`) forces the sample-size condition $n_{\mathcal{B}} \le h$
(Section 2, line 168). -/
theorem card_le_of_injective_transpose_mulVec {Φ : Matrix (Fin n_B) (Fin h) ℝ}
    (hΦ : Function.Injective Φᵀ.mulVec) : n_B ≤ h := by
  have hlin : Function.Injective (Matrix.toLin' Φᵀ) := hΦ
  have hrank := LinearMap.finrank_range_of_inj hlin
  have hle := Submodule.finrank_le (LinearMap.range (Matrix.toLin' Φᵀ))
  simpa [Module.finrank_fin_fun] using hrank.symm.trans_le hle

/-- Each column of `lsCoeffEstimator Φ Y` coincides with the multivariate OLS estimator
`ProbabilityTheory.multipleOlsEstimate Φᵀ`. -/
theorem lsCoeffEstimator_col_eq_multipleOlsEstimate (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) (j : Fin n) :
    (fun k ↦ lsCoeffEstimator Φ Y k j) =
      ProbabilityTheory.multipleOlsEstimate Φᵀ (fun i ↦ Y i j) := by
  ext k
  have hassoc : ((Φ * Φᵀ)⁻¹ * Φ * Y) k j = ((Φ * Φᵀ)⁻¹ * (Φ * Y)) k j := by
    rw [Matrix.mul_assoc]
  rw [lsCoeffEstimator_def, hassoc, ProbabilityTheory.multipleOlsEstimate_apply,
    ProbabilityTheory.gramMatrix_def]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Normal equation satisfied by $\hat{\mathbf{C}}$ (Equation 1) when $\boldsymbol{\Phi}$ has full
row rank:
$(\boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}}) \hat{\mathbf{C}} =
  \boldsymbol{\Phi}\mathbf{Y}$. -/
theorem mul_transpose_mul_lsCoeffEstimator {Φ : Matrix (Fin n_B) (Fin h) ℝ}
    (hΦ : Function.Injective Φᵀ.mulVec) (Y : Matrix (Fin h) (Fin n) ℝ) :
    (Φ * Φᵀ) * lsCoeffEstimator Φ Y = Φ * Y := by
  have hdet : IsUnit (Φ * Φᵀ).det := (isUnit_det_mul_transpose_iff_injective Φ).mpr hΦ
  rw [lsCoeffEstimator_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Global optimality of $\hat{\mathbf{C}}$ (Equation 1) under full row rank of
$\boldsymbol{\Phi}$. -/
theorem leastSquaresObjective_lsCoeffEstimator_le {Φ : Matrix (Fin n_B) (Fin h) ℝ}
    (hΦ : Function.Injective Φᵀ.mulVec) (Y : Matrix (Fin h) (Fin n) ℝ)
    (C : Matrix (Fin n_B) (Fin n) ℝ) :
    leastSquaresObjective Φ Y (lsCoeffEstimator Φ Y) ≤ leastSquaresObjective Φ Y C := by
  have hdet : IsUnit (ProbabilityTheory.gramMatrix Φᵀ).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective Φᵀ).mpr hΦ
  rw [leastSquaresObjective_eq_sum_olsObjective, leastSquaresObjective_eq_sum_olsObjective]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [lsCoeffEstimator_col_eq_multipleOlsEstimate]
  exact ProbabilityTheory.olsObjective_multipleOlsEstimate_le hdet (fun i ↦ Y i j) (fun k ↦ C k j)

/-- Strict uniqueness of the least-squares coefficient estimator $\hat{\mathbf{C}}$ (Equation 1)
under full row rank of $\boldsymbol{\Phi}$. -/
theorem leastSquaresObjective_le_iff_eq_lsCoeffEstimator {Φ : Matrix (Fin n_B) (Fin h) ℝ}
    (hΦ : Function.Injective Φᵀ.mulVec) (Y : Matrix (Fin h) (Fin n) ℝ)
    (C : Matrix (Fin n_B) (Fin n) ℝ) :
    leastSquaresObjective Φ Y C ≤ leastSquaresObjective Φ Y (lsCoeffEstimator Φ Y) ↔
      C = lsCoeffEstimator Φ Y := by
  refine ⟨fun hle ↦ ?_, fun heq ↦ by subst heq; exact le_rfl⟩
  have hdet : IsUnit (ProbabilityTheory.gramMatrix Φᵀ).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective Φᵀ).mpr hΦ
  have hnorm : ∀ j : Fin n,
      ProbabilityTheory.gramMatrix Φᵀ *ᵥ (fun k ↦ lsCoeffEstimator Φ Y k j) =
        Φᵀᵀ *ᵥ (fun i ↦ Y i j) := fun j ↦ by
    rw [lsCoeffEstimator_col_eq_multipleOlsEstimate]
    exact ProbabilityTheory.gramMatrix_mulVec_multipleOlsEstimate hdet (fun i ↦ Y i j)
  have hexcess : leastSquaresObjective Φ Y C =
      leastSquaresObjective Φ Y (lsCoeffEstimator Φ Y) +
        ∑ j : Fin n, ∑ i : Fin h, (Φᵀ *ᵥ (fun k ↦ C k j - lsCoeffEstimator Φ Y k j)) i ^ 2 := by
    rw [leastSquaresObjective_eq_sum_olsObjective, leastSquaresObjective_eq_sum_olsObjective,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact ProbabilityTheory.olsObjective_eq_add_of_normalEq (hnorm j) (fun k ↦ C k j)
  have hzero : ∑ j : Fin n, ∑ i : Fin h,
      (Φᵀ *ᵥ (fun k ↦ C k j - lsCoeffEstimator Φ Y k j)) i ^ 2 = 0 := by
    have hnonneg : 0 ≤ ∑ j : Fin n, ∑ i : Fin h,
        (Φᵀ *ᵥ (fun k ↦ C k j - lsCoeffEstimator Φ Y k j)) i ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  ext k j
  have hj : ∑ i : Fin h, (Φᵀ *ᵥ (fun r ↦ C r j - lsCoeffEstimator Φ Y r j)) i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
      hzero j (Finset.mem_univ j)
  have hvec : Φᵀ *ᵥ (fun r ↦ C r j - lsCoeffEstimator Φ Y r j) = 0 := by
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hj i
      (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  have hdiff : (fun r ↦ C r j - lsCoeffEstimator Φ Y r j) = 0 :=
    hΦ (by simpa only [Matrix.mulVec_zero] using hvec)
  exact sub_eq_zero.mp (congrFun hdiff k)

end LeastSquaresEstimation

/-! ### Section 2.1: Order-$m$ and Differential-Operator Roughness Penalties (Equations 3–6) -/

section RoughnessPenaltyOperators

variable {n_B : ℕ}

/-- Order-$m$ derivative roughness penalty (Equation 3):
$\mathrm{PEN}_m(x) = \int_a^b [D^m x(s)]^2\,ds$. -/
noncomputable def roughnessPenaltyOrder (a b : ℝ) (m : ℕ) (x : ℝ → ℝ) : ℝ :=
  ∫ s in a..b, (iteratedDeriv m x s) ^ 2

theorem roughnessPenaltyOrder_def (a b : ℝ) (m : ℕ) (x : ℝ → ℝ) :
    roughnessPenaltyOrder a b m x = ∫ s in a..b, (iteratedDeriv m x s) ^ 2 := rfl

/-- Nonnegativity of $\mathrm{PEN}_m(x)$ on $a \le b$. -/
theorem roughnessPenaltyOrder_nonneg {a b : ℝ} (hab : a ≤ b) (m : ℕ) (x : ℝ → ℝ) :
    0 ≤ roughnessPenaltyOrder a b m x :=
  intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _

/-- If $D^m x \equiv 0$ on $[a, b]$ (e.g., $x$ is a polynomial of order $m$, degree $< m$), then
$\mathrm{PEN}_m(x) = 0$ (Section 2.1, line 188). -/
theorem roughnessPenaltyOrder_eq_zero_of_iteratedDeriv_eq_zero {a b : ℝ} (m : ℕ) {x : ℝ → ℝ}
    (hx : ∀ s, iteratedDeriv m x s = 0) :
    roughnessPenaltyOrder a b m x = 0 := by
  simp [roughnessPenaltyOrder_def, hx]

/-- Linear differential operator $L$ of order $m$ (Section 2.1, p. 3):
$L x(t) = \sum_{l=0}^{m-1} \alpha_l(t) D^l x(t) + D^m x(t)$. -/
noncomputable def linearDiffOp (m : ℕ) (α : Fin m → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∑ l : Fin m, α l t * iteratedDeriv l.val x t) + iteratedDeriv m x t

theorem linearDiffOp_def (m : ℕ) (α : Fin m → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    linearDiffOp m α x t =
      (∑ l : Fin m, α l t * iteratedDeriv l.val x t) + iteratedDeriv m x t := rfl

/-- General differential-operator roughness penalty (Equation 4):
$\mathrm{PEN}_L(x) = \int_a^b [L x(s)]^2\,ds$. -/
noncomputable def roughnessPenaltyL (a b : ℝ) (m : ℕ) (α : Fin m → ℝ → ℝ) (x : ℝ → ℝ) : ℝ :=
  ∫ s in a..b, (linearDiffOp m α x s) ^ 2

theorem roughnessPenaltyL_def (a b : ℝ) (m : ℕ) (α : Fin m → ℝ → ℝ) (x : ℝ → ℝ) :
    roughnessPenaltyL a b m α x = ∫ s in a..b, (linearDiffOp m α x s) ^ 2 := rfl

/-- Nonnegativity of $\mathrm{PEN}_L(x)$ on $a \le b$. -/
theorem roughnessPenaltyL_nonneg {a b : ℝ} (hab : a ≤ b) (m : ℕ)
    (α : Fin m → ℝ → ℝ) (x : ℝ → ℝ) :
    0 ≤ roughnessPenaltyL a b m α x :=
  intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _

/-- With $\alpha_0(t) = \dots = \alpha_{m-1}(t) = 0$, the differential operator $L x$ reduces to
$D^m x$ (Section 2.1, line 205). -/
@[simp]
theorem linearDiffOp_zero_coeffs (m : ℕ) (x : ℝ → ℝ) (t : ℝ) :
    linearDiffOp m 0 x t = iteratedDeriv m x t := by
  simp [linearDiffOp_def]

/-- $\mathrm{PEN}_m(x)$ is the special case of $\mathrm{PEN}_L(x)$ with
$\alpha_0(t) = \dots = \alpha_{m-1}(t) = 0$ and $\alpha_m(t) = 1$ (Section 2.1, line 205). -/
@[simp]
theorem roughnessPenaltyL_zero_coeffs (a b : ℝ) (m : ℕ) (x : ℝ → ℝ) :
    roughnessPenaltyL a b m 0 x = roughnessPenaltyOrder a b m x := by
  simp [roughnessPenaltyL_def, roughnessPenaltyOrder_def]

/-- Order-$l$ derivative roughness penalty matrix
$\mathbf{R}_l \in \mathbb{R}^{n_{\mathcal{B}} \times n_{\mathcal{B}}}$ (Equation 6):
$(r_l)_{i, j} = \int_a^b D^l \phi_i(s)\, D^l \phi_j(s)\,ds$, defined via the canonical
$L^2([a, b])$ Gram matrix `MeasureTheory.gramMatrix`. -/
noncomputable def roughnessMatrix (a b : ℝ) (l : ℕ) (φ : Fin n_B → ℝ → ℝ) :
    Matrix (Fin n_B) (Fin n_B) ℝ :=
  MeasureTheory.gramMatrix a b (fun i ↦ iteratedDeriv l (φ i))

theorem roughnessMatrix_def (a b : ℝ) (l : ℕ) (φ : Fin n_B → ℝ → ℝ) :
    roughnessMatrix a b l φ = MeasureTheory.gramMatrix a b (fun i ↦ iteratedDeriv l (φ i)) := rfl

/-- Entrywise formula for $\mathbf{R}_l$ (Equation 6). -/
@[simp]
theorem roughnessMatrix_apply (a b : ℝ) (l : ℕ) (φ : Fin n_B → ℝ → ℝ) (i j : Fin n_B) :
    roughnessMatrix a b l φ i j =
      ∫ s in a..b, iteratedDeriv l (φ i) s * iteratedDeriv l (φ j) s :=
  MeasureTheory.gramMatrix_apply a b (fun k ↦ iteratedDeriv l (φ k)) i j

/-- Symmetry of the order-$l$ roughness penalty matrix $\mathbf{R}_l$. -/
@[simp]
theorem roughnessMatrix_transpose (a b : ℝ) (l : ℕ) (φ : Fin n_B → ℝ → ℝ) :
    (roughnessMatrix a b l φ)ᵀ = roughnessMatrix a b l φ :=
  MeasureTheory.gramMatrix_transpose a b _

/-- Hermiticity of the order-$l$ roughness penalty matrix $\mathbf{R}_l$ over $\mathbb{R}$. -/
theorem roughnessMatrix_isHermitian (a b : ℝ) (l : ℕ) (φ : Fin n_B → ℝ → ℝ) :
    (roughnessMatrix a b l φ).IsHermitian :=
  MeasureTheory.gramMatrix_isHermitian a b _

/-- Positive semidefiniteness of $\mathbf{R}_l$ for $a \le b$ when $D^l \phi_i$ are continuous on
$[a, b]$ (used in the proof of Proposition 1, line 288). -/
theorem roughnessMatrix_posSemidef {a b : ℝ} (hab : a ≤ b) (l : ℕ)
    {φ : Fin n_B → ℝ → ℝ}
    (hφ : ∀ i, ContinuousOn (iteratedDeriv l (φ i)) (Set.Icc a b)) :
    (roughnessMatrix a b l φ).PosSemidef :=
  MeasureTheory.gramMatrix_posSemidef hab hφ

/-- Quadratic form identity for $\mathbf{R}_l$:
$\mathbf{c}^{\mathsf{T}} \mathbf{R}_l \mathbf{c} =
  \int_a^b \left(\sum_i c_i D^l \phi_i(s)\right)^2 ds$. -/
theorem dotProduct_roughnessMatrix_mulVec_self {a b : ℝ} (hab : a ≤ b) (l : ℕ)
    {φ : Fin n_B → ℝ → ℝ}
    (hφ : ∀ i, ContinuousOn (iteratedDeriv l (φ i)) (Set.Icc a b))
    (c : Fin n_B → ℝ) :
    c ⬝ᵥ (roughnessMatrix a b l φ *ᵥ c) =
      ∫ s in a..b, (MeasureTheory.l2Approx (fun i ↦ iteratedDeriv l (φ i)) c s) ^ 2 :=
  MeasureTheory.dotProduct_gramMatrix_mulVec_self hab hφ c

/-- When $D^l\left(\sum_i c_i \phi_i\right) = \sum_i c_i D^l \phi_i$ on $[a, b]$, the quadratic
form $\mathbf{c}^{\mathsf{T}} \mathbf{R}_l \mathbf{c}$ equals the exact continuous roughness
penalty $\mathrm{PEN}_l\left(\sum_i c_i \phi_i\right)$ (Section 2.1, lines 214–219). -/
theorem dotProduct_roughnessMatrix_eq_roughnessPenaltyOrder {a b : ℝ} (hab : a ≤ b) (l : ℕ)
    {φ : Fin n_B → ℝ → ℝ}
    (hφ : ∀ i, ContinuousOn (iteratedDeriv l (φ i)) (Set.Icc a b))
    (c : Fin n_B → ℝ)
    (hlin : ∀ s, iteratedDeriv l (basisExpansion φ c) s =
      MeasureTheory.l2Approx (fun i ↦ iteratedDeriv l (φ i)) c s) :
    c ⬝ᵥ (roughnessMatrix a b l φ *ᵥ c) =
      roughnessPenaltyOrder a b l (basisExpansion φ c) := by
  rw [dotProduct_roughnessMatrix_mulVec_self hab l hφ c, roughnessPenaltyOrder_def]
  simp_rw [hlin]

/-- Constant-coefficient combined roughness matrix (Section 2.1, line 214):
$\mathbf{R}_L = \alpha_0 \mathbf{R}_0 + \alpha_1 \mathbf{R}_1 + \dots + \alpha_m \mathbf{R}_m$. -/
noncomputable def combinedRoughnessMatrix (a b : ℝ) (m : ℕ) (α : Fin (m + 1) → ℝ)
    (φ : Fin n_B → ℝ → ℝ) : Matrix (Fin n_B) (Fin n_B) ℝ :=
  ∑ l : Fin (m + 1), α l • roughnessMatrix a b l.val φ

theorem combinedRoughnessMatrix_isHermitian (a b : ℝ) (m : ℕ) (α : Fin (m + 1) → ℝ)
    (φ : Fin n_B → ℝ → ℝ) :
    (combinedRoughnessMatrix a b m α φ).IsHermitian := by
  unfold combinedRoughnessMatrix
  induction (Finset.univ : Finset (Fin (m + 1))) using Finset.induction_on with
  | empty => exact Matrix.isHermitian_zero
  | insert l s hl ih =>
    rw [Finset.sum_insert hl]
    exact ((roughnessMatrix_isHermitian a b l.val φ).smul (IsSelfAdjoint.all (α l))).add ih

/-- Single-parameter penalized least-squares objective (Equation 5):
$\|\mathbf{Y} - \boldsymbol{\Phi}^{\mathsf{T}}\mathbf{C}\|_2^2 +
  \lambda \mathrm{tr}(\mathbf{C}^{\mathsf{T}}\mathbf{R}_L\mathbf{C})$. -/
def singlePenalizedObjective {h n : ℕ} (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) (R_L : Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam : ℝ) (C : Matrix (Fin n_B) (Fin n) ℝ) : ℝ :=
  matrixSqNorm (Y - Φᵀ * C) + lam * Matrix.trace (Cᵀ * R_L * C)

end RoughnessPenaltyOperators

/-! ### Equations (7)–(9): Double-Penalized Least-Squares Problem and Closed-Form Solution -/

section DoublePenalizedLeastSquares

variable {n_B h n : ℕ}

/-- Trace identity expressing $\mathrm{tr}(\mathbf{C}^{\mathsf{T}} \mathbf{R} \mathbf{C})$ as
the sum of column quadratic forms
$\sum_{j=1}^n \mathbf{c}_j^{\mathsf{T}} \mathbf{R} \mathbf{c}_j$. -/
theorem trace_transpose_mul_mul_eq_sum_col (R : Matrix (Fin n_B) (Fin n_B) ℝ)
    (C : Matrix (Fin n_B) (Fin n) ℝ) :
    Matrix.trace (Cᵀ * R * C) =
      ∑ j : Fin n, (fun k ↦ C k j) ⬝ᵥ (R *ᵥ fun k ↦ C k j) := by
  rw [Matrix.mul_assoc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec]

/-- For any positive semidefinite matrix $\mathbf{R}$,
$\mathrm{tr}(\mathbf{C}^{\mathsf{T}} \mathbf{R} \mathbf{C}) \ge 0$. -/
theorem trace_transpose_mul_mul_nonneg {R : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hR : R.PosSemidef) (C : Matrix (Fin n_B) (Fin n) ℝ) :
    0 ≤ Matrix.trace (Cᵀ * R * C) := by
  rw [trace_transpose_mul_mul_eq_sum_col]
  exact Finset.sum_nonneg fun j _ ↦ hR.dotProduct_mulVec_nonneg (fun k ↦ C k j)

/-- For any positive definite matrix $\mathbf{H}$,
$\mathrm{tr}(\mathbf{D}^{\mathsf{T}} \mathbf{H} \mathbf{D}) = 0 \leftrightarrow
  \mathbf{D} = 0$. -/
theorem trace_transpose_mul_mul_eq_zero_iff_of_posDef {H : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hH : H.PosDef) (D : Matrix (Fin n_B) (Fin n) ℝ) :
    Matrix.trace (Dᵀ * H * D) = 0 ↔ D = 0 := by
  refine ⟨fun htr ↦ ?_, fun hD ↦ by subst hD; simp⟩
  rw [trace_transpose_mul_mul_eq_sum_col] at htr
  have hcol : ∀ j : Fin n, (fun k ↦ D k j) ⬝ᵥ (H *ᵥ fun k ↦ D k j) = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun m _ ↦ hH.posSemidef.dotProduct_mulVec_nonneg (fun k ↦ D k m))).mp
      htr j (Finset.mem_univ j)
  ext k j
  have hne : (fun r ↦ D r j) = 0 := by
    by_contra hnz
    exact (hH.dotProduct_mulVec_pos hnz).ne' (hcol j)
  exact congrFun hne k

/-- Double-penalized least-squares objective (Equation 7):
$\|\mathbf{Y} - \boldsymbol{\Phi}^{\mathsf{T}} \mathbf{C}\|_2^2 +
  \lambda_1 \mathrm{tr}(\mathbf{C}^{\mathsf{T}} \mathbf{R}_1 \mathbf{C}) +
  \lambda_2 \mathrm{tr}(\mathbf{C}^{\mathsf{T}} \mathbf{R}_2 \mathbf{C})$. -/
def doublePenalizedObjective (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) (R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₁ lam₂ : ℝ) (C : Matrix (Fin n_B) (Fin n) ℝ) : ℝ :=
  matrixSqNorm (Y - Φᵀ * C) +
    lam₁ * Matrix.trace (Cᵀ * R₁ * C) +
    lam₂ * Matrix.trace (Cᵀ * R₂ * C)

theorem doublePenalizedObjective_def (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) (R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₁ lam₂ : ℝ) (C : Matrix (Fin n_B) (Fin n) ℝ) :
    doublePenalizedObjective Φ Y R₁ R₂ lam₁ lam₂ C =
      matrixSqNorm (Y - Φᵀ * C) +
        lam₁ * Matrix.trace (Cᵀ * R₁ * C) +
        lam₂ * Matrix.trace (Cᵀ * R₂ * C) := rfl

/-- When $\lambda_1 = \lambda_2 = 0$, the double-penalized objective (Equation 7 / Equation 10)
reduces to the classic unpenalized least-squares objective (Footnote 1, p. 5). -/
@[simp]
theorem doublePenalizedObjective_zero_penalties (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) (R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ)
    (C : Matrix (Fin n_B) (Fin n) ℝ) :
    doublePenalizedObjective Φ Y R₁ R₂ 0 0 C = leastSquaresObjective Φ Y C := by
  simp [doublePenalizedObjective_def, leastSquaresObjective_def]

/-- When $\lambda_1 = 0$, the double-penalized objective reduces to the single-penalty objective
(Equation 5) on $\mathbf{R}_2$. -/
theorem doublePenalizedObjective_zero_first (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) (R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₂ : ℝ) (C : Matrix (Fin n_B) (Fin n) ℝ) :
    doublePenalizedObjective Φ Y R₁ R₂ 0 lam₂ C = singlePenalizedObjective Φ Y R₂ lam₂ C := by
  simp [doublePenalizedObjective_def, singlePenalizedObjective]

/-- Nonnegativity of the double-penalized objective for $\lambda_1, \lambda_2 \ge 0$ and positive
semidefinite penalty matrices $\mathbf{R}_1, \mathbf{R}_2$. -/
theorem doublePenalizedObjective_nonneg (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) {R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hR₁ : R₁.PosSemidef) (hR₂ : R₂.PosSemidef)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (C : Matrix (Fin n_B) (Fin n) ℝ) :
    0 ≤ doublePenalizedObjective Φ Y R₁ R₂ lam₁ lam₂ C := by
  unfold doublePenalizedObjective
  have h0 := matrixSqNorm_nonneg (Y - Φᵀ * C)
  have h1 := mul_nonneg hlam₁ (trace_transpose_mul_mul_nonneg hR₁ C)
  have h2 := mul_nonneg hlam₂ (trace_transpose_mul_mul_nonneg hR₂ C)
  linarith

/-- Normal-equation coefficient matrix for the double-penalized problem (Equations 8–9):
$\mathbf{H} = \boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}} +
  \lambda_1 \mathbf{R}_1 + \lambda_2 \mathbf{R}_2$. -/
def doublePenalizedSystemMatrix (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ) (lam₁ lam₂ : ℝ) :
    Matrix (Fin n_B) (Fin n_B) ℝ :=
  Φ * Φᵀ + lam₁ • R₁ + lam₂ • R₂

theorem doublePenalizedSystemMatrix_def (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ) (lam₁ lam₂ : ℝ) :
    doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂ = Φ * Φᵀ + lam₁ • R₁ + lam₂ • R₂ := rfl

@[simp]
theorem doublePenalizedSystemMatrix_zero_penalties (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ) :
    doublePenalizedSystemMatrix Φ R₁ R₂ 0 0 = Φ * Φᵀ := by
  simp [doublePenalizedSystemMatrix_def]

/-- Closed-form double-penalized coefficient estimator (Equation 8):
$\hat{\mathbf{C}} = (\boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}} +
  \lambda_1 \mathbf{R}_1 + \lambda_2 \mathbf{R}_2)^{-1}\boldsymbol{\Phi}\mathbf{Y}$. -/
noncomputable def doublePenalizedEstimator (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) (R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₁ lam₂ : ℝ) : Matrix (Fin n_B) (Fin n) ℝ :=
  (doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂)⁻¹ * Φ * Y

theorem doublePenalizedEstimator_def (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) (R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₁ lam₂ : ℝ) :
    doublePenalizedEstimator Φ Y R₁ R₂ lam₁ lam₂ =
      (Φ * Φᵀ + lam₁ • R₁ + lam₂ • R₂)⁻¹ * Φ * Y := rfl

/-- Closed-form double-penalized fitted matrix (Equation 9):
$\hat{\mathbf{Y}} = \boldsymbol{\Phi}^{\mathsf{T}}(\boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}} +
  \lambda_1 \mathbf{R}_1 + \lambda_2 \mathbf{R}_2)^{-1}\boldsymbol{\Phi}\mathbf{Y}$. -/
noncomputable def doublePenalizedFitted (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) (R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₁ lam₂ : ℝ) : Matrix (Fin h) (Fin n) ℝ :=
  Φᵀ * doublePenalizedEstimator Φ Y R₁ R₂ lam₁ lam₂

/-- Equation (9) expanded form:
$\hat{\mathbf{Y}} = \boldsymbol{\Phi}^{\mathsf{T}}(\boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}} +
  \lambda_1 \mathbf{R}_1 + \lambda_2 \mathbf{R}_2)^{-1}\boldsymbol{\Phi}\mathbf{Y}$. -/
theorem doublePenalizedFitted_eq (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) (R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ)
    (lam₁ lam₂ : ℝ) :
    doublePenalizedFitted Φ Y R₁ R₂ lam₁ lam₂ =
      Φᵀ * (Φ * Φᵀ + lam₁ • R₁ + lam₂ • R₂)⁻¹ * Φ * Y := by
  simp [doublePenalizedFitted, doublePenalizedEstimator_def, Matrix.mul_assoc]

@[simp]
theorem doublePenalizedEstimator_zero_penalties (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) (R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ) :
    doublePenalizedEstimator Φ Y R₁ R₂ 0 0 = lsCoeffEstimator Φ Y := by
  simp [doublePenalizedEstimator, lsCoeffEstimator]

@[simp]
theorem doublePenalizedFitted_zero_penalties (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) (R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ) :
    doublePenalizedFitted Φ Y R₁ R₂ 0 0 = lsFittedMatrix Φ Y := by
  simp [doublePenalizedFitted, lsFittedMatrix]

/-- Hermiticity (symmetry) of the double-penalized normal-equation matrix
$\mathbf{H} = \boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}} +
  \lambda_1 \mathbf{R}_1 + \lambda_2 \mathbf{R}_2$
when $\mathbf{R}_1$ and $\mathbf{R}_2$ are symmetric. -/
theorem doublePenalizedSystemMatrix_isHermitian (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    {R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hR₁ : R₁.IsHermitian) (hR₂ : R₂.IsHermitian) (lam₁ lam₂ : ℝ) :
    (doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂).IsHermitian :=
  ((isHermitian_mul_transpose Φ).add (hR₁.smul (IsSelfAdjoint.all lam₁))).add
    (hR₂.smul (IsSelfAdjoint.all lam₂))

/-- Positive semidefiniteness of
$\mathbf{H} = \boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}} +
  \lambda_1 \mathbf{R}_1 + \lambda_2 \mathbf{R}_2$
when $\mathbf{R}_1, \mathbf{R}_2$ are positive semidefinite and $\lambda_1, \lambda_2 \ge 0$. -/
theorem doublePenalizedSystemMatrix_posSemidef (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    {R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hR₁ : R₁.PosSemidef) (hR₂ : R₂.PosSemidef)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) :
    (doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂).PosSemidef :=
  ((posSemidef_mul_transpose Φ).add (hR₁.smul hlam₁)).add (hR₂.smul hlam₂)

/-- Positive definiteness of
$\mathbf{H} = \boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}} +
  \lambda_1 \mathbf{R}_1 + \lambda_2 \mathbf{R}_2$
under full row rank of $\boldsymbol{\Phi}$, positive semidefinite $\mathbf{R}_1, \mathbf{R}_2$, and
$\lambda_1, \lambda_2 \ge 0$. -/
theorem doublePenalizedSystemMatrix_posDef {Φ : Matrix (Fin n_B) (Fin h) ℝ}
    (hΦ : Function.Injective Φᵀ.mulVec)
    {R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hR₁ : R₁.PosSemidef) (hR₂ : R₂.PosSemidef)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) :
    (doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂).PosDef :=
  (((posDef_mul_transpose_iff_injective Φ).mpr hΦ).add_posSemidef (hR₁.smul hlam₁)).add_posSemidef
    (hR₂.smul hlam₂)

/-- When $\mathbf{H} = \boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}} +
  \lambda_1 \mathbf{R}_1 + \lambda_2 \mathbf{R}_2$
is positive definite, $\hat{\mathbf{C}}$ (Equation 8) satisfies the first-order optimality system
$\mathbf{H} \hat{\mathbf{C}} = \boldsymbol{\Phi}\mathbf{Y}$ (Section 2.1, line 234). -/
theorem doublePenalizedSystemMatrix_mul_estimator {Φ : Matrix (Fin n_B) (Fin h) ℝ}
    (Y : Matrix (Fin h) (Fin n) ℝ) {R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ}
    {lam₁ lam₂ : ℝ}
    (hH : (doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂).PosDef) :
    doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂ *
        doublePenalizedEstimator Φ Y R₁ R₂ lam₁ lam₂ =
      Φ * Y := by
  have hdet : IsUnit (doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  rw [doublePenalizedEstimator, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

private theorem trace_quad_add {M : Matrix (Fin n_B) (Fin n_B) ℝ} (hM : M.IsHermitian)
    (C₀ D : Matrix (Fin n_B) (Fin n) ℝ) :
    Matrix.trace ((C₀ + D)ᵀ * M * (C₀ + D)) =
      Matrix.trace (C₀ᵀ * M * C₀) + 2 * Matrix.trace (Dᵀ * (M * C₀)) +
        Matrix.trace (Dᵀ * M * D) := by
  have hMT : Mᵀ = M := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM
  have htr : Matrix.trace (C₀ᵀ * (M * D)) = Matrix.trace (Dᵀ * (M * C₀)) := by
    rw [← Matrix.trace_transpose (C₀ᵀ * (M * D)), Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hMT, Matrix.mul_assoc]
  have h1 : (C₀ + D)ᵀ * M * (C₀ + D) =
      C₀ᵀ * M * C₀ + Dᵀ * (M * C₀) + C₀ᵀ * (M * D) + Dᵀ * M * D := by
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [h1, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htr]
  ring

private theorem matrixSqNorm_sub_mul_add (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) (C₀ D : Matrix (Fin n_B) (Fin n) ℝ) :
    matrixSqNorm (Y - Φᵀ * (C₀ + D)) =
      matrixSqNorm (Y - Φᵀ * C₀) +
        2 * Matrix.trace (Dᵀ * ((Φ * Φᵀ) * C₀ - Φ * Y)) +
        Matrix.trace (Dᵀ * (Φ * Φᵀ) * D) := by
  rw [matrixSqNorm_eq_trace_transpose_mul, matrixSqNorm_eq_trace_transpose_mul]
  set E := Y - Φᵀ * C₀
  have hsub : Y - Φᵀ * (C₀ + D) = E - Φᵀ * D := by
    dsimp [E]
    rw [Matrix.mul_add, sub_sub]
  have hcross : Matrix.trace (Eᵀ * (Φᵀ * D)) =
      -Matrix.trace (Dᵀ * ((Φ * Φᵀ) * C₀ - Φ * Y)) := by
    have hT : Matrix.trace (Eᵀ * (Φᵀ * D)) = Matrix.trace (Dᵀ * (Φ * E)) := by
      rw [← Matrix.trace_transpose (Eᵀ * (Φᵀ * D)), Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    have hFE : Dᵀ * (Φ * E) = -(Dᵀ * ((Φ * Φᵀ) * C₀ - Φ * Y)) := by
      dsimp [E]
      simp only [Matrix.mul_sub, Matrix.mul_assoc, neg_sub]
    rw [hT, hFE, Matrix.trace_neg]
  have hexp : (E - Φᵀ * D)ᵀ * (E - Φᵀ * D) =
      Eᵀ * E - Eᵀ * (Φᵀ * D) - Dᵀ * (Φ * E) + Dᵀ * (Φ * Φᵀ) * D := by
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hDE : Matrix.trace (Dᵀ * (Φ * E)) = Matrix.trace (Eᵀ * (Φᵀ * D)) := by
    rw [← Matrix.trace_transpose (Eᵀ * (Φᵀ * D)), Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  rw [hsub, hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hDE, hcross]
  ring

/-- Exact quadratic perturbation expansion of `doublePenalizedObjective` around any coefficient
matrix $\mathbf{C}_0$ for symmetric penalty matrices $\mathbf{R}_1, \mathbf{R}_2$. -/
theorem doublePenalizedObjective_add_perturbation (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) {R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hR₁ : R₁.IsHermitian) (hR₂ : R₂.IsHermitian)
    (lam₁ lam₂ : ℝ) (C₀ D : Matrix (Fin n_B) (Fin n) ℝ) :
    doublePenalizedObjective Φ Y R₁ R₂ lam₁ lam₂ (C₀ + D) =
      doublePenalizedObjective Φ Y R₁ R₂ lam₁ lam₂ C₀ +
        2 * Matrix.trace (Dᵀ * (doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂ * C₀ - Φ * Y)) +
        Matrix.trace (Dᵀ * doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂ * D) := by
  rw [doublePenalizedObjective_def, doublePenalizedObjective_def,
    matrixSqNorm_sub_mul_add Φ Y C₀ D, trace_quad_add hR₁ C₀ D, trace_quad_add hR₂ C₀ D]
  have hlin : Matrix.trace (Dᵀ * (doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂ * C₀ - Φ * Y)) =
      Matrix.trace (Dᵀ * ((Φ * Φᵀ) * C₀ - Φ * Y)) +
        lam₁ * Matrix.trace (Dᵀ * (R₁ * C₀)) +
        lam₂ * Matrix.trace (Dᵀ * (R₂ * C₀)) := by
    have hsplit : Dᵀ * (doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂ * C₀ - Φ * Y) =
        Dᵀ * ((Φ * Φᵀ) * C₀ - Φ * Y) + lam₁ • (Dᵀ * (R₁ * C₀)) +
          lam₂ • (Dᵀ * (R₂ * C₀)) := by
      simp only [doublePenalizedSystemMatrix_def, Matrix.add_mul, Matrix.smul_mul,
        Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul]
      abel
    rw [hsplit, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
  have hq : Matrix.trace (Dᵀ * doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂ * D) =
      Matrix.trace (Dᵀ * (Φ * Φᵀ) * D) +
        lam₁ * Matrix.trace (Dᵀ * R₁ * D) +
        lam₂ * Matrix.trace (Dᵀ * R₂ * D) := by
    have hsplit : Dᵀ * doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂ * D =
        Dᵀ * (Φ * Φᵀ) * D + lam₁ • (Dᵀ * R₁ * D) + lam₂ • (Dᵀ * R₂ * D) := by
      simp only [doublePenalizedSystemMatrix_def, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hsplit, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
  rw [hlin, hq]
  ring

/-- **Completion of the square around any first-order optimality solution** (Equations 7–8):
if $\mathbf{H} \mathbf{C}_0 = \boldsymbol{\Phi} \mathbf{Y}$, then for every
$\mathbf{C} \in \mathbb{R}^{n_{\mathcal{B}} \times n}$,
$\mathcal{J}(\mathbf{C}) = \mathcal{J}(\mathbf{C}_0) +
  \mathrm{tr}\!\left((\mathbf{C} - \mathbf{C}_0)^{\mathsf{T}} \mathbf{H}
  (\mathbf{C} - \mathbf{C}_0)\right)$. -/
theorem doublePenalizedObjective_eq_add_of_normalEq (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) {R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hR₁ : R₁.IsHermitian) (hR₂ : R₂.IsHermitian)
    (lam₁ lam₂ : ℝ) {C₀ : Matrix (Fin n_B) (Fin n) ℝ}
    (hC₀ : doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂ * C₀ = Φ * Y)
    (C : Matrix (Fin n_B) (Fin n) ℝ) :
    doublePenalizedObjective Φ Y R₁ R₂ lam₁ lam₂ C =
      doublePenalizedObjective Φ Y R₁ R₂ lam₁ lam₂ C₀ +
        Matrix.trace ((C - C₀)ᵀ * doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂ * (C - C₀)) := by
  have hdecomp : C = C₀ + (C - C₀) := (add_sub_cancel C₀ C).symm
  conv_lhs => rw [hdecomp]
  rw [doublePenalizedObjective_add_perturbation Φ Y hR₁ hR₂ lam₁ lam₂ C₀ (C - C₀), hC₀,
    sub_self, Matrix.mul_zero, Matrix.trace_zero, mul_zero, add_zero]

/-- **Global optimality of the double-penalized closed-form estimator $\hat{\mathbf{C}}$**
(Equations 7–8): when $\mathbf{R}_1, \mathbf{R}_2$ are symmetric and
$\mathbf{H} = \boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}} +
  \lambda_1 \mathbf{R}_1 + \lambda_2 \mathbf{R}_2$
is positive definite, $\hat{\mathbf{C}} = \mathbf{H}^{-1}\boldsymbol{\Phi}\mathbf{Y}$ globally
minimizes `doublePenalizedObjective`. -/
theorem doublePenalizedObjective_estimator_le (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) {R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hR₁ : R₁.IsHermitian) (hR₂ : R₂.IsHermitian)
    (lam₁ lam₂ : ℝ)
    (hH : (doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂).PosDef)
    (C : Matrix (Fin n_B) (Fin n) ℝ) :
    doublePenalizedObjective Φ Y R₁ R₂ lam₁ lam₂
        (doublePenalizedEstimator Φ Y R₁ R₂ lam₁ lam₂) ≤
      doublePenalizedObjective Φ Y R₁ R₂ lam₁ lam₂ C := by
  rw [doublePenalizedObjective_eq_add_of_normalEq Φ Y hR₁ hR₂ lam₁ lam₂
    (doublePenalizedSystemMatrix_mul_estimator Y hH) C]
  exact le_add_of_nonneg_right (trace_transpose_mul_mul_nonneg hH.posSemidef _)

/-- **Strict uniqueness of the double-penalized minimizer $\hat{\mathbf{C}}$** (Equations 7–8):
under symmetric $\mathbf{R}_1, \mathbf{R}_2$ and positive definite
$\mathbf{H} = \boldsymbol{\Phi}\boldsymbol{\Phi}^{\mathsf{T}} +
  \lambda_1 \mathbf{R}_1 + \lambda_2 \mathbf{R}_2$,
$\hat{\mathbf{C}} = \mathbf{H}^{-1}\boldsymbol{\Phi}\mathbf{Y}$ is the unique global minimizer of
Equation (7). -/
theorem doublePenalizedObjective_le_iff_eq_estimator (Φ : Matrix (Fin n_B) (Fin h) ℝ)
    (Y : Matrix (Fin h) (Fin n) ℝ) {R₁ R₂ : Matrix (Fin n_B) (Fin n_B) ℝ}
    (hR₁ : R₁.IsHermitian) (hR₂ : R₂.IsHermitian)
    (lam₁ lam₂ : ℝ)
    (hH : (doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂).PosDef)
    (C : Matrix (Fin n_B) (Fin n) ℝ) :
    doublePenalizedObjective Φ Y R₁ R₂ lam₁ lam₂ C ≤
        doublePenalizedObjective Φ Y R₁ R₂ lam₁ lam₂
          (doublePenalizedEstimator Φ Y R₁ R₂ lam₁ lam₂) ↔
      C = doublePenalizedEstimator Φ Y R₁ R₂ lam₁ lam₂ := by
  refine ⟨fun hle ↦ ?_, fun heq ↦ by subst heq; exact le_rfl⟩
  have hexcess := doublePenalizedObjective_eq_add_of_normalEq Φ Y hR₁ hR₂ lam₁ lam₂
    (doublePenalizedSystemMatrix_mul_estimator Y hH) C
  have hnonneg := trace_transpose_mul_mul_nonneg hH.posSemidef
    (C - doublePenalizedEstimator Φ Y R₁ R₂ lam₁ lam₂)
  have htr : Matrix.trace
      ((C - doublePenalizedEstimator Φ Y R₁ R₂ lam₁ lam₂)ᵀ *
        doublePenalizedSystemMatrix Φ R₁ R₂ lam₁ lam₂ *
        (C - doublePenalizedEstimator Φ Y R₁ R₂ lam₁ lam₂)) = 0 := by
    linarith
  exact sub_eq_zero.mp ((trace_transpose_mul_mul_eq_zero_iff_of_posDef hH _).mp htr)

end DoublePenalizedLeastSquares

end Papers.arxiv_2407_05159
