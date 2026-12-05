module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajasekhar Anguluri, "Resilient
   Infrastructure Network: Sparse Edge Change Identification via L1-Regularized Least Squares",
   arXiv:2409.08304 (v1), https://arxiv.org/abs/2409.08304. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DuplicationMatrix
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2409_08304.NetworkModel

/-!
# Matrix Error-in-Variables Model, Duplication-Elimination Vectorization, and Reduced EIV Form

This module formalizes Section III of
Rajasekhar Anguluri, *Resilient Infrastructure Network: Sparse Edge Change Identification via
$\ell_1$-Regularized Least Squares* (`arXiv:2409.08304v1`) using canonical `Matrix.vec`,
`Matrix.HalfVecIdx`, `Matrix.vech`, `Matrix.duplicationMatrix`, and `Matrix.eliminationMatrix`:

1. **Matrix equilibrium and matrix error-in-variables (EIV) model (Section III)**:
   discrete-time horizon matrices $U_T, F_T, \tilde{U}_T, \tilde{F}_T, \Delta U_T, \Delta F_T \in
   \mathbb{R}^{n \times T}$, the matrix equilibrium Equation (4)
   $F_T = (L_0 + \Delta L) U_T$, the matrix EIV Equation (5)
   $\tilde{F}_T + \Delta F_T = (L_0 + \Delta L)(\tilde{U}_T + \Delta U_T)$, the matrix counting
   norm $\|\Delta L\|_0$ (Assumption III.1), entrywise $\ell_1$
   norm $\|\Delta L\|_1$, Frobenius norm $\|A\|_F = \sqrt{\mathrm{tr}(A A^\top)}$, and the naive
   sparse TLS optimization Equation (6).
2. **Kronecker vectorization, half-vectorization, and duplication/elimination matrices
   (Section III-A)**:
   full Kronecker vectorization Equation (7), the
   $n(n+1)/2$-element canonical `Matrix.HalfVecIdx` and $n(n-1)/2$-element `StrictHalfVecIdx`,
   canonical Magnus–Neudecker duplication matrix `Matrix.duplicationMatrix` and elimination matrix
   `Matrix.eliminationMatrix`, plus uniqueness of the duplication matrix $D$
   (`eq_duplicationMatrix_of_mulVec_vech`).
3. **Compact and reduced EIV linear regression models (Table I, Equations (8)–(9))**:
   Table I matrices $X, \Delta X$ and vectors
   $\beta_0, \beta, y, \Delta y$, equivalence between the matrix EIV Equation (5) and the compact
   EIV Equation (8) $y + \Delta y = (X + \Delta X)(\beta_0 + \beta)$,
   support containment under edge removals `SimpleGraph.deleteEdges`, the permutation-partition
   representation $\beta_0 = \Gamma [\beta_{s,0}^\top \; 0^\top]^\top$ (footnote 4), the minimal
   reduced-order EIV Equation (9), and the general active-support
   dimension formula specialized to the IEEE 118-bus network ($7021$ vs $476$).

## Main declarations

- `Papers.arxiv_2409_08304.trajectoryMatrix`, `Papers.arxiv_2409_08304.matrix_equilibrium_iff`,
  `Papers.arxiv_2409_08304.IsMatrixEIV`, `Papers.arxiv_2409_08304.matrix_eiv_of_equilibrium`:
  Equations (4) and (5).
- `Papers.arxiv_2409_08304.matrixL0Norm`, `Papers.arxiv_2409_08304.matrixL1Norm`,
  `Papers.arxiv_2409_08304.frobeniusNormSq`, `Papers.arxiv_2409_08304.frobeniusNorm`,
  `Papers.arxiv_2409_08304.IsNaiveSparseTLSFeasible`,
  `Papers.arxiv_2409_08304.naiveL0TLSCost`, `Papers.arxiv_2409_08304.naiveL1TLSCost`:
  Assumption III.1 and Equation (6).
- `Papers.arxiv_2409_08304.full_vectorized_eiv_eq`: Equation (7).
- `Papers.arxiv_2409_08304.StrictHalfVecIdx`,
  `Papers.arxiv_2409_08304.card_strictHalfVecIdx_fin`,
  `Papers.arxiv_2409_08304.eq_duplicationMatrix_of_mulVec_vech`,
  `Papers.arxiv_2409_08304.eliminationMatrix_reverses_vec`,
  `Papers.arxiv_2409_08304.eliminationMatrix_mul_duplicationMatrix_eq_one`.
- `Papers.arxiv_2409_08304.designMatrix`, `Papers.arxiv_2409_08304.designErrorMatrix`,
  `Papers.arxiv_2409_08304.beta0`, `Papers.arxiv_2409_08304.betaVec`,
  `Papers.arxiv_2409_08304.responseVec`, `Papers.arxiv_2409_08304.responseErrorVec`,
  `Papers.arxiv_2409_08304.compact_eiv_iff_matrix_eiv`: Table I and Equation (8).
- `Papers.arxiv_2409_08304.reducedDesignMatrix`, `Papers.arxiv_2409_08304.reducedVec`,
  `Papers.arxiv_2409_08304.supportPartitionMatrix`,
  `Papers.arxiv_2409_08304.supportPartitionMatrix_orthogonal`,
  `Papers.arxiv_2409_08304.reduced_eiv_iff_compact_eiv`,
  `Papers.arxiv_2409_08304.vech_laplacianDiff_deleteEdges_eq_zero_of_vech_eq_zero`,
  `Papers.arxiv_2409_08304.card_vechSupport_weightedLapMatrix`,
  `Papers.arxiv_2409_08304.ieee118_dimension_reduction`: Equation (9).

## Source correspondence

- `\label{sec: main results}` (Section III, lines 468–518 of `main.tex`).
- `\label{eq: matrix equilibrium}` (Equation (4), line 485): `matrix_equilibrium_iff`.
- `\label{eq: EIV-model}` (Equation (5), line 489): `IsMatrixEIV`, `matrix_eiv_of_equilibrium`.
- `\label{assump: sparse changes}` (Assumption III.1, line 495): `matrixL0Norm`,
  `matrixL0Norm_le_sq`.
- `\label{eq: naive problem}` (Equation (6), line 505): `IsNaiveSparseTLSFeasible`,
  `naiveL0TLSCost`, `naiveL1TLSCost`, `IsNaiveL0TLSMinimizer`, `IsNaiveL1TLSMinimizer`.
- `\label{subsec: vec EIV}` (Subsection III-A, lines 540–616): `Matrix.HalfVecIdx`,
  `StrictHalfVecIdx`, `Matrix.vech`, `Matrix.duplicationMatrix`, `Matrix.eliminationMatrix`,
  `eq_duplicationMatrix_of_mulVec_vech`.
- `\label{Eq: full vectorization}` (Equation (7), line 543): `vec_mul_eq_kronecker_mulVec`,
  `full_vectorized_eiv_eq`.
- `\label{tab:my_label}` (Table I, line 598) and `\label{eq: compact EIV}` (Equation (8), line 575):
  `designMatrix`, `designErrorMatrix`, `beta0`, `betaVec`, `responseVec`, `responseErrorVec`,
  `compact_eiv_eq`, `compact_eiv_iff_matrix_eiv`.
- `\label{eq: reduced EIV}` (Equation (9), line 612): `reducedDesignMatrix`, `reducedVec`,
  `supportPartitionMatrix`, `reduced_eiv_eq_of_support_subset`, `reduced_eiv_iff_compact_eiv`,
  `card_vechSupport_weightedLapMatrix`, `ieee118_dimension_reduction`.

## Formalization Notes

None in Section III.
-/

public section

namespace Papers.arxiv_2409_08304

open Finset Matrix SimpleGraph
open scoped Kronecker

/-! ### 1. Matrix Equilibrium and Matrix Error-in-Variables Model (Section III) -/

/-- Column-stacked $V \times T$ trajectory matrix $M_T = [v(1), \dots, v(T)]$ built from
time-indexed vectors $v : \tau \to V \to \mathbb{R}$ (Section III, lines 477–482). -/
def trajectoryMatrix {V τ : Type*} (v : τ → V → ℝ) : Matrix V τ ℝ :=
  Matrix.of fun i t ↦ v t i

theorem trajectoryMatrix_def {V τ : Type*} (v : τ → V → ℝ) :
    trajectoryMatrix v = Matrix.of fun i t ↦ v t i := by rfl

@[simp, grind =]
theorem trajectoryMatrix_apply {V τ : Type*} (v : τ → V → ℝ) (i : V) (t : τ) :
    trajectoryMatrix v i t = v t i := by rfl

@[simp]
theorem trajectoryMatrix_add {V τ : Type*} (u v : τ → V → ℝ) :
    trajectoryMatrix (fun t ↦ u t + v t) = trajectoryMatrix u + trajectoryMatrix v := by
  ext i t; rfl

@[simp]
theorem trajectoryMatrix_sub {V τ : Type*} (u v : τ → V → ℝ) :
    trajectoryMatrix (fun t ↦ u t - v t) = trajectoryMatrix u - trajectoryMatrix v := by
  ext i t; rfl

/-- Discrete-time matrix equilibrium Equation (4) (`\label{eq: matrix equilibrium}`, line 485):
$F_T = (L_0 + \Delta L) U_T$ holds if and only if $f(t) = (L_0 + \Delta L) u(t)$ holds at every
time instant $t$. -/
theorem matrix_equilibrium_iff {V τ : Type*} [Fintype V] (L₀ deltaL : Matrix V V ℝ)
    (u f : τ → V → ℝ) :
    trajectoryMatrix f = (L₀ + deltaL) * trajectoryMatrix u ↔
      ∀ t : τ, f t = (L₀ + deltaL) *ᵥ u t := by
  constructor
  · intro h t
    ext i
    have hi := congr_fun (congr_fun h i) t
    simpa [trajectoryMatrix_apply, Matrix.mul_apply, mulVec, dotProduct] using hi
  · intro h
    ext i t
    have hi := congr_fun (h t) i
    simpa [trajectoryMatrix_apply, Matrix.mul_apply, mulVec, dotProduct] using hi

/-- Matrix-valued error-in-variables (EIV) relation (Equation (5),
line 489): $\tilde{F}_T + \Delta F_T = (L_0 + \Delta L)(\tilde{U}_T + \Delta U_T)$. -/
def IsMatrixEIV {V τ : Type*} [Fintype V] (L₀ : Matrix V V ℝ)
    (noisyU noisyF : Matrix V τ ℝ) (deltaL : Matrix V V ℝ)
    (deltaU deltaF : Matrix V τ ℝ) : Prop :=
  noisyF + deltaF = (L₀ + deltaL) * (noisyU + deltaU)

theorem isMatrixEIV_iff {V τ : Type*} [Fintype V] (L₀ : Matrix V V ℝ)
    (noisyU noisyF : Matrix V τ ℝ) (deltaL : Matrix V V ℝ)
    (deltaU deltaF : Matrix V τ ℝ) :
    IsMatrixEIV L₀ noisyU noisyF deltaL deltaU deltaF ↔
      noisyF + deltaF = (L₀ + deltaL) * (noisyU + deltaU) := by rfl

/-- Derivation of the matrix EIV Equation (5) (`\label{eq: EIV-model}`, line 489) from pointwise
post-change equilibrium $f(t) = L_1 u(t)$ and noisy measurements
$\tilde{u}(t) = u(t) - \Delta u(t)$, $\tilde{f}(t) = f(t) - \Delta f(t)$. -/
theorem matrix_eiv_of_equilibrium {V τ : Type*} [Fintype V] {L₀ L₁ : Matrix V V ℝ}
    {u f deltaU deltaF : τ → V → ℝ} (heq : ∀ t : τ, f t = L₁ *ᵥ u t) :
    IsMatrixEIV L₀ (trajectoryMatrix fun t ↦ u t - deltaU t)
      (trajectoryMatrix fun t ↦ f t - deltaF t) (laplacianDiff L₀ L₁)
      (trajectoryMatrix deltaU) (trajectoryMatrix deltaF) := by
  rw [isMatrixEIV_iff, trajectoryMatrix_sub, trajectoryMatrix_sub, sub_add_cancel, sub_add_cancel,
    matrix_equilibrium_iff]
  intro t
  rw [add_laplacianDiff, heq t]

/-! ### 2. Matrix Norms and Naive Sparse TLS Problem (Assumption III.1 & Equation (6)) -/

/-- Matrix counting ($\ell_0$) norm $\|A\|_0 = |\{(i, j) \mid A_{i,j} \neq 0\}|$ (Assumption
III.1, line 496). -/
noncomputable def matrixL0Norm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℕ :=
  by
    classical
    exact (univ.filter (fun p : ι × κ ↦ A p.1 p.2 ≠ 0)).card

theorem matrixL0Norm_def {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    matrixL0Norm A =
      by
        classical
        exact (univ.filter (fun p : ι × κ ↦ A p.1 p.2 ≠ 0)).card := by rfl

/-- The counting norm of an $n \times n$ matrix is at most $n^2$ (Assumption III.1, line 496). -/
theorem matrixL0Norm_le_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixL0Norm A ≤ n ^ 2 := by
  classical
  calc
    matrixL0Norm A ≤ (univ : Finset (Fin n × Fin n)).card := by
      rw [matrixL0Norm_def]; exact card_filter_le _ _
    _ = n ^ 2 := by simp [sq]

/-- Entrywise matrix $\ell_1$ norm $\|A\|_1 = \sum_{i,j} |A_{i,j}|$ (Section III, line 513). -/
def matrixL1Norm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, |A i j|

theorem matrixL1Norm_def {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    matrixL1Norm A = ∑ i : ι, ∑ j : κ, |A i j| := by rfl

theorem matrixL1Norm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    0 ≤ matrixL1Norm A := by
  rw [matrixL1Norm_def]
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Squared Frobenius norm $\|A\|_F^2 = \mathrm{tr}(A A^\top)$ of a real matrix (Section III,
line 513). -/
def frobeniusNormSq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ :=
  (A * Aᵀ).trace

theorem frobeniusNormSq_def {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobeniusNormSq A = (A * Aᵀ).trace := by rfl

/-- Frobenius norm $\|A\|_F = \sqrt{\mathrm{tr}(A A^\top)}$ of a real matrix (Section III,
line 513). -/
noncomputable def frobeniusNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ :=
  √(frobeniusNormSq A)

theorem frobeniusNorm_def {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobeniusNorm A = √(frobeniusNormSq A) := by rfl

/-- The squared Frobenius norm equals the sum of squared entries $\sum_{i,j} A_{i,j}^2$. -/
theorem frobeniusNormSq_eq_sum_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobeniusNormSq A = ∑ i : ι, ∑ j : κ, (A i j) ^ 2 := by
  simp only [frobeniusNormSq_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply, sq]

/-- The squared Frobenius norm of `A` equals `A.vec ⬝ᵥ A.vec`. -/
theorem frobeniusNormSq_eq_vec_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) :
    frobeniusNormSq A = A.vec ⬝ᵥ A.vec := by
  rw [vec_dotProduct_vec, frobeniusNormSq_def, trace_mul_comm]

theorem frobeniusNormSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    0 ≤ frobeniusNormSq A := by
  rw [frobeniusNormSq_eq_sum_sq]
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem frobeniusNormSq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    frobeniusNormSq (0 : Matrix ι κ ℝ) = 0 := by
  simp [frobeniusNormSq_eq_sum_sq]

theorem frobeniusNormSq_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobeniusNormSq A = 0 ↔ A = 0 := by
  rw [frobeniusNormSq_eq_sum_sq,
    sum_eq_zero_iff_of_nonneg (fun i _ ↦ sum_nonneg fun j _ ↦ sq_nonneg (A i j))]
  simp only [mem_univ, forall_true_left,
    sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (A _ j)), sq_eq_zero_iff]
  exact ⟨fun h ↦ Matrix.ext h, fun h i j ↦ by simp [h]⟩

@[simp]
theorem sq_frobeniusNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    (frobeniusNorm A) ^ 2 = frobeniusNormSq A := by
  rw [frobeniusNorm_def]
  exact Real.sq_sqrt (frobeniusNormSq_nonneg A)

/-- Feasibility constraint of the naive matrix sparse TLS problem in Equation (6)
(`\label{eq: naive problem}`, lines 505–512): $\Delta L = \Delta L^\top$ and
$\tilde{F}_T + \Delta F_T = (L_0 + \Delta L)(\tilde{U}_T + \Delta U_T)$. -/
def IsNaiveSparseTLSFeasible {V τ : Type*} [Fintype V] (L₀ : Matrix V V ℝ)
    (noisyU noisyF : Matrix V τ ℝ) (deltaL : Matrix V V ℝ)
    (deltaU deltaF : Matrix V τ ℝ) : Prop :=
  deltaL.IsSymm ∧ IsMatrixEIV L₀ noisyU noisyF deltaL deltaU deltaF

theorem isNaiveSparseTLSFeasible_iff {V τ : Type*} [Fintype V] (L₀ : Matrix V V ℝ)
    (noisyU noisyF : Matrix V τ ℝ) (deltaL : Matrix V V ℝ)
    (deltaU deltaF : Matrix V τ ℝ) :
    IsNaiveSparseTLSFeasible L₀ noisyU noisyF deltaL deltaU deltaF ↔
      deltaL.IsSymm ∧ IsMatrixEIV L₀ noisyU noisyF deltaL deltaU deltaF := by rfl

/-- Naive $\ell_0$-regularized sparse TLS cost function in Equation (6)
(`\label{eq: naive problem}`, line 508):
$\|\Delta F_T\|_F^2 + \|\Delta U_T\|_F^2 + \lambda \|\Delta L\|_0$. -/
noncomputable def naiveL0TLSCost {V τ : Type*} [Fintype V] [Fintype τ] (lam : ℝ)
    (deltaF deltaU : Matrix V τ ℝ) (deltaL : Matrix V V ℝ) : ℝ :=
  frobeniusNormSq deltaF + frobeniusNormSq deltaU + lam * (matrixL0Norm deltaL : ℝ)

theorem naiveL0TLSCost_def {V τ : Type*} [Fintype V] [Fintype τ] (lam : ℝ)
    (deltaF deltaU : Matrix V τ ℝ) (deltaL : Matrix V V ℝ) :
    naiveL0TLSCost lam deltaF deltaU deltaL =
      frobeniusNormSq deltaF + frobeniusNormSq deltaU + lam * (matrixL0Norm deltaL : ℝ) := by rfl

/-- Naive $\ell_1$-relaxed sparse TLS cost function (Section III, line 513):
$\|\Delta F_T\|_F^2 + \|\Delta U_T\|_F^2 + \lambda \|\Delta L\|_1$. -/
def naiveL1TLSCost {V τ : Type*} [Fintype V] [Fintype τ] (lam : ℝ)
    (deltaF deltaU : Matrix V τ ℝ) (deltaL : Matrix V V ℝ) : ℝ :=
  frobeniusNormSq deltaF + frobeniusNormSq deltaU + lam * matrixL1Norm deltaL

theorem naiveL1TLSCost_def {V τ : Type*} [Fintype V] [Fintype τ] (lam : ℝ)
    (deltaF deltaU : Matrix V τ ℝ) (deltaL : Matrix V V ℝ) :
    naiveL1TLSCost lam deltaF deltaU deltaL =
      frobeniusNormSq deltaF + frobeniusNormSq deltaU + lam * matrixL1Norm deltaL := by rfl

/-- Global minimizer predicate for the naive $\ell_0$ sparse TLS problem in Equation (6). -/
def IsNaiveL0TLSMinimizer {V τ : Type*} [Fintype V] [Fintype τ] (L₀ : Matrix V V ℝ)
    (noisyU noisyF : Matrix V τ ℝ) (lam : ℝ)
    (deltaLHat : Matrix V V ℝ) (deltaUHat deltaFHat : Matrix V τ ℝ) : Prop :=
  IsNaiveSparseTLSFeasible L₀ noisyU noisyF deltaLHat deltaUHat deltaFHat ∧
    ∀ deltaL deltaU deltaF, IsNaiveSparseTLSFeasible L₀ noisyU noisyF deltaL deltaU deltaF →
      naiveL0TLSCost lam deltaFHat deltaUHat deltaLHat ≤ naiveL0TLSCost lam deltaF deltaU deltaL

/-- Global minimizer predicate for the naive $\ell_1$-relaxed sparse TLS problem (line 513). -/
def IsNaiveL1TLSMinimizer {V τ : Type*} [Fintype V] [Fintype τ] (L₀ : Matrix V V ℝ)
    (noisyU noisyF : Matrix V τ ℝ) (lam : ℝ)
    (deltaLHat : Matrix V V ℝ) (deltaUHat deltaFHat : Matrix V τ ℝ) : Prop :=
  IsNaiveSparseTLSFeasible L₀ noisyU noisyF deltaLHat deltaUHat deltaFHat ∧
    ∀ deltaL deltaU deltaF, IsNaiveSparseTLSFeasible L₀ noisyU noisyF deltaL deltaU deltaF →
      naiveL1TLSCost lam deltaFHat deltaUHat deltaLHat ≤ naiveL1TLSCost lam deltaF deltaU deltaL

/-! ### 3. Full Vectorization, Half-Vectorization, and Duplication/Elimination (Section III-A) -/

/-- Kronecker-vectorization identity $\mathrm{Vec}(L_1 M) = (M^\top \otimes I)\mathrm{Vec}(L_1)$
used in Equation (7) (`\label{Eq: full vectorization}`, line 545). -/
theorem vec_mul_eq_kronecker_mulVec {V τ : Type*} [Fintype V] [DecidableEq V]
    (L₁ : Matrix V V ℝ) (M : Matrix V τ ℝ) :
    (L₁ * M).vec = (Mᵀ ⊗ₖ (1 : Matrix V V ℝ)) *ᵥ L₁.vec := by
  rw [kronecker_mulVec_vec, Matrix.one_mul, transpose_transpose]

/-- Full Kronecker vectorization of the matrix EIV model, Equation (7)
(`\label{Eq: full vectorization}`, lines 543–547):
$\mathrm{Vec}(\tilde{F}_T + \Delta F_T) = [(\tilde{U}_T^\top \otimes I) +
((\Delta U_T)^\top \otimes I)] \mathrm{Vec}(L_1)$. -/
theorem full_vectorized_eiv_eq {V τ : Type*} [Fintype V] [DecidableEq V]
    {L₁ : Matrix V V ℝ} {noisyU noisyF deltaU deltaF : Matrix V τ ℝ}
    (h : noisyF + deltaF = L₁ * (noisyU + deltaU)) :
    (noisyF + deltaF).vec =
      ((noisyUᵀ ⊗ₖ (1 : Matrix V V ℝ)) + (deltaUᵀ ⊗ₖ (1 : Matrix V V ℝ))) *ᵥ L₁.vec := by
  rw [h, vec_mul_eq_kronecker_mulVec, transpose_add, add_kronecker]

/-- Strict off-diagonal half-vectorization index pairs `(i, j)` with `i < j` (counting the
$n(n-1)/2$ repeated off-diagonal entries of a symmetric matrix, Section III-A, line 549). -/
abbrev StrictHalfVecIdx (ι : Type*) [LT ι] : Type _ := { p : ι × ι // p.1 < p.2 }

/-- The number of strict off-diagonal repeated entries in $\mathrm{Vec}(L_1)$ for an $n \times n$
symmetric matrix is $n(n-1)/2$ (Section III-A, line 549). -/
theorem card_strictHalfVecIdx_fin (n : ℕ) :
    Fintype.card (StrictHalfVecIdx (Fin n)) = n * (n - 1) / 2 := by
  have hpart : Fintype.card (Fin n × Fin n) =
      (univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)).card +
        (univ.filter (fun p : Fin n × Fin n ↦ ¬p.1 ≤ p.2)).card :=
    (card_filter_add_card_filter_not (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)).symm
  have hlt : univ.filter (fun p : Fin n × Fin n ↦ ¬p.1 ≤ p.2) =
      (univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).map
        ⟨Prod.swap, Prod.swap_injective⟩ := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_univ, true_and, not_le, mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun hji ↦ ⟨(j, i), hji, rfl⟩, by rintro ⟨⟨a, b⟩, hab, h⟩; cases h; exact hab⟩
  have hcard_lt : Fintype.card (StrictHalfVecIdx (Fin n)) =
      (univ.filter (fun p : Fin n × Fin n ↦ ¬p.1 ≤ p.2)).card := by
    rw [hlt, card_map, Fintype.card_subtype]
  have h1 : Fintype.card (HalfVecIdx (Fin n)) =
      (univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)).card :=
    Fintype.card_subtype _
  have htot : Fintype.card (Fin n × Fin n) = n * n := by simp
  have hsum : n * (n + 1) / 2 + Fintype.card (StrictHalfVecIdx (Fin n)) = n * n := by
    rw [← card_halfVecIdx_fin n, h1, hcard_lt, ← hpart, htot]
  have hn : n * (n + 1) / 2 + n * (n - 1) / 2 = n * n := by
    rcases n with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      have h2 : (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      rw [h2, Nat.add_mul_div_left _ _ zero_lt_two, mul_comm (k + 1) k]
      have heven : 2 ∣ k * (k + 1) := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (2 * m + 1), by ring⟩
        · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
      rcases heven with ⟨q, hq⟩
      rw [hq, Nat.mul_div_right q zero_lt_two]
      linarith
  omega

/-- Uniqueness of the Magnus–Neudecker duplication matrix $D$ (Section III-A, line 549:
"there exists a unique duplication matrix $D$ with $\mathrm{Vec}(L_1) = D\,\mathrm{Vech}(L_1)$"):
any matrix $D'$ satisfying $D'\,\mathrm{Vech}(S) = \mathrm{Vec}(S)$ for all symmetric matrices $S$
equals the canonical `Matrix.duplicationMatrix ℝ ι`. -/
theorem eq_duplicationMatrix_of_mulVec_vech {ι : Type*} [Fintype ι] [LinearOrder ι]
    (D' : Matrix (ι × ι) (HalfVecIdx ι) ℝ)
    (hD' : ∀ S : Matrix ι ι ℝ, S.IsSymm → D' *ᵥ S.vech = S.vec) :
    D' = duplicationMatrix ℝ ι := by
  ext pq u
  have h1 := congr_fun (hD' (symmOfVech (Pi.single u (1 : ℝ))) (isSymm_symmOfVech _)) pq
  have h2 := congr_fun (duplicationMatrix_mulVec_vech
    (isSymm_symmOfVech (Pi.single u (1 : ℝ)))) pq
  rw [vech_symmOfVech, Matrix.mulVec_single_one] at h1 h2
  exact h1.trans h2.symm

/-- The Magnus–Neudecker elimination matrix $E$ reverses vectorization to half-vectorization:
$\mathrm{Vech}(L_1) = E\,\mathrm{Vec}(L_1)$ (Section III-A, line 549). -/
theorem eliminationMatrix_reverses_vec {ι : Type*} [Fintype ι] [LinearOrder ι]
    (L₁ : Matrix ι ι ℝ) :
    eliminationMatrix ℝ ι *ᵥ L₁.vec = L₁.vech :=
  eliminationMatrix_mulVec_vec L₁

/-- The elimination matrix $E$ is a left inverse to the duplication matrix $D$: $E D = I$
(Section III-A, line 549). -/
theorem eliminationMatrix_mul_duplicationMatrix_eq_one {ι : Type*} [Fintype ι] [LinearOrder ι] :
    eliminationMatrix ℝ ι * duplicationMatrix ℝ ι = 1 :=
  eliminationMatrix_mul_duplicationMatrix

/-! ### 4. Compact EIV Model (Table I and Equation (8)) -/

/-- Known design matrix $X = (\tilde{U}_T^\top \otimes I) D$ in Table I (`\label{tab:my_label}`,
line 588). -/
def designMatrix {V τ : Type*} [Fintype V] [LinearOrder V] (noisyU : Matrix V τ ℝ) :
    Matrix (τ × V) (HalfVecIdx V) ℝ :=
  (noisyUᵀ ⊗ₖ (1 : Matrix V V ℝ)) * duplicationMatrix ℝ V

theorem designMatrix_def {V τ : Type*} [Fintype V] [LinearOrder V] (noisyU : Matrix V τ ℝ) :
    designMatrix noisyU = (noisyUᵀ ⊗ₖ (1 : Matrix V V ℝ)) * duplicationMatrix ℝ V := by rfl

/-- Unknown design error matrix $\Delta X = ((\Delta U_T)^\top \otimes I) D$ in Table I
(`\label{tab:my_label}`, line 589). -/
def designErrorMatrix {V τ : Type*} [Fintype V] [LinearOrder V] (deltaU : Matrix V τ ℝ) :
    Matrix (τ × V) (HalfVecIdx V) ℝ :=
  (deltaUᵀ ⊗ₖ (1 : Matrix V V ℝ)) * duplicationMatrix ℝ V

theorem designErrorMatrix_def {V τ : Type*} [Fintype V] [LinearOrder V] (deltaU : Matrix V τ ℝ) :
    designErrorMatrix deltaU = (deltaUᵀ ⊗ₖ (1 : Matrix V V ℝ)) * duplicationMatrix ℝ V := by rfl

/-- Known pre-change parameter vector $\beta_0 = \mathrm{Vech}(L_0)$ in Table I
(`\label{tab:my_label}`, line 591). -/
def beta0 {V : Type*} [LE V] (L₀ : Matrix V V ℝ) : HalfVecIdx V → ℝ :=
  L₀.vech

theorem beta0_def {V : Type*} [LE V] (L₀ : Matrix V V ℝ) : beta0 L₀ = L₀.vech := by rfl

@[simp, grind =]
theorem beta0_apply {V : Type*} [LE V] (L₀ : Matrix V V ℝ) (u : HalfVecIdx V) :
    beta0 L₀ u = L₀ u.1.1 u.1.2 := by rfl

/-- Unknown sparse parameter vector $\beta = \mathrm{Vech}(\Delta L)$ in Table I
(`\label{tab:my_label}`, line 592). -/
def betaVec {V : Type*} [LE V] (deltaL : Matrix V V ℝ) : HalfVecIdx V → ℝ :=
  deltaL.vech

theorem betaVec_def {V : Type*} [LE V] (deltaL : Matrix V V ℝ) :
    betaVec deltaL = deltaL.vech := by rfl

@[simp, grind =]
theorem betaVec_apply {V : Type*} [LE V] (deltaL : Matrix V V ℝ) (u : HalfVecIdx V) :
    betaVec deltaL u = deltaL u.1.1 u.1.2 := by rfl

/-- Known response vector $y = \mathrm{Vec}(\tilde{F}_T)$ in Table I (`\label{tab:my_label}`,
line 593). -/
def responseVec {V τ : Type*} (noisyF : Matrix V τ ℝ) : τ × V → ℝ :=
  noisyF.vec

theorem responseVec_def {V τ : Type*} (noisyF : Matrix V τ ℝ) :
    responseVec noisyF = noisyF.vec := by rfl

/-- Unknown response error vector $\Delta y = \mathrm{Vec}(\Delta F_T)$ in Table I
(`\label{tab:my_label}`, line 594). -/
def responseErrorVec {V τ : Type*} (deltaF : Matrix V τ ℝ) : τ × V → ℝ :=
  deltaF.vec

theorem responseErrorVec_def {V τ : Type*} (deltaF : Matrix V τ ℝ) :
    responseErrorVec deltaF = deltaF.vec := by rfl

/-- Compact EIV model Equation (8) (`\label{eq: compact EIV}`, line 576): for symmetric $L_0$ and
$\Delta L$, the matrix EIV Equation (5) is equivalent to
$y + \Delta y = (X + \Delta X)(\beta_0 + \beta)$. -/
theorem compact_eiv_iff_matrix_eiv {V τ : Type*} [Fintype V] [LinearOrder V]
    {L₀ deltaL : Matrix V V ℝ} (hL₀ : L₀.IsSymm) (hdeltaL : deltaL.IsSymm)
    (noisyU noisyF deltaU deltaF : Matrix V τ ℝ) :
    responseVec noisyF + responseErrorVec deltaF =
        (designMatrix noisyU + designErrorMatrix deltaU) *ᵥ (beta0 L₀ + betaVec deltaL) ↔
      IsMatrixEIV L₀ noisyU noisyF deltaL deltaU deltaF := by
  have hsym : (L₀ + deltaL).IsSymm := hL₀.add hdeltaL
  have hvech : beta0 L₀ + betaVec deltaL = (L₀ + deltaL).vech := by
    rw [beta0_def, betaVec_def, vech_add]
  have hD : duplicationMatrix ℝ V *ᵥ (beta0 L₀ + betaVec deltaL) = (L₀ + deltaL).vec := by
    rw [hvech, duplicationMatrix_mulVec_vech hsym]
  have hX : (designMatrix noisyU + designErrorMatrix deltaU) *ᵥ (beta0 L₀ + betaVec deltaL) =
      ((L₀ + deltaL) * (noisyU + deltaU)).vec := by
    rw [designMatrix_def, designErrorMatrix_def, ← Matrix.add_mul, ← mulVec_mulVec, hD,
      ← add_kronecker, ← transpose_add, ← vec_mul_eq_kronecker_mulVec]
  rw [responseVec_def, responseErrorVec_def, ← vec_add, hX, vec_inj, isMatrixEIV_iff]

/-- Direct implication from the matrix EIV Equation (5) to the compact EIV Equation (8)
(`\label{eq: compact EIV}`, line 576). -/
theorem compact_eiv_eq {V τ : Type*} [Fintype V] [LinearOrder V]
    {L₀ deltaL : Matrix V V ℝ} (hL₀ : L₀.IsSymm) (hdeltaL : deltaL.IsSymm)
    {noisyU noisyF deltaU deltaF : Matrix V τ ℝ}
    (h : IsMatrixEIV L₀ noisyU noisyF deltaL deltaU deltaF) :
    responseVec noisyF + responseErrorVec deltaF =
      (designMatrix noisyU + designErrorMatrix deltaU) *ᵥ (beta0 L₀ + betaVec deltaL) :=
  (compact_eiv_iff_matrix_eiv hL₀ hdeltaL noisyU noisyF deltaU deltaF).mpr h

/-! ### 5. Structured Sparsity, Permutation Partition, and Reduced-Order EIV (Equation (9)) -/

/-- Support of a half-vectorized matrix $\mathrm{Vech}(A)$ in `Matrix.HalfVecIdx V`. -/
noncomputable def vechSupport {V : Type*} [Fintype V] [LE V] [DecidableRel ((· ≤ ·) : V → V → Prop)]
    (A : Matrix V V ℝ) : Finset (HalfVecIdx V) :=
  by
    classical
    exact univ.filter (fun u : HalfVecIdx V ↦ A.vech u ≠ 0)

theorem mem_vechSupport_iff {V : Type*} [Fintype V] [LE V] [DecidableRel ((· ≤ ·) : V → V → Prop)]
    (A : Matrix V V ℝ) (u : HalfVecIdx V) :
    u ∈ vechSupport A ↔ A.vech u ≠ 0 := by
  classical
  change u ∈ univ.filter (fun v : HalfVecIdx V ↦ A.vech v ≠ 0) ↔ A.vech u ≠ 0
  rw [mem_filter]
  simp

/-- Under edge removals `R ⊆ G.edgeFinset` from a simple graph `G` with nonnegative weights `w ≥ 0`,
every zero entry of $\beta_0 = \mathrm{Vech}(L_0)$ remains zero in $\beta = \mathrm{Vech}(\Delta L)$
(Section III-A, line 602). -/
theorem vech_laplacianDiff_deleteEdges_eq_zero_of_vech_eq_zero {V : Type*} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {R : Finset (Sym2 V)} (hR : R ⊆ G.edgeFinset)
    (u : HalfVecIdx V) (hu : (G.weightedLapMatrix w).vech u = 0) :
    (laplacianDiff (G.weightedLapMatrix w)
      ((G.deleteEdges (R : Set (Sym2 V))).weightedLapMatrix w)).vech u = 0 := by
  rcases u with ⟨⟨i, j⟩, hij_le⟩
  simp only [vech_apply] at hu ⊢
  by_cases hij : i = j
  · subst hij
    rw [weightedLapMatrix_apply_eq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hu
    rw [laplacianDiff_deleteEdges_apply_self G w hR i, neg_eq_zero]
    have hle : ∑ k ∈ univ.erase i, (if s(i, k) ∈ R then w s(i, k) else 0) ≤
        ∑ k ∈ univ.erase i, edgeWeight G w i k := by
      refine sum_le_sum fun k _ ↦ ?_
      by_cases hm : s(i, k) ∈ R
      · have hadj : G.Adj i k := G.mem_edgeFinset.mp (hR hm)
        rw [edgeWeight_of_adj w hadj]
        simp [hm]
      · simp only [hm, ↓reduceIte, edgeWeight_def]
        split_ifs with hadj
        · exact hw s(i, k) hadj
        · exact le_rfl
    have hge : 0 ≤ ∑ k ∈ univ.erase i, if s(i, k) ∈ R then w s(i, k) else 0 := by
      refine sum_nonneg fun k _ ↦ ?_
      split_ifs with hm
      · exact hw s(i, k) (G.mem_edgeFinset.mp (hR hm))
      · exact le_rfl
    linarith
  · rw [G.weightedLapMatrix_apply_of_ne w hij] at hu
    rw [laplacianDiff_deleteEdges_apply_of_ne G w hR hij]
    by_cases hm : s(i, j) ∈ R
    · have hadj : G.Adj i j := G.mem_edgeFinset.mp (hR hm)
      simp only [hadj, ↓reduceIte, neg_eq_zero] at hu
      simp [hm, hu]
    · simp [hm]

/-- Column-restricted submatrix $X_s$ corresponding to an active index set $S \subseteq \kappa$
(Equation (9), line 605). -/
def reducedDesignMatrix {ι κ : Type*} (S : Finset κ) (X : Matrix ι κ ℝ) : Matrix ι S ℝ :=
  X.submatrix id Subtype.val

theorem reducedDesignMatrix_def {ι κ : Type*} (S : Finset κ) (X : Matrix ι κ ℝ) :
    reducedDesignMatrix S X = X.submatrix id Subtype.val := by rfl

/-- Coordinate restriction $v_s$ of a vector $v : \kappa \to \mathbb{R}$ to an active index set
$S \subseteq \kappa$ (Equation (9), line 609). -/
def reducedVec {κ : Type*} (S : Finset κ) (v : κ → ℝ) : S → ℝ :=
  fun u ↦ v u.1

theorem reducedVec_def {κ : Type*} (S : Finset κ) (v : κ → ℝ) :
    reducedVec S v = fun u ↦ v u.1 := by rfl

@[simp, grind =]
theorem reducedVec_apply {κ : Type*} (S : Finset κ) (v : κ → ℝ) (u : S) :
    reducedVec S v u = v u.1 := by rfl

@[simp]
theorem reducedDesignMatrix_add {ι κ : Type*} (S : Finset κ) (X Y : Matrix ι κ ℝ) :
    reducedDesignMatrix S (X + Y) = reducedDesignMatrix S X + reducedDesignMatrix S Y := by rfl

@[simp]
theorem reducedVec_add {κ : Type*} (S : Finset κ) (u v : κ → ℝ) :
    reducedVec S (u + v) = reducedVec S u + reducedVec S v := by rfl

/-- Permutation matrix $\Gamma$ partitioning coordinates into active support $S$ and inactive
complement $\{u \mid u \notin S\}$ (Section III-A, footnote 4, line 602:
$\beta_0 = \Gamma [\beta_{0,s}^\top \; 0^\top]^\top$). -/
def supportPartitionMatrix {κ : Type*} [DecidableEq κ] (S : Finset κ) :
    Matrix κ (S ⊕ { u : κ // u ∉ S }) ℝ :=
  Matrix.of fun k p ↦ if k = Sum.elim Subtype.val Subtype.val p then 1 else 0

theorem supportPartitionMatrix_mulVec_zero_pad {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Finset κ) {v : κ → ℝ} (hv : ∀ u ∉ S, v u = 0) :
    supportPartitionMatrix S *ᵥ Sum.elim (reducedVec S v) (0 : { u : κ // u ∉ S } → ℝ) = v := by
  ext k
  simp only [supportPartitionMatrix, mulVec, dotProduct, of_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, sum_const_zero, add_zero, reducedVec_apply]
  by_cases hk : k ∈ S
  · rw [sum_eq_single ⟨k, hk⟩]
    · simp
    · intro u _ hu
      have hne : k ≠ u.1 := fun h ↦ hu (Subtype.ext h.symm)
      simp [hne]
    · simp
  · rw [hv k hk]
    refine sum_eq_zero fun u _ ↦ ?_
    have hne : k ≠ u.1 := fun h ↦ hk (h ▸ u.2)
    simp [hne]

/-- The support-partition matrix $\Gamma$ (footnote 4, line 602) is an orthogonal permutation matrix
satisfying $\Gamma \Gamma^\top = I$ and $\Gamma^\top \Gamma = I$. -/
theorem supportPartitionMatrix_orthogonal {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Finset κ) :
    supportPartitionMatrix S * (supportPartitionMatrix S)ᵀ = 1 ∧
      (supportPartitionMatrix S)ᵀ * supportPartitionMatrix S = 1 := by
  have hval : ∀ x y : S ⊕ { u : κ // u ∉ S },
      Sum.elim Subtype.val Subtype.val x = Sum.elim Subtype.val Subtype.val y ↔ x = y := by
    intro x y
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        exact ⟨fun h ↦ congrArg Sum.inl (Subtype.ext h), fun h ↦ by cases h; rfl⟩
      | inr b =>
        exact ⟨fun h ↦ by change a.1 = b.1 at h; exact absurd (h ▸ a.2) b.2, fun h ↦ by cases h⟩
    | inr a =>
      cases y with
      | inl b =>
        exact ⟨fun h ↦ by change a.1 = b.1 at h; exact absurd (h.symm ▸ b.2) a.2,
          fun h ↦ by cases h⟩
      | inr b =>
        exact ⟨fun h ↦ congrArg Sum.inr (Subtype.ext h), fun h ↦ by cases h; rfl⟩
  constructor
  · ext i j
    simp only [supportPartitionMatrix, Matrix.mul_apply, transpose_apply, of_apply,
      Matrix.one_apply]
    let p₀ : S ⊕ { u : κ // u ∉ S } :=
      if hi : i ∈ S then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, hi⟩
    have hp₀ : Sum.elim Subtype.val Subtype.val p₀ = i := by
      dsimp only [p₀]
      split_ifs <;> rfl
    rw [sum_eq_single p₀]
    · rw [hp₀]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    · intro p _ hp
      have hne : i ≠ Sum.elim Subtype.val Subtype.val p := fun h ↦
        hp ((hval p p₀).mp (h.symm.trans hp₀.symm))
      simp [hne]
    · simp
  · ext p q
    simp only [supportPartitionMatrix, Matrix.mul_apply, transpose_apply, of_apply,
      Matrix.one_apply]
    rw [sum_eq_single (Sum.elim Subtype.val Subtype.val p)]
    · by_cases hpq : p = q
      · subst hpq; simp
      · have hne : Sum.elim Subtype.val Subtype.val p ≠ Sum.elim Subtype.val Subtype.val q :=
          fun h ↦ hpq ((hval p q).mp h)
        simp [hpq, hne]
    · intro k _ hk
      simp [hk]
    · simp

/-- When a vector $v$ vanishes outside the active index set $S$, matrix-vector multiplication
$M v$ reduces to $M_s v_s$ on the active columns $S$ (Equation (9),
lines 603–612). -/
theorem mulVec_eq_reducedDesignMatrix_mulVec {ι κ : Type*} [Fintype κ] (S : Finset κ)
    (M : Matrix ι κ ℝ) {v : κ → ℝ} (hv : ∀ u ∉ S, v u = 0) :
    M *ᵥ v = reducedDesignMatrix S M *ᵥ reducedVec S v := by
  ext i
  simp only [mulVec, dotProduct, reducedDesignMatrix_def, submatrix_apply, id_eq, reducedVec_apply]
  rw [Finset.sum_coe_sort S (fun u ↦ M i u * v u)]
  symm
  refine sum_subset (subset_univ S) fun u _ hu ↦ ?_
  rw [hv u hu, mul_zero]

/-- Reduced-order EIV model Equation (9) (`\label{eq: reduced EIV}`, line 612): when $\beta_0$ and
$\beta$ vanish outside the active index set $S$,
$(X + \Delta X)(\beta_0 + \beta) = (X_s + \Delta X_s)(\beta_{s,0} + \beta_s)$. -/
theorem reduced_eiv_eq_of_support_subset {ι κ : Type*} [Fintype κ] (S : Finset κ)
    (X deltaX : Matrix ι κ ℝ) {beta0Vec beta : κ → ℝ}
    (h0 : ∀ u ∉ S, beta0Vec u = 0) (hb : ∀ u ∉ S, beta u = 0) :
    (X + deltaX) *ᵥ (beta0Vec + beta) =
      (reducedDesignMatrix S X + reducedDesignMatrix S deltaX) *ᵥ
        (reducedVec S beta0Vec + reducedVec S beta) := by
  rw [← reducedDesignMatrix_add, ← reducedVec_add]
  refine mulVec_eq_reducedDesignMatrix_mulVec S (X + deltaX) fun u hu ↦ ?_
  simp [h0 u hu, hb u hu]

/-- Equivalence between the compact EIV Equation (8) and the reduced-order EIV Equation (9)
(`\label{eq: reduced EIV}`, line 612) whenever $\beta_0$ and $\beta$ vanish outside $S$. -/
theorem reduced_eiv_iff_compact_eiv {ι κ : Type*} [Fintype κ] (S : Finset κ)
    (y deltaY : ι → ℝ) (X deltaX : Matrix ι κ ℝ) {beta0Vec beta : κ → ℝ}
    (h0 : ∀ u ∉ S, beta0Vec u = 0) (hb : ∀ u ∉ S, beta u = 0) :
    y + deltaY =
        (reducedDesignMatrix S X + reducedDesignMatrix S deltaX) *ᵥ
          (reducedVec S beta0Vec + reducedVec S beta) ↔
      y + deltaY = (X + deltaX) *ᵥ (beta0Vec + beta) := by
  rw [reduced_eiv_eq_of_support_subset S X deltaX h0 hb]

/-- Set of non-isolated vertices (vertices with at least one incident edge) in `G : SimpleGraph V`.
-/
def nonIsolatedNodes {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  univ.filter fun i : V ↦ ∃ j : V, G.Adj i j

theorem mem_nonIsolatedNodes_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) :
    i ∈ nonIsolatedNodes G ↔ ∃ j : V, G.Adj i j := by
  simp [nonIsolatedNodes]

/-- Exact active-support dimension of $\beta_{s,0}$ (Section III-A, line 615 and Subsection V-A,
line 786): for any simple graph `G` with strictly positive edge weights $w > 0$,
$|\mathrm{supp}(\mathrm{Vech}(L_0))| = |E(G)| + |V_{\mathrm{non-iso}}(G)|$. -/
theorem card_vechSupport_weightedLapMatrix {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    (vechSupport (G.weightedLapMatrix w)).card =
      G.edgeFinset.card + (nonIsolatedNodes G).card := by
  classical
  set L := G.weightedLapMatrix w
  have hpart : (vechSupport L).card =
      ((vechSupport L).filter (fun u : HalfVecIdx V ↦ u.1.1 ≠ u.1.2)).card +
        ((vechSupport L).filter (fun u : HalfVecIdx V ↦ u.1.1 = u.1.2)).card := by
    have h := (card_filter_add_card_filter_not (s := vechSupport L)
      (p := fun u : HalfVecIdx V ↦ u.1.1 ≠ u.1.2)).symm
    simpa only [not_ne_iff] using h
  have hoff : ((vechSupport L).filter (fun u : HalfVecIdx V ↦ u.1.1 ≠ u.1.2)).card =
      G.edgeFinset.card := by
    refine card_bij (fun u _ ↦ s(u.1.1, u.1.2)) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ h ↦ ?_)
      (fun e he ↦ ?_)
    · rw [mem_filter, mem_vechSupport_iff, vech_apply] at hu
      exact G.mem_edgeFinset.mpr ((weightedLapMatrix_ne_zero_iff_adj G hw hu.2).mp hu.1)
    · rw [mem_filter] at hu₁ hu₂
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Prod.ext h1 h2)
      · have hle : u₁.1.2 ≤ u₁.1.1 := by
          rw [h1, h2]
          exact u₂.2
        exact absurd (le_antisymm u₁.2 hle) hu₁.2
    · induction e using Sym2.ind with
      | _ a b =>
        have hab_adj : G.Adj a b := G.mem_edgeFinset.mp he
        have hab_ne : a ≠ b := G.ne_of_adj hab_adj
        rcases lt_or_gt_of_ne hab_ne with hlt | hgt
        · refine ⟨⟨(a, b), hlt.le⟩, ?_, rfl⟩
          rw [mem_filter, mem_vechSupport_iff, vech_apply]
          exact ⟨(weightedLapMatrix_ne_zero_iff_adj G hw hlt.ne).mpr hab_adj, hlt.ne⟩
        · refine ⟨⟨(b, a), hgt.le⟩, ?_, Sym2.eq_swap⟩
          rw [mem_filter, mem_vechSupport_iff, vech_apply]
          exact ⟨(weightedLapMatrix_ne_zero_iff_adj G hw hgt.ne).mpr hab_adj.symm, hgt.ne⟩
  have hdiag : ((vechSupport L).filter (fun u : HalfVecIdx V ↦ u.1.1 = u.1.2)).card =
      (nonIsolatedNodes G).card := by
    have hdiag_iff : ∀ i : V, L i i ≠ 0 ↔ i ∈ nonIsolatedNodes G := by
      intro i
      dsimp only [L]
      rw [G.weightedLapMatrix_apply_self, mem_nonIsolatedNodes_iff]
      have hpos : ∀ k ∈ G.neighborFinset i, 0 < w s(i, k) := fun k hk ↦
        hw s(i, k) ((mem_neighborFinset G i k).mp hk)
      constructor
      · intro hne
        by_contra hno
        push Not at hno
        have hempty : G.neighborFinset i = ∅ := by
          ext k; simp [mem_neighborFinset, hno k]
        exact hne (by simp [hempty])
      · rintro ⟨j, hj⟩
        have hmem : j ∈ G.neighborFinset i := (mem_neighborFinset G i j).mpr hj
        exact (sum_pos' (fun k hk ↦ (hpos k hk).le) ⟨j, hmem, hpos j hmem⟩).ne'
    symm
    refine card_bij (fun i _ ↦ (⟨(i, i), le_rfl⟩ : HalfVecIdx V)) (fun i hi ↦ ?_)
      (fun i₁ _ i₂ _ h ↦ by injection h with h'; injection h') (fun u hu ↦ ?_)
    · rw [mem_filter, mem_vechSupport_iff, vech_apply]
      exact ⟨(hdiag_iff i).mpr hi, rfl⟩
    · rw [mem_filter, mem_vechSupport_iff, vech_apply] at hu
      rcases u with ⟨⟨i, j⟩, hij⟩
      dsimp at hu
      rcases hu with ⟨hne, rfl⟩
      exact ⟨i, (hdiag_iff i).mp hne, rfl⟩
  rw [hpart, hoff, hdiag]

/-- When a simple graph `G` has no isolated vertices and positive edge weights $w > 0$,
the reduced-order parameter vector $\beta_{s,0}$ has exact dimension $|E(G)| + |V|$ (Section III-A,
line 615). -/
theorem card_vechSupport_weightedLapMatrix_of_no_isolated {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (hiso : ∀ i : V, ∃ j : V, G.Adj i j) :
    (vechSupport (G.weightedLapMatrix w)).card = G.edgeFinset.card + Fintype.card V := by
  rw [card_vechSupport_weightedLapMatrix G hw]
  have hall : nonIsolatedNodes G = univ := by
    ext i
    simp [mem_nonIsolatedNodes_iff, hiso i]
  rw [hall, card_univ]

/-- Dimension reduction for the IEEE 118-bus power system discussed in Section III-A (line 615):
for any 118-node, 358-edge network without isolated buses and with positive line weights,
$\dim(\beta_0) = 118 \cdot 119 / 2 = 7021$ whereas $\dim(\beta_s) = 358 + 118 = 476$. -/
theorem ieee118_dimension_reduction (G : SimpleGraph (Fin 118)) [DecidableRel G.Adj]
    {w : Sym2 (Fin 118) → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    (hcard : G.edgeFinset.card = 358) (hiso : ∀ i : Fin 118, ∃ j : Fin 118, G.Adj i j) :
    Fintype.card (HalfVecIdx (Fin 118)) = 7021 ∧
      (vechSupport (G.weightedLapMatrix w)).card = 476 := by
  refine ⟨?_, ?_⟩
  · rw [card_halfVecIdx_fin]
  · rw [card_vechSupport_weightedLapMatrix_of_no_isolated G hw hiso, hcard, Fintype.card_fin]

end Papers.arxiv_2409_08304
