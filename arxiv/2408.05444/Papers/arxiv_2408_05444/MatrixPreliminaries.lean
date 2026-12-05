module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenli Wang, Duo Liu, Gangrong Qu, "Greedy
   randomized block Kaczmarz method for matrix equation AXB=C and its applications in color
   image restoration", arXiv:2408.05444v2, https://arxiv.org/abs/2408.05444. Original paper
   copyright (c) 2024-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05444.Defs

import PaperLib.Analysis.Matrix.SpectralStepsize
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Solution Parameterization, Kronecker Pseudoinverse, and Lemma 2.1

This module formalizes the algebraic solution parameterization and spectral/Kronecker conditioning
results from Section 2 of `arXiv:2408.05444v2`:
- Consistency characterization `IsConsistent A B C ↔ A * leastNormSol A B C * B = C`, general
  solution family `X_M = A⁺ C B⁺ + Y - A⁺ A Y B B⁺` (eq. (2.2)), and minimum-Frobenius-norm
  optimality of `X_* = A⁺ C B⁺`.
- Full-column/full-row-rank specializations `X_* = (Aᵀ A)⁻¹ Aᵀ C Bᵀ (B Bᵀ)⁻¹` and
  `X_* = Aᵀ (A Aᵀ)⁻¹ C (Bᵀ B)⁻¹ Bᵀ`.
- Mixed Frobenius–spectral condition number identities `‖A⁺‖₂ = σ_min(A)⁻¹`, Kronecker
  pseudoinverse `(Bᵀ ⊗ A)⁺ = (B⁺)ᵀ ⊗ A⁺`, Kronecker Frobenius norm `‖Bᵀ ⊗ A‖_F = ‖A‖_F ‖B‖_F`,
  and Kronecker smallest positive singular value `σ_min(Bᵀ ⊗ A) = σ_min(A) σ_min(B)`.
- **Lemma 2.1**: Lower bound `‖Aᵀ x‖₂² ≥ σ_min²(A) ‖x‖₂² = (‖A‖_F² / κ_{F,2}²(A)) ‖x‖₂²` for
  `x ∈ R(A)`, lifted via vectorization to `‖A X B‖_F² ≥ σ_min²(A) σ_min²(B) ‖X‖_F²` whenever
  `vec(X) ∈ R(B ⊗ Aᵀ)`.

## Main declarations

* `Papers.«arxiv-2408.05444».isConsistent_iff_mul_pinv_mul`,
  `Papers.«arxiv-2408.05444».norm_sq_eq_norm_leastNormSol_sq_add`: consistency and least-norm
  solution identities (eq. (2.2)).
* `Papers.«arxiv-2408.05444».spectralNorm_pinv_eq_inv_minPosSingularValue`,
  `Papers.«arxiv-2408.05444».pinv_kronecker`,
  `Papers.«arxiv-2408.05444».minPosSingularValue_kronecker`: pseudoinverse and singular-value
  identities for Kronecker products.
* `Papers.«arxiv-2408.05444».lemma_2_1`,
  `Papers.«arxiv-2408.05444».norm_mul_mul_sq_ge_of_mem_range_kronecker`: Lemma 2.1 and its
  Kronecker-product lower bound.

## Source correspondence

Corresponds to `Greedy_randomized_block_Kaczmarz.tex`,
Section 2 (eqs. (2.1)–(2.2), Lemma 2.1) and eq. (4.6).
-/

public section

namespace Papers.arxiv_2408_05444

open scoped Matrix Matrix.Norms.Frobenius Kronecker InnerProductSpace

noncomputable section

section SolutionAlgebra

variable {m p q n : Type*} [Fintype m] [Fintype p] [Fintype q] [Fintype n]

/-- Consistency characterization: `A * X * B = C` has a solution iff `X_* = A⁺ C B⁺` solves it. -/
theorem isConsistent_iff_mul_pinv_mul (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ) :
    IsConsistent A B C ↔ A * leastNormSol A B C * B = C := by
  rw [isConsistent_def]
  constructor
  · rintro ⟨X, rfl⟩
    rw [leastNormSol_def]
    calc
      A * (A.pinv * (A * X * B) * B.pinv) * B
          = (A * A.pinv * A) * X * (B * B.pinv * B) := by simp only [Matrix.mul_assoc]
      _ = A * X * B := by rw [Matrix.mul_pinv_mul_self, Matrix.mul_pinv_mul_self]
  · intro h
    exact ⟨leastNormSol A B C, h⟩

/-- If `IsConsistent A B C`, then `A * leastNormSol A B C * B = C`. -/
theorem leastNormSol_mul_eq_of_isConsistent {A : Matrix m p ℝ} {B : Matrix q n ℝ}
    {C : Matrix m n ℝ} (h : IsConsistent A B C) :
    A * leastNormSol A B C * B = C :=
  (isConsistent_iff_mul_pinv_mul A B C).mp h

/-- For any `Y : Matrix p q ℝ`, `A * (Y - A⁺ A Y B B⁺) * B = 0` (Section 2, line 305). -/
theorem mul_sub_pinv_mul_self_mul_eq_zero (A : Matrix m p ℝ) (B : Matrix q n ℝ)
    (Y : Matrix p q ℝ) :
    A * (Y - A.pinv * A * Y * B * B.pinv) * B = 0 := by
  rw [Matrix.mul_sub, Matrix.sub_mul]
  have h1 : A * (A.pinv * A * Y * B * B.pinv) * B = A * Y * B := by
    calc
      A * (A.pinv * A * Y * B * B.pinv) * B
          = (A * A.pinv * A) * Y * (B * B.pinv * B) := by simp only [Matrix.mul_assoc]
      _ = A * Y * B := by rw [Matrix.mul_pinv_mul_self, Matrix.mul_pinv_mul_self]
  rw [h1, sub_self]

/-- Every member of the general solution family `generalSol A B C Y` solves `A * X * B = C`
whenever `IsConsistent A B C` (eq. (2.2)). -/
theorem generalSol_mul_eq_of_isConsistent {A : Matrix m p ℝ} {B : Matrix q n ℝ}
    {C : Matrix m n ℝ} (h : IsConsistent A B C) (Y : Matrix p q ℝ) :
    A * generalSol A B C Y * B = C := by
  rw [generalSol_def, add_sub_assoc, Matrix.mul_add, Matrix.add_mul,
    leastNormSol_mul_eq_of_isConsistent h, mul_sub_pinv_mul_self_mul_eq_zero, add_zero]

/-- If `A * X * B = C`, then `X = generalSol A B C X` (completeness of eq. (2.2)). -/
theorem eq_generalSol_of_mul_eq {A : Matrix m p ℝ} {B : Matrix q n ℝ} {C : Matrix m n ℝ}
    {X : Matrix p q ℝ} (hX : A * X * B = C) :
    X = generalSol A B C X := by
  rw [generalSol_def, leastNormSol_def, ← hX]
  have h1 : A.pinv * (A * X * B) * B.pinv = A.pinv * A * X * B * B.pinv := by
    simp only [Matrix.mul_assoc]
  rw [h1]
  abel

/-- The `X₀`-projected solution `initProjectedSol A B C X₀` solves `A * X * B = C`. -/
theorem initProjectedSol_mul_eq_of_isConsistent {A : Matrix m p ℝ} {B : Matrix q n ℝ}
    {C : Matrix m n ℝ} (h : IsConsistent A B C) (X₀ : Matrix p q ℝ) :
    A * initProjectedSol A B C X₀ * B = C := by
  rw [initProjectedSol_eq_generalSol]
  exact generalSol_mul_eq_of_isConsistent h X₀

/-- Idempotence of left/right pseudoinverse projection on `leastNormSol`:
`A⁺ A X_* B B⁺ = X_*`. -/
theorem pinv_mul_self_mul_leastNormSol_mul (A : Matrix m p ℝ) (B : Matrix q n ℝ)
    (C : Matrix m n ℝ) :
    A.pinv * A * leastNormSol A B C * B * B.pinv = leastNormSol A B C := by
  rw [leastNormSol_def]
  calc
    A.pinv * A * (A.pinv * C * B.pinv) * B * B.pinv
        = (A.pinv * A * A.pinv) * C * (B.pinv * B * B.pinv) := by simp only [Matrix.mul_assoc]
    _ = A.pinv * C * B.pinv := by
        rw [Matrix.pinv_mul_self_mul_pinv, Matrix.pinv_mul_self_mul_pinv]

/-- Orthogonal complement invariant of `initProjectedSol`:
`X_*⁰ - A⁺ A X_*⁰ B B⁺ = X₀ - A⁺ A X₀ B B⁺`. -/
theorem initProjectedSol_sub_pinv_mul (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ)
    (X₀ : Matrix p q ℝ) :
    initProjectedSol A B C X₀ - A.pinv * A * initProjectedSol A B C X₀ * B * B.pinv =
      X₀ - A.pinv * A * X₀ * B * B.pinv := by
  rw [initProjectedSol_def]
  have hlin :
      A.pinv * A * (leastNormSol A B C + X₀ - A.pinv * A * X₀ * B * B.pinv) * B * B.pinv =
        A.pinv * A * leastNormSol A B C * B * B.pinv +
          A.pinv * A * X₀ * B * B.pinv -
          A.pinv * A * (A.pinv * A * X₀ * B * B.pinv) * B * B.pinv := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  have hidem :
      A.pinv * A * (A.pinv * A * X₀ * B * B.pinv) * B * B.pinv =
        A.pinv * A * X₀ * B * B.pinv := by
    calc
      A.pinv * A * (A.pinv * A * X₀ * B * B.pinv) * B * B.pinv
          = (A.pinv * A * A.pinv) * A * X₀ * (B * B.pinv * B) * B.pinv := by
            simp only [Matrix.mul_assoc]
      _ = A.pinv * A * X₀ * B * B.pinv := by
            rw [Matrix.pinv_mul_self_mul_pinv, Matrix.mul_pinv_mul_self]
  rw [hlin, pinv_mul_self_mul_leastNormSol_mul, hidem, add_sub_cancel_right]
  abel

/-- Orthogonality `⟪X_*, Y - A⁺ A Y B B⁺⟫_ℝ = 0` in the Frobenius inner product (Section 2,
line 307). -/
theorem inner_leastNormSol_sub_pinv_mul_eq_zero (A : Matrix m p ℝ) (B : Matrix q n ℝ)
    (C : Matrix m n ℝ) (Y : Matrix p q ℝ) :
    ⟪leastNormSol A B C, Y - A.pinv * A * Y * B * B.pinv⟫_ℝ = 0 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, leastNormSol_def]
  have hA : (A.pinv * A)ᵀ = A.pinv * A := by
    simpa using (Matrix.isHermitian_pinv_mul A).eq
  have hB : (B * B.pinv)ᵀ = B * B.pinv := by
    simpa using (Matrix.isHermitian_mul_pinv B).eq
  have htr :
      ((A.pinv * C * B.pinv)ᵀ * (A.pinv * A * Y * B * B.pinv)).trace =
        ((A.pinv * C * B.pinv)ᵀ * Y).trace := by
    calc
      ((A.pinv * C * B.pinv)ᵀ * (A.pinv * A * Y * B * B.pinv)).trace
          = (((A.pinv * C * B.pinv)ᵀ * (A.pinv * A) * Y) * (B * B.pinv)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((B * B.pinv) * ((A.pinv * C * B.pinv)ᵀ * (A.pinv * A) * Y)).trace :=
            Matrix.trace_mul_comm _ _
      _ = (((B * B.pinv) * (A.pinv * C * B.pinv)ᵀ * (A.pinv * A)) * Y).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((((A.pinv * A)ᵀ * (A.pinv * C * B.pinv) * (B * B.pinv)ᵀ)ᵀ) * Y).trace := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (((A.pinv * A * (A.pinv * C * B.pinv) * (B * B.pinv))ᵀ) * Y).trace := by
            rw [hA, hB]
      _ = (((A.pinv * C * B.pinv)ᵀ) * Y).trace := by
            have hmid :
                A.pinv * A * (A.pinv * C * B.pinv) * (B * B.pinv) = A.pinv * C * B.pinv := by
              calc
                A.pinv * A * (A.pinv * C * B.pinv) * (B * B.pinv)
                    = (A.pinv * A * A.pinv) * C * (B.pinv * B * B.pinv) := by
                      simp only [Matrix.mul_assoc]
                _ = A.pinv * C * B.pinv := by
                      rw [Matrix.pinv_mul_self_mul_pinv, Matrix.pinv_mul_self_mul_pinv]
            rw [hmid]
  rw [Matrix.mul_sub, Matrix.trace_sub, htr, sub_self]

/-- Pythagorean identity `‖X‖_F² = ‖X_*‖_F² + ‖X - X_*‖_F²` for any solution `X` of
`A * X * B = C` (Section 2, eq. on line 309). -/
theorem norm_sq_eq_norm_leastNormSol_sq_add {A : Matrix m p ℝ} {B : Matrix q n ℝ}
    {C : Matrix m n ℝ} {X : Matrix p q ℝ} (hX : A * X * B = C) :
    ‖X‖ ^ 2 = ‖leastNormSol A B C‖ ^ 2 + ‖X - leastNormSol A B C‖ ^ 2 := by
  have hdecomp : X = leastNormSol A B C + (X - leastNormSol A B C) := by abel
  have hsub : X - leastNormSol A B C = X - A.pinv * A * X * B * B.pinv := by
    rw [leastNormSol_def, ← hX]
    simp only [Matrix.mul_assoc]
  have horth : ⟪leastNormSol A B C, X - leastNormSol A B C⟫_ℝ = 0 := by
    rw [hsub]
    exact inner_leastNormSol_sub_pinv_mul_eq_zero A B C X
  conv_lhs => rw [hdecomp]
  rw [norm_add_sq_real, horth]
  ring

/-- Minimum-Frobenius-norm property `‖leastNormSol A B C‖ ≤ ‖X‖` for every solution `X` of
`A * X * B = C` (Section 2, line 306). -/
theorem norm_leastNormSol_le {A : Matrix m p ℝ} {B : Matrix q n ℝ} {C : Matrix m n ℝ}
    {X : Matrix p q ℝ} (hX : A * X * B = C) :
    ‖leastNormSol A B C‖ ≤ ‖X‖ := by
  have hsq : ‖leastNormSol A B C‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [norm_sq_eq_norm_leastNormSol_sq_add hX]
    linarith [sq_nonneg ‖X - leastNormSol A B C‖]
  nlinarith [norm_nonneg (leastNormSol A B C), norm_nonneg X]

/-- Full-column-rank / full-row-rank specialization: when `A.mulVec` and `B.vecMul` are
injective, `X_* = (Aᵀ * A)⁻¹ * Aᵀ * C * Bᵀ * (B * Bᵀ)⁻¹` (Section 2, line 299). -/
theorem leastNormSol_eq_of_fullColumnRowRank [DecidableEq p] [DecidableEq q]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ} (C : Matrix m n ℝ)
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.vecMul) :
    leastNormSol A B C = (Aᵀ * A)⁻¹ * Aᵀ * C * Bᵀ * (B * Bᵀ)⁻¹ := by
  rw [leastNormSol_def, Matrix.pinv_eq_of_mulVec_injective hA,
    Matrix.pinv_eq_of_vecMul_injective hB]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

/-- Full-row-rank / full-column-rank specialization: when `A.vecMul` and `B.mulVec` are
injective, `X_* = Aᵀ * (A * Aᵀ)⁻¹ * C * (Bᵀ * B)⁻¹ * Bᵀ` (Section 2, line 340). -/
theorem leastNormSol_eq_of_fullRowColumnRank [DecidableEq m] [DecidableEq n]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ} (C : Matrix m n ℝ)
    (hA : Function.Injective A.vecMul) (hB : Function.Injective B.mulVec) :
    leastNormSol A B C = Aᵀ * (A * Aᵀ)⁻¹ * C * (Bᵀ * B)⁻¹ * Bᵀ := by
  rw [leastNormSol_def, Matrix.pinv_eq_of_vecMul_injective hA,
    Matrix.pinv_eq_of_mulVec_injective hB]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

end SolutionAlgebra

section KroneckerAndConditioning

private lemma ofLp_toEuclideanLin {r s : Type*} [Fintype s] [DecidableEq s]
    (M : Matrix r s ℝ) (x : EuclideanSpace ℝ s) :
    (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := rfl

private lemma toEuclideanLin_apply {r s : Type*} [Fintype s] [DecidableEq s]
    (M : Matrix r s ℝ) (x : EuclideanSpace ℝ s) (i : r) :
    (M.toEuclideanLin x) i = (M *ᵥ x.ofLp) i := rfl

private lemma toEuclideanLin_mul_apply {r s t : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t]
    (M : Matrix r s ℝ) (N : Matrix s t ℝ) (x : EuclideanSpace ℝ t) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  ext i
  simp [toEuclideanLin_apply, Matrix.mulVec_mulVec]

private lemma frobenius_norm_sq_eq_sum_sq {r s : Type*} [Fintype r] [Fintype s]
    (M : Matrix r s ℝ) :
    ‖M‖ ^ 2 = ∑ i : r, ∑ j : s, (M i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

variable {m p q n : Type*}

/-- Euclidean norm of vectorized `X.vec` equals Frobenius norm `‖X‖`. -/
theorem norm_toLp_vec_eq_frobenius [Fintype p] [Fintype q] (X : Matrix p q ℝ) :
    ‖WithLp.toLp 2 X.vec‖ = ‖X‖ := by
  have hsq : ‖WithLp.toLp 2 X.vec‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq_sum_sq]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.vec_eq_uncurry, Function.uncurry,
      Fintype.sum_prod_type]
    exact Finset.sum_comm
  nlinarith [norm_nonneg (WithLp.toLp 2 X.vec), norm_nonneg X]

private lemma norm_toLp_vec_sq_eq_frobenius_sq [Fintype p] [Fintype q] (X : Matrix p q ℝ) :
    ‖WithLp.toLp 2 X.vec‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [norm_toLp_vec_eq_frobenius]

/-- Frobenius norm identity `‖Bᵀ ⊗ₖ A‖ ^ 2 = ‖A‖ ^ 2 * ‖B‖ ^ 2` (line 1008). -/
theorem frobenius_norm_kronecker_sq [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) :
    ‖Bᵀ ⊗ₖ A‖ ^ 2 = ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  let e : (n × m) × (q × p) ≃ (m × p) × (q × n) :=
    { toFun := fun ⟨⟨j, i⟩, ⟨l, c⟩⟩ ↦ ⟨⟨i, c⟩, ⟨l, j⟩⟩
      invFun := fun ⟨⟨i, c⟩, ⟨l, j⟩⟩ ↦ ⟨⟨j, i⟩, ⟨l, c⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hlhs : (∑ x : n × m, ∑ y : q × p, ((Bᵀ ⊗ₖ A) x y) ^ 2) =
      ∑ z : (n × m) × (q × p), (A z.1.2 z.2.2) ^ 2 * (B z.2.1 z.1.1) ^ 2 := by
    simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  have hrhs : ((∑ i : m, ∑ c : p, (A i c) ^ 2) * (∑ l : q, ∑ j : n, (B l j) ^ 2)) =
      ∑ w : (m × p) × (q × n), (A w.1.1 w.1.2) ^ 2 * (B w.2.1 w.2.2) ^ 2 := by
    simp only [Fintype.sum_prod_type]
    rw [Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm (f := fun (c : p) (l : q) ↦ ∑ j : n, (A i c) ^ 2 * (B l j) ^ 2)]
    refine Finset.sum_congr rfl fun l _ ↦ Fintype.sum_mul_sum _ _
  rw [hlhs, hrhs]
  exact Equiv.sum_comp e fun w : (m × p) × (q × n) ↦ (A w.1.1 w.1.2) ^ 2 * (B w.2.1 w.2.2) ^ 2

/-- Frobenius norm identity `‖Bᵀ ⊗ₖ A‖ = ‖A‖ * ‖B‖` (line 1008). -/
theorem frobenius_norm_kronecker [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) :
    ‖Bᵀ ⊗ₖ A‖ = ‖A‖ * ‖B‖ := by
  have h := frobenius_norm_kronecker_sq A B
  nlinarith [norm_nonneg (Bᵀ ⊗ₖ A), norm_nonneg A, norm_nonneg B,
    mul_nonneg (norm_nonneg A) (norm_nonneg B)]

/-- Moore–Penrose pseudoinverse distributes over Kronecker products:
`(Bᵀ ⊗ₖ A).pinv = (B.pinv)ᵀ ⊗ₖ A.pinv`. -/
theorem pinv_kronecker [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) :
    (Bᵀ ⊗ₖ A).pinv = (B.pinv)ᵀ ⊗ₖ A.pinv := by
  classical
  symm
  rw [Matrix.eq_pinv_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have hB : Bᵀ * B.pinvᵀ * Bᵀ = Bᵀ := by
      calc
        Bᵀ * B.pinvᵀ * Bᵀ = (B.pinv * B)ᵀ * Bᵀ := by rw [← Matrix.transpose_mul]
        _ = (B * (B.pinv * B))ᵀ := by rw [← Matrix.transpose_mul]
        _ = (B * B.pinv * B)ᵀ := by simp only [Matrix.mul_assoc]
        _ = Bᵀ := by rw [Matrix.mul_pinv_mul_self]
    rw [hB, Matrix.mul_pinv_mul_self]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have hB : B.pinvᵀ * Bᵀ * B.pinvᵀ = B.pinvᵀ := by
      calc
        B.pinvᵀ * Bᵀ * B.pinvᵀ = (B * B.pinv)ᵀ * B.pinvᵀ := by rw [← Matrix.transpose_mul]
        _ = (B.pinv * (B * B.pinv))ᵀ := by rw [← Matrix.transpose_mul]
        _ = (B.pinv * B * B.pinv)ᵀ := by simp only [Matrix.mul_assoc]
        _ = B.pinvᵀ := by rw [Matrix.pinv_mul_self_mul_pinv]
    rw [hB, Matrix.pinv_mul_self_mul_pinv]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul]
    exact (Matrix.isHermitian_pinv_mul B).transpose.kronecker (Matrix.isHermitian_mul_pinv A)
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul]
    exact (Matrix.isHermitian_mul_pinv B).transpose.kronecker (Matrix.isHermitian_pinv_mul A)

/-- Range of `A.toEuclideanLin` is orthogonal to `ker Aᵀ.toEuclideanLin`. -/
theorem range_toEuclideanLin_le_orthogonal_ker_transpose [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] (A : Matrix m p ℝ) :
    LinearMap.range A.toEuclideanLin ≤ (LinearMap.ker Aᵀ.toEuclideanLin)ᗮ := by
  rintro _ ⟨y, rfl⟩ z hz
  rw [LinearMap.mem_ker] at hz
  have hadj : Aᵀ.toEuclideanLin = A.toEuclideanLin.adjoint := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  rw [← LinearMap.adjoint_inner_left, ← hadj, hz, inner_zero_left]

/-- **Lemma 2.1** (first inequality): for any matrix `A : Matrix m p ℝ` and any
`x ∈ range A.toEuclideanLin`, `‖Aᵀ x‖₂² ≥ σ_min²(A) ‖x‖₂²` (eq. on line 347). -/
theorem lemma_2_1_minPosSingularValue [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (A : Matrix m p ℝ) {x : EuclideanSpace ℝ m} (hx : x ∈ LinearMap.range A.toEuclideanLin) :
    A.minPosSingularValue ^ 2 * ‖x‖ ^ 2 ≤ ‖Aᵀ.toEuclideanLin x‖ ^ 2 := by
  have horth : x ∈ (LinearMap.ker Aᵀ.toEuclideanLin)ᗮ :=
    range_toEuclideanLin_le_orthogonal_ker_transpose A hx
  have h := Matrix.sq_minPosSingularValue_mul_norm_sq_le_of_mem_orthogonal_ker Aᵀ horth
  rwa [Matrix.minPosSingularValue_transpose] at h

private lemma inner_mul_pinv_sub_eq_zero [Fintype m] [Fintype p] [DecidableEq m]
    (A : Matrix m p ℝ) (y : EuclideanSpace ℝ m) :
    ⟪(A * A.pinv).toEuclideanLin y, y - (A * A.pinv).toEuclideanLin y⟫_ℝ = 0 := by
  have hadj : (A * A.pinv).toEuclideanLin.adjoint = (A * A.pinv).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    congr 1
    exact Matrix.isHermitian_mul_pinv A
  have hidem : (A * A.pinv) * (A * A.pinv) = A * A.pinv := by
    calc
      (A * A.pinv) * (A * A.pinv) = (A * A.pinv * A) * A.pinv := by simp only [Matrix.mul_assoc]
      _ = A * A.pinv := by rw [Matrix.mul_pinv_mul_self]
  have hcomp : (A * A.pinv).toEuclideanLin ((A * A.pinv).toEuclideanLin y) =
      (A * A.pinv).toEuclideanLin y := by
    rw [← toEuclideanLin_mul_apply, hidem]
  rw [inner_sub_right]
  conv_lhs =>
    arg 2
    rw [← LinearMap.adjoint_inner_right, hadj, hcomp]
  rw [real_inner_comm y]
  exact sub_self _

/-- Spectral norm of `A.pinv` equals `(A.minPosSingularValue)⁻¹`: `‖A⁺‖₂ = 1 / σ_min(A)`
(line 350). -/
theorem spectralNorm_pinv_eq_inv_minPosSingularValue [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] (A : Matrix m p ℝ) :
    A.pinv.spectralNorm = A.minPosSingularValue⁻¹ := by
  by_cases hA : A = 0
  · subst hA
    simp [Matrix.pinv_zero, Matrix.spectralNorm_zero, Matrix.minPosSingularValue_zero]
  have hσpos : 0 < A.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hA
  have hle : A.pinv.spectralNorm ≤ A.minPosSingularValue⁻¹ := by
    rw [Matrix.spectralNorm_le_iff (inv_nonneg.mpr (le_of_lt hσpos))]
    intro y
    set x := A.pinv.toEuclideanLin y
    have hx_orth : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
      have hsub := range_toEuclideanLin_le_orthogonal_ker_transpose Aᵀ
      rw [Matrix.transpose_transpose] at hsub
      apply hsub
      have hpinv_eq : A.pinv = Aᵀ * ((A.pinv)ᵀ * A.pinv) := by
        have hherm : (A.pinv * A)ᵀ = A.pinv * A := by
          simpa using (Matrix.isHermitian_pinv_mul A).eq
        calc
          A.pinv = (A.pinv * A) * A.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
          _ = (A.pinv * A)ᵀ * A.pinv := by rw [hherm]
          _ = Aᵀ * ((A.pinv)ᵀ * A.pinv) := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
      refine ⟨((A.pinv)ᵀ * A.pinv).toEuclideanLin y, ?_⟩
      rw [← toEuclideanLin_mul_apply, ← hpinv_eq]
    have hAx_le_y : ‖A.toEuclideanLin x‖ ≤ ‖y‖ := by
      have hAx : A.toEuclideanLin x = (A * A.pinv).toEuclideanLin y :=
        (toEuclideanLin_mul_apply A A.pinv y).symm
      rw [hAx]
      have hpyth : ‖y‖ ^ 2 =
          ‖(A * A.pinv).toEuclideanLin y‖ ^ 2 + ‖y - (A * A.pinv).toEuclideanLin y‖ ^ 2 := by
        conv_lhs =>
          rw [show y = (A * A.pinv).toEuclideanLin y + (y - (A * A.pinv).toEuclideanLin y) by
            abel]
        rw [norm_add_sq_real, inner_mul_pinv_sub_eq_zero]
        ring
      have hsq : ‖(A * A.pinv).toEuclideanLin y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        linarith [sq_nonneg ‖y - (A * A.pinv).toEuclideanLin y‖]
      nlinarith [norm_nonneg ((A * A.pinv).toEuclideanLin y), norm_nonneg y]
    have hlow := Matrix.minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker A hx_orth
    rw [inv_mul_eq_div, le_div_iff₀' hσpos]
    exact hlow.trans hAx_le_y
  have hge : A.minPosSingularValue⁻¹ ≤ A.pinv.spectralNorm := by
    have hrank_pos : 0 < A.rank := by
      by_contra h0
      push Not at h0
      have hr0 : A.rank = 0 := Nat.eq_zero_of_le_zero h0
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin] at hr0
      have hsub := Module.finrank_zero_iff.mp hr0
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hA
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
      have hmem : A.toEuclideanLin (EuclideanSpace.single j 1) ∈ LinearMap.range A.toEuclideanLin :=
        LinearMap.mem_range_self _ _
      have heq : (⟨A.toEuclideanLin (EuclideanSpace.single j 1), hmem⟩ :
          LinearMap.range A.toEuclideanLin) = 0 := Subsingleton.elim _ _
      have hent := congrArg (fun z : LinearMap.range A.toEuclideanLin ↦ z.1 i) heq
      have hent' : A i j = 0 := by
        simpa [toEuclideanLin_apply, Matrix.mulVec, dotProduct] using hent
      exact hj hent'
    have hr_lt : A.rank - 1 < Module.finrank ℝ (EuclideanSpace ℝ p) := by
      rw [finrank_euclideanSpace]
      exact Nat.lt_of_lt_of_le (Nat.sub_lt hrank_pos zero_lt_one) (Matrix.rank_le_card_width A)
    let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ p)) := ⟨A.rank - 1, hr_lt⟩
    let v := A.toEuclideanLin.rightSingularBasis idx
    have hv_norm : ‖v‖ = 1 := A.toEuclideanLin.rightSingularBasis.orthonormal.1 idx
    have hAv_norm : ‖A.toEuclideanLin v‖ = A.minPosSingularValue := by
      rw [Matrix.minPosSingularValue_def]
      exact A.toEuclideanLin.norm_apply_rightSingularBasis idx
    have hpinv_Av : A.pinv.toEuclideanLin (A.toEuclideanLin v) = v := by
      have heig : (Aᵀ * A).toEuclideanLin v = (A.minPosSingularValue ^ 2) • v := by
        have hadj : A.toEuclideanLin.adjoint = Aᵀ.toEuclideanLin := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
        rw [toEuclideanLin_mul_apply, ← hadj, ← LinearMap.comp_apply,
          A.toEuclideanLin.adjoint_comp_self_rightSingularBasis idx, Matrix.minPosSingularValue_def]
        rfl
      have hpinv_mul_gram : A.pinv * A * (Aᵀ * A) = Aᵀ * A := by
        have hherm : (A.pinv * A)ᵀ = A.pinv * A := by
          simpa using (Matrix.isHermitian_pinv_mul A).eq
        calc
          A.pinv * A * (Aᵀ * A) = (A.pinv * A * Aᵀ) * A := by simp only [Matrix.mul_assoc]
          _ = ((A.pinv * A)ᵀ * Aᵀ) * A := by rw [hherm]
          _ = ((A * (A.pinv * A))ᵀ) * A := by rw [← Matrix.transpose_mul]
          _ = ((A * A.pinv * A)ᵀ) * A := by simp only [Matrix.mul_assoc]
          _ = Aᵀ * A := by rw [Matrix.mul_pinv_mul_self]
      have hσ_ne : A.minPosSingularValue ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hσpos)
      have hv_eq : v = (A.minPosSingularValue ^ 2)⁻¹ • (Aᵀ * A).toEuclideanLin v := by
        rw [heig, smul_smul, inv_mul_cancel₀ hσ_ne, one_smul]
      calc
        A.pinv.toEuclideanLin (A.toEuclideanLin v)
            = (A.pinv * A).toEuclideanLin v := (toEuclideanLin_mul_apply A.pinv A v).symm
        _ = (A.pinv * A).toEuclideanLin
              ((A.minPosSingularValue ^ 2)⁻¹ • (Aᵀ * A).toEuclideanLin v) := by
              conv_lhs => rw [hv_eq]
        _ = (A.minPosSingularValue ^ 2)⁻¹ • ((A.pinv * A * (Aᵀ * A)).toEuclideanLin v) := by
              rw [map_smul, ← toEuclideanLin_mul_apply]
        _ = (A.minPosSingularValue ^ 2)⁻¹ • ((Aᵀ * A).toEuclideanLin v) := by rw [hpinv_mul_gram]
        _ = v := hv_eq.symm
    have hbound := Matrix.norm_toEuclideanLin_le_spectralNorm A.pinv (A.toEuclideanLin v)
    rw [hpinv_Av, hv_norm, hAv_norm] at hbound
    rw [inv_le_iff_one_le_mul₀' hσpos]
    linarith
  exact le_antisymm hle hge

/-- Condition number identity `κ_{F,2}(A) = ‖A‖_F / σ_min(A)` (line 350). -/
theorem frobCondNumber_eq_div_minPosSingularValue [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] (A : Matrix m p ℝ) :
    frobCondNumber A = ‖A‖ / A.minPosSingularValue := by
  rw [frobCondNumber_def, spectralNorm_pinv_eq_inv_minPosSingularValue, div_eq_mul_inv]

/-- **Lemma 2.1** (full statement, eq. on line 347): for any nonzero matrix `A : Matrix m p ℝ`
and any `x ∈ range A.toEuclideanLin`,
`‖Aᵀ x‖₂² ≥ σ_min²(A) ‖x‖₂² = (‖A‖_F² / κ_{F,2}²(A)) ‖x‖₂²`. -/
theorem lemma_2_1 [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    {A : Matrix m p ℝ} (hA : A ≠ 0)
    {x : EuclideanSpace ℝ m} (hx : x ∈ LinearMap.range A.toEuclideanLin) :
    A.minPosSingularValue ^ 2 * ‖x‖ ^ 2 ≤ ‖Aᵀ.toEuclideanLin x‖ ^ 2 ∧
      A.minPosSingularValue ^ 2 = ‖A‖ ^ 2 / frobCondNumber A ^ 2 := by
  refine ⟨lemma_2_1_minPosSingularValue A hx, ?_⟩
  have hσ : A.minPosSingularValue ≠ 0 :=
    ne_of_gt (Matrix.minPosSingularValue_pos_iff.mpr hA)
  have hAnorm : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
  rw [frobCondNumber_eq_div_minPosSingularValue]
  field_simp [hσ, hAnorm]

private lemma spectralNorm_one_kronecker_le [Fintype m] [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix m p ℝ) :
    ((1 : Matrix q q ℝ) ⊗ₖ A).spectralNorm ≤ A.spectralNorm := by
  rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg A)]
  intro w
  let wj (j : q) : EuclideanSpace ℝ p := WithLp.toLp 2 fun k ↦ w.ofLp (j, k)
  have hcoord : ∀ ji : q × m,
      (((1 : Matrix q q ℝ) ⊗ₖ A).toEuclideanLin w) ji = (A.toEuclideanLin (wj ji.1)) ji.2 := by
    intro ⟨j, i⟩
    simp [wj, toEuclideanLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hsq : ‖((1 : Matrix q q ℝ) ⊗ₖ A).toEuclideanLin w‖ ^ 2 ≤
      (A.spectralNorm * ‖w‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [hcoord, Real.norm_eq_abs, sq_abs]
    rw [Fintype.sum_prod_type]
    have hrow_sum : ∀ j : q, ∑ i : m, ((A.toEuclideanLin (wj j)) i) ^ 2 ≤
        A.spectralNorm ^ 2 * ∑ k : p, (w.ofLp (j, k)) ^ 2 := by
      intro j
      have h1 : ∑ i : m, ((A.toEuclideanLin (wj j)) i) ^ 2 = ‖A.toEuclideanLin (wj j)‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq]
      have h2 : ∑ k : p, (w.ofLp (j, k)) ^ 2 = ‖wj j‖ ^ 2 := by
        simp [wj, EuclideanSpace.norm_sq_eq]
      rw [h1, h2]
      have hrow := Matrix.norm_toEuclideanLin_le_spectralNorm A (wj j)
      nlinarith [norm_nonneg (A.toEuclideanLin (wj j)), Matrix.spectralNorm_nonneg A,
        norm_nonneg (wj j)]
    calc
      ∑ j : q, ∑ i : m, ((A.toEuclideanLin (wj j)) i) ^ 2
          ≤ ∑ j : q, A.spectralNorm ^ 2 * ∑ k : p, (w.ofLp (j, k)) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hrow_sum j
      _ = (A.spectralNorm * ‖w‖) ^ 2 := by
            rw [← Finset.mul_sum, mul_pow]
            congr 1
            simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  set lhs := ‖((1 : Matrix q q ℝ) ⊗ₖ A).toEuclideanLin w‖
  set rhs := A.spectralNorm * ‖w‖
  have hlhs : 0 ≤ lhs := norm_nonneg _
  have hrhs : 0 ≤ rhs := mul_nonneg (Matrix.spectralNorm_nonneg A) (norm_nonneg w)
  nlinarith

private lemma spectralNorm_kronecker_one_le [Fintype m] [Fintype q] [Fintype n]
    [DecidableEq m] [DecidableEq q] [DecidableEq n] (B : Matrix q n ℝ) :
    (Bᵀ ⊗ₖ (1 : Matrix m m ℝ)).spectralNorm ≤ B.spectralNorm := by
  rw [← Matrix.spectralNorm_transpose B]
  rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg Bᵀ)]
  intro w
  let wi (i : m) : EuclideanSpace ℝ q := WithLp.toLp 2 fun l ↦ w.ofLp (l, i)
  have hcoord : ∀ ji : n × m,
      ((Bᵀ ⊗ₖ (1 : Matrix m m ℝ)).toEuclideanLin w) ji = (Bᵀ.toEuclideanLin (wi ji.2)) ji.1 := by
    intro ⟨j, i⟩
    simp [wi, toEuclideanLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hsq : ‖(Bᵀ ⊗ₖ (1 : Matrix m m ℝ)).toEuclideanLin w‖ ^ 2 ≤
      (Bᵀ.spectralNorm * ‖w‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [hcoord, Real.norm_eq_abs, sq_abs]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hrow_sum : ∀ i : m, ∑ j : n, ((Bᵀ.toEuclideanLin (wi i)) j) ^ 2 ≤
        Bᵀ.spectralNorm ^ 2 * ∑ l : q, (w.ofLp (l, i)) ^ 2 := by
      intro i
      have h1 : ∑ j : n, ((Bᵀ.toEuclideanLin (wi i)) j) ^ 2 = ‖Bᵀ.toEuclideanLin (wi i)‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq]
      have h2 : ∑ l : q, (w.ofLp (l, i)) ^ 2 = ‖wi i‖ ^ 2 := by
        simp [wi, EuclideanSpace.norm_sq_eq]
      rw [h1, h2]
      have hrow := Matrix.norm_toEuclideanLin_le_spectralNorm Bᵀ (wi i)
      nlinarith [norm_nonneg (Bᵀ.toEuclideanLin (wi i)), Matrix.spectralNorm_nonneg Bᵀ,
        norm_nonneg (wi i)]
    calc
      ∑ i : m, ∑ j : n, ((Bᵀ.toEuclideanLin (wi i)) j) ^ 2
          ≤ ∑ i : m, Bᵀ.spectralNorm ^ 2 * ∑ l : q, (w.ofLp (l, i)) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hrow_sum i
      _ = (Bᵀ.spectralNorm * ‖w‖) ^ 2 := by
            rw [← Finset.mul_sum, mul_pow]
            congr 1
            simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
              Fintype.sum_prod_type]
            exact Finset.sum_comm
  set lhs := ‖(Bᵀ ⊗ₖ (1 : Matrix m m ℝ)).toEuclideanLin w‖
  set rhs := Bᵀ.spectralNorm * ‖w‖
  have hlhs : 0 ≤ lhs := norm_nonneg _
  have hrhs : 0 ≤ rhs := mul_nonneg (Matrix.spectralNorm_nonneg Bᵀ) (norm_nonneg w)
  nlinarith

/-- Spectral norm of Kronecker product: `‖Bᵀ ⊗ₖ A‖₂ = ‖A‖₂ * ‖B‖₂`. -/
theorem spectralNorm_kronecker [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq p] [DecidableEq q] [DecidableEq n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) :
    (Bᵀ ⊗ₖ A).spectralNorm = A.spectralNorm * B.spectralNorm := by
  classical
  have hle : (Bᵀ ⊗ₖ A).spectralNorm ≤ A.spectralNorm * B.spectralNorm := by
    have hfac : Bᵀ ⊗ₖ A = (Bᵀ ⊗ₖ (1 : Matrix m m ℝ)) * ((1 : Matrix q q ℝ) ⊗ₖ A) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hfac, mul_comm]
    exact (Matrix.spectralNorm_mul_le _ _).trans
      (mul_le_mul (spectralNorm_kronecker_one_le B) (spectralNorm_one_kronecker_le A)
        (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _))
  have hge : A.spectralNorm * B.spectralNorm ≤ (Bᵀ ⊗ₖ A).spectralNorm := by
    by_cases hp : IsEmpty p
    · have hA0 : A = 0 := Matrix.ext fun _ j ↦ IsEmpty.elim hp j
      subst hA0
      simp [Matrix.spectralNorm_zero]
    by_cases hq : IsEmpty q
    · have hB0 : B = 0 := Matrix.ext fun j _ ↦ IsEmpty.elim hq j
      subst hB0
      simp [Matrix.spectralNorm_zero]
    rw [not_isEmpty_iff] at hp hq
    have hfinp : 0 < Module.finrank ℝ (EuclideanSpace ℝ p) := by
      rw [finrank_euclideanSpace]
      exact Fintype.card_pos
    have hfinq : 0 < Module.finrank ℝ (EuclideanSpace ℝ q) := by
      rw [finrank_euclideanSpace]
      exact Fintype.card_pos
    let u := A.toEuclideanLin.rightSingularBasis ⟨0, hfinp⟩
    let v := Bᵀ.toEuclideanLin.rightSingularBasis ⟨0, hfinq⟩
    have hu_norm : ‖u‖ = 1 := A.toEuclideanLin.rightSingularBasis.orthonormal.1 ⟨0, hfinp⟩
    have hv_norm : ‖v‖ = 1 := Bᵀ.toEuclideanLin.rightSingularBasis.orthonormal.1 ⟨0, hfinq⟩
    have hAu : ‖A.toEuclideanLin u‖ = A.spectralNorm := by
      rw [← Matrix.singularValue_zero_eq_spectralNorm, Matrix.singularValue_def]
      exact A.toEuclideanLin.norm_apply_rightSingularBasis ⟨0, hfinp⟩
    have hBv : ‖Bᵀ.toEuclideanLin v‖ = B.spectralNorm := by
      rw [← Matrix.spectralNorm_transpose B, ← Matrix.singularValue_zero_eq_spectralNorm,
        Matrix.singularValue_def]
      exact Bᵀ.toEuclideanLin.norm_apply_rightSingularBasis ⟨0, hfinq⟩
    let uv : EuclideanSpace ℝ (q × p) := WithLp.toLp 2 fun ji ↦ v.ofLp ji.1 * u.ofLp ji.2
    have huv_norm : ‖uv‖ = 1 := by
      have hsq : ‖uv‖ ^ 2 = 1 := by
        simp only [uv, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
          Fintype.sum_prod_type, mul_pow]
        have h1 : (∑ x : q, ∑ x_1 : p, v.ofLp x ^ 2 * u.ofLp x_1 ^ 2) =
            (∑ x : q, v.ofLp x ^ 2) * (∑ x_1 : p, u.ofLp x_1 ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
        rw [h1]
        have hv1 : ∑ x : q, v.ofLp x ^ 2 = 1 := by
          have := congrArg (fun t : ℝ ↦ t ^ 2) hv_norm
          simpa [EuclideanSpace.norm_sq_eq] using this
        have hu1 : ∑ x : p, u.ofLp x ^ 2 = 1 := by
          have := congrArg (fun t : ℝ ↦ t ^ 2) hu_norm
          simpa [EuclideanSpace.norm_sq_eq] using this
        rw [hv1, hu1, mul_one]
      nlinarith [norm_nonneg uv]
    have hKuv : ‖(Bᵀ ⊗ₖ A).toEuclideanLin uv‖ = A.spectralNorm * B.spectralNorm := by
      have hsq : ‖(Bᵀ ⊗ₖ A).toEuclideanLin uv‖ ^ 2 =
          (A.spectralNorm * B.spectralNorm) ^ 2 := by
        have hvec : ((Bᵀ ⊗ₖ A).toEuclideanLin uv).ofLp =
            fun ni ↦ (Bᵀ *ᵥ v.ofLp) ni.1 * (A *ᵥ u.ofLp) ni.2 := by
          rw [ofLp_toEuclideanLin]
          exact Matrix.kronecker_mulVec_mul (R := ℝ) (A := Bᵀ) (B := A) v.ofLp u.ofLp
        simp only [EuclideanSpace.norm_sq_eq, hvec, Real.norm_eq_abs, sq_abs,
          Fintype.sum_prod_type, mul_pow]
        have h1 : (∑ x : n, ∑ x_1 : m, (Bᵀ *ᵥ v.ofLp) x ^ 2 * (A *ᵥ u.ofLp) x_1 ^ 2) =
            (∑ x : n, (Bᵀ *ᵥ v.ofLp) x ^ 2) * (∑ x_1 : m, (A *ᵥ u.ofLp) x_1 ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
        have hv1 : ∑ x : n, (Bᵀ *ᵥ v.ofLp) x ^ 2 = B.spectralNorm ^ 2 := by
          have := congrArg (fun t : ℝ ↦ t ^ 2) hBv
          simpa [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanLin] using this
        have hu1 : ∑ x_1 : m, (A *ᵥ u.ofLp) x_1 ^ 2 = A.spectralNorm ^ 2 := by
          have := congrArg (fun t : ℝ ↦ t ^ 2) hAu
          simpa [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanLin] using this
        rw [h1, hv1, hu1, mul_comm]
      nlinarith [norm_nonneg ((Bᵀ ⊗ₖ A).toEuclideanLin uv), Matrix.spectralNorm_nonneg A,
        Matrix.spectralNorm_nonneg B,
        mul_nonneg (Matrix.spectralNorm_nonneg A) (Matrix.spectralNorm_nonneg B)]
    have hbound := Matrix.norm_toEuclideanLin_le_spectralNorm (Bᵀ ⊗ₖ A) uv
    rw [hKuv, huv_norm, mul_one] at hbound
    exact hbound
  exact le_antisymm hle hge

/-- Smallest positive singular value of Kronecker product:
`σ_min(Bᵀ ⊗ₖ A) = σ_min(A) * σ_min(B)`. -/
theorem minPosSingularValue_kronecker [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq p] [DecidableEq q] [DecidableEq n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) :
    (Bᵀ ⊗ₖ A).minPosSingularValue = A.minPosSingularValue * B.minPosSingularValue := by
  classical
  by_cases hA : A = 0
  · subst hA
    simp [Matrix.minPosSingularValue_zero]
  by_cases hB : B = 0
  · subst hB
    simp [Matrix.minPosSingularValue_zero]
  have hinv :
      ((Bᵀ ⊗ₖ A).minPosSingularValue)⁻¹ = (A.minPosSingularValue * B.minPosSingularValue)⁻¹ := by
    rw [← spectralNorm_pinv_eq_inv_minPosSingularValue, pinv_kronecker, spectralNorm_kronecker,
      spectralNorm_pinv_eq_inv_minPosSingularValue, spectralNorm_pinv_eq_inv_minPosSingularValue,
      mul_inv]
  exact inv_injective hinv

/-- Kronecker condition number identity for nonzero `A` and `B`:
`‖Bᵀ ⊗ₖ A‖_F² / κ_{F,2}²(Bᵀ ⊗ₖ A) = σ_min²(A) * σ_min²(B)` (eq. (4.6)). -/
theorem frobenius_div_frobCondNumber_kronecker_sq [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq m] [DecidableEq p] [DecidableEq n]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    ‖Bᵀ ⊗ₖ A‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 =
      A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 := by
  classical
  have hAB : Bᵀ ⊗ₖ A ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hA
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hB
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hi
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hr
    have hent := congrArg (fun M : Matrix (n × m) (q × p) ℝ ↦ M (c₀, i) (r, j₀)) h0
    simp only [Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.zero_apply,
      mul_eq_zero] at hent
    rcases hent with h1' | h2'
    · exact hc₀ h1'
    · exact hj₀ h2'
  rw [← (lemma_2_1 hAB (x := 0) (Submodule.zero_mem _)).2, minPosSingularValue_kronecker, mul_pow]

/-- Kronecker-product lower bound from Lemma 2.1 (line 924): for `A ≠ 0`, `B ≠ 0`, and
`X.vec ∈ range (B ⊗ₖ Aᵀ).toEuclideanLin`,
`‖A * X * B‖_F² ≥ (‖Bᵀ ⊗ₖ A‖_F² / κ_{F,2}²(Bᵀ ⊗ₖ A)) * ‖X‖_F² = σ_min²(A) σ_min²(B) ‖X‖_F²`. -/
theorem norm_mul_mul_sq_ge_of_mem_range_kronecker [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq m] [DecidableEq p] [DecidableEq n]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ} (hA : A ≠ 0) (hB : B ≠ 0) {X : Matrix p q ℝ}
    (hX : WithLp.toLp 2 X.vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin) :
    A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 * ‖X‖ ^ 2 ≤ ‖A * X * B‖ ^ 2 ∧
      (‖Bᵀ ⊗ₖ A‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2) * ‖X‖ ^ 2 ≤ ‖A * X * B‖ ^ 2 := by
  classical
  have htr : (B ⊗ₖ Aᵀ)ᵀ = Bᵀ ⊗ₖ A := by
    rw [Matrix.transpose_kronecker, Matrix.transpose_transpose]
  have hAB : B ⊗ₖ Aᵀ ≠ 0 := by
    intro h0
    have h0' := congrArg Matrix.transpose h0
    rw [htr, Matrix.transpose_zero] at h0'
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hA
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hB
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hi
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hr
    have hent := congrArg (fun M : Matrix (n × m) (q × p) ℝ ↦ M (c₀, i) (r, j₀)) h0'
    simp only [Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.zero_apply,
      mul_eq_zero] at hent
    rcases hent with h1' | h2'
    · exact hc₀ h1'
    · exact hj₀ h2'
  obtain ⟨h1, _⟩ := lemma_2_1 hAB hX
  have hsv : (B ⊗ₖ Aᵀ).minPosSingularValue = A.minPosSingularValue * B.minPosSingularValue := by
    rw [← Matrix.minPosSingularValue_transpose (B ⊗ₖ Aᵀ), htr, minPosSingularValue_kronecker]
  have hvec_AXB : ((B ⊗ₖ Aᵀ)ᵀ).toEuclideanLin (WithLp.toLp 2 X.vec) =
      WithLp.toLp 2 (A * X * B).vec := by
    ext ni
    rw [ofLp_toEuclideanLin]
    have hmul := congrFun (Matrix.kronecker_mulVec_vec A X Bᵀ) ni
    simpa [htr] using hmul
  rw [hsv, mul_pow, norm_toLp_vec_sq_eq_frobenius_sq, hvec_AXB,
    norm_toLp_vec_sq_eq_frobenius_sq] at h1
  refine ⟨h1, ?_⟩
  rw [frobenius_div_frobCondNumber_kronecker_sq hA hB]
  exact h1

end KroneckerAndConditioning

end

end Papers.arxiv_2408_05444
