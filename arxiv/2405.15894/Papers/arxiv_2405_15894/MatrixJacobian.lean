module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Iutzeler, Edouard Pauwels, Samuel
   Vaiter, "Derivatives of Stochastic Gradient Descent in parametric optimization",
   arXiv:2405.15894 (v1), https://arxiv.org/abs/2405.15894. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Calculus.DomainTaylor
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Rectangular Euclidean Matrix-Operator Bridges and Coordinate Jacobians

Rectangular matrix-to-continuous-linear-map bridges on Euclidean spaces, mixed operator–Frobenius
norm bounds, and coordinate Jacobian matrix calculus (`jacobianMatrix`,
`euclideanCLM_jacobianMatrix`, `jacobianMatrix_comp`) supporting
`Papers/arxiv_2405_15894/Setup.lean`.

## Main declarations

* `Papers.arxiv_2405_15894.euclideanCLM`, `Papers.arxiv_2405_15894.frobenius_norm_sq_eq_sum`,
  `Papers.arxiv_2405_15894.frobenius_norm_mul_le_euclideanCLM`,
  `Papers.arxiv_2405_15894.frobenius_norm_mul_le_toEuclideanCLM`,
  `Papers.arxiv_2405_15894.l2_opNorm_le_frobenius`: rectangular Euclidean matrix-operator bridge
  and mixed operator–Frobenius norm bounds.
* `Papers.arxiv_2405_15894.jacobianMatrix`,
  `Papers.arxiv_2405_15894.euclideanCLM_jacobianMatrix`,
  `Papers.arxiv_2405_15894.toEuclideanCLM_jacobianMatrix`,
  `Papers.arxiv_2405_15894.jacobianMatrix_comp`: coordinate Jacobian matrix, Fréchet-derivative
  identifications, and chain rule.

## Source correspondence

* Supports `Parts/setup.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2405_15894

/-! ### 1. Rectangular Euclidean Matrix-Operator Bridges and Mixed Norm Bounds -/

/-- Continuous linear map `EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m` induced by a (possibly
rectangular) real matrix `A : Matrix m n ℝ` in the standard orthonormal bases. -/
def euclideanCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

theorem euclideanCLM_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    euclideanCLM A = (Matrix.toEuclideanLin A).toContinuousLinearMap :=
  by rfl

@[simp, grind =]
theorem euclideanCLM_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    euclideanCLM A v = Matrix.toEuclideanLin A v :=
  by rfl

theorem ofLp_euclideanCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (euclideanCLM A v).ofLp = A *ᵥ v.ofLp :=
  by rfl

/-- For square matrices, `euclideanCLM A` coincides with `Matrix.toEuclideanCLM (𝕜 := ℝ) A`. -/
theorem euclideanCLM_eq_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    euclideanCLM A = Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
  ext v i
  simp [Matrix.ofLp_toEuclideanCLM]

/-- The operator norm of `euclideanCLM A` equals the `L2Operator` norm of `A`. -/
theorem norm_euclideanCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    ‖euclideanCLM A‖ =
      @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A :=
  by rfl

@[simp]
theorem euclideanCLM_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    euclideanCLM (0 : Matrix m n ℝ) = 0 := by
  ext v i; simp

@[simp]
theorem euclideanCLM_one {n : Type*} [Fintype n] [DecidableEq n] :
    euclideanCLM (1 : Matrix n n ℝ) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n) := by
  ext v i; simp

@[simp]
theorem euclideanCLM_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) :
    euclideanCLM (A + B) = euclideanCLM A + euclideanCLM B := by
  ext v i; simp

@[simp]
theorem euclideanCLM_sub {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) :
    euclideanCLM (A - B) = euclideanCLM A - euclideanCLM B := by
  ext v i; simp

@[simp]
theorem euclideanCLM_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (c : ℝ) (A : Matrix m n ℝ) :
    euclideanCLM (c • A) = c • euclideanCLM A := by
  ext v i; simp

theorem euclideanCLM_mul {l m n : Type*} [Fintype l] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    euclideanCLM (A * B) = (euclideanCLM A).comp (euclideanCLM B) := by
  ext v i; simp [Matrix.mulVec_mulVec]

theorem euclideanCLM_injective {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    Function.Injective (euclideanCLM (m := m) (n := n)) := by
  intro A B hAB
  exact Matrix.toEuclideanLin.injective (LinearMap.toContinuousLinearMap.injective hAB)

/-- Expansion of a Euclidean vector in the standard orthonormal basis `EuclideanSpace.single`. -/
theorem euclideanSpace_eq_sum_single {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) :
    v = ∑ j : n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
  have hs := ((EuclideanSpace.basisFun n ℝ).sum_repr' v).symm
  simp_rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply] at hs
  exact hs

section FrobeniusOperatorBounds

open scoped Matrix.Norms.Frobenius

/-- The Frobenius norm of a real matrix `A` satisfies `‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2`. -/
theorem frobenius_norm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul]
  simp [sq]

/-- Mixed operator–Frobenius submultiplicativity `‖A * B‖_F ≤ ‖euclideanCLM A‖ * ‖B‖_F`. -/
theorem frobenius_norm_mul_le_euclideanCLM {l m n : Type*} [Fintype l] [Fintype m]
    [DecidableEq m] [Fintype n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    ‖A * B‖ ≤ ‖euclideanCLM A‖ * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, Finset.sum_comm]
  have hcol : ∀ j : n, ∑ i : l, ((A * B) i j) ^ 2 ≤
      ‖euclideanCLM A‖ ^ 2 * ∑ k : m, (B k j) ^ 2 := by
    intro j
    let bj : EuclideanSpace ℝ m := WithLp.toLp 2 (fun k ↦ B k j)
    have h1 : ∑ i : l, ((A * B) i j) ^ 2 = ‖euclideanCLM A bj‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [bj, Matrix.mul_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    have h2 : ∑ k : m, (B k j) ^ 2 = ‖bj‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [bj, Real.norm_eq_abs, sq_abs]
    rw [h1, h2, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((euclideanCLM A).le_opNorm bj) 2
  calc
    ∑ j : n, ∑ i : l, ((A * B) i j) ^ 2
        ≤ ∑ j : n, ‖euclideanCLM A‖ ^ 2 * ∑ k : m, (B k j) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hcol j
    _ = ‖euclideanCLM A‖ ^ 2 * ∑ k : m, ∑ j : n, (B k j) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]

/-- Mixed operator–Frobenius submultiplicativity `‖A * B‖_F ≤ ‖A.toEuclideanCLM‖ * ‖B‖_F`. -/
theorem frobenius_norm_mul_le_toEuclideanCLM {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) :
    ‖A * B‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖B‖ := by
  rw [← euclideanCLM_eq_toEuclideanCLM]
  exact frobenius_norm_mul_le_euclideanCLM A B

/-- The Euclidean operator norm of any real matrix is bounded by its Frobenius norm. -/
theorem l2_opNorm_le_frobenius {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    ‖euclideanCLM A‖ ≤ ‖A‖ := by
  rw [norm_euclideanCLM]
  refine (TauCeti.l2_opNorm_le_frobenius_norm A).trans_eq ?_
  rw [← frobenius_norm_sq_eq_sum, Real.sqrt_sq (norm_nonneg _)]

end FrobeniusOperatorBounds

/-! ### 2. Coordinate Jacobian Matrix and Chain Rule -/

/-- Coordinate Jacobian matrix `∂φ(θ) ∈ ℝ^{d × m}` of a map
`φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)` at `θ`. -/
def jacobianMatrix {m d : ℕ}
    (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin m)) : Matrix (Fin d) (Fin m) ℝ :=
  fun i j ↦ (fderiv ℝ φ θ (EuclideanSpace.single j 1)).ofLp i

theorem jacobianMatrix_def {m d : ℕ}
    (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin m)) :
    jacobianMatrix φ θ = fun i j ↦ (fderiv ℝ φ θ (EuclideanSpace.single j 1)).ofLp i :=
  by rfl

@[simp, grind =]
theorem jacobianMatrix_apply {m d : ℕ}
    (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin m)) (i : Fin d) (j : Fin m) :
    jacobianMatrix φ θ i j = (fderiv ℝ φ θ (EuclideanSpace.single j 1)).ofLp i :=
  by rfl

/-- Exact identification between `euclideanCLM (jacobianMatrix φ θ)` and `fderiv ℝ φ θ`. -/
@[simp]
theorem euclideanCLM_jacobianMatrix {m d : ℕ}
    (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin m)) :
    euclideanCLM (jacobianMatrix φ θ) = fderiv ℝ φ θ := by
  ext v i
  rw [ofLp_euclideanCLM]
  change (jacobianMatrix φ θ *ᵥ v.ofLp) i = (fderiv ℝ φ θ v).ofLp i
  rw [Matrix.mulVec, dotProduct]
  conv_rhs => rw [euclideanSpace_eq_sum_single v, map_sum]
  simp [WithLp.ofLp_sum, WithLp.ofLp_smul, jacobianMatrix_apply, mul_comm]

@[simp]
theorem toEuclideanLin_jacobianMatrix {m d : ℕ}
    (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin m)) :
    Matrix.toEuclideanLin (jacobianMatrix φ θ) = (fderiv ℝ φ θ).toLinearMap :=
  congrArg ContinuousLinearMap.toLinearMap (euclideanCLM_jacobianMatrix φ θ)

@[simp]
theorem toEuclideanCLM_jacobianMatrix {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix φ x) = fderiv ℝ φ x := by
  rw [← euclideanCLM_eq_toEuclideanCLM, euclideanCLM_jacobianMatrix]

@[simp]
theorem jacobianMatrix_const {m d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin m)) :
    jacobianMatrix (fun _ ↦ c) θ = 0 := by
  apply euclideanCLM_injective; simp

@[simp, grind =]
theorem jacobianMatrix_id {m : ℕ} (θ : EuclideanSpace ℝ (Fin m)) :
    jacobianMatrix id θ = 1 := by
  apply euclideanCLM_injective; simp

theorem jacobianMatrix_add {m d : ℕ}
    {φ ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin m)}
    (hφ : DifferentiableAt ℝ φ θ) (hψ : DifferentiableAt ℝ ψ θ) :
    jacobianMatrix (fun θ' ↦ φ θ' + ψ θ') θ = jacobianMatrix φ θ + jacobianMatrix ψ θ := by
  apply euclideanCLM_injective
  rw [euclideanCLM_jacobianMatrix, euclideanCLM_add, euclideanCLM_jacobianMatrix,
    euclideanCLM_jacobianMatrix, fderiv_fun_add hφ hψ]

theorem jacobianMatrix_sub {m d : ℕ}
    {φ ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin m)}
    (hφ : DifferentiableAt ℝ φ θ) (hψ : DifferentiableAt ℝ ψ θ) :
    jacobianMatrix (fun θ' ↦ φ θ' - ψ θ') θ = jacobianMatrix φ θ - jacobianMatrix ψ θ := by
  apply euclideanCLM_injective
  rw [euclideanCLM_jacobianMatrix, euclideanCLM_sub, euclideanCLM_jacobianMatrix,
    euclideanCLM_jacobianMatrix, fderiv_fun_sub hφ hψ]

@[simp]
theorem jacobianMatrix_smul {m d : ℕ} (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin m)) :
    jacobianMatrix (fun θ' ↦ c • φ θ') θ = c • jacobianMatrix φ θ := by
  ext i j
  change (fderiv ℝ (fun θ' ↦ c • φ θ') θ (EuclideanSpace.single j 1)).ofLp i =
    c * (fderiv ℝ φ θ (EuclideanSpace.single j 1)).ofLp i
  by_cases hφ : DifferentiableAt ℝ φ θ
  · rw [fderiv_fun_const_smul hφ]
    rfl
  · by_cases hc : c = 0
    · subst hc
      simp
    · have hnot : ¬DifferentiableAt ℝ (fun θ' ↦ c • φ θ') θ := by
        intro hd
        have heq : φ = fun θ' ↦ c⁻¹ • (c • φ θ') := by
          ext θ' k
          simp [hc]
        exact hφ (heq ▸ hd.const_smul c⁻¹)
      have h1 : fderiv ℝ (fun θ' ↦ c • φ θ') θ = 0 := by
        rw [← fderivWithin_univ]
        exact fderivWithin_zero_of_not_differentiableWithinAt
          (mt differentiableWithinAt_univ.mp hnot)
      have h2 : fderiv ℝ φ θ = 0 := by
        rw [← fderivWithin_univ]
        exact fderivWithin_zero_of_not_differentiableWithinAt
          (mt differentiableWithinAt_univ.mp hφ)
      simp [h1, h2]

/-- Chain rule for `jacobianMatrix`:
`jacobianMatrix (ψ ∘ φ) θ = jacobianMatrix ψ (φ θ) * jacobianMatrix φ θ`. -/
theorem jacobianMatrix_comp {m n d : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {θ : EuclideanSpace ℝ (Fin m)}
    (hφ : DifferentiableAt ℝ φ θ) (hψ : DifferentiableAt ℝ ψ (φ θ)) :
    jacobianMatrix (ψ ∘ φ) θ = jacobianMatrix ψ (φ θ) * jacobianMatrix φ θ := by
  apply euclideanCLM_injective
  rw [euclideanCLM_jacobianMatrix, euclideanCLM_mul, euclideanCLM_jacobianMatrix,
    euclideanCLM_jacobianMatrix, fderiv_comp θ hψ hφ]

theorem l2_opNorm_jacobianMatrix {m d : ℕ}
    (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin m)) :
    @Norm.norm (Matrix (Fin d) (Fin m) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
      (jacobianMatrix φ θ) = ‖fderiv ℝ φ θ‖ := by
  rw [← norm_euclideanCLM, euclideanCLM_jacobianMatrix]

open scoped Matrix.Norms.Frobenius in
theorem norm_fderiv_le_frobenius_jacobianMatrix {m d : ℕ}
    (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ φ θ‖ ≤ ‖jacobianMatrix φ θ‖ := by
  rw [← euclideanCLM_jacobianMatrix]
  exact l2_opNorm_le_frobenius (jacobianMatrix φ θ)

open scoped Matrix.Norms.Frobenius in
theorem frobenius_jacobianMatrix_le_sqrt_mul_norm_fderiv {m d : ℕ}
    (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin m)) :
    ‖jacobianMatrix φ θ‖ ≤ Real.sqrt m * ‖fderiv ℝ φ θ‖ := by
  have h := Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm (jacobianMatrix φ θ)
  simpa only [Fintype.card_fin, l2_opNorm_jacobianMatrix] using h

end Papers.arxiv_2405_15894
