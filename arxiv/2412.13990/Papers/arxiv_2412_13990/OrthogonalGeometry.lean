module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foivos Alimisis, Bart Vandereycken, "A
   geodesic convexity-like structure for the polar decomposition of a square matrix",
   arXiv:2412.13990, https://arxiv.org/abs/2412.13990. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Riemannian Geometry of the Orthogonal Group

This module formalizes the foundational Riemannian geometry of the orthogonal group
$\mathbb{O}(n) = \mathrm{Matrix.orthogonalGroup}\ n\ \mathbb{R}$ equipped with the bi-invariant
Euclidean (Frobenius) metric $\langle V, W \rangle_X = \mathrm{Tr}(W^T V)$, corresponding to
Section 3 of Alimisis and Vandereycken (`arXiv:2412.13990`).

## Main declarations

* `Papers.arxiv_2412_13990.skewPart`: skew-symmetric projection
  $\mathrm{skew}(M) = \frac{1}{2}(M - M^T)$.
* `Papers.arxiv_2412_13990.IsOrthTangent`: tangent space membership
  $V \in T_X \mathbb{O}(n) \iff X^T V \in \mathfrak{so}(n)$.
* `Papers.arxiv_2412_13990.orthProj`: orthogonal projection
  $P_X(Z) = X\,\mathrm{skew}(X^T Z)$ onto $T_X \mathbb{O}(n)$.
* `Papers.arxiv_2412_13990.orthExp`: Riemannian exponential map
  $\exp_X(V) = X \exp_m(\mathrm{skew}(X^T V))$ on $\mathbb{O}(n)$.
* `Papers.arxiv_2412_13990.orthParallelTransport`: parallel transport
  $\Gamma_X^Y(V) = Y (X^T Y (X^T V) Y^T X)$ on $\mathbb{O}(n)$.
* `Papers.arxiv_2412_13990.orth_isUnit`, `Papers.arxiv_2412_13990.orth_inv_eq_transpose`:
  unit and inverse-transpose identities for matrices in $\mathbb{O}(n)$.
* `Papers.arxiv_2412_13990.IsOrthSmoothCurve`, `Papers.arxiv_2412_13990.orthCurveLength`,
  `Papers.arxiv_2412_13990.orthDist`: smooth curves in $\mathbb{O}(n)$, Riemannian curve
  length, and geodesic distance on $\mathbb{O}(n)$.

## Source correspondence

* `main.tex` Section 3 (`\label{eq:orth_proj}`, parallel transport at line 197, Riemannian
  distance at line 203).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_13990

/-! ### 1. Skew-Symmetric Matrices, Tangent Spaces, and Orthogonal Projection -/

section SkewPart

variable {n : Type*}

/-- Skew-symmetric part $\mathrm{skew}(M) = \frac{1}{2}(M - M^T)$ of a real square matrix. -/
noncomputable def skewPart (M : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (M - Mᵀ)

/-- Definitional expansion of `skewPart`. -/
theorem skewPart_def (M : Matrix n n ℝ) :
    skewPart M = (1 / 2 : ℝ) • (M - Mᵀ) :=
  rfl

/-- `skewPart M` is skew-symmetric: `(skewPart M)ᵀ = -skewPart M`. -/
@[simp]
theorem transpose_skewPart (M : Matrix n n ℝ) :
    (skewPart M)ᵀ = -skewPart M := by
  rw [skewPart_def, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose,
    ← neg_sub, smul_neg]

/-- `skewPart M` belongs to `skewAdjoint (Matrix n n ℝ)`. -/
theorem skewPart_mem_skewAdjoint (M : Matrix n n ℝ) :
    skewPart M ∈ skewAdjoint (Matrix n n ℝ) := by
  change star (skewPart M) = -skewPart M
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact transpose_skewPart M

/-- `skewPart` fixes every skew-symmetric matrix. -/
@[simp]
theorem skewPart_of_transpose_eq_neg {Ω : Matrix n n ℝ} (hΩ : Ωᵀ = -Ω) :
    skewPart Ω = Ω := by
  rw [skewPart_def, hΩ, sub_neg_eq_add, ← two_smul ℝ Ω, smul_smul]
  norm_num

/-- `skewPart` annihilates every symmetric matrix. -/
@[simp]
theorem skewPart_of_isSymm {S : Matrix n n ℝ} (hS : S.IsSymm) :
    skewPart S = 0 := by
  rw [skewPart_def, hS.eq, sub_self, smul_zero]

/-- `skewPart` is `ℝ`-linear (additive). -/
@[simp]
theorem skewPart_add (A B : Matrix n n ℝ) :
    skewPart (A + B) = skewPart A + skewPart B := by
  rw [skewPart_def, skewPart_def, skewPart_def, Matrix.transpose_add, add_sub_add_comm, smul_add]

/-- `skewPart` is `ℝ`-linear (negation). -/
@[simp]
theorem skewPart_neg (A : Matrix n n ℝ) :
    skewPart (-A) = -skewPart A := by
  rw [skewPart_def, skewPart_def, Matrix.transpose_neg, neg_sub_neg, ← neg_sub, smul_neg]

/-- `skewPart` is `ℝ`-linear (subtraction). -/
@[simp]
theorem skewPart_sub (A B : Matrix n n ℝ) :
    skewPart (A - B) = skewPart A - skewPart B := by
  rw [sub_eq_add_neg, skewPart_add, skewPart_neg, sub_eq_add_neg]

/-- `skewPart` commutes with scalar multiplication. -/
@[simp]
theorem skewPart_smul (c : ℝ) (A : Matrix n n ℝ) :
    skewPart (c • A) = c • skewPart A := by
  rw [skewPart_def, skewPart_def, Matrix.transpose_smul, ← smul_sub, smul_comm]

/-- The trace of the product of a symmetric matrix and a skew-symmetric matrix is zero. -/
theorem trace_mul_eq_zero_of_isSymm_of_transpose_eq_neg [Fintype n] {S Ω : Matrix n n ℝ}
    (hS : S.IsSymm) (hΩ : Ωᵀ = -Ω) :
    Matrix.trace (S * Ω) = 0 := by
  have h1 : Matrix.trace (S * Ω) = Matrix.trace ((S * Ω)ᵀ) :=
    (Matrix.trace_transpose (S * Ω)).symm
  rw [Matrix.transpose_mul, hS.eq, hΩ, Matrix.neg_mul, Matrix.trace_neg,
    Matrix.trace_mul_comm Ω S] at h1
  linarith

end SkewPart

section TangentAndProjection

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Helper unpacking `X * Xᵀ = 1` from `X : Matrix.orthogonalGroup n ℝ`. -/
theorem orth_mul_transpose_self (X : Matrix.orthogonalGroup n ℝ) :
    (X : Matrix n n ℝ) * (X : Matrix n n ℝ)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (A := (X : Matrix n n ℝ))).mp X.2

/-- Helper unpacking `Xᵀ * X = 1` from `X : Matrix.orthogonalGroup n ℝ`. -/
theorem orth_transpose_mul_self (X : Matrix.orthogonalGroup n ℝ) :
    (X : Matrix n n ℝ)ᵀ * (X : Matrix n n ℝ) = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (A := (X : Matrix n n ℝ))).mp X.2

/-- Every orthogonal matrix `P ∈ O(n)` is a unit in `Matrix n n ℝ`. -/
theorem orth_isUnit (P : Matrix.orthogonalGroup n ℝ) : IsUnit (P : Matrix n n ℝ) :=
  ⟨⟨(P : Matrix n n ℝ), (P : Matrix n n ℝ)ᵀ, orth_mul_transpose_self P,
    orth_transpose_mul_self P⟩, rfl⟩

/-- Matrix inverse of `P ∈ O(n)` equals its transpose `Pᵀ`. -/
theorem orth_inv_eq_transpose (P : Matrix.orthogonalGroup n ℝ) :
    (P : Matrix n n ℝ)⁻¹ = (P : Matrix n n ℝ)ᵀ :=
  Matrix.inv_eq_right_inv (orth_mul_transpose_self P)

/-- Matrix exponential of a real skew-symmetric matrix lies in `O(n)`. -/
theorem exp_mem_orthogonalGroup_of_transpose_eq_neg {A : Matrix n n ℝ} (hA : Aᵀ = -A) :
    NormedSpace.exp A ∈ Matrix.orthogonalGroup n ℝ := by
  refine Matrix.exp_mem_orthogonalGroup_of_mem_so _ ?_
  rw [Matrix.mem_so_iff_mem_skewAdjoint]
  change star A = -A
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Orthogonal matrices preserve the Euclidean norm `‖Q *ᵥ x‖₂ = ‖x‖₂`. -/
theorem orth_mulVec_norm_eq (Q : Matrix.orthogonalGroup n ℝ) (x : EuclideanSpace ℝ n) :
    ‖(EuclideanSpace.equiv n ℝ).symm ((Q : Matrix n n ℝ) *ᵥ x.ofLp)‖ = ‖x‖ := by
  have hsq :
      ‖(EuclideanSpace.equiv n ℝ).symm ((Q : Matrix n n ℝ) *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← @real_inner_self_eq_norm_sq (EuclideanSpace ℝ n),
      ← @real_inner_self_eq_norm_sq (EuclideanSpace ℝ n)]
    change Inner.inner ℝ ((Q : Matrix n n ℝ).toEuclideanLin x)
        ((Q : Matrix n n ℝ).toEuclideanLin x) = Inner.inner ℝ x x
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hcomp :
        ((Q : Matrix n n ℝ)ᵀ).toEuclideanLin ((Q : Matrix n n ℝ).toEuclideanLin x) = x := by
      ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [Matrix.mulVec_mulVec, orth_transpose_mul_self Q, Matrix.one_mulVec]
    rw [hcomp]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Euclidean operator norm of any orthogonal matrix `Q ∈ O(n)` is at most `1`. -/
theorem l2_opNorm_orth_le_one (Q : Matrix.orthogonalGroup n ℝ) :
    (open scoped Matrix.Norms.L2Operator in ‖(Q : Matrix n n ℝ)‖) ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff zero_le_one]
  intro x
  change ‖(EuclideanSpace.equiv n ℝ).symm ((Q : Matrix n n ℝ) *ᵥ x.ofLp)‖ ≤ 1 * ‖x‖
  rw [one_mul]
  exact (orth_mulVec_norm_eq Q x).le

/-- Left multiplication by `Q ∈ O(n)` preserves the Euclidean operator norm. -/
theorem l2_opNorm_mul_left_orth (Q : Matrix.orthogonalGroup n ℝ) (A : Matrix n n ℝ) :
    (open scoped Matrix.Norms.L2Operator in ‖(Q : Matrix n n ℝ) * A‖) =
      (open scoped Matrix.Norms.L2Operator in ‖A‖) := by
  open scoped Matrix.Norms.L2Operator in
  have hnn : ∀ M : Matrix n n ℝ, 0 ≤ ‖M‖ := fun M ↦ by
    rw [Matrix.l2_opNorm_def]; exact norm_nonneg _
  refine le_antisymm ?_ ?_
  · calc ‖(Q : Matrix n n ℝ) * A‖
        ≤ ‖(Q : Matrix n n ℝ)‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right (l2_opNorm_orth_le_one Q) (hnn A)
      _ = ‖A‖ := one_mul _
  · calc ‖A‖
        = ‖((Q⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) * ((Q : Matrix n n ℝ) * A)‖ := by
          change ‖A‖ = ‖(Q : Matrix n n ℝ)ᵀ * ((Q : Matrix n n ℝ) * A)‖
          rw [← Matrix.mul_assoc, orth_transpose_mul_self Q, Matrix.one_mul]
      _ ≤ ‖((Q⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ)‖ * ‖(Q : Matrix n n ℝ) * A‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖(Q : Matrix n n ℝ) * A‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_orth_le_one Q⁻¹) (hnn _)
      _ = ‖(Q : Matrix n n ℝ) * A‖ := one_mul _

/-- Right multiplication by `Q ∈ O(n)` preserves the Euclidean operator norm. -/
theorem l2_opNorm_mul_right_orth (A : Matrix n n ℝ) (Q : Matrix.orthogonalGroup n ℝ) :
    (open scoped Matrix.Norms.L2Operator in ‖A * (Q : Matrix n n ℝ)‖) =
      (open scoped Matrix.Norms.L2Operator in ‖A‖) := by
  open scoped Matrix.Norms.L2Operator in
  have hT (M : Matrix n n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M
  calc ‖A * (Q : Matrix n n ℝ)‖
      = ‖(A * (Q : Matrix n n ℝ))ᵀ‖ := (hT _).symm
    _ = ‖((Q⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) * Aᵀ‖ := by
        rw [Matrix.transpose_mul]; rfl
    _ = ‖Aᵀ‖ := l2_opNorm_mul_left_orth Q⁻¹ Aᵀ
    _ = ‖A‖ := hT A

/-- Tangent space predicate $V \in T_X \mathbb{O}(n)$, characterized by $X^T V$ being
skew-symmetric. -/
def IsOrthTangent (X : Matrix.orthogonalGroup n ℝ) (V : Matrix n n ℝ) : Prop :=
  ((X : Matrix n n ℝ)ᵀ * V)ᵀ = -((X : Matrix n n ℝ)ᵀ * V)

/-- Definitional expansion of `IsOrthTangent`. -/
theorem isOrthTangent_def (X : Matrix.orthogonalGroup n ℝ) (V : Matrix n n ℝ) :
    IsOrthTangent X V = (((X : Matrix n n ℝ)ᵀ * V)ᵀ = -((X : Matrix n n ℝ)ᵀ * V)) :=
  rfl

/-- `IsOrthTangent X V` holds iff `V = X * Ω` for some skew-symmetric matrix `Ω`. -/
theorem isOrthTangent_iff (X : Matrix.orthogonalGroup n ℝ) (V : Matrix n n ℝ) :
    IsOrthTangent X V ↔ ∃ Ω : Matrix n n ℝ, Ωᵀ = -Ω ∧ V = (X : Matrix n n ℝ) * Ω := by
  constructor
  · intro hV
    refine ⟨(X : Matrix n n ℝ)ᵀ * V, hV, ?_⟩
    rw [← Matrix.mul_assoc, orth_mul_transpose_self X, Matrix.one_mul]
  · rintro ⟨Ω, hΩ, rfl⟩
    rw [isOrthTangent_def, ← Matrix.mul_assoc, orth_transpose_mul_self X, Matrix.one_mul]
    exact hΩ

/-- Any matrix `X * Ω` with `Ω` skew-symmetric lies in $T_X \mathbb{O}(n)$. -/
theorem isOrthTangent_mul_of_transpose_eq_neg (X : Matrix.orthogonalGroup n ℝ)
    {Ω : Matrix n n ℝ} (hΩ : Ωᵀ = -Ω) :
    IsOrthTangent X ((X : Matrix n n ℝ) * Ω) :=
  (isOrthTangent_iff X _).mpr ⟨Ω, hΩ, rfl⟩

/-- Zero is tangent at every point of $\mathbb{O}(n)$. -/
@[simp]
theorem isOrthTangent_zero (X : Matrix.orthogonalGroup n ℝ) :
    IsOrthTangent X 0 := by
  simp [isOrthTangent_def]

/-- `IsOrthTangent X` is closed under addition. -/
theorem IsOrthTangent.add {X : Matrix.orthogonalGroup n ℝ} {V W : Matrix n n ℝ}
    (hV : IsOrthTangent X V) (hW : IsOrthTangent X W) :
    IsOrthTangent X (V + W) := by
  rw [isOrthTangent_def, Matrix.mul_add, Matrix.transpose_add, hV, hW, neg_add]

/-- `IsOrthTangent X` is closed under scalar multiplication. -/
theorem IsOrthTangent.smul {X : Matrix.orthogonalGroup n ℝ} {V : Matrix n n ℝ}
    (c : ℝ) (hV : IsOrthTangent X V) :
    IsOrthTangent X (c • V) := by
  rw [isOrthTangent_def, Matrix.mul_smul, Matrix.transpose_smul, hV, smul_neg]

/-- Orthogonal projection $P_X(Z) = X\,\mathrm{skew}(X^T Z)$ onto $T_X \mathbb{O}(n)$. -/
noncomputable def orthProj (X : Matrix.orthogonalGroup n ℝ) (Z : Matrix n n ℝ) : Matrix n n ℝ :=
  (X : Matrix n n ℝ) * skewPart ((X : Matrix n n ℝ)ᵀ * Z)

/-- Definitional expansion of `orthProj`. -/
theorem orthProj_def (X : Matrix.orthogonalGroup n ℝ) (Z : Matrix n n ℝ) :
    orthProj X Z = (X : Matrix n n ℝ) * skewPart ((X : Matrix n n ℝ)ᵀ * Z) :=
  rfl

/-- `orthProj X Z` always belongs to $T_X \mathbb{O}(n)$. -/
theorem orthProj_mem_tangent (X : Matrix.orthogonalGroup n ℝ) (Z : Matrix n n ℝ) :
    IsOrthTangent X (orthProj X Z) :=
  isOrthTangent_mul_of_transpose_eq_neg X (transpose_skewPart _)

/-- `orthProj X` fixes tangent vectors at `X`. -/
@[simp]
theorem orthProj_of_isOrthTangent {X : Matrix.orthogonalGroup n ℝ} {V : Matrix n n ℝ}
    (hV : IsOrthTangent X V) :
    orthProj X V = V := by
  rw [orthProj_def, skewPart_of_transpose_eq_neg hV, ← Matrix.mul_assoc,
    orth_mul_transpose_self X, Matrix.one_mul]

/-- The residual `Z - orthProj X Z` is Frobenius-orthogonal to every tangent vector at `X`. -/
theorem frobenius_inner_sub_orthProj_eq_zero (X : Matrix.orthogonalGroup n ℝ)
    (Z : Matrix n n ℝ) {V : Matrix n n ℝ} (hV : IsOrthTangent X V) :
    Inner.inner ℝ (Z - orthProj X Z) V = 0 := by
  rcases (isOrthTangent_iff X V).mp hV with ⟨Ω, hΩ, rfl⟩
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, orthProj_def, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.sub_mul]
  set M := (X : Matrix n n ℝ)ᵀ * Z
  have h1 : (Zᵀ - (skewPart M)ᵀ * (X : Matrix n n ℝ)ᵀ) * ((X : Matrix n n ℝ) * Ω) =
      (Mᵀ - (skewPart M)ᵀ) * Ω := by
    rw [Matrix.sub_mul, ← Matrix.mul_assoc Zᵀ (X : Matrix n n ℝ) Ω,
      Matrix.mul_assoc (skewPart M)ᵀ (X : Matrix n n ℝ)ᵀ ((X : Matrix n n ℝ) * Ω),
      ← Matrix.mul_assoc (X : Matrix n n ℝ)ᵀ (X : Matrix n n ℝ) Ω,
      orth_transpose_mul_self X, Matrix.one_mul, ← Matrix.sub_mul,
      show Zᵀ * (X : Matrix n n ℝ) = Mᵀ by
        simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose]]
  have hsymm : (Mᵀ - (skewPart M)ᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_transpose, transpose_skewPart,
      sub_neg_eq_add, skewPart_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.transpose_apply, smul_eq_mul]
    ring
  rw [← Matrix.sub_mul, h1]
  exact trace_mul_eq_zero_of_isSymm_of_transpose_eq_neg hsymm hΩ

end TangentAndProjection

/-! ### 2. Frobenius Bi-Invariance and Matrix Norm Bounds -/

section FrobeniusInvariance

variable {n : Type*} [Fintype n]

/-- Frobenius inner product equals `trace (Aᵀ * B)` over `ℝ`. -/
theorem frobenius_inner_eq_trace_transpose_mul (A B : Matrix n n ℝ) :
    Inner.inner ℝ A B = Matrix.trace (Aᵀ * B) := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_sq_eq_trace_transpose_mul (A : Matrix n n ℝ) :
    ‖A‖ ^ 2 = Matrix.trace (Aᵀ * A) := by
  rw [← @real_inner_self_eq_norm_sq (Matrix n n ℝ), frobenius_inner_eq_trace_transpose_mul]

/-- Left multiplication by an orthogonal matrix preserves the Frobenius inner product. -/
theorem frobenius_inner_mul_left_orth [DecidableEq n] (Q : Matrix.orthogonalGroup n ℝ)
    (A B : Matrix n n ℝ) :
    Inner.inner ℝ ((Q : Matrix n n ℝ) * A) ((Q : Matrix n n ℝ) * B) = Inner.inner ℝ A B := by
  rw [frobenius_inner_eq_trace_transpose_mul, frobenius_inner_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Q : Matrix n n ℝ)ᵀ,
    orth_transpose_mul_self Q, Matrix.one_mul]

/-- Right multiplication by an orthogonal matrix preserves the Frobenius inner product. -/
theorem frobenius_inner_mul_right_orth [DecidableEq n] (Q : Matrix.orthogonalGroup n ℝ)
    (A B : Matrix n n ℝ) :
    Inner.inner ℝ (A * (Q : Matrix n n ℝ)) (B * (Q : Matrix n n ℝ)) = Inner.inner ℝ A B := by
  rw [frobenius_inner_eq_trace_transpose_mul, frobenius_inner_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm (Q : Matrix n n ℝ)ᵀ,
    ← Matrix.mul_assoc Aᵀ B, Matrix.mul_assoc (Aᵀ * B),
    orth_mul_transpose_self Q, Matrix.mul_one]

/-- Left multiplication by an orthogonal matrix preserves the Frobenius norm. -/
@[simp]
theorem frobenius_norm_mul_left_orth [DecidableEq n] (Q : Matrix.orthogonalGroup n ℝ)
    (A : Matrix n n ℝ) :
    ‖(Q : Matrix n n ℝ) * A‖ = ‖A‖ := by
  have hsq : ‖(Q : Matrix n n ℝ) * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [← @real_inner_self_eq_norm_sq (Matrix n n ℝ),
      ← @real_inner_self_eq_norm_sq (Matrix n n ℝ),
      frobenius_inner_mul_left_orth]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Right multiplication by an orthogonal matrix preserves the Frobenius norm. -/
@[simp]
theorem frobenius_norm_mul_right_orth [DecidableEq n] (Q : Matrix.orthogonalGroup n ℝ)
    (A : Matrix n n ℝ) :
    ‖A * (Q : Matrix n n ℝ)‖ = ‖A‖ := by
  have hsq : ‖A * (Q : Matrix n n ℝ)‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [← @real_inner_self_eq_norm_sq (Matrix n n ℝ),
      ← @real_inner_self_eq_norm_sq (Matrix n n ℝ),
      frobenius_inner_mul_right_orth]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Transposition preserves the Frobenius norm. -/
theorem frobenius_norm_transpose (A : Matrix n n ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  have hsq : ‖Aᵀ‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
      Matrix.transpose_transpose, Matrix.trace_mul_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Frobenius norm of `skewPart M` is at most the Frobenius norm of `M`. -/
theorem frobenius_norm_skewPart_le (M : Matrix n n ℝ) :
    ‖skewPart M‖ ≤ ‖M‖ := by
  rw [skewPart_def, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    (1 / 2 : ℝ) * ‖M - Mᵀ‖ ≤ (1 / 2 : ℝ) * (‖M‖ + ‖Mᵀ‖) := by
      gcongr
      exact norm_sub_le M Mᵀ
    _ = ‖M‖ := by
      rw [frobenius_norm_transpose]
      ring

/-- Squared Frobenius norm equals the sum of squared entries `∑ i, ∑ j, A i j ^ 2`. -/
theorem frobenius_norm_sq_eq_sum_sq (A : Matrix n n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Submultiplicativity `‖A * B‖_F ≤ ‖A‖_2 * ‖B‖_F` mixing Euclidean spectral and Frobenius
norms. -/
theorem frobenius_norm_mul_le_l2_opNorm_mul_frobenius [DecidableEq n] (A B : Matrix n n ℝ) :
    ‖A * B‖ ≤ (open scoped Matrix.Norms.L2Operator in ‖A‖) * ‖B‖ := by
  let nOp := open scoped Matrix.Norms.L2Operator in ‖A‖
  have hnOp : 0 ≤ nOp := by
    dsimp only [nOp]
    rw [Matrix.l2_opNorm_def]
    exact norm_nonneg _
  have hsq : ‖A * B‖ ^ 2 ≤ (nOp * ‖B‖) ^ 2 := by
    calc
      ‖A * B‖ ^ 2 = ∑ i, ∑ j, (A * B) i j ^ 2 := frobenius_norm_sq_eq_sum_sq (A * B)
      _ = ∑ j, ∑ i, (A * B) i j ^ 2 := Finset.sum_comm
      _ ≤ ∑ j, nOp ^ 2 * ∑ i, B i j ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        let x : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ B i j)
        have hx_norm : ‖x‖ ^ 2 = ∑ i, B i j ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [x, Real.norm_eq_abs, sq_abs]
        have hAx_norm :
            ‖(WithLp.toLp 2 (fun i ↦ (A * B) i j) : EuclideanSpace ℝ n)‖ ^ 2 =
              ∑ i, (A * B) i j ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Real.norm_eq_abs, sq_abs]
        have hvec : (WithLp.toLp 2 (fun i ↦ (A * B) i j) : EuclideanSpace ℝ n) =
            (EuclideanSpace.equiv n ℝ).symm (A *ᵥ x) := by
          ext i
          simp [x, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        have hop : ‖(EuclideanSpace.equiv n ℝ).symm (A *ᵥ x)‖ ≤ nOp * ‖x‖ :=
          Matrix.l2_opNorm_mulVec A x
        rw [← hAx_norm, ← hx_norm, hvec, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hop 2
      _ = nOp ^ 2 * ∑ j, ∑ i, B i j ^ 2 := by rw [← Finset.mul_sum]
      _ = nOp ^ 2 * ∑ i, ∑ j, B i j ^ 2 := by rw [Finset.sum_comm]
      _ = (nOp * ‖B‖) ^ 2 := by rw [← frobenius_norm_sq_eq_sum_sq B, mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hnOp (norm_nonneg B))).mp hsq

/-- Submultiplicativity `‖A * B‖_F ≤ ‖A‖_F * ‖B‖_2` mixing Frobenius and Euclidean spectral
norms. -/
theorem frobenius_norm_mul_le_frobenius_mul_l2_opNorm [DecidableEq n] (A B : Matrix n n ℝ) :
    ‖A * B‖ ≤ ‖A‖ * (open scoped Matrix.Norms.L2Operator in ‖B‖) := by
  calc
    ‖A * B‖ = ‖(A * B)ᵀ‖ := (frobenius_norm_transpose _).symm
    _ = ‖Bᵀ * Aᵀ‖ := by rw [Matrix.transpose_mul]
    _ ≤ (open scoped Matrix.Norms.L2Operator in ‖Bᵀ‖) * ‖Aᵀ‖ :=
      frobenius_norm_mul_le_l2_opNorm_mul_frobenius Bᵀ Aᵀ
    _ = ‖A‖ * (open scoped Matrix.Norms.L2Operator in ‖B‖) := by
      have hBt : (open scoped Matrix.Norms.L2Operator in ‖Bᵀ‖) =
          (open scoped Matrix.Norms.L2Operator in ‖B‖) := by
        open scoped Matrix.Norms.L2Operator in
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.l2_opNorm_conjTranspose B
      rw [hBt, frobenius_norm_transpose, mul_comm]

end FrobeniusInvariance

/-! ### 3. Exponential Map, Parallel Transport, and Geodesic Distance -/

private lemma hasDerivAt_const_mul_mat {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    {γ : ℝ → Matrix n n ℝ} {γ' : Matrix n n ℝ} {t : ℝ} (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s ↦ A * γ s) (A * γ') t := by
  change HasDerivAt ((LinearMap.mulLeft ℝ A).toContinuousLinearMap ∘ γ)
    ((LinearMap.mulLeft ℝ A).toContinuousLinearMap γ') t
  exact ((LinearMap.mulLeft ℝ A).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t hγ

section ExponentialTransportDistance

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Riemannian exponential map $\exp_X(V) = X \exp_m(\mathrm{skew}(X^T V))$ on $\mathbb{O}(n)$,
agreeing with $X \exp_m(\Omega)$ for $V = X \Omega \in T_X \mathbb{O}(n)$. -/
noncomputable def orthExp (X : Matrix.orthogonalGroup n ℝ) (V : Matrix n n ℝ) :
    Matrix.orthogonalGroup n ℝ :=
  ⟨(X : Matrix n n ℝ) * NormedSpace.exp (skewPart ((X : Matrix n n ℝ)ᵀ * V)),
    Submonoid.mul_mem _ X.2 (exp_mem_orthogonalGroup_of_transpose_eq_neg (transpose_skewPart _))⟩

/-- Coercion of `orthExp X V` to `Matrix n n ℝ`. -/
theorem coe_orthExp (X : Matrix.orthogonalGroup n ℝ) (V : Matrix n n ℝ) :
    (orthExp X V : Matrix n n ℝ) =
      (X : Matrix n n ℝ) * NormedSpace.exp (skewPart ((X : Matrix n n ℝ)ᵀ * V)) :=
  rfl

/-- For `V = X * Ω` with `Ω` skew-symmetric, `orthExp X (X * Ω) = X * exp Ω`. -/
@[simp]
theorem coe_orthExp_mul_of_transpose_eq_neg (X : Matrix.orthogonalGroup n ℝ)
    {Ω : Matrix n n ℝ} (hΩ : Ωᵀ = -Ω) :
    (orthExp X ((X : Matrix n n ℝ) * Ω) : Matrix n n ℝ) =
      (X : Matrix n n ℝ) * NormedSpace.exp Ω := by
  rw [coe_orthExp, ← Matrix.mul_assoc, orth_transpose_mul_self X, Matrix.one_mul,
    skewPart_of_transpose_eq_neg hΩ]

/-- For any tangent vector `V` at `X`, `orthExp X V = X * exp (Xᵀ * V)`. -/
theorem coe_orthExp_of_isOrthTangent {X : Matrix.orthogonalGroup n ℝ} {V : Matrix n n ℝ}
    (hV : IsOrthTangent X V) :
    (orthExp X V : Matrix n n ℝ) =
      (X : Matrix n n ℝ) * NormedSpace.exp ((X : Matrix n n ℝ)ᵀ * V) := by
  rw [coe_orthExp, skewPart_of_transpose_eq_neg hV]

/-- `orthExp X 0 = X`. -/
@[simp]
theorem orthExp_zero (X : Matrix.orthogonalGroup n ℝ) :
    orthExp X 0 = X := by
  ext1
  simp [coe_orthExp]

/-- Parallel transport $\Gamma_X^Y(V) = Y (X^T Y (X^T V) Y^T X)$ on $\mathbb{O}(n)$. -/
def orthParallelTransport (X Y : Matrix.orthogonalGroup n ℝ) (V : Matrix n n ℝ) :
    Matrix n n ℝ :=
  (Y : Matrix n n ℝ) *
    ((X : Matrix n n ℝ)ᵀ * (Y : Matrix n n ℝ) * ((X : Matrix n n ℝ)ᵀ * V) *
      (Y : Matrix n n ℝ)ᵀ * (X : Matrix n n ℝ))

/-- Definitional expansion of `orthParallelTransport`. -/
theorem orthParallelTransport_def (X Y : Matrix.orthogonalGroup n ℝ) (V : Matrix n n ℝ) :
    orthParallelTransport X Y V =
      (Y : Matrix n n ℝ) *
        ((X : Matrix n n ℝ)ᵀ * (Y : Matrix n n ℝ) * ((X : Matrix n n ℝ)ᵀ * V) *
          (Y : Matrix n n ℝ)ᵀ * (X : Matrix n n ℝ)) :=
  rfl

/-- Parallel transport at the same basepoint is the identity. -/
@[simp]
theorem orthParallelTransport_self (X : Matrix.orthogonalGroup n ℝ) (V : Matrix n n ℝ) :
    orthParallelTransport X X V = V := by
  rw [orthParallelTransport_def, orth_transpose_mul_self X, Matrix.one_mul,
    Matrix.mul_assoc ((X : Matrix n n ℝ)ᵀ * V), orth_transpose_mul_self X, Matrix.mul_one,
    ← Matrix.mul_assoc, orth_mul_transpose_self X, Matrix.one_mul]

/-- Parallel transport preserves tangent space membership. -/
theorem orthParallelTransport_mem_tangent (X Y : Matrix.orthogonalGroup n ℝ)
    {V : Matrix n n ℝ} (hV : IsOrthTangent X V) :
    IsOrthTangent Y (orthParallelTransport X Y V) := by
  rw [isOrthTangent_def, orthParallelTransport_def, ← Matrix.mul_assoc,
    orth_transpose_mul_self Y, Matrix.one_mul]
  have h1 : (((X : Matrix n n ℝ)ᵀ * (Y : Matrix n n ℝ) * ((X : Matrix n n ℝ)ᵀ * V) *
      (Y : Matrix n n ℝ)ᵀ * (X : Matrix n n ℝ))ᵀ) =
      (X : Matrix n n ℝ)ᵀ * (Y : Matrix n n ℝ) * (((X : Matrix n n ℝ)ᵀ * V)ᵀ) *
        (Y : Matrix n n ℝ)ᵀ * (X : Matrix n n ℝ) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [h1, hV]
  simp only [Matrix.mul_neg, Matrix.neg_mul]

/-- Parallel transport is a Frobenius isometry. -/
@[simp]
theorem frobenius_norm_orthParallelTransport (X Y : Matrix.orthogonalGroup n ℝ)
    (V : Matrix n n ℝ) :
    ‖orthParallelTransport X Y V‖ = ‖V‖ := by
  rw [orthParallelTransport_def, frobenius_norm_mul_left_orth Y,
    frobenius_norm_mul_right_orth X,
    show (Y : Matrix n n ℝ)ᵀ = ((Y⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) from rfl,
    frobenius_norm_mul_right_orth Y⁻¹,
    show (X : Matrix n n ℝ)ᵀ * (Y : Matrix n n ℝ) =
      ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) from rfl,
    frobenius_norm_mul_left_orth (X⁻¹ * Y),
    show (X : Matrix n n ℝ)ᵀ = ((X⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) from rfl,
    frobenius_norm_mul_left_orth X⁻¹]

/-- Levi-Civita parallel transport along a geodesic `t ↦ X * exp(t • A)` from `X` to
`Y = X * exp A`, sending `V ∈ T_X O(n)` to
`Y * (exp(-A/2) * (Xᵀ * V) * exp(A/2)) ∈ T_Y O(n)`. -/
noncomputable def orthLeviCivitaPT (X Y : Matrix.orthogonalGroup n ℝ) (A : Matrix n n ℝ)
    (V : Matrix n n ℝ) : Matrix n n ℝ :=
  (Y : Matrix n n ℝ) *
    (NormedSpace.exp (-(1 / 2 : ℝ) • A) * ((X : Matrix n n ℝ)ᵀ * V) *
      NormedSpace.exp ((1 / 2 : ℝ) • A))

/-- Definitional expansion of `orthLeviCivitaPT`. -/
theorem orthLeviCivitaPT_def (X Y : Matrix.orthogonalGroup n ℝ) (A V : Matrix n n ℝ) :
    orthLeviCivitaPT X Y A V =
      (Y : Matrix n n ℝ) *
        (NormedSpace.exp (-(1 / 2 : ℝ) • A) * ((X : Matrix n n ℝ)ᵀ * V) *
          NormedSpace.exp ((1 / 2 : ℝ) • A)) :=
  rfl

/-- `orthLeviCivitaPT` preserves tangent space membership when `Aᵀ = -A`. -/
theorem orthLeviCivitaPT_mem_tangent (X Y : Matrix.orthogonalGroup n ℝ) {A V : Matrix n n ℝ}
    (hA : Aᵀ = -A) (hV : IsOrthTangent X V) :
    IsOrthTangent Y (orthLeviCivitaPT X Y A V) := by
  have hexp_t : (NormedSpace.exp (-(1 / 2 : ℝ) • A))ᵀ = NormedSpace.exp ((1 / 2 : ℝ) • A) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, hA, smul_neg, neg_smul, neg_neg]
  have hexp_t' : (NormedSpace.exp ((1 / 2 : ℝ) • A))ᵀ = NormedSpace.exp (-(1 / 2 : ℝ) • A) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, hA, smul_neg, neg_smul]
  rw [isOrthTangent_def, orthLeviCivitaPT_def, ← Matrix.mul_assoc, orth_transpose_mul_self Y,
    Matrix.one_mul, Matrix.transpose_mul, Matrix.transpose_mul, hexp_t, hexp_t', hV]
  simp only [neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- A continuously differentiable curve `γ : ℝ → Matrix n n ℝ` taking values in $\mathbb{O}(n)$. -/
structure IsOrthSmoothCurve (γ : ℝ → Matrix n n ℝ) : Prop where
  /-- Every point on the curve lies in the orthogonal group $\mathbb{O}(n)$. -/
  mem_orth : ∀ t, γ t ∈ Matrix.orthogonalGroup n ℝ
  /-- The matrix-valued curve is continuously differentiable ($C^1$). -/
  contDiff : ContDiff ℝ 1 γ

/-- Geodesic curve `t ↦ X * exp (t • Ω)` is smooth in `O(n)` whenever `Ωᵀ = -Ω`. -/
theorem isOrthSmoothCurve_mul_exp_smul (X : Matrix.orthogonalGroup n ℝ) {Ω : Matrix n n ℝ}
    (hΩ : Ωᵀ = -Ω) :
    IsOrthSmoothCurve (fun t : ℝ ↦ (X : Matrix n n ℝ) * NormedSpace.exp (t • Ω)) := by
  refine ⟨fun t ↦ Submonoid.mul_mem _ X.2 (exp_mem_orthogonalGroup_of_transpose_eq_neg ?_), ?_⟩
  · rw [Matrix.transpose_smul, hΩ, smul_neg]
  · have hderiv : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ (X : Matrix n n ℝ) * NormedSpace.exp (s • Ω))
          ((X : Matrix n n ℝ) * (NormedSpace.exp (t • Ω) * Ω)) t :=
      fun t ↦ hasDerivAt_const_mul_mat (X : Matrix n n ℝ) (hasDerivAt_exp_smul_const Ω t)
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩
    have heq : ∀ t, deriv (fun s : ℝ ↦ (X : Matrix n n ℝ) * NormedSpace.exp (s • Ω)) t =
        (X : Matrix n n ℝ) * (NormedSpace.exp (t • Ω) * Ω) := fun t ↦ (hderiv t).deriv
    change Continuous fun t ↦ deriv (fun s : ℝ ↦ (X : Matrix n n ℝ) * NormedSpace.exp (s • Ω)) t
    simp_rw [heq]
    exact continuous_const.mul
      ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul continuous_const)

/-- Riemannian length $\int_0^1 \|\dot{\gamma}(t)\|_F \, dt$ of a smooth curve in $\mathbb{O}(n)$.
-/
noncomputable def orthCurveLength (γ : ℝ → Matrix n n ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖deriv γ t‖

/-- Definitional expansion of `orthCurveLength`. -/
theorem orthCurveLength_def (γ : ℝ → Matrix n n ℝ) :
    orthCurveLength γ = ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ :=
  rfl

/-- Geodesic distance $\mathrm{dist}(X, Y)$ on $\mathbb{O}(n)$, defined as the infimum of
Riemannian curve lengths connecting $X$ to $Y$ within $\mathbb{O}(n)$ (defaulting to `0` when
$X$ and $Y$ lie in disconnected components). -/
noncomputable def orthDist (X Y : Matrix.orthogonalGroup n ℝ) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → Matrix n n ℝ,
    IsOrthSmoothCurve γ ∧ γ 0 = (X : Matrix n n ℝ) ∧ γ 1 = (Y : Matrix n n ℝ) ∧
      orthCurveLength γ = L}

/-- Definitional expansion of `orthDist`. -/
theorem orthDist_def (X Y : Matrix.orthogonalGroup n ℝ) :
    orthDist X Y =
      sInf {L : ℝ | ∃ γ : ℝ → Matrix n n ℝ,
        IsOrthSmoothCurve γ ∧ γ 0 = (X : Matrix n n ℝ) ∧ γ 1 = (Y : Matrix n n ℝ) ∧
          orthCurveLength γ = L} :=
  rfl

/-- `orthDist X Y` is always non-negative. -/
theorem orthDist_nonneg (X Y : Matrix.orthogonalGroup n ℝ) :
    0 ≤ orthDist X Y := by
  refine Real.sInf_nonneg ?_
  rintro L ⟨γ, _, _, _, rfl⟩
  exact intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ norm_nonneg _

/-- Any smooth curve in $\mathbb{O}(n)$ from `X` to `Y` upper-bounds `orthDist X Y` by its
Riemannian length. -/
theorem orthDist_le_orthCurveLength {X Y : Matrix.orthogonalGroup n ℝ}
    {γ : ℝ → Matrix n n ℝ} (hγ : IsOrthSmoothCurve γ)
    (h0 : γ 0 = (X : Matrix n n ℝ)) (h1 : γ 1 = (Y : Matrix n n ℝ)) :
    orthDist X Y ≤ orthCurveLength γ :=
  csInf_le ⟨0, fun _ ⟨_, _, _, _, hL⟩ ↦ hL ▸ intervalIntegral.integral_nonneg zero_le_one
      fun _ _ ↦ norm_nonneg _⟩ ⟨γ, hγ, h0, h1, rfl⟩

/-- `orthDist X X = 0`. -/
@[simp]
theorem orthDist_self (X : Matrix.orthogonalGroup n ℝ) :
    orthDist X X = 0 := by
  refine le_antisymm ?_ (orthDist_nonneg X X)
  have hconst : IsOrthSmoothCurve (fun _ : ℝ ↦ (X : Matrix n n ℝ)) :=
    ⟨fun _ ↦ X.2, contDiff_const⟩
  have hlen : orthCurveLength (fun _ : ℝ ↦ (X : Matrix n n ℝ)) = 0 := by
    simp only [orthCurveLength]
    have hd : ∀ t : ℝ, deriv (fun _ : ℝ ↦ (X : Matrix n n ℝ)) t = 0 :=
      fun t ↦ congrFun (deriv_const' (X : Matrix n n ℝ)) t
    simp_rw [hd, norm_zero, intervalIntegral.integral_zero]
  exact hlen ▸ orthDist_le_orthCurveLength hconst rfl rfl

/-- Symmetry of geodesic distance: `orthDist X Y = orthDist Y X`. -/
theorem orthDist_comm (X Y : Matrix.orthogonalGroup n ℝ) :
    orthDist X Y = orthDist Y X := by
  have hsub : ∀ A B : Matrix.orthogonalGroup n ℝ,
      {L : ℝ | ∃ γ : ℝ → Matrix n n ℝ,
        IsOrthSmoothCurve γ ∧ γ 0 = (A : Matrix n n ℝ) ∧ γ 1 = (B : Matrix n n ℝ) ∧
          orthCurveLength γ = L} ⊆
      {L : ℝ | ∃ γ : ℝ → Matrix n n ℝ,
        IsOrthSmoothCurve γ ∧ γ 0 = (B : Matrix n n ℝ) ∧ γ 1 = (A : Matrix n n ℝ) ∧
          orthCurveLength γ = L} := by
    rintro A B _ ⟨γ, hγ, h0, h1, rfl⟩
    refine ⟨fun t ↦ γ (1 - t), ?_, ?_, ?_, ?_⟩
    · refine ⟨fun t ↦ hγ.mem_orth (1 - t), hγ.contDiff.comp (contDiff_const.sub contDiff_id)⟩
    · simp [h1]
    · simp [h0]
    · rw [orthCurveLength_def, orthCurveLength_def]
      have hderiv : ∀ t : ℝ, deriv (fun s ↦ γ (1 - s)) t = -deriv γ (1 - t) := by
        intro t
        have hsub1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        have hd : HasDerivAt (fun s ↦ γ (1 - s)) ((-1 : ℝ) • deriv γ (1 - t)) t :=
          ((hγ.contDiff.differentiable one_ne_zero).differentiableAt.hasDerivAt).scomp t hsub1
        exact hd.deriv.trans (by simp)
      simp_rw [hderiv, norm_neg]
      have hint := intervalIntegral.integral_comp_sub_left (fun t ↦ ‖deriv γ t‖) (1 : ℝ)
        (a := 0) (b := 1)
      norm_num at hint
      exact hint
  rw [orthDist_def, orthDist_def, Set.Subset.antisymm (hsub X Y) (hsub Y X)]

/-- Left multiplication by `U ∈ O(n)` preserves `orthDist`. -/
@[simp]
theorem orthDist_mul_left (U X Y : Matrix.orthogonalGroup n ℝ) :
    orthDist (U * X) (U * Y) = orthDist X Y := by
  have hset :
      {L : ℝ | ∃ γ : ℝ → Matrix n n ℝ, IsOrthSmoothCurve γ ∧
        γ 0 = ((U * X : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) ∧
        γ 1 = ((U * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) ∧
        orthCurveLength γ = L} =
      {L : ℝ | ∃ γ : ℝ → Matrix n n ℝ, IsOrthSmoothCurve γ ∧
        γ 0 = (X : Matrix n n ℝ) ∧ γ 1 = (Y : Matrix n n ℝ) ∧
        orthCurveLength γ = L} := by
    ext L
    constructor
    · rintro ⟨γ, hγ, h0, h1, rfl⟩
      refine ⟨fun t ↦ (U : Matrix n n ℝ)ᵀ * γ t, ?_, ?_, ?_, ?_⟩
      · refine ⟨fun t ↦ Submonoid.mul_mem _ (U⁻¹).2 (hγ.mem_orth t), contDiff_const.mul hγ.contDiff⟩
      · simp [h0, ← Matrix.mul_assoc, orth_transpose_mul_self U]
      · simp [h1, ← Matrix.mul_assoc, orth_transpose_mul_self U]
      · simp only [orthCurveLength]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        have hderiv : deriv (fun s ↦ (U : Matrix n n ℝ)ᵀ * γ s) t =
            (U : Matrix n n ℝ)ᵀ * deriv γ t :=
          (hasDerivAt_const_mul_mat ((U : Matrix n n ℝ)ᵀ)
            ((hγ.contDiff.differentiable one_ne_zero).differentiableAt.hasDerivAt)).deriv
        rw [hderiv]
        exact frobenius_norm_mul_left_orth U⁻¹ (deriv γ t)
    · rintro ⟨γ, hγ, h0, h1, rfl⟩
      refine ⟨fun t ↦ (U : Matrix n n ℝ) * γ t, ?_, ?_, ?_, ?_⟩
      · refine ⟨fun t ↦ Submonoid.mul_mem _ U.2 (hγ.mem_orth t), contDiff_const.mul hγ.contDiff⟩
      · simp [h0]
      · simp [h1]
      · simp only [orthCurveLength]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        have hderiv : deriv (fun s ↦ (U : Matrix n n ℝ) * γ s) t =
            (U : Matrix n n ℝ) * deriv γ t :=
          (hasDerivAt_const_mul_mat ((U : Matrix n n ℝ))
            ((hγ.contDiff.differentiable one_ne_zero).differentiableAt.hasDerivAt)).deriv
        rw [hderiv]
        exact frobenius_norm_mul_left_orth U (deriv γ t)
  simp only [orthDist, hset]

/-- Geodesic ray `t ↦ X * exp (t • Ω)` has length at most `‖Ω‖_F`, so
`orthDist X (orthExp X (X * Ω)) ≤ ‖Ω‖_F`. -/
theorem orthDist_orthExp_le (X : Matrix.orthogonalGroup n ℝ) {Ω : Matrix n n ℝ}
    (hΩ : Ωᵀ = -Ω) :
    orthDist X (orthExp X ((X : Matrix n n ℝ) * Ω)) ≤ ‖Ω‖ := by
  let γ : ℝ → Matrix n n ℝ := fun t ↦ (X : Matrix n n ℝ) * NormedSpace.exp (t • Ω)
  have hγ_smooth : IsOrthSmoothCurve γ := isOrthSmoothCurve_mul_exp_smul X hΩ
  have hγ_deriv : ∀ t, HasDerivAt γ ((X : Matrix n n ℝ) * (NormedSpace.exp (t • Ω) * Ω)) t :=
    fun t ↦ hasDerivAt_const_mul_mat (X : Matrix n n ℝ) (hasDerivAt_exp_smul_const Ω t)
  have hlen : orthCurveLength γ = ‖Ω‖ := by
    simp only [orthCurveLength]
    have hnorm : ∀ t : ℝ, ‖deriv γ t‖ = ‖Ω‖ := fun t ↦ by
      rw [show deriv γ t = (X : Matrix n n ℝ) * (NormedSpace.exp (t • Ω) * Ω) from
        (hγ_deriv t).deriv, ← Matrix.mul_assoc]
      let Q : Matrix.orthogonalGroup n ℝ := ⟨γ t, hγ_smooth.mem_orth t⟩
      exact frobenius_norm_mul_left_orth Q Ω
    simp_rw [hnorm]
    simp
  have h0 : γ 0 = (X : Matrix n n ℝ) := by simp [γ]
  have h1 : γ 1 = (orthExp X ((X : Matrix n n ℝ) * Ω) : Matrix n n ℝ) := by
    simp [γ, coe_orthExp_mul_of_transpose_eq_neg X hΩ]
  exact hlen ▸ orthDist_le_orthCurveLength hγ_smooth h0 h1

end ExponentialTransportDistance

end Papers.arxiv_2412_13990
