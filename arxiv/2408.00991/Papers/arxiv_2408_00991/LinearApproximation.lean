module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Learning
   with Linear Function Approximations in Mean-Field Control", arXiv:2408.00991,
   https://arxiv.org/abs/2408.00991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00991.LinearApproxDefs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Linear Function Approximations and Uniform Error Bounds

Coordinated least squares (Section 2.1) and uniform model approximation error bounds (Section 3)
from Erhan Bayraktar and Ali D. Kara, *Learning with Linear Function Approximations in Mean-Field
Control*, `arXiv:2408.00991` (JMLR 26 (2025), 1--38).

## Main declarations

- **Coordinated least squares & exact recovery (`\label{coor_learn}`, `\label{lin_model}`)**:
  `not_linearIndependent_cols_of_lt`, `not_isUnit_transpose_mul_self_of_lt`,
  `posDef_transpose_mul_self`, `dotProduct_transpose_mul_self_pos`, `isUnit_transpose_mul_self`,
  `sum_sq_sub_mulVec_lsCoeff_le`, `sum_sq_sub_mulVec_eq_lsCoeff_iff`, `lsCoeff_mulVec_eq`,
  `lsKernelMatrix_mul_eq`, `exact_linear_model_recovery`, `coord_exact_linear_model_recovery`,
  `posTrainingSeq_exact_linear_model_recovery`.
- **Nearly linear models (`\label{bdd_assmp}`, `\label{mis_ass}`, `\label{est_model}`)**:
  `dotProduct_mulVec_gramMatrix`, `posSemidef_gramMatrix`, `minGramEigenvalue_nonneg`,
  `minGramEigenvalue_mul_sum_sq_le`, `le_minGramEigenvalue_of_forall`,
  `uniform_error_nearly_linear_cost`, `uniform_error_nearly_linear_kernel`,
  `uniform_error_nearly_linear`.
- **Discretization (`\label{disc_model}`, `\label{quant_coef}`)**: `integral_discBasis_mul`,
  `gramMatrix_discBasis`, `not_orthonormal_discBasis_of_two_le`, `isL2Minimizer_discCostAvg`,
  `isL2Minimizer_discKernelAvg`, `uniform_error_discretization_cost`,
  `uniform_error_discretization_kernel`, `uniform_error_discretization_kernel_pmf`,
  `uniform_error_discretization`.

## Formalization notes

1. **Matrix dimensions (`\label{lin_fit2}`, `\label{coor_learn}`)**: `A_{(x,u)} ∈ ℝ^{d × M_x}`
   cannot have independent columns when `d < M_x` (`not_linearIndependent_cols_of_lt`,
   `not_isUnit_transpose_mul_self_of_lt`); transposing to `A ∈ ℝ^{M_x × d}` resolves both.
2. **Orthogonality vs. orthonormality (`\label{disc_model}`)**: `∫ Φ^i Φ^j dP = δ_{ij} P(B_i)`
   cannot equal `δ_{ij}` for `2 ≤ d` (`not_orthonormal_discBasis_of_two_le`).
3. **Intermediate factor of `2` in Section 3.2**: Dropped once before being restored in the final
   bound `ε (1 + 2 √d / √λ_min)`.
-/

public section

namespace Papers.arxiv_2408_00991

open scoped BigOperators ENNReal Matrix RealInnerProductSpace
open Function MeasureTheory

section LeastSquaresAndExactRecovery

/-- A `d × M_x` real matrix cannot have linearly independent columns whenever `d < M_x`. -/
theorem not_linearIndependent_cols_of_lt {d M_x : ℕ} (hd : d < M_x)
    (A : Matrix (Fin d) (Fin M_x) ℝ) : ¬ LinearIndependent ℝ A.col := fun hli ↦ by
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hcard; omega

/-- For a `d × M_x` real matrix with `d < M_x`, `Aᵀ * A` is never invertible (`IsUnit`). -/
theorem not_isUnit_transpose_mul_self_of_lt {d M_x : ℕ} (hd : d < M_x)
    (A : Matrix (Fin d) (Fin M_x) ℝ) : ¬ IsUnit (Aᵀ * A) := fun hu ↦ by
  apply not_linearIndependent_cols_of_lt hd A
  rw [Fintype.linearIndependent_iff]; intro v hv i
  have hmul : A *ᵥ v = 0 := by
    ext r; simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congr_fun hv r
  have hAtA : (Aᵀ * A) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
  exact congr_fun
    (Matrix.mulVec_injective_of_isUnit hu (hAtA.trans (Matrix.mulVec_zero _).symm)) i

private lemma linearIndependent_col_iff_mulVec_injective {M_x d : ℕ}
    (A : Matrix (Fin M_x) (Fin d) ℝ) :
    LinearIndependent ℝ A.col ↔ Function.Injective A.mulVec := by
  have hmul : ∀ v : Fin d → ℝ, A *ᵥ v = ∑ j : Fin d, v j • A.col j := fun v ↦ by
    ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun h v₁ v₂ hv ↦ ?_, fun hinj v hv j ↦
    congr_fun (hinj (show A *ᵥ v = A *ᵥ 0 by rw [hmul v, hv, Matrix.mulVec_zero])) j⟩
  have hsub : A *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
  rw [hmul] at hsub; ext j; exact sub_eq_zero.mp (h (v₁ - v₂) hsub j)

private lemma linearIndependent_col_iff_forall_ne_zero {M_x d : ℕ}
    (A : Matrix (Fin M_x) (Fin d) ℝ) :
    LinearIndependent ℝ A.col ↔ ∀ v : Fin d → ℝ, v ≠ 0 → A *ᵥ v ≠ 0 := by
  rw [linearIndependent_col_iff_mulVec_injective]
  refine ⟨fun hinj v hv h0 ↦ hv (hinj (h0.trans (Matrix.mulVec_zero _).symm)),
    fun h v₁ v₂ hv ↦ ?_⟩
  by_contra hne
  exact h (v₁ - v₂) (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub, hv, sub_self])

private lemma isHermitian_transpose_mul_self {M_x d : ℕ} (A : Matrix (Fin M_x) (Fin d) ℝ) :
    (Aᵀ * A).IsHermitian := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_self A

/-- If `A` has linearly independent columns, then `Aᵀ * A` is positive definite. -/
lemma posDef_transpose_mul_self {M_x d : ℕ} {A : Matrix (Fin M_x) (Fin d) ℝ}
    (hA : LinearIndependent ℝ A.col) : (Aᵀ * A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_transpose_mul_self A) fun v hv ↦ ?_
  obtain ⟨i, hi⟩ : ∃ i, (A *ᵥ v) i ≠ 0 :=
    Function.ne_iff.mp ((linearIndependent_col_iff_forall_ne_zero A).mp hA v hv)
  have hpos : 0 < dotProduct (A *ᵥ v) (A *ᵥ v) :=
    Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  rwa [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- If `A` has linearly independent columns, then `0 < dotProduct v ((Aᵀ * A) *ᵥ v)` for all
`v ≠ 0`. -/
theorem dotProduct_transpose_mul_self_pos {M_x d : ℕ} {A : Matrix (Fin M_x) (Fin d) ℝ}
    (hA : LinearIndependent ℝ A.col) {v : Fin d → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v ((Aᵀ * A) *ᵥ v) := by
  simpa using (posDef_transpose_mul_self hA).dotProduct_mulVec_pos hv

/-- If `A` has linearly independent columns, then `Aᵀ * A` is invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_self {M_x d : ℕ} {A : Matrix (Fin M_x) (Fin d) ℝ}
    (hA : LinearIndependent ℝ A.col) : IsUnit (Aᵀ * A) := (posDef_transpose_mul_self hA).isUnit

/-- Exact Pythagorean identity for the least-squares residual around `lsCoeff A b`. -/
theorem sum_sq_sub_mulVec_eq {M_x d : ℕ} {A : Matrix (Fin M_x) (Fin d) ℝ}
    (hA : LinearIndependent ℝ A.col) (b : Fin M_x → ℝ) (θ : Fin d → ℝ) :
    ∑ i : Fin M_x, (b i - (A *ᵥ θ) i) ^ 2 =
      ∑ i : Fin M_x, (b i - (A *ᵥ lsCoeff A b) i) ^ 2 +
        ∑ i : Fin M_x, (A *ᵥ (lsCoeff A b - θ)) i ^ 2 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self hA)
  have hres_orth : Aᵀ *ᵥ (b - A *ᵥ lsCoeff A b) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, lsCoeff_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, sub_self]
  let r : Fin M_x → ℝ := b - A *ᵥ lsCoeff A b
  let w : Fin M_x → ℝ := A *ᵥ (lsCoeff A b - θ)
  have horth : dotProduct r w = 0 := by
    change dotProduct r (A *ᵥ (lsCoeff A b - θ)) = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hres_orth, zero_dotProduct]
  calc ∑ i : Fin M_x, (b i - (A *ᵥ θ) i) ^ 2
      = ∑ i : Fin M_x, (r i ^ 2 + 2 * (r i * w i) + w i ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by
          have : b i - (A *ᵥ θ) i = r i + w i := by
            simp only [r, w, Matrix.mulVec_sub, Pi.sub_apply]; ring
          rw [this]; ring
    _ = ∑ i : Fin M_x, r i ^ 2 + 2 * dotProduct r w + ∑ i : Fin M_x, w i ^ 2 := by
        simp only [dotProduct, Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ i : Fin M_x, (b i - (A *ᵥ lsCoeff A b) i) ^ 2 +
          ∑ i : Fin M_x, (A *ᵥ (lsCoeff A b - θ)) i ^ 2 := by
        rw [horth, mul_zero, add_zero]; rfl

/-- Least-squares optimality: `lsCoeff A b` minimizes `∑ i, (b i - (A *ᵥ θ) i) ^ 2`. -/
theorem sum_sq_sub_mulVec_lsCoeff_le {M_x d : ℕ} {A : Matrix (Fin M_x) (Fin d) ℝ}
    (hA : LinearIndependent ℝ A.col) (b : Fin M_x → ℝ) (θ : Fin d → ℝ) :
    ∑ i : Fin M_x, (b i - (A *ᵥ lsCoeff A b) i) ^ 2 ≤ ∑ i : Fin M_x, (b i - (A *ᵥ θ) i) ^ 2 := by
  rw [sum_sq_sub_mulVec_eq hA b θ]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Unique minimizer characterization for ordinary least squares around `lsCoeff A b`. -/
theorem sum_sq_sub_mulVec_eq_lsCoeff_iff {M_x d : ℕ} {A : Matrix (Fin M_x) (Fin d) ℝ}
    (hA : LinearIndependent ℝ A.col) (b : Fin M_x → ℝ) (θ : Fin d → ℝ) :
    (∑ i : Fin M_x, (b i - (A *ᵥ θ) i) ^ 2 =
      ∑ i : Fin M_x, (b i - (A *ᵥ lsCoeff A b) i) ^ 2) ↔ θ = lsCoeff A b := by
  rw [sum_sq_sub_mulVec_eq hA b θ, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ ?_, fun h i _ ↦ by simp [h, Matrix.mulVec_zero]⟩
  have hmul : A *ᵥ (lsCoeff A b - θ) = 0 := by
    ext i; exact sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
  exact (sub_eq_zero.mp ((linearIndependent_col_iff_mulVec_injective A).mp hA
    (hmul.trans (Matrix.mulVec_zero _).symm))).symm

/-- Columnwise and Frobenius least-squares optimality of `lsKernelMatrix A D`. -/
theorem sum_sq_sub_mul_lsKernelMatrix_le {M_x d : ℕ} {X : Type*} [Fintype X]
    {A : Matrix (Fin M_x) (Fin d) ℝ} (hA : LinearIndependent ℝ A.col)
    (D : Matrix (Fin M_x) X ℝ) (Q : Matrix (Fin d) X ℝ) :
    ∑ i : Fin M_x, ∑ j : X, (D i j - (A * lsKernelMatrix A D) i j) ^ 2 ≤
      ∑ i : Fin M_x, ∑ j : X, (D i j - (A * Q) i j) ^ 2 := by
  calc ∑ i : Fin M_x, ∑ j : X, (D i j - (A * lsKernelMatrix A D) i j) ^ 2
      = ∑ j : X, ∑ i : Fin M_x, (D i j - (A * lsKernelMatrix A D) i j) ^ 2 := Finset.sum_comm
    _ ≤ ∑ j : X, ∑ i : Fin M_x, (D i j - (A * Q) i j) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        have hcol1 : ∀ i, (A * lsKernelMatrix A D) i j =
            (A *ᵥ lsCoeff A (fun r ↦ D r j)) i := fun i ↦ by
          change (A *ᵥ (fun k ↦ lsKernelMatrix A D k j)) i = _
          rw [lsKernelMatrix_col_eq_lsCoeff A D j]
        simp only [hcol1]
        exact sum_sq_sub_mulVec_lsCoeff_le hA (fun r ↦ D r j) (fun k ↦ Q k j)
    _ = ∑ i : Fin M_x, ∑ j : X, (D i j - (A * Q) i j) ^ 2 := Finset.sum_comm

/-- Exact linear recovery for cost coefficients: `lsCoeff A (A *ᵥ θTrue) = θTrue`. -/
theorem lsCoeff_mulVec_eq {M_x d : ℕ} {A : Matrix (Fin M_x) (Fin d) ℝ}
    (hA : LinearIndependent ℝ A.col) (θTrue : Fin d → ℝ) : lsCoeff A (A *ᵥ θTrue) = θTrue := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self hA)
  rw [lsCoeff_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Exact linear recovery for kernel matrices: `lsKernelMatrix A (A * QTrue) = QTrue`. -/
theorem lsKernelMatrix_mul_eq {M_x d : ℕ} {X : Type*} {A : Matrix (Fin M_x) (Fin d) ℝ}
    (hA : LinearIndependent ℝ A.col) (QTrue : Matrix (Fin d) X ℝ) :
    lsKernelMatrix A (A * QTrue) = QTrue := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self hA)
  rw [lsKernelMatrix_def, ← Matrix.mul_assoc, Matrix.mul_assoc (Aᵀ * A)⁻¹ Aᵀ A,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Exact model recovery on a single slice `S`: when cost and kernel are exact linear combinations
of `φ` and the empirical design matrix has linearly independent columns, least squares recovers
`c`, `T`, and `simplexProj` everywhere on `S`. -/
theorem exact_linear_model_recovery {S X : Type*} [Fintype X] [Nonempty X]
    {M_x d : ℕ} (φ : S → Fin d → ℝ) (sTrain : Fin M_x → S)
    (hA : LinearIndependent ℝ (Matrix.of fun i k ↦ φ (sTrain i) k).col)
    {c : S → ℝ} {T : S → PMF X} {θTrue : Fin d → ℝ} {QTrue : Matrix (Fin d) X ℝ}
    (hc : ∀ s, c s = ∑ k, φ s k * θTrue k)
    (hT : ∀ s j, (T s j).toReal = ∑ k, φ s k * QTrue k j) :
    let A : Matrix (Fin M_x) (Fin d) ℝ := Matrix.of fun i k ↦ φ (sTrain i) k
    let b : Fin M_x → ℝ := fun i ↦ c (sTrain i)
    let D : Matrix (Fin M_x) X ℝ := Matrix.of fun i j ↦ (T (sTrain i) j).toReal
    lsCoeff A b = θTrue ∧ lsKernelMatrix A D = QTrue ∧
    (∀ s : S, ∑ k, φ s k * lsCoeff A b k = c s) ∧
    (∀ (s : S) (j : X), ∑ k, φ s k * lsKernelMatrix A D k j = (T s j).toReal) ∧
    (∀ s : S, simplexProj (fun j ↦ ∑ k, φ s k * lsKernelMatrix A D k j) = T s) := by
  intro A b D
  have hθ : lsCoeff A b = θTrue := by
    have hb : b = A *ᵥ θTrue := by ext i; simp [b, A, hc, Matrix.mulVec, dotProduct]
    exact hb ▸ lsCoeff_mulVec_eq hA θTrue
  have hQ : lsKernelMatrix A D = QTrue := by
    have hD : D = A * QTrue := by ext i j; simp [D, A, hT, Matrix.mul_apply]
    exact hD ▸ lsKernelMatrix_mul_eq hA QTrue
  refine ⟨hθ, hQ, fun s ↦ by rw [hθ, ← hc s], fun s j ↦ by rw [hQ, ← hT s j], fun s ↦ ?_⟩
  have hfun : (fun j ↦ ∑ k, φ s k * lsKernelMatrix A D k j) = fun j ↦ (T s j).toReal := by
    ext j; rw [hQ, ← hT s j]
  rw [hfun, simplexProj_toReal_eq_self]

/-- Linear independence of the columns of `coordDesignMatrix Φ μTrain x u` requires `d ≤ M_x`. -/
theorem card_le_of_linearIndependent_coordDesignMatrix {X U : Type*} {M_x d : ℕ}
    {Φ : X → U → PMF X → Fin d → ℝ} {μTrain : Fin M_x → PMF X} {x : X} {u : U}
    (hA : LinearIndependent ℝ (coordDesignMatrix Φ μTrain x u).col) : d ≤ M_x := by
  have hcard := hA.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hcard; exact hcard

/-- Coordinated least-squares parameter `coordLsCoeff` minimizes the empirical squared cost
error over `μTrain`. -/
theorem sum_sq_sub_coordLsCoeff_le {X U : Type*} {M_x d : ℕ}
    {Φ : X → U → PMF X → Fin d → ℝ} {μTrain : Fin M_x → PMF X} {x : X} {u : U}
    (hA : LinearIndependent ℝ (coordDesignMatrix Φ μTrain x u).col)
    (c : X → U → PMF X → ℝ) (θ : Fin d → ℝ) :
    ∑ i : Fin M_x,
        (c x u (μTrain i) - ∑ k, Φ x u (μTrain i) k * coordLsCoeff Φ c μTrain x u k) ^ 2 ≤
      ∑ i : Fin M_x, (c x u (μTrain i) - ∑ k, Φ x u (μTrain i) k * θ k) ^ 2 := by
  rw [coordLsCoeff_def]
  simpa only [Matrix.mulVec, dotProduct, coordDesignMatrix_apply, coordCostVec_apply] using
    sum_sq_sub_mulVec_lsCoeff_le hA (coordCostVec c μTrain x u) θ

/-- Coordinated least-squares transition matrix `coordLsKernel` minimizes the empirical squared
kernel residual over `μTrain`. -/
theorem sum_sq_sub_coordLsKernel_le {X U : Type*} [Fintype X] {M_x d : ℕ}
    {Φ : X → U → PMF X → Fin d → ℝ} {μTrain : Fin M_x → PMF X} {x : X} {u : U}
    (hA : LinearIndependent ℝ (coordDesignMatrix Φ μTrain x u).col)
    (T : X → U → PMF X → PMF X) (Q : Matrix (Fin d) X ℝ) :
    ∑ i : Fin M_x, ∑ j : X,
        ((T x u (μTrain i) j).toReal -
          ∑ k, Φ x u (μTrain i) k * coordLsKernel Φ T μTrain x u k j) ^ 2 ≤
      ∑ i : Fin M_x, ∑ j : X,
        ((T x u (μTrain i) j).toReal - ∑ k, Φ x u (μTrain i) k * Q k j) ^ 2 := by
  rw [coordLsKernel_def]
  simpa only [Matrix.mul_apply, coordDesignMatrix_apply, coordKernelMatrix_apply] using
    sum_sq_sub_mul_lsKernelMatrix_le hA (coordKernelMatrix T μTrain x u) Q

/-- Coordinated exact model recovery: when cost and transition kernel are exact linear
combinations of `Φ x u` for every `(x, u)` and the coordinated design matrices have linearly
independent columns on `μTrain x`, `coordLsCoeff`, `coordLsKernel`, and `simplexProj` recover `c`
and `T` identically everywhere. -/
theorem coord_exact_linear_model_recovery {X U : Type*} [Fintype X] [Nonempty X]
    {d : ℕ} (M_x : X → ℕ) (Φ : X → U → PMF X → Fin d → ℝ)
    (μTrain : (x : X) → Fin (M_x x) → PMF X)
    (hA : ∀ x u, LinearIndependent ℝ (coordDesignMatrix Φ (μTrain x) x u).col)
    {c : X → U → PMF X → ℝ} {T : X → U → PMF X → PMF X}
    {θTrue : X → U → Fin d → ℝ} {QTrue : X → U → Matrix (Fin d) X ℝ}
    (hc : ∀ x u μ, c x u μ = ∑ k, Φ x u μ k * θTrue x u k)
    (hT : ∀ x u μ j, (T x u μ j).toReal = ∑ k, Φ x u μ k * QTrue x u k j) :
    ∀ (x : X) (u : U),
      coordLsCoeff Φ c (μTrain x) x u = θTrue x u ∧
      coordLsKernel Φ T (μTrain x) x u = QTrue x u ∧
      (∀ μ : PMF X, ∑ k, Φ x u μ k * coordLsCoeff Φ c (μTrain x) x u k = c x u μ) ∧
      (∀ (μ : PMF X) (j : X),
        ∑ k, Φ x u μ k * coordLsKernel Φ T (μTrain x) x u k j = (T x u μ j).toReal) ∧
      (∀ μ : PMF X,
        simplexProj (fun j ↦ ∑ k, Φ x u μ k * coordLsKernel Φ T (μTrain x) x u k j) =
          T x u μ) := by
  intro x u
  have hA' : LinearIndependent ℝ (Matrix.of fun i k ↦ Φ x u (μTrain x i) k).col := by
    simpa only [coordDesignMatrix_def] using hA x u
  have hrec := exact_linear_model_recovery (Φ x u) (μTrain x) hA' (hc x u) (hT x u)
  dsimp only at hrec
  rw [← coordDesignMatrix_def, ← coordCostVec_def, ← coordKernelMatrix_def,
    ← coordLsCoeff_def, ← coordLsKernel_def] at hrec
  exact hrec

/-- Exact model recovery on positive-probability training sets `posTrainingSeq TSeq x` extracted
from a length-`M` training sequence `TSeq`. -/
theorem posTrainingSeq_exact_linear_model_recovery {X U : Type*} [Fintype X] [Nonempty X]
    {M d : ℕ} (TSeq : Fin M → PMF X) (Φ : X → U → PMF X → Fin d → ℝ)
    (hA : ∀ x u, LinearIndependent ℝ (coordDesignMatrix Φ (posTrainingSeq TSeq x) x u).col)
    {c : X → U → PMF X → ℝ} {T : X → U → PMF X → PMF X}
    {θTrue : X → U → Fin d → ℝ} {QTrue : X → U → Matrix (Fin d) X ℝ}
    (hc : ∀ x u μ, c x u μ = ∑ k, Φ x u μ k * θTrue x u k)
    (hT : ∀ x u μ j, (T x u μ j).toReal = ∑ k, Φ x u μ k * QTrue x u k j) :
    ∀ (x : X) (u : U),
      coordLsCoeff Φ c (posTrainingSeq TSeq x) x u = θTrue x u ∧
      coordLsKernel Φ T (posTrainingSeq TSeq x) x u = QTrue x u ∧
      (∀ μ : PMF X,
        ∑ k, Φ x u μ k * coordLsCoeff Φ c (posTrainingSeq TSeq x) x u k = c x u μ) ∧
      (∀ (μ : PMF X) (j : X),
        ∑ k, Φ x u μ k * coordLsKernel Φ T (posTrainingSeq TSeq x) x u k j = (T x u μ j).toReal) ∧
      (∀ μ : PMF X,
        simplexProj (fun j ↦ ∑ k, Φ x u μ k * coordLsKernel Φ T (posTrainingSeq TSeq x) x u k j) =
          T x u μ) :=
  coord_exact_linear_model_recovery (fun x ↦ Fintype.card (posTrainingIdx TSeq x)) Φ
    (posTrainingSeq TSeq) hA hc hT

end LeastSquaresAndExactRecovery

section NearlyLinearModels

/-- Quadratic form identity: `vᵀ *ᵥ (gramMatrix P φ *ᵥ v) = ∫ s, (∑ k, φ s k * v k) ^ 2 ∂P`. -/
theorem dotProduct_mulVec_gramMatrix {S : Type*} [MeasurableSpace S] {P : Measure S}
    {d : ℕ} {φ : S → Fin d → ℝ}
    (hφ_int : ∀ i j : Fin d, Integrable (fun s ↦ φ s i * φ s j) P) (v : Fin d → ℝ) :
    dotProduct v ((gramMatrix P φ) *ᵥ v) = ∫ s, (∑ k, φ s k * v k) ^ 2 ∂P := by
  have hint : ∀ i j : Fin d, Integrable (fun s ↦ (v i * v j) * (φ s i * φ s j)) P :=
    fun i j ↦ (hφ_int i j).const_mul _
  calc dotProduct v ((gramMatrix P φ) *ᵥ v)
      = ∑ i, ∑ j, (v i * v j) * ∫ s, φ s i * φ s j ∂P := by
        simp only [dotProduct, Matrix.mulVec, gramMatrix_def, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i, ∑ j, ∫ s, (v i * v j) * (φ s i * φ s j) ∂P :=
        Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
    _ = ∑ i, ∫ s, ∑ j, (v i * v j) * (φ s i * φ s j) ∂P :=
        Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).symm
    _ = ∫ s, ∑ i, ∑ j, (v i * v j) * (φ s i * φ s j) ∂P :=
        (integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j).symm
    _ = ∫ s, (∑ k, φ s k * v k) ^ 2 ∂P := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
        dsimp only; rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `gramMatrix P φ` is positive semidefinite whenever feature products are integrable. -/
theorem posSemidef_gramMatrix {S : Type*} [MeasurableSpace S] {P : Measure S}
    {d : ℕ} {φ : S → Fin d → ℝ}
    (hφ_int : ∀ i j : Fin d, Integrable (fun s ↦ φ s i * φ s j) P) :
    (gramMatrix P φ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_gramMatrix P φ) fun v ↦ ?_
  simpa [dotProduct_mulVec_gramMatrix hφ_int v] using
    integral_nonneg fun s ↦ sq_nonneg (∑ k, φ s k * v k)

/-- `minGramEigenvalue` is nonnegative whenever feature products are integrable. -/
lemma minGramEigenvalue_nonneg {S : Type*} [MeasurableSpace S] {P : Measure S}
    {d : ℕ} (hd : 0 < d) {φ : S → Fin d → ℝ}
    (hφ_int : ∀ i j : Fin d, Integrable (fun s ↦ φ s i * φ s j) P) :
    0 ≤ minGramEigenvalue P hd φ := by
  rw [minGramEigenvalue_def, Finset.le_inf'_iff]
  exact fun i _ ↦ (posSemidef_gramMatrix hφ_int).eigenvalues_nonneg i

/-- Spectral coercivity of `gramMatrix P φ`:
`minGramEigenvalue P hd φ * ∑ k, v k ^ 2 ≤ dotProduct v ((gramMatrix P φ) *ᵥ v)`. -/
theorem minGramEigenvalue_mul_sum_sq_le {S : Type*} [MeasurableSpace S] (P : Measure S)
    {d : ℕ} (hd : 0 < d) (φ : S → Fin d → ℝ) (v : Fin d → ℝ) :
    minGramEigenvalue P hd φ * ∑ k, v k ^ 2 ≤ dotProduct v ((gramMatrix P φ) *ᵥ v) := by
  let A := gramMatrix P φ; let hA := isHermitian_gramMatrix P φ
  let b := hA.eigenvectorBasis; let lam := hA.eigenvalues
  let ξ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hv_rep : v = ∑ i, inner ℝ (b i) ξ • (b i).ofLp := by
    simpa [ξ] using (congr_arg WithLp.ofLp (b.sum_repr' ξ)).symm
  have hAv_rep : A *ᵥ v = ∑ i, (lam i * inner ℝ (b i) ξ) • (b i).ofLp := by
    conv_lhs => rw [hv_rep]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hA.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
  have hdot_b : ∀ i j : Fin d, dotProduct (b i).ofLp (b j).ofLp = if i = j then 1 else 0 := by
    intro i j
    rw [← star_trivial (b j).ofLp, ← EuclideanSpace.inner_eq_star_dotProduct (b j) (b i)]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, b.inner_eq_zero (Ne.symm hij)]
  have hinner : dotProduct v (A *ᵥ v) = ∑ i, lam i * inner ℝ (b i) ξ ^ 2 := by
    rw [hAv_rep, hv_rep]
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [hdot_b i i]; simp; ring
    · intro j _ hji; rw [hdot_b j i]; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hnorm_b : ‖ξ‖ ^ 2 = ∑ i, inner ℝ (b i) ξ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right ξ).symm
  have hnorm_v : ‖ξ‖ ^ 2 = ∑ k, v k ^ 2 := by
    simpa [ξ, Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq ξ
  rw [minGramEigenvalue_def, hinner, ← hnorm_v, hnorm_b, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ i)) (sq_nonneg _)

/-- Lower bound characterization for `minGramEigenvalue`. -/
theorem le_minGramEigenvalue_of_forall {S : Type*} [MeasurableSpace S] {P : Measure S}
    {d : ℕ} (hd : 0 < d) {φ : S → Fin d → ℝ} {c : ℝ}
    (h : ∀ v : Fin d → ℝ, c * ∑ k, v k ^ 2 ≤ dotProduct v ((gramMatrix P φ) *ᵥ v)) :
    c ≤ minGramEigenvalue P hd φ := by
  let hA := isHermitian_gramMatrix P φ; let b := hA.eigenvectorBasis
  rw [minGramEigenvalue_def, Finset.le_inf'_iff]; intro i _
  have hv := h (b i).ofLp
  have hnorm : ∑ k : Fin d, (b i).ofLp k ^ 2 = 1 := by
    simpa [b.orthonormal.1 i] using (EuclideanSpace.norm_sq_eq (b i)).symm
  have hquad : dotProduct (b i).ofLp ((gramMatrix P φ) *ᵥ (b i).ofLp) = hA.eigenvalues i := by
    rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul,
      show dotProduct (b i).ofLp (b i).ofLp = 1 by simpa [dotProduct, sq] using hnorm, mul_one]
  rwa [hnorm, hquad, mul_one] at hv

private lemma integrable_sq_sub_linear {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsFiniteMeasure P] {d : ℕ} {φ : S → Fin d → ℝ} {f : S → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ s k, |φ s k| ≤ 1)
    (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ s, |f s| ≤ M) (θ : Fin d → ℝ) :
    Integrable (fun s ↦ (f s - ∑ k, φ s k * θ k) ^ 2) P := by
  have hm : Measurable (fun s ↦ (f s - ∑ k, φ s k * θ k) ^ 2) :=
    (hf_meas.sub (Finset.measurable_sum _ fun k _ ↦
      ((measurable_pi_apply k).comp hφ_meas).mul measurable_const)).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((M + ∑ k, |θ k|) ^ 2)
    (Filter.Eventually.of_forall fun s ↦ ?_)
  have hlin : |∑ k, φ s k * θ k| ≤ ∑ k, |θ k| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hφ_bdd s k))
  have hdiff : |f s - ∑ k, φ s k * θ k| ≤ M + ∑ k, |θ k| :=
    (abs_sub _ _).trans (add_le_add (hf_bdd s) hlin)
  rw [Real.norm_eq_abs, abs_sq]
  exact sq_le_sq' (by linarith [(abs_le.mp hdiff).1]) (abs_le.mp hdiff).2

private lemma abs_linear_sub_le_of_isL2Minimizer {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d) {φ : S → Fin d → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ s k, |φ s k| ≤ 1)
    {lamMin : ℝ} (hlam_pos : 0 < lamMin) (hlam_le : lamMin ≤ minGramEigenvalue P hd φ)
    {f : S → ℝ} (hf_meas : Measurable f) {θStar θBar : Fin d → ℝ}
    (hf_min : IsL2Minimizer P φ f θStar) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf_bar : ∀ s, |f s - ∑ k, φ s k * θBar k| ≤ δ) :
    ∀ s : S, |∑ k, φ s k * θBar k - ∑ k, φ s k * θStar k| ≤
      2 * δ * Real.sqrt d / Real.sqrt lamMin := by
  have hf_bdd : ∀ s, |f s| ≤ δ + ∑ k, |θBar k| := fun s ↦ by
    have hlin : |∑ k, φ s k * θBar k| ≤ ∑ k, |θBar k| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hφ_bdd s k))
    have h := abs_add_le (f s - ∑ k, φ s k * θBar k) (∑ k, φ s k * θBar k)
    rw [sub_add_cancel] at h; exact h.trans (add_le_add (hf_bar s) hlin)
  have hint_star := integrable_sq_sub_linear (P := P) hφ_meas hφ_bdd hf_meas hf_bdd θStar
  have hint_bar := integrable_sq_sub_linear (P := P) hφ_meas hφ_bdd hf_meas hf_bdd θBar
  have hbar_int_le : ∫ s, (f s - ∑ k, φ s k * θBar k) ^ 2 ∂P ≤ δ ^ 2 := by
    refine (integral_mono hint_bar (integrable_const (δ ^ 2)) fun s ↦ ?_).trans_eq (by simp)
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (f s - ∑ k, φ s k * θBar k), hf_bar s]) (hf_bar s)
  have hstar_int_le : ∫ s, (f s - ∑ k, φ s k * θStar k) ^ 2 ∂P ≤ δ ^ 2 :=
    ((isL2Minimizer_def _ _ _ _).mp hf_min θBar).trans hbar_int_le
  have hdiff_int_le : ∫ s, (∑ k, φ s k * (θBar k - θStar k)) ^ 2 ∂P ≤ 4 * δ ^ 2 := by
    have hint_diff : Integrable (fun s ↦ (∑ k, φ s k * (θBar k - θStar k)) ^ 2) P := by
      simpa using integrable_sq_sub_linear (P := P) (f := 0) (M := 0) hφ_meas hφ_bdd
        measurable_const (fun _ ↦ by simp) (θBar - θStar)
    calc ∫ s, (∑ k, φ s k * (θBar k - θStar k)) ^ 2 ∂P
        ≤ ∫ s, (2 * (f s - ∑ k, φ s k * θBar k) ^ 2 +
            2 * (f s - ∑ k, φ s k * θStar k) ^ 2) ∂P :=
          integral_mono hint_diff ((hint_bar.const_mul 2).add (hint_star.const_mul 2)) fun s ↦ by
            have hid : ∑ k, φ s k * (θBar k - θStar k) =
                (f s - ∑ k, φ s k * θStar k) - (f s - ∑ k, φ s k * θBar k) := by
              simp only [mul_sub, Finset.sum_sub_distrib]; ring
            rw [hid]
            nlinarith [sq_nonneg ((f s - ∑ k, φ s k * θStar k) + (f s - ∑ k, φ s k * θBar k))]
      _ = 2 * ∫ s, (f s - ∑ k, φ s k * θBar k) ^ 2 ∂P +
            2 * ∫ s, (f s - ∑ k, φ s k * θStar k) ^ 2 ∂P := by
          rw [integral_add (hint_bar.const_mul 2) (hint_star.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 4 * δ ^ 2 := by linarith
  have hcoerc : lamMin * ∑ k, (θBar k - θStar k) ^ 2 ≤ 4 * δ ^ 2 :=
    (mul_le_mul_of_nonneg_right hlam_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
      ((minGramEigenvalue_mul_sum_sq_le P hd φ (θBar - θStar)).trans
        ((dotProduct_mulVec_gramMatrix (integrable_feature_mul hφ_meas hφ_bdd) _).le.trans
          hdiff_int_le))
  have hnorm_le : Real.sqrt (∑ k, (θBar k - θStar k) ^ 2) ≤ 2 * δ / Real.sqrt lamMin :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [div_pow, Real.sq_sqrt hlam_pos.le, le_div_iff₀ hlam_pos]; linarith⟩
  intro s
  have hφ_sq : ∑ k : Fin d, φ s k ^ 2 ≤ d :=
    (Finset.sum_le_sum fun k _ ↦ (sq_le_one_iff_abs_le_one _).mpr (hφ_bdd s k)).trans_eq (by simp)
  calc |∑ k, φ s k * θBar k - ∑ k, φ s k * θStar k|
      = |∑ k, φ s k * (θBar k - θStar k)| := by simp only [mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ k, |φ s k| * |θBar k - θStar k| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [abs_mul])
    _ ≤ Real.sqrt (∑ k, |φ s k| ^ 2) * Real.sqrt (∑ k, |θBar k - θStar k| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ ≤ Real.sqrt d * (2 * δ / Real.sqrt lamMin) := by
        simp only [sq_abs]
        exact mul_le_mul (Real.sqrt_le_sqrt hφ_sq) hnorm_le
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 2 * δ * Real.sqrt d / Real.sqrt lamMin := by ring

/-- Uniform cost approximation bound for nearly linear models: if `c` is `ε`-close in sup norm
to `∑ k, φ s k * θBar k`, then the `L^2(P)`-optimal fit `∑ k, φ s k * θStar k` approximates `c`
uniformly within `ε * (1 + 2 * Real.sqrt d / Real.sqrt (minGramEigenvalue P hd φ))`. -/
theorem uniform_error_nearly_linear_cost {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d) {φ : S → Fin d → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ s k, |φ s k| ≤ 1)
    (hlam_pos : 0 < minGramEigenvalue P hd φ)
    {c : S → ℝ} (hc_meas : Measurable c) {θStar θBar : Fin d → ℝ}
    (hθ_min : IsL2Minimizer P φ c θStar)
    {ε : ℝ} (hε : 0 ≤ ε) (hc_bar : ∀ s, |c s - ∑ k, φ s k * θBar k| ≤ ε) :
    ∀ s : S,
      |c s - ∑ k, φ s k * θStar k| ≤
        ε * (1 + 2 * Real.sqrt d / Real.sqrt (minGramEigenvalue P hd φ)) := by
  intro s
  have hlin := abs_linear_sub_le_of_isL2Minimizer hd hφ_meas hφ_bdd hlam_pos le_rfl hc_meas
    hθ_min hε hc_bar s
  calc |c s - ∑ k, φ s k * θStar k|
      ≤ |c s - ∑ k, φ s k * θBar k| + |∑ k, φ s k * θBar k - ∑ k, φ s k * θStar k| :=
        abs_sub_le _ _ _
    _ ≤ ε + 2 * ε * Real.sqrt d / Real.sqrt (minGramEigenvalue P hd φ) :=
        add_le_add (hc_bar s) hlin
    _ = ε * (1 + 2 * Real.sqrt d / Real.sqrt (minGramEigenvalue P hd φ)) := by ring

/-- Uniform kernel approximation bound for nearly linear models: if each `(T s j).toReal`
is uniformly `εj j`-close to `∑ k, φ s k * QBar j k` with `∑ j, εj j ≤ ε`, then the simplex
projection of the `L^2(P)`-optimal linear fit approximates `T s` in `pmfTvDist` within
`ε * (1 + 2 * Real.sqrt d / Real.sqrt (minGramEigenvalue P hd φ))`. -/
theorem uniform_error_nearly_linear_kernel {S X : Type*} [MeasurableSpace S]
    [Fintype X] [Nonempty X] {P : Measure S} [IsProbabilityMeasure P]
    {d : ℕ} (hd : 0 < d) {φ : S → Fin d → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ s k, |φ s k| ≤ 1)
    (hlam_pos : 0 < minGramEigenvalue P hd φ)
    {T : S → PMF X} (hT_meas : ∀ j, Measurable (fun s ↦ (T s j).toReal))
    {QStar QBar : X → Fin d → ℝ}
    (hQ_min : ∀ j, IsL2Minimizer P φ (fun s ↦ (T s j).toReal) (QStar j))
    {ε : ℝ} {εj : X → ℝ} (hεj : ∀ j, 0 ≤ εj j) (hsum_ε : ∑ j, εj j ≤ ε)
    (hT_bar : ∀ s j, |(T s j).toReal - ∑ k, φ s k * QBar j k| ≤ εj j) :
    ∀ s : S,
      pmfTvDist (T s) (simplexProj (fun j' ↦ ∑ k, φ s k * QStar j' k)) ≤
        ε * (1 + 2 * Real.sqrt d / Real.sqrt (minGramEigenvalue P hd φ)) := fun s ↦ by
  rw [pmfTvDist_eq_halfL1Dist]
  let lamMin := minGramEigenvalue P hd φ
  let pT : X → ℝ := fun j ↦ (T s j).toReal
  let pStar : X → ℝ := fun j ↦ ∑ k, φ s k * QStar j k
  let pBar : X → ℝ := fun j ↦ ∑ k, φ s k * QBar j k
  let pHat : X → ℝ := fun j ↦ (simplexProj pStar j).toReal
  have htri1 : halfL1Dist pT pHat ≤ 2 * halfL1Dist pT pStar := by
    have hproj := halfL1Dist_simplexProj_le pStar (T s)
    have h1 := halfL1Dist_triangle pT pStar pHat
    rw [halfL1Dist_comm pStar pHat] at h1; linarith
  have hterm1 : 2 * halfL1Dist pT pBar ≤ ε := by
    rw [two_mul_halfL1Dist]; exact (Finset.sum_le_sum fun j _ ↦ hT_bar s j).trans hsum_ε
  have hterm2 : 2 * halfL1Dist pBar pStar ≤ 2 * ε * Real.sqrt d / Real.sqrt lamMin := by
    rw [two_mul_halfL1Dist]
    calc ∑ j : X, |pBar j - pStar j|
        ≤ ∑ j : X, 2 * εj j * Real.sqrt d / Real.sqrt lamMin := Finset.sum_le_sum fun j _ ↦
          abs_linear_sub_le_of_isL2Minimizer hd hφ_meas hφ_bdd hlam_pos le_rfl (hT_meas j)
            (hQ_min j) (hεj j) (hT_bar · j) s
      _ = (2 * Real.sqrt d / Real.sqrt lamMin) * ∑ j : X, εj j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (2 * Real.sqrt d / Real.sqrt lamMin) * ε :=
          mul_le_mul_of_nonneg_left hsum_ε (by positivity)
      _ = 2 * ε * Real.sqrt d / Real.sqrt lamMin := by ring
  calc halfL1Dist pT pHat ≤ 2 * halfL1Dist pT pStar := htri1
    _ ≤ 2 * halfL1Dist pT pBar + 2 * halfL1Dist pBar pStar := by
        linarith [halfL1Dist_triangle pT pBar pStar]
    _ ≤ ε + 2 * ε * Real.sqrt d / Real.sqrt lamMin := add_le_add hterm1 hterm2
    _ = ε * (1 + 2 * Real.sqrt d / Real.sqrt lamMin) := by ring

/-- Combined uniform error bound for nearly linear models: under uniform feature boundedness,
positive minimum Gram eigenvalue `minGramEigenvalue P hd φ`, and `ε`-near linearity of cost and
kernel, `L^2(P)`-optimal linear estimates achieve uniform cost error and `pmfTvDist` kernel error
at most `ε * (1 + 2 * Real.sqrt d / Real.sqrt (minGramEigenvalue P hd φ))`. -/
theorem uniform_error_nearly_linear {S X : Type*} [MeasurableSpace S] [Fintype X] [Nonempty X]
    {P : Measure S} [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d) {φ : S → Fin d → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ s k, |φ s k| ≤ 1)
    (hlam_pos : 0 < minGramEigenvalue P hd φ)
    {c : S → ℝ} (hc_meas : Measurable c) {T : S → PMF X}
    (hT_meas : ∀ j, Measurable (fun s ↦ (T s j).toReal))
    {θStar : Fin d → ℝ} (hθ_min : IsL2Minimizer P φ c θStar)
    {QStar : X → Fin d → ℝ}
    (hQ_min : ∀ j, IsL2Minimizer P φ (fun s ↦ (T s j).toReal) (QStar j))
    {ε : ℝ} (hε : 0 ≤ ε) {εj : X → ℝ} (hεj : ∀ j, 0 ≤ εj j)
    (hmis : ∃ (θBar : Fin d → ℝ) (QBar : X → Fin d → ℝ),
      (∀ s, |c s - ∑ k, φ s k * θBar k| ≤ ε) ∧
      (∀ s j, |(T s j).toReal - ∑ k, φ s k * QBar j k| ≤ εj j) ∧ ∑ j, εj j ≤ ε) :
    ∀ s : S,
      |c s - ∑ k, φ s k * θStar k| ≤
        ε * (1 + 2 * Real.sqrt d / Real.sqrt (minGramEigenvalue P hd φ)) ∧
      pmfTvDist (T s) (simplexProj (fun j' ↦ ∑ k, φ s k * QStar j' k)) ≤
        ε * (1 + 2 * Real.sqrt d / Real.sqrt (minGramEigenvalue P hd φ)) := by
  obtain ⟨θBar, QBar, hc_bar, hT_bar, hsum_ε⟩ := hmis
  exact fun s ↦
    ⟨uniform_error_nearly_linear_cost hd hφ_meas hφ_bdd hlam_pos hc_meas hθ_min hε hc_bar s,
      uniform_error_nearly_linear_kernel hd hφ_meas hφ_bdd hlam_pos hT_meas hQ_min hεj
        hsum_ε hT_bar s⟩

end NearlyLinearModels

section Discretization

/-- Orthogonality of the discretization basis:
`∫ s, discBasis B s i * discBasis B s j ∂P = if i = j then (P (B i)).toReal else 0`. -/
theorem integral_discBasis_mul {S : Type*} [MeasurableSpace S] {P : Measure S}
    {d : ℕ} {B : Fin d → Set S}
    (hB_disj : Pairwise (Disjoint on B)) (hB_meas : ∀ i, MeasurableSet (B i)) (i j : Fin d) :
    ∫ s, discBasis B s i * discBasis B s j ∂P = if i = j then (P (B i)).toReal else 0 := by
  by_cases hij : i = j
  · subst hij
    have heq : (fun s ↦ discBasis B s i * discBasis B s i) = (B i).indicator (1 : S → ℝ) := by
      ext s; by_cases hs : s ∈ B i <;> simp [hs]
    rw [heq]; simpa [Measure.real] using integral_indicator_one (hB_meas i)
  · have hzero : (fun s ↦ discBasis B s i * discBasis B s j) = 0 := by
      ext s; by_cases hs : s ∈ B i
      · simp [hs, fun hsj ↦ (hB_disj hij).notMem_of_mem_left hs hsj]
      · simp [hs]
    simp [hij, hzero]

/-- Gram matrix of `discBasis B` equals the diagonal matrix of bin probabilities. -/
theorem gramMatrix_discBasis {S : Type*} [MeasurableSpace S] {P : Measure S}
    {d : ℕ} {B : Fin d → Set S}
    (hB_disj : Pairwise (Disjoint on B)) (hB_meas : ∀ i, MeasurableSet (B i)) :
    gramMatrix P (discBasis B) = Matrix.diagonal (fun i ↦ (P (B i)).toReal) := by
  ext i j
  rw [gramMatrix_def, Matrix.of_apply, integral_discBasis_mul hB_disj hB_meas i j,
    Matrix.diagonal_apply]

/-- For `2 ≤ d`, the indicator basis of a measurable partition of a probability space cannot be
orthonormal in `L^2(P)`. -/
theorem not_orthonormal_discBasis_of_two_le {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 2 ≤ d) {B : Fin d → Set S}
    (hB_disj : Pairwise (Disjoint on B)) (hB_union : ⋃ i, B i = Set.univ)
    (hB_meas : ∀ i, MeasurableSet (B i)) :
    ¬ ∀ i j : Fin d,
      ∫ s, discBasis B s i * discBasis B s j ∂P = if i = j then (1 : ℝ) else 0 := by
  intro horth
  have hP_one : ∀ i : Fin d, (P (B i)).toReal = 1 := fun i ↦ by
    simpa [integral_discBasis_mul hB_disj hB_meas i i] using horth i i
  have hsum_meas : (∑ i : Fin d, P (B i)) = 1 := by
    have hfin := (measure_biUnion_finset (μ := P) (s := (Finset.univ : Finset (Fin d)))
      (fun i _ j _ hij ↦ hB_disj hij) fun i _ ↦ hB_meas i).symm
    rw [hfin, show (⋃ i ∈ (Finset.univ : Finset (Fin d)), B i) = ⋃ i, B i by simp,
      hB_union, measure_univ]
  have hd_eq : (d : ℝ) = 1 := by
    calc (d : ℝ) = ∑ i : Fin d, (P (B i)).toReal := by simp [hP_one]
      _ = (∑ i : Fin d, P (B i)).toReal :=
          (ENNReal.toReal_sum fun i _ ↦ measure_ne_top P (B i)).symm
      _ = 1 := by rw [hsum_meas, ENNReal.toReal_one]
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

private lemma isL2Minimizer_discBasis_avg {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsFiniteMeasure P] {d : ℕ} {B : Fin d → Set S}
    (hB_disj : Pairwise (Disjoint on B)) (hB_union : ⋃ i, B i = Set.univ)
    (hB_meas : ∀ i, MeasurableSet (B i)) (hB_pos : ∀ i, 0 < (P (B i)).toReal)
    {f : S → ℝ} (hf_int : Integrable f P) (hf2_int : Integrable (fun s ↦ f s ^ 2) P) :
    IsL2Minimizer P (discBasis B) f (discCostAvg P B f) := by
  have hint_sq : ∀ (a : Fin d → ℝ),
      Integrable (fun s ↦ (f s - ∑ k, discBasis B s k * a k) ^ 2) P := fun a ↦ by
    have hbasis : Measurable (fun s ↦ ∑ k, discBasis B s k * a k) :=
      Finset.measurable_sum _ fun k _ ↦
        ((measurable_pi_apply k).comp (measurable_discBasis hB_meas)).mul measurable_const
    refine Integrable.mono'
      ((hf2_int.const_mul 2).add (integrable_const (2 * (∑ k, |a k|) ^ 2)))
      ((hf_int.aestronglyMeasurable.sub hbasis.aestronglyMeasurable).pow 2)
      (Filter.Eventually.of_forall fun s ↦ ?_)
    have hlin : |∑ k, discBasis B s k * a k| ≤ ∑ k, |a k| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_discBasis_le_one B s k))
    have hlin_sq : (∑ k, discBasis B s k * a k) ^ 2 ≤ (∑ k, |a k|) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (∑ k, discBasis B s k * a k), hlin]) hlin
    rw [Real.norm_eq_abs, abs_sq]
    change (f s - ∑ k, discBasis B s k * a k) ^ 2 ≤ 2 * f s ^ 2 + 2 * (∑ k, |a k|) ^ 2
    nlinarith [sq_nonneg (f s + ∑ k, discBasis B s k * a k)]
  have hdecomp : ∀ (a : Fin d → ℝ),
      ∫ s, (f s - ∑ k, discBasis B s k * a k) ^ 2 ∂P =
        ∑ i : Fin d, ∫ s in B i, (f s - a i) ^ 2 ∂P := fun a ↦ by
    rw [← setIntegral_univ, ← hB_union,
      integral_iUnion_fintype hB_meas hB_disj fun i ↦ (hint_sq a).integrableOn]
    exact Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun (hB_meas i) fun s hs ↦ by
      rw [sum_discBasis_mul_eq_of_mem hB_disj hs a]
  rw [isL2Minimizer_def]; intro θ
  rw [hdecomp (discCostAvg P B f), hdecomp θ]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let aStar := discCostAvg P B f i
  have hf_bin : IntegrableOn f (B i) P := hf_int.integrableOn
  have hc_bin : IntegrableOn (fun _ ↦ aStar) (B i) P :=
    integrableOn_const (measure_ne_top P (B i))
  have hstar_bin : IntegrableOn (fun s ↦ (f s - aStar) ^ 2) (B i) P :=
    ((hint_sq (discCostAvg P B f)).integrableOn).congr_fun
      (fun s hs ↦ by dsimp only; rw [sum_discBasis_mul_eq_of_mem hB_disj hs _]) (hB_meas i)
  have horth : ∫ s in B i, 2 * (aStar - θ i) * (f s - aStar) ∂P = 0 := by
    rw [integral_const_mul, integral_sub hf_bin hc_bin]
    have hconst : ∫ _ in B i, aStar ∂P = aStar * (P (B i)).toReal := by
      simp [Measure.real, mul_comm]
    have hmean : ∫ s in B i, f s ∂P = aStar * (P (B i)).toReal := by
      dsimp only [aStar]; rw [discCostAvg_def]
      exact (div_mul_cancel₀ (∫ s in B i, f s ∂P) (hB_pos i).ne').symm
    rw [hconst, hmean, sub_self, mul_zero]
  have hint_cross : IntegrableOn (fun s ↦ 2 * (aStar - θ i) * (f s - aStar)) (B i) P :=
    (hf_bin.sub hc_bin).const_mul _
  have hint_const : IntegrableOn (fun _ ↦ (aStar - θ i) ^ 2) (B i) P :=
    integrableOn_const (measure_ne_top P (B i))
  have hquad : (fun s ↦ (f s - θ i) ^ 2) = fun s ↦
      ((f s - aStar) ^ 2 + 2 * (aStar - θ i) * (f s - aStar)) + (aStar - θ i) ^ 2 := by
    ext s; ring
  have hadd := integral_add (hstar_bin.add hint_cross) hint_const
  have hadd2 := integral_add hstar_bin hint_cross
  dsimp only [Pi.add_apply] at hadd hadd2
  rw [hquad, hadd, hadd2, horth, add_zero,
    show ∫ _ in B i, (aStar - θ i) ^ 2 ∂P = (aStar - θ i) ^ 2 * (P (B i)).toReal by
      simp [Measure.real, mul_comm]]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)

/-- `discCostAvg P B c` is an `L^2(P)`-minimizer for `c` over `discBasis B`. -/
theorem isL2Minimizer_discCostAvg {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsFiniteMeasure P] {d : ℕ} {B : Fin d → Set S}
    (hB_disj : Pairwise (Disjoint on B)) (hB_union : ⋃ i, B i = Set.univ)
    (hB_meas : ∀ i, MeasurableSet (B i)) (hB_pos : ∀ i, 0 < (P (B i)).toReal)
    {c : S → ℝ} (hc_int : Integrable c P) (hc2_int : Integrable (fun s ↦ c s ^ 2) P) :
    IsL2Minimizer P (discBasis B) c (discCostAvg P B c) :=
  isL2Minimizer_discBasis_avg hB_disj hB_union hB_meas hB_pos hc_int hc2_int

/-- For each state `j : X`, `fun i ↦ discKernelAvg P B T i j` is an `L^2(P)`-minimizer for
`s ↦ (T s j).toReal` over `discBasis B`. -/
theorem isL2Minimizer_discKernelAvg {S X : Type*} [MeasurableSpace S] [Finite X]
    {P : Measure S} [IsFiniteMeasure P] {d : ℕ} {B : Fin d → Set S}
    (hB_disj : Pairwise (Disjoint on B)) (hB_union : ⋃ i, B i = Set.univ)
    (hB_meas : ∀ i, MeasurableSet (B i)) (hB_pos : ∀ i, 0 < (P (B i)).toReal)
    {T : S → PMF X} (hT_meas : ∀ j, Measurable (fun s ↦ (T s j).toReal)) (j : X) :
    IsL2Minimizer P (discBasis B) (fun s ↦ (T s j).toReal) (fun i ↦ discKernelAvg P B T i j) := by
  have := Fintype.ofFinite X
  have hint1 := integrable_pmf_coord (P := P) hT_meas j
  have hint2 : Integrable (fun s ↦ (T s j).toReal ^ 2) P :=
    Integrable.of_bound ((hT_meas j).pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_sq]
        have hle : (T s j).toReal ≤ 1 :=
          (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ j)).trans_eq
            (T s).sum_toReal_eq_one
        exact (sq_le_one_iff_abs_le_one _).mpr
          (by rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact hle))
  have heq : (fun i ↦ discKernelAvg P B T i j) = discCostAvg P B (fun s ↦ (T s j).toReal) := by
    ext i; rw [discKernelAvg_def, discCostAvg_def]
  rw [heq]
  exact isL2Minimizer_discBasis_avg hB_disj hB_union hB_meas hB_pos hint1 hint2

/-- Uniform cost error bound for discretization approximation. -/
theorem uniform_error_discretization_cost {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsFiniteMeasure P] {d : ℕ} {B : Fin d → Set S}
    (hB_disj : Pairwise (Disjoint on B)) (hB_union : ⋃ i, B i = Set.univ)
    (hB_meas : ∀ i, MeasurableSet (B i)) (hB_pos : ∀ i, 0 < (P (B i)).toReal)
    (distS : S → S → ℝ) {K_c L : ℝ} (hKc : 0 ≤ K_c) {c : S → ℝ} (hc_meas : Measurable c)
    (hc_lip : ∀ s s', |c s - c s'| ≤ K_c * distS s s')
    (hB_diam : ∀ i, ∀ s ∈ B i, ∀ s' ∈ B i, distS s s' ≤ L) :
    ∀ s : S, |c s - ∑ i, discBasis B s i * discCostAvg P B c i| ≤ K_c * L := by
  intro s; obtain ⟨i, hsi⟩ := Set.mem_iUnion.mp (hB_union ▸ Set.mem_univ s)
  rw [sum_discBasis_mul_eq_of_mem hB_disj hsi (discCostAvg P B c)]
  have hc_bin_lip : ∀ s' ∈ B i, |c s - c s'| ≤ K_c * L := fun s' hs' ↦
    (hc_lip s s').trans (mul_le_mul_of_nonneg_left (hB_diam i s hsi s' hs') hKc)
  have hc_int_on : IntegrableOn c (B i) P :=
    IntegrableOn.of_bound (measure_ne_top P (B i)).lt_top hc_meas.aestronglyMeasurable
      (|c s| + K_c * L) (ae_restrict_of_forall_mem (hB_meas i) fun s' hs' ↦ by
        rw [Real.norm_eq_abs]; have h := abs_sub (c s) (c s - c s'); rw [sub_sub_cancel] at h
        linarith [hc_bin_lip s' hs'])
  have hconst_int : IntegrableOn (fun _ ↦ c s) (B i) P :=
    integrableOn_const (measure_ne_top P (B i))
  have hdiff_eq :
      c s - discCostAvg P B c i = (∫ s' in B i, (c s - c s') ∂P) / (P (B i)).toReal := by
    rw [discCostAvg_def, integral_sub hconst_int hc_int_on,
      show ∫ _ in B i, c s ∂P = c s * (P (B i)).toReal by simp [Measure.real, mul_comm],
      sub_div, mul_div_cancel_right₀ _ (hB_pos i).ne']
  rw [hdiff_eq, abs_div, abs_of_pos (hB_pos i), div_le_iff₀ (hB_pos i)]
  calc |∫ s' in B i, (c s - c s') ∂P|
      ≤ ∫ s' in B i, |c s - c s'| ∂P := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s' ↦ c s - c s')
    _ ≤ ∫ _ in B i, K_c * L ∂P :=
        setIntegral_mono_on (hconst_int.sub hc_int_on).norm
          (integrableOn_const (measure_ne_top P (B i))) (hB_meas i) hc_bin_lip
    _ = (K_c * L) * (P (B i)).toReal := by simp [Measure.real, mul_comm]

/-- Uniform kernel error bound for discretization approximation in `halfL1Dist` against the linear
combination `∑ i, discBasis B s i * discKernelAvg P B T i j`. -/
theorem uniform_error_discretization_kernel {S X : Type*} [MeasurableSpace S] [Fintype X]
    {P : Measure S} [IsFiniteMeasure P] {d : ℕ} {B : Fin d → Set S}
    (hB_disj : Pairwise (Disjoint on B)) (hB_union : ⋃ i, B i = Set.univ)
    (hB_meas : ∀ i, MeasurableSet (B i)) (hB_pos : ∀ i, 0 < (P (B i)).toReal)
    (distS : S → S → ℝ) {K_f L : ℝ} (hKf : 0 ≤ K_f) {T : S → PMF X}
    (hT_meas : ∀ j, Measurable (fun s ↦ (T s j).toReal))
    (hT_lip : ∀ s s', pmfTvDist (T s) (T s') ≤ K_f * distS s s')
    (hB_diam : ∀ i, ∀ s ∈ B i, ∀ s' ∈ B i, distS s s' ≤ L) :
    ∀ s : S,
      halfL1Dist (fun j ↦ (T s j).toReal)
          (fun j ↦ ∑ i, discBasis B s i * discKernelAvg P B T i j) ≤ K_f * L := by
  intro s; obtain ⟨i, hsi⟩ := Set.mem_iUnion.mp (hB_union ▸ Set.mem_univ s)
  rw [show (fun j ↦ ∑ k, discBasis B s k * discKernelAvg P B T k j) =
      fun j ↦ discKernelAvg P B T i j from
    funext fun j ↦ sum_discBasis_mul_eq_of_mem hB_disj hsi (fun k ↦ discKernelAvg P B T k j)]
  have hint_T : ∀ j : X, IntegrableOn (fun s' ↦ (T s' j).toReal) (B i) P := fun j ↦
    (integrable_pmf_coord hT_meas j).integrableOn
  have hconst_int : ∀ j : X, IntegrableOn (fun _ ↦ (T s j).toReal) (B i) P :=
    fun _ ↦ integrableOn_const (measure_ne_top P (B i))
  have hcoord : ∀ j : X, |(T s j).toReal - discKernelAvg P B T i j| ≤
      (∫ s' in B i, |(T s j).toReal - (T s' j).toReal| ∂P) / (P (B i)).toReal := fun j ↦ by
    have hdiff_eq : (T s j).toReal - discKernelAvg P B T i j =
        (∫ s' in B i, ((T s j).toReal - (T s' j).toReal) ∂P) / (P (B i)).toReal := by
      rw [discKernelAvg_def, integral_sub (hconst_int j) (hint_T j),
        show ∫ _ in B i, (T s j).toReal ∂P = (T s j).toReal * (P (B i)).toReal by
          simp [Measure.real, mul_comm],
        sub_div, mul_div_cancel_right₀ _ (hB_pos i).ne']
    rw [hdiff_eq, abs_div, abs_of_pos (hB_pos i)]
    exact div_le_div_of_nonneg_right (by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun s' ↦ (T s j).toReal - (T s' j).toReal)) (hB_pos i).le
  have hint_abs : ∀ j : X, IntegrableOn (fun s' ↦ |(T s j).toReal - (T s' j).toReal|) (B i) P :=
    fun j ↦ ((hconst_int j).sub (hint_T j)).norm
  have hint_half : IntegrableOn
      (fun s' ↦ halfL1Dist (fun j ↦ (T s j).toReal) (fun j ↦ (T s' j).toReal)) (B i) P := by
    have heq : (fun s' ↦ halfL1Dist (fun j ↦ (T s j).toReal) (fun j ↦ (T s' j).toReal)) =
        fun s' ↦ (1 / 2 : ℝ) * ∑ j : X, |(T s j).toReal - (T s' j).toReal| :=
      funext fun s' ↦ halfL1Dist_def _ _
    rw [heq]; exact (integrable_finsetSum Finset.univ fun j _ ↦ hint_abs j).const_mul _
  calc halfL1Dist (fun j ↦ (T s j).toReal) (fun j ↦ discKernelAvg P B T i j)
      ≤ (1 / 2 : ℝ) * ∑ j : X,
          ((∫ s' in B i, |(T s j).toReal - (T s' j).toReal| ∂P) / (P (B i)).toReal) := by
        rw [halfL1Dist_def]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hcoord j) (by norm_num)
    _ = (∫ s' in B i, halfL1Dist (fun j ↦ (T s j).toReal) (fun j ↦ (T s' j).toReal) ∂P) /
          (P (B i)).toReal := by
        rw [← Finset.sum_div, ← mul_div_assoc, ← integral_finsetSum _ fun j _ ↦ hint_abs j,
          ← integral_const_mul]; simp_rw [halfL1Dist_def]
    _ ≤ (∫ _ in B i, K_f * L ∂P) / (P (B i)).toReal :=
        div_le_div_of_nonneg_right
          (setIntegral_mono_on hint_half (integrableOn_const (measure_ne_top P (B i))) (hB_meas i)
            fun s' hs' ↦ by
              rw [← pmfTvDist_eq_halfL1Dist]
              exact (hT_lip s s').trans (mul_le_mul_of_nonneg_left (hB_diam i s hsi s' hs') hKf))
          (hB_pos i).le
    _ = K_f * L := by
        rw [show ∫ _ in B i, K_f * L ∂P = (K_f * L) * (P (B i)).toReal by
          simp [Measure.real, mul_comm], mul_div_cancel_right₀ _ (hB_pos i).ne']

/-- Uniform kernel error bound for discretization approximation stated directly on `pmfTvDist`
against the bin-averaged probability mass function `discKernelPMF`. -/
theorem uniform_error_discretization_kernel_pmf {S X : Type*} [MeasurableSpace S] [Fintype X]
    {P : Measure S} [IsFiniteMeasure P] {d : ℕ} {B : Fin d → Set S}
    (hB_disj : Pairwise (Disjoint on B)) (hB_union : ⋃ i, B i = Set.univ)
    (hB_meas : ∀ i, MeasurableSet (B i)) (hB_pos : ∀ i, 0 < (P (B i)).toReal)
    (distS : S → S → ℝ) {K_f L : ℝ} (hKf : 0 ≤ K_f) {T : S → PMF X}
    (hT_meas : ∀ j, Measurable (fun s ↦ (T s j).toReal))
    (hT_lip : ∀ s s', pmfTvDist (T s) (T s') ≤ K_f * distS s s')
    (hB_diam : ∀ i, ∀ s ∈ B i, ∀ s' ∈ B i, distS s s' ≤ L) :
    ∀ (i : Fin d) (s : S), s ∈ B i →
      pmfTvDist (T s) (discKernelPMF hT_meas (hB_pos i)) ≤ K_f * L := by
  intro i s hsi; rw [pmfTvDist_eq_halfL1Dist]
  have hker := uniform_error_discretization_kernel hB_disj hB_union hB_meas hB_pos distS hKf
    hT_meas hT_lip hB_diam s
  simpa [sum_discBasis_mul_eq_of_mem hB_disj hsi] using hker

/-- Combined uniform error bound for discretization approximation. -/
theorem uniform_error_discretization {S X : Type*} [MeasurableSpace S] [Fintype X]
    {P : Measure S} [IsFiniteMeasure P] {d : ℕ} {B : Fin d → Set S}
    (hB_disj : Pairwise (Disjoint on B)) (hB_union : ⋃ i, B i = Set.univ)
    (hB_meas : ∀ i, MeasurableSet (B i)) (hB_pos : ∀ i, 0 < (P (B i)).toReal)
    (distS : S → S → ℝ) {K_c K_f L : ℝ} (hKc : 0 ≤ K_c) (hKf : 0 ≤ K_f)
    {c : S → ℝ} (hc_meas : Measurable c) {T : S → PMF X}
    (hT_meas : ∀ j, Measurable (fun s ↦ (T s j).toReal))
    (hc_lip : ∀ s s', |c s - c s'| ≤ K_c * distS s s')
    (hT_lip : ∀ s s', pmfTvDist (T s) (T s') ≤ K_f * distS s s')
    (hB_diam : ∀ i, ∀ s ∈ B i, ∀ s' ∈ B i, distS s s' ≤ L) :
    ∀ s : S,
      |c s - ∑ i, discBasis B s i * discCostAvg P B c i| ≤ K_c * L ∧
      halfL1Dist (fun j ↦ (T s j).toReal)
          (fun j ↦ ∑ i, discBasis B s i * discKernelAvg P B T i j) ≤ K_f * L := fun s ↦
  ⟨uniform_error_discretization_cost hB_disj hB_union hB_meas hB_pos distS hKc hc_meas hc_lip
      hB_diam s,
    uniform_error_discretization_kernel hB_disj hB_union hB_meas hB_pos distS hKf hT_meas hT_lip
      hB_diam s⟩

end Discretization

end Papers.arxiv_2408_00991

end
