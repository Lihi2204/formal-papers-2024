module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Newman, Katherine Keegan,
   "Optimal Matrix-Mimetic Tensor Algebras via Variable Projection", arXiv:2406.06942v1,
   https://arxiv.org/abs/2406.06942v1, DOI: https://doi.org/10.1137/24m1702635. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.OrthogonalRiemannian
public import PaperLib.LinearAlgebra.TubalTensor.Algebra
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Orthogonal Manifold Calculus, Fundamental `⋆_M` Derivatives, and Matrix SVD Adjoints

Formalization of Section 3.3, Appendix C (`S_09_riemannian_optimization.tex`), Appendix D
(`S_08_fundamental_derivatives.tex`), and Appendix E (`S_02_tsvdm_derivatives.tex`) of Elizabeth
Newman and Katherine Keegan, *Optimal Matrix-Mimetic Tensor Algebras via Variable Projection*
(`arXiv:2406.06942`), under standard Lean axioms.

## Main declarations

* **Orthogonal manifold calculus (Section 3.3 & Appendix C)**:
  * `orthogonalTangent_iff_exists_skew`, `orthogonalSearchDirection_decomp`,
    `orthogonalExpRetr_skew_mem`, `hasDerivAt_orthogonalExpRetr_line`.
  * `matrixInnerCLM`, `hasFDerivAt_matrixInnerCLM_iff_hasGradientAt`,
    `orthogonalRiemannianGrad_eq_of_eqOn`, `orthogonalRiemannianGrad_eq_of_hasGradientAt`.
* **Mode-3 and `⋆_M`-product Fréchet derivatives & adjoints (Appendix D, Lemmas D.1–D.2)**:
  * `mode3ProdCLMLeft`, `mode3ProdCLMRight`, `hasFDerivAt_mode3Prod_left`,
    `hasFDerivAt_mode3Prod_right`, `hasFDerivAt_mode3Prod_comp`.
  * `mode3GradA`, `mode3GradM`, `mode3UnfoldFin_mul_transpose`, `mode3GradM_eq_mode3UnfoldFin`,
    `inner_mode3Prod_eq_mode3GradA`, `inner_mode3Prod_eq_mode3GradM`.
  * `starMOrthCLMLeft`, `starMOrthCLMRight`, `starMOrthFDerivM`, `hasFDerivAt_starMOrth_left`,
    `hasFDerivAt_starMOrth_right`, `hasFDerivAt_starMOrth_comp`, `hasFDerivAt_starMOrth_matrix`.
  * `starMGradA`, `starMGradB`, `starMGradM`, `inner_starMOrth_eq_starMGradA`,
    `inner_starMOrth_eq_starMGradB`, `inner_starM_eq_starMGradA`, `inner_starM_eq_starMGradB`,
    `inner_starMOrthFDerivM_eq_starMGradM`.
* **Matrix SVD perturbation & Townsend reverse-mode adjoints (Appendix E)**:
  * `svdCauchyMatrix`, `svdCauchyMatrix_transpose`, `complProj_eq_zero_of_orthonormalCols_square`,
    `complProj_mul_complProj_eq_zero_of_min`, `svdForwardPerturbation_eq`,
    `existsUnique_svdForwardPerturbation`.
  * `svdFactorGradU`, `svdFactorGradSigma`, `svdFactorGradV`, `inner_svdFactorGradU`,
    `inner_svdFactorGradSigma`, `inner_svdFactorGradV`, `svdFactorGrad_reconstruct`,
    `svdFactorGrad_reconstruct_of_min`, `svdFactorGrad_reconstruct_eq_zero_of_orth`.
  * `svdFactorGradV_curve_fin1_fin2`, `svdFactorGradV_untransposed_padded_counterexample`.

## Source correspondence

* `Newman_OptimalTensorAlgebras_ArXiv.tex` (`arXiv:2406.06942`),
  Section 3.3 (`\label{sec:optimizationOnManifold}`, eqs. `(3.7)` `\label{eq:MSet}`, `(3.8)`
  `\label{eq:negativeGradient}`, `(3.9)` `\label{eqn:projection}`, `(3.10)`
  `\label{eq:exponentialMapping2}`).
* `sections/S_09_riemannian_optimization.tex`, Appendix C
  (`\label{sec:riemannian_optimization_background}`, eqs. `\label{eq:tangentSpace}`,
  `\label{eqn:projection2}`, `\label{eq:exponentialMapping3}`).
* `sections/S_08_fundamental_derivatives.tex`, Appendix D
  (`\label{sec:fundamental_derivatives}`, Lemma D.1 `\label{lem:mode3Grad}`,
  `\label{eq:mode3gradA}`, `\label{eq:mode3gradM}`, Lemma D.2 `\label{lem:starMGrad}`,
  `\label{eq:starMGradA}`, `\label{eq:starMGradB}`, `\label{eq:starMGradM}`).
* `sections/S_02_tsvdm_derivatives.tex`, Appendix E
  (`\label{app:svdDerivation}`, `(E.2a)`–`(E.2c)` `\label{eq:svdFactorDerivatives}`).

## Formalization notes

* In `sections/S_02_tsvdm_derivatives.tex` (`arXiv:2406.06942`, Appendix E,
  eq. `(E.2c)` `\label{eq:svdFactorDerivatives}`, line 46), the reverse-mode right-singular-vector
  formula writes `Σ⁻¹ δV (I_{n₂} - V Vᵀ)` without transposing `δV`. For `r = min(n₁, n₂)` with
  `n₁ < n₂`, `Σ⁻¹` is `r × r` while `δV` is `n₂ × r`, so `δVᵀ` (`r × n₂`) is required for matrix
  compatibility; when `r = n₂`, `1 - V Vᵀ = 0` (`complProj_eq_zero_of_orthonormalCols_square`);
  and on a rank-padded `2 × 2` system the untransposed term vanishes where the directional
  derivative equals `1` (`svdFactorGradV_untransposed_padded_counterexample`). The transposed
  operator `svdFactorGradV` satisfies the exact Frobenius adjoint identity (`inner_svdFactorGradV`,
  `svdFactorGradV_curve_fin1_fin2`).
-/

@[expose] public section

namespace Papers.arxiv_2406_06942

open Matrix TubalTensor TubalTensor.TubalArray
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

private lemma real_matrix_inner_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma real_matrix_inner_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n m ℝ) : ⟪Aᵀ, B⟫_ℝ = ⟪A, Bᵀ⟫_ℝ := by
  rw [real_matrix_inner_eq_trace, real_matrix_inner_eq_trace, Matrix.transpose_transpose,
    ← Matrix.trace_transpose, Matrix.transpose_mul]
  exact Matrix.trace_mul_comm Bᵀ Aᵀ

private lemma real_matrix_inner_mul_left {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix p n ℝ) (C : Matrix m n ℝ) :
    ⟪A * B, C⟫_ℝ = ⟪B, Aᵀ * C⟫_ℝ := by
  rw [real_matrix_inner_eq_trace, real_matrix_inner_eq_trace, Matrix.transpose_mul,
    Matrix.mul_assoc]

private lemma real_matrix_inner_mul_right {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix p n ℝ) (C : Matrix m n ℝ) :
    ⟪A * B, C⟫_ℝ = ⟪A, C * Bᵀ⟫_ℝ := by
  rw [real_matrix_inner_eq_trace, real_matrix_inner_eq_trace, Matrix.transpose_mul,
    Matrix.mul_assoc Bᵀ Aᵀ C, Matrix.trace_mul_comm Bᵀ (Aᵀ * C), Matrix.mul_assoc]

private lemma real_matrix_inner_hadamard {m n : Type*} [Fintype m] [Fintype n]
    (F A B : Matrix m n ℝ) : ⟪F ⊙ A, B⟫_ℝ = ⟪A, F ⊙ B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.hadamard_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_facewiseProd_left {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p]
    [Fintype n₂] [Fintype n₃] (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray p n₂ n₃ ℝ)
    (C : TubalArray n₁ n₂ n₃ ℝ) :
    ⟪A.facewiseProd B, C⟫_ℝ = ⟪A, C.facewiseProd B.transpose⟫_ℝ := by
  rw [TubalArray.inner_eq_sum_frontalSlice, TubalArray.inner_eq_sum_frontalSlice]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simpa only [TubalArray.frontalSlice_facewiseProd, TubalArray.frontalSlice_transpose] using
      real_matrix_inner_mul_right (A.frontalSlice k) (B.frontalSlice k) (C.frontalSlice k)

private lemma inner_facewiseProd_right {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p]
    [Fintype n₂] [Fintype n₃] (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray p n₂ n₃ ℝ)
    (C : TubalArray n₁ n₂ n₃ ℝ) :
    ⟪A.facewiseProd B, C⟫_ℝ = ⟪B, A.transpose.facewiseProd C⟫_ℝ := by
  rw [TubalArray.inner_eq_sum_frontalSlice, TubalArray.inner_eq_sum_frontalSlice]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simpa only [TubalArray.frontalSlice_facewiseProd, TubalArray.frontalSlice_transpose] using
      real_matrix_inner_mul_left (A.frontalSlice k) (B.frontalSlice k) (C.frontalSlice k)

/-! ### 1. Orthogonal Manifold Calculus (Section 3.3 & Appendix C) -/

noncomputable section OrthogonalManifold

/-- Frobenius inner-product functional `Δ ↦ ⟪G, Δ⟫_ℝ` as a continuous linear map on `Matrix m n ℝ`.
-/
def matrixInnerCLM {m n : Type*} [Fintype m] [Fintype n] (G : Matrix m n ℝ) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun Δ ↦ ⟪G, Δ⟫_ℝ
      map_add' := fun A B ↦ inner_add_right G A B
      map_smul' := fun c A ↦ by
        simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
    ‖G‖ fun Δ ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm G Δ

@[simp]
theorem matrixInnerCLM_apply {m n : Type*} [Fintype m] [Fintype n] (G Δ : Matrix m n ℝ) :
    matrixInnerCLM G Δ = ⟪G, Δ⟫_ℝ := rfl

/-- Equivalence between `HasFDerivAt f (matrixInnerCLM G) M` and `HasGradientAt f G M` under the
Frobenius inner product. -/
theorem hasFDerivAt_matrixInnerCLM_iff_hasGradientAt {m n : Type*} [Fintype m] [Fintype n]
    {f : Matrix m n ℝ → ℝ} {G M : Matrix m n ℝ} :
    HasFDerivAt f (matrixInnerCLM G) M ↔ HasGradientAt f G M :=
  ⟨fun hf ↦ hasGradientAt_iff_isLittleO.mpr (hasFDerivAt_iff_isLittleO.mp hf),
    fun hg ↦ hasFDerivAt_iff_isLittleO.mpr (hasGradientAt_iff_isLittleO.mp hg)⟩

section SquareOrthogonal

variable {n₃ : Type*} [Fintype n₃] [DecidableEq n₃]

/-- Characterization of the tangent space at `M ∈ Matrix.orthogonalGroup n₃ ℝ`: a perturbation `Δ`
satisfies `Δᵀ * M + Mᵀ * Δ = 0` if and only if `Δ = M * Ω` for a skew-symmetric matrix `Ω`. -/
theorem orthogonalTangent_iff_exists_skew {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (Δ : Matrix n₃ n₃ ℝ) :
    Δᵀ * M + Mᵀ * Δ = 0 ↔ ∃ Ω : Matrix n₃ n₃ ℝ, Ωᵀ = -Ω ∧ Δ = M * Ω := by
  rw [← Matrix.mem_stiefelTangentSubspace_iff,
    Matrix.mem_stiefelTangentSubspace_iff_exists_skew hM]

/-- Ambient search-direction decomposition on `Matrix.orthogonalGroup n₃ ℝ`: every ambient matrix
`S` splits orthogonally under the Frobenius inner product into a skew-symmetric tangent component
`M * Matrix.orthogonalSkewPart M S` (`= Matrix.orthogonalRiemannianGrad M S`) and a symmetric
normal component `M * Matrix.orthogonalSymmPart M S`. -/
theorem orthogonalSearchDirection_decomp {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (S : Matrix n₃ n₃ ℝ) :
    let Ω := (1 / 2 : ℝ) • (Mᵀ * S - Sᵀ * M)
    let W := (1 / 2 : ℝ) • (Mᵀ * S + Sᵀ * M)
    Ω = Matrix.orthogonalSkewPart M S ∧ W = Matrix.orthogonalSymmPart M S ∧
      Ωᵀ = -Ω ∧ W.IsSymm ∧ Mᵀ * S = Ω + W ∧ S = M * Ω + M * W ∧
      Matrix.orthogonalRiemannianGrad M S = M * Ω ∧ ⟪M * Ω, M * W⟫_ℝ = 0 :=
  ⟨rfl, rfl, Matrix.transpose_orthogonalSkewPart M S, Matrix.isSymm_orthogonalSymmPart M S,
    Matrix.transpose_mul_eq_orthogonalSkewPart_add_orthogonalSymmPart M S,
    Matrix.eq_mul_orthogonalSkewPart_add_mul_orthogonalSymmPart hM S,
    Matrix.orthogonalRiemannianGrad_eq_mul_orthogonalSkewPart M S,
    Matrix.inner_eq_zero_of_mem_stiefelTangentSubspace_of_mem_stiefelNormalSubspace
      (Matrix.orthogonalRiemannianGrad_mem_stiefelTangentSubspace hM S)
      (Matrix.mul_mem_stiefelNormalSubspace_of_isSymm M (Matrix.isSymm_orthogonalSymmPart M S))⟩

/-- Exponential retraction along `M * Ω` with skew-symmetric `Ω` evaluates to
`M * NormedSpace.exp Ω` and remains in `Matrix.orthogonalGroup n₃ ℝ`. -/
theorem orthogonalExpRetr_skew_mem {M Ω : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hΩ : Ωᵀ = -Ω) :
    Matrix.orthogonalExpRetr M (M * Ω) = M * NormedSpace.exp Ω ∧
      M * NormedSpace.exp Ω ∈ Matrix.orthogonalGroup n₃ ℝ := by
  refine ⟨Matrix.orthogonalExpRetr_mul_of_mem_orthogonalGroup hM Ω, ?_⟩
  rw [← Matrix.orthogonalExpRetr_mul_of_mem_orthogonalGroup hM Ω]
  exact Matrix.orthogonalExpRetr_mem_orthogonalGroup hM
    ((Matrix.mem_stiefelTangentSubspace_iff_exists_skew hM).mpr ⟨Ω, hΩ, rfl⟩)

/-- Initial velocity of the matrix-exponential retraction ray
`t ↦ Matrix.orthogonalExpRetr M (t • Δ)` at `t = 0` along `Δ ∈ Matrix.stiefelTangentSubspace M`. -/
theorem hasDerivAt_orthogonalExpRetr_line {M Δ : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hΔ : Δ ∈ Matrix.stiefelTangentSubspace M) :
    HasDerivAt (fun t : ℝ ↦ Matrix.orthogonalExpRetr M (t • Δ)) Δ 0 := by
  obtain ⟨_, k₂, hR⟩ := Matrix.exists_hasStiefelRetractionBounds_orthogonalExpRetr (n := n₃)
  have hM_st := Matrix.mem_stiefelMatrixSet_square_iff_mem_orthogonalGroup.mpr hM
  have hk₂ := hR.k₂_pos
  set K : ℝ := (1 / 2) * k₂ * ‖Δ‖ ^ 2 + 1
  have hK_pos : 0 < K := by positivity
  refine hasDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hc hK_pos)] with t ht
  have ht_lt : ‖t‖ < c / K := by simpa [dist_zero_right] using Metric.mem_ball.mp ht
  have htΔ : t • Δ ∈ Matrix.stiefelTangentSubspace M := by
    rw [Matrix.mem_stiefelTangentSubspace_iff, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, ← smul_add, Matrix.mem_stiefelTangentSubspace_iff.mp hΔ, smul_zero]
  have hbd := hR.norm_sub_sub_le hM_st htΔ
  rw [norm_smul, mul_pow] at hbd
  change ‖Matrix.orthogonalExpRetr M (t • Δ) - Matrix.orthogonalExpRetr M ((0 : ℝ) • Δ) -
      (t - 0) • Δ‖ ≤ c * ‖t - 0‖
  simpa only [zero_smul, Matrix.orthogonalExpRetr_zero_right, sub_zero] using
    calc ‖Matrix.orthogonalExpRetr M (t • Δ) - M - t • Δ‖
        ≤ ((1 / 2) * k₂ * ‖Δ‖ ^ 2 * ‖t‖) * ‖t‖ := by linarith
      _ ≤ (K * ‖t‖) * ‖t‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg t)) (norm_nonneg t)
      _ ≤ c * ‖t‖ := mul_le_mul_of_nonneg_right ((lt_div_iff₀' hK_pos).mp ht_lt).le (norm_nonneg t)

/-- **Ambient extension invariance of the Riemannian gradient on `Matrix.orthogonalGroup n₃ ℝ`**:
any two ambient functions agreeing on `Matrix.orthogonalGroup n₃ ℝ` with Fréchet gradients `G₁, G₂`
at `M ∈ Matrix.orthogonalGroup n₃ ℝ` share the same `Matrix.orthogonalRiemannianGrad`. -/
theorem orthogonalRiemannianGrad_eq_of_eqOn {f₁ f₂ : Matrix n₃ n₃ ℝ → ℝ}
    {M G₁ G₂ : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    (hagree : ∀ Q ∈ Matrix.orthogonalGroup n₃ ℝ, f₁ Q = f₂ Q)
    (hf₁ : HasFDerivAt f₁ (matrixInnerCLM G₁) M)
    (hf₂ : HasFDerivAt f₂ (matrixInnerCLM G₂) M) :
    Matrix.orthogonalRiemannianGrad M G₁ = Matrix.orthogonalRiemannianGrad M G₂ := by
  have htan : ∀ Δ ∈ Matrix.stiefelTangentSubspace M, ⟪G₁, Δ⟫_ℝ = ⟪G₂, Δ⟫_ℝ := fun Δ hΔ ↦ by
    let γ : ℝ → Matrix n₃ n₃ ℝ := fun t ↦ Matrix.orthogonalExpRetr M (t • Δ)
    have hγ_mem : ∀ t : ℝ, γ t ∈ Matrix.orthogonalGroup n₃ ℝ := fun t ↦ by
      refine Matrix.orthogonalExpRetr_mem_orthogonalGroup hM ?_
      rw [Matrix.mem_stiefelTangentSubspace_iff, Matrix.transpose_smul, Matrix.smul_mul,
        Matrix.mul_smul, ← smul_add, Matrix.mem_stiefelTangentSubspace_iff.mp hΔ, smul_zero]
    have hγ0 : γ 0 = M := by simp [γ]
    have hγ' : HasDerivAt γ Δ 0 := hasDerivAt_orthogonalExpRetr_line hM hΔ
    have hd₁ : HasDerivAt (f₁ ∘ γ) (⟪G₁, Δ⟫_ℝ) 0 := (hγ0.symm ▸ hf₁).comp_hasDerivAt 0 hγ'
    have hd₂ : HasDerivAt (f₂ ∘ γ) (⟪G₂, Δ⟫_ℝ) 0 := (hγ0.symm ▸ hf₂).comp_hasDerivAt 0 hγ'
    have heq : f₁ ∘ γ = f₂ ∘ γ := funext fun t ↦ hagree (γ t) (hγ_mem t)
    exact (heq ▸ hd₁).unique hd₂
  let Q := Matrix.orthogonalRiemannianGrad M (G₁ - G₂)
  have hQ_mem := Matrix.orthogonalRiemannianGrad_mem_stiefelTangentSubspace hM (G₁ - G₂)
  have hQ_sq : ‖Q‖ ^ 2 = 0 := by
    rw [← Matrix.inner_self_orthogonalRiemannianGrad hM (G₁ - G₂), inner_sub_left,
      htan Q hQ_mem, sub_self]
  have hQ0 : Q = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hQ_sq)
  change Matrix.orthogonalRiemannianGrad M (G₁ - G₂) = 0 at hQ0
  rwa [Matrix.orthogonalRiemannianGrad_sub_right, sub_eq_zero] at hQ0

/-- `HasGradientAt` specialization of `orthogonalRiemannianGrad_eq_of_eqOn`. -/
theorem orthogonalRiemannianGrad_eq_of_hasGradientAt
    {f₁ f₂ : Matrix n₃ n₃ ℝ → ℝ} {M G₁ G₂ : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    (hagree : ∀ Q ∈ Matrix.orthogonalGroup n₃ ℝ, f₁ Q = f₂ Q)
    (hf₁ : HasGradientAt f₁ G₁ M) (hf₂ : HasGradientAt f₂ G₂ M) :
    Matrix.orthogonalRiemannianGrad M G₁ = Matrix.orthogonalRiemannianGrad M G₂ :=
  orthogonalRiemannianGrad_eq_of_eqOn hM hagree
    (hasFDerivAt_matrixInnerCLM_iff_hasGradientAt.mpr hf₁)
    (hasFDerivAt_matrixInnerCLM_iff_hasGradientAt.mpr hf₂)

end SquareOrthogonal

end OrthogonalManifold

/-! ### 2. Fundamental Mode-3 and `⋆_M`-Product Derivatives (Appendix D) -/

noncomputable section FundamentalDerivatives

private lemma isBoundedBilinearMap_mode3Prod {n₁ n₂ n₃ p : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] [Fintype p] :
    IsBoundedBilinearMap ℝ
      (fun x : TubalArray n₁ n₂ n₃ ℝ × Matrix p n₃ ℝ ↦ x.1.mode3Prod x.2) where
  add_left A₁ A₂ M := TubalArray.add_mode3Prod A₁ A₂ M
  smul_left c A M := TubalArray.smul_mode3Prod c A M
  add_right A M₁ M₂ := TubalArray.mode3Prod_add A M₁ M₂
  smul_right c A M := TubalArray.mode3Prod_smul A c M
  bound := ⟨1, one_pos, fun A M ↦ by
    simpa only [one_mul, mul_comm ‖M‖ ‖A‖] using TubalArray.norm_mode3Prod_le A M⟩

private lemma isBoundedBilinearMap_facewiseProd {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p]
    [Fintype n₂] [Fintype n₃] :
    IsBoundedBilinearMap ℝ
      (fun x : TubalArray n₁ p n₃ ℝ × TubalArray p n₂ n₃ ℝ ↦ x.1.facewiseProd x.2) where
  add_left A₁ A₂ B := TubalArray.add_facewiseProd A₁ A₂ B
  smul_left c A B := TubalArray.smul_facewiseProd c A B
  add_right A B₁ B₂ := TubalArray.facewiseProd_add A B₁ B₂
  smul_right c A B := TubalArray.facewiseProd_smul c A B
  bound := ⟨1, one_pos, fun A B ↦ by
    simpa only [one_mul] using TubalArray.norm_facewiseProd_le A B⟩

private def matrixTransposeCLM (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℝ →L[ℝ] Matrix n m ℝ :=
  LinearMap.mkContinuous (Matrix.transposeLinearEquiv m n ℝ ℝ).toLinearMap 1 fun A ↦ by
    simp [one_mul]

section Mode3CLM

variable {n₁ n₂ n₃ p : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃] [Fintype p]

/-- Continuous linear map `A ↦ A.mode3Prod M` for fixed `M : Matrix p n₃ ℝ`. -/
def mode3ProdCLMLeft (M : Matrix p n₃ ℝ) :
    TubalArray n₁ n₂ n₃ ℝ →L[ℝ] TubalArray n₁ n₂ p ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A.mode3Prod M
      map_add' := fun A₁ A₂ ↦ TubalArray.add_mode3Prod A₁ A₂ M
      map_smul' := fun c A ↦ TubalArray.smul_mode3Prod c A M }
    ‖M‖ fun A ↦ TubalArray.norm_mode3Prod_le A M

@[simp]
theorem mode3ProdCLMLeft_apply (M : Matrix p n₃ ℝ) (A : TubalArray n₁ n₂ n₃ ℝ) :
    mode3ProdCLMLeft M A = A.mode3Prod M := rfl

/-- Continuous linear map `M ↦ A.mode3Prod M` for fixed `A : TubalArray n₁ n₂ n₃ ℝ`. -/
def mode3ProdCLMRight (A : TubalArray n₁ n₂ n₃ ℝ) :
    Matrix p n₃ ℝ →L[ℝ] TubalArray n₁ n₂ p ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ A.mode3Prod M
      map_add' := fun M₁ M₂ ↦ TubalArray.mode3Prod_add A M₁ M₂
      map_smul' := fun c M ↦ TubalArray.mode3Prod_smul A c M }
    ‖A‖ fun M ↦ by rw [mul_comm]; exact TubalArray.norm_mode3Prod_le A M

@[simp]
theorem mode3ProdCLMRight_apply (A : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix p n₃ ℝ) :
    mode3ProdCLMRight A M = A.mode3Prod M := rfl

/-- Exact Fréchet derivative of `A' ↦ A'.mode3Prod M` at `A`. -/
theorem hasFDerivAt_mode3Prod_left (A : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix p n₃ ℝ) :
    HasFDerivAt (fun A' ↦ A'.mode3Prod M) (mode3ProdCLMLeft M) A :=
  (mode3ProdCLMLeft M).hasFDerivAt

/-- Exact Fréchet derivative of `M' ↦ A.mode3Prod M'` at `M`. -/
theorem hasFDerivAt_mode3Prod_right (A : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix p n₃ ℝ) :
    HasFDerivAt (fun M' ↦ A.mode3Prod M') (mode3ProdCLMRight A) M :=
  (mode3ProdCLMRight A).hasFDerivAt

/-- Product rule for `x ↦ (f x).mode3Prod (g x)` on any real normed space `E`. -/
theorem hasFDerivAt_mode3Prod_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → TubalArray n₁ n₂ n₃ ℝ} {g : E → Matrix p n₃ ℝ}
    {f' : E →L[ℝ] TubalArray n₁ n₂ n₃ ℝ} {g' : E →L[ℝ] Matrix p n₃ ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ (f y).mode3Prod (g y))
      ((mode3ProdCLMLeft (g x)).comp f' + (mode3ProdCLMRight (f x)).comp g') x := by
  have h0 := (isBoundedBilinearMap_mode3Prod.hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)
  refine h0.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  change (f x).mode3Prod (g' v) + (f' v).mode3Prod (g x) =
    (f' v).mode3Prod (g x) + (f x).mode3Prod (g' v)
  exact add_comm _ _

end Mode3CLM

/-- Reverse-mode tensor adjoint `δB ×₃ Mᵀ` of `A ↦ A.mode3Prod M`. -/
def mode3GradA {n₁ n₂ n₃ p : Type*} [Fintype p]
    (M : Matrix p n₃ ℝ) (δB : TubalArray n₁ n₂ p ℝ) : TubalArray n₁ n₂ n₃ ℝ :=
  δB.mode3Prod Mᵀ

theorem mode3GradA_def {n₁ n₂ n₃ p : Type*} [Fintype p]
    (M : Matrix p n₃ ℝ) (δB : TubalArray n₁ n₂ p ℝ) : mode3GradA M δB = δB.mode3Prod Mᵀ := rfl

/-- Reverse-mode matrix adjoint `(δB)_(3) (A_(3))ᵀ` of `M ↦ A.mode3Prod M`. -/
def mode3GradM {n₁ n₂ n₃ p : Type*} [Fintype n₁] [Fintype n₂]
    (A : TubalArray n₁ n₂ n₃ ℝ) (δB : TubalArray n₁ n₂ p ℝ) : Matrix p n₃ ℝ :=
  δB.mode3Unfold * (A.mode3Unfold)ᵀ

theorem mode3GradM_def {n₁ n₂ n₃ p : Type*} [Fintype n₁] [Fintype n₂]
    (A : TubalArray n₁ n₂ n₃ ℝ) (δB : TubalArray n₁ n₂ p ℝ) :
    mode3GradM A δB = δB.mode3Unfold * (A.mode3Unfold)ᵀ := rfl

/-- Column-major mode-3 unfolding `mode3UnfoldFin` produces the identical outer matrix product as
Cartesian-pair unfolding `mode3Unfold` on `Fin m₁ × Fin m₂`. -/
theorem mode3UnfoldFin_mul_transpose {m₁ m₂ : ℕ} {n₃ p : Type*}
    (δB : TubalArray (Fin m₁) (Fin m₂) p ℝ) (A : TubalArray (Fin m₁) (Fin m₂) n₃ ℝ) :
    δB.mode3UnfoldFin * (A.mode3UnfoldFin)ᵀ = δB.mode3Unfold * (A.mode3Unfold)ᵀ := by
  ext l k
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [← Equiv.sum_comp TubalArray.colMajorFinPairEquiv
    fun q ↦ δB.mode3UnfoldFin l q * A.mode3UnfoldFin k q]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  rw [TubalArray.mode3UnfoldFin_colMajorFinPairEquiv,
    TubalArray.mode3UnfoldFin_colMajorFinPairEquiv,
    TubalArray.mode3Unfold_apply, TubalArray.mode3Unfold_apply]

/-- On `Fin`-indexed spatial modes, `mode3GradM A δB` coincides with
`δB.mode3UnfoldFin * (A.mode3UnfoldFin)ᵀ`. -/
theorem mode3GradM_eq_mode3UnfoldFin {m₁ m₂ : ℕ} {n₃ p : Type*}
    (A : TubalArray (Fin m₁) (Fin m₂) n₃ ℝ) (δB : TubalArray (Fin m₁) (Fin m₂) p ℝ) :
    mode3GradM A δB = δB.mode3UnfoldFin * (A.mode3UnfoldFin)ᵀ :=
  (mode3UnfoldFin_mul_transpose δB A).symm

/-- Frobenius adjoint identity `⟪(δA).mode3Prod M, δB⟫_ℝ = ⟪δA, mode3GradA M δB⟫_ℝ`. -/
theorem inner_mode3Prod_eq_mode3GradA {n₁ n₂ n₃ p : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [Fintype p] (M : Matrix p n₃ ℝ) (δA : TubalArray n₁ n₂ n₃ ℝ) (δB : TubalArray n₁ n₂ p ℝ) :
    ⟪δA.mode3Prod M, δB⟫_ℝ = ⟪δA, mode3GradA M δB⟫_ℝ :=
  TubalArray.inner_mode3Prod_left δA δB M

/-- Frobenius adjoint identity `⟪A.mode3Prod δM, δB⟫_ℝ = ⟪δM, mode3GradM A δB⟫_ℝ`. -/
theorem inner_mode3Prod_eq_mode3GradM {n₁ n₂ n₃ p : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [Fintype p] (A : TubalArray n₁ n₂ n₃ ℝ) (δM : Matrix p n₃ ℝ) (δB : TubalArray n₁ n₂ p ℝ) :
    ⟪A.mode3Prod δM, δB⟫_ℝ = ⟪δM, mode3GradM A δB⟫_ℝ :=
  TubalArray.inner_mode3Prod_eq_inner_matrix A δB δM

/-- Reverse-mode left-factor adjoint `δC.starMOrth B.transpose M` of `A ↦ A.starMOrth B M`. -/
def starMGradA {n₁ p n₂ n₃ : Type*} [Fintype n₂] [Fintype n₃]
    (B : TubalArray p n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ)
    (δC : TubalArray n₁ n₂ n₃ ℝ) : TubalArray n₁ p n₃ ℝ :=
  δC.starMOrth B.transpose M

theorem starMGradA_def {n₁ p n₂ n₃ : Type*} [Fintype n₂] [Fintype n₃]
    (B : TubalArray p n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ)
    (δC : TubalArray n₁ n₂ n₃ ℝ) : starMGradA B M δC = δC.starMOrth B.transpose M := rfl

/-- On `Matrix.orthogonalGroup n₃ ℝ`, `starMGradA B M δC` equals `δC.starM B.transpose M`. -/
theorem starMGradA_eq_starM {n₁ p n₂ n₃ : Type*} [Fintype n₂] [Fintype n₃] [DecidableEq n₃]
    (B : TubalArray p n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    (δC : TubalArray n₁ n₂ n₃ ℝ) :
    starMGradA B M δC = δC.starM B.transpose M :=
  (TubalArray.starM_eq_starMOrth δC B.transpose hM).symm

/-- Reverse-mode right-factor adjoint `A.transpose.starMOrth δC M` of `B ↦ A.starMOrth B M`. -/
def starMGradB {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype n₃]
    (A : TubalArray n₁ p n₃ ℝ) (M : Matrix n₃ n₃ ℝ)
    (δC : TubalArray n₁ n₂ n₃ ℝ) : TubalArray p n₂ n₃ ℝ :=
  A.transpose.starMOrth δC M

theorem starMGradB_def {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype n₃]
    (A : TubalArray n₁ p n₃ ℝ) (M : Matrix n₃ n₃ ℝ)
    (δC : TubalArray n₁ n₂ n₃ ℝ) : starMGradB A M δC = A.transpose.starMOrth δC M := rfl

/-- On `Matrix.orthogonalGroup n₃ ℝ`, `starMGradB A M δC` equals `A.transpose.starM δC M`. -/
theorem starMGradB_eq_starM {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype n₃] [DecidableEq n₃]
    (A : TubalArray n₁ p n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    (δC : TubalArray n₁ n₂ n₃ ℝ) :
    starMGradB A M δC = A.transpose.starM δC M :=
  (TubalArray.starM_eq_starMOrth A.transpose δC hM).symm

section StarMCore

variable {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p] [Fintype n₂] [Fintype n₃]

private lemma norm_mode3Prod_facewiseProd_mode3Prod_le (A : TubalArray n₁ p n₃ ℝ)
    (B : TubalArray p n₂ n₃ ℝ) (M₁ M₂ M₃ : Matrix n₃ n₃ ℝ) :
    ‖((A.mode3Prod M₁).facewiseProd (B.mode3Prod M₂)).mode3Prod M₃‖ ≤
      ‖M₃‖ * (‖M₁‖ * ‖A‖) * (‖M₂‖ * ‖B‖) := by
  calc ‖((A.mode3Prod M₁).facewiseProd (B.mode3Prod M₂)).mode3Prod M₃‖
      ≤ ‖M₃‖ * ‖(A.mode3Prod M₁).facewiseProd (B.mode3Prod M₂)‖ :=
        TubalArray.norm_mode3Prod_le _ M₃
    _ ≤ ‖M₃‖ * (‖A.mode3Prod M₁‖ * ‖B.mode3Prod M₂‖) :=
        mul_le_mul_of_nonneg_left (TubalArray.norm_facewiseProd_le _ _) (norm_nonneg M₃)
    _ ≤ ‖M₃‖ * ((‖M₁‖ * ‖A‖) * (‖M₂‖ * ‖B‖)) := by
        gcongr
        · exact TubalArray.norm_mode3Prod_le A M₁
        · exact TubalArray.norm_mode3Prod_le B M₂
    _ = ‖M₃‖ * (‖M₁‖ * ‖A‖) * (‖M₂‖ * ‖B‖) := by ring

/-- Continuous linear map `A ↦ A.starMOrth B M` for fixed `B` and `M`. -/
def starMOrthCLMLeft (B : TubalArray p n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    TubalArray n₁ p n₃ ℝ →L[ℝ] TubalArray n₁ n₂ n₃ ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A.starMOrth B M
      map_add' := fun A₁ A₂ ↦ TubalArray.add_starMOrth A₁ A₂ B M
      map_smul' := fun c A ↦ TubalArray.smul_starMOrth c A B M }
    (‖M‖ ^ 3 * ‖B‖) fun A ↦ by
      have h := norm_mode3Prod_facewiseProd_mode3Prod_le A B M M Mᵀ
      rw [Matrix.frobenius_norm_transpose] at h
      exact h.trans_eq (by ring)

@[simp]
theorem starMOrthCLMLeft_apply (B : TubalArray p n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ)
    (A : TubalArray n₁ p n₃ ℝ) : starMOrthCLMLeft B M A = A.starMOrth B M := rfl

/-- Continuous linear map `B ↦ A.starMOrth B M` for fixed `A` and `M`. -/
def starMOrthCLMRight (A : TubalArray n₁ p n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    TubalArray p n₂ n₃ ℝ →L[ℝ] TubalArray n₁ n₂ n₃ ℝ :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ A.starMOrth B M
      map_add' := fun B₁ B₂ ↦ TubalArray.starMOrth_add A B₁ B₂ M
      map_smul' := fun c B ↦ TubalArray.starMOrth_smul c A B M }
    (‖M‖ ^ 3 * ‖A‖) fun B ↦ by
      have h := norm_mode3Prod_facewiseProd_mode3Prod_le A B M M Mᵀ
      rw [Matrix.frobenius_norm_transpose] at h
      exact h.trans_eq (by ring)

@[simp]
theorem starMOrthCLMRight_apply (A : TubalArray n₁ p n₃ ℝ) (M : Matrix n₃ n₃ ℝ)
    (B : TubalArray p n₂ n₃ ℝ) : starMOrthCLMRight A M B = A.starMOrth B M := rfl

/-- Ambient Fréchet derivative of `M' ↦ A.starMOrth B M'` at `M : Matrix n₃ n₃ ℝ`. -/
def starMOrthFDerivM (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray p n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) : Matrix n₃ n₃ ℝ →L[ℝ] TubalArray n₁ n₂ n₃ ℝ :=
  LinearMap.mkContinuous
    { toFun := fun δM ↦
        ((A.mode3Prod M).facewiseProd (B.mode3Prod M)).mode3Prod δMᵀ +
          (((A.mode3Prod δM).facewiseProd (B.mode3Prod M)).mode3Prod Mᵀ +
            ((A.mode3Prod M).facewiseProd (B.mode3Prod δM)).mode3Prod Mᵀ)
      map_add' := fun M₁ M₂ ↦ by
        simp only [Matrix.transpose_add, TubalArray.mode3Prod_add, TubalArray.add_facewiseProd,
          TubalArray.facewiseProd_add, TubalArray.add_mode3Prod]
        abel
      map_smul' := fun c δM ↦ by
        simp only [Matrix.transpose_smul, TubalArray.mode3Prod_smul,
          TubalArray.smul_facewiseProd, TubalArray.facewiseProd_smul,
          TubalArray.smul_mode3Prod, RingHom.id_apply, smul_add] }
    (3 * ‖M‖ ^ 2 * ‖A‖ * ‖B‖) fun δM ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ‖((A.mode3Prod M).facewiseProd (B.mode3Prod M)).mode3Prod δMᵀ‖ ≤
          ‖M‖ ^ 2 * ‖A‖ * ‖B‖ * ‖δM‖ := by
        have h := norm_mode3Prod_facewiseProd_mode3Prod_le A B M M δMᵀ
        rw [Matrix.frobenius_norm_transpose] at h; exact h.trans_eq (by ring)
      have h2 : ‖((A.mode3Prod δM).facewiseProd (B.mode3Prod M)).mode3Prod Mᵀ‖ ≤
          ‖M‖ ^ 2 * ‖A‖ * ‖B‖ * ‖δM‖ := by
        have h := norm_mode3Prod_facewiseProd_mode3Prod_le A B δM M Mᵀ
        rw [Matrix.frobenius_norm_transpose] at h; exact h.trans_eq (by ring)
      have h3 : ‖((A.mode3Prod M).facewiseProd (B.mode3Prod δM)).mode3Prod Mᵀ‖ ≤
          ‖M‖ ^ 2 * ‖A‖ * ‖B‖ * ‖δM‖ := by
        have h := norm_mode3Prod_facewiseProd_mode3Prod_le A B M δM Mᵀ
        rw [Matrix.frobenius_norm_transpose] at h; exact h.trans_eq (by ring)
      have htri1 := norm_add_le
        (((A.mode3Prod M).facewiseProd (B.mode3Prod M)).mode3Prod δMᵀ)
        (((A.mode3Prod δM).facewiseProd (B.mode3Prod M)).mode3Prod Mᵀ +
          ((A.mode3Prod M).facewiseProd (B.mode3Prod δM)).mode3Prod Mᵀ)
      have htri2 := norm_add_le
        (((A.mode3Prod δM).facewiseProd (B.mode3Prod M)).mode3Prod Mᵀ)
        (((A.mode3Prod M).facewiseProd (B.mode3Prod δM)).mode3Prod Mᵀ)
      linarith

@[simp]
theorem starMOrthFDerivM_apply (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray p n₂ n₃ ℝ)
    (M δM : Matrix n₃ n₃ ℝ) :
    starMOrthFDerivM A B M δM =
      ((A.mode3Prod M).facewiseProd (B.mode3Prod M)).mode3Prod δMᵀ +
        (((A.mode3Prod δM).facewiseProd (B.mode3Prod M)).mode3Prod Mᵀ +
          ((A.mode3Prod M).facewiseProd (B.mode3Prod δM)).mode3Prod Mᵀ) := rfl

/-- Exact Fréchet derivative of `A' ↦ A'.starMOrth B M` at `A`. -/
theorem hasFDerivAt_starMOrth_left (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray p n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) :
    HasFDerivAt (fun A' ↦ A'.starMOrth B M) (starMOrthCLMLeft B M) A :=
  (starMOrthCLMLeft B M).hasFDerivAt

/-- Exact Fréchet derivative of `B' ↦ A.starMOrth B' M` at `B`. -/
theorem hasFDerivAt_starMOrth_right (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray p n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) :
    HasFDerivAt (fun B' ↦ A.starMOrth B' M) (starMOrthCLMRight A M) B :=
  (starMOrthCLMRight A M).hasFDerivAt

/-- Chain rule for `x ↦ (fA x).starMOrth (fB x) (fM x)` on any real normed space `E`. -/
theorem hasFDerivAt_starMOrth_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fA : E → TubalArray n₁ p n₃ ℝ} {fB : E → TubalArray p n₂ n₃ ℝ}
    {fM : E → Matrix n₃ n₃ ℝ} {fA' : E →L[ℝ] TubalArray n₁ p n₃ ℝ}
    {fB' : E →L[ℝ] TubalArray p n₂ n₃ ℝ} {fM' : E →L[ℝ] Matrix n₃ n₃ ℝ} {x : E}
    (hfA : HasFDerivAt fA fA' x) (hfB : HasFDerivAt fB fB' x) (hfM : HasFDerivAt fM fM' x) :
    HasFDerivAt (fun y ↦ (fA y).starMOrth (fB y) (fM y))
      ((starMOrthCLMLeft (fB x) (fM x)).comp fA' +
        (starMOrthCLMRight (fA x) (fM x)).comp fB' +
        (starMOrthFDerivM (fA x) (fB x) (fM x)).comp fM') x := by
  have hA := hasFDerivAt_mode3Prod_comp hfA hfM
  have hB := hasFDerivAt_mode3Prod_comp hfB hfM
  have hfw := (isBoundedBilinearMap_facewiseProd.hasFDerivAt
    ((fA x).mode3Prod (fM x), (fB x).mode3Prod (fM x))).comp x (hA.prodMk hB)
  have htr := (matrixTransposeCLM n₃ n₃).hasFDerivAt.comp x hfM
  refine (hasFDerivAt_mode3Prod_comp hfw htr).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  change ((((fA x).mode3Prod (fM x)).facewiseProd ((fB' v).mode3Prod (fM x) +
        (fB x).mode3Prod (fM' v)) +
      ((fA' v).mode3Prod (fM x) + (fA x).mode3Prod (fM' v)).facewiseProd
        ((fB x).mode3Prod (fM x)))).mode3Prod (fM x)ᵀ +
    (((fA x).mode3Prod (fM x)).facewiseProd ((fB x).mode3Prod (fM x))).mode3Prod (fM' v)ᵀ =
    (fA' v).starMOrth (fB x) (fM x) + (fA x).starMOrth (fB' v) (fM x) +
      starMOrthFDerivM (fA x) (fB x) (fM x) (fM' v)
  rw [starMOrthFDerivM_apply, TubalArray.starMOrth_def, TubalArray.starMOrth_def]
  simp only [TubalArray.add_facewiseProd, TubalArray.facewiseProd_add, TubalArray.add_mode3Prod]
  abel

/-- Exact Fréchet derivative of `M' ↦ A.starMOrth B M'` at `M : Matrix n₃ n₃ ℝ`. -/
theorem hasFDerivAt_starMOrth_matrix (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray p n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) :
    HasFDerivAt (fun M' ↦ A.starMOrth B M') (starMOrthFDerivM A B M) M := by
  refine (hasFDerivAt_starMOrth_comp (hasFDerivAt_const A M) (hasFDerivAt_const B M)
    (hasFDerivAt_id M)).congr_fderiv ?_
  ext δM
  erw [ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero, zero_add, zero_add,
    ContinuousLinearMap.comp_id]
  rfl

/-- Unconditional Frobenius adjoint identity `⟪(δA).starMOrth B M, δC⟫_ℝ = ⟪δA, starMGradA B M δC⟫`
for every `M : Matrix n₃ n₃ ℝ`. -/
theorem inner_starMOrth_eq_starMGradA (B : TubalArray p n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ)
    (δA : TubalArray n₁ p n₃ ℝ) (δC : TubalArray n₁ n₂ n₃ ℝ) :
    ⟪δA.starMOrth B M, δC⟫_ℝ = ⟪δA, starMGradA B M δC⟫_ℝ := by
  rw [TubalArray.starMOrth_def, TubalArray.inner_mode3Prod_left, Matrix.transpose_transpose,
    inner_facewiseProd_left, TubalArray.transpose_mode3Prod,
    TubalArray.inner_mode3Prod_left, ← TubalArray.starMOrth_def, starMGradA_def]

/-- Unconditional Frobenius adjoint identity `⟪A.starMOrth δB M, δC⟫_ℝ = ⟪δB, starMGradB A M δC⟫`
for every `M : Matrix n₃ n₃ ℝ`. -/
theorem inner_starMOrth_eq_starMGradB (A : TubalArray n₁ p n₃ ℝ) (M : Matrix n₃ n₃ ℝ)
    (δB : TubalArray p n₂ n₃ ℝ) (δC : TubalArray n₁ n₂ n₃ ℝ) :
    ⟪A.starMOrth δB M, δC⟫_ℝ = ⟪δB, starMGradB A M δC⟫_ℝ := by
  rw [TubalArray.starMOrth_def, TubalArray.inner_mode3Prod_left, Matrix.transpose_transpose,
    inner_facewiseProd_right, TubalArray.transpose_mode3Prod,
    TubalArray.inner_mode3Prod_left, ← TubalArray.starMOrth_def, starMGradB_def]

/-- Reverse-mode transformation adjoint of `M ↦ A.starMOrth B M` on `O_{n₃}`. -/
def starMGradM [DecidableEq n₃] (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray p n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) (δC : TubalArray n₁ n₂ n₃ ℝ) : Matrix n₃ n₃ ℝ :=
  M * ((A.starM B M).mode3Unfold * (δC.mode3Unfold)ᵀ +
    (starMGradA B M δC).mode3Unfold * (A.mode3Unfold)ᵀ +
    (starMGradB A M δC).mode3Unfold * (B.mode3Unfold)ᵀ)

theorem starMGradM_def [DecidableEq n₃] (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray p n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) (δC : TubalArray n₁ n₂ n₃ ℝ) :
    starMGradM A B M δC =
      M * ((A.starM B M).mode3Unfold * (δC.mode3Unfold)ᵀ +
        (starMGradA B M δC).mode3Unfold * (A.mode3Unfold)ᵀ +
        (starMGradB A M δC).mode3Unfold * (B.mode3Unfold)ᵀ) := rfl

/-- On `Matrix.orthogonalGroup n₃ ℝ`, `⟪(δA).starM B M, δC⟫_ℝ = ⟪δA, starMGradA B M δC⟫_ℝ`. -/
theorem inner_starM_eq_starMGradA [DecidableEq n₃] (B : TubalArray p n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    (δA : TubalArray n₁ p n₃ ℝ) (δC : TubalArray n₁ n₂ n₃ ℝ) :
    ⟪δA.starM B M, δC⟫_ℝ = ⟪δA, starMGradA B M δC⟫_ℝ := by
  rw [TubalArray.starM_eq_starMOrth δA B hM, inner_starMOrth_eq_starMGradA]

/-- On `Matrix.orthogonalGroup n₃ ℝ`, `⟪A.starM δB M, δC⟫_ℝ = ⟪δB, starMGradB A M δC⟫_ℝ`. -/
theorem inner_starM_eq_starMGradB [DecidableEq n₃] (A : TubalArray n₁ p n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    (δB : TubalArray p n₂ n₃ ℝ) (δC : TubalArray n₁ n₂ n₃ ℝ) :
    ⟪A.starM δB M, δC⟫_ℝ = ⟪δB, starMGradB A M δC⟫_ℝ := by
  rw [TubalArray.starM_eq_starMOrth A δB hM, inner_starMOrth_eq_starMGradB]

/-- **Transformation adjoint of `starMOrth` on `Matrix.orthogonalGroup n₃ ℝ`**: for every ambient
perturbation `δM : Matrix n₃ n₃ ℝ` and tensor `δC`,
`⟪starMOrthFDerivM A B M δM, δC⟫_ℝ = ⟪δM, starMGradM A B M δC⟫_ℝ`. -/
theorem inner_starMOrthFDerivM_eq_starMGradM [DecidableEq n₃] (A : TubalArray n₁ p n₃ ℝ)
    (B : TubalArray p n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    (δM : Matrix n₃ n₃ ℝ) (δC : TubalArray n₁ n₂ n₃ ℝ) :
    ⟪starMOrthFDerivM A B M δM, δC⟫_ℝ = ⟪δM, starMGradM A B M δC⟫_ℝ := by
  have hMMt : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n₃ ℝ).mp hM
  have hC_prod : (A.mode3Prod M).facewiseProd (B.mode3Prod M) = (A.starM B M).mode3Prod M := by
    rw [TubalArray.starM_eq_starMOrth A B hM, TubalArray.starMOrth_def,
      TubalArray.mode3Prod_mode3Prod, hMMt, TubalArray.mode3Prod_one]
  have hGA_prod : (δC.mode3Prod M).facewiseProd (B.transpose.mode3Prod M) =
      (starMGradA B M δC).mode3Prod M := by
    rw [starMGradA_def, TubalArray.starMOrth_def, TubalArray.mode3Prod_mode3Prod, hMMt,
      TubalArray.mode3Prod_one]
  have hGB_prod : (A.transpose.mode3Prod M).facewiseProd (δC.mode3Prod M) =
      (starMGradB A M δC).mode3Prod M := by
    rw [starMGradB_def, TubalArray.starMOrth_def, TubalArray.mode3Prod_mode3Prod, hMMt,
      TubalArray.mode3Prod_one]
  rw [starMOrthFDerivM_apply, inner_add_left, inner_add_left]
  have ht1 : ⟪((A.mode3Prod M).facewiseProd (B.mode3Prod M)).mode3Prod δMᵀ, δC⟫_ℝ =
      ⟪δM, M * ((A.starM B M).mode3Unfold * (δC.mode3Unfold)ᵀ)⟫_ℝ := by
    rw [TubalArray.inner_mode3Prod_eq_inner_matrix, real_matrix_inner_transpose,
      Matrix.transpose_mul, Matrix.transpose_transpose, hC_prod, TubalArray.mode3Unfold_mode3Prod,
      Matrix.mul_assoc]
  have ht2 : ⟪((A.mode3Prod δM).facewiseProd (B.mode3Prod M)).mode3Prod Mᵀ, δC⟫_ℝ =
      ⟪δM, M * ((starMGradA B M δC).mode3Unfold * (A.mode3Unfold)ᵀ)⟫_ℝ := by
    rw [TubalArray.inner_mode3Prod_left, Matrix.transpose_transpose, inner_facewiseProd_left,
      TubalArray.transpose_mode3Prod, hGA_prod, TubalArray.inner_mode3Prod_eq_inner_matrix,
      TubalArray.mode3Unfold_mode3Prod, Matrix.mul_assoc]
  have ht3 : ⟪((A.mode3Prod M).facewiseProd (B.mode3Prod δM)).mode3Prod Mᵀ, δC⟫_ℝ =
      ⟪δM, M * ((starMGradB A M δC).mode3Unfold * (B.mode3Unfold)ᵀ)⟫_ℝ := by
    rw [TubalArray.inner_mode3Prod_left, Matrix.transpose_transpose, inner_facewiseProd_right,
      TubalArray.transpose_mode3Prod, hGB_prod, TubalArray.inner_mode3Prod_eq_inner_matrix,
      TubalArray.mode3Unfold_mode3Prod, Matrix.mul_assoc]
  rw [ht1, ht2, ht3, ← inner_add_right, ← inner_add_right, starMGradM_def, Matrix.mul_add,
    Matrix.mul_add, add_assoc]

end StarMCore

end FundamentalDerivatives

/-! ### 3. Matrix SVD Perturbation & Townsend Reverse-Mode Adjoints (Appendix E) -/

noncomputable section MatrixSVDAdjoints

/-- Skew-symmetric Cauchy singular-gap matrix `F_{i,j} = 1 / (σ_j^2 - σ_i^2)` (`i ≠ j`), `0` on
the diagonal (`i = j`). -/
def svdCauchyMatrix {r : ℕ} (σ : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1 / (σ j ^ 2 - σ i ^ 2)

theorem svdCauchyMatrix_def {r : ℕ} (σ : Fin r → ℝ) :
    svdCauchyMatrix σ = Matrix.of fun i j ↦ if i = j then 0 else 1 / (σ j ^ 2 - σ i ^ 2) := rfl

@[simp]
theorem svdCauchyMatrix_apply {r : ℕ} (σ : Fin r → ℝ) (i j : Fin r) :
    svdCauchyMatrix σ i j = if i = j then 0 else 1 / (σ j ^ 2 - σ i ^ 2) := rfl

theorem svdCauchyMatrix_diag {r : ℕ} (σ : Fin r → ℝ) (i : Fin r) :
    svdCauchyMatrix σ i i = 0 := by simp

/-- Skew-symmetry `(svdCauchyMatrix σ)ᵀ = -svdCauchyMatrix σ`. -/
theorem svdCauchyMatrix_transpose {r : ℕ} (σ : Fin r → ℝ) :
    (svdCauchyMatrix σ)ᵀ = -svdCauchyMatrix σ := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, svdCauchyMatrix_apply, svdCauchyMatrix_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp only [hij, Ne.symm hij, ↓reduceIte, one_div]
    rw [← inv_neg, neg_sub]

private lemma svdCauchyMatrix_mul_sq_sub {r : ℕ} {σ : Fin r → ℝ} (hσ_pos : ∀ i, 0 < σ i)
    (hσ_dist : Pairwise fun i j ↦ σ i ≠ σ j) {i j : Fin r} (hij : i ≠ j) :
    svdCauchyMatrix σ i j * (σ j ^ 2 - σ i ^ 2) = 1 := by
  simp only [svdCauchyMatrix_apply, hij, ↓reduceIte]
  refine one_div_mul_cancel ?_
  rw [show σ j ^ 2 - σ i ^ 2 = (σ j - σ i) * (σ j + σ i) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr (hσ_dist hij).symm) (add_pos (hσ_pos j) (hσ_pos i)).ne'

private lemma diagonal_mul_diagonal_inv {r : ℕ} {σ : Fin r → ℝ} (hσ_pos : ∀ i, 0 < σ i) :
    Matrix.diagonal σ * Matrix.diagonal (fun i ↦ (σ i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congr_arg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (hσ_pos i).ne')

private lemma diagonal_inv_mul_diagonal {r : ℕ} {σ : Fin r → ℝ} (hσ_pos : ∀ i, 0 < σ i) :
    Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Matrix.diagonal σ = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congr_arg Matrix.diagonal (funext fun i ↦ inv_mul_cancel₀ (hσ_pos i).ne')

private lemma svd_cauchy_core_cancel {r : ℕ} {σ : Fin r → ℝ} (hσ_pos : ∀ i, 0 < σ i)
    (hσ_dist : Pairwise fun i j ↦ σ i ≠ σ j) (Q : Matrix (Fin r) (Fin r) ℝ) :
    (svdCauchyMatrix σ ⊙ (Q * Matrix.diagonal σ - Matrix.diagonal σ * Qᵀ)) * Matrix.diagonal σ +
      (1 : Matrix (Fin r) (Fin r) ℝ) ⊙ Q +
      Matrix.diagonal σ * (svdCauchyMatrix σ ⊙ (Qᵀ * Matrix.diagonal σ - Matrix.diagonal σ * Q)) =
      Q := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.hadamard_apply,
    Matrix.sub_apply, Matrix.transpose_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte, zero_mul, add_zero]
    calc svdCauchyMatrix σ i j * (Q i j * σ j - σ i * Q j i) * σ j +
          σ i * (svdCauchyMatrix σ i j * (Q j i * σ j - σ i * Q i j))
        = Q i j * (svdCauchyMatrix σ i j * (σ j ^ 2 - σ i ^ 2)) := by ring
      _ = Q i j := by rw [svdCauchyMatrix_mul_sq_sub hσ_pos hσ_dist hij, mul_one]

private lemma svd_cauchy_forward_cancel {r : ℕ} {σ : Fin r → ℝ} (hσ_pos : ∀ i, 0 < σ i)
    (hσ_dist : Pairwise fun i j ↦ σ i ≠ σ j) (P : Matrix (Fin r) (Fin r) ℝ) :
    (svdCauchyMatrix σ ⊙ (P * Matrix.diagonal σ + Matrix.diagonal σ * Pᵀ)) * Matrix.diagonal σ +
      (1 : Matrix (Fin r) (Fin r) ℝ) ⊙ P -
      Matrix.diagonal σ * (svdCauchyMatrix σ ⊙ (Matrix.diagonal σ * P + Pᵀ * Matrix.diagonal σ)) =
      P := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.hadamard_apply, Matrix.transpose_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte, zero_mul, add_zero]
    calc svdCauchyMatrix σ i j * (P i j * σ j + σ i * P j i) * σ j -
          σ i * (svdCauchyMatrix σ i j * (σ i * P i j + P j i * σ j))
        = P i j * (svdCauchyMatrix σ i j * (σ j ^ 2 - σ i ^ 2)) := by ring
      _ = P i j := by rw [svdCauchyMatrix_mul_sq_sub hσ_pos hσ_dist hij, mul_one]

/-- When a square matrix `V : Matrix (Fin n) (Fin n) ℝ` has orthonormal columns (`Vᵀ * V = 1`),
its orthogonal-complement projector `1 - V * Vᵀ` vanishes identically. -/
theorem complProj_eq_zero_of_orthonormalCols_square {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : Vᵀ * V = 1) : 1 - V * Vᵀ = 0 := by
  rw [mul_eq_one_comm.mp hV, sub_self]

section SVDCore

variable {n₁ n₂ r : ℕ}

/-- For an economic SVD (`r = min n₁ n₂`), at least one of `1 - U * Uᵀ` or `1 - V * Vᵀ` vanishes,
so `(1 - U * Uᵀ) * Y * (1 - V * Vᵀ) = 0` for every `Y : Matrix (Fin n₁) (Fin n₂) ℝ`. -/
theorem complProj_mul_complProj_eq_zero_of_min
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hr : r = min n₁ n₂)
    (Y : Matrix (Fin n₁) (Fin n₂) ℝ) :
    (1 - U * Uᵀ) * Y * (1 - V * Vᵀ) = 0 := by
  have hor : r = n₁ ∨ r = n₂ := by
    rcases le_total n₁ n₂ with hle | hle <;> [left; right] <;> omega
  rcases hor with rfl | rfl
  · rw [complProj_eq_zero_of_orthonormalCols_square hU, Matrix.zero_mul, Matrix.zero_mul]
  · rw [complProj_eq_zero_of_orthonormalCols_square hV, Matrix.mul_zero]

/-- **Forward uniqueness of first-order SVD perturbations**: under orthonormal columns `Uᵀ * U = 1`,
`Vᵀ * V = 1`, and strictly positive distinct singular values `σ`, any `(dA, dU, ds, dV)` satisfying
the linearized SVD equations is uniquely given by Townsend's forward formulas. -/
theorem svdForwardPerturbation_eq
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ_pos : ∀ i, 0 < σ i) (hσ_dist : Pairwise fun i j ↦ σ i ≠ σ j)
    {dA : Matrix (Fin n₁) (Fin n₂) ℝ} {dU : Matrix (Fin n₁) (Fin r) ℝ}
    {ds : Fin r → ℝ} {dV : Matrix (Fin n₂) (Fin r) ℝ}
    (hdA : dA = dU * Matrix.diagonal σ * Vᵀ + U * Matrix.diagonal ds * Vᵀ +
      U * Matrix.diagonal σ * dVᵀ)
    (hdU : Uᵀ * dU + dUᵀ * U = 0) (hdV : Vᵀ * dV + dVᵀ * V = 0) :
    Matrix.diagonal ds = (1 : Matrix (Fin r) (Fin r) ℝ) ⊙ (Uᵀ * dA * V) ∧
      dU = U * (svdCauchyMatrix σ ⊙
          ((Uᵀ * dA * V) * Matrix.diagonal σ + Matrix.diagonal σ * (Uᵀ * dA * V)ᵀ)) +
        (1 - U * Uᵀ) * dA * V * Matrix.diagonal (fun i ↦ (σ i)⁻¹) ∧
      dV = V * (svdCauchyMatrix σ ⊙
          (Matrix.diagonal σ * (Uᵀ * dA * V) + (Uᵀ * dA * V)ᵀ * Matrix.diagonal σ)) +
        (1 - V * Vᵀ) * dAᵀ * U * Matrix.diagonal (fun i ↦ (σ i)⁻¹) := by
  set P := Uᵀ * dA * V
  set ΩU := Uᵀ * dU
  set ΩV := Vᵀ * dV
  have hΩU_skew : ΩUᵀ = -ΩU := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]; exact eq_neg_of_add_eq_zero_right hdU
  have hΩV_skew : dVᵀ * V = -ΩV := eq_neg_of_add_eq_zero_right hdV
  have hΩU_ij : ∀ i j, ΩU j i = -ΩU i j := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hΩU_skew i) j
  have hΩV_ij : ∀ i j, ΩV j i = -ΩV i j := fun i j ↦ by
    have h := congr_fun (congr_fun hΩV_skew i) j
    have hcomm : (dVᵀ * V) i j = ΩV j i := by
      simp only [ΩV, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simpa [hcomm] using h
  have hΩU_diag : ∀ i, ΩU i i = 0 := fun i ↦ by linarith [hΩU_ij i i]
  have hΩV_diag : ∀ i, ΩV i i = 0 := fun i ↦ by linarith [hΩV_ij i i]
  have hP : P = ΩU * Matrix.diagonal σ + Matrix.diagonal ds - Matrix.diagonal σ * ΩV := by
    dsimp [P, ΩU, ΩV]
    rw [hdA, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    have h1 : Uᵀ * (dU * Matrix.diagonal σ * Vᵀ) * V = (Uᵀ * dU) * Matrix.diagonal σ := by
      simp only [Matrix.mul_assoc, hV, Matrix.mul_one]
    have h2 : Uᵀ * (U * Matrix.diagonal ds * Vᵀ) * V = Matrix.diagonal ds := by
      calc Uᵀ * (U * Matrix.diagonal ds * Vᵀ) * V
          = (Uᵀ * U) * Matrix.diagonal ds * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal ds := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
    have h3 : Uᵀ * (U * Matrix.diagonal σ * dVᵀ) * V = -(Matrix.diagonal σ * (Vᵀ * dV)) := by
      calc Uᵀ * (U * Matrix.diagonal σ * dVᵀ) * V
          = (Uᵀ * U) * Matrix.diagonal σ * (dVᵀ * V) := by simp only [Matrix.mul_assoc]
        _ = -(Matrix.diagonal σ * (Vᵀ * dV)) := by rw [hU, Matrix.one_mul, hΩV_skew, Matrix.mul_neg]
    rw [h1, h2, h3, sub_eq_add_neg]
  have hP_off : ∀ {i j}, i ≠ j →
      P i j = ΩU i j * σ j - σ i * ΩV i j ∧ P j i = -ΩU i j * σ i + σ j * ΩV i j :=
    fun {i j} hij ↦ by
      refine ⟨by rw [hP]; simp [Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.diagonal_apply_ne _ hij], ?_⟩
      rw [hP]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.diagonal_apply_ne' _ hij, add_zero, hΩU_ij i j, hΩV_ij i j]
      ring
  have hds_eq : Matrix.diagonal ds = (1 : Matrix (Fin r) (Fin r) ℝ) ⊙ P := by
    ext i j; simp only [Matrix.hadamard_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; rw [hP]; simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hΩU_diag i, hΩV_diag i]
    · simp [hij]
  have hΩU_eq : ΩU = svdCauchyMatrix σ ⊙ (P * Matrix.diagonal σ + Matrix.diagonal σ * Pᵀ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [hΩU_diag i]
    · obtain ⟨hPij, hPji⟩ := hP_off hij
      simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.transpose_apply, hPij, hPji]
      calc ΩU i j = ΩU i j * (svdCauchyMatrix σ i j * (σ j ^ 2 - σ i ^ 2)) := by
            rw [svdCauchyMatrix_mul_sq_sub hσ_pos hσ_dist hij, mul_one]
        _ = _ := by ring
  have hΩV_eq : ΩV = svdCauchyMatrix σ ⊙ (Matrix.diagonal σ * P + Pᵀ * Matrix.diagonal σ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [hΩV_diag i]
    · obtain ⟨hPij, hPji⟩ := hP_off hij
      simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.transpose_apply, hPij, hPji]
      calc ΩV i j = ΩV i j * (svdCauchyMatrix σ i j * (σ j ^ 2 - σ i ^ 2)) := by
            rw [svdCauchyMatrix_mul_sq_sub hσ_pos hσ_dist hij, mul_one]
        _ = _ := by ring
  have hcomplU_U : (1 - U * Uᵀ) * U = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one, sub_self]
  have hcomplV_V : (1 - V * Vᵀ) * V = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]
  have hdU_compl : (1 - U * Uᵀ) * dU =
      (1 - U * Uᵀ) * dA * V * Matrix.diagonal (fun i ↦ (σ i)⁻¹) := by
    have hmul : (1 - U * Uᵀ) * dA * V = (1 - U * Uᵀ) * dU * Matrix.diagonal σ := by
      rw [hdA]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (1 - U * Uᵀ) U, ← Matrix.mul_assoc (1 - U * Uᵀ) U, hcomplU_U,
        Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero, hV, Matrix.mul_one]
    rw [hmul, Matrix.mul_assoc, diagonal_mul_diagonal_inv hσ_pos, Matrix.mul_one]
  have hdV_compl : (1 - V * Vᵀ) * dV =
      (1 - V * Vᵀ) * dAᵀ * U * Matrix.diagonal (fun i ↦ (σ i)⁻¹) := by
    have hdAt : dAᵀ = V * Matrix.diagonal σ * dUᵀ + V * Matrix.diagonal ds * Uᵀ +
        dV * Matrix.diagonal σ * Uᵀ := by
      rw [hdA, Matrix.transpose_add, Matrix.transpose_add]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    have hmul : (1 - V * Vᵀ) * dAᵀ * U = (1 - V * Vᵀ) * dV * Matrix.diagonal σ := by
      rw [hdAt]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (1 - V * Vᵀ) V, ← Matrix.mul_assoc (1 - V * Vᵀ) V, hcomplV_V,
        Matrix.zero_mul, Matrix.zero_mul, zero_add, zero_add, hU, Matrix.mul_one]
    rw [hmul, Matrix.mul_assoc, diagonal_mul_diagonal_inv hσ_pos, Matrix.mul_one]
  refine ⟨hds_eq, ?_, ?_⟩
  · rw [← hΩU_eq, ← hdU_compl]
    dsimp [ΩU]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, add_sub_cancel]
  · rw [← hΩV_eq, ← hdV_compl]
    dsimp [ΩV]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, add_sub_cancel]

/-- **Existence and uniqueness of first-order SVD perturbations**: whenever
`(1 - U * Uᵀ) * dA * (1 - V * Vᵀ) = 0` (automatic for all `dA` when `r = min n₁ n₂`), there exists
a unique `(dU, ds, dV)` satisfying the linearized SVD equations. -/
theorem existsUnique_svdForwardPerturbation
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ_pos : ∀ i, 0 < σ i) (hσ_dist : Pairwise fun i j ↦ σ i ≠ σ j)
    {dA : Matrix (Fin n₁) (Fin n₂) ℝ} (hcompl : (1 - U * Uᵀ) * dA * (1 - V * Vᵀ) = 0) :
    ∃! p : Matrix (Fin n₁) (Fin r) ℝ × (Fin r → ℝ) × Matrix (Fin n₂) (Fin r) ℝ,
      dA = p.1 * Matrix.diagonal σ * Vᵀ + U * Matrix.diagonal p.2.1 * Vᵀ +
          U * Matrix.diagonal σ * p.2.2ᵀ ∧
        Uᵀ * p.1 + p.1ᵀ * U = 0 ∧ Vᵀ * p.2.2 + p.2.2ᵀ * V = 0 := by
  set P := Uᵀ * dA * V
  set ΩU := svdCauchyMatrix σ ⊙ (P * Matrix.diagonal σ + Matrix.diagonal σ * Pᵀ)
  set ΩV := svdCauchyMatrix σ ⊙ (Matrix.diagonal σ * P + Pᵀ * Matrix.diagonal σ)
  let dU₀ := U * ΩU + (1 - U * Uᵀ) * dA * V * Matrix.diagonal (fun i ↦ (σ i)⁻¹)
  let ds₀ : Fin r → ℝ := fun i ↦ P i i
  let dV₀ := V * ΩV + (1 - V * Vᵀ) * dAᵀ * U * Matrix.diagonal (fun i ↦ (σ i)⁻¹)
  refine ⟨(dU₀, ds₀, dV₀), ?_, ?_⟩
  · have hΩU_skew : ΩUᵀ = -ΩU := by
      ext i j; have hF := congr_fun (congr_fun (svdCauchyMatrix_transpose σ) i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hF
      simp only [ΩU, Matrix.transpose_apply, Matrix.neg_apply, Matrix.hadamard_apply,
        Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hF]; ring
    have hΩV_skew : ΩVᵀ = -ΩV := by
      ext i j; have hF := congr_fun (congr_fun (svdCauchyMatrix_transpose σ) i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hF
      simp only [ΩV, Matrix.transpose_apply, Matrix.neg_apply, Matrix.hadamard_apply,
        Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hF]; ring
    have hUt_c : Uᵀ * (1 - U * Uᵀ) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
    have hVt_c : Vᵀ * (1 - V * Vᵀ) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hV, Matrix.one_mul, sub_self]
    have hUtdU₀ : Uᵀ * dU₀ = ΩU := by
      dsimp [dU₀]; rw [Matrix.mul_add, ← Matrix.mul_assoc, hU, Matrix.one_mul]
      simp only [← Matrix.mul_assoc, hUt_c, Matrix.zero_mul, add_zero]
    have hVtdV₀ : Vᵀ * dV₀ = ΩV := by
      dsimp [dV₀]; rw [Matrix.mul_add, ← Matrix.mul_assoc, hV, Matrix.one_mul]
      simp only [← Matrix.mul_assoc, hVt_c, Matrix.zero_mul, add_zero]
    have hds₀_mat : Matrix.diagonal ds₀ = (1 : Matrix (Fin r) (Fin r) ℝ) ⊙ P := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [ds₀]
      · simp [ds₀, hij]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [dU₀, dV₀]
      simp only [Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add]
      have hc1 : (1 - U * Uᵀ) * dA * V * Matrix.diagonal (fun i ↦ (σ i)⁻¹) *
          Matrix.diagonal σ * Vᵀ = (1 - U * Uᵀ) * dA * (V * Vᵀ) := by
        simp only [Matrix.mul_assoc, diagonal_inv_mul_diagonal hσ_pos, Matrix.mul_one]
      have hc2 : U * Matrix.diagonal σ *
          ((1 - V * Vᵀ) * dAᵀ * U * Matrix.diagonal (fun i ↦ (σ i)⁻¹))ᵀ =
          (U * Uᵀ) * dA * (1 - V * Vᵀ) := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.transpose_sub, Matrix.transpose_one]
        rw [← Matrix.mul_assoc (U * Matrix.diagonal σ), Matrix.mul_assoc U,
          diagonal_mul_diagonal_inv hσ_pos, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      have hc3 : U * Matrix.diagonal σ * (V * ΩV)ᵀ = -(U * (Matrix.diagonal σ * ΩV) * Vᵀ) := by
        rw [Matrix.transpose_mul, hΩV_skew, Matrix.neg_mul, Matrix.mul_neg]
        simp only [Matrix.mul_assoc]
      rw [hc1, hc2, hc3, hds₀_mat]
      have hcore : U * ΩU * Matrix.diagonal σ * Vᵀ + U * ((1 : Matrix (Fin r) (Fin r) ℝ) ⊙ P) * Vᵀ +
          -(U * (Matrix.diagonal σ * ΩV) * Vᵀ) = (U * Uᵀ) * dA * (V * Vᵀ) := by
        calc _ = U * (ΩU * Matrix.diagonal σ + (1 : Matrix (Fin r) (Fin r) ℝ) ⊙ P -
                  Matrix.diagonal σ * ΩV) * Vᵀ := by
                simp only [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
                  Matrix.neg_mul, Matrix.mul_assoc]
          _ = U * P * Vᵀ := by rw [svd_cauchy_forward_cancel hσ_pos hσ_dist P]
          _ = (U * Uᵀ) * dA * (V * Vᵀ) := by dsimp [P]; simp only [Matrix.mul_assoc]
      have hrearr : U * ΩU * Matrix.diagonal σ * Vᵀ + (1 - U * Uᵀ) * dA * (V * Vᵀ) +
          U * ((1 : Matrix (Fin r) (Fin r) ℝ) ⊙ P) * Vᵀ +
          (-(U * (Matrix.diagonal σ * ΩV) * Vᵀ) + (U * Uᵀ) * dA * (1 - V * Vᵀ)) =
          (U * ΩU * Matrix.diagonal σ * Vᵀ + U * ((1 : Matrix (Fin r) (Fin r) ℝ) ⊙ P) * Vᵀ +
            -(U * (Matrix.diagonal σ * ΩV) * Vᵀ)) +
            (1 - U * Uᵀ) * dA * (V * Vᵀ) + (U * Uᵀ) * dA * (1 - V * Vᵀ) := by abel
      rw [hrearr, hcore]
      have hident : dA - (1 - U * Uᵀ) * dA * (1 - V * Vᵀ) =
          (U * Uᵀ) * dA * (V * Vᵀ) + (1 - U * Uᵀ) * dA * (V * Vᵀ) +
            (U * Uᵀ) * dA * (1 - V * Vᵀ) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
      rw [← hident, hcompl, sub_zero]
    · rw [← Matrix.transpose_transpose (dU₀ᵀ * U),
        Matrix.transpose_mul, Matrix.transpose_transpose, hUtdU₀, hΩU_skew, add_neg_cancel]
    · rw [← Matrix.transpose_transpose (dV₀ᵀ * V),
        Matrix.transpose_mul, Matrix.transpose_transpose, hVtdV₀, hΩV_skew, add_neg_cancel]
  · rintro ⟨dU, ds, dV⟩ ⟨hdA, hdU, hdV⟩
    obtain ⟨hds_eq, hdU_eq, hdV_eq⟩ :=
      svdForwardPerturbation_eq hU hV hσ_pos hσ_dist hdA hdU hdV
    have hds_fun : ds = ds₀ := funext fun i ↦ by
      simpa [ds₀] using congr_fun (congr_fun hds_eq i) i
    exact Prod.ext hdU_eq (Prod.ext hds_fun hdV_eq)

/-- Townsend reverse-mode left-singular-vector adjoint operator `∇_A U(δU)`. -/
def svdFactorGradU (U : Matrix (Fin n₁) (Fin r) ℝ) (σ : Fin r → ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (δU : Matrix (Fin n₁) (Fin r) ℝ) :
    Matrix (Fin n₁) (Fin n₂) ℝ :=
  (U * (svdCauchyMatrix σ ⊙ (Uᵀ * δU - δUᵀ * U)) * Matrix.diagonal σ +
    (1 - U * Uᵀ) * δU * Matrix.diagonal (fun i ↦ (σ i)⁻¹)) * Vᵀ

theorem svdFactorGradU_def (U : Matrix (Fin n₁) (Fin r) ℝ) (σ : Fin r → ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (δU : Matrix (Fin n₁) (Fin r) ℝ) :
    svdFactorGradU U σ V δU =
      (U * (svdCauchyMatrix σ ⊙ (Uᵀ * δU - δUᵀ * U)) * Matrix.diagonal σ +
        (1 - U * Uᵀ) * δU * Matrix.diagonal (fun i ↦ (σ i)⁻¹)) * Vᵀ := rfl

/-- Townsend reverse-mode singular-value adjoint operator `∇_A Σ(δS)`. -/
def svdFactorGradSigma (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (δS : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin n₁) (Fin n₂) ℝ :=
  U * ((1 : Matrix (Fin r) (Fin r) ℝ) ⊙ δS) * Vᵀ

theorem svdFactorGradSigma_def (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (δS : Matrix (Fin r) (Fin r) ℝ) :
    svdFactorGradSigma U V δS = U * ((1 : Matrix (Fin r) (Fin r) ℝ) ⊙ δS) * Vᵀ := rfl

/-- Repaired Townsend reverse-mode right-singular-vector adjoint operator `∇_A V(δV)` with `δVᵀ`
in the orthogonal-complement term `Σ⁻¹ * δVᵀ * (1 - V * Vᵀ)`. -/
def svdFactorGradV (U : Matrix (Fin n₁) (Fin r) ℝ) (σ : Fin r → ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (δV : Matrix (Fin n₂) (Fin r) ℝ) :
    Matrix (Fin n₁) (Fin n₂) ℝ :=
  U * (Matrix.diagonal σ * (svdCauchyMatrix σ ⊙ (Vᵀ * δV - δVᵀ * V)) * Vᵀ +
    Matrix.diagonal (fun i ↦ (σ i)⁻¹) * δVᵀ * (1 - V * Vᵀ))

theorem svdFactorGradV_def (U : Matrix (Fin n₁) (Fin r) ℝ) (σ : Fin r → ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (δV : Matrix (Fin n₂) (Fin r) ℝ) :
    svdFactorGradV U σ V δV =
      U * (Matrix.diagonal σ * (svdCauchyMatrix σ ⊙ (Vᵀ * δV - δVᵀ * V)) * Vᵀ +
        Matrix.diagonal (fun i ↦ (σ i)⁻¹) * δVᵀ * (1 - V * Vᵀ)) := rfl

/-- **Frobenius adjoint identity for `svdFactorGradU`**:
`⟪dU, δU⟫_ℝ = ⟪dA, svdFactorGradU U σ V δU⟫_ℝ` for every linearized SVD perturbation. -/
theorem inner_svdFactorGradU
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ_pos : ∀ i, 0 < σ i) (hσ_dist : Pairwise fun i j ↦ σ i ≠ σ j)
    {dA : Matrix (Fin n₁) (Fin n₂) ℝ} {dU : Matrix (Fin n₁) (Fin r) ℝ}
    {ds : Fin r → ℝ} {dV : Matrix (Fin n₂) (Fin r) ℝ}
    (hdA : dA = dU * Matrix.diagonal σ * Vᵀ + U * Matrix.diagonal ds * Vᵀ +
      U * Matrix.diagonal σ * dVᵀ)
    (hdU : Uᵀ * dU + dUᵀ * U = 0) (hdV : Vᵀ * dV + dVᵀ * V = 0)
    (δU : Matrix (Fin n₁) (Fin r) ℝ) :
    ⟪dU, δU⟫_ℝ = ⟪dA, svdFactorGradU U σ V δU⟫_ℝ := by
  obtain ⟨_, rfl, _⟩ := svdForwardPerturbation_eq hU hV hσ_pos hσ_dist hdA hdU hdV
  set P := Uᵀ * dA * V
  let M_U := svdCauchyMatrix σ ⊙ (Uᵀ * δU)
  have hMU_tr : M_Uᵀ = -(svdCauchyMatrix σ ⊙ (δUᵀ * U)) := by
    ext i j; have hF := congr_fun (congr_fun (svdCauchyMatrix_transpose σ) i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hF
    simp only [M_U, Matrix.transpose_apply, Matrix.neg_apply, Matrix.hadamard_apply,
      Matrix.mul_apply, hF, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hMU_sum : M_U + M_Uᵀ = svdCauchyMatrix σ ⊙ (Uᵀ * δU - δUᵀ * U) := by
    rw [hMU_tr]
    ext i j
    simp only [M_U, Matrix.add_apply, Matrix.neg_apply, Matrix.hadamard_apply, Matrix.sub_apply]
    ring
  rw [inner_add_left]
  have ht1 : ⟪U * (svdCauchyMatrix σ ⊙ (P * Matrix.diagonal σ + Matrix.diagonal σ * Pᵀ)), δU⟫_ℝ =
      ⟪dA, U * (svdCauchyMatrix σ ⊙ (Uᵀ * δU - δUᵀ * U)) * Matrix.diagonal σ * Vᵀ⟫_ℝ := by
    rw [real_matrix_inner_mul_left, real_matrix_inner_hadamard, inner_add_left,
      real_matrix_inner_mul_right P, Matrix.diagonal_transpose,
      real_matrix_inner_mul_left (Matrix.diagonal σ) Pᵀ, Matrix.diagonal_transpose,
      real_matrix_inner_transpose P, Matrix.transpose_mul, Matrix.diagonal_transpose,
      ← inner_add_right, ← Matrix.add_mul, hMU_sum]
    dsimp [P]
    rw [real_matrix_inner_mul_right (Uᵀ * dA) V, real_matrix_inner_mul_left Uᵀ dA]
    simp only [Matrix.transpose_transpose, Matrix.mul_assoc]
  have ht2 : ⟪(1 - U * Uᵀ) * dA * V * Matrix.diagonal (fun i ↦ (σ i)⁻¹), δU⟫_ℝ =
      ⟪dA, (1 - U * Uᵀ) * δU * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Vᵀ⟫_ℝ := by
    rw [real_matrix_inner_mul_right _ (Matrix.diagonal _), Matrix.diagonal_transpose,
      real_matrix_inner_mul_right _ V, real_matrix_inner_mul_left (1 - U * Uᵀ) dA]
    have hsym : (1 - U * Uᵀ)ᵀ = 1 - U * Uᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    rw [hsym]; simp only [Matrix.mul_assoc]
  rw [ht1, ht2, ← inner_add_right, svdFactorGradU_def, Matrix.add_mul]

/-- **Frobenius adjoint identity for `svdFactorGradSigma`**:
`⟪Matrix.diagonal ds, δS⟫_ℝ = ⟪dA, svdFactorGradSigma U V δS⟫_ℝ`. -/
theorem inner_svdFactorGradSigma
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ_pos : ∀ i, 0 < σ i) (hσ_dist : Pairwise fun i j ↦ σ i ≠ σ j)
    {dA : Matrix (Fin n₁) (Fin n₂) ℝ} {dU : Matrix (Fin n₁) (Fin r) ℝ}
    {ds : Fin r → ℝ} {dV : Matrix (Fin n₂) (Fin r) ℝ}
    (hdA : dA = dU * Matrix.diagonal σ * Vᵀ + U * Matrix.diagonal ds * Vᵀ +
      U * Matrix.diagonal σ * dVᵀ)
    (hdU : Uᵀ * dU + dUᵀ * U = 0) (hdV : Vᵀ * dV + dVᵀ * V = 0)
    (δS : Matrix (Fin r) (Fin r) ℝ) :
    ⟪Matrix.diagonal ds, δS⟫_ℝ = ⟪dA, svdFactorGradSigma U V δS⟫_ℝ := by
  obtain ⟨hds_eq, _, _⟩ := svdForwardPerturbation_eq hU hV hσ_pos hσ_dist hdA hdU hdV
  rw [hds_eq, real_matrix_inner_hadamard, real_matrix_inner_mul_right (Uᵀ * dA) V,
    real_matrix_inner_mul_left Uᵀ dA, svdFactorGradSigma_def]
  simp only [Matrix.transpose_transpose, Matrix.mul_assoc]

/-- **Frobenius adjoint identity for `svdFactorGradV`**:
`⟪dV, δV⟫_ℝ = ⟪dA, svdFactorGradV U σ V δV⟫_ℝ`. -/
theorem inner_svdFactorGradV
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ_pos : ∀ i, 0 < σ i) (hσ_dist : Pairwise fun i j ↦ σ i ≠ σ j)
    {dA : Matrix (Fin n₁) (Fin n₂) ℝ} {dU : Matrix (Fin n₁) (Fin r) ℝ}
    {ds : Fin r → ℝ} {dV : Matrix (Fin n₂) (Fin r) ℝ}
    (hdA : dA = dU * Matrix.diagonal σ * Vᵀ + U * Matrix.diagonal ds * Vᵀ +
      U * Matrix.diagonal σ * dVᵀ)
    (hdU : Uᵀ * dU + dUᵀ * U = 0) (hdV : Vᵀ * dV + dVᵀ * V = 0)
    (δV : Matrix (Fin n₂) (Fin r) ℝ) :
    ⟪dV, δV⟫_ℝ = ⟪dA, svdFactorGradV U σ V δV⟫_ℝ := by
  obtain ⟨_, _, rfl⟩ := svdForwardPerturbation_eq hU hV hσ_pos hσ_dist hdA hdU hdV
  set P := Uᵀ * dA * V
  let M_V := svdCauchyMatrix σ ⊙ (Vᵀ * δV)
  have hMV_tr : M_Vᵀ = -(svdCauchyMatrix σ ⊙ (δVᵀ * V)) := by
    ext i j; have hF := congr_fun (congr_fun (svdCauchyMatrix_transpose σ) i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hF
    simp only [M_V, Matrix.transpose_apply, Matrix.neg_apply, Matrix.hadamard_apply,
      Matrix.mul_apply, hF, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hMV_sum : M_V + M_Vᵀ = svdCauchyMatrix σ ⊙ (Vᵀ * δV - δVᵀ * V) := by
    rw [hMV_tr]
    ext i j
    simp only [M_V, Matrix.add_apply, Matrix.neg_apply, Matrix.hadamard_apply, Matrix.sub_apply]
    ring
  rw [inner_add_left]
  have ht1 : ⟪V * (svdCauchyMatrix σ ⊙ (Matrix.diagonal σ * P + Pᵀ * Matrix.diagonal σ)), δV⟫_ℝ =
      ⟪dA, U * (Matrix.diagonal σ * (svdCauchyMatrix σ ⊙ (Vᵀ * δV - δVᵀ * V)) * Vᵀ)⟫_ℝ := by
    rw [real_matrix_inner_mul_left, real_matrix_inner_hadamard, inner_add_left,
      real_matrix_inner_mul_left (Matrix.diagonal σ) P, Matrix.diagonal_transpose,
      real_matrix_inner_mul_right Pᵀ (Matrix.diagonal σ), Matrix.diagonal_transpose,
      real_matrix_inner_transpose P, Matrix.transpose_mul, Matrix.diagonal_transpose,
      ← inner_add_right, ← Matrix.mul_add, hMV_sum]
    dsimp [P]
    rw [real_matrix_inner_mul_right (Uᵀ * dA) V, real_matrix_inner_mul_left Uᵀ dA]
    simp only [Matrix.transpose_transpose, Matrix.mul_assoc]
  have ht2 : ⟪(1 - V * Vᵀ) * dAᵀ * U * Matrix.diagonal (fun i ↦ (σ i)⁻¹), δV⟫_ℝ =
      ⟪dA, U * (Matrix.diagonal (fun i ↦ (σ i)⁻¹) * δVᵀ * (1 - V * Vᵀ))⟫_ℝ := by
    rw [real_matrix_inner_mul_right _ (Matrix.diagonal _), Matrix.diagonal_transpose,
      real_matrix_inner_mul_right _ U, real_matrix_inner_mul_left (1 - V * Vᵀ) dAᵀ,
      real_matrix_inner_transpose dA]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_assoc]
  rw [ht1, ht2, ← inner_add_right, svdFactorGradV_def, Matrix.mul_add]

/-- **Product reconstruction adjoint**: backpropagating `X = U * diag(σ) * Vᵀ` against any matrix
`δX : Matrix (Fin n₁) (Fin n₂) ℝ` recovers `δX - (1 - U * Uᵀ) * δX * (1 - V * Vᵀ)`. -/
theorem svdFactorGrad_reconstruct
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hσ_pos : ∀ i, 0 < σ i) (hσ_dist : Pairwise fun i j ↦ σ i ≠ σ j)
    (δX : Matrix (Fin n₁) (Fin n₂) ℝ) :
    svdFactorGradU U σ V (δX * V * Matrix.diagonal σ) +
      svdFactorGradSigma U V (Uᵀ * δX * V) +
      svdFactorGradV U σ V (δXᵀ * U * Matrix.diagonal σ) =
      δX - (1 - U * Uᵀ) * δX * (1 - V * Vᵀ) := by
  set Q := Uᵀ * δX * V
  have hU_sub : Uᵀ * (δX * V * Matrix.diagonal σ) - (δX * V * Matrix.diagonal σ)ᵀ * U =
      Q * Matrix.diagonal σ - Matrix.diagonal σ * Qᵀ := by
    dsimp [Q]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hV_sub : Vᵀ * (δXᵀ * U * Matrix.diagonal σ) - (δXᵀ * U * Matrix.diagonal σ)ᵀ * V =
      Qᵀ * Matrix.diagonal σ - Matrix.diagonal σ * Q := by
    dsimp [Q]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hcU : (1 - U * Uᵀ) * (δX * V * Matrix.diagonal σ) *
      Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Vᵀ = (1 - U * Uᵀ) * δX * (V * Vᵀ) := by
    simp only [Matrix.mul_assoc, diagonal_mul_diagonal_inv hσ_pos, Matrix.mul_one]
  have hcV : U * (Matrix.diagonal (fun i ↦ (σ i)⁻¹) *
      (δXᵀ * U * Matrix.diagonal σ)ᵀ * (1 - V * Vᵀ)) = (U * Uᵀ) * δX * (1 - V * Vᵀ) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
    have hdiag : Matrix.diagonal (fun i ↦ (σ i)⁻¹) * (Matrix.diagonal σ * (Uᵀ * δX)) = Uᵀ * δX := by
      rw [← Matrix.mul_assoc, diagonal_inv_mul_diagonal hσ_pos, Matrix.one_mul]
    rw [hdiag]
    simp only [Matrix.mul_assoc]
  rw [svdFactorGradU_def, svdFactorGradSigma_def, svdFactorGradV_def, Matrix.add_mul,
    Matrix.mul_add, hU_sub, hV_sub, hcU, hcV]
  have hcore : U * (svdCauchyMatrix σ ⊙ (Q * Matrix.diagonal σ - Matrix.diagonal σ * Qᵀ)) *
        Matrix.diagonal σ * Vᵀ +
      U * ((1 : Matrix (Fin r) (Fin r) ℝ) ⊙ Q) * Vᵀ +
      U * (Matrix.diagonal σ *
        (svdCauchyMatrix σ ⊙ (Qᵀ * Matrix.diagonal σ - Matrix.diagonal σ * Q)) * Vᵀ) =
      (U * Uᵀ) * δX * (V * Vᵀ) := by
    calc _ = U * ((svdCauchyMatrix σ ⊙ (Q * Matrix.diagonal σ - Matrix.diagonal σ * Qᵀ)) *
                Matrix.diagonal σ + (1 : Matrix (Fin r) (Fin r) ℝ) ⊙ Q +
              Matrix.diagonal σ *
                (svdCauchyMatrix σ ⊙ (Qᵀ * Matrix.diagonal σ - Matrix.diagonal σ * Q))) * Vᵀ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = U * Q * Vᵀ := by rw [svd_cauchy_core_cancel hσ_pos hσ_dist Q]
      _ = (U * Uᵀ) * δX * (V * Vᵀ) := by dsimp [Q]; simp only [Matrix.mul_assoc]
  have hrearr : U * (svdCauchyMatrix σ ⊙ (Q * Matrix.diagonal σ - Matrix.diagonal σ * Qᵀ)) *
        Matrix.diagonal σ * Vᵀ + (1 - U * Uᵀ) * δX * (V * Vᵀ) +
      U * ((1 : Matrix (Fin r) (Fin r) ℝ) ⊙ Q) * Vᵀ +
      (U * (Matrix.diagonal σ *
          (svdCauchyMatrix σ ⊙ (Qᵀ * Matrix.diagonal σ - Matrix.diagonal σ * Q)) * Vᵀ) +
        (U * Uᵀ) * δX * (1 - V * Vᵀ)) =
      (U * (svdCauchyMatrix σ ⊙ (Q * Matrix.diagonal σ - Matrix.diagonal σ * Qᵀ)) *
          Matrix.diagonal σ * Vᵀ +
        U * ((1 : Matrix (Fin r) (Fin r) ℝ) ⊙ Q) * Vᵀ +
        U * (Matrix.diagonal σ *
          (svdCauchyMatrix σ ⊙ (Qᵀ * Matrix.diagonal σ - Matrix.diagonal σ * Q)) * Vᵀ)) +
      (1 - U * Uᵀ) * δX * (V * Vᵀ) + (U * Uᵀ) * δX * (1 - V * Vᵀ) := by abel
  rw [hrearr, hcore]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  abel

/-- On an economic SVD (`r = min n₁ n₂`), `svdFactorGrad_reconstruct` recovers `δX` identically. -/
theorem svdFactorGrad_reconstruct_of_min
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hr : r = min n₁ n₂)
    (hσ_pos : ∀ i, 0 < σ i) (hσ_dist : Pairwise fun i j ↦ σ i ≠ σ j)
    (δX : Matrix (Fin n₁) (Fin n₂) ℝ) :
    svdFactorGradU U σ V (δX * V * Matrix.diagonal σ) +
      svdFactorGradSigma U V (Uᵀ * δX * V) +
      svdFactorGradV U σ V (δXᵀ * U * Matrix.diagonal σ) = δX := by
  rw [svdFactorGrad_reconstruct hσ_pos hσ_dist δX,
    complProj_mul_complProj_eq_zero_of_min hU hV hr δX, sub_zero]

/-- When `Uᵀ * δX = 0` and `δX * V = 0` (such as an Eckart–Young truncated-SVD residual),
backpropagation of `X = U * diag(σ) * Vᵀ` through `(U, σ, V)` vanishes identically. -/
theorem svdFactorGrad_reconstruct_eq_zero_of_orth
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hσ_pos : ∀ i, 0 < σ i) (hσ_dist : Pairwise fun i j ↦ σ i ≠ σ j)
    {δX : Matrix (Fin n₁) (Fin n₂) ℝ} (hUδX : Uᵀ * δX = 0) (hδXV : δX * V = 0) :
    svdFactorGradU U σ V (δX * V * Matrix.diagonal σ) +
      svdFactorGradSigma U V (Uᵀ * δX * V) +
      svdFactorGradV U σ V (δXᵀ * U * Matrix.diagonal σ) = 0 := by
  rw [svdFactorGrad_reconstruct hσ_pos hσ_dist δX]
  have hcompl : (1 - U * Uᵀ) * δX * (1 - V * Vᵀ) = δX := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc U Uᵀ δX, hUδX, Matrix.mul_zero, sub_zero,
      Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc δX V Vᵀ, hδXV, Matrix.zero_mul, sub_zero]
  rw [hcompl, sub_self]

end SVDCore

/-- **Smooth `Fin 1 × Fin 2` economic-SVD witness (`r = min 1 2 = 1`)**: for
`A(ε) = [2, 2 ε]`, `D(ε)` is an ordered thin SVD of `A(ε)` for every `ε : ℝ`, `V(ε)` and `A(ε)`
are Fréchet differentiable at `0` with `⟪dV, δV⟫_ℝ = 1 = ⟪dA, svdFactorGradV U (σ 0) (V 0) δV⟫_ℝ`,
while the skew-core term alone evaluates to `0` (`0 ≠ 1`). -/
theorem svdFactorGradV_curve_fin1_fin2 :
    let A : ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun ε ↦
      Matrix.of fun _ j ↦ if j = 0 then 2 else 2 * ε
    let U : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let σ : ℝ → Fin 1 → ℝ := fun ε _ ↦ 2 * Real.sqrt (1 + ε ^ 2)
    let V : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun ε ↦
      Matrix.of fun j _ ↦ if j = 0 then 1 / Real.sqrt (1 + ε ^ 2) else ε / Real.sqrt (1 + ε ^ 2)
    let dA : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 0 else 2
    let dV : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then 0 else 1
    let δV : Matrix (Fin 2) (Fin 1) ℝ := dV
    (∀ ε : ℝ, (Matrix.CompactSVD.mk U (σ ε) (V ε)).IsOrderedThinSVD (A ε)) ∧
      0 < σ 0 0 ∧
      HasFDerivAt A (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dA) 0 ∧
      HasFDerivAt V (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dV) 0 ∧
      ⟪dV, δV⟫_ℝ = 1 ∧
      ⟪dA, svdFactorGradV U (σ 0) (V 0) δV⟫_ℝ = 1 ∧
      ⟪dA, U * (Matrix.diagonal (σ 0) *
          (svdCauchyMatrix (σ 0) ⊙ ((V 0)ᵀ * δV - δVᵀ * V 0)) * (V 0)ᵀ)⟫_ℝ = 0 := by
  intro A U σ V dA dV δV
  have h1pos : ∀ ε : ℝ, 0 < 1 + ε ^ 2 := fun ε ↦ by positivity
  have hsqrt_pos : ∀ ε : ℝ, 0 < Real.sqrt (1 + ε ^ 2) := fun ε ↦ Real.sqrt_pos.mpr (h1pos ε)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε
    rw [Matrix.CompactSVD.isOrderedThinSVD_iff, Matrix.CompactSVD.isCompactSVD_iff]
    refine ⟨⟨?_, ?_, fun _ ↦ by positivity, ?_⟩, fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩
    · ext i j; fin_cases i; fin_cases j; simp [U, Matrix.mul_apply]
    · ext i j; fin_cases i; fin_cases j
      simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.one_apply_eq]
      have hsq : Real.sqrt (1 + ε ^ 2) ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (h1pos ε).le
      have hne : Real.sqrt (1 + ε ^ 2) ≠ 0 := (hsqrt_pos ε).ne'
      field_simp [hne]; linarith
    · ext i j; fin_cases i; fin_cases j
      · have hne : Real.sqrt (1 + ε ^ 2) ≠ 0 := (hsqrt_pos ε).ne'
        change A ε 0 0 = ((Matrix.CompactSVD.mk U (σ ε) (V ε)).eval) 0 0
        simp only [A, U, σ, V, Matrix.CompactSVD.eval_def, Matrix.mul_apply,
          Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one,
          Fin.isValue, ↓reduceIte, one_mul]
        field_simp [hne]
      · have hne : Real.sqrt (1 + ε ^ 2) ≠ 0 := (hsqrt_pos ε).ne'
        change A ε 0 1 = ((Matrix.CompactSVD.mk U (σ ε) (V ε)).eval) 0 1
        simp only [A, U, σ, V, Matrix.CompactSVD.eval_def, Matrix.mul_apply,
          Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one,
          Fin.isValue, Fin.one_eq_zero_iff, ↓reduceIte, one_mul]
        norm_num
        field_simp [hne]
  · simp [σ]
  · let A₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 2 else 0
    let LA : ℝ →L[ℝ] Matrix (Fin 1) (Fin 2) ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dA
    have hA_eq : A = fun ε ↦ A₀ + LA ε := by
      ext ε i j; fin_cases i; fin_cases j <;> simp [A, A₀, LA, dA, mul_comm]
    rw [hA_eq]
    exact ((hasFDerivAt_const A₀ (0 : ℝ)).add LA.hasFDerivAt).congr_fderiv (zero_add LA)
  · let V₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then 1 else 0
    let L₀ : ℝ →L[ℝ] Matrix (Fin 2) (Fin 1) ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) V₀
    let L₁ : ℝ →L[ℝ] Matrix (Fin 2) (Fin 1) ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dV
    have hV_eq : V = fun ε ↦ L₀ (1 / Real.sqrt (1 + ε ^ 2)) + L₁ (ε / Real.sqrt (1 + ε ^ 2)) := by
      ext ε j i; fin_cases i; fin_cases j <;> simp [V, V₀, dV, L₀, L₁]
    have hpoly : HasDerivAt (fun ε : ℝ ↦ 1 + ε ^ 2) 0 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv (by norm_num)
    have hsqrt : HasDerivAt (fun ε : ℝ ↦ Real.sqrt (1 + ε ^ 2)) 0 0 :=
      (hpoly.sqrt (by norm_num : (1 : ℝ) + 0 ^ 2 ≠ 0)).congr_deriv (by norm_num)
    have hv0 : HasDerivAt (fun ε : ℝ ↦ 1 / Real.sqrt (1 + ε ^ 2)) 0 0 := by
      have hi : HasDerivAt (fun ε : ℝ ↦ (Real.sqrt (1 + ε ^ 2))⁻¹) 0 0 :=
        (hsqrt.inv (by norm_num : Real.sqrt (1 + (0 : ℝ) ^ 2) ≠ 0)).congr_deriv (by simp)
      simpa only [one_div] using hi
    have hv1 : HasDerivAt (fun ε : ℝ ↦ ε / Real.sqrt (1 + ε ^ 2)) 1 0 :=
      ((hasDerivAt_id (0 : ℝ)).div hsqrt
        (by norm_num : Real.sqrt (1 + (0 : ℝ) ^ 2) ≠ 0)).congr_deriv (by norm_num)
    rw [hV_eq]
    refine ((L₀.hasFDerivAt.comp (0 : ℝ) hv0.hasFDerivAt).add
      (L₁.hasFDerivAt.comp (0 : ℝ) hv1.hasFDerivAt)).congr_fderiv ?_
    erw [ContinuousLinearMap.toSpanSingleton_zero, ContinuousLinearMap.comp_zero, zero_add]
    exact ContinuousLinearMap.ext fun x ↦ by
      erw [ContinuousLinearMap.comp_apply]
      simp [L₁, ContinuousLinearMap.smulRight_apply]
  · rw [Matrix.frobenius_real_inner_eq_sum_mul]; simp [dV, δV, Fin.sum_univ_two]
  · rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp [dA, U, σ, V, δV, dV, svdFactorGradV_def, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.one_apply, Fin.sum_univ_two]
  · rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp [dA, U, σ, V, δV, dV, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Rank-padded `Fin 2 × Fin 2` counterexample to the untransposed normal-complement SVD
adjoint**: on the rank-1 perturbation `A_pad(ε)` with entry `(0, 0)` equal to `2` and entry
`(0, 1)` equal to `2 ε`, the untransposed matrix expression
`U * (S_mat * (F ⊙ (Vᵀ * δV - δVᵀ * V)) * Vᵀ + S_inv * δV * (1 - V * Vᵀ))` vanishes at
`δV = E_{1,0}` (giving inner product `0`), whereas `⟪dV, δV⟫_ℝ = 1` and the transposed expression
gives `1`. -/
theorem svdFactorGradV_untransposed_padded_counterexample :
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let S_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
    let S_inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 0]
    let F : Matrix (Fin 2) (Fin 2) ℝ := svdCauchyMatrix ![2, 0]
    let dA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 0
    let dV : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let δV : Matrix (Fin 2) (Fin 2) ℝ := dV
    let gradV_untransposed :=
      U * (S_mat * (F ⊙ (Vᵀ * δV - δVᵀ * V)) * Vᵀ + S_inv * δV * (1 - V * Vᵀ))
    let gradV_transposed :=
      U * (S_mat * (F ⊙ (Vᵀ * δV - δVᵀ * V)) * Vᵀ + S_inv * δVᵀ * (1 - V * Vᵀ))
    gradV_untransposed = 0 ∧
      ⟪dA, gradV_untransposed⟫_ℝ = 0 ∧
      ⟪dV, δV⟫_ℝ = 1 ∧
      ⟪dA, gradV_transposed⟫_ℝ = 1 := by
  intro U V S_mat S_inv F dA dV δV gradV_untransposed gradV_transposed
  have huntr : gradV_untransposed = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gradV_untransposed, U, V, S_mat, S_inv, F, δV, dV, Matrix.mul_apply,
        Fin.sum_univ_two]
  refine ⟨huntr, by rw [huntr, inner_zero_right], ?_, ?_⟩
  · rw [Matrix.frobenius_real_inner_eq_sum_mul]; simp [dV, δV, Fin.sum_univ_two]
  · rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp [gradV_transposed, dA, U, V, S_mat, S_inv, F, δV, dV,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two]

end MatrixSVDAdjoints

end Papers.arxiv_2406_06942
