module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Newman, Katherine Keegan,
   "Optimal Matrix-Mimetic Tensor Algebras via Variable Projection", arXiv:2406.06942v2,
   https://arxiv.org/abs/2406.06942v2, DOI: https://doi.org/10.1137/24m1702635. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06942.PrototypeDerivatives
public import Papers.arxiv_2406_06942.PseudoinverseSmoothness
public import Papers.arxiv_2406_06942.ConvergenceExamples

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Bounded Euclidean Gradient, Ambient Smoothness, Hessian Bounds, and RGD Convergence

Formalizes Appendices H.1–H.3 (`\label{sec:boundedGradient}`, `\label{lem:boundedGradient}`,
`\label{sec:boundedHessianTechnicalDerivation}`) and Section 3.6 (`\label{sec:analysis}`,
Theorem 3.1 `\label{thm:lipschitzContinuity}`, Corollary 3.1 `\label{cor:convergence}`, and
Example 3.3 `\label{exam:nonconvergence}`) of Elizabeth Newman and Katherine Keegan, *Optimal
Matrix-Mimetic Tensor Algebras via Variable Projection* (`arXiv:2406.06942`), under standard Lean
axioms.

## Main declarations
* **Bounded Euclidean gradient (Appendix H.2, Lemma H.1, eqs. `(H.6)`–`(H.15)`)**:
  `norm_tLinRegResidual_le_sub`, `norm_tLinRegResidual_le`, `norm_starM_tLinRegSol_le`,
  `norm_tLinRegEuclideanGrad_le_terms`, `frontalSlice_mode3Prod_tLinRegSol_eq_gram_pinv`,
  `norm_tLinRegSol_le`, `norm_tLinRegSol_le_gram`, `norm_tLinRegEuclideanGrad_le`,
  `norm_tLinRegEuclideanGrad_le_gram`, `exists_norm_tLinRegEuclideanGrad_le`,
  `boundedGradDisplayCounterexample_refutes_linear_C`.
* **Ambient `C^∞` smoothness & vectorized Hessian bounds (Appendices H.1 & H.3,
  eqs. `(H.2)`–`(H.3)` & `(H.16)`–`(H.23)`)**:
  `contDiffOn_starMPinvOrth`, `contDiffOn_tLinRegSolOrth`, `contDiffOn_tLinRegReducedObjOrth`,
  `differentiableAt_tLinRegSolOrth_of_mem_orthogonalGroup`,
  `hasGradientAt_tLinRegReducedObjOrth_of_bound`, `gradient_tLinRegReducedObjOrth_eq`,
  `tLinRegGradCore₁`, `tLinRegGradCore₂`, `tLinRegGradCore`, `frobEndVecMatrix`,
  `orthogonalRiemannianHessBilin_eq_vec_dotProduct`,
  `orthogonalRiemannianHessBilin_eq_tangent_kronecker`,
  `outlineHessianKronecker_sign_counterexample`,
  `exists_bound_euclideanHessian_tLinRegReducedObjOrth`,
  `exists_bound_riemannianHessian_tLinRegReducedObj`.
* **Lipschitz Riemannian gradient & `O(1 / ε²)` RGD convergence (Section 3.6, Theorem 3.1 &
  Corollary 3.1)**:
  `exists_lipschitz_tLinRegRiemannianGrad`, `exists_fixedStep_convergence_tLinReg`,
  `exists_armijo_convergence_tLinReg`, and unconditional witnesses on `boundedPinvExampleTensor`
  and `(angleExampleTensorA, angleExampleTensorB)` (Example 3.3).

## Source correspondence
* `sections/S_07_01_outline.tex` (Appendix H.1),
  `S_07_02_bounded_gradient.tex` (Appendix H.2, Lemma H.1),
  `S_07_03_bounded_hessian_implication.tex` (Appendix H.3), and
  `Newman_OptimalTensorAlgebras_ArXiv.tex` (Section 3.6 `\label{sec:analysis}`).
* Equations `(H.13)`–`(H.15)` write linear `C` instead of `C²` for `‖(Â_iᵀ Â_i)^†‖_F` (refuted by
  `boundedGradDisplayCounterexample_refutes_linear_C`; repaired in `norm_tLinRegEuclideanGrad_le`
  and `norm_tLinRegEuclideanGrad_le_gram`). Equation `(H.18b)` and `S_07_01_outline.tex` lines 6 &
  14 omit `vecTransposePerm` (`vec_tLinRegGradCore₁_eq_one_kronecker_approx`,
  `orthogonalRiemannianHessBilin_eq_tangent_kronecker`,
  `outlineHessianKronecker_sign_counterexample`).
-/

public section

namespace Papers.arxiv_2406_06942

open TubalTensor TubalTensor.TubalArray Matrix
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace BigOperators Topology

private lemma mem_orth_det {n₃ : Type*} [Fintype n₃] [DecidableEq n₃] {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) : IsUnit M.det :=
  Matrix.isUnit_det_of_left_inverse ((Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM)

private lemma mat_inner_eq_trace {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) :
    ⟪X, Y⟫_ℝ = (Xᵀ * Y).trace := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul X Y

private lemma frob_norm_mul_left_orth {n₃ p : Type*} [Fintype n₃] [Fintype p] [DecidableEq n₃]
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (Z : Matrix n₃ p ℝ) :
    ‖M * Z‖ = ‖Z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, mat_inner_eq_trace,
    mat_inner_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc Zᵀ Mᵀ (M * Z),
    ← Matrix.mul_assoc Mᵀ M Z, (Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM, Matrix.one_mul]

private lemma norm_mode3Unfold_eq {m₁ m₂ m₃ : Type*} [Fintype m₁] [Fintype m₂] [Fintype m₃]
    (C : TubalArray m₁ m₂ m₃ ℝ) : ‖C.mode3Unfold‖ = ‖C‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, TubalArray.real_inner_eq_sum_mul]
  simp only [Fintype.sum_prod_type, mode3Unfold_apply]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)

private lemma norm_tubal_transpose_eq {m₁ m₂ m₃ : Type*} [Fintype m₁] [Fintype m₂] [Fintype m₃]
    (C : TubalArray m₁ m₂ m₃ ℝ) : ‖C.transpose‖ = ‖C‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    TubalArray.real_inner_eq_sum_mul, TubalArray.real_inner_eq_sum_mul]
  simpa only [TubalArray.transpose_apply] using Finset.sum_comm

/-! ### 1. Uniformly Bounded Euclidean Gradient (`\label{lem:boundedGradient}`, App. H.2) -/

section BoundedGradient
section GeneralIndex
variable {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p] [Fintype n₂] [Fintype n₃] [DecidableEq n₃]

/-- Residual optimality bound: `‖R(M)‖_F ≤ ‖A ⋆_M X - B‖_F` on `O_{n₃}`. -/
theorem norm_tLinRegResidual_le_sub (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (X : TubalArray p n₂ n₃ ℝ) :
    ‖tLinRegResidual A B M‖ ≤ ‖A.starM X M - B‖ := by
  rw [tLinRegResidual_def, tLinRegSol_def]; exact norm_starM_starMPinv_sub_le A B X hM

/-- Uniform residual bound: `‖tLinRegResidual A B M‖ ≤ ‖B‖` on `O_{n₃}`. -/
theorem norm_tLinRegResidual_le (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖tLinRegResidual A B M‖ ≤ ‖B‖ := by
  simpa only [starM_zero, zero_sub, norm_neg] using norm_tLinRegResidual_le_sub A B hM 0

/-- Uniform approximation bound: `‖A ⋆_M X_reg(M)‖_F ≤ 2 * ‖B‖_F` on `O_{n₃}`. -/
theorem norm_starM_tLinRegSol_le (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖A.starM (tLinRegSol A B M) M‖ ≤ 2 * ‖B‖ := by
  have hsplit : A.starM (tLinRegSol A B M) M = tLinRegResidual A B M + B := by
    rw [tLinRegResidual_def, sub_add_cancel]
  rw [hsplit]; linarith [norm_add_le (tLinRegResidual A B M) B, norm_tLinRegResidual_le A B hM]

/-- Structural Euclidean gradient norm inequality on `Matrix.orthogonalGroup n₃ ℝ`. -/
theorem norm_tLinRegEuclideanGrad_le_terms (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖tLinRegEuclideanGrad A B M‖ ≤ ‖A.starM (tLinRegSol A B M) M‖ * ‖tLinRegResidual A B M‖ +
      ‖tLinRegResidual A B M‖ * ‖tLinRegSol A B M‖ * ‖A‖ := by
  rw [tLinRegEuclideanGrad_def, frob_norm_mul_left_orth hM]
  set G₁ := (A.starM (tLinRegSol A B M) M).mode3Unfold * ((tLinRegResidual A B M).mode3Unfold)ᵀ
  set G₂ := ((tLinRegResidual A B M).starM (tLinRegSol A B M).transpose M).mode3Unfold *
    (A.mode3Unfold)ᵀ
  have h1 : ‖G₁‖ ≤ ‖A.starM (tLinRegSol A B M) M‖ * ‖tLinRegResidual A B M‖ := by
    simpa only [G₁, Matrix.frobenius_norm_transpose, norm_mode3Unfold_eq] using
      Matrix.frobenius_norm_mul (A.starM (tLinRegSol A B M) M).mode3Unfold
        ((tLinRegResidual A B M).mode3Unfold)ᵀ
  have h2 : ‖G₂‖ ≤ ‖tLinRegResidual A B M‖ * ‖tLinRegSol A B M‖ * ‖A‖ := by
    have hm := Matrix.frobenius_norm_mul
      ((tLinRegResidual A B M).starM (tLinRegSol A B M).transpose M).mode3Unfold (A.mode3Unfold)ᵀ
    rw [Matrix.frobenius_norm_transpose, norm_mode3Unfold_eq, norm_mode3Unfold_eq] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right
      ((TubalArray.norm_starM_le _ _ hM).trans_eq (by rw [norm_tubal_transpose_eq]))
      (norm_nonneg A))
  exact (norm_add_le G₁ G₂).trans (add_le_add h1 h2)

end GeneralIndex

/-- Transform-domain normal-equation slice representation of `tLinRegSol`. -/
theorem frontalSlice_mode3Prod_tLinRegSol_eq_gram_pinv {n₁ p : ℕ} {n₂ n₃ : Type*}
    [Fintype n₃] [DecidableEq n₃] (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ)
    (B : TubalArray (Fin n₁) n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    (l : n₃) : ((tLinRegSol A B M).mode3Prod M).frontalSlice l =
      (((A.mode3Prod M).frontalSlice l)ᵀ * (A.mode3Prod M).frontalSlice l).pinv *
        ((A.mode3Prod M).frontalSlice l)ᵀ * (B.mode3Prod M).frontalSlice l := by
  have hdet := mem_orth_det hM
  rw [tLinRegSol_def, ← starMPinv_transpose_starM_self_starM_transpose A hdet,
    frontalSlice_mode3Prod_starM _ _ hdet, frontalSlice_mode3Prod_starM _ _ hdet,
    frontalSlice_mode3Prod_starMPinv _ hdet, frontalSlice_mode3Prod_starM _ _ hdet,
    ← transpose_mode3Prod, frontalSlice_transpose]

section FinDimensions
variable {n₁ p : ℕ} {n₂ n₃ : Type*} [Fintype n₂] [Fintype n₃] [DecidableEq n₃]

/-- Slicewise normal-equation Frobenius bound for `tLinRegSol`. -/
theorem norm_frontalSlice_mode3Prod_tLinRegSol_le_gram_pinv (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ)
    (B : TubalArray (Fin n₁) n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    (l : n₃) : ‖((tLinRegSol A B M).mode3Prod M).frontalSlice l‖ ≤
      ‖(((A.mode3Prod M).frontalSlice l)ᵀ * (A.mode3Prod M).frontalSlice l).pinv‖ *
        ‖(A.mode3Prod M).frontalSlice l‖ * ‖(B.mode3Prod M).frontalSlice l‖ := by
  rw [frontalSlice_mode3Prod_tLinRegSol_eq_gram_pinv A B hM l]
  exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
    ((Matrix.frobenius_norm_mul _ _).trans_eq (by rw [Matrix.frobenius_norm_transpose]))
    (norm_nonneg _))

/-- Sharp operator-norm solution bound: `‖tLinRegSol A B M‖ ≤ C * ‖B‖` on `O_{n₃}`. -/
theorem norm_tLinRegSol_le (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ) (B : TubalArray (Fin n₁) n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} {C : ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    (hbound : (A.starMPinv M).starMOpNorm M ≤ C) : ‖tLinRegSol A B M‖ ≤ C * ‖B‖ := by
  rw [tLinRegSol_def]; exact norm_starMPinv_starM_le_of_starMOpNorm_starMPinv_le B hM hbound

/-- Normal-equation Frobenius solution bound (quadratic in `C`). -/
theorem norm_tLinRegSol_le_gram (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ)
    (B : TubalArray (Fin n₁) n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ} {C : ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hbound : (A.starMPinv M).starMOpNorm M ≤ C) :
    ‖tLinRegSol A B M‖ ≤ C ^ 2 * Real.sqrt ((Fintype.card n₃ * min n₁ p : ℕ) : ℝ) * ‖A‖ * ‖B‖ := by
  rw [tLinRegSol_def, ← starMPinv_transpose_starM_self_starM_transpose A (mem_orth_det hM)]
  have h1 := TubalArray.norm_starM_le (((A.transpose.starM A M).starMPinv M).starM A.transpose M)
    B hM
  have h2 := TubalArray.norm_starM_le ((A.transpose.starM A M).starMPinv M) A.transpose hM
  have h3 := norm_starMPinv_transpose_starM_self_le_of_starMOpNorm_starMPinv_le hM hbound
  rw [norm_tubal_transpose_eq] at h2
  calc ‖(((A.transpose.starM A M).starMPinv M).starM A.transpose M).starM B M‖
      ≤ (‖(A.transpose.starM A M).starMPinv M‖ * ‖A‖) * ‖B‖ :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg B))
    _ ≤ ((Real.sqrt ((Fintype.card n₃ * min n₁ p : ℕ) : ℝ) * C ^ 2) * ‖A‖) * ‖B‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (norm_nonneg A)) (norm_nonneg B)
    _ = C ^ 2 * Real.sqrt ((Fintype.card n₃ * min n₁ p : ℕ) : ℝ) * ‖A‖ * ‖B‖ := by ring

private lemma norm_tLinRegEuclideanGrad_le_of_sol_bound (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ)
    (B : TubalArray (Fin n₁) n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ} {S : ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hX : ‖tLinRegSol A B M‖ ≤ S * ‖B‖) :
    ‖tLinRegEuclideanGrad A B M‖ ≤ 2 * ‖B‖ ^ 2 + S * ‖B‖ ^ 2 * ‖A‖ := by
  have hR := norm_tLinRegResidual_le A B hM
  have ht1 : ‖A.starM (tLinRegSol A B M) M‖ * ‖tLinRegResidual A B M‖ ≤ 2 * ‖B‖ ^ 2 :=
    (mul_le_mul (norm_starM_tLinRegSol_le A B hM) hR (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  have ht2 : ‖tLinRegResidual A B M‖ * ‖tLinRegSol A B M‖ * ‖A‖ ≤ S * ‖B‖ ^ 2 * ‖A‖ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul hR hX (norm_nonneg _) (norm_nonneg B))
      (norm_nonneg A)).trans_eq (by ring)
  exact (norm_tLinRegEuclideanGrad_le_terms A B hM).trans (add_le_add ht1 ht2)

/-- Scale-invariant quantitative Euclidean gradient bound via `‖X_reg(M)‖ ≤ C * ‖B‖`. -/
theorem norm_tLinRegEuclideanGrad_le (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ)
    (B : TubalArray (Fin n₁) n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ} {C : ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hbound : (A.starMPinv M).starMOpNorm M ≤ C) :
    ‖tLinRegEuclideanGrad A B M‖ ≤ 2 * ‖B‖ ^ 2 + C * ‖B‖ ^ 2 * ‖A‖ :=
  norm_tLinRegEuclideanGrad_le_of_sol_bound A B hM (norm_tLinRegSol_le A B hM hbound)

/-- Normal-equation Euclidean gradient bound (quadratic in `C`). -/
theorem norm_tLinRegEuclideanGrad_le_gram (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ)
    (B : TubalArray (Fin n₁) n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ} {C : ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hbound : (A.starMPinv M).starMOpNorm M ≤ C) :
    ‖tLinRegEuclideanGrad A B M‖ ≤ 2 * ‖B‖ ^ 2 +
      C ^ 2 * Real.sqrt ((Fintype.card n₃ * min n₁ p : ℕ) : ℝ) * ‖B‖ ^ 2 * ‖A‖ ^ 2 := by
  simpa only [mul_assoc, sq] using (norm_tLinRegEuclideanGrad_le_of_sol_bound A B hM
    (norm_tLinRegSol_le_gram A B hM hbound)).trans_eq (by ring)

/-- Under a uniform `⋆_M`-pseudoinverse operator-norm bound on `O_{n₃}`, `tLinRegEuclideanGrad A B`
is uniformly bounded independent of `M ∈ O_{n₃}`. -/
theorem exists_norm_tLinRegEuclideanGrad_le (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ)
    (B : TubalArray (Fin n₁) n₂ n₃ ℝ)
    (hC : ∃ C : ℝ, ∀ M ∈ Matrix.orthogonalGroup n₃ ℝ, (A.starMPinv M).starMOpNorm M ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M ∈ Matrix.orthogonalGroup n₃ ℝ, ‖tLinRegEuclideanGrad A B M‖ ≤ K := by
  obtain ⟨C, hC_bd⟩ := hC; have _ : 0 ≤ max C 0 := le_max_right C 0
  exact ⟨2 * ‖B‖ ^ 2 + max C 0 * ‖B‖ ^ 2 * ‖A‖, by positivity, fun M hM ↦
    norm_tLinRegEuclideanGrad_le A B hM ((hC_bd M hM).trans (le_max_left C 0))⟩

end FinDimensions

/-- Design tensor `A ∈ ℝ^{2 × 1 × 2}` (`A_{:,:,0} = [1/1000, 0]ᵀ`, `A_{:,:,1} = [0, 1/4]ᵀ`). -/
noncomputable def boundedGradDisplayCounterexampleA : TubalArray (Fin 2) (Fin 1) (Fin 2) ℝ :=
  ofFrontalSlices ![Matrix.of ![![1 / 1000], ![0]], Matrix.of ![![0], ![1 / 4]]]

theorem boundedGradDisplayCounterexampleA_def : boundedGradDisplayCounterexampleA =
    ofFrontalSlices ![Matrix.of ![![1 / 1000], ![0]], Matrix.of ![![0], ![1 / 4]]] := by rfl

/-- Observation tensor `B ∈ ℝ^{2 × 1 × 2}` (`B_{:,:,0} = [1, 1]ᵀ`, `B_{:,:,1} = [0, 0]ᵀ`). -/
noncomputable def boundedGradDisplayCounterexampleB : TubalArray (Fin 2) (Fin 1) (Fin 2) ℝ :=
  ofFrontalSlices ![Matrix.of ![![1], ![1]], Matrix.of ![![0], ![0]]]

theorem boundedGradDisplayCounterexampleB_def : boundedGradDisplayCounterexampleB =
    ofFrontalSlices ![Matrix.of ![![1], ![1]], Matrix.of ![![0], ![0]]] := by rfl

private lemma col_vec_pinv_fin2 (a b : ℝ) (hab : 0 < a ^ 2 + b ^ 2) :
    (Matrix.of ![![a], ![b]] : Matrix (Fin 2) (Fin 1) ℝ).pinv =
      (a ^ 2 + b ^ 2)⁻¹ • (Matrix.of ![![a], ![b]] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ := by
  set Z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![a], ![b]]; set s : ℝ := a ^ 2 + b ^ 2
  have hZtZ : Zᵀ * Z = s • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Z, s, Matrix.mul_apply, Fin.sum_univ_two, sq]
  have h2 : (s⁻¹ • Zᵀ) * Z = 1 := by
    rw [Matrix.smul_mul, hZtZ, smul_smul, inv_mul_cancel₀ hab.ne', one_smul]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr (Matrix.isMoorePenroseInverse_iff.mpr
    ⟨by rw [Matrix.mul_assoc, h2, Matrix.mul_one], by rw [h2, Matrix.one_mul], ?_,
      by rw [h2]; exact Matrix.isHermitian_one⟩)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Simultaneous refutation of linear-`C` Gram pseudoinverse, solution, and Euclidean gradient
bounds on `(boundedGradDisplayCounterexampleA, boundedGradDisplayCounterexampleB)` at `M = 1`. -/
theorem boundedGradDisplayCounterexample_refutes_linear_C :
    let A := boundedGradDisplayCounterexampleA
    let B := boundedGradDisplayCounterexampleB
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : ℝ := 1000
    (∀ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ, (A.starMPinv Q).starMOpNorm Q ≤ C) ∧
      C * Real.sqrt ((min 2 1 : ℕ) : ℝ) <
        ‖(((A.mode3Prod I₂).frontalSlice 0)ᵀ * (A.mode3Prod I₂).frontalSlice 0).pinv‖ ∧
      C * Real.sqrt ((Fintype.card (Fin 2) * min 2 1 : ℕ) : ℝ) * ‖A‖ * ‖B‖ < ‖tLinRegSol A B I₂‖ ∧
      2 * ‖B‖ ^ 2 + C * Real.sqrt ((Fintype.card (Fin 2) * min 2 1 : ℕ) : ℝ) * ‖B‖ ^ 2 * ‖A‖ ^ 2 <
        ‖tLinRegEuclideanGrad A B I₂‖ := by
  intro A B I₂ C
  have hQ_bound : ∀ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ, (A.starMPinv Q).starMOpNorm Q ≤ C := by
    intro Q hQ; refine (starMOpNorm_le_iff (by positivity : (0 : ℝ) ≤ C)).mpr fun l ↦ ?_
    rw [frontalSlice_mode3Prod_starMPinv A (mem_orth_det hQ) l]
    have hrow : Q l 0 ^ 2 + Q l 1 ^ 2 = 1 := by
      simpa only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply_eq,
        sq] using congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hQ) l) l
    have hZl : (A.mode3Prod Q).frontalSlice l = Matrix.of ![![Q l 0 / 1000], ![Q l 1 / 4]] := by
      dsimp only [A]; rw [boundedGradDisplayCounterexampleA_def, frontalSlice_mode3Prod,
        Fin.sum_univ_two]; ext r c; fin_cases r <;> fin_cases c <;> simp <;> ring
    set s : ℝ := (Q l 0 / 1000) ^ 2 + (Q l 1 / 4) ^ 2
    have hs_ge : (1 / 1000000 : ℝ) ≤ s := by
      have hsum : (Q l 0 / 1000) ^ 2 + (Q l 1 / 1000) ^ 2 = 1 / 1000000 := by
        linear_combination (1 / 1000000 : ℝ) * hrow
      have h1 : (Q l 1 / 1000) ^ 2 ≤ (Q l 1 / 4) ^ 2 := by nlinarith [sq_nonneg (Q l 1)]
      dsimp only [s]; linarith
    have hs_pos : 0 < s := by linarith
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    rw [hZl, col_vec_pinv_fin2 _ _ hs_pos]
    have hlu : ‖((s⁻¹ • (Matrix.of ![![Q l 0 / 1000], ![Q l 1 / 4]] :
          Matrix (Fin 2) (Fin 1) ℝ)ᵀ).toEuclideanLin.toContinuousLinearMap) u‖ ^ 2 ≤
        s⁻¹ * ‖u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Fin.sum_univ_two]
      have h0 : (((s⁻¹ • (Matrix.of ![![Q l 0 / 1000], ![Q l 1 / 4]] :
            Matrix (Fin 2) (Fin 1) ℝ)ᵀ).toEuclideanLin.toContinuousLinearMap) u).ofLp 0 =
          s⁻¹ * (Q l 0 / 1000 * u.ofLp 0 + Q l 1 / 4 * u.ofLp 1) := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [h0]; simp only [Real.norm_eq_abs, sq_abs]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        ![Q l 0 / 1000, Q l 1 / 4] ![u.ofLp 0, u.ofLp 1]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hcs
      have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg s⁻¹)
      have hrhs_eq : s⁻¹ ^ 2 * (((Q l 0 / 1000) ^ 2 + (Q l 1 / 4) ^ 2) *
          (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2)) = s⁻¹ * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) := by
        change s⁻¹ ^ 2 * (s * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2)) = _; field_simp [hs_pos.ne']
      rw [mul_pow]; linarith
    have hsinv : s⁻¹ ≤ C ^ 2 := by dsimp only [C]; rw [inv_le_iff_one_le_mul₀' hs_pos]; linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith [sq_nonneg ‖u‖])
  have hA_sq : ‖A‖ ^ 2 = 1 / 1000000 + 1 / 16 := by
    rw [← real_inner_self_eq_norm_sq, TubalArray.real_inner_eq_sum_mul]
    simp only [A, boundedGradDisplayCounterexampleA_def, Fin.sum_univ_two, Fin.sum_univ_one,
      ofFrontalSlices_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]; norm_num
  have hB_sq : ‖B‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, TubalArray.real_inner_eq_sum_mul]
    simp only [B, boundedGradDisplayCounterexampleB_def, Fin.sum_univ_two, Fin.sum_univ_one,
      ofFrontalSlices_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]; norm_num
  have hA0 : A.frontalSlice 0 = Matrix.of ![![1 / 1000], ![0]] := by
    dsimp only [A]; rw [boundedGradDisplayCounterexampleA_def]; rfl
  have hA1 : A.frontalSlice 1 = Matrix.of ![![0], ![1 / 4]] := by
    dsimp only [A]; rw [boundedGradDisplayCounterexampleA_def]; rfl
  have hgram0_pinv : (((A.mode3Prod I₂).frontalSlice 0)ᵀ * (A.mode3Prod I₂).frontalSlice 0).pinv =
      Matrix.of ![![(1000000 : ℝ)]] := by
    have hgram0 : ((A.mode3Prod I₂).frontalSlice 0)ᵀ * (A.mode3Prod I₂).frontalSlice 0 =
        Matrix.of ![![(1 / 1000000 : ℝ)]] := by
      dsimp only [I₂]; rw [mode3Prod_one, hA0]; ext i j; fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    have hm1 (x y : ℝ) (hxy : x * y = 1) :
        (Matrix.of ![![x]] : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.of ![![y]] = 1 := by
      ext i j; fin_cases i; fin_cases j
      simpa only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq]
    have h1 := hm1 (1 / 1000000) 1000000 (by norm_num)
    have h2 := hm1 1000000 (1 / 1000000) (by norm_num)
    rw [hgram0]; exact Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
      (Matrix.isMoorePenroseInverse_iff.mpr ⟨by rw [h1, Matrix.one_mul], by rw [h2, Matrix.one_mul],
        by rw [h1]; exact Matrix.isHermitian_one, by rw [h2]; exact Matrix.isHermitian_one⟩)
  have hpinvA0 : (A.frontalSlice 0).pinv = Matrix.of ![![(1000 : ℝ), 0]] := by
    rw [hA0, col_vec_pinv_fin2 (1 / 1000) 0 (by norm_num)]; ext i j; fin_cases i; fin_cases j
    · simp only [Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]; norm_num
    · simp
  have hpinvA1 : (A.frontalSlice 1).pinv = Matrix.of ![![0, (4 : ℝ)]] := by
    rw [hA1, col_vec_pinv_fin2 0 (1 / 4) (by norm_num)]; ext i j; fin_cases i; fin_cases j
    · simp
    · simp only [Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]; norm_num
  have hX_eq : tLinRegSol A B I₂ = ofFrontalSlices ![Matrix.of ![![(1000 : ℝ)]], 0] := by
    rw [tLinRegSol_def, starMPinv_def, starM_def]
    change (((ofFrontalSlices fun l ↦ ((A.mode3Prod I₂).frontalSlice l).pinv).mode3Prod
      (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).starM B 1) = _; dsimp only [I₂]
    rw [starM_def, inv_one, mode3Prod_one, mode3Prod_one, mode3Prod_one, mode3Prod_one]
    ext i j l; fin_cases i; fin_cases j; fin_cases l
    · simp [facewiseProd_apply, ofFrontalSlices_apply, hpinvA0, B,
        boundedGradDisplayCounterexampleB_def]
    · simp [facewiseProd_apply, ofFrontalSlices_apply, hpinvA1, B,
        boundedGradDisplayCounterexampleB_def]
  have hAX_eq : A.starM (tLinRegSol A B I₂) I₂ =
      ofFrontalSlices ![Matrix.of ![![(1 : ℝ)], ![0]], 0] := by
    rw [hX_eq]; dsimp only [A, I₂]; rw [starM_def, inv_one, mode3Prod_one, mode3Prod_one,
      mode3Prod_one]; ext i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [facewiseProd_apply, ofFrontalSlices_apply, boundedGradDisplayCounterexampleA_def]
  have hR_eq : tLinRegResidual A B I₂ = ofFrontalSlices ![Matrix.of ![![(0 : ℝ)], ![-1]], 0] := by
    rw [tLinRegResidual_def, hAX_eq]; ext i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [B, boundedGradDisplayCounterexampleB_def, ofFrontalSlices_apply]
  have hG01 : tLinRegEuclideanGrad A B I₂ 0 1 = -250 := by
    have hRXt : (tLinRegResidual A B I₂).starM (tLinRegSol A B I₂).transpose I₂ =
        ofFrontalSlices ![Matrix.of ![![(0 : ℝ)], ![-1000]], 0] := by
      rw [hR_eq, hX_eq]; dsimp only [I₂]; rw [starM_def, inv_one, mode3Prod_one, mode3Prod_one,
        mode3Prod_one]; ext i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [facewiseProd_apply, ofFrontalSlices_apply, TubalArray.transpose_apply]
    rw [tLinRegEuclideanGrad_def, hRXt, hAX_eq, hR_eq]; dsimp only [A, I₂]; rw [Matrix.one_mul]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_one, mode3Unfold_apply, ofFrontalSlices_apply,
      boundedGradDisplayCounterexampleA_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply]; norm_num
  have hcard : ((Fintype.card (Fin 2) * min 2 1 : ℕ) : ℝ) = 2 := by
    exact_mod_cast (by decide : Fintype.card (Fin 2) * min 2 1 = 2)
  have hm : ((min 2 1 : ℕ) : ℝ) = 1 := by exact_mod_cast (by decide : min 2 1 = 1)
  refine ⟨hQ_bound, ?_, ?_, ?_⟩
  · rw [hgram0_pinv]
    have hn : ‖(Matrix.of ![![(1000000 : ℝ)]] : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1000000 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp; norm_num
    rw [hn, hm, Real.sqrt_one]; dsimp only [C]; norm_num
  · have hXn : ‖tLinRegSol A B I₂‖ = 1000 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [← real_inner_self_eq_norm_sq, TubalArray.real_inner_eq_sum_mul, hX_eq]
      simp [Fin.sum_univ_two, ofFrontalSlices_apply]; norm_num
    have hAn_lt : ‖A‖ < 3 / 10 := by
      refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ?_; rw [hA_sq]; norm_num
    have hBn : ‖B‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg B), hB_sq]
    rw [hcard, hBn, hXn]; dsimp only [C]
    have hmul : 1000 * Real.sqrt 2 * ‖A‖ * Real.sqrt 2 = 2000 * ‖A‖ := by
      calc 1000 * Real.sqrt 2 * ‖A‖ * Real.sqrt 2 = 1000 * (Real.sqrt 2 * Real.sqrt 2) * ‖A‖ := by
            ring
        _ = 2000 * ‖A‖ := by rw [Real.mul_self_sqrt (by norm_num)]; ring
    linarith
  · have hG_ge : (250 : ℝ) ≤ ‖tLinRegEuclideanGrad A B I₂‖ := by
      have hent := Matrix.norm_apply_le_frobenius_norm (tLinRegEuclideanGrad A B I₂) 0 1
      rw [hG01, Real.norm_eq_abs] at hent; norm_num at hent; exact hent
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [hcard, hB_sq, hA_sq]; dsimp only [C]; nlinarith [Real.sqrt_nonneg 2]

end BoundedGradient

/-! ### 2. Ambient `C^∞` Smoothness on `orthRowScaleNeighborhood` & Vectorized Hessian Bounds -/

section SmoothnessAndHessian
section AmbientSmoothness
variable {n₁ p : ℕ} {n₂ n₃ : Type*} [Fintype n₂] [Fintype n₃] [DecidableEq n₃]

/-- `starMPinvOrth A` is `ContDiffOn ℝ ⊤` on `orthRowScaleNeighborhood n₃` under uniform bound. -/
theorem contDiffOn_starMPinvOrth (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ)
    (hC : ∃ C : ℝ, ∀ Q ∈ Matrix.orthogonalGroup n₃ ℝ, (A.starMPinv Q).starMOpNorm Q ≤ C) :
    ContDiffOn ℝ ⊤ (starMPinvOrth A) (orthRowScaleNeighborhood n₃) := by
  simpa only [funext (starMPinvOrth_def A)] using contDiffOn_ofFrontalSlices_pinv_mode3Prod A hC

/-- `tLinRegSolOrth A B` is `ContDiffOn ℝ ⊤` on `orthRowScaleNeighborhood n₃` under uniform bound.
-/
theorem contDiffOn_tLinRegSolOrth (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ)
    (B : TubalArray (Fin n₁) n₂ n₃ ℝ)
    (hC : ∃ C : ℝ, ∀ Q ∈ Matrix.orthogonalGroup n₃ ℝ, (A.starMPinv Q).starMOpNorm Q ≤ C) :
    ContDiffOn ℝ ⊤ (tLinRegSolOrth A B) (orthRowScaleNeighborhood n₃) := by
  have heq : tLinRegSolOrth A B = fun M ↦ ((ofFrontalSlices fun l ↦
      ((A.mode3Prod M).frontalSlice l).pinv).mode3Prod Mᵀ).starMOrth B M :=
    funext fun M ↦ by rw [tLinRegSolOrth_def, starMPinvOrth_def]
  rw [heq]; exact contDiffOn_starMOrth_pinv_mode3Prod A B hC

private noncomputable def tubalEntryCLM {m₁ m₂ m₃ : Type*} [Fintype m₁] [Fintype m₂] [Fintype m₃]
    (i : m₁) (j : m₂) (k : m₃) : TubalArray m₁ m₂ m₃ ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ X i j k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1 fun X ↦ by
      rw [one_mul, Real.norm_eq_abs]; refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg X)).mp ?_
      rw [sq_abs, ← real_inner_self_eq_norm_sq, TubalArray.real_inner_eq_sum_mul]; simp_rw [← sq]
      exact (Finset.single_le_sum (fun l _ ↦ sq_nonneg (X i j l)) (Finset.mem_univ k)).trans
        ((Finset.single_le_sum (fun c _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg (X i c l))
          (Finset.mem_univ j)).trans (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun c _ ↦
            Finset.sum_nonneg fun l _ ↦ sq_nonneg (X r c l)) (Finset.mem_univ i)))

private noncomputable def matEntryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i j

/-- `tLinRegReducedObjOrth A B` is `ContDiffOn ℝ ⊤` on `orthRowScaleNeighborhood n₃`. -/
theorem contDiffOn_tLinRegReducedObjOrth (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ)
    (B : TubalArray (Fin n₁) n₂ n₃ ℝ)
    (hC : ∃ C : ℝ, ∀ Q ∈ Matrix.orthogonalGroup n₃ ℝ, (A.starMPinv Q).starMOpNorm Q ≤ C) :
    ContDiffOn ℝ ⊤ (tLinRegReducedObjOrth A B) (orthRowScaleNeighborhood n₃) := by
  have hX := contDiffOn_tLinRegSolOrth A B hC
  have hX_ent (r j s) := (tubalEntryCLM r j s).contDiff.comp_contDiffOn hX
  have hM_ent (a b) : ContDiffOn ℝ ⊤ (fun M : Matrix n₃ n₃ ℝ ↦ M a b)
      (orthRowScaleNeighborhood n₃) := (matEntryCLM a b).contDiff.contDiffOn
  have hres_ent (i j k) : ContDiffOn ℝ ⊤ (fun M ↦ (A.starMOrth (tLinRegSolOrth A B M) M - B) i j k)
      (orthRowScaleNeighborhood n₃) := by
    have heq : (fun M ↦ (A.starMOrth (tLinRegSolOrth A B M) M - B) i j k) = fun M ↦ (∑ l : n₃,
        M l k * ∑ r : Fin p, (∑ s : n₃, M l s * A i r s) *
          (∑ t : n₃, M l t * tLinRegSolOrth A B M r j t)) - B i j k := by
      ext M; simp [TubalArray.starMOrth_def, mode3Prod_apply, facewiseProd_apply]
    rw [heq]; exact (ContDiffOn.sum fun l _ ↦ (hM_ent l k).mul (ContDiffOn.sum fun r _ ↦
      (ContDiffOn.sum fun s _ ↦ (hM_ent l s).mul contDiffOn_const).mul
        (ContDiffOn.sum fun t _ ↦ (hM_ent l t).mul (hX_ent r j t)))).sub contDiffOn_const
  have hobj : tLinRegReducedObjOrth A B = fun M ↦ (1 / 2 : ℝ) * ∑ i : Fin n₁, ∑ j : n₂, ∑ k : n₃,
      ((A.starMOrth (tLinRegSolOrth A B M) M - B) i j k) ^ 2 := by
    ext M; rw [tLinRegReducedObjOrth_def, tLinRegObjOrth_def, ← real_inner_self_eq_norm_sq,
      TubalArray.real_inner_eq_sum_mul]; simp_rw [← sq]
  rw [hobj]; exact contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    ContDiffOn.sum fun k _ ↦ (hres_ent i j k).pow 2)

/-- **Unconditional variable-projection Euclidean gradient** of `tLinRegReducedObjOrth A B`. -/
theorem hasGradientAt_tLinRegReducedObjOrth_of_bound (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ)
    (B : TubalArray (Fin n₁) n₂ n₃ ℝ)
    (hC : ∃ C : ℝ, ∀ Q ∈ Matrix.orthogonalGroup n₃ ℝ, (A.starMPinv Q).starMOpNorm Q ≤ C)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    HasGradientAt (tLinRegReducedObjOrth A B) (tLinRegEuclideanGrad A B M) M :=
  hasGradientAt_tLinRegReducedObjOrth A B hM (((contDiffOn_tLinRegSolOrth A B hC).contDiffAt
    ((isOpen_orthRowScaleNeighborhood n₃).mem_nhds
      (orthogonalGroup_subset_orthRowScaleNeighborhood n₃ hM))).differentiableAt (by decide))

/-- On `O_{n₃}`, `gradient (tLinRegReducedObjOrth A B) M = tLinRegEuclideanGrad A B M`. -/
theorem gradient_tLinRegReducedObjOrth_eq (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ)
    (B : TubalArray (Fin n₁) n₂ n₃ ℝ)
    (hC : ∃ C : ℝ, ∀ Q ∈ Matrix.orthogonalGroup n₃ ℝ, (A.starMPinv Q).starMOpNorm Q ≤ C)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    gradient (tLinRegReducedObjOrth A B) M = tLinRegEuclideanGrad A B M :=
  (hasGradientAt_tLinRegReducedObjOrth_of_bound A B hC hM).gradient

end AmbientSmoothness

/-- For `M ∈ O_{n₃}`, `tLinRegSolOrth A B` is differentiable at `M` under uniform operator bound. -/
theorem differentiableAt_tLinRegSolOrth_of_mem_orthogonalGroup
    {n₁ p : ℕ} {n₂ n₃ : Type*} [Finite n₂] [Fintype n₃] [DecidableEq n₃]
    (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ) (B : TubalArray (Fin n₁) n₂ n₃ ℝ)
    (hC : ∃ C : ℝ, ∀ Q ∈ Matrix.orthogonalGroup n₃ ℝ, (A.starMPinv Q).starMOpNorm Q ≤ C)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    DifferentiableAt ℝ (tLinRegSolOrth A B) M := by
  let _ := Fintype.ofFinite n₂
  exact ((contDiffOn_tLinRegSolOrth A B hC).contDiffAt
    ((isOpen_orthRowScaleNeighborhood n₃).mem_nhds
      (orthogonalGroup_subset_orthRowScaleNeighborhood n₃ hM))).differentiableAt (by decide)

section VectorizedGradAndHessian
section GradCores
variable {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p] [Fintype n₂] [Fintype n₃] [DecidableEq n₃]

/-- First Euclidean gradient core `G₁(M) = (A ⋆_M X(M))_{(3)} R(M)_{(3)}ᵀ`. -/
noncomputable def tLinRegGradCore₁ (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) : Matrix n₃ n₃ ℝ :=
  (A.starM (tLinRegSol A B M) M).mode3Unfold * ((tLinRegResidual A B M).mode3Unfold)ᵀ

theorem tLinRegGradCore₁_def (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) : tLinRegGradCore₁ A B M =
      (A.starM (tLinRegSol A B M) M).mode3Unfold * ((tLinRegResidual A B M).mode3Unfold)ᵀ := by rfl

/-- Second Euclidean gradient core `G₂(M) = (R(M) ⋆_M X(M)ᵀ)_{(3)} A_{(3)}ᵀ`. -/
noncomputable def tLinRegGradCore₂ (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) : Matrix n₃ n₃ ℝ :=
  ((tLinRegResidual A B M).starM (tLinRegSol A B M).transpose M).mode3Unfold * (A.mode3Unfold)ᵀ

theorem tLinRegGradCore₂_def (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) : tLinRegGradCore₂ A B M =
      ((tLinRegResidual A B M).starM (tLinRegSol A B M).transpose M).mode3Unfold *
        (A.mode3Unfold)ᵀ := by rfl

/-- Combined Euclidean gradient core `G(M) = G₁(M) + G₂(M)`. -/
noncomputable def tLinRegGradCore (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) : Matrix n₃ n₃ ℝ := tLinRegGradCore₁ A B M + tLinRegGradCore₂ A B M

theorem tLinRegGradCore_def (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) :
    tLinRegGradCore A B M = tLinRegGradCore₁ A B M + tLinRegGradCore₂ A B M := by rfl

/-- Decomposition `∇ Φ̄_reg(M) = M * G(M)`. -/
theorem tLinRegEuclideanGrad_eq_mul_core (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) : tLinRegEuclideanGrad A B M = M * tLinRegGradCore A B M := by
  rw [tLinRegEuclideanGrad_def, tLinRegGradCore_def, tLinRegGradCore₁_def, tLinRegGradCore₂_def]

/-- First Kronecker vectorization `(G(M)ᵀ ⊗ₖ I) vec(M)` of `tLinRegEuclideanGrad`. -/
theorem vec_tLinRegEuclideanGrad_eq_core_kronecker_one (A : TubalArray n₁ p n₃ ℝ)
    (B : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ) : (tLinRegEuclideanGrad A B M).vec =
      ((tLinRegGradCore A B M)ᵀ ⊗ₖ (1 : Matrix n₃ n₃ ℝ)) *ᵥ M.vec := by
  rw [tLinRegEuclideanGrad_eq_mul_core, vec_mul_eq_transpose_kronecker_one_mulVec]

/-- Second Kronecker vectorization `(I ⊗ₖ M) vec(G(M))` of `tLinRegEuclideanGrad`. -/
theorem vec_tLinRegEuclideanGrad_eq_one_kronecker_mulVec (A : TubalArray n₁ p n₃ ℝ)
    (B : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ) : (tLinRegEuclideanGrad A B M).vec =
      ((1 : Matrix n₃ n₃ ℝ) ⊗ₖ M) *ᵥ (tLinRegGradCore A B M).vec := by
  rw [tLinRegEuclideanGrad_eq_mul_core, Matrix.vec_mul_eq_mulVec]

/-- First Kronecker vectorization of `tLinRegGradCore₁`. -/
theorem vec_tLinRegGradCore₁_eq_residual_kronecker_one [DecidableEq n₁] [DecidableEq n₂]
    (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    (tLinRegGradCore₁ A B M).vec = ((tLinRegResidual A B M).mode3Unfold ⊗ₖ (1 : Matrix n₃ n₃ ℝ)) *ᵥ
      ((mode3ToTensorPerm n₁ n₂ n₃ ℝ)ᵀ *ᵥ tensorVec (A.starM (tLinRegSol A B M) M)) := by
  rw [transpose_mode3ToTensorPerm_mulVec_tensorVec, tLinRegGradCore₁_def,
    vec_mul_eq_transpose_kronecker_one_mulVec, Matrix.transpose_transpose]

/-- Second Kronecker vectorization of `tLinRegGradCore₁` with `vecTransposePerm`. -/
theorem vec_tLinRegGradCore₁_eq_one_kronecker_approx [DecidableEq n₁] [DecidableEq n₂]
    (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    (tLinRegGradCore₁ A B M).vec =
      ((1 : Matrix n₃ n₃ ℝ) ⊗ₖ (A.starM (tLinRegSol A B M) M).mode3Unfold) *ᵥ
        (vecTransposePerm (n₁ × n₂) n₃ ℝ *ᵥ
          ((mode3ToTensorPerm n₁ n₂ n₃ ℝ)ᵀ *ᵥ tensorVec (tLinRegResidual A B M))) := by
  rw [transpose_mode3ToTensorPerm_mulVec_tensorVec, vecTransposePerm_mulVec_vec,
    tLinRegGradCore₁_def, Matrix.vec_mul_eq_mulVec]

/-- Kronecker vectorization of `tLinRegGradCore₂`. -/
theorem vec_tLinRegGradCore₂_eq_design_kronecker_one [DecidableEq n₁] [DecidableEq p]
    (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    (tLinRegGradCore₂ A B M).vec = (A.mode3Unfold ⊗ₖ (1 : Matrix n₃ n₃ ℝ)) *ᵥ
      ((mode3ToTensorPerm n₁ p n₃ ℝ)ᵀ *ᵥ
        tensorVec ((tLinRegResidual A B M).starM (tLinRegSol A B M).transpose M)) := by
  rw [transpose_mode3ToTensorPerm_mulVec_tensorVec, tLinRegGradCore₂_def,
    vec_mul_eq_transpose_kronecker_one_mulVec, Matrix.transpose_transpose]

end GradCores

private def matUnitBasis {n₃ : Type*} [DecidableEq n₃] (r c : n₃) : Matrix n₃ n₃ ℝ :=
  Matrix.of fun i j ↦ if i = r then if j = c then 1 else 0 else 0

/-- Matrix `(n₃ × n₃) × (n₃ × n₃)` of `H : Matrix.FrobeniusEnd n₃` (`frobEndVecMatrix H *ᵥ Δ.vec =
(H Δ).vec`). -/
noncomputable def frobEndVecMatrix {n₃ : Type*} [Fintype n₃] [DecidableEq n₃]
    (H : Matrix.FrobeniusEnd n₃) : Matrix (n₃ × n₃) (n₃ × n₃) ℝ :=
  Matrix.of fun p q ↦ H (matUnitBasis q.2 q.1) p.2 p.1

theorem frobEndVecMatrix_def {n₃ : Type*} [Fintype n₃] [DecidableEq n₃]
    (H : Matrix.FrobeniusEnd n₃) : frobEndVecMatrix H = Matrix.of fun p q ↦
      H (Matrix.of fun i j ↦ if i = q.2 then if j = q.1 then 1 else 0 else 0) p.2 p.1 := by rfl

private lemma frobEndVecMatrix_mulVec_vec {n₃ : Type*} [Fintype n₃] [DecidableEq n₃]
    (H : Matrix.FrobeniusEnd n₃) (Δ : Matrix n₃ n₃ ℝ) :
    frobEndVecMatrix H *ᵥ Δ.vec = (H Δ).vec := by
  have hsum : Δ = ∑ q : n₃ × n₃, Δ q.2 q.1 • matUnitBasis q.2 q.1 := by
    ext i j; simp [matUnitBasis, Matrix.sum_apply, Fintype.sum_prod_type, mul_ite]
  ext p; conv_rhs => rw [hsum]
  have hmap : H (∑ q : n₃ × n₃, Δ q.2 q.1 • matUnitBasis q.2 q.1) =
      ∑ q : n₃ × n₃, Δ q.2 q.1 • H (matUnitBasis q.2 q.1) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun q _ ↦ H.map_smul (Δ q.2 q.1) _
  change (frobEndVecMatrix H *ᵥ Δ.vec) p = (H _) p.2 p.1; rw [hmap, Matrix.sum_apply]
  simp only [frobEndVecMatrix_def, matUnitBasis, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ (Δ q.2 q.1)

private lemma dotProduct_vec_eq_inner {m n : Type*} [Fintype m] [Fintype n]
    (X Y : Matrix m n ℝ) : dotProduct X.vec Y.vec = ⟪X, Y⟫_ℝ := by
  simp only [dotProduct, Matrix.vec, Fintype.sum_prod_type, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_comm

/-- Universal vectorized Riemannian Hessian quadratic form identity on `.vec`. -/
theorem orthogonalRiemannianHessBilin_eq_vec_dotProduct {n₃ : Type*} [Fintype n₃] [DecidableEq n₃]
    (M G : Matrix n₃ n₃ ℝ) (H : Matrix.FrobeniusEnd n₃) (Δ₁ Δ₂ : Matrix n₃ n₃ ℝ) :
    Matrix.orthogonalRiemannianHessBilin M G H Δ₁ Δ₂ = dotProduct Δ₁.vec
      (((frobEndVecMatrix H)ᵀ - (Matrix.orthogonalSymmPart M G ⊗ₖ (1 : Matrix n₃ n₃ ℝ))) *ᵥ
        Δ₂.vec) := by
  rw [Matrix.orthogonalRiemannianHessBilin_def, Matrix.sub_mulVec, dotProduct_sub]; congr 1
  · rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm,
      frobEndVecMatrix_mulVec_vec, dotProduct_vec_eq_inner, real_inner_comm]
  · have hsymm : ⟪Δ₁ * Matrix.orthogonalSymmPart M G, Δ₂⟫_ℝ =
        ⟪Δ₁, Δ₂ * Matrix.orthogonalSymmPart M G⟫_ℝ := by
      rw [mat_inner_eq_trace, mat_inner_eq_trace, Matrix.transpose_mul,
        (Matrix.isSymm_orthogonalSymmPart M G).eq, Matrix.mul_assoc,
        Matrix.trace_mul_comm (Matrix.orthogonalSymmPart M G) (Δ₁ᵀ * Δ₂), Matrix.mul_assoc]
    rw [hsymm, ← dotProduct_vec_eq_inner, vec_mul_eq_transpose_kronecker_one_mulVec,
      (Matrix.isSymm_orthogonalSymmPart M G).eq]

/-- Tangent-space Kronecker-commutation identity for `Matrix.orthogonalRiemannianHessBilin`
using `vecTransposePerm n₃ n₃ ℝ`. -/
theorem orthogonalRiemannianHessBilin_eq_tangent_kronecker {n₃ : Type*} [Fintype n₃]
    [DecidableEq n₃] {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    (G : Matrix n₃ n₃ ℝ) (H : Matrix.FrobeniusEnd n₃) {Δ₁ Δ₂ : Matrix n₃ n₃ ℝ}
    (hΔ₁ : Δ₁ ∈ Matrix.stiefelTangentSubspace M) (hΔ₂ : Δ₂ ∈ Matrix.stiefelTangentSubspace M) :
    Matrix.orthogonalRiemannianHessBilin M G H Δ₁ Δ₂ = dotProduct Δ₁.vec
      (((frobEndVecMatrix H)ᵀ +
        (1 / 2 : ℝ) • ((Gᵀ ⊗ₖ M + Mᵀ ⊗ₖ G) * vecTransposePerm n₃ n₃ ℝ)) *ᵥ Δ₂.vec) := by
  have hMMt : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n₃ ℝ).mp hM
  have hMtM : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM
  set K₁ : Matrix n₃ n₃ ℝ := Mᵀ * Δ₁; set K₂ : Matrix n₃ n₃ ℝ := Mᵀ * Δ₂
  have hK₁_skew : K₁ᵀ = -K₁ := Matrix.mem_stiefelTangentSubspace_iff_transpose_mul_skew.mp hΔ₁
  have hK₂_skew : K₂ᵀ = -K₂ := Matrix.mem_stiefelTangentSubspace_iff_transpose_mul_skew.mp hΔ₂
  have hΔ₁_K : Δ₁ = M * K₁ := by dsimp only [K₁]; rw [← Matrix.mul_assoc, hMMt, Matrix.one_mul]
  have hΔ₂_K : Δ₂ = M * K₂ := by dsimp only [K₂]; rw [← Matrix.mul_assoc, hMMt, Matrix.one_mul]
  have hΔ₁t : Δ₁ᵀ = -(K₁ * Mᵀ) := by rw [hΔ₁_K, Matrix.transpose_mul, hK₁_skew, Matrix.neg_mul]
  have hΔ₂t : Δ₂ᵀ = -(K₂ * Mᵀ) := by rw [hΔ₂_K, Matrix.transpose_mul, hK₂_skew, Matrix.neg_mul]
  have hΔ₁tΔ₂ : Δ₁ᵀ * Δ₂ = -(K₁ * K₂) := by
    rw [hΔ₁t, hΔ₂_K, Matrix.neg_mul, Matrix.mul_assoc K₁ Mᵀ (M * K₂),
      ← Matrix.mul_assoc Mᵀ M K₂, hMtM, Matrix.one_mul]
  rw [Matrix.orthogonalRiemannianHessBilin_def, Matrix.add_mulVec, dotProduct_add]
  have hH_eq : ⟪H Δ₁, Δ₂⟫_ℝ = dotProduct Δ₁.vec ((frobEndVecMatrix H)ᵀ *ᵥ Δ₂.vec) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm,
      frobEndVecMatrix_mulVec_vec, dotProduct_vec_eq_inner, real_inner_comm]
  have hvec_rhs : ((1 / 2 : ℝ) • ((Gᵀ ⊗ₖ M + Mᵀ ⊗ₖ G) * vecTransposePerm n₃ n₃ ℝ)) *ᵥ Δ₂.vec =
      ((1 / 2 : ℝ) • (M * Δ₂ᵀ * G + G * Δ₂ᵀ * M)).vec := by
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, vecTransposePerm_mulVec_vec, Matrix.add_mulVec,
      Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec]; rfl
  rw [hH_eq, hvec_rhs, dotProduct_vec_eq_inner, sub_eq_add_neg]; congr 1
  rw [mat_inner_eq_trace, mat_inner_eq_trace, Matrix.orthogonalSymmPart_def, Matrix.mul_smul,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
    Matrix.mul_assoc (Gᵀ * M + Mᵀ * G) Δ₁ᵀ Δ₂, hΔ₁tΔ₂, Matrix.mul_neg, Matrix.trace_neg,
    mul_neg, neg_neg]
  congr 1; rw [Matrix.add_mul, Matrix.trace_add, Matrix.mul_add, Matrix.trace_add, add_comm]
  congr 1
  · rw [Matrix.trace_mul_comm (Mᵀ * G) (K₁ * K₂), hΔ₁t, hΔ₂t, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Mᵀ M, hMtM, Matrix.one_mul]
  · calc (Gᵀ * M * (K₁ * K₂)).trace = (K₂ * K₁ * (Mᵀ * G)).trace := by
          rw [← Matrix.trace_transpose, Matrix.transpose_mul (Gᵀ * M) (K₁ * K₂),
            Matrix.transpose_mul K₁ K₂, Matrix.transpose_mul Gᵀ M, Matrix.transpose_transpose,
            hK₁_skew, hK₂_skew, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = (K₁ * (Mᵀ * G) * K₂).trace := by
          rw [Matrix.mul_assoc K₂ K₁ (Mᵀ * G), Matrix.trace_mul_comm K₂ (K₁ * (Mᵀ * G))]
      _ = (Δ₁ᵀ * (G * Δ₂ᵀ * M)).trace := by
          rw [hΔ₁t, hΔ₂t, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
          simp only [Matrix.mul_assoc]; rw [hMtM, Matrix.mul_one]

/-- Sign reversal on `Fin 2 × Fin 2` when omitting `vecTransposePerm` from the Kronecker
curvature term of `Matrix.orthogonalRiemannianHessBilin`. -/
theorem outlineHessianKronecker_sign_counterexample :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let G : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    M ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ Ω ∈ Matrix.stiefelTangentSubspace M ∧
      Matrix.orthogonalRiemannianHessBilin M G 0 Ω Ω = -2 ∧
      dotProduct Ω.vec (((1 / 2 : ℝ) • ((M ⊗ₖ Gᵀ) + (G ⊗ₖ Mᵀ))) *ᵥ Ω.vec) = 2 ∧
      Matrix.orthogonalRiemannianHessBilin M G 0 Ω Ω ≠
        dotProduct Ω.vec (((1 / 2 : ℝ) • ((M ⊗ₖ Gᵀ) + (G ⊗ₖ Mᵀ))) *ᵥ Ω.vec) := by
  intro M G Ω
  have hΩ_tan : Ω ∈ Matrix.stiefelTangentSubspace M := by
    rw [Matrix.mem_stiefelTangentSubspace_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [M, Ω]
  have hhess : Matrix.orthogonalRiemannianHessBilin M G 0 Ω Ω = -2 := by
    have hsymm : M.orthogonalSymmPart G = 1 := by
      rw [Matrix.orthogonalSymmPart_def]; dsimp only [M, G]; rw [Matrix.transpose_one,
        Matrix.one_mul]; ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    rw [Matrix.orthogonalRiemannianHessBilin_def, hsymm, Matrix.mul_one]
    change ⟪(0 : Matrix (Fin 2) (Fin 2) ℝ), Ω⟫_ℝ - ⟪Ω, Ω⟫_ℝ = -2
    rw [inner_zero_left, zero_sub, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Ω, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hpaper : dotProduct Ω.vec (((1 / 2 : ℝ) • ((M ⊗ₖ Gᵀ) + (G ⊗ₖ Mᵀ))) *ᵥ Ω.vec) = 2 := by
    simp only [M, G, Ω, Matrix.transpose_one, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.kronecker_mulVec_vec, Matrix.one_mul, Matrix.mul_one, dotProduct_smul,
      dotProduct_add, dotProduct_vec_eq_inner, mat_inner_eq_trace, smul_eq_mul, Matrix.trace,
      Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  exact ⟨Submonoid.one_mem _, hΩ_tan, hhess, hpaper, by linarith⟩

section UniformHessianBounds
variable {n₁ p : ℕ} {n₂ n₃ : Type*} [Fintype n₂] [Fintype n₃] [DecidableEq n₃]

private noncomputable def matFrobIso : Matrix n₃ n₃ ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (n₃ × n₃) where
  toLinearEquiv :=
    { toFun := fun M ↦ (EuclideanSpace.equiv (n₃ × n₃) ℝ).symm (fun p ↦ M p.1 p.2)
      invFun := fun v ↦ Matrix.of fun i j ↦ v (i, j), left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  norm_map' M := by
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; congr 1
    change (∑ p : n₃ × n₃, ‖M p.1 p.2‖ ^ 2) = ∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ)
    rw [Fintype.sum_prod_type]
    exact Fintype.sum_congr _ _ fun i ↦ Fintype.sum_congr _ _ fun j ↦
      (Real.rpow_natCast ‖M i j‖ 2).symm

omit [DecidableEq n₃] in
private lemma matFrobIso_inner (X Y : Matrix n₃ n₃ ℝ) :
    ⟪matFrobIso X, matFrobIso Y⟫_ℝ = ⟪X, Y⟫_ℝ := by
  rw [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
  exact Fintype.sum_congr _ _ fun i ↦ Fintype.sum_congr _ _ fun j ↦ mul_comm (Y i j) (X i j)

private lemma hasGradientAt_and_gradient_eq_euclid
    (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ) (B : TubalArray (Fin n₁) n₂ n₃ ℝ)
    (hC : ∃ C : ℝ, ∀ Q ∈ Matrix.orthogonalGroup n₃ ℝ, (A.starMPinv Q).starMOpNorm Q ≤ C) :
    let e := matFrobIso (n₃ := n₃)
    let g : EuclideanSpace ℝ (n₃ × n₃) → ℝ := fun x ↦ tLinRegReducedObjOrth A B (e.symm x)
    ContDiffOn ℝ ⊤ g (e.symm ⁻¹' orthRowScaleNeighborhood n₃) ∧
      ∀ M ∈ orthRowScaleNeighborhood n₃,
        HasGradientAt (tLinRegReducedObjOrth A B) (e.symm (gradient g (e M))) M ∧
          gradient (tLinRegReducedObjOrth A B) M = e.symm (gradient g (e M)) := by
  intro e g
  have hg : ContDiffOn ℝ ⊤ g (e.symm ⁻¹' orthRowScaleNeighborhood n₃) :=
    (contDiffOn_tLinRegReducedObjOrth A B hC).comp e.symm.contDiff.contDiffOn (fun _ hx ↦ hx)
  refine ⟨hg, fun M hM ↦ ?_⟩
  have hV_open := (isOpen_orthRowScaleNeighborhood n₃).preimage e.symm.continuous
  have hx_mem : e M ∈ e.symm ⁻¹' orthRowScaleNeighborhood n₃ := by
    change e.symm (e M) ∈ orthRowScaleNeighborhood n₃; rw [e.symm_apply_apply]; exact hM
  have hg_grad := ((hg.contDiffAt (hV_open.mem_nhds hx_mem)).differentiableAt
    (by decide)).hasGradientAt
  have hg_lo := (hasGradientAt_iff_isLittleO.mp hg_grad).comp_tendsto e.continuous.continuousAt
  rw [← Asymptotics.isLittleO_norm_right] at hg_lo
  have hf_grad : HasGradientAt (tLinRegReducedObjOrth A B) (e.symm (gradient g (e M))) M := by
    rw [hasGradientAt_iff_isLittleO, ← Asymptotics.isLittleO_norm_right]
    refine (hg_lo.congr_left fun M' ↦ ?_).congr_right fun M' ↦ by
      dsimp only [Function.comp_apply]; rw [← map_sub, e.norm_map]
    dsimp only [Function.comp_apply, g]; rw [e.symm_apply_apply, e.symm_apply_apply, ← map_sub,
      ← matFrobIso_inner, e.apply_symm_apply]
  exact ⟨hf_grad, hf_grad.gradient⟩

/-- Uniform Euclidean Hessian operator-norm and Frobenius bound on `Matrix.orthogonalGroup n₃ ℝ`. -/
theorem exists_bound_euclideanHessian_tLinRegReducedObjOrth
    (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ) (B : TubalArray (Fin n₁) n₂ n₃ ℝ)
    (hC : ∃ C : ℝ, ∀ Q ∈ Matrix.orthogonalGroup n₃ ℝ, (A.starMPinv Q).starMOpNorm Q ≤ C) :
    ∃ K_hess : ℝ, 0 ≤ K_hess ∧ ∀ M ∈ Matrix.orthogonalGroup n₃ ℝ,
      let H : Matrix.FrobeniusEnd n₃ := fderiv ℝ (gradient (tLinRegReducedObjOrth A B)) M
      ‖H‖ ≤ K_hess ∧ ‖frobEndVecMatrix H‖ ≤ K_hess ∧ ∀ Δ₁ Δ₂ : Matrix n₃ n₃ ℝ,
        |fderiv ℝ (fderiv ℝ (tLinRegReducedObjOrth A B)) M Δ₁ Δ₂| ≤ K_hess * ‖Δ₁‖ * ‖Δ₂‖ := by
  let _ : IsNormableSpace ℝ (Matrix n₃ n₃ ℝ) := instIsNormableSpaceForallOfFinite ℝ
  let e := matFrobIso (n₃ := n₃)
  let eL : Matrix n₃ n₃ ℝ →L[ℝ] EuclideanSpace ℝ (n₃ × n₃) :=
    e.toContinuousLinearEquiv.toContinuousLinearMap
  let eSymmL : EuclideanSpace ℝ (n₃ × n₃) →L[ℝ] Matrix n₃ n₃ ℝ :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let g : EuclideanSpace ℝ (n₃ × n₃) → ℝ := fun x ↦ tLinRegReducedObjOrth A B (e.symm x)
  obtain ⟨hg, hgrad_eq⟩ := hasGradientAt_and_gradient_eq_euclid A B hC
  have hV_open := (isOpen_orthRowScaleNeighborhood n₃).preimage e.symm.continuous
  have hdg := hg.fderiv_of_isOpen (m := ⊤) hV_open le_top
  have hddg := hdg.fderiv_of_isOpen (m := ⊤) hV_open le_top
  have hgrad_g : ContDiffOn ℝ ⊤ (gradient g) (e.symm ⁻¹' orthRowScaleNeighborhood n₃) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (n₃ × n₃))).symm.contDiff.comp_contDiffOn hdg
  have hdgrad_g := hgrad_g.fderiv_of_isOpen (m := ⊤) hV_open le_top
  have hK_im : IsCompact (e '' (Matrix.orthogonalGroup n₃ ℝ : Set (Matrix n₃ n₃ ℝ))) :=
    (Matrix.stiefelMatrixSet_square_eq_orthogonalGroup n₃ ▸
      Matrix.isCompact_stiefelMatrixSet n₃ n₃).image e.continuous
  have hsub_V : e '' (Matrix.orthogonalGroup n₃ ℝ : Set (Matrix n₃ n₃ ℝ)) ⊆
      e.symm ⁻¹' orthRowScaleNeighborhood n₃ := by
    rintro _ ⟨M, hM, rfl⟩; change e.symm (e M) ∈ orthRowScaleNeighborhood n₃
    rw [e.symm_apply_apply]; exact orthogonalGroup_subset_orthRowScaleNeighborhood n₃ hM
  obtain ⟨B₁, hB₁⟩ := hK_im.exists_bound_of_continuousOn
    (continuous_norm.comp_continuousOn (hdgrad_g.continuousOn.mono hsub_V))
  obtain ⟨B₂, hB₂⟩ := hK_im.exists_bound_of_continuousOn
    (continuous_norm.comp_continuousOn (hddg.continuousOn.mono hsub_V))
  set C₀ : ℝ := max (max B₁ B₂) 0; have hC₀_nn : 0 ≤ C₀ := le_max_right _ 0
  set K_hess : ℝ := (Fintype.card n₃ : ℝ) * C₀ + C₀
  refine ⟨K_hess, by positivity, fun M hM ↦ ?_⟩; intro H
  have hx_im : e M ∈ e '' (Matrix.orthogonalGroup n₃ ℝ : Set (Matrix n₃ n₃ ℝ)) := ⟨M, hM, rfl⟩
  have hx_nhds := hV_open.mem_nhds (hsub_V hx_im)
  have hM_nhds := (isOpen_orthRowScaleNeighborhood n₃).mem_nhds
    (orthogonalGroup_subset_orthRowScaleNeighborhood n₃ hM)
  have hb₁ := hB₁ (e M) hx_im; rw [Real.norm_eq_abs] at hb₁
  have hb₂ := hB₂ (e M) hx_im; rw [Real.norm_eq_abs] at hb₂
  have hdgrad_le : ‖fderiv ℝ (gradient g) (e M)‖ ≤ C₀ :=
    (le_abs_self _).trans (hb₁.trans ((le_max_left B₁ B₂).trans (le_max_left _ 0)))
  have hddg_le : ‖fderiv ℝ (fderiv ℝ g) (e M)‖ ≤ C₀ :=
    (le_abs_self _).trans (hb₂.trans ((le_max_right B₁ B₂).trans (le_max_left _ 0)))
  let H_cand : Matrix.FrobeniusEnd n₃ := eSymmL.comp ((fderiv ℝ (gradient g) (e M)).comp eL)
  have hH_eq : H = H_cand := by
    have hev : gradient (tLinRegReducedObjOrth A B) =ᶠ[𝓝 M] fun N ↦ eSymmL (gradient g (eL N)) :=
      Filter.eventually_of_mem hM_nhds fun N hN ↦ (hgrad_eq N hN).2
    have hg_at := ((hgrad_g.contDiffAt hx_nhds).differentiableAt (by decide)).hasFDerivAt
    have hcomp : HasFDerivAt (fun N ↦ eSymmL (gradient g (eL N))) H_cand M :=
      eSymmL.hasFDerivAt.comp M (hg_at.comp M eL.hasFDerivAt)
    exact (hcomp.congr_of_eventuallyEq hev).fderiv
  have hH_op : ‖H‖ ≤ C₀ := by
    rw [hH_eq]; refine ContinuousLinearMap.opNorm_le_bound _ hC₀_nn fun Δ ↦ ?_
    change ‖e.symm (fderiv ℝ (gradient g) (e M) (e Δ))‖ ≤ C₀ * ‖Δ‖; rw [e.symm.norm_map]
    exact ((fderiv ℝ (gradient g) (e M)).le_opNorm (e Δ)).trans
      ((mul_le_mul_of_nonneg_right hdgrad_le (norm_nonneg _)).trans_eq (by rw [e.norm_map]))
  have hH_frob : ‖frobEndVecMatrix H‖ ≤ (Fintype.card n₃ : ℝ) * C₀ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [← sq]
    calc ∑ p : n₃ × n₃, ∑ q : n₃ × n₃, (frobEndVecMatrix H p q) ^ 2
        = ∑ q : n₃ × n₃, ∑ p : n₃ × n₃, (H (matUnitBasis q.2 q.1) p.2 p.1) ^ 2 := Finset.sum_comm
      _ = ∑ q : n₃ × n₃, ‖H (matUnitBasis q.2 q.1)‖ ^ 2 := Finset.sum_congr rfl fun q _ ↦ by
          rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
            Fintype.sum_prod_type, Finset.sum_comm]; simp_rw [sq]
      _ ≤ ∑ _ : n₃ × n₃, C₀ ^ 2 := Finset.sum_le_sum fun q _ ↦ by
          have hu : ‖matUnitBasis q.2 q.1‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by
            rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
            simp [matUnitBasis, mul_ite])
          exact pow_le_pow_left₀ (norm_nonneg _) ((H.le_opNorm _).trans
            ((mul_le_mul hH_op hu (norm_nonneg _) hC₀_nn).trans_eq (mul_one C₀))) 2
      _ = ((Fintype.card n₃ : ℝ) * C₀) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]; push_cast; ring
  have hC₀_le : C₀ ≤ K_hess := by
    dsimp only [K_hess]; linarith [mul_nonneg (Nat.cast_nonneg (Fintype.card n₃)) hC₀_nn]
  refine ⟨hH_op.trans hC₀_le, hH_frob.trans (by dsimp only [K_hess]; linarith), fun Δ₁ Δ₂ ↦ ?_⟩
  let compE :=
    (ContinuousLinearMap.compL ℝ (Matrix n₃ n₃ ℝ) (EuclideanSpace ℝ (n₃ × n₃)) ℝ).flip eL
  have hfeq : tLinRegReducedObjOrth A B = fun N ↦ g (eL N) :=
    funext fun N ↦ by change _ = tLinRegReducedObjOrth A B (e.symm (e N)); rw [e.symm_apply_apply]
  have hdf_ev : fderiv ℝ (tLinRegReducedObjOrth A B) =ᶠ[𝓝 M] fun N ↦ compE (fderiv ℝ g (eL N)) :=
    Filter.eventually_of_mem hM_nhds fun N hN ↦ by
      have hNx : eL N ∈ e.symm ⁻¹' orthRowScaleNeighborhood n₃ := by
        change e.symm (e N) ∈ orthRowScaleNeighborhood n₃; rw [e.symm_apply_apply]; exact hN
      have hgN := ((hg.contDiffAt (hV_open.mem_nhds hNx)).differentiableAt (by decide)).hasFDerivAt
      rw [hfeq]; exact (hgN.comp N eL.hasFDerivAt).fderiv
  have hddg_at := ((hdg.contDiffAt hx_nhds).differentiableAt (by decide)).hasFDerivAt
  have hdd_conn : HasFDerivAt (fun N ↦ compE (fderiv ℝ g (eL N)))
      (compE.comp ((fderiv ℝ (fderiv ℝ g) (e M)).comp eL)) M :=
    compE.hasFDerivAt.comp M (hddg_at.comp M eL.hasFDerivAt)
  have hdd_eq := (hdd_conn.congr_of_eventuallyEq hdf_ev).fderiv
  have happ : fderiv ℝ (fderiv ℝ (tLinRegReducedObjOrth A B)) M Δ₁ Δ₂ =
      fderiv ℝ (fderiv ℝ g) (e M) (e Δ₁) (e Δ₂) := by rw [hdd_eq]; rfl
  rw [happ, ← Real.norm_eq_abs]
  exact ((fderiv ℝ (fderiv ℝ g) (e M) (e Δ₁)).le_opNorm (e Δ₂)).trans
    ((mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ g) (e M)).le_opNorm (e Δ₁))
      (norm_nonneg _)).trans (by
      rw [e.norm_map, e.norm_map]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hddg_le.trans hC₀_le) (norm_nonneg _)) (norm_nonneg _)))

/-- **Uniform Riemannian Hessian operator-norm bound** on `Matrix.orthogonalGroup n₃ ℝ`. -/
theorem exists_bound_riemannianHessian_tLinRegReducedObj
    (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ) (B : TubalArray (Fin n₁) n₂ n₃ ℝ)
    (hC : ∃ C : ℝ, ∀ Q ∈ Matrix.orthogonalGroup n₃ ℝ, (A.starMPinv Q).starMOpNorm Q ≤ C) :
    ∃ K_riem : ℝ, 0 ≤ K_riem ∧ ∀ M ∈ Matrix.orthogonalGroup n₃ ℝ,
      ∀ Δ₁ ∈ Matrix.stiefelTangentSubspace M, ∀ Δ₂ ∈ Matrix.stiefelTangentSubspace M,
        |Matrix.orthogonalRiemannianHessBilin M (tLinRegEuclideanGrad A B M)
          (fderiv ℝ (gradient (tLinRegReducedObjOrth A B)) M) Δ₁ Δ₂| ≤ K_riem * ‖Δ₁‖ * ‖Δ₂‖ := by
  obtain ⟨K_H, hKH_nn, hK_H⟩ := exists_bound_euclideanHessian_tLinRegReducedObjOrth A B hC
  obtain ⟨K_G, hKG_nn, hK_G⟩ := exists_norm_tLinRegEuclideanGrad_le A B hC
  refine ⟨K_H + K_G, add_nonneg hKH_nn hKG_nn, fun M hM Δ₁ _ Δ₂ _ ↦ ?_⟩
  exact (Matrix.abs_orthogonalRiemannianHessBilin_le hM (tLinRegEuclideanGrad A B M)
    (fderiv ℝ (gradient (tLinRegReducedObjOrth A B)) M) Δ₁ Δ₂).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add (hK_H M hM).1 (hK_G M hM)) (norm_nonneg Δ₁))
      (norm_nonneg Δ₂))

end UniformHessianBounds
end VectorizedGradAndHessian
end SmoothnessAndHessian

/-! ### 3. Lipschitz Continuity of `grad Φ̄_reg`, RGD Convergence, & Domain Witnesses (Sec. 3.6) -/

section ConvergenceAndWitnesses
section LipschitzAndConvergence
variable {n₁ p : ℕ} {n₂ n₃ : Type*} [Fintype n₂] [Fintype n₃] [DecidableEq n₃]

private lemma contDiffOn_two_and_hasGradientAt_orth (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ)
    (B : TubalArray (Fin n₁) n₂ n₃ ℝ)
    (hC : ∃ C : ℝ, ∀ Q ∈ Matrix.orthogonalGroup n₃ ℝ, (A.starMPinv Q).starMOpNorm Q ≤ C) :
    ContDiffOn ℝ 2 (tLinRegReducedObjOrth A B) (orthRowScaleNeighborhood n₃) ∧
      ∀ M ∈ orthRowScaleNeighborhood n₃,
        HasGradientAt (tLinRegReducedObjOrth A B) (gradient (tLinRegReducedObjOrth A B) M) M := by
  refine ⟨(contDiffOn_tLinRegReducedObjOrth A B hC).of_le le_top, fun M hM ↦ ?_⟩
  obtain ⟨_, hgrad⟩ := hasGradientAt_and_gradient_eq_euclid A B hC
  rw [(hgrad M hM).2]; exact (hgrad M hM).1

/-- `tLinRegRiemannianGrad A B` is Lipschitz continuous on `Matrix.orthogonalGroup n₃ ℝ` under a
uniform `⋆_M`-pseudoinverse operator-norm bound. -/
theorem exists_lipschitz_tLinRegRiemannianGrad (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ)
    (B : TubalArray (Fin n₁) n₂ n₃ ℝ)
    (hC : ∃ C : ℝ, ∀ M ∈ Matrix.orthogonalGroup n₃ ℝ, (A.starMPinv M).starMOpNorm M ≤ C) :
    ∃ L > 0, ∀ M₁ ∈ Matrix.orthogonalGroup n₃ ℝ, ∀ M₂ ∈ Matrix.orthogonalGroup n₃ ℝ,
      ‖tLinRegRiemannianGrad A B M₁ - tLinRegRiemannianGrad A B M₂‖ ≤ L * ‖M₁ - M₂‖ := by
  obtain ⟨hf2, hG⟩ := contDiffOn_two_and_hasGradientAt_orth A B hC
  obtain ⟨L, hL_pos, hLip⟩ := Matrix.exists_lipschitz_orthogonalRiemannianGrad_of_contDiffOn
    (isOpen_orthRowScaleNeighborhood n₃) (orthogonalGroup_subset_orthRowScaleNeighborhood n₃) hf2 hG
  refine ⟨L, hL_pos, fun M₁ hM₁ M₂ hM₂ ↦ ?_⟩; have h1 := hLip M₁ hM₁ M₂ hM₂
  rwa [gradient_tLinRegReducedObjOrth_eq A B hC hM₁, gradient_tLinRegReducedObjOrth_eq A B hC hM₂,
    ← tLinRegRiemannianGrad_def, ← tLinRegRiemannianGrad_def] at h1

/-- Orbit agreement for `Matrix.orthogonalExpRGDSteps` when gradient fields agree on `O_{n₃}`. -/
theorem orthogonalExpRGDSteps_congr_on_orthogonalGroup {G₁ G₂ : Matrix n₃ n₃ ℝ → Matrix n₃ n₃ ℝ}
    (hG : ∀ M ∈ Matrix.orthogonalGroup n₃ ℝ, G₁ M = G₂ M) (α : ℝ) {M₀ : Matrix n₃ n₃ ℝ}
    (hM₀ : M₀ ∈ Matrix.orthogonalGroup n₃ ℝ) (k : ℕ) :
    Matrix.orthogonalExpRGDSteps G₁ α M₀ k = Matrix.orthogonalExpRGDSteps G₂ α M₀ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Matrix.orthogonalExpRGDSteps_succ, Matrix.orthogonalExpRGDSteps_succ, ih,
      hG _ (Matrix.orthogonalExpRGDSteps_mem_orthogonalGroup G₂ α hM₀ m)]

private lemma isOrthogonalArmijoAccepted_iff_of_eq_on_orthogonalGroup
    {f₁ f₂ : Matrix n₃ n₃ ℝ → ℝ} {G₁ G₂ : Matrix n₃ n₃ ℝ → Matrix n₃ n₃ ℝ}
    (hfg : ∀ M ∈ Matrix.orthogonalGroup n₃ ℝ, f₁ M = f₂ M ∧ G₁ M = G₂ M) (σ α : ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    Matrix.IsOrthogonalArmijoAccepted f₁ G₁ σ α M ↔
      Matrix.IsOrthogonalArmijoAccepted f₂ G₂ σ α M := by
  have htan : -(α • Matrix.orthogonalRiemannianGrad M (G₂ M)) ∈
      Matrix.stiefelTangentSubspace M := by
    rw [← Matrix.orthogonalRiemannianGrad_smul_right, ← Matrix.orthogonalRiemannianGrad_neg_right]
    exact Matrix.orthogonalRiemannianGrad_mem_stiefelTangentSubspace hM _
  rw [Matrix.isOrthogonalArmijoAccepted_iff, Matrix.isOrthogonalArmijoAccepted_iff, (hfg M hM).2,
    (hfg M hM).1, (hfg _ (Matrix.orthogonalExpRetr_mem_orthogonalGroup hM htan)).1]

/-- Step-size agreement for `Matrix.orthogonalArmijoStep` when `(f₁, G₁)` and `(f₂, G₂)` agree on
`O_{n₃}`. -/
theorem orthogonalArmijoStep_congr_on_orthogonalGroup
    {f₁ f₂ : Matrix n₃ n₃ ℝ → ℝ} {G₁ G₂ : Matrix n₃ n₃ ℝ → Matrix n₃ n₃ ℝ}
    (hfg : ∀ M ∈ Matrix.orthogonalGroup n₃ ℝ, f₁ M = f₂ M ∧ G₁ M = G₂ M)
    (α₀ β σ : ℝ) {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    Matrix.orthogonalArmijoStep f₁ G₁ α₀ β σ M = Matrix.orthogonalArmijoStep f₂ G₂ α₀ β σ M := by
  have hset : {m : ℕ | Matrix.IsOrthogonalArmijoAccepted f₁ G₁ σ (α₀ * β ^ m) M} =
      {m : ℕ | Matrix.IsOrthogonalArmijoAccepted f₂ G₂ σ (α₀ * β ^ m) M} :=
    Set.ext fun m ↦ isOrthogonalArmijoAccepted_iff_of_eq_on_orthogonalGroup hfg σ (α₀ * β ^ m) hM
  rw [Matrix.orthogonalArmijoStep_def, Matrix.orthogonalArmijoStep_def, hset]

/-- Orbit agreement for `Matrix.orthogonalArmijoRGDSteps` when `(f₁, G₁)` and `(f₂, G₂)` agree on
`O_{n₃}`. -/
theorem orthogonalArmijoRGDSteps_congr_on_orthogonalGroup
    {f₁ f₂ : Matrix n₃ n₃ ℝ → ℝ} {G₁ G₂ : Matrix n₃ n₃ ℝ → Matrix n₃ n₃ ℝ}
    (hfg : ∀ M ∈ Matrix.orthogonalGroup n₃ ℝ, f₁ M = f₂ M ∧ G₁ M = G₂ M)
    (α₀ β σ : ℝ) {M₀ : Matrix n₃ n₃ ℝ} (hM₀ : M₀ ∈ Matrix.orthogonalGroup n₃ ℝ) (k : ℕ) :
    Matrix.orthogonalArmijoRGDSteps f₁ G₁ α₀ β σ M₀ k =
      Matrix.orthogonalArmijoRGDSteps f₂ G₂ α₀ β σ M₀ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hmem := Matrix.orthogonalArmijoRGDSteps_mem_orthogonalGroup f₂ G₂ α₀ β σ hM₀ m
    rw [Matrix.orthogonalArmijoRGDSteps_succ, Matrix.orthogonalArmijoRGDSteps_succ]; dsimp only
    rw [ih, orthogonalArmijoStep_congr_on_orthogonalGroup hfg α₀ β σ hmem, (hfg _ hmem).2]

private lemma isOrthogonalSufficientDecreaseSeq_congr
    {f₁ f₂ : Matrix n₃ n₃ ℝ → ℝ} {G₁ G₂ : Matrix n₃ n₃ ℝ → Matrix n₃ n₃ ℝ} {c : ℝ}
    {seq₁ seq₂ : ℕ → Matrix n₃ n₃ ℝ}
    (hfg : ∀ M ∈ Matrix.orthogonalGroup n₃ ℝ, f₁ M = f₂ M ∧ G₁ M = G₂ M)
    (hseq_eq : ∀ k : ℕ, seq₁ k = seq₂ k)
    (h1 : Matrix.IsOrthogonalSufficientDecreaseSeq f₁ G₁ c seq₁) :
    Matrix.IsOrthogonalSufficientDecreaseSeq f₂ G₂ c seq₂ := by
  rcases h1 with ⟨hc, hmem, hdec⟩; refine ⟨hc, fun k ↦ hseq_eq k ▸ hmem k, fun k ↦ ?_⟩
  have hd := hdec k
  rwa [(hfg _ (hmem (k + 1))).1, (hfg _ (hmem k)).1, (hfg _ (hmem k)).2, hseq_eq (k + 1),
    hseq_eq k] at hd

/-- Global `O(1 / ε²)` fixed-step matrix-exponential RGD stationarity bound on `O_{n₃}`. -/
theorem exists_fixedStep_convergence_tLinReg (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ)
    (B : TubalArray (Fin n₁) n₂ n₃ ℝ)
    (hC : ∃ C : ℝ, ∀ M ∈ Matrix.orthogonalGroup n₃ ℝ, (A.starMPinv M).starMOpNorm M ≤ C) :
    ∃ α_max > 0, ∀ α ∈ Set.Ioo 0 α_max, ∃ c > 0, ∀ M₀ ∈ Matrix.orthogonalGroup n₃ ℝ,
      Matrix.IsOrthogonalSufficientDecreaseSeq (tLinRegReducedObj A B) (tLinRegEuclideanGrad A B) c
        (Matrix.orthogonalExpRGDSteps (tLinRegEuclideanGrad A B) α M₀) ∧
        ∀ {ε : ℝ}, 0 < ε → ∀ {T : ℕ}, ⌈tLinRegReducedObj A B M₀ / (c * ε ^ 2)⌉₊ + 1 ≤ T →
          ∃ k < T, Matrix.orthogonalExpRGDSteps (tLinRegEuclideanGrad A B) α M₀ k ∈
              Matrix.orthogonalGroup n₃ ℝ ∧
            ‖tLinRegRiemannianGrad A B
              (Matrix.orthogonalExpRGDSteps (tLinRegEuclideanGrad A B) α M₀ k)‖ ≤ ε := by
  obtain ⟨hf2, hG⟩ := contDiffOn_two_and_hasGradientAt_orth A B hC
  have hfg (M) (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :=
    And.intro (tLinRegReducedObjOrth_eq_tLinRegReducedObj A B hM)
      (gradient_tLinRegReducedObjOrth_eq A B hC hM)
  obtain ⟨α_max, hα_max, hconv⟩ := Matrix.exists_step_bound_orthogonalExpRGDSteps_of_contDiffOn
    (isOpen_orthRowScaleNeighborhood n₃) (orthogonalGroup_subset_orthRowScaleNeighborhood n₃) hf2 hG
  refine ⟨α_max, hα_max, fun α hα ↦ ?_⟩; obtain ⟨c, hc_pos, hM₀_fn⟩ := hconv α hα
  refine ⟨c, hc_pos, fun M₀ hM₀ ↦ ?_⟩; obtain ⟨hseq_orth, hrate⟩ := hM₀_fn M₀ hM₀
  have horbit := orthogonalExpRGDSteps_congr_on_orthogonalGroup (fun M hM ↦ (hfg M hM).2) α hM₀
  refine ⟨isOrthogonalSufficientDecreaseSeq_congr hfg horbit hseq_orth, fun {ε} hε {T} hT ↦ ?_⟩
  obtain ⟨k, hk_lt, hk_grad⟩ := hrate
    (fun M hM ↦ (hfg M hM).1 ▸ tLinRegReducedObj_nonneg A B M) hε
    (by simpa only [sub_zero, (hfg M₀ hM₀).1] using hT)
  have hk_mem := Matrix.orthogonalExpRGDSteps_mem_orthogonalGroup (tLinRegEuclideanGrad A B) α hM₀ k
  rw [horbit k, (hfg _ hk_mem).2, ← tLinRegRiemannianGrad_def] at hk_grad
  exact ⟨k, hk_lt, hk_mem, hk_grad⟩

/-- Global `O(1 / ε²)` Armijo backtracking RGD stationarity bound on
`Matrix.orthogonalGroup n₃ ℝ`. -/
theorem exists_armijo_convergence_tLinReg (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ)
    (B : TubalArray (Fin n₁) n₂ n₃ ℝ)
    (hC : ∃ C : ℝ, ∀ M ∈ Matrix.orthogonalGroup n₃ ℝ, (A.starMPinv M).starMOpNorm M ≤ C)
    {α₀ β σ : ℝ} (hα₀ : 0 < α₀) (hβ : β ∈ Set.Ioo 0 1) (hσ : σ ∈ Set.Ioo 0 1) :
    ∃ α_min > 0,
      (∀ M ∈ Matrix.orthogonalGroup n₃ ℝ,
        (∃ m : ℕ, Matrix.IsOrthogonalArmijoAccepted (tLinRegReducedObj A B)
          (tLinRegEuclideanGrad A B) σ (α₀ * β ^ m) M) ∧
          α_min ≤ Matrix.orthogonalArmijoStep (tLinRegReducedObj A B)
            (tLinRegEuclideanGrad A B) α₀ β σ M ∧
          Matrix.IsOrthogonalArmijoAccepted (tLinRegReducedObj A B) (tLinRegEuclideanGrad A B) σ
            (Matrix.orthogonalArmijoStep (tLinRegReducedObj A B)
              (tLinRegEuclideanGrad A B) α₀ β σ M) M) ∧
      ∀ M₀ ∈ Matrix.orthogonalGroup n₃ ℝ,
        let M_seq := Matrix.orthogonalArmijoRGDSteps (tLinRegReducedObj A B)
          (tLinRegEuclideanGrad A B) α₀ β σ M₀
        Matrix.IsOrthogonalSufficientDecreaseSeq (tLinRegReducedObj A B)
          (tLinRegEuclideanGrad A B) (σ * α_min) M_seq ∧
          ∀ {ε : ℝ}, 0 < ε → ∀ {T : ℕ},
            ⌈tLinRegReducedObj A B M₀ / ((σ * α_min) * ε ^ 2)⌉₊ + 1 ≤ T →
            ∃ k < T, M_seq k ∈ Matrix.orthogonalGroup n₃ ℝ ∧
              ‖tLinRegRiemannianGrad A B (M_seq k)‖ ≤ ε := by
  obtain ⟨hf2, hG⟩ := contDiffOn_two_and_hasGradientAt_orth A B hC
  have hfg (M) (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :=
    And.intro (tLinRegReducedObjOrth_eq_tLinRegReducedObj A B hM)
      (gradient_tLinRegReducedObjOrth_eq A B hC hM)
  obtain ⟨α_min, hα_min, hpt, hconv⟩ :=
    Matrix.exists_armijo_convergence_orthogonalArmijoRGDSteps_of_contDiffOn
      (isOpen_orthRowScaleNeighborhood n₃) (orthogonalGroup_subset_orthRowScaleNeighborhood n₃)
      hf2 hG hα₀ hβ hσ
  refine ⟨α_min, hα_min, fun M hM ↦ ?_, fun M₀ hM₀ ↦ ?_⟩
  · obtain ⟨⟨m, hm⟩, hstep_ge, hacc⟩ := hpt M hM
    have hstep_eq := orthogonalArmijoStep_congr_on_orthogonalGroup hfg α₀ β σ hM
    exact ⟨⟨m, (isOrthogonalArmijoAccepted_iff_of_eq_on_orthogonalGroup hfg σ
      (α₀ * β ^ m) hM).mp hm⟩, hstep_eq ▸ hstep_ge,
      (isOrthogonalArmijoAccepted_iff_of_eq_on_orthogonalGroup hfg σ _ hM).mp (hstep_eq ▸ hacc)⟩
  · dsimp only; obtain ⟨hseq_orth, hrate⟩ := hconv M₀ hM₀
    have horbit := orthogonalArmijoRGDSteps_congr_on_orthogonalGroup hfg α₀ β σ hM₀
    refine ⟨isOrthogonalSufficientDecreaseSeq_congr hfg horbit hseq_orth, fun {ε} hε {T} hT ↦ ?_⟩
    obtain ⟨k, hk_lt, hk_grad⟩ := hrate
      (fun M hM ↦ (hfg M hM).1 ▸ tLinRegReducedObj_nonneg A B M) hε
      (by simpa only [sub_zero, (hfg M₀ hM₀).1] using hT)
    have hk_mem := Matrix.orthogonalArmijoRGDSteps_mem_orthogonalGroup (tLinRegReducedObj A B)
      (tLinRegEuclideanGrad A B) α₀ β σ hM₀ k
    rw [horbit k, (hfg _ hk_mem).2, ← tLinRegRiemannianGrad_def] at hk_grad
    exact ⟨k, hk_lt, hk_mem, hk_grad⟩

end LipschitzAndConvergence

section DomainWitnesses

/-- Unconditional Lipschitz `tLinRegRiemannianGrad` on `boundedPinvExampleTensor` (`2 × 2 × 2`). -/
theorem exists_lipschitz_tLinRegRiemannianGrad_boundedPinvExampleTensor
    {n₂ : Type*} [Fintype n₂] (B : TubalArray (Fin 2) n₂ (Fin 2) ℝ) :
    ∃ L > 0, ∀ M₁ ∈ Matrix.orthogonalGroup (Fin 2) ℝ, ∀ M₂ ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
      ‖tLinRegRiemannianGrad boundedPinvExampleTensor B M₁ -
          tLinRegRiemannianGrad boundedPinvExampleTensor B M₂‖ ≤ L * ‖M₁ - M₂‖ := by
  obtain ⟨C, _, hC⟩ := exists_bound_starMOpNorm_starMPinv_boundedPinvExampleTensor
  exact exists_lipschitz_tLinRegRiemannianGrad boundedPinvExampleTensor B ⟨C, hC⟩

/-- Unconditional Armijo `O(1 / ε²)` RGD convergence on `boundedPinvExampleTensor` (`2 × 2 × 2`). -/
theorem exists_armijo_convergence_tLinReg_boundedPinvExampleTensor
    {n₂ : Type*} [Fintype n₂] (B : TubalArray (Fin 2) n₂ (Fin 2) ℝ)
    {α₀ β σ : ℝ} (hα₀ : 0 < α₀) (hβ : β ∈ Set.Ioo 0 1) (hσ : σ ∈ Set.Ioo 0 1) :
    ∃ α_min > 0,
      (∀ M ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
        (∃ m : ℕ, Matrix.IsOrthogonalArmijoAccepted (tLinRegReducedObj boundedPinvExampleTensor B)
          (tLinRegEuclideanGrad boundedPinvExampleTensor B) σ (α₀ * β ^ m) M) ∧
          α_min ≤ Matrix.orthogonalArmijoStep (tLinRegReducedObj boundedPinvExampleTensor B)
            (tLinRegEuclideanGrad boundedPinvExampleTensor B) α₀ β σ M) ∧
      ∀ M₀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
        let M_seq := Matrix.orthogonalArmijoRGDSteps (tLinRegReducedObj boundedPinvExampleTensor B)
          (tLinRegEuclideanGrad boundedPinvExampleTensor B) α₀ β σ M₀
        Matrix.IsOrthogonalSufficientDecreaseSeq (tLinRegReducedObj boundedPinvExampleTensor B)
          (tLinRegEuclideanGrad boundedPinvExampleTensor B) (σ * α_min) M_seq ∧
          ∀ {ε : ℝ}, 0 < ε → ∀ {T : ℕ},
            ⌈tLinRegReducedObj boundedPinvExampleTensor B M₀ / ((σ * α_min) * ε ^ 2)⌉₊ + 1 ≤ T →
            ∃ k < T, M_seq k ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
              ‖tLinRegRiemannianGrad boundedPinvExampleTensor B (M_seq k)‖ ≤ ε := by
  obtain ⟨C, _, hC⟩ := exists_bound_starMOpNorm_starMPinv_boundedPinvExampleTensor
  obtain ⟨α_min, hα_min, hpt, hconv⟩ :=
    exists_armijo_convergence_tLinReg boundedPinvExampleTensor B ⟨C, hC⟩ hα₀ hβ hσ
  exact ⟨α_min, hα_min, fun M hM ↦ ⟨(hpt M hM).1, (hpt M hM).2.1⟩, hconv⟩

/-- Unconditional Lipschitz `tLinRegRiemannianGrad` on `(angleExampleTensorA, angleExampleTensorB)`
(`3 × 2 × 2`). -/
theorem exists_lipschitz_tLinRegRiemannianGrad_angleExampleTensor :
    ∃ L > 0, ∀ M₁ ∈ Matrix.orthogonalGroup (Fin 2) ℝ, ∀ M₂ ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
      ‖tLinRegRiemannianGrad angleExampleTensorA angleExampleTensorB M₁ -
          tLinRegRiemannianGrad angleExampleTensorA angleExampleTensorB M₂‖ ≤ L * ‖M₁ - M₂‖ :=
  exists_lipschitz_tLinRegRiemannianGrad angleExampleTensorA angleExampleTensorB
    ⟨Real.sqrt 2, fun _ hM ↦ starMOpNorm_starMPinv_angleExampleTensorA_le hM⟩

/-- Unconditional Armijo `O(1 / ε²)` RGD convergence on `(angleExampleTensorA, angleExampleTensorB)`
(`3 × 2 × 2`). -/
theorem exists_armijo_convergence_tLinReg_angleExampleTensor
    {α₀ β σ : ℝ} (hα₀ : 0 < α₀) (hβ : β ∈ Set.Ioo 0 1) (hσ : σ ∈ Set.Ioo 0 1) :
    ∃ α_min > 0,
      (∀ M ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
        (∃ m : ℕ, Matrix.IsOrthogonalArmijoAccepted
          (tLinRegReducedObj angleExampleTensorA angleExampleTensorB)
          (tLinRegEuclideanGrad angleExampleTensorA angleExampleTensorB) σ (α₀ * β ^ m) M) ∧
          α_min ≤ Matrix.orthogonalArmijoStep
            (tLinRegReducedObj angleExampleTensorA angleExampleTensorB)
            (tLinRegEuclideanGrad angleExampleTensorA angleExampleTensorB) α₀ β σ M) ∧
      ∀ M₀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
        let M_seq := Matrix.orthogonalArmijoRGDSteps
          (tLinRegReducedObj angleExampleTensorA angleExampleTensorB)
          (tLinRegEuclideanGrad angleExampleTensorA angleExampleTensorB) α₀ β σ M₀
        Matrix.IsOrthogonalSufficientDecreaseSeq
          (tLinRegReducedObj angleExampleTensorA angleExampleTensorB)
          (tLinRegEuclideanGrad angleExampleTensorA angleExampleTensorB) (σ * α_min) M_seq ∧
          ∀ {ε : ℝ}, 0 < ε → ∀ {T : ℕ},
            ⌈tLinRegReducedObj angleExampleTensorA angleExampleTensorB M₀ /
                ((σ * α_min) * ε ^ 2)⌉₊ + 1 ≤ T →
            ∃ k < T, M_seq k ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
              ‖tLinRegRiemannianGrad angleExampleTensorA angleExampleTensorB (M_seq k)‖ ≤ ε := by
  obtain ⟨α_min, hα_min, hpt, hconv⟩ := exists_armijo_convergence_tLinReg
    angleExampleTensorA angleExampleTensorB
    ⟨Real.sqrt 2, fun _ hM ↦ starMOpNorm_starMPinv_angleExampleTensorA_le hM⟩ hα₀ hβ hσ
  exact ⟨α_min, hα_min, fun M hM ↦ ⟨(hpt M hM).1, (hpt M hM).2.1⟩, hconv⟩

end DomainWitnesses
end ConvergenceAndWitnesses
end Papers.arxiv_2406_06942
