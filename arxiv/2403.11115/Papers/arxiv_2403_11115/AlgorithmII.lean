module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongxia Wang, Yeming Xu, Ziyuan Guo,
   Huanshui Zhang, "Superlinear Optimization Algorithms", arXiv:2403.11115,
   https://arxiv.org/abs/2403.11115. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2403_11115.OptimalControl

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Hessian-Inverse-Free, Difference, and Diagonal-Hessian Algorithms (Sections III.B–C)

This module formalizes Section III.B (Algorithm II and spectral selection) and Section III.C
(Algorithms III and IV) of `arXiv:2403.11115` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_11115.algIIInvDir`, `Papers.arxiv_2403_11115.algIIInvStep`,
  `Papers.arxiv_2403_11115.algIIInvIter`, `Papers.arxiv_2403_11115.algIIRecDir`,
  `Papers.arxiv_2403_11115.algIIStep`, `Papers.arxiv_2403_11115.algIIIter`,
  `Papers.arxiv_2403_11115.algIIRecDir_eq_geomSum`,
  `Papers.arxiv_2403_11115.algIIRecDir_eq_algIIInvDir`,
  `Papers.arxiv_2403_11115.algIIRecDir_of_hessian_zero`,
  `Papers.arxiv_2403_11115.realSpectralRadius_one_sub_mul_lt_one_of_posDef`,
  `Papers.arxiv_2403_11115.algIIIter_quadraticObj_qSuperlinear`,
  `Papers.arxiv_2403_11115.exists_ball_algIIIter_qSuperlinear`,
  `Papers.arxiv_2403_11115.exists_ball_algIIInvIter_qSuperlinear`.
- `Papers.arxiv_2403_11115.backwardGradDiff`, `Papers.arxiv_2403_11115.algIIIDir`,
  `Papers.arxiv_2403_11115.algIIIStep`, `Papers.arxiv_2403_11115.algIIIIter`,
  `Papers.arxiv_2403_11115.algIVDir`, `Papers.arxiv_2403_11115.algIVStep`,
  `Papers.arxiv_2403_11115.algIVIter`,
  `Papers.arxiv_2403_11115.exists_ball_algIVIter_qSuperlinear_of_isDiag`,
  `Papers.arxiv_2403_11115.exists_ball_algIVIter_linear_of_jacobi_lt`.

## Source correspondence

Anchored to `20240125_-_second_-_____.tex` (`arXiv:2403.11115`,
Section III.B `\eqref{forwitem}`–`\eqref{hatgkm}`, and Section III.C
`\eqref{diaite}`–`\eqref{tildegk}`).

## Formalization Notes

- **Section III.B (`\label{thmmain}`, `\eqref{conrate3}`)**: non-quadratic $C^2$ objectives omit
  $\nabla f(x_k) - H(x_k)(x_k - x_*)$ and local initialization; `\eqref{conrate3}` holds on
  `quadraticObj`, while $C^2$ objectives converge locally Q-superlinearly.
- **Section III.C (`\eqref{diaite}`–`\eqref{tildegk}`)**: for $n \ge 2$, the outer-product formula
  $[D_1(x_k)]_{i,j} = (\nabla f_i(x_k) - \nabla f_i(x_{k-1})) / (x_{j,k} - x_{j,k-1})$ has rank
  $\le 1$; for Algorithm IV with non-diagonal $H(x_*)$, residual $I - \Lambda(x_*)^{-1} H(x_*)$
  yields local `Matrix.weightedNorm (Optimization.hessianMatrix f xStar).varDiag` Q-linear and
  Euclidean R-linear convergence when $\rho(I - \Lambda(x_*)^{-1} H(x_*)) < r < 1$.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators Gradient InnerProductSpace NNReal ENNReal ContDiff

namespace Papers.arxiv_2403_11115

/-! ### 1. Matrix, Euclidean CLM, and Geometric Series Helpers -/
private lemma toEuclideanCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin.toContinuousLinearMap v = WithLp.toLp 2 (A *ᵥ v.ofLp) := rfl
private lemma inner_toEuclideanLinCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, A.toEuclideanLin.toContinuousLinearMap y⟫_ℝ = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) :=
  Matrix.inner_toEuclideanCLM A x y
private noncomputable abbrev toEuclideanCLMHom {n : ℕ} :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  (LinearMap.toContinuousLinearMap :
    (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] _).toLinearMap.comp
    (Matrix.toEuclideanLin : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] _).toLinearMap
private lemma continuous_toEuclideanCLM {n : ℕ} :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.toEuclideanLin.toContinuousLinearMap) :=
  toEuclideanCLMHom.continuous_of_finiteDimensional.congr fun _ ↦ rfl
private lemma toEuclideanCLM_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A * B).toEuclideanLin.toContinuousLinearMap =
      A.toEuclideanLin.toContinuousLinearMap.comp B.toEuclideanLin.toContinuousLinearMap := by
  ext v i; simp [toEuclideanCLM_apply, mulVec_mulVec]
private lemma tendsto_toEuclideanCLM_sub_self {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Astar : Matrix (Fin n) (Fin n) ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA_cont : Tendsto A (𝓝 xStar) (𝓝 Astar)) :
    Tendsto (fun x ↦ (A x - Astar).toEuclideanLin.toContinuousLinearMap) (𝓝 xStar) (𝓝 0) := by
  rw [show (fun x ↦ (A x - Astar).toEuclideanLin.toContinuousLinearMap) = fun x ↦
    (A x).toEuclideanLin.toContinuousLinearMap - Astar.toEuclideanLin.toContinuousLinearMap from
    funext fun x ↦ map_sub toEuclideanCLMHom (A x) Astar,
    ← sub_self Astar.toEuclideanLin.toContinuousLinearMap]
  exact ((continuous_toEuclideanCLM.tendsto Astar).comp hA_cont).sub tendsto_const_nhds
private lemma continuousAt_finset_range_succ {α β : Type*} [TopologicalSpace α] [AddCommMonoid α]
    [ContinuousAdd α] [TopologicalSpace β] (F : ℕ → β → α) (x : β)
    (hF : ∀ i : ℕ, ContinuousAt (F i) x) (k : ℕ) :
    ContinuousAt (fun y ↦ ∑ i ∈ Finset.range (k + 1), F i y) x := by
  induction k with | zero => simpa using hF 0 | succ k ih =>
    rw [show (fun y ↦ ∑ i ∈ Finset.range (k + 1 + 1), F i y) =
      fun y ↦ (∑ i ∈ Finset.range (k + 1), F i y) + F (k + 1) y from
      funext fun y ↦ Finset.sum_range_succ _ _]; exact ih.add (hF (k + 1))
private lemma opNorm_pow_le_opNorm_pow {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (m : ℕ) : ‖L ^ m‖ ≤ ‖L‖ ^ m := by
  induction m with
  | zero => simpa only [pow_zero] using ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)
  | succ m ih => rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def]; exact
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg L))
private lemma matrix_one_sub_pow_eq_sum_sub {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    1 - G ^ (k + 1) = ∑ i ∈ Finset.range (k + 1), (G ^ i - G ^ (i + 1)) := by
  induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ← ih]; abel
private lemma one_sub_pow_eq_geomSum_mul {n : ℕ} (M H : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    1 - (1 - M * H) ^ (k + 1) = (∑ i ∈ Finset.range (k + 1), (1 - M * H) ^ i * M) * H := by
  set G := 1 - M * H
  rw [show (∑ i ∈ Finset.range (k + 1), G ^ i * M) * H =
      ∑ i ∈ Finset.range (k + 1), (G ^ i - G ^ (i + 1)) by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_assoc, show M * H = 1 - G by simp [G], Matrix.mul_sub,
      Matrix.mul_one, ← pow_succ], matrix_one_sub_pow_eq_sum_sub G k]
private lemma recDir_eq_geomSum_vec {n : ℕ} (M A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
    (seq : ℕ → EuclideanSpace ℝ (Fin n)) (h0 : seq 0 = WithLp.toLp 2 (M *ᵥ g))
    (hs : ∀ j, seq (j + 1) = WithLp.toLp 2 (M *ᵥ g + (1 - M * A) *ᵥ (seq j).ofLp)) (k : ℕ) :
    seq k = WithLp.toLp 2 ((∑ i ∈ Finset.range (k + 1), (1 - M * A) ^ i * M) *ᵥ g) := by
  apply WithLp.ofLp_injective 2
  induction k with | zero => simp [h0] | succ k ih =>
    rw [congr_arg WithLp.ofLp (hs k), ih]
    have hmul : (1 - M * A) *ᵥ ((∑ i ∈ Finset.range (k + 1), (1 - M * A) ^ i * M) *ᵥ g) =
        ∑ i ∈ Finset.range (k + 1), ((1 - M * A) ^ (i + 1) * M) *ᵥ g := by
      rw [sum_mulVec, mulVec_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
    change M *ᵥ g + (1 - M * A) *ᵥ ((∑ i ∈ Finset.range (k + 1), (1 - M * A) ^ i * M) *ᵥ g) = _
    rw [hmul, sum_mulVec, Finset.sum_range_succ' (n := k + 1), pow_zero, Matrix.one_mul, add_comm]
private lemma recDir_eq_closedForm_aux {n : ℕ} {M A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (g : Fin n → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (1 - M * A) ^ i * M) *ᵥ g =
      ((1 - (1 - M * A) ^ (k + 1)) * A⁻¹) *ᵥ g := by
  rw [show ∑ i ∈ Finset.range (k + 1), (1 - M * A) ^ i * M = (1 - (1 - M * A) ^ (k + 1)) * A⁻¹ by
    rw [one_sub_pow_eq_geomSum_mul, Matrix.mul_assoc,
      mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), Matrix.mul_one]]

/-! ### 2. Section III.B: Algorithm II and Remark 1 Equivalences -/

section AlgorithmII

/-- Closed-form Algorithm II search direction $[I - (I - M H(x))^{k+1}] H(x)^{-1} \nabla f(x)$. -/
noncomputable def algIIInvDir {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (((1 - (1 - M * Optimization.hessianMatrix f x) ^ (k + 1)) *
    (Optimization.hessianMatrix f x)⁻¹) *ᵥ (∇ f x).ofLp)

/-- Definitional expansion of `algIIInvDir`. -/
theorem algIIInvDir_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    algIIInvDir f M k x = WithLp.toLp 2 (((1 - (1 - M * Optimization.hessianMatrix f x) ^ (k + 1)) *
      (Optimization.hessianMatrix f x)⁻¹) *ᵥ (∇ f x).ofLp) := rfl

/-- Closed-form Algorithm II step $x - [I - (I - M H(x))^{k+1}] H(x)^{-1} \nabla f(x)$. -/
noncomputable def algIIInvStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := x - algIIInvDir f M k x

/-- Definitional expansion of `algIIInvStep`. -/
theorem algIIInvStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : algIIInvStep f M k x = x - algIIInvDir f M k x := rfl

/-- Closed-form Algorithm II outer iteration sequence initialized at `x₀`. -/
noncomputable def algIIInvIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀ | k + 1 => algIIInvStep f M k (algIIInvIter f M x₀ k)

/-- Definitional recursion characterization of `algIIInvIter`. -/
theorem algIIInvIter_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : algIIInvIter f M x₀ k = match k with
      | 0 => x₀ | j + 1 => algIIInvStep f M j (algIIInvIter f M x₀ j) := by cases k <;> rfl

/-- Initial iterate `k = 0` of `algIIInvIter`. -/
@[simp, grind =] theorem algIIInvIter_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    algIIInvIter f M x₀ 0 = x₀ := rfl

/-- Inductive step `k + 1` of `algIIInvIter`. -/
@[simp, grind =] theorem algIIInvIter_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algIIInvIter f M x₀ (k + 1) = algIIInvStep f M k (algIIInvIter f M x₀ k) := rfl

/-- Hessian-inverse-free inner recurrence $\hat g_k(x)$ for Algorithm II. -/
noncomputable def algIIRecDir {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => WithLp.toLp 2 (M *ᵥ (∇ f x).ofLp)
  | k + 1 => WithLp.toLp 2
      (M *ᵥ (∇ f x).ofLp + (1 - M * Optimization.hessianMatrix f x) *ᵥ (algIIRecDir f M x k).ofLp)

/-- Definitional recursion characterization of `algIIRecDir`. -/
theorem algIIRecDir_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) : algIIRecDir f M x k = match k with
      | 0 => WithLp.toLp 2 (M *ᵥ (∇ f x).ofLp)
      | j + 1 => WithLp.toLp 2 (M *ᵥ (∇ f x).ofLp + (1 - M * Optimization.hessianMatrix f x) *ᵥ
          (algIIRecDir f M x j).ofLp) := by cases k <;> rfl

/-- Base case `k = 0` of `algIIRecDir`. -/
@[simp, grind =] theorem algIIRecDir_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    algIIRecDir f M x 0 = WithLp.toLp 2 (M *ᵥ (∇ f x).ofLp) := rfl

/-- Inductive step `k + 1` of `algIIRecDir`. -/
@[simp, grind =] theorem algIIRecDir_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algIIRecDir f M x (k + 1) = WithLp.toLp 2 (M *ᵥ (∇ f x).ofLp +
      (1 - M * Optimization.hessianMatrix f x) *ᵥ (algIIRecDir f M x k).ofLp) := rfl

/-- Hessian-inverse-free Algorithm II step $x - \hat g_k(x)$. -/
noncomputable def algIIStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := x - algIIRecDir f M x k

/-- Definitional expansion of `algIIStep`. -/
theorem algIIStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : algIIStep f M k x = x - algIIRecDir f M x k := rfl

/-- Hessian-inverse-free Algorithm II outer iteration sequence initialized at `x₀`. -/
noncomputable def algIIIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀ | k + 1 => algIIStep f M k (algIIIter f M x₀ k)

/-- Definitional recursion characterization of `algIIIter`. -/
theorem algIIIter_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : algIIIter f M x₀ k = match k with
      | 0 => x₀ | j + 1 => algIIStep f M j (algIIIter f M x₀ j) := by cases k <;> rfl

/-- Initial iterate `k = 0` of `algIIIter`. -/
@[simp, grind =] theorem algIIIter_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    algIIIter f M x₀ 0 = x₀ := rfl

/-- Inductive step `k + 1` of `algIIIter`. -/
@[simp, grind =] theorem algIIIter_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algIIIter f M x₀ (k + 1) = algIIStep f M k (algIIIter f M x₀ k) := rfl

/-- Unconditional geometric matrix-series representation of `algIIRecDir`. -/
theorem algIIRecDir_eq_geomSum {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algIIRecDir f M x k = WithLp.toLp 2 ((∑ i ∈ Finset.range (k + 1),
      (1 - M * Optimization.hessianMatrix f x) ^ i * M) *ᵥ (∇ f x).ofLp) :=
  recDir_eq_geomSum_vec M (Optimization.hessianMatrix f x) (∇ f x).ofLp
    (algIIRecDir f M x) rfl (fun _ ↦ rfl) k

/-- Equivalence of `algIIRecDir` and `algIIInvDir` when `hessianMatrix f x` is invertible. -/
theorem algIIRecDir_eq_algIIInvDir {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (M : Matrix (Fin n) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hH : IsUnit (Optimization.hessianMatrix f x)) (k : ℕ) :
    algIIRecDir f M x k = algIIInvDir f M k x := by
  rw [algIIRecDir_eq_geomSum, algIIInvDir_def, recDir_eq_closedForm_aux hH (∇ f x).ofLp k]

/-- Equivalence of `algIIStep` and `algIIInvStep` when `hessianMatrix f x` is invertible. -/
theorem algIIStep_eq_algIIInvStep {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (M : Matrix (Fin n) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hH : IsUnit (Optimization.hessianMatrix f x)) (k : ℕ) :
    algIIStep f M k x = algIIInvStep f M k x := by
  rw [algIIStep_def, algIIInvStep_def, algIIRecDir_eq_algIIInvDir M hH k]

/-- When `hessianMatrix f x = 0`, `algIIRecDir` equals `((k : ℝ) + 1) • (M *ᵥ ∇ f x)`. -/
theorem algIIRecDir_of_hessian_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (M : Matrix (Fin n) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hH0 : Optimization.hessianMatrix f x = 0) (k : ℕ) :
    algIIRecDir f M x k = ((k : ℝ) + 1) • WithLp.toLp 2 (M *ᵥ (∇ f x).ofLp) := by
  rw [algIIRecDir_eq_geomSum, hH0, Matrix.mul_zero, sub_zero]
  apply WithLp.ofLp_injective 2; rw [sum_mulVec]
  simp only [one_pow, Matrix.one_mul, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one, WithLp.ofLp_smul]

/-- At a stationary point (`∇ f xStar = 0`), `algIIRecDir f M xStar k = 0`. -/
@[simp, grind =] theorem algIIRecDir_eq_zero_of_grad_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (M : Matrix (Fin n) (Fin n) ℝ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hgrad : ∇ f xStar = 0) (k : ℕ) :
    algIIRecDir f M xStar k = 0 := by simp [algIIRecDir_eq_geomSum, hgrad]

/-- At a stationary point (`∇ f xStar = 0`), `algIIInvDir f M k xStar = 0`. -/
@[simp, grind =] theorem algIIInvDir_eq_zero_of_grad_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (M : Matrix (Fin n) (Fin n) ℝ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hgrad : ∇ f xStar = 0) (k : ℕ) :
    algIIInvDir f M k xStar = 0 := by simp [algIIInvDir_def, hgrad]

/-- Every stationary point (`∇ f xStar = 0`) is a fixed point of `algIIIter`. -/
theorem algIIIter_fixed_of_grad_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (M : Matrix (Fin n) (Fin n) ℝ) {xStar : EuclideanSpace ℝ (Fin n)} (hgrad : ∇ f xStar = 0)
    (k : ℕ) : algIIIter f M xStar k = xStar := by
  induction k with | zero => rfl | succ k ih => simp [algIIIter_succ, ih, algIIStep_def, hgrad]
private lemma hasFDerivAt_matFamily_apply_grad_at_stationary {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f xStar) (hgrad : ∇ f xStar = 0)
    (hA_cont : ContinuousAt A xStar) :
    HasFDerivAt (fun x ↦ WithLp.toLp 2 (A x *ᵥ (∇ f x).ofLp))
      (A xStar * Optimization.hessianMatrix f xStar).toEuclideanLin.toContinuousLinearMap
      xStar := by
  set Hstar := Optimization.hessianMatrix f xStar; set Astar := A xStar
  have hderiv := hasFDerivAt_gradient_of_contDiffAt hf
  change HasFDerivAt (fun x ↦ (A x).toEuclideanLin.toContinuousLinearMap (∇ f x)) _ xStar
  rw [hasFDerivAt_iff_isLittleO]
  have h_o1 := (Astar.toEuclideanLin.toContinuousLinearMap.isBigO_comp _ _).trans_isLittleO
    (by simpa [hgrad] using hderiv.isLittleO :
      (fun x ↦ ∇ f x - Hstar.toEuclideanLin.toContinuousLinearMap (x - xStar)) =o[𝓝 xStar] _)
  have h_o2 : (fun x ↦ ((A x).toEuclideanLin.toContinuousLinearMap -
        Astar.toEuclideanLin.toContinuousLinearMap) (∇ f x)) =o[𝓝 xStar] fun x ↦ x - xStar := by
    have hdiff_zero :=
      tendsto_sub_nhds_zero_iff.mpr (continuous_toEuclideanCLM.continuousAt.comp hA_cont)
    rw [Asymptotics.isLittleO_iff]; intro c hc
    obtain ⟨C, hC_pos, hC_with⟩ :=
      ((by simpa [hgrad] using hderiv.isBigO_sub : (∇ f) =O[𝓝 xStar] fun x ↦ x - xStar)).exists_pos
    filter_upwards [hC_with.bound, ((tendsto_zero_iff_norm_tendsto_zero.mp hdiff_zero).eventually
      (Iio_mem_nhds (div_pos hc hC_pos))).mono fun _ hx ↦ hx.le] with x hxC hxS
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hxS hxC (norm_nonneg _)
      (div_pos hc hC_pos).le)).trans_eq (by field_simp [hC_pos.ne'])
  refine (h_o2.add h_o1).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [hgrad, map_zero, sub_zero, toEuclideanCLM_mul]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]; abel

/-- Fréchet derivative of `algIIRecDir f M · k` at a stationary point `xStar`. -/
theorem hasFDerivAt_algIIRecDir_at_stationary {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (M : Matrix (Fin n) (Fin n) ℝ) {xStar : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f xStar)
    (hgrad : ∇ f xStar = 0) (k : ℕ) :
    HasFDerivAt (fun x ↦ algIIRecDir f M x k) (1 - (1 - M * Optimization.hessianMatrix f xStar) ^
      (k + 1)).toEuclideanLin.toContinuousLinearMap xStar := by
  have hfd := hasFDerivAt_matFamily_apply_grad_at_stationary hf hgrad
    (continuousAt_finset_range_succ (fun i x ↦ (1 - M * Optimization.hessianMatrix f x) ^ i * M)
      xStar (fun i ↦ ((continuousAt_const.sub (continuousAt_const.mul
        (continuousAt_hessianMatrix_of_contDiffAt hf))).pow i).mul continuousAt_const) k)
  rw [← one_sub_pow_eq_geomSum_mul M (Optimization.hessianMatrix f xStar) k] at hfd
  exact hfd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ algIIRecDir_eq_geomSum f M x k)

/-- Fréchet derivative of closed-form `algIIInvDir f M k` at a stationary point `xStar` where
`Optimization.hessianMatrix f xStar` is invertible. -/
theorem hasFDerivAt_algIIInvDir_at_stationary {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (M : Matrix (Fin n) (Fin n) ℝ) {xStar : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f xStar)
    (hgrad : ∇ f xStar = 0) (hH : IsUnit (Optimization.hessianMatrix f xStar)) (k : ℕ) :
    HasFDerivAt (fun x ↦ algIIInvDir f M k x) (1 - (1 - M * Optimization.hessianMatrix f xStar) ^
      (k + 1)).toEuclideanLin.toContinuousLinearMap xStar := by
  have hdet_ne : (Optimization.hessianMatrix f xStar).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Optimization.hessianMatrix f xStar).isUnit_iff_isUnit_det.mp hH)
  refine (hasFDerivAt_algIIRecDir_at_stationary M hf hgrad k).congr_of_eventuallyEq ?_
  filter_upwards [((continuous_id.matrix_det.tendsto _).comp
    (continuousAt_hessianMatrix_of_contDiffAt hf)).eventually_ne hdet_ne] with x hx
  exact (algIIRecDir_eq_algIIInvDir M ((Optimization.hessianMatrix f x).isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr hx)) k).symm

end AlgorithmII

/-! ### 3. Section III.B Remark 2: Spectral Selection Criterion -/

section SpectralSelection
private lemma opNorm_covSqrt_sq_le_opNorm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ‖(Matrix.covSqrt M).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  set B := (Matrix.covSqrt M).toEuclideanLin.toContinuousLinearMap
  set ML := M.toEuclideanLin.toContinuousLinearMap
  have hbound_sq : ∀ x : EuclideanSpace ℝ (Fin n), ‖B x‖ ^ 2 ≤ ‖ML‖ * ‖x‖ ^ 2 := fun x ↦ by
    rw [show ‖B x‖ ^ 2 = ⟪x, ML x⟫_ℝ by
      calc ‖B x‖ ^ 2 = ⟪B x, B x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = (Matrix.covSqrt M *ᵥ x.ofLp) ⬝ᵥ (Matrix.covSqrt M *ᵥ x.ofLp) :=
            inner_toEuclideanLinCLM _ _ _
        _ = x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
            rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
              (Matrix.isSymm_covSqrt M).eq, mulVec_mulVec, hM.posSemidef.covSqrt_mul_self]
        _ = ⟪x, ML x⟫_ℝ := (inner_toEuclideanLinCLM M x x).symm]
    exact (real_inner_le_norm x (ML x)).trans <|
      (mul_le_mul_of_nonneg_left (ML.le_opNorm x) (norm_nonneg x)).trans_eq (by ring)
  have hnorm_B := ContinuousLinearMap.opNorm_le_bound B (Real.sqrt_nonneg ‖ML‖) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp <| by
      rw [mul_pow, Real.sq_sqrt (norm_nonneg ML)]; exact hbound_sq x
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_B 2).trans_eq (Real.sq_sqrt (norm_nonneg ML))
private lemma covSqrt_mul_covSqrt_conj_eq {n : ℕ} {M H : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    Matrix.posDefInvSqrt M * (1 - M * H) * Matrix.covSqrt M =
      1 - Matrix.covSqrt M * H * Matrix.covSqrt M := by
  set B := Matrix.covSqrt M; set Bi := Matrix.posDefInvSqrt M
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hM.posDefInvSqrt_mul_covSqrt]; congr 1
  calc Bi * (M * H) * B = Bi * ((B * B) * H) * B := by rw [← hM.posSemidef.covSqrt_mul_self]
    _ = (Bi * B) * B * H * B := by simp only [Matrix.mul_assoc]
    _ = B * H * B := by rw [hM.posDefInvSqrt_mul_covSqrt, Matrix.one_mul]

/-- Spectral selection criterion: if `M > 0`, `H > 0`, and
`Matrix.realSpectralRadius M * Matrix.realSpectralRadius H < 2`, then
`Matrix.realSpectralRadius (1 - M * H) < 1`. -/
theorem realSpectralRadius_one_sub_mul_lt_one_of_posDef {n : ℕ}
    {M H : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hH : H.PosDef)
    (hbound : Matrix.realSpectralRadius M * Matrix.realSpectralRadius H < 2) :
    Matrix.realSpectralRadius (1 - M * H) < 1 := by
  set B := Matrix.covSqrt M; set T := B * H * B
  have hM_symm : M.IsSymm := hM.isHermitian; have hH_symm : H.IsSymm := hH.isHermitian
  have hT_pd : T.PosDef := by
    rw [show T = B * H * star B by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      (Matrix.isSymm_covSqrt M).eq]]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hM.posDef_covSqrt.isUnit).mpr hH
  have hT_symm : T.IsSymm := hT_pd.isHermitian
  have hS_symm : (1 - T).IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, transpose_one, transpose_mul, transpose_mul,
      (Matrix.isSymm_covSqrt M).eq, hH_symm.eq, ← Matrix.mul_assoc]
  rw [show Matrix.realSpectralRadius (1 - M * H) = Matrix.realSpectralRadius (1 - T) by
    rw [← realSpectralRadius_conj_isUnit (1 - M * H) hM.posDef_posDefInvSqrt.isUnit,
      Matrix.inv_eq_right_inv hM.posDefInvSqrt_mul_covSqrt, covSqrt_mul_covSqrt_conj_eq hM]]
  have hT_norm_le : ‖T.toEuclideanLin.toContinuousLinearMap‖ ≤
      Matrix.realSpectralRadius M * Matrix.realSpectralRadius H := by
    set BL := B.toEuclideanLin.toContinuousLinearMap
    set HL := H.toEuclideanLin.toContinuousLinearMap
    rw [show T.toEuclideanLin.toContinuousLinearMap = BL.comp (HL.comp BL) by
      simp only [T, BL, HL, toEuclideanCLM_mul, ContinuousLinearMap.comp_assoc]]
    have hB_sq : ‖BL‖ ^ 2 ≤ Matrix.realSpectralRadius M :=
      (opNorm_toEuclideanLin_eq_realSpectralRadius hM_symm) ▸ opNorm_covSqrt_sq_le_opNorm hM
    calc ‖BL.comp (HL.comp BL)‖ ≤ ‖BL‖ * (‖HL‖ * ‖BL‖) :=
          (ContinuousLinearMap.opNorm_comp_le BL (HL.comp BL)).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le HL BL) (norm_nonneg _))
      _ = ‖BL‖ ^ 2 * Matrix.realSpectralRadius H := by
          rw [← opNorm_toEuclideanLin_eq_realSpectralRadius hH_symm]; ring
      _ ≤ Matrix.realSpectralRadius M * Matrix.realSpectralRadius H :=
          mul_le_mul_of_nonneg_right hB_sq (Matrix.realSpectralRadius_nonneg H)
  rw [realSpectralRadius_lt_one_iff, Matrix.spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  intro μ v hv hTv
  have hstar : star v ⬝ᵥ (((1 - T).map Complex.ofReal) *ᵥ v) =
      μ * (Matrix.complexNormSq v : ℂ) := by
    rw [hTv, dotProduct_smul, smul_eq_mul, Matrix.star_dotProduct_self_eq_ofReal_complexNormSq v]
  have hquad_eq : Matrix.complexQuadForm (1 - T) v = μ.re * Matrix.complexNormSq v := by
    rw [Matrix.complexQuadForm_def]; simpa using congr_arg Complex.re hstar
  have hnorm_pos := Matrix.complexNormSq_pos_iff.mpr hv
  have hμ_im : μ.im = 0 := (mul_eq_zero.mp (by
    rw [hS_symm.star_dotProduct_map_ofReal_mulVec_eq_ofReal v] at hstar
    simpa using congr_arg Complex.im hstar)).resolve_right hnorm_pos.ne'
  have hquad_T : Matrix.complexQuadForm T v =
      Matrix.complexNormSq v - Matrix.complexQuadForm (1 - T) v := by
    rw [hT_symm.complexQuadForm_eq_re_im_sum v, hS_symm.complexQuadForm_eq_re_im_sum v,
      Matrix.complexNormSq_eq_re_im_sum v]; simp only [sub_mulVec, dotProduct_sub, one_mulVec]; ring
  have hT_le : Matrix.complexQuadForm T v ≤
      ‖T.toEuclideanLin.toContinuousLinearMap‖ * Matrix.complexNormSq v := by
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (v i).re
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (v i).im
    let TL := T.toEuclideanLin.toContinuousLinearMap
    have hns : Matrix.complexNormSq v = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
      rw [Matrix.complexNormSq_eq_re_im_sum v, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [u, w, Real.norm_eq_abs, sq_abs]; simp only [dotProduct, sq]
    have hb : ∀ z : EuclideanSpace ℝ (Fin n), ⟪z, TL z⟫_ℝ ≤ ‖TL‖ * ‖z‖ ^ 2 := fun z ↦
      (real_inner_le_norm z (TL z)).trans <|
        (mul_le_mul_of_nonneg_left (TL.le_opNorm z) (norm_nonneg z)).trans_eq (by ring)
    rw [hT_symm.complexQuadForm_eq_re_im_sum v, ← inner_toEuclideanLinCLM T u u,
      ← inner_toEuclideanLinCLM T w w, hns]; linarith [hb u, hb w]
  have hT_lt : Matrix.complexQuadForm T v < 2 * Matrix.complexNormSq v :=
    hT_le.trans_lt <| (mul_le_mul_of_nonneg_right hT_norm_le
      (Matrix.complexNormSq_nonneg v)).trans_lt (mul_lt_mul_of_pos_right hbound hnorm_pos)
  have hμ_re_lt : μ.re < 1 := by
    nlinarith [hquad_eq, hquad_T, hT_pd.complexQuadForm_pos hv, hnorm_pos]
  have hμ_re_gt : -1 < μ.re := by nlinarith [hquad_eq, hquad_T, hT_lt, hnorm_pos]
  rw [show ‖μ‖ = |μ.re| by rw [Complex.norm_def, Complex.normSq_apply, hμ_im, mul_zero,
    add_zero, ← sq, Real.sqrt_sq_eq_abs]]
  exact abs_lt.mpr ⟨hμ_re_gt, hμ_re_lt⟩

/-- Corollary of `realSpectralRadius_one_sub_mul_lt_one_of_posDef` in division form
`Matrix.realSpectralRadius M < 2 / Matrix.realSpectralRadius H`. -/
theorem realSpectralRadius_one_sub_mul_lt_one_of_lt_two_div {n : ℕ} [NeZero n]
    {M H : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hH : H.PosDef)
    (hbound : Matrix.realSpectralRadius M < 2 / Matrix.realSpectralRadius H) :
    Matrix.realSpectralRadius (1 - M * H) < 1 := by
  have hH_symm : H.IsSymm := hH.isHermitian
  have hH_pos : 0 < Matrix.realSpectralRadius H := by
    rw [← opNorm_toEuclideanLin_eq_realSpectralRadius hH_symm]
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have he0 : H 0 0 = 0 := by
      simpa [toEuclideanCLM_apply, mulVec, dotProduct] using congr_fun (congr_arg WithLp.ofLp
        (show H.toEuclideanLin.toContinuousLinearMap (EuclideanSpace.single (0 : Fin n) 1) = 0 by
          rw [h0]; simp)) 0
    linarith [hH.diag_pos (i := (0 : Fin n))]
  exact realSpectralRadius_one_sub_mul_lt_one_of_posDef hM hH ((lt_div_iff₀ hH_pos).mp hbound)

/-- Existence of a positive-definite diagonal matrix `M = diagonal d` satisfying
`Matrix.realSpectralRadius (1 - M * H) < 1` for any positive-definite `H`. -/
theorem exists_posDef_diagonal_realSpectralRadius_one_sub_mul_lt_one {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧ (Matrix.diagonal d).PosDef ∧
      Matrix.realSpectralRadius (1 - Matrix.diagonal d * H) < 1 := by
  set α : ℝ := 1 / (Matrix.realSpectralRadius H + 1)
  have hα_pos : 0 < α := by positivity [Matrix.realSpectralRadius_nonneg H]
  let d : Fin n → ℝ := fun _ ↦ α
  have hd_pd : (Matrix.diagonal d).PosDef := PosDef.diagonal fun _ ↦ hα_pos
  have hd_symm : (Matrix.diagonal d).IsSymm := hd_pd.isHermitian
  have hdiag_norm : Matrix.realSpectralRadius (Matrix.diagonal d) ≤ α := by
    rw [← opNorm_toEuclideanLin_eq_realSpectralRadius hd_symm]
    exact ContinuousLinearMap.opNorm_le_bound _ hα_pos.le fun x ↦ by
      rw [show (Matrix.diagonal d).toEuclideanLin.toContinuousLinearMap x = α • x from by
        ext i; simp [d, toEuclideanCLM_apply], norm_smul, Real.norm_of_nonneg hα_pos.le]
  have hlt1 : α * Matrix.realSpectralRadius H < 1 := by
    dsimp only [α]; rw [one_div, inv_mul_lt_one₀ (by linarith [Matrix.realSpectralRadius_nonneg H])]
    linarith
  exact ⟨d, fun _ ↦ hα_pos, hd_pd, realSpectralRadius_one_sub_mul_lt_one_of_posDef hd_pd hH
    (by linarith [mul_le_mul_of_nonneg_right hdiag_norm (Matrix.realSpectralRadius_nonneg H)])⟩

end SpectralSelection

/-! ### 4. Section III.B Theorem 2: Quadratic Contraction & Repaired C² Convergence -/

section AlgorithmIIConvergence

/-- Exact global `Matrix.weightedNorm M⁻¹` contraction of `algIIIter` on `quadraticObj H xStar`. -/
theorem algIIIter_quadraticObj_weightedNorm_inv_le {n : ℕ} {H M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hH : H.IsSymm) (xStar x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Matrix.weightedNorm M⁻¹ (algIIIter (quadraticObj H xStar) M x₀ (k + 1) - xStar) ≤
      Matrix.realSpectralRadius (1 - M * H) ^ (k + 1) *
        Matrix.weightedNorm M⁻¹ (algIIIter (quadraticObj H xStar) M x₀ k - xStar) := by
  set f := quadraticObj H xStar; set xk := algIIIter f M x₀ k
  rw [show algIIIter f M x₀ (k + 1) - xStar =
      WithLp.toLp 2 (((1 - M * H) ^ (k + 1)) *ᵥ (xk - xStar).ofLp) by
    rw [algIIIter_succ, algIIStep_def, algIIRecDir_eq_geomSum]
    simp only [f, gradient_quadraticObj hH, hessianMatrix_quadraticObj hH]
    apply WithLp.ofLp_injective 2
    change xk.ofLp - ((∑ i ∈ Finset.range (k + 1), (1 - M * H) ^ i * M) *ᵥ
      (H *ᵥ (xk - xStar).ofLp)) - xStar.ofLp = _
    rw [mulVec_mulVec, ← one_sub_pow_eq_geomSum_mul M H k, sub_mulVec, one_mulVec]
    ext i; simp; ring]
  exact weightedNorm_inv_pow_mulVec_le_of_conj_isSymm hM
    (isSymm_posDefInvSqrt_conj_one_sub_mul hM hH) (k + 1) (xk - xStar)

/-- On `quadraticObj H xStar` with `H > 0`, `M > 0`, and `ρ(I - M H) < 1`, `algIIInvIter` and
`algIIIter` agree and converge Q-superlinearly to `xStar`. -/
theorem algIIIter_quadraticObj_qSuperlinear {n : ℕ} {H M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hH : H.PosDef) (hrho : Matrix.realSpectralRadius (1 - M * H) < 1)
    (xStar x₀ : EuclideanSpace ℝ (Fin n)) :
    algIIInvIter (quadraticObj H xStar) M x₀ = algIIIter (quadraticObj H xStar) M x₀ ∧
      Tendsto (algIIIter (quadraticObj H xStar) M x₀) atTop (𝓝 xStar) ∧
      Optimization.ConvergesQSuperlinearlyTo (algIIIter (quadraticObj H xStar) M x₀) xStar := by
  set f := quadraticObj H xStar; have hHsymm : H.IsSymm := hH.isHermitian
  have hEq : algIIInvIter f M x₀ = algIIIter f M x₀ := funext fun k ↦ by
    induction k with | zero => rfl | succ k ih =>
      rw [algIIInvIter_succ, algIIIter_succ, ih, ← algIIStep_eq_algIIInvStep M
        (by simpa only [f, hessianMatrix_quadraticObj hHsymm] using hH.isUnit) k]
  obtain ⟨c₁, hc₁, c₂, hc₂, hbounds⟩ := exists_pos_weightedNorm_bounds_of_posDef hM.inv
  set r := Matrix.realSpectralRadius (1 - M * H)
  have hr0 := Matrix.realSpectralRadius_nonneg (1 - M * H)
  have hpow_lim : Tendsto (fun k : ℕ ↦ (c₂ / c₁) * r ^ (k + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hrho)).const_mul (c₂ / c₁)
  have hsup := Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul (x := algIIIter f M x₀)
    (xStar := xStar) hpow_lim (Eventually.of_forall fun k ↦ by
      have hcomb := (hbounds _).1.trans ((algIIIter_quadraticObj_weightedNorm_inv_le hM hHsymm
        xStar x₀ k).trans (mul_le_mul_of_nonneg_left (hbounds _).2 (pow_nonneg hr0 _)))
      have hle : ‖algIIIter f M x₀ (k + 1) - xStar‖ ≤
          ((c₂ / c₁) * r ^ (k + 1)) * ‖algIIIter f M x₀ k - xStar‖ := by
        calc ‖algIIIter f M x₀ (k + 1) - xStar‖
            ≤ (r ^ (k + 1) * (c₂ * ‖algIIIter f M x₀ k - xStar‖)) / c₁ :=
              (le_div_iff₀ hc₁).mpr (by linarith)
          _ = ((c₂ / c₁) * r ^ (k + 1)) * ‖algIIIter f M x₀ k - xStar‖ := by ring
      simpa only [dist_eq_norm] using hle)
  exact ⟨hEq, hsup.tendsto, hsup⟩

/-- Exact unconditional telescoping step error decomposition for `algIIStep`. -/
theorem algIIStep_sub_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x xStar : EuclideanSpace ℝ (Fin n)) :
    algIIStep f M k x - xStar =
      WithLp.toLp 2 (((1 - M * Optimization.hessianMatrix f x) ^ (k + 1)) *ᵥ (x - xStar).ofLp) -
        WithLp.toLp 2
          ((∑ i ∈ Finset.range (k + 1), (1 - M * Optimization.hessianMatrix f x) ^ i * M) *ᵥ
            (∇ f x - WithLp.toLp 2 (Optimization.hessianMatrix f x *ᵥ (x - xStar).ofLp)).ofLp) := by
  set H := Optimization.hessianMatrix f x; set S := ∑ i ∈ Finset.range (k + 1), (1 - M * H) ^ i * M
  rw [algIIStep_def, algIIRecDir_eq_geomSum]; apply WithLp.ofLp_injective 2
  change x.ofLp - S *ᵥ (∇ f x).ofLp - xStar.ofLp =
    ((1 - M * H) ^ (k + 1)) *ᵥ (x - xStar).ofLp - S *ᵥ ((∇ f x).ofLp - H *ᵥ (x - xStar).ofLp)
  rw [mulVec_sub, mulVec_mulVec, ← one_sub_pow_eq_geomSum_mul M H k, sub_mulVec, one_mulVec]
  ext i; simp; ring
private lemma posDefInvSqrt_conj_pow {n : ℕ} {M A : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (j : ℕ) : Matrix.posDefInvSqrt M * (1 - M * A) ^ j * Matrix.covSqrt M =
      (Matrix.posDefInvSqrt M * (1 - M * A) * Matrix.covSqrt M) ^ j := by
  set B := Matrix.covSqrt M; set Bi := Matrix.posDefInvSqrt M
  induction j with
  | zero => simpa only [pow_zero, Matrix.mul_one] using hM.posDefInvSqrt_mul_covSqrt
  | succ j ih =>
    rw [pow_succ, pow_succ, ← ih]
    calc Bi * ((1 - M * A) ^ j * (1 - M * A)) * B
        = Bi * (1 - M * A) ^ j * (B * Bi) * (1 - M * A) * B := by
          rw [hM.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
private lemma toEuclideanCLM_pow_apply {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    ((T.toEuclideanLin.toContinuousLinearMap ^ j) w).ofLp = (T ^ j) *ᵥ w.ofLp := by
  induction j with | zero => simp | succ j ih =>
    rw [pow_succ']; change T *ᵥ ((T.toEuclideanLin.toContinuousLinearMap ^ j) w).ofLp = _
    rw [ih, mulVec_mulVec, ← pow_succ']
private lemma weightedNorm_inv_geomSum_mul_le {n : ℕ} {M A : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hnorm : ‖(Matrix.posDefInvSqrt M * (1 - M * A) *
      Matrix.covSqrt M).toEuclideanLin.toContinuousLinearMap‖ ≤ q)
    (k : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm M⁻¹
        (WithLp.toLp 2 ((∑ i ∈ Finset.range (k + 1), (1 - M * A) ^ i * M) *ᵥ v.ofLp)) ≤
      (1 - q)⁻¹ * ‖(Matrix.covSqrt M).toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ := by
  set B := Matrix.covSqrt M; set Bi := Matrix.posDefInvSqrt M
  set T := Bi * (1 - M * A) * B; set TL := T.toEuclideanLin.toContinuousLinearMap
  set BL := B.toEuclideanLin.toContinuousLinearMap
  have hsum_eq : Bi * (∑ i ∈ Finset.range (k + 1), (1 - M * A) ^ i * M) =
      (∑ i ∈ Finset.range (k + 1), T ^ i) * B := by
    rw [Matrix.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc Bi * ((1 - M * A) ^ i * M) = Bi * ((1 - M * A) ^ i * (B * B)) := by
          rw [← hM.posSemidef.covSqrt_mul_self]
      _ = (Bi * (1 - M * A) ^ i * B) * B := by simp only [Matrix.mul_assoc]
      _ = T ^ i * B := by rw [posDefInvSqrt_conj_pow hM i]
  rw [weightedNorm_inv_eq_norm_posDefInvSqrt hM, show Bi.toEuclideanLin.toContinuousLinearMap
      (WithLp.toLp 2 ((∑ i ∈ Finset.range (k + 1), (1 - M * A) ^ i * M) *ᵥ v.ofLp)) =
      ∑ i ∈ Finset.range (k + 1), (TL ^ i) (BL v) by
    apply WithLp.ofLp_injective 2
    change Bi *ᵥ ((∑ i ∈ Finset.range (k + 1), (1 - M * A) ^ i * M) *ᵥ v.ofLp) = _
    rw [mulVec_mulVec, hsum_eq, ← mulVec_mulVec, sum_mulVec, WithLp.ofLp_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (toEuclideanCLM_pow_apply T (BL v) i).symm]
  have hnorm_sum := (norm_sum_le (Finset.range (k + 1)) fun i ↦ (TL ^ i) (BL v)).trans
    ((Finset.sum_le_sum fun i _ ↦ ((TL ^ i).le_opNorm _).trans <|
      (mul_le_mul (opNorm_pow_le_opNorm_pow TL i) (BL.le_opNorm v) (norm_nonneg _)
        (pow_nonneg (norm_nonneg _) i)).trans <| mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hnorm i)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (Finset.sum_mul _ _ _).symm)
  have hgeom_le : ∑ i ∈ Finset.range (k + 1), q ^ i ≤ (1 - q)⁻¹ := by
    have hnn := pow_nonneg hq0 (k + 1)
    rw [eq_div_of_mul_eq (sub_ne_zero.mpr hq1.ne') (geom_sum_mul_neg q (k + 1)), ← one_div]
    exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hq1).le
  exact (hnorm_sum.trans (mul_le_mul_of_nonneg_right hgeom_le
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)))).trans_eq (by ring)
private lemma weightedNorm_inv_pow_one_sub_le {n : ℕ} {M A : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {q : ℝ} (hnorm : ‖(Matrix.posDefInvSqrt M * (1 - M * A) *
      Matrix.covSqrt M).toEuclideanLin.toContinuousLinearMap‖ ≤ q)
    (m : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm M⁻¹ (WithLp.toLp 2 (((1 - M * A) ^ m) *ᵥ v.ofLp)) ≤
      q ^ m * Matrix.weightedNorm M⁻¹ v := by
  set B := Matrix.covSqrt M; set Bi := Matrix.posDefInvSqrt M
  set TL := (Bi * (1 - M * A) * B).toEuclideanLin.toContinuousLinearMap
  rw [weightedNorm_inv_eq_norm_posDefInvSqrt hM, weightedNorm_inv_eq_norm_posDefInvSqrt hM,
    show Bi.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 (((1 - M * A) ^ m) *ᵥ v.ofLp)) =
      (TL ^ m) (Bi.toEuclideanLin.toContinuousLinearMap v) by
    apply WithLp.ofLp_injective 2; change Bi *ᵥ (((1 - M * A) ^ m) *ᵥ v.ofLp) = _
    rw [toEuclideanCLM_pow_apply, show (Bi.toEuclideanLin.toContinuousLinearMap v).ofLp =
      Bi *ᵥ v.ofLp from rfl, mulVec_mulVec, mulVec_mulVec, ← posDefInvSqrt_conj_pow hM m,
      show Bi * (1 - M * A) ^ m * B * Bi = Bi * (1 - M * A) ^ m by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hM.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]]]
  exact ((TL ^ m).le_opNorm _).trans <| mul_le_mul_of_nonneg_right
    ((opNorm_pow_le_opNorm_pow TL m).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm m))
    (norm_nonneg _)
private lemma weightedNorm_inv_splitStep_le {n : ℕ} {M A : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hnorm : ‖(Matrix.posDefInvSqrt M *
      (1 - M * A) * Matrix.covSqrt M).toEuclideanLin.toContinuousLinearMap‖ ≤ q)
    (k : ℕ) (d rem : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm M⁻¹ (WithLp.toLp 2 (((1 - M * A) ^ (k + 1)) *ᵥ d.ofLp) -
        WithLp.toLp 2 ((∑ i ∈ Finset.range (k + 1), (1 - M * A) ^ i * M) *ᵥ rem.ofLp)) ≤
      q ^ (k + 1) * Matrix.weightedNorm M⁻¹ d +
        (1 - q)⁻¹ * ‖(Matrix.covSqrt M).toEuclideanLin.toContinuousLinearMap‖ * ‖rem‖ := by
  have htri := Matrix.weightedNorm_add_le_of_posSemidef hM.inv.posSemidef
    (WithLp.toLp 2 (((1 - M * A) ^ (k + 1)) *ᵥ d.ofLp))
    (-(WithLp.toLp 2 ((∑ i ∈ Finset.range (k + 1), (1 - M * A) ^ i * M) *ᵥ rem.ofLp)))
  rw [← sub_eq_add_neg, Matrix.weightedNorm_neg] at htri
  exact htri.trans (add_le_add (weightedNorm_inv_pow_one_sub_le hM hnorm (k + 1) d)
    (weightedNorm_inv_geomSum_mul_le hM hq0 hq1 hnorm k rem))
private lemma hessian_posDef_nhds_of_contDiffAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f xStar)
    (hHstar : (Optimization.hessianMatrix f xStar).PosDef) :
    ∀ᶠ x in 𝓝 xStar, (Optimization.hessianMatrix f x).PosDef := by
  have h_isSymm : ∀ᶠ x in 𝓝 xStar, (Optimization.hessianMatrix f x).IsSymm :=
    (hf.eventually (by norm_num)).mono fun _ hx ↦ Optimization.hessianMatrix_isSymm hx
  set Hstar := Optimization.hessianMatrix f xStar
  obtain ⟨c, hc, hcoer⟩ : ∃ c > 0, ∀ v : EuclideanSpace ℝ (Fin n),
      c * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (Hstar *ᵥ v.ofLp) := by
    have hcont_q : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⬝ᵥ (Hstar *ᵥ v.ofLp)) := by
      rw [show (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⬝ᵥ (Hstar *ᵥ v.ofLp)) = fun v ↦
        ⟪v, Hstar.toEuclideanLin.toContinuousLinearMap v⟫_ℝ from
        funext fun v ↦ (inner_toEuclideanLinCLM Hstar v v).symm]; fun_prop
    rcases Set.eq_empty_or_nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) with hem | hne
    · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
      have hv0 : v = 0 := by
        by_contra hvn
        exact hem.subset (mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvn)]) :
          (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      simp [hv0]
    · obtain ⟨v₀, hv₀, hv₀_min⟩ := (isCompact_sphere 0 1).exists_isMinOn hne hcont_q.continuousOn
      have hv₀_ne : v₀.ofLp ≠ 0 := fun h0 ↦ by
        rw [mem_sphere_zero_iff_norm, show v₀ = 0 from WithLp.ofLp_injective 2 h0, norm_zero]
          at hv₀; norm_num at hv₀
      refine ⟨v₀.ofLp ⬝ᵥ (Hstar *ᵥ v₀.ofLp),
        by simpa [star_trivial] using hHstar.dotProduct_mulVec_pos hv₀_ne, fun v ↦ ?_⟩
      by_cases hv : v = 0
      · simp [hv]
      · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hle := hv₀_min (mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']) :
          (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
        change _ ≤ (‖v‖⁻¹ • v.ofLp) ⬝ᵥ (Hstar *ᵥ (‖v‖⁻¹ • v.ofLp)) at hle
        rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖v‖)
        rw [show ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * (v.ofLp ⬝ᵥ (Hstar *ᵥ v.ofLp)))) =
          v.ofLp ⬝ᵥ (Hstar *ᵥ v.ofLp) by field_simp [hvn.ne']] at hmul
        linarith
  have hnorm_lim := tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_toEuclideanCLM_sub_self (continuousAt_hessianMatrix_of_contDiffAt hf))
  filter_upwards [h_isSymm, hnorm_lim.eventually (Iio_mem_nhds (half_pos hc))] with x hx_s hx_n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hx_s fun v hv ↦ ?_
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hdiff_bound : |v ⬝ᵥ (Optimization.hessianMatrix f x *ᵥ v) - v ⬝ᵥ (Hstar *ᵥ v)| ≤
      ‖(Optimization.hessianMatrix f x - Hstar).toEuclideanLin.toContinuousLinearMap‖ *
        ‖w‖ ^ 2 := by
    rw [show v ⬝ᵥ (Optimization.hessianMatrix f x *ᵥ v) - v ⬝ᵥ (Hstar *ᵥ v) =
      ⟪w, (Optimization.hessianMatrix f x - Hstar).toEuclideanLin.toContinuousLinearMap w⟫_ℝ by
      rw [inner_toEuclideanLinCLM]; simp [w, sub_mulVec, dotProduct_sub]]
    exact (abs_real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg w)).trans_eq (by ring)
  have hw_sq : 0 < ‖w‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hv (congr_arg WithLp.ofLp h0))
  have h3 : (c / 2) * ‖w‖ ^ 2 < v ⬝ᵥ (Optimization.hessianMatrix f x *ᵥ v) := by
    nlinarith [(abs_le.mp hdiff_bound).1, hcoer w, mul_lt_mul_of_pos_right hx_n hw_sq]
  simpa [star_trivial] using lt_of_le_of_lt (mul_nonneg (half_pos hc).le (sq_nonneg ‖w‖)) h3
private lemma opNorm_posDefInvSqrt_conj_eq {n : ℕ} {M A : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hA : A.IsSymm) :
    ‖(Matrix.posDefInvSqrt M * (1 - M * A) *
      Matrix.covSqrt M).toEuclideanLin.toContinuousLinearMap‖ =
      Matrix.realSpectralRadius (1 - M * A) := by
  set Bi := Matrix.posDefInvSqrt M
  have hS := isSymm_posDefInvSqrt_conj_one_sub_mul hM hA
  rw [opNorm_toEuclideanLin_eq_realSpectralRadius hS, show Bi * (1 - M * A) * Matrix.covSqrt M =
    Bi * (1 - M * A) * Bi⁻¹ by rw [Matrix.inv_eq_right_inv hM.posDefInvSqrt_mul_covSqrt]]
  exact realSpectralRadius_conj_isUnit (1 - M * A) hM.posDef_posDefInvSqrt.isUnit

private def splitIter {n : ℕ} (step : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀ | k + 1 => step k (splitIter step x₀ k)
private lemma exists_ball_splitNewton_qSuperlinear {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {step : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {P : EuclideanSpace ℝ (Fin n) → Prop}
    (hf : ContDiff ℝ 2 f) (hgrad : ∇ f xStar = 0)
    (hA_cont : ContinuousAt A xStar) (hA_eq : A xStar = Optimization.hessianMatrix f xStar)
    (hHstar : (Optimization.hessianMatrix f xStar).PosDef) (hM : M.PosDef)
    (hrho : Matrix.realSpectralRadius (1 - M * A xStar) < 1) (hP : ∀ᶠ x in 𝓝 xStar, P x)
    (hstep_sub : ∀ k x, step k x - xStar =
      WithLp.toLp 2 (((1 - M * A x) ^ (k + 1)) *ᵥ (x - xStar).ofLp) -
        WithLp.toLp 2 ((∑ i ∈ Finset.range (k + 1), (1 - M * A x) ^ i * M) *ᵥ
          (∇ f x - WithLp.toLp 2 (A x *ᵥ (x - xStar).ofLp)).ofLp)) :
    ∃ δ > 0, ∀ x₀ ∈ Metric.ball xStar δ, (∀ k : ℕ, P (splitIter step x₀ k)) ∧
      Tendsto (splitIter step x₀) atTop (𝓝 xStar) ∧
      Optimization.ConvergesQSuperlinearlyTo (splitIter step x₀) xStar := by
  set Hstar := Optimization.hessianMatrix f xStar
  have hHstar_symm : Hstar.IsSymm := hHstar.isHermitian
  set B := Matrix.covSqrt M; set Bi := Matrix.posDefInvSqrt M
  set q := (Matrix.realSpectralRadius (1 - M * A xStar) + 1) / 2
  have hq_pos : 0 < q := by
    dsimp only [q]; linarith [Matrix.realSpectralRadius_nonneg (1 - M * A xStar)]
  have hq_lt1 : q < 1 := by dsimp only [q]; linarith
  obtain ⟨c₁, hc₁, c₂, hc₂, hbounds⟩ := exists_pos_weightedNorm_bounds_of_posDef hM.inv
  have hev_T : ∀ᶠ x in 𝓝 xStar,
      ‖(Bi * (1 - M * A x) * B).toEuclideanLin.toContinuousLinearMap‖ ≤ q :=
    (((continuous_norm.tendsto _).comp (continuous_toEuclideanCLM.continuousAt.comp
      ((continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul hA_cont))).mul
        continuousAt_const))).eventually (Iio_mem_nhds (by
          simp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply]
          rw [hA_eq, opNorm_posDefInvSqrt_conj_eq hM hHstar_symm, ← hA_eq]
          dsimp only [q]; linarith))).mono fun _ h ↦ h.le
  set K := (1 - q)⁻¹ * ‖B.toEuclideanLin.toContinuousLinearMap‖
  have hK_nn : 0 ≤ K := by positivity [sub_pos.mpr hq_lt1]
  set eps0 := ((1 - q) / 2) * c₁ / (K + 1)
  have heps0_pos : 0 < eps0 := by positivity [sub_pos.mpr hq_lt1]
  have hrem_o : (fun x ↦ ∇ f x - WithLp.toLp 2 (A x *ᵥ (x - xStar).ofLp))
      =o[𝓝 xStar] fun x ↦ x - xStar := by
    have hgrad_o := (by simpa only [hgrad, sub_zero, map_sub] using
      (hasFDerivAt_gradient_of_contDiffAt (hf.contDiffAt (x := xStar))).isLittleO :
      (fun x ↦ ∇ f x - Hstar.toEuclideanLin.toContinuousLinearMap (x - xStar)) =o[𝓝 xStar] _)
    have hA_o : (fun x ↦ (A x - Hstar).toEuclideanLin.toContinuousLinearMap (x - xStar))
        =o[𝓝 xStar] fun x ↦ x - xStar := Asymptotics.isLittleO_iff.mpr fun c hc ↦
      ((tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_toEuclideanCLM_sub_self
        (hA_eq ▸ hA_cont : Tendsto A (𝓝 xStar) (𝓝 Hstar)))).eventually
        (Iio_mem_nhds hc)).mono fun x hx ↦ (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hx.le (norm_nonneg _))
    exact (hgrad_o.sub hA_o).congr'
      (Eventually.of_forall fun x ↦ by simp [toEuclideanCLM_apply]) EventuallyEq.rfl
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp
    (hP.and (hev_T.and (Asymptotics.isLittleO_iff.mp hrem_o heps0_pos)))
  set θ := (q + 1) / 2
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith
  refine ⟨(c₁ / c₂) * (r₀ / 2), by positivity, fun x₀ hx₀ ↦ ?_⟩
  have hwinv : Matrix.weightedNorm M⁻¹ (x₀ - xStar) < c₁ * (r₀ / 2) := by
    have h2 : ‖x₀ - xStar‖ < (c₁ / c₂) * (r₀ / 2) := by simpa [dist_eq_norm] using hx₀
    have heq : c₂ * ((c₁ / c₂) * (r₀ / 2)) = c₁ * (r₀ / 2) := by field_simp [hc₂.ne']
    linarith [(hbounds (x₀ - xStar)).2, mul_lt_mul_of_pos_left h2 hc₂]
  set x := splitIter step x₀
  have hstep_bound : ∀ y, dist y xStar < r₀ → ∀ k : ℕ,
      Matrix.weightedNorm M⁻¹ (step k y - xStar) ≤ θ * Matrix.weightedNorm M⁻¹ (y - xStar) :=
    fun y hy k ↦ by
    obtain ⟨_, hy_T, hy_rem⟩ := hr₀ hy; rw [hstep_sub k y]
    have hsp := (weightedNorm_inv_splitStep_le hM hq_pos.le hq_lt1 hy_T k (y - xStar) _).trans
      (add_le_add (mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one hq_pos.le hq_lt1.le
        (Nat.succ_pos k)).trans_eq (pow_one q)) (Matrix.weightedNorm_nonneg _ _))
        (mul_le_mul_of_nonneg_left hy_rem hK_nn))
    have h_le1 : K * eps0 ≤ ((1 - q) / 2) * c₁ := by
      calc K * eps0 = ((1 - q) / 2) * c₁ * (K / (K + 1)) := by dsimp only [K, eps0]; ring
        _ ≤ ((1 - q) / 2) * c₁ * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (by linarith)) (by positivity [sub_pos.mpr hq_lt1])
        _ = ((1 - q) / 2) * c₁ := mul_one _
    have hK_eps : K * (eps0 * ‖y - xStar‖) ≤
        ((1 - q) / 2) * Matrix.weightedNorm M⁻¹ (y - xStar) := by
      calc K * (eps0 * ‖y - xStar‖) = (K * eps0) * ‖y - xStar‖ := by ring
        _ ≤ (((1 - q) / 2) * c₁) * ‖y - xStar‖ := mul_le_mul_of_nonneg_right h_le1 (norm_nonneg _)
        _ ≤ ((1 - q) / 2) * Matrix.weightedNorm M⁻¹ (y - xStar) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (hbounds _).1 (by positivity [sub_pos.mpr hq_lt1])
    dsimp only [θ]; linarith
  have hstay : ∀ k : ℕ, Matrix.weightedNorm M⁻¹ (x k - xStar) < c₁ * (r₀ / 2) ∧
      dist (x k) xStar < r₀ ∧ P (x k) := fun k ↦ by
    induction k with
    | zero =>
      have hd0 : dist (x 0) xStar < r₀ := by
        simpa [x, splitIter, dist_eq_norm] using ((mul_lt_mul_iff_right₀ hc₁).mp
          ((hbounds (x₀ - xStar)).1.trans_lt hwinv)).trans (half_lt_self hr₀_pos)
      exact ⟨hwinv, hd0, (hr₀ hd0).1⟩
    | succ k ih =>
      have hw_s := (hstep_bound (x k) ih.2.1 k).trans_lt <| (mul_le_mul_of_nonneg_right hθ_lt1.le
        (Matrix.weightedNorm_nonneg _ _)).trans_lt (by simpa using ih.1)
      have hd_s : dist (x (k + 1)) xStar < r₀ := by
        simpa [dist_eq_norm] using ((mul_lt_mul_iff_right₀ hc₁).mp
          ((hbounds (x (k + 1) - xStar)).1.trans_lt hw_s)).trans (half_lt_self hr₀_pos)
      exact ⟨hw_s, hd_s, (hr₀ hd_s).1⟩
  have hconv : Tendsto x atTop (𝓝 xStar) := by
    have hgeom : ∀ k : ℕ,
        Matrix.weightedNorm M⁻¹ (x k - xStar) ≤ θ ^ k * Matrix.weightedNorm M⁻¹ (x 0 - xStar) :=
      fun k ↦ by induction k with | zero => simp | succ k ih =>
        exact (hstep_bound (x k) (hstay k).2.1 k).trans <|
          (mul_le_mul_of_nonneg_left ih hθ_pos.le).trans_eq (by rw [pow_succ', mul_assoc])
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt1).const_mul
        (Matrix.weightedNorm M⁻¹ (x 0 - xStar) / c₁)
    calc ‖x k - xStar‖ ≤ (θ ^ k * Matrix.weightedNorm M⁻¹ (x 0 - xStar)) / c₁ :=
          (le_div_iff₀ hc₁).mpr (by linarith [(hbounds (x k - xStar)).1.trans (hgeom k)])
      _ = (Matrix.weightedNorm M⁻¹ (x 0 - xStar) / c₁) * θ ^ k := by ring
  have hrem_ratio : Tendsto (fun k : ℕ ↦
      ‖∇ f (x k) - WithLp.toLp 2 (A (x k) *ᵥ (x k - xStar).ofLp)‖ / ‖x k - xStar‖)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hconv.eventually (Asymptotics.isLittleO_iff.mp hrem_o (half_pos hε)))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hle : ‖∇ f (x k) - WithLp.toLp 2 (A (x k) *ᵥ (x k - xStar).ofLp)‖ / ‖x k - xStar‖ ≤
        ε / 2 := by
      rcases eq_or_lt_of_le (norm_nonneg (x k - xStar)) with h0 | hpos
      · rw [← h0, div_zero]; exact (half_pos hε).le
      · exact (div_le_iff₀ hpos).mpr (hN k hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    linarith
  set epsSeq : ℕ → ℝ := fun k ↦ (c₂ / c₁) * q ^ (k + 1) + (K / c₁) *
    (‖∇ f (x k) - WithLp.toLp 2 (A (x k) *ᵥ (x k - xStar).ofLp)‖ / ‖x k - xStar‖)
  have heps_lim : Tendsto epsSeq atTop (𝓝 0) := by
    simpa [epsSeq] using (((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1)).const_mul (c₂ / c₁)).add
      (by simpa using hrem_ratio.const_mul (K / c₁))
  refine ⟨fun k ↦ (hstay k).2.2, hconv, Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul
    heps_lim (Eventually.of_forall fun k ↦ ?_)⟩
  rw [dist_eq_norm, dist_eq_norm]; have hy := (hr₀ (hstay k).2.1).2.1
  change ‖step k (x k) - xStar‖ ≤ epsSeq k * ‖x k - xStar‖; rw [hstep_sub k (x k)]
  set rem := ∇ f (x k) - WithLp.toLp 2 (A (x k) *ᵥ (x k - xStar).ofLp)
  have hw_le := (hbounds _).1.trans ((weightedNorm_inv_splitStep_le hM hq_pos.le hq_lt1 hy k
    (x k - xStar) rem).trans (add_le_add (mul_le_mul_of_nonneg_left
      (hbounds (x k - xStar)).2 (pow_nonneg hq_pos.le _)) le_rfl))
  have hrem_eq : ‖rem‖ = (‖rem‖ / ‖x k - xStar‖) * ‖x k - xStar‖ := by
    by_cases h0 : x k - xStar = 0
    · simp [rem, sub_eq_zero.mp h0, hgrad]
    · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h0)]
  calc ‖_‖ ≤ (q ^ (k + 1) * (c₂ * ‖x k - xStar‖) + K * ‖rem‖) / c₁ :=
        (le_div_iff₀ hc₁).mpr (by linarith)
    _ = epsSeq k * ‖x k - xStar‖ := by rw [hrem_eq]; dsimp only [epsSeq, rem]; ring

/-- **Local Q-superlinear convergence for Hessian-inverse-free Algorithm II**: near a stationary
point with `hessianMatrix f xStar > 0`, `M > 0`, and `ρ(I - M H(x_*)) < 1`, all iterates remain in
the positive-definite locus (`algIIInvIter = algIIIter`) and converge Q-superlinearly to `xStar`. -/
theorem exists_ball_algIIIter_qSuperlinear {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 f) (hgrad : ∇ f xStar = 0)
    (hHstar : (Optimization.hessianMatrix f xStar).PosDef) (hM : M.PosDef)
    (hrho : Matrix.realSpectralRadius (1 - M * Optimization.hessianMatrix f xStar) < 1) :
    ∃ δ > 0, ∀ x₀ ∈ Metric.ball xStar δ,
      (∀ k : ℕ, algIIInvIter f M x₀ k = algIIIter f M x₀ k) ∧
      (∀ k : ℕ, (Optimization.hessianMatrix f (algIIIter f M x₀ k)).PosDef) ∧
      Tendsto (algIIIter f M x₀) atTop (𝓝 xStar) ∧
      Optimization.ConvergesQSuperlinearlyTo (algIIIter f M x₀) xStar := by
  have heq_iter : ∀ x₀, splitIter (algIIStep f M) x₀ = algIIIter f M x₀ := fun x₀ ↦
    funext fun k ↦ by induction k with | zero => rfl | succ k ih => simp [splitIter, ih]
  obtain ⟨δ, hδ, hmain⟩ := exists_ball_splitNewton_qSuperlinear (A := Optimization.hessianMatrix f)
    (step := algIIStep f M) (P := fun x ↦ (Optimization.hessianMatrix f x).PosDef) hf hgrad
    (continuousAt_hessianMatrix_of_contDiffAt hf.contDiffAt) rfl hHstar hM hrho
    (hessian_posDef_nhds_of_contDiffAt hf.contDiffAt hHstar)
    (fun k x ↦ algIIStep_sub_eq f M k x xStar)
  refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨hpd, hconv, hsup⟩ := hmain x₀ hx₀; rw [heq_iter] at hpd hconv hsup
  exact ⟨fun k ↦ by induction k with | zero => rfl | succ k ih =>
    rw [algIIInvIter_succ, algIIIter_succ, ih, ← algIIStep_eq_algIIInvStep M (hpd k).isUnit k],
    hpd, hconv, hsup⟩

/-- **Local Q-superlinear convergence for closed-form Algorithm II**: under the same hypotheses as
`exists_ball_algIIIter_qSuperlinear`, `algIIInvIter` converges locally Q-superlinearly to
`xStar`. -/
theorem exists_ball_algIIInvIter_qSuperlinear {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 f) (hgrad : ∇ f xStar = 0)
    (hHstar : (Optimization.hessianMatrix f xStar).PosDef) (hM : M.PosDef)
    (hrho : Matrix.realSpectralRadius (1 - M * Optimization.hessianMatrix f xStar) < 1) :
    ∃ δ > 0, ∀ x₀ ∈ Metric.ball xStar δ,
      (∀ k : ℕ, (Optimization.hessianMatrix f (algIIInvIter f M x₀ k)).PosDef) ∧
      Tendsto (algIIInvIter f M x₀) atTop (𝓝 xStar) ∧
      Optimization.ConvergesQSuperlinearlyTo (algIIInvIter f M x₀) xStar := by
  obtain ⟨δ, hδ, hmain⟩ := exists_ball_algIIIter_qSuperlinear hf hgrad hHstar hM hrho
  exact ⟨δ, hδ, fun x₀ hx₀ ↦ by
    obtain ⟨hEq, hpd, hconv, hsup⟩ := hmain x₀ hx₀
    rw [show algIIInvIter f M x₀ = algIIIter f M x₀ from funext hEq]; exact ⟨hpd, hconv, hsup⟩⟩

end AlgorithmIIConvergence

/-! ### 5. Section III.C: Algorithm III and Algorithm IV -/

section AlgorithmsIIIAndIV

/-- First-order backward gradient difference matrix $D_1(x, x_{\mathrm{prev}})$ with `(i, j)`
entry `(∇ f(x)_i - ∇ f(xPrev)_i) / (x_j - xPrev_j)`. -/
noncomputable def backwardGradDiff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x xPrev : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ((∇ f x).ofLp i - (∇ f xPrev).ofLp i) / (x.ofLp j - xPrev.ofLp j)

/-- Definitional expansion of `backwardGradDiff`. -/
theorem backwardGradDiff_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x xPrev : EuclideanSpace ℝ (Fin n)) : backwardGradDiff f x xPrev = Matrix.of fun i j ↦
      ((∇ f x).ofLp i - (∇ f xPrev).ofLp i) / (x.ofLp j - xPrev.ofLp j) := rfl

/-- Entry `(i, j)` of `backwardGradDiff`. -/
@[simp, grind =] theorem backwardGradDiff_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x xPrev : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    backwardGradDiff f x xPrev i j =
      ((∇ f x).ofLp i - (∇ f xPrev).ofLp i) / (x.ofLp j - xPrev.ofLp j) := rfl

/-- Algorithm III inner recurrence $\bar g_k(x, x_{\mathrm{prev}})$. -/
noncomputable def algIIIDir {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (x xPrev : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => WithLp.toLp 2 (D *ᵥ (∇ f x).ofLp)
  | k + 1 => WithLp.toLp 2
      (D *ᵥ (∇ f x).ofLp + (1 - D * backwardGradDiff f x xPrev) *ᵥ (algIIIDir f D x xPrev k).ofLp)

/-- Definitional recursion characterization of `algIIIDir`. -/
theorem algIIIDir_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (x xPrev : EuclideanSpace ℝ (Fin n)) (k : ℕ) : algIIIDir f D x xPrev k = match k with
      | 0 => WithLp.toLp 2 (D *ᵥ (∇ f x).ofLp)
      | j + 1 => WithLp.toLp 2 (D *ᵥ (∇ f x).ofLp +
          (1 - D * backwardGradDiff f x xPrev) *ᵥ (algIIIDir f D x xPrev j).ofLp) := by
  cases k <;> rfl

/-- Base case `k = 0` of `algIIIDir`. -/
@[simp, grind =] theorem algIIIDir_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (x xPrev : EuclideanSpace ℝ (Fin n)) :
    algIIIDir f D x xPrev 0 = WithLp.toLp 2 (D *ᵥ (∇ f x).ofLp) := rfl

/-- Inductive step `k + 1` of `algIIIDir`. -/
@[simp, grind =] theorem algIIIDir_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (x xPrev : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algIIIDir f D x xPrev (k + 1) = WithLp.toLp 2 (D *ᵥ (∇ f x).ofLp +
      (1 - D * backwardGradDiff f x xPrev) *ᵥ (algIIIDir f D x xPrev k).ofLp) := rfl

/-- At a stationary point (`∇ f xStar = 0`), `algIIIDir f D xStar xPrev k = 0`. -/
@[simp, grind =] theorem algIIIDir_eq_zero_of_grad_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (D : Matrix (Fin n) (Fin n) ℝ) {xStar : EuclideanSpace ℝ (Fin n)} (hgrad : ∇ f xStar = 0)
    (xPrev : EuclideanSpace ℝ (Fin n)) (k : ℕ) : algIIIDir f D xStar xPrev k = 0 := by
  induction k with | zero => simp [hgrad] | succ k ih => simp [hgrad, ih]

/-- Algorithm III outer update $x - \bar g_k(x, x_{\mathrm{prev}})$. -/
noncomputable def algIIIStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x xPrev : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := x - algIIIDir f D x xPrev k

/-- Definitional expansion of `algIIIStep`. -/
theorem algIIIStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (x xPrev : EuclideanSpace ℝ (Fin n)) :
    algIIIStep f D k x xPrev = x - algIIIDir f D x xPrev k := rfl

/-- Algorithm III two-step outer iteration sequence initialized at `(xPrev₀, x₀)`. -/
noncomputable def algIIIIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (xPrev₀ x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀ | 1 => algIIIStep f D 0 x₀ xPrev₀
  | k + 2 => algIIIStep f D (k + 1) (algIIIIter f D xPrev₀ x₀ (k + 1)) (algIIIIter f D xPrev₀ x₀ k)

/-- Initial iterate `k = 0` of `algIIIIter`. -/
@[simp, grind =] theorem algIIIIter_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (xPrev₀ x₀ : EuclideanSpace ℝ (Fin n)) :
    algIIIIter f D xPrev₀ x₀ 0 = x₀ := by simp [algIIIIter]

/-- First step `k = 1` of `algIIIIter`. -/
@[simp, grind =] theorem algIIIIter_one {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (xPrev₀ x₀ : EuclideanSpace ℝ (Fin n)) :
    algIIIIter f D xPrev₀ x₀ 1 = algIIIStep f D 0 x₀ xPrev₀ := by simp [algIIIIter]

/-- Inductive step `k + 2` of `algIIIIter`. -/
@[simp, grind =] theorem algIIIIter_succ_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (xPrev₀ x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algIIIIter f D xPrev₀ x₀ (k + 2) = algIIIStep f D (k + 1)
      (algIIIIter f D xPrev₀ x₀ (k + 1)) (algIIIIter f D xPrev₀ x₀ k) := by rw [algIIIIter]

/-- Starting `algIIIIter` at a stationary point (`∇ f xStar = 0`) leaves it fixed at `xStar`. -/
theorem algIIIIter_fixed_of_grad_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (D : Matrix (Fin n) (Fin n) ℝ) (xPrev₀ : EuclideanSpace ℝ (Fin n))
    {xStar : EuclideanSpace ℝ (Fin n)} (hgrad : ∇ f xStar = 0) (k : ℕ) :
    algIIIIter f D xPrev₀ xStar k = xStar := by
  induction k using Nat.strong_induction_on with | ind k ih => match k with
    | 0 => simp | 1 => simp [algIIIStep_def, hgrad]
    | k + 2 => rw [algIIIIter_succ_succ, ih (k + 1) (by omega), ih k (by omega)]
               simp [algIIIStep_def, hgrad]

/-- On a diagonal quadratic objective, whenever `x.ofLp i ≠ xPrev.ofLp i`, `backwardGradDiff`
recovers `h i` at `(i, i)`. -/
theorem backwardGradDiff_diagonal_quadraticObj {n : ℕ} (h : Fin n → ℝ)
    (xStar x xPrev : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hne : x.ofLp i ≠ xPrev.ofLp i) :
    backwardGradDiff (quadraticObj (Matrix.diagonal h) xStar) x xPrev i i = h i := by
  have hsymm : (Matrix.diagonal h).IsSymm := Matrix.isSymm_diagonal h
  rw [backwardGradDiff_apply, gradient_quadraticObj hsymm, gradient_quadraticObj hsymm]
  simp only [mulVec_diagonal]
  rw [show h i * (x - xStar).ofLp i - h i * (xPrev - xStar).ofLp i =
    h i * (x.ofLp i - xPrev.ofLp i) by simp; ring, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]

/-- Algorithm IV inner recurrence $\tilde g_k(x)$. -/
noncomputable def algIVDir {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => WithLp.toLp 2 (D *ᵥ (∇ f x).ofLp) | k + 1 => WithLp.toLp 2 (D *ᵥ (∇ f x).ofLp +
      (1 - D * (Optimization.hessianMatrix f x).varDiag) *ᵥ (algIVDir f D x k).ofLp)

/-- Definitional recursion characterization of `algIVDir`. -/
theorem algIVDir_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) : algIVDir f D x k = match k with
      | 0 => WithLp.toLp 2 (D *ᵥ (∇ f x).ofLp) | j + 1 => WithLp.toLp 2 (D *ᵥ (∇ f x).ofLp +
          (1 - D * (Optimization.hessianMatrix f x).varDiag) *ᵥ (algIVDir f D x j).ofLp) := by
  cases k <;> rfl

/-- Base case `k = 0` of `algIVDir`. -/
@[simp, grind =] theorem algIVDir_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    algIVDir f D x 0 = WithLp.toLp 2 (D *ᵥ (∇ f x).ofLp) := rfl

/-- Inductive step `k + 1` of `algIVDir`. -/
@[simp, grind =] theorem algIVDir_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algIVDir f D x (k + 1) = WithLp.toLp 2 (D *ᵥ (∇ f x).ofLp +
      (1 - D * (Optimization.hessianMatrix f x).varDiag) *ᵥ (algIVDir f D x k).ofLp) := rfl

/-- Algorithm IV outer update $x - \tilde g_k(x)$. -/
noncomputable def algIVStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := x - algIVDir f D x k

/-- Definitional expansion of `algIVStep`. -/
theorem algIVStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : algIVStep f D k x = x - algIVDir f D x k := rfl

/-- Algorithm IV outer iteration sequence initialized at `x₀`. -/
noncomputable def algIVIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀ | k + 1 => algIVStep f D k (algIVIter f D x₀ k)

/-- Definitional recursion characterization of `algIVIter`. -/
theorem algIVIter_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : algIVIter f D x₀ k = match k with
      | 0 => x₀ | j + 1 => algIVStep f D j (algIVIter f D x₀ j) := by cases k <;> rfl

/-- Initial iterate `k = 0` of `algIVIter`. -/
@[simp, grind =] theorem algIVIter_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    algIVIter f D x₀ 0 = x₀ := rfl

/-- Inductive step `k + 1` of `algIVIter`. -/
@[simp, grind =] theorem algIVIter_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algIVIter f D x₀ (k + 1) = algIVStep f D k (algIVIter f D x₀ k) := rfl

/-- Unconditional geometric matrix-series representation of `algIVDir`. -/
theorem algIVDir_eq_geomSum {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algIVDir f D x k = WithLp.toLp 2 ((∑ i ∈ Finset.range (k + 1),
      (1 - D * (Optimization.hessianMatrix f x).varDiag) ^ i * D) *ᵥ (∇ f x).ofLp) :=
  recDir_eq_geomSum_vec D (Optimization.hessianMatrix f x).varDiag (∇ f x).ofLp
    (algIVDir f D x) rfl (fun _ ↦ rfl) k

/-- Closed-form matrix identity for `algIVDir` whenever
`(Optimization.hessianMatrix f x).varDiag` is invertible. -/
theorem algIVDir_eq_closedForm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (D : Matrix (Fin n) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hΛ : IsUnit (Optimization.hessianMatrix f x).varDiag) (k : ℕ) :
    algIVDir f D x k = WithLp.toLp 2
      (((1 - (1 - D * (Optimization.hessianMatrix f x).varDiag) ^ (k + 1)) *
        (Optimization.hessianMatrix f x).varDiag⁻¹) *ᵥ (∇ f x).ofLp) := by
  rw [algIVDir_eq_geomSum, recDir_eq_closedForm_aux hΛ (∇ f x).ofLp k]

/-- Whenever `Optimization.hessianMatrix f x` is diagonal,
`(Optimization.hessianMatrix f x).varDiag` equals `Optimization.hessianMatrix f x` and
`algIVDir f D x k = algIIRecDir f D x k`. -/
theorem algIVDir_eq_algIIRecDir_of_isDiag {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (D : Matrix (Fin n) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hdiag : Matrix.IsDiag (Optimization.hessianMatrix f x)) (k : ℕ) :
    (Optimization.hessianMatrix f x).varDiag = Optimization.hessianMatrix f x ∧
      algIVDir f D x k = algIIRecDir f D x k := by
  have hΛ : (Optimization.hessianMatrix f x).varDiag = Optimization.hessianMatrix f x := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.varDiag_apply_of_ne _ hij, hdiag hij]
  refine ⟨hΛ, ?_⟩
  induction k with | zero => rfl | succ k ih => rw [algIVDir_succ, algIIRecDir_succ, hΛ, ih]

/-- Exact unconditional step error decomposition for `algIVStep`. -/
theorem algIVStep_sub_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x xStar : EuclideanSpace ℝ (Fin n)) :
    algIVStep f D k x - xStar =
      WithLp.toLp 2
        (((1 - D * (Optimization.hessianMatrix f x).varDiag) ^ (k + 1)) *ᵥ (x - xStar).ofLp) -
      WithLp.toLp 2 ((∑ i ∈ Finset.range (k + 1),
        (1 - D * (Optimization.hessianMatrix f x).varDiag) ^ i * D) *ᵥ
        (∇ f x - WithLp.toLp 2 ((Optimization.hessianMatrix f x).varDiag *ᵥ
          (x - xStar).ofLp)).ofLp) := by
  set Λ := (Optimization.hessianMatrix f x).varDiag
  set S := ∑ i ∈ Finset.range (k + 1), (1 - D * Λ) ^ i * D
  rw [algIVStep_def, algIVDir_eq_geomSum]; apply WithLp.ofLp_injective 2
  change x.ofLp - S *ᵥ (∇ f x).ofLp - xStar.ofLp =
    ((1 - D * Λ) ^ (k + 1)) *ᵥ (x - xStar).ofLp - S *ᵥ ((∇ f x).ofLp - Λ *ᵥ (x - xStar).ofLp)
  rw [mulVec_sub, mulVec_mulVec, ← one_sub_pow_eq_geomSum_mul D Λ k, sub_mulVec, one_mulVec]
  ext i; simp; ring
private lemma continuousAt_varDiag_hessian_of_contDiffAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) :
    ContinuousAt (fun z ↦ (Optimization.hessianMatrix f z).varDiag) x := by
  have hH := continuousAt_hessianMatrix_of_contDiffAt hf
  refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simpa only [Matrix.varDiag_apply_same] using
      (continuousAt_pi.mp (continuousAt_pi.mp hH i) i)
  · simpa only [Matrix.varDiag_apply_of_ne _ hij] using continuousAt_const

/-- **Diagonal-Hessian local Q-superlinear convergence for Algorithm IV**: for any $C^2$ objective
`f` with `∇ f xStar = 0`, positive-definite diagonal Hessian at `xStar`, `D.PosDef`, and
`Matrix.realSpectralRadius (1 - D * (Optimization.hessianMatrix f xStar).varDiag) < 1`,
Algorithm IV converges locally Q-superlinearly to `xStar`. -/
theorem exists_ball_algIVIter_qSuperlinear_of_isDiag {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f) (hgrad : ∇ f xStar = 0)
    (hHstar : (Optimization.hessianMatrix f xStar).PosDef)
    (hdiag : Matrix.IsDiag (Optimization.hessianMatrix f xStar))
    (hD : D.PosDef)
    (hrho : Matrix.realSpectralRadius (1 - D * (Optimization.hessianMatrix f xStar).varDiag) < 1) :
    ∃ δ > 0, ∀ x₀ ∈ Metric.ball xStar δ, Tendsto (algIVIter f D x₀) atTop (𝓝 xStar) ∧
      Optimization.ConvergesQSuperlinearlyTo (algIVIter f D x₀) xStar := by
  have heq_iter : ∀ x₀, splitIter (algIVStep f D) x₀ = algIVIter f D x₀ := fun x₀ ↦
    funext fun k ↦ by induction k with | zero => rfl | succ k ih => simp [splitIter, ih]
  obtain ⟨δ, hδ, hmain⟩ := exists_ball_splitNewton_qSuperlinear
    (A := fun x ↦ (Optimization.hessianMatrix f x).varDiag) (step := algIVStep f D)
    (P := fun _ ↦ True) hf hgrad
    (continuousAt_varDiag_hessian_of_contDiffAt hf.contDiffAt)
    (algIVDir_eq_algIIRecDir_of_isDiag D hdiag 0).1 hHstar hD hrho
    (Eventually.of_forall fun _ ↦ trivial) (fun k x ↦ algIVStep_sub_eq f D k x xStar)
  exact ⟨δ, hδ, fun x₀ hx₀ ↦ by
    obtain ⟨_, hconv, hsup⟩ := hmain x₀ hx₀; rw [heq_iter] at hconv hsup; exact ⟨hconv, hsup⟩⟩
private lemma isSymm_covSqrt_conj_jacobi {n : ℕ} {Λ H : Matrix (Fin n) (Fin n) ℝ}
    (hΛ : Λ.PosDef) (hH : H.IsSymm) :
    (Matrix.covSqrt Λ * (1 - Λ⁻¹ * H) * Matrix.posDefInvSqrt Λ).IsSymm := by
  set B := Matrix.covSqrt Λ; set Bi := Matrix.posDefInvSqrt Λ
  rw [show B * (1 - Λ⁻¹ * H) * Bi = 1 - Bi * H * Bi by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hΛ.covSqrt_mul_posDefInvSqrt]; congr 1
    calc B * (Λ⁻¹ * H) * Bi = B * ((Bi * Bi) * H) * Bi := by rw [← hΛ.posDefInvSqrt_mul_self]
      _ = (B * Bi) * (Bi * H * Bi) := by simp only [Matrix.mul_assoc]
      _ = Bi * H * Bi := by rw [hΛ.covSqrt_mul_posDefInvSqrt, Matrix.one_mul],
    Matrix.IsSymm, transpose_sub, transpose_one, transpose_mul, transpose_mul,
    hΛ.isSymm_posDefInvSqrt.eq, hH.eq, Matrix.mul_assoc]
private lemma continuousAt_algIVStep {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (D : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f xStar) : ContinuousAt (algIVStep f D k) xStar :=
  (continuousAt_id.sub ((continuous_toEuclideanCLM.continuousAt.comp <|
    continuousAt_finset_range_succ
      (fun i x ↦ (1 - D * (Optimization.hessianMatrix f x).varDiag) ^ i * D) xStar
      (fun i ↦ ((continuousAt_const.sub (continuousAt_const.mul
        (continuousAt_varDiag_hessian_of_contDiffAt hf))).pow i).mul
        continuousAt_const) k).clm_apply
    (hasFDerivAt_gradient_of_contDiffAt hf).continuousAt)).congr (Eventually.of_forall fun x ↦ by
      rw [algIVStep_def, algIVDir_eq_geomSum]; rfl)
private lemma algIVStep_fixed_of_grad_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (D : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hgrad : ∇ f xStar = 0) : algIVStep f D k xStar = xStar := by
  simp [algIVStep_def, algIVDir_eq_geomSum, hgrad]
private lemma mul_div_mul_inv_le {c₁ c₂ η A B : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hη : 0 ≤ η) (hA : 0 ≤ A) (hAB : B ≤ A) :
    c₂ * B * (η * c₁ / (c₂ * A + 1)) * c₁⁻¹ ≤ η := by
  calc c₂ * B * (η * c₁ / (c₂ * A + 1)) * c₁⁻¹ = η * (c₂ * B / (c₂ * A + 1)) := by
        field_simp [hc₁.ne']
    _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by nlinarith)) hη
    _ = η := mul_one η
private lemma algIVStep_weightedNorm_le {n : ℕ}
    {D Λstar Hstar Λy : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) (hΛstar_pd : Λstar.PosDef)
    (hJstar_symm : (Matrix.covSqrt Λstar * (1 - Λstar⁻¹ * Hstar) *
      Matrix.posDefInvSqrt Λstar).IsSymm)
    {c₁ c₂ cD₁ cD₂ q r η : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hcD₁ : 0 < cD₁) (hcD₂ : 0 < cD₂)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hη : 0 < η)
    (hr_eq : Matrix.realSpectralRadius (1 - Λstar⁻¹ * Hstar) + η + η + η = r)
    (hbounds : ∀ z : EuclideanSpace ℝ (Fin n),
      c₁ * ‖z‖ ≤ Matrix.weightedNorm Λstar z ∧ Matrix.weightedNorm Λstar z ≤ c₂ * ‖z‖)
    (hboundsD : ∀ z : EuclideanSpace ℝ (Fin n),
      cD₁ * ‖z‖ ≤ Matrix.weightedNorm D⁻¹ z ∧ Matrix.weightedNorm D⁻¹ z ≤ cD₂ * ‖z‖)
    (hy_T : ‖(Matrix.posDefInvSqrt D * (1 - D * Λy) *
      Matrix.covSqrt D).toEuclideanLin.toContinuousLinearMap‖ ≤ q)
    (hy_invΛ : ‖(Λy⁻¹ - Λstar⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤
      η * c₁ / (c₂ * (‖Hstar.toEuclideanLin.toContinuousLinearMap‖ + 1) + 1))
    (hy_op_invΛ : ‖Λy⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖Λstar⁻¹.toEuclideanLin.toContinuousLinearMap‖ + 1)
    (d rem : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hrem : ‖rem‖ ≤ (η * c₁ / (c₂ * (1 + (cD₂ / cD₁) * q) *
      (‖Λstar⁻¹.toEuclideanLin.toContinuousLinearMap‖ + 1) + 1)) * ‖d‖)
    (hMq : (c₂ * cD₂ / (c₁ * cD₁)) * (c₂ * (‖Λstar⁻¹.toEuclideanLin.toContinuousLinearMap‖ + 1) *
      (‖Hstar.toEuclideanLin.toContinuousLinearMap‖ + 1) / c₁ + 1) * q ^ (k + 1) ≤ η) :
    Matrix.weightedNorm Λstar (d - WithLp.toLp 2 (((1 - (1 - D * Λy) ^ (k + 1)) * Λy⁻¹) *ᵥ
      (Hstar *ᵥ d.ofLp + rem.ofLp))) ≤ r * Matrix.weightedNorm Λstar d := by
  let E := 1 - (1 - D * Λy) ^ (k + 1)
  let v₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((1 - Λstar⁻¹ * Hstar) *ᵥ d.ofLp)
  let v₂ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (((Λstar⁻¹ - Λy⁻¹) * Hstar) *ᵥ d.ofLp)
  let v₃ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
    (((1 - D * Λy) ^ (k + 1)) *ᵥ (Λy⁻¹ *ᵥ (Hstar *ᵥ d.ofLp)))
  let v₄ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((E * Λy⁻¹) *ᵥ rem.ofLp)
  have hdecomp : d - WithLp.toLp 2 ((E * Λy⁻¹) *ᵥ (Hstar *ᵥ d.ofLp + rem.ofLp)) =
      v₁ + v₂ + v₃ - v₄ := by
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, E, v₁, v₂, v₃, v₄, mulVec_add, sub_mulVec,
      one_mulVec, Matrix.sub_mul, Matrix.one_mul, mulVec_mulVec, Matrix.mul_assoc]
    ext i; simp; ring
  have hd_le : ‖d‖ ≤ c₁⁻¹ * Matrix.weightedNorm Λstar d := by
    rw [inv_mul_eq_div, le_div_iff₀ hc₁]; linarith [(hbounds d).1]
  have ht1 : Matrix.weightedNorm Λstar v₁ ≤
      Matrix.realSpectralRadius (1 - Λstar⁻¹ * Hstar) * Matrix.weightedNorm Λstar d :=
    weightedNorm_mulVec_le_of_conj_isSymm hΛstar_pd hJstar_symm d
  let opH := ‖Hstar.toEuclideanLin.toContinuousLinearMap‖
  let opΛ := ‖Λstar⁻¹.toEuclideanLin.toContinuousLinearMap‖
  have ht2 : Matrix.weightedNorm Λstar v₂ ≤ η * Matrix.weightedNorm Λstar d := by
    have heq : v₂ = -((Λy⁻¹ - Λstar⁻¹).toEuclideanLin.toContinuousLinearMap
        (Hstar.toEuclideanLin.toContinuousLinearMap d)) := by
      apply WithLp.ofLp_injective 2; change ((Λstar⁻¹ - Λy⁻¹) * Hstar) *ᵥ d.ofLp = _
      simp [toEuclideanCLM_apply, ← mulVec_mulVec, sub_mulVec, neg_sub]
    have h2 : ‖v₂‖ ≤ opH * ‖(Λy⁻¹ - Λstar⁻¹).toEuclideanLin.toContinuousLinearMap‖ * ‖d‖ := by
      rw [heq, norm_neg]; exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_left (Hstar.toEuclideanLin.toContinuousLinearMap.le_opNorm d)
          (norm_nonneg _)).trans_eq (by ring))
    have hprod : c₂ * opH * ‖(Λy⁻¹ - Λstar⁻¹).toEuclideanLin.toContinuousLinearMap‖ * c₁⁻¹ ≤ η :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_invΛ (by positivity))
        (inv_pos.mpr hc₁).le).trans
        (mul_div_mul_inv_le hc₁ hc₂.le hη.le (by positivity) (by linarith))
    exact (hbounds v₂).2.trans (((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
      hd_le (by positivity))) hc₂.le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hprod (Matrix.weightedNorm_nonneg _ _)))
  have ht3 : Matrix.weightedNorm Λstar v₃ ≤ η * Matrix.weightedNorm Λstar d := by
    let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Λy⁻¹ *ᵥ (Hstar *ᵥ d.ofLp))
    have hpow_z : Matrix.weightedNorm Λstar v₃ ≤
        (c₂ * cD₂ / (c₁ * cD₁)) * q ^ (k + 1) * Matrix.weightedNorm Λstar z := by
      have h2 : ‖v₃‖ ≤ cD₁⁻¹ * Matrix.weightedNorm D⁻¹ v₃ := by
        rw [inv_mul_eq_div, le_div_iff₀ hcD₁]; linarith [(hboundsD v₃).1]
      have h5 : ‖z‖ ≤ c₁⁻¹ * Matrix.weightedNorm Λstar z := by
        rw [inv_mul_eq_div, le_div_iff₀ hc₁]; linarith [(hbounds z).1]
      have h3 := (weightedNorm_inv_pow_one_sub_le hD hy_T (k + 1) z).trans
        (mul_le_mul_of_nonneg_left ((hboundsD z).2.trans (mul_le_mul_of_nonneg_left h5 hcD₂.le))
          (pow_nonneg hq0 _))
      exact (hbounds v₃).2.trans ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
        (inv_pos.mpr hcD₁).le)) hc₂.le).trans_eq (by ring))
    have hz_norm : ‖z‖ ≤ (opΛ + 1) * (opH + 1) * c₁⁻¹ * Matrix.weightedNorm Λstar d :=
      ((ContinuousLinearMap.le_opNorm Λy⁻¹.toEuclideanLin.toContinuousLinearMap _).trans
        (mul_le_mul_of_nonneg_left (Hstar.toEuclideanLin.toContinuousLinearMap.le_opNorm d)
          (norm_nonneg _))).trans ((mul_le_mul hy_op_invΛ (mul_le_mul (by linarith : opH ≤ opH + 1)
            hd_le (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq
            (by ring))
    have hwz : Matrix.weightedNorm Λstar z ≤
        (c₂ * (opΛ + 1) * (opH + 1) / c₁ + 1) * Matrix.weightedNorm Λstar d := by
      have h1 : Matrix.weightedNorm Λstar z ≤
          (c₂ * (opΛ + 1) * (opH + 1) / c₁) * Matrix.weightedNorm Λstar d :=
        ((hbounds z).2.trans (mul_le_mul_of_nonneg_left hz_norm hc₂.le)).trans_eq
          (by field_simp [hc₁.ne'])
      nlinarith [Matrix.weightedNorm_nonneg Λstar d]
    exact hpow_z.trans (((mul_le_mul_of_nonneg_left hwz (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hMq (Matrix.weightedNorm_nonneg _ _)))
  have ht4 : Matrix.weightedNorm Λstar v₄ ≤ η * Matrix.weightedNorm Λstar d := by
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Λy⁻¹ *ᵥ rem.ofLp)
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (((1 - D * Λy) ^ (k + 1)) *ᵥ w.ofLp)
    have hpow_w : ‖u‖ ≤ (cD₂ / cD₁) * q * ‖w‖ := by
      have hcomb : cD₁ * ‖u‖ ≤ q * (cD₂ * ‖w‖) := (hboundsD u).1.trans
        ((weightedNorm_inv_pow_one_sub_le hD hy_T (k + 1) w).trans (mul_le_mul
          ((pow_le_pow_of_le_one hq0 hq1.le (Nat.succ_pos k)).trans_eq (pow_one q))
          (hboundsD w).2 (Matrix.weightedNorm_nonneg _ _) hq0))
      calc ‖u‖ ≤ q * (cD₂ * ‖w‖) / cD₁ := (le_div_iff₀ hcD₁).mpr (by linarith)
        _ = (cD₂ / cD₁) * q * ‖w‖ := by ring
    have hv4_eq : v₄ = w - u := by
      apply WithLp.ofLp_injective 2; change (E * Λy⁻¹) *ᵥ rem.ofLp = w.ofLp - u.ofLp
      simp only [E, w, u, Matrix.sub_mul, Matrix.one_mul, sub_mulVec, mulVec_mulVec]
    have hv4_norm : ‖v₄‖ ≤ (1 + (cD₂ / cD₁) * q) * (opΛ + 1) * ‖rem‖ :=
      (by rw [hv4_eq]; linarith [norm_sub_le w u, hpow_w] : ‖v₄‖ ≤ (1 + (cD₂ / cD₁) * q) *
        ‖w‖).trans ((mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm
          Λy⁻¹.toEuclideanLin.toContinuousLinearMap rem).trans (mul_le_mul_of_nonneg_right
            hy_op_invΛ (norm_nonneg _))) (by positivity)).trans_eq (by ring))
    set den4 := c₂ * ((1 + (cD₂ / cD₁) * q) * (opΛ + 1)) + 1
    have hrem_bd := hv4_norm.trans (mul_le_mul_of_nonneg_left
      ((by simpa only [den4, mul_assoc] using hrem : ‖rem‖ ≤ (η * c₁ / den4) * ‖d‖).trans
        (mul_le_mul_of_nonneg_left hd_le (by positivity))) (by positivity))
    have hprod4 := mul_div_mul_inv_le hc₁ hc₂.le hη.le
      (by positivity : 0 ≤ (1 + (cD₂ / cD₁) * q) * (opΛ + 1)) le_rfl
    exact (hbounds v₄).2.trans (((mul_le_mul_of_nonneg_left hrem_bd hc₂.le).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_right hprod4 (Matrix.weightedNorm_nonneg _ _)))
  have htri : Matrix.weightedNorm Λstar (v₁ + v₂ + v₃ - v₄) ≤
      Matrix.weightedNorm Λstar v₁ + Matrix.weightedNorm Λstar v₂ +
      Matrix.weightedNorm Λstar v₃ + Matrix.weightedNorm Λstar v₄ := by
    have h1234 := Matrix.weightedNorm_add_le_of_posSemidef hΛstar_pd.posSemidef (v₁ + v₂ + v₃) (-v₄)
    rw [← sub_eq_add_neg, Matrix.weightedNorm_neg] at h1234
    linarith [h1234, Matrix.weightedNorm_add_le_of_posSemidef hΛstar_pd.posSemidef (v₁ + v₂) v₃,
      Matrix.weightedNorm_add_le_of_posSemidef hΛstar_pd.posSemidef v₁ v₂]
  rw [hdecomp]; linarith [ht1, ht2, ht3, ht4, htri, (by rw [← hr_eq]; ring :
    Matrix.realSpectralRadius (1 - Λstar⁻¹ * Hstar) * Matrix.weightedNorm Λstar d +
      η * Matrix.weightedNorm Λstar d + η * Matrix.weightedNorm Λstar d +
      η * Matrix.weightedNorm Λstar d = r * Matrix.weightedNorm Λstar d)]
private lemma linear_rate_of_tail_contraction {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    {c₁ r₀ r : ℝ} (hc₁ : 0 < c₁) (hr₀_pos : 0 < r₀) (hr_pos : 0 < r) (hr1 : r < 1)
    (hbounds : ∀ z : EuclideanSpace ℝ (Fin n), c₁ * ‖z‖ ≤ Matrix.weightedNorm Λ z)
    (K₀ : ℕ) (hw0 : Matrix.weightedNorm Λ (x K₀ - xStar) < c₁ * (r₀ / 2))
    (hcontract : ∀ m : ℕ, dist (x (K₀ + m)) xStar < r₀ →
      Matrix.weightedNorm Λ (x (K₀ + (m + 1)) - xStar) ≤
        r * Matrix.weightedNorm Λ (x (K₀ + m) - xStar)) :
    Tendsto x atTop (𝓝 xStar) ∧
      (∀ᶠ k in atTop,
        Matrix.weightedNorm Λ (x (k + 1) - xStar) ≤ r * Matrix.weightedNorm Λ (x k - xStar)) ∧
      (∃ C > 0, ∀ k : ℕ, ‖x k - xStar‖ ≤ C * r ^ k) := by
  have hd_lt : ∀ y, Matrix.weightedNorm Λ (y - xStar) < c₁ * (r₀ / 2) →
      dist y xStar < r₀ := fun y hy ↦ by
    simpa [dist_eq_norm] using ((mul_lt_mul_iff_right₀ hc₁).mp
      ((hbounds _).trans_lt hy)).trans (half_lt_self hr₀_pos)
  have hstay : ∀ m : ℕ,
      Matrix.weightedNorm Λ (x (K₀ + m) - xStar) < c₁ * (r₀ / 2) ∧ dist (x (K₀ + m)) xStar < r₀ :=
    fun m ↦ by induction m with | zero => exact ⟨hw0, hd_lt _ hw0⟩ | succ m ih =>
      have hw_s := (hcontract m ih.2).trans_lt <| (mul_le_mul_of_nonneg_right hr1.le
        (Matrix.weightedNorm_nonneg _ _)).trans_lt (by simpa using ih.1)
      exact ⟨hw_s, hd_lt _ hw_s⟩
  have hgeom : ∀ m : ℕ, Matrix.weightedNorm Λ (x (K₀ + m) - xStar) ≤
      r ^ m * Matrix.weightedNorm Λ (x K₀ - xStar) := fun m ↦ by
    induction m with | zero => simp | succ m ih => exact (hcontract m (hstay m).2).trans <|
      (mul_le_mul_of_nonneg_left ih hr_pos.le).trans_eq (by rw [pow_succ', mul_assoc])
  have htail_norm : ∀ m : ℕ,
      ‖x (K₀ + m) - xStar‖ ≤ (Matrix.weightedNorm Λ (x K₀ - xStar) / c₁) * r ^ m :=
    fun m ↦ (calc ‖x (K₀ + m) - xStar‖ ≤ (r ^ m * Matrix.weightedNorm Λ (x K₀ - xStar)) / c₁ :=
        (le_div_iff₀ hc₁).mpr (by linarith [(hbounds _).trans (hgeom m)])
      _ = (Matrix.weightedNorm Λ (x K₀ - xStar) / c₁) * r ^ m := by ring)
  set C := max (max ((Finset.range (K₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K₀)⟩
    fun j ↦ ‖x j - xStar‖ / r ^ j) (Matrix.weightedNorm Λ (x K₀ - xStar) / (c₁ * r ^ K₀))) 1
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr <| (tendsto_add_atTop_iff_nat K₀).mp <| by
    simpa [Nat.add_comm] using squeeze_zero (fun _ ↦ norm_nonneg _) htail_norm <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr1).const_mul
        (Matrix.weightedNorm Λ (x K₀ - xStar) / c₁),
    eventually_atTop.mpr ⟨K₀, fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; exact hcontract m (hstay m).2⟩,
    ⟨C, by positivity, fun k ↦ ?_⟩⟩
  by_cases hk : k ≤ K₀
  · exact (div_le_iff₀ (pow_pos hr_pos k)).mp <| (Finset.le_sup' (f := fun j ↦ ‖x j - xStar‖ /
      r ^ j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : K₀ ≤ k)
    exact ((htail_norm m).trans_eq (by rw [pow_add r K₀ m]; field_simp [hc₁.ne',
      (pow_pos hr_pos K₀).ne'])).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) (pow_nonneg hr_pos.le _))

/-- **General-Hessian local Q-linear convergence for Algorithm IV**: when `∇ f xStar = 0`,
`hessianMatrix f xStar > 0`, `D > 0`, `ρ(I - D Λ_*) < 1`, and `ρ(I - Λ_*⁻¹ H_*) < r < 1`,
Algorithm IV converges locally Q-linearly to `xStar` in
`Matrix.weightedNorm (Optimization.hessianMatrix f xStar).varDiag` with global bound
`‖x k - xStar‖ ≤ C * r ^ k`. -/
theorem exists_ball_algIVIter_linear_of_jacobi_lt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hf : ContDiff ℝ 2 f) (hgrad : ∇ f xStar = 0)
    (hHstar : (Optimization.hessianMatrix f xStar).PosDef) (hD : D.PosDef)
    (hrho : Matrix.realSpectralRadius (1 - D * (Optimization.hessianMatrix f xStar).varDiag) < 1)
    (hjac : Matrix.realSpectralRadius (1 - (Optimization.hessianMatrix f xStar).varDiag⁻¹ *
      Optimization.hessianMatrix f xStar) < r) (hr1 : r < 1) :
    ∃ δ > 0, ∀ x₀ ∈ Metric.ball xStar δ,
      Tendsto (algIVIter f D x₀) atTop (𝓝 xStar) ∧
      (∀ᶠ k in atTop,
        Matrix.weightedNorm (Optimization.hessianMatrix f xStar).varDiag
          (algIVIter f D x₀ (k + 1) - xStar) ≤
          r * Matrix.weightedNorm (Optimization.hessianMatrix f xStar).varDiag
            (algIVIter f D x₀ k - xStar)) ∧
      (∃ C > 0, ∀ k : ℕ, ‖algIVIter f D x₀ k - xStar‖ ≤ C * r ^ k) := by
  set Λstar := (Optimization.hessianMatrix f xStar).varDiag
  set Hstar := Optimization.hessianMatrix f xStar
  have hHstar_symm : Hstar.IsSymm := hHstar.isHermitian
  have hΛstar_pd : Λstar.PosDef := hHstar.posDef_varDiag
  have hΛstar_symm : Λstar.IsSymm := hΛstar_pd.isHermitian
  set η := (r - Matrix.realSpectralRadius (1 - Λstar⁻¹ * Hstar)) / 3
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  set B_D := Matrix.covSqrt D; set Bi_D := Matrix.posDefInvSqrt D
  set q := (Matrix.realSpectralRadius (1 - D * Λstar) + 1) / 2
  have hq_pos : 0 < q := by
    dsimp only [q]; linarith [Matrix.realSpectralRadius_nonneg (1 - D * Λstar)]
  have hq_lt1 : q < 1 := by dsimp only [q]; linarith
  obtain ⟨c₁, hc₁, c₂, hc₂, hbounds⟩ := exists_pos_weightedNorm_bounds_of_posDef hΛstar_pd
  obtain ⟨cD₁, hcD₁, cD₂, hcD₂, hboundsD⟩ := exists_pos_weightedNorm_bounds_of_posDef hD.inv
  have hΛ_cont := continuousAt_varDiag_hessian_of_contDiffAt (hf.contDiffAt (x := xStar))
  have hev_T : ∀ᶠ x in 𝓝 xStar,
      ‖(Bi_D * (1 - D * (Optimization.hessianMatrix f x).varDiag) *
        B_D).toEuclideanLin.toContinuousLinearMap‖ ≤ q :=
    (((continuous_norm.tendsto _).comp (continuous_toEuclideanCLM.continuousAt.comp
      ((continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul hΛ_cont))).mul
        continuousAt_const))).eventually (Iio_mem_nhds (by
          simp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply]
          rw [opNorm_posDefInvSqrt_conj_eq hD hΛstar_symm]; dsimp only [q]; linarith))).mono
      fun _ hx ↦ hx.le
  have hdet_ne : Λstar.det ≠ 0 :=
    isUnit_iff_ne_zero.mp (Λstar.isUnit_iff_isUnit_det.mp hΛstar_pd.isUnit)
  have hev_det_Λ : ∀ᶠ x in 𝓝 xStar, IsUnit (Optimization.hessianMatrix f x).varDiag :=
    (((continuous_id.matrix_det.tendsto Λstar).comp hΛ_cont).eventually_ne hdet_ne).mono
      fun x hx ↦ (Optimization.hessianMatrix f x).varDiag.isUnit_iff_isUnit_det.mpr
        (isUnit_iff_ne_zero.mpr hx)
  have hinvΛ_cont : ContinuousAt (fun x ↦ ((Optimization.hessianMatrix f x).varDiag)⁻¹) xStar :=
    (continuousAt_matrix_inv Λstar
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet_ne)).comp hΛ_cont
  have hev_rem := Asymptotics.isLittleO_iff.mp (by
    simpa only [hgrad, sub_zero, toEuclideanCLM_apply] using
      (hasFDerivAt_gradient_of_contDiffAt (hf.contDiffAt (x := xStar))).isLittleO :
      (fun x ↦ ∇ f x - WithLp.toLp 2 (Hstar *ᵥ (x - xStar).ofLp)) =o[𝓝 xStar] fun x ↦ x - xStar)
    (by positivity : 0 < η * c₁ / (c₂ * (1 + (cD₂ / cD₁) * q) *
      (‖Λstar⁻¹.toEuclideanLin.toContinuousLinearMap‖ + 1) + 1))
  have hev_invΛ : ∀ᶠ x in 𝓝 xStar,
      ‖((Optimization.hessianMatrix f x).varDiag⁻¹ -
        Λstar⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤
        η * c₁ / (c₂ * (‖Hstar.toEuclideanLin.toContinuousLinearMap‖ + 1) + 1) :=
    ((tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_toEuclideanCLM_sub_self hinvΛ_cont)).eventually
      (Iio_mem_nhds (by positivity))).mono fun _ hx ↦ hx.le
  have hev_op_invΛ : ∀ᶠ x in 𝓝 xStar,
      ‖(Optimization.hessianMatrix f x).varDiag⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖Λstar⁻¹.toEuclideanLin.toContinuousLinearMap‖ + 1 :=
    (((continuous_norm.tendsto _).comp ((continuous_toEuclideanCLM.tendsto Λstar⁻¹).comp
      hinvΛ_cont)).eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ hx ↦ hx.le
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp
    (hev_T.and (hev_det_Λ.and (hev_rem.and (hev_invΛ.and hev_op_invΛ))))
  set M_q := (c₂ * cD₂ / (c₁ * cD₁)) * (c₂ * (‖Λstar⁻¹.toEuclideanLin.toContinuousLinearMap‖ + 1) *
    (‖Hstar.toEuclideanLin.toContinuousLinearMap‖ + 1) / c₁ + 1)
  have hlim_Mq : Tendsto (fun k : ℕ ↦ M_q * q ^ (k + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1)).const_mul M_q
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hlim_Mq.eventually (Iio_mem_nhds hη_pos))
  have hfix : ∀ k, algIVIter f D xStar k = xStar := fun k ↦ by
    induction k with | zero => rfl | succ k ih =>
      simp [algIVIter_succ, ih, algIVStep_fixed_of_grad_zero D k hgrad]
  have hiter_cont : ∀ k : ℕ, ContinuousAt (fun x₀ ↦ algIVIter f D x₀ k) xStar := fun k ↦ by
    induction k with | zero => exact continuousAt_id | succ k ih =>
      exact ContinuousAt.comp (g := algIVStep f D k) (f := fun x₀ ↦ algIVIter f D x₀ k)
        (by rw [hfix k]; exact continuousAt_algIVStep D k hf.contDiffAt) ih
  have hK0_ball : ∀ᶠ x₀ in 𝓝 xStar,
      Matrix.weightedNorm Λstar (algIVIter f D x₀ K₀ - xStar) < c₁ * (r₀ / 2) := by
    have hlim_norm := tendsto_zero_iff_norm_tendsto_zero.mp (by
      simpa [hfix K₀] using (hiter_cont K₀).tendsto.sub (tendsto_const_nhds (x := xStar)))
    filter_upwards [hlim_norm.eventually (Iio_mem_nhds (by positivity : 0 < (c₁ / c₂) * (r₀ / 2)))]
      with x₀ hx₀
    have heq : c₂ * ((c₁ / c₂) * (r₀ / 2)) = c₁ * (r₀ / 2) := by field_simp [hc₂.ne']
    linarith [(hbounds (algIVIter f D x₀ K₀ - xStar)).2, mul_lt_mul_of_pos_left hx₀ hc₂]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hK0_ball
  refine ⟨δ, hδ_pos, fun x₀ hx₀ ↦ linear_rate_of_tail_contraction hc₁ hr₀_pos
    (lt_of_le_of_lt (Matrix.realSpectralRadius_nonneg _) hjac) hr1 (fun z ↦ (hbounds z).1)
    K₀ (hδ hx₀) fun m hm ↦ ?_⟩
  obtain ⟨hy_T, hy_unit, hy_rem, hy_invΛ, hy_op_invΛ⟩ := hr₀ hm
  set y := algIVIter f D x₀ (K₀ + m); set d := y - xStar
  set rem := ∇ f y - WithLp.toLp 2 (Hstar *ᵥ d.ofLp)
  rw [show algIVIter f D x₀ (K₀ + (m + 1)) - xStar = d - WithLp.toLp 2 (((1 - (1 - D *
      (Optimization.hessianMatrix f y).varDiag) ^ (K₀ + m + 1)) *
      (Optimization.hessianMatrix f y).varDiag⁻¹) *ᵥ (Hstar *ᵥ d.ofLp + rem.ofLp)) by
    have hs : (∇ f y).ofLp = Hstar *ᵥ d.ofLp + rem.ofLp := by ext i; simp [rem]
    rw [show K₀ + (m + 1) = (K₀ + m) + 1 by omega, algIVIter_succ, algIVStep_def,
      algIVDir_eq_closedForm D hy_unit, sub_right_comm, ← hs]]
  exact algIVStep_weightedNorm_le hD hΛstar_pd (isSymm_covSqrt_conj_jacobi hΛstar_pd hHstar_symm)
    hc₁ hc₂ hcD₁ hcD₂ hq_pos.le hq_lt1 hη_pos (by dsimp only [η]; ring) hbounds hboundsD
    hy_T hy_invΛ hy_op_invΛ d rem (K₀ + m) hy_rem (hK₀ (K₀ + m) (Nat.le_add_right K₀ m)).le
end AlgorithmsIIIAndIV
end Papers.arxiv_2403_11115
