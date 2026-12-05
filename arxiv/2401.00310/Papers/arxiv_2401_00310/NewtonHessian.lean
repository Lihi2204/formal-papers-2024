module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Iterative
   approximations of periodic trajectories for nonlinear systems with discontinuous inputs",
   arXiv:2401.00310 (v1), https://arxiv.org/abs/2401.00310v1, DOI:
   https://doi.org/10.1109/LCSYS.2025.3579409. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2401_00310.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Assumption $(A6)$ and Component Hessian Norm Bound

This module formalizes assumption $(A6)$ and the Appendix bilinear Hessian norm estimate (A.6)
of Zuyev and Benner (`arXiv:2401.00310v1`):

- Component Hessian matrices (`componentHessianMatrix`) and the coordinate bilinear inner-product
  identity (`bilinear_ofLp_eq_inner_componentHessianMatrix`).
- Assumption $(A6)$ (`HasHessianBoundOn`) bounding the Euclidean $2$-norm of each component
  Hessian matrix on a domain $D \subseteq \mathbb{R}^n$.
- Appendix norm estimate (A.6) (`norm_bilinear_apply_le_of_componentHessianMatrix`,
  `norm_hessian_apply_le`, and `norm_hessian_le`).

All results are proved under standard Lean axioms.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2401_00310

/-! ### Part 1: Assumption $(A6)$ and Component Hessian Norm Bound (Equation (A.6)) -/

/-- Component Hessian matrix associated to a continuous bilinear map
$B : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}^n$ and coordinate $k \in \{1, \dots, n\}$,
whose $(i, j)$-entry is $(B(e_j, e_i))_k$. -/
noncomputable def componentHessianMatrix {n : ℕ}
    (B : StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n) (k : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)).ofLp k

theorem componentHessianMatrix_def {n : ℕ}
    (B : StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n) (k : Fin n) :
    componentHessianMatrix B k =
      Matrix.of fun i j ↦ (B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)).ofLp k := by
  rfl

@[simp]
theorem componentHessianMatrix_apply {n : ℕ}
    (B : StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n) (k i j : Fin n) :
    componentHessianMatrix B k i j =
      (B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)).ofLp k := by
  rfl

private lemma stateVec_eq_sum_single {n : ℕ} (ξ : StateVec n) :
    ξ = ∑ i : Fin n, ξ.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  ext m
  simp [Pi.single_apply]

/-- Bilinear coordinate identity expressing $(B(\xi_2, \xi_1))_k$ as the inner product
$\langle \xi_1, H_k \xi_2 \rangle$ with the component Hessian matrix $H_k$. -/
theorem bilinear_ofLp_eq_inner_componentHessianMatrix {n : ℕ}
    (B : StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n) (k : Fin n) (ξ₁ ξ₂ : StateVec n) :
    (B ξ₂ ξ₁).ofLp k = inner ℝ ξ₁ (matCLM (componentHessianMatrix B k) ξ₂) := by
  have h1 := stateVec_eq_sum_single ξ₁
  have h2 := stateVec_eq_sum_single ξ₂
  have hB : B ξ₂ ξ₁ =
      ∑ j : Fin n, ∑ i : Fin n,
        (ξ₂.ofLp j * ξ₁.ofLp i) •
          B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    conv_lhs => rw [h2, h1]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
  rw [hB, PiLp.inner_apply, ofLp_matCLM_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, componentHessianMatrix_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Assumption $(A6)$**: $g \in C^2(D; \mathbb{R}^n)$ has Jacobian $g'$ and second Fréchet
derivative $g''$ continuous on $D$, and the Euclidean $2$-norm of every component Hessian matrix
of $g''(\xi)$ is bounded by $\bar H \ge 0$ on $D$. -/
def HasHessianBoundOn {n : ℕ} (D : Set (StateVec n))
    (g : StateVec n → StateVec n)
    (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n)
    (Hbar : ℝ) : Prop :=
  0 ≤ Hbar ∧ ContDiffOn ℝ 2 g D ∧
    (∀ ξ ∈ D, HasFDerivAt g (matCLM (g' ξ)) ξ) ∧
    (∀ ξ ∈ D, HasFDerivAt (fun ζ ↦ matCLM (g' ζ)) (g'' ξ) ξ) ∧
    ContinuousOn g'' D ∧
    ∀ ξ ∈ D, ∀ k : Fin n, ‖componentHessianMatrix (g'' ξ) k‖ ≤ Hbar

theorem hasHessianBoundOn_def {n : ℕ} (D : Set (StateVec n))
    (g : StateVec n → StateVec n)
    (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n)
    (Hbar : ℝ) :
    HasHessianBoundOn D g g' g'' Hbar =
      (0 ≤ Hbar ∧ ContDiffOn ℝ 2 g D ∧
        (∀ ξ ∈ D, HasFDerivAt g (matCLM (g' ξ)) ξ) ∧
        (∀ ξ ∈ D, HasFDerivAt (fun ζ ↦ matCLM (g' ζ)) (g'' ξ) ξ) ∧
        ContinuousOn g'' D ∧
        ∀ ξ ∈ D, ∀ k : Fin n, ‖componentHessianMatrix (g'' ξ) k‖ ≤ Hbar) := by rfl

@[simp]
theorem hasHessianBoundOn_iff {n : ℕ} {D : Set (StateVec n)}
    {g : StateVec n → StateVec n}
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n}
    {Hbar : ℝ} :
    HasHessianBoundOn D g g' g'' Hbar ↔
      0 ≤ Hbar ∧ ContDiffOn ℝ 2 g D ∧
        (∀ ξ ∈ D, HasFDerivAt g (matCLM (g' ξ)) ξ) ∧
        (∀ ξ ∈ D, HasFDerivAt (fun ζ ↦ matCLM (g' ζ)) (g'' ξ) ξ) ∧
        ContinuousOn g'' D ∧
        ∀ ξ ∈ D, ∀ k : Fin n, ‖componentHessianMatrix (g'' ξ) k‖ ≤ Hbar := by rfl

/-- Pointwise bilinear norm bound from component Hessian bounds via Cauchy–Schwarz:
if $\|H_k\| \le \bar H$ for all $k$, then $\|B(\xi_2, \xi_1)\| \le \sqrt{n} \bar H \|\xi_1\|
\|\xi_2\|$. -/
theorem norm_bilinear_apply_le_of_componentHessianMatrix {n : ℕ}
    {B : StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n} {Hbar : ℝ} (hHbar : 0 ≤ Hbar)
    (hbnd : ∀ k : Fin n, ‖componentHessianMatrix B k‖ ≤ Hbar) (ξ₁ ξ₂ : StateVec n) :
    ‖B ξ₂ ξ₁‖ ≤ Real.sqrt n * Hbar * ‖ξ₁‖ * ‖ξ₂‖ := by
  have hcomp : ∀ k : Fin n, ‖(B ξ₂ ξ₁).ofLp k‖ ≤ Hbar * ‖ξ₁‖ * ‖ξ₂‖ := fun k ↦ by
    rw [Real.norm_eq_abs, bilinear_ofLp_eq_inner_componentHessianMatrix]
    calc |inner ℝ ξ₁ (matCLM (componentHessianMatrix B k) ξ₂)|
        ≤ ‖ξ₁‖ * ‖matCLM (componentHessianMatrix B k) ξ₂‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ξ₁‖ * (‖componentHessianMatrix B k‖ * ‖ξ₂‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ξ₁)
          rw [← norm_matCLM]
          exact (matCLM (componentHessianMatrix B k)).le_opNorm ξ₂
      _ ≤ ‖ξ₁‖ * (Hbar * ‖ξ₂‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hbnd k) (norm_nonneg ξ₂)) (norm_nonneg ξ₁)
      _ = Hbar * ‖ξ₁‖ * ‖ξ₂‖ := by ring
  have hsq : ‖B ξ₂ ξ₁‖ ^ 2 ≤ (Real.sqrt n * Hbar * ‖ξ₁‖ * ‖ξ₂‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ k : Fin n, ‖(B ξ₂ ξ₁).ofLp k‖ ^ 2
        ≤ ∑ _k : Fin n, (Hbar * ‖ξ₁‖ * ‖ξ₂‖) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcomp k) 2
      _ = (n : ℝ) * (Hbar * ‖ξ₁‖ * ‖ξ₂‖) ^ 2 := by simp
      _ = (Real.sqrt n * Hbar * ‖ξ₁‖ * ‖ξ₂‖) ^ 2 := by
          have hsn : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
          nlinarith
  have hrhs_nn : 0 ≤ Real.sqrt n * Hbar * ‖ξ₁‖ * ‖ξ₂‖ := by positivity
  nlinarith [norm_nonneg (B ξ₂ ξ₁), sq_nonneg (‖B ξ₂ ξ₁‖ - Real.sqrt n * Hbar * ‖ξ₁‖ * ‖ξ₂‖)]

/-- **Appendix equation (A.6)**: under assumption $(A6)$,
$\|g''(\xi)(\xi_2, \xi_1)\| \le \sqrt{n} \bar H \|\xi_1\| \|\xi_2\|$ for all $\xi \in D$ and
$\xi_1, \xi_2 \in \mathbb{R}^n$. -/
theorem norm_hessian_apply_le {n : ℕ} {D : Set (StateVec n)}
    {g : StateVec n → StateVec n}
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n} {Hbar : ℝ}
    (hA6 : HasHessianBoundOn D g g' g'' Hbar) {ξ : StateVec n} (hξ : ξ ∈ D)
    (ξ₁ ξ₂ : StateVec n) :
    ‖g'' ξ ξ₂ ξ₁‖ ≤ Real.sqrt n * Hbar * ‖ξ₁‖ * ‖ξ₂‖ :=
  norm_bilinear_apply_le_of_componentHessianMatrix hA6.1 (hA6.2.2.2.2.2 ξ hξ) ξ₁ ξ₂

/-- Operator norm consequence of equation (A.6): $\|g''(\xi)\| \le \sqrt{n} \bar H$ for all
$\xi \in D$. -/
theorem norm_hessian_le {n : ℕ} {D : Set (StateVec n)}
    {g : StateVec n → StateVec n}
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {g'' : StateVec n → StateVec n →L[ℝ] StateVec n →L[ℝ] StateVec n} {Hbar : ℝ}
    (hA6 : HasHessianBoundOn D g g' g'' Hbar) {ξ : StateVec n} (hξ : ξ ∈ D) :
    ‖g'' ξ‖ ≤ Real.sqrt n * Hbar := by
  have hHbar : 0 ≤ Hbar := hA6.1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ₂ ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ₁ ↦ ?_
  exact (norm_hessian_apply_le hA6 hξ ξ₁ ξ₂).trans_eq (by ring)

end Papers.arxiv_2401_00310
