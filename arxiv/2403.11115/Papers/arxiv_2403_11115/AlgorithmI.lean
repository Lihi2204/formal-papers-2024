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

public import Papers.arxiv_2403_11115.OptimalControl

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Algorithm I: Forward Splitting-Newton Iteration and Superlinear Convergence

This module formalizes Section III.A of `arXiv:2403.11115` under standard Lean axioms:
1. **Algorithm I definitions and recurrence bridges (`\eqref{forwite}`,
   `\eqref{barzxstar}`–`\eqref{debarzxstar}`)**: `algIDir`, `algIStep`, `algIIter`, exact Newton
   recovery at `R = 0`, equivalence with `Optimization.splittingNewtonDir` and geometric matrix
   sums, stationary fixed points, and Fréchet derivatives at stationary points.
2. **Spectral contraction, positive definiteness, and Lyapunov descent**: spectral radius bounds
   $\rho((R + H)^{-1} R) < 1$, $\rho(((R + H)^{-1} R)^{k+1}) < 1$, and
   $\rho(I - ((R + H)^{-1} R)^{k+1}) < 1$; positive definiteness of
   $((R + H)^{-1} R)^{k+1} H^{-1}$ (`\eqref{deltav}`–lines 284–296) and
   $(I - ((R + H)^{-1} R)^{k+1}) H^{-1}$; and uniform local strict Lyapunov descent
   $f(\mathrm{algIStep}\ f\ R\ k\ x) < f(x)$ for $x \ne x_*$ near a non-degenerate stationary
   point.
3. **Convergence rate analysis (`\label{thmmain0}`, `\eqref{conrate2}`)**: exact global weighted
   contraction and Q-superlinear convergence on centered positive-definite quadratics
   `quadraticObj H xStar`, one-step $R$-weighted remainder bound `algIStep_weightedNorm_sub_le`,
   asymptotic Newton error `newtonError_isLittleO`, local Q-superlinear convergence
   `exists_ball_algIIter_qSuperlinear` around a $C^2$ stationary point with $H(x_*) > 0$, and the
   strictly convex specialization `exists_ball_algIIter_qSuperlinear_of_strictConvexOn`.
4. **Sharpness counterexamples and multivariable witness**: 1D $C^2$ strictly convex examples
   certifying the Section III.A errata and a non-quadratic `Fin 2` witness.

## Main declarations

- `Papers.arxiv_2403_11115.algIDir`, `Papers.arxiv_2403_11115.algIStep`,
  `Papers.arxiv_2403_11115.algIIter`, `Papers.arxiv_2403_11115.algIDir_eq_splittingNewtonDir`,
  `Papers.arxiv_2403_11115.algIDir_eq_geomSum`,
  `Papers.arxiv_2403_11115.hasFDerivAt_algIDir_at_stationary`.
- `Papers.arxiv_2403_11115.realSpectralRadius_pow_inv_add_mul_lt_one`,
  `Papers.arxiv_2403_11115.realSpectralRadius_one_sub_pow_inv_add_mul_lt_one`,
  `Papers.arxiv_2403_11115.posDef_pow_inv_add_mul_mul_inv`,
  `Papers.arxiv_2403_11115.posDef_one_sub_pow_inv_add_mul_mul_inv`,
  `Papers.arxiv_2403_11115.exists_ball_algIStep_lt`.
- `Papers.arxiv_2403_11115.algIStep_weightedNorm_sub_le`,
  `Papers.arxiv_2403_11115.algIIter_quadraticObj_weightedNorm_le`,
  `Papers.arxiv_2403_11115.convergesQSuperlinearlyTo_algIIter_quadraticObj`,
  `Papers.arxiv_2403_11115.newtonError_isLittleO`,
  `Papers.arxiv_2403_11115.exists_ball_algIIter_qSuperlinear`,
  `Papers.arxiv_2403_11115.exists_ball_algIIter_qSuperlinear_of_strictConvexOn`.
- `Papers.arxiv_2403_11115.strictConvexOn_exp_no_minimizer`,
  `Papers.arxiv_2403_11115.exists_strictConvex_not_qSuperlinear_algIIter`,
  `Papers.arxiv_2403_11115.exists_posDef_hessian_algIStep_gt_spectralRadius_mul`,
  `Papers.arxiv_2403_11115.exists_fin_two_algIIter_qSuperlinear_witness`.

## Source correspondence

Anchored to `20240125_-_second_-_____.tex` (`arXiv:2403.11115`,
Section III.A `\eqref{forwite}`–`\eqref{debarzxstar}`, `\eqref{conrate2}`,
`\eqref{deltav}`).

## Formalization Notes

In Section III.A (`\label{thmmain0}` and `\eqref{conrate2}`):
1. Strict convexity of a $C^2$ function $f : \mathbb{R}^n \to \mathbb{R}$ alone does not imply
   existence of a minimizer $x_*$ (`strictConvexOn_exp_no_minimizer`) nor positive definiteness of
   $H(x_*)$ at a global minimizer (`exists_strictConvex_not_qSuperlinear_algIIter`, where
   $f(x) = x_0^4$ has $H(x_k) > 0$ for all $k$ from $x_0 = 1$ yet converges only linearly).
2. For non-quadratic $C^2$ objectives, the single-step bound `\eqref{conrate2}` omits the Newton
   remainder $x_k - x_* - H(x_k)^{-1} \nabla f(x_k) = o(\|x_k - x_*\|)$
   (`exists_posDef_hessian_algIStep_gt_spectralRadius_mul`). It holds globally on centered
   quadratics (`algIIter_quadraticObj_weightedNorm_le`), while the remainder bound
   (`algIStep_weightedNorm_sub_le`) yields local convergence and Q-superlinear convergence around
   any $C^2$ stationary point with $H(x_*) > 0$ (`exists_ball_algIIter_qSuperlinear`), and uniform
   local strict Lyapunov descent (`exists_ball_algIStep_lt`).
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators Gradient InnerProductSpace NNReal ENNReal ContDiff

namespace Papers.arxiv_2403_11115

/-! ### 1. Algorithm I Definitions, Splitting-Newton Bridge, and Stationary Derivative -/

section AlgorithmIDefs

/-- Search direction $\bar z_k(x) = (I - ((R + H(x))^{-1} R)^{k+1}) H(x)^{-1} \nabla f(x)$ of
Algorithm I at outer iteration index `k` and state `x`. -/
noncomputable def algIDir {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (((1 - ((R + Optimization.hessianMatrix f x)⁻¹ * R) ^ (k + 1)) *
    (Optimization.hessianMatrix f x)⁻¹) *ᵥ (∇ f x).ofLp)

/-- Definitional expansion of `algIDir`. -/
theorem algIDir_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    algIDir f R k x = WithLp.toLp 2
      (((1 - ((R + Optimization.hessianMatrix f x)⁻¹ * R) ^ (k + 1)) *
        (Optimization.hessianMatrix f x)⁻¹) *ᵥ (∇ f x).ofLp) := rfl

/-- With zero control weight `R = 0`, `algIDir` recovers the exact Newton direction
$H(x)^{-1} \nabla f(x)$ for every iteration index `k`. -/
@[simp, grind =]
theorem algIDir_zero_weight {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    algIDir f 0 k x = WithLp.toLp 2 ((Optimization.hessianMatrix f x)⁻¹ *ᵥ (∇ f x).ofLp) := by
  simp [algIDir, zero_pow (Nat.succ_ne_zero k)]

/-- Single forward update map $x \mapsto x - \bar z_k(x)$ of Algorithm I at step `k`. -/
noncomputable def algIStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x - algIDir f R k x

/-- Definitional expansion of `algIStep`. -/
theorem algIStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    algIStep f R k x = x - algIDir f R k x := rfl

/-- With zero control weight `R = 0`, `algIStep` coincides with `newtonStep`. -/
@[simp, grind =]
theorem algIStep_zero_weight {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    algIStep f 0 k x = newtonStep f x := by simp [algIStep, newtonStep_def]

/-- Forward iterate sequence $\{x_k\}_{k \ge 0}$ generated by Algorithm I from `x₀`:
$x_0 = x_0$ and $x_{k+1} = x_k - \bar z_k(x_k)$. -/
noncomputable def algIIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => algIStep f R k (algIIter f R x₀ k)

/-- Definitional recursion formula for `algIIter`. -/
theorem algIIter_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algIIter f R x₀ k = match k with
      | 0 => x₀
      | m + 1 => algIStep f R m (algIIter f R x₀ m) := by cases k <;> rfl

/-- Initial state `algIIter f R x₀ 0 = x₀`. -/
@[simp, grind =]
theorem algIIter_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    algIIter f R x₀ 0 = x₀ := rfl

/-- One-step recursion `algIIter f R x₀ (k + 1) = algIStep f R k (algIIter f R x₀ k)`. -/
@[simp, grind =]
theorem algIIter_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algIIter f R x₀ (k + 1) = algIStep f R k (algIIter f R x₀ k) := rfl

/-- Whenever `R + H(x)` and `H(x)` are invertible, `algIDir f R k x` agrees with the truncated
splitting-Newton direction `Optimization.splittingNewtonDir`. -/
theorem algIDir_eq_splittingNewtonDir {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} {k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hRH : IsUnit (R + Optimization.hessianMatrix f x))
    (hH : IsUnit (Optimization.hessianMatrix f x)) :
    algIDir f R k x = WithLp.toLp 2
      (Optimization.splittingNewtonDir R (Optimization.hessianMatrix f x) (∇ f x).ofLp k) := by
  rw [algIDir_def, ← Optimization.splittingNewtonDir_eq_one_sub_pow_mul_inv_mulVec hRH hH]

/-- Geometric matrix-series representation of `algIDir` when `R + H(x)` and `H(x)` are units. -/
theorem algIDir_eq_geomSum {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} {k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hRH : IsUnit (R + Optimization.hessianMatrix f x))
    (hH : IsUnit (Optimization.hessianMatrix f x)) :
    algIDir f R k x = WithLp.toLp 2 (∑ i ∈ Finset.range (k + 1),
      ((((R + Optimization.hessianMatrix f x)⁻¹ * R) ^ i *
        (R + Optimization.hessianMatrix f x)⁻¹) *ᵥ (∇ f x).ofLp)) := by
  have h1 := twoTerm_eq_closedForm (N := k) hRH hH (Nat.zero_le k)
  simpa [algIDir_def] using h1.symm.trans (twoTerm_eq_geomSum f R k x (Nat.zero_le k))

/-- At any stationary point `∇ f xStar = 0`, the search direction `algIDir` vanishes. -/
theorem algIDir_eq_zero_of_grad_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (R : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hgrad : ∇ f xStar = 0) : algIDir f R k xStar = 0 := by simp [algIDir, hgrad]

/-- Any stationary point `∇ f xStar = 0` is a fixed point of `algIStep`. -/
theorem algIStep_fixed_of_grad_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (R : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hgrad : ∇ f xStar = 0) : algIStep f R k xStar = xStar := by
  simp [algIStep, algIDir_eq_zero_of_grad_zero R k hgrad]

/-- Starting `algIIter` at a stationary point `∇ f xStar = 0` produces the constant sequence
`xStar`. -/
theorem algIIter_fixed_of_grad_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (R : Matrix (Fin n) (Fin n) ℝ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hgrad : ∇ f xStar = 0) (k : ℕ) : algIIter f R xStar k = xStar := by
  induction k with
  | zero => rfl
  | succ k ih => rw [algIIter_succ, ih, algIStep_fixed_of_grad_zero R k hgrad]

private lemma eventually_isUnit_matrix_of_continuousAt {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousAt M x) (hM : IsUnit (M x)) : ∀ᶠ y in 𝓝 x, IsUnit (M y) := by
  have hdet_ne : (M x).det ≠ 0 := isUnit_iff_ne_zero.mp ((M x).isUnit_iff_isUnit_det.mp hM)
  have hdet_cont : ContinuousAt (fun y ↦ (M y).det) x :=
    (continuous_id.matrix_det.tendsto (M x)).comp hcont
  exact (hdet_cont.eventually_ne hdet_ne).mono fun y hy ↦
    (M y).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hy)

private lemma continuousAt_inv_of_continuousAt_isUnit {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousAt M x) (hM : IsUnit (M x)) : ContinuousAt (fun y ↦ (M y)⁻¹) x := by
  have hdet_ne : (M x).det ≠ 0 := isUnit_iff_ne_zero.mp ((M x).isUnit_iff_isUnit_det.mp hM)
  have hrinv : ContinuousAt (Ring.inverse : ℝ → ℝ) (M x).det := by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet_ne
  exact ContinuousAt.comp (f := M) (continuousAt_matrix_inv (M x) hrinv) hcont

/-- Fréchet derivative of `algIDir f R k` at a $C^2$ stationary point `xStar` with invertible
`R + H(xStar)` and `H(xStar)`: $\bar z_k'(x_*) = I - ((R + H(x_*))^{-1} R)^{k+1}$. -/
theorem hasFDerivAt_algIDir_at_stationary {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} {k : ℕ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f xStar) (hgrad : ∇ f xStar = 0)
    (hRH : IsUnit (R + Optimization.hessianMatrix f xStar))
    (hH : IsUnit (Optimization.hessianMatrix f xStar)) :
    HasFDerivAt (algIDir f R k)
      ((1 - ((R + Optimization.hessianMatrix f xStar)⁻¹ *
        R) ^ (k + 1)).toEuclideanLin.toContinuousLinearMap)
      xStar := by
  have hcont := continuousAt_hessianMatrix_of_contDiffAt hf
  have hderiv := hasFDerivAt_gradient_of_contDiffAt hf
  refine (Optimization.hasFDerivAt_splittingNewtonDir_at_stationary R k hgrad hRH hH hderiv
    hcont).congr_of_eventuallyEq ?_
  filter_upwards [eventually_isUnit_matrix_of_continuousAt (continuousAt_const.add hcont) hRH,
    eventually_isUnit_matrix_of_continuousAt hcont hH] with y hyRH hyH
  exact algIDir_eq_splittingNewtonDir hyRH hyH

/-- Fréchet derivative of `algIStep f R k` at a $C^2$ stationary point `xStar` with invertible
`R + H(xStar)` and `H(xStar)`, equal to $((R + H(x_*))^{-1} R)^{k+1}$. -/
theorem hasFDerivAt_algIStep_at_stationary {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} {k : ℕ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f xStar) (hgrad : ∇ f xStar = 0)
    (hRH : IsUnit (R + Optimization.hessianMatrix f xStar))
    (hH : IsUnit (Optimization.hessianMatrix f xStar)) :
    HasFDerivAt (algIStep f R k)
      ((((R + Optimization.hessianMatrix f xStar)⁻¹ *
        R) ^ (k + 1)).toEuclideanLin.toContinuousLinearMap)
      xStar :=
  ((hasFDerivAt_id xStar).sub (hasFDerivAt_algIDir_at_stationary hf hgrad hRH hH)).congr_fderiv
    (by ext v i; simp)

end AlgorithmIDefs

/-! ### 2. Spectral Contraction, Positive Definiteness, and Local Lyapunov Descent -/

section SpectralAndLyapunov

private lemma realSpectralRadius_inv_add_mul_lt_one {n : ℕ} {R H : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosSemidef) (hH : H.PosDef) :
    Matrix.realSpectralRadius ((R + H)⁻¹ * R) < 1 :=
  (realSpectralRadius_lt_one_iff ((R + H)⁻¹ * R)).mpr (hR.spectralRadius_inv_add_mul_lt_one hH)

/-- For positive-semidefinite `R`, positive-definite `H`, and every `k : ℕ`,
$\rho(((R + H)^{-1} R)^{k+1}) < 1$. -/
theorem realSpectralRadius_pow_inv_add_mul_lt_one {n : ℕ} {R H : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosSemidef) (hH : H.PosDef) (k : ℕ) :
    Matrix.realSpectralRadius (((R + H)⁻¹ * R) ^ (k + 1)) < 1 := by
  rw [realSpectralRadius_pow_of_pos _ (Nat.succ_pos k)]
  exact pow_lt_one₀ (Matrix.realSpectralRadius_nonneg _)
    (realSpectralRadius_inv_add_mul_lt_one hR hH) (Nat.succ_ne_zero k)

private lemma posDef_add {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : (A + B).PosDef :=
  hB.posSemidef_add hA.posSemidef

private lemma mulVec_dotProduct_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (u v : Fin n → ℝ) : (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [dotProduct_comm, hM.dotProduct_mulVec_comm]

private lemma posDef_conj_of_isSymm_isUnit {n : ℕ} {U A : Matrix (Fin n) (Fin n) ℝ}
    (hUsymm : U.IsSymm) (hUunit : IsUnit U) (hA : A.PosDef) : (U * A * U).PosDef := by
  have hsymm : (U * A * U).IsSymm := by
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, hUsymm.eq, hA.isHermitian.isSymm.eq,
      Matrix.mul_assoc]
  have hdetU : IsUnit U.det := U.isUnit_iff_isUnit_det.mp hUunit
  refine PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hUx : U *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    calc x = (U⁻¹ * U) *ᵥ x := by rw [nonsing_inv_mul U hdetU, one_mulVec]
      _ = U⁻¹ *ᵥ (U *ᵥ x) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, mulVec_zero]
  have hdot : star x ⬝ᵥ ((U * A * U) *ᵥ x) = star (U *ᵥ x) ⬝ᵥ (A *ᵥ (U *ᵥ x)) := by
    simp only [star_trivial, ← mulVec_mulVec]
    exact (mulVec_dotProduct_eq hUsymm x (A *ᵥ (U *ᵥ x))).symm
  exact hdot ▸ hA.dotProduct_mulVec_pos hUx

private lemma posDef_pow {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (m : ℕ) :
    (P ^ m).PosDef := by
  set Q := Matrix.covSqrt P
  have hQ : Q.PosDef := hP.posDef_covSqrt
  have hQm_symm : (Q ^ m).IsSymm := by
    induction m with
    | zero => exact isSymm_one
    | succ m ih =>
      change (Q ^ (m + 1))ᵀ = Q ^ (m + 1)
      rw [pow_succ Q m, transpose_mul, (Matrix.isSymm_covSqrt P).eq, ih.eq]
      exact (pow_succ' Q m).symm
  have hpow : P ^ m = (Q ^ m) * 1 * (Q ^ m) := by
    rw [Matrix.mul_one, ← (Commute.refl Q).mul_pow m, hP.posSemidef.covSqrt_mul_self]
  exact hpow ▸ posDef_conj_of_isSymm_isUnit hQm_symm (hQ.isUnit.pow m) PosDef.one

private lemma posDef_sum_range_succ {n : ℕ} (F : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hF : ∀ i, (F i).PosDef) (k : ℕ) : (∑ i ∈ Finset.range (k + 1), F i).PosDef := by
  induction k with
  | zero => simpa using hF 0
  | succ k ih => rw [Finset.sum_range_succ]; exact posDef_add ih (hF (k + 1))

private lemma whitened_inv_identities {n : ℕ} {R H : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hH : H.PosDef) :
    let B := Matrix.covSqrt R
    let Bi := Matrix.posDefInvSqrt R
    let S := Bi * H * Bi
    let P := (1 + S)⁻¹
    S.PosDef ∧ P.PosDef ∧ (R + H)⁻¹ = Bi * P * Bi ∧ H⁻¹ = Bi * S⁻¹ * Bi ∧
      (∀ m : ℕ, ((R + H)⁻¹ * R) ^ m = Bi * (P ^ m) * B) ∧
      (∀ k : ℕ, (1 - ((R + H)⁻¹ * R) ^ (k + 1)) * H⁻¹ = Bi * ((1 - P ^ (k + 1)) * S⁻¹) * Bi) := by
  intro B Bi S P
  have hS : S.PosDef :=
    posDef_conj_of_isSymm_isUnit hR.isSymm_posDefInvSqrt hR.posDef_posDefInvSqrt.isUnit hH
  have h1S : (1 + S).PosDef := PosSemidef.one.add_posDef hS
  have hP : P.PosDef := h1S.inv
  have hBSB : B * S * B = H := by
    calc B * (Bi * H * Bi) * B = (B * Bi) * H * (Bi * B) := by simp only [Matrix.mul_assoc]
      _ = H := by
        rw [hR.covSqrt_mul_posDefInvSqrt, hR.posDefInvSqrt_mul_covSqrt, Matrix.one_mul,
          Matrix.mul_one]
  have hB1SB : B * (1 + S) * B = R + H := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hR.posSemidef.covSqrt_mul_self, hBSB]
  have hdet1S : IsUnit (1 + S).det := (1 + S).isUnit_iff_isUnit_det.mp h1S.isUnit
  have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS.isUnit
  have hRH_inv : (R + H)⁻¹ = Bi * P * Bi := Matrix.inv_eq_right_inv <| by
    calc (R + H) * (Bi * P * Bi) = (B * (1 + S) * B) * (Bi * P * Bi) := by rw [← hB1SB]
      _ = B * (1 + S) * (B * Bi) * P * Bi := by simp only [Matrix.mul_assoc]
      _ = B * ((1 + S) * P) * Bi := by
          rw [hR.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv (1 + S) hdet1S, Matrix.mul_one, hR.covSqrt_mul_posDefInvSqrt]
  have hH_inv : H⁻¹ = Bi * S⁻¹ * Bi := Matrix.inv_eq_right_inv <| by
    calc H * (Bi * S⁻¹ * Bi) = (B * S * B) * (Bi * S⁻¹ * Bi) := by rw [← hBSB]
      _ = B * S * (B * Bi) * S⁻¹ * Bi := by simp only [Matrix.mul_assoc]
      _ = B * (S * S⁻¹) * Bi := by
          rw [hR.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv S hdetS, Matrix.mul_one, hR.covSqrt_mul_posDefInvSqrt]
  have hG_eq : (R + H)⁻¹ * R = Bi * P * B := by
    calc (R + H)⁻¹ * R = (Bi * P * Bi) * (B * B) := by
          rw [hRH_inv, ← hR.posSemidef.covSqrt_mul_self]
      _ = Bi * P * (Bi * B) * B := by simp only [Matrix.mul_assoc]
      _ = Bi * P * B := by rw [hR.posDefInvSqrt_mul_covSqrt, Matrix.mul_one]
  have hG_pow : ∀ m : ℕ, ((R + H)⁻¹ * R) ^ m = Bi * (P ^ m) * B := fun m ↦ by
    induction m with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hR.posDefInvSqrt_mul_covSqrt]
    | succ m ih =>
      calc ((R + H)⁻¹ * R) ^ (m + 1) = (Bi * (P ^ m) * B) * (Bi * P * B) := by
            rw [pow_succ, ih, hG_eq]
        _ = Bi * (P ^ m) * (B * Bi) * P * B := by simp only [Matrix.mul_assoc]
        _ = Bi * (P ^ (m + 1)) * B := by
            rw [hR.covSqrt_mul_posDefInvSqrt, Matrix.mul_one, pow_succ]
            simp only [Matrix.mul_assoc]
  have hM_eq : ∀ k : ℕ,
      (1 - ((R + H)⁻¹ * R) ^ (k + 1)) * H⁻¹ = Bi * ((1 - P ^ (k + 1)) * S⁻¹) * Bi := fun k ↦ by
    have h1_sub : 1 - ((R + H)⁻¹ * R) ^ (k + 1) = Bi * (1 - P ^ (k + 1)) * B := by
      rw [hG_pow (k + 1), Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        hR.posDefInvSqrt_mul_covSqrt]
    rw [h1_sub, hH_inv]
    calc (Bi * (1 - P ^ (k + 1)) * B) * (Bi * S⁻¹ * Bi)
        = Bi * (1 - P ^ (k + 1)) * (B * Bi) * S⁻¹ * Bi := by simp only [Matrix.mul_assoc]
      _ = Bi * ((1 - P ^ (k + 1)) * S⁻¹) * Bi := by
          rw [hR.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  exact ⟨hS, hP, hRH_inv, hH_inv, hG_pow, hM_eq⟩

private lemma one_sub_pow_inv_one_add_mul_inv_eq_sum {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (k : ℕ) :
    (1 - (1 + S)⁻¹ ^ (k + 1)) * S⁻¹ = ∑ i ∈ Finset.range (k + 1), (1 + S)⁻¹ ^ (i + 1) := by
  set P := (1 + S)⁻¹
  have hdet1S : IsUnit (1 + S).det :=
    (1 + S).isUnit_iff_isUnit_det.mp (PosSemidef.one.add_posDef hS).isUnit
  have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS.isUnit
  have hbase : (1 - P) * S⁻¹ = P := by
    have h1P : 1 - P = P * S := by
      calc 1 - P = P * (1 + S) - P * 1 := by rw [nonsing_inv_mul (1 + S) hdet1S, Matrix.mul_one]
        _ = P * ((1 + S) - 1) := (Matrix.mul_sub _ _ _).symm
        _ = P * S := by rw [add_sub_cancel_left]
    rw [h1P, Matrix.mul_assoc, mul_nonsing_inv S hdetS, Matrix.mul_one]
  induction k with
  | zero => simpa [P] using hbase
  | succ k ih =>
    have hsplit : 1 - P ^ ((k + 1) + 1) = (1 - P ^ (k + 1)) + P ^ (k + 1) * (1 - P) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← pow_succ P (k + 1)]; abel
    rw [Finset.sum_range_succ (n := k + 1), hsplit, Matrix.add_mul, ih, Matrix.mul_assoc, hbase,
      ← pow_succ P (k + 1)]

private lemma realSpectralRadius_lt_one_of_posDef_of_one_sub_posDef {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (h1M : (1 - M).PosDef) :
    Matrix.realSpectralRadius M < 1 := by
  rw [realSpectralRadius_lt_one_iff, Matrix.spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  intro μ v hv heig
  have hMsymm : M.IsSymm := hM.isHermitian.isSymm
  have hnorm_pos : 0 < Matrix.complexNormSq v := Matrix.complexNormSq_pos_iff.mpr hv
  have hdot : star v ⬝ᵥ ((M.map Complex.ofReal) *ᵥ v) = star v ⬝ᵥ (μ • v) :=
    congr_arg (star v ⬝ᵥ ·) heig
  rw [hMsymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal v, dotProduct_smul, smul_eq_mul,
    Matrix.star_dotProduct_self_eq_ofReal_complexNormSq v] at hdot
  have hnorm_ne : (Matrix.complexNormSq v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  have hμ_eq : μ = ((Matrix.complexQuadForm M v / Matrix.complexNormSq v : ℝ) : ℂ) := by
    apply mul_right_cancel₀ hnorm_ne
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hnorm_pos.ne', hdot]
  have hq_pos : 0 < Matrix.complexQuadForm M v := hM.complexQuadForm_pos hv
  have h1q_pos : 0 < Matrix.complexQuadForm (1 - M) v := h1M.complexQuadForm_pos hv
  have hq_sub : Matrix.complexQuadForm (1 - M) v =
      Matrix.complexNormSq v - Matrix.complexQuadForm M v := by
    rw [(isSymm_one.sub hMsymm).complexQuadForm_eq_re_im_sum v,
      hMsymm.complexQuadForm_eq_re_im_sum v, Matrix.complexNormSq_eq_re_im_sum v]
    simp only [sub_mulVec, one_mulVec, dotProduct_sub]; ring
  set r : ℝ := Matrix.complexQuadForm M v / Matrix.complexNormSq v
  have hr_pos : 0 < r := div_pos hq_pos hnorm_pos
  have hr_lt : r < 1 := (div_lt_one hnorm_pos).mpr (by linarith)
  rw [hμ_eq, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  exact hr_lt

/-- For positive-definite `R` and `H` and every `k : ℕ`,
$\rho(I - ((R + H)^{-1} R)^{k+1}) < 1$. -/
theorem realSpectralRadius_one_sub_pow_inv_add_mul_lt_one {n : ℕ} {R H : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hH : H.PosDef) (k : ℕ) :
    Matrix.realSpectralRadius (1 - ((R + H)⁻¹ * R) ^ (k + 1)) < 1 := by
  set B := Matrix.covSqrt R
  set Bi := Matrix.posDefInvSqrt R
  set S := Bi * H * Bi
  set P := (1 + S)⁻¹
  obtain ⟨hS, hP, _, _, hG_pow, _⟩ := whitened_inv_identities hR hH
  have hconj : B * (1 - ((R + H)⁻¹ * R) ^ (k + 1)) * B⁻¹ = 1 - P ^ (k + 1) := by
    change B * (1 - ((R + H)⁻¹ * R) ^ (k + 1)) * Bi = 1 - P ^ (k + 1)
    rw [hG_pow (k + 1), Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      hR.covSqrt_mul_posDefInvSqrt]
    congr 1
    calc B * (Bi * P ^ (k + 1) * B) * Bi = (B * Bi) * P ^ (k + 1) * (B * Bi) := by
          simp only [Matrix.mul_assoc]
      _ = P ^ (k + 1) := by rw [hR.covSqrt_mul_posDefInvSqrt, Matrix.one_mul, Matrix.mul_one]
  rw [← realSpectralRadius_conj_isUnit _ hR.posDef_covSqrt.isUnit, hconj]
  set Q := Matrix.posDefInvSqrt (1 + S)
  have h1S : (1 + S).PosDef := PosSemidef.one.add_posDef hS
  have hQ_symm : Q.IsSymm := h1S.isSymm_posDefInvSqrt
  have hQ_unit : IsUnit Q := h1S.posDef_posDefInvSqrt.isUnit
  have hQQ : Q * Q = P := h1S.posDefInvSqrt_mul_self
  have h1P_pd : (1 - P).PosDef := by
    have h1P_eq : 1 - P = Q * S * Q := by
      have hQ1SQ : Q * (1 + S) * Q = 1 := by
        set C := Matrix.covSqrt (1 + S)
        calc Q * (1 + S) * Q = Q * (C * C) * Q := by rw [← h1S.posSemidef.covSqrt_mul_self]
          _ = (Q * C) * (C * Q) := by simp only [Matrix.mul_assoc]
          _ = 1 := by
              rw [h1S.posDefInvSqrt_mul_covSqrt, h1S.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]
      calc 1 - P = Q * (1 + S) * Q - Q * 1 * Q := by rw [hQ1SQ, Matrix.mul_one, hQQ]
        _ = Q * S * Q := by rw [← Matrix.sub_mul, ← Matrix.mul_sub, add_sub_cancel_left]
    exact h1P_eq ▸ posDef_conj_of_isSymm_isUnit hQ_symm hQ_unit hS
  have hM_pd : ∀ m : ℕ, (1 - P ^ (m + 1)).PosDef := fun m ↦ by
    induction m with
    | zero => simpa using h1P_pd
    | succ m ih =>
      have hQP_comm : Q * P ^ (m + 1) * Q = P ^ (m + 2) := by
        have hcomm : Commute P Q := by change P * Q = Q * P; rw [← hQQ, Matrix.mul_assoc]
        rw [Matrix.mul_assoc, (hcomm.pow_left (m + 1)).eq, ← Matrix.mul_assoc, hQQ,
          ← pow_succ' P (m + 1)]
      have hdecomp : 1 - P ^ (m + 2) = (1 - P) + Q * (1 - P ^ (m + 1)) * Q := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQQ, hQP_comm]; abel
      exact hdecomp ▸ posDef_add h1P_pd (posDef_conj_of_isSymm_isUnit hQ_symm hQ_unit ih)
  refine realSpectralRadius_lt_one_of_posDef_of_one_sub_posDef (hM_pd k) ?_
  rw [sub_sub_cancel]
  exact posDef_pow hP (k + 1)

/-- For positive-definite `R` and `H` and every `k : ℕ`, the matrix
$((R + H)^{-1} R)^{k+1} H^{-1}$ is symmetric positive definite. -/
theorem posDef_pow_inv_add_mul_mul_inv {n : ℕ} {R H : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hH : H.PosDef) (k : ℕ) :
    (((R + H)⁻¹ * R) ^ (k + 1) * H⁻¹).PosDef := by
  set B := Matrix.covSqrt R
  set Bi := Matrix.posDefInvSqrt R
  set S := Bi * H * Bi
  set P := (1 + S)⁻¹
  obtain ⟨hS, hP, _, hH_inv, hG_pow, _⟩ := whitened_inv_identities hR hH
  have hfac : ((R + H)⁻¹ * R) ^ (k + 1) * H⁻¹ = Bi * (P ^ (k + 1) * S⁻¹) * Bi := by
    rw [hG_pow (k + 1), hH_inv]
    calc (Bi * P ^ (k + 1) * B) * (Bi * S⁻¹ * Bi)
        = Bi * P ^ (k + 1) * (B * Bi) * S⁻¹ * Bi := by simp only [Matrix.mul_assoc]
      _ = Bi * (P ^ (k + 1) * S⁻¹) * Bi := by
          rw [hR.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hfac]
  refine posDef_conj_of_isSymm_isUnit hR.isSymm_posDefInvSqrt hR.posDef_posDefInvSqrt.isUnit ?_
  have hPS_inv : P * S⁻¹ = (S + S * S)⁻¹ := by
    have hdet1S : IsUnit (1 + S).det :=
      (1 + S).isUnit_iff_isUnit_det.mp (PosSemidef.one.add_posDef hS).isUnit
    have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS.isUnit
    symm; refine Matrix.inv_eq_right_inv ?_
    calc (S + S * S) * (P * S⁻¹)
        = (S * (1 + S)) * (P * S⁻¹) := by rw [Matrix.mul_add, Matrix.mul_one]
      _ = S * ((1 + S) * P) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv (1 + S) hdet1S, Matrix.mul_one, mul_nonsing_inv S hdetS]
  have hSS_pd : (S * S).PosDef := by
    simpa using posDef_conj_of_isSymm_isUnit hS.isHermitian.isSymm hS.isUnit PosDef.one
  have hPS_pd : (P * S⁻¹).PosDef := hPS_inv ▸ (posDef_add hS hSS_pd).inv
  have hcomm : Commute P S⁻¹ := by
    change P * S⁻¹ = S⁻¹ * P
    calc P * S⁻¹ = (P * S⁻¹)ᵀ := hPS_pd.isHermitian.isSymm.eq.symm
      _ = (S⁻¹)ᵀ * Pᵀ := transpose_mul P S⁻¹
      _ = S⁻¹ * P := by rw [hS.inv.isHermitian.isSymm.eq, hP.isHermitian.isSymm.eq]
  rcases Nat.even_or_odd (k + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hPm_symm : (P ^ m).IsSymm := (posDef_pow hP m).isHermitian.isSymm
    have heven : P ^ (k + 1) * S⁻¹ = (P ^ m) * S⁻¹ * (P ^ m) := by
      calc P ^ (k + 1) * S⁻¹ = P ^ m * (P ^ m * S⁻¹) := by rw [hm, pow_add, Matrix.mul_assoc]
        _ = P ^ m * (S⁻¹ * P ^ m) := congr_arg (P ^ m * ·) (hcomm.pow_left m).eq
        _ = P ^ m * S⁻¹ * P ^ m := (Matrix.mul_assoc _ _ _).symm
    exact heven ▸ posDef_conj_of_isSymm_isUnit hPm_symm (hP.isUnit.pow m) hS.inv
  · have hPm_symm : (P ^ m).IsSymm := (posDef_pow hP m).isHermitian.isSymm
    have hm' : k + 1 = m + 1 + m := by omega
    have hodd : P ^ (k + 1) * S⁻¹ = (P ^ m) * (P * S⁻¹) * (P ^ m) := by
      calc P ^ (k + 1) * S⁻¹ = P ^ m * P * (P ^ m * S⁻¹) := by
            rw [hm', pow_add, pow_succ, Matrix.mul_assoc]
        _ = P ^ m * (P * S⁻¹) * P ^ m := by rw [(hcomm.pow_left m).eq]; simp only [Matrix.mul_assoc]
    exact hodd ▸ posDef_conj_of_isSymm_isUnit hPm_symm (hP.isUnit.pow m) hPS_pd

/-- For positive-definite `R` and `H` and every `k : ℕ`, the Algorithm I direction matrix
$(I - ((R + H)^{-1} R)^{k+1}) H^{-1}$ is symmetric positive definite. -/
theorem posDef_one_sub_pow_inv_add_mul_mul_inv {n : ℕ} {R H : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hH : H.PosDef) (k : ℕ) :
    ((1 - ((R + H)⁻¹ * R) ^ (k + 1)) * H⁻¹).PosDef := by
  obtain ⟨hS, hP, _, _, _, hM_eq⟩ := whitened_inv_identities hR hH
  rw [hM_eq k, one_sub_pow_inv_one_add_mul_inv_eq_sum hS k]
  exact posDef_conj_of_isSymm_isUnit hR.isSymm_posDefInvSqrt hR.posDef_posDefInvSqrt.isUnit
    (posDef_sum_range_succ _ (fun i ↦ posDef_pow hP (i + 1)) k)

private lemma algIDir_quad_le_inner_grad {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} (hR : R.PosDef)
    (hH : (Optimization.hessianMatrix f x).PosDef) (k : ℕ) :
    (algIDir f R k x).ofLp ⬝ᵥ (Optimization.hessianMatrix f x *ᵥ (algIDir f R k x).ofLp) ≤
      ⟪∇ f x, algIDir f R k x⟫_ℝ := by
  set H := Optimization.hessianMatrix f x
  set B := Matrix.covSqrt R
  set Bi := Matrix.posDefInvSqrt R
  set S := Bi * H * Bi
  set P := (1 + S)⁻¹
  obtain ⟨hS, hP, _, _, _, hM_eq⟩ := whitened_inv_identities hR hH
  set D := (1 - P ^ (k + 1)) * S⁻¹
  have hD_sum : D = ∑ i ∈ Finset.range (k + 1), P ^ (i + 1) :=
    one_sub_pow_inv_one_add_mul_inv_eq_sum hS k
  have hD_symm : D.IsSymm :=
    (hD_sum ▸ posDef_sum_range_succ _ (fun i ↦ posDef_pow hP (i + 1)) k).isHermitian.isSymm
  set w : Fin n → ℝ := Bi *ᵥ (∇ f x).ofLp
  have hg_eq : (∇ f x).ofLp = B *ᵥ w := by
    dsimp only [w]; rw [mulVec_mulVec, hR.covSqrt_mul_posDefInvSqrt, one_mulVec]
  have hd_eq : (algIDir f R k x).ofLp = Bi *ᵥ (D *ᵥ w) := by
    change (((1 - ((R + H)⁻¹ * R) ^ (k + 1)) * H⁻¹) *ᵥ (∇ f x).ofLp) = _
    rw [hM_eq k, mulVec_mulVec, mulVec_mulVec]
  have hinner : ⟪∇ f x, algIDir f R k x⟫_ℝ = w ⬝ᵥ (D *ᵥ w) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, hg_eq, hd_eq,
      mulVec_dotProduct_eq (Matrix.isSymm_covSqrt R), mulVec_mulVec,
      hR.covSqrt_mul_posDefInvSqrt, one_mulVec]
  have hquad : (algIDir f R k x).ofLp ⬝ᵥ (H *ᵥ (algIDir f R k x).ofLp) =
      w ⬝ᵥ ((D * S * D) *ᵥ w) := by
    rw [hd_eq, mulVec_dotProduct_eq hR.isSymm_posDefInvSqrt, mulVec_dotProduct_eq hD_symm]
    simp only [S, Bi, mulVec_mulVec, Matrix.mul_assoc]
  have hDS : D * S = 1 - P ^ (k + 1) := by
    have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS.isUnit
    dsimp only [D]; rw [Matrix.mul_assoc, nonsing_inv_mul S hdetS, Matrix.mul_one]
  have hdiff_psd : (D - D * S * D).PosSemidef := by
    have hdiff_eq : D - D * S * D = ∑ i ∈ Finset.range (k + 1), P ^ (k + 2 + i) := by
      rw [hDS, Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel, hD_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← pow_add, show k + 1 + (i + 1) = k + 2 + i by omega]
    exact hdiff_eq ▸ (posDef_sum_range_succ _ (fun i ↦ posDef_pow hP (k + 2 + i)) k).posSemidef
  have hnonneg : 0 ≤ w ⬝ᵥ ((D - D * S * D) *ᵥ w) := by
    simpa [star_trivial] using hdiff_psd.dotProduct_mulVec_nonneg w
  rw [sub_mulVec, dotProduct_sub] at hnonneg
  rw [hinner, hquad]; linarith

private lemma second_order_step_upper {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (x d : EuclideanSpace ℝ (Fin n)) {M : ℝ}
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(Optimization.hessianMatrix f (x - s • d) -
        Optimization.hessianMatrix f x).toEuclideanLin.toContinuousLinearMap‖ ≤ M) :
    f (x - d) - f x ≤ -⟪∇ f x, d⟫_ℝ +
      (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (Optimization.hessianMatrix f x *ᵥ d.ofLp)) + M * ‖d‖ ^ 2 := by
  have hf_diff : Differentiable ℝ f :=
    (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero
  set qH : ℝ := d.ofLp ⬝ᵥ (Optimization.hessianMatrix f x *ᵥ d.ofLp)
  let ψ : ℝ → ℝ := fun t ↦ f (x - t • d) - f x + t * ⟪∇ f x, d⟫_ℝ - (t ^ 2 / 2) * qH
  let ψ' : ℝ → ℝ := fun t ↦ -⟪∇ f (x - t • d), d⟫_ℝ + ⟪∇ f x, d⟫_ℝ - t * qH
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x - s • d) (-d) t := by
      simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).smul_const d)
    have hf_t : HasDerivAt (fun s : ℝ ↦ f (x - s • d)) (-⟪∇ f (x - t • d), d⟫_ℝ) t :=
      ((hf_diff (x - t • d)).hasFDerivAt.comp_hasDerivAt t hline).congr_deriv
        (by rw [map_neg, ← toDual_gradient, InnerProductSpace.toDual_apply_apply])
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪∇ f x, d⟫_ℝ) ⟪∇ f x, d⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪∇ f x, d⟫_ℝ
    have hsq : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * qH) (t * qH) t :=
      (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)).mul_const qH
    exact (((hf_t.sub_const (f x)).add hlin).sub hsq).congr_deriv rfl
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
  have hrem_norm : ‖∇ f (x - ξ • d) - ∇ f x -
      WithLp.toLp 2 (Optimization.hessianMatrix f x *ᵥ (-(ξ • d)).ofLp)‖ ≤ M * ‖-(ξ • d)‖ := by
    have hsub_eq : (x - ξ • d) - x = -(ξ • d) := sub_sub_cancel_left x (ξ • d)
    rw [← hsub_eq]
    refine norm_gradient_sub_hessianMatrix_le_of_forall hf (x - ξ • d) x fun s hs ↦ ?_
    have hseg : x + s • ((x - ξ • d) - x) = x - (s * ξ) • d := by
      rw [hsub_eq, smul_neg, smul_smul, sub_eq_add_neg]
    rw [hseg]
    exact hM (s * ξ)
      ⟨mul_nonneg hs.1 hξ.1.le, (mul_le_of_le_one_right hs.1 hξ.2.le).trans hs.2⟩
  have hψ'_eq : ψ' ξ = -⟪∇ f (x - ξ • d) - ∇ f x -
      WithLp.toLp 2 (Optimization.hessianMatrix f x *ᵥ (-(ξ • d)).ofLp), d⟫_ℝ := by
    have hHd : ⟪WithLp.toLp 2 (Optimization.hessianMatrix f x *ᵥ (-(ξ • d)).ofLp), d⟫_ℝ =
        -(ξ * qH) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change d.ofLp ⬝ᵥ (Optimization.hessianMatrix f x *ᵥ (-(ξ • d.ofLp))) = -(ξ * qH)
      rw [mulVec_neg, mulVec_smul, dotProduct_neg, dotProduct_smul, smul_eq_mul]
    rw [inner_sub_left, inner_sub_left, hHd]; dsimp only [ψ']; ring
  have hψ'_le : ψ' ξ ≤ M * ‖d‖ ^ 2 := by
    have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
    calc ψ' ξ ≤ |ψ' ξ| := le_abs_self _
      _ = ‖⟪∇ f (x - ξ • d) - ∇ f x -
            WithLp.toLp 2 (Optimization.hessianMatrix f x *ᵥ (-(ξ • d)).ofLp), d⟫_ℝ‖ := by
          rw [hψ'_eq, abs_neg, ← Real.norm_eq_abs]
      _ ≤ (M * ‖-(ξ • d)‖) * ‖d‖ := (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hrem_norm (norm_nonneg d))
      _ ≤ (M * ‖d‖) * ‖d‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM_nn) (norm_nonneg d)
          rw [norm_neg, norm_smul, Real.norm_of_nonneg hξ.1.le]
          exact mul_le_of_le_one_left (norm_nonneg d) hξ.2.le
      _ = M * ‖d‖ ^ 2 := by ring
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = f (x - d) - f x + ⟪∇ f x, d⟫_ℝ - (1 / 2 : ℝ) * qH := by simp [ψ]
  rw [hψ0, hψ1, sub_zero, sub_zero, div_one] at hslope
  linarith

private lemma exists_ball_hessian_posDef_and_quad_lb {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 f) (hHstar : (Optimization.hessianMatrix f xStar).PosDef) :
    ∃ r₁ > 0, ∃ μ > 0,
      (∀ v : EuclideanSpace ℝ (Fin n),
        μ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (Optimization.hessianMatrix f xStar *ᵥ v.ofLp)) ∧
      ∀ z ∈ Metric.ball xStar r₁,
        ‖(Optimization.hessianMatrix f z -
            Optimization.hessianMatrix f xStar).toEuclideanLin.toContinuousLinearMap‖ < μ / 8 ∧
        (Optimization.hessianMatrix f z).PosDef ∧
        ∀ v : EuclideanSpace ℝ (Fin n),
          (3 / 4 : ℝ) * μ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v.ofLp) := by
  set H := Optimization.hessianMatrix f
  obtain ⟨cH, hcH, _, _, hHbd⟩ := exists_pos_weightedNorm_bounds_of_posDef hHstar
  set μ : ℝ := cH ^ 2
  have hμ : 0 < μ := sq_pos_of_pos hcH
  have hquad_star : ∀ v : EuclideanSpace ℝ (Fin n), μ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (H xStar *ᵥ v.ofLp) :=
    fun v ↦ by
      have h1 : (cH * ‖v‖) ^ 2 ≤ (Matrix.weightedNorm (H xStar) v) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hHbd v).1 2
      rw [Matrix.weightedNorm_sq_of_posSemidef hHstar.posSemidef,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      simpa [μ, mul_pow, star_trivial] using h1
  have hnorm_cont : Continuous (fun z ↦ ‖(H z - H xStar).toEuclideanLin.toContinuousLinearMap‖) :=
    continuous_norm.comp (Matrix.continuous_toEuclideanCLM.comp
      ((continuous_hessianMatrix_of_contDiff hf).sub continuous_const))
  have h0 : Tendsto (fun z ↦ ‖(H z - H xStar).toEuclideanLin.toContinuousLinearMap‖)
      (𝓝 xStar) (𝓝 0) := by
    have hzero : ‖(H xStar - H xStar).toEuclideanLin.toContinuousLinearMap‖ = 0 := by
      rw [sub_self]; simp
    exact hzero ▸ hnorm_cont.tendsto xStar
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    Metric.eventually_nhds_iff.mp (h0.eventually (Iio_mem_nhds (by positivity : 0 < μ / 8)))
  refine ⟨r₁, hr₁, μ, hμ, hquad_star, fun z hz ↦ ?_⟩
  have hdiff_lt := hball₁ hz
  have hlb : ∀ v : EuclideanSpace ℝ (Fin n),
      (3 / 4 : ℝ) * μ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (H z *ᵥ v.ofLp) := fun v ↦ by
    have herr : |v.ofLp ⬝ᵥ ((H z - H xStar) *ᵥ v.ofLp)| ≤ (μ / 8) * ‖v‖ ^ 2 := by
      rw [← Matrix.inner_toEuclideanCLM (H z - H xStar) v v, ← Real.norm_eq_abs]
      calc ‖⟪v, (H z - H xStar).toEuclideanLin.toContinuousLinearMap v⟫_ℝ‖
          ≤ ‖v‖ * (‖(H z - H xStar).toEuclideanLin.toContinuousLinearMap‖ * ‖v‖) :=
            (norm_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v))
        _ ≤ ‖v‖ * ((μ / 8) * ‖v‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hdiff_lt.le (norm_nonneg v)) (norm_nonneg v)
        _ = (μ / 8) * ‖v‖ ^ 2 := by ring
    have hsub_q : v.ofLp ⬝ᵥ ((H z - H xStar) *ᵥ v.ofLp) =
        v.ofLp ⬝ᵥ (H z *ᵥ v.ofLp) - v.ofLp ⬝ᵥ (H xStar *ᵥ v.ofLp) := by
      rw [sub_mulVec, dotProduct_sub]
    have hnn : 0 ≤ μ * ‖v‖ ^ 2 := mul_nonneg hμ.le (sq_nonneg ‖v‖)
    linarith [(abs_le.mp herr).1, hsub_q, hquad_star v]
  refine ⟨hdiff_lt,
    PosDef.of_dotProduct_mulVec_pos (Optimization.hessianMatrix_isSymm hf.contDiffAt) fun w hw ↦ ?_,
    hlb⟩
  have hw_ne : (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦
    hw (congr_arg WithLp.ofLp h0)
  have hpos : 0 < (3 / 4 : ℝ) * μ * ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))
  simpa [star_trivial] using hpos.trans_le (hlb (WithLp.toLp 2 w))

/-- **Uniform local strict Lyapunov descent**: around any $C^2$ stationary point `xStar` with
positive-definite Hessian `H(xStar)` and positive-definite weight `R`, there exists a ball
`Metric.ball xStar δ` on which `f (algIStep f R k x) < f x` holds simultaneously for all
`x ≠ xStar` and all iteration indices `k : ℕ`. -/
theorem exists_ball_algIStep_lt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 f) (hgrad : ∇ f xStar = 0)
    (hHstar : (Optimization.hessianMatrix f xStar).PosDef) (hR : R.PosDef) :
    ∃ δ > 0, ∀ x ∈ Metric.ball xStar δ, x ≠ xStar → ∀ k : ℕ, f (algIStep f R k x) < f x := by
  set H := Optimization.hessianMatrix f
  obtain ⟨r₁, hr₁, μ, hμ, hquad_star, hHz⟩ := exists_ball_hessian_posDef_and_quad_lb hf hHstar
  obtain ⟨cR₁, hcR₁, _, _, hRbd⟩ := exists_pos_weightedNorm_bounds_of_posDef hR
  have hgrad_ne_ev : ∀ᶠ x in 𝓝 xStar, x ≠ xStar → ∇ f x ≠ 0 := by
    have ho := (hasFDerivAt_gradient_of_contDiffAt (hf.contDiffAt (x := xStar))).isLittleO
    rw [Asymptotics.isLittleO_iff] at ho
    filter_upwards [ho (half_pos hμ)] with x hx hne hgx0
    have hn_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hcs : μ * ‖x - xStar‖ ^ 2 ≤
        ‖x - xStar‖ * ‖(H xStar).toEuclideanLin.toContinuousLinearMap (x - xStar)‖ :=
      (hquad_star (x - xStar)).trans
        ((Matrix.inner_toEuclideanCLM (H xStar) (x - xStar) (x - xStar)).symm ▸
          real_inner_le_norm _ _)
    rw [hgx0, hgrad, sub_self, zero_sub, norm_neg] at hx
    have hcomb : μ * ‖x - xStar‖ ^ 2 ≤ (μ / 2) * ‖x - xStar‖ ^ 2 :=
      (hcs.trans (mul_le_mul_of_nonneg_left hx hn_pos.le)).trans_eq (by ring)
    linarith [mul_pos hμ (sq_pos_of_pos hn_pos)]
  have hstep_small_ev : ∀ᶠ x in 𝓝 xStar,
      (2 / cR₁) * Matrix.weightedNorm R (WithLp.toLp 2 ((H x)⁻¹ *ᵥ (∇ f x).ofLp)) < r₁ / 2 := by
    have hinv_cont := continuousAt_inv_of_continuousAt_isUnit
      (continuousAt_hessianMatrix_of_contDiffAt (hf.contDiffAt (x := xStar))) hHstar.isUnit
    have hn_cont : ContinuousAt (fun x ↦ WithLp.toLp 2 ((H x)⁻¹ *ᵥ (∇ f x).ofLp)) xStar :=
      (Matrix.continuous_toEuclideanCLM.continuousAt.comp hinv_cont).clm_apply
        (hasFDerivAt_gradient_of_contDiffAt (hf.contDiffAt (x := xStar))).continuousAt
    have hgram : (Matrix.covSqrt R)ᵀ * Matrix.covSqrt R = R := by
      rw [(Matrix.isSymm_covSqrt R).eq]; exact hR.posSemidef.covSqrt_mul_self
    have hw_cont : Continuous (Matrix.weightedNorm R) := by
      rw [funext (Matrix.weightedNorm_eq_norm_toEuclideanLin hgram)]
      exact continuous_norm.comp (Matrix.covSqrt R).toEuclideanLin.toContinuousLinearMap.continuous
    have hval0 : (2 / cR₁) *
        Matrix.weightedNorm R (WithLp.toLp 2 ((H xStar)⁻¹ *ᵥ (∇ f xStar).ofLp)) = 0 := by
      simp [hgrad]
    exact (hval0 ▸ tendsto_const_nhds.mul (hw_cont.continuousAt.tendsto.comp hn_cont)).eventually
      (Iio_mem_nhds (half_pos hr₁))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.mp (hgrad_ne_ev.and hstep_small_ev)
  refine ⟨min (r₁ / 2) r₂, lt_min (half_pos hr₁) hr₂, fun x hx hne k ↦ ?_⟩
  have hx_r₁2 : dist x xStar < r₁ / 2 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx_r₁ : x ∈ Metric.ball xStar r₁ := Metric.mem_ball.mpr (by linarith)
  obtain ⟨hdiff_x, hHx_pd, hHx_lb⟩ := hHz x hx_r₁
  obtain ⟨hg_ne_imp, hstep_lt⟩ := hball₂ (lt_of_lt_of_le hx (min_le_right _ _))
  set d := algIDir f R k x
  set nx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((H x)⁻¹ *ᵥ (∇ f x).ofLp)
  set G : Matrix (Fin n) (Fin n) ℝ := (R + H x)⁻¹ * R
  have hd_decomp : d = nx + (-WithLp.toLp 2 ((G ^ (k + 1)) *ᵥ nx.ofLp)) := by
    apply WithLp.ofLp_injective 2
    change (((1 - G ^ (k + 1)) * (H x)⁻¹) *ᵥ (∇ f x).ofLp) = _
    rw [← mulVec_mulVec, sub_mulVec, one_mulVec]; rfl
  have hwn_d : Matrix.weightedNorm R d ≤ 2 * Matrix.weightedNorm R nx := by
    have htri : Matrix.weightedNorm R d ≤ Matrix.weightedNorm R nx +
        Matrix.weightedNorm R (WithLp.toLp 2 ((G ^ (k + 1)) *ᵥ nx.ofLp)) := by
      rw [hd_decomp]
      exact (Matrix.weightedNorm_add_le_of_posSemidef hR.posSemidef nx _).trans_eq
        (by rw [Matrix.weightedNorm_neg])
    have hpow_wn : Matrix.weightedNorm R (WithLp.toLp 2 ((G ^ (k + 1)) *ᵥ nx.ofLp)) ≤
        Matrix.weightedNorm R nx :=
      (weightedNorm_pow_mulVec_le_of_conj_isSymm hR
        (isSymm_covSqrt_conj_inv_add_mul hR hHx_pd.isHermitian.isSymm) (k + 1) nx).trans
        ((mul_le_mul_of_nonneg_right (pow_le_one₀ (Matrix.realSpectralRadius_nonneg G)
          (realSpectralRadius_inv_add_mul_lt_one hR.posSemidef hHx_pd).le)
          (Matrix.weightedNorm_nonneg _ _)).trans_eq (one_mul _))
    linarith
  have hd_norm_lt : ‖d‖ < r₁ / 2 := by
    have hdiv_le : ‖d‖ ≤ (2 / cR₁) * Matrix.weightedNorm R nx := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hcR₁]; linarith [(hRbd d).1]
    exact hdiv_le.trans_lt hstep_lt
  have hseg_H : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(H (x - s • d) - H x).toEuclideanLin.toContinuousLinearMap‖ ≤ μ / 4 := fun s hs ↦ by
    have hdist_s : x - s • d ∈ Metric.ball xStar r₁ := Metric.mem_ball.mpr <| by
      calc dist (x - s • d) xStar ≤ dist (x - s • d) x + dist x xStar := dist_triangle _ _ _
        _ = ‖s • d‖ + dist x xStar := by
            rw [dist_eq_norm (x - s • d) x, sub_sub_cancel_left, norm_neg]
        _ ≤ ‖d‖ + dist x xStar := by
            rw [norm_smul, Real.norm_of_nonneg hs.1]
            linarith [mul_le_of_le_one_left (norm_nonneg d) hs.2]
        _ < r₁ := by linarith
    have hsplit : (H (x - s • d) - H x).toEuclideanLin.toContinuousLinearMap =
        (H (x - s • d) - H xStar).toEuclideanLin.toContinuousLinearMap -
          (H x - H xStar).toEuclideanLin.toContinuousLinearMap := by ext v i; simp
    rw [hsplit]
    exact (norm_sub_le _ _).trans (by linarith [(hHz _ hdist_s).1, hdiff_x])
  have hmvt := second_order_step_upper hf x d hseg_H
  have hquad_d : d.ofLp ⬝ᵥ (Optimization.hessianMatrix f x *ᵥ d.ofLp) ≤ ⟪∇ f x, d⟫_ℝ :=
    algIDir_quad_le_inner_grad hR hHx_pd k
  have hd_lb : (3 / 4 : ℝ) * μ * ‖d‖ ^ 2 ≤
      d.ofLp ⬝ᵥ (Optimization.hessianMatrix f x *ᵥ d.ofLp) := hHx_lb d
  have hd_ne : d ≠ 0 := fun hd0 ↦ by
    have hg_lp_ne : (∇ f x).ofLp ≠ 0 := fun h0 ↦ (hg_ne_imp hne) (WithLp.ofLp_injective 2 h0)
    have hpos : 0 < (∇ f x).ofLp ⬝ᵥ (((1 - G ^ (k + 1)) * (H x)⁻¹) *ᵥ (∇ f x).ofLp) := by
      simpa [star_trivial] using
        (posDef_one_sub_pow_inv_add_mul_mul_inv hR hHx_pd k).dotProduct_mulVec_pos hg_lp_ne
    have hzero : (∇ f x).ofLp ⬝ᵥ d.ofLp = 0 := by simp [hd0]
    exact hpos.ne' hzero
  have hd_μ_pos : 0 < μ * ‖d‖ ^ 2 := mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hd_ne))
  change f (x - d) < f x
  linarith

end SpectralAndLyapunov

/-! ### 3. Exact Quadratic Contraction and Repaired $C^2$ Superlinear Convergence -/

section SuperlinearConvergence

/-- **One-step $R$-weighted remainder bound for Algorithm I**: whenever `R` and `H(x)` are
positive definite, the next error $x_{k+1} - x_*$ in `Matrix.weightedNorm R` is bounded by
$\rho((R + H(x))^{-1} R)^{k+1} \|H(x)^{-1} \nabla f(x)\|_R + \|x - x_* - H(x)^{-1} \nabla f(x)\|_R$.
-/
theorem algIStep_weightedNorm_sub_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) {x : EuclideanSpace ℝ (Fin n)}
    (hH : (Optimization.hessianMatrix f x).PosDef)
    (xStar : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Matrix.weightedNorm R (algIStep f R k x - xStar) ≤
      Matrix.realSpectralRadius ((R + Optimization.hessianMatrix f x)⁻¹ * R) ^ (k + 1) *
        Matrix.weightedNorm R (WithLp.toLp 2 ((Optimization.hessianMatrix f x)⁻¹ *ᵥ (∇ f x).ofLp)) +
      Matrix.weightedNorm R
        (x - xStar - WithLp.toLp 2 ((Optimization.hessianMatrix f x)⁻¹ *ᵥ (∇ f x).ofLp)) := by
  set H := Optimization.hessianMatrix f x
  set G := (R + H)⁻¹ * R
  set nx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (H⁻¹ *ᵥ (∇ f x).ofLp)
  have herr_eq : algIStep f R k x - xStar =
      WithLp.toLp 2 ((G ^ (k + 1)) *ᵥ nx.ofLp) + (x - xStar - nx) := by
    apply WithLp.ofLp_injective 2
    change (x - algIDir f R k x - xStar).ofLp = (G ^ (k + 1)) *ᵥ nx.ofLp + (x - xStar - nx).ofLp
    have hdir : (algIDir f R k x).ofLp = nx.ofLp - (G ^ (k + 1)) *ᵥ nx.ofLp := by
      change (((1 - G ^ (k + 1)) * H⁻¹) *ᵥ (∇ f x).ofLp) = _
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec]
    ext i
    have hi := congr_fun hdir i
    simp only [WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
  rw [herr_eq]
  refine (Matrix.weightedNorm_add_le_of_posSemidef hR.posSemidef _ _).trans (add_le_add ?_ le_rfl)
  exact weightedNorm_pow_mulVec_le_of_conj_isSymm hR
    (isSymm_covSqrt_conj_inv_add_mul hR hH.isHermitian.isSymm) (k + 1) nx

/-- **Exact global quadratic contraction**: on any centered positive-definite quadratic objective
`f := quadraticObj H xStar` with `R.PosDef` and `H.PosDef`, the Algorithm I iterates `x` satisfy
$\|x_{k+1} - x_*\|_R \le \rho((R + H(x_k))^{-1} R)^{k+1} \|x_k - x_*\|_R$ for all `k : ℕ` and
converge Q-superlinearly to `xStar` from every initial state `x₀`. -/
theorem algIIter_quadraticObj_weightedNorm_le {n : ℕ} {H R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hH : H.PosDef) (xStar x₀ : EuclideanSpace ℝ (Fin n)) :
    (∀ k : ℕ,
      Matrix.weightedNorm R (algIIter (quadraticObj H xStar) R x₀ (k + 1) - xStar) ≤
        Matrix.realSpectralRadius
            ((R + Optimization.hessianMatrix (quadraticObj H xStar)
              (algIIter (quadraticObj H xStar) R x₀ k))⁻¹ * R) ^ (k + 1) *
          Matrix.weightedNorm R (algIIter (quadraticObj H xStar) R x₀ k - xStar)) ∧
      Optimization.ConvergesQSuperlinearlyTo
        (algIIter (quadraticObj H xStar) R x₀) xStar := by
  set f := quadraticObj H xStar
  set x := algIIter f R x₀
  have hHsymm : H.IsSymm := hH.isHermitian.isSymm
  have hdetH : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH.isUnit
  have hnewton_exact : ∀ y : EuclideanSpace ℝ (Fin n),
      WithLp.toLp 2 ((Optimization.hessianMatrix f y)⁻¹ *ᵥ (∇ f y).ofLp) = y - xStar := fun y ↦ by
    rw [hessianMatrix_quadraticObj hHsymm xStar y, gradient_quadraticObj hHsymm xStar y]
    apply WithLp.ofLp_injective 2
    change H⁻¹ *ᵥ (H *ᵥ (y - xStar).ofLp) = (y - xStar).ofLp
    rw [mulVec_mulVec, nonsing_inv_mul H hdetH, one_mulVec]
  have hstep : ∀ k : ℕ, Matrix.weightedNorm R (x (k + 1) - xStar) ≤
      Matrix.realSpectralRadius ((R + Optimization.hessianMatrix f (x k))⁻¹ * R) ^ (k + 1) *
        Matrix.weightedNorm R (x k - xStar) := fun k ↦ by
    have hHk : (Optimization.hessianMatrix f (x k)).PosDef := by
      rwa [hessianMatrix_quadraticObj hHsymm xStar (x k)]
    have hle := algIStep_weightedNorm_sub_le f hR hHk xStar k
    rw [show x (k + 1) = algIStep f R k (x k) from rfl]
    simpa only [hnewton_exact (x k), sub_self, Matrix.weightedNorm_zero, add_zero] using hle
  refine ⟨hstep, ?_⟩
  obtain ⟨c₁, hc₁, c₂, _, hRbd⟩ := exists_pos_weightedNorm_bounds_of_posDef hR
  set q := Matrix.realSpectralRadius ((R + H)⁻¹ * R)
  have hq0 : 0 ≤ q := Matrix.realSpectralRadius_nonneg _
  have hq1 : q < 1 := realSpectralRadius_inv_add_mul_lt_one hR.posSemidef hH
  have hlim : Tendsto (fun k : ℕ ↦ (c₂ / c₁) * q ^ (k + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)).const_mul (c₂ / c₁)
  refine Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul hlim
    (Eventually.of_forall fun k ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]
  have hsk := hstep k
  rw [hessianMatrix_quadraticObj hHsymm xStar (x k)] at hsk
  have h2 : Matrix.weightedNorm R (x (k + 1) - xStar) ≤ q ^ (k + 1) * (c₂ * ‖x k - xStar‖) :=
    hsk.trans (mul_le_mul_of_nonneg_left (hRbd _).2 (pow_nonneg hq0 (k + 1)))
  linarith [(hRbd (x (k + 1) - xStar)).1]

/-- Global Q-superlinear convergence of `algIIter` on `quadraticObj H xStar` when `R.PosDef` and
`H.PosDef`. -/
theorem convergesQSuperlinearlyTo_algIIter_quadraticObj {n : ℕ}
    {H R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) (hH : H.PosDef)
    (xStar x₀ : EuclideanSpace ℝ (Fin n)) :
    Optimization.ConvergesQSuperlinearlyTo (algIIter (quadraticObj H xStar) R x₀) xStar :=
  (algIIter_quadraticObj_weightedNorm_le hR hH xStar x₀).2

/-- **Asymptotic little-$o$ bound for the Newton error**: at any $C^2$ stationary point `xStar`
with positive-definite Hessian `H(xStar)`,
$x - x_* - H(x)^{-1} \nabla f(x) = o(x - x_*)$ as $x \to x_*$. -/
theorem newtonError_isLittleO {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f xStar) (hgrad : ∇ f xStar = 0)
    (hHstar : (Optimization.hessianMatrix f xStar).PosDef) :
    (fun x ↦ x - xStar -
        WithLp.toLp 2 ((Optimization.hessianMatrix f x)⁻¹ *ᵥ (∇ f x).ofLp)) =o[𝓝 xStar]
      fun x ↦ x - xStar := by
  have hUnit : IsUnit (Optimization.hessianMatrix f xStar) := hHstar.isUnit
  have h0Unit : IsUnit ((0 : Matrix (Fin n) (Fin n) ℝ) + Optimization.hessianMatrix f xStar) := by
    simpa using hUnit
  refine (hasFDerivAt_algIDir_at_stationary (R := 0) (k := 0) hf hgrad h0Unit
    hUnit).isLittleO.neg_left.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only
  have h10 : (1 - ((0 + Optimization.hessianMatrix f xStar)⁻¹ * 0) ^ (0 + 1) :
      Matrix (Fin n) (Fin n) ℝ) = 1 := by simp
  have hid : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap (x - xStar) =
      x - xStar := by ext i; simp
  rw [algIDir_zero_weight, algIDir_zero_weight, hgrad, h10, hid]
  simp only [WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero, sub_zero]
  abel

/-- **Local convergence and Q-superlinear convergence of Algorithm I**: if `f` is $C^2$,
`∇ f xStar = 0`, `(Optimization.hessianMatrix f xStar).PosDef`, and `R.PosDef`, then there exists
an open ball `Metric.ball xStar δ` (`δ > 0`) such that from every `x₀ ∈ Metric.ball xStar δ`, all
iterates have positive-definite Hessian, converge to `xStar`, and converge Q-superlinearly to
`xStar`. -/
theorem exists_ball_algIIter_qSuperlinear {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 f) (hgrad : ∇ f xStar = 0)
    (hHstar : (Optimization.hessianMatrix f xStar).PosDef) (hR : R.PosDef) :
    ∃ δ > 0, ∀ x₀ ∈ Metric.ball xStar δ,
      (∀ k : ℕ, (Optimization.hessianMatrix f (algIIter f R x₀ k)).PosDef) ∧
        Tendsto (algIIter f R x₀) atTop (𝓝 xStar) ∧
        Optimization.ConvergesQSuperlinearlyTo (algIIter f R x₀) xStar := by
  set H := Optimization.hessianMatrix f
  obtain ⟨c₁, hc₁, c₂, hc₂, hRbd⟩ := exists_pos_weightedNorm_bounds_of_posDef hR
  obtain ⟨r₁, hr₁, _, _, _, hHz⟩ := exists_ball_hessian_posDef_and_quad_lb hf hHstar
  set r₀ := Matrix.realSpectralRadius ((R + H xStar)⁻¹ * R)
  have hr₀_lt : r₀ < 1 := realSpectralRadius_inv_add_mul_lt_one hR.posSemidef hHstar
  set q : ℝ := (r₀ + 1) / 2
  have hq_pos : 0 < q := by
    dsimp only [q]; linarith [Matrix.realSpectralRadius_nonneg ((R + H xStar)⁻¹ * R)]
  have hq_lt : q < 1 := by dsimp only [q]; linarith
  have hr₀_lt_q : r₀ < q := by dsimp only [q]; linarith
  set η : ℝ := (1 - q) / 4
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  set ρ : ℝ := (1 + q) / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
  have hHx_pd_ev : ∀ᶠ x in 𝓝 xStar, (H x).PosDef :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds xStar hr₁) fun z hz ↦ (hHz z hz).2.1
  have hrho_le_ev : ∀ᶠ x in 𝓝 xStar, Matrix.realSpectralRadius ((R + H x)⁻¹ * R) ≤ q := by
    let S : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
      fun x ↦ Matrix.covSqrt R * ((R + H x)⁻¹ * R) * Matrix.posDefInvSqrt R
    have hrho_eq : ∀ x, Matrix.realSpectralRadius ((R + H x)⁻¹ * R) =
        ‖(S x).toEuclideanLin.toContinuousLinearMap‖ := fun x ↦ by
      rw [opNorm_toEuclideanLin_eq_realSpectralRadius
          (isSymm_covSqrt_conj_inv_add_mul hR (Optimization.hessianMatrix_isSymm hf.contDiffAt))]
      exact (realSpectralRadius_conj_isUnit ((R + H x)⁻¹ * R) hR.posDef_covSqrt.isUnit).symm
    have hH_c := continuousAt_hessianMatrix_of_contDiffAt (hf.contDiffAt (x := xStar))
    have hinv_cont := continuousAt_inv_of_continuousAt_isUnit
      (continuousAt_const.add hH_c) (hR.posSemidef.add_posDef_isUnit hHstar)
    have hS_cont : ContinuousAt S xStar :=
      (continuousAt_const.mul (hinv_cont.mul continuousAt_const)).mul continuousAt_const
    have hnorm_cont : ContinuousAt (fun x ↦ ‖(S x).toEuclideanLin.toContinuousLinearMap‖) xStar :=
      continuous_norm.continuousAt.comp (Matrix.continuous_toEuclideanCLM.continuousAt.comp hS_cont)
    have hlim : Tendsto (fun x ↦ Matrix.realSpectralRadius ((R + H x)⁻¹ * R)) (𝓝 xStar) (𝓝 r₀) := by
      simp_rw [hrho_eq]
      have hval : ‖(S xStar).toEuclideanLin.toContinuousLinearMap‖ = r₀ := (hrho_eq xStar).symm
      rw [← hval]; exact hnorm_cont.tendsto
    exact (hlim.eventually (Iio_mem_nhds hr₀_lt_q)).mono fun _ hx ↦ hx.le
  set ε : ℝ := (c₁ / c₂) * η
  have herr_ev : ∀ᶠ x in 𝓝 xStar,
      ‖x - xStar - WithLp.toLp 2 ((H x)⁻¹ *ᵥ (∇ f x).ofLp)‖ ≤ ε * ‖x - xStar‖ :=
    (Asymptotics.isLittleO_iff.mp (newtonError_isLittleO hf.contDiffAt hgrad hHstar))
      (mul_pos (div_pos hc₁ hc₂) hη_pos)
  obtain ⟨r_b, hr_b, hball⟩ :=
    Metric.eventually_nhds_iff.mp (hHx_pd_ev.and (hrho_le_ev.and herr_ev))
  set W : ℝ := c₁ * r_b
  set δ : ℝ := W / c₂
  refine ⟨δ, div_pos (mul_pos hc₁ hr_b) hc₂, fun x₀ hx₀ ↦ ?_⟩
  set x := algIIter f R x₀
  have hx₀_W : Matrix.weightedNorm R (x₀ - xStar) < W := by
    have h2 : ‖x₀ - xStar‖ < W / c₂ := by simpa [dist_eq_norm, δ] using hx₀
    exact ((hRbd _).2).trans_lt (by rwa [lt_div_iff₀ hc₂, mul_comm] at h2)
  have hind : ∀ k : ℕ,
      Matrix.weightedNorm R (x k - xStar) ≤ ρ ^ k * Matrix.weightedNorm R (x₀ - xStar) ∧
      Matrix.weightedNorm R (x k - xStar) < W := fun k ↦ by
    induction k with
    | zero => simpa [x] using hx₀_W
    | succ k ih =>
      have hxk_ball : dist (x k) xStar < r_b := by
        rw [dist_eq_norm]
        exact lt_of_mul_lt_mul_left (((hRbd _).1).trans_lt ih.2) hc₁.le
      obtain ⟨hHxk_pd, hrho_k, herr_k⟩ := hball hxk_ball
      set nx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((H (x k))⁻¹ *ᵥ (∇ f (x k)).ofLp)
      set ex : EuclideanSpace ℝ (Fin n) := x k - xStar - nx
      have hwn_ex : Matrix.weightedNorm R ex ≤ η * Matrix.weightedNorm R (x k - xStar) := by
        calc Matrix.weightedNorm R ex ≤ c₂ * (ε * ‖x k - xStar‖) :=
              ((hRbd ex).2).trans (mul_le_mul_of_nonneg_left herr_k hc₂.le)
          _ = η * (c₁ * ‖x k - xStar‖) := by dsimp only [ε]; field_simp [hc₂.ne']
          _ ≤ η * Matrix.weightedNorm R (x k - xStar) :=
              mul_le_mul_of_nonneg_left (hRbd (x k - xStar)).1 hη_pos.le
      have hwn_nx : Matrix.weightedNorm R nx ≤ (1 + η) * Matrix.weightedNorm R (x k - xStar) := by
        have hnx_eq : nx = (x k - xStar) + (-ex) := by dsimp only [ex]; abel
        have htri : Matrix.weightedNorm R nx ≤
            Matrix.weightedNorm R (x k - xStar) + Matrix.weightedNorm R ex := by
          rw [hnx_eq]
          exact (Matrix.weightedNorm_add_le_of_posSemidef hR.posSemidef _ _).trans_eq
            (by rw [Matrix.weightedNorm_neg])
        linarith
      have hpow_le : Matrix.realSpectralRadius ((R + H (x k))⁻¹ * R) ^ (k + 1) ≤ q :=
        (pow_le_pow_left₀ (Matrix.realSpectralRadius_nonneg _) hrho_k (k + 1)).trans
          ((pow_le_pow_of_le_one hq_pos.le hq_lt.le (Nat.succ_pos k)).trans_eq (pow_one q))
      have hstep_k : Matrix.weightedNorm R (x (k + 1) - xStar) ≤
          ρ * Matrix.weightedNorm R (x k - xStar) := by
        have h1 := algIStep_weightedNorm_sub_le f hR hHxk_pd xStar k
        have hmul : Matrix.realSpectralRadius ((R + H (x k))⁻¹ * R) ^ (k + 1) *
            Matrix.weightedNorm R nx ≤ q * ((1 + η) * Matrix.weightedNorm R (x k - xStar)) :=
          mul_le_mul hpow_le hwn_nx (Matrix.weightedNorm_nonneg _ _) hq_pos.le
        have hrate_le : q * (1 + η) + η ≤ ρ := by dsimp only [η, ρ]; nlinarith [sq_nonneg (1 - q)]
        have h1' : Matrix.weightedNorm R (x (k + 1) - xStar) ≤
            (q * (1 + η) + η) * Matrix.weightedNorm R (x k - xStar) := by
          rw [show x (k + 1) = algIStep f R k (x k) from rfl]; linarith
        exact h1'.trans (mul_le_mul_of_nonneg_right hrate_le (Matrix.weightedNorm_nonneg _ _))
      have hρ_mul : ρ * Matrix.weightedNorm R (x k - xStar) ≤
          1 * Matrix.weightedNorm R (x k - xStar) :=
        mul_le_mul_of_nonneg_right (LT.lt.le hρ_lt) (Matrix.weightedNorm_nonneg R (x k - xStar))
      exact ⟨(hstep_k.trans (mul_le_mul_of_nonneg_left ih.1 hρ_pos.le)).trans_eq
          (by rw [pow_succ', mul_assoc]),
        by linarith [hρ_mul, ih.2]⟩
  have hH_all : ∀ k : ℕ, (H (x k)).PosDef := fun k ↦ by
    have hxk_ball : dist (x k) xStar < r_b := by
      rw [dist_eq_norm]
      exact lt_of_mul_lt_mul_left (((hRbd _).1).trans_lt (hind k).2) hc₁.le
    exact (hball hxk_ball).1
  have hconv : Tendsto x atTop (𝓝 xStar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hrhs : Tendsto
        (fun k : ℕ ↦ (Matrix.weightedNorm R (x₀ - xStar) / c₁) * ρ ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt).const_mul _
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hrhs
    rw [dist_eq_norm, div_mul_eq_mul_div, le_div_iff₀ hc₁]
    linarith [(hRbd (x k - xStar)).1, (hind k).1]
  have heq_split : x = Optimization.splittingNewtonIter R (∇ f) H (fun _ ↦ 1) x₀ := by
    funext k; induction k with
    | zero => rfl
    | succ k ih =>
      change algIStep f R k (x k) = Optimization.splittingNewtonStep R (∇ f) H 1 k
        (Optimization.splittingNewtonIter R (∇ f) H (fun _ ↦ 1) x₀ k)
      rw [← ih, algIStep_def,
        algIDir_eq_splittingNewtonDir (hR.posSemidef.add_posDef_isUnit (hH_all k))
          (hH_all k).isUnit,
        Optimization.splittingNewtonStep_def, one_smul]
  refine ⟨hH_all, hconv, ?_⟩
  rw [heq_split]
  exact Optimization.convergesQSuperlinearlyTo_splittingNewtonIter R hgrad hHstar hR.posSemidef
    (hasFDerivAt_gradient_of_contDiffAt hf.contDiffAt)
    (continuousAt_hessianMatrix_of_contDiffAt hf.contDiffAt)
    (heq_split ▸ hconv) tendsto_const_nhds

/-- **Strict-convexity specialization**: if `f` is $C^2$ and strictly convex on `Set.univ`,
`xStar` is a global minimizer (`IsMinOn f Set.univ xStar`) with positive-definite Hessian
`H(xStar)`, and `R.PosDef`, then `xStar` is the unique global minimizer (`f xStar < f x` for all
`x ≠ xStar`) and there exists a ball `Metric.ball xStar δ` on which `algIIter` maintains
positive-definite Hessians, converges to `xStar`, and converges Q-superlinearly to `xStar`. -/
theorem exists_ball_algIIter_qSuperlinear_of_strictConvexOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {R : Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 f) (hconv : StrictConvexOn ℝ Set.univ f)
    (hmin : IsMinOn f Set.univ xStar)
    (hHstar : (Optimization.hessianMatrix f xStar).PosDef) (hR : R.PosDef) :
    (∀ x : EuclideanSpace ℝ (Fin n), x ≠ xStar → f xStar < f x) ∧
      ∃ δ > 0, ∀ x₀ ∈ Metric.ball xStar δ,
        (∀ k : ℕ, (Optimization.hessianMatrix f (algIIter f R x₀ k)).PosDef) ∧
          Tendsto (algIIter f R x₀) atTop (𝓝 xStar) ∧
          Optimization.ConvergesQSuperlinearlyTo (algIIter f R x₀) xStar := by
  have hstrict_min : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ xStar → f xStar < f x := fun x hne ↦ by
    have hmid := hconv.2 (x := xStar) trivial (y := x) trivial hne.symm
      (by positivity : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < 1 / 2) (by norm_num)
    have hle : f xStar ≤ f ((1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • x) := hmin trivial
    simp only [smul_eq_mul] at hmid; linarith
  have hgrad : ∇ f xStar = 0 := by
    have hfderiv : fderiv ℝ f xStar = 0 := (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
    simp [gradient, hfderiv]
  exact ⟨hstrict_min, exists_ball_algIIter_qSuperlinear hf hgrad hHstar hR⟩

end SuperlinearConvergence

/-! ### 4. Sharpness Counterexamples and Non-Quadratic `Fin 2` Witness -/

section CounterexamplesAndWitness

private lemma fin1_grad_and_hessian {g g' g'' : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hg1 : ∀ t, HasDerivAt g (g' t) t) (hg2 : ∀ t, HasDerivAt g' (g'' t) t) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ g (x.ofLp 0)
    ContDiff ℝ 2 f ∧
      (∀ x, ∇ f x = g' (x.ofLp 0) • EuclideanSpace.single 0 1) ∧
      (∀ x, Optimization.hessianMatrix f x = Matrix.diagonal ![g'' (x.ofLp 0)]) := by
  intro f
  let c0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hf_cd : ContDiff ℝ 2 f := hg.comp c0.contDiff
  have hgrad : ∀ x, ∇ f x = g' (x.ofLp 0) • EuclideanSpace.single 0 1 := fun x ↦ by
    have hfd : HasFDerivAt f (g' (c0 x) • c0) x := (hg1 (c0 x)).comp_hasFDerivAt x c0.hasFDerivAt
    have hgd : HasGradientAt f (g' (x.ofLp 0) • EuclideanSpace.single 0 1) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact hfd.congr_fderiv (by ext v; simp [c0, EuclideanSpace.inner_single_left])
    exact hgd.differentiableAt.hasGradientAt.unique hgd
  have hhess : ∀ x, Optimization.hessianMatrix f x = Matrix.diagonal ![g'' (x.ofLp 0)] :=
    fun x ↦ by
      have hd1 := hasFDerivAt_gradient_of_contDiffAt (hf_cd.contDiffAt (x := x))
      have hd2 : HasFDerivAt (∇ f)
          ((Matrix.diagonal ![g'' (c0 x)]).toEuclideanLin.toContinuousLinearMap) x := by
        rw [funext hgrad]
        refine (((hg2 (c0 x)).comp_hasFDerivAt x c0.hasFDerivAt).smul_const
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).congr_fderiv ?_
        ext v i; fin_cases i; simp [c0, mulVec, dotProduct, mul_comm]
      exact Matrix.toEuclideanLin.injective
        (LinearMap.toContinuousLinearMap.injective (hd1.unique hd2))
  exact ⟨hf_cd, hgrad, hhess⟩

private lemma fin1_pow_apply (A : Matrix (Fin 1) (Fin 1) ℝ) (m : ℕ) :
    (A ^ m) 0 0 = (A 0 0) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [pow_succ, Matrix.mul_apply, ih]

private lemma fin1_inv_apply_zero {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : A 0 0 ≠ 0) :
    A⁻¹ 0 0 = (A 0 0)⁻¹ := by
  have hinv : A⁻¹ = Matrix.of ![![(A 0 0)⁻¹]] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, hA]
  simp [hinv]

private lemma strictConvexOn_pow_four_real : StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 4) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have hpoly : a * u ^ 4 + (1 - a) * v ^ 4 - (a * u + (1 - a) * v) ^ 4 =
      a * (1 - a) * (u - v) ^ 2 *
        ((6 * v + 2 * (1 + a) * (u - v)) ^ 2 + ((1 - a) ^ 2 + 1 + a ^ 2) * (u - v) ^ 2) / 6 := by
    ring
  have hduv : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr huv)
  have h1a : 0 < 1 - a := by linarith
  have hpos : 0 < a * (1 - a) * (u - v) ^ 2 *
      ((6 * v + 2 * (1 + a) * (u - v)) ^ 2 +
        ((1 - a) ^ 2 + 1 + a ^ 2) * (u - v) ^ 2) / 6 := by positivity
  simp only [smul_eq_mul, hb_eq] at hpos ⊢; linarith

/-- **Exponential objective without minimizer**: $f(x) = e^{x_0}$ on `EuclideanSpace ℝ (Fin 1)` is
$C^2$, strictly convex on `Set.univ`, and has positive-definite Hessian everywhere, yet admits no
global minimizer (`¬ ∃ xStar, IsMinOn f Set.univ xStar`) and no stationary point (`∀ x, ∇ f x ≠ 0`).
-/
theorem strictConvexOn_exp_no_minimizer :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (x.ofLp 0)
    ContDiff ℝ 2 f ∧ StrictConvexOn ℝ Set.univ f ∧
      (∀ x, (Optimization.hessianMatrix f x).PosDef) ∧
      (¬ ∃ xStar, IsMinOn f Set.univ xStar) ∧ (∀ x, ∇ f x ≠ 0) := by
  dsimp only
  set f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (x.ofLp 0)
  obtain ⟨hf_cd, hgrad_f, hhess_f⟩ :=
    fin1_grad_and_hessian Real.contDiff_exp Real.hasDerivAt_exp Real.hasDerivAt_exp
  have hf_sc : StrictConvexOn ℝ Set.univ f := ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ by
    have hx0 : x.ofLp 0 ≠ y.ofLp 0 := fun h0 ↦
      hxy (WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i; exact h0))
    exact strictConvexOn_exp.2 trivial trivial hx0 ha hb hab⟩
  have hpd_f : ∀ x, (Optimization.hessianMatrix f x).PosDef := fun x ↦ by
    rw [hhess_f x]; exact PosDef.diagonal fun i ↦ by fin_cases i; exact Real.exp_pos _
  have hno_min : ¬ ∃ xStar, IsMinOn f Set.univ xStar := fun ⟨xStar, hmin⟩ ↦ by
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![xStar.ofLp 0 - 1]
    have hle : f xStar ≤ f y := hmin (mem_univ y)
    linarith [Real.exp_lt_exp.mpr (show y.ofLp 0 < xStar.ofLp 0 by simp [y])]
  have hno_stat : ∀ x, ∇ f x ≠ 0 := fun x h0 ↦ by
    have hc := congr_fun (congr_arg WithLp.ofLp ((hgrad_f x).symm.trans h0)) 0
    simp [(Real.exp_pos _).ne'] at hc
  exact ⟨hf_cd, hf_sc, hpd_f, hno_min, hno_stat⟩

/-- **Quartic objective with degenerate minimizer**: $f(x) = x_0^4$ on `EuclideanSpace ℝ (Fin 1)`
is $C^2$ and strictly convex with unique global minimizer `0`, and for `R = 1` and `x₀ = ![1]`,
every iterate has positive-definite Hessian `H(x_k) > 0`, yet `H(0) = 0` is singular and
`algIIter f 1 x₀` does not converge Q-superlinearly to `0` (`‖x_{k+1}‖ ≥ (2 / 3) ‖x_k‖ > 0`). -/
theorem exists_strictConvex_not_qSuperlinear_algIIter :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x.ofLp 0) ^ 4
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    ContDiff ℝ 2 f ∧ StrictConvexOn ℝ Set.univ f ∧ IsMinOn f Set.univ 0 ∧ R.PosDef ∧
      ¬ (Optimization.hessianMatrix f 0).PosDef ∧
      (∀ k : ℕ, (Optimization.hessianMatrix f (algIIter f R x₀ k)).PosDef) ∧
      ¬ Optimization.ConvergesQSuperlinearlyTo (algIIter f R x₀) 0 := by
  dsimp only
  set f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x.ofLp 0) ^ 4
  set R : Matrix (Fin 1) (Fin 1) ℝ := 1
  set x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) t := fun t ↦ by
    simpa using hasDerivAt_pow 4 t
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3) (12 * t ^ 2) t := fun t ↦ by
    convert (hasDerivAt_pow 3 t).const_mul 4 using 1; ring
  obtain ⟨hf_cd, hgrad_f, hhess_f⟩ :=
    fin1_grad_and_hessian (g := fun s : ℝ ↦ s ^ 4) (contDiff_id.pow 4) hd1 hd2
  have hf_sc : StrictConvexOn ℝ Set.univ f := ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ by
    have hx0 : x.ofLp 0 ≠ y.ofLp 0 := fun h0 ↦
      hxy (WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i; exact h0))
    exact strictConvexOn_pow_four_real.2 trivial trivial hx0 ha hb hab⟩
  have hf_min : IsMinOn f Set.univ 0 := fun x _ ↦ by
    have h4 : 0 ≤ (x.ofLp 0) ^ 4 := by positivity
    have h0 : f 0 = 0 := by simp [f]
    change f 0 ≤ (x.ofLp 0) ^ 4; linarith
  have hnot_pd0 : ¬ (Optimization.hessianMatrix f 0).PosDef := fun hpd ↦ by
    have hpos := hpd.dotProduct_mulVec_pos (x := ![1]) (fun h0 ↦ one_ne_zero (congr_fun h0 0))
    rw [hhess_f 0] at hpos; simp [mulVec, dotProduct] at hpos
  have hiter_lb : ∀ k : ℕ, 0 < (algIIter f R x₀ k).ofLp 0 ∧
      (2 / 3 : ℝ) * (algIIter f R x₀ k).ofLp 0 ≤ (algIIter f R x₀ (k + 1)).ofLp 0 := by
    have hstep_pos : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)), 0 < x.ofLp 0 →
        (2 / 3 : ℝ) * x.ofLp 0 ≤ (algIStep f R k x).ofLp 0 := fun k x ht ↦ by
      set t := x.ofLp 0
      have ht2 : 12 * t ^ 2 ≠ 0 := by positivity
      have h1t2 : 1 + 12 * t ^ 2 ≠ 0 := by positivity
      have hRH0 : (R + Optimization.hessianMatrix f x) 0 0 = 1 + 12 * t ^ 2 := by
        rw [hhess_f x]; simp [R, t]
      have hH0 : Optimization.hessianMatrix f x 0 0 = 12 * t ^ 2 := by rw [hhess_f x]; simp [t]
      have hG0 : ((R + Optimization.hessianMatrix f x)⁻¹ * R) 0 0 = (1 + 12 * t ^ 2)⁻¹ := by
        rw [Matrix.mul_one, fin1_inv_apply_zero (hRH0 ▸ h1t2), hRH0]
      have hdir0 : (algIDir f R k x).ofLp 0 =
          (1 - ((1 + 12 * t ^ 2)⁻¹) ^ (k + 1)) * (t / 3) := by
        change (((1 - ((R + Optimization.hessianMatrix f x)⁻¹ * R) ^ (k + 1)) *
          (Optimization.hessianMatrix f x)⁻¹) *ᵥ (∇ f x).ofLp) 0 = _
        have he0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1 := by
          simp [EuclideanSpace.single]
        rw [hgrad_f x, mulVec, dotProduct, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one,
          Matrix.sub_apply, Matrix.one_apply_eq, fin1_pow_apply, hG0,
          fin1_inv_apply_zero (hH0 ▸ ht2), hH0, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          he0, mul_one]
        dsimp only [t]; field_simp [ht.ne']; ring
      have hpow_pos : 0 < ((1 + 12 * t ^ 2)⁻¹) ^ (k + 1) := by positivity
      change t - (algIDir f R k x).ofLp 0 ≥ (2 / 3 : ℝ) * t
      rw [hdir0]; nlinarith
    have hpos_all : ∀ k : ℕ, 0 < (algIIter f R x₀ k).ofLp 0 := fun k ↦ by
      induction k with
      | zero => simp [x₀]
      | succ k ih => rw [algIIter_succ]; linarith [hstep_pos k (algIIter f R x₀ k) ih]
    exact fun k ↦ ⟨hpos_all k, by rw [algIIter_succ]; exact hstep_pos k _ (hpos_all k)⟩
  have hpd_iter : ∀ k : ℕ, (Optimization.hessianMatrix f (algIIter f R x₀ k)).PosDef := fun k ↦ by
    rw [hhess_f]
    exact PosDef.diagonal fun i ↦ by
      fin_cases i; exact mul_pos (by norm_num) (sq_pos_of_pos (hiter_lb k).1)
  have hnot_qsup : ¬ Optimization.ConvergesQSuperlinearlyTo (algIIter f R x₀) 0 := fun hq ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hq (1 / 3) (by positivity))
    have h1 := hN N le_rfl
    have hnorm_eq : ∀ y : EuclideanSpace ℝ (Fin 1), dist y 0 = |y.ofLp 0| := fun y ↦ by
      rw [dist_zero_right, EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    rw [hnorm_eq, hnorm_eq, abs_of_pos (hiter_lb (N + 1)).1, abs_of_pos (hiter_lb N).1] at h1
    linarith [(hiter_lb N).1, (hiter_lb N).2]
  exact ⟨hf_cd, hf_sc, hf_min, PosDef.one, hnot_pd0, hpd_iter, hnot_qsup⟩

/-- **Quartic perturbation violating unguarded one-step contraction**:
$f(x) = \frac{1}{2} x_0^2 + \frac{1}{4} x_0^4$ on `EuclideanSpace ℝ (Fin 1)` is $C^2$ and strictly
convex with `IsMinOn f Set.univ 0`, `∇ f 0 = 0`, and `(Optimization.hessianMatrix f x).PosDef`
everywhere, yet for `R = 1` and `x₀ = ![1]` at step `k = 0`, `algIStep f R 0 x₀ = (3 / 5) • x₀`
while `Matrix.realSpectralRadius ((R + H(x₀))⁻¹ * R) = 1 / 5`, so the unguarded one-step inequality
without the Newton remainder fails in both the Euclidean norm and `Matrix.weightedNorm R`. -/
theorem exists_posDef_hessian_algIStep_gt_spectralRadius_mul :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + (1 / 4 : ℝ) * (x.ofLp 0) ^ 4
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    ContDiff ℝ 2 f ∧ StrictConvexOn ℝ Set.univ f ∧ IsMinOn f Set.univ 0 ∧ ∇ f 0 = 0 ∧
      (∀ x, (Optimization.hessianMatrix f x).PosDef) ∧ R.PosDef ∧
      Matrix.realSpectralRadius ((R + Optimization.hessianMatrix f x₀)⁻¹ * R) = 1 / 5 ∧
      algIStep f R 0 x₀ = (3 / 5 : ℝ) • x₀ ∧
      Matrix.realSpectralRadius ((R + Optimization.hessianMatrix f x₀)⁻¹ * R) ^ (0 + 1) * ‖x₀ - 0‖ <
        ‖algIStep f R 0 x₀ - 0‖ ∧
      Matrix.realSpectralRadius ((R + Optimization.hessianMatrix f x₀)⁻¹ * R) ^ (0 + 1) *
          Matrix.weightedNorm R (x₀ - 0) <
        Matrix.weightedNorm R (algIStep f R 0 x₀ - 0) := by
  dsimp only
  set f : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + (1 / 4 : ℝ) * (x.ofLp 0) ^ 4
  set R : Matrix (Fin 1) (Fin 1) ℝ := 1
  set x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hg_cd : ContDiff ℝ 2 (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 + (1 / 4 : ℝ) * s ^ 4) :=
    (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul (contDiff_id.pow 4))
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 + (1 / 4 : ℝ) * s ^ 4)
      (t + t ^ 3) t := fun t ↦ by
    convert ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).fun_add
      ((hasDerivAt_pow 4 t).const_mul (1 / 4 : ℝ)) using 1; ring
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s + s ^ 3) (1 + 3 * t ^ 2) t := fun t ↦ by
    simpa using (hasDerivAt_id t).fun_add (hasDerivAt_pow 3 t)
  obtain ⟨hf_cd, hgrad_f, hhess_f⟩ := fin1_grad_and_hessian hg_cd hd1 hd2
  have hf_sc : StrictConvexOn ℝ Set.univ f := ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ by
    set u := x.ofLp 0; set v := y.ofLp 0
    have huv : u ≠ v := fun h0 ↦
      hxy (WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i; exact h0))
    have h4 := strictConvexOn_pow_four_real.2 trivial trivial huv ha hb hab
    have hb_eq : b = 1 - a := by linarith
    have h2 : a * u ^ 2 + (1 - a) * v ^ 2 - (a * u + (1 - a) * v) ^ 2 =
        a * (1 - a) * (u - v) ^ 2 := by ring
    have h2_pos : 0 < a * (1 - a) * (u - v) ^ 2 :=
      mul_pos (mul_pos ha (by linarith)) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv))
    simp only [f, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at h4 ⊢
    rw [hb_eq] at h4 ⊢; linarith⟩
  have hf_min : IsMinOn f Set.univ 0 := fun x _ ↦ by
    have hnn : 0 ≤ (1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + (1 / 4 : ℝ) * (x.ofLp 0) ^ 4 := by positivity
    have h0 : f 0 = 0 := by simp [f]
    change f 0 ≤ (1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + (1 / 4 : ℝ) * (x.ofLp 0) ^ 4; linarith
  have hgrad0 : ∇ f 0 = 0 := by rw [hgrad_f 0]; simp
  have hpd_f : ∀ x, (Optimization.hessianMatrix f x).PosDef := fun x ↦ by
    rw [hhess_f x]
    exact PosDef.diagonal fun i ↦ by
      fin_cases i; simp only [Fin.isValue, Fin.zero_eta, cons_val_fin_one]; positivity
  have hR_pd : R.PosDef := PosDef.one
  have hG_x0 : (R + Optimization.hessianMatrix f x₀)⁻¹ * R = (1 / 5 : ℝ) • 1 := by
    have hRH : R + Optimization.hessianMatrix f x₀ = (5 : ℝ) • 1 := by
      rw [hhess_f x₀]; ext i j; fin_cases i; fin_cases j; simp [R, x₀]; norm_num
    have hRH_inv : (R + Optimization.hessianMatrix f x₀)⁻¹ = (1 / 5 : ℝ) • 1 :=
      Matrix.inv_eq_right_inv (by rw [hRH, smul_mul_smul_comm, mul_one]; norm_num)
    rw [hRH_inv, Matrix.mul_one]
  have hrho : Matrix.realSpectralRadius ((R + Optimization.hessianMatrix f x₀)⁻¹ * R) = 1 / 5 := by
    let M5 : Matrix (Fin 1) (Fin 1) ℝ := (1 / 5 : ℝ) • 1
    rw [hG_x0, ← opNorm_toEuclideanLin_eq_realSpectralRadius (isSymm_one.smul (1 / 5 : ℝ))]
    have hclm : M5.toEuclideanLin.toContinuousLinearMap =
        (1 / 5 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by ext v i; simp [M5]
    rw [hclm, norm_smul, ContinuousLinearMap.norm_id, Real.norm_of_nonneg (by positivity), mul_one]
  have hstep_x0 : algIStep f R 0 x₀ = (3 / 5 : ℝ) • x₀ := by
    have hHx0_inv : (Optimization.hessianMatrix f x₀)⁻¹ = (1 / 4 : ℝ) • 1 :=
      Matrix.inv_eq_right_inv (by
        rw [hhess_f x₀]; ext i j; fin_cases i; fin_cases j; simp [x₀]; norm_num)
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    change (x₀ - algIDir f R 0 x₀).ofLp 0 = ((3 / 5 : ℝ) • x₀).ofLp 0
    rw [WithLp.ofLp_sub, algIDir_def, hG_x0, hHx0_inv, hgrad_f x₀]
    simp [x₀, mulVec, dotProduct]; norm_num
  have hx0_norm : ‖x₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [x₀]
  have hx0_wnorm : Matrix.weightedNorm R x₀ = 1 := by
    rw [Matrix.weightedNorm_def, EuclideanSpace.inner_eq_star_dotProduct]; simp [R, x₀]
  exact ⟨hf_cd, hf_sc, hf_min, hgrad0, hpd_f, hR_pd, hrho, hstep_x0,
    by rw [hrho, hstep_x0, sub_zero, sub_zero, norm_smul, hx0_norm]; norm_num,
    by rw [hrho, hstep_x0, sub_zero, sub_zero, Matrix.weightedNorm_smul,
      hx0_wnorm]; norm_num⟩

/-- **Non-quadratic multivariable witness on `EuclideanSpace ℝ (Fin 2)`**: for
$f(x) = \frac{1}{2} (2 x_0^2 + 4 x_1^2) + \frac{1}{4} x_0^4$ and the non-diagonal
positive-definite control weight $R = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, `f` is $C^2$
and strictly convex with unique global minimizer `0`, `(Optimization.hessianMatrix f 0).PosDef`,
and there exists `δ > 0` such that every `x₀ ∈ Metric.ball 0 δ` yields positive-definite Hessians,
strict Lyapunov descent when `x₀ ≠ 0`, convergence to `0`, and Q-superlinear convergence to `0`. -/
theorem exists_fin_two_algIIter_qSuperlinear_witness :
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ quadraticObj H₀ 0 x + (1 / 4 : ℝ) * (x.ofLp 0) ^ 4
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    ContDiff ℝ 2 f ∧ StrictConvexOn ℝ Set.univ f ∧ IsMinOn f Set.univ 0 ∧ R.PosDef ∧
      (Optimization.hessianMatrix f 0).PosDef ∧
      ∃ δ > 0, ∀ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
        (x₀ ≠ 0 → ∀ k : ℕ, f (algIStep f R k x₀) < f x₀) ∧
        (∀ k : ℕ, (Optimization.hessianMatrix f (algIIter f R x₀ k)).PosDef) ∧
        Tendsto (algIIter f R x₀) atTop (𝓝 0) ∧
        Optimization.ConvergesQSuperlinearlyTo (algIIter f R x₀) 0 := by
  dsimp only
  set H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
  let c0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  set q4 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 4 : ℝ) * (c0 x) ^ 4
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ quadraticObj H₀ 0 x + q4 x
  set R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  have hH₀_pd : H₀.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hR_pd : R.PosDef := by
    have hsymm : R.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [R]
    refine PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
    have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hv (funext fun i ↦ by fin_cases i <;> simp [hboth.1, hboth.2])
    have hq : star v ⬝ᵥ (R *ᵥ v) = (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
      simp [R, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    rcases hv_ne with h0 | h1
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
    · linarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
  have hq4_cd : ContDiff ℝ 2 q4 := contDiff_const.mul (c0.contDiff.pow 4)
  have hf_cd : ContDiff ℝ 2 f := (contDiff_quadraticObj H₀ 0 (k := 2)).add hq4_cd
  have hquad_sc : StrictConvexOn ℝ Set.univ (quadraticObj H₀ 0) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := by linarith
    have hne_coord : x.ofLp 0 ≠ y.ofLp 0 ∨ x.ofLp 1 ≠ y.ofLp 1 := by
      by_contra hboth; push Not at hboth
      exact hxy (WithLp.ofLp_injective 2
        (funext fun i ↦ by fin_cases i <;> [exact hboth.1; exact hboth.2]))
    have hval : ∀ z : EuclideanSpace ℝ (Fin 2),
        quadraticObj H₀ 0 z = (z.ofLp 0) ^ 2 + 2 * (z.ofLp 1) ^ 2 := fun z ↦ by
      simp [quadraticObj_def, H₀, mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hident : a * quadraticObj H₀ 0 x + (1 - a) * quadraticObj H₀ 0 y -
        quadraticObj H₀ 0 (a • x + (1 - a) • y) =
        a * (1 - a) * ((x.ofLp 0 - y.ofLp 0) ^ 2 + 2 * (x.ofLp 1 - y.ofLp 1) ^ 2) := by
      rw [hval x, hval y, hval (a • x + (1 - a) • y)]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hsq_pos : 0 < (x.ofLp 0 - y.ofLp 0) ^ 2 + 2 * (x.ofLp 1 - y.ofLp 1) ^ 2 := by
      rcases hne_coord with h0 | h1
      · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h0), sq_nonneg (x.ofLp 1 - y.ofLp 1)]
      · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h1), sq_nonneg (x.ofLp 0 - y.ofLp 0)]
    have hpos : 0 < a * (1 - a) *
        ((x.ofLp 0 - y.ofLp 0) ^ 2 + 2 * (x.ofLp 1 - y.ofLp 1) ^ 2) :=
      mul_pos (mul_pos ha (by linarith)) hsq_pos
    simp only [smul_eq_mul, hb_eq] at hident ⊢; linarith
  have hq4_conv : ConvexOn ℝ Set.univ q4 := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have h1 := strictConvexOn_pow_four_real.convexOn.2 (x := c0 x) trivial (y := c0 y) trivial
      ha hb hab
    simp only [q4, map_add, map_smul, smul_eq_mul] at h1 ⊢; linarith⟩
  have hf_sc : StrictConvexOn ℝ Set.univ f := hquad_sc.add_convexOn hq4_conv
  have hf_min : IsMinOn f Set.univ 0 := fun x _ ↦ by
    have hq_nn : 0 ≤ quadraticObj H₀ 0 x :=
      mul_nonneg (by positivity)
        (by simpa [star_trivial] using hH₀_pd.posSemidef.dotProduct_mulVec_nonneg x.ofLp)
    have h4_nn : 0 ≤ q4 x := by dsimp only [q4]; positivity
    change quadraticObj H₀ 0 0 + q4 0 ≤ quadraticObj H₀ 0 x + q4 x
    have hq4_0 : q4 0 = 0 := by simp [q4, c0]
    rw [quadraticObj_self, hq4_0]; linarith
  have hgrad_f : ∀ x, ∇ f x =
      WithLp.toLp 2 (H₀ *ᵥ x.ofLp) + (c0 x) ^ 3 • EuclideanSpace.single 0 1 := fun x ↦ by
    have hfd_q := (hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_quadraticObj hH₀_pd.isHermitian.isSymm 0 x))
    have hd_4 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ 4) ((c0 x) ^ 3) (c0 x) := by
      convert (hasDerivAt_pow 4 (c0 x)).const_mul (1 / 4 : ℝ) using 1; ring
    have hfd_4 : HasFDerivAt q4 ((c0 x) ^ 3 • c0) x := hd_4.comp_hasFDerivAt x c0.hasFDerivAt
    have hgd : HasGradientAt f
        (WithLp.toLp 2 (H₀ *ᵥ x.ofLp) + (c0 x) ^ 3 • EuclideanSpace.single 0 1) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hfd_q.fun_add hfd_4).congr_fderiv ?_
      ext v; simp [c0, EuclideanSpace.inner_single_left]
    exact hgd.differentiableAt.hasGradientAt.unique hgd
  have hhess_0 : Optimization.hessianMatrix f 0 = H₀ := by
    have hd1 := hasFDerivAt_gradient_of_contDiffAt (hf_cd.contDiffAt (x := 0))
    have hd_lin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (H₀ *ᵥ x.ofLp))
        H₀.toEuclideanLin.toContinuousLinearMap 0 :=
      H₀.toEuclideanLin.toContinuousLinearMap.hasFDerivAt
    have hp0 : HasDerivAt (fun t : ℝ ↦ t ^ 3) 0 (c0 0) := by
      simpa [c0] using hasDerivAt_pow 3 (0 : ℝ)
    have hd_q4 : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (c0 x) ^ 3 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 :=
      ((hp0.comp_hasFDerivAt 0 c0.hasFDerivAt).smul_const _).congr_fderiv (by ext v i; simp)
    have hd2 : HasFDerivAt (∇ f) H₀.toEuclideanLin.toContinuousLinearMap 0 := by
      rw [funext hgrad_f]; simpa using hd_lin.fun_add hd_q4
    exact Matrix.toEuclideanLin.injective
      (LinearMap.toContinuousLinearMap.injective (hd1.unique hd2))
  have hpd_0 : (Optimization.hessianMatrix f 0).PosDef := hhess_0 ▸ hH₀_pd
  have hgrad_0 : ∇ f 0 = 0 := by simp [hgrad_f 0, c0]
  obtain ⟨δ₁, hδ₁, hlyap⟩ := exists_ball_algIStep_lt hf_cd hgrad_0 hpd_0 hR_pd
  obtain ⟨_, δ₂, hδ₂, hsup⟩ :=
    exists_ball_algIIter_qSuperlinear_of_strictConvexOn hf_cd hf_sc hf_min hpd_0 hR_pd
  refine ⟨hf_cd, hf_sc, hf_min, hR_pd, hpd_0, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x₀ hx₀ ↦ ?_⟩
  have hx₁ : x₀ ∈ Metric.ball 0 δ₁ := Metric.ball_subset_ball (min_le_left _ _) hx₀
  have hx₂ : x₀ ∈ Metric.ball 0 δ₂ := Metric.ball_subset_ball (min_le_right _ _) hx₀
  exact ⟨hlyap x₀ hx₁, (hsup x₀ hx₂).1, (hsup x₀ hx₂).2.1, (hsup x₀ hx₂).2.2⟩

end CounterexamplesAndWitness

end Papers.arxiv_2403_11115
