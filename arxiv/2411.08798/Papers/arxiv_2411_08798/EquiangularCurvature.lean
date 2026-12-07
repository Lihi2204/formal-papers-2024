module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berfin Şimşek, Amire Bendjeddou, Daniel
   Hsu, "Learning Gaussian Multi-Index Models with Gradient Flow: Time Complexity and
   Directional Convergence", arXiv:2411.08798 (v2), https://arxiv.org/abs/2411.08798v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2411_08798.EquiangularAverage

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Great-Circle Curvature and Spectral Identities in Equiangular Frames

Supports the Section 3 and Appendix C curvature analysis of Şimşek–Bendjeddou–Hsu
(`arXiv:2411.08798v2`):

* `hasGradientAt_dualLossTrunc`, `isSphericalFixedPoint_dualLossTrunc_avgVec`: Euclidean gradient
  of `dualLossTrunc ∘ projVec` and fixed-point property at $\bar{w}$.
* `greatCirclePath`, `greatCircleLoss`, `deriv_greatCircleLoss_zero`,
  `secondDeriv_greatCircleLoss_zero`: great-circle paths through $\bar{w}$ and their first and
  second derivatives at $\theta = 0$ (`eq:second-derivative`).
* `equiangular_sum_inner_sq_of_mem_span`, `equiangular_sum_inner_sq_bounds`,
  `sum_inner_sq_eq_zero_of_mem_orthogonal`, `equiangular_sum_inner_sq_of_orth_avg`: spectral
  quadratic-form identities and bounds for $\sum_{j=1}^k \langle v_{\mathrm{dir}}, v_j \rangle^2$
  on $\bar{w}^\perp$.
* `sphere_local_min_of_beta_gt`, `sphere_local_max_of_finrank_eq`: uniform second-order Taylor
  estimates showing that $\bar{w}$ is a strict local minimum on `Metric.sphere (0 : E) 1` when
  $\frac{P - 2}{k + P - 2} < \beta$, and a strict local maximum when $d = k \ge 2$ and
  $\beta < \frac{p^* - 2}{k + p^* - 2}$.
-/

public section

namespace Papers.arxiv_2411_08798

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace Topology

section Helpers

private lemma one_add_beta_mul_sub_pos {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ0 : 0 ≤ β) :
    0 < 1 + β * ((k : ℝ) - 1) := by
  linarith [mul_nonneg hβ0 (sub_nonneg.mpr (Nat.one_le_cast.mpr hk))]

private lemma norm_sum_equiangular_eq_sqrt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {v : Fin k → E} {β : ℝ} (hequi : IsEquiangularFrame v β) :
    ‖∑ j : Fin k, v j‖ = Real.sqrt ((k : ℝ) * (1 + β * ((k : ℝ) - 1))) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sum_equiangular_sq hequi]

end Helpers

/-! ### Euclidean Gradient and Fixed Point of `dualLossTrunc` -/

section DualLossTruncGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Explicit Euclidean gradient of `fun w' ↦ dualLossTrunc c p_star P k C (projVec v w')`. -/
theorem hasGradientAt_dualLossTrunc (c : ℕ → ℝ) (p_star P : ℕ) {k : ℕ}
    (v : Fin k → E) (C : ℝ) (w : E) :
    HasGradientAt (fun w' ↦ dualLossTrunc c p_star P k C (projVec v w'))
      (∑ j : Fin k, (-(∑ p ∈ Finset.Icc p_star P,
        c p * (p : ℝ) * ⟪v j, w⟫_ℝ ^ (p - 1))) • v j) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ p ∈ Finset.Icc p_star P, ∀ j : Fin k,
      HasFDerivAt (fun w' : E ↦ ⟪v j, w'⟫_ℝ ^ p)
        (((p : ℝ) * ⟪v j, w⟫_ℝ ^ (p - 1)) • (innerSL ℝ (v j) : E →L[ℝ] ℝ)) w := fun p _ j ↦
    (hasDerivAt_pow p ⟪v j, w⟫_ℝ).comp_hasFDerivAt w (innerSL ℝ (v j)).hasFDerivAt
  have hsum_p : ∀ p ∈ Finset.Icc p_star P,
      HasFDerivAt (fun w' : E ↦ c p * ∑ j : Fin k, ⟪v j, w'⟫_ℝ ^ p)
        (c p • ∑ j : Fin k,
          ((p : ℝ) * ⟪v j, w⟫_ℝ ^ (p - 1)) • (innerSL ℝ (v j) : E →L[ℝ] ℝ)) w := fun p hp ↦
    (HasFDerivAt.fun_sum fun j _ ↦ hterm p hp j).const_mul (c p)
  have hsub : HasFDerivAt (fun w' ↦ dualLossTrunc c p_star P k C (projVec v w'))
      (-(∑ p ∈ Finset.Icc p_star P, c p • ∑ j : Fin k,
        ((p : ℝ) * ⟪v j, w⟫_ℝ ^ (p - 1)) • (innerSL ℝ (v j) : E →L[ℝ] ℝ))) w :=
    ((hasFDerivAt_const C w).sub (HasFDerivAt.fun_sum hsum_p)).congr_fderiv (zero_sub _)
  refine hsub.congr_fderiv ?_
  ext dx
  simp only [neg_apply, sum_apply, smul_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, sum_inner, real_inner_smul_left, smul_eq_mul]
  calc -(∑ p ∈ Finset.Icc p_star P,
          c p * ∑ j : Fin k, (p : ℝ) * ⟪v j, w⟫_ℝ ^ (p - 1) * ⟪v j, dx⟫_ℝ)
      = -(∑ p ∈ Finset.Icc p_star P, ∑ j : Fin k,
          c p * (p : ℝ) * ⟪v j, w⟫_ℝ ^ (p - 1) * ⟪v j, dx⟫_ℝ) := by
        congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin k, -(∑ p ∈ Finset.Icc p_star P,
          c p * (p : ℝ) * ⟪v j, w⟫_ℝ ^ (p - 1) * ⟪v j, dx⟫_ℝ) := by
        rw [Finset.sum_comm, Finset.sum_neg_distrib]
    _ = ∑ j : Fin k, (-∑ p ∈ Finset.Icc p_star P,
          c p * (p : ℝ) * ⟪v j, w⟫_ℝ ^ (p - 1)) * ⟪v j, dx⟫_ℝ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [neg_mul, Finset.sum_mul]

/-- In any equiangular frame with $k \ge 1$, $\bar{w}$ is a spherical fixed point of
`dualLossTrunc c p_star P k C (projVec v ·)`. -/
theorem isSphericalFixedPoint_dualLossTrunc_avgVec (c : ℕ → ℝ) (p_star P : ℕ) {k : ℕ}
    (hk : 1 ≤ k) {v : Fin k → E} {β : ℝ} (hequi : IsEquiangularFrame v β) (C : ℝ) :
    IsSphericalFixedPoint (fun w' ↦ dualLossTrunc c p_star P k C (projVec v w'))
      (avgVec v) := by
  have hnorm := norm_avgVec_eq_one hk hequi
  refine ⟨hnorm, ?_⟩
  rw [(hasGradientAt_dualLossTrunc c p_star P v C (avgVec v)).gradient]
  have hinner : ∀ j : Fin k, ⟪v j, avgVec v⟫_ℝ =
      Real.sqrt ((1 + β * ((k : ℝ) - 1)) / (k : ℝ)) := fun j ↦ by
    rw [real_inner_comm, inner_avgVec_eq hequi j]
  simp_rw [hinner, ← Finset.smul_sum]
  have hnorm_pos : 0 < ‖∑ j : Fin k, v j‖ := by
    rw [norm_sum_equiangular_eq_sqrt hequi]
    exact Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hk) (one_add_beta_mul_sub_pos hk hequi.1))
  have hsum_v : ∑ j : Fin k, v j = ‖∑ j : Fin k, v j‖ • avgVec v := by
    rw [avgVec_def, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
  rw [hsum_v, smul_smul, sphereProj_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hnorm, one_pow, mul_one, sub_self]

end DualLossTruncGradient

/-! ### Great-Circle Paths and Derivatives at $\theta = 0$ -/

section GreatCircleCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Great-circle path $w(\theta) = \cos\theta\,\bar{w} + \sin\theta\,v_{\mathrm{dir}}$ passing
through $\bar{w}$ at $\theta = 0$. -/
noncomputable def greatCirclePath {k : ℕ} (v : Fin k → E) (v_dir : E) (θ : ℝ) : E :=
  Real.cos θ • avgVec v + Real.sin θ • v_dir

/-- Definitional expansion of `greatCirclePath`. -/
theorem greatCirclePath_def {k : ℕ} (v : Fin k → E) (v_dir : E) :
    greatCirclePath v v_dir = fun θ ↦ Real.cos θ • avgVec v + Real.sin θ • v_dir := by
  rfl

/-- Pointwise evaluation of `greatCirclePath`. -/
@[simp, grind =]
theorem greatCirclePath_apply {k : ℕ} (v : Fin k → E) (v_dir : E) (θ : ℝ) :
    greatCirclePath v v_dir θ = Real.cos θ • avgVec v + Real.sin θ • v_dir := by
  rfl

/-- At $\theta = 0$, `greatCirclePath` evaluates to `avgVec v`. -/
theorem greatCirclePath_zero {k : ℕ} (v : Fin k → E) (v_dir : E) :
    greatCirclePath v v_dir 0 = avgVec v := by
  simp

/-- For an equiangular frame with $k \ge 1$ and any unit vector $v_{\mathrm{dir}} \perp \bar{w}$,
`greatCirclePath v v_dir θ` lies on the unit sphere for every $\theta \in \mathbb{R}$. -/
theorem norm_greatCirclePath_eq_one {k : ℕ} (hk : 1 ≤ k) {v : Fin k → E} {β : ℝ}
    (hequi : IsEquiangularFrame v β) {v_dir : E} (hv_dir : ‖v_dir‖ = 1)
    (horth : ⟪avgVec v, v_dir⟫_ℝ = 0) (θ : ℝ) :
    ‖greatCirclePath v v_dir θ‖ = 1 := by
  have hsq : ‖greatCirclePath v v_dir θ‖ ^ 2 = 1 := by
    rw [greatCirclePath_apply, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, horth,
      norm_avgVec_eq_one hk hequi, hv_dir]
    simp only [mul_one, mul_zero, sq_abs]
    linarith [Real.cos_sq_add_sin_sq θ]
  nlinarith [norm_nonneg (greatCirclePath v v_dir θ)]

/-- Truncated polynomial correlation loss restricted to the great circle through $\bar{w}$ in
direction $v_{\mathrm{dir}}$. -/
noncomputable def greatCircleLoss (c : ℕ → ℝ) (p_star P : ℕ) {k : ℕ} (v : Fin k → E) (C : ℝ)
    (v_dir : E) (θ : ℝ) : ℝ :=
  dualLossTrunc c p_star P k C (projVec v (greatCirclePath v v_dir θ))

/-- Definitional expansion of `greatCircleLoss`. -/
theorem greatCircleLoss_def (c : ℕ → ℝ) (p_star P : ℕ) {k : ℕ} (v : Fin k → E) (C : ℝ)
    (v_dir : E) :
    greatCircleLoss c p_star P v C v_dir =
      fun θ ↦ dualLossTrunc c p_star P k C (projVec v (greatCirclePath v v_dir θ)) := by
  rfl

/-- Pointwise evaluation of `greatCircleLoss`. -/
@[simp, grind =]
theorem greatCircleLoss_apply (c : ℕ → ℝ) (p_star P : ℕ) {k : ℕ} (v : Fin k → E) (C : ℝ)
    (v_dir : E) (θ : ℝ) :
    greatCircleLoss c p_star P v C v_dir θ =
      dualLossTrunc c p_star P k C (projVec v (greatCirclePath v v_dir θ)) := by
  rfl

private noncomputable def greatCircleFirstDeriv (c : ℕ → ℝ) (p_star P : ℕ) {k : ℕ}
    (v : Fin k → E) (v_dir : E) (θ : ℝ) : ℝ :=
  -(∑ p ∈ Finset.Icc p_star P, c p * (p : ℝ) * ∑ j : Fin k,
    (Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ) ^ (p - 1) *
      (-Real.sin θ * ⟪avgVec v, v j⟫_ℝ + Real.cos θ * ⟪v_dir, v j⟫_ℝ))

private noncomputable def greatCircleSecondDeriv (c : ℕ → ℝ) (p_star P : ℕ) {k : ℕ}
    (v : Fin k → E) (v_dir : E) (θ : ℝ) : ℝ :=
  ∑ p ∈ Finset.Icc p_star P, c p * (p : ℝ) * ∑ j : Fin k,
    (-((p : ℝ) - 1) *
      (Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ) ^ (p - 2) *
      (-Real.sin θ * ⟪avgVec v, v j⟫_ℝ + Real.cos θ * ⟪v_dir, v j⟫_ℝ) ^ 2 +
      (Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ) ^ p)

private noncomputable def greatCircleThirdDeriv (c : ℕ → ℝ) (p_star P : ℕ) {k : ℕ}
    (v : Fin k → E) (v_dir : E) (θ : ℝ) : ℝ :=
  ∑ p ∈ Finset.Icc p_star P, c p * (p : ℝ) * ∑ j : Fin k,
    (let φ := Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ;
     let ψ := -Real.sin θ * ⟪avgVec v, v j⟫_ℝ + Real.cos θ * ⟪v_dir, v j⟫_ℝ;
     -((p : ℝ) - 1) * (((p - 2 : ℕ) : ℝ) * φ ^ (p - 3) * ψ ^ 3 - 2 * φ ^ (p - 1) * ψ) +
       (p : ℝ) * φ ^ (p - 1) * ψ)

private lemma hasDerivAt_linTrig (a b θ : ℝ) :
    HasDerivAt (fun s ↦ Real.cos s * a + Real.sin s * b)
      (-Real.sin θ * a + Real.cos θ * b) θ ∧
    HasDerivAt (fun s ↦ -Real.sin s * a + Real.cos s * b)
      (-(Real.cos θ * a + Real.sin θ * b)) θ :=
  ⟨(((Real.hasDerivAt_cos θ).mul_const a).add
      ((Real.hasDerivAt_sin θ).mul_const b)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl),
   ((((Real.hasDerivAt_sin θ).neg).mul_const a).add
      ((Real.hasDerivAt_cos θ).mul_const b)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)⟩

private lemma hasDerivAt_greatCircleLoss (c : ℕ → ℝ) (p_star P : ℕ) {k : ℕ}
    (v : Fin k → E) (C : ℝ) (v_dir : E) (θ : ℝ) :
    HasDerivAt (greatCircleLoss c p_star P v C v_dir)
      (greatCircleFirstDeriv c p_star P v v_dir θ) θ := by
  have hfun : greatCircleLoss c p_star P v C v_dir = fun s ↦
      C - ∑ p ∈ Finset.Icc p_star P, c p * ∑ j : Fin k,
        (Real.cos s * ⟪avgVec v, v j⟫_ℝ + Real.sin s * ⟪v_dir, v j⟫_ℝ) ^ p := by
    ext s
    rw [greatCircleLoss_apply, dualLossTrunc_apply]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ congrArg (c p * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [projVec_apply, greatCirclePath_apply, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm (avgVec v) (v j), real_inner_comm v_dir (v j)]
  rw [hfun]
  have hinner : ∀ p : ℕ, ∀ j : Fin k,
      HasDerivAt (fun s ↦ (Real.cos s * ⟪avgVec v, v j⟫_ℝ + Real.sin s * ⟪v_dir, v j⟫_ℝ) ^ p)
        ((p : ℝ) * (Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ) ^ (p - 1) *
          (-Real.sin θ * ⟪avgVec v, v j⟫_ℝ + Real.cos θ * ⟪v_dir, v j⟫_ℝ)) θ := fun p j ↦
    ((hasDerivAt_linTrig ⟪avgVec v, v j⟫_ℝ ⟪v_dir, v j⟫_ℝ θ).1.pow p).congr_deriv (by ring)
  have hsum_p : ∀ p ∈ Finset.Icc p_star P,
      HasDerivAt (fun s ↦ c p * ∑ j : Fin k,
          (Real.cos s * ⟪avgVec v, v j⟫_ℝ + Real.sin s * ⟪v_dir, v j⟫_ℝ) ^ p)
        (c p * (p : ℝ) * ∑ j : Fin k,
          (Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ) ^ (p - 1) *
            (-Real.sin θ * ⟪avgVec v, v j⟫_ℝ + Real.cos θ * ⟪v_dir, v j⟫_ℝ)) θ := fun p _ ↦ by
    refine ((HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hinner p j).const_mul
      (c p)).congr_deriv ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact ((hasDerivAt_const θ C).sub (HasDerivAt.fun_sum hsum_p)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (zero_sub _)

private lemma hasDerivAt_greatCircleFirstDeriv (c : ℕ → ℝ) (p_star P : ℕ) {k : ℕ}
    (v : Fin k → E) (v_dir : E) (θ : ℝ) :
    HasDerivAt (greatCircleFirstDeriv c p_star P v v_dir)
      (greatCircleSecondDeriv c p_star P v v_dir θ) θ := by
  have hterm : ∀ p : ℕ, ∀ j : Fin k,
      HasDerivAt
        (fun s ↦ (Real.cos s * ⟪avgVec v, v j⟫_ℝ + Real.sin s * ⟪v_dir, v j⟫_ℝ) ^ (p - 1) *
          (-Real.sin s * ⟪avgVec v, v j⟫_ℝ + Real.cos s * ⟪v_dir, v j⟫_ℝ))
        (((p - 1 : ℕ) : ℝ) *
          (Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ) ^ (p - 2) *
          (-Real.sin θ * ⟪avgVec v, v j⟫_ℝ + Real.cos θ * ⟪v_dir, v j⟫_ℝ) ^ 2 -
          (Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ) ^ (p - 1) *
          (Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ)) θ := by
    intro p j
    obtain ⟨hφ, hφ'⟩ := hasDerivAt_linTrig ⟪avgVec v, v j⟫_ℝ ⟪v_dir, v j⟫_ℝ θ
    refine (((hφ.pow (p - 1)).mul hφ').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    have hsub : p - 1 - 1 = p - 2 := rfl
    simp only [Pi.pow_apply, hsub]; ring
  have hsum_p : ∀ p ∈ Finset.Icc p_star P,
      HasDerivAt
        (fun s ↦ c p * (p : ℝ) * ∑ j : Fin k,
          (Real.cos s * ⟪avgVec v, v j⟫_ℝ + Real.sin s * ⟪v_dir, v j⟫_ℝ) ^ (p - 1) *
            (-Real.sin s * ⟪avgVec v, v j⟫_ℝ + Real.cos s * ⟪v_dir, v j⟫_ℝ))
        (-(c p * (p : ℝ) * ∑ j : Fin k,
          (-((p : ℝ) - 1) *
            (Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ) ^ (p - 2) *
            (-Real.sin θ * ⟪avgVec v, v j⟫_ℝ + Real.cos θ * ⟪v_dir, v j⟫_ℝ) ^ 2 +
            (Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ) ^ p))) θ := by
    intro p _
    refine ((HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm p j).const_mul
      (c p * (p : ℝ))).congr_deriv ?_
    rcases Nat.eq_zero_or_pos p with rfl | hp_pos
    · simp
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp_pos, Nat.cast_one]
      have hpow : (Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ) ^ (p - 1) *
          (Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ) =
          (Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ) ^ p := by
        have hsub : p - 1 + 1 = p := by omega
        conv_rhs => rw [← hsub, pow_succ]
      rw [hcast, hpow]; ring
  refine (HasDerivAt.fun_sum hsum_p).neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  dsimp only [greatCircleSecondDeriv]
  rw [Finset.sum_neg_distrib, neg_neg]

private lemma hasDerivAt_greatCircleSecondDeriv (c : ℕ → ℝ) {p_star P : ℕ} (hp2 : 2 ≤ p_star)
    {k : ℕ} (v : Fin k → E) (v_dir : E) (θ : ℝ) :
    HasDerivAt (greatCircleSecondDeriv c p_star P v v_dir)
      (greatCircleThirdDeriv c p_star P v v_dir θ) θ := by
  have hterm : ∀ p ∈ Finset.Icc p_star P, ∀ j : Fin k,
      HasDerivAt (fun s ↦
        -((p : ℝ) - 1) *
          (Real.cos s * ⟪avgVec v, v j⟫_ℝ + Real.sin s * ⟪v_dir, v j⟫_ℝ) ^ (p - 2) *
          (-Real.sin s * ⟪avgVec v, v j⟫_ℝ + Real.cos s * ⟪v_dir, v j⟫_ℝ) ^ 2 +
          (Real.cos s * ⟪avgVec v, v j⟫_ℝ + Real.sin s * ⟪v_dir, v j⟫_ℝ) ^ p)
        (let φ := Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ;
         let ψ := -Real.sin θ * ⟪avgVec v, v j⟫_ℝ + Real.cos θ * ⟪v_dir, v j⟫_ℝ;
         -((p : ℝ) - 1) * (((p - 2 : ℕ) : ℝ) * φ ^ (p - 3) * ψ ^ 3 - 2 * φ ^ (p - 1) * ψ) +
           (p : ℝ) * φ ^ (p - 1) * ψ) θ := by
    intro p hp_mem j
    have hp_ge2 : 2 ≤ p := hp2.trans (Finset.mem_Icc.mp hp_mem).1
    set φ : ℝ := Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ
    set ψ : ℝ := -Real.sin θ * ⟪avgVec v, v j⟫_ℝ + Real.cos θ * ⟪v_dir, v j⟫_ℝ
    obtain ⟨hφ, hψ⟩ := hasDerivAt_linTrig ⟪avgVec v, v j⟫_ℝ ⟪v_dir, v j⟫_ℝ θ
    have hprod := (((hφ.pow (p - 2)).mul (hψ.pow 2)).const_mul (-((p : ℝ) - 1))).add (hφ.pow p)
    refine (hprod.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by
        simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring)).congr_deriv ?_
    have hsub1 : p - 2 - 1 = p - 3 := rfl
    have hsub2 : p - 2 + 1 = p - 1 := by omega
    have hpow : φ ^ (p - 2) * φ = φ ^ (p - 1) := by
      conv_rhs => rw [← hsub2, pow_succ]
    have h21 : (2 : ℕ) - 1 = 1 := rfl
    change -((p : ℝ) - 1) * (((p - 2 : ℕ) : ℝ) * φ ^ (p - 2 - 1) * ψ * ψ ^ 2 +
        φ ^ (p - 2) * (2 * ψ ^ (2 - 1) * -φ)) + (p : ℝ) * φ ^ (p - 1) * ψ =
      -((p : ℝ) - 1) * (((p - 2 : ℕ) : ℝ) * φ ^ (p - 3) * ψ ^ 3 - 2 * φ ^ (p - 1) * ψ) +
        (p : ℝ) * φ ^ (p - 1) * ψ
    rw [hsub1, h21, pow_one]
    calc -((p : ℝ) - 1) *
          (((p - 2 : ℕ) : ℝ) * φ ^ (p - 3) * ψ * ψ ^ 2 + φ ^ (p - 2) * (2 * ψ * -φ)) +
          (p : ℝ) * φ ^ (p - 1) * ψ
        = -((p : ℝ) - 1) *
            (((p - 2 : ℕ) : ℝ) * φ ^ (p - 3) * ψ ^ 3 - 2 * (φ ^ (p - 2) * φ) * ψ) +
            (p : ℝ) * φ ^ (p - 1) * ψ := by ring
      _ = -((p : ℝ) - 1) *
            (((p - 2 : ℕ) : ℝ) * φ ^ (p - 3) * ψ ^ 3 - 2 * φ ^ (p - 1) * ψ) +
            (p : ℝ) * φ ^ (p - 1) * ψ := by rw [hpow]
  have hsum_p : ∀ p ∈ Finset.Icc p_star P,
      HasDerivAt (fun s ↦ c p * (p : ℝ) * ∑ j : Fin k,
        (-((p : ℝ) - 1) *
          (Real.cos s * ⟪avgVec v, v j⟫_ℝ + Real.sin s * ⟪v_dir, v j⟫_ℝ) ^ (p - 2) *
          (-Real.sin s * ⟪avgVec v, v j⟫_ℝ + Real.cos s * ⟪v_dir, v j⟫_ℝ) ^ 2 +
          (Real.cos s * ⟪avgVec v, v j⟫_ℝ + Real.sin s * ⟪v_dir, v j⟫_ℝ) ^ p))
        (c p * (p : ℝ) * ∑ j : Fin k,
          (let φ := Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ;
           let ψ := -Real.sin θ * ⟪avgVec v, v j⟫_ℝ + Real.cos θ * ⟪v_dir, v j⟫_ℝ;
           -((p : ℝ) - 1) *
             (((p - 2 : ℕ) : ℝ) * φ ^ (p - 3) * ψ ^ 3 - 2 * φ ^ (p - 1) * ψ) +
             (p : ℝ) * φ ^ (p - 1) * ψ)) θ := fun p hp_mem ↦
    (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm p hp_mem j).const_mul _
  exact (HasDerivAt.fun_sum hsum_p).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma norm_greatCircleThirdDeriv_le (c : ℕ → ℝ) {p_star P : ℕ} (hp2 : 2 ≤ p_star)
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → E} {β : ℝ} (hequi : IsEquiangularFrame v β)
    {v_dir : E} (hv_dir : ‖v_dir‖ = 1) (horth : ⟪avgVec v, v_dir⟫_ℝ = 0) (θ : ℝ) :
    ‖greatCircleThirdDeriv c p_star P v v_dir θ‖ ≤
      ∑ p ∈ Finset.Icc p_star P, |c p| * (k : ℝ) * (p : ℝ) ^ 3 := by
  have hnorm_orth : ‖-Real.sin θ • avgVec v + Real.cos θ • v_dir‖ = 1 := by
    have hsq : ‖-Real.sin θ • avgVec v + Real.cos θ • v_dir‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
        real_inner_smul_left, real_inner_smul_right, horth, norm_avgVec_eq_one hk hequi, hv_dir]
      simp only [mul_one, mul_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [norm_nonneg (-Real.sin θ • avgVec v + Real.cos θ • v_dir)]
  have hφ_le : ∀ j : Fin k,
      |Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ| ≤ 1 := fun j ↦ by
    have heq : Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ =
        ⟪greatCirclePath v v_dir θ, v j⟫_ℝ := by
      rw [greatCirclePath_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [heq]
    exact (abs_real_inner_le_norm _ _).trans
      (by rw [norm_greatCirclePath_eq_one hk hequi hv_dir horth θ, hequi.2.2.1 j, mul_one])
  have hψ_le : ∀ j : Fin k,
      |-Real.sin θ * ⟪avgVec v, v j⟫_ℝ + Real.cos θ * ⟪v_dir, v j⟫_ℝ| ≤ 1 := fun j ↦ by
    have heq : -Real.sin θ * ⟪avgVec v, v j⟫_ℝ + Real.cos θ * ⟪v_dir, v j⟫_ℝ =
        ⟪-Real.sin θ • avgVec v + Real.cos θ • v_dir, v j⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [heq]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hnorm_orth, hequi.2.2.1 j, mul_one])
  have hterm_le : ∀ p ∈ Finset.Icc p_star P, ∀ j : Fin k,
      |(let φ := Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ;
        let ψ := -Real.sin θ * ⟪avgVec v, v j⟫_ℝ + Real.cos θ * ⟪v_dir, v j⟫_ℝ;
        -((p : ℝ) - 1) * (((p - 2 : ℕ) : ℝ) * φ ^ (p - 3) * ψ ^ 3 - 2 * φ ^ (p - 1) * ψ) +
          (p : ℝ) * φ ^ (p - 1) * ψ)| ≤ (p : ℝ) ^ 2 := by
    intro p hp_mem j
    have hp_ge2 : 2 ≤ p := hp2.trans (Finset.mem_Icc.mp hp_mem).1
    have hp_cast : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub hp_ge2, Nat.cast_ofNat]
    have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
    set φ := Real.cos θ * ⟪avgVec v, v j⟫_ℝ + Real.sin θ * ⟪v_dir, v j⟫_ℝ
    set ψ := -Real.sin θ * ⟪avgVec v, v j⟫_ℝ + Real.cos θ * ⟪v_dir, v j⟫_ℝ
    have hφ_pow : ∀ m : ℕ, |φ| ^ m ≤ 1 := fun m ↦ pow_le_one₀ (abs_nonneg φ) (hφ_le j)
    have hψ_pow : ∀ m : ℕ, |ψ| ^ m ≤ 1 := fun m ↦ pow_le_one₀ (abs_nonneg ψ) (hψ_le j)
    have h1 : |((p : ℝ) - 1) * (((p - 2 : ℕ) : ℝ) * φ ^ (p - 3) * ψ ^ 3 -
          2 * φ ^ (p - 1) * ψ)| ≤ ((p : ℝ) - 1) * (p : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      refine (abs_sub _ _).trans ?_
      have ha : |((p - 2 : ℕ) : ℝ) * φ ^ (p - 3) * ψ ^ 3| ≤ (p : ℝ) - 2 := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, hp_cast, abs_of_nonneg (by linarith)]
        calc ((p : ℝ) - 2) * |φ| ^ (p - 3) * |ψ| ^ 3
            ≤ ((p : ℝ) - 2) * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (hφ_pow _)
              (by linarith)) (hψ_pow 3) (pow_nonneg (abs_nonneg _) _) (by linarith)
          _ = (p : ℝ) - 2 := by ring
      have hb : |2 * φ ^ (p - 1) * ψ| ≤ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_pow]
        calc 2 * |φ| ^ (p - 1) * |ψ|
            ≤ 2 * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (hφ_pow _) (by norm_num))
              (hψ_le j) (abs_nonneg _) (by norm_num)
          _ = 2 := by ring
      linarith
    have h2 : |(p : ℝ) * φ ^ (p - 1) * ψ| ≤ (p : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_pow]
      calc (p : ℝ) * |φ| ^ (p - 1) * |ψ|
          ≤ (p : ℝ) * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (hφ_pow _) (by linarith))
            (hψ_le j) (abs_nonneg _) (by linarith)
        _ = (p : ℝ) := by ring
    dsimp only
    have hadd := abs_add_le
      (-(((p : ℝ) - 1) * (((p - 2 : ℕ) : ℝ) * φ ^ (p - 3) * ψ ^ 3 - 2 * φ ^ (p - 1) * ψ)))
      ((p : ℝ) * φ ^ (p - 1) * ψ)
    rw [abs_neg, ← neg_mul] at hadd
    exact (hadd.trans (add_le_add h1 h2)).trans_eq (by ring)
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp_mem ↦ ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ))]
  calc |c p| * (p : ℝ) * |∑ j : Fin k, _|
      ≤ |c p| * (p : ℝ) * ∑ j : Fin k, (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm_le p hp_mem j))
        (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg p))
    _ = |c p| * (k : ℝ) * (p : ℝ) ^ 3 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- For an equiangular frame and any direction $v_{\mathrm{dir}} \perp \bar{w}$, the first
derivative $\left.\frac{d}{d\theta} L_\beta(\theta)\right|_{\theta=0}$ vanishes. -/
theorem deriv_greatCircleLoss_zero (c : ℕ → ℝ) (p_star P : ℕ) {k : ℕ} {v : Fin k → E} {β : ℝ}
    (hequi : IsEquiangularFrame v β) (C : ℝ) {v_dir : E} (horth : ⟪avgVec v, v_dir⟫_ℝ = 0) :
    deriv (greatCircleLoss c p_star P v C v_dir) 0 = 0 := by
  rw [(hasDerivAt_greatCircleLoss c p_star P v C v_dir 0).deriv]
  dsimp only [greatCircleFirstDeriv]
  simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, zero_add, neg_zero]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hnorm_pos : 0 < ‖∑ j : Fin k, v j‖ := by
    rw [norm_sum_equiangular_eq_sqrt hequi]
    exact Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hk) (one_add_beta_mul_sub_pos hk hequi.1))
  have hsum_orth : ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ = 0 := by
    rw [← inner_sum, show ∑ j : Fin k, v j = ‖∑ j : Fin k, v j‖ • avgVec v by
      rw [avgVec_def, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul],
      real_inner_smul_right, real_inner_comm, horth, mul_zero]
  simp_rw [inner_avgVec_eq hequi]
  rw [neg_eq_zero]
  exact Finset.sum_eq_zero fun p _ ↦ by rw [← Finset.mul_sum, hsum_orth, mul_zero, mul_zero]

/-- Explicit second derivative of the great-circle loss at $\theta = 0$:
$\left.\frac{d^2}{d\theta^2} L_\beta(\theta)\right|_{\theta=0} =
\sum_{p=p^*}^P c_p p \sum_{j=1}^k \left(-(p - 1)(\bar{w}^T v_j)^{p-2} (v_{\mathrm{dir}}^T v_j)^2 +
(\bar{w}^T v_j)^p\right)$. -/
theorem secondDeriv_greatCircleLoss_zero (c : ℕ → ℝ) (p_star P : ℕ) {k : ℕ}
    (v : Fin k → E) (C : ℝ) (v_dir : E) :
    deriv (deriv (greatCircleLoss c p_star P v C v_dir)) 0 =
      ∑ p ∈ Finset.Icc p_star P, c p * (p : ℝ) * ∑ j : Fin k,
        (-((p : ℝ) - 1) * ⟪avgVec v, v j⟫_ℝ ^ (p - 2) * ⟪v_dir, v j⟫_ℝ ^ 2 +
          ⟪avgVec v, v j⟫_ℝ ^ p) := by
  rw [funext fun s ↦ (hasDerivAt_greatCircleLoss c p_star P v C v_dir s).deriv,
    (hasDerivAt_greatCircleFirstDeriv c p_star P v v_dir 0).deriv]
  simp [greatCircleSecondDeriv]

private lemma second_order_strict_local_min {f f' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ θ : ℝ, HasDerivAt f (f' θ) θ) (hf'0 : f' 0 = 0)
    (hf'' : HasDerivAt f' L 0) (hL : 0 < L) :
    (∀ᶠ θ in 𝓝[≠] (0 : ℝ), f 0 < f θ) ∧ IsLocalMin f 0 := by
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hf''
  simp only [zero_add, hf'0, sub_zero, smul_eq_mul] at hslope
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ * f' t := hslope.eventually (Ioi_mem_nhds hL)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  have hstrict : ∀ θ : ℝ, dist θ 0 < δ → θ ≠ 0 → f 0 < f θ := by
    intro θ hdist hne
    rw [Real.dist_eq, sub_zero] at hdist
    rcases lt_trichotomy θ 0 with hneg | rfl | hpos
    · have hcont : ContinuousOn f (Set.Icc θ 0) := fun t _ ↦ (hf t).continuousAt.continuousWithinAt
      have hanti : StrictAntiOn f (Set.Icc θ 0) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc θ 0) hcont fun t ht ↦ ?_
        rw [interior_Icc] at ht; rw [(hf t).deriv]
        have ht_dist : dist t 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_neg ht.2]
          rw [abs_of_neg hneg] at hdist; linarith [ht.1, ht.2]
        have hprod := hδ ht_dist ht.2.ne
        by_contra hge
        linarith [mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero.mpr ht.2).le (not_lt.mp hge)]
      exact hanti ⟨le_rfl, hneg.le⟩ ⟨hneg.le, le_rfl⟩ hneg
    · exact absurd rfl hne
    · have hcont : ContinuousOn f (Set.Icc 0 θ) := fun t _ ↦ (hf t).continuousAt.continuousWithinAt
      have hmono : StrictMonoOn f (Set.Icc 0 θ) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 θ) hcont fun t ht ↦ ?_
        rw [interior_Icc] at ht; rw [(hf t).deriv]
        have ht_dist : dist t 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
          rw [abs_of_pos hpos] at hdist; linarith [ht.1, ht.2]
        exact pos_of_mul_pos_right (hδ ht_dist ht.1.ne') (inv_pos.mpr ht.1).le
      exact hmono ⟨le_rfl, hpos.le⟩ ⟨hpos.le, le_rfl⟩ hpos
  have hev_strict : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), f 0 < f θ := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    exact ⟨δ, hδ_pos, fun {θ} hdist hne ↦ hstrict θ hdist hne⟩
  refine ⟨hev_strict, Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun θ hθ ↦ ?_⟩
  by_cases h0 : θ = 0
  · subst h0; exact le_rfl
  · exact (hstrict θ hθ h0).le

/-- Positive second derivative at $\theta = 0$ on a great circle yields a 1D strict local
minimum. -/
theorem greatCircle_local_min_of_d2_pos {c : ℕ → ℝ} {p_star P k : ℕ} {v : Fin k → E}
    {β : ℝ} (hequi : IsEquiangularFrame v β) (C : ℝ) {v_dir : E}
    (horth : ⟪avgVec v, v_dir⟫_ℝ = 0)
    (hd2_pos : 0 < deriv (deriv (greatCircleLoss c p_star P v C v_dir)) 0) :
    (∀ᶠ θ in 𝓝[≠] (0 : ℝ),
      greatCircleLoss c p_star P v C v_dir 0 < greatCircleLoss c p_star P v C v_dir θ) ∧
    IsLocalMin (greatCircleLoss c p_star P v C v_dir) 0 := by
  have hf'0 : greatCircleFirstDeriv c p_star P v v_dir 0 = 0 := by
    rw [← (hasDerivAt_greatCircleLoss c p_star P v C v_dir 0).deriv]
    exact deriv_greatCircleLoss_zero c p_star P hequi C horth
  have hd2_eq : deriv (deriv (greatCircleLoss c p_star P v C v_dir)) 0 =
      deriv (greatCircleFirstDeriv c p_star P v v_dir) 0 := by
    congr 1; ext s; exact (hasDerivAt_greatCircleLoss c p_star P v C v_dir s).deriv
  have hd_val := (hasDerivAt_greatCircleFirstDeriv c p_star P v v_dir 0).deriv
  exact second_order_strict_local_min (hasDerivAt_greatCircleLoss c p_star P v C v_dir) hf'0
    (hasDerivAt_greatCircleFirstDeriv c p_star P v v_dir 0) (by linarith)

/-- Negative second derivative at $\theta = 0$ on a great circle yields a 1D strict local
maximum. -/
theorem greatCircle_local_max_of_d2_neg {c : ℕ → ℝ} {p_star P k : ℕ} {v : Fin k → E}
    {β : ℝ} (hequi : IsEquiangularFrame v β) (C : ℝ) {v_dir : E}
    (horth : ⟪avgVec v, v_dir⟫_ℝ = 0)
    (hd2_neg : deriv (deriv (greatCircleLoss c p_star P v C v_dir)) 0 < 0) :
    ∀ᶠ θ in 𝓝[≠] (0 : ℝ),
      greatCircleLoss c p_star P v C v_dir θ < greatCircleLoss c p_star P v C v_dir 0 := by
  have hf'0 : greatCircleFirstDeriv c p_star P v v_dir 0 = 0 := by
    rw [← (hasDerivAt_greatCircleLoss c p_star P v C v_dir 0).deriv]
    exact deriv_greatCircleLoss_zero c p_star P hequi C horth
  have hd2_eq : deriv (deriv (greatCircleLoss c p_star P v C v_dir)) 0 =
      deriv (greatCircleFirstDeriv c p_star P v v_dir) 0 := by
    congr 1; ext s; exact (hasDerivAt_greatCircleLoss c p_star P v C v_dir s).deriv
  have hd_val := (hasDerivAt_greatCircleFirstDeriv c p_star P v v_dir 0).deriv
  have hmin := second_order_strict_local_min
    (f := fun θ ↦ -greatCircleLoss c p_star P v C v_dir θ)
    (f' := fun θ ↦ -greatCircleFirstDeriv c p_star P v v_dir θ)
    (fun θ ↦ (hasDerivAt_greatCircleLoss c p_star P v C v_dir θ).neg) (by simp [hf'0])
    (hasDerivAt_greatCircleFirstDeriv c p_star P v v_dir 0).neg (by linarith)
  exact hmin.1.mono fun θ hθ ↦ neg_lt_neg_iff.mp hθ

/-- Factored per-mode curvature expression in an equiangular frame for $p \ge 2$. -/
theorem mode_curvature_eq {k p : ℕ} (hk : 1 ≤ k) (hp2 : 2 ≤ p) {v : Fin k → E} {β : ℝ}
    (hequi : IsEquiangularFrame v β) (v_dir : E) :
    (∑ j : Fin k, (-((p : ℝ) - 1) * ⟪avgVec v, v j⟫_ℝ ^ (p - 2) * ⟪v_dir, v j⟫_ℝ ^ 2 +
        ⟪avgVec v, v j⟫_ℝ ^ p)) =
      (Real.sqrt ((1 + β * ((k : ℝ) - 1)) / (k : ℝ))) ^ (p - 2) *
        ((1 + β * ((k : ℝ) - 1)) - ((p : ℝ) - 1) * ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2) := by
  set α : ℝ := Real.sqrt ((1 + β * ((k : ℝ) - 1)) / (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hα_sq : α ^ 2 = (1 + β * ((k : ℝ) - 1)) / (k : ℝ) :=
    Real.sq_sqrt (div_pos (one_add_beta_mul_sub_pos hk hequi.1) hk_pos).le
  have hα_pow : α ^ p = α ^ (p - 2) * α ^ 2 := by
    have hsub : p - 2 + 2 = p := by omega
    conv_lhs => rw [← hsub, pow_add]
  simp_rw [inner_avgVec_eq hequi]
  change (∑ j : Fin k, (-((p : ℝ) - 1) * α ^ (p - 2) * ⟪v_dir, v j⟫_ℝ ^ 2 + α ^ p)) = _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hα_pow, hα_sq]
  field_simp [hk_pos.ne']; ring

/-- Positive second derivative at $\theta = 0$ whenever $(P - 1) \sum_j \langle v_{\mathrm{dir}},
v_j \rangle^2 < 1 + \beta(k - 1)$. -/
theorem secondDeriv_pos_of_sum_sq_lt {c : ℕ → ℝ} {p_star P k : ℕ} (hk : 1 ≤ k)
    (hp2 : 2 ≤ p_star) (hpP : p_star ≤ P) (hc_pstar : 0 < c p_star)
    (hc_nn : ∀ p ∈ Finset.Icc p_star P, 0 ≤ c p) (C : ℝ) {v : Fin k → E} {β : ℝ}
    (hequi : IsEquiangularFrame v β) {v_dir : E}
    (hlt : ((P : ℝ) - 1) * ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2 < 1 + β * ((k : ℝ) - 1)) :
    0 < deriv (deriv (greatCircleLoss c p_star P v C v_dir)) 0 := by
  have hα_pos : 0 < Real.sqrt ((1 + β * ((k : ℝ) - 1)) / (k : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos (one_add_beta_mul_sub_pos hk hequi.1) (Nat.cast_pos.mpr hk))
  have hsq_nn : 0 ≤ ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [secondDeriv_greatCircleLoss_zero]
  refine Finset.sum_pos' (fun p hp_mem ↦ ?_) ⟨p_star, Finset.mem_Icc.mpr ⟨le_rfl, hpP⟩, ?_⟩
  · have hp_le_P : (p : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp_mem).2
    have hp_ge_2 : 2 ≤ p := hp2.trans (Finset.mem_Icc.mp hp_mem).1
    rw [mode_curvature_eq hk hp_ge_2 hequi v_dir]
    have hle : ((p : ℝ) - 1) * ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2 ≤
        ((P : ℝ) - 1) * ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hsq_nn
    exact mul_nonneg (mul_nonneg (hc_nn p hp_mem) (Nat.cast_nonneg p))
      (mul_nonneg (pow_nonneg hα_pos.le _) (by linarith))
  · rw [mode_curvature_eq hk hp2 hequi v_dir]
    have hp_le_P : (p_star : ℝ) ≤ (P : ℝ) := by exact_mod_cast hpP
    have hp_ge_2r : (2 : ℝ) ≤ (p_star : ℝ) := by exact_mod_cast hp2
    have hle : ((p_star : ℝ) - 1) * ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2 ≤
        ((P : ℝ) - 1) * ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hsq_nn
    exact mul_pos (mul_pos hc_pstar (by linarith)) (mul_pos (pow_pos hα_pos _) (by linarith))

end GreatCircleCurvature

/-! ### Spectral Quadratic-Form Identity and Uniform Spherical Local Minimality -/

section SpectralIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma equiangular_sum_inner_sq_of_mem_span_aux {k : ℕ} {v : Fin k → E} {β : ℝ}
    (hequi : IsEquiangularFrame v β) {x : E}
    (hmem : x ∈ Submodule.span ℝ (Set.range v)) (horth : ⟪avgVec v, x⟫_ℝ = 0) :
    ∑ j : Fin k, ⟪x, v j⟫_ℝ ^ 2 = (1 - β) * ‖x‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Set.range_eq_empty v, Submodule.span_empty] at hmem; subst hmem; simp
  obtain ⟨a, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hmem
  have hα_pos : 0 < Real.sqrt ((1 + β * ((k : ℝ) - 1)) / (k : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos (one_add_beta_mul_sub_pos hk hequi.1) (Nat.cast_pos.mpr hk))
  have ha_sum : ∑ j : Fin k, a j = 0 := by
    have hsum_eq : ⟪avgVec v, ∑ j : Fin k, a j • v j⟫_ℝ =
        Real.sqrt ((1 + β * ((k : ℝ) - 1)) / (k : ℝ)) * ∑ j : Fin k, a j := by
      rw [inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_smul_right, inner_avgVec_eq hequi j, mul_comm]
    rw [hsum_eq] at horth
    exact (mul_eq_zero.mp horth).resolve_left hα_pos.ne'
  have hAa := equiangular_gram_mulVec_orth hequi ha_sum
  have hinner_i : ∀ i : Fin k, ⟪∑ j : Fin k, a j • v j, v i⟫_ℝ = (1 - β) * a i := fun i ↦ by
    have hi := congrFun hAa i
    simp only [Matrix.mulVec, dotProduct, Matrix.gram_apply, Pi.smul_apply, smul_eq_mul] at hi
    rw [sum_inner, ← hi]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_smul_left, real_inner_comm (v i) (v j), mul_comm]
  have hnorm_sq : ‖∑ j : Fin k, a j • v j‖ ^ 2 = (1 - β) * ∑ i : Fin k, a i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [inner_sum]
    simp_rw [real_inner_smul_right, hinner_i]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hinner_i, mul_pow, ← Finset.mul_sum, hnorm_sq]; ring

/-- For an equiangular frame and any unit vector $v_{\mathrm{dir}} \in \mathrm{span}(v)$ with
$v_{\mathrm{dir}} \perp \bar{w}$,
$\sum_{j=1}^k \langle v_{\mathrm{dir}}, v_j \rangle^2 = 1 - \beta$. -/
theorem equiangular_sum_inner_sq_of_mem_span {k : ℕ} {v : Fin k → E} {β : ℝ}
    (hequi : IsEquiangularFrame v β) {v_dir : E} (hv_dir : ‖v_dir‖ = 1)
    (horth : ⟪avgVec v, v_dir⟫_ℝ = 0) (hmem : v_dir ∈ Submodule.span ℝ (Set.range v)) :
    ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2 = 1 - β := by
  rw [equiangular_sum_inner_sq_of_mem_span_aux hequi hmem horth, hv_dir, one_pow, mul_one]

/-- For an equiangular frame and any unit vector $v_{\mathrm{dir}} \perp \bar{w}$,
$0 \le \sum_{j=1}^k \langle v_{\mathrm{dir}}, v_j \rangle^2 \le 1 - \beta$. -/
theorem equiangular_sum_inner_sq_bounds {k : ℕ} {v : Fin k → E} {β : ℝ}
    (hequi : IsEquiangularFrame v β) {v_dir : E} (hv_dir : ‖v_dir‖ = 1)
    (horth : ⟪avgVec v, v_dir⟫_ℝ = 0) :
    0 ≤ ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2 ∧ ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2 ≤ 1 - β := by
  refine ⟨Finset.sum_nonneg fun j _ ↦ sq_nonneg _, ?_⟩
  rcases eq_or_lt_of_le hequi.2.1 with rfl | hβ1
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    let i₀ : Fin k := ⟨0, hk_pos⟩
    have hv_eq : ∀ j : Fin k, v j = v i₀ := fun j ↦ by
      by_cases hji : j = i₀
      · subst hji; rfl
      · have hsq : ‖v j - v i₀‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hequi.2.2.1 j, hequi.2.2.1 i₀, hequi.2.2.2 j i₀ hji]; ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have havg_eq : avgVec v = v i₀ := by
      rw [avgVec_def]
      have hsum_v : ∑ j : Fin k, v j = (k : ℝ) • v i₀ := by
        simp_rw [hv_eq]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ k (v i₀)]
      rw [hsum_v, norm_smul, Real.norm_eq_abs, abs_of_pos (Nat.cast_pos.mpr hk_pos),
        hequi.2.2.1 i₀, mul_one, smul_smul, inv_mul_cancel₀ (Nat.cast_pos.mpr hk_pos).ne',
        one_smul]
    rw [havg_eq] at horth
    have hv_orth : ∀ j : Fin k, ⟪v_dir, v j⟫_ℝ = 0 := fun j ↦ by
      rw [hv_eq j, real_inner_comm, horth]
    simp [hv_orth]
  · have hdet := equiangular_gram_isUnit_det hequi hβ1
    let A := Matrix.gram ℝ v
    let a := A⁻¹ *ᵥ projVec v v_dir
    let x : E := ∑ j : Fin k, a j • v j
    let y : E := v_dir - x
    have hAa : A *ᵥ a = projVec v v_dir := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
    have hx_inner : ∀ j : Fin k, ⟪x, v j⟫_ℝ = ⟪v_dir, v j⟫_ℝ := fun j ↦ by
      have hj := congrFun hAa j
      simp only [Matrix.mulVec, dotProduct, A, Matrix.gram_apply, projVec_apply] at hj
      rw [sum_inner, real_inner_comm (v j) v_dir, ← hj]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [real_inner_smul_left, real_inner_comm (v j) (v i), mul_comm]
    have hy_orth_v : ∀ j : Fin k, ⟪v j, y⟫_ℝ = 0 := fun j ↦ by
      rw [inner_sub_right, real_inner_comm x (v j), hx_inner j, real_inner_comm v_dir (v j),
        sub_self]
    have hy_orth_avg : ⟪avgVec v, y⟫_ℝ = 0 := by
      rw [avgVec_def, real_inner_smul_left, sum_inner]; simp [hy_orth_v]
    have hx_orth_avg : ⟪avgVec v, x⟫_ℝ = 0 := by
      rw [show x = v_dir - y by simp [y], inner_sub_right, horth, hy_orth_avg, sub_self]
    have hx_mem : x ∈ Submodule.span ℝ (Set.range v) :=
      Submodule.mem_span_range_iff_exists_fun ℝ |>.mpr ⟨a, rfl⟩
    have hxy_orth : ⟪x, y⟫_ℝ = 0 := by
      simp only [x, sum_inner, real_inner_smul_left, hy_orth_v, mul_zero, Finset.sum_const_zero]
    have hx_norm_le : ‖x‖ ^ 2 ≤ 1 := by
      have hpyth : ‖v_dir‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
        rw [show v_dir = x + y by simp [y], norm_add_sq_real, hxy_orth]; ring
      rw [hv_dir, one_pow] at hpyth
      nlinarith [sq_nonneg ‖y‖]
    simp_rw [← hx_inner]
    rw [equiangular_sum_inner_sq_of_mem_span_aux hequi hx_mem hx_orth_avg]
    nlinarith [sub_pos.mpr hβ1]

/-- Any vector orthogonal to $\mathrm{span}(v_1, \dots, v_k)$ is orthogonal to $\bar{w}$ and
has $\sum_{j=1}^k \langle v_{\mathrm{dir}}, v_j \rangle^2 = 0$. -/
theorem sum_inner_sq_eq_zero_of_mem_orthogonal {k : ℕ} (v : Fin k → E) {v_dir : E}
    (horth_span : v_dir ∈ (Submodule.span ℝ (Set.range v))ᗮ) :
    ⟪avgVec v, v_dir⟫_ℝ = 0 ∧ ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2 = 0 := by
  have hj_zero : ∀ j : Fin k, ⟪v j, v_dir⟫_ℝ = 0 := fun j ↦
    (Submodule.span ℝ (Set.range v)).inner_right_of_mem_orthogonal
      (Submodule.subset_span ⟨j, rfl⟩) horth_span
  refine ⟨?_, Finset.sum_eq_zero fun j _ ↦ by rw [real_inner_comm, hj_zero j, sq, mul_zero]⟩
  rw [avgVec_def, real_inner_smul_left, sum_inner]; simp [hj_zero]

/-- Combined spectral identity for unit directions orthogonal to $\bar{w}$: exact value
$1 - \beta$ on $\mathrm{span}(v)$, $[0, 1 - \beta]$ bounds in general, and $0$ on
$\mathrm{span}(v)^\perp$. -/
theorem equiangular_sum_inner_sq_of_orth_avg {k : ℕ} {v : Fin k → E} {β : ℝ}
    (hequi : IsEquiangularFrame v β) :
    (∀ v_dir : E, ‖v_dir‖ = 1 → ⟪avgVec v, v_dir⟫_ℝ = 0 →
      v_dir ∈ Submodule.span ℝ (Set.range v) → ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2 = 1 - β) ∧
    (∀ v_dir : E, ‖v_dir‖ = 1 → ⟪avgVec v, v_dir⟫_ℝ = 0 →
      0 ≤ ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2 ∧ ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2 ≤ 1 - β) ∧
    (∀ v_dir : E, v_dir ∈ (Submodule.span ℝ (Set.range v))ᗮ →
      ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2 = 0) :=
  ⟨fun _ hv ho hm ↦ equiangular_sum_inner_sq_of_mem_span hequi hv ho hm,
   fun _ hv ho ↦ equiangular_sum_inner_sq_bounds hequi hv ho,
   fun _ ho ↦ (sum_inner_sq_eq_zero_of_mem_orthogonal v ho).2⟩

/-- Uniform second-order sphere neighborhood local minimum: for $\frac{P - 2}{k + P - 2} < \beta$
($k \ge 1$), $\bar{w}$ is a strict local minimum of `dualLossTrunc ∘ projVec` on
`Metric.sphere (0 : E) 1`. -/
theorem sphere_local_min_of_beta_gt {c : ℕ → ℝ} {p_star P k : ℕ} (hk : 1 ≤ k)
    (hp2 : 2 ≤ p_star) (hpP : p_star ≤ P) (hc_pstar : 0 < c p_star)
    (hc_nn : ∀ p ∈ Finset.Icc p_star P, 0 ≤ c p) (C : ℝ) {v : Fin k → E} {β : ℝ}
    (hequi : IsEquiangularFrame v β) (hβ_gt : ((P : ℝ) - 2) / ((k : ℝ) + (P : ℝ) - 2) < β) :
    IsLocalMin (fun w : Metric.sphere (0 : E) 1 ↦
      dualLossTrunc c p_star P k C (projVec v (w : E)))
      ⟨avgVec v, mem_sphere_zero_iff_norm.mpr (norm_avgVec_eq_one hk hequi)⟩ ∧
    (∃ δ > 0, ∀ w : E, ‖w‖ = 1 → ‖w - avgVec v‖ < δ → w ≠ avgVec v →
      dualLossTrunc c p_star P k C (projVec v (avgVec v)) <
        dualLossTrunc c p_star P k C (projVec v w)) := by
  have havg_norm := norm_avgVec_eq_one hk hequi
  have hP_ge2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (hp2.trans hpP)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hP_den : 0 < (k : ℝ) + (P : ℝ) - 2 := by linarith
  have hβP : ((P : ℝ) - 1) * (1 - β) < 1 + β * ((k : ℝ) - 1) := by
    have hmul := (div_lt_iff₀ hP_den).mp hβ_gt; nlinarith
  let α : ℝ := Real.sqrt ((1 + β * ((k : ℝ) - 1)) / (k : ℝ))
  have hα_pos : 0 < α :=
    Real.sqrt_pos.mpr (div_pos (one_add_beta_mul_sub_pos hk hequi.1) (Nat.cast_pos.mpr hk))
  let c_low : ℝ :=
    c p_star * (p_star : ℝ) * α ^ (p_star - 2) *
      ((1 + β * ((k : ℝ) - 1)) - ((P : ℝ) - 1) * (1 - β))
  have hc_low_pos : 0 < c_low :=
    mul_pos (mul_pos (mul_pos hc_pstar (by exact_mod_cast (by omega : 0 < p_star)))
      (pow_pos hα_pos _)) (by linarith)
  let M_d3 : ℝ := ∑ p ∈ Finset.Icc p_star P, |c p| * (k : ℝ) * (p : ℝ) ^ 3
  have hM_nn : 0 ≤ M_d3 := Finset.sum_nonneg fun p _ ↦ by positivity
  let θ₀ : ℝ := min (c_low / (2 * (M_d3 + 1))) (Real.pi / 2)
  have hθ0_pos : 0 < θ₀ := lt_min (div_pos hc_low_pos (by linarith)) Real.pi_div_two_pos
  have hθ0_le_pi2 : θ₀ ≤ Real.pi / 2 := min_le_right _ _
  have hθ0_lt_pi : θ₀ < Real.pi := hθ0_le_pi2.trans_lt (by linarith [Real.pi_pos])
  have hcos_lt_one : Real.cos θ₀ < 1 := by
    simpa only [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0_pos.le, hθ0_lt_pi.le⟩ hθ0_pos
  let δ : ℝ := Real.sqrt (2 * (1 - Real.cos θ₀))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  have hstrict : ∀ w : E, ‖w‖ = 1 → ‖w - avgVec v‖ < δ → w ≠ avgVec v →
      dualLossTrunc c p_star P k C (projVec v (avgVec v)) <
        dualLossTrunc c p_star P k C (projVec v w) := by
    intro w hw_norm hw_dist hw_ne
    set t : ℝ := ⟪avgVec v, w⟫_ℝ
    have hsub_sq : ‖w - avgVec v‖ ^ 2 = 2 * (1 - t) := by
      rw [norm_sub_sq_real, hw_norm, havg_norm,
        show ⟪w, avgVec v⟫_ℝ = t from (real_inner_comm w (avgVec v)).symm]; ring
    have hsub_pos : 0 < ‖w - avgVec v‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne))
    have ht_lt1 : t < 1 := by linarith
    have hsub_lt : ‖w - avgVec v‖ ^ 2 < δ ^ 2 :=
      pow_lt_pow_left₀ hw_dist (norm_nonneg _) (by norm_num)
    rw [hsub_sq, Real.sq_sqrt (by linarith)] at hsub_lt
    have hcos_lt_t : Real.cos θ₀ < t := by linarith
    have hcos_nn : 0 ≤ Real.cos θ₀ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ0_le_pi2⟩
    have ht_pos : 0 < t := hcos_nn.trans_lt hcos_lt_t
    set θ : ℝ := Real.arccos t
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr ht_lt1
    have hθ_lt_pi2 : θ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr ht_pos
    have hθ_lt_pi : θ < Real.pi := hθ_lt_pi2.trans (by linarith [Real.pi_pos])
    have hcos_θ : Real.cos θ = t := Real.cos_arccos (by linarith) ht_lt1.le
    have hθ_lt_θ0 : θ < θ₀ := by
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
      · have hcl := Real.strictAntiOn_cos ⟨hθ0_pos.le, hθ0_lt_pi.le⟩ ⟨hθ_pos.le, hθ_lt_pi.le⟩ hlt
        linarith [hcos_θ, hcos_lt_t]
      · rw [heq, hcos_θ] at hcos_lt_t; exact lt_irrefl t hcos_lt_t
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
    let v_dir : E := (Real.sin θ)⁻¹ • (w - t • avgVec v)
    have horth : ⟪avgVec v, v_dir⟫_ℝ = 0 := by
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, havg_norm]
      simp [t]
    have hv_dir : ‖v_dir‖ = 1 := by
      have hsq : ‖w - t • avgVec v‖ ^ 2 = Real.sin θ ^ 2 := by
        rw [norm_sub_sq_real, hw_norm, norm_smul, Real.norm_eq_abs, havg_norm,
          real_inner_smul_right,
          show ⟪w, avgVec v⟫_ℝ = t from (real_inner_comm w (avgVec v)).symm,
          mul_one, sq_abs]
        have hsc := Real.sin_sq_add_cos_sq θ
        rw [hcos_θ] at hsc; change 1 ^ 2 - 2 * (t * t) + t ^ 2 = Real.sin θ ^ 2; linarith
      have hwn : ‖w - t • avgVec v‖ = Real.sin θ := by
        nlinarith [norm_nonneg (w - t • avgVec v), hsin_pos]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsin_pos), hwn,
        inv_mul_cancel₀ hsin_pos.ne']
    have hpath : greatCirclePath v v_dir θ = w := by
      rw [greatCirclePath_apply, hcos_θ, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul]
      abel
    have hd2_zero : c_low ≤ greatCircleSecondDeriv c p_star P v v_dir 0 := by
      have hsq_le := equiangular_sum_inner_sq_bounds hequi hv_dir horth
      have hd2_eq : greatCircleSecondDeriv c p_star P v v_dir 0 =
          ∑ p ∈ Finset.Icc p_star P, c p * (p : ℝ) *
            (α ^ (p - 2) * ((1 + β * ((k : ℝ) - 1)) -
              ((p : ℝ) - 1) * ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2)) := by
        refine Finset.sum_congr rfl fun p hp_mem ↦ congrArg (c p * (p : ℝ) * ·) ?_
        simpa [Real.cos_zero, Real.sin_zero, α] using
          mode_curvature_eq hk (hp2.trans (Finset.mem_Icc.mp hp_mem).1) hequi v_dir
      rw [hd2_eq]
      have hterm_nn : ∀ p ∈ Finset.Icc p_star P, 0 ≤ c p * (p : ℝ) *
          (α ^ (p - 2) * ((1 + β * ((k : ℝ) - 1)) -
            ((p : ℝ) - 1) * ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2)) := fun p hp_mem ↦ by
        have hpP_r : (p : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp_mem).2
        have hmul_le : ((p : ℝ) - 1) * ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2 ≤ ((P : ℝ) - 1) * (1 - β) :=
          mul_le_mul (by linarith) hsq_le.2 hsq_le.1 (by linarith)
        exact mul_nonneg (mul_nonneg (hc_nn p hp_mem) (Nat.cast_nonneg p))
          (mul_nonneg (pow_nonneg hα_pos.le _) (by linarith))
      have hsingle := Finset.single_le_sum (fun p hp ↦ hterm_nn p hp)
        (Finset.mem_Icc.mpr ⟨le_rfl, hpP⟩)
      have hpP_r : (p_star : ℝ) ≤ (P : ℝ) := by exact_mod_cast hpP
      have hmul_le : ((p_star : ℝ) - 1) * ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2 ≤
          ((P : ℝ) - 1) * (1 - β) := mul_le_mul (by linarith) hsq_le.2 hsq_le.1 (by linarith)
      have hlow_le : c_low ≤ c p_star * (p_star : ℝ) *
          (α ^ (p_star - 2) * ((1 + β * ((k : ℝ) - 1)) -
            ((p_star : ℝ) - 1) * ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2)) := by
        dsimp only [c_low]; rw [mul_assoc (c p_star * (p_star : ℝ))]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
          (pow_nonneg hα_pos.le _)) (mul_nonneg hc_pstar.le (Nat.cast_nonneg _))
      exact hlow_le.trans hsingle
    have hd2_pos_on : ∀ s ∈ Set.Icc (0 : ℝ) θ,
        c_low / 2 ≤ greatCircleSecondDeriv c p_star P v v_dir s := by
      intro s hs
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := greatCircleSecondDeriv c p_star P v v_dir) (s := Set.Icc (0 : ℝ) θ) (C := M_d3)
        (fun y _ ↦ (hasDerivAt_greatCircleSecondDeriv c hp2 v v_dir y).differentiableAt)
        (fun y _ ↦ by
          rw [(hasDerivAt_greatCircleSecondDeriv c hp2 v v_dir y).deriv]
          exact norm_greatCircleThirdDeriv_le c hp2 hk hequi hv_dir horth y)
        (convex_Icc 0 θ) ⟨le_rfl, hθ_pos.le⟩ hs
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hmvt
      have hM1 : (0 : ℝ) < M_d3 + 1 := by linarith
      have hMs : M_d3 * s ≤ c_low / 2 := calc
        M_d3 * s ≤ M_d3 * θ₀ := mul_le_mul_of_nonneg_left (hs.2.trans hθ_lt_θ0.le) hM_nn
        _ ≤ M_d3 * (c_low / (2 * (M_d3 + 1))) := mul_le_mul_of_nonneg_left (min_le_left _ _) hM_nn
        _ = (M_d3 / (M_d3 + 1)) * (c_low / 2) := by field_simp
        _ ≤ 1 * (c_low / 2) := mul_le_mul_of_nonneg_right
            ((div_le_one hM1).mpr (by linarith)) (by linarith)
        _ = c_low / 2 := one_mul _
      linarith [(abs_le.mp hmvt).1]
    have hmono1 : StrictMonoOn (greatCircleFirstDeriv c p_star P v v_dir) (Set.Icc 0 θ) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 θ)
        (fun s _ ↦
          (hasDerivAt_greatCircleFirstDeriv c p_star P v v_dir s).continuousAt.continuousWithinAt)
        fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hasDerivAt_greatCircleFirstDeriv c p_star P v v_dir s).deriv]
          linarith [hd2_pos_on s ⟨hs.1.le, hs.2.le⟩]
    have hf'0 : greatCircleFirstDeriv c p_star P v v_dir 0 = 0 := by
      rw [← (hasDerivAt_greatCircleLoss c p_star P v C v_dir 0).deriv]
      exact deriv_greatCircleLoss_zero c p_star P hequi C horth
    have hmono0 : StrictMonoOn (greatCircleLoss c p_star P v C v_dir) (Set.Icc 0 θ) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 θ)
        (fun s _ ↦
          (hasDerivAt_greatCircleLoss c p_star P v C v_dir s).continuousAt.continuousWithinAt)
        fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hasDerivAt_greatCircleLoss c p_star P v C v_dir s).deriv, ← hf'0]
          exact hmono1 ⟨le_rfl, hθ_pos.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1
    simpa only [greatCircleLoss_apply, greatCirclePath_zero, hpath] using
      hmono0 ⟨le_rfl, hθ_pos.le⟩ ⟨hθ_pos.le, le_rfl⟩ hθ_pos
  have hsph_nhds : Metric.ball
      (⟨avgVec v, mem_sphere_zero_iff_norm.mpr havg_norm⟩ : Metric.sphere (0 : E) 1) δ ∈
      𝓝 (⟨avgVec v, mem_sphere_zero_iff_norm.mpr havg_norm⟩ : Metric.sphere (0 : E) 1) :=
    Metric.ball_mem_nhds _ hδ_pos
  refine ⟨Filter.eventually_of_mem hsph_nhds fun w hw ↦ ?_, δ, hδ_pos, hstrict⟩
  by_cases hweq : (w : E) = avgVec v
  · simp only [hweq, le_rfl]
  · have hdist : ‖(w : E) - avgVec v‖ < δ :=
      (dist_eq_norm (w : E) (avgVec v)) ▸ Metric.mem_ball.mp hw
    exact (hstrict (w : E) (mem_sphere_zero_iff_norm.mp w.2) hdist hweq).le

/-- **Uniform strict local maximum on `Metric.sphere (0 : E) 1` when $d = k$ (`thm:saddle-min-app`,
`aistats.tex` lines 1129–1130)**: if $\mathrm{finrank}\;\mathbb{R}\;E = k$ ($k \ge 2$) and
$\beta < \frac{p^* - 2}{k + p^* - 2}$, then $\mathrm{span}(v) = E$, so every unit tangent
direction at $\bar{w}$ has curvature uniformly bounded above by $-c_{\mathrm{high}} < 0$,
making $\bar{w}$ a strict local maximum (`IsLocalMax`) on `Metric.sphere (0 : E) 1`. -/
theorem sphere_local_max_of_finrank_eq [FiniteDimensional ℝ E] {c : ℕ → ℝ} {p_star P k : ℕ}
    (hk : 2 ≤ k) (hdim : Module.finrank ℝ E = k) (hp2 : 2 ≤ p_star) (hpP : p_star ≤ P)
    (hc_pstar : 0 < c p_star) (hc_nn : ∀ p ∈ Finset.Icc p_star P, 0 ≤ c p) (C : ℝ)
    {v : Fin k → E} {β : ℝ} (hequi : IsEquiangularFrame v β)
    (hβ_lt : β < ((p_star : ℝ) - 2) / ((k : ℝ) + (p_star : ℝ) - 2)) :
    IsLocalMax (fun w : Metric.sphere (0 : E) 1 ↦
      dualLossTrunc c p_star P k C (projVec v (w : E)))
      ⟨avgVec v, mem_sphere_zero_iff_norm.mpr (norm_avgVec_eq_one (by omega) hequi)⟩ ∧
    (∃ δ > 0, ∀ w : E, ‖w‖ = 1 → ‖w - avgVec v‖ < δ → w ≠ avgVec v →
      dualLossTrunc c p_star P k C (projVec v w) <
        dualLossTrunc c p_star P k C (projVec v (avgVec v))) := by
  have hk1 : 1 ≤ k := by omega
  have havg_norm := norm_avgVec_eq_one hk1 hequi
  have hp_ge2 : (2 : ℝ) ≤ (p_star : ℝ) := by exact_mod_cast hp2
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp_den : 0 < (k : ℝ) + (p_star : ℝ) - 2 := by linarith
  have hβ1 : β < 1 := hβ_lt.trans ((div_lt_one hp_den).mpr (by linarith))
  have hβ_pstar : 1 + β * ((k : ℝ) - 1) < ((p_star : ℝ) - 1) * (1 - β) := by
    have hmul := (lt_div_iff₀ hp_den).mp hβ_lt; nlinarith
  have hlin : LinearIndependent ℝ v :=
    Matrix.linearIndependent_of_posDef_gram (equiangular_gram_posDef hequi hβ1)
  have hspan_top : Submodule.span ℝ (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hlin, Fintype.card_fin, hdim])
  let α : ℝ := Real.sqrt ((1 + β * ((k : ℝ) - 1)) / (k : ℝ))
  have hα_pos : 0 < α :=
    Real.sqrt_pos.mpr (div_pos (one_add_beta_mul_sub_pos hk1 hequi.1) (Nat.cast_pos.mpr hk1))
  let c_high : ℝ :=
    c p_star * (p_star : ℝ) * α ^ (p_star - 2) *
      (((p_star : ℝ) - 1) * (1 - β) - (1 + β * ((k : ℝ) - 1)))
  have hc_high_pos : 0 < c_high :=
    mul_pos (mul_pos (mul_pos hc_pstar (by exact_mod_cast (by omega : 0 < p_star)))
      (pow_pos hα_pos _)) (by linarith)
  let M_d3 : ℝ := ∑ p ∈ Finset.Icc p_star P, |c p| * (k : ℝ) * (p : ℝ) ^ 3
  have hM_nn : 0 ≤ M_d3 := Finset.sum_nonneg fun p _ ↦ by positivity
  let θ₀ : ℝ := min (c_high / (2 * (M_d3 + 1))) (Real.pi / 2)
  have hθ0_pos : 0 < θ₀ := lt_min (div_pos hc_high_pos (by linarith)) Real.pi_div_two_pos
  have hθ0_le_pi2 : θ₀ ≤ Real.pi / 2 := min_le_right _ _
  have hθ0_lt_pi : θ₀ < Real.pi := hθ0_le_pi2.trans_lt (by linarith [Real.pi_pos])
  have hcos_lt_one : Real.cos θ₀ < 1 := by
    simpa only [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0_pos.le, hθ0_lt_pi.le⟩ hθ0_pos
  let δ : ℝ := Real.sqrt (2 * (1 - Real.cos θ₀))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  have hstrict : ∀ w : E, ‖w‖ = 1 → ‖w - avgVec v‖ < δ → w ≠ avgVec v →
      dualLossTrunc c p_star P k C (projVec v w) <
        dualLossTrunc c p_star P k C (projVec v (avgVec v)) := by
    intro w hw_norm hw_dist hw_ne
    set t : ℝ := ⟪avgVec v, w⟫_ℝ
    have hsub_sq : ‖w - avgVec v‖ ^ 2 = 2 * (1 - t) := by
      rw [norm_sub_sq_real, hw_norm, havg_norm,
        show ⟪w, avgVec v⟫_ℝ = t from (real_inner_comm w (avgVec v)).symm]; ring
    have hsub_pos : 0 < ‖w - avgVec v‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne))
    have ht_lt1 : t < 1 := by linarith
    have hsub_lt : ‖w - avgVec v‖ ^ 2 < δ ^ 2 :=
      pow_lt_pow_left₀ hw_dist (norm_nonneg _) (by norm_num)
    rw [hsub_sq, Real.sq_sqrt (by linarith)] at hsub_lt
    have hcos_lt_t : Real.cos θ₀ < t := by linarith
    have hcos_nn : 0 ≤ Real.cos θ₀ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ0_le_pi2⟩
    have ht_pos : 0 < t := hcos_nn.trans_lt hcos_lt_t
    set θ : ℝ := Real.arccos t
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr ht_lt1
    have hθ_lt_pi2 : θ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr ht_pos
    have hθ_lt_pi : θ < Real.pi := hθ_lt_pi2.trans (by linarith [Real.pi_pos])
    have hcos_θ : Real.cos θ = t := Real.cos_arccos (by linarith) ht_lt1.le
    have hθ_lt_θ0 : θ < θ₀ := by
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
      · have hcl := Real.strictAntiOn_cos ⟨hθ0_pos.le, hθ0_lt_pi.le⟩ ⟨hθ_pos.le, hθ_lt_pi.le⟩ hlt
        linarith [hcos_θ, hcos_lt_t]
      · rw [heq, hcos_θ] at hcos_lt_t; exact lt_irrefl t hcos_lt_t
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
    let v_dir : E := (Real.sin θ)⁻¹ • (w - t • avgVec v)
    have horth : ⟪avgVec v, v_dir⟫_ℝ = 0 := by
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, havg_norm]
      simp [t]
    have hv_dir : ‖v_dir‖ = 1 := by
      have hsq : ‖w - t • avgVec v‖ ^ 2 = Real.sin θ ^ 2 := by
        rw [norm_sub_sq_real, hw_norm, norm_smul, Real.norm_eq_abs, havg_norm,
          real_inner_smul_right,
          show ⟪w, avgVec v⟫_ℝ = t from (real_inner_comm w (avgVec v)).symm,
          mul_one, sq_abs]
        have hsc := Real.sin_sq_add_cos_sq θ
        rw [hcos_θ] at hsc; change 1 ^ 2 - 2 * (t * t) + t ^ 2 = Real.sin θ ^ 2; linarith
      have hwn : ‖w - t • avgVec v‖ = Real.sin θ := by
        nlinarith [norm_nonneg (w - t • avgVec v), hsin_pos]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsin_pos), hwn,
        inv_mul_cancel₀ hsin_pos.ne']
    have hpath : greatCirclePath v v_dir θ = w := by
      rw [greatCirclePath_apply, hcos_θ, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul]
      abel
    have hsq_eq : ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2 = 1 - β :=
      equiangular_sum_inner_sq_of_mem_span hequi hv_dir horth (hspan_top ▸ Submodule.mem_top)
    have hd2_zero : greatCircleSecondDeriv c p_star P v v_dir 0 ≤ -c_high := by
      have hd2_eq : greatCircleSecondDeriv c p_star P v v_dir 0 =
          ∑ p ∈ Finset.Icc p_star P, c p * (p : ℝ) *
            (α ^ (p - 2) * ((1 + β * ((k : ℝ) - 1)) - ((p : ℝ) - 1) * (1 - β))) := by
        refine Finset.sum_congr rfl fun p hp_mem ↦ congrArg (c p * (p : ℝ) * ·) ?_
        simpa [Real.cos_zero, Real.sin_zero, α, hsq_eq] using
          mode_curvature_eq hk1 (hp2.trans (Finset.mem_Icc.mp hp_mem).1) hequi v_dir
      rw [hd2_eq]
      have hterm_np : ∀ p ∈ Finset.Icc p_star P, c p * (p : ℝ) *
          (α ^ (p - 2) * ((1 + β * ((k : ℝ) - 1)) - ((p : ℝ) - 1) * (1 - β))) ≤ 0 := by
        intro p hp_mem
        have hp_ge_pstar : (p_star : ℝ) ≤ (p : ℝ) :=
          by exact_mod_cast (Finset.mem_Icc.mp hp_mem).1
        have hle : ((p_star : ℝ) - 1) * (1 - β) ≤ ((p : ℝ) - 1) * (1 - β) :=
          mul_le_mul_of_nonneg_right (by linarith) (sub_pos.mpr hβ1).le
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (hc_nn p hp_mem) (Nat.cast_nonneg p))
          (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hα_pos.le _) (by linarith))
      have hsingle : ∑ p ∈ Finset.Icc p_star P, c p * (p : ℝ) *
          (α ^ (p - 2) * ((1 + β * ((k : ℝ) - 1)) - ((p : ℝ) - 1) * (1 - β))) ≤
          c p_star * (p_star : ℝ) *
          (α ^ (p_star - 2) * ((1 + β * ((k : ℝ) - 1)) - ((p_star : ℝ) - 1) * (1 - β))) := by
        have hneg := Finset.single_le_sum
          (f := fun p ↦ -(c p * (p : ℝ) *
            (α ^ (p - 2) * ((1 + β * ((k : ℝ) - 1)) - ((p : ℝ) - 1) * (1 - β)))))
          (fun p hp ↦ neg_nonneg.mpr (hterm_np p hp)) (Finset.mem_Icc.mpr ⟨le_rfl, hpP⟩)
        rw [Finset.sum_neg_distrib] at hneg
        linarith
      have hhigh_eq : c p_star * (p_star : ℝ) *
          (α ^ (p_star - 2) * ((1 + β * ((k : ℝ) - 1)) - ((p_star : ℝ) - 1) * (1 - β))) =
          -c_high := by dsimp only [c_high]; ring
      exact hsingle.trans_eq hhigh_eq
    have hd2_neg_on : ∀ s ∈ Set.Icc (0 : ℝ) θ,
        greatCircleSecondDeriv c p_star P v v_dir s ≤ -(c_high / 2) := by
      intro s hs
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := greatCircleSecondDeriv c p_star P v v_dir) (s := Set.Icc (0 : ℝ) θ) (C := M_d3)
        (fun y _ ↦ (hasDerivAt_greatCircleSecondDeriv c hp2 v v_dir y).differentiableAt)
        (fun y _ ↦ by
          rw [(hasDerivAt_greatCircleSecondDeriv c hp2 v v_dir y).deriv]
          exact norm_greatCircleThirdDeriv_le c hp2 hk1 hequi hv_dir horth y)
        (convex_Icc 0 θ) ⟨le_rfl, hθ_pos.le⟩ hs
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hmvt
      have hM1 : (0 : ℝ) < M_d3 + 1 := by linarith
      have hMs : M_d3 * s ≤ c_high / 2 := calc
        M_d3 * s ≤ M_d3 * θ₀ := mul_le_mul_of_nonneg_left (hs.2.trans hθ_lt_θ0.le) hM_nn
        _ ≤ M_d3 * (c_high / (2 * (M_d3 + 1))) := mul_le_mul_of_nonneg_left (min_le_left _ _) hM_nn
        _ = (M_d3 / (M_d3 + 1)) * (c_high / 2) := by field_simp
        _ ≤ 1 * (c_high / 2) := mul_le_mul_of_nonneg_right
            ((div_le_one hM1).mpr (by linarith)) (by linarith)
        _ = c_high / 2 := one_mul _
      linarith [(abs_le.mp hmvt).2]
    have hanti1 : StrictAntiOn (greatCircleFirstDeriv c p_star P v v_dir) (Set.Icc 0 θ) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 θ)
        (fun s _ ↦
          (hasDerivAt_greatCircleFirstDeriv c p_star P v v_dir s).continuousAt.continuousWithinAt)
        fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hasDerivAt_greatCircleFirstDeriv c p_star P v v_dir s).deriv]
          linarith [hd2_neg_on s ⟨hs.1.le, hs.2.le⟩]
    have hf'0 : greatCircleFirstDeriv c p_star P v v_dir 0 = 0 := by
      rw [← (hasDerivAt_greatCircleLoss c p_star P v C v_dir 0).deriv]
      exact deriv_greatCircleLoss_zero c p_star P hequi C horth
    have hanti0 : StrictAntiOn (greatCircleLoss c p_star P v C v_dir) (Set.Icc 0 θ) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 θ)
        (fun s _ ↦
          (hasDerivAt_greatCircleLoss c p_star P v C v_dir s).continuousAt.continuousWithinAt)
        fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hasDerivAt_greatCircleLoss c p_star P v C v_dir s).deriv, ← hf'0]
          exact hanti1 ⟨le_rfl, hθ_pos.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1
    simpa only [greatCircleLoss_apply, greatCirclePath_zero, hpath] using
      hanti0 ⟨le_rfl, hθ_pos.le⟩ ⟨hθ_pos.le, le_rfl⟩ hθ_pos
  have hsph_nhds : Metric.ball
      (⟨avgVec v, mem_sphere_zero_iff_norm.mpr havg_norm⟩ : Metric.sphere (0 : E) 1) δ ∈
      𝓝 (⟨avgVec v, mem_sphere_zero_iff_norm.mpr havg_norm⟩ : Metric.sphere (0 : E) 1) :=
    Metric.ball_mem_nhds _ hδ_pos
  refine ⟨Filter.eventually_of_mem hsph_nhds fun w hw ↦ ?_, δ, hδ_pos, hstrict⟩
  by_cases hweq : (w : E) = avgVec v
  · simp only [hweq, le_rfl]
  · have hdist : ‖(w : E) - avgVec v‖ < δ :=
      (dist_eq_norm (w : E) (avgVec v)) ▸ Metric.mem_ball.mp hw
    exact (hstrict (w : E) (mem_sphere_zero_iff_norm.mp w.2) hdist hweq).le

end SpectralIdentity

end Papers.arxiv_2411_08798
