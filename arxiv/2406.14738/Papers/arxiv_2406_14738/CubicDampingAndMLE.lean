module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Albrecht, Sebastian Reich, "Parameter
   estimation for partially observed second-order diffusion processes", arXiv:2406.14738 (v2),
   https://arxiv.org/abs/2406.14738. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.Moments
public import Papers.arxiv_2406_14738.Defs

/-!
# Cubic-Damping Benchmark and Modified Maximum-Likelihood Estimator

This module formalizes the nonlinear cubic-damping benchmark and the modified maximum-likelihood
characterization for partially observed second-order diffusion processes under standard Lean
axioms, following Jan Albrecht and Sebastian Reich, *Parameter estimation for partially observed
second-order diffusion processes* (`arXiv:2406.14738v2`).

## Main declarations

* `Papers.arxiv_2406_14738.cubicDampingDrift_add_basis`,
  `Papers.arxiv_2406_14738.integrable_cubicDamping_fisher_of_integrable`,
  `Papers.arxiv_2406_14738.posDef_fisherInfoMatrix_cubicDamping_of_nondegenerate`,
  `Papers.arxiv_2406_14738.cubicDamping_ergodicLeastSquares_unique_minimizer_of_nondegenerate`,
  `Papers.arxiv_2406_14738.cubicDampingGeneratorQuad`,
  `Papers.arxiv_2406_14738.integrable_cubicDampingGeneratorQuad_of_pow_six`,
  `Papers.arxiv_2406_14738.cubicDamping_stationary_nondegenerate`,
  `Papers.arxiv_2406_14738.posDef_fisherInfoMatrix_cubicDamping_of_stationary`,
  `Papers.arxiv_2406_14738.cubicDamping_ergodicLeastSquares_unique_minimizer_of_stationary`,
  `Papers.arxiv_2406_14738.embedDiag1D`,
  `Papers.arxiv_2406_14738.cubicDampingTestMeasure`,
  `Papers.arxiv_2406_14738.integrable_cubicDamping_fisher`,
  `Papers.arxiv_2406_14738.posDef_fisherInfoMatrix_cubicDamping`,
  `Papers.arxiv_2406_14738.cubicDamping_ergodicLeastSquares_unique_minimizer`,
  `Papers.arxiv_2406_14738.cubicDamping_stationary_witness`:
  drift specialization, general non-degenerate and stationary-measure Fisher positivity and unique
  ergodic least-squares minimization, and concrete diagonal Gaussian witness for the cubic-damping
  benchmark.
* `Papers.arxiv_2406_14738.negLogLikGram`, `Papers.arxiv_2406_14738.negLogLikCross`,
  `Papers.arxiv_2406_14738.hasDerivAt_modifiedNegLogLik_theta_line`,
  `Papers.arxiv_2406_14738.modifiedNegLogLik_sub_of_normalEq`,
  `Papers.arxiv_2406_14738.modifiedNegLogLik_theta_unique_minimizer`,
  `Papers.arxiv_2406_14738.modifiedNegLogLik_eq_sum_leastSquares`:
  empirical Gram/cross-moment structure, directional derivative, completing-the-square identity,
  unique global minimization in $\theta$, and exact empirical least-squares equivalence for the
  modified negative log-likelihood.
* `Papers.arxiv_2406_14738.negLogLikSigmaCoeff`,
  `Papers.arxiv_2406_14738.hasDerivAt_modifiedNegLogLik_sigma`,
  `Papers.arxiv_2406_14738.modifiedNegLogLik_zero_sigma_unique_minimizer`:
  $\sigma$-derivative of the modified negative log-likelihood and identification of the unique
  $\theta = 0$ minimizer with the shifted quadratic-variation diffusion estimator.

## Source correspondence

* `draft_v1.tex`, Section 5 (lines 340–369): Eq. (38) cubic-damping
  second-order SDE benchmark and Fisher information positivity.
* `draft_v1.tex`, Section 6 (lines 373–392): Eq. (39) modified
  negative log-likelihood $\mathcal{L}(\theta, \sigma)$, remark
  on line 389 relating Eqs. (39a)–(39b) to the ergodic least-squares functional Eq. (3), and Eq.
  (39c) yielding the diffusion estimator Eq. (33).
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators Real InnerProductSpace

namespace Papers.arxiv_2406_14738

section CubicDamping

private lemma toEuclideanLin_apply_ofLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (Matrix.toEuclideanLin A v).ofLp i = ∑ j : Fin n, A i j * v.ofLp j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Drift specialization $f(x, u) + F(x, u)\theta = -x + u - \theta u^3$ for the nonlinear
cubic-damping second-order SDE. -/
theorem cubicDampingDrift_add_basis (x u θ : EuclideanSpace ℝ (Fin 1)) :
    cubicDampingDrift x u + Matrix.toEuclideanLin (cubicDampingBasis x u) θ =
      !₂[-x 0 + u 0 - θ 0 * u 0 ^ 3] := by
  ext i
  fin_cases i
  simp only [PiLp.add_apply, cubicDampingDrift_apply]
  have hlin : (Matrix.toEuclideanLin (cubicDampingBasis x u) θ).ofLp 0 = -(u 0 ^ 3) * θ 0 := by
    rw [toEuclideanLin_apply_ofLp, Fin.sum_univ_one, cubicDampingBasis_apply]
  change -x 0 + u 0 + (Matrix.toEuclideanLin (cubicDampingBasis x u) θ).ofLp 0 =
    -x 0 + u 0 - θ 0 * u 0 ^ 3
  rw [hlin]
  ring

/-- Diagonal embedding of $\mathbb{R}$ into $\mathbb{R}^1 \times \mathbb{R}^1$ used to construct
`cubicDampingTestMeasure`. -/
def embedDiag1D (u : ℝ) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  ((!₂[u] : EuclideanSpace ℝ (Fin 1)), (!₂[u] : EuclideanSpace ℝ (Fin 1)))

/-- Definitional characterization of `embedDiag1D`. -/
theorem embedDiag1D_def (u : ℝ) :
    embedDiag1D u =
      ((!₂[u] : EuclideanSpace ℝ (Fin 1)), (!₂[u] : EuclideanSpace ℝ (Fin 1))) := by
  rfl

private lemma measurable_embedDiag1D : Measurable embedDiag1D := by
  have hfun : (fun r : ℝ ↦ (!₂[r] : EuclideanSpace ℝ (Fin 1))) =
      fun r : ℝ ↦ toLp 2 (fun _ : Fin 1 ↦ r) := by
    funext r; ext i; fin_cases i; rfl
  have h1 : Measurable fun r : ℝ ↦ (!₂[r] : EuclideanSpace ℝ (Fin 1)) := by
    rw [hfun]
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun _ ↦ continuous_id)).measurable
  rw [show embedDiag1D = fun u ↦ ((!₂[u] : EuclideanSpace ℝ (Fin 1)),
      (!₂[u] : EuclideanSpace ℝ (Fin 1))) from funext embedDiag1D_def]
  exact h1.prodMk h1

/-- Non-degenerate probability measure on $\mathbb{R}^1 \times \mathbb{R}^1$ with standard normal
$N(0, 1)$ marginals supported along the diagonal, witnessing Fisher information positivity for the
cubic-damping benchmark. -/
noncomputable def cubicDampingTestMeasure :
    Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  (gaussianReal 0 1).map embedDiag1D

/-- Definitional characterization of `cubicDampingTestMeasure`. -/
theorem cubicDampingTestMeasure_def :
    cubicDampingTestMeasure = (gaussianReal 0 1).map embedDiag1D := by
  rfl

/-- `cubicDampingTestMeasure` is a probability measure. -/
scoped instance instIsProbabilityMeasureCubicDampingTestMeasure :
    IsProbabilityMeasure cubicDampingTestMeasure :=
  ⟨by rw [cubicDampingTestMeasure_def,
    Measure.map_apply measurable_embedDiag1D MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma measurable_cubicDamping_fisher_entry :
    Measurable
      (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ((cubicDampingBasis z.1 z.2)ᵀ * cubicDampingBasis z.1 z.2) 0 0) := by
  have hcoord : Measurable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      z.2 0) :=
    (continuous_apply 0).measurable.comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp measurable_snd)
  have hsimp : (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      ((cubicDampingBasis z.1 z.2)ᵀ * cubicDampingBasis z.1 z.2) 0 0) =
      fun z ↦ (-(z.2 0 ^ 3)) * (-(z.2 0 ^ 3)) := by
    ext z
    simp [cubicDampingBasis_apply, Matrix.mul_apply]
  rw [hsimp]
  exact ((hcoord.pow_const 3).neg).mul ((hcoord.pow_const 3).neg)

private lemma cubicDamping_fisher_entry_eq_pow_six
    (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    ((cubicDampingBasis z.1 z.2)ᵀ * cubicDampingBasis z.1 z.2) 0 0 = z.2 0 ^ 6 := by
  simp [cubicDampingBasis_apply, Matrix.mul_apply]
  ring

/-- Entrywise integrability of $F(X, U)^\top F(X, U)$ for `cubicDampingBasis` under any measure
`μ` having finite sixth velocity moment $\mathbb{E}_\mu[U^6] < \infty$. -/
theorem integrable_cubicDamping_fisher_of_integrable
    {μ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))}
    (hInt6 : Integrable (fun z ↦ z.2 0 ^ 6) μ) (i j : Fin 1) :
    Integrable
      (fun z ↦ ((cubicDampingBasis z.1 z.2)ᵀ * cubicDampingBasis z.1 z.2) i j) μ := by
  rw [Fin.eq_zero i, Fin.eq_zero j]
  exact hInt6.congr (Filter.Eventually.of_forall fun z ↦
    (cubicDamping_fisher_entry_eq_pow_six z).symm)

private lemma fisherInfoMatrix_cubicDamping_zero_pos_of_nondegenerate
    {μ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))}
    (hInt6 : Integrable (fun z ↦ z.2 0 ^ 6) μ)
    (hNondeg : μ {z | z.2 0 ≠ 0} ≠ 0) :
    0 < fisherInfoMatrix μ cubicDampingBasis 0 0 := by
  rw [fisherInfoMatrix_apply]
  simp_rw [cubicDamping_fisher_entry_eq_pow_six]
  have hnonneg : 0 ≤ ∫ z, z.2 0 ^ 6 ∂μ := integral_nonneg fun z ↦ by positivity
  refine lt_of_le_of_ne hnonneg (Ne.symm fun hzero ↦ ?_)
  have hae : (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ z.2 0 ^ 6) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z ↦ by positivity) hInt6).mp hzero
  have hae0 : ∀ᵐ z ∂μ, z.2 0 = 0 := by
    filter_upwards [hae] with z hz
    exact (pow_eq_zero_iff (by norm_num)).mp hz
  exact hNondeg (ae_iff.mp hae0)

/-- For any measure `μ` on $\mathbb{R}^1 \times \mathbb{R}^1$ with $\mathbb{E}_\mu[U^6] < \infty$
and $\mu(\{U \ne 0\}) \ne 0$, the Fisher information matrix of `cubicDampingBasis` under `μ` is
strictly positive definite. -/
theorem posDef_fisherInfoMatrix_cubicDamping_of_nondegenerate
    {μ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))}
    (hInt6 : Integrable (fun z ↦ z.2 0 ^ 6) μ)
    (hNondeg : μ {z | z.2 0 ≠ 0} ≠ 0) :
    (fisherInfoMatrix μ cubicDampingBasis).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    rfl
  · have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by rw [Fin.eq_zero i, h]; rfl)
    have hquad : star x ⬝ᵥ fisherInfoMatrix μ cubicDampingBasis *ᵥ x =
        fisherInfoMatrix μ cubicDampingBasis 0 0 * x 0 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one]
      ring
    rw [hquad]
    exact mul_pos (fisherInfoMatrix_cubicDamping_zero_pos_of_nondegenerate hInt6 hNondeg)
      (sq_pos_of_ne_zero hx0)

/-- Unique global minimization of `ergodicLeastSquares` at $\theta_\ast$ for the cubic-damping
dynamics under any measure `μ` with $\mathbb{E}_\mu[U^6] < \infty$ and $\mu(\{U \ne 0\}) \ne 0$. -/
theorem cubicDamping_ergodicLeastSquares_unique_minimizer_of_nondegenerate
    {μ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))}
    (hInt6 : Integrable (fun z ↦ z.2 0 ^ 6) μ)
    (hNondeg : μ {z | z.2 0 ≠ 0} ≠ 0)
    {g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {θ_star : EuclideanSpace ℝ (Fin 1)}
    (hg : ∀ x u, g x u =
      cubicDampingDrift x u + Matrix.toEuclideanLin (cubicDampingBasis x u) θ_star) :
    (∀ θ, ergodicLeastSquares μ g cubicDampingDrift cubicDampingBasis θ = 0 ↔ θ = θ_star) ∧
      (∀ θ, θ ≠ θ_star →
        ergodicLeastSquares μ g cubicDampingDrift cubicDampingBasis θ_star <
        ergodicLeastSquares μ g cubicDampingDrift cubicDampingBasis θ) := by
  have hval (θ : EuclideanSpace ℝ (Fin 1)) :
      ergodicLeastSquares μ g cubicDampingDrift cubicDampingBasis θ =
        (1 / 2 : ℝ) * fisherInfoMatrix μ cubicDampingBasis 0 0 * (θ 0 - θ_star 0) ^ 2 := by
    rw [ergodicLeastSquares_def, fisherInfoMatrix_apply]
    have hpt (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
        ‖g z.1 z.2 - cubicDampingDrift z.1 z.2 -
            Matrix.toEuclideanLin (cubicDampingBasis z.1 z.2) θ‖ ^ 2 =
          ((cubicDampingBasis z.1 z.2)ᵀ * cubicDampingBasis z.1 z.2) 0 0 *
            (θ 0 - θ_star 0) ^ 2 := by
      rw [hg z.1 z.2, add_sub_cancel_left, ← map_sub, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      have hlin : (Matrix.toEuclideanLin (cubicDampingBasis z.1 z.2) (θ_star - θ)).ofLp 0 =
          (-(z.2 0 ^ 3)) * (θ_star 0 - θ 0) := by
        rw [toEuclideanLin_apply_ofLp, Fin.sum_univ_one, cubicDampingBasis_apply]
        rfl
      have hmul : ((cubicDampingBasis z.1 z.2)ᵀ * cubicDampingBasis z.1 z.2) 0 0 =
          (-(z.2 0 ^ 3)) * (-(z.2 0 ^ 3)) := by
        simp [cubicDampingBasis_apply, Matrix.mul_apply]
      change ((Matrix.toEuclideanLin (cubicDampingBasis z.1 z.2) (θ_star - θ)).ofLp 0) ^ 2 = _
      rw [hlin, hmul]
      ring
    simp_rw [hpt]
    rw [integral_mul_const]
    ring
  have hIpos := fisherInfoMatrix_cubicDamping_zero_pos_of_nondegenerate hInt6 hNondeg
  constructor
  · intro θ
    rw [hval θ]
    constructor
    · intro h0
      have hsq : (θ 0 - θ_star 0) ^ 2 = 0 := by nlinarith
      have h0eq : θ 0 = θ_star 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      ext i
      rw [Fin.eq_zero i]
      exact h0eq
    · rintro rfl
      simp
  · intro θ hne
    rw [hval θ_star, hval θ, sub_self, sq, mul_zero, mul_zero]
    have h0ne : θ 0 ≠ θ_star 0 := fun h ↦ hne (by ext i; rw [Fin.eq_zero i]; exact h)
    exact mul_pos (mul_pos (by norm_num) hIpos) (sq_pos_of_ne_zero (sub_ne_zero.mpr h0ne))

/-- Infinitesimal generator action $\mathcal{A}_{\theta_\ast}(x^2 + u^2) =
u(2x) + (-x + u - \theta_\ast u^3)(2u) + 2 = 2u^2 - 2\theta_\ast u^4 + 2$ for the Section 5
cubic-damping SDE. -/
def cubicDampingGeneratorQuad (θ_star : EuclideanSpace ℝ (Fin 1))
    (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  z.2 0 * (2 * z.1 0) + (-z.1 0 + z.2 0 - θ_star 0 * z.2 0 ^ 3) * (2 * z.2 0) + 2

/-- Algebraic simplification of `cubicDampingGeneratorQuad` to $2u^2 - 2\theta_\ast u^4 + 2$. -/
theorem cubicDampingGeneratorQuad_eq (θ_star : EuclideanSpace ℝ (Fin 1))
    (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    cubicDampingGeneratorQuad θ_star z = 2 * z.2 0 ^ 2 - 2 * θ_star 0 * z.2 0 ^ 4 + 2 := by
  dsimp only [cubicDampingGeneratorQuad]
  ring

/-- Any probability measure `μ` with finite sixth velocity moment $\mathbb{E}_\mu[U^6] < \infty$
has integrable generator action `cubicDampingGeneratorQuad θ_star`. -/
theorem integrable_cubicDampingGeneratorQuad_of_pow_six
    {μ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))}
    [IsProbabilityMeasure μ] (θ_star : EuclideanSpace ℝ (Fin 1))
    (hInt6 : Integrable (fun z ↦ z.2 0 ^ 6) μ) :
    Integrable (cubicDampingGeneratorQuad θ_star) μ := by
  have h6_meas : AEStronglyMeasurable (fun z ↦ z.2 0 ^ 6) μ := hInt6.aestronglyMeasurable
  have h2_eq : (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ z.2 0 ^ 2) =
      fun z ↦ (z.2 0 ^ 6) ^ (1 / 3 : ℝ) := by
    ext z
    rw [show z.2 0 ^ 6 = (z.2 0 ^ 2) ^ (3 : ℕ) by ring,
      ← Real.rpow_natCast (z.2 0 ^ 2) 3, ← Real.rpow_mul (sq_nonneg _)]
    norm_num
  have h2_meas : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ z.2 0 ^ 2) μ := by
    rw [h2_eq]
    exact (h6_meas.aemeasurable.pow_const _).aestronglyMeasurable
  have h4_meas : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ z.2 0 ^ 4) μ := by
    rw [show (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ z.2 0 ^ 4) =
        fun z ↦ (z.2 0 ^ 2) ^ 2 by ext z; ring]
    exact h2_meas.pow 2
  have hgen_meas : AEStronglyMeasurable (cubicDampingGeneratorQuad θ_star) μ := by
    rw [show cubicDampingGeneratorQuad θ_star =
        fun z ↦ 2 * z.2 0 ^ 2 - 2 * θ_star 0 * z.2 0 ^ 4 + 2 from
      funext (cubicDampingGeneratorQuad_eq θ_star)]
    exact ((h2_meas.const_mul 2).sub (h4_meas.const_mul (2 * θ_star 0))).add
      aestronglyMeasurable_const
  have hpow_le (u : ℝ) : u ^ 2 ≤ 1 + u ^ 6 ∧ u ^ 4 ≤ 1 + u ^ 6 := by
    rcases le_or_gt (u ^ 2) 1 with h | h
    · refine ⟨by linarith [pow_nonneg (sq_nonneg u) 3], ?_⟩
      nlinarith [sq_nonneg u, pow_nonneg (sq_nonneg u) 3]
    · have h24 : u ^ 2 ≤ u ^ 4 := by nlinarith [sq_nonneg u]
      have h46 : u ^ 4 ≤ u ^ 6 := by
        rw [show u ^ 6 = u ^ 4 * u ^ 2 by ring]
        exact le_mul_of_one_le_right (by positivity) h.le
      exact ⟨by linarith, by linarith⟩
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      (2 + 2 * |θ_star 0|) * (1 + z.2 0 ^ 6) + 2) μ :=
    (((integrable_const (1 : ℝ)).add hInt6).const_mul (2 + 2 * |θ_star 0|)).add
      (integrable_const 2)
  refine hdom.mono' hgen_meas (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, cubicDampingGeneratorQuad_eq]
  obtain ⟨h26, h46⟩ := hpow_le (z.2 0)
  have h1 : |2 * z.2 0 ^ 2 - 2 * θ_star 0 * z.2 0 ^ 4 + 2| ≤
      2 * z.2 0 ^ 2 + 2 * |θ_star 0| * z.2 0 ^ 4 + 2 := by
    calc |2 * z.2 0 ^ 2 - 2 * θ_star 0 * z.2 0 ^ 4 + 2|
        ≤ |2 * z.2 0 ^ 2 - 2 * θ_star 0 * z.2 0 ^ 4| + |(2 : ℝ)| := abs_add_le _ _
      _ ≤ (|2 * z.2 0 ^ 2| + |2 * θ_star 0 * z.2 0 ^ 4|) + |(2 : ℝ)| := by
          gcongr; exact abs_sub _ _
      _ = 2 * z.2 0 ^ 2 + 2 * |θ_star 0| * z.2 0 ^ 4 + 2 := by
          rw [abs_of_nonneg (by positivity : 0 ≤ 2 * z.2 0 ^ 2), abs_mul, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
            abs_of_nonneg (by positivity : 0 ≤ z.2 0 ^ 4)]
  nlinarith [abs_nonneg (θ_star 0)]

/-- Any probability measure `μ` satisfying the infinitesimal stationarity identity
$\mathbb{E}_\mu[\mathcal{A}_{\theta_\ast}(X^2 + U^2)] = 0$ (with integrable generator action)
for the Section 5 cubic-damping SDE must assign nonzero probability to $\{U \ne 0\}$. -/
theorem cubicDamping_stationary_nondegenerate
    {μ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))}
    [IsProbabilityMeasure μ] {θ_star : EuclideanSpace ℝ (Fin 1)}
    (_hInt : Integrable (cubicDampingGeneratorQuad θ_star) μ)
    (hStat : ∫ z, cubicDampingGeneratorQuad θ_star z ∂μ = 0) :
    μ {z | z.2 0 ≠ 0} ≠ 0 := by
  intro hzero
  have hae0 : ∀ᵐ z ∂μ, z.2 0 = 0 := ae_iff.mpr hzero
  have hae2 : (fun z ↦ cubicDampingGeneratorQuad θ_star z) =ᵐ[μ] fun _ ↦ (2 : ℝ) := by
    filter_upwards [hae0] with z hz
    rw [cubicDampingGeneratorQuad_eq, hz]
    ring
  rw [integral_congr_ae hae2, integral_const, probReal_univ, one_smul] at hStat
  norm_num at hStat

/-- Fisher information matrix positivity for any stationary probability measure `μ` of the
Section 5 cubic-damping SDE with finite sixth velocity moment $\mathbb{E}_\mu[U^6] < \infty$. -/
theorem posDef_fisherInfoMatrix_cubicDamping_of_stationary
    {μ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))}
    [IsProbabilityMeasure μ] {θ_star : EuclideanSpace ℝ (Fin 1)}
    (hInt6 : Integrable (fun z ↦ z.2 0 ^ 6) μ)
    (hStat : ∫ z, cubicDampingGeneratorQuad θ_star z ∂μ = 0) :
    (fisherInfoMatrix μ cubicDampingBasis).PosDef :=
  posDef_fisherInfoMatrix_cubicDamping_of_nondegenerate hInt6
    (cubicDamping_stationary_nondegenerate
      (integrable_cubicDampingGeneratorQuad_of_pow_six θ_star hInt6) hStat)

/-- Unique global minimization of `ergodicLeastSquares` at $\theta_\ast$ for any stationary
probability measure `μ` of the Section 5 cubic-damping SDE with $\mathbb{E}_\mu[U^6] < \infty$. -/
theorem cubicDamping_ergodicLeastSquares_unique_minimizer_of_stationary
    {μ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))}
    [IsProbabilityMeasure μ]
    {g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {θ_star : EuclideanSpace ℝ (Fin 1)}
    (hInt6 : Integrable (fun z ↦ z.2 0 ^ 6) μ)
    (hStat : ∫ z, cubicDampingGeneratorQuad θ_star z ∂μ = 0)
    (hg : ∀ x u, g x u =
      cubicDampingDrift x u + Matrix.toEuclideanLin (cubicDampingBasis x u) θ_star) :
    (∀ θ, ergodicLeastSquares μ g cubicDampingDrift cubicDampingBasis θ = 0 ↔ θ = θ_star) ∧
      (∀ θ, θ ≠ θ_star →
        ergodicLeastSquares μ g cubicDampingDrift cubicDampingBasis θ_star <
        ergodicLeastSquares μ g cubicDampingDrift cubicDampingBasis θ) :=
  cubicDamping_ergodicLeastSquares_unique_minimizer_of_nondegenerate hInt6
    (cubicDamping_stationary_nondegenerate
      (integrable_cubicDampingGeneratorQuad_of_pow_six θ_star hInt6) hStat) hg

private lemma integrable_pow_six_gaussianReal :
    Integrable (fun u : ℝ ↦ u ^ 6) (gaussianReal 0 1) := by
  have hm := (memLp_id_gaussianReal (μ := 0) (v := 1) 6).integrable_norm_rpow
    (by norm_num) (by norm_num)
  refine hm.congr (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [id_eq, Real.norm_eq_abs, ENNReal.coe_toReal, NNReal.coe_ofNat]
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc |u| ^ 6 = (|u| ^ 2) ^ 3 := by ring
    _ = (u ^ 2) ^ 3 := by rw [sq_abs]
    _ = u ^ 6 := by ring

private lemma integrable_pow_six_cubicDampingTestMeasure :
    Integrable
      (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ z.2 0 ^ 6)
      cubicDampingTestMeasure := by
  have hmeas : Measurable
      (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ z.2 0 ^ 6) :=
    ((continuous_apply 0).measurable.comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp measurable_snd)).pow_const 6
  rw [cubicDampingTestMeasure_def, integrable_map_measure
    hmeas.aestronglyMeasurable measurable_embedDiag1D.aemeasurable]
  refine integrable_pow_six_gaussianReal.congr (Filter.Eventually.of_forall fun u ↦ ?_)
  simp [embedDiag1D_def]

private lemma nondegenerate_cubicDampingTestMeasure :
    cubicDampingTestMeasure {z | z.2 0 ≠ 0} ≠ 0 := by
  intro hzero
  have hid0 : (id : ℝ → ℝ) =ᵐ[gaussianReal 0 1] fun _ ↦ (0 : ℝ) := by
    have hmeas : MeasurableSet
        {z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) | z.2 0 = 0} :=
      isClosed_eq ((continuous_apply 0).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).comp continuous_snd))
        continuous_const |>.measurableSet
    have hcompl : (gaussianReal 0 1) {u : ℝ | u ≠ 0} = 0 := by
      have hmeas_ne : MeasurableSet
          {z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) | z.2 0 ≠ 0} :=
        hmeas.compl
      rw [cubicDampingTestMeasure_def,
        Measure.map_apply measurable_embedDiag1D hmeas_ne] at hzero
      simpa [Set.preimage_ofPred_eq, embedDiag1D_def] using hzero
    exact ae_iff.mpr hcompl
  have hvar0 : Var[id; gaussianReal 0 1] = 0 := by
    rw [variance_congr hid0]
    exact variance_zero _
  rw [variance_id_gaussianReal] at hvar0
  norm_num at hvar0

/-- Entrywise integrability of $F(X, U)^\top F(X, U)$ for `cubicDampingBasis` under the concrete
non-vacuity witness `cubicDampingTestMeasure`. -/
theorem integrable_cubicDamping_fisher (i j : Fin 1) :
    Integrable
      (fun z ↦ ((cubicDampingBasis z.1 z.2)ᵀ * cubicDampingBasis z.1 z.2) i j)
      cubicDampingTestMeasure :=
  integrable_cubicDamping_fisher_of_integrable integrable_pow_six_cubicDampingTestMeasure i j

/-- The Fisher information matrix of `cubicDampingBasis` under the concrete witness
`cubicDampingTestMeasure` is strictly positive definite, witnessing satisfiability of the general
stationary-measure / non-degenerate Fisher positivity theorem. -/
theorem posDef_fisherInfoMatrix_cubicDamping :
    (fisherInfoMatrix cubicDampingTestMeasure cubicDampingBasis).PosDef :=
  posDef_fisherInfoMatrix_cubicDamping_of_nondegenerate
    integrable_pow_six_cubicDampingTestMeasure nondegenerate_cubicDampingTestMeasure

/-- Unique global minimization of `ergodicLeastSquares` at $\theta_\ast$ for the cubic-damping
dynamics under the concrete witness `cubicDampingTestMeasure`. -/
theorem cubicDamping_ergodicLeastSquares_unique_minimizer
    {g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {θ_star : EuclideanSpace ℝ (Fin 1)}
    (hg : ∀ x u, g x u =
      cubicDampingDrift x u + Matrix.toEuclideanLin (cubicDampingBasis x u) θ_star) :
    (∀ θ, ergodicLeastSquares cubicDampingTestMeasure g cubicDampingDrift
        cubicDampingBasis θ = 0 ↔ θ = θ_star) ∧
      (∀ θ, θ ≠ θ_star →
        ergodicLeastSquares cubicDampingTestMeasure g cubicDampingDrift
          cubicDampingBasis θ_star <
        ergodicLeastSquares cubicDampingTestMeasure g cubicDampingDrift
          cubicDampingBasis θ) :=
  cubicDamping_ergodicLeastSquares_unique_minimizer_of_nondegenerate
    integrable_pow_six_cubicDampingTestMeasure nondegenerate_cubicDampingTestMeasure hg

/-- Concrete non-vacuity witness for `posDef_fisherInfoMatrix_cubicDamping_of_stationary`:
at $\theta_\ast = 2/3$, `cubicDampingTestMeasure` has integrable generator action with
$\mathbb{E}[\mathcal{A}_{2/3}(X^2 + U^2)] = 2(1) - 2(2/3)(3) + 2 = 0$ and strictly positive
definite Fisher information matrix. -/
theorem cubicDamping_stationary_witness :
    let θ_star : EuclideanSpace ℝ (Fin 1) := !₂[2 / 3]
    Integrable (cubicDampingGeneratorQuad θ_star) cubicDampingTestMeasure ∧
      ∫ z, cubicDampingGeneratorQuad θ_star z ∂cubicDampingTestMeasure = 0 ∧
      (fisherInfoMatrix cubicDampingTestMeasure cubicDampingBasis).PosDef := by
  let θ_star : EuclideanSpace ℝ (Fin 1) := !₂[2 / 3]
  have hInt : Integrable (cubicDampingGeneratorQuad θ_star) cubicDampingTestMeasure :=
    integrable_cubicDampingGeneratorQuad_of_pow_six θ_star
      integrable_pow_six_cubicDampingTestMeasure
  have hmeas : Measurable (cubicDampingGeneratorQuad θ_star) := by
    simp_rw [funext (cubicDampingGeneratorQuad_eq θ_star)]
    have hcoord : Measurable
        (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ z.2 0) :=
      (continuous_apply 0).measurable.comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp measurable_snd)
    exact (((hcoord.pow_const 2).const_mul 2).sub
      ((hcoord.pow_const 4).const_mul _)).add measurable_const
  have hint2 : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hint4 : Integrable (fun u : ℝ ↦ u ^ 4) (gaussianReal 0 1) := by
    have h4 : (fun u : ℝ ↦ u ^ 4) = fun u ↦ ‖u‖ ^ (4 : ℝ) := by
      ext u
      rw [Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show |u| ^ 4 = (|u| ^ 2) ^ 2 by ring, sq_abs]
      ring
    rw [h4]
    exact (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_rpow
      (by norm_num) (by norm_num)
  have hStat : ∫ z, cubicDampingGeneratorQuad θ_star z ∂cubicDampingTestMeasure = 0 := by
    rw [cubicDampingTestMeasure_def,
      integral_map measurable_embedDiag1D.aemeasurable hmeas.aestronglyMeasurable]
    have hsimp : (fun u : ℝ ↦ cubicDampingGeneratorQuad θ_star (embedDiag1D u)) =
        fun u ↦ 2 * u ^ 2 - (4 / 3 : ℝ) * u ^ 4 + 2 := by
      ext u
      rw [cubicDampingGeneratorQuad_eq]
      change 2 * u ^ 2 - 2 * (2 / 3 : ℝ) * u ^ 4 + 2 = 2 * u ^ 2 - (4 / 3 : ℝ) * u ^ 4 + 2
      ring
    have hint2_mul : Integrable (fun u : ℝ ↦ 2 * u ^ 2) (gaussianReal 0 1) := hint2.const_mul 2
    have hint4_mul : Integrable (fun u : ℝ ↦ (4 / 3 : ℝ) * u ^ 4) (gaussianReal 0 1) :=
      hint4.const_mul (4 / 3)
    rw [hsimp, MeasureTheory.integral_add (f := fun u : ℝ ↦ 2 * u ^ 2 - (4 / 3 : ℝ) * u ^ 4)
        (g := fun _ : ℝ ↦ (2 : ℝ)) (hint2_mul.sub hint4_mul) (integrable_const 2),
      MeasureTheory.integral_sub (f := fun u : ℝ ↦ 2 * u ^ 2)
        (g := fun u : ℝ ↦ (4 / 3 : ℝ) * u ^ 4) hint2_mul hint4_mul,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    have h2 := TauCeti.Probability.integral_sq_gaussianReal 0 1
    have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      NNReal.coe_one, sub_zero, one_pow, mul_one] at h2 h4
    rw [h2, h4]
    norm_num
  exact ⟨hInt, hStat, posDef_fisherInfoMatrix_cubicDamping_of_stationary
    integrable_pow_six_cubicDampingTestMeasure hStat⟩

end CubicDamping

section ModifiedMLE

/-- Empirical Gram matrix $\sum_{n=1}^{N-3} F(X_{t_n}, \tilde U_n)^\top F(X_{t_n}, \tilde U_n)$
appearing in the quadratic term of `modifiedNegLogLik`. -/
noncomputable def negLogLikGram {d d_θ : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (N : ℕ) :
    Matrix (Fin d_θ) (Fin d_θ) ℝ :=
  ∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
    (F (X (sampleTime τ n)) (velCenteredApprox X τ n))ᵀ *
      F (X (sampleTime τ n)) (velCenteredApprox X τ n)

/-- Definitional expansion of `negLogLikGram`. -/
theorem negLogLikGram_def {d d_θ : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (N : ℕ) :
    negLogLikGram F X τ N =
      ∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
        (F (X (sampleTime τ n)) (velCenteredApprox X τ n))ᵀ *
          F (X (sampleTime τ n)) (velCenteredApprox X τ n) := by
  rfl

/-- Empirical cross-moment vector
$\sum_{n=1}^{N-3} F(X_{t_n}, \tilde U_n)^\top
(\tilde U_{n+5/2} - \tilde U_{n+3/2} - \tau f(X_{t_n}, \tilde U_n))$
appearing in the linear $\theta$-term of `modifiedNegLogLik`. -/
noncomputable def negLogLikCross {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (N : ℕ) :
    EuclideanSpace ℝ (Fin d_θ) :=
  ∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
    Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n))ᵀ
      ((velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)) -
        τ • f (X (sampleTime τ n)) (velCenteredApprox X τ n))

/-- Definitional expansion of `negLogLikCross`. -/
theorem negLogLikCross_def {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (N : ℕ) :
    negLogLikCross f F X τ N =
      ∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
        Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n))ᵀ
          ((velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)) -
            τ • f (X (sampleTime τ n)) (velCenteredApprox X τ n)) := by
  rfl

private lemma isSymm_negLogLikGram {d d_θ : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (N : ℕ) :
    (negLogLikGram F X τ N).IsSymm := by
  ext i j
  simp only [negLogLikGram_def, Matrix.transpose_apply, Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma inner_toEuclideanLin_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (Matrix.toEuclideanLin M v) = inner ℝ v (Matrix.toEuclideanLin M u) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_ofLp,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : M j i = M i j := congr_fun (congr_fun hM i) j
  rw [hij]
  ring

private lemma inner_toEuclideanLin_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (Matrix.toEuclideanLin A u) y = inner ℝ u (Matrix.toEuclideanLin Aᵀ y) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_ofLp,
    Finset.sum_mul, Finset.mul_sum, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma inner_toEuclideanLin_pos_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    0 < inner ℝ v (Matrix.toEuclideanLin M v) := by
  have hv' : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective 2 (by simpa using h))
  have hpos := hM.dotProduct_mulVec_pos hv'
  simpa [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    mul_comm] using hpos

private lemma modifiedNegLogLik_eq_gram_cross {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (N : ℕ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) (σ : ℝ) :
    modifiedNegLogLik f F X τ N θ σ =
      (τ / (2 * σ)) * inner ℝ θ (Matrix.toEuclideanLin (negLogLikGram F X τ N) θ) -
        (1 / σ) * inner ℝ θ (negLogLikCross f F X τ N) +
        (3 / (4 * τ * σ)) *
          (∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
            ‖velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)‖ ^ 2) +
        (((N : ℝ) - 3) / 2) * Real.log σ := by
  rw [modifiedNegLogLik_def]
  have h1 : (1 / (2 * σ)) *
      (∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
        inner ℝ θ (Matrix.toEuclideanLin
          ((F (X (sampleTime τ n)) (velCenteredApprox X τ n))ᵀ *
            F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ) * τ) =
      (τ / (2 * σ)) * inner ℝ θ (Matrix.toEuclideanLin (negLogLikGram F X τ N) θ) := by
    simp only [negLogLikGram_def, map_sum, LinearMap.sum_apply, inner_sum, ← Finset.sum_mul]
    ring
  have h2 : (1 / σ) *
      (∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
        inner ℝ (Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ)
          ((velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)) -
            τ • f (X (sampleTime τ n)) (velCenteredApprox X τ n))) =
      (1 / σ) * inner ℝ θ (negLogLikCross f F X τ N) := by
    simp only [negLogLikCross_def, inner_sum, inner_toEuclideanLin_transpose]
  rw [h1, h2]

/-- Directional derivative of $\theta \mapsto \mathcal{L}(\theta, \sigma)$ along $v$, showing
that the $\theta$-gradient is $\frac{1}{\sigma}(\tau G_N \theta - b_N)$. -/
theorem hasDerivAt_modifiedNegLogLik_theta_line {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (N : ℕ)
    (θ v : EuclideanSpace ℝ (Fin d_θ)) (σ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ modifiedNegLogLik f F X τ N (θ + t • v) σ)
      ((1 / σ) *
        inner ℝ v
          (τ • Matrix.toEuclideanLin (negLogLikGram F X τ N) θ - negLogLikCross f F X τ N))
      0 := by
  let G := negLogLikGram F X τ N
  let b := negLogLikCross f F X τ N
  have hGsymm := isSymm_negLogLikGram F X τ N
  have hexpand : (fun t : ℝ ↦ modifiedNegLogLik f F X τ N (θ + t • v) σ) =
      fun t : ℝ ↦
        modifiedNegLogLik f F X τ N θ σ +
          ((1 / σ) * inner ℝ v (τ • Matrix.toEuclideanLin G θ - b)) * t +
          ((τ / (2 * σ)) * inner ℝ v (Matrix.toEuclideanLin G v)) * t ^ 2 := by
    ext t
    rw [modifiedNegLogLik_eq_gram_cross, modifiedNegLogLik_eq_gram_cross]
    have hquad : inner ℝ (θ + t • v) (Matrix.toEuclideanLin G (θ + t • v)) =
        inner ℝ θ (Matrix.toEuclideanLin G θ) +
          2 * t * inner ℝ v (Matrix.toEuclideanLin G θ) +
          t ^ 2 * inner ℝ v (Matrix.toEuclideanLin G v) := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, conj_trivial]
      rw [inner_toEuclideanLin_symm hGsymm θ v]
      ring
    have hlin : inner ℝ (θ + t • v) b = inner ℝ θ b + t * inner ℝ v b := by
      simp only [inner_add_left, inner_smul_left, conj_trivial]
    rw [hquad, hlin, inner_sub_right, inner_smul_right]
    ring
  rw [hexpand]
  have hd1 : HasDerivAt (fun t : ℝ ↦ modifiedNegLogLik f F X τ N θ σ +
      ((1 / σ) * inner ℝ v (τ • Matrix.toEuclideanLin G θ - b)) * t)
      ((1 / σ) * inner ℝ v (τ • Matrix.toEuclideanLin G θ - b)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul
      ((1 / σ) * inner ℝ v (τ • Matrix.toEuclideanLin G θ - b))).const_add
      (modifiedNegLogLik f F X τ N θ σ)
  have hd2 : HasDerivAt (fun t : ℝ ↦
      ((τ / (2 * σ)) * inner ℝ v (Matrix.toEuclideanLin G v)) * t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul
      ((τ / (2 * σ)) * inner ℝ v (Matrix.toEuclideanLin G v)))
  convert hd1.add hd2 using 1
  simp [G, b]

/-- Exact quadratic excess identity for $\mathcal{L}(\theta, \sigma)$ around any normal-equation
solution $\tau G_N \hat\theta = b_N$. -/
theorem modifiedNegLogLik_sub_of_normalEq {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (N : ℕ)
    {θ_hat : EuclideanSpace ℝ (Fin d_θ)}
    (hNormal : τ • Matrix.toEuclideanLin (negLogLikGram F X τ N) θ_hat = negLogLikCross f F X τ N)
    (θ : EuclideanSpace ℝ (Fin d_θ)) (σ : ℝ) :
    modifiedNegLogLik f F X τ N θ σ - modifiedNegLogLik f F X τ N θ_hat σ =
      (τ / (2 * σ)) *
        inner ℝ (θ - θ_hat) (Matrix.toEuclideanLin (negLogLikGram F X τ N) (θ - θ_hat)) := by
  let G := negLogLikGram F X τ N
  have hGsymm := isSymm_negLogLikGram F X τ N
  rw [modifiedNegLogLik_eq_gram_cross, modifiedNegLogLik_eq_gram_cross, ← hNormal]
  have hcross : inner ℝ θ (τ • Matrix.toEuclideanLin G θ_hat) =
      τ * inner ℝ θ_hat (Matrix.toEuclideanLin G θ) := by
    rw [inner_smul_right, inner_toEuclideanLin_symm hGsymm θ θ_hat]
  have hself : inner ℝ θ_hat (τ • Matrix.toEuclideanLin G θ_hat) =
      τ * inner ℝ θ_hat (Matrix.toEuclideanLin G θ_hat) :=
    inner_smul_right _ _ _
  have hdiff_inner : inner ℝ (θ - θ_hat) (Matrix.toEuclideanLin G (θ - θ_hat)) =
      inner ℝ θ (Matrix.toEuclideanLin G θ) -
        2 * inner ℝ θ_hat (Matrix.toEuclideanLin G θ) +
        inner ℝ θ_hat (Matrix.toEuclideanLin G θ_hat) := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    rw [inner_toEuclideanLin_symm hGsymm θ θ_hat]
    ring
  rw [hcross, hself, hdiff_inner]
  ring

/-- Unique global minimization of $\theta \mapsto \mathcal{L}(\theta, \sigma)$ at the
normal-equation solution $\hat\theta_{\mathrm{MLE}} = (\tau G_N)^{-1} b_N$ when $G_N \succ 0$,
$\sigma > 0$, and $\tau > 0$. -/
theorem modifiedNegLogLik_theta_unique_minimizer {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (N : ℕ)
    (hG : (negLogLikGram F X τ N).PosDef) :
    let θ_hat := Matrix.toEuclideanLin ((τ • negLogLikGram F X τ N)⁻¹) (negLogLikCross f F X τ N)
    (∀ θ, modifiedNegLogLik f F X τ N θ_hat σ ≤ modifiedNegLogLik f F X τ N θ σ) ∧
      (∀ θ, modifiedNegLogLik f F X τ N θ σ = modifiedNegLogLik f F X τ N θ_hat σ ↔
        θ = θ_hat) ∧
      (∀ θ, θ ≠ θ_hat →
        modifiedNegLogLik f F X τ N θ_hat σ < modifiedNegLogLik f F X τ N θ σ) := by
  intro θ_hat
  let G := negLogLikGram F X τ N
  have hτG : (τ • G).PosDef := hG.smul hτ
  have hNormal : τ • Matrix.toEuclideanLin G θ_hat = negLogLikCross f F X τ N := by
    have hmul : (τ • G) * (τ • G)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (τ • G) ((τ • G).isUnit_iff_isUnit_det.mp hτG.isUnit)
    ext i
    have happly := congr_arg
      (fun L : EuclideanSpace ℝ (Fin d_θ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_θ) ↦
        (L (negLogLikCross f F X τ N)) i)
      (show Matrix.toEuclideanLin ((τ • G) * (τ • G)⁻¹) = LinearMap.id by simp [hmul])
    simpa [θ_hat, Matrix.toEuclideanLin, Matrix.toLpLin_mul, Matrix.smul_mul] using happly
  have hcoeff : 0 < τ / (2 * σ) := div_pos hτ (mul_pos zero_lt_two hσ)
  refine ⟨fun θ ↦ ?_, fun θ ↦ ?_, fun θ hne ↦ ?_⟩
  · have hex := modifiedNegLogLik_sub_of_normalEq f F X τ N hNormal θ σ
    by_cases hθ : θ = θ_hat
    · subst hθ; exact le_rfl
    · have hpos := mul_pos hcoeff (inner_toEuclideanLin_pos_of_posDef hG (sub_ne_zero.mpr hθ))
      linarith
  · constructor
    · intro heq
      by_contra hne
      have hex := modifiedNegLogLik_sub_of_normalEq f F X τ N hNormal θ σ
      have hpos := mul_pos hcoeff (inner_toEuclideanLin_pos_of_posDef hG (sub_ne_zero.mpr hne))
      linarith
    · rintro rfl; rfl
  · have hex := modifiedNegLogLik_sub_of_normalEq f F X τ N hNormal θ σ
    have hpos := mul_pos hcoeff (inner_toEuclideanLin_pos_of_posDef hG (sub_ne_zero.mpr hne))
    linarith

/-- Completing-the-square identity showing that the $\theta$-dependent terms of
`modifiedNegLogLik` equal $\frac{\tau}{2\sigma}$ times the empirical least-squares residual sum
over $\tilde U_{n+5/2} - \tilde U_{n+3/2}$ and $(X_{t_n}, \tilde U_n)$, up to a
$\theta$-independent offset. -/
theorem modifiedNegLogLik_eq_sum_leastSquares {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) {τ : ℝ} (hτ : τ ≠ 0) (N : ℕ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) (σ : ℝ) :
    modifiedNegLogLik f F X τ N θ σ =
      (τ / (2 * σ)) * ∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
        ‖(1 / τ) • (velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)) -
          f (X (sampleTime τ n)) (velCenteredApprox X τ n) -
          Matrix.toEuclideanLin
            (F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ‖ ^ 2 +
        (modifiedNegLogLik f F X τ N 0 σ -
          (τ / (2 * σ)) * ∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
            ‖(1 / τ) • (velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)) -
              f (X (sampleTime τ n)) (velCenteredApprox X τ n)‖ ^ 2) := by
  have hnorm_quad (A : Matrix (Fin d) (Fin d_θ) ℝ) :
      inner ℝ θ (Matrix.toEuclideanLin (Aᵀ * A) θ) =
        inner ℝ (Matrix.toEuclideanLin A θ) (Matrix.toEuclideanLin A θ) := by
    rw [inner_toEuclideanLin_transpose]
    have hmul : Matrix.toEuclideanLin (Aᵀ * A) θ =
        Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A θ) := by
      ext i
      have happly := congr_arg
        (fun L : EuclideanSpace ℝ (Fin d_θ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_θ) ↦ (L θ) i)
        (show Matrix.toEuclideanLin (Aᵀ * A) =
            (Matrix.toEuclideanLin Aᵀ).comp (Matrix.toEuclideanLin A) by
          simp [Matrix.toEuclideanLin])
      exact happly
    rw [hmul]
  have hpt (n : ℤ) :
      (1 / (2 * σ)) *
          (inner ℝ θ (Matrix.toEuclideanLin
            ((F (X (sampleTime τ n)) (velCenteredApprox X τ n))ᵀ *
              F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ) * τ) -
        (1 / σ) *
          inner ℝ (Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ)
            ((velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)) -
              τ • f (X (sampleTime τ n)) (velCenteredApprox X τ n)) =
        (τ / (2 * σ)) *
          (‖(1 / τ) • (velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)) -
              f (X (sampleTime τ n)) (velCenteredApprox X τ n) -
              Matrix.toEuclideanLin
                (F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ‖ ^ 2 -
            ‖(1 / τ) • (velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)) -
              f (X (sampleTime τ n)) (velCenteredApprox X τ n)‖ ^ 2) := by
    let Fn := F (X (sampleTime τ n)) (velCenteredApprox X τ n)
    let yn := (1 / τ) • (velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)) -
      f (X (sampleTime τ n)) (velCenteredApprox X τ n)
    let Anθ := Matrix.toEuclideanLin Fn θ
    have hyn : (velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)) -
        τ • f (X (sampleTime τ n)) (velCenteredApprox X τ n) = τ • yn := by
      simp only [yn, smul_sub, smul_smul, mul_one_div_cancel hτ, one_smul]
    have hsq : ‖yn - Anθ‖ ^ 2 - ‖yn‖ ^ 2 =
        inner ℝ Anθ Anθ - 2 * inner ℝ Anθ yn := by
      rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm yn Anθ]
      ring
    change (1 / (2 * σ)) * (inner ℝ θ (Matrix.toEuclideanLin (Fnᵀ * Fn) θ) * τ) -
        (1 / σ) * inner ℝ Anθ _ = (τ / (2 * σ)) * (‖yn - Anθ‖ ^ 2 - ‖yn‖ ^ 2)
    rw [hnorm_quad Fn, hyn, inner_smul_right, hsq, real_inner_self_eq_norm_sq]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hsum :
      (1 / (2 * σ)) *
          (∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
            inner ℝ θ (Matrix.toEuclideanLin
              ((F (X (sampleTime τ n)) (velCenteredApprox X τ n))ᵀ *
                F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ) * τ) -
        (1 / σ) *
          (∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
            inner ℝ (Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ)
              ((velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)) -
                τ • f (X (sampleTime τ n)) (velCenteredApprox X τ n))) =
        (τ / (2 * σ)) * ∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
            ‖(1 / τ) • (velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)) -
              f (X (sampleTime τ n)) (velCenteredApprox X τ n) -
              Matrix.toEuclideanLin
                (F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ‖ ^ 2 -
          (τ / (2 * σ)) * ∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
            ‖(1 / τ) • (velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)) -
              f (X (sampleTime τ n)) (velCenteredApprox X τ n)‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simpa [mul_sub] using hpt n
  have h0 : modifiedNegLogLik f F X τ N 0 σ =
      (3 / (4 * τ * σ)) *
          (∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
            ‖velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)‖ ^ 2) +
        (((N : ℝ) - 3) / 2) * Real.log σ := by
    simp [modifiedNegLogLik_def]
  rw [modifiedNegLogLik_def, h0]
  linarith

/-- Coefficient of $\sigma^{-1}$ in `modifiedNegLogLik`. -/
noncomputable def negLogLikSigmaCoeff {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (N : ℕ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) : ℝ :=
  (1 / 2 : ℝ) *
      (∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
        inner ℝ θ (Matrix.toEuclideanLin
          ((F (X (sampleTime τ n)) (velCenteredApprox X τ n))ᵀ *
            F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ) * τ) -
    (∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
      inner ℝ (Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ)
        ((velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)) -
          τ • f (X (sampleTime τ n)) (velCenteredApprox X τ n))) +
    (3 / (4 * τ)) *
      (∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
        ‖velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)‖ ^ 2)

/-- Definitional expansion of `negLogLikSigmaCoeff`. -/
theorem negLogLikSigmaCoeff_def {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (N : ℕ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) :
    negLogLikSigmaCoeff f F X τ N θ =
      (1 / 2 : ℝ) *
          (∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
            inner ℝ θ (Matrix.toEuclideanLin
              ((F (X (sampleTime τ n)) (velCenteredApprox X τ n))ᵀ *
                F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ) * τ) -
        (∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
          inner ℝ (Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ)
            ((velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)) -
              τ • f (X (sampleTime τ n)) (velCenteredApprox X τ n))) +
        (3 / (4 * τ)) *
          (∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
            ‖velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)‖ ^ 2) := by
  rfl

private lemma modifiedNegLogLik_eq_coeff_inv_add_log {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (N : ℕ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) (σ : ℝ) :
    modifiedNegLogLik f F X τ N θ σ =
      negLogLikSigmaCoeff f F X τ N θ * σ⁻¹ + (((N : ℝ) - 3) / 2) * Real.log σ := by
  simp only [modifiedNegLogLik_def, negLogLikSigmaCoeff_def]
  ring

/-- Exact derivative `HasDerivAt` of $\sigma \mapsto \mathcal{L}(\theta, \sigma)$ at any
$\sigma > 0$. -/
theorem hasDerivAt_modifiedNegLogLik_sigma {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (N : ℕ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun s : ℝ ↦ modifiedNegLogLik f F X τ N θ s)
      (-negLogLikSigmaCoeff f F X τ N θ / σ ^ 2 + (((N : ℝ) - 3) / 2) / σ) σ := by
  have heq : (fun s : ℝ ↦ modifiedNegLogLik f F X τ N θ s) =
      fun s : ℝ ↦ negLogLikSigmaCoeff f F X τ N θ * s⁻¹ + (((N : ℝ) - 3) / 2) * Real.log s :=
    funext (modifiedNegLogLik_eq_coeff_inv_add_log f F X τ N θ)
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ ↦ negLogLikSigmaCoeff f F X τ N θ * s⁻¹)
      (-negLogLikSigmaCoeff f F X τ N θ / σ ^ 2) σ := by
    convert (hasDerivAt_inv hσ.ne').const_mul (negLogLikSigmaCoeff f F X τ N θ) using 1
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ (((N : ℝ) - 3) / 2) * Real.log s)
      ((((N : ℝ) - 3) / 2) / σ) σ := by
    convert (Real.hasDerivAt_log hσ.ne').const_mul (((N : ℝ) - 3) / 2) using 1
    ring
  exact h1.add h2

/-- At $\theta = 0$, the unique global minimizer of $\sigma \mapsto \mathcal{L}(0, \sigma)$ over
$\sigma \in (0, \infty)$ is
$\hat\sigma = \frac{3}{2\tau (N - 3)} \sum_{n=1}^{N-3} \|\tilde U_{n+5/2} - \tilde U_{n+3/2}\|^2$,
which coincides with `diffusionEstimator` on the $2\tau$-shifted trajectory over $N - 3$ steps. -/
theorem modifiedNegLogLik_zero_sigma_unique_minimizer {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 3 < N)
    (hQpos : 0 < ∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
      ‖velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)‖ ^ 2) :
    let σ_hat :=
      (3 / (2 * τ * ((N : ℝ) - 3))) *
        ∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
          ‖velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)‖ ^ 2
    0 < σ_hat ∧
      σ_hat = diffusionEstimator (fun t ↦ X (t + 2 * τ)) τ (N - 3) ∧
      (∀ σ : ℝ, 0 < σ →
        modifiedNegLogLik f F X τ N 0 σ_hat ≤ modifiedNegLogLik f F X τ N 0 σ) ∧
      (∀ σ : ℝ, 0 < σ → σ ≠ σ_hat →
        modifiedNegLogLik f F X τ N 0 σ_hat < modifiedNegLogLik f F X τ N 0 σ) := by
  intro σ_hat
  have hN3 : (0 : ℝ) < (N : ℝ) - 3 := by
    have : (3 : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hN
    linarith
  have hB : (0 : ℝ) < ((N : ℝ) - 3) / 2 := div_pos hN3 zero_lt_two
  have hσ_hat_pos : 0 < σ_hat :=
    mul_pos (div_pos (by norm_num) (mul_pos (mul_pos zero_lt_two hτ) hN3)) hQpos
  have hA0 : negLogLikSigmaCoeff f F X τ N 0 = (((N : ℝ) - 3) / 2) * σ_hat := by
    simp only [negLogLikSigmaCoeff_def, σ_hat, map_zero, inner_zero_left, inner_zero_right,
      zero_mul, Finset.sum_const_zero, mul_zero, sub_self, zero_add]
    field_simp
    ring
  have hshift : σ_hat = diffusionEstimator (fun t ↦ X (t + 2 * τ)) τ (N - 3) := by
    simp only [σ_hat, diffusionEstimator_def, Nat.cast_sub (le_of_lt hN), Nat.cast_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have ht1 : sampleTime τ (n + 1) + 2 * τ = sampleTime τ (n + 2 + 1) := by
      simp only [sampleTime_def, Int.cast_add, Int.cast_one, Int.cast_ofNat]; ring
    have ht0 : sampleTime τ n + 2 * τ = sampleTime τ (n + 2) := by
      simp only [sampleTime_def, Int.cast_add, Int.cast_ofNat]; ring
    have htm1 : sampleTime τ (n - 1) + 2 * τ = sampleTime τ (n + 1) := by
      simp only [sampleTime_def, Int.cast_sub, Int.cast_add, Int.cast_one]; ring
    have hn1 : n + 1 + 1 = n + 2 := by ring
    simp only [velHalfApprox_def, sub_add_cancel, ht1, ht0, htm1, hn1]
  have hdiff : ∀ σ : ℝ, 0 < σ →
      modifiedNegLogLik f F X τ N 0 σ - modifiedNegLogLik f F X τ N 0 σ_hat =
        (((N : ℝ) - 3) / 2) * ((σ_hat / σ - 1) - Real.log (σ_hat / σ)) := by
    intro σ hσ
    rw [modifiedNegLogLik_eq_coeff_inv_add_log, modifiedNegLogLik_eq_coeff_inv_add_log, hA0,
      Real.log_div hσ_hat_pos.ne' hσ.ne']
    field_simp
    ring
  refine ⟨hσ_hat_pos, hshift, fun σ hσ ↦ ?_, fun σ hσ hne ↦ ?_⟩
  · have hy : 0 < σ_hat / σ := div_pos hσ_hat_pos hσ
    have hlog := Real.log_le_sub_one_of_pos hy
    have hd := hdiff σ hσ
    have hnonneg : 0 ≤ (((N : ℝ) - 3) / 2) * ((σ_hat / σ - 1) - Real.log (σ_hat / σ)) :=
      mul_nonneg hB.le (sub_nonneg.mpr hlog)
    linarith
  · have hy : 0 < σ_hat / σ := div_pos hσ_hat_pos hσ
    have hy1 : σ_hat / σ ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq hσ.ne']
      exact Ne.symm hne
    have hexp := Real.add_one_lt_exp (sub_ne_zero.mpr hy1)
    have hlog_lt : Real.log (σ_hat / σ) < σ_hat / σ - 1 := by
      rw [Real.log_lt_iff_lt_exp hy]
      linarith
    have hd := hdiff σ hσ
    have hpos : 0 < (((N : ℝ) - 3) / 2) * ((σ_hat / σ - 1) - Real.log (σ_hat / σ)) :=
      mul_pos hB (sub_pos.mpr hlog_lt)
    linarith

end ModifiedMLE

end Papers.arxiv_2406_14738
