module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Albrecht, Sebastian Reich, "Parameter
   estimation for partially observed second-order diffusion processes", arXiv:2406.14738 (v1),
   https://arxiv.org/abs/2406.14738. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14738.LinearOUSolutions

import Mathlib.Probability.Independence.Integration

/-!
# Integrated Brownian Moments, Discrete Innovation Convergence, and Standard SGD Bias

This module formalizes the integrated Brownian motion moment formulas, discrete position-only
innovation convergence, and systematic bias analysis for standard discretized stochastic gradient
descent (SGD) from Section 2 of Jan Albrecht and Sebastian Reich, *Parameter estimation for
partially observed second-order diffusion processes* (`arXiv:2406.14738v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2406_14738.integral_sq_integratedBrownian_shift`,
  `Papers.arxiv_2406_14738.integral_sq_const_mul_ib_shift`: second moments of shifted
  integrated Brownian increments.
* `Papers.arxiv_2406_14738.IsBrownianReal.integral_sq_intervalIntegral_sub`,
  `Papers.arxiv_2406_14738.IsBrownianReal.variance_intervalIntegral_sub`,
  `Papers.arxiv_2406_14738.IsBrownianReal.integral_increment_mul_integrated_sub`: variance
  $\tau^3 / 3$ and increment cross-moment $\tau^2 / 2$ of integrated Brownian increments.
* `Papers.arxiv_2406_14738.IsLinearOU.integral_velHalfApprox_sq`,
  `Papers.arxiv_2406_14738.IsLinearOU.velHalfApprox_sq_sub_expectation`,
  `Papers.arxiv_2406_14738.IsLinearOU.integral_standardSGDStepOU_at_zero`,
  `Papers.arxiv_2406_14738.IsLinearOU.standardSGDSum_bias_eq`,
  `Papers.arxiv_2406_14738.IsLinearOU.tendsto_standardSGDSum_bias`: single-step bias
  $\tau\sigma / 2$ and non-vanishing continuum bias $T\sigma / 2$ of standard SGD.
* `Papers.arxiv_2406_14738.discreteInnovSum_eq_telescoping`,
  `Papers.arxiv_2406_14738.IsLinearOU.discreteInnovSum_zero_integral`,
  `Papers.arxiv_2406_14738.IsLinearOU.integral_sq_discreteInnovSum_zero_sub_brownian_le`,
  `Papers.arxiv_2406_14738.IsLinearOU.tendsto_discreteInnovSum_L2`,
  `Papers.arxiv_2406_14738.IsLinearOU.tendsto_discreteInnovSum_general_L2`,
  `Papers.arxiv_2406_14738.IsLinearOU.tendsto_discreteInnovSum_continuousInnovation_L2`:
  telescoping decomposition, unbiasedness at $\theta_\ast = 0$, and $L^2$ convergence of the
  discrete innovation sum $I_N$ to the continuous-time martingale $\sqrt{\sigma}(B_T - B_0)$.

## Source correspondence

* `draft_v1.tex`, Section 2:
  * Eq. (18) (`\label{eq:SGD OU}`, lines 172–178): `IsLinearOU.integral_standardSGDStepOU_at_zero`.
  * Eq. (19) (lines 180–184): `discreteInnovSum_eq_telescoping`,
    `IsLinearOU.discreteInnovSum_zero_integral`,
    `IsLinearOU.integral_sq_discreteInnovSum_zero_sub_brownian_le`,
    `IsLinearOU.tendsto_discreteInnovSum_L2`, `IsLinearOU.tendsto_discreteInnovSum_general_L2`,
    `IsLinearOU.tendsto_discreteInnovSum_continuousInnovation_L2`.
  * Eq. (20) (`\label{eq:sum}`, lines 185–188) and Eqs. (21)–(22) (lines 190–202):
    `IsLinearOU.integral_velHalfApprox_sq`, `IsLinearOU.velHalfApprox_sq_sub_expectation`,
    `IsLinearOU.standardSGDSum_bias_eq`, `IsLinearOU.tendsto_standardSGDSum_bias`.
  * Eq. (26) (lines 231–233): `IsBrownianReal.integral_sq_intervalIntegral_sub`,
    `IsBrownianReal.variance_intervalIntegral_sub`.
  * Eq. (27) (lines 235–239): `IsBrownianReal.integral_increment_mul_integrated_sub`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology InnerProductSpace BigOperators Real

namespace Papers.arxiv_2406_14738

/-! ### Part 1: Integrated Brownian moments on sampling intervals -/

section IntegratedBrownianMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Second moment of a shifted integrated Brownian increment over `[0, τ]`. -/
theorem integral_sq_integratedBrownian_shift {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (t₀ : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ ω, (integratedBrownian (fun s ω' ↦ B (t₀ + s) ω' - B t₀ ω') τ.toNNReal ω) ^ 2 ∂P =
      τ ^ 3 / 3 := by
  have h := (hB.shift t₀).integral_sub_sq_integratedBrownian (zero_le : (0 : ℝ≥0) ≤ τ.toNNReal)
  simp only [integratedBrownian_zero, sub_zero, NNReal.coe_zero, mul_zero, add_zero,
    Real.coe_toNNReal _ hτ] at h
  rw [h]; ring

/-- Second moment of a scaled shifted integrated Brownian increment over `[0, τ]`. -/
theorem integral_sq_const_mul_ib_shift {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (t₀ : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ) (c : ℝ) :
    ∫ ω, (c * integratedBrownian (fun s ω' ↦ B (t₀ + s) ω' - B t₀ ω') τ.toNNReal ω) ^ 2 ∂P =
      c ^ 2 * (τ ^ 3 / 3) := by
  simp_rw [mul_pow, integral_const_mul, integral_sq_integratedBrownian_shift hB t₀ hτ]

/-- Second moment of the integrated Brownian increment over `[t_n, t_{n+1}]`:
$\mathbb{E}[(\int_{t_n}^{t_{n+1}} (B_t - B_{t_n})\,\mathrm{d}t)^2] = \frac{1}{3}\tau^3$. -/
theorem IsBrownianReal.integral_sq_intervalIntegral_sub {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {τ : ℝ} (hτ : 0 ≤ τ) {n : ℤ} (hn : 0 ≤ n) :
    ∫ ω, (∫ t in sampleTime τ n..sampleTime τ (n + 1),
      (B t.toNNReal ω - B (sampleTime τ n).toNNReal ω)) ^ 2 ∂P = τ ^ 3 / 3 := by
  simp_rw [intervalIntegral_sub_eq_integratedBrownian_shift B hτ hn]
  exact integral_sq_integratedBrownian_shift hB (gridTime τ n) hτ

/-- Variance of the integrated Brownian increment over `[t_n, t_{n+1}]`:
$\mathrm{Var}(\int_{t_n}^{t_{n+1}} (B_t - B_{t_n})\,\mathrm{d}t) = \frac{1}{3}\tau^3$. -/
theorem IsBrownianReal.variance_intervalIntegral_sub {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {τ : ℝ} (hτ : 0 ≤ τ) {n : ℤ} (hn : 0 ≤ n) :
    Var[fun ω ↦ ∫ t in sampleTime τ n..sampleTime τ (n + 1),
      (B t.toNNReal ω - B (sampleTime τ n).toNNReal ω); P] = τ ^ 3 / 3 := by
  let Bs : ℝ≥0 → Ω → ℝ := fun s ω ↦ B (gridTime τ n + s) ω - B (gridTime τ n) ω
  have hBs : IsBrownianReal Bs P := hB.shift (gridTime τ n)
  have heq : (fun ω ↦ ∫ t in sampleTime τ n..sampleTime τ (n + 1),
      (B t.toNNReal ω - B (sampleTime τ n).toNNReal ω)) = integratedBrownian Bs τ.toNNReal :=
    funext (intervalIntegral_sub_eq_integratedBrownian_shift B hτ hn)
  rw [heq, variance_eq_integral (hBs.memLp_integratedBrownian τ.toNNReal).aemeasurable,
    hBs.integral_integratedBrownian τ.toNNReal]
  simp only [sub_zero]; rw [← heq]
  exact IsBrownianReal.integral_sq_intervalIntegral_sub hB hτ hn

/-- Cross-moment between a Brownian increment and its integrated increment on `[t_{n-1}, t_n]`:
$\mathbb{E}[(B_{t_n} - B_{t_{n-1}})\int_{t_{n-1}}^{t_n}(B_t - B_{t_{n-1}})\,\mathrm{d}t] =
\frac{1}{2}\tau^2$. -/
theorem IsBrownianReal.integral_increment_mul_integrated_sub {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {τ : ℝ} (hτ : 0 ≤ τ) {n : ℤ} (hn : 1 ≤ n) :
    ∫ ω, (B (sampleTime τ n).toNNReal ω - B (sampleTime τ (n - 1)).toNNReal ω) *
      (∫ t in sampleTime τ (n - 1)..sampleTime τ n,
        (B t.toNNReal ω - B (sampleTime τ (n - 1)).toNNReal ω)) ∂P = τ ^ 2 / 2 := by
  have hnm1 : 0 ≤ n - 1 := by omega
  let Bs : ℝ≥0 → Ω → ℝ := fun s ω ↦ B (gridTime τ (n - 1) + s) ω - B (gridTime τ (n - 1)) ω
  have ht : (sampleTime τ n).toNNReal = gridTime τ (n - 1) + τ.toNNReal := by
    simpa [gridTime_def, sub_add_cancel] using gridTime_add_one hτ hnm1
  have hcongr (ω : Ω) :
      (B (sampleTime τ n).toNNReal ω - B (sampleTime τ (n - 1)).toNNReal ω) *
        (∫ t in sampleTime τ (n - 1)..sampleTime τ n,
          (B t.toNNReal ω - B (sampleTime τ (n - 1)).toNNReal ω)) =
        Bs τ.toNNReal ω * integratedBrownian Bs τ.toNNReal ω := by
    have h1 := intervalIntegral_sub_eq_integratedBrownian_shift B hτ hnm1 ω
    rw [sub_add_cancel] at h1; rw [h1]; dsimp only [Bs]; rw [ht, ← gridTime_def]
  simp_rw [hcongr]
  simpa [Real.coe_toNNReal _ hτ] using
    integral_mul_integratedBrownian (hB.shift (gridTime τ (n - 1))) τ.toNNReal

end IntegratedBrownianMoments

/-! ### Part 2: Systematic bias of standard discrete-time SGD -/

section StandardSGDBias

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Second moment of the half-step finite-difference velocity approximation $\tilde U_{m+1/2}$
for a zero-drift linear OU process:
$\mathbb{E}[\tilde U_{m+1/2}^2] = \mathbb{E}[U_0^2] + m\tau\sigma + \frac{1}{3}\tau\sigma$. -/
theorem IsLinearOU.integral_velHalfApprox_sq {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) (hU0_mem : MemLp (U 0) 2 P)
    (hU0_ind : IndepFun (U 0) (fun ω (t : ℝ≥0) ↦ B t ω - B 0 ω) P) {m : ℤ} (hm : 0 ≤ m) :
    ∫ ω, (velHalfApprox (X · ω) τ m) ^ 2 ∂P =
      (∫ ω, (U 0 ω) ^ 2 ∂P) + (m : ℝ) * τ * σ + τ * σ / 3 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let tm := gridTime τ m; let Bs : ℝ≥0 → Ω → ℝ := fun s ω ↦ B (tm + s) ω - B tm ω
  let C : Ω → ℝ := fun ω ↦ Real.sqrt σ * (B tm ω - B 0 ω)
  let D : Ω → ℝ := fun ω ↦ (Real.sqrt σ / τ) * integratedBrownian Bs τ.toNNReal ω
  have hCm : MemLp C 2 P := (memLp_eval_sub hB tm 0).const_mul (Real.sqrt σ)
  have hDm : MemLp D 2 P :=
    ((hB.shift tm).memLp_integratedBrownian τ.toNNReal).const_mul (Real.sqrt σ / τ)
  have hAC : ∫ ω, U 0 ω * C ω ∂P = 0 := by
    have hind : IndepFun (U 0) C P := (hU0_ind.comp measurable_id
      (measurable_const.mul (measurable_pi_apply tm))).congr .rfl (ae_of_all _ fun _ ↦ rfl)
    have hCm0 : P[C] = 0 := by
      dsimp only [C]
      rw [integral_const_mul, MeasureTheory.integral_sub (hB.toIsPreBrownianReal.integrable_eval _)
          (hB.toIsPreBrownianReal.integrable_eval _), hB.toIsPreBrownianReal.integral_eval,
        hB.toIsPreBrownianReal.integral_eval, sub_self, mul_zero]
    rw [hind.integral_fun_mul_eq_mul_integral hU0_mem.aestronglyMeasurable
      hCm.aestronglyMeasurable, hCm0, mul_zero]
  have hmul : ∀ Y : Ω → ℝ, MemLp Y 2 P →
      (∀ u, IndepFun Y (fun ω ↦ B (tm + u) ω - B tm ω) P) →
      ∫ ω, Y ω * D ω ∂P = 0 := fun Y hY hind ↦ by
    rw [show (fun ω ↦ Y ω * D ω) =
        fun ω ↦ (Real.sqrt σ / τ) * (Y ω * integratedBrownian Bs τ.toNNReal ω) by
          ext ω; dsimp only [D]; ring,
      integral_const_mul, integral_mul_integratedBrownian_shift_eq_zero hB tm _ hY hind, mul_zero]
  have hAD := hmul (U 0) hU0_mem fun u ↦ (hU0_ind.comp measurable_id
    ((measurable_pi_apply (tm + u)).sub (measurable_pi_apply tm))).congr
    .rfl (ae_of_all _ fun _ ↦ by simp)
  have hCD := hmul C hCm fun u ↦ ((hB.toIsPreBrownianReal.indepFun_shift tm).symm.comp
    (measurable_const.mul ((measurable_pi_apply (⟨tm, le_rfl⟩ : Iic tm)).sub
      (measurable_pi_apply (⟨0, (zero_le : (0 : ℝ≥0) ≤ tm)⟩ : Iic tm))))
    (measurable_pi_apply u)).congr (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun _ ↦ rfl)
  have hU0C : ∫ ω, (U 0 ω + C ω) * D ω ∂P = 0 := by
    rw [show (fun ω ↦ (U 0 ω + C ω) * D ω) = fun ω ↦ U 0 ω * D ω + C ω * D ω by ext ω; ring,
      MeasureTheory.integral_add (f := fun ω ↦ U 0 ω * D ω) (g := fun ω ↦ C ω * D ω)
        (hU0_mem.integrable_mul hDm) (hCm.integrable_mul hDm), hAD, hCD, add_zero]
  have hCsq : ∫ ω, (C ω) ^ 2 ∂P = (m : ℝ) * τ * σ := by
    rw [show (fun ω ↦ (C ω) ^ 2) = fun ω ↦ σ * (B tm ω - B 0 ω) ^ 2 by
          ext ω; dsimp only [C]; rw [mul_pow, Real.sq_sqrt hσ],
      integral_const_mul, hB.toIsPreBrownianReal.integral_sub_sq (zero_le : (0 : ℝ≥0) ≤ tm),
      coe_gridTime hτ.le hm, NNReal.coe_zero, sub_zero]; ring
  have hDsq : ∫ ω, (D ω) ^ 2 ∂P = τ * σ / 3 := by
    dsimp only [D]; rw [integral_sq_const_mul_ib_shift hB tm hτ.le, div_pow, Real.sq_sqrt hσ]
    have := hτ.ne'; field_simp
  refine (integral_congr_ae
    (by filter_upwards [velHalfApprox_ae_eq_sum hB hτ hW hOU hm] with ω hω; rw [hω])).trans ?_
  change ∫ ω, ((U 0 + C) ω + D ω) ^ 2 ∂P = _
  rw [integral_add_sq (hU0_mem.add hCm) hDm]
  change (∫ ω, (U 0 ω + C ω) ^ 2 ∂P) + 2 * (∫ ω, (U 0 ω + C ω) * D ω ∂P) +
    (∫ ω, (D ω) ^ 2 ∂P) = _
  rw [integral_add_sq hU0_mem hCm, hAC, hU0C, hCsq, hDsq]; ring

/-- Systematic bias of standard discrete-time SGD at a single step: for a zero-drift linear OU
process driven by Brownian motion `B`,
$\frac{1}{2}\mathbb{E}[(\tilde U_{n+1/2} + \tilde U_{n-1/2})(\tilde U_{n+1/2} - \tilde U_{n-1/2})]
= \frac{\tau\sigma}{2}$. -/
theorem IsLinearOU.velHalfApprox_sq_sub_expectation {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) (hU0_mem : MemLp (U 0) 2 P)
    (hU0_ind : IndepFun (U 0) (fun ω (t : ℝ≥0) ↦ B t ω - B 0 ω) P) {n : ℤ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * ∫ ω, (velHalfApprox (X · ω) τ n + velHalfApprox (X · ω) τ (n - 1)) *
      (velHalfApprox (X · ω) τ n - velHalfApprox (X · ω) τ (n - 1)) ∂P = τ * σ / 2 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [show (fun ω ↦ (velHalfApprox (X · ω) τ n + velHalfApprox (X · ω) τ (n - 1)) *
        (velHalfApprox (X · ω) τ n - velHalfApprox (X · ω) τ (n - 1))) =
      fun ω ↦ (velHalfApprox (X · ω) τ n) ^ 2 - (velHalfApprox (X · ω) τ (n - 1)) ^ 2 by
        ext ω; ring,
    MeasureTheory.integral_sub
      (memLp_velHalfApprox hB hτ hW hOU hU0_mem (by omega)).integrable_sq
      (memLp_velHalfApprox hB hτ hW hOU hU0_mem (by omega)).integrable_sq,
    hOU.integral_velHalfApprox_sq hB hσ hτ hW hU0_mem hU0_ind (by omega : 0 ≤ n),
    hOU.integral_velHalfApprox_sq hB hσ hτ hW hU0_mem hU0_ind (by omega : 0 ≤ n - 1)]
  push_cast; ring

/-- Expected single-step drift of `standardSGDStepOU` evaluated at $\theta = \theta_\ast = 0$:
the standard SGD update incurs a non-zero drift $-\alpha_{t_n}\frac{\tau\sigma}{2}$. -/
theorem IsLinearOU.integral_standardSGDStepOU_at_zero {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) (hU0_mem : MemLp (U 0) 2 P)
    (hU0_ind : IndepFun (U 0) (fun ω (t : ℝ≥0) ↦ B t ω - B 0 ω) P)
    (c₁ c₂ : ℝ) {n : ℤ} (hn : 1 ≤ n) :
    P[fun ω ↦ standardSGDStepOU (X · ω) τ c₁ c₂ n 0] =
      -learningRate c₁ c₂ (sampleTime τ n) * (τ * σ / 2) := by
  have heq : (fun ω ↦ standardSGDStepOU (X · ω) τ c₁ c₂ n 0) =
      fun ω ↦ -learningRate c₁ c₂ (sampleTime τ n) *
        ((1 / 2 : ℝ) * ((velHalfApprox (X · ω) τ n + velHalfApprox (X · ω) τ (n - 1)) *
          (velHalfApprox (X · ω) τ n - velHalfApprox (X · ω) τ (n - 1)))) := by
    ext ω; simp only [standardSGDStepOU_def, velCenteredApprox_def, smul_eq_mul]; ring
  rw [heq, integral_const_mul, integral_const_mul,
    hOU.velHalfApprox_sq_sub_expectation hB hσ hτ hW hU0_mem hU0_ind hn]

/-- Finite-horizon cumulative bias of the standard SGD sum at $\theta_n = \theta_\ast = 0$:
summing from $n = 1$ to $N - 1$ gives exact expectation $\frac{(N - 1)\tau\sigma}{2}$. -/
theorem IsLinearOU.standardSGDSum_bias_eq {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) (hU0_mem : MemLp (U 0) 2 P)
    (hU0_ind : IndepFun (U 0) (fun ω (t : ℝ≥0) ↦ B t ω - B 0 ω) P) {N : ℕ} (hN : 1 ≤ N) :
    P[fun ω ↦ (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1),
      (X (sampleTime τ (n + 1)) ω - X (sampleTime τ (n - 1)) ω) *
        ((X (sampleTime τ (n + 1)) ω - 2 * X (sampleTime τ n) ω + X (sampleTime τ (n - 1)) ω) /
          τ ^ 2)] = ((N : ℝ) - 1) * τ * σ / 2 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let f (n : ℤ) (ω : Ω) : ℝ :=
    (1 / 2 : ℝ) * ((velHalfApprox (X · ω) τ n + velHalfApprox (X · ω) τ (n - 1)) *
      (velHalfApprox (X · ω) τ n - velHalfApprox (X · ω) τ (n - 1)))
  have hterm (n : ℤ) (ω : Ω) :
      (1 / 2 : ℝ) * ((X (sampleTime τ (n + 1)) ω - X (sampleTime τ (n - 1)) ω) *
        ((X (sampleTime τ (n + 1)) ω - 2 * X (sampleTime τ n) ω +
          X (sampleTime τ (n - 1)) ω) / τ ^ 2)) = f n ω := by
    simp only [f, velHalfApprox_def, smul_eq_mul, sub_add_cancel]; have := hτ.ne'; field_simp; ring
  have hint (n : ℤ) (hn : n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1)) : Integrable (f n) P := by
    have hn1 := (Finset.mem_Icc.mp hn).1
    exact (((memLp_velHalfApprox hB hτ hW hOU hU0_mem (by omega)).add
      (memLp_velHalfApprox hB hτ hW hOU hU0_mem (by omega))).integrable_mul
      ((memLp_velHalfApprox hB hτ hW hOU hU0_mem (by omega)).sub
        (memLp_velHalfApprox hB hτ hW hOU hU0_mem (by omega)))).const_mul _
  have hsum : ∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), P[f n] =
      ∑ _n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), (τ * σ / 2) :=
    Finset.sum_congr rfl fun n hn ↦ by
      dsimp only [f]; rw [integral_const_mul]
      exact hOU.velHalfApprox_sq_sub_expectation hB hσ hτ hW hU0_mem hU0_ind
        (Finset.mem_Icc.mp hn).1
  rw [show (fun ω ↦ (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1),
        (X (sampleTime τ (n + 1)) ω - X (sampleTime τ (n - 1)) ω) *
          ((X (sampleTime τ (n + 1)) ω - 2 * X (sampleTime τ n) ω +
            X (sampleTime τ (n - 1)) ω) / τ ^ 2)) =
      fun ω ↦ ∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), f n ω by
      ext ω; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ hterm n ω,
    integral_finsetSum (Finset.Icc (1 : ℤ) ((N : ℤ) - 1)) hint, hsum, Finset.sum_const,
    Int.card_Icc, show (N : ℤ) - 1 + 1 - 1 = ((N - 1 : ℕ) : ℤ) by omega, Int.toNat_natCast,
    nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
  ring

/-- Non-vanishing continuum bias of standard SGD as $\tau = T / N \to 0$: for fixed $T > 0$ and
$\sigma > 0$, the expected standard SGD score sum converges to $T\sigma / 2 \ne 0$ as
$N \to \infty$. -/
theorem IsLinearOU.tendsto_standardSGDSum_bias {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) (hU0_mem : MemLp (U 0) 2 P)
    (hU0_ind : IndepFun (U 0) (fun ω (t : ℝ≥0) ↦ B t ω - B 0 ω) P) :
    Tendsto (fun N : ℕ ↦
      let τ := T / (N : ℝ)
      P[fun ω ↦ (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1),
        (X (sampleTime τ (n + 1)) ω - X (sampleTime τ (n - 1)) ω) *
          ((X (sampleTime τ (n + 1)) ω - 2 * X (sampleTime τ n) ω +
            X (sampleTime τ (n - 1)) ω) / τ ^ 2)])
      atTop (𝓝 (T * σ / 2)) := by
  refine (tendsto_congr' (f₂ := fun N : ℕ ↦ (1 - 1 / (N : ℝ)) * (T * σ / 2)) ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only
    rw [hOU.standardSGDSum_bias_eq hB hσ.le (div_pos hT hNp) hW hU0_mem hU0_ind hN]
    have hNe : (N : ℝ) ≠ 0 := hNp.ne'; field_simp
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).mul_const _

end StandardSGDBias

/-! ### Part 3: Discrete position-only innovation sum and continuum martingale limit -/

section DiscreteInnovationSum

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Algebraic telescoping identity for the discrete innovation sum `discreteInnovSum` at constant
parameter $\theta_n \equiv \theta_c$: for $N \ge 1$ and $\tau \ne 0$,
$I_N = (\tilde U_{N-1/2} - \tilde U_{1/2}) +
\frac{\theta_c}{2}\big((X_{t_N} + X_{t_{N-1}}) - (X_{t_1} + X_{t_0})\big)$. -/
theorem discreteInnovSum_eq_telescoping (X : ℝ → ℝ) (θ_c : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) :
    discreteInnovSum X (fun _ ↦ θ_c) τ N =
      (velHalfApprox X τ ((N : ℤ) - 1) - velHalfApprox X τ 0) +
        (θ_c / 2) * ((X (sampleTime τ N) + X (sampleTime τ ((N : ℤ) - 1))) -
          (X (sampleTime τ 1) + X (sampleTime τ 0))) := by
  let m : ℕ := N - 1; have hmN : (m : ℤ) = (N : ℤ) - 1 := by omega
  have hm1 : ((m : ℤ) + 1) = (N : ℤ) := by omega
  have hIcc : Finset.Icc (1 : ℤ) ((N : ℤ) - 1) =
      (Finset.range m).image (fun j : ℕ ↦ (j : ℤ) + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨(x - 1).toNat, by omega, by omega⟩, fun ⟨_, _, hjx⟩ ↦ by subst hjx; omega⟩
  have hterm (n : ℤ) :
      ((X (sampleTime τ (n + 1)) - 2 * X (sampleTime τ n) + X (sampleTime τ (n - 1))) / τ ^ 2 +
        (θ_c / 2) * ((X (sampleTime τ (n + 1)) - X (sampleTime τ (n - 1))) / τ)) * τ =
      (velHalfApprox X τ n - velHalfApprox X τ (n - 1)) +
        (θ_c / 2) * ((X (sampleTime τ (n + 1)) + X (sampleTime τ n)) -
          (X (sampleTime τ n) + X (sampleTime τ (n - 1)))) := by
    simp only [velHalfApprox_def, smul_eq_mul, sub_add_cancel]; field_simp; ring
  rw [discreteInnovSum_def, Finset.sum_congr rfl fun n _ ↦ hterm n, hIcc,
    Finset.sum_image fun a _ b _ h ↦ Int.natCast_inj.mp (add_right_cancel h),
    Finset.sum_add_distrib]
  simp_rw [add_sub_cancel_right, ← Finset.mul_sum]
  have hs1 : ∑ j ∈ Finset.range m, (velHalfApprox X τ ((j : ℤ) + 1) -
      velHalfApprox X τ (j : ℤ)) = velHalfApprox X τ ((N : ℤ) - 1) - velHalfApprox X τ 0 := by
    simpa [hmN] using Finset.sum_range_sub (fun j : ℕ ↦ velHalfApprox X τ (j : ℤ)) m
  have hs2 : ∑ j ∈ Finset.range m, (X (sampleTime τ ((j : ℤ) + 1 + 1)) +
      X (sampleTime τ ((j : ℤ) + 1)) - (X (sampleTime τ ((j : ℤ) + 1)) +
        X (sampleTime τ (j : ℤ)))) = (X (sampleTime τ N) + X (sampleTime τ ((N : ℤ) - 1))) -
      (X (sampleTime τ 1) + X (sampleTime τ 0)) := by
    simpa [hmN, hm1] using Finset.sum_range_sub
      (fun j : ℕ ↦ X (sampleTime τ ((j : ℤ) + 1)) + X (sampleTime τ (j : ℤ))) m
  rw [hs1, hs2]

private lemma discreteInnovSum_zero_ae_eq {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {N : ℕ} (hN : 1 ≤ N) :
    (fun ω ↦ discreteInnovSum (X · ω) (fun _ ↦ 0) τ N) =ᵐ[P]
      fun ω ↦ Real.sqrt σ * (B (gridTime τ ((N : ℤ) - 1)) ω - B 0 ω) +
        (Real.sqrt σ / τ) *
          (integratedBrownian
            (fun s ω' ↦ B (gridTime τ ((N : ℤ) - 1) + s) ω' - B (gridTime τ ((N : ℤ) - 1)) ω')
            τ.toNNReal ω -
           integratedBrownian
            (fun s ω' ↦ B (gridTime τ 0 + s) ω' - B (gridTime τ 0) ω') τ.toNNReal ω) := by
  filter_upwards [velHalfApprox_ae_eq_sum hB hτ hW hOU (by omega : 0 ≤ (N : ℤ) - 1),
    velHalfApprox_ae_eq_sum hB hτ hW hOU le_rfl] with ω hN1 h0
  rw [discreteInnovSum_eq_telescoping _ 0 hτ.ne' hN, hN1, h0, gridTime_zero, sub_self]; ring

/-- At $\theta_\ast = 0$ and $\theta \equiv 0$, the discrete position-only innovation sum
$I_N$ has exact zero expectation for every $N \ge 1$ and $\tau > 0$. -/
theorem IsLinearOU.discreteInnovSum_zero_integral {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {N : ℕ} (hN : 1 ≤ N) :
    P[fun ω ↦ discreteInnovSum (X · ω) (fun _ ↦ 0) τ N] = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let A : Ω → ℝ := fun ω ↦ Real.sqrt σ * (B (gridTime τ ((N : ℤ) - 1)) ω - B 0 ω)
  let C := integratedBrownian
    (fun s ω' ↦ B (gridTime τ ((N : ℤ) - 1) + s) ω' - B (gridTime τ ((N : ℤ) - 1)) ω') τ.toNNReal
  let D := integratedBrownian
    (fun s ω' ↦ B (gridTime τ 0 + s) ω' - B (gridTime τ 0) ω') τ.toNNReal
  have hAm : Integrable A P :=
    ((memLp_eval_sub hB (gridTime τ ((N : ℤ) - 1)) 0).const_mul _).integrable one_le_two
  have hCm : Integrable C P :=
    ((hB.shift (gridTime τ ((N : ℤ) - 1))).memLp_integratedBrownian _).integrable one_le_two
  have hDm : Integrable D P :=
    ((hB.shift (gridTime τ 0)).memLp_integratedBrownian _).integrable one_le_two
  have hA0 : P[A] = 0 := by
    dsimp only [A]
    rw [integral_const_mul,
      MeasureTheory.integral_sub (hB.toIsPreBrownianReal.integrable_eval _)
        (hB.toIsPreBrownianReal.integrable_eval _),
      hB.toIsPreBrownianReal.integral_eval, hB.toIsPreBrownianReal.integral_eval, sub_self,
      mul_zero]
  rw [integral_congr_ae (discreteInnovSum_zero_ae_eq hB hτ hW hOU hN),
    MeasureTheory.integral_add (f := A) (g := fun ω ↦ (Real.sqrt σ / τ) * (C ω - D ω))
      hAm ((hCm.sub hDm).const_mul _),
    hA0, zero_add, integral_const_mul, MeasureTheory.integral_sub (f := C) (g := D) hCm hDm,
    (hB.shift (gridTime τ ((N : ℤ) - 1))).integral_integratedBrownian _,
    (hB.shift (gridTime τ 0)).integral_integratedBrownian _, sub_self, mul_zero]

private noncomputable def innovBrownianError (B : ℝ≥0 → Ω → ℝ) (σ T : ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  let τ : ℝ := T / (N : ℝ)
  (-Real.sqrt σ) * (B (gridTime τ N) ω - B (gridTime τ ((N : ℤ) - 1)) ω) +
    (Real.sqrt σ / τ) *
      (integratedBrownian
        (fun s ω' ↦ B (gridTime τ ((N : ℤ) - 1) + s) ω' - B (gridTime τ ((N : ℤ) - 1)) ω')
        τ.toNNReal ω -
       integratedBrownian
        (fun s ω' ↦ B (gridTime τ 0 + s) ω' - B (gridTime τ 0) ω') τ.toNNReal ω)

private lemma memLp_innovBrownianError {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (σ T : ℝ) (N : ℕ) :
    MemLp (innovBrownianError B σ T N) 2 P := by
  let τ : ℝ := T / (N : ℝ)
  exact (((memLp_eval_sub hB (gridTime τ N) (gridTime τ ((N : ℤ) - 1))).const_mul _).add
    ((((hB.shift (gridTime τ ((N : ℤ) - 1))).memLp_integratedBrownian τ.toNNReal).sub
      ((hB.shift (gridTime τ 0)).memLp_integratedBrownian τ.toNNReal)).const_mul _)).ae_eq
    (ae_of_all _ fun _ ↦ by
      dsimp only [innovBrownianError, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul])

private lemma integral_sq_innovBrownianError_le {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (σ : ℝ) {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, (innovBrownianError B σ T N ω) ^ 2 ∂P ≤
      (14 / 3 : ℝ) * (Real.sqrt σ) ^ 2 * (T / (N : ℝ)) := by
  let τ : ℝ := T / (N : ℝ); have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hτ : 0 < τ := div_pos hT hNp
  let tN := gridTime τ N; let tNm1 := gridTime τ ((N : ℤ) - 1)
  let A : Ω → ℝ := fun ω ↦ (-Real.sqrt σ) * (B tN ω - B tNm1 ω)
  let C : Ω → ℝ := fun ω ↦ (Real.sqrt σ / τ) *
    integratedBrownian (fun s ω' ↦ B (tNm1 + s) ω' - B tNm1 ω') τ.toNNReal ω
  let D : Ω → ℝ := fun ω ↦ (Real.sqrt σ / τ) *
    integratedBrownian (fun s ω' ↦ B (gridTime τ 0 + s) ω' - B (gridTime τ 0) ω') τ.toNNReal ω
  have hAm : MemLp A 2 P := (memLp_eval_sub hB tN tNm1).const_mul _
  have hCm : MemLp C 2 P :=
    ((hB.shift tNm1).memLp_integratedBrownian τ.toNNReal).const_mul (Real.sqrt σ / τ)
  have hDm : MemLp D 2 P :=
    ((hB.shift (gridTime τ 0)).memLp_integratedBrownian τ.toNNReal).const_mul (Real.sqrt σ / τ)
  have htNm1_le : tNm1 ≤ tN := by
    rw [← NNReal.coe_le_coe, coe_gridTime hτ.le (by omega), coe_gridTime hτ.le (by omega)]
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hτ.le
  have hAsq : ∫ ω, (A ω) ^ 2 ∂P = (Real.sqrt σ) ^ 2 * τ := by
    rw [show (fun ω ↦ (A ω) ^ 2) = fun ω ↦ (Real.sqrt σ) ^ 2 * (B tN ω - B tNm1 ω) ^ 2 by
          ext ω; dsimp only [A]; ring,
      integral_const_mul, hB.toIsPreBrownianReal.integral_sub_sq htNm1_le,
      coe_gridTime hτ.le (by omega), coe_gridTime hτ.le (by omega)]
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]; ring
  have hCsq : ∫ ω, (C ω) ^ 2 ∂P = (Real.sqrt σ) ^ 2 * τ / 3 := by
    dsimp only [C]; rw [integral_sq_const_mul_ib_shift hB tNm1 hτ.le, div_pow]
    have := hτ.ne'; field_simp
  have hDsq : ∫ ω, (D ω) ^ 2 ∂P = (Real.sqrt σ) ^ 2 * τ / 3 := by
    dsimp only [D]; rw [integral_sq_const_mul_ib_shift hB (gridTime τ 0) hτ.le, div_pow]
    have := hτ.ne'; field_simp
  have hCD := integral_add_two_sq_le hCm hDm.neg
  simp only [Pi.neg_apply, neg_sq, ← sub_eq_add_neg] at hCD
  have htot := integral_add_two_sq_le hAm (hCm.sub hDm)
  rw [show innovBrownianError B σ T N = fun ω ↦ A ω + (C ω - D ω) by
    ext ω; dsimp only [innovBrownianError, A, C, D, tN, tNm1, τ]; ring]
  simp only [Pi.sub_apply] at htot; linarith

private lemma integral_sq_discreteInnovSum_zero_sub_brownian_le_sqrt {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {σ T : ℝ} (hT : 0 < T)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, (discreteInnovSum (X · ω) (fun _ ↦ 0) (T / (N : ℝ)) N -
      Real.sqrt σ * (B T.toNNReal ω - B 0 ω)) ^ 2 ∂P ≤
        (14 / 3 : ℝ) * (Real.sqrt σ) ^ 2 * (T / (N : ℝ)) := by
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg : gridTime (T / (N : ℝ)) N = T.toNNReal := NNReal.eq <| by
    rw [coe_gridTime (div_pos hT hNp).le (by omega), Real.coe_toNNReal T hT.le, Int.cast_natCast,
      mul_div_cancel₀ _ hNp.ne']
  have hae : (fun ω ↦ (discreteInnovSum (X · ω) (fun _ ↦ 0) (T / (N : ℝ)) N -
      Real.sqrt σ * (B T.toNNReal ω - B 0 ω)) ^ 2) =ᵐ[P]
      fun ω ↦ (innovBrownianError B σ T N ω) ^ 2 := by
    filter_upwards [discreteInnovSum_zero_ae_eq hB (div_pos hT hNp) hW hOU hN] with ω hω
    rw [hω]; dsimp only [innovBrownianError]; rw [hg]; ring_nf
  rw [integral_congr_ae hae]; exact integral_sq_innovBrownianError_le hB σ hT hN

/-- Quantitative $O(T / N)$ $L^2$-convergence bound for the zero-drift discrete innovation sum:
for $\theta_\ast = 0$, $\sigma \ge 0$, $T > 0$, $N \ge 1$, and $\tau = T / N$,
$\mathbb{E}[(I_N - \sqrt{\sigma}(B_T - B_0))^2] \le \frac{14}{3}\sigma\frac{T}{N}$. -/
theorem IsLinearOU.integral_sq_discreteInnovSum_zero_sub_brownian_le {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {σ T : ℝ} (hσ : 0 ≤ σ) (hT : 0 < T)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, (discreteInnovSum (X · ω) (fun _ ↦ 0) (T / (N : ℝ)) N -
      Real.sqrt σ * (B T.toNNReal ω - B 0 ω)) ^ 2 ∂P ≤
        (14 / 3 : ℝ) * σ * (T / (N : ℝ)) := by
  simpa [Real.sq_sqrt hσ] using
    integral_sq_discreteInnovSum_zero_sub_brownian_le_sqrt hB hT hW hOU hN

/-- $L^2$ convergence of the discrete innovation sum $I_N$ at $\theta_\ast = 0$ and
$\theta \equiv 0$ to $\sqrt{\sigma}(B_T - B_0)$ as $\tau = T / N \to 0$. -/
theorem IsLinearOU.tendsto_discreteInnovSum_L2 {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ T : ℝ} (hT : 0 < T)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) :
    Tendsto (fun N : ℕ ↦
      ∫ ω, (discreteInnovSum (X · ω) (fun _ ↦ 0) (T / (N : ℝ)) N -
        Real.sqrt σ * (B T.toNNReal ω - B 0 ω)) ^ 2 ∂P) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ ↦ ((14 / 3 : ℝ) * (Real.sqrt σ) ^ 2 * T) / (N : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  simpa only [mul_div_assoc'] using
    integral_sq_discreteInnovSum_zero_sub_brownian_le_sqrt hB hT hW hOU hN

/-- Elementary Cauchy–Schwarz bound on an interval integral. -/
private lemma sq_intervalIntegral_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf1 : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun u ↦ (f u) ^ 2) volume a b) :
    (∫ u in a..b, f u) ^ 2 ≤ (b - a) * ∫ u in a..b, (f u) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hl : 0 < b - a := sub_pos.mpr hlt; let c : ℝ := (∫ u in a..b, f u) / (b - a)
  have hnn : 0 ≤ ∫ u in a..b, (f u - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  rw [show (fun u : ℝ ↦ (f u - c) ^ 2) = fun u ↦ ((f u) ^ 2 - (2 * c) * f u) + c ^ 2 by
        ext u; ring,
    intervalIntegral.integral_add (hf2.sub (hf1.const_mul (2 * c))) intervalIntegrable_const,
    intervalIntegral.integral_sub hf2 (hf1.const_mul (2 * c)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnn
  have hc : c * (b - a) = ∫ u in a..b, f u := div_mul_cancel₀ _ hl.ne'
  have h1 := mul_nonneg hl.le hnn
  have h2 : (b - a) * (((∫ u in a..b, (f u) ^ 2) - 2 * c * (∫ u in a..b, f u)) +
      c ^ 2 * (b - a)) = (b - a) * (∫ u in a..b, (f u) ^ 2) - (∫ u in a..b, f u) ^ 2 := by
    calc _ = (b - a) * (∫ u in a..b, (f u) ^ 2) - 2 * (c * (b - a)) * (∫ u in a..b, f u) +
          (c * (b - a)) ^ 2 := by ring
      _ = _ := by rw [hc]; ring
  linarith

private lemma abs_doubleIntegral_le {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    |∫ s in a..b, ∫ r in a..s, f r| ≤ (b - a) * ∫ r in a..b, |f r| ∧
      |∫ s in a..b, ∫ r in s..b, f r| ≤ (b - a) * ∫ r in a..b, |f r| := by
  have h1 (g : ℝ → ℝ) (hg : Continuous g) (hbd : ∀ s ∈ Icc a b, |g s| ≤ ∫ r in a..b, |f r|) :
      |∫ s in a..b, g s| ≤ (b - a) * ∫ r in a..b, |f r| := by
    have ho : |∫ s in a..b, g s| ≤ ∫ s in a..b, |g s| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := g) hab
    refine ho.trans ((intervalIntegral.integral_mono_on hab (hg.abs.intervalIntegrable a b)
      intervalIntegrable_const hbd).trans_eq ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hprim := intervalIntegral.continuous_primitive (μ := volume)
    (fun x y ↦ hf.intervalIntegrable x y)
  have hadj (s : ℝ) : (∫ r in a..s, |f r|) + (∫ r in s..b, |f r|) = ∫ r in a..b, |f r| :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.abs.intervalIntegrable a s) (hf.abs.intervalIntegrable s b)
  have hnn (u v : ℝ) (huv : u ≤ v) : 0 ≤ ∫ r in u..v, |f r| :=
    intervalIntegral.integral_nonneg huv fun _ _ ↦ abs_nonneg _
  refine ⟨h1 _ (hprim a) fun s hs ↦ ?_, h1 _ ((hprim b).neg.congr fun s ↦ by
      simp only [Pi.neg_apply]; exact (intervalIntegral.integral_symm b s).symm) fun s hs ↦ ?_⟩
  · have hns : |∫ r in a..s, f r| ≤ ∫ r in a..s, |f r| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) hs.1
    linarith [hadj s, hnn s b hs.2]
  · have hns : |∫ r in s..b, f r| ≤ ∫ r in s..b, |f r| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) hs.2
    linarith [hadj s, hnn a s hs.1]

private noncomputable def innovDriftError (θ_star : ℝ) (U : ℝ → Ω → ℝ)
    (τ : ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (θ_star / τ) * (∫ s in sampleTime τ ((N : ℤ) - 1)..sampleTime τ N,
      ∫ r in s..sampleTime τ N, U r ω) +
    (θ_star / τ) * (∫ s in sampleTime τ 0..sampleTime τ 1,
      ∫ r in sampleTime τ 0..s, U r ω) -
    (θ_star / 2) * ((∫ r in sampleTime τ ((N : ℤ) - 1)..sampleTime τ N, U r ω) +
      (∫ r in sampleTime τ 0..sampleTime τ 1, U r ω))

private lemma discreteInnovSum_general_ae_eq {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {θ_star σ T : ℝ} (hT : 0 < T)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU θ_star σ W X U) (hUc : ∀ ω, Continuous (U · ω))
    {N : ℕ} (hN : 1 ≤ N) :
    (fun ω ↦ discreteInnovSum (X · ω) (fun _ ↦ θ_star) (T / (N : ℝ)) N -
      Real.sqrt σ * (B T.toNNReal ω - B 0 ω)) =ᵐ[P]
      fun ω ↦ innovBrownianError B σ T N ω + innovDriftError θ_star U (T / (N : ℝ)) N ω := by
  let τ : ℝ := T / (N : ℝ); have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hτ : 0 < τ := div_pos hT hNp
  let t₀ := sampleTime τ 0; let t₁ := sampleTime τ 1
  let tₙ₁ := sampleTime τ ((N : ℤ) - 1); let tₙ := sampleTime τ N
  have ht0 : t₀ = 0 := sampleTime_zero τ
  have htN : tₙ = T := by simp only [tₙ, sampleTime_def, τ, Int.cast_natCast]; field_simp
  have htₙ₁0 : 0 ≤ tₙ₁ := sampleTime_nonneg hτ.le (by omega)
  have ht1 : t₁ - t₀ = τ := by
    have h1 := sampleTime_add_one τ 0; rw [zero_add] at h1; linarith
  have htₙ : tₙ - tₙ₁ = τ := by
    have h1 := sampleTime_add_one τ ((N : ℤ) - 1); rw [sub_add_cancel] at h1; linarith
  filter_upwards [hB.cont] with ω hBc
  have hB_int (a b : ℝ) := (continuous_toNNReal_comp hBc).intervalIntegrable (μ := volume) a b
  have hU_int (a b : ℝ) := (hUc ω).intervalIntegrable (μ := volume) a b
  have hUconst {a b : ℝ} (hab : b - a = τ) (c : ℝ) : c = (1 / τ) * ∫ _s in a..b, c := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hab]; have := hτ.ne'; field_simp
  have hinn : Real.sqrt σ * (B T.toNNReal ω - B 0 ω) =
      U tₙ ω - U 0 ω + θ_star * ∫ r in (0 : ℝ)..tₙ, U r ω := by
    have hci := continuousInnovation_eq_of_isLinearOU hOU ω hT.le
      ((hU_int 0 T).const_mul θ_star) (hU_int 0 T)
    have hce := continuousInnovation_eq_of_eq_theta_star (θ := fun _ ↦ θ_star)
      (θ_star := θ_star) (σ := σ) (U := (U · ω)) (W := (W · ω)) (t := T) (fun _ _ ↦ rfl)
    rw [hW, hW, Real.toNNReal_zero] at hce
    rw [← hce, ← hci, htN, intervalIntegral.integral_const_mul]
  have hUR_id : velHalfApprox (X · ω) τ ((N : ℤ) - 1) - U tₙ ω =
      (θ_star / τ) * (∫ s in tₙ₁..tₙ, ∫ r in s..tₙ, U r ω) -
        Real.sqrt σ * (B (gridTime τ N) ω - B (gridTime τ ((N : ℤ) - 1)) ω) +
        (Real.sqrt σ / τ) * integratedBrownian (fun s ω' ↦
          B (gridTime τ ((N : ℤ) - 1) + s) ω' - B (gridTime τ ((N : ℤ) - 1)) ω')
          τ.toNNReal ω := by
    have hvN : velHalfApprox (X · ω) τ ((N : ℤ) - 1) = (1 / τ) * ∫ s in tₙ₁..tₙ, U s ω := by
      simpa [tₙ₁, tₙ, sub_add_cancel] using
        hOU.velHalfApprox_eq_timeAverage hτ.le (by omega : 0 ≤ (N : ℤ) - 1) ω
    have hprimR : Continuous (fun s ↦ ∫ r in s..tₙ, U r ω) :=
      (intervalIntegral.continuous_primitive (μ := volume) hU_int tₙ).neg.congr
        fun s ↦ by simp only [Pi.neg_apply]; exact (intervalIntegral.integral_symm tₙ s).symm
    have hcongrR : (∫ s in tₙ₁..tₙ, (U s ω - U tₙ ω)) =
        ∫ s in tₙ₁..tₙ, (θ_star * (∫ r in s..tₙ, U r ω) -
          Real.sqrt σ * (B tₙ.toNNReal ω - B s.toNNReal ω)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le (by linarith : tₙ₁ ≤ tₙ)] at hs
        have hu := ((isLinearOU_def θ_star σ W X U).mp hOU ω s tₙ (htₙ₁0.trans hs.1) hs.2).2
        rw [hW, hW] at hu; linarith
    have hBsub : (∫ s in tₙ₁..tₙ, (B tₙ.toNNReal ω - B s.toNNReal ω)) =
        τ * (B tₙ.toNNReal ω - B tₙ₁.toNNReal ω) - integratedBrownian (fun s ω' ↦
          B (gridTime τ ((N : ℤ) - 1) + s) ω' - B (gridTime τ ((N : ℤ) - 1)) ω') τ.toNNReal ω := by
      have hib := intervalIntegral_sub_eq_integratedBrownian_shift B hτ.le
        (by omega : 0 ≤ (N : ℤ) - 1) ω
      rw [sub_add_cancel] at hib
      rw [intervalIntegral.integral_congr (g := fun s ↦ (B tₙ.toNNReal ω - B tₙ₁.toNNReal ω) -
          (B s.toNNReal ω - B tₙ₁.toNNReal ω)) (fun _ _ ↦ by ring),
        intervalIntegral.integral_sub intervalIntegrable_const
          ((hB_int _ _).sub intervalIntegrable_const),
        intervalIntegral.integral_const, smul_eq_mul, htₙ, hib]
    rw [hvN]; nth_rw 1 [hUconst htₙ (U tₙ ω)]; rw [← mul_sub,
      ← intervalIntegral.integral_sub (hU_int _ _) intervalIntegrable_const, hcongrR,
      intervalIntegral.integral_sub ((hprimR.intervalIntegrable _ _).const_mul _)
        ((intervalIntegrable_const.sub (hB_int _ _)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hBsub,
      gridTime_def, gridTime_def]
    dsimp only [tₙ, tₙ₁]; have := hτ.ne'; field_simp; ring
  have hUL_id : -(velHalfApprox (X · ω) τ 0 - U 0 ω) =
      (θ_star / τ) * (∫ s in t₀..t₁, ∫ r in t₀..s, U r ω) -
        (Real.sqrt σ / τ) * integratedBrownian
          (fun s ω' ↦ B (gridTime τ 0 + s) ω' - B (gridTime τ 0) ω') τ.toNNReal ω := by
    have hv0 : velHalfApprox (X · ω) τ 0 = (1 / τ) * ∫ s in t₀..t₁, U s ω := by
      simpa [t₀, t₁] using hOU.velHalfApprox_eq_timeAverage hτ.le le_rfl ω
    have hcongrL : (∫ s in t₀..t₁, (U s ω - U 0 ω)) =
        ∫ s in t₀..t₁, (-θ_star * (∫ r in t₀..s, U r ω) +
          Real.sqrt σ * (B s.toNNReal ω - B t₀.toNNReal ω)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le (by linarith [ht0] : t₀ ≤ t₁)] at hs
        have hu := ((isLinearOU_def θ_star σ W X U).mp hOU ω 0 s le_rfl (by linarith [ht0, hs.1])).2
        rw [hW, hW, Real.toNNReal_zero] at hu; rw [ht0, Real.toNNReal_zero]; linarith
    have hBhib : (∫ x in t₀..t₁, (B x.toNNReal ω - B t₀.toNNReal ω)) =
        integratedBrownian (fun s ω' ↦ B (gridTime τ 0 + s) ω' - B (gridTime τ 0) ω')
          τ.toNNReal ω := by
      have hib := intervalIntegral_sub_eq_integratedBrownian_shift B hτ.le le_rfl ω
      rw [zero_add] at hib; simpa [t₀, t₁] using hib
    rw [hv0]; nth_rw 1 [hUconst ht1 (U 0 ω)]; rw [← mul_sub,
      ← intervalIntegral.integral_sub (hU_int _ _) intervalIntegrable_const, hcongrL,
      intervalIntegral.integral_add
        (((intervalIntegral.continuous_primitive (μ := volume) hU_int t₀).intervalIntegrable _
          _).const_mul _) (((hB_int _ _).sub intervalIntegrable_const).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hBhib]
    have := hτ.ne'; field_simp; ring
  have hXtot : X tₙ ω - X t₀ ω = ∫ r in (0 : ℝ)..tₙ, U r ω := by
    simpa [ht0] using ((isLinearOU_def θ_star σ W X U).mp hOU ω 0 tₙ le_rfl (by linarith)).1
  have hXR := ((isLinearOU_def θ_star σ W X U).mp hOU ω tₙ₁ tₙ htₙ₁0 (by linarith)).1
  have hXL := ((isLinearOU_def θ_star σ W X U).mp hOU ω t₀ t₁ (by linarith [ht0]) (by linarith)).1
  have hXcomb : (θ_star / 2) * ((X tₙ ω + X tₙ₁ ω) - (X t₁ ω + X t₀ ω)) -
      θ_star * ∫ r in (0 : ℝ)..tₙ, U r ω =
      -(θ_star / 2) * ((∫ r in tₙ₁..tₙ, U r ω) + (∫ r in t₀..t₁, U r ω)) := by
    rw [show (X tₙ ω + X tₙ₁ ω) - (X t₁ ω + X t₀ ω) =
        2 * (X tₙ ω - X t₀ ω) - (X tₙ ω - X tₙ₁ ω) - (X t₁ ω - X t₀ ω) by ring,
      hXtot, hXR, hXL]; ring
  rw [discreteInnovSum_eq_telescoping _ θ_star hτ.ne' hN, hinn,
    show (velHalfApprox (X · ω) τ ((N : ℤ) - 1) - velHalfApprox (X · ω) τ 0) +
        (θ_star / 2) * ((X tₙ ω + X tₙ₁ ω) - (X t₁ ω + X t₀ ω)) -
        (U tₙ ω - U 0 ω + θ_star * ∫ r in (0 : ℝ)..tₙ, U r ω) =
      (velHalfApprox (X · ω) τ ((N : ℤ) - 1) - U tₙ ω) +
        (-(velHalfApprox (X · ω) τ 0 - U 0 ω)) +
        ((θ_star / 2) * ((X tₙ ω + X tₙ₁ ω) - (X t₁ ω + X t₀ ω)) -
          θ_star * ∫ r in (0 : ℝ)..tₙ, U r ω) by ring,
    hUR_id, hUL_id, hXcomb]
  dsimp only [innovBrownianError, innovDriftError, τ, t₀, t₁, tₙ₁, tₙ]; ring

private lemma integral_sq_intervalIntegral_U_le {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℝ → Ω → ℝ} {T M_U a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    (hU_bound : ∀ u ∈ Ioc (0 : ℝ) T, ∫ ω, (U u ω) ^ 2 ∂P ≤ M_U) :
    Integrable (fun ω ↦ ∫ r in a..b, (U r ω) ^ 2 ∂volume) P ∧
      ∫ ω, (∫ r in a..b, (U r ω) ^ 2 ∂volume) ∂P ≤ M_U * (b - a) := by
  have hsub : Ioc a b ⊆ Ioc 0 T := Ioc_subset_Ioc ha hb
  have hUab := hU_int.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  refine ⟨by simp_rw [intervalIntegral.integral_of_le hab]; exact hUab.integral_prod_right, ?_⟩
  rw [show (fun ω ↦ ∫ r in a..b, (U r ω) ^ 2 ∂volume) =
        fun ω ↦ ∫ r in Ioc a b, (U r ω) ^ 2 ∂volume by
      ext ω; exact intervalIntegral.integral_of_le hab,
    ← MeasureTheory.integral_integral_swap (f := fun r ω ↦ (U r ω) ^ 2) hUab]
  refine (setIntegral_mono_on hUab.integral_prod_left (integrableOn_const (hs := by
    simp [Real.volume_Ioc])) measurableSet_Ioc fun r hr ↦ hU_bound r (hsub hr)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]

private lemma memLp_and_integral_sq_innovDriftError_le {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {θ_star σ T M_U : ℝ} (hT : 0 < T) {X U : ℝ → Ω → ℝ}
    (hX_meas : ∀ t : ℝ, 0 ≤ t → AEMeasurable (fun ω ↦ X t ω) P) (hUc : ∀ ω, Continuous (U · ω))
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    (hU_bound : ∀ u ∈ Ioc (0 : ℝ) T, ∫ ω, (U u ω) ^ 2 ∂P ≤ M_U) {N : ℕ} (hN : 1 ≤ N)
    (h_ae : (fun ω ↦ discreteInnovSum (X · ω) (fun _ ↦ θ_star) (T / (N : ℝ)) N -
        Real.sqrt σ * (B T.toNNReal ω - B 0 ω)) =ᵐ[P]
      fun ω ↦ innovBrownianError B σ T N ω + innovDriftError θ_star U (T / (N : ℝ)) N ω) :
    MemLp (innovDriftError θ_star U (T / (N : ℝ)) N) 2 P ∧
      ∫ ω, (innovDriftError θ_star U (T / (N : ℝ)) N ω) ^ 2 ∂P ≤
        9 * θ_star ^ 2 * M_U * (T / (N : ℝ)) ^ 2 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let τ : ℝ := T / (N : ℝ); have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hτ : 0 < τ := div_pos hT hNp
  let t₀ := sampleTime τ 0; let t₁ := sampleTime τ 1
  let tₙ₁ := sampleTime τ ((N : ℤ) - 1); let tₙ := sampleTime τ N
  have ht0 : t₀ = 0 := sampleTime_zero τ
  have htN : tₙ = T := by simp only [tₙ, sampleTime_def, τ, Int.cast_natCast]; field_simp
  have htₙ₁0 : 0 ≤ tₙ₁ := sampleTime_nonneg hτ.le (by omega)
  have ht1N : t₁ ≤ T := by
    have hle : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    simpa [t₁, sampleTime_def, τ] using (mul_le_mul_of_nonneg_right hle hτ.le).trans_eq
      (by rw [mul_comm, div_mul_cancel₀ _ hNp.ne'])
  have htₙ_sub : tₙ - tₙ₁ = τ := by
    have h1 := sampleTime_add_one τ ((N : ℤ) - 1); rw [sub_add_cancel] at h1; linarith
  have ht1_sub : t₁ - t₀ = τ := by
    have h1 := sampleTime_add_one τ 0; rw [zero_add] at h1; linarith
  have htₙ₁N : tₙ₁ ≤ tₙ := by linarith
  have ht01 : t₀ ≤ t₁ := by linarith
  have hpt : ∀ ω, ‖(innovDriftError θ_star U τ N ω) ^ 2‖ ≤
      (9 / 2 : ℝ) * θ_star ^ 2 * τ *
        ((∫ r in tₙ₁..tₙ, (U r ω) ^ 2 ∂volume) + (∫ r in t₀..t₁, (U r ω) ^ 2 ∂volume)) := by
    intro ω; rw [Real.norm_of_nonneg (sq_nonneg _)]
    let I₁ : ℝ := ∫ r in tₙ₁..tₙ, |U r ω|; let I₂ : ℝ := ∫ r in t₀..t₁, |U r ω|
    have habs (a b : ℝ) (hab : a ≤ b) : |∫ r in a..b, U r ω| ≤ ∫ r in a..b, |U r ω| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun r ↦ U r ω) hab
    have hscale {D I : ℝ} (hD : |D| ≤ τ * I) : |(θ_star / τ) * D| ≤ |θ_star| * I := by
      rw [abs_mul, abs_div, abs_of_pos hτ, div_mul_eq_mul_div, div_le_iff₀ hτ]
      calc |θ_star| * |D| ≤ |θ_star| * (τ * I) := mul_le_mul_of_nonneg_left hD (abs_nonneg _)
        _ = |θ_star| * I * τ := by ring
    have hbd1 := hscale (by simpa only [htₙ_sub] using (abs_doubleIntegral_le (hUc ω) htₙ₁N).2)
    have hbd2 := hscale (by simpa only [ht1_sub] using (abs_doubleIntegral_le (hUc ω) ht01).1)
    have hbd3 : |(θ_star / 2) * ((∫ r in tₙ₁..tₙ, U r ω) + (∫ r in t₀..t₁, U r ω))| ≤
        (|θ_star| / 2) * (I₁ + I₂) := by
      rw [abs_mul, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add (habs _ _ htₙ₁N) (habs _ _ ht01))) (by positivity)
    have htot : |innovDriftError θ_star U τ N ω| ≤ (3 / 2 : ℝ) * |θ_star| * (I₁ + I₂) := by
      dsimp only [innovDriftError]
      linarith [(abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hbd1 hbd2))
        hbd3)]
    have hIsq {a b : ℝ} (hab : a ≤ b) (hsub : b - a = τ) :
        (∫ r in a..b, |U r ω|) ^ 2 ≤ τ * ∫ r in a..b, (U r ω) ^ 2 := by
      simpa only [hsub, sq_abs] using sq_intervalIntegral_le hab
        ((hUc ω).abs.intervalIntegrable a b) (by simpa only [sq_abs] using
          (by fun_prop : Continuous fun u ↦ (U u ω) ^ 2).intervalIntegrable a b)
    have hsq : (innovDriftError θ_star U τ N ω) ^ 2 ≤
        (9 / 2 : ℝ) * θ_star ^ 2 * (I₁ ^ 2 + I₂ ^ 2) := by
      have h1 : (innovDriftError θ_star U τ N ω) ^ 2 ≤
          ((3 / 2 : ℝ) * |θ_star| * (I₁ + I₂)) ^ 2 := by
        rw [← sq_abs (innovDriftError _ _ _ _ _)]; exact pow_le_pow_left₀ (abs_nonneg _) htot 2
      nlinarith [h1, sq_nonneg (I₁ - I₂), sq_abs θ_star, mul_nonneg (sq_nonneg θ_star)
        (sq_nonneg (I₁ - I₂))]
    refine hsq.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (hIsq htₙ₁N htₙ_sub) (hIsq ht01 ht1_sub)) (by positivity)).trans_eq (by ring))
  obtain ⟨hint_R, hbound_R⟩ := integral_sq_intervalIntegral_U_le htₙ₁0 htₙ₁N htN.le hU_int hU_bound
  obtain ⟨hint_L, hbound_L⟩ := integral_sq_intervalIntegral_U_le (by linarith [ht0]) ht01 ht1N
    hU_int hU_bound
  have hrhs : Integrable (fun ω ↦ (9 / 2 : ℝ) * θ_star ^ 2 * τ *
      ((∫ r in tₙ₁..tₙ, (U r ω) ^ 2 ∂volume) + (∫ r in t₀..t₁, (U r ω) ^ 2 ∂volume))) P :=
    (hint_R.add hint_L).const_mul _
  have hDISm : AEMeasurable (fun ω ↦ discreteInnovSum (X · ω) (fun _ ↦ θ_star) τ N) P := by
    simp_rw [discreteInnovSum_def]
    refine Finset.aemeasurable_fun_sum _ fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hX (k : ℤ) (hk : 0 ≤ k) := hX_meas _ (sampleTime_nonneg hτ.le hk)
    exact (((((hX (n + 1) (by omega)).sub ((hX n (by omega)).const_mul 2)).add
      (hX (n - 1) (by omega))).div_const _).add
      ((((hX (n + 1) (by omega)).sub (hX (n - 1) (by omega))).div_const _).const_mul _)).mul_const
      _
  have hdm : AEMeasurable (innovDriftError θ_star U τ N) P :=
    ((hDISm.sub ((memLp_eval_sub hB T.toNNReal 0).const_mul _).aemeasurable).sub
      (memLp_innovBrownianError hB σ T N).aemeasurable).congr
        (by filter_upwards [h_ae] with ω hω
            change (discreteInnovSum (X · ω) (fun _ ↦ θ_star) τ N -
              Real.sqrt σ * (B T.toNNReal ω - B 0 ω)) - innovBrownianError B σ T N ω = _
            rw [hω]; ring)
  have hlhs : Integrable (fun ω ↦ (innovDriftError θ_star U τ N ω) ^ 2) P :=
    hrhs.mono' (hdm.pow_const 2).aestronglyMeasurable (ae_of_all _ hpt)
  refine ⟨(memLp_two_iff_integrable_sq hdm.aestronglyMeasurable).mpr hlhs, ?_⟩
  rw [htₙ_sub] at hbound_R; rw [ht1_sub] at hbound_L
  calc ∫ ω, (innovDriftError θ_star U τ N ω) ^ 2 ∂P
      ≤ ∫ ω, (9 / 2 : ℝ) * θ_star ^ 2 * τ *
          ((∫ r in tₙ₁..tₙ, (U r ω) ^ 2 ∂volume) + (∫ r in t₀..t₁, (U r ω) ^ 2 ∂volume)) ∂P :=
          integral_mono hlhs hrhs fun ω ↦ by
            simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hpt ω
    _ = (9 / 2 : ℝ) * θ_star ^ 2 * τ * ((∫ ω, (∫ r in tₙ₁..tₙ, (U r ω) ^ 2 ∂volume) ∂P) +
          (∫ ω, (∫ r in t₀..t₁, (U r ω) ^ 2 ∂volume) ∂P)) := by
          rw [integral_const_mul, MeasureTheory.integral_add hint_R hint_L]
    _ ≤ (9 / 2 : ℝ) * θ_star ^ 2 * τ * (M_U * τ + M_U * τ) :=
          mul_le_mul_of_nonneg_left (add_le_add hbound_R hbound_L) (by positivity)
    _ = 9 * θ_star ^ 2 * M_U * τ ^ 2 := by ring

/-- $L^2$ convergence of the discrete position-only innovation sum $I_N$ for general linear OU
drift $\theta_\ast \in \mathbb{R}$ when $\theta_n \equiv \theta_\ast$: as $N \to \infty$ with
$\tau = T / N$, $I_N \to \sqrt{\sigma}(B_T - B_0)$ in $L^2(P)$, matching the continuous-time
innovation martingale at the optimal parameter $\theta_\ast$. -/
theorem IsLinearOU.tendsto_discreteInnovSum_general_L2 {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {θ_star σ T M_U : ℝ} (hT : 0 < T)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU θ_star σ W X U) (hX_meas : ∀ t : ℝ, 0 ≤ t → AEMeasurable (fun ω ↦ X t ω) P)
    (hUc : ∀ ω, Continuous (U · ω))
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    (hU_bound : ∀ u ∈ Ioc (0 : ℝ) T, ∫ ω, (U u ω) ^ 2 ∂P ≤ M_U) :
    Tendsto (fun N : ℕ ↦
      ∫ ω, (discreteInnovSum (X · ω) (fun _ ↦ θ_star) (T / (N : ℝ)) N -
        Real.sqrt σ * (B T.toNNReal ω - B 0 ω)) ^ 2 ∂P) atTop (𝓝 0) := by
  let C₁ : ℝ := 2 * ((14 / 3 : ℝ) * (Real.sqrt σ) ^ 2) * T
  let C₂ : ℝ := 2 * (9 * θ_star ^ 2 * M_U) * T ^ 2
  have hlim : Tendsto (fun N : ℕ ↦ C₁ / (N : ℝ) + C₂ / ((N : ℝ) ^ 2)) atTop (𝓝 0) := by
    simpa only [add_zero, Function.comp_apply] using
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
        (tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hae := discreteInnovSum_general_ae_eq hB hT hW hOU hUc hN
  obtain ⟨hDm, hDbd⟩ := memLp_and_integral_sq_innovDriftError_le hB hT hX_meas hUc hU_int hU_bound
    hN hae
  have hBbd := integral_sq_innovBrownianError_le hB σ hT hN
  have hadd := integral_add_two_sq_le (memLp_innovBrownianError hB σ T N) hDm
  rw [integral_congr_ae (by filter_upwards [hae] with ω hω; rw [hω])]
  refine hadd.trans ((add_le_add (mul_le_mul_of_nonneg_left hBbd zero_le_two)
    (mul_le_mul_of_nonneg_left hDbd zero_le_two)).trans_eq (by dsimp only [C₁, C₂]; ring))

/-- Equivalent $L^2$ convergence statement written directly in terms of the continuous-time
innovation martingale `continuousInnovation` at $\theta \equiv \theta_\ast$. -/
theorem IsLinearOU.tendsto_discreteInnovSum_continuousInnovation_L2 {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {θ_star σ T M_U : ℝ} (hT : 0 < T)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU θ_star σ W X U) (hX_meas : ∀ t : ℝ, 0 ≤ t → AEMeasurable (fun ω ↦ X t ω) P)
    (hUc : ∀ ω, Continuous (U · ω))
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    (hU_bound : ∀ u ∈ Ioc (0 : ℝ) T, ∫ ω, (U u ω) ^ 2 ∂P ≤ M_U) :
    Tendsto (fun N : ℕ ↦
      ∫ ω, (discreteInnovSum (X · ω) (fun _ ↦ θ_star) (T / (N : ℝ)) N -
        continuousInnovation (fun _ ↦ θ_star) θ_star σ (U · ω) (fun r ↦ B r.toNNReal ω)
          T) ^ 2 ∂P) atTop (𝓝 0) := by
  simpa only [continuousInnovation_eq_of_eq_theta_star (fun _ _ ↦ rfl), Real.toNNReal_zero] using
    hOU.tendsto_discreteInnovSum_general_L2 hB hT hW hX_meas hUc hU_int hU_bound

end DiscreteInnovationSum

end Papers.arxiv_2406_14738
