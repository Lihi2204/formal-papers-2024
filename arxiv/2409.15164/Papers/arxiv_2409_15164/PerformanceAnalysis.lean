module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José David Vega-Sánchez, Henry Ramiro
   Carvajal Mora, Nathaly Verónica Orozco Garzón, F. J. López-Martínez, "Reliable and Secure
   Communications Through Compact Ultra-Massive Antenna Arrays", arXiv:2409.15164 (v1),
   https://arxiv.org/abs/2409.15164. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.15164/README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2409_15164.ChannelStatistics

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Conventional CUMA Performance Analysis: Ergodic Rate and Outage Probability

This module formalizes Section III-A.1, Section III-A.2 (Propositions 3 and 4), Section IV-A
monotonicity properties, and the Appendix proof of Proposition 3 from `arXiv:2409.15164v1`.

## Main declarations

* `exactErgodicRate`, `outageSirThreshold`, `exactOutageProb`:
  exact ergodic rate (ER, Equation (14)), outage SIR threshold
  $z_{th} = (2^{\gamma_{th}} - 1)\sigma_{2,\mathrm{B}}^2$, and exact outage probability
  (OP, Equation (15)).
* `approxErgodicRate`, `appendixIntegralI2`, `appendixIntegralI2_eq`,
  `proposition_3_approxErgodicRate_eq_integral`, `approxErgodicRate_eq_integral_expMeasure`,
  `approxErgodicRate_pos`, `strictMono_approxErgodicRate_users`,
  `strictMonoOn_approxErgodicRate_beta`:
  Proposition 3 closed-form approximate ergodic rate
  $\widetilde{C} = \frac{U \exp(\sigma_{2,\mathrm{B}}^2 / \beta_{I_{\mathrm{B}}})
  \Gamma(0, \sigma_{2,\mathrm{B}}^2 / \beta_{I_{\mathrm{B}}})}{\ln(2)}$ (Equation (20)),
  exact evaluation of the Laplace-logarithmic integral $I_2$ (Appendix Equation (31)),
  canonical `ProbabilityTheory.expMeasure` expectation bridge, strict positivity, and strict
  monotonicity in the number of users $U$ and scale parameter $\beta_{I_{\mathrm{B}}}$.
* `approxOutageProb`, `proposition_4_approxOutageProb`, `approxOutageProb_eq_integral`,
  `approxOutageProb_eq_one_sub_exp`, `approxOutageProb_eq_cdf_expMeasure`,
  `approxOutageProb_eq_expMeasure_Iic`, `approxOutageProb_zero`, `approxOutageProb_mem_Ico`,
  `strictMonoOn_approxOutageProb_threshold`, `strictAntiOn_approxOutageProb_beta`:
  Proposition 4 closed-form approximate outage probability
  $\widetilde{P}_{\mathrm{out}}(\gamma_{th}) = 1 - \Gamma(1, z_{th} / \beta_{I_{\mathrm{B}}})$
  (Equation (21)), integral and `ProbabilityTheory.expMeasure` CDF/measure equivalences, range
  bounds, and monotonicity in $\gamma_{th}$ and $\beta_{I_{\mathrm{B}}}$.

## Source correspondence

* `mainFile.tex`:
  - Eq. (14) (`\label{eq8cuma}`, line 310): `exactErgodicRate`.
  - Eq. (15) (`\label{eq10cuma}`, line 316): `outageSirThreshold`, `exactOutageProb`.
  - `\label{Propos3}` (line 362), Eq. (20) (`\label{eq14cuma}`, line 364), Appendix Eq. (31)
    (`\label{eq8AP}`, line 627): `approxErgodicRate`, `appendixIntegralI2`,
    `appendixIntegralI2_eq`, `proposition_3_approxErgodicRate_eq_integral`,
    `approxErgodicRate_eq_integral_expMeasure`.
  - `\label{Propos4}` (line 373), Eq. (21) (`\label{eq15cuma}`, line 376):
    `approxOutageProb`, `proposition_4_approxOutageProb`, `approxOutageProb_eq_integral`,
    `approxOutageProb_eq_one_sub_exp`, `approxOutageProb_eq_cdf_expMeasure`,
    `approxOutageProb_eq_expMeasure_Iic`.
  - `\label{sect:numericals}` (line 480), Figs. 2(a)–(c) (`\label{fig:foobar}`, line 451):
    `approxErgodicRate_pos`, `strictMono_approxErgodicRate_users`,
    `strictMonoOn_approxErgodicRate_beta`, `approxOutageProb_zero`, `approxOutageProb_mem_Ico`,
    `strictMonoOn_approxOutageProb_threshold`, `strictAntiOn_approxOutageProb_beta`.

## Source notes

None in Propositions 3 and 4.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_15164

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology Interval

/-! ### Section III-A.1: Exact Ergodic Rate and Outage Probability Metrics -/

-- Source: Equation (14) (`\label{eq8cuma}`).
/-- Exact ergodic rate (ER) of the conventional CUMA network:
$$C = U \int_0^\infty \log_2\!\left(1 + \frac{z_{\mathrm{B}}}{\sigma_{2,\mathrm{B}}^2}\right)
f_{Z_{\mathrm{B}}}(z_{\mathrm{B}})\,dz_{\mathrm{B}}.$$ -/
def exactErgodicRate (U σ_2_B_sq : ℝ) (f_Z_B : ℝ → ℝ) : ℝ :=
  U * ∫ z_B in Ioi (0 : ℝ), (Real.log (1 + z_B / σ_2_B_sq) / Real.log 2) * f_Z_B z_B

theorem exactErgodicRate_def (U σ_2_B_sq : ℝ) (f_Z_B : ℝ → ℝ) :
    exactErgodicRate U σ_2_B_sq f_Z_B =
      U * ∫ z_B in Ioi (0 : ℝ), (Real.log (1 + z_B / σ_2_B_sq) / Real.log 2) * f_Z_B z_B := by
  rfl

-- Source: Equation (15) (`\label{eq10cuma}`).
/-- Outage SIR threshold $z_{th} = (2^{\gamma_{th}} - 1)\sigma_{2,\mathrm{B}}^2$ associated with
target rate threshold $\gamma_{th}$. -/
def outageSirThreshold (γ_th σ_2_B_sq : ℝ) : ℝ :=
  ((2 : ℝ) ^ γ_th - 1) * σ_2_B_sq

theorem outageSirThreshold_def (γ_th σ_2_B_sq : ℝ) :
    outageSirThreshold γ_th σ_2_B_sq = ((2 : ℝ) ^ γ_th - 1) * σ_2_B_sq := by
  rfl

/-- At $\gamma_{th} = 0$, the outage SIR threshold vanishes:
$z_{th}(0, \sigma_{2,\mathrm{B}}^2) = 0$. -/
@[simp, grind =]
theorem outageSirThreshold_zero_left (σ_2_B_sq : ℝ) :
    outageSirThreshold 0 σ_2_B_sq = 0 := by
  simp [outageSirThreshold_def]

/-- For $\gamma_{th} \ge 0$ and $\sigma_{2,\mathrm{B}}^2 \ge 0$, the outage threshold $z_{th}$ is
nonnegative. -/
theorem outageSirThreshold_nonneg {γ_th σ_2_B_sq : ℝ} (hγ : 0 ≤ γ_th) (hσ : 0 ≤ σ_2_B_sq) :
    0 ≤ outageSirThreshold γ_th σ_2_B_sq := by
  rw [outageSirThreshold_def]
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ γ_th := one_le_rpow one_le_two hγ
  exact mul_nonneg (sub_nonneg.mpr h2) hσ

/-- For $\gamma_{th} > 0$ and $\sigma_{2,\mathrm{B}}^2 > 0$, the outage threshold $z_{th}$ is
strictly positive. -/
theorem outageSirThreshold_pos {γ_th σ_2_B_sq : ℝ} (hγ : 0 < γ_th) (hσ : 0 < σ_2_B_sq) :
    0 < outageSirThreshold γ_th σ_2_B_sq := by
  rw [outageSirThreshold_def]
  have h2 : (1 : ℝ) < (2 : ℝ) ^ γ_th := one_lt_rpow one_lt_two hγ
  exact mul_pos (sub_pos.mpr h2) hσ

/-- Algebraic equivalence between the rate-outage event
$\log_2(1 + z_{\mathrm{B}} / \sigma_{2,\mathrm{B}}^2) < \gamma_{th}$ and the SIR-threshold event
$z_{\mathrm{B}} < z_{th}$ for $\sigma_{2,\mathrm{B}}^2 > 0$ and $z_{\mathrm{B}} \ge 0$. -/
theorem rate_lt_iff_sir_lt {z_B γ_th σ_2_B_sq : ℝ}
    (hz : 0 ≤ z_B) (hσ : 0 < σ_2_B_sq) :
    Real.log (1 + z_B / σ_2_B_sq) / Real.log 2 < γ_th ↔
      z_B < outageSirThreshold γ_th σ_2_B_sq := by
  rw [outageSirThreshold_def, div_lt_iff₀ (Real.log_pos one_lt_two)]
  have h1 : 0 < 1 + z_B / σ_2_B_sq := by positivity
  rw [← Real.log_rpow zero_lt_two,
    Real.log_lt_log_iff h1 (rpow_pos_of_pos zero_lt_two γ_th)]
  constructor <;> intro h
  · exact (div_lt_iff₀ hσ).mp (by linarith)
  · have hdiv : z_B / σ_2_B_sq < (2 : ℝ) ^ γ_th - 1 := (div_lt_iff₀ hσ).mpr h
    linarith

-- Source: Equation (15) (`\label{eq10cuma}`).
/-- Exact outage probability (OP) of a typical UE in the conventional CUMA network:
$P_{\mathrm{out}}(\gamma_{th}) = F_{Z_{\mathrm{B}}}(z_{th})$. -/
def exactOutageProb (F_Z_B : ℝ → ℝ) (γ_th σ_2_B_sq : ℝ) : ℝ :=
  F_Z_B (outageSirThreshold γ_th σ_2_B_sq)

theorem exactOutageProb_def (F_Z_B : ℝ → ℝ) (γ_th σ_2_B_sq : ℝ) :
    exactOutageProb F_Z_B γ_th σ_2_B_sq = F_Z_B (outageSirThreshold γ_th σ_2_B_sq) := by
  rfl

/-! ### Proposition 3: Closed-Form Approximate Ergodic Rate -/

-- Source: Proposition 3, Equation (20) (`\label{eq14cuma}`).
/-- Closed-form approximate ergodic rate (ER):
$$C \approx \frac{U \exp\!\left(\frac{\sigma_{2,\mathrm{B}}^2}{\beta_{I_{\mathrm{B}}}}\right)
\Gamma\!\left(0, \frac{\sigma_{2,\mathrm{B}}^2}{\beta_{I_{\mathrm{B}}}}\right)}{\ln(2)},$$
stated directly on `Real.upperIncompleteGamma 0`. -/
def approxErgodicRate (U σ_2_B_sq β_I_B : ℝ) : ℝ :=
  (U * Real.exp (σ_2_B_sq / β_I_B) * Real.upperIncompleteGamma 0 (σ_2_B_sq / β_I_B)) / Real.log 2

theorem approxErgodicRate_def (U σ_2_B_sq β_I_B : ℝ) :
    approxErgodicRate U σ_2_B_sq β_I_B =
      (U * Real.exp (σ_2_B_sq / β_I_B) * Real.upperIncompleteGamma 0 (σ_2_B_sq / β_I_B)) /
        Real.log 2 := by
  rfl

-- Source: Appendix Equation (31) (`\label{eq8AP}`).
/-- Integral $I_2$ in the closed-form evaluation of the approximate ergodic rate:
$$I_2 = \int_0^\infty \log_2\!\left(1 + \frac{z_{\mathrm{B}}}{\sigma_{2,\mathrm{B}}^2}\right)
\exp\!\left(-\frac{z_{\mathrm{B}}}{\beta_{I_{\mathrm{B}}}}\right) dz_{\mathrm{B}}.$$ -/
def appendixIntegralI2 (σ_2_B_sq β_I_B : ℝ) : ℝ :=
  ∫ z_B in Ioi (0 : ℝ),
    (Real.log (1 + z_B / σ_2_B_sq) / Real.log 2) * Real.exp (-(z_B / β_I_B))

theorem appendixIntegralI2_def (σ_2_B_sq β_I_B : ℝ) :
    appendixIntegralI2 σ_2_B_sq β_I_B =
      ∫ z_B in Ioi (0 : ℝ),
        (Real.log (1 + z_B / σ_2_B_sq) / Real.log 2) * Real.exp (-(z_B / β_I_B)) := by
  rfl

/-- Helper: $\ln(1 + z / a) \exp(-z / \beta)$ is integrable on $(0, \infty)$ for $a > 0$ and
$\beta > 0$. -/
private lemma integrableOn_log_one_add_div_mul_exp_neg_Ioi {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    IntegrableOn (fun z : ℝ ↦ Real.log (1 + z / a) * Real.exp (-(z / β))) (Ioi 0) := by
  have hdom : IntegrableOn (fun z : ℝ ↦ (1 / a) * (z ^ ((2 : ℝ) - 1) * Real.exp (-(β⁻¹ * z))))
      (Ioi 0) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos zero_lt_two
      (inv_pos.mpr hβ) le_rfl).const_mul (1 / a)
  have hmeas : AEStronglyMeasurable
      (fun z : ℝ ↦ Real.log (1 + z / a) * Real.exp (-(z / β))) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro z (hz : 0 < z)
    refine ContinuousAt.continuousWithinAt ?_
    have : 1 + z / a ≠ 0 := by positivity
    fun_prop (disch := exact this)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
  have hza : 0 < z / a := div_pos hz ha
  have hlog_nonneg : 0 ≤ Real.log (1 + z / a) :=
    Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + z / a) ≤ z / a := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + z / a)
    linarith
  rw [Real.norm_of_nonneg (mul_nonneg hlog_nonneg (Real.exp_nonneg _)),
    show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, ← div_eq_inv_mul,
    show (1 / a) * (z * Real.exp (-(z / β))) = (z / a) * Real.exp (-(z / β)) by ring]
  exact mul_le_mul_of_nonneg_right hlog_le (Real.exp_nonneg _)

/-- Exact evaluation of the Laplace-logarithm integral on $(0, \infty)$ for $a > 0$ and $\beta > 0$:
$$\int_0^\infty \ln\!\left(1 + \frac{z}{a}\right) \exp\!\left(-\frac{z}{\beta}\right) dz
= \beta \exp\!\left(\frac{a}{\beta}\right) \Gamma\!\left(0, \frac{a}{\beta}\right).$$ -/
private lemma integral_Ioi_log_one_add_div_mul_exp_neg {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    ∫ z in Ioi (0 : ℝ), Real.log (1 + z / a) * Real.exp (-(z / β)) =
      β * Real.exp (a / β) * Real.upperIncompleteGamma 0 (a / β) := by
  let F : ℝ → ℝ := fun z ↦
    (-β * Real.log (1 + z / a)) * Real.exp (-(z / β)) -
      β * Real.exp (a / β) * Real.upperIncompleteGamma 0 ((z + a) / β)
  have hderiv : ∀ z ∈ Ici (0 : ℝ),
      HasDerivAt F (Real.log (1 + z / a) * Real.exp (-(z / β))) z := by
    intro z (hz : 0 ≤ z)
    have hza_pos : 0 < 1 + z / a := by positivity
    have hshift_pos : 0 < (z + a) / β := by positivity
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u / a) (1 / a) z := by
      simpa only [zero_add, one_div] using ((hasDerivAt_id' z).div_const a).const_add 1
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u / a)) ((1 / a) / (1 + z / a)) z :=
      h1.log hza_pos.ne'
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u / β)))
        (-Real.exp (-(z / β)) * (1 / β)) z := by
      have hu : HasDerivAt (fun u : ℝ ↦ -(u / β)) (-(1 / β)) z :=
        ((hasDerivAt_id' z).div_const β).neg
      exact hu.exp.congr_deriv (by ring)
    have hterm1 : HasDerivAt (fun u : ℝ ↦ (-β * Real.log (1 + u / a)) * Real.exp (-(u / β)))
        ((-β * ((1 / a) / (1 + z / a))) * Real.exp (-(z / β)) +
          (-β * Real.log (1 + z / a)) * (-Real.exp (-(z / β)) * (1 / β))) z :=
      (hlog.const_mul (-β)).mul hexp
    have hlin : HasDerivAt (fun u : ℝ ↦ (u + a) / β) (1 / β) z := by
      simpa only [add_zero, one_div] using ((hasDerivAt_id' z).add_const a).div_const β
    have hgam : HasDerivAt (fun u : ℝ ↦ Real.upperIncompleteGamma 0 ((u + a) / β))
        (-(((z + a) / β) ^ ((0 : ℝ) - 1) * Real.exp (-((z + a) / β))) * (1 / β)) z :=
      (Real.hasDerivAt_upperIncompleteGamma 0 hshift_pos).comp z hlin
    have hterm2 : HasDerivAt
        (fun u : ℝ ↦ β * Real.exp (a / β) * Real.upperIncompleteGamma 0 ((u + a) / β))
        (β * Real.exp (a / β) *
          (-(((z + a) / β) ^ ((0 : ℝ) - 1) * Real.exp (-((z + a) / β))) * (1 / β))) z :=
      hgam.const_mul (β * Real.exp (a / β))
    refine (hterm1.sub hterm2).congr_deriv ?_
    have h_alg1 : (1 / a) / (1 + z / a) = 1 / (z + a) := by
      have hza_ne : z + a ≠ 0 := by linarith
      field_simp [ha.ne', hza_ne]
      ring
    have h_alg2 : ((z + a) / β) ^ ((0 : ℝ) - 1) = β / (z + a) := by
      rw [zero_sub, rpow_neg_one, inv_div]
    have h_alg3 : Real.exp (a / β) * Real.exp (-((z + a) / β)) = Real.exp (-(z / β)) := by
      rw [← Real.exp_add]
      congr 1; ring
    rw [h_alg1, h_alg2]
    have h_exp_prod :
        β * Real.exp (a / β) * (-(β / (z + a) * Real.exp (-((z + a) / β))) * (1 / β)) =
          -(β / (z + a)) * Real.exp (-(z / β)) := by
      calc
        β * Real.exp (a / β) * (-(β / (z + a) * Real.exp (-((z + a) / β))) * (1 / β)) =
            -(β * (1 / β) * (β / (z + a))) *
              (Real.exp (a / β) * Real.exp (-((z + a) / β))) := by
          ring
        _ = -(β / (z + a)) * Real.exp (-(z / β)) := by
          rw [h_alg3, mul_one_div_cancel hβ.ne', one_mul]
    rw [h_exp_prod]
    field_simp [hβ.ne']
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have ht1 : Tendsto (fun z : ℝ ↦ (-β * Real.log (1 + z / a)) * Real.exp (-(z / β)))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      have h_upper : Tendsto (fun z : ℝ ↦ (1 / a) * (z ^ (1 : ℝ) * Real.exp (-β⁻¹ * z)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 β⁻¹ (inv_pos.mpr hβ)).const_mul (1 / a)
      have h_squeeze : Tendsto (fun z : ℝ ↦ Real.log (1 + z / a) * Real.exp (-(z / β)))
          atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 h_upper ?_ ?_
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
          have hza : 0 ≤ z / a := div_nonneg hz ha.le
          exact mul_nonneg (Real.log_nonneg (by linarith)) (Real.exp_nonneg _)
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
          have hlog_le : Real.log (1 + z / a) ≤ z / a := by
            have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + z / a)
            linarith
          rw [rpow_one, neg_mul, ← div_eq_inv_mul,
            show (1 / a) * (z * Real.exp (-(z / β))) = (z / a) * Real.exp (-(z / β)) by ring]
          exact mul_le_mul_of_nonneg_right hlog_le (Real.exp_nonneg _)
      simpa only [mul_assoc, mul_zero] using h_squeeze.const_mul (-β)
    have ht2 : Tendsto
        (fun z : ℝ ↦ β * Real.exp (a / β) * Real.upperIncompleteGamma 0 ((z + a) / β))
        atTop (𝓝 0) := by
      have hlin_top : Tendsto (fun z : ℝ ↦ (z + a) / β) atTop atTop :=
        (tendsto_atTop_add_const_right atTop a tendsto_id).atTop_div_const hβ
      have hcomp : Tendsto (fun z : ℝ ↦ Real.upperIncompleteGamma 0 ((z + a) / β))
          atTop (𝓝 0) :=
        (Real.tendsto_upperIncompleteGamma_atTop 0).comp hlin_top
      simpa only [mul_zero] using hcomp.const_mul (β * Real.exp (a / β))
    simpa only [sub_zero] using ht1.sub ht2
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_log_one_add_div_mul_exp_neg_Ioi ha hβ) htend
  have hF0 : F 0 = -(β * Real.exp (a / β) * Real.upperIncompleteGamma 0 (a / β)) := by
    dsimp [F]
    rw [zero_div, add_zero, Real.log_one, mul_zero, zero_mul, zero_add, zero_sub]
  rw [hF0, sub_neg_eq_add, zero_add] at hftc
  exact hftc

-- Source: Appendix Equation (31) (`\label{eq8AP}`).
/-- Closed-form evaluation of the integral $I_2$:
$$I_2 = \frac{\beta_{I_{\mathrm{B}}} \exp\!\left(\frac{\sigma_{2,\mathrm{B}}^2}{
\beta_{I_{\mathrm{B}}}}\right) \Gamma\!\left(0, \frac{\sigma_{2,\mathrm{B}}^2}{
\beta_{I_{\mathrm{B}}}}\right)}{\ln(2)}.$$ -/
theorem appendixIntegralI2_eq {σ_2_B_sq β_I_B : ℝ} (hσ : 0 < σ_2_B_sq) (hβ : 0 < β_I_B) :
    appendixIntegralI2 σ_2_B_sq β_I_B =
      (β_I_B * Real.exp (σ_2_B_sq / β_I_B) * Real.upperIncompleteGamma 0 (σ_2_B_sq / β_I_B)) /
        Real.log 2 := by
  rw [appendixIntegralI2_def]
  have hcongr : ∫ z_B in Ioi (0 : ℝ),
      (Real.log (1 + z_B / σ_2_B_sq) / Real.log 2) * Real.exp (-(z_B / β_I_B)) =
      (1 / Real.log 2) *
        ∫ z_B in Ioi (0 : ℝ), Real.log (1 + z_B / σ_2_B_sq) * Real.exp (-(z_B / β_I_B)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
  rw [hcongr, integral_Ioi_log_one_add_div_mul_exp_neg hσ hβ]
  ring

-- Source: Proposition 3 (`\label{Propos3}`), substituting Equation (18) into Equation (14) to
-- obtain Equation (20).
/-- Closed-form approximate ergodic rate identity: for $\sigma_{2,\mathrm{B}}^2 > 0$
and $\beta_{I_{\mathrm{B}}} > 0$, substituting the approximate total SIR density
`approxTotalSirPdf β_I_B` into `exactErgodicRate` yields
`approxErgodicRate U σ_2_B_sq β_I_B`. -/
theorem proposition_3_approxErgodicRate_eq_integral (U : ℝ) {σ_2_B_sq β_I_B : ℝ}
    (hσ : 0 < σ_2_B_sq) (hβ : 0 < β_I_B) :
    exactErgodicRate U σ_2_B_sq (approxTotalSirPdf β_I_B) =
      approxErgodicRate U σ_2_B_sq β_I_B := by
  rw [exactErgodicRate_def, approxErgodicRate_def]
  have hcongr : ∫ z_B in Ioi (0 : ℝ),
      (Real.log (1 + z_B / σ_2_B_sq) / Real.log 2) * approxTotalSirPdf β_I_B z_B =
      (1 / β_I_B) * appendixIntegralI2 σ_2_B_sq β_I_B := by
    rw [appendixIntegralI2_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    rw [approxTotalSirPdf_def]
    ring
  rw [hcongr, appendixIntegralI2_eq hσ hβ]
  field_simp [hβ.ne']

-- Source: Proposition 3, Equation (20) (`\label{eq14cuma}`) as an expectation under
-- `ProbabilityTheory.expMeasure`.
/-- Expectation representation of the approximate ergodic rate `approxErgodicRate` with
respect to the canonical exponential law `ProbabilityTheory.expMeasure (β_I_B⁻¹)`. -/
theorem approxErgodicRate_eq_integral_expMeasure (U : ℝ) {σ_2_B_sq β_I_B : ℝ}
    (hσ : 0 < σ_2_B_sq) (hβ : 0 < β_I_B) :
    approxErgodicRate U σ_2_B_sq β_I_B =
      U * ∫ z_B : ℝ, Real.log (1 + z_B / σ_2_B_sq) / Real.log 2 ∂
        (ProbabilityTheory.expMeasure (β_I_B⁻¹)) := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (inv_pos.mpr hβ),
    ← proposition_3_approxErgodicRate_eq_integral U hσ hβ, exactErgodicRate_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [approxTotalSirPdf_def, smul_eq_mul, one_div, div_eq_inv_mul z β_I_B]
  exact mul_comm _ _

/-- For $U > 0$, $\sigma_{2,\mathrm{B}}^2 > 0$, and $\beta_{I_{\mathrm{B}}} > 0$, the approximate
ergodic rate `approxErgodicRate` is strictly positive. -/
theorem approxErgodicRate_pos {U σ_2_B_sq β_I_B : ℝ} (hU : 0 < U) (hσ : 0 < σ_2_B_sq)
    (hβ : 0 < β_I_B) :
    0 < approxErgodicRate U σ_2_B_sq β_I_B := by
  rw [approxErgodicRate_def]
  have hgam : 0 < Real.upperIncompleteGamma 0 (σ_2_B_sq / β_I_B) :=
    Real.upperIncompleteGamma_pos_of_pos_right (div_pos hσ hβ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

/-- For fixed $\sigma_{2,\mathrm{B}}^2 > 0$ and $\beta_{I_{\mathrm{B}}} > 0$, `approxErgodicRate`
is strictly increasing in the number of users $U$. -/
theorem strictMono_approxErgodicRate_users {σ_2_B_sq β_I_B : ℝ}
    (hσ : 0 < σ_2_B_sq) (hβ : 0 < β_I_B) :
    StrictMono (fun U : ℝ ↦ approxErgodicRate U σ_2_B_sq β_I_B) := by
  intro U_1 U_2 hU
  dsimp only
  have h1 : 0 < approxErgodicRate 1 σ_2_B_sq β_I_B := approxErgodicRate_pos zero_lt_one hσ hβ
  have hmul : ∀ U : ℝ, approxErgodicRate U σ_2_B_sq β_I_B =
      U * approxErgodicRate 1 σ_2_B_sq β_I_B := fun U ↦ by
    rw [approxErgodicRate_def, approxErgodicRate_def]; ring
  rw [hmul U_1, hmul U_2]
  exact mul_lt_mul_of_pos_right hU h1

/-- Helper: for $\sigma > 0$ and $\beta > 0$, the scaled log-rate integrand
$u \mapsto \log_2(1 + \beta u / \sigma)$ is integrable under `ProbabilityTheory.expMeasure 1`. -/
private lemma integrable_log_one_add_mul_div_expMeasure_one {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    Integrable (fun u : ℝ ↦ Real.log (1 + β * u / σ) / Real.log 2)
      (ProbabilityTheory.expMeasure 1) := by
  have h_int : IntegrableOn
      (fun x : ℝ ↦ (Real.log 2)⁻¹ * (Real.log (1 + x / (σ / β)) * Real.exp (-(x / 1))))
      (Ioi 0) :=
    (integrableOn_log_one_add_div_mul_exp_neg_Ioi (div_pos hσ hβ) zero_lt_one).const_mul
      (Real.log 2)⁻¹
  refine (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi zero_lt_one _).mpr ?_
  refine h_int.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [smul_eq_mul, one_mul, one_mul, div_one, div_div_eq_mul_div, mul_comm x β, div_eq_mul_inv]
  ring

/-- Helper: change-of-scale identity expressing the expectation of
$z \mapsto \log_2(1 + z / \sigma)$ under `ProbabilityTheory.expMeasure (β⁻¹)` as an expectation
under `ProbabilityTheory.expMeasure 1`. -/
private lemma integral_expMeasure_inv_log_one_add_div {σ β : ℝ} (hβ : 0 < β) :
    (∫ z : ℝ, Real.log (1 + z / σ) / Real.log 2 ∂(ProbabilityTheory.expMeasure (β⁻¹))) =
      ∫ u : ℝ, Real.log (1 + β * u / σ) / Real.log 2 ∂(ProbabilityTheory.expMeasure 1) := by
  have hmap : ProbabilityTheory.expMeasure (β⁻¹) =
      (ProbabilityTheory.expMeasure 1).map (β * ·) := by
    rw [TauCeti.Probability.expMeasure_map_const_mul hβ, one_div]
  have hφ : AEMeasurable (fun u : ℝ ↦ β * u) (ProbabilityTheory.expMeasure 1) :=
    (continuous_const_mul β).measurable.aemeasurable
  have hmeas : Measurable (fun z : ℝ ↦ Real.log (1 + z / σ) / Real.log 2) :=
    (Real.measurable_log.comp (measurable_const.add (measurable_id.div_const σ))).div_const
      (Real.log 2)
  rw [hmap, MeasureTheory.integral_map hφ hmeas.aestronglyMeasurable]

-- Source: Section IV-A (`\label{sect:numericals}`), Figs. 2(a)–(c) (`\label{fig:foobar}`).
/-- For fixed $U > 0$ and $\sigma_{2,\mathrm{B}}^2 > 0$, `approxErgodicRate` is strictly
increasing in the scale parameter $\beta_{I_{\mathrm{B}}}$ on $(0, \infty)$. -/
theorem strictMonoOn_approxErgodicRate_beta {U σ_2_B_sq : ℝ}
    (hU : 0 < U) (hσ : 0 < σ_2_B_sq) :
    StrictMonoOn (fun β_I_B : ℝ ↦ approxErgodicRate U σ_2_B_sq β_I_B) (Ioi 0) := by
  intro β_1 (hβ1 : 0 < β_1) β_2 (hβ2 : 0 < β_2) hlt
  dsimp only
  rw [approxErgodicRate_eq_integral_expMeasure U hσ hβ1,
    approxErgodicRate_eq_integral_expMeasure U hσ hβ2,
    integral_expMeasure_inv_log_one_add_div hβ1,
    integral_expMeasure_inv_log_one_add_div hβ2]
  refine mul_lt_mul_of_pos_left ?_ hU
  let μ : Measure ℝ := ProbabilityTheory.expMeasure 1
  let f1 : ℝ → ℝ := fun u ↦ Real.log (1 + β_1 * u / σ_2_B_sq) / Real.log 2
  let f2 : ℝ → ℝ := fun u ↦ Real.log (1 + β_2 * u / σ_2_B_sq) / Real.log 2
  have hf1 : Integrable f1 μ := integrable_log_one_add_mul_div_expMeasure_one hσ hβ1
  have hf2 : Integrable f2 μ := integrable_log_one_add_mul_div_expMeasure_one hσ hβ2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos_point : ∀ {u : ℝ}, 0 < u → 0 < f2 u - f1 u := by
    intro u hu
    have hmul : β_1 * u < β_2 * u := mul_lt_mul_of_pos_right hlt hu
    have hdiv : β_1 * u / σ_2_B_sq < β_2 * u / σ_2_B_sq := div_lt_div_of_pos_right hmul hσ
    have h1 : 0 < 1 + β_1 * u / σ_2_B_sq := by positivity
    have hlog : Real.log (1 + β_1 * u / σ_2_B_sq) < Real.log (1 + β_2 * u / σ_2_B_sq) :=
      Real.log_lt_log h1 (by linarith)
    exact sub_pos.mpr (div_lt_div_of_pos_right hlog hlog2)
  have hnonneg_ae : (0 : ℝ → ℝ) ≤ᵐ[μ] (fun u ↦ f2 u - f1 u) :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun u hu ↦ (hpos_point hu).le
  have _ : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have h_ioi_compl : μ (Ioi (0 : ℝ))ᶜ = 0 := by
    have hae := TauCeti.Probability.ae_pos_expMeasure 1
    rw [ae_iff] at hae
    exact hae
  have h_ioi_one : μ (Ioi (0 : ℝ)) = 1 :=
    (MeasureTheory.prob_compl_eq_zero_iff measurableSet_Ioi).mp h_ioi_compl
  have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun u ↦ f2 u - f1 u) :=
    fun u hu ↦ Function.mem_support.mpr (hpos_point hu).ne'
  have hsupp_pos : 0 < μ (Function.support (fun u ↦ f2 u - f1 u)) :=
    zero_lt_one.trans_le (h_ioi_one.symm.trans_le (measure_mono hsub))
  have hdiff_pos : 0 < ∫ u, (f2 u - f1 u) ∂μ :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnonneg_ae (hf2.sub hf1)).mpr hsupp_pos
  rw [MeasureTheory.integral_sub hf2 hf1] at hdiff_pos
  exact sub_pos.mp hdiff_pos

/-! ### Proposition 4: Closed-Form Approximate Outage Probability -/

-- Source: Proposition 4, Equation (21) (`\label{eq15cuma}`).
/-- Closed-form approximate outage probability (OP):
$$P_{\mathrm{out}}(\gamma_{th}) \approx 1 - \Gamma\!\left(1,
\frac{z_{th}}{\beta_{I_{\mathrm{B}}}}\right),$$
where $z_{th} = (2^{\gamma_{th}} - 1)\sigma_{2,\mathrm{B}}^2$. -/
def approxOutageProb (γ_th σ_2_B_sq β_I_B : ℝ) : ℝ :=
  1 - Real.upperIncompleteGamma 1 (outageSirThreshold γ_th σ_2_B_sq / β_I_B)

theorem approxOutageProb_def (γ_th σ_2_B_sq β_I_B : ℝ) :
    approxOutageProb γ_th σ_2_B_sq β_I_B =
      1 - Real.upperIncompleteGamma 1 (outageSirThreshold γ_th σ_2_B_sq / β_I_B) := by
  rfl

-- Source: Proposition 4 (`\label{Propos4}`), substituting Equation (19) into Equation (15) to
-- obtain Equation (21).
/-- Closed-form approximate outage probability identity: substituting the approximate total SIR
CDF `approxTotalSirCdf β_I_B` into `exactOutageProb` yields `approxOutageProb`. -/
theorem proposition_4_approxOutageProb (γ_th σ_2_B_sq β_I_B : ℝ) :
    exactOutageProb (approxTotalSirCdf β_I_B) γ_th σ_2_B_sq =
      approxOutageProb γ_th σ_2_B_sq β_I_B := by
  rw [exactOutageProb_def, approxTotalSirCdf_def, approxOutageProb_def]

/-- For $\gamma_{th} \ge 0$, $\sigma_{2,\mathrm{B}}^2 \ge 0$, and $\beta_{I_{\mathrm{B}}} > 0$,
$\widetilde{P}_{\mathrm{out}}(\gamma_{th}) = 1 - \exp(-z_{th} / \beta_{I_{\mathrm{B}}})$. -/
theorem approxOutageProb_eq_one_sub_exp {γ_th σ_2_B_sq β_I_B : ℝ}
    (hγ : 0 ≤ γ_th) (hσ : 0 ≤ σ_2_B_sq) (hβ : 0 < β_I_B) :
    approxOutageProb γ_th σ_2_B_sq β_I_B =
      1 - Real.exp (-(outageSirThreshold γ_th σ_2_B_sq / β_I_B)) := by
  rw [← proposition_4_approxOutageProb, exactOutageProb_def]
  exact approxTotalSirCdf_eq_one_sub_exp hβ (outageSirThreshold_nonneg hγ hσ)

-- Source: Proposition 4, Equation (21) (`\label{eq15cuma}`) via `ProbabilityTheory.cdf` of
-- `ProbabilityTheory.expMeasure`.
/-- Representation of the approximate outage probability `approxOutageProb` as the
cumulative distribution function of `ProbabilityTheory.expMeasure (β_I_B⁻¹)` evaluated at
`outageSirThreshold γ_th σ_2_B_sq`. -/
theorem approxOutageProb_eq_cdf_expMeasure {γ_th σ_2_B_sq β_I_B : ℝ}
    (hγ : 0 ≤ γ_th) (hσ : 0 ≤ σ_2_B_sq) (hβ : 0 < β_I_B) :
    approxOutageProb γ_th σ_2_B_sq β_I_B =
      ProbabilityTheory.cdf (ProbabilityTheory.expMeasure (β_I_B⁻¹))
        (outageSirThreshold γ_th σ_2_B_sq) := by
  rw [approxOutageProb_eq_one_sub_exp hγ hσ hβ,
    ProbabilityTheory.cdf_expMeasure_eq (inv_pos.mpr hβ)]
  split_ifs with h
  · rw [div_eq_inv_mul, mul_comm]
  · exact False.elim (h (outageSirThreshold_nonneg hγ hσ))

-- Source: Proposition 4, Equation (21) (`\label{eq15cuma}`) and Equation (15) (`\label{eq10cuma}`)
-- as the real measure of `Set.Iic`.
/-- Representation of the approximate outage probability `approxOutageProb` as the
real-valued measure of `Iic (outageSirThreshold γ_th σ_2_B_sq)` under
`ProbabilityTheory.expMeasure (β_I_B⁻¹)`. -/
theorem approxOutageProb_eq_expMeasure_Iic {γ_th σ_2_B_sq β_I_B : ℝ}
    (hγ : 0 ≤ γ_th) (hσ : 0 ≤ σ_2_B_sq) (hβ : 0 < β_I_B) :
    approxOutageProb γ_th σ_2_B_sq β_I_B =
      (ProbabilityTheory.expMeasure (β_I_B⁻¹)).real
        (Iic (outageSirThreshold γ_th σ_2_B_sq)) :=
  (approxOutageProb_eq_cdf_expMeasure hγ hσ hβ).trans
    (@ProbabilityTheory.cdf_eq_real (ProbabilityTheory.expMeasure (β_I_B⁻¹))
      (ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr hβ))
      (outageSirThreshold γ_th σ_2_B_sq))

/-- For $\gamma_{th} \ge 0$, $\sigma_{2,\mathrm{B}}^2 \ge 0$, and $\beta_{I_{\mathrm{B}}} > 0$,
`approxOutageProb` equals the cumulative integral of `approxTotalSirPdf β_I_B` over
$(0, z_{th})$. -/
theorem approxOutageProb_eq_integral {γ_th σ_2_B_sq β_I_B : ℝ}
    (hγ : 0 ≤ γ_th) (hσ : 0 ≤ σ_2_B_sq) (hβ : 0 < β_I_B) :
    ∫ z in Ioo 0 (outageSirThreshold γ_th σ_2_B_sq), approxTotalSirPdf β_I_B z =
      approxOutageProb γ_th σ_2_B_sq β_I_B := by
  rw [← proposition_4_approxOutageProb, exactOutageProb_def]
  exact approxTotalSirCdf_eq_integral hβ (outageSirThreshold_nonneg hγ hσ)

/-- At threshold rate $\gamma_{th} = 0$, the approximate outage probability is $0$. -/
@[simp, grind =]
theorem approxOutageProb_zero (σ_2_B_sq β_I_B : ℝ) :
    approxOutageProb 0 σ_2_B_sq β_I_B = 0 := by
  rw [approxOutageProb_def, outageSirThreshold_zero_left, zero_div,
    Real.upperIncompleteGamma_one_zero, sub_self]

/-- For $\gamma_{th} \ge 0$, $\sigma_{2,\mathrm{B}}^2 \ge 0$, and $\beta_{I_{\mathrm{B}}} > 0$,
$\widetilde{P}_{\mathrm{out}}(\gamma_{th}) \in [0, 1)$. -/
theorem approxOutageProb_mem_Ico {γ_th σ_2_B_sq β_I_B : ℝ}
    (hγ : 0 ≤ γ_th) (hσ : 0 ≤ σ_2_B_sq) (hβ : 0 < β_I_B) :
    approxOutageProb γ_th σ_2_B_sq β_I_B ∈ Ico (0 : ℝ) 1 := by
  rw [approxOutageProb_eq_one_sub_exp hγ hσ hβ]
  have h_le1 : Real.exp (-(outageSirThreshold γ_th σ_2_B_sq / β_I_B)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (div_nonneg (outageSirThreshold_nonneg hγ hσ) hβ.le))
  have h_pos : 0 < Real.exp (-(outageSirThreshold γ_th σ_2_B_sq / β_I_B)) := Real.exp_pos _
  exact ⟨sub_nonneg.mpr h_le1, sub_lt_self 1 h_pos⟩

/-- For $\sigma_{2,\mathrm{B}}^2 > 0$ and $\beta_{I_{\mathrm{B}}} > 0$, `approxOutageProb` is
strictly increasing in the threshold rate $\gamma_{th}$ on $[0, \infty)$. -/
theorem strictMonoOn_approxOutageProb_threshold {σ_2_B_sq β_I_B : ℝ}
    (hσ : 0 < σ_2_B_sq) (hβ : 0 < β_I_B) :
    StrictMonoOn (fun γ_th : ℝ ↦ approxOutageProb γ_th σ_2_B_sq β_I_B) (Ici 0) := by
  intro γ_1 hγ1 γ_2 hγ2 hlt
  dsimp only
  rw [approxOutageProb_eq_one_sub_exp hγ1 hσ.le hβ, approxOutageProb_eq_one_sub_exp hγ2 hσ.le hβ]
  have hthresh : outageSirThreshold γ_1 σ_2_B_sq < outageSirThreshold γ_2 σ_2_B_sq := by
    rw [outageSirThreshold_def, outageSirThreshold_def]
    exact mul_lt_mul_of_pos_right
      (sub_lt_sub_right (rpow_lt_rpow_of_exponent_lt one_lt_two hlt) 1) hσ
  have hexp : Real.exp (-(outageSirThreshold γ_2 σ_2_B_sq / β_I_B)) <
      Real.exp (-(outageSirThreshold γ_1 σ_2_B_sq / β_I_B)) :=
    Real.exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_right hthresh hβ))
  linarith

/-- For $\gamma_{th} > 0$ and $\sigma_{2,\mathrm{B}}^2 > 0$, `approxOutageProb` is strictly
decreasing in the scale parameter $\beta_{I_{\mathrm{B}}}$ on $(0, \infty)$. -/
theorem strictAntiOn_approxOutageProb_beta {γ_th σ_2_B_sq : ℝ}
    (hγ : 0 < γ_th) (hσ : 0 < σ_2_B_sq) :
    StrictAntiOn (fun β_I_B : ℝ ↦ approxOutageProb γ_th σ_2_B_sq β_I_B) (Ioi 0) := by
  intro β_1 (hβ1 : 0 < β_1) β_2 (hβ2 : 0 < β_2) hlt
  dsimp only
  rw [approxOutageProb_eq_one_sub_exp hγ.le hσ.le hβ1,
    approxOutageProb_eq_one_sub_exp hγ.le hσ.le hβ2]
  have hz : 0 < outageSirThreshold γ_th σ_2_B_sq := outageSirThreshold_pos hγ hσ
  have hdiv : outageSirThreshold γ_th σ_2_B_sq / β_2 < outageSirThreshold γ_th σ_2_B_sq / β_1 :=
    div_lt_div_of_pos_left hz hβ1 hlt
  have hexp : Real.exp (-(outageSirThreshold γ_th σ_2_B_sq / β_1)) <
      Real.exp (-(outageSirThreshold γ_th σ_2_B_sq / β_2)) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hdiv)
  linarith

end Papers.arxiv_2409_15164

end
