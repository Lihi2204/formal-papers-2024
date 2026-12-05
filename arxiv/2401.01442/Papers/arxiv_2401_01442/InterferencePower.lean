module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Viktoria
   Fodor, "Hierarchical Over-the-Air Federated Learning with Awareness of Interference and Data
   Heterogeneity", arXiv:2401.01442 (v1), https://arxiv.org/abs/2401.01442. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_01442/README.md.
-/

public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import Papers.arxiv_2401_01442.SystemModel

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Vector Normalization, Truncated Power Control, and Inter-Cluster Interference Power

This module formalizes entrywise vector normalization and denormalization for heterogeneous local
gradients and model parameters, the truncated channel-inversion power allocation rule and
optimal power parameter $\rho$, the polar-coordinate geometric interference integral, the
Campbell-theorem derivation of inter-cluster uplink interference power $\Psi$, and an exact
comparison with the closed-form formula printed in the source paper under standard Lean axioms.

## Main declarations

- `vecMean`, `vecVar`, `vecStd`, `normalizeVec`: Entrywise sample mean, variance, standard
  deviation, and standardized vector on $\mathbb{R}^d$, together with zero-mean
  (`vecMean_normalizeVec_eq_zero`), unit-variance (`vecVar_normalizeVec_eq_one`), and exact
  denormalization (`denormalizeVec_eq`) identities.
- `truncatedPowerCoeff`, `averageUplinkPower`, `optimalPowerParam`: Truncated channel-inversion
  power control coefficient, average per-device transmit power, and optimal power parameter
  $\rho$ (`optimalPowerParam_pos`, `averageUplinkPower_optimalPowerParam_eq`,
  `averageUplinkPower_le_of_le`).
- `interferenceGeometricIntegral`, `law_of_cosines_ratio_pos`,
  `interferenceGeometricIntegral_pos`: Three-dimensional polar geometric interference integral,
  lower bound via the law of cosines, and strict positivity for $\alpha > 2$.
- `clusterInterferenceKernel`, `exactInterClusterInterferencePower`,
  `integral_clusterInterferenceKernel_eq`, `campbell_interClusterInterferencePower`:
  Single-cluster expected path-loss ratio kernel, polar-coordinate integration against the
  homogeneous Poisson point process intensity, and Campbell's theorem evaluation of inter-cluster
  uplink interference power.
- `paperInterClusterInterferencePower`, `paperInterClusterInterferencePower_eq_exp_neg_mul_exact`,
  `paperInterClusterInterferencePower_ne_exact`: Comparison with the printed formula carrying an
  extra $e^{-\mathrm{th}_1}$ factor and a separation theorem for $\mathrm{th}_1 > 0$.

## Source correspondence

- `HierOtA_conf7.tex` (`arXiv:2401.01442v1`), Section IV
  (Uplink power control and Theorem 1, Equation (10), lines 181–226) and
  Appendix A (Proof of Theorem 1, lines 411–428).
-/

public section

namespace Papers.arxiv_2401_01442

open MeasureTheory ProbabilityTheory Set

/-! ### Entrywise Parameter Vector Normalization -/

/-- Entrywise sample mean $\mu = \frac{1}{d} \sum_{i=1}^d v(i)$ of a vector
$v \in \mathbb{R}^d$. -/
noncomputable def vecMean {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i, v i

theorem vecMean_def {d : ℕ} :
    (vecMean : EuclideanSpace ℝ (Fin d) → ℝ) = fun v ↦ (d : ℝ)⁻¹ * ∑ i, v i := by
  unfold vecMean; rfl

@[simp]
theorem vecMean_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecMean v = (d : ℝ)⁻¹ * ∑ i, v i := by
  unfold vecMean; rfl

/-- Entrywise sample variance $\sigma^2 = \frac{1}{d} \sum_{i=1}^d (v(i) - \mu)^2$ of a vector
$v \in \mathbb{R}^d$. -/
noncomputable def vecVar {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i, (v i - vecMean v) ^ 2

theorem vecVar_def {d : ℕ} :
    (vecVar : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun v ↦ (d : ℝ)⁻¹ * ∑ i, (v i - vecMean v) ^ 2 := by
  unfold vecVar; rfl

@[simp]
theorem vecVar_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecVar v = (d : ℝ)⁻¹ * ∑ i, (v i - vecMean v) ^ 2 := by
  unfold vecVar; rfl

/-- Nonnegativity of the entrywise sample variance. -/
theorem vecVar_nonneg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ vecVar v := by
  rw [vecVar_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Entrywise sample standard deviation $\sigma = \sqrt{\sigma^2}$ of a vector
$v \in \mathbb{R}^d$. -/
noncomputable def vecStd {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (vecVar v)

theorem vecStd_def {d : ℕ} :
    (vecStd : EuclideanSpace ℝ (Fin d) → ℝ) = fun v ↦ Real.sqrt (vecVar v) := by
  unfold vecStd; rfl

@[simp]
theorem vecStd_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecStd v = Real.sqrt (vecVar v) := by
  unfold vecStd; rfl

theorem vecStd_nonneg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ vecStd v :=
  Real.sqrt_nonneg _

theorem vecStd_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : (vecStd v) ^ 2 = vecVar v :=
  Real.sq_sqrt (vecVar_nonneg v)

/-- Standardized vector $\bar{v} = (v - \mu \mathbf{1}) / \sigma$ with zero mean and unit
variance whenever $\sigma \ne 0$. -/
noncomputable def normalizeVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (v i - vecMean v) / vecStd v

theorem normalizeVec_def {d : ℕ} :
    (normalizeVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      fun v ↦ WithLp.toLp 2 fun i ↦ (v i - vecMean v) / vecStd v := by
  unfold normalizeVec; rfl

@[simp]
theorem normalizeVec_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    normalizeVec v i = (v i - vecMean v) / vecStd v := by
  unfold normalizeVec; rfl

/-- The normalized vector $\bar{v}$ has zero entrywise sample mean whenever $d \ge 1$. -/
theorem vecMean_normalizeVec_eq_zero {d : ℕ} (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d)) :
    vecMean (normalizeVec v) = 0 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ i : Fin d, (v i - vecMean v) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, vecMean_apply, ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul, sub_self]
  rw [vecMean_apply]
  simp_rw [normalizeVec_apply, div_eq_mul_inv]
  rw [← Finset.sum_mul, hsum, zero_mul, mul_zero]

/-- The normalized vector $\bar{v}$ has unit entrywise sample variance whenever $d \ge 1$ and
$\sigma \ne 0$. -/
theorem vecVar_normalizeVec_eq_one {d : ℕ} (hd : 1 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} (hstd : vecStd v ≠ 0) :
    vecVar (normalizeVec v) = 1 := by
  have hmean := vecMean_normalizeVec_eq_zero hd v
  have hvar_ne : vecVar v ≠ 0 := by
    intro h0
    apply hstd
    rw [vecStd_apply, h0, Real.sqrt_zero]
  rw [vecVar_apply]
  simp_rw [hmean, sub_zero, normalizeVec_apply, div_pow, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← mul_assoc, ← vecVar_apply, vecStd_sq, mul_inv_cancel₀ hvar_ne]

/-- Exact linear reconstruction $v = \sigma \bar{v} + \mu \mathbf{1}$ from the normalized vector
$\bar{v}$ whenever $\sigma \ne 0$. -/
theorem denormalizeVec_eq {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hstd : vecStd v ≠ 0) :
    v = vecStd v • normalizeVec v + vecMean v • WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, normalizeVec_apply, smul_eq_mul, mul_one]
  rw [mul_div_cancel₀ _ hstd, sub_add_cancel]

/-! ### Truncated Power Allocation and Optimal Power Parameter -/

/-- Truncated channel-inversion uplink power control coefficient
$p_{\mathbf{y}}^{\mathbf{x}} = \sqrt{\rho} / (\|\mathbf{y}\|^{-\alpha/2}
f_{\mathbf{y}\mathbf{x}}^{\mathbf{x}})$ when $|f_{\mathbf{y}\mathbf{x}}^{\mathbf{x}}|^2 \ge
\mathrm{th}_1$, and $0$ otherwise. -/
noncomputable def truncatedPowerCoeff (ρ α th₁ : ℝ) (y : PlanarPoint) (f : ℂ) : ℂ :=
  if th₁ ≤ Complex.normSq f then
    (Real.sqrt ρ : ℂ) / ((pathLossAmp α y : ℂ) * f)
  else
    0

theorem truncatedPowerCoeff_def :
    truncatedPowerCoeff = fun ρ α th₁ y f ↦
      if th₁ ≤ Complex.normSq f then
        (Real.sqrt ρ : ℂ) / ((pathLossAmp α y : ℂ) * f)
      else
        0 := by
  unfold truncatedPowerCoeff; rfl

@[simp]
theorem truncatedPowerCoeff_apply (ρ α th₁ : ℝ) (y : PlanarPoint) (f : ℂ) :
    truncatedPowerCoeff ρ α th₁ y f =
      if th₁ ≤ Complex.normSq f then
        (Real.sqrt ρ : ℂ) / ((pathLossAmp α y : ℂ) * f)
      else
        0 := by
  unfold truncatedPowerCoeff; rfl

theorem truncatedPowerCoeff_of_le {ρ α th₁ : ℝ} {y : PlanarPoint} {f : ℂ}
    (hth : th₁ ≤ Complex.normSq f) :
    truncatedPowerCoeff ρ α th₁ y f = (Real.sqrt ρ : ℂ) / ((pathLossAmp α y : ℂ) * f) := by
  rw [truncatedPowerCoeff_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hth h

theorem truncatedPowerCoeff_of_lt {ρ α th₁ : ℝ} {y : PlanarPoint} {f : ℂ}
    (hth : Complex.normSq f < th₁) :
    truncatedPowerCoeff ρ α th₁ y f = 0 := by
  rw [truncatedPowerCoeff_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd hth (not_lt.mpr h)

/-- Instantaneous transmit power $|p_{\mathbf{y}}^{\mathbf{x}}|^2 = \rho /
(\|\mathbf{y}\|^{-\alpha} |f_{\mathbf{y}\mathbf{x}}^{\mathbf{x}}|^2)$ for an active device
with $|f_{\mathbf{y}\mathbf{x}}^{\mathbf{x}}|^2 \ge \mathrm{th}_1$. -/
theorem normSq_truncatedPowerCoeff_of_le {ρ α th₁ : ℝ} {y : PlanarPoint} {f : ℂ}
    (hρ : 0 ≤ ρ) (hy : 0 < ‖y‖) (hth : th₁ ≤ Complex.normSq f) :
    Complex.normSq (truncatedPowerCoeff ρ α th₁ y f) =
      ρ / (pathLossPow α y * Complex.normSq f) := by
  rw [truncatedPowerCoeff_of_le hth, map_div₀, Complex.normSq_ofReal, Real.mul_self_sqrt hρ,
    map_mul, Complex.normSq_ofReal, ← sq, pathLossAmp_sq_eq_pathLossPow hy]

/-- Average per-device uplink transmit power
$\mathbb{E}[|p_{\mathbf{y}}^{\mathbf{x}}|^2] = \frac{2\rho}{2 + \alpha} \mathrm{Ei}(\mathrm{th}_1)
\frac{R^{\alpha + 2} - r_0^{\alpha + 2}}{R^2 - r_0^2}$. -/
noncomputable def averageUplinkPower (ρ α th₁ r₀ R : ℝ) : ℝ :=
  (2 * ρ / (2 + α)) * expIntegralE1 th₁ * ((R ^ (α + 2) - r₀ ^ (α + 2)) / (R ^ 2 - r₀ ^ 2))

theorem averageUplinkPower_def :
    averageUplinkPower = fun ρ α th₁ r₀ R ↦
      (2 * ρ / (2 + α)) * expIntegralE1 th₁ *
        ((R ^ (α + 2) - r₀ ^ (α + 2)) / (R ^ 2 - r₀ ^ 2)) := by
  unfold averageUplinkPower; rfl

@[simp]
theorem averageUplinkPower_apply (ρ α th₁ r₀ R : ℝ) :
    averageUplinkPower ρ α th₁ r₀ R =
      (2 * ρ / (2 + α)) * expIntegralE1 th₁ *
        ((R ^ (α + 2) - r₀ ^ (α + 2)) / (R ^ 2 - r₀ ^ 2)) := by
  unfold averageUplinkPower; rfl

/-- Factorization of average uplink transmit power into $\rho$ times the truncated inverse
Rayleigh gain expectation and the inverse path-loss spatial expectation over the MCP-H annulus. -/
theorem averageUplinkPower_eq_mul_integral {ρ α th₁ r₀ R : ℝ}
    (hr₀ : 0 ≤ r₀) (hR : r₀ < R) (hα : -2 < α) (hth₁ : 0 < th₁) :
    averageUplinkPower ρ α th₁ r₀ R =
      ρ * (∫ t, (Ioi th₁).indicator (fun t ↦ t⁻¹) t ∂ProbabilityTheory.expMeasure 1) *
        (∫ y, (pathLossPow α y)⁻¹ ∂mcphOffspringMeasure r₀ R) := by
  have hinv : (fun y : PlanarPoint ↦ (pathLossPow α y)⁻¹) = fun y ↦ ‖y‖ ^ α := by
    ext y
    rw [pathLossPow_apply, ← Real.rpow_neg (norm_nonneg y), neg_neg]
  rw [hinv, integral_expMeasure_one_indicator_inv_eq_expIntegralE1 hth₁,
    integral_mcphOffspringMeasure_norm_rpow hr₀ hR hα, averageUplinkPower_apply]
  ring

/-- Optimal uplink power parameter $\rho = \frac{(2 + \alpha)(R^2 - r_0^2)}{2
\mathrm{Ei}(\mathrm{th}_1)(R^{\alpha + 2} - r_0^{\alpha + 2})} P_{\mathrm{u}}$ achieving the
average power budget $P_{\mathrm{u}}$. -/
noncomputable def optimalPowerParam (P_u α th₁ r₀ R : ℝ) : ℝ :=
  ((2 + α) * (R ^ 2 - r₀ ^ 2)) /
    (2 * expIntegralE1 th₁ * (R ^ (α + 2) - r₀ ^ (α + 2))) * P_u

theorem optimalPowerParam_def :
    optimalPowerParam = fun P_u α th₁ r₀ R ↦
      ((2 + α) * (R ^ 2 - r₀ ^ 2)) /
        (2 * expIntegralE1 th₁ * (R ^ (α + 2) - r₀ ^ (α + 2))) * P_u := by
  unfold optimalPowerParam; rfl

@[simp]
theorem optimalPowerParam_apply (P_u α th₁ r₀ R : ℝ) :
    optimalPowerParam P_u α th₁ r₀ R =
      ((2 + α) * (R ^ 2 - r₀ ^ 2)) /
        (2 * expIntegralE1 th₁ * (R ^ (α + 2) - r₀ ^ (α + 2))) * P_u := by
  unfold optimalPowerParam; rfl

private lemma rpow_sub_rpow_pos {r₀ R γ : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ < R) (hγ : 0 < γ) :
    0 < R ^ γ - r₀ ^ γ :=
  sub_pos.mpr (Real.rpow_lt_rpow hr₀ hR hγ)

private lemma sq_sub_sq_pos {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ < R) :
    0 < R ^ 2 - r₀ ^ 2 := by
  nlinarith

/-- Strict positivity of the optimal power parameter $\rho$ when $P_{\mathrm{u}} > 0$,
$0 \le r_0 < R$, $\alpha > -2$, and $\mathrm{th}_1 > 0$. -/
theorem optimalPowerParam_pos {P_u α th₁ r₀ R : ℝ}
    (hPu : 0 < P_u) (hr₀ : 0 ≤ r₀) (hR : r₀ < R) (hα : -2 < α) (hth₁ : 0 < th₁) :
    0 < optimalPowerParam P_u α th₁ r₀ R := by
  rw [optimalPowerParam_apply]
  have hnum : 0 < (2 + α) * (R ^ 2 - r₀ ^ 2) :=
    mul_pos (by linarith) (sq_sub_sq_pos hr₀ hR)
  have hden : 0 < 2 * expIntegralE1 th₁ * (R ^ (α + 2) - r₀ ^ (α + 2)) :=
    mul_pos (mul_pos two_pos (expIntegralE1_pos hth₁))
      (rpow_sub_rpow_pos hr₀ hR (by linarith))
  exact mul_pos (div_pos hnum hden) hPu

/-- Evaluating the average uplink transmit power at $\rho = \mathrm{optimalPowerParam}$ saturates
the average power constraint at $P_{\mathrm{u}}$. -/
theorem averageUplinkPower_optimalPowerParam_eq {P_u α th₁ r₀ R : ℝ}
    (hr₀ : 0 ≤ r₀) (hR : r₀ < R) (hα : -2 < α) (hth₁ : 0 < th₁) :
    averageUplinkPower (optimalPowerParam P_u α th₁ r₀ R) α th₁ r₀ R = P_u := by
  have hα2 : 2 + α ≠ 0 := by linarith
  have hsq : R ^ 2 - r₀ ^ 2 ≠ 0 := (sq_sub_sq_pos hr₀ hR).ne'
  have hrp : R ^ (α + 2) - r₀ ^ (α + 2) ≠ 0 := (rpow_sub_rpow_pos hr₀ hR (by linarith)).ne'
  have hei : expIntegralE1 th₁ ≠ 0 := (expIntegralE1_pos hth₁).ne'
  rw [averageUplinkPower_apply, optimalPowerParam_apply]
  field_simp [hα2, hsq, hrp, hei]

/-- Any power parameter $\rho$ bounded above by $\mathrm{optimalPowerParam}$ satisfies the
average uplink transmit power constraint $\mathbb{E}[|p_{\mathbf{y}}^{\mathbf{x}}|^2] \le
P_{\mathrm{u}}$. -/
theorem averageUplinkPower_le_of_le {ρ P_u α th₁ r₀ R : ℝ}
    (hr₀ : 0 ≤ r₀) (hR : r₀ < R) (hα : -2 < α) (hth₁ : 0 < th₁)
    (hρ : ρ ≤ optimalPowerParam P_u α th₁ r₀ R) :
    averageUplinkPower ρ α th₁ r₀ R ≤ P_u := by
  have hcoeff :
      0 ≤ (2 / (2 + α)) * expIntegralE1 th₁ *
        ((R ^ (α + 2) - r₀ ^ (α + 2)) / (R ^ 2 - r₀ ^ 2)) := by
    refine mul_nonneg (mul_nonneg (div_nonneg zero_le_two (by linarith))
      (expIntegralE1_pos hth₁).le) ?_
    exact div_nonneg (rpow_sub_rpow_pos hr₀ hR (by linarith)).le (sq_sub_sq_pos hr₀ hR).le
  calc
    averageUplinkPower ρ α th₁ r₀ R
        = ρ * ((2 / (2 + α)) * expIntegralE1 th₁ *
            ((R ^ (α + 2) - r₀ ^ (α + 2)) / (R ^ 2 - r₀ ^ 2))) := by
          rw [averageUplinkPower_apply]; ring
    _ ≤ optimalPowerParam P_u α th₁ r₀ R * ((2 / (2 + α)) * expIntegralE1 th₁ *
            ((R ^ (α + 2) - r₀ ^ (α + 2)) / (R ^ 2 - r₀ ^ 2))) :=
          mul_le_mul_of_nonneg_right hρ hcoeff
    _ = averageUplinkPower (optimalPowerParam P_u α th₁ r₀ R) α th₁ r₀ R := by
          rw [averageUplinkPower_apply]; ring
    _ = P_u := averageUplinkPower_optimalPowerParam_eq hr₀ hR hα hth₁

/-! ### Polar Geometric Integral and Law-of-Cosines Positivity -/

/-- Three-dimensional polar geometric interference integral
$\int_{2r_0}^\infty \int_0^{2\pi} \int_{r_0}^R y (1 + x^2 / y^2 - 2(x/y)\cos\theta)^{-\alpha/2}
x\,dy\,d\theta\,dx$. -/
noncomputable def interferenceGeometricIntegral (α r₀ R : ℝ) : ℝ :=
  ∫ x in Set.Ioi (2 * r₀),
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ y in r₀..R, y * (1 + x ^ 2 / y ^ 2 - 2 * (x / y) * Real.cos θ) ^ (-α / 2) * x

theorem interferenceGeometricIntegral_def :
    interferenceGeometricIntegral = fun α r₀ R ↦
      ∫ x in Set.Ioi (2 * r₀),
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ y in r₀..R, y * (1 + x ^ 2 / y ^ 2 - 2 * (x / y) * Real.cos θ) ^ (-α / 2) * x := by
  unfold interferenceGeometricIntegral; rfl

@[simp]
theorem interferenceGeometricIntegral_apply (α r₀ R : ℝ) :
    interferenceGeometricIntegral α r₀ R =
      ∫ x in Set.Ioi (2 * r₀),
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ y in r₀..R, y * (1 + x ^ 2 / y ^ 2 - 2 * (x / y) * Real.cos θ) ^ (-α / 2) * x := by
  unfold interferenceGeometricIntegral; rfl

/-- Law-of-cosines positivity bound: for $0 < r_0 \le y \le R \le 2 r_0 < x$, the normalized
squared inter-cluster distance $1 + (x/y)^2 - 2(x/y)\cos\theta$ is bounded below by
$(x/y - 1)^2 > 0$. -/
theorem law_of_cosines_ratio_pos {x y θ r₀ R : ℝ}
    (hr₀ : 0 < r₀) (hR2 : R ≤ 2 * r₀) (hx : 2 * r₀ < x) (hy₀ : r₀ ≤ y) (hyR : y ≤ R) :
    0 < (x / y - 1) ^ 2 ∧ (x / y - 1) ^ 2 ≤ 1 + x ^ 2 / y ^ 2 - 2 * (x / y) * Real.cos θ := by
  have hy_pos : 0 < y := lt_of_lt_of_le hr₀ hy₀
  have hyx : y < x := lt_of_le_of_lt (hyR.trans hR2) hx
  have hxy_gt : 1 < x / y := (one_lt_div hy_pos).mpr hyx
  have hxy_pos : 0 < x / y := lt_trans zero_lt_one hxy_gt
  refine ⟨sq_pos_of_pos (sub_pos.mpr hxy_gt), ?_⟩
  have hid : (x / y - 1) ^ 2 = 1 + x ^ 2 / y ^ 2 - 2 * (x / y) * 1 := by ring
  rw [hid]
  nlinarith [Real.cos_le_one θ]

private noncomputable abbrev geomIntegrand (α x θ y : ℝ) : ℝ :=
  y * (1 + x ^ 2 / y ^ 2 - 2 * (x / y) * Real.cos θ) ^ (-α / 2) * x

private lemma integrableOn_Ioi_of_le_const_and_rpow {f : ℝ → ℝ} {a b C₁ C₂ p : ℝ}
    (ha : 0 < a) (hab : a < b) (hp : p < -1)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi a)))
    (hf_bd1 : ∀ x ∈ Ioc a b, ‖f x‖ ≤ C₁)
    (hf_bd2 : ∀ x ∈ Ioi b, ‖f x‖ ≤ C₂ * x ^ p) :
    IntegrableOn f (Ioi a) := by
  rw [← Ioc_union_Ioi_eq_Ioi hab.le]
  refine IntegrableOn.union ?_ ?_
  · have hconst : IntegrableOn (fun _ : ℝ ↦ C₁) (Ioc a b) :=
      integrableOn_const (by simp [Real.volume_Ioc])
    refine hconst.mono' (hf_meas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hf_bd1 x hx
  · have hrpow : IntegrableOn (fun x : ℝ ↦ C₂ * x ^ p) (Ioi b) :=
      (integrableOn_Ioi_rpow_of_lt hp (lt_trans ha hab)).const_mul C₂
    refine hrpow.mono' (hf_meas.mono_set (Ioi_subset_Ioi hab.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hf_bd2 x hx

private lemma geomIntegrand_continuous {α r₀ R : ℝ}
    (hr₀ : 0 < r₀) (hR2 : R < 2 * r₀) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ geomIntegrand α p.1 p.2.1 p.2.2)
      (Ioi (2 * r₀) ×ˢ (univ ×ˢ Icc r₀ R)) := by
  let S : Set (ℝ × ℝ × ℝ) := Ioi (2 * r₀) ×ˢ (univ ×ˢ Icc r₀ R)
  have hy_ne : ∀ p ∈ S, p.2.2 ≠ 0 := fun p hp ↦ (lt_of_lt_of_le hr₀ hp.2.2.1).ne'
  have hy2_ne : ∀ p ∈ S, p.2.2 ^ 2 ≠ 0 := fun p hp ↦ pow_ne_zero 2 (hy_ne p hp)
  have h1 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 / p.2.2 ^ 2) S :=
    ((continuous_fst.pow 2).continuousOn).div
      ((continuous_snd.comp continuous_snd).pow 2).continuousOn hy2_ne
  have h2 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ 2 * (p.1 / p.2.2) * Real.cos p.2.1) S :=
    (continuousOn_const.mul (continuous_fst.continuousOn.div
      (continuous_snd.comp continuous_snd).continuousOn hy_ne)).mul
      (Real.continuous_cos.comp (continuous_fst.comp continuous_snd)).continuousOn
  have hbase : ContinuousOn
      (fun p : ℝ × ℝ × ℝ ↦ 1 + p.1 ^ 2 / p.2.2 ^ 2 - 2 * (p.1 / p.2.2) * Real.cos p.2.1) S :=
    (continuousOn_const.add h1).sub h2
  have hrpow : ContinuousOn
      (fun p : ℝ × ℝ × ℝ ↦
        (1 + p.1 ^ 2 / p.2.2 ^ 2 - 2 * (p.1 / p.2.2) * Real.cos p.2.1) ^ (-α / 2)) S :=
    hbase.rpow_const fun p hp ↦ Or.inl <| by
      have hlow := law_of_cosines_ratio_pos (θ := p.2.1) hr₀ hR2.le hp.1 hp.2.2.1 hp.2.2.2
      exact (lt_of_lt_of_le hlow.1 hlow.2).ne'
  exact ((continuous_snd.comp continuous_snd).continuousOn.mul hrpow).mul
    continuous_fst.continuousOn

private lemma measurable_geomIntegrand (α : ℝ) :
    Measurable (fun q : (ℝ × ℝ) × ℝ ↦ geomIntegrand α q.1.1 q.1.2 q.2) := by
  have hx : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) := measurable_fst.comp measurable_fst
  have hθ : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) := measurable_snd.comp measurable_fst
  have hy : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.2) := measurable_snd
  have hbase : Measurable
      (fun q : (ℝ × ℝ) × ℝ ↦ 1 + q.1.1 ^ 2 / q.2 ^ 2 - 2 * (q.1.1 / q.2) * Real.cos q.1.2) :=
    ((measurable_const (a := (1 : ℝ))).add ((hx.pow_const 2).div (hy.pow_const 2))).sub
      (((measurable_const (a := (2 : ℝ))).mul (hx.div hy)).mul (Real.measurable_cos.comp hθ))
  exact (hy.mul (hbase.pow_const (-α / 2))).mul hx

private lemma geomIntegrand_upper_bound {α r₀ R x θ y : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hR2 : R < 2 * r₀) (hα : 2 < α)
    (hx : 2 * r₀ < x) (hy₀ : r₀ ≤ y) (hyR : y ≤ R) :
    0 ≤ geomIntegrand α x θ y ∧
      geomIntegrand α x θ y ≤ R ^ (α + 1) * (x - R) ^ (-α) * x := by
  have hR_pos : 0 < R := lt_trans hr₀ hR
  have hy_pos : 0 < y := lt_of_lt_of_le hr₀ hy₀
  have hx_pos : 0 < x := by linarith
  have hxy_sub_pos : 0 < x - y := by linarith
  have hxR_sub_pos : 0 < x - R := by linarith
  have hlow := law_of_cosines_ratio_pos (θ := θ) hr₀ hR2.le hx hy₀ hyR
  have hbase_pos : 0 < 1 + x ^ 2 / y ^ 2 - 2 * (x / y) * Real.cos θ :=
    lt_of_lt_of_le hlow.1 hlow.2
  have hnonneg : 0 ≤ geomIntegrand α x θ y :=
    mul_nonneg (mul_nonneg hy_pos.le (Real.rpow_nonneg hbase_pos.le _)) hx_pos.le
  have hrpow1 :
      (1 + x ^ 2 / y ^ 2 - 2 * (x / y) * Real.cos θ) ^ (-α / 2) ≤
        ((x / y - 1) ^ 2) ^ (-α / 2) :=
    Real.rpow_le_rpow_of_nonpos hlow.1 hlow.2 (by linarith)
  have hsq_eq : ((x / y - 1) ^ 2) ^ (-α / 2) = (x / y - 1) ^ (-α) := by
    have h1 : 0 < x / y - 1 := sub_pos.mpr ((one_lt_div hy_pos).mpr (by linarith))
    rw [← Real.rpow_natCast (x / y - 1) 2, ← Real.rpow_mul h1.le]
    ring_nf
  have hdiv_eq : (x / y - 1) ^ (-α) = y ^ α * (x - y) ^ (-α) := by
    have hxy_eq : x / y - 1 = (x - y) / y := by field_simp [hy_pos.ne']
    rw [hxy_eq, Real.div_rpow hxy_sub_pos.le hy_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hy_pos.le, neg_neg, mul_comm]
  have hrpow_y : y ^ α ≤ R ^ α := Real.rpow_le_rpow hy_pos.le hyR (by linarith)
  have hrpow_x : (x - y) ^ (-α) ≤ (x - R) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hxR_sub_pos (by linarith) (by linarith)
  have hprod :
      (1 + x ^ 2 / y ^ 2 - 2 * (x / y) * Real.cos θ) ^ (-α / 2) ≤
        R ^ α * (x - R) ^ (-α) := by
    calc
      (1 + x ^ 2 / y ^ 2 - 2 * (x / y) * Real.cos θ) ^ (-α / 2)
          ≤ ((x / y - 1) ^ 2) ^ (-α / 2) := hrpow1
      _ = y ^ α * (x - y) ^ (-α) := by rw [hsq_eq, hdiv_eq]
      _ ≤ R ^ α * (x - R) ^ (-α) :=
          mul_le_mul hrpow_y hrpow_x (Real.rpow_nonneg hxy_sub_pos.le _)
            (Real.rpow_nonneg hR_pos.le _)
  refine ⟨hnonneg, ?_⟩
  calc
    geomIntegrand α x θ y
        ≤ R * (R ^ α * (x - R) ^ (-α)) * x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hyR hprod (Real.rpow_nonneg hbase_pos.le _) hR_pos.le) hx_pos.le
    _ = R ^ (α + 1) * (x - R) ^ (-α) * x := by
          rw [Real.rpow_add_one hR_pos.ne']; ring

private lemma continuous_innerThetaIntegral {α r₀ R x : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hR2 : R < 2 * r₀) (hα : 2 < α) (hx : 2 * r₀ < x) :
    Continuous (fun θ ↦ ∫ y in r₀..R, geomIntegrand α x θ y) := by
  have hcont := geomIntegrand_continuous (α := α) hr₀ hR2
  refine intervalIntegral.continuous_of_dominated_interval
    (bound := fun _ ↦ R ^ (α + 1) * (x - R) ^ (-α) * x) ?_ ?_ intervalIntegrable_const ?_
  · intro θ
    exact (hcont.comp (Continuous.continuousOn (f := fun y : ℝ ↦ (x, θ, y)) (by fun_prop))
      (fun y hy ↦ ⟨hx, mem_univ _, uIcc_of_le hR.le ▸ uIoc_subset_uIcc hy⟩)).aestronglyMeasurable
      measurableSet_uIoc
  · intro θ
    filter_upwards with y hy
    rw [uIoc_of_le hR.le] at hy
    have hbd := geomIntegrand_upper_bound (θ := θ) hr₀ hR hR2 hα hx hy.1.le hy.2
    rw [Real.norm_of_nonneg hbd.1]
    exact hbd.2
  · filter_upwards with y hy
    rw [uIoc_of_le hR.le] at hy
    exact hcont.comp_continuous (f := fun θ : ℝ ↦ (x, θ, y)) (by fun_prop)
      (fun θ ↦ ⟨hx, mem_univ _, ⟨hy.1.le, hy.2⟩⟩)

private lemma outerGeomIntegrand_point_bound {α r₀ R x : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hR2 : R < 2 * r₀) (hα : 2 < α) (hx : 2 * r₀ < x) :
    ‖∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ y in r₀..R, geomIntegrand α x θ y‖ ≤
      (2 * Real.pi * (R - r₀) * R ^ (α + 1)) * (x - R) ^ (-α) * x := by
  have hcont := geomIntegrand_continuous (α := α) hr₀ hR2
  let B : ℝ := R ^ (α + 1) * (x - R) ^ (-α) * x
  have hinner_nonneg : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      0 ≤ ∫ y in r₀..R, geomIntegrand α x θ y := fun θ _ ↦
    intervalIntegral.integral_nonneg hR.le fun y hy ↦
      (geomIntegrand_upper_bound hr₀ hR hR2 hα hx hy.1 hy.2).1
  have hinner_le : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ∫ y in r₀..R, geomIntegrand α x θ y ≤ (R - r₀) * B := by
    intro θ _
    have hint_y : IntervalIntegrable (geomIntegrand α x θ) volume r₀ R :=
      (hcont.comp (Continuous.continuousOn (f := fun y : ℝ ↦ (x, θ, y)) (by fun_prop))
        (fun y hy ↦ ⟨hx, mem_univ _, by rwa [uIcc_of_le hR.le] at hy⟩)).intervalIntegrable
    calc
      ∫ y in r₀..R, geomIntegrand α x θ y
          ≤ ∫ _ in r₀..R, B :=
            intervalIntegral.integral_mono_on hR.le hint_y intervalIntegrable_const
              fun y hy ↦ (geomIntegrand_upper_bound hr₀ hR hR2 hα hx hy.1 hy.2).2
      _ = (R - r₀) * B := by rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg Real.two_pi_pos.le hinner_nonneg)]
  have hint_θ : IntervalIntegrable (fun θ ↦ ∫ y in r₀..R, geomIntegrand α x θ y)
      volume 0 (2 * Real.pi) :=
    (continuous_innerThetaIntegral hr₀ hR hR2 hα hx).intervalIntegrable 0 (2 * Real.pi)
  calc
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ y in r₀..R, geomIntegrand α x θ y
        ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (R - r₀) * B :=
          intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_θ
            intervalIntegrable_const hinner_le
    _ = (2 * Real.pi * (R - r₀) * R ^ (α + 1)) * (x - R) ^ (-α) * x := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          dsimp only [B]
          ring

private lemma outerGeomIntegrand_integrableOn {α r₀ R : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hR2 : R < 2 * r₀) (hα : 2 < α) :
    IntegrableOn
      (fun x ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ y in r₀..R, geomIntegrand α x θ y)
      (Ioi (2 * r₀)) := by
  have hprod_meas :
      StronglyMeasurable (fun p : ℝ × ℝ ↦ ∫ y in r₀..R, geomIntegrand α p.1 p.2 y) := by
    simpa only [intervalIntegral.integral_of_le hR.le] using
      (measurable_geomIntegrand α).stronglyMeasurable.integral_prod_right'
  have hmeas_x : StronglyMeasurable
      (fun x ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ y in r₀..R, geomIntegrand α x θ y) := by
    simpa only [intervalIntegral.integral_of_le Real.two_pi_pos.le] using
      hprod_meas.integral_prod_right'
  let C₀ : ℝ := 2 * Real.pi * (R - r₀) * R ^ (α + 1)
  have hC₀ : 0 ≤ C₀ :=
    mul_nonneg (mul_nonneg Real.two_pi_pos.le (sub_nonneg.mpr hR.le))
      (Real.rpow_nonneg (by linarith) _)
  refine integrableOn_Ioi_of_le_const_and_rpow (by linarith) (by linarith : 2 * r₀ < 2 * R)
    (p := 1 - α) (by linarith) hmeas_x.aestronglyMeasurable
    (C₁ := C₀ * (2 * r₀ - R) ^ (-α) * (2 * R))
    (C₂ := C₀ * (2 : ℝ) ^ α) ?_ ?_
  · intro x hx
    have hxR_gt : 2 * r₀ - R < x - R := by linarith [hx.1]
    have hxR_pos : 0 < 2 * r₀ - R := by linarith
    have hrp : (x - R) ^ (-α) ≤ (2 * r₀ - R) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hxR_pos hxR_gt.le (by linarith)
    calc
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ y in r₀..R, geomIntegrand α x θ y‖
          ≤ C₀ * (x - R) ^ (-α) * x := outerGeomIntegrand_point_bound hr₀ hR hR2 hα hx.1
      _ ≤ C₀ * (2 * r₀ - R) ^ (-α) * (2 * R) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrp hC₀) hx.2 (by linarith [hx.1])
            (mul_nonneg hC₀ (Real.rpow_nonneg hxR_pos.le _))
  · intro x hx
    have hR_pos : 0 < R := lt_trans hr₀ hR
    have hx_pos : 0 < x := by linarith [mem_Ioi.mp hx]
    have hxR_gt : x / 2 < x - R := by linarith [mem_Ioi.mp hx]
    have hx2_pos : 0 < x / 2 := half_pos hx_pos
    have hrp : (x - R) ^ (-α) ≤ (x / 2) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hx2_pos hxR_gt.le (by linarith)
    have hdiv : (x / 2) ^ (-α) = (2 : ℝ) ^ α * x ^ (-α) := by
      rw [Real.div_rpow hx_pos.le zero_le_two, div_eq_mul_inv,
        ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
    calc
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ y in r₀..R, geomIntegrand α x θ y‖
          ≤ C₀ * (x - R) ^ (-α) * x :=
            outerGeomIntegrand_point_bound hr₀ hR hR2 hα (by linarith [mem_Ioi.mp hx])
      _ ≤ C₀ * ((2 : ℝ) ^ α * x ^ (-α)) * x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hrp.trans_eq hdiv) hC₀) hx_pos.le
      _ = (C₀ * (2 : ℝ) ^ α) * x ^ (1 - α) := by
          have hexp : x ^ (-α) * x = x ^ (1 - α) := by
            have h1 : x ^ (-α) * x ^ (1 : ℝ) = x ^ (-α + 1) :=
              (Real.rpow_add hx_pos _ _).symm
            rw [Real.rpow_one] at h1
            convert h1 using 2
            ring
          calc
            C₀ * ((2 : ℝ) ^ α * x ^ (-α)) * x
                = (C₀ * (2 : ℝ) ^ α) * (x ^ (-α) * x) := by ring
            _ = (C₀ * (2 : ℝ) ^ α) * x ^ (1 - α) := by rw [hexp]

/-- Strict positivity of the polar geometric interference integral for $0 < r_0 < R < 2 r_0$
and path-loss exponent $\alpha > 2$. -/
theorem interferenceGeometricIntegral_pos {α r₀ R : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hR2 : R < 2 * r₀) (hα : 2 < α) :
    0 < interferenceGeometricIntegral α r₀ R := by
  rw [interferenceGeometricIntegral_apply]
  have hint := outerGeomIntegrand_integrableOn hr₀ hR hR2 hα
  have hcont := geomIntegrand_continuous (α := α) hr₀ hR2
  have hpt_pos : ∀ x ∈ Ioi (2 * r₀),
      0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ y in r₀..R, geomIntegrand α x θ y := by
    intro x hx
    have hinner_pos : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        0 < ∫ y in r₀..R, geomIntegrand α x θ y := by
      intro θ _
      refine intervalIntegral.integral_pos hR ?_ ?_ ?_
      · exact hcont.comp (Continuous.continuousOn (f := fun y : ℝ ↦ (x, θ, y)) (by fun_prop))
          (fun y hy ↦ ⟨hx, mem_univ _, hy⟩)
      · intro y hy
        exact (geomIntegrand_upper_bound hr₀ hR hR2 hα hx hy.1.le hy.2).1
      · refine ⟨R, right_mem_Icc.mpr hR.le, ?_⟩
        have hlow := law_of_cosines_ratio_pos (θ := θ) hr₀ hR2.le hx hR.le le_rfl
        have hbase_pos := lt_of_lt_of_le hlow.1 hlow.2
        exact mul_pos (mul_pos (lt_trans hr₀ hR) (Real.rpow_pos_of_pos hbase_pos _))
          (by linarith [mem_Ioi.mp hx])
    refine intervalIntegral.integral_pos Real.two_pi_pos ?_ ?_ ?_
    · exact (continuous_innerThetaIntegral hr₀ hR hR2 hα hx).continuousOn
    · intro θ hθ
      exact (hinner_pos θ (Ioc_subset_Icc_self hθ)).le
    · exact ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le,
        hinner_pos 0 (left_mem_Icc.mpr Real.two_pi_pos.le)⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact (hpt_pos x hx).le) hint]
  have hsup : Function.support (fun x ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ y in r₀..R, geomIntegrand α x θ y) ∩ Ioi (2 * r₀) = Ioi (2 * r₀) := by
    ext x
    simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
    intro hx
    exact (hpt_pos x hx).ne'
  rw [hsup, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-! ### Campbell's Theorem and Inter-Cluster Uplink Interference Power -/

/-- Expected path-loss ratio $\mathbb{E}_{\mathbf{y}}[\|\mathbf{x} + \mathbf{y}\|^{-\alpha} /
\|\mathbf{y}\|^{-\alpha}]$ for a single interfering cluster centered at $\mathbf{x} \in
\mathbb{R}^2$. -/
noncomputable def clusterInterferenceKernel (α r₀ R : ℝ) (x : PlanarPoint) : ℝ :=
  ∫ y, pathLossPow α (x + y) / pathLossPow α y ∂mcphOffspringMeasure r₀ R

theorem clusterInterferenceKernel_def :
    clusterInterferenceKernel = fun α r₀ R x ↦
      ∫ y, pathLossPow α (x + y) / pathLossPow α y ∂mcphOffspringMeasure r₀ R := by
  unfold clusterInterferenceKernel; rfl

@[simp]
theorem clusterInterferenceKernel_apply (α r₀ R : ℝ) (x : PlanarPoint) :
    clusterInterferenceKernel α r₀ R x =
      ∫ y, pathLossPow α (x + y) / pathLossPow α y ∂mcphOffspringMeasure r₀ R := by
  unfold clusterInterferenceKernel; rfl

private lemma clusterInterferenceKernel_nonneg (α r₀ R : ℝ) (x : PlanarPoint) :
    0 ≤ clusterInterferenceKernel α r₀ R x := by
  rw [clusterInterferenceKernel_apply]
  exact integral_nonneg fun y ↦ div_nonneg (pathLossPow_nonneg α _) (pathLossPow_nonneg α _)

private lemma norm_sq_add_polarCoord_symm (rx φx ry φy : ℝ) :
    ‖planarPointEquivProd.symm (polarCoord.symm (rx, φx)) +
      planarPointEquivProd.symm (polarCoord.symm (ry, φy))‖ ^ 2 =
      rx ^ 2 + ry ^ 2 + 2 * rx * ry * Real.cos (φy - φx) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, planarPointEquivProd_symm_apply, polarCoord_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  calc
    (rx * Real.cos φx + ry * Real.cos φy) ^ 2 + (rx * Real.sin φx + ry * Real.sin φy) ^ 2
        = rx ^ 2 * (Real.cos φx ^ 2 + Real.sin φx ^ 2) +
          ry ^ 2 * (Real.cos φy ^ 2 + Real.sin φy ^ 2) +
          2 * rx * ry * (Real.cos φy * Real.cos φx + Real.sin φy * Real.sin φx) := by ring
    _ = rx ^ 2 + ry ^ 2 + 2 * rx * ry * Real.cos (φy - φx) := by
          rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, ← Real.cos_sub]
          ring

private lemma pathLossPow_ratio_polar {α r₀ R rx φx ry φy : ℝ}
    (hr₀ : 0 < r₀) (hR2 : R < 2 * r₀) (hx : 2 * r₀ < rx) (hy₀ : r₀ ≤ ry) (hyR : ry ≤ R) :
    pathLossPow α
      (planarPointEquivProd.symm (polarCoord.symm (rx, φx)) +
        planarPointEquivProd.symm (polarCoord.symm (ry, φy))) /
      pathLossPow α (planarPointEquivProd.symm (polarCoord.symm (ry, φy))) =
      (1 + rx ^ 2 / ry ^ 2 - 2 * (rx / ry) * Real.cos (φy - φx + Real.pi)) ^ (-α / 2) := by
  have hry_pos : 0 < ry := lt_of_lt_of_le hr₀ hy₀
  have hlow := law_of_cosines_ratio_pos (θ := φy - φx + Real.pi) hr₀ hR2.le hx hy₀ hyR
  have hratio_pos : 0 < 1 + rx ^ 2 / ry ^ 2 - 2 * (rx / ry) * Real.cos (φy - φx + Real.pi) :=
    lt_of_lt_of_le hlow.1 hlow.2
  have hcos_shift : Real.cos (φy - φx + Real.pi) = -Real.cos (φy - φx) := Real.cos_add_pi _
  have hnorm_sum_sq :
      ‖planarPointEquivProd.symm (polarCoord.symm (rx, φx)) +
        planarPointEquivProd.symm (polarCoord.symm (ry, φy))‖ ^ 2 =
        ry ^ 2 * (1 + rx ^ 2 / ry ^ 2 - 2 * (rx / ry) * Real.cos (φy - φx + Real.pi)) := by
    rw [norm_sq_add_polarCoord_symm, hcos_shift]
    field_simp [hry_pos.ne']
    ring
  have hnorm_y_sq :
      ‖planarPointEquivProd.symm (polarCoord.symm (ry, φy))‖ ^ 2 = ry ^ 2 := by
    rw [norm_sq_planarPointEquivProd_symm]
    simp only [polarCoord_symm_apply]
    calc
      (ry * Real.cos φy) ^ 2 + (ry * Real.sin φy) ^ 2
          = ry ^ 2 * (Real.cos φy ^ 2 + Real.sin φy ^ 2) := by ring
      _ = ry ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hpow_eq (u : PlanarPoint) : pathLossPow α u = (‖u‖ ^ 2) ^ (-α / 2) := by
    rw [pathLossPow_apply, ← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (norm_nonneg u)]
    ring_nf
  rw [hpow_eq, hpow_eq, hnorm_sum_sq, hnorm_y_sq,
    ← Real.div_rpow (mul_nonneg (sq_nonneg ry) hratio_pos.le) (sq_nonneg ry),
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hry_pos.ne')]

private lemma clusterInterferenceKernel_polar {α r₀ R rx φx : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hR2 : R < 2 * r₀) (hx : 2 * r₀ < rx) :
    clusterInterferenceKernel α r₀ R (planarPointEquivProd.symm (polarCoord.symm (rx, φx))) =
      (Real.pi * (R ^ 2 - r₀ ^ 2))⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ ry in r₀..R, ry * (1 + rx ^ 2 / ry ^ 2 - 2 * (rx / ry) * Real.cos θ) ^ (-α / 2) := by
  have hpos : 0 < Real.pi * (R ^ 2 - r₀ ^ 2) :=
    mul_pos Real.pi_pos (sq_sub_sq_pos hr₀.le hR)
  rw [clusterInterferenceKernel_apply, mcphOffspringMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_eq_mul]
  congr 1
  let xPt := planarPointEquivProd.symm (polarCoord.symm (rx, φx))
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | r₀ ≤ ‖planarPointEquivProd.symm q‖ ∧
    ‖planarPointEquivProd.symm q‖ ≤ R}
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_const continuous_norm).measurableSet.preimage
      planarPointEquivProd.symm.measurable |>.inter
      ((isClosed_le continuous_norm continuous_const).measurableSet.preimage
        planarPointEquivProd.symm.measurable)
  have hpre : planarPointEquivProd.symm ⁻¹' mcphAnnulus r₀ R = S := by
    ext q; simp only [mem_preimage, mem_mcphAnnulus, S, mem_ofPred_eq]
  rw [← volume_preserving_planarPointEquivProd.symm.setIntegral_preimage_emb
    planarPointEquivProd.symm.measurableEmbedding
    (fun y ↦ pathLossPow α (xPt + y) / pathLossPow α y) (mcphAnnulus r₀ R),
    hpre, ← integral_indicator hS_meas, ← integral_comp_polarCoord_symm]
  have hae_pol : ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ polarCoord.target →
      p.1 • S.indicator
        (fun q ↦ pathLossPow α (xPt + planarPointEquivProd.symm q) /
          pathLossPow α (planarPointEquivProd.symm q)) (polarCoord.symm p) =
      (Ioc r₀ R ×ˢ Ioo (-Real.pi) Real.pi).indicator
        (fun p : ℝ × ℝ ↦
          p.1 * (1 + rx ^ 2 / p.1 ^ 2 - 2 * (rx / p.1) * Real.cos (p.2 - φx + Real.pi)) ^
            (-α / 2)) p := by
    have hnull : volume (({r₀} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp_ne hp_target
    have hp1_ne : p.1 ≠ r₀ := fun h ↦ hp_ne ⟨h, mem_univ _⟩
    rw [polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at hp_target
    have hnorm : ‖planarPointEquivProd.symm (polarCoord.symm p)‖ = p.1 := by
      rw [norm_planarPointEquivProd_symm]
      simp only [polarCoord_symm_apply]
      have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        calc
          (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
              = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
          _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hsq, Real.sqrt_sq hp_target.1.le]
    by_cases hp_in : p.1 ∈ Ioc r₀ R
    · have hpS : polarCoord.symm p ∈ S := by
        simp only [S, mem_ofPred_eq, hnorm]; exact ⟨hp_in.1.le, hp_in.2⟩
      rw [indicator_of_mem hpS, indicator_of_mem (mk_mem_prod hp_in hp_target.2), smul_eq_mul,
        pathLossPow_ratio_polar hr₀ hR2 hx hp_in.1.le hp_in.2]
    · have hpS : polarCoord.symm p ∉ S := by
        simp only [S, mem_ofPred_eq, hnorm, not_and_or, not_le]
        rcases lt_or_gt_of_ne hp1_ne with hlt | hgt
        · exact Or.inl hlt
        · exact Or.inr (not_le.mp fun hle ↦ hp_in ⟨hgt, hle⟩)
      rw [indicator_of_notMem hpS, indicator_of_notMem (fun h ↦ hp_in (mem_prod.mp h).1), smul_zero]
  have htarget_meas : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]; exact (isOpen_Ioi.prod isOpen_Ioo).measurableSet
  have hinter : polarCoord.target ∩ (Ioc r₀ R ×ˢ Ioo (-Real.pi) Real.pi) =
      Ioc r₀ R ×ˢ Ioo (-Real.pi) Real.pi := by
    rw [polarCoord_target]
    exact inter_eq_right.mpr (prod_mono (fun r hr ↦ lt_of_lt_of_le hr₀ hr.1.le) Subset.rfl)
  have hcont_rect : ContinuousOn
      (fun p : ℝ × ℝ ↦
        p.1 * (1 + rx ^ 2 / p.1 ^ 2 - 2 * (rx / p.1) * Real.cos (p.2 - φx + Real.pi)) ^
          (-α / 2))
      (Icc r₀ R ×ˢ Icc (-Real.pi) Real.pi) := by
    have hcont3 := geomIntegrand_continuous (α := α) hr₀ hR2
    refine ((hcont3.comp
      (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ (rx, p.2 - φx + Real.pi, p.1)) (by fun_prop))
      (fun p hp ↦ ⟨hx, mem_univ _, (mem_prod.mp hp).1⟩)).mul_const rx⁻¹).congr ?_
    intro p _
    dsimp only [Function.comp_apply, geomIntegrand]
    rw [mul_assoc _ rx rx⁻¹, mul_inv_cancel₀ (by linarith : 0 < rx).ne', mul_one]
  rw [setIntegral_congr_ae htarget_meas hae_pol,
    setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo), hinter,
    Measure.volume_eq_prod, MeasureTheory.setIntegral_prod]
  · rw [← intervalIntegral.integral_of_le hR.le,
      intervalIntegral.integral_congr_ae (ae_of_all _ fun _ _ ↦ by
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)])]
    have hperiod : ∀ ry ∈ uIoc r₀ R,
        ∫ φy in (-Real.pi)..Real.pi,
          ry * (1 + rx ^ 2 / ry ^ 2 - 2 * (rx / ry) * Real.cos (φy - φx + Real.pi)) ^ (-α / 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ry * (1 + rx ^ 2 / ry ^ 2 - 2 * (rx / ry) * Real.cos θ) ^ (-α / 2) := by
      intro ry _
      let g : ℝ → ℝ := fun θ ↦
        ry * (1 + rx ^ 2 / ry ^ 2 - 2 * (rx / ry) * Real.cos θ) ^ (-α / 2)
      have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
        simp only [g, Real.cos_add_two_pi]
      have hshift :
          (∫ φy in (-Real.pi)..Real.pi, g (φy + (-φx + Real.pi))) =
            ∫ θ in (-Real.pi + (-φx + Real.pi))..(Real.pi + (-φx + Real.pi)), g θ :=
        intervalIntegral.integral_comp_add_right g (-φx + Real.pi)
      have heq_add : ∀ φy : ℝ, φy - φx + Real.pi = φy + (-φx + Real.pi) := fun _ ↦ by ring
      simp_rw [heq_add]
      change (∫ φy in (-Real.pi)..Real.pi, g (φy + (-φx + Real.pi))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ
      rw [hshift]
      have hlim1 : Real.pi + (-φx + Real.pi) = (-Real.pi + (-φx + Real.pi)) + 2 * Real.pi := by
        ring
      rw [hlim1]
      simpa only [zero_add] using hg_per.intervalIntegral_add_eq (-Real.pi + (-φx + Real.pi)) 0
    have hcongr_ry :
        (∫ ry in r₀..R, ∫ φy in (-Real.pi)..Real.pi,
          ry * (1 + rx ^ 2 / ry ^ 2 - 2 * (rx / ry) * Real.cos (φy - φx + Real.pi)) ^ (-α / 2)) =
        ∫ ry in r₀..R, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ry * (1 + rx ^ 2 / ry ^ 2 - 2 * (rx / ry) * Real.cos θ) ^ (-α / 2) :=
      intervalIntegral.integral_congr_ae (ae_of_all _ hperiod)
    rw [hcongr_ry]
    have hcont_swap : ContinuousOn
        (fun p : ℝ × ℝ ↦ p.1 * (1 + rx ^ 2 / p.1 ^ 2 - 2 * (rx / p.1) * Real.cos p.2) ^ (-α / 2))
        (Icc r₀ R ×ˢ Icc 0 (2 * Real.pi)) := by
      have hcont3 := geomIntegrand_continuous (α := α) hr₀ hR2
      refine ((hcont3.comp (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ (rx, p.2, p.1))
        (by fun_prop)) (fun p hp ↦ ⟨hx, mem_univ _, (mem_prod.mp hp).1⟩)).mul_const rx⁻¹).congr ?_
      intro p _
      dsimp only [Function.comp_apply, geomIntegrand]
      rw [mul_assoc _ rx rx⁻¹, mul_inv_cancel₀ (by linarith : 0 < rx).ne', mul_one]
    have hint_swap : IntegrableOn
        (fun p : ℝ × ℝ ↦ p.1 * (1 + rx ^ 2 / p.1 ^ 2 - 2 * (rx / p.1) * Real.cos p.2) ^ (-α / 2))
        (uIoc r₀ R ×ˢ uIoc 0 (2 * Real.pi)) := by
      rw [uIoc_of_le hR.le, uIoc_of_le Real.two_pi_pos.le]
      exact (hcont_swap.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact MeasureTheory.intervalIntegral_intervalIntegral_swap hint_swap
  · exact (hcont_rect.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)

private lemma measurable_clusterInterferenceKernel (α r₀ R : ℝ)
    (hr₀ : 0 ≤ r₀) (hR : r₀ < R) :
    Measurable (clusterInterferenceKernel α r₀ R) := by
  let _ := isProbabilityMeasure_mcphOffspringMeasure hr₀ hR
  have h2 : Measurable
      (fun q : PlanarPoint × PlanarPoint ↦ pathLossPow α (q.1 + q.2) / pathLossPow α q.2) := by
    simp_rw [pathLossPow_def]
    have hnum : Measurable (fun q : PlanarPoint × PlanarPoint ↦ ‖q.1 + q.2‖ ^ (-α)) :=
      ((continuous_norm.comp continuous_add).measurable).pow_const (-α)
    have hden : Measurable (fun q : PlanarPoint × PlanarPoint ↦ ‖q.2‖ ^ (-α)) :=
      ((continuous_norm.comp continuous_snd).measurable).pow_const (-α)
    exact hnum.div hden
  exact h2.stronglyMeasurable.integral_prod_right'.measurable

private lemma integrableOn_and_setIntegral_clusterInterferenceKernel
    {α r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R) (hR2 : R < 2 * r₀) (hα : 2 < α) :
    IntegrableOn (clusterInterferenceKernel α r₀ R) {x : PlanarPoint | 2 * r₀ < ‖x‖} ∧
      ∫ x in {x : PlanarPoint | 2 * r₀ < ‖x‖}, clusterInterferenceKernel α r₀ R x =
        (2 / (R ^ 2 - r₀ ^ 2)) * interferenceGeometricIntegral α r₀ R := by
  let extSet : Set PlanarPoint := {x : PlanarPoint | 2 * r₀ < ‖x‖}
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 2 * r₀ < ‖planarPointEquivProd.symm q‖}
  have hext_meas : MeasurableSet extSet :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hS_meas : MeasurableSet S :=
    hext_meas.preimage planarPointEquivProd.symm.measurable
  have hpre : planarPointEquivProd.symm ⁻¹' extSet = S := by
    ext q; simp only [mem_preimage, extSet, S, mem_ofPred_eq]
  let c₀ : ℝ := (Real.pi * (R ^ 2 - r₀ ^ 2))⁻¹
  let Φ : ℝ × ℝ → ℝ := fun p ↦
    c₀ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ ry in r₀..R, geomIntegrand α p.1 θ ry
  have hΦ_int : IntegrableOn Φ (Ioi (2 * r₀) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    have h1 := (outerGeomIntegrand_integrableOn hr₀ hR hR2 hα).const_mul c₀
    have h2 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (-Real.pi) Real.pi) :=
      integrableOn_const (by simp [Real.volume_Ioo])
    have hmul := h1.mul_prod h2
    simp only [mul_one] at hmul
    exact hmul
  have hae_pol : ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ polarCoord.target →
      p.1 • S.indicator
        (fun q ↦ clusterInterferenceKernel α r₀ R (planarPointEquivProd.symm q))
        (polarCoord.symm p) =
      (Ioi (2 * r₀) ×ˢ Ioo (-Real.pi) Real.pi).indicator Φ p := by
    have hnull : volume (({2 * r₀} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp_ne hp_target
    have hp1_ne : p.1 ≠ 2 * r₀ := fun h ↦ hp_ne ⟨h, mem_univ _⟩
    rw [polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at hp_target
    have hnorm : ‖planarPointEquivProd.symm (polarCoord.symm p)‖ = p.1 := by
      rw [norm_planarPointEquivProd_symm]
      simp only [polarCoord_symm_apply]
      have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        calc
          (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
              = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
          _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hsq, Real.sqrt_sq hp_target.1.le]
    by_cases hp_in : 2 * r₀ < p.1
    · have hpS : polarCoord.symm p ∈ S := by simp only [S, mem_ofPred_eq, hnorm]; exact hp_in
      rw [indicator_of_mem hpS, indicator_of_mem (mk_mem_prod hp_in hp_target.2), smul_eq_mul,
        clusterInterferenceKernel_polar hr₀ hR hR2 hp_in]
      dsimp only [Φ, c₀]
      simp_rw [intervalIntegral.integral_mul_const]
      ring
    · have hpS : polarCoord.symm p ∉ S := by simp only [S, mem_ofPred_eq, hnorm]; exact hp_in
      rw [indicator_of_notMem hpS, indicator_of_notMem (fun h ↦ hp_in (mem_prod.mp h).1), smul_zero]
  have htarget_meas : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]; exact (isOpen_Ioi.prod isOpen_Ioo).measurableSet
  have hinter : polarCoord.target ∩ (Ioi (2 * r₀) ×ˢ Ioo (-Real.pi) Real.pi) =
      Ioi (2 * r₀) ×ˢ Ioo (-Real.pi) Real.pi := by
    rw [polarCoord_target]
    exact inter_eq_right.mpr (prod_mono (fun r hr ↦ lt_trans (by linarith) hr) Subset.rfl)
  have hker_meas := measurable_clusterInterferenceKernel α r₀ R hr₀.le hR
  have hS_meas_fn : Measurable
      (S.indicator fun q ↦ clusterInterferenceKernel α r₀ R (planarPointEquivProd.symm q)) :=
    (hker_meas.comp planarPointEquivProd.symm.measurable).indicator hS_meas
  have hS_nonneg : ∀ q, 0 ≤ S.indicator
      (fun q ↦ clusterInterferenceKernel α r₀ R (planarPointEquivProd.symm q)) q := fun q ↦
    indicator_nonneg (fun _ _ ↦ clusterInterferenceKernel_nonneg α r₀ R _) q
  have hΦ_ind_nonneg : ∀ p, 0 ≤ (Ioi (2 * r₀) ×ˢ Ioo (-Real.pi) Real.pi).indicator Φ p := by
    intro p
    refine indicator_nonneg (fun q hq ↦ ?_) p
    dsimp only [Φ, c₀]
    refine mul_nonneg (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (sq_sub_sq_pos hr₀.le hR).le)) ?_
    refine intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ ?_
    refine intervalIntegral.integral_nonneg hR.le fun ry hry ↦ ?_
    exact (geomIntegrand_upper_bound hr₀ hR hR2 hα (mem_prod.mp hq).1 hry.1 hry.2).1
  have hlintegral_lt :
      ∫⁻ q, ENNReal.ofReal (S.indicator
        (fun q ↦ clusterInterferenceKernel α r₀ R (planarPointEquivProd.symm q)) q) < ⊤ := by
    rw [← lintegral_comp_polarCoord_symm]
    have hae_enn : ∀ᵐ p : ℝ × ℝ ∂volume.restrict polarCoord.target,
        ENNReal.ofReal p.1 • ENNReal.ofReal (S.indicator
          (fun q ↦ clusterInterferenceKernel α r₀ R (planarPointEquivProd.symm q))
          (polarCoord.symm p)) =
        ENNReal.ofReal ((Ioi (2 * r₀) ×ˢ Ioo (-Real.pi) Real.pi).indicator Φ p) := by
      filter_upwards [ae_restrict_mem htarget_meas, ae_restrict_of_ae hae_pol] with p hp1 hp2
      have hp1_nonneg : 0 ≤ p.1 := by
        rw [polarCoord_target, mem_prod, mem_Ioi] at hp1
        exact hp1.1.le
      rw [smul_eq_mul, ← ENNReal.ofReal_mul hp1_nonneg]
      change ENNReal.ofReal (p.1 • S.indicator
        (fun q ↦ clusterInterferenceKernel α r₀ R (planarPointEquivProd.symm q))
        (polarCoord.symm p)) = _
      rw [hp2 hp1]
    have heq_norm : ∀ p,
        ENNReal.ofReal ((Ioi (2 * r₀) ×ˢ Ioo (-Real.pi) Real.pi).indicator Φ p) =
          ‖(Ioi (2 * r₀) ×ˢ Ioo (-Real.pi) Real.pi).indicator Φ p‖ₑ := fun p ↦ by
      rw [← Real.norm_of_nonneg (hΦ_ind_nonneg p), ofReal_norm, eNorm_norm]
    rw [lintegral_congr_ae hae_enn]
    simp_rw [heq_norm]
    have hΦ_all : Integrable ((Ioi (2 * r₀) ×ˢ Ioo (-Real.pi) Real.pi).indicator Φ) volume := by
      rw [Measure.volume_eq_prod]
      exact hΦ_int.integrable_indicator (measurableSet_Ioi.prod measurableSet_Ioo)
    exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hΦ_all.2
  have hS_int_ind : Integrable
      (S.indicator fun q ↦ clusterInterferenceKernel α r₀ R (planarPointEquivProd.symm q)) := by
    refine ⟨hS_meas_fn.aestronglyMeasurable, ?_⟩
    have heq_enorm : ∀ q, ‖S.indicator
        (fun q ↦ clusterInterferenceKernel α r₀ R (planarPointEquivProd.symm q)) q‖ₑ =
        ENNReal.ofReal (S.indicator
          (fun q ↦ clusterInterferenceKernel α r₀ R (planarPointEquivProd.symm q)) q) := fun q ↦ by
      rw [← Real.norm_of_nonneg (hS_nonneg q), ofReal_norm, eNorm_norm]
    change ∫⁻ q, ‖S.indicator
        (fun q ↦ clusterInterferenceKernel α r₀ R (planarPointEquivProd.symm q)) q‖ₑ < ⊤
    simp_rw [heq_enorm]
    exact hlintegral_lt
  have hext_int : IntegrableOn (clusterInterferenceKernel α r₀ R) extSet := by
    rw [← volume_preserving_planarPointEquivProd.symm.integrableOn_comp_preimage
      planarPointEquivProd.symm.measurableEmbedding, hpre, ← integrable_indicator_iff hS_meas]
    exact hS_int_ind
  refine ⟨hext_int, ?_⟩
  rw [← volume_preserving_planarPointEquivProd.symm.setIntegral_preimage_emb
    planarPointEquivProd.symm.measurableEmbedding (clusterInterferenceKernel α r₀ R) extSet,
    hpre, ← integral_indicator hS_meas, ← integral_comp_polarCoord_symm,
    setIntegral_congr_ae htarget_meas hae_pol,
    setIntegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo), hinter,
    Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hΦ_int]
  simp only [Φ, integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
    smul_eq_mul]
  have hpi : (ENNReal.ofReal (Real.pi - -Real.pi)).toReal = 2 * Real.pi := by
    rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  simp_rw [hpi, ← mul_assoc, integral_const_mul]
  rw [← interferenceGeometricIntegral_apply]
  have hsq_ne : R ^ 2 - r₀ ^ 2 ≠ 0 := (sq_sub_sq_pos hr₀.le hR).ne'
  dsimp only [c₀]
  field_simp [Real.pi_ne_zero, hsq_ne]

/-- Exact inter-cluster uplink interference power
$\Psi = 2 M \rho \lambda_{\mathrm{p}} \frac{\mathrm{Ei}(\mathrm{th}_1)}{R^2 - r_0^2}
\int_{2r_0}^\infty \int_0^{2\pi} \int_{r_0}^R y (1 + x^2/y^2 - 2(x/y)\cos\theta)^{-\alpha/2}
x\,dy\,d\theta\,dx$. -/
noncomputable def exactInterClusterInterferencePower
    (M : ℕ) (ρ lamP th₁ α r₀ R : ℝ) : ℝ :=
  2 * (M : ℝ) * ρ * lamP * (expIntegralE1 th₁ / (R ^ 2 - r₀ ^ 2)) *
    interferenceGeometricIntegral α r₀ R

theorem exactInterClusterInterferencePower_def :
    exactInterClusterInterferencePower = fun (M : ℕ) ρ lamP th₁ α r₀ R ↦
      2 * (M : ℝ) * ρ * lamP * (expIntegralE1 th₁ / (R ^ 2 - r₀ ^ 2)) *
        interferenceGeometricIntegral α r₀ R := by
  unfold exactInterClusterInterferencePower; rfl

@[simp]
theorem exactInterClusterInterferencePower_apply (M : ℕ) (ρ lamP th₁ α r₀ R : ℝ) :
    exactInterClusterInterferencePower M ρ lamP th₁ α r₀ R =
      2 * (M : ℝ) * ρ * lamP * (expIntegralE1 th₁ / (R ^ 2 - r₀ ^ 2)) *
        interferenceGeometricIntegral α r₀ R := by
  unfold exactInterClusterInterferencePower; rfl

/-- Linear scaling of the exact inter-cluster interference power with the cluster density
$\lambda_{\mathrm{p}}$. -/
theorem exactInterClusterInterferencePower_eq_mul_density (M : ℕ) (ρ lamP th₁ α r₀ R : ℝ) :
    exactInterClusterInterferencePower M ρ lamP th₁ α r₀ R =
      lamP * (2 * (M : ℝ) * ρ * (expIntegralE1 th₁ / (R ^ 2 - r₀ ^ 2)) *
        interferenceGeometricIntegral α r₀ R) := by
  rw [exactInterClusterInterferencePower_apply]; ring

/-- Strict positivity of the exact inter-cluster uplink interference power under standard
positive network parameters. -/
theorem exactInterClusterInterferencePower_pos {M : ℕ} {ρ lamP th₁ α r₀ R : ℝ}
    (hM : 1 ≤ M) (hρ : 0 < ρ) (hlam : 0 < lamP) (hth₁ : 0 < th₁)
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hR2 : R < 2 * r₀) (hα : 2 < α) :
    0 < exactInterClusterInterferencePower M ρ lamP th₁ α r₀ R := by
  rw [exactInterClusterInterferencePower_apply]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  refine mul_pos (mul_pos ?_ ?_) (interferenceGeometricIntegral_pos hr₀ hR hR2 hα)
  · exact mul_pos (mul_pos (mul_pos two_pos hM_pos) hρ) hlam
  · exact div_pos (expIntegralE1_pos hth₁) (sq_sub_sq_pos hr₀.le hR)

/-- Polar-coordinate evaluation of the spatial integral of `clusterInterferenceKernel` over the
exterior region $\{x \in \mathbb{R}^2 : 2r_0 < \|x\|\}$. -/
theorem integral_clusterInterferenceKernel_eq {lamP α r₀ R : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hR2 : R < 2 * r₀) (hα : 2 < α) :
    ∫ x in {x : PlanarPoint | 2 * r₀ < ‖x‖}, lamP * clusterInterferenceKernel α r₀ R x =
      (2 * lamP / (R ^ 2 - r₀ ^ 2)) * interferenceGeometricIntegral α r₀ R := by
  rw [integral_const_mul,
    (integrableOn_and_setIntegral_clusterInterferenceKernel hr₀ hR hR2 hα).2]
  ring

/-- Campbell's theorem derivation of the exact inter-cluster uplink interference power for any
Poisson point process $\Phi_{\mathrm{p}}$ of edge servers with intensity $\lambda_{\mathrm{p}}$
on $\{x \in \mathbb{R}^2 : 2r_0 < \|x\|\}$. -/
theorem campbell_interClusterInterferencePower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Φ_p : Ω → Measure PlanarPoint}
    {M : ℕ} {ρ lamP th₁ α r₀ R : ℝ}
    (hlam : 0 ≤ lamP) (hr₀ : 0 < r₀) (hR : r₀ < R) (hR2 : R < 2 * r₀) (hα : 2 < α)
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ_p
      (ENNReal.ofReal lamP • volume.restrict {x : PlanarPoint | 2 * r₀ < ‖x‖})) :
    ∫ ω, ∫ x, (M : ℝ) * ρ * expIntegralE1 th₁ * clusterInterferenceKernel α r₀ R x ∂Φ_p ω ∂P =
      exactInterClusterInterferencePower M ρ lamP th₁ α r₀ R := by
  let g : PlanarPoint → ℝ :=
    fun x ↦ (M : ℝ) * ρ * expIntegralE1 th₁ * clusterInterferenceKernel α r₀ R x
  have hg_meas : Measurable g :=
    measurable_const.mul (measurable_clusterInterferenceKernel α r₀ R hr₀.le hR)
  have hker_int :
      IntegrableOn (clusterInterferenceKernel α r₀ R) {x : PlanarPoint | 2 * r₀ < ‖x‖} :=
    (integrableOn_and_setIntegral_clusterInterferenceKernel hr₀ hR hR2 hα).1
  have hg_int : Integrable g
      (ENNReal.ofReal lamP • volume.restrict {x : PlanarPoint | 2 * r₀ < ‖x‖}) :=
    (hker_int.const_mul ((M : ℝ) * ρ * expIntegralE1 th₁)).smul_measure ENNReal.ofReal_ne_top
  rw [hΦ.integral_integral_eq hg_meas hg_int]
  dsimp only [g]
  rw [integral_smul_measure, ENNReal.toReal_ofReal hlam, smul_eq_mul, integral_const_mul,
    (integrableOn_and_setIntegral_clusterInterferenceKernel hr₀ hR hR2 hα).2,
    exactInterClusterInterferencePower_apply]
  ring

/-! ### Comparison with the Source Paper's Printed Formula -/

/-- Closed-form inter-cluster interference expression printed in the source paper, which
carries an additional factor $e^{-\mathrm{th}_1}$. -/
noncomputable def paperInterClusterInterferencePower
    (M : ℕ) (ρ lamP th₁ α r₀ R : ℝ) : ℝ :=
  2 * (M : ℝ) * ρ * lamP * (Real.exp (-th₁) * expIntegralE1 th₁ / (R ^ 2 - r₀ ^ 2)) *
    interferenceGeometricIntegral α r₀ R

theorem paperInterClusterInterferencePower_def :
    paperInterClusterInterferencePower = fun (M : ℕ) ρ lamP th₁ α r₀ R ↦
      2 * (M : ℝ) * ρ * lamP * (Real.exp (-th₁) * expIntegralE1 th₁ / (R ^ 2 - r₀ ^ 2)) *
        interferenceGeometricIntegral α r₀ R := by
  unfold paperInterClusterInterferencePower; rfl

@[simp]
theorem paperInterClusterInterferencePower_apply (M : ℕ) (ρ lamP th₁ α r₀ R : ℝ) :
    paperInterClusterInterferencePower M ρ lamP th₁ α r₀ R =
      2 * (M : ℝ) * ρ * lamP * (Real.exp (-th₁) * expIntegralE1 th₁ / (R ^ 2 - r₀ ^ 2)) *
        interferenceGeometricIntegral α r₀ R := by
  unfold paperInterClusterInterferencePower; rfl

/-- Exact algebraic relation between the source paper's printed interference expression and the
exact Campbell-theorem interference power. -/
theorem paperInterClusterInterferencePower_eq_exp_neg_mul_exact
    (M : ℕ) (ρ lamP th₁ α r₀ R : ℝ) :
    paperInterClusterInterferencePower M ρ lamP th₁ α r₀ R =
      Real.exp (-th₁) * exactInterClusterInterferencePower M ρ lamP th₁ α r₀ R := by
  rw [paperInterClusterInterferencePower_apply, exactInterClusterInterferencePower_apply]
  ring

/-- Counterexample separation: whenever $\mathrm{th}_1 > 0$ and the network parameters are
positive, the source paper's printed formula differs strictly from the exact inter-cluster
uplink interference power because $e^{-\mathrm{th}_1} < 1$. -/
theorem paperInterClusterInterferencePower_ne_exact
    {M : ℕ} {ρ lamP th₁ α r₀ R : ℝ}
    (hM : 1 ≤ M) (hρ : 0 < ρ) (hlam : 0 < lamP) (hth₁ : 0 < th₁)
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hR2 : R < 2 * r₀) (hα : 2 < α) :
    paperInterClusterInterferencePower M ρ lamP th₁ α r₀ R ≠
      exactInterClusterInterferencePower M ρ lamP th₁ α r₀ R := by
  rw [paperInterClusterInterferencePower_eq_exp_neg_mul_exact]
  have hexact : exactInterClusterInterferencePower M ρ lamP th₁ α r₀ R ≠ 0 :=
    (exactInterClusterInterferencePower_pos hM hρ hlam hth₁ hr₀ hR hR2 hα).ne'
  have hexp : Real.exp (-th₁) ≠ 1 := by
    have hlt : Real.exp (-th₁) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact hlt.ne
  intro h
  apply hexp
  exact mul_right_cancel₀ hexact (h.trans (one_mul _).symm)

end Papers.arxiv_2401_01442
