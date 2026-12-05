module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "Spectral
   Representation and Simulation of Fractional Brownian Motion", arXiv:2412.12207 (v1),
   https://arxiv.org/abs/2412.12207, DOI: https://doi.org/10.3390/computation13010019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2412_12207.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Moments.VanishingMoments

/-!
# Fractional Brownian Motion Kernel and Operator Factorization

Formalizes the Section 2 (`\label{secFBM}`) kernel and operator-factorization results of Rybakov's
paper on the spectral representation of fractional Brownian motion:

* Self-similarity of the covariance function `fbmCov` and of `IsFractionalBrownianMotion`.
* Constant identities relating `fbmConstA`, `fbmConstB`, `fbmConstC`, and the trigonometric form
  via Euler's reflection formula.
* Nonnegativity, homogeneity, pointwise upper bounds, continuity, measurability, and $L^2$
  membership of `fbmKernel` and `liouvilleKernel` on slices and on $\mathbb{T}^2$.
* Operator factorization `\label{eqDefFBMFiniteOper}` of `fbmKernelOp` into left-sided
  Riemann–Liouville fractional integrals and power multiplications, together with its action on
  power functions `powerFun`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2412_12207

/-! ### Section 2.1: Self-similarity of `fbmCov` and `IsFractionalBrownianMotion` -/

section SelfSimilarity

/-- Homogeneity of degree `2 * H` of the fractional Brownian covariance kernel `fbmCov`. -/
theorem fbmCov_scale (H : ℝ) (a s t : ℝ≥0) :
    fbmCov H (a * s) (a * t) = (a : ℝ) ^ (2 * H) * fbmCov H s t := by
  simp only [fbmCov_apply, NNReal.coe_mul]
  have habs : |(a : ℝ) * (t : ℝ) - (a : ℝ) * (s : ℝ)| = (a : ℝ) * |(t : ℝ) - (s : ℝ)| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg a.coe_nonneg]
  rw [habs, Real.mul_rpow a.coe_nonneg s.coe_nonneg, Real.mul_rpow a.coe_nonneg t.coe_nonneg,
    Real.mul_rpow a.coe_nonneg (abs_nonneg _)]
  ring

/-- Nonnegativity of `fbmCov H s t` for `0 < H`. -/
theorem fbmCov_nonneg {H : ℝ} (hH0 : 0 < H) (s t : ℝ≥0) : 0 ≤ fbmCov H s t := by
  suffices h : ∀ u v : ℝ≥0, u ≤ v → 0 ≤ fbmCov H u v by
    rcases le_total s t with hst | hts
    · exact h s t hst
    · rw [fbmCov_symm]; exact h t s hts
  intro u v huv
  rw [fbmCov_apply, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv))]
  have hle : ((v : ℝ) - (u : ℝ)) ^ (2 * H) ≤ (v : ℝ) ^ (2 * H) :=
    Real.rpow_le_rpow (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv))
      (sub_le_self (v : ℝ) u.coe_nonneg) (by positivity)
  linarith [Real.rpow_nonneg u.coe_nonneg (2 * H)]

/-- For a centered fractional Brownian motion, `E[X(s) X(t)] = fbmCov H s t`. -/
theorem IsFractionalBrownianMotion.integral_mul_eq_fbmCov {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFractionalBrownianMotion H X P)
    (s t : ℝ≥0) :
    ∫ ω, X s ω * X t ω ∂P = fbmCov H s t := by
  have hcov := hX.covariance_eval s t
  rw [covariance, hX.integral_eval s, hX.integral_eval t] at hcov
  simpa only [sub_zero] using hcov

/-- Second-order moment homogeneity `E[X(at) X(aτ)] = a^(2H) E[X(t) X(τ)]`. -/
theorem IsFractionalBrownianMotion.integral_mul_scale {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFractionalBrownianMotion H X P)
    (a t τ : ℝ≥0) :
    ∫ ω, X (a * t) ω * X (a * τ) ω ∂P = (a : ℝ) ^ (2 * H) * ∫ ω, X t ω * X τ ω ∂P := by
  rw [IsFractionalBrownianMotion.integral_mul_eq_fbmCov hX,
    IsFractionalBrownianMotion.integral_mul_eq_fbmCov hX, fbmCov_scale]

/-- Self-similarity of fractional Brownian motion: for `a > 0`, the rescaled process
`t ↦ a ^ (-H) * X (a * t)` is again a fractional Brownian motion with Hurst index `H`. -/
theorem IsFractionalBrownianMotion.selfSimilar_scale {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFractionalBrownianMotion H X P)
    {a : ℝ≥0} (ha : 0 < a) :
    IsFractionalBrownianMotion H (fun t ω ↦ (a : ℝ) ^ (-H) * X (a * t) ω) P where
  isGaussianProcess := by
    have hcomp := hX.isGaussianProcess.comp_right (fun t : ℝ≥0 ↦ a * t)
    simpa only [Function.comp_def, smul_eq_mul] using hcomp.smul (fun _ ↦ (a : ℝ) ^ (-H))
  integral_eval t := by
    rw [integral_const_mul, hX.integral_eval (a * t), mul_zero]
  covariance_eval s t := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := NNReal.coe_pos.mpr ha
    rw [covariance_const_mul_left, covariance_const_mul_right, hX.covariance_eval, fbmCov_scale]
    have hp : (a : ℝ) ^ (-H) * (a : ℝ) ^ (-H) * (a : ℝ) ^ (2 * H) = 1 := by
      rw [← Real.rpow_add ha_pos, ← Real.rpow_add ha_pos, show -H + -H + 2 * H = 0 by ring,
        Real.rpow_zero]
    calc (a : ℝ) ^ (-H) * ((a : ℝ) ^ (-H) * ((a : ℝ) ^ (2 * H) * fbmCov H s t))
        = ((a : ℝ) ^ (-H) * (a : ℝ) ^ (-H) * (a : ℝ) ^ (2 * H)) * fbmCov H s t := by ring
      _ = fbmCov H s t := by rw [hp, one_mul]
  ae_continuous := by
    filter_upwards [hX.ae_continuous] with ω hω
    exact continuous_const.mul (hω.comp (continuous_const.mul continuous_id))

end SelfSimilarity

/-! ### Section 2.2: Constant identities for `fbmConstA`, `fbmConstB`, `fbmConstC` -/

section ConstantIdentities

/-- Positivity of `fbmConstA H` for `0 < H < 1`. -/
theorem fbmConstA_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) : 0 < fbmConstA H := by
  rw [fbmConstA_def, Real.sqrt_pos]
  have := Real.Gamma_pos_of_pos (by linarith : 0 < H + 1 / 2)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < 3 / 2 - H)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < 2 - 2 * H)
  positivity

/-- At `H = 1 / 2`, the Volterra normalization constant equals `1`. -/
theorem fbmConstA_half : fbmConstA (1 / 2) = 1 := by
  rw [fbmConstA_def]; norm_num

/-- Trigonometric form of `fbmConstA H` for `H ≠ 1 / 2` via Euler's reflection formula. -/
theorem fbmConstA_eq_trig {H : ℝ} (hHne : H ≠ 1 / 2) :
    fbmConstA H =
      Real.sqrt
        (Real.pi * H * (1 - 2 * H) / (Real.Gamma (2 - 2 * H) * Real.cos (Real.pi * H))) := by
  rw [fbmConstA_def]; congr 1
  have h12 : 1 / 2 - H ≠ 0 := by intro h; exact hHne (by linarith)
  have hG : Real.Gamma (3 / 2 - H) = (1 / 2 - H) * Real.Gamma (1 / 2 - H) := by
    rw [show (3 / 2 : ℝ) - H = (1 / 2 - H) + 1 by ring, Real.Gamma_add_one h12]
  have hrefl : Real.Gamma (H + 1 / 2) * Real.Gamma (1 / 2 - H) =
      Real.pi / Real.cos (Real.pi * H) := by
    have h := Real.Gamma_mul_Gamma_one_sub (H + 1 / 2)
    rwa [show (1 : ℝ) - (H + 1 / 2) = 1 / 2 - H by ring,
      show Real.pi * (H + 1 / 2) = Real.pi * H + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two] at h
  rw [hG, show 2 * H * Real.Gamma (H + 1 / 2) * ((1 / 2 - H) * Real.Gamma (1 / 2 - H)) =
      (H * (1 - 2 * H)) * (Real.Gamma (H + 1 / 2) * Real.Gamma (1 / 2 - H)) by ring,
    hrefl, mul_div_assoc', div_div, mul_comm (Real.cos _)]
  ring_nf

/-- Relation `a_H = b_H * Γ(H + 1 / 2)` for all `H ∈ (0, 1) \ {1 / 2}`. -/
theorem fbmConstA_eq_constB_mul_gamma {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hHne : H ≠ 1 / 2) :
    fbmConstA H = fbmConstB H * Real.Gamma (H + 1 / 2) := by
  have hG1 : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (3 / 2 - H) := Real.Gamma_pos_of_pos (by linarith)
  have hG3 : 0 < Real.Gamma (2 - 2 * H) := Real.Gamma_pos_of_pos (by linarith)
  have h12 : 1 - 2 * H ≠ 0 := by intro h; exact hHne (by linarith)
  have hG12 : (1 - 2 * H) * Real.Gamma (1 - 2 * H) = Real.Gamma (2 - 2 * H) := by
    rw [show (2 : ℝ) - 2 * H = (1 - 2 * H) + 1 by ring, Real.Gamma_add_one h12]
  have hbeta : (1 - 2 * H) * beta (1 - 2 * H) (H + 1 / 2) =
      Real.Gamma (2 - 2 * H) * Real.Gamma (H + 1 / 2) / Real.Gamma (3 / 2 - H) := by
    rw [beta, show (1 - 2 * H) + (H + 1 / 2) = 3 / 2 - H by ring, ← mul_div_assoc, ← mul_assoc,
      hG12]
  rw [fbmConstA_def, fbmConstB_def, hbeta]
  have hsq : 0 ≤ 2 * H /
      (Real.Gamma (2 - 2 * H) * Real.Gamma (H + 1 / 2) / Real.Gamma (3 / 2 - H)) := by positivity
  calc Real.sqrt (2 * H * Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H) / Real.Gamma (2 - 2 * H))
      = Real.sqrt (2 * H /
          (Real.Gamma (2 - 2 * H) * Real.Gamma (H + 1 / 2) / Real.Gamma (3 / 2 - H)) *
          Real.Gamma (H + 1 / 2) ^ 2) := by
        congr 1; field_simp [hG1.ne', hG2.ne', hG3.ne']
    _ = _ := by rw [Real.sqrt_mul hsq, Real.sqrt_sq hG1.le]

/-- Relation `a_H = c_H * Γ(H - 1 / 2)` for `1 / 2 < H < 1`. -/
theorem fbmConstA_eq_constC_mul_gamma {H : ℝ} (hH0 : 1 / 2 < H) (hH1 : H < 1) :
    fbmConstA H = fbmConstC H * Real.Gamma (H - 1 / 2) := by
  have hG0 : 0 < Real.Gamma (H - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (3 / 2 - H) := Real.Gamma_pos_of_pos (by linarith)
  have hG3 : 0 < Real.Gamma (2 - 2 * H) := Real.Gamma_pos_of_pos (by linarith)
  have hG1 : Real.Gamma (H + 1 / 2) = (H - 1 / 2) * Real.Gamma (H - 1 / 2) := by
    rw [show H + 1 / 2 = (H - 1 / 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hbeta : beta (2 - 2 * H) (H - 1 / 2) =
      Real.Gamma (2 - 2 * H) * Real.Gamma (H - 1 / 2) / Real.Gamma (3 / 2 - H) := by
    rw [beta, show (2 - 2 * H) + (H - 1 / 2) = 3 / 2 - H by ring]
  rw [fbmConstA_def, fbmConstC_def, hbeta, hG1]
  have hsq : 0 ≤ H * (2 * H - 1) /
      (Real.Gamma (2 - 2 * H) * Real.Gamma (H - 1 / 2) / Real.Gamma (3 / 2 - H)) := by
    have : 0 < 2 * H - 1 := by linarith
    positivity
  calc Real.sqrt (2 * H * ((H - 1 / 2) * Real.Gamma (H - 1 / 2)) * Real.Gamma (3 / 2 - H) /
          Real.Gamma (2 - 2 * H))
      = Real.sqrt (H * (2 * H - 1) /
          (Real.Gamma (2 - 2 * H) * Real.Gamma (H - 1 / 2) / Real.Gamma (3 / 2 - H)) *
          Real.Gamma (H - 1 / 2) ^ 2) := by
        congr 1; field_simp [hG0.ne', hG2.ne', hG3.ne']
    _ = _ := by rw [Real.sqrt_mul hsq, Real.sqrt_sq hG0.le]

end ConstantIdentities

/-! ### Section 2.3: Positivity, homogeneity, bounds, continuity, and `L²`-integrability -/

section KernelProperties

private lemma integral_Ioo_comp_affine {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∫ u in Ioo a b, f u = (b - a) * ∫ x in Ioo (0 : ℝ) 1, f (a + (b - a) * x) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have h1 := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1) (f := f) hba a
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at h1
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le zero_le_one]
  have h2 : ∫ x in (0 : ℝ)..1, f (a + (b - a) * x) = (b - a)⁻¹ * ∫ u in a..b, f u := by
    rw [← h1]; exact intervalIntegral.integral_congr fun x _ ↦ by rw [add_comm]
  rw [h2, ← mul_assoc, mul_inv_cancel₀ hba, one_mul]

private lemma mul_rpow_self {x p : ℝ} (hx : 0 < x) : x * x ^ p = x ^ (p + 1) := by
  rw [show x * x ^ p = x ^ (1 : ℝ) * x ^ p by rw [Real.rpow_one], ← Real.rpow_add hx, add_comm]

private lemma fbmKernel_eq_unit_lt {H t τ : ℝ} (hH1 : H < 1 / 2) (hτ : 0 < τ) (hτt : τ < t) :
    fbmKernel H t τ =
      fbmConstA H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H)) *
        τ ^ (H - 1 / 2) * (t - τ) ^ (H - 1 / 2) *
        ∫ x in Ioo (0 : ℝ) 1,
          (1 - x) ^ (2 * H - 1) * x ^ (-1 / 2 - H) * (τ + (t - τ) * x) ^ (1 / 2 - H) := by
  rw [fbmKernel_of_lt_half hH1 hτ hτt, integral_Ioo_comp_affine hτt]
  have hdt : 0 < t - τ := sub_pos.mpr hτt
  set J : ℝ := ∫ x in Ioo (0 : ℝ) 1,
    (1 - x) ^ (2 * H - 1) * x ^ (-1 / 2 - H) * (τ + (t - τ) * x) ^ (1 / 2 - H)
  have hcongr : ∫ x in Ioo (0 : ℝ) 1,
      (t - (τ + (t - τ) * x)) ^ (2 * H - 1) * (τ + (t - τ) * x) ^ (1 / 2 - H) *
        (τ + (t - τ) * x - τ) ^ (-1 / 2 - H) = (t - τ) ^ (H - 3 / 2) * J := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [show t - (τ + (t - τ) * x) = (t - τ) * (1 - x) by ring,
      show τ + (t - τ) * x - τ = (t - τ) * x by ring,
      Real.mul_rpow hdt.le (sub_pos.mpr hx.2).le, Real.mul_rpow hdt.le hx.1.le]
    have hp : (t - τ) ^ (2 * H - 1) * (t - τ) ^ (-1 / 2 - H) = (t - τ) ^ (H - 3 / 2) := by
      rw [← Real.rpow_add hdt]; congr 1; ring
    rw [← hp]; ring
  rw [hcongr, show (t - τ) ^ (H - 1 / 2) = (t - τ) * (t - τ) ^ (H - 3 / 2) by
    rw [mul_rpow_self hdt]; congr 1; ring]
  ring

private lemma fbmKernel_eq_unit_gt {H t τ : ℝ} (hH0 : 1 / 2 < H) (hτ : 0 < τ) (hτt : τ < t) :
    fbmKernel H t τ =
      fbmConstA H / Real.Gamma (H - 1 / 2) * τ ^ (1 / 2 - H) * (t - τ) ^ (H - 1 / 2) *
        ∫ x in Ioo (0 : ℝ) 1, x ^ (H - 3 / 2) * (τ + (t - τ) * x) ^ (H - 1 / 2) := by
  rw [fbmKernel_of_gt_half hH0 hτ hτt, integral_Ioo_comp_affine hτt]
  have hdt : 0 < t - τ := sub_pos.mpr hτt
  set J : ℝ := ∫ x in Ioo (0 : ℝ) 1, x ^ (H - 3 / 2) * (τ + (t - τ) * x) ^ (H - 1 / 2)
  have hcongr : ∫ x in Ioo (0 : ℝ) 1,
      (τ + (t - τ) * x) ^ (H - 1 / 2) * (τ + (t - τ) * x - τ) ^ (H - 3 / 2) =
      (t - τ) ^ (H - 3 / 2) * J := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [show τ + (t - τ) * x - τ = (t - τ) * x by ring, Real.mul_rpow hdt.le hx.1.le]; ring
  rw [hcongr, show (t - τ) ^ (H - 1 / 2) = (t - τ) * (t - τ) ^ (H - 3 / 2) by
    rw [mul_rpow_self hdt]; congr 1; ring]
  ring

/-- Nonnegativity of `fbmKernel H t τ` for `0 < H < 1`. -/
theorem fbmKernel_nonneg {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (t τ : ℝ) :
    0 ≤ fbmKernel H t τ := by
  rw [fbmKernel_def]
  split_ifs with hmem hlt heq
  · have := (fbmConstA_pos hH0 hH1).le
    have := (Real.Gamma_pos_of_pos (by linarith : 0 < 2 * H)).le
    have := (Real.Gamma_pos_of_pos (by linarith : 0 < 1 / 2 - H)).le
    have := Real.rpow_nonneg hmem.1.le (H - 1 / 2)
    have hint : 0 ≤ ∫ u in Ioo τ t,
        (t - u) ^ (2 * H - 1) * u ^ (1 / 2 - H) * (u - τ) ^ (-1 / 2 - H) :=
      setIntegral_nonneg measurableSet_Ioo fun u hu ↦ mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
          (Real.rpow_nonneg (hmem.1.trans hu.1).le _))
        (Real.rpow_nonneg (sub_pos.mpr hu.1).le _)
    positivity
  · exact zero_le_one
  · have hgt : 1 / 2 < H := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have := (fbmConstA_pos hH0 hH1).le
    have := (Real.Gamma_pos_of_pos (by linarith : 0 < H - 1 / 2)).le
    have := Real.rpow_nonneg hmem.1.le (1 / 2 - H)
    have hint : 0 ≤ ∫ u in Ioo τ t, u ^ (H - 1 / 2) * (u - τ) ^ (H - 3 / 2) :=
      setIntegral_nonneg measurableSet_Ioo fun u hu ↦ mul_nonneg
        (Real.rpow_nonneg (hmem.1.trans hu.1).le _) (Real.rpow_nonneg (sub_pos.mpr hu.1).le _)
    positivity
  · exact le_rfl

/-- Homogeneity of degree `H - 1 / 2` of the Volterra kernel `fbmKernel`. -/
theorem fbmKernel_scale {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) {c : ℝ} (hc : 0 < c) (t τ : ℝ) :
    fbmKernel H (c * t) (c * τ) = c ^ (H - 1 / 2) * fbmKernel H t τ := by
  by_cases hmem : 0 < τ ∧ τ < t
  · have hcmem : 0 < c * τ ∧ c * τ < c * t :=
      ⟨mul_pos hc hmem.1, mul_lt_mul_of_pos_left hmem.2 hc⟩
    have hdt : 0 < t - τ := sub_pos.mpr hmem.2
    rcases lt_trichotomy H (1 / 2) with hlt | rfl | hgt
    · rw [fbmKernel_eq_unit_lt hlt hcmem.1 hcmem.2, fbmKernel_eq_unit_lt hlt hmem.1 hmem.2]
      set J : ℝ := ∫ x in Ioo (0 : ℝ) 1,
        (1 - x) ^ (2 * H - 1) * x ^ (-1 / 2 - H) * (τ + (t - τ) * x) ^ (1 / 2 - H)
      have hcongr : ∫ x in Ioo (0 : ℝ) 1,
          (1 - x) ^ (2 * H - 1) * x ^ (-1 / 2 - H) * (c * τ + (c * t - c * τ) * x) ^ (1 / 2 - H) =
          c ^ (1 / 2 - H) * J := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        have hpos : 0 < τ + (t - τ) * x := by nlinarith [hmem.1, hdt, hx.1]
        rw [show c * τ + (c * t - c * τ) * x = c * (τ + (t - τ) * x) by ring,
          Real.mul_rpow hc.le hpos.le]; ring
      rw [hcongr, show c * t - c * τ = c * (t - τ) by ring,
        Real.mul_rpow hc.le hmem.1.le, Real.mul_rpow hc.le hdt.le]
      have hp : c ^ (H - 1 / 2) * c ^ (H - 1 / 2) * c ^ (1 / 2 - H) = c ^ (H - 1 / 2) := by
        rw [← Real.rpow_add hc, ← Real.rpow_add hc]; congr 1; ring
      calc _ = (c ^ (H - 1 / 2) * c ^ (H - 1 / 2) * c ^ (1 / 2 - H)) *
              (fbmConstA H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H)) *
                τ ^ (H - 1 / 2) * (t - τ) ^ (H - 1 / 2) * J) := by ring
        _ = _ := by rw [hp]
    · rw [fbmKernel_half hcmem.1 hcmem.2, fbmKernel_half hmem.1 hmem.2, sub_self, Real.rpow_zero,
        one_mul]
    · rw [fbmKernel_eq_unit_gt hgt hcmem.1 hcmem.2, fbmKernel_eq_unit_gt hgt hmem.1 hmem.2]
      set J : ℝ := ∫ x in Ioo (0 : ℝ) 1, x ^ (H - 3 / 2) * (τ + (t - τ) * x) ^ (H - 1 / 2)
      have hcongr : ∫ x in Ioo (0 : ℝ) 1,
          x ^ (H - 3 / 2) * (c * τ + (c * t - c * τ) * x) ^ (H - 1 / 2) =
          c ^ (H - 1 / 2) * J := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        have hpos : 0 < τ + (t - τ) * x := by nlinarith [hmem.1, hdt, hx.1]
        rw [show c * τ + (c * t - c * τ) * x = c * (τ + (t - τ) * x) by ring,
          Real.mul_rpow hc.le hpos.le]; ring
      rw [hcongr, show c * t - c * τ = c * (t - τ) by ring,
        Real.mul_rpow hc.le hmem.1.le, Real.mul_rpow hc.le hdt.le]
      have hp : c ^ (1 / 2 - H) * c ^ (H - 1 / 2) * c ^ (H - 1 / 2) = c ^ (H - 1 / 2) := by
        rw [← Real.rpow_add hc, ← Real.rpow_add hc]; congr 1; ring
      calc _ = (c ^ (1 / 2 - H) * c ^ (H - 1 / 2) * c ^ (H - 1 / 2)) *
              (fbmConstA H / Real.Gamma (H - 1 / 2) * τ ^ (1 / 2 - H) *
                (t - τ) ^ (H - 1 / 2) * J) := by ring
        _ = _ := by rw [hp]
  · have hcmem : ¬ (0 < c * τ ∧ c * τ < c * t) := fun h ↦
      hmem ⟨pos_of_mul_pos_right h.1 hc.le, lt_of_mul_lt_mul_left h.2 hc.le⟩
    rw [fbmKernel_of_not_mem hcmem, fbmKernel_of_not_mem hmem, mul_zero]

/-- Pointwise upper bound on `fbmKernel H t τ` for `0 < H < 1 / 2` and `0 < τ < t`. -/
theorem fbmKernel_le_of_lt_half {H t τ : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hτ : 0 < τ) (hτt : τ < t) :
    fbmKernel H t τ ≤
      (fbmConstA H / Real.Gamma (H + 1 / 2)) * t ^ (1 / 2 - H) *
        τ ^ (H - 1 / 2) * (t - τ) ^ (H - 1 / 2) := by
  rw [fbmKernel_eq_unit_lt hH1 hτ hτt]
  have hG1 : 0 < Real.Gamma (2 * H) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (1 / 2 - H) := Real.Gamma_pos_of_pos (by linarith)
  have hG3 : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hdt : 0 < t - τ := sub_pos.mpr hτt
  have hbeta : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (2 * H - 1) * x ^ (-1 / 2 - H))
      (Ioo (0 : ℝ) 1) := by
    have h := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff
      (a := 1 / 2 - H) (b := 2 * H)).mpr ⟨by linarith, by linarith⟩
    exact h.congr_fun (fun x _ ↦ by dsimp only; rw [show (1 / 2 - H) - 1 = -1 / 2 - H by ring,
      mul_comm]) measurableSet_Ioo
  have hdom : IntegrableOn
      (fun x : ℝ ↦ (1 - x) ^ (2 * H - 1) * x ^ (-1 / 2 - H) * t ^ (1 / 2 - H)) (Ioo 0 1) :=
    hbeta.mul_const _
  have hpt : ∀ x ∈ Ioo (0 : ℝ) 1,
      (1 - x) ^ (2 * H - 1) * x ^ (-1 / 2 - H) * (τ + (t - τ) * x) ^ (1 / 2 - H) ≤
      (1 - x) ^ (2 * H - 1) * x ^ (-1 / 2 - H) * t ^ (1 / 2 - H) := fun x hx ↦
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by nlinarith [hτ, hdt, hx.1]) (by nlinarith [hdt, hx.2]) (by linarith))
      (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2).le _) (Real.rpow_nonneg hx.1.le _))
  have hint_le : ∫ x in Ioo (0 : ℝ) 1,
        (1 - x) ^ (2 * H - 1) * x ^ (-1 / 2 - H) * (τ + (t - τ) * x) ^ (1 / 2 - H) ≤
      t ^ (1 / 2 - H) * beta (1 / 2 - H) (2 * H) := by
    refine (setIntegral_mono_on ?_ hdom measurableSet_Ioo hpt).trans_eq ?_
    · refine hdom.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
        (Real.rpow_nonneg hx.1.le _)) (Real.rpow_nonneg (by nlinarith [hτ, hdt, hx.1]) _))]
      exact hpt x hx
    · rw [integral_mul_const, mul_comm]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        ← TauCeti.integral_rpow_mul_one_sub_rpow (a := 1 / 2 - H) (b := 2 * H)
          (by linarith) (by linarith)]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        rw [show (1 / 2 - H) - 1 = -1 / 2 - H by ring, mul_comm]
  have hpref : 0 ≤ fbmConstA H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H)) *
      τ ^ (H - 1 / 2) * (t - τ) ^ (H - 1 / 2) := by
    have := (fbmConstA_pos hH0 (by linarith)).le
    have := Real.rpow_nonneg hτ.le (H - 1 / 2)
    have := Real.rpow_nonneg hdt.le (H - 1 / 2)
    positivity
  refine (mul_le_mul_of_nonneg_left hint_le hpref).trans_eq ?_
  rw [beta, show (1 / 2 - H) + 2 * H = H + 1 / 2 by ring]
  have hG12 : Real.Gamma (2 * H) ≠ 0 := hG1.ne'
  have hG2' : Real.Gamma (1 / 2 - H) ≠ 0 := hG2.ne'
  have hG3' : Real.Gamma (H + 1 / 2) ≠ 0 := hG3.ne'
  calc fbmConstA H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H)) * τ ^ (H - 1 / 2) *
          (t - τ) ^ (H - 1 / 2) *
          (t ^ (1 / 2 - H) * (Real.Gamma (1 / 2 - H) * Real.Gamma (2 * H) /
            Real.Gamma (H + 1 / 2)))
      = (fbmConstA H / Real.Gamma (H + 1 / 2)) *
          ((Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H)) /
            (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H))) *
          t ^ (1 / 2 - H) * τ ^ (H - 1 / 2) * (t - τ) ^ (H - 1 / 2) := by ring
    _ = _ := by rw [div_self (mul_ne_zero hG12 hG2'), mul_one]

/-- Pointwise upper bound on `fbmKernel H t τ` for `1 / 2 < H < 1` and `0 < τ < t`. -/
theorem fbmKernel_le_of_gt_half {H t τ : ℝ} (hH0 : 1 / 2 < H) (hH1 : H < 1)
    (hτ : 0 < τ) (hτt : τ < t) :
    fbmKernel H t τ ≤
      (fbmConstA H / Real.Gamma (H + 1 / 2)) * t ^ (H - 1 / 2) *
        τ ^ (1 / 2 - H) * (t - τ) ^ (H - 1 / 2) := by
  rw [fbmKernel_eq_unit_gt hH0 hτ hτt]
  have hG0 : 0 < Real.Gamma (H - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG1 : Real.Gamma (H + 1 / 2) = (H - 1 / 2) * Real.Gamma (H - 1 / 2) := by
    rw [show H + 1 / 2 = (H - 1 / 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hdt : 0 < t - τ := sub_pos.mpr hτt
  have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (H - 3 / 2) * t ^ (H - 1 / 2)) (Ioo (0 : ℝ) 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := H - 3 / 2) (t := 1) zero_lt_one).mpr
      (by linarith)).mul_const _
  have hpt : ∀ x ∈ Ioo (0 : ℝ) 1,
      x ^ (H - 3 / 2) * (τ + (t - τ) * x) ^ (H - 1 / 2) ≤
      x ^ (H - 3 / 2) * t ^ (H - 1 / 2) := fun x hx ↦
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by nlinarith [hτ, hdt, hx.1]) (by nlinarith [hdt, hx.2]) (by linarith))
      (Real.rpow_nonneg hx.1.le _)
  have hint_le : ∫ x in Ioo (0 : ℝ) 1, x ^ (H - 3 / 2) * (τ + (t - τ) * x) ^ (H - 1 / 2) ≤
      t ^ (H - 1 / 2) / (H - 1 / 2) := by
    refine (setIntegral_mono_on ?_ hdom measurableSet_Ioo hpt).trans_eq ?_
    · refine hdom.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _)
        (Real.rpow_nonneg (by nlinarith [hτ, hdt, hx.1]) _))]
      exact hpt x hx
    · rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
        show (H - 3 / 2) + 1 = H - 1 / 2 by ring, Real.one_rpow,
        Real.zero_rpow (by linarith), sub_zero]
      ring
  have hpref : 0 ≤ fbmConstA H / Real.Gamma (H - 1 / 2) *
      τ ^ (1 / 2 - H) * (t - τ) ^ (H - 1 / 2) := by
    have := (fbmConstA_pos (by linarith) hH1).le
    have := Real.rpow_nonneg hτ.le (1 / 2 - H)
    have := Real.rpow_nonneg hdt.le (H - 1 / 2)
    positivity
  refine (mul_le_mul_of_nonneg_left hint_le hpref).trans_eq ?_
  rw [hG1]; have hHne : H - 1 / 2 ≠ 0 := by linarith
  field_simp [hG0.ne', hHne]

/-- Continuity of `(t, τ) ↦ fbmKernel H t τ` on `{p | 0 < p.2 ∧ p.2 < p.1}`. -/
theorem fbmKernel_continuousOn {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ fbmKernel H p.1 p.2) {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} := by
  set U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_fst)
  intro p₀ hp₀
  refine ContinuousAt.continuousWithinAt ?_
  have hp₀_nhds : U ∈ 𝓝 p₀ := hU_open.mem_nhds hp₀
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < p₀.1 + 1}
  have hB_nhds : B ∈ 𝓝 p₀ := ((isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const))).mem_nhds
    ⟨hp₀.1, hp₀.2, lt_add_one p₀.1⟩
  rcases lt_trichotomy H (1 / 2) with hlt | rfl | hgt
  · have hbeta : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (2 * H - 1) * x ^ (-1 / 2 - H))
        (Ioo (0 : ℝ) 1) :=
      ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1 / 2 - H) (b := 2 * H)).mpr
        ⟨by linarith, by linarith⟩).congr_fun
        (fun x _ ↦ by dsimp only; rw [show (1 / 2 - H) - 1 = -1 / 2 - H by ring, mul_comm])
        measurableSet_Ioo
    have hcont_int : ContinuousAt (fun p : ℝ × ℝ ↦ ∫ x in Ioo (0 : ℝ) 1,
        (1 - x) ^ (2 * H - 1) * x ^ (-1 / 2 - H) * (p.2 + (p.1 - p.2) * x) ^ (1 / 2 - H)) p₀ := by
      refine continuousAt_of_dominated (bound := fun x ↦
          (1 - x) ^ (2 * H - 1) * x ^ (-1 / 2 - H) * (p₀.1 + 1) ^ (1 / 2 - H))
        (Eventually.of_forall fun p ↦ by fun_prop) ?_ (hbeta.mul_const _) ?_
      · filter_upwards [hB_nhds] with p hp
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hpos : 0 < p.2 + (p.1 - p.2) * x := by nlinarith [hp.1, hp.2.1, hx.1]
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
          (Real.rpow_nonneg hx.1.le _)) (Real.rpow_nonneg hpos.le _))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hpos.le (by nlinarith [hp.2.1, hp.2.2, hx.2]) (by linarith))
          (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2).le _) (Real.rpow_nonneg hx.1.le _))
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hpos : 0 < p₀.2 + (p₀.1 - p₀.2) * x := by nlinarith [hp₀.1, hp₀.2, hx.1]
        exact continuousAt_const.mul
          ((continuousAt_snd.add ((continuousAt_fst.sub continuousAt_snd).mul continuousAt_const))
            |>.rpow continuousAt_const (Or.inl hpos.ne'))
    have hcont_all : ContinuousAt (fun p : ℝ × ℝ ↦
        fbmConstA H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H)) *
          p.2 ^ (H - 1 / 2) * (p.1 - p.2) ^ (H - 1 / 2) *
          ∫ x in Ioo (0 : ℝ) 1,
            (1 - x) ^ (2 * H - 1) * x ^ (-1 / 2 - H) * (p.2 + (p.1 - p.2) * x) ^ (1 / 2 - H))
        p₀ :=
      (((continuousAt_const.mul
        (continuousAt_snd.rpow continuousAt_const (Or.inl hp₀.1.ne'))).mul
        ((continuousAt_fst.sub continuousAt_snd).rpow continuousAt_const
          (Or.inl (sub_pos.mpr hp₀.2).ne'))).mul hcont_int)
    refine hcont_all.congr ?_
    filter_upwards [hp₀_nhds] with p hp; exact (fbmKernel_eq_unit_lt hlt hp.1 hp.2).symm
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [hp₀_nhds] with p hp; exact (fbmKernel_half hp.1 hp.2).symm
  · have hbound : IntegrableOn (fun x : ℝ ↦ x ^ (H - 3 / 2) * (p₀.1 + 1) ^ (H - 1 / 2))
        (Ioo (0 : ℝ) 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := H - 3 / 2) (t := 1) zero_lt_one).mpr
        (by linarith)).mul_const _
    have hcont_int : ContinuousAt (fun p : ℝ × ℝ ↦ ∫ x in Ioo (0 : ℝ) 1,
        x ^ (H - 3 / 2) * (p.2 + (p.1 - p.2) * x) ^ (H - 1 / 2)) p₀ := by
      refine continuousAt_of_dominated (bound := fun x ↦
          x ^ (H - 3 / 2) * (p₀.1 + 1) ^ (H - 1 / 2))
        (Eventually.of_forall fun p ↦ by fun_prop) ?_ hbound ?_
      · filter_upwards [hB_nhds] with p hp
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hpos : 0 < p.2 + (p.1 - p.2) * x := by nlinarith [hp.1, hp.2.1, hx.1]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _)
          (Real.rpow_nonneg hpos.le _))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hpos.le (by nlinarith [hp.2.1, hp.2.2, hx.2]) (by linarith))
          (Real.rpow_nonneg hx.1.le _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hpos : 0 < p₀.2 + (p₀.1 - p₀.2) * x := by nlinarith [hp₀.1, hp₀.2, hx.1]
        exact continuousAt_const.mul
          ((continuousAt_snd.add ((continuousAt_fst.sub continuousAt_snd).mul continuousAt_const))
            |>.rpow continuousAt_const (Or.inl hpos.ne'))
    have hcont_all : ContinuousAt (fun p : ℝ × ℝ ↦
        fbmConstA H / Real.Gamma (H - 1 / 2) * p.2 ^ (1 / 2 - H) * (p.1 - p.2) ^ (H - 1 / 2) *
          ∫ x in Ioo (0 : ℝ) 1,
            x ^ (H - 3 / 2) * (p.2 + (p.1 - p.2) * x) ^ (H - 1 / 2)) p₀ :=
      (((continuousAt_const.mul
        (continuousAt_snd.rpow continuousAt_const (Or.inl hp₀.1.ne'))).mul
        ((continuousAt_fst.sub continuousAt_snd).rpow continuousAt_const
          (Or.inl (sub_pos.mpr hp₀.2).ne'))).mul hcont_int)
    refine hcont_all.congr ?_
    filter_upwards [hp₀_nhds] with p hp; exact (fbmKernel_eq_unit_gt hgt hp.1 hp.2).symm

/-- Joint measurability of `(t, τ) ↦ fbmKernel H t τ` on `ℝ × ℝ` for `0 < H < 1`. -/
theorem fbmKernel_measurable {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    Measurable (fun p : ℝ × ℝ ↦ fbmKernel H p.1 p.2) := by
  classical
  set U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_fst)
  refine measurable_of_isOpen fun V hV ↦ ?_
  have hpre : (fun p : ℝ × ℝ ↦ fbmKernel H p.1 p.2) ⁻¹' V =
      (U ∩ (fun p : ℝ × ℝ ↦ fbmKernel H p.1 p.2) ⁻¹' V) ∪
      (if (0 : ℝ) ∈ V then Uᶜ else ∅) := by
    ext p
    by_cases hp : p ∈ U
    · simp [hp]
    · simp [hp, fbmKernel_of_not_mem hp]
  rw [hpre]
  have h1 : IsOpen (U ∩ (fun p : ℝ × ℝ ↦ fbmKernel H p.1 p.2) ⁻¹' V) :=
    (fbmKernel_continuousOn hH0 hH1).isOpen_inter_preimage hU_open hV
  exact h1.measurableSet.union (by split_ifs <;> [exact hU_open.measurableSet.compl; exact .empty])

private lemma integrableOn_rpow_mul_sub_rpow_Ioo {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ (a - 1) * (t - τ) ^ (b - 1)) (Ioo (0 : ℝ) t) := by
  have h1 : IntegrableOn (fun x : ℝ ↦ x ^ (a - 1) * (1 - x) ^ (b - 1)) (Ioo (0 : ℝ) 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff).mpr ⟨ha, hb⟩
  have himg : (fun x : ℝ ↦ t * x) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) t := by
    ext y; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨x, ⟨hx0, hx1⟩, hx⟩ ↦ hx ▸ ⟨mul_pos ht hx0, by nlinarith⟩,
      fun ⟨hy0, hyt⟩ ↦ ⟨y / t, ⟨div_pos hy0 ht, (div_lt_one ht).mpr hyt⟩, mul_div_cancel₀ y ht.ne'⟩⟩
  have h2 := (integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    measurableSet_Ioo (f := fun x : ℝ ↦ t * x) (f' := fun _ ↦ t)
    (fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul t).hasDerivWithinAt)
    (fun x _ y _ hxy ↦ mul_left_cancel₀ ht.ne' hxy)
    (g := fun τ : ℝ ↦ τ ^ (a - 1) * (t - τ) ^ (b - 1))).mpr
  rw [himg] at h2
  have h1c : IntegrableOn
      (fun x : ℝ ↦ t * t ^ (a - 1) * t ^ (b - 1) * (x ^ (a - 1) * (1 - x) ^ (b - 1)))
      (Ioo (0 : ℝ) 1) :=
    h1.const_mul (t * t ^ (a - 1) * t ^ (b - 1))
  refine h2 (h1c.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo)
  dsimp only
  rw [abs_of_pos ht, smul_eq_mul, Real.mul_rpow ht.le hx.1.le,
    show t - t * x = t * (1 - x) by ring, Real.mul_rpow ht.le (sub_pos.mpr hx.2).le]; ring

private lemma fbmKernel_sq_integrableOn_one {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    IntegrableOn (fun τ : ℝ ↦ (fbmKernel H 1 τ) ^ 2) (Ioo (0 : ℝ) 1) := by
  have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ (fbmKernel H 1 τ) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (((fbmKernel_measurable hH0 hH1).comp (measurable_const.prodMk measurable_id)).pow_const 2)
      |>.aestronglyMeasurable
  rcases lt_trichotomy H (1 / 2) with hlt | rfl | hgt
  · set c : ℝ := (fbmConstA H / Real.Gamma (H + 1 / 2)) ^ 2
    have hdom : IntegrableOn (fun τ : ℝ ↦ c * (τ ^ (2 * H - 1) * (1 - τ) ^ (2 * H - 1)))
        (Ioo (0 : ℝ) 1) :=
      ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 2 * H) (b := 2 * H)).mpr
        ⟨by linarith, by linarith⟩).const_mul c
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := fbmKernel_le_of_lt_half hH0 hlt hτ.1 hτ.2
    rw [Real.one_rpow, mul_one] at h1
    refine (sq_le_sq' (by linarith [fbmKernel_nonneg hH0 hH1 1 τ]) h1).trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (τ ^ _), ← Real.rpow_mul hτ.1.le,
      ← Real.rpow_natCast ((1 - τ) ^ _), ← Real.rpow_mul (sub_pos.mpr hτ.2).le]
    push_cast; rw [show (H - 1 / 2) * 2 = 2 * H - 1 by ring]; ring
  · refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).congr_fun
      (fun τ hτ ↦ by rw [fbmKernel_half hτ.1 hτ.2, one_pow]) measurableSet_Ioo
  · set c : ℝ := (fbmConstA H / Real.Gamma (H + 1 / 2)) ^ 2
    have hdom : IntegrableOn (fun τ : ℝ ↦ c * τ ^ (1 - 2 * H)) (Ioo (0 : ℝ) 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := 1 - 2 * H) zero_lt_one).mpr
        (by linarith)).const_mul c
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := fbmKernel_le_of_gt_half hgt hH1 hτ.1 hτ.2
    rw [Real.one_rpow, mul_one] at h1
    have hdt_le : (1 - τ) ^ (H - 1 / 2) ≤ 1 := by
      simpa [Real.one_rpow] using
        Real.rpow_le_rpow (sub_pos.mpr hτ.2).le (show 1 - τ ≤ 1 by linarith [hτ.1])
          (by linarith : 0 ≤ H - 1 / 2)
    have h1' : fbmKernel H 1 τ ≤ (fbmConstA H / Real.Gamma (H + 1 / 2)) * τ ^ (1 / 2 - H) := by
      have hpos : 0 ≤ fbmConstA H / Real.Gamma (H + 1 / 2) * τ ^ (1 / 2 - H) :=
        mul_nonneg (div_nonneg (fbmConstA_pos hH0 hH1).le
          (Real.Gamma_pos_of_pos (by linarith)).le) (Real.rpow_nonneg hτ.1.le _)
      linarith [mul_le_mul_of_nonneg_left hdt_le hpos]
    refine (sq_le_sq' (by linarith [fbmKernel_nonneg hH0 hH1 1 τ]) h1').trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (τ ^ _), ← Real.rpow_mul hτ.1.le]
    push_cast; rw [show (1 / 2 - H) * 2 = 1 - 2 * H by ring]

private lemma fbmKernel_sq_integrableOn_Ioo {H t : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (ht : 0 ≤ t) :
    IntegrableOn (fun τ : ℝ ↦ (fbmKernel H t τ) ^ 2) (Ioo (0 : ℝ) t) ∧
      ∫ τ in Ioo (0 : ℝ) t, (fbmKernel H t τ) ^ 2 =
        t ^ (2 * H) * ∫ x in Ioo (0 : ℝ) 1, (fbmKernel H 1 x) ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow (by positivity : 2 * H ≠ 0)]
  · have h1 := fbmKernel_sq_integrableOn_one hH0 hH1
    have himg : (fun x : ℝ ↦ t * x) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) t := by
      ext y; simp only [mem_image, mem_Ioo]
      exact ⟨fun ⟨x, ⟨hx0, hx1⟩, hx⟩ ↦ hx ▸ ⟨mul_pos ht_pos hx0, by nlinarith⟩,
        fun ⟨hy0, hyt⟩ ↦ ⟨y / t, ⟨div_pos hy0 ht_pos, (div_lt_one ht_pos).mpr hyt⟩,
          mul_div_cancel₀ y ht_pos.ne'⟩⟩
    have hsc : ∀ x, (fbmKernel H t (t * x)) ^ 2 = t ^ (2 * H - 1) * (fbmKernel H 1 x) ^ 2 := by
      intro x
      have hs := fbmKernel_scale hH0 hH1 ht_pos 1 x
      rw [mul_one] at hs
      rw [hs, mul_pow, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht_pos.le]
      push_cast; rw [show (H - 1 / 2) * 2 = 2 * H - 1 by ring]
    constructor
    · have h2 := (integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
        measurableSet_Ioo (f := fun x : ℝ ↦ t * x) (f' := fun _ ↦ t)
        (fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul t).hasDerivWithinAt)
        (fun x _ y _ hxy ↦ mul_left_cancel₀ ht_pos.ne' hxy)
        (g := fun τ : ℝ ↦ (fbmKernel H t τ) ^ 2)).mpr
      rw [himg] at h2
      have h1c : IntegrableOn (fun x : ℝ ↦ t * t ^ (2 * H - 1) * (fbmKernel H 1 x) ^ 2)
          (Ioo (0 : ℝ) 1) :=
        h1.const_mul (t * t ^ (2 * H - 1))
      refine h2 (h1c.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo)
      dsimp only
      rw [abs_of_pos ht_pos, smul_eq_mul, hsc x]; ring
    · rw [integral_Ioo_comp_affine ht_pos, sub_zero]
      have hcongr : ∫ x in Ioo (0 : ℝ) 1, (fbmKernel H t (0 + t * x)) ^ 2 =
          t ^ (2 * H - 1) * ∫ x in Ioo (0 : ℝ) 1, (fbmKernel H 1 x) ^ 2 := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by rw [zero_add, hsc x]
      rw [hcongr, ← mul_assoc, mul_rpow_self ht_pos, sub_add_cancel]

private lemma memLp_prod_timeMeasure_of_Ioo_sq {K : ℝ → ℝ → ℝ} (T : ℝ≥0)
    (hKm : Measurable (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hslice : ∀ t ∈ Ioo (0 : ℝ) (T : ℝ), IntegrableOn (fun τ : ℝ ↦ (K t τ) ^ 2) (Ioo 0 (T : ℝ)))
    (houter : IntegrableOn (fun t : ℝ ↦ ∫ τ in Ioo (0 : ℝ) (T : ℝ), (K t τ) ^ 2)
      (Ioo (0 : ℝ) (T : ℝ))) :
    MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ K (p.1 : ℝ) (p.2 : ℝ)) 2
      ((timeMeasure T).prod (timeMeasure T)) := by
  have hme : MeasurableEmbedding (Prod.map ((↑) : ℝ≥0 → ℝ) ((↑) : ℝ≥0 → ℝ)) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding.prodMap
      NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hmap : Measure.map (Prod.map ((↑) : ℝ≥0 → ℝ) ((↑) : ℝ≥0 → ℝ))
      ((timeMeasure T).prod (timeMeasure T)) =
      (volume.restrict (Ioo (0 : ℝ) (T : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) (T : ℝ))) := by
    rw [← Measure.map_prod_map _ _ NNReal.isClosedEmbedding_coe.measurableEmbedding.measurable
      NNReal.isClosedEmbedding_coe.measurableEmbedding.measurable, map_coe_timeMeasure,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  change MemLp ((fun p : ℝ × ℝ ↦ K p.1 p.2) ∘ Prod.map ((↑) : ℝ≥0 → ℝ) ((↑) : ℝ≥0 → ℝ)) 2 _
  rw [← hme.memLp_map_measure_iff, hmap,
    memLp_two_iff_integrable_sq hKm.aestronglyMeasurable,
    integrable_prod_iff (hKm.pow_const 2).aestronglyMeasurable]
  refine ⟨ae_restrict_of_forall_mem measurableSet_Ioo hslice, houter.congr ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
  exact integral_congr_ae (.of_forall fun τ ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm)

/-- Each time slice `τ ↦ fbmKernel H t τ` belongs to `L²(timeMeasure T)` for `0 < H < 1`. -/
theorem fbmKernel_memLp_slice {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (T t : ℝ≥0) :
    MemLp (fun τ : ℝ≥0 ↦ fbmKernel H (t : ℝ) (τ : ℝ)) 2 (timeMeasure T) := by
  refine memLp_comp_coe_timeMeasure_of_Ioo T ?_
  have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ fbmKernel H (t : ℝ) τ)
      (volume.restrict (Ioo (0 : ℝ) (T : ℝ))) :=
    ((fbmKernel_measurable hH0 hH1).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hind : IntegrableOn
      ((Ioo (0 : ℝ) (t : ℝ)).indicator fun τ : ℝ ↦ (fbmKernel H (t : ℝ) τ) ^ 2)
      (Ioo (0 : ℝ) (T : ℝ)) := by
    rw [integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet]
    exact (fbmKernel_sq_integrableOn_Ioo hH0 hH1 t.coe_nonneg).1.mono_set inter_subset_left
  refine hind.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioo
  by_cases hτt : τ < (t : ℝ)
  · rw [indicator_of_mem (show τ ∈ Ioo (0 : ℝ) (t : ℝ) from ⟨hτ.1, hτt⟩)]
  · rw [indicator_of_notMem (show τ ∉ Ioo (0 : ℝ) (t : ℝ) from fun h ↦ hτt h.2),
      fbmKernel_of_le (not_lt.mp hτt), zero_pow two_ne_zero]

/-- The Volterra kernel `(t, τ) ↦ fbmKernel H t τ` belongs to `L²(timeMeasure T × timeMeasure T)`
for `0 < H < 1`. -/
theorem fbmKernel_memLp_prod {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (T : ℝ≥0) :
    MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ fbmKernel H (p.1 : ℝ) (p.2 : ℝ)) 2
      ((timeMeasure T).prod (timeMeasure T)) := by
  refine memLp_prod_timeMeasure_of_Ioo_sq T (fbmKernel_measurable hH0 hH1) ?_ ?_
  · intro t ht
    have hslice := fbmKernel_memLp_slice hH0 hH1 T ⟨t, ht.1.le⟩
    rw [memLp_comp_coe_timeMeasure_iff, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hslice
    exact (memLp_two_iff_integrable_sq hslice.aestronglyMeasurable).mp hslice
  · set M : ℝ := ∫ x in Ioo (0 : ℝ) 1, (fbmKernel H 1 x) ^ 2
    have hbase : IntegrableOn (fun t : ℝ ↦ t ^ (2 * H) * M) (Ioo (0 : ℝ) (T : ℝ)) := by
      rcases eq_or_lt_of_le T.coe_nonneg with hT0 | hT_pos
      · rw [← hT0]; simp
      · exact ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := 2 * H) hT_pos).mpr
          (by linarith)).mul_const M
    refine hbase.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only [M]
    have hsub : Ioo (0 : ℝ) t ⊆ Ioo (0 : ℝ) (T : ℝ) := Ioo_subset_Ioo_right ht.2.le
    rw [← (fbmKernel_sq_integrableOn_Ioo hH0 hH1 ht.1.le).2,
      ← Measure.restrict_restrict_of_subset hsub, ← integral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    by_cases hτt : τ < t
    · rw [indicator_of_mem (show τ ∈ Ioo (0 : ℝ) t from ⟨hτ.1, hτt⟩)]
    · rw [indicator_of_notMem (show τ ∉ Ioo (0 : ℝ) t from fun h ↦ hτt h.2),
        fbmKernel_of_le (not_lt.mp hτt), zero_pow two_ne_zero]

private lemma liouvilleKernel_measurable (H : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ liouvilleKernel H p.1 p.2) := by
  set U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
  have hU : MeasurableSet U :=
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_fst)).measurableSet
  have heq : (fun p : ℝ × ℝ ↦ liouvilleKernel H p.1 p.2) =
      U.indicator (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (H - 1 / 2) / Real.Gamma (H + 1 / 2)) := by
    ext p; by_cases hp : p ∈ U
    · rw [indicator_of_mem hp, liouvilleKernel_of_mem hp.1 hp.2]
    · rw [indicator_of_notMem hp, liouvilleKernel_of_not_mem hp]
  rw [heq]; exact (((measurable_fst.sub measurable_snd).pow_const _).div_const _).indicator hU

/-- Each time slice `τ ↦ liouvilleKernel H t τ` belongs to `L²(timeMeasure T)` for `0 < H`. -/
theorem liouvilleKernel_memLp_slice {H : ℝ} (hH0 : 0 < H) (T t : ℝ≥0) :
    MemLp (fun τ : ℝ≥0 ↦ liouvilleKernel H (t : ℝ) (τ : ℝ)) 2 (timeMeasure T) := by
  refine memLp_comp_coe_timeMeasure_of_Ioo T ?_
  have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ liouvilleKernel H (t : ℝ) τ)
      (volume.restrict (Ioo (0 : ℝ) (T : ℝ))) :=
    ((liouvilleKernel_measurable H).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hsub : IntegrableOn
      (fun τ : ℝ ↦ ((t : ℝ) - τ) ^ (2 * H - 1) / (Real.Gamma (H + 1 / 2)) ^ 2)
      (Ioo (0 : ℝ) (t : ℝ)) := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (2 * H - 1)) volume 0 (t : ℝ) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntervalIntegrable (fun τ : ℝ ↦ ((t : ℝ) - τ) ^ (2 * H - 1)) volume 0 (t : ℝ) := by
      simpa [sub_self] using (h0.comp_sub_left (t : ℝ)).symm
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le t.coe_nonneg).mp h1).div_const _
  have hind : IntegrableOn
      ((Ioo (0 : ℝ) (t : ℝ)).indicator
        fun τ : ℝ ↦ ((t : ℝ) - τ) ^ (2 * H - 1) / (Real.Gamma (H + 1 / 2)) ^ 2)
      (Ioo (0 : ℝ) (T : ℝ)) := by
    rw [integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet]
    exact hsub.mono_set inter_subset_left
  refine hind.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioo
  by_cases hτt : τ < (t : ℝ)
  · rw [indicator_of_mem (show τ ∈ Ioo (0 : ℝ) (t : ℝ) from ⟨hτ.1, hτt⟩),
      liouvilleKernel_of_mem hτ.1 hτt, div_pow, ← Real.rpow_natCast (((t : ℝ) - τ) ^ _),
      ← Real.rpow_mul (sub_pos.mpr hτt).le]
    push_cast; rw [show (H - 1 / 2) * 2 = 2 * H - 1 by ring]
  · rw [indicator_of_notMem (show τ ∉ Ioo (0 : ℝ) (t : ℝ) from fun h ↦ hτt h.2),
      liouvilleKernel_of_not_mem (fun h ↦ hτt h.2), zero_pow two_ne_zero]

/-- The Liouville kernel `(t, τ) ↦ liouvilleKernel H t τ` belongs to
`L²(timeMeasure T × timeMeasure T)` for `0 < H`. -/
theorem liouvilleKernel_memLp_prod {H : ℝ} (hH0 : 0 < H) (T : ℝ≥0) :
    MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ liouvilleKernel H (p.1 : ℝ) (p.2 : ℝ)) 2
      ((timeMeasure T).prod (timeMeasure T)) := by
  refine memLp_prod_timeMeasure_of_Ioo_sq T (liouvilleKernel_measurable H) ?_ ?_
  · intro t ht
    have hslice := liouvilleKernel_memLp_slice hH0 T ⟨t, ht.1.le⟩
    rw [memLp_comp_coe_timeMeasure_iff, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hslice
    exact (memLp_two_iff_integrable_sq hslice.aestronglyMeasurable).mp hslice
  · set c : ℝ := 1 / ((Real.Gamma (H + 1 / 2)) ^ 2 * (2 * H))
    have hbase : IntegrableOn (fun t : ℝ ↦ c * t ^ (2 * H)) (Ioo (0 : ℝ) (T : ℝ)) := by
      rcases eq_or_lt_of_le T.coe_nonneg with hT0 | hT_pos
      · rw [← hT0]; simp
      · exact ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := 2 * H) hT_pos).mpr
          (by linarith)).const_mul c
    refine hbase.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have hsub : Ioo (0 : ℝ) t ⊆ Ioo (0 : ℝ) (T : ℝ) := Ioo_subset_Ioo_right ht.2.le
    calc c * t ^ (2 * H)
        = (∫ τ in Ioo (0 : ℝ) t, (t - τ) ^ (2 * H - 1)) / (Real.Gamma (H + 1 / 2)) ^ 2 := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
            intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (2 * H - 1)) t, sub_self,
            sub_zero, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
            Real.zero_rpow (by positivity), sub_zero]
          dsimp only [c]; ring
      _ = ∫ τ in Ioo (0 : ℝ) (T : ℝ), (Ioo (0 : ℝ) t).indicator
            (fun τ : ℝ ↦ (t - τ) ^ (2 * H - 1) / (Real.Gamma (H + 1 / 2)) ^ 2) τ := by
          rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
            integral_div]
      _ = _ := setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
          by_cases hτt : τ < t
          · rw [indicator_of_mem (show τ ∈ Ioo (0 : ℝ) t from ⟨hτ.1, hτt⟩),
              liouvilleKernel_of_mem hτ.1 hτt, div_pow, ← Real.rpow_natCast ((t - τ) ^ _),
              ← Real.rpow_mul (sub_pos.mpr hτt).le]
            push_cast; rw [show (H - 1 / 2) * 2 = 2 * H - 1 by ring]
          · rw [indicator_of_notMem (show τ ∉ Ioo (0 : ℝ) t from fun h ↦ hτt h.2),
              liouvilleKernel_of_not_mem (fun h ↦ hτt h.2), zero_pow two_ne_zero]

end KernelProperties

/-! ### Section 2.4: Operator factorization `eqDefFBMFiniteOper` and power-function action -/

section OperatorFactorization

private lemma integral_triangle_fubini {t : ℝ} {K : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hKm : Measurable (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hKnn : ∀ u ∈ Ioo 0 t, ∀ τ ∈ Ioo 0 t, τ < u → 0 ≤ K u τ)
    (hKint : ∀ τ ∈ Ioo 0 t, IntegrableOn (fun u ↦ K u τ) (Ioo τ t))
    (hφm : AEStronglyMeasurable φ (volume.restrict (Ioo 0 t)))
    (hprod : IntegrableOn (fun τ ↦ (∫ u in Ioo τ t, K u τ) * φ τ) (Ioo 0 t)) :
    ∫ τ in Ioo 0 t, (∫ u in Ioo τ t, K u τ) * φ τ =
      ∫ u in Ioo 0 t, ∫ τ in Ioo 0 u, K u τ * φ τ := by
  set μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) t)
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let F : ℝ × ℝ → ℝ := S.indicator fun p ↦ K p.1 p.2 * φ p.2
  have hFm : AEStronglyMeasurable F (μ.prod μ) :=
    (hKm.aestronglyMeasurable.mul hφm.comp_snd).indicator hS
  have hslice_τ : ∀ τ ∈ Ioo 0 t, ∀ u ∈ Ioo 0 t,
      F (u, τ) = (Ioo τ t).indicator (fun u ↦ K u τ * φ τ) u := fun τ _ u hu ↦ by
    by_cases h : τ < u
    · simp [F, S, h, hu.2]
    · simp [F, S, h]
  have hF : Integrable F (μ.prod μ) := by
    rw [integrable_prod_iff' hFm]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hint : Integrable ((Ioo τ t).indicator fun u ↦ K u τ * φ τ) μ := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hτ.1.le)]
        exact (hKint τ hτ).mul_const (φ τ)
      exact hint.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
                           exact (hslice_τ τ hτ u hu).symm)
    · refine hprod.norm.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have h1 : ∫ u, ‖F (u, τ)‖ ∂μ = (∫ u in Ioo τ t, K u τ) * ‖φ τ‖ := by
        calc ∫ u, ‖F (u, τ)‖ ∂μ
            = ∫ u, (Ioo τ t).indicator (fun u ↦ K u τ * ‖φ τ‖) u ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
              rw [hslice_τ τ hτ u hu, norm_indicator_eq_indicator_norm]
              by_cases h : u ∈ Ioo τ t
              · rw [indicator_of_mem h, indicator_of_mem h, norm_mul,
                  Real.norm_of_nonneg (hKnn u hu τ hτ h.1)]
              · rw [indicator_of_notMem h, indicator_of_notMem h]
          _ = _ := by
              rw [integral_indicator measurableSet_Ioo,
                Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hτ.1.le),
                integral_mul_const]
      rw [h1, norm_mul, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun u hu ↦
        hKnn u ⟨hτ.1.trans hu.1, hu.2⟩ τ hτ hu.1)]
  have hlhs : ∫ τ in Ioo 0 t, (∫ u in Ioo τ t, K u τ) * φ τ =
      ∫ τ, ∫ u, F (u, τ) ∂μ ∂μ :=
    setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioo (hslice_τ τ hτ),
        integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hτ.1.le), integral_mul_const]
  have hrhs : ∫ u, ∫ τ, F (u, τ) ∂μ ∂μ =
      ∫ u in Ioo 0 t, ∫ τ in Ioo 0 u, K u τ * φ τ :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      have hslice_u : ∀ τ ∈ Ioo 0 t, F (u, τ) = (Ioo 0 u).indicator (fun τ ↦ K u τ * φ τ) τ :=
        fun τ hτ ↦ by
          by_cases h : τ < u <;> simp [F, S, h, hτ.1]
      rw [setIntegral_congr_fun measurableSet_Ioo hslice_u, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hu.2.le)]
  rw [hlhs, ← integral_integral_swap (f := fun u τ ↦ F (u, τ)) hF, hrhs]

/-- At `H = 1 / 2`, `fbmKernelOp (1 / 2)` reduces to `riemannLiouvilleIntegral 1 0`. -/
theorem fbmKernelOp_half (φ : ℝ → ℝ) (t : ℝ) :
    fbmKernelOp (1 / 2) φ t = riemannLiouvilleIntegral 1 0 φ t := by
  rw [fbmKernelOp_def, riemannLiouvilleIntegral_one]
  exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by rw [fbmKernel_half hτ.1 hτ.2, one_mul]

/-- General `IntegrableOn` operator factorization `\label{eqDefFBMFiniteOper}` for
`0 < H < 1 / 2`. -/
theorem fbmKernelOp_eq_comp_of_lt_half_integrable {H t : ℝ} {φ : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hφm : AEStronglyMeasurable φ (volume.restrict (Ioo 0 t)))
    (hφi : IntegrableOn (fun τ : ℝ ↦ fbmKernel H t τ * φ τ) (Ioo 0 t)) :
    fbmKernelOp H φ t =
      fbmConstA H *
        riemannLiouvilleIntegral (2 * H) 0
          (mulPowerOp (1 / 2 - H)
            (riemannLiouvilleIntegral (1 / 2 - H) 0 (mulPowerOp (H - 1 / 2) φ))) t := by
  set c : ℝ := fbmConstA H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H))
  have hc : 0 < c := div_pos (fbmConstA_pos hH0 (by linarith))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
  let K : ℝ → ℝ → ℝ := fun u τ ↦
    c * (t - u) ^ (2 * H - 1) * u ^ (1 / 2 - H) * (u - τ) ^ (-1 / 2 - H) * τ ^ (H - 1 / 2)
  have hKeq : ∀ τ ∈ Ioo 0 t, ∫ u in Ioo τ t, K u τ = fbmKernel H t τ := fun τ hτ ↦ by
    rw [fbmKernel_of_lt_half hH1 hτ.1 hτ.2, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by dsimp only [K, c]; ring
  have hKint : ∀ τ ∈ Ioo 0 t, IntegrableOn (fun u ↦ K u τ) (Ioo τ t) := fun τ hτ ↦ by
    have hdt : 0 < t - τ := sub_pos.mpr hτ.2
    have hbeta : IntegrableOn (fun u : ℝ ↦ (u - τ) ^ (-1 / 2 - H) * (t - u) ^ (2 * H - 1))
        (Ioo τ t) := by
      have himg : (fun v : ℝ ↦ v + τ) '' Ioo 0 (t - τ) = Ioo τ t := by
        ext u; simp only [mem_image, mem_Ioo]
        exact ⟨fun ⟨v, ⟨hv0, hv1⟩, hv⟩ ↦ hv ▸ ⟨by linarith, by linarith⟩,
          fun ⟨hu1, hu2⟩ ↦ ⟨u - τ, ⟨by linarith, by linarith⟩, sub_add_cancel u τ⟩⟩
      have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioo 0 (t - τ))
        measurableSet_Ioo (f := fun v ↦ v + τ) (f' := fun _ ↦ 1)
        (fun v _ ↦ by simpa using ((hasDerivAt_id v).add_const τ).hasDerivWithinAt)
        (fun _ _ _ _ h ↦ add_right_cancel h)
        (g := fun u ↦ (u - τ) ^ (-1 / 2 - H) * (t - u) ^ (2 * H - 1))).mpr
      rw [himg] at h
      refine h ((integrableOn_rpow_mul_sub_rpow_Ioo (a := 1 / 2 - H) (b := 2 * H)
        (by linarith) (by linarith) hdt).congr_fun (fun v _ ↦ ?_) measurableSet_Ioo)
      simp only [abs_one, one_smul, add_sub_cancel_right, show t - (v + τ) = t - τ - v by ring,
        show (1 / 2 - H) - 1 = -1 / 2 - H by ring]
    refine (hbeta.const_mul (c * t ^ (1 / 2 - H) * τ ^ (H - 1 / 2))).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hτ.1.trans hu.1
    rw [Real.norm_of_nonneg (by
      have := Real.rpow_nonneg (sub_pos.mpr hu.2).le (2 * H - 1)
      have := Real.rpow_nonneg hu0.le (1 / 2 - H)
      have := Real.rpow_nonneg (sub_pos.mpr hu.1).le (-1 / 2 - H)
      have := Real.rpow_nonneg hτ.1.le (H - 1 / 2)
      dsimp only [K]; positivity)]
    have hle : u ^ (1 / 2 - H) ≤ t ^ (1 / 2 - H) :=
      Real.rpow_le_rpow hu0.le hu.2.le (by linarith)
    have hnn : 0 ≤ c * (t - u) ^ (2 * H - 1) * (u - τ) ^ (-1 / 2 - H) * τ ^ (H - 1 / 2) := by
      have := Real.rpow_nonneg (sub_pos.mpr hu.2).le (2 * H - 1)
      have := Real.rpow_nonneg (sub_pos.mpr hu.1).le (-1 / 2 - H)
      have := Real.rpow_nonneg hτ.1.le (H - 1 / 2)
      positivity
    dsimp only [K]
    nlinarith [mul_le_mul_of_nonneg_left hle hnn]
  have hfub := integral_triangle_fubini (t := t) (K := K) (φ := φ) (by fun_prop)
    (fun u hu τ hτ hτu ↦ by
      have := Real.rpow_nonneg (sub_pos.mpr hu.2).le (2 * H - 1)
      have := Real.rpow_nonneg hu.1.le (1 / 2 - H)
      have := Real.rpow_nonneg (sub_pos.mpr hτu).le (-1 / 2 - H)
      have := Real.rpow_nonneg hτ.1.le (H - 1 / 2)
      dsimp only [K]; positivity)
    hKint hφm (hφi.congr_fun (fun τ hτ ↦ by rw [hKeq τ hτ]) measurableSet_Ioo)
  have hrewrite : ∫ τ in Ioo 0 t, fbmKernel H t τ * φ τ =
      ∫ τ in Ioo 0 t, (∫ u in Ioo τ t, K u τ) * φ τ :=
    setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by rw [hKeq τ hτ]
  rw [fbmKernelOp_def, hrewrite, hfub, riemannLiouvilleIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  rw [smul_eq_mul, mulPowerOp_apply, riemannLiouvilleIntegral_def, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  simp only [K, c, smul_eq_mul, mulPowerOp_apply, show (1 / 2 - H) - 1 = -1 / 2 - H by ring]; ring

/-- General `IntegrableOn` operator factorization `\label{eqDefFBMFiniteOper}` for
`1 / 2 < H < 1`. -/
theorem fbmKernelOp_eq_comp_of_gt_half_integrable {H t : ℝ} {φ : ℝ → ℝ}
    (hH0 : 1 / 2 < H) (hH1 : H < 1)
    (hφm : AEStronglyMeasurable φ (volume.restrict (Ioo 0 t)))
    (hφi : IntegrableOn (fun τ : ℝ ↦ fbmKernel H t τ * φ τ) (Ioo 0 t)) :
    fbmKernelOp H φ t =
      fbmConstA H *
        riemannLiouvilleIntegral 1 0
          (mulPowerOp (H - 1 / 2)
            (riemannLiouvilleIntegral (H - 1 / 2) 0 (mulPowerOp (1 / 2 - H) φ))) t := by
  set c : ℝ := fbmConstA H / Real.Gamma (H - 1 / 2)
  have hc : 0 < c := div_pos (fbmConstA_pos (by linarith) hH1) (Real.Gamma_pos_of_pos (by linarith))
  let K : ℝ → ℝ → ℝ := fun u τ ↦ c * u ^ (H - 1 / 2) * (u - τ) ^ (H - 3 / 2) * τ ^ (1 / 2 - H)
  have hKeq : ∀ τ ∈ Ioo 0 t, ∫ u in Ioo τ t, K u τ = fbmKernel H t τ := fun τ hτ ↦ by
    rw [fbmKernel_of_gt_half hH0 hτ.1 hτ.2, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by dsimp only [K, c]; ring
  have hKint : ∀ τ ∈ Ioo 0 t, IntegrableOn (fun u ↦ K u τ) (Ioo τ t) := fun τ hτ ↦ by
    have h0 : IntervalIntegrable (fun v : ℝ ↦ v ^ (H - 3 / 2)) volume 0 (t - τ) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntervalIntegrable (fun u : ℝ ↦ (u - τ) ^ (H - 3 / 2)) volume τ t := by
      simpa [sub_add_cancel] using h0.comp_sub_right τ
    have hbase : IntegrableOn (fun u : ℝ ↦ (u - τ) ^ (H - 3 / 2)) (Ioo τ t) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.2.le).mp h1
    refine (hbase.const_mul (c * t ^ (H - 1 / 2) * τ ^ (1 / 2 - H))).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hτ.1.trans hu.1
    rw [Real.norm_of_nonneg (by
      have := Real.rpow_nonneg hu0.le (H - 1 / 2)
      have := Real.rpow_nonneg (sub_pos.mpr hu.1).le (H - 3 / 2)
      have := Real.rpow_nonneg hτ.1.le (1 / 2 - H)
      dsimp only [K]; positivity)]
    have hle : u ^ (H - 1 / 2) ≤ t ^ (H - 1 / 2) :=
      Real.rpow_le_rpow hu0.le hu.2.le (by linarith)
    have hnn : 0 ≤ c * (u - τ) ^ (H - 3 / 2) * τ ^ (1 / 2 - H) := by
      have := Real.rpow_nonneg (sub_pos.mpr hu.1).le (H - 3 / 2)
      have := Real.rpow_nonneg hτ.1.le (1 / 2 - H)
      positivity
    dsimp only [K]; nlinarith [mul_le_mul_of_nonneg_left hle hnn]
  have hfub := integral_triangle_fubini (t := t) (K := K) (φ := φ) (by fun_prop)
    (fun u hu τ hτ hτu ↦ by
      have := Real.rpow_nonneg hu.1.le (H - 1 / 2)
      have := Real.rpow_nonneg (sub_pos.mpr hτu).le (H - 3 / 2)
      have := Real.rpow_nonneg hτ.1.le (1 / 2 - H)
      dsimp only [K]; positivity)
    hKint hφm (hφi.congr_fun (fun τ hτ ↦ by rw [hKeq τ hτ]) measurableSet_Ioo)
  have hrewrite : ∫ τ in Ioo 0 t, fbmKernel H t τ * φ τ =
      ∫ τ in Ioo 0 t, (∫ u in Ioo τ t, K u τ) * φ τ :=
    setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by rw [hKeq τ hτ]
  rw [fbmKernelOp_def, hrewrite, hfub, riemannLiouvilleIntegral_one, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  rw [mulPowerOp_apply, riemannLiouvilleIntegral_def, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  simp only [K, c, smul_eq_mul, mulPowerOp_apply, show (H - 1 / 2) - 1 = H - 3 / 2 by ring]; ring

private lemma integrableOn_fbmKernel_mul_of_continuousOn {H t : ℝ} {φ : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (ht : 0 < t) (hφ : ContinuousOn φ (Icc 0 t)) :
    IntegrableOn (fun τ : ℝ ↦ fbmKernel H t τ * φ τ) (Ioo 0 t) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have hKm : AEStronglyMeasurable (fun τ : ℝ ↦ fbmKernel H t τ) (volume.restrict (Ioo 0 t)) :=
    ((fbmKernel_measurable hH0 hH1).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hmem : MemLp (fun τ : ℝ ↦ fbmKernel H t τ) 2 (volume.restrict (Ioo 0 t)) :=
    (memLp_two_iff_integrable_sq hKm).mpr (fbmKernel_sq_integrableOn_Ioo hH0 hH1 ht.le).1
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) t)) := ⟨by simp⟩
  have hK1 : IntegrableOn (fun τ : ℝ ↦ fbmKernel H t τ) (Ioo 0 t) :=
    (hmem.mono_exponent one_le_two).integrable le_rfl
  refine (hK1.mul_const M).mono'
    (hKm.mul ((hφ.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  rw [norm_mul, Real.norm_of_nonneg (fbmKernel_nonneg hH0 hH1 t τ)]
  exact mul_le_mul_of_nonneg_left (hM τ (Ioo_subset_Icc_self hτ)) (fbmKernel_nonneg hH0 hH1 t τ)

/-- Operator factorization `\label{eqDefFBMFiniteOper}` for `0 < H < 1 / 2` on functions
continuous on `[0, t]`. -/
theorem fbmKernelOp_eq_comp_of_lt_half {H t : ℝ} {φ : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (ht : 0 < t) (hφ : ContinuousOn φ (Icc 0 t)) :
    fbmKernelOp H φ t =
      fbmConstA H *
        riemannLiouvilleIntegral (2 * H) 0
          (mulPowerOp (1 / 2 - H)
            (riemannLiouvilleIntegral (1 / 2 - H) 0 (mulPowerOp (H - 1 / 2) φ))) t :=
  fbmKernelOp_eq_comp_of_lt_half_integrable hH0 hH1
    ((hφ.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    (integrableOn_fbmKernel_mul_of_continuousOn hH0 (by linarith) ht hφ)

/-- Operator factorization `\label{eqDefFBMFiniteOper}` for `1 / 2 < H < 1` on functions
continuous on `[0, t]`. -/
theorem fbmKernelOp_eq_comp_of_gt_half {H t : ℝ} {φ : ℝ → ℝ}
    (hH0 : 1 / 2 < H) (hH1 : H < 1) (ht : 0 < t) (hφ : ContinuousOn φ (Icc 0 t)) :
    fbmKernelOp H φ t =
      fbmConstA H *
        riemannLiouvilleIntegral 1 0
          (mulPowerOp (H - 1 / 2)
            (riemannLiouvilleIntegral (H - 1 / 2) 0 (mulPowerOp (1 / 2 - H) φ))) t :=
  fbmKernelOp_eq_comp_of_gt_half_integrable hH0 hH1
    ((hφ.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    (integrableOn_fbmKernel_mul_of_continuousOn (by linarith) hH1 ht hφ)

/-- Action of `fbmKernelOp H` on power functions `powerFun α` for all `0 < H < 1`, `0 < t`,
and `α > max (-(H + 1/2)) (-(3/2 - H))`. -/
theorem fbmKernelOp_powerFun {H α t : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hα1 : -(H + 1 / 2) < α) (hα2 : -(3 / 2 - H) < α) (ht : 0 < t) :
    fbmKernelOp H (powerFun α) t =
      fbmConstA H *
        (Real.Gamma (α + H + 1 / 2) * Real.Gamma (α + 3 / 2 - H) /
          (Real.Gamma (α + 1) * Real.Gamma (α + H + 3 / 2))) *
        t ^ (α + H + 1 / 2) := by
  have hpowm : AEStronglyMeasurable (powerFun α) (volume.restrict (Ioo 0 t)) := by
    rw [powerFun_def]; fun_prop
  rcases lt_trichotomy H (1 / 2) with hlt | rfl | hgt
  · have hφi : IntegrableOn (fun τ : ℝ ↦ fbmKernel H t τ * powerFun α τ) (Ioo 0 t) := by
      set c : ℝ := (fbmConstA H / Real.Gamma (H + 1 / 2)) * t ^ (1 / 2 - H)
      have hdom : IntegrableOn
          (fun τ : ℝ ↦ c * (τ ^ ((α + H + 1 / 2) - 1) * (t - τ) ^ ((H + 1 / 2) - 1)))
          (Ioo (0 : ℝ) t) :=
        (integrableOn_rpow_mul_sub_rpow_Ioo (by linarith) (by linarith) ht).const_mul c
      refine hdom.mono' ((((fbmKernel_measurable hH0 hH1).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul hpowm) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [powerFun_apply, Real.norm_of_nonneg (mul_nonneg (fbmKernel_nonneg hH0 hH1 t τ)
        (Real.rpow_nonneg hτ.1.le _))]
      refine (mul_le_mul_of_nonneg_right (fbmKernel_le_of_lt_half hH0 hlt hτ.1 hτ.2)
        (Real.rpow_nonneg hτ.1.le _)).trans_eq ?_
      have hp : τ ^ (H - 1 / 2) * τ ^ α = τ ^ ((α + H + 1 / 2) - 1) := by
        rw [← Real.rpow_add hτ.1]; congr 1; ring
      dsimp only [c]; rw [show (H + 1 / 2) - 1 = H - 1 / 2 by ring, ← hp]; ring
    rw [fbmKernelOp_eq_comp_of_lt_half_integrable hH0 hlt hpowm hφi]
    have hinner : EqOn
        (mulPowerOp (1 / 2 - H)
          (riemannLiouvilleIntegral (1 / 2 - H) 0 (mulPowerOp (H - 1 / 2) (powerFun α))))
        (fun u : ℝ ↦ (Real.Gamma (α + H + 1 / 2) / Real.Gamma (α + 1)) *
          (u - 0) ^ (α + 1 / 2 - H)) (Ioo 0 t) := fun u hu ↦ by
      dsimp only
      rw [mulPowerOp_apply, sub_zero,
        riemannLiouvilleIntegral_congr (g := fun τ ↦ (τ - 0) ^ (α + H - 1 / 2)) fun τ hτ ↦ by
          dsimp only
          rw [mulPowerOp_apply, powerFun_apply, sub_zero, ← Real.rpow_add hτ.1]; congr 1; ring,
        riemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) hu.1, sub_zero,
        show (α + H - 1 / 2) + 1 = α + H + 1 / 2 by ring,
        show (1 / 2 - H) + (α + H - 1 / 2) + 1 = α + 1 by ring,
        show (1 / 2 - H) + (α + H - 1 / 2) = α by ring]
      have hp : u ^ (1 / 2 - H) * u ^ α = u ^ (α + 1 / 2 - H) := by
        rw [← Real.rpow_add hu.1]; congr 1; ring
      rw [← hp]; ring
    rw [riemannLiouvilleIntegral_congr hinner]
    change fbmConstA H * riemannLiouvilleIntegral (2 * H) 0
      ((Real.Gamma (α + H + 1 / 2) / Real.Gamma (α + 1)) •
        fun u : ℝ ↦ (u - 0) ^ (α + 1 / 2 - H)) t = _
    rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) ht, sub_zero,
      show (α + 1 / 2 - H) + 1 = α + 3 / 2 - H by ring,
      show 2 * H + (α + 1 / 2 - H) + 1 = α + H + 3 / 2 by ring,
      show 2 * H + (α + 1 / 2 - H) = α + H + 1 / 2 by ring]
    ring
  · have hα1_pos : 0 < α + 1 := by linarith
    have hG_step : Real.Gamma (α + 1 / 2 + 3 / 2) = (α + 1) * Real.Gamma (α + 1) := by
      rw [show α + (1 / 2 : ℝ) + 3 / 2 = (α + 1) + 1 by ring, Real.Gamma_add_one hα1_pos.ne']
    rw [fbmKernelOp_half, riemannLiouvilleIntegral_one, fbmConstA_half, one_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le, powerFun_def,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow hα1_pos.ne', sub_zero, hG_step,
      show α + (1 / 2 : ℝ) + 1 / 2 = α + 1 by ring,
      show α + (3 / 2 : ℝ) - 1 / 2 = α + 1 by ring]
    have hG : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos hα1_pos).ne'
    field_simp [hG, hα1_pos.ne']
  · have hφi : IntegrableOn (fun τ : ℝ ↦ fbmKernel H t τ * powerFun α τ) (Ioo 0 t) := by
      set c : ℝ := (fbmConstA H / Real.Gamma (H + 1 / 2)) * t ^ (2 * H - 1)
      have hdom : IntegrableOn (fun τ : ℝ ↦ c * τ ^ (α + 1 / 2 - H)) (Ioo (0 : ℝ) t) :=
        ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := α + 1 / 2 - H) ht).mpr
          (by linarith)).const_mul c
      refine hdom.mono' ((((fbmKernel_measurable hH0 hH1).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul hpowm) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [powerFun_apply, Real.norm_of_nonneg (mul_nonneg (fbmKernel_nonneg hH0 hH1 t τ)
        (Real.rpow_nonneg hτ.1.le _))]
      have h1 := fbmKernel_le_of_gt_half hgt hH1 hτ.1 hτ.2
      have hdt_le : (t - τ) ^ (H - 1 / 2) ≤ t ^ (H - 1 / 2) :=
        Real.rpow_le_rpow (sub_pos.mpr hτ.2).le (by linarith [hτ.1]) (by linarith)
      have hpos : 0 ≤ fbmConstA H / Real.Gamma (H + 1 / 2) * t ^ (H - 1 / 2) * τ ^ (1 / 2 - H) := by
        have := (fbmConstA_pos hH0 hH1).le
        have := (Real.Gamma_pos_of_pos (by linarith : 0 < H + 1 / 2)).le
        have := Real.rpow_nonneg ht.le (H - 1 / 2)
        have := Real.rpow_nonneg hτ.1.le (1 / 2 - H)
        positivity
      refine (mul_le_mul_of_nonneg_right
        (h1.trans (mul_le_mul_of_nonneg_left hdt_le hpos)) (Real.rpow_nonneg hτ.1.le _)).trans_eq ?_
      have hp1 : t ^ (H - 1 / 2) * t ^ (H - 1 / 2) = t ^ (2 * H - 1) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      have hp2 : τ ^ (1 / 2 - H) * τ ^ α = τ ^ (α + 1 / 2 - H) := by
        rw [← Real.rpow_add hτ.1]; congr 1; ring
      dsimp only [c]; rw [← hp1, ← hp2]; ring
    rw [fbmKernelOp_eq_comp_of_gt_half_integrable hgt hH1 hpowm hφi]
    have hinner : EqOn
        (mulPowerOp (H - 1 / 2)
          (riemannLiouvilleIntegral (H - 1 / 2) 0 (mulPowerOp (1 / 2 - H) (powerFun α))))
        (fun u : ℝ ↦ (Real.Gamma (α + 3 / 2 - H) / Real.Gamma (α + 1)) *
          (u - 0) ^ (α + H - 1 / 2)) (Ioo 0 t) := fun u hu ↦ by
      dsimp only
      rw [mulPowerOp_apply, sub_zero,
        riemannLiouvilleIntegral_congr (g := fun τ ↦ (τ - 0) ^ (α + 1 / 2 - H)) fun τ hτ ↦ by
          dsimp only
          rw [mulPowerOp_apply, powerFun_apply, sub_zero, ← Real.rpow_add hτ.1]; congr 1; ring,
        riemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) hu.1, sub_zero,
        show (α + 1 / 2 - H) + 1 = α + 3 / 2 - H by ring,
        show (H - 1 / 2) + (α + 1 / 2 - H) + 1 = α + 1 by ring,
        show (H - 1 / 2) + (α + 1 / 2 - H) = α by ring]
      have hp : u ^ (H - 1 / 2) * u ^ α = u ^ (α + H - 1 / 2) := by
        rw [← Real.rpow_add hu.1]; congr 1; ring
      rw [← hp]; ring
    rw [riemannLiouvilleIntegral_congr hinner]
    change fbmConstA H * riemannLiouvilleIntegral 1 0
      ((Real.Gamma (α + 3 / 2 - H) / Real.Gamma (α + 1)) •
        fun u : ℝ ↦ (u - 0) ^ (α + H - 1 / 2)) t = _
    rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_sub_rpow zero_lt_one (by linarith) ht, sub_zero,
      show (α + H - 1 / 2) + 1 = α + H + 1 / 2 by ring,
      show 1 + (α + H - 1 / 2) + 1 = α + H + 3 / 2 by ring,
      show 1 + (α + H - 1 / 2) = α + H + 1 / 2 by ring]
    ring

end OperatorFactorization

end Papers.arxiv_2412_12207
