module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Normalized Heat Kernels and Integral Transform

This module formalizes the normalized heat kernel integral transforms and logarithmic-derivative
spectral estimators in Section 4.1 of Khalkhali, Pagliaroli, and Verhoeven, *Large N limit of
fuzzy geometries coupled to fermions* (`arXiv:2405.05056`), verified under standard Lean axioms.

## Main definitions and results

* `measureHeatKernelH`, `measureHeatKernelD`, `measureHeatKernelDSq`,
  `heatKernelSpectralDimension`, `heatKernelSpectralVariance`: normalized heat kernels of `H`,
  `D = [H, ·]`, and `D^2`, together with the logarithmic-derivative spectral estimators `d_s(t)`
  and `v_s(t)`.
* `gaussian_even_moment_Ioi`, `inv_factorial_eq_gaussian_integral`: half-normal even moment and
  Gaussian factorial identities.
* `measureHeatKernelD_eq_sq_of_symmetric`: square factorization `k_D(t) = k_H(t)^2` for symmetric
  measures.
* `measureHeatKernelDSq_neg_eq_integral_heatKernelD`,
  `measureHeatKernelDSq_neg_eq_integral_heatKernelH`,
  `measureHeatKernelDSq_neg_eq_two_mul_integral_heatKernelH`: integral transforms relating
  `k_{D^2}(-t)` to `k_D` and `k_H`.
* `measureHeatKernelDSq_neg_ne_sum_sq_dirac`: sharpness witness on `Measure.dirac 1` showing
  symmetry is essential.
* `measureHeatKernelDSq_eq_integral_cos_sq_of_symmetric`: oscillatory Hubbard–Stratonovich formula
  for `k_{D^2}(t)` (`0 ≤ t`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory Set

/-! ## Normalized Heat Kernels and Integral Transform -/

/-- Normalized heat kernel `k_H(t) = ∫ e^{-t x} dμ(x)` of a spectral measure `μ` on `ℝ`. -/
def measureHeatKernelH (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x, Real.exp (-(t * x)) ∂μ

/-- Unapplied definitional equation for `measureHeatKernelH`. -/
theorem measureHeatKernelH_def :
    measureHeatKernelH = fun (μ : Measure ℝ) (t : ℝ) ↦ ∫ x, Real.exp (-(t * x)) ∂μ := by
  rfl

@[simp]
theorem measureHeatKernelH_apply (μ : Measure ℝ) (t : ℝ) :
    measureHeatKernelH μ t = ∫ x, Real.exp (-(t * x)) ∂μ := by
  rfl

theorem measureHeatKernelH_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    measureHeatKernelH μ 0 = 1 := by
  simp [measureHeatKernelH_apply]

/-- Normalized heat kernel `k_D(t) = ∫_{ℝ^2} e^{-t (x - y)} dμ(x) dμ(y)` of `D = [H, ·]`. -/
def measureHeatKernelD (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, Real.exp (-(t * (p.1 - p.2))) ∂(μ.prod μ)

/-- Unapplied definitional equation for `measureHeatKernelD`. -/
theorem measureHeatKernelD_def :
    measureHeatKernelD =
      fun (μ : Measure ℝ) (t : ℝ) ↦ ∫ p : ℝ × ℝ, Real.exp (-(t * (p.1 - p.2))) ∂(μ.prod μ) := by
  rfl

@[simp]
theorem measureHeatKernelD_apply (μ : Measure ℝ) (t : ℝ) :
    measureHeatKernelD μ t = ∫ p : ℝ × ℝ, Real.exp (-(t * (p.1 - p.2))) ∂(μ.prod μ) := by
  rfl

theorem measureHeatKernelD_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    measureHeatKernelD μ 0 = 1 := by
  simp [measureHeatKernelD_apply]

/-- Normalized heat kernel `k_{D^2}(t) = ∫_{ℝ^2} e^{-t (x - y)^2} dμ(x) dμ(y)` of `D^2`. -/
def measureHeatKernelDSq (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, Real.exp (-(t * (p.1 - p.2) ^ 2)) ∂(μ.prod μ)

/-- Unapplied definitional equation for `measureHeatKernelDSq`. -/
theorem measureHeatKernelDSq_def :
    measureHeatKernelDSq = fun (μ : Measure ℝ) (t : ℝ) ↦
      ∫ p : ℝ × ℝ, Real.exp (-(t * (p.1 - p.2) ^ 2)) ∂(μ.prod μ) := by
  rfl

@[simp]
theorem measureHeatKernelDSq_apply (μ : Measure ℝ) (t : ℝ) :
    measureHeatKernelDSq μ t = ∫ p : ℝ × ℝ, Real.exp (-(t * (p.1 - p.2) ^ 2)) ∂(μ.prod μ) := by
  rfl

theorem measureHeatKernelDSq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    measureHeatKernelDSq μ 0 = 1 := by
  simp [measureHeatKernelDSq_apply]

/-- Spectral dimension `d_s(t) = -2 t d/dt log k_{D^2}(t)` associated to a measure `μ`. -/
def heatKernelSpectralDimension (μ : Measure ℝ) (t : ℝ) : ℝ :=
  -2 * t * deriv (fun s ↦ Real.log (measureHeatKernelDSq μ s)) t

/-- Unapplied definitional equation for `heatKernelSpectralDimension`. -/
theorem heatKernelSpectralDimension_def :
    heatKernelSpectralDimension = fun (μ : Measure ℝ) (t : ℝ) ↦
      -2 * t * deriv (fun s ↦ Real.log (measureHeatKernelDSq μ s)) t := by
  rfl

@[simp]
theorem heatKernelSpectralDimension_apply (μ : Measure ℝ) (t : ℝ) :
    heatKernelSpectralDimension μ t =
      -2 * t * deriv (fun s ↦ Real.log (measureHeatKernelDSq μ s)) t := by
  rfl

/-- Spectral variance `v_s(t) = 2 t^2 d^2/dt^2 log k_{D^2}(t)` associated to a measure `μ`. -/
def heatKernelSpectralVariance (μ : Measure ℝ) (t : ℝ) : ℝ :=
  2 * t ^ 2 * deriv (deriv (fun s ↦ Real.log (measureHeatKernelDSq μ s))) t

/-- Unapplied definitional equation for `heatKernelSpectralVariance`. -/
theorem heatKernelSpectralVariance_def :
    heatKernelSpectralVariance = fun (μ : Measure ℝ) (t : ℝ) ↦
      2 * t ^ 2 * deriv (deriv (fun s ↦ Real.log (measureHeatKernelDSq μ s))) t := by
  rfl

@[simp]
theorem heatKernelSpectralVariance_apply (μ : Measure ℝ) (t : ℝ) :
    heatKernelSpectralVariance μ t =
      2 * t ^ 2 * deriv (deriv (fun s ↦ Real.log (measureHeatKernelDSq μ s))) t := by
  rfl

/-- Half-normal even moment integral `(2 / √(2π)) ∫_{s > 0} s^{2n} e^{-s^2 / 2} ds =
(2n)! / (2^n n!)`. -/
theorem gaussian_even_moment_Ioi (n : ℕ) :
    (2 / Real.sqrt (2 * Real.pi)) *
        (∫ s in Ioi (0 : ℝ), s ^ (2 * n) * Real.exp (-(s ^ 2) / 2)) =
      ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ n * (n.factorial : ℝ)) := by
  have hrew : (∫ s in Ioi (0 : ℝ), s ^ (2 * n) * Real.exp (-(s ^ 2) / 2)) =
      ∫ s in Ioi (0 : ℝ), s ^ ((2 * n : ℕ) : ℝ) * Real.exp (-(1 / 2 : ℝ) * s ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [Real.rpow_natCast, Real.rpow_two]
    ring_nf
  rw [hrew, integral_rpow_mul_exp_neg_mul_rpow (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) (2 * n)]) (by norm_num)]
  have hq : (((2 * n : ℕ) : ℝ) + 1) / 2 = (n : ℝ) + 1 / 2 := by push_cast; ring
  have hpow : (1 / 2 : ℝ) ^ (-(((2 * n : ℕ) : ℝ) + 1) / 2) =
      (2 : ℝ) ^ n * Real.sqrt 2 := by
    have hexp : -(((2 * n : ℕ) : ℝ) + 1) / 2 = -((n : ℝ) + 1 / 2) := by push_cast; ring
    rw [hexp, Real.rpow_neg (by norm_num)]
    nth_rw 1 [one_div]
    rw [Real.inv_rpow (by norm_num), inv_inv, Real.rpow_add (by norm_num), Real.rpow_natCast,
      ← Real.sqrt_eq_rpow]
  rw [hq, hpow, Real.Gamma_nat_add_half_eq_factorial n,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  rw [h4]
  field_simp [hpi, hs2, hn]

/-- Gaussian factorial identity used to relate `k_{D^2}` and `k_D`:
`(n!)⁻¹ = (2 / √(2π)) ∫_0^∞ ((√2 s)^{2n} / (2n)!) e^{-s^2 / 2} ds`. -/
theorem inv_factorial_eq_gaussian_integral (n : ℕ) :
    (n.factorial : ℝ)⁻¹ =
      (2 / Real.sqrt (2 * Real.pi)) *
        ∫ s in Ioi (0 : ℝ),
          ((Real.sqrt 2 * s) ^ (2 * n) / ((2 * n).factorial : ℝ)) *
            Real.exp (-(s ^ 2) / 2) := by
  have hsq2 : ∀ s : ℝ, (Real.sqrt 2 * s) ^ (2 * n) = (2 : ℝ) ^ n * s ^ (2 * n) := fun s ↦ by
    rw [mul_pow, pow_mul, Real.sq_sqrt (by norm_num)]
  have hpull :
      (∫ s in Ioi (0 : ℝ),
          ((Real.sqrt 2 * s) ^ (2 * n) / ((2 * n).factorial : ℝ)) * Real.exp (-(s ^ 2) / 2)) =
        ((2 : ℝ) ^ n / ((2 * n).factorial : ℝ)) *
          ∫ s in Ioi (0 : ℝ), s ^ (2 * n) * Real.exp (-(s ^ 2) / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [hsq2 s]; ring
  rw [hpull, mul_left_comm (2 / Real.sqrt (2 * Real.pi)), gaussian_even_moment_Ioi n]
  have h2n : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [h2n, hn]

/-- For any `SFinite` measure `μ`, `k_D(t) = k_H(t) * k_H(-t)`. -/
theorem measureHeatKernelD_eq_mul_neg (μ : Measure ℝ) [SFinite μ] (t : ℝ) :
    measureHeatKernelD μ t = measureHeatKernelH μ t * measureHeatKernelH μ (-t) := by
  rw [measureHeatKernelD_apply, measureHeatKernelH_apply, measureHeatKernelH_apply,
    ← integral_prod_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [← Real.exp_add]
  congr 1; ring

/-- For a symmetric measure `μ` (`μ.map Neg.neg = μ`), `k_H(-t) = k_H(t)`. -/
theorem measureHeatKernelH_neg_of_symmetric {μ : Measure ℝ} (hsymm : μ.map Neg.neg = μ)
    (t : ℝ) : measureHeatKernelH μ (-t) = measureHeatKernelH μ t := by
  rw [measureHeatKernelH_apply, measureHeatKernelH_apply]
  conv_rhs => rw [← hsymm]
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-(t * x))) (μ.map Neg.neg) := by
    rw [hsymm]
    exact (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(t * x))).aestronglyMeasurable
  rw [integral_map measurable_neg.aemeasurable hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring_nf

/-- For a symmetric `SFinite` measure `μ`, `k_D(t) = k_H(t)^2`. -/
theorem measureHeatKernelD_eq_sq_of_symmetric {μ : Measure ℝ} [SFinite μ]
    (hsymm : μ.map Neg.neg = μ) (t : ℝ) :
    measureHeatKernelD μ t = (measureHeatKernelH μ t) ^ 2 := by
  rw [measureHeatKernelD_eq_mul_neg μ t, measureHeatKernelH_neg_of_symmetric hsymm t, sq]

private theorem integrable_exp_linear_sub_half_sq (u : ℝ) :
    Integrable (fun s : ℝ ↦ Real.exp (u * s - s ^ 2 / 2)) := by
  have heq : (fun s : ℝ ↦ Real.exp (u * s - s ^ 2 / 2)) =
      fun s : ℝ ↦ Real.exp (u ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * (s - u) ^ 2) := by
    ext s; rw [← Real.exp_add]; congr 1; ring
  rw [heq]
  exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right u).const_mul _

private theorem integral_exp_linear_sub_half_sq_Ioi (u : ℝ) :
    ∫ s in Ioi (0 : ℝ),
        (Real.exp (-(u * s)) + Real.exp (u * s)) * Real.exp (-(s ^ 2) / 2) =
      Real.sqrt (2 * Real.pi) * Real.exp (u ^ 2 / 2) := by
  have hfull : ∫ s : ℝ, Real.exp (u * s - s ^ 2 / 2) =
      Real.sqrt (2 * Real.pi) * Real.exp (u ^ 2 / 2) := by
    have heq : (fun s : ℝ ↦ Real.exp (u * s - s ^ 2 / 2)) =
        fun s : ℝ ↦ Real.exp (u ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * (s - u) ^ 2) := by
      ext s; rw [← Real.exp_add]; congr 1; ring
    rw [heq, integral_const_mul,
      integral_sub_right_eq_self (fun a : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * a ^ 2)) u,
      integral_gaussian (1 / 2)]
    have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [hpi, mul_comm]
  have hint := integrable_exp_linear_sub_half_sq u
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
    hint.integrableOn hint.integrableOn
  have hneg : (∫ s in Iic (0 : ℝ), Real.exp (u * s - s ^ 2 / 2)) =
      ∫ s in Ioi (0 : ℝ), Real.exp (-(u * s) - s ^ 2 / 2) := by
    have hcomp := integral_comp_neg_Iic 0 (fun s : ℝ ↦ Real.exp (-(u * s) - s ^ 2 / 2))
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
    congr 1; ring
  rw [hneg] at hsplit
  have h1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-(u * s) - s ^ 2 / 2)) (Ioi 0) := by
    simpa [neg_mul] using (integrable_exp_linear_sub_half_sq (-u)).integrableOn
  have h2 : IntegrableOn (fun s : ℝ ↦ Real.exp (u * s - s ^ 2 / 2)) (Ioi 0) := hint.integrableOn
  calc ∫ s in Ioi (0 : ℝ),
          (Real.exp (-(u * s)) + Real.exp (u * s)) * Real.exp (-(s ^ 2) / 2)
      = ∫ s in Ioi (0 : ℝ),
          (Real.exp (-(u * s) - s ^ 2 / 2) + Real.exp (u * s - s ^ 2 / 2)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        rw [add_mul, ← Real.exp_add, ← Real.exp_add]
        ring_nf
    _ = (∫ s in Ioi (0 : ℝ), Real.exp (-(u * s) - s ^ 2 / 2)) +
          (∫ s in Ioi (0 : ℝ), Real.exp (u * s - s ^ 2 / 2)) := integral_add h1 h2
    _ = Real.sqrt (2 * Real.pi) * Real.exp (u ^ 2 / 2) := hsplit.trans hfull

/-- Integral transform relating `k_{D^2}(-t)` to `k_D` for any compactly supported finite
measure `μ` and `0 ≤ t`:
`k_{D^2}(-t) = (√(2π))⁻¹ ∫_0^∞ (k_D(√(2t) s) + k_D(-√(2t) s)) e^{-s^2 / 2} ds`. -/
theorem measureHeatKernelDSq_neg_eq_integral_heatKernelD (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support) {t : ℝ} (ht : 0 ≤ t) :
    measureHeatKernelDSq μ (-t) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ s in Ioi (0 : ℝ),
          (measureHeatKernelD μ (Real.sqrt (2 * t) * s) +
            measureHeatKernelD μ (-(Real.sqrt (2 * t) * s))) *
            Real.exp (-(s ^ 2) / 2) := by
  obtain ⟨R, hR_sub⟩ := hsupp.isBounded.subset_closedBall 0
  let B : ℝ := max R 0
  have hB0 : 0 ≤ B := le_max_right R 0
  have hsupp_Icc : μ.support ⊆ Icc (-B) B := fun x hx ↦ by
    have hball : x ∈ Metric.closedBall (0 : ℝ) R := hR_sub hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hball
    exact ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
  have hcompl_zero : μ (Icc (-B) B)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hsupp_Icc) Measure.measure_compl_support
  have hae_μ : ∀ᵐ x ∂μ, x ∈ Icc (-B) B := ae_iff.mpr hcompl_zero
  have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), |p.1 - p.2| ≤ 2 * B := by
    refine Measure.ae_prod_iff_ae_ae
      (measurableSet_le (by fun_prop) measurable_const) |>.mpr ?_
    filter_upwards [hae_μ] with x hx
    filter_upwards [hae_μ] with y hy
    rw [abs_le]
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let G₁ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    Real.exp (-(Real.sqrt (2 * t) * q.2 * (q.1.1 - q.1.2))) * Real.exp (-(q.2 ^ 2) / 2)
  let G₂ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    Real.exp (Real.sqrt (2 * t) * q.2 * (q.1.1 - q.1.2)) * Real.exp (-(q.2 ^ 2) / 2)
  let M : ℝ := 2 * B * Real.sqrt (2 * t)
  have hdom : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ Real.exp (M * q.2 - q.2 ^ 2 / 2))
      ((μ.prod μ).prod ν) :=
    (integrable_exp_linear_sub_half_sq M).integrableOn.comp_snd (μ.prod μ)
  have hae_ν : ∀ᵐ s ∂ν, 0 < s := ae_restrict_mem measurableSet_Ioi
  have hm_prod : MeasurableSet {p : ℝ × ℝ | |p.1 - p.2| ≤ 2 * B} :=
    measurableSet_le (by fun_prop) measurable_const
  have hae_q : ∀ᵐ q : (ℝ × ℝ) × ℝ ∂((μ.prod μ).prod ν), |q.1.1 - q.1.2| ≤ 2 * B ∧ 0 < q.2 :=
    Measure.ae_prod_iff_ae_ae (hm_prod.prod measurableSet_Ioi) |>.mpr
      (hae_prod.mono fun p hp ↦ hae_ν.mono fun s hs ↦ ⟨hp, hs⟩)
  have hint1 : Integrable G₁ ((μ.prod μ).prod ν) := by
    refine hdom.mono' (by fun_prop : Continuous G₁).aestronglyMeasurable ?_
    filter_upwards [hae_q] with q ⟨hp, hs⟩
    dsimp [G₁]
    rw [abs_of_nonneg (by positivity), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hle : -(Real.sqrt (2 * t) * q.2 * (q.1.1 - q.1.2)) ≤ M * q.2 := by
      have habs : -(q.1.1 - q.1.2) ≤ 2 * B := (neg_le_abs _).trans hp
      have hnonneg : 0 ≤ Real.sqrt (2 * t) * q.2 := by positivity
      calc -(Real.sqrt (2 * t) * q.2 * (q.1.1 - q.1.2))
          = (Real.sqrt (2 * t) * q.2) * (-(q.1.1 - q.1.2)) := by ring
        _ ≤ (Real.sqrt (2 * t) * q.2) * (2 * B) := mul_le_mul_of_nonneg_left habs hnonneg
        _ = M * q.2 := by dsimp [M]; ring
    linarith
  have hint2 : Integrable G₂ ((μ.prod μ).prod ν) := by
    refine hdom.mono' (by fun_prop : Continuous G₂).aestronglyMeasurable ?_
    filter_upwards [hae_q] with q ⟨hp, hs⟩
    dsimp [G₂]
    rw [abs_of_nonneg (by positivity), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hle : Real.sqrt (2 * t) * q.2 * (q.1.1 - q.1.2) ≤ M * q.2 := by
      have habs : q.1.1 - q.1.2 ≤ 2 * B := (le_abs_self _).trans hp
      have hnonneg : 0 ≤ Real.sqrt (2 * t) * q.2 := by positivity
      calc Real.sqrt (2 * t) * q.2 * (q.1.1 - q.1.2)
          = (Real.sqrt (2 * t) * q.2) * (q.1.1 - q.1.2) := by ring
        _ ≤ (Real.sqrt (2 * t) * q.2) * (2 * B) := mul_le_mul_of_nonneg_left habs hnonneg
        _ = M * q.2 := by dsimp [M]; ring
    linarith
  have hswap := integral_integral_swap (μ := μ.prod μ) (ν := ν)
    (f := fun p s ↦ G₁ (p, s) + G₂ (p, s)) (hint1.add hint2)
  have hlhs : ∫ p : ℝ × ℝ, (∫ s, (G₁ (p, s) + G₂ (p, s)) ∂ν) ∂(μ.prod μ) =
      Real.sqrt (2 * Real.pi) * measureHeatKernelDSq μ (-t) := by
    rw [measureHeatKernelDSq_apply, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    let u : ℝ := Real.sqrt (2 * t) * (p.1 - p.2)
    have hcongr : (∫ s, (G₁ (p, s) + G₂ (p, s)) ∂ν) =
        ∫ s in Ioi (0 : ℝ),
          (Real.exp (-(u * s)) + Real.exp (u * s)) * Real.exp (-(s ^ 2) / 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      dsimp [G₁, G₂, u]; ring
    dsimp only
    rw [hcongr, integral_exp_linear_sub_half_sq_Ioi u]
    congr 1
    have hu2 : u ^ 2 / 2 = -((-t) * (p.1 - p.2) ^ 2) := by
      dsimp [u]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hu2]
  have hrhs : ∫ s, (∫ p : ℝ × ℝ, (G₁ (p, s) + G₂ (p, s)) ∂(μ.prod μ)) ∂ν =
      ∫ s in Ioi (0 : ℝ),
        (measureHeatKernelD μ (Real.sqrt (2 * t) * s) +
          measureHeatKernelD μ (-(Real.sqrt (2 * t) * s))) *
          Real.exp (-(s ^ 2) / 2) := by
    have hae1 : ∀ᵐ s ∂ν, Integrable (fun p : ℝ × ℝ ↦ G₁ (p, s)) (μ.prod μ) :=
      hint1.prod_left_ae
    have hae2 : ∀ᵐ s ∂ν, Integrable (fun p : ℝ × ℝ ↦ G₂ (p, s)) (μ.prod μ) :=
      hint2.prod_left_ae
    refine integral_congr_ae ?_
    filter_upwards [hae1, hae2] with s hs1 hs2
    rw [integral_add hs1 hs2]
    dsimp [G₁, G₂]
    simp_rw [integral_mul_const, ← add_mul, measureHeatKernelD_apply, neg_mul, neg_neg]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hlhs, hrhs] at hswap
  rw [← hswap, inv_mul_cancel_left₀ hpi]

/-- Equation `eq:heat_kernel_D2_in_terms_of_H`: for any symmetric compactly supported finite
measure `μ` and `0 ≤ t`,
`k_{D^2}(-t) = (√(2π))⁻¹ ∫_0^∞ (k_H(√(2t) s)^2 + k_H(-√(2t) s)^2) e^{-s^2 / 2} ds`. -/
theorem measureHeatKernelDSq_neg_eq_integral_heatKernelH (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support) (hsymm : μ.map Neg.neg = μ) {t : ℝ} (ht : 0 ≤ t) :
    measureHeatKernelDSq μ (-t) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ s in Ioi (0 : ℝ),
          ((measureHeatKernelH μ (Real.sqrt (2 * t) * s)) ^ 2 +
            (measureHeatKernelH μ (-(Real.sqrt (2 * t) * s))) ^ 2) *
            Real.exp (-(s ^ 2) / 2) := by
  rw [measureHeatKernelDSq_neg_eq_integral_heatKernelD μ hsupp ht]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [measureHeatKernelD_eq_sq_of_symmetric hsymm, measureHeatKernelD_eq_sq_of_symmetric hsymm]

/-- Equivalent single-term form of `measureHeatKernelDSq_neg_eq_integral_heatKernelH` using
`k_H(-u) = k_H(u)`. -/
theorem measureHeatKernelDSq_neg_eq_two_mul_integral_heatKernelH (μ : Measure ℝ)
    [IsFiniteMeasure μ] (hsupp : IsCompact μ.support) (hsymm : μ.map Neg.neg = μ)
    {t : ℝ} (ht : 0 ≤ t) :
    measureHeatKernelDSq μ (-t) =
      (2 / Real.sqrt (2 * Real.pi)) *
        ∫ s in Ioi (0 : ℝ),
          (measureHeatKernelH μ (Real.sqrt (2 * t) * s)) ^ 2 * Real.exp (-(s ^ 2) / 2) := by
  rw [measureHeatKernelDSq_neg_eq_integral_heatKernelH μ hsupp hsymm ht]
  have hcongr :
      (∫ s in Ioi (0 : ℝ),
          ((measureHeatKernelH μ (Real.sqrt (2 * t) * s)) ^ 2 +
            (measureHeatKernelH μ (-(Real.sqrt (2 * t) * s))) ^ 2) *
            Real.exp (-(s ^ 2) / 2)) =
        2 * ∫ s in Ioi (0 : ℝ),
          (measureHeatKernelH μ (Real.sqrt (2 * t) * s)) ^ 2 * Real.exp (-(s ^ 2) / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [measureHeatKernelH_neg_of_symmetric hsymm]; ring
  rw [hcongr]; ring

/-- Sharpness witness: for the non-symmetric probability measure `μ = Measure.dirac 1` at `t = 1`,
`k_{D^2}(-1) = 1`, whereas the symmetric formula with `k_H(±√2 s)^2` evaluates to `e^4 ≠ 1`. -/
theorem measureHeatKernelDSq_neg_ne_sum_sq_dirac :
    measureHeatKernelDSq (Measure.dirac 1) (-1) ≠
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ s in Ioi (0 : ℝ),
          ((measureHeatKernelH (Measure.dirac 1) (Real.sqrt 2 * s)) ^ 2 +
            (measureHeatKernelH (Measure.dirac 1) (-(Real.sqrt 2 * s))) ^ 2) *
            Real.exp (-(s ^ 2) / 2) := by
  have hlhs : measureHeatKernelDSq (Measure.dirac 1) (-1) = 1 := by
    rw [measureHeatKernelDSq_apply, Measure.dirac_prod_dirac, integral_dirac]
    simp
  have hrhs :
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (∫ s in Ioi (0 : ℝ),
          ((measureHeatKernelH (Measure.dirac 1) (Real.sqrt 2 * s)) ^ 2 +
            (measureHeatKernelH (Measure.dirac 1) (-(Real.sqrt 2 * s))) ^ 2) *
            Real.exp (-(s ^ 2) / 2)) = Real.exp 4 := by
    have hcongr :
        (∫ s in Ioi (0 : ℝ),
          ((measureHeatKernelH (Measure.dirac 1) (Real.sqrt 2 * s)) ^ 2 +
            (measureHeatKernelH (Measure.dirac 1) (-(Real.sqrt 2 * s))) ^ 2) *
            Real.exp (-(s ^ 2) / 2)) =
          ∫ s in Ioi (0 : ℝ),
            (Real.exp (-((2 * Real.sqrt 2) * s)) + Real.exp ((2 * Real.sqrt 2) * s)) *
              Real.exp (-(s ^ 2) / 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      simp only [measureHeatKernelH_apply, integral_dirac, mul_one, ← Real.exp_nat_mul]
      ring_nf
    rw [hcongr, integral_exp_linear_sub_half_sq_Ioi (2 * Real.sqrt 2)]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [inv_mul_cancel_left₀ hpi]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hlhs, hrhs]
  exact (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)).ne

private theorem integral_cos_mul_exp_neg_half_sq_Ioi (u : ℝ) :
    ∫ s in Ioi (0 : ℝ), Real.cos (u * s) * Real.exp (-(s ^ 2) / 2) =
      (Real.sqrt (2 * Real.pi) / 2) * Real.exp (-(u ^ 2) / 2) := by
  have hfourier := fourierIntegral_gaussian (b := (1 / 2 : ℂ))
    (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re) (u : ℂ)
  have hint_c : Integrable (fun s : ℝ ↦
      Complex.exp (Complex.I * (u : ℂ) * (s : ℂ)) *
        Complex.exp (-(1 / 2 : ℂ) * (s : ℂ) ^ 2)) := by
    refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [norm_mul]
    have h1 : ‖Complex.exp (Complex.I * (u : ℂ) * (s : ℂ))‖ = 1 := by
      rw [show Complex.I * (u : ℂ) * (s : ℂ) = ↑(u * s) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [h1, one_mul, norm_cexp_neg_mul_sq]
    simp
  have hre_lhs :
      (∫ s : ℝ, Complex.exp (Complex.I * (u : ℂ) * (s : ℂ)) *
          Complex.exp (-(1 / 2 : ℂ) * (s : ℂ) ^ 2)).re =
        ∫ s : ℝ, Real.cos (u * s) * Real.exp (-(s ^ 2) / 2) := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hint_c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    have he1 : Complex.exp (Complex.I * (u : ℂ) * (s : ℂ)) =
        Complex.exp (↑(u * s) * Complex.I) := by congr 1; push_cast; ring
    have he2 : Complex.exp (-(1 / 2 : ℂ) * (s : ℂ) ^ 2) =
        ((Real.exp (-(s ^ 2) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    dsimp only
    rw [RCLike.re_eq_complex_re, he1, he2, Complex.exp_mul_I, Complex.mul_re,
      Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero,
      add_zero, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hre_rhs :
      (((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-(u : ℂ) ^ 2 / (4 * (1 / 2 : ℂ)))).re =
        Real.sqrt (2 * Real.pi) * Real.exp (-(u ^ 2) / 2) := by
    have h1 : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
      have hp : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hp, hhalf, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        Real.sqrt_eq_rpow]
    have h2 : Complex.exp (-(u : ℂ) ^ 2 / (4 * (1 / 2 : ℂ))) =
        ((Real.exp (-(u ^ 2) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hfull : ∫ s : ℝ, Real.cos (u * s) * Real.exp (-(s ^ 2) / 2) =
      Real.sqrt (2 * Real.pi) * Real.exp (-(u ^ 2) / 2) := by
    rw [← hre_lhs, hfourier, hre_rhs]
  have heven : (∫ s : ℝ, Real.cos (u * s) * Real.exp (-(s ^ 2) / 2)) =
      2 * ∫ s in Ioi (0 : ℝ), Real.cos (u * s) * Real.exp (-(s ^ 2) / 2) := by
    have habs : (fun s : ℝ ↦ Real.cos (u * s) * Real.exp (-(s ^ 2) / 2)) =
        fun s : ℝ ↦ Real.cos (u * |s|) * Real.exp (-(|s| ^ 2) / 2) := by
      ext s
      rw [sq_abs]
      rcases le_or_gt 0 s with hs | hs
      · rw [abs_of_nonneg hs]
      · rw [abs_of_neg hs, mul_neg, Real.cos_neg]
    conv_lhs => rw [habs]
    rw [integral_comp_abs (f := fun s : ℝ ↦ Real.cos (u * s) * Real.exp (-(s ^ 2) / 2))]
  linarith

/-- Oscillatory Hubbard–Stratonovich formula for `k_{D^2}(t)` (`0 ≤ t`) of any symmetric finite
measure `μ`:
`k_{D^2}(t) = (2 / √(2π)) ∫_0^∞ (∫ cos(√(2t) s x) dμ(x))^2 e^{-s^2 / 2} ds`. -/
theorem measureHeatKernelDSq_eq_integral_cos_sq_of_symmetric (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsymm : μ.map Neg.neg = μ) {t : ℝ} (ht : 0 ≤ t) :
    measureHeatKernelDSq μ t =
      (2 / Real.sqrt (2 * Real.pi)) *
        ∫ s in Ioi (0 : ℝ),
          (∫ x, Real.cos (Real.sqrt (2 * t) * s * x) ∂μ) ^ 2 * Real.exp (-(s ^ 2) / 2) := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    Real.cos (Real.sqrt (2 * t) * q.2 * (q.1.1 - q.1.2)) * Real.exp (-(q.2 ^ 2) / 2)
  have hdom : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ Real.exp (-(1 / 2 : ℝ) * q.2 ^ 2))
      ((μ.prod μ).prod ν) :=
    (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by norm_num : (0 : ℝ) < 1 / 2)).comp_snd (μ.prod μ)
  have hint : Integrable F ((μ.prod μ).prod ν) := by
    refine hdom.mono' (by fun_prop : Continuous F).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp [F]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |Real.cos (Real.sqrt (2 * t) * q.2 * (q.1.1 - q.1.2))| * Real.exp (-(q.2 ^ 2) / 2)
        ≤ 1 * Real.exp (-(q.2 ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
      _ = Real.exp (-(1 / 2 : ℝ) * q.2 ^ 2) := by ring_nf
  have hswap := integral_integral_swap (μ := μ.prod μ) (ν := ν)
    (f := fun p s ↦ F (p, s)) hint
  have hlhs : ∫ p : ℝ × ℝ, (∫ s, F (p, s) ∂ν) ∂(μ.prod μ) =
      (Real.sqrt (2 * Real.pi) / 2) * measureHeatKernelDSq μ t := by
    rw [measureHeatKernelDSq_apply, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    let u : ℝ := Real.sqrt (2 * t) * (p.1 - p.2)
    have hcongr : (∫ s, F (p, s) ∂ν) =
        ∫ s in Ioi (0 : ℝ), Real.cos (u * s) * Real.exp (-(s ^ 2) / 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      dsimp [F, u]; ring_nf
    dsimp only
    rw [hcongr, integral_cos_mul_exp_neg_half_sq_Ioi u]
    congr 1
    have hu2 : -(u ^ 2) / 2 = -(t * (p.1 - p.2) ^ 2) := by
      dsimp [u]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hu2]
  have hsin_zero : ∀ ξ : ℝ, ∫ x, Real.sin (ξ * x) ∂μ = 0 := fun ξ ↦ by
    have heq : ∫ x, Real.sin (ξ * x) ∂μ = -(∫ x, Real.sin (ξ * x) ∂μ) := by
      conv_lhs => rw [← hsymm]
      have hm : AEStronglyMeasurable (fun x : ℝ ↦ Real.sin (ξ * x)) (μ.map Neg.neg) := by
        rw [hsymm]
        exact (by fun_prop : Continuous _).aestronglyMeasurable
      rw [integral_map measurable_neg.aemeasurable hm]
      simp_rw [mul_neg, Real.sin_neg, integral_neg]
    linarith
  have hrhs : ∫ s, (∫ p : ℝ × ℝ, F (p, s) ∂(μ.prod μ)) ∂ν =
      ∫ s in Ioi (0 : ℝ),
        (∫ x, Real.cos (Real.sqrt (2 * t) * s * x) ∂μ) ^ 2 * Real.exp (-(s ^ 2) / 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    let ξ : ℝ := Real.sqrt (2 * t) * s
    have hcos_sub : (fun p : ℝ × ℝ ↦ F (p, s)) = fun p : ℝ × ℝ ↦
        (Real.cos (ξ * p.1) * Real.cos (ξ * p.2) +
          Real.sin (ξ * p.1) * Real.sin (ξ * p.2)) * Real.exp (-(s ^ 2) / 2) := by
      ext p
      dsimp [F, ξ]
      rw [show Real.sqrt (2 * t) * s * (p.1 - p.2) =
          Real.sqrt (2 * t) * s * p.1 - Real.sqrt (2 * t) * s * p.2 by ring, Real.cos_sub]
    have hc_int : Integrable (fun p : ℝ × ℝ ↦ Real.cos (ξ * p.1) * Real.cos (ξ * p.2))
        (μ.prod μ) :=
      ((integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)))
    have hs_int : Integrable (fun p : ℝ × ℝ ↦ Real.sin (ξ * p.1) * Real.sin (ξ * p.2))
        (μ.prod μ) :=
      ((integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)))
    rw [hcos_sub, integral_mul_const, integral_add hc_int hs_int,
      integral_prod_mul (fun x ↦ Real.cos (ξ * x)) (fun y ↦ Real.cos (ξ * y)),
      integral_prod_mul (fun x ↦ Real.sin (ξ * x)) (fun y ↦ Real.sin (ξ * y)),
      hsin_zero ξ, mul_zero, add_zero, ← sq]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hlhs, hrhs] at hswap
  field_simp [hpi] at hswap ⊢
  linarith

end Papers.arxiv_2405_05056
