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

public import Papers.arxiv_2405_05056.GaussianHypergeometric
public import Papers.arxiv_2405_05056.HeatKernelTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.Semicircle.LocationScale
import Papers.arxiv_2405_05056.ChebyshevBesselIntegrals
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Gaussian Massless Model and `₂F₂` Spectral Estimators

This module formalizes the semicircle equilibrium law, the `I_1` Laplace transform, the `₂F₂`
closed form for `k_{D^2}(t)` at all `t : ℝ`, and the `₂F₂` spectral dimension `d_s(t)` and
spectral variance `v_s(t)` for the Gaussian massless fermionic `(0, 1)`-fuzzy Dirac ensemble in
Section 4.1 of Khalkhali, Pagliaroli, and Verhoeven, *Large N limit of fuzzy geometries coupled
to fermions* (`arXiv:2405.05056`), under standard Lean axioms.

## Main definitions and results

* `gaussianMasslessDensity`, `gaussianMasslessMeasure`,
  `gaussianMasslessMeasure_eq_semicircleReal`: equilibrium semicircle law bridged to
  `TauCeti.Probability.semicircleReal`.
* `gaussian_heatKernelH_general_eq_besselI`, `gaussian_heatKernelH_eq_besselI`,
  `measureHeatKernelH_gaussianMasslessMeasure`: `I_1` Laplace transform `k_H(t)`.
* `gaussian_heatKernelDSq_neg_general_eq_hypergeometric`,
  `gaussian_heatKernelDSq_neg_eq_hypergeometric`,
  `gaussian_heatKernelDSq_general_eq_hypergeometric`, `gaussian_heatKernelDSq_eq_hypergeometric`:
  exact `₂F₂(1/2, 3/2; 2, 3; -β_sum t / g_2)` closed form for `k_{D^2}(t)` at all `t : ℝ`.
* `gaussian_spectralDimension_general_eq_hypergeometric`,
  `gaussian_spectralDimension_eq_hypergeometric`,
  `gaussian_spectralVariance_general_eq_hypergeometric`,
  `gaussian_spectralVariance_eq_hypergeometric`: closed-form `₂F₂` formulas for `d_s(t)` and
  `v_s(t)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory Set
open scoped ENNReal NNReal

/-! ## Gaussian Massless Model and `₂F₂` Spectral Estimators -/

/-- Semicircle spectral density `ρ_H(x) = (8 g_2 / (π β_sum)) √(β_sum / (4 g_2) - x^2)` of the
Gaussian massless fermionic `(0, 1)`-fuzzy Dirac ensemble (`β_sum = β + β_2`). -/
def gaussianMasslessDensity (β_sum g2 x : ℝ) : ℝ :=
  (8 * g2 / (Real.pi * β_sum)) * Real.sqrt (β_sum / (4 * g2) - x ^ 2)

/-- Unapplied definitional equation for `gaussianMasslessDensity`. -/
theorem gaussianMasslessDensity_def :
    gaussianMasslessDensity = fun (β_sum g2 x : ℝ) ↦
      (8 * g2 / (Real.pi * β_sum)) * Real.sqrt (β_sum / (4 * g2) - x ^ 2) := by
  rfl

@[simp]
theorem gaussianMasslessDensity_apply (β_sum g2 x : ℝ) :
    gaussianMasslessDensity β_sum g2 x =
      (8 * g2 / (Real.pi * β_sum)) * Real.sqrt (β_sum / (4 * g2) - x ^ 2) := by
  rfl

/-- At `β + β_2 = 4` (e.g. `β = β_2 = 2`), `gaussianMasslessDensity 4 g2 x =
(2 g_2 / π) √(1 / g_2 - x^2)`. -/
theorem gaussianMasslessDensity_four (g2 x : ℝ) :
    gaussianMasslessDensity 4 g2 x = (2 * g2 / Real.pi) * Real.sqrt (1 / g2 - x ^ 2) := by
  rw [gaussianMasslessDensity_apply]
  congr 1
  · ring
  · congr 1; ring

theorem gaussianMasslessDensity_neg (β_sum g2 x : ℝ) :
    gaussianMasslessDensity β_sum g2 (-x) = gaussianMasslessDensity β_sum g2 x := by
  simp [gaussianMasslessDensity_apply]

theorem gaussianMasslessDensity_nonneg {β_sum g2 : ℝ} (hβ : 0 < β_sum) (hg2 : 0 < g2)
    (x : ℝ) : 0 ≤ gaussianMasslessDensity β_sum g2 x := by
  rw [gaussianMasslessDensity_apply]
  positivity

/-- Equilibrium spectral measure of `H` in the Gaussian massless model. -/
def gaussianMasslessMeasure (β_sum g2 : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianMasslessDensity β_sum g2 x))

/-- Unapplied definitional equation for `gaussianMasslessMeasure`. -/
theorem gaussianMasslessMeasure_def :
    gaussianMasslessMeasure = fun (β_sum g2 : ℝ) ↦
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianMasslessDensity β_sum g2 x)) := by
  rfl

@[simp]
theorem gaussianMasslessMeasure_apply (β_sum g2 : ℝ) :
    gaussianMasslessMeasure β_sum g2 =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianMasslessDensity β_sum g2 x)) := by
  rfl

/-- Bridge to canonical `TauCeti.Probability.semicircleReal` with mean `0` and variance
`β_sum / (16 g_2)`. -/
theorem gaussianMasslessMeasure_eq_semicircleReal {β_sum g2 : ℝ} (hβ : 0 < β_sum)
    (hg2 : 0 < g2) :
    gaussianMasslessMeasure β_sum g2 =
      TauCeti.Probability.semicircleReal 0 (⟨β_sum / (16 * g2), by positivity⟩ : ℝ≥0) := by
  let v : ℝ≥0 := ⟨β_sum / (16 * g2), by positivity⟩
  have hv : (0 : ℝ≥0) < v := by exact_mod_cast (by positivity : (0 : ℝ) < β_sum / (16 * g2))
  rw [gaussianMasslessMeasure_apply, TauCeti.Probability.semicircleReal_eq_withDensity 0 hv]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [gaussianMasslessDensity_apply]
  have hv_coe : (v : ℝ) = β_sum / (16 * g2) := rfl
  rw [hv_coe]
  have h1 : (2 * Real.pi * (β_sum / (16 * g2)))⁻¹ = 8 * g2 / (Real.pi * β_sum) := by
    field_simp [Real.pi_pos.ne', hβ.ne', hg2.ne']; ring
  have h2 : 4 * (β_sum / (16 * g2)) - (x - 0) ^ 2 = β_sum / (4 * g2) - x ^ 2 := by ring
  rw [h1, h2]

theorem isProbabilityMeasure_gaussianMasslessMeasure {β_sum g2 : ℝ} (hβ : 0 < β_sum)
    (hg2 : 0 < g2) : IsProbabilityMeasure (gaussianMasslessMeasure β_sum g2) := by
  rw [gaussianMasslessMeasure_eq_semicircleReal hβ hg2]
  exact TauCeti.Probability.isProbabilityMeasure_semicircleReal _ _

theorem isCompact_support_gaussianMasslessMeasure {β_sum g2 : ℝ} (hβ : 0 < β_sum)
    (hg2 : 0 < g2) : IsCompact (gaussianMasslessMeasure β_sum g2).support := by
  let v : ℝ≥0 := ⟨β_sum / (16 * g2), by positivity⟩
  have heq : gaussianMasslessMeasure β_sum g2 = TauCeti.Probability.semicircleReal 0 v :=
    gaussianMasslessMeasure_eq_semicircleReal hβ hg2
  rw [heq, TauCeti.Probability.support_semicircleReal]
  exact isCompact_Icc

theorem continuous_gaussianMasslessDensity (β_sum g2 : ℝ) :
    Continuous (gaussianMasslessDensity β_sum g2) := by
  simp only [gaussianMasslessDensity_def]
  fun_prop

theorem map_neg_gaussianMasslessMeasure (β_sum g2 : ℝ) :
    (gaussianMasslessMeasure β_sum g2).map Neg.neg = gaussianMasslessMeasure β_sum g2 := by
  rw [gaussianMasslessMeasure_apply]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ hs,
    withDensity_apply _ (measurable_neg hs), ← lintegral_indicator (measurable_neg hs),
    ← lintegral_indicator hs]
  have hmap : Measure.map Neg.neg (volume : Measure ℝ) = volume := Measure.map_neg_eq_self volume
  have hm : Measurable (s.indicator fun y : ℝ ↦
      ENNReal.ofReal (gaussianMasslessDensity β_sum g2 y)) :=
    ((continuous_gaussianMasslessDensity β_sum g2).measurable.ennreal_ofReal).indicator hs
  conv_rhs => rw [← hmap]
  rw [lintegral_map hm measurable_neg]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : -x ∈ s <;> simp [Set.indicator, hx]

private theorem integral_gaussianMasslessMeasure {β_sum g2 : ℝ} (hβ : 0 < β_sum)
    (hg2 : 0 < g2) (f : ℝ → ℝ) :
    (∫ x, f x ∂gaussianMasslessMeasure β_sum g2) =
      ∫ x, f x * gaussianMasslessDensity β_sum g2 x := by
  rw [gaussianMasslessMeasure_apply]
  have hm : Measurable fun x ↦ ENNReal.ofReal (gaussianMasslessDensity β_sum g2 x) :=
    (continuous_gaussianMasslessDensity β_sum g2).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (gaussianMasslessDensity_nonneg hβ hg2 x), mul_comm]

/-- Normalized heat kernel `k_H(t)` in the Gaussian massless model for general
`β_sum = β + β_2 > 0` and `g_2 > 0`: with `a = √(β_sum / (4 g_2))`,
`k_H(t) = (2 / (a t)) I_1(a t)`. -/
theorem gaussian_heatKernelH_general_eq_besselI {β_sum g2 t : ℝ} (hβ : 0 < β_sum)
    (hg2 : 0 < g2) (ht : t ≠ 0) :
    let a := Real.sqrt (β_sum / (4 * g2))
    (∫ x, Real.exp (-(x * t)) * gaussianMasslessDensity β_sum g2 x) =
      (2 / (a * t)) * Real.besselI 1 (a * t) := by
  intro a
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = β_sum / (4 * g2) := Real.sq_sqrt (by positivity)
  have hcongr : (fun x : ℝ ↦ Real.exp (-(x * t)) * gaussianMasslessDensity β_sum g2 x) =
      fun x : ℝ ↦ (8 * g2 / (Real.pi * β_sum)) *
        (Real.exp (-(x * t)) * Real.sqrt (a ^ 2 - x ^ 2)) := by
    ext x; rw [gaussianMasslessDensity_apply, ha2]; ring
  rw [hcongr, integral_const_mul, integral_exp_mul_sqrt_sub_sq ha0.le ht]
  have hcoeff : (8 * g2 / (Real.pi * β_sum)) * (Real.pi * a / t) = 2 / (a * t) := by
    have hβ_eq : β_sum = 4 * g2 * a ^ 2 := by rw [ha2]; field_simp [hg2.ne']
    rw [hβ_eq]
    field_simp [Real.pi_pos.ne', hg2.ne', ha0.ne', ht]
    ring
  rw [← mul_assoc, hcoeff]

/-- Normalized heat kernel `k_H(t)` in the Gaussian massless model specialized to `β + β_2 = 4`:
`∫ e^{-x t} ρ_H(x) dx = (2 √g_2 / t) I_1(t / √g_2)`. -/
theorem gaussian_heatKernelH_eq_besselI {g2 t : ℝ} (hg2 : 0 < g2) (ht : t ≠ 0) :
    (∫ x, Real.exp (-(x * t)) * gaussianMasslessDensity 4 g2 x) =
      (2 * Real.sqrt g2 / t) * Real.besselI 1 (t / Real.sqrt g2) := by
  rw [gaussian_heatKernelH_general_eq_besselI (by norm_num : (0 : ℝ) < 4) hg2 ht]
  have ha : Real.sqrt (4 / (4 * g2)) = (Real.sqrt g2)⁻¹ := by
    rw [show (4 : ℝ) / (4 * g2) = g2⁻¹ by field_simp [hg2.ne'], Real.sqrt_inv]
  have hsq : Real.sqrt g2 ≠ 0 := (Real.sqrt_pos.mpr hg2).ne'
  rw [ha]
  have h1 : (Real.sqrt g2)⁻¹ * t = t / Real.sqrt g2 := by ring
  have h2 : 2 / (t / Real.sqrt g2) = 2 * Real.sqrt g2 / t := by field_simp [hsq, ht]
  rw [h1, h2]

theorem measureHeatKernelH_gaussianMasslessMeasure {β_sum g2 t : ℝ} (hβ : 0 < β_sum)
    (hg2 : 0 < g2) (ht : t ≠ 0) :
    let a := Real.sqrt (β_sum / (4 * g2))
    measureHeatKernelH (gaussianMasslessMeasure β_sum g2) t =
      (2 / (a * t)) * Real.besselI 1 (a * t) := by
  intro a
  rw [measureHeatKernelH_apply, integral_gaussianMasslessMeasure hβ hg2]
  have hcomm : (fun x : ℝ ↦ Real.exp (-(t * x)) * gaussianMasslessDensity β_sum g2 x) =
      fun x : ℝ ↦ Real.exp (-(x * t)) * gaussianMasslessDensity β_sum g2 x := by
    ext x; ring_nf
  rw [hcomm]
  exact gaussian_heatKernelH_general_eq_besselI hβ hg2 ht

/-- Exact Gaussian massless `k_{D^2}(-t)` in terms of `I_1` and `₂F₂` for general
`β_sum = β + β_2 > 0`, `g_2 > 0`, and `0 ≤ t`:
`k_{D^2}(-t) = (2 / √(2π)) ∫_0^∞ ((2 / (a √(2t) s)) I_1(a √(2t) s))^2 e^{-s^2 / 2} ds =
₂F₂(1/2, 3/2; 2, 3; β_sum t / g_2)` where `a = √(β_sum / (4 g_2))`. -/
theorem gaussian_heatKernelDSq_neg_general_eq_hypergeometric {β_sum g2 t : ℝ} (hβ : 0 < β_sum)
    (hg2 : 0 < g2) (ht : 0 ≤ t) :
    let a := Real.sqrt (β_sum / (4 * g2))
    measureHeatKernelDSq (gaussianMasslessMeasure β_sum g2) (-t) =
        pFq_2F2 (1 / 2) (3 / 2) 2 3 (β_sum * t / g2) ∧
      (0 < t →
        measureHeatKernelDSq (gaussianMasslessMeasure β_sum g2) (-t) =
          (2 / Real.sqrt (2 * Real.pi)) *
            ∫ s in Ioi (0 : ℝ),
              ((2 / (a * (Real.sqrt (2 * t) * s))) *
                Real.besselI 1 (a * (Real.sqrt (2 * t) * s))) ^ 2 *
                Real.exp (-(s ^ 2) / 2)) := by
  intro a
  have : IsProbabilityMeasure (gaussianMasslessMeasure β_sum g2) :=
    isProbabilityMeasure_gaussianMasslessMeasure hβ hg2
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = β_sum / (4 * g2) := Real.sq_sqrt (by positivity)
  have hformula : 0 < t →
      measureHeatKernelDSq (gaussianMasslessMeasure β_sum g2) (-t) =
        (2 / Real.sqrt (2 * Real.pi)) *
          ∫ s in Ioi (0 : ℝ),
            ((2 / (a * (Real.sqrt (2 * t) * s))) *
              Real.besselI 1 (a * (Real.sqrt (2 * t) * s))) ^ 2 *
              Real.exp (-(s ^ 2) / 2) := fun ht_pos ↦ by
    rw [measureHeatKernelDSq_neg_eq_two_mul_integral_heatKernelH
      (gaussianMasslessMeasure β_sum g2)
      (isCompact_support_gaussianMasslessMeasure hβ hg2)
      (map_neg_gaussianMasslessMeasure β_sum g2) ht]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hst : Real.sqrt (2 * t) * s ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (Set.mem_Ioi.mp hs).ne'
    rw [measureHeatKernelH_gaussianMasslessMeasure hβ hg2 hst]
  refine ⟨?_, hformula⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [neg_zero, mul_zero, zero_div, measureHeatKernelDSq_zero, pFq_2F2_zero]
  · rw [hformula ht_pos]
    let c : ℕ → ℝ := fun n ↦
      ((2 * n + 2).factorial : ℝ) /
        ((n.factorial : ℝ) * (((n + 1).factorial : ℝ) ^ 2 * ((n + 2).factorial : ℝ)))
    let F : ℕ → ℝ → ℝ := fun n s ↦
      c n * (a * (Real.sqrt (2 * t) * s) / 2) ^ (2 * n) * Real.exp (-(s ^ 2) / 2)
    have hF_nonneg : ∀ n s, 0 ≤ F n s := fun n s ↦ by
      dsimp [F, c]
      have hpow : 0 ≤ (a * (Real.sqrt (2 * t) * s) / 2) ^ (2 * n) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
      positivity
    have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioi (0 : ℝ)) := fun n ↦ by
      have hfactor : F n = fun s : ℝ ↦
          (c n * (a ^ 2 * t / 2) ^ n) * (s ^ (2 * n) * Real.exp (-(1 / 2 : ℝ) * s ^ 2)) := by
        ext s
        dsimp [F]
        have hp : (a * (Real.sqrt (2 * t) * s) / 2) ^ (2 * n) =
            (a ^ 2 * t / 2) ^ n * s ^ (2 * n) := by
          rw [pow_mul, div_pow, mul_pow, mul_pow,
            Real.sq_sqrt (show (0 : ℝ) ≤ 2 * t by positivity)]
          have h1 : a ^ 2 * (2 * t * s ^ 2) / 2 ^ 2 = (a ^ 2 * t / 2) * s ^ 2 := by ring
          rw [h1, mul_pow, ← pow_mul]
        rw [hp]; ring_nf
      rw [hfactor]
      have hint_s : IntegrableOn (fun s : ℝ ↦ s ^ ((2 * n : ℕ) : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * s ^ 2)) (Ioi (0 : ℝ)) :=
        integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) (2 * n)])
      exact (hint_s.congr_fun (fun s _ ↦ by rw [Real.rpow_natCast])
        measurableSet_Ioi).const_mul _
    have hF_eval : ∀ n : ℕ,
        (2 / Real.sqrt (2 * Real.pi)) * (∫ s in Ioi (0 : ℝ), F n s) =
          (((ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (ascPochhammer ℝ n).eval (3 / 2 : ℝ)) *
            (β_sum * t / g2) ^ n) /
            ((n.factorial : ℝ) *
              ((ascPochhammer ℝ n).eval (2 : ℝ) *
                (ascPochhammer ℝ n).eval (3 : ℝ))) := fun n ↦ by
      have hfactor : (∫ s in Ioi (0 : ℝ), F n s) =
          (c n * (a ^ 2 * t / 2) ^ n) *
            ∫ s in Ioi (0 : ℝ), s ^ (2 * n) * Real.exp (-(s ^ 2) / 2) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        dsimp [F]
        have hp : (a * (Real.sqrt (2 * t) * s) / 2) ^ (2 * n) =
            (a ^ 2 * t / 2) ^ n * s ^ (2 * n) := by
          rw [pow_mul, div_pow, mul_pow, mul_pow,
            Real.sq_sqrt (show (0 : ℝ) ≤ 2 * t by positivity)]
          have h1 : a ^ 2 * (2 * t * s ^ 2) / 2 ^ 2 = (a ^ 2 * t / 2) * s ^ 2 := by ring
          rw [h1, mul_pow, ← pow_mul]
        rw [hp]; ring
      rw [hfactor, mul_left_comm (2 / Real.sqrt (2 * Real.pi)), gaussian_even_moment_Ioi n]
      have hbt : β_sum * t / g2 = 4 * (a ^ 2 * t) := by rw [ha2]; ring
      have hsplit_rhs :
          (((ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (ascPochhammer ℝ n).eval (3 / 2 : ℝ)) *
              (β_sum * t / g2) ^ n) /
            ((n.factorial : ℝ) *
              ((ascPochhammer ℝ n).eval (2 : ℝ) * (ascPochhammer ℝ n).eval (3 : ℝ))) =
          ((((ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (ascPochhammer ℝ n).eval (3 / 2 : ℝ)) *
              (4 : ℝ) ^ n) /
            ((n.factorial : ℝ) *
              ((ascPochhammer ℝ n).eval (2 : ℝ) * (ascPochhammer ℝ n).eval (3 : ℝ)))) *
            (a ^ 2 * t) ^ n := by
        rw [hbt, mul_pow]; ring
      rw [hsplit_rhs, pFq_2F2_half_three_half_coeff n]
      dsimp [c]
      have hdiv : (a ^ 2 * t / 2) ^ n = (a ^ 2 * t) ^ n / (2 : ℝ) ^ n := div_pow _ _ _
      have h2n : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
        rw [← pow_add, two_mul]
      rw [hdiv, h2n]
      ring
    have hsum_int : Summable fun n : ℕ ↦ ∫ s in Ioi (0 : ℝ), ‖F n s‖ := by
      have hpi_pos : 0 < 2 / Real.sqrt (2 * Real.pi) := by positivity
      have h2f2 := summable_pFq_2F2_coeff (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 3) (1 / 2 : ℝ) (3 / 2 : ℝ) (β_sum * t / g2)
      refine (h2f2.mul_left (2 / Real.sqrt (2 * Real.pi))⁻¹).congr fun n ↦ ?_
      have hnorm : (∫ s in Ioi (0 : ℝ), ‖F n s‖) = ∫ s in Ioi (0 : ℝ), F n s :=
        setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ Real.norm_of_nonneg (hF_nonneg n s)
      rw [hnorm]
      have hpos_num : 0 ≤ (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
          (ascPochhammer ℝ n).eval (3 / 2 : ℝ) :=
        mul_nonneg (eval_ascPochhammer_pos (by norm_num) n).le
          (eval_ascPochhammer_pos (by norm_num) n).le
      rw [abs_of_nonneg hpos_num, ← hF_eval n, inv_mul_cancel_left₀ hpi_pos.ne']
    have htsum_eq := integral_tsum_of_summable_integral_norm
      (μ := volume.restrict (Ioi (0 : ℝ))) hF_int hsum_int
    have hcongr_tsum :
        (∫ s in Ioi (0 : ℝ),
            ((2 / (a * (Real.sqrt (2 * t) * s))) *
              Real.besselI 1 (a * (Real.sqrt (2 * t) * s))) ^ 2 *
              Real.exp (-(s ^ 2) / 2)) =
          ∫ s in Ioi (0 : ℝ), ∑' n : ℕ, F n s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hu : a * (Real.sqrt (2 * t) * s) ≠ 0 :=
        mul_ne_zero ha0.ne' (mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
          (Set.mem_Ioi.mp hs).ne')
      have hsum_s :=
        (hasSum_two_div_mul_besselI_one_sq (a * (Real.sqrt (2 * t) * s)) hu).mul_right
          (Real.exp (-(s ^ 2) / 2))
      exact hsum_s.tsum_eq.symm
    rw [hcongr_tsum, ← htsum_eq, ← tsum_mul_left, pFq_2F2_eq_tsum]
    exact tsum_congr hF_eval

/-- Specialized Gaussian massless `k_{D^2}(-t)` at `β + β_2 = 4` (`g_2 > 0`, `0 ≤ t`):
`k_{D^2}(-t) = (2 / √(2π)) ∫_0^∞ ((2 √g_2 / (√(2t) s)) I_1(√(2t) s / √g_2))^2 e^{-s^2 / 2} ds =
₂F₂(1/2, 3/2; 2, 3; 4 t / g_2)`. -/
theorem gaussian_heatKernelDSq_neg_eq_hypergeometric {g2 t : ℝ} (hg2 : 0 < g2) (ht : 0 ≤ t) :
    measureHeatKernelDSq (gaussianMasslessMeasure 4 g2) (-t) =
        pFq_2F2 (1 / 2) (3 / 2) 2 3 (4 * t / g2) ∧
      (0 < t →
        measureHeatKernelDSq (gaussianMasslessMeasure 4 g2) (-t) =
          (2 / Real.sqrt (2 * Real.pi)) *
            ∫ s in Ioi (0 : ℝ),
              ((2 * Real.sqrt g2 / (Real.sqrt (2 * t) * s)) *
                Real.besselI 1 (Real.sqrt (2 * t) * s / Real.sqrt g2)) ^ 2 *
                Real.exp (-(s ^ 2) / 2)) := by
  obtain ⟨h1, h2⟩ := gaussian_heatKernelDSq_neg_general_eq_hypergeometric
    (by norm_num : (0 : ℝ) < 4) hg2 ht
  refine ⟨h1, fun ht_pos ↦ ?_⟩
  rw [h2 ht_pos]
  have ha : Real.sqrt (4 / (4 * g2)) = (Real.sqrt g2)⁻¹ := by
    rw [show (4 : ℝ) / (4 * g2) = g2⁻¹ by field_simp [hg2.ne'], Real.sqrt_inv]
  have hsq : Real.sqrt g2 ≠ 0 := (Real.sqrt_pos.mpr hg2).ne'
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hst : Real.sqrt (2 * t) * s ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (Set.mem_Ioi.mp hs).ne'
  rw [ha]
  have hu :
      (Real.sqrt g2)⁻¹ * (Real.sqrt (2 * t) * s) = Real.sqrt (2 * t) * s / Real.sqrt g2 := by
    ring
  have hcoeff : 2 / ((Real.sqrt g2)⁻¹ * (Real.sqrt (2 * t) * s)) =
      2 * Real.sqrt g2 / (Real.sqrt (2 * t) * s) := by
    field_simp [hsq, hst]
  rw [hcoeff, hu]

/-- Sharpness remark on the omitted factor `2` inside the square of the middle display in the
Gaussian section: omitting the factor `2` inside `((√g_2 / (√(2t) s)) I_1(...))^2` produces
`(1 / 4) * ₂F₂(1/2, 3/2; 2, 3; 4 t / g_2)` rather than `1 * ₂F₂(...)`. -/
theorem gaussian_heatKernelDSq_neg_omitted_factor_two {g2 t : ℝ} (hg2 : 0 < g2) (ht : 0 < t) :
    (2 / Real.sqrt (2 * Real.pi)) *
        (∫ s in Ioi (0 : ℝ),
          ((Real.sqrt g2 / (Real.sqrt (2 * t) * s)) *
            Real.besselI 1 (Real.sqrt (2 * t) * s / Real.sqrt g2)) ^ 2 *
            Real.exp (-(s ^ 2) / 2)) =
      (1 / 4 : ℝ) * pFq_2F2 (1 / 2) (3 / 2) 2 3 (4 * t / g2) := by
  obtain ⟨h1, h2⟩ := gaussian_heatKernelDSq_neg_eq_hypergeometric hg2 ht.le
  have hfull := (h2 ht).symm.trans h1
  have hscale :
      (∫ s in Ioi (0 : ℝ),
          ((2 * Real.sqrt g2 / (Real.sqrt (2 * t) * s)) *
            Real.besselI 1 (Real.sqrt (2 * t) * s / Real.sqrt g2)) ^ 2 *
            Real.exp (-(s ^ 2) / 2)) =
        4 * ∫ s in Ioi (0 : ℝ),
          ((Real.sqrt g2 / (Real.sqrt (2 * t) * s)) *
            Real.besselI 1 (Real.sqrt (2 * t) * s / Real.sqrt g2)) ^ 2 *
            Real.exp (-(s ^ 2) / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    ring
  rw [hscale] at hfull
  linarith

/-- Exact Gaussian massless `k_{D^2}(t)` for ALL real `t : ℝ` (`β_sum = β + β_2 > 0`, `g_2 > 0`):
`k_{D^2}(t) = ₂F₂(1/2, 3/2; 2, 3; -β_sum t / g_2)`. -/
theorem gaussian_heatKernelDSq_general_eq_hypergeometric {β_sum g2 : ℝ} (hβ : 0 < β_sum)
    (hg2 : 0 < g2) (t : ℝ) :
    measureHeatKernelDSq (gaussianMasslessMeasure β_sum g2) t =
      pFq_2F2 (1 / 2) (3 / 2) 2 3 (-(β_sum * t / g2)) := by
  rcases le_or_gt t 0 with ht | ht_pos
  · have h :=
      (gaussian_heatKernelDSq_neg_general_eq_hypergeometric hβ hg2 (neg_nonneg.mpr ht)).1
    simpa [neg_neg, mul_neg, neg_div] using h
  · let a : ℝ := Real.sqrt (β_sum / (4 * g2))
    have ha0 : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have ha2 : a ^ 2 = β_sum / (4 * g2) := Real.sq_sqrt (by positivity)
    have : IsProbabilityMeasure (gaussianMasslessMeasure β_sum g2) :=
      isProbabilityMeasure_gaussianMasslessMeasure hβ hg2
    rw [measureHeatKernelDSq_eq_integral_cos_sq_of_symmetric
      (gaussianMasslessMeasure β_sum g2) (map_neg_gaussianMasslessMeasure β_sum g2) ht_pos.le]
    have hcos_eq : ∀ s : ℝ, 0 < s →
        (∫ x, Real.cos (Real.sqrt (2 * t) * s * x) ∂gaussianMasslessMeasure β_sum g2) =
          (2 / (a * (Real.sqrt (2 * t) * s))) *
            Real.besselJ 1 (a * (Real.sqrt (2 * t) * s)) := fun s hs ↦ by
      rw [integral_gaussianMasslessMeasure hβ hg2]
      have hcongr : (fun x : ℝ ↦ Real.cos (Real.sqrt (2 * t) * s * x) *
            gaussianMasslessDensity β_sum g2 x) =
          fun x : ℝ ↦ (8 * g2 / (Real.pi * β_sum)) *
            (Real.cos ((Real.sqrt (2 * t) * s) * x) * Real.sqrt (a ^ 2 - x ^ 2)) := by
        ext x; rw [gaussianMasslessDensity_apply, ha2]; ring
      have hξ : Real.sqrt (2 * t) * s ≠ 0 :=
        mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hs.ne'
      rw [hcongr, integral_const_mul, integral_cos_mul_sqrt_sub_sq ha0.le hξ, ← mul_assoc]
      have hcoeff : (8 * g2 / (Real.pi * β_sum)) * (Real.pi * a / (Real.sqrt (2 * t) * s)) =
          2 / (a * (Real.sqrt (2 * t) * s)) := by
        have hβ_eq : β_sum = 4 * g2 * a ^ 2 := by rw [ha2]; field_simp [hg2.ne']
        rw [hβ_eq]
        field_simp [Real.pi_pos.ne', hg2.ne', ha0.ne', hξ]
        ring
      rw [hcoeff]
    let c : ℕ → ℝ := fun n ↦
      ((2 * n + 2).factorial : ℝ) /
        ((n.factorial : ℝ) * (((n + 1).factorial : ℝ) ^ 2 * ((n + 2).factorial : ℝ)))
    let F : ℕ → ℝ → ℝ := fun n s ↦
      (-1 : ℝ) ^ n * c n * (a * (Real.sqrt (2 * t) * s) / 2) ^ (2 * n) *
        Real.exp (-(s ^ 2) / 2)
    have hF_abs : ∀ n s, ‖F n s‖ =
        c n * (a * (Real.sqrt (2 * t) * s) / 2) ^ (2 * n) *
          Real.exp (-(s ^ 2) / 2) := fun n s ↦ by
      dsimp [F]
      have hpow : 0 ≤ (a * (Real.sqrt (2 * t) * s) / 2) ^ (2 * n) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
      have hc0 : 0 ≤ c n := by dsimp [c]; positivity
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg hc0, abs_of_nonneg hpow, abs_of_pos (Real.exp_pos _)]
    have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioi (0 : ℝ)) := fun n ↦ by
      have hfactor : F n = fun s : ℝ ↦
          ((-1 : ℝ) ^ n * c n * (a ^ 2 * t / 2) ^ n) *
            (s ^ (2 * n) * Real.exp (-(1 / 2 : ℝ) * s ^ 2)) := by
        ext s
        dsimp [F]
        have hp : (a * (Real.sqrt (2 * t) * s) / 2) ^ (2 * n) =
            (a ^ 2 * t / 2) ^ n * s ^ (2 * n) := by
          rw [pow_mul, div_pow, mul_pow, mul_pow,
            Real.sq_sqrt (show (0 : ℝ) ≤ 2 * t by positivity)]
          have h1 : a ^ 2 * (2 * t * s ^ 2) / 2 ^ 2 = (a ^ 2 * t / 2) * s ^ 2 := by ring
          rw [h1, mul_pow, ← pow_mul]
        rw [hp]; ring_nf
      rw [hfactor]
      have hint_s : IntegrableOn (fun s : ℝ ↦ s ^ ((2 * n : ℕ) : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * s ^ 2)) (Ioi (0 : ℝ)) :=
        integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) (2 * n)])
      exact (hint_s.congr_fun (fun s _ ↦ by rw [Real.rpow_natCast])
        measurableSet_Ioi).const_mul _
    have hF_eval : ∀ n : ℕ,
        (2 / Real.sqrt (2 * Real.pi)) * (∫ s in Ioi (0 : ℝ), F n s) =
          (((ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (ascPochhammer ℝ n).eval (3 / 2 : ℝ)) *
            (-(β_sum * t / g2)) ^ n) /
            ((n.factorial : ℝ) *
              ((ascPochhammer ℝ n).eval (2 : ℝ) *
                (ascPochhammer ℝ n).eval (3 : ℝ))) := fun n ↦ by
      have hfactor : (∫ s in Ioi (0 : ℝ), F n s) =
          ((-1 : ℝ) ^ n * c n * (a ^ 2 * t / 2) ^ n) *
            ∫ s in Ioi (0 : ℝ), s ^ (2 * n) * Real.exp (-(s ^ 2) / 2) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        dsimp [F]
        have hp : (a * (Real.sqrt (2 * t) * s) / 2) ^ (2 * n) =
            (a ^ 2 * t / 2) ^ n * s ^ (2 * n) := by
          rw [pow_mul, div_pow, mul_pow, mul_pow,
            Real.sq_sqrt (show (0 : ℝ) ≤ 2 * t by positivity)]
          have h1 : a ^ 2 * (2 * t * s ^ 2) / 2 ^ 2 = (a ^ 2 * t / 2) * s ^ 2 := by ring
          rw [h1, mul_pow, ← pow_mul]
        rw [hp]; ring
      rw [hfactor, mul_left_comm (2 / Real.sqrt (2 * Real.pi)), gaussian_even_moment_Ioi n]
      have hbt : -(β_sum * t / g2) = (-1 : ℝ) * (4 * (a ^ 2 * t)) := by rw [ha2]; ring
      have hsplit_rhs :
          (((ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (ascPochhammer ℝ n).eval (3 / 2 : ℝ)) *
              (-(β_sum * t / g2)) ^ n) /
            ((n.factorial : ℝ) *
              ((ascPochhammer ℝ n).eval (2 : ℝ) * (ascPochhammer ℝ n).eval (3 : ℝ))) =
          ((((ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (ascPochhammer ℝ n).eval (3 / 2 : ℝ)) *
              (4 : ℝ) ^ n) /
            ((n.factorial : ℝ) *
              ((ascPochhammer ℝ n).eval (2 : ℝ) * (ascPochhammer ℝ n).eval (3 : ℝ)))) *
            ((-1 : ℝ) ^ n * (a ^ 2 * t) ^ n) := by
        rw [hbt, mul_pow, mul_pow]; ring
      rw [hsplit_rhs, pFq_2F2_half_three_half_coeff n]
      dsimp [c]
      have hdiv : (a ^ 2 * t / 2) ^ n = (a ^ 2 * t) ^ n / (2 : ℝ) ^ n := div_pow _ _ _
      have h2n : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← pow_add, two_mul]
      rw [hdiv, h2n]
      ring
    have hsum_int : Summable fun n : ℕ ↦ ∫ s in Ioi (0 : ℝ), ‖F n s‖ := by
      have hpi_pos : 0 < 2 / Real.sqrt (2 * Real.pi) := by positivity
      have h2f2 := summable_pFq_2F2_coeff (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 3) (1 / 2 : ℝ) (3 / 2 : ℝ) (β_sum * t / g2)
      refine (h2f2.mul_left (2 / Real.sqrt (2 * Real.pi))⁻¹).congr fun n ↦ ?_
      have hfactor : (∫ s in Ioi (0 : ℝ), ‖F n s‖) =
          (c n * (a ^ 2 * t / 2) ^ n) *
            ∫ s in Ioi (0 : ℝ), s ^ (2 * n) * Real.exp (-(s ^ 2) / 2) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        rw [hF_abs n s]
        have hp : (a * (Real.sqrt (2 * t) * s) / 2) ^ (2 * n) =
            (a ^ 2 * t / 2) ^ n * s ^ (2 * n) := by
          rw [pow_mul, div_pow, mul_pow, mul_pow,
            Real.sq_sqrt (show (0 : ℝ) ≤ 2 * t by positivity)]
          have h1 : a ^ 2 * (2 * t * s ^ 2) / 2 ^ 2 = (a ^ 2 * t / 2) * s ^ 2 := by ring
          rw [h1, mul_pow, ← pow_mul]
        rw [hp]; ring
      have hpos_num : 0 ≤ (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
          (ascPochhammer ℝ n).eval (3 / 2 : ℝ) :=
        mul_nonneg (eval_ascPochhammer_pos (by norm_num) n).le
          (eval_ascPochhammer_pos (by norm_num) n).le
      rw [abs_of_nonneg hpos_num, hfactor]
      have hbt : β_sum * t / g2 = 4 * (a ^ 2 * t) := by rw [ha2]; ring
      have hdiv : (a ^ 2 * t / 2) ^ n = (a ^ 2 * t) ^ n / (2 : ℝ) ^ n := div_pow _ _ _
      have h2n : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← pow_add, two_mul]
      have heval : (2 / Real.sqrt (2 * Real.pi)) *
          ((c n * (a ^ 2 * t / 2) ^ n) *
            ∫ s in Ioi (0 : ℝ), s ^ (2 * n) * Real.exp (-(s ^ 2) / 2)) =
          ((ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (ascPochhammer ℝ n).eval (3 / 2 : ℝ)) *
            (β_sum * t / g2) ^ n /
            ((n.factorial : ℝ) *
              ((ascPochhammer ℝ n).eval (2 : ℝ) * (ascPochhammer ℝ n).eval (3 : ℝ))) := by
        rw [mul_left_comm (2 / Real.sqrt (2 * Real.pi)), gaussian_even_moment_Ioi n]
        conv_rhs =>
          rw [hbt, mul_pow, ← mul_assoc, mul_div_right_comm, pFq_2F2_half_three_half_coeff n]
        dsimp [c]; rw [hdiv, h2n]; ring
      rw [← heval, inv_mul_cancel_left₀ hpi_pos.ne']
    have htsum_eq := integral_tsum_of_summable_integral_norm
      (μ := volume.restrict (Ioi (0 : ℝ))) hF_int hsum_int
    have hcongr_tsum :
        (∫ s in Ioi (0 : ℝ),
            (∫ x, Real.cos (Real.sqrt (2 * t) * s * x) ∂gaussianMasslessMeasure β_sum g2) ^ 2 *
              Real.exp (-(s ^ 2) / 2)) =
          ∫ s in Ioi (0 : ℝ), ∑' n : ℕ, F n s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [hcos_eq s (Set.mem_Ioi.mp hs)]
      have hu : a * (Real.sqrt (2 * t) * s) ≠ 0 :=
        mul_ne_zero ha0.ne' (mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
          (Set.mem_Ioi.mp hs).ne')
      have hsum_s :=
        (hasSum_two_div_mul_besselJ_one_sq (a * (Real.sqrt (2 * t) * s)) hu).mul_right
          (Real.exp (-(s ^ 2) / 2))
      exact hsum_s.tsum_eq.symm
    rw [hcongr_tsum, ← htsum_eq, ← tsum_mul_left, pFq_2F2_eq_tsum]
    exact tsum_congr hF_eval

/-- Specialized Gaussian massless `k_{D^2}(t)` at `β + β_2 = 4` for all `t : ℝ`:
`k_{D^2}(t) = ₂F₂(1/2, 3/2; 2, 3; -4 t / g_2)`. -/
theorem gaussian_heatKernelDSq_eq_hypergeometric {g2 : ℝ} (hg2 : 0 < g2) (t : ℝ) :
    measureHeatKernelDSq (gaussianMasslessMeasure 4 g2) t =
      pFq_2F2 (1 / 2) (3 / 2) 2 3 (-(4 * t / g2)) :=
  gaussian_heatKernelDSq_general_eq_hypergeometric (by norm_num : (0 : ℝ) < 4) hg2 t

theorem measureHeatKernelDSq_gaussianMasslessMeasure_pos {β_sum g2 : ℝ} (hβ : 0 < β_sum)
    (hg2 : 0 < g2) (t : ℝ) :
    0 < measureHeatKernelDSq (gaussianMasslessMeasure β_sum g2) t := by
  let μ := gaussianMasslessMeasure β_sum g2
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gaussianMasslessMeasure hβ hg2
  have hcomp := isCompact_support_gaussianMasslessMeasure hβ hg2
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
  let B : ℝ := max R 0
  have hB : μ.support ⊆ Icc (-B) B := fun x hx ↦ by
    have hb := hR hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hb
    exact ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
  have hae_μ : ∀ᵐ x ∂μ, x ∈ Icc (-B) B :=
    ae_iff.mpr (measure_mono_null (compl_subset_compl.mpr hB) Measure.measure_compl_support)
  have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), (p.1 - p.2) ^ 2 ≤ (2 * B) ^ 2 := by
    refine Measure.ae_prod_iff_ae_ae
      (measurableSet_le (by fun_prop) measurable_const) |>.mpr ?_
    filter_upwards [hae_μ] with x hx
    filter_upwards [hae_μ] with y hy
    have habs : |x - y| ≤ 2 * B :=
      abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  let M : ℝ := Real.exp (|t| * (2 * B) ^ 2)
  have hint : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(t * (p.1 - p.2) ^ 2))) (μ.prod μ) := by
    refine (integrable_const M).mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [hae_prod] with p hp
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    calc -(t * (p.1 - p.2) ^ 2) ≤ |t| * (p.1 - p.2) ^ 2 := by
          have : -t ≤ |t| := neg_le_abs t
          nlinarith [sq_nonneg (p.1 - p.2)]
      _ ≤ |t| * (2 * B) ^ 2 := mul_le_mul_of_nonneg_left hp (abs_nonneg t)
  rw [measureHeatKernelDSq_apply,
    integral_pos_iff_support_of_nonneg (fun p ↦ (Real.exp_pos _).le) hint]
  have hsupp : Function.support (fun p : ℝ × ℝ ↦ Real.exp (-(t * (p.1 - p.2) ^ 2))) = univ := by
    ext p; simp [(Real.exp_pos _).ne']
  rw [hsupp, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, mul_one]
  exact zero_lt_one

/-- Spectral dimension `d_s(t)` of the Gaussian massless ensemble for general
`β_sum = β + β_2 > 0` and `g_2 > 0`:
`d_s(t) = (β_sum t / (4 g_2)) * ₂F₂(3/2, 5/2; 3, 4; -β_sum t / g_2) /
₂F₂(1/2, 3/2; 2, 3; -β_sum t / g_2)`. -/
theorem gaussian_spectralDimension_general_eq_hypergeometric {β_sum g2 : ℝ} (hβ : 0 < β_sum)
    (hg2 : 0 < g2) (t : ℝ) :
    heatKernelSpectralDimension (gaussianMasslessMeasure β_sum g2) t =
      (β_sum * t / (4 * g2)) *
        (pFq_2F2 (3 / 2) (5 / 2) 3 4 (-(β_sum * t / g2)) /
          pFq_2F2 (1 / 2) (3 / 2) 2 3 (-(β_sum * t / g2))) := by
  let c : ℝ := -(β_sum / g2)
  have hk_pt : ∀ s : ℝ, measureHeatKernelDSq (gaussianMasslessMeasure β_sum g2) s =
      pFq_2F2 (1 / 2) (3 / 2) 2 3 (c * s) := fun s ↦ by
    rw [gaussian_heatKernelDSq_general_eq_hypergeometric hβ hg2 s]
    congr 1; dsimp [c]; ring
  have hk_pos : 0 < pFq_2F2 (1 / 2) (3 / 2) 2 3 (c * t) := by
    have hp := measureHeatKernelDSq_gaussianMasslessMeasure_pos hβ hg2 t
    rwa [hk_pt t] at hp
  have hd_lin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have hd_F : HasDerivAt (fun s : ℝ ↦ pFq_2F2 (1 / 2) (3 / 2) 2 3 (c * s))
      (((1 / 2 : ℝ) * (3 / 2 : ℝ) / ((2 : ℝ) * 3)) *
        pFq_2F2 (1 / 2 + 1) (3 / 2 + 1) (2 + 1) (3 + 1) (c * t) * c) t :=
    (hasDerivAt_pFq_2F2 (1 / 2) (3 / 2) (by norm_num) (by norm_num) (c * t)).comp t hd_lin
  have hd_log := hd_F.log hk_pos.ne'
  rw [heatKernelSpectralDimension_apply]
  simp_rw [hk_pt]
  rw [hd_log.deriv]
  have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  have h52 : (3 / 2 : ℝ) + 1 = 5 / 2 := by norm_num
  have h3 : (2 : ℝ) + 1 = 3 := by norm_num
  have h4 : (3 : ℝ) + 1 = 4 := by norm_num
  have hct : c * t = -(β_sum * t / g2) := by dsimp [c]; ring
  rw [h32, h52, h3, h4, hct]
  dsimp [c]
  ring

/-- Spectral dimension `d_s(t)` of the Gaussian massless ensemble at `β + β_2 = 4`:
`d_s(t) = (t / g_2) * ₂F₂(3/2, 5/2; 3, 4; -4 t / g_2) / ₂F₂(1/2, 3/2; 2, 3; -4 t / g_2)`. -/
theorem gaussian_spectralDimension_eq_hypergeometric {g2 : ℝ} (hg2 : 0 < g2) (t : ℝ) :
    heatKernelSpectralDimension (gaussianMasslessMeasure 4 g2) t =
      (t / g2) *
        (pFq_2F2 (3 / 2) (5 / 2) 3 4 (-(4 * t / g2)) /
          pFq_2F2 (1 / 2) (3 / 2) 2 3 (-(4 * t / g2))) := by
  rw [gaussian_spectralDimension_general_eq_hypergeometric (by norm_num : (0 : ℝ) < 4) hg2 t]
  have hcoeff : 4 * t / (4 * g2) = t / g2 := by field_simp [hg2.ne']
  rw [hcoeff]

/-- Spectral variance `v_s(t)` of the Gaussian massless ensemble for general
`β_sum = β + β_2 > 0` and `g_2 > 0`:
`v_s(t) = (β_sum^2 t^2 / (64 g_2^2)) * (5 ₂F₂(1/2, 3/2; 2, 3; z) ₂F₂(5/2, 7/2; 4, 5; z) -
2 ₂F₂(3/2, 5/2; 3, 4; z)^2) / ₂F₂(1/2, 3/2; 2, 3; z)^2` at `z = -β_sum t / g_2`. -/
theorem gaussian_spectralVariance_general_eq_hypergeometric {β_sum g2 : ℝ} (hβ : 0 < β_sum)
    (hg2 : 0 < g2) (t : ℝ) :
    let z := -(β_sum * t / g2)
    heatKernelSpectralVariance (gaussianMasslessMeasure β_sum g2) t =
      (β_sum ^ 2 * t ^ 2 / (64 * g2 ^ 2)) *
        ((5 * pFq_2F2 (1 / 2) (3 / 2) 2 3 z * pFq_2F2 (5 / 2) (7 / 2) 4 5 z -
            2 * pFq_2F2 (3 / 2) (5 / 2) 3 4 z ^ 2) /
          pFq_2F2 (1 / 2) (3 / 2) 2 3 z ^ 2) := by
  intro z
  let c : ℝ := -(β_sum / g2)
  have hk_pt : ∀ s : ℝ, measureHeatKernelDSq (gaussianMasslessMeasure β_sum g2) s =
      pFq_2F2 (1 / 2) (3 / 2) 2 3 (c * s) := fun s ↦ by
    rw [gaussian_heatKernelDSq_general_eq_hypergeometric hβ hg2 s]
    congr 1; dsimp [c]; ring
  have hk_pos : ∀ s : ℝ, 0 < pFq_2F2 (1 / 2) (3 / 2) 2 3 (c * s) := fun s ↦ by
    have hp := measureHeatKernelDSq_gaussianMasslessMeasure_pos hβ hg2 s
    rwa [hk_pt s] at hp
  have hderiv1 : deriv (fun s : ℝ ↦
        Real.log (measureHeatKernelDSq (gaussianMasslessMeasure β_sum g2) s)) =
      fun s : ℝ ↦ (c / 8) *
        (pFq_2F2 (3 / 2) (5 / 2) 3 4 (c * s) / pFq_2F2 (1 / 2) (3 / 2) 2 3 (c * s)) := by
    ext s
    have hd_lin : HasDerivAt (fun w : ℝ ↦ c * w) c s := by
      simpa using (hasDerivAt_id s).const_mul c
    have hd_F : HasDerivAt (fun w : ℝ ↦ pFq_2F2 (1 / 2) (3 / 2) 2 3 (c * w))
        (((1 / 2 : ℝ) * (3 / 2 : ℝ) / ((2 : ℝ) * 3)) *
          pFq_2F2 (1 / 2 + 1) (3 / 2 + 1) (2 + 1) (3 + 1) (c * s) * c) s :=
      (hasDerivAt_pFq_2F2 (1 / 2) (3 / 2) (b₁ := 2) (b₂ := 3)
        (by norm_num) (by norm_num) (c * s)).comp s hd_lin
    simp_rw [hk_pt]
    rw [(hd_F.log (hk_pos s).ne').deriv]
    norm_num; ring
  have hd_lin : HasDerivAt (fun w : ℝ ↦ c * w) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have hd_F0 : HasDerivAt (fun w : ℝ ↦ pFq_2F2 (1 / 2) (3 / 2) 2 3 (c * w))
      ((c / 8) * pFq_2F2 (3 / 2) (5 / 2) 3 4 (c * t)) t := by
    have h := (hasDerivAt_pFq_2F2 (1 / 2) (3 / 2) (b₁ := 2) (b₂ := 3)
      (by norm_num) (by norm_num) (c * t)).comp t hd_lin
    refine h.congr_deriv ?_
    norm_num; ring
  have hd_F1 : HasDerivAt (fun w : ℝ ↦ pFq_2F2 (3 / 2) (5 / 2) 3 4 (c * w))
      (((5 : ℝ) * c / 16) * pFq_2F2 (5 / 2) (7 / 2) 4 5 (c * t)) t := by
    have h := (hasDerivAt_pFq_2F2 (3 / 2) (5 / 2) (b₁ := 3) (b₂ := 4)
      (by norm_num) (by norm_num) (c * t)).comp t hd_lin
    refine h.congr_deriv ?_
    norm_num; ring
  have hd_quot : HasDerivAt (fun s : ℝ ↦ (c / 8) *
      (pFq_2F2 (3 / 2) (5 / 2) 3 4 (c * s) / pFq_2F2 (1 / 2) (3 / 2) 2 3 (c * s)))
      ((c / 8) *
        ((((5 : ℝ) * c / 16) * pFq_2F2 (5 / 2) (7 / 2) 4 5 (c * t) *
            pFq_2F2 (1 / 2) (3 / 2) 2 3 (c * t) -
          pFq_2F2 (3 / 2) (5 / 2) 3 4 (c * t) *
            ((c / 8) * pFq_2F2 (3 / 2) (5 / 2) 3 4 (c * t))) /
          pFq_2F2 (1 / 2) (3 / 2) 2 3 (c * t) ^ 2)) t :=
    (hd_F1.div hd_F0 (hk_pos t).ne').const_mul (c / 8)
  rw [heatKernelSpectralVariance_apply, hderiv1, hd_quot.deriv]
  have hct : c * t = z := by dsimp [c, z]; ring
  rw [hct]
  dsimp [c]
  ring

/-- Spectral variance `v_s(t)` of the Gaussian massless ensemble at `β + β_2 = 4`:
`v_s(t) = (t^2 / (4 g_2^2)) * (5 ₂F₂(1/2, 3/2; 2, 3; -4t/g_2) ₂F₂(5/2, 7/2; 4, 5; -4t/g_2) -
2 ₂F₂(3/2, 5/2; 3, 4; -4t/g_2)^2) / ₂F₂(1/2, 3/2; 2, 3; -4t/g_2)^2`. -/
theorem gaussian_spectralVariance_eq_hypergeometric {g2 : ℝ} (hg2 : 0 < g2) (t : ℝ) :
    let z := -(4 * t / g2)
    heatKernelSpectralVariance (gaussianMasslessMeasure 4 g2) t =
      (t ^ 2 / (4 * g2 ^ 2)) *
        ((5 * pFq_2F2 (1 / 2) (3 / 2) 2 3 z * pFq_2F2 (5 / 2) (7 / 2) 4 5 z -
            2 * pFq_2F2 (3 / 2) (5 / 2) 3 4 z ^ 2) /
          pFq_2F2 (1 / 2) (3 / 2) 2 3 z ^ 2) := by
  intro z
  rw [gaussian_spectralVariance_general_eq_hypergeometric (by norm_num : (0 : ℝ) < 4) hg2 t]
  have hcoeff : (4 : ℝ) ^ 2 * t ^ 2 / (64 * g2 ^ 2) = t ^ 2 / (4 * g2 ^ 2) := by
    field_simp [hg2.ne']; ring
  rw [hcoeff]

end Papers.arxiv_2405_05056
