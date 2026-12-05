module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Biswas, Mark Dras, Pedro Faustini,
   Natasha Fernandes, Annabelle McIver, Catuscia Palamidessi, Parastoo Sadeghi, "Bayes' capacity
   as a measure for reconstruction attacks in federated learning", arXiv:2406.13569 (v1),
   https://arxiv.org/abs/2406.13569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Von Mises–Fisher Mechanism and Its Bayes' Capacity

Formalization under standard Lean axioms of the von Mises–Fisher (VMF) mechanism and its exact
Bayes' capacity from Biswas, Dras, Faustini, Fernandes, McIver, Palamidessi, and Sadeghi,
*Bayes' capacity as a measure for reconstruction attacks in federated learning*
(`arXiv:2406.13569v1`, Section 4, Appendix A, and Appendix B).

## Mathematical Overview

1. **Poisson integral representation of `Real.besselI`**: For order $\nu > -1/2$ and $x > 0$,
   $$I_\nu(x) = \frac{(x / 2)^\nu}{\sqrt{\pi}\,\Gamma(\nu + 1/2)}
     \int_{-1}^{1} (1 - t^2)^{\nu - 1/2} \cosh(x t)\,dt,$$
   and by odd-part cancellation of $\sinh(x t)$,
   $$\int_{-1}^{1} (1 - t^2)^{\nu - 1/2} e^{x t}\,dt
     = \sqrt{\pi}\,\Gamma(\nu + 1/2)\,(2 / x)^\nu I_\nu(x).$$
2. **Spherical exponential integrals**: Integrating $y \mapsto e^{\kappa \langle x, y\rangle}$ over
   the unit sphere $\mathbb{S}^{p-1} \subset \mathbb{R}^p$ ($p \ge 1$, $\kappa > 0$) against the
   uniform probability measure gives $\Gamma(p/2)\,(2/\kappa)^{p/2 - 1} I_{p/2 - 1}(\kappa)$, and
   against the unnormalized Euclidean surface measure gives the VMF normalizing constant
   $$C_{p, \kappa} = \frac{(2\pi)^{p/2} I_{p/2 - 1}(\kappa)}{\kappa^{p/2 - 1}}.$$
3. **VMF mechanism and Bayes' capacity**: The VMF density
   $f_{p,\kappa}^V(x)(y) = e^{\kappa \langle x, y\rangle} / C_{p,\kappa}$ integrates to $1$ over
   $\mathbb{S}^{p-1}$, and the scaled VMF mechanism on $\mathbb{R}^p$ (projecting nonzero inputs
   to $\mathbb{S}^{p-1}$) has Bayes' capacity
   $$\mathcal{C}_{\mathrm{Bayes}}(V_{p,\kappa})
     = \int_{\mathbb{S}^{p-1}} \sup_{x} V_{p,\kappa}(x)(y)\,dy
     = 2\,\Gamma\!\left(\frac{p}{2}\right)^{-1}
       \frac{\kappa^{\frac{p}{2} - 1}}{2^{\frac{p}{2}} I_{\frac{p}{2} - 1}(\kappa)}\,e^{\kappa}.$$
4. **Low-dimensional closed forms**: Explicit formulas for $p = 1$ ($e^\kappa / \cosh\kappa < 2$),
   $p = 2$ ($e^\kappa / I_0(\kappa)$), and $p = 3$ ($\kappa e^\kappa / \sinh\kappa$).

## Main Declarations

* `Papers.arxiv_2406_13569.besselI_eq_poisson_integral`
* `Papers.arxiv_2406_13569.integral_one_sub_sq_rpow_mul_exp`
* `Papers.arxiv_2406_13569.integral_exp_kappa_inner_uniformSphereMeasure`
* `Papers.arxiv_2406_13569.integral_exp_kappa_inner_toSphere`
* `Papers.arxiv_2406_13569.vmfNormConst`, `Papers.arxiv_2406_13569.vmfNormConst_pos`
* `Papers.arxiv_2406_13569.vmfDensity`, `Papers.arxiv_2406_13569.integral_vmfDensity_eq_one`
* `Papers.arxiv_2406_13569.vmfMechanism`
* `Papers.arxiv_2406_13569.vmfBayesCapacity`, `Papers.arxiv_2406_13569.iSup_vmfDensity`,
  `Papers.arxiv_2406_13569.bayesCapacity_vmfDensity`,
  `Papers.arxiv_2406_13569.bayesCapacity_vmfMechanism`
* `Papers.arxiv_2406_13569.vmfBayesCapacity_one`,
  `Papers.arxiv_2406_13569.vmfBayesCapacity_one_lt_two`,
  `Papers.arxiv_2406_13569.vmfBayesCapacity_two`,
  `Papers.arxiv_2406_13569.vmfBayesCapacity_three`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Nat Topology

namespace Papers.arxiv_2406_13569

/-! ### Poisson Integral Representation for Modified Bessel Functions -/

private lemma integrableOn_one_sub_sq_rpow_sub_half {ν : ℝ} (hν : -1 / 2 < ν) :
    IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2)) (Ioo (-1) 1) := by
  have h := TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := ν + 1 / 2) (by linarith)
  rwa [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring] at h

private lemma intervalIntegrable_one_sub_sq_rpow_mul_continuous {ν : ℝ} (hν : -1 / 2 < ν)
    {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2) * g t) volume (-1) 1 :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
    (integrableOn_one_sub_sq_rpow_sub_half hν)).mul_continuousOn hg.continuousOn

private lemma integral_pow_even_mul_one_sub_sq_rpow (j : ℕ) {ν : ℝ} (hν : -1 / 2 < ν) :
    ∫ t in (-1 : ℝ)..1, t ^ (2 * j) * (1 - t ^ 2) ^ (ν - 1 / 2) =
      Gamma ((j : ℝ) + 1 / 2) * Gamma (ν + 1 / 2) / Gamma ((j : ℝ) + ν + 1) := by
  have ha : 0 < (j : ℝ) + 1 / 2 := by positivity
  have hb : 0 < ν + 1 / 2 := by linarith
  have hsq_img : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u
    simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, htu⟩ ↦ htu ▸ ⟨by positivity, by nlinarith⟩,
      fun ⟨hu0, hu1⟩ ↦ ⟨sqrt u, ⟨sqrt_pos.mpr hu0, ?_⟩, sq_sqrt hu0.le⟩⟩
    rw [← sqrt_one]
    exact sqrt_lt_sqrt hu0.le hu1
  have hsq_inj : InjOn (fun t : ℝ ↦ t ^ 2) (Ioo (0 : ℝ) 1) := fun u hu v hv huv ↦ by
    nlinarith [sq_nonneg (u - v), hu.1, hv.1]
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt) hsq_inj
    (fun u : ℝ ↦ u ^ ((j : ℝ) + 1 / 2 - 1) * (1 - u) ^ (ν + 1 / 2 - 1))
  rw [hsq_img] at hsub
  have hcongr : ∫ t in Ioo (0 : ℝ) 1, |((2 : ℕ) : ℝ) * t ^ (2 - 1)| •
        ((t ^ 2) ^ ((j : ℝ) + 1 / 2 - 1) * (1 - t ^ 2) ^ (ν + 1 / 2 - 1)) =
      2 * ∫ t in (0 : ℝ)..1, t ^ (2 * j) * (1 - t ^ 2) ^ (ν - 1 / 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hpow : t * (t ^ 2) ^ ((j : ℝ) - 1 / 2) = t ^ (2 * j) := by
      rw [← rpow_two, ← rpow_mul ht0.le]
      nth_rw 1 [← rpow_one t]
      rw [← rpow_add ht0, show 1 + 2 * ((j : ℝ) - 1 / 2) = ((2 * j : ℕ) : ℝ) by push_cast; ring,
        rpow_natCast]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul,
      abs_of_pos (mul_pos two_pos ht0), show (j : ℝ) + 1 / 2 - 1 = (j : ℝ) - 1 / 2 by ring,
      show ν + 1 / 2 - 1 = ν - 1 / 2 by ring]
    linear_combination 2 * (1 - t ^ 2) ^ (ν - 1 / 2) * hpow
  have hbeta : ∫ u in Ioo (0 : ℝ) 1, u ^ ((j : ℝ) + 1 / 2 - 1) * (1 - u) ^ (ν + 1 / 2 - 1) =
      ProbabilityTheory.beta ((j : ℝ) + 1 / 2) (ν + 1 / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow ha hb
  rw [hbeta, hcongr] at hsub
  let g : ℝ → ℝ := fun t ↦ t ^ (2 * j) * (1 - t ^ 2) ^ (ν - 1 / 2)
  have hw := integrableOn_one_sub_sq_rpow_sub_half hν
  have hg_int : IntervalIntegrable g volume (-1) 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 ?_
    refine hw.mono' ((by fun_prop : Continuous fun t : ℝ ↦ t ^ (2 * j)).aestronglyMeasurable.mul
      hw.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1t : 0 ≤ (1 - t ^ 2) ^ (ν - 1 / 2) := rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    rw [norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h1t]
    exact mul_le_of_le_one_left h1t
      (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))
  have hIL : IntervalIntegrable g volume (-1) 0 :=
    hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num [uIcc_of_le]))
  have hIR : IntervalIntegrable g volume 0 1 :=
    hg_int.mono_set (uIcc_subset_uIcc (by norm_num [uIcc_of_le]) right_mem_uIcc)
  have hsym : ∫ t in (-1 : ℝ)..0, g t = ∫ t in (0 : ℝ)..1, g t := by
    simpa [g, pow_mul, neg_sq] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g).symm
  change ∫ t in (-1 : ℝ)..1, g t = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hIL hIR, hsym, ← two_mul, ← hsub,
    ProbabilityTheory.beta, show (j : ℝ) + 1 / 2 + (ν + 1 / 2) = (j : ℝ) + ν + 1 by ring]

/-- **Poisson integral representation of the modified Bessel function of the first kind**:
for `-1 / 2 < ν` and `0 < x`,
`I_ν(x) = (x / 2)^ν / (√π * Γ(ν + 1/2)) * ∫ t in (-1)..1, (1 - t^2)^(ν - 1/2) * cosh (x * t)`. -/
theorem besselI_eq_poisson_integral {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    Real.besselI ν x = (x / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cosh (x * t) := by
  have hw_ioc : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2)) (Ioc (-1) 1) :=
    (integrableOn_one_sub_sq_rpow_sub_half hν).congr_set_ae Ioo_ae_eq_Ioc.symm
  let F : ℕ → ℝ → ℝ := fun j t ↦
    ((x * t) ^ (2 * j) / (2 * j).factorial) * (1 - t ^ 2) ^ (ν - 1 / 2)
  let bound : ℕ → ℝ → ℝ := fun j t ↦
    (x ^ (2 * j) / (2 * j).factorial) * (1 - t ^ 2) ^ (ν - 1 / 2)
  have hsum_x : Summable (fun j : ℕ ↦ x ^ (2 * j) / (2 * j).factorial) :=
    (summable_pow_div_factorial x).comp_injective (mul_right_injective₀ two_ne_zero)
  have hF_meas (j : ℕ) : AEStronglyMeasurable (F j) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    ((by fun_prop : Continuous fun t : ℝ ↦
      (x * t) ^ (2 * j) / (2 * j).factorial).aestronglyMeasurable).mul
      hw_ioc.aestronglyMeasurable
  have hF_le (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1), ‖F j t‖ ≤ bound j t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1t : 0 ≤ (1 - t ^ 2) ^ (ν - 1 / 2) := rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    have hxt : (|x| * |t|) ^ (2 * j) ≤ x ^ (2 * j) := by
      rw [mul_pow, abs_of_pos hx]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨ht.1.le, ht.2⟩))
    simp only [F, bound, norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast,
      abs_of_nonneg h1t]
    gcongr
  have hbound_int : Integrable (fun t ↦ ∑' j, bound j t) (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    rw [show (fun t ↦ ∑' j, bound j t) =
      fun t ↦ (∑' j : ℕ, x ^ (2 * j) / (2 * j).factorial) * (1 - t ^ 2) ^ (ν - 1 / 2) from
      funext fun _ ↦ tsum_mul_right]
    exact hw_ioc.const_mul _
  have hlim : ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1),
      HasSum (fun j ↦ F j t) ((1 - t ^ 2) ^ (ν - 1 / 2) * cosh (x * t)) :=
    Eventually.of_forall fun t ↦ by
      simpa [F, mul_comm] using (hasSum_cosh (x * t)).mul_left ((1 - t ^ 2) ^ (ν - 1 / 2))
  have hdom := (hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    (Eventually.of_forall fun t ↦ hsum_x.mul_right _) hbound_int hlim).mul_left
    ((x / 2) ^ ν / (sqrt π * Gamma (ν + 1 / 2)))
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hdom
  refine (hasSum_besselI ν x).unique (hdom.congr_fun fun j ↦ ?_)
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hFj : F j = fun t : ℝ ↦ (x ^ (2 * j) / (2 * j).factorial) *
      (t ^ (2 * j) * (1 - t ^ 2) ^ (ν - 1 / 2)) := by
    ext t
    dsimp [F]
    rw [mul_pow]
    ring
  rw [hFj, intervalIntegral.integral_const_mul, integral_pow_even_mul_one_sub_sq_rpow j hν]
  have hpow : (x / 2) ^ (2 * (j : ℝ) + ν) = (x / 2) ^ ν * (x ^ (2 * j) / 4 ^ j) := by
    rw [show 2 * (j : ℝ) + ν = ν + ((2 * j : ℕ) : ℝ) by push_cast; ring,
      rpow_add (half_pos hx), rpow_natCast, div_pow, pow_mul 2, show (2 : ℝ) ^ 2 = 4 by norm_num]
  rw [hpow, Gamma_nat_add_half_eq_factorial j]
  set Gν := Gamma (ν + 1 / 2)
  set Gjν := Gamma ((j : ℝ) + ν + 1)
  have hGν : Gν ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hGjν : Gjν ≠ 0 := (Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)])).ne'
  have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
  have h2jf : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [hpi, hGν, hGjν, hjf, h2jf, h4]

/-- **Exponential Poisson integral for `Real.besselI`**: for `-1 / 2 < ν` and `0 < x`,
`∫ t in (-1)..1, (1 - t^2)^(ν - 1/2) * exp (x * t) = √π * Γ(ν + 1/2) * (2 / x)^ν * I_ν(x)`. -/
theorem integral_one_sub_sq_rpow_mul_exp {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.exp (x * t) =
      Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) * (2 / x) ^ ν * Real.besselI ν x := by
  let gcosh : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (ν - 1 / 2) * cosh (x * t)
  let gsinh : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (ν - 1 / 2) * sinh (x * t)
  have hIcosh : IntervalIntegrable gcosh volume (-1) 1 :=
    intervalIntegrable_one_sub_sq_rpow_mul_continuous hν (by fun_prop)
  have hIsinh : IntervalIntegrable gsinh volume (-1) 1 :=
    intervalIntegrable_one_sub_sq_rpow_mul_continuous hν (by fun_prop)
  have hsplit : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * exp (x * t) =
      (∫ t in (-1 : ℝ)..1, gcosh t) + ∫ t in (-1 : ℝ)..1, gsinh t := by
    rw [← intervalIntegral.integral_add hIcosh hIsinh]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [gcosh, gsinh]
    rw [← mul_add, cosh_add_sinh]
  have hodd : ∫ t in (-1 : ℝ)..1, gsinh t = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) gsinh
    have hneg : ∫ t in (-1 : ℝ)..1, gsinh (-t) = -∫ t in (-1 : ℝ)..1, gsinh t := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [gsinh, mul_neg, sinh_neg]
    rw [neg_neg, hneg] at hcomp
    linarith
  set I := ∫ t in (-1 : ℝ)..1, gcosh t
  set G := Gamma (ν + 1 / 2)
  have hpois : besselI ν x = (x / 2) ^ ν / (sqrt π * G) * I :=
    besselI_eq_poisson_integral hν hx
  have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hG : G ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hx2 : (x / 2) ^ ν ≠ 0 := (rpow_pos_of_pos (half_pos hx) ν).ne'
  have h2x : (2 / x) ^ ν = ((x / 2) ^ ν)⁻¹ := by
    rw [← inv_div x 2, inv_rpow (half_pos hx).le]
  rw [hsplit, hodd, add_zero, h2x, hpois]
  change I = √π * G * ((x / 2) ^ ν)⁻¹ * ((x / 2) ^ ν / (√π * G) * I)
  field_simp [hpi, hG, hx2]

/-! ### Spherical Exponential Integrals -/

private lemma sqrt_two_div_pi_mul (κ : ℝ) :
    Real.sqrt (2 / (Real.pi * κ)) = Real.sqrt 2 / (Real.sqrt Real.pi * Real.sqrt κ) := by
  rw [sqrt_div zero_le_two, sqrt_mul pi_pos.le]

private theorem integral_exp_kappa_inner_uniformSphereMeasure_of_two_le {p : ℕ} (hp : 2 ≤ p)
    {κ : ℝ} (hκ : 0 < κ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        Real.exp (κ * ⟪(x : EuclideanSpace ℝ (Fin p)), (y : EuclideanSpace ℝ (Fin p))⟫_ℝ)
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) =
      Real.Gamma ((p : ℝ) / 2) * (2 / κ) ^ ((p : ℝ) / 2 - 1) *
        Real.besselI ((p : ℝ) / 2 - 1) κ := by
  let E := EuclideanSpace ℝ (Fin p)
  have hd : 2 ≤ Module.finrank ℝ E := by simpa [E] using hp
  let a : ℝ := ((p : ℝ) - 1) / 2
  have ha : 0 < a := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    dsimp [a]
    linarith
  let ν : ℝ := (p : ℝ) / 2 - 1
  have hν : -1 / 2 < ν := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    dsimp [ν]
    linarith
  have haν : a - 1 = ν - 1 / 2 := by dsimp [a, ν]; ring
  have hnorm_kx : ‖κ • (x : E)‖ = κ := by
    rw [norm_smul, Real.norm_of_nonneg hκ.le, norm_eq_of_mem_sphere x, mul_one]
  have hinner : (fun y : sphere (0 : E) 1 ↦ exp (κ * ⟪(x : E), (y : E)⟫_ℝ)) =
      fun y : sphere (0 : E) 1 ↦ exp ⟪κ • (x : E), (y : E)⟫_ℝ := by
    ext y
    rw [real_inner_smul_left]
  rw [hinner, ← integral_map (by fun_prop) continuous_exp.aestronglyMeasurable,
    map_inner_uniformSphereMeasure hd (κ • (x : E)), finrank_euclideanSpace_fin, hnorm_kx,
    integral_map (by fun_prop) continuous_exp.aestronglyMeasurable,
    integral_betaMeasure_eq_one_div_beta_smul ha ha]
  simp only [smul_eq_mul]
  let h : ℝ → ℝ := fun z ↦ z ^ (a - 1) * (1 - z) ^ (a - 1) * exp (κ * (-1 + 2 * z))
  have hsub : ∫ z in Ioo (0 : ℝ) 1, h z =
      (1 / 2) * ∫ t in (-1 : ℝ)..1, h ((1 / 2) * t + 1 / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hc := intervalIntegral.integral_comp_mul_add (a := -1) (b := 1) (c := (1 / 2 : ℝ))
      h (by norm_num) (1 / 2)
    have h0 : (1 / 2 : ℝ) * -1 + 1 / 2 = 0 := by norm_num
    have h1 : (1 / 2 : ℝ) * 1 + 1 / 2 = 1 := by norm_num
    have h2 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [h0, h1, smul_eq_mul, h2] at hc
    linarith
  have hIoo : ∫ t in (-1 : ℝ)..1, h ((1 / 2) * t + 1 / 2) =
      (1 / 4 : ℝ) ^ (a - 1) * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * exp (κ * t) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hz1 : 0 < (1 / 2 : ℝ) * t + 1 / 2 := by linarith [ht.1]
    have hz2 : 0 < 1 - ((1 / 2 : ℝ) * t + 1 / 2) := by linarith [ht.2]
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hprod : ((1 / 2 : ℝ) * t + 1 / 2) * (1 - ((1 / 2 : ℝ) * t + 1 / 2)) =
        (1 - t ^ 2) * (1 / 4 : ℝ) := by ring
    have harg : -1 + 2 * ((1 / 2 : ℝ) * t + 1 / 2) = t := by ring
    dsimp [h]
    rw [← mul_rpow hz1.le hz2.le, hprod, mul_rpow h1t.le (by norm_num), harg, haν]
    ring
  have hbeta_dup := beta_one_half_left_eq_two_rpow_mul_beta_self a
  have hbeta_val : ProbabilityTheory.beta (1 / 2) a =
      sqrt π * Gamma (ν + 1 / 2) / Gamma ((p : ℝ) / 2) := by
    rw [ProbabilityTheory.beta, Gamma_one_half_eq,
      show (1 / 2 : ℝ) + a = (p : ℝ) / 2 by dsimp [a]; ring,
      show a = ν + 1 / 2 by dsimp [a, ν]; ring]
  have hpow2 : (2 : ℝ) ^ (2 * a - 1) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (a - 1)) = 1 := by
    have h4 : (1 / 4 : ℝ) ^ (a - 1) = (2 : ℝ) ^ (2 - 2 * a) := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
        ← rpow_mul zero_le_two]
      congr 1
      ring
    rw [h4, show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← rpow_add two_pos, ← rpow_add two_pos,
      show 2 * a - 1 + (-1 + (2 - 2 * a)) = 0 by ring, rpow_zero]
  change (1 / ProbabilityTheory.beta a a) * (∫ z in Ioo (0 : ℝ) 1, h z) = _
  rw [hsub, hIoo, integral_one_sub_sq_rpow_mul_exp hν hκ]
  have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hGν : Gamma (ν + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hGp : Gamma ((p : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have h2a_ne : (2 : ℝ) ^ (2 * a - 1) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  rw [hbeta_val] at hbeta_dup
  have hmul : √π * Gamma (ν + 1 / 2) = 2 ^ (2 * a - 1) * ProbabilityTheory.beta a a *
      Gamma ((p : ℝ) / 2) := (div_eq_iff hGp).mp hbeta_dup
  have hbeta_inv : (ProbabilityTheory.beta a a)⁻¹ =
      (2 : ℝ) ^ (2 * a - 1) * Gamma ((p : ℝ) / 2) / (sqrt π * Gamma (ν + 1 / 2)) := by
    rw [inv_eq_iff_eq_inv, inv_div]
    exact eq_div_of_mul_eq (mul_ne_zero h2a_ne hGp) (by linear_combination hmul.symm)
  rw [one_div, hbeta_inv]
  calc
    ((2 : ℝ) ^ (2 * a - 1) * Gamma ((p : ℝ) / 2) / (sqrt π * Gamma (ν + 1 / 2))) *
        ((1 / 2) * ((1 / 4 : ℝ) ^ (a - 1) *
          (sqrt π * Gamma (ν + 1 / 2) * (2 / κ) ^ ν * besselI ν κ)))
      = ((2 : ℝ) ^ (2 * a - 1) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (a - 1))) *
          ((sqrt π * Gamma (ν + 1 / 2)) / (sqrt π * Gamma (ν + 1 / 2))) *
          (Gamma ((p : ℝ) / 2) * (2 / κ) ^ ν * besselI ν κ) := by ring
    _ = 1 * 1 * (Gamma ((p : ℝ) / 2) * (2 / κ) ^ ν * besselI ν κ) := by
          rw [hpow2, div_self (mul_ne_zero hpi hGν)]
    _ = Gamma ((p : ℝ) / 2) * (2 / κ) ^ ν * besselI ν κ := by ring

/-- **Spherical exponential integral against the uniform sphere probability measure**: for all
`0 < p`, `0 < κ`, and `x ∈ 𝕊^{p-1}`, `∫ y, exp (κ * ⟪x, y⟫)` against
`uniformSphereMeasure (EuclideanSpace ℝ (Fin p))` equals
`Γ(p / 2) * (2 / κ) ^ (p / 2 - 1) * I_{p / 2 - 1}(κ)`. -/
theorem integral_exp_kappa_inner_uniformSphereMeasure {p : ℕ} (hp : 0 < p) {κ : ℝ}
    (hκ : 0 < κ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        Real.exp (κ * ⟪(x : EuclideanSpace ℝ (Fin p)), (y : EuclideanSpace ℝ (Fin p))⟫_ℝ)
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) =
      Real.Gamma ((p : ℝ) / 2) * (2 / κ) ^ ((p : ℝ) / 2 - 1) *
        Real.besselI ((p : ℝ) / 2 - 1) κ := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp) with rfl | hp2
  · let E := EuclideanSpace ℝ (Fin 1)
    have hdim : Module.finrank ℝ E = 1 := by simp [E]
    have hinner : (fun y : sphere (0 : E) 1 ↦ exp (κ * ⟪(x : E), (y : E)⟫_ℝ)) =
        fun y : sphere (0 : E) 1 ↦ exp ⟪κ • (x : E), (y : E)⟫_ℝ := by
      ext y
      rw [real_inner_smul_left]
    have hself : ⟪κ • (x : E), (x : E)⟫_ℝ = κ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow,
        mul_one]
    have h2k : (2 / κ) ^ (-1 / 2 : ℝ) = sqrt κ / sqrt 2 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, rpow_neg (by positivity),
        ← sqrt_eq_rpow, ← sqrt_inv, inv_div, sqrt_div hκ.le]
    rw [hinner, integral_exp_inner_uniformSphereMeasure_of_finrank_eq_one hdim (κ • (x : E)) x,
      hself, Nat.cast_one, show (1 : ℝ) / 2 - 1 = -1 / 2 by ring, Gamma_one_half_eq,
      besselI_neg_one_half hκ, sqrt_two_div_pi_mul κ, h2k]
    have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    have h2 : sqrt 2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
    have hk : sqrt κ ≠ 0 := (sqrt_pos.mpr hκ).ne'
    field_simp [hpi, h2, hk]
  · exact integral_exp_kappa_inner_uniformSphereMeasure_of_two_le hp2 hκ x

/-! ### The Von Mises–Fisher Mechanism (Appendix A) -/

/-- Normalizing constant `C_{p, κ} = (2π) ^ (p / 2) * I_{p / 2 - 1}(κ) / κ ^ (p / 2 - 1)` of the
von Mises–Fisher distribution on `𝕊^{p-1}`. -/
def vmfNormConst (p : ℕ) (κ : ℝ) : ℝ :=
  (2 * Real.pi) ^ ((p : ℝ) / 2) * Real.besselI ((p : ℝ) / 2 - 1) κ / κ ^ ((p : ℝ) / 2 - 1)

/-- Unfolding lemma for `vmfNormConst`. -/
theorem vmfNormConst_def (p : ℕ) (κ : ℝ) :
    vmfNormConst p κ =
      (2 * Real.pi) ^ ((p : ℝ) / 2) * Real.besselI ((p : ℝ) / 2 - 1) κ / κ ^ ((p : ℝ) / 2 - 1) :=
  rfl

/-- In dimension `p = 2`, the VMF normalizing constant reduces to `2π I_0(κ)`. -/
@[simp, grind =]
theorem vmfNormConst_two (κ : ℝ) : vmfNormConst 2 κ = 2 * Real.pi * Real.besselI 0 κ := by
  simp [vmfNormConst]

/-- Positivity of the VMF normalizing constant `vmfNormConst p κ` for `0 < p` and `0 < κ`. -/
theorem vmfNormConst_pos {p : ℕ} (hp : 0 < p) {κ : ℝ} (hκ : 0 < κ) :
    0 < vmfNormConst p κ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hν : -1 < (p : ℝ) / 2 - 1 := by linarith
  have hI : 0 < besselI ((p : ℝ) / 2 - 1) κ := besselI_pos hν hκ
  rw [vmfNormConst_def]
  positivity

/-- **Spherical exponential integral against unnormalized surface measure**: for all `0 < p`,
`0 < κ`, and `x ∈ 𝕊^{p-1}`,
`∫ y, exp (κ * ⟪x, y⟫) ∂(volume.toSphere) = vmfNormConst p κ`. -/
theorem integral_exp_kappa_inner_toSphere {p : ℕ} (hp : 0 < p) {κ : ℝ} (hκ : 0 < κ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        Real.exp (κ * ⟪(x : EuclideanSpace ℝ (Fin p)), (y : EuclideanSpace ℝ (Fin p))⟫_ℝ)
        ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin p))).toSphere =
      vmfNormConst p κ := by
  let E := EuclideanSpace ℝ (Fin p)
  let σS : Measure E := volume
  have hNontriv : Nontrivial E := by
    have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
    infer_instance
  let S : ℝ := 2 * π ^ ((p : ℝ) / 2) / Gamma ((p : ℝ) / 2)
  have hS_pos : 0 < S := by positivity
  have huniv : σS.toSphere univ = ENNReal.ofReal S := by
    rw [toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  have hσ_eq : σS.toSphere = ENNReal.ofReal S • uniformSphereMeasure E := by
    rw [uniformSphereMeasure_def, huniv, smul_smul, ENNReal.mul_inv_cancel
      (ENNReal.ofReal_pos.mpr hS_pos).ne' ENNReal.ofReal_ne_top, one_smul]
  rw [hσ_eq, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hS_pos.le,
    integral_exp_kappa_inner_uniformSphereMeasure hp hκ x, vmfNormConst_def]
  have hG : Gamma ((p : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have h2pow : 2 * (2 / κ) ^ ((p : ℝ) / 2 - 1) =
      2 ^ ((p : ℝ) / 2) / κ ^ ((p : ℝ) / 2 - 1) := by
    rw [div_rpow zero_le_two hκ.le, ← mul_div_assoc]
    congr 1
    conv_rhs => rw [show (p : ℝ) / 2 = 1 + ((p : ℝ) / 2 - 1) by ring, rpow_add two_pos, rpow_one]
  dsimp [S]
  rw [mul_rpow zero_le_two pi_pos.le]
  calc
    (2 * π ^ ((p : ℝ) / 2) / Gamma ((p : ℝ) / 2)) *
        (Gamma ((p : ℝ) / 2) * (2 / κ) ^ ((p : ℝ) / 2 - 1) * besselI ((p : ℝ) / 2 - 1) κ)
      = (Gamma ((p : ℝ) / 2) / Gamma ((p : ℝ) / 2)) * π ^ ((p : ℝ) / 2) *
          (2 * (2 / κ) ^ ((p : ℝ) / 2 - 1)) * besselI ((p : ℝ) / 2 - 1) κ := by ring
    _ = 1 * π ^ ((p : ℝ) / 2) * (2 ^ ((p : ℝ) / 2) / κ ^ ((p : ℝ) / 2 - 1)) *
          besselI ((p : ℝ) / 2 - 1) κ := by rw [div_self hG, h2pow]
    _ = 2 ^ ((p : ℝ) / 2) * π ^ ((p : ℝ) / 2) * besselI ((p : ℝ) / 2 - 1) κ /
          κ ^ ((p : ℝ) / 2 - 1) := by ring

/-- Probability density function of the von Mises–Fisher mechanism on `𝕊^{p-1}` centered at `x`
with concentration parameter `κ`:
`f_{p, κ}^V(x)(y) = exp (κ * ⟪x, y⟫) / vmfNormConst p κ`. -/
def vmfDensity (p : ℕ) (κ : ℝ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) : ℝ :=
  Real.exp (κ * ⟪(x : EuclideanSpace ℝ (Fin p)), (y : EuclideanSpace ℝ (Fin p))⟫_ℝ) /
    vmfNormConst p κ

/-- Unfolding lemma for `vmfDensity`. -/
theorem vmfDensity_def (p : ℕ) (κ : ℝ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    vmfDensity p κ x y =
      Real.exp (κ * ⟪(x : EuclideanSpace ℝ (Fin p)), (y : EuclideanSpace ℝ (Fin p))⟫_ℝ) /
        vmfNormConst p κ :=
  rfl

/-- Application lemma for `vmfDensity`. -/
theorem vmfDensity_apply (p : ℕ) (κ : ℝ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    vmfDensity p κ x y =
      Real.exp (κ * ⟪(x : EuclideanSpace ℝ (Fin p)), (y : EuclideanSpace ℝ (Fin p))⟫_ℝ) /
        vmfNormConst p κ :=
  rfl

/-- Diagonal evaluation of the VMF density: `f_{p, κ}^V(x)(x) = exp κ / vmfNormConst p κ`. -/
@[simp, grind =]
theorem vmfDensity_self (p : ℕ) (κ : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    vmfDensity p κ x x = Real.exp κ / vmfNormConst p κ := by
  rw [vmfDensity_def, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, mul_one]

/-- Zero-concentration evaluation of the VMF density. -/
@[simp, grind =]
theorem vmfDensity_zero_right (p : ℕ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    vmfDensity p 0 x y = (vmfNormConst p 0)⁻¹ := by
  simp [vmfDensity_def, one_div]

/-- **Normalization of the VMF density**: for all `0 < p`, `0 < κ`, and `x ∈ 𝕊^{p-1}`,
`∫ y, vmfDensity p κ x y ∂(volume.toSphere) = 1`. -/
theorem integral_vmfDensity_eq_one {p : ℕ} (hp : 0 < p) {κ : ℝ} (hκ : 0 < κ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1, vmfDensity p κ x y
        ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin p))).toSphere =
      1 := by
  simp_rw [vmfDensity_def]
  rw [integral_div, integral_exp_kappa_inner_toSphere hp hκ x,
    div_self (vmfNormConst_pos hp hκ).ne']

/-- Ambient-space scaled von Mises–Fisher mechanism on `ℝ^p`: nonzero inputs `x` are normalized to
`‖x‖⁻¹ • x ∈ 𝕊^{p-1}` (and `0` maps to `e₀`), then perturbed via `vmfDensity p κ`. -/
def vmfMechanism (p : ℕ) (κ : ℝ)
    (e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)
    (x : EuclideanSpace ℝ (Fin p))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) : ℝ :=
  vmfDensity p κ (TauCeti.sphereDirection e₀ x) y

/-- Unfolding lemma for `vmfMechanism`. -/
theorem vmfMechanism_def (p : ℕ) (κ : ℝ)
    (e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)
    (x : EuclideanSpace ℝ (Fin p))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    vmfMechanism p κ e₀ x y = vmfDensity p κ (TauCeti.sphereDirection e₀ x) y :=
  rfl

/-- Application lemma for `vmfMechanism`. -/
theorem vmfMechanism_apply (p : ℕ) (κ : ℝ)
    (e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)
    (x : EuclideanSpace ℝ (Fin p))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    vmfMechanism p κ e₀ x y =
      Real.exp (κ * ⟪(TauCeti.sphereDirection e₀ x : EuclideanSpace ℝ (Fin p)),
        (y : EuclideanSpace ℝ (Fin p))⟫_ℝ) / vmfNormConst p κ :=
  rfl

/-- Evaluation of `vmfMechanism` at the origin `0 ∈ ℝ^p`. -/
@[simp, grind =]
theorem vmfMechanism_zero (p : ℕ) (κ : ℝ)
    (e₀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    vmfMechanism p κ e₀ 0 y = vmfDensity p κ e₀ y := by
  rw [vmfMechanism_def, sphereDirection_zero]

/-- Evaluation of `vmfMechanism` on unit vectors `u ∈ 𝕊^{p-1}`. -/
@[simp, grind =]
theorem vmfMechanism_coe (p : ℕ) (κ : ℝ)
    (e₀ u y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    vmfMechanism p κ e₀ (u : EuclideanSpace ℝ (Fin p)) y = vmfDensity p κ u y := by
  rw [vmfMechanism_def, sphereDirection_coe]

/-- Evaluation of `vmfMechanism` at a nonzero vector `x ≠ 0` in `ℝ^p`. -/
theorem vmfMechanism_of_ne_zero {p : ℕ} (κ : ℝ)
    (e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ≠ 0)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    vmfMechanism p κ e₀ x y =
      Real.exp (κ * ⟪‖x‖⁻¹ • x, (y : EuclideanSpace ℝ (Fin p))⟫_ℝ) / vmfNormConst p κ := by
  rw [vmfMechanism_apply, coe_sphereDirection_of_ne_zero e₀ hx]
  rfl

/-! ### Bayes' Capacity for the Von Mises–Fisher Mechanism (Section 4 & Appendix B) -/

/-- Exact Bayes' capacity formula for the `p`-dimensional von Mises–Fisher mechanism with
concentration `κ`:
`2 * (Γ(p / 2))⁻¹ * (κ ^ (p / 2 - 1) / (2 ^ (p / 2) * I_{p / 2 - 1}(κ))) * exp κ`. -/
def vmfBayesCapacity (p : ℕ) (κ : ℝ) : ℝ :=
  2 * (Real.Gamma ((p : ℝ) / 2))⁻¹ *
    (κ ^ ((p : ℝ) / 2 - 1) / (2 ^ ((p : ℝ) / 2) * Real.besselI ((p : ℝ) / 2 - 1) κ)) *
    Real.exp κ

/-- Unfolding lemma for `vmfBayesCapacity`. -/
theorem vmfBayesCapacity_def (p : ℕ) (κ : ℝ) :
    vmfBayesCapacity p κ =
      2 * (Real.Gamma ((p : ℝ) / 2))⁻¹ *
        (κ ^ ((p : ℝ) / 2 - 1) / (2 ^ ((p : ℝ) / 2) * Real.besselI ((p : ℝ) / 2 - 1) κ)) *
        Real.exp κ :=
  rfl

/-- Degenerate zero-dimensional evaluation of `vmfBayesCapacity`. -/
@[simp, grind =]
theorem vmfBayesCapacity_zero_left (κ : ℝ) : vmfBayesCapacity 0 κ = 0 := by
  simp [vmfBayesCapacity]

/-- Positivity of `vmfBayesCapacity p κ` for `0 < p` and `0 < κ`. -/
theorem vmfBayesCapacity_pos {p : ℕ} (hp : 0 < p) {κ : ℝ} (hκ : 0 < κ) :
    0 < vmfBayesCapacity p κ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hI : 0 < besselI ((p : ℝ) / 2 - 1) κ := besselI_pos (by linarith) hκ
  rw [vmfBayesCapacity_def]
  positivity

private theorem vmfDensity_le_exp_div {p : ℕ} (hp : 0 < p) {κ : ℝ} (hκ : 0 < κ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    vmfDensity p κ x y ≤ Real.exp κ / vmfNormConst p κ := by
  rw [vmfDensity_def]
  refine div_le_div_of_nonneg_right (exp_le_exp.mpr ?_) (vmfNormConst_pos hp hκ).le
  have hcs : ⟪(x : EuclideanSpace ℝ (Fin p)), (y : EuclideanSpace ℝ (Fin p))⟫_ℝ ≤ 1 := by
    calc
      ⟪(x : EuclideanSpace ℝ (Fin p)), (y : EuclideanSpace ℝ (Fin p))⟫_ℝ
        ≤ ‖(x : EuclideanSpace ℝ (Fin p))‖ * ‖(y : EuclideanSpace ℝ (Fin p))‖ :=
          real_inner_le_norm _ _
      _ = 1 := by rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one]
  nlinarith

/-- Pointwise supremum of the VMF density over inputs `x ∈ 𝕊^{p-1}`:
`(⨆ x, vmfDensity p κ x y) = exp κ / vmfNormConst p κ`. -/
theorem iSup_vmfDensity {p : ℕ} (hp : 0 < p) {κ : ℝ} (hκ : 0 < κ)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    (⨆ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1, vmfDensity p κ x y) =
      Real.exp κ / vmfNormConst p κ := by
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin p)) 1) := ⟨y⟩
  have hbdd : BddAbove (Set.range fun x : sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦
      vmfDensity p κ x y) :=
    ⟨exp κ / vmfNormConst p κ, Set.forall_mem_range.mpr fun x ↦ vmfDensity_le_exp_div hp hκ x y⟩
  refine le_antisymm (ciSup_le fun x ↦ vmfDensity_le_exp_div hp hκ x y) ?_
  simpa using le_ciSup hbdd y

/-- **Bayes' Capacity for the VMF Density on `𝕊^{p-1}`**: for all `0 < p` and `0 < κ`,
`∫ y, (⨆ x, vmfDensity p κ x y) ∂(volume.toSphere) = vmfBayesCapacity p κ`. -/
theorem bayesCapacity_vmfDensity {p : ℕ} (hp : 0 < p) {κ : ℝ} (hκ : 0 < κ) :
    ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        (⨆ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1, vmfDensity p κ x y)
        ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin p))).toSphere =
      vmfBayesCapacity p κ := by
  let E := EuclideanSpace ℝ (Fin p)
  let σS : Measure E := volume
  have hcongr : (fun y : sphere (0 : E) 1 ↦ ⨆ x : sphere (0 : E) 1, vmfDensity p κ x y) =
      fun _ ↦ exp κ / vmfNormConst p κ :=
    funext (iSup_vmfDensity hp hκ)
  have harea_nonneg : 0 ≤ 2 * π ^ ((p : ℝ) / 2) / Gamma ((p : ℝ) / 2) := by positivity
  rw [hcongr, integral_const, smul_eq_mul, Measure.real_def, toSphere_volume_apply_univ,
    finrank_euclideanSpace_fin, ENNReal.toReal_ofReal harea_nonneg, vmfNormConst_def,
    vmfBayesCapacity_def, mul_rpow zero_le_two pi_pos.le]
  have hpi : π ^ ((p : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
  have hG : Gamma ((p : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have h2 : (2 : ℝ) ^ ((p : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hI : besselI ((p : ℝ) / 2 - 1) κ ≠ 0 := (besselI_pos (by linarith) hκ).ne'
  have hκp : κ ^ ((p : ℝ) / 2 - 1) ≠ 0 := (rpow_pos_of_pos hκ _).ne'
  field_simp [hpi, hG, h2, hI, hκp]

/-- **Bayes' Capacity for the Ambient-Space VMF Mechanism**: for all `0 < p`, `0 < κ`, and
fallback unit vector `e₀ ∈ 𝕊^{p-1}`, the integral of
`y ↦ ⨆ x : EuclideanSpace ℝ (Fin p), vmfMechanism p κ e₀ x y` against `volume.toSphere` equals
`vmfBayesCapacity p κ`. -/
theorem bayesCapacity_vmfMechanism {p : ℕ} (hp : 0 < p) {κ : ℝ} (hκ : 0 < κ)
    (e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        (⨆ x : EuclideanSpace ℝ (Fin p), vmfMechanism p κ e₀ x y)
        ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin p))).toSphere =
      vmfBayesCapacity p κ := by
  let E := EuclideanSpace ℝ (Fin p)
  have : Nonempty E := ⟨0⟩
  have hsup : ∀ y : sphere (0 : E) 1,
      (⨆ x : E, vmfMechanism p κ e₀ x y) = ⨆ u : sphere (0 : E) 1, vmfDensity p κ u y := by
    intro y
    have : Nonempty (sphere (0 : E) 1) := ⟨y⟩
    have hbdd_u : BddAbove (Set.range fun u : sphere (0 : E) 1 ↦ vmfDensity p κ u y) :=
      ⟨exp κ / vmfNormConst p κ, Set.forall_mem_range.mpr fun u ↦ vmfDensity_le_exp_div hp hκ u y⟩
    have hbdd_x : BddAbove (Set.range fun x : E ↦ vmfMechanism p κ e₀ x y) :=
      ⟨exp κ / vmfNormConst p κ, Set.forall_mem_range.mpr fun x ↦
        vmfDensity_le_exp_div hp hκ (sphereDirection e₀ x) y⟩
    refine le_antisymm (ciSup_le fun x ↦ le_ciSup hbdd_u (sphereDirection e₀ x))
      (ciSup_le fun u ↦ ?_)
    simpa [vmfMechanism_coe] using le_ciSup hbdd_x (u : E)
  rw [funext hsup]
  exact bayesCapacity_vmfDensity hp hκ

/-! ### Exact Low-Dimensional Closed Forms (`p = 1, 2, 3`) -/

/-- Exact closed form of the VMF Bayes' capacity in dimension `p = 1`:
`vmfBayesCapacity 1 κ = exp κ / cosh κ` for `0 < κ`. -/
theorem vmfBayesCapacity_one {κ : ℝ} (hκ : 0 < κ) :
    vmfBayesCapacity 1 κ = Real.exp κ / Real.cosh κ := by
  rw [vmfBayesCapacity_def, Nat.cast_one, show (1 : ℝ) / 2 - 1 = -1 / 2 by ring,
    Gamma_one_half_eq, besselI_neg_one_half hκ, sqrt_two_div_pi_mul κ,
    show (-1 / 2 : ℝ) = -(1 / 2) by ring, rpow_neg hκ.le, ← sqrt_eq_rpow, ← sqrt_eq_rpow]
  have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have h2 : sqrt 2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
  have hk : sqrt κ ≠ 0 := (sqrt_pos.mpr hκ).ne'
  have hcosh : cosh κ ≠ 0 := (cosh_pos κ).ne'
  field_simp [hpi, h2, hk, hcosh]
  exact (sq_sqrt zero_le_two).symm

/-- Strict upper bound `vmfBayesCapacity 1 κ < 2` for `0 < κ` (reflecting that `𝕊^0` has two
points and positive noise keeps capacity strictly below the noiseless bound `2`). -/
theorem vmfBayesCapacity_one_lt_two {κ : ℝ} (hκ : 0 < κ) :
    vmfBayesCapacity 1 κ < 2 := by
  rw [vmfBayesCapacity_one hκ, div_lt_iff₀ (cosh_pos κ), cosh_eq]
  linarith [exp_pos (-κ)]

/-- Exact closed form of the VMF Bayes' capacity in dimension `p = 2`:
`vmfBayesCapacity 2 κ = exp κ / I_0(κ)` for `0 < κ`. -/
theorem vmfBayesCapacity_two {κ : ℝ} (hκ : 0 < κ) :
    vmfBayesCapacity 2 κ = Real.exp κ / Real.besselI 0 κ := by
  have hI : besselI 0 κ ≠ 0 := (besselI_pos (by norm_num : (-1 : ℝ) < 0) hκ).ne'
  rw [vmfBayesCapacity_def]
  norm_num
  field_simp [hI]

/-- Exact closed form of the VMF Bayes' capacity in dimension `p = 3`:
`vmfBayesCapacity 3 κ = κ * exp κ / sinh κ` for `0 < κ`. -/
theorem vmfBayesCapacity_three {κ : ℝ} (hκ : 0 < κ) :
    vmfBayesCapacity 3 κ = κ * Real.exp κ / Real.sinh κ := by
  have hG32 : Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * sqrt π := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by ring, Gamma_add_one (by norm_num), Gamma_one_half_eq]
  have h2_32 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * sqrt 2 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, rpow_add two_pos, rpow_one, ← sqrt_eq_rpow]
  rw [vmfBayesCapacity_def, Nat.cast_ofNat, show (3 : ℝ) / 2 - 1 = 1 / 2 by ring,
    hG32, h2_32, besselI_one_half hκ, sqrt_two_div_pi_mul κ, ← sqrt_eq_rpow]
  have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have h2 : sqrt 2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
  have hk : sqrt κ ≠ 0 := (sqrt_pos.mpr hκ).ne'
  have hsinh : sinh κ ≠ 0 := by
    rw [sinh_eq]
    linarith [exp_lt_exp.mpr (by linarith : -κ < κ)]
  have hquot : 2 * ((1 / 2 : ℝ) * sqrt π)⁻¹ *
      (sqrt κ / (2 * sqrt 2 * (sqrt 2 / (sqrt π * sqrt κ) * sinh κ))) = κ / sinh κ := by
    field_simp [hpi, h2, hk, hsinh]
    nlinarith [sq_sqrt hκ.le, sq_sqrt zero_le_two]
  rw [hquot]
  ring

end Papers.arxiv_2406_13569
