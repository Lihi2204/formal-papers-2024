module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Taha Sant'Ana, Hui Liu, "Two-spinon
   effects on the thermal Tonks-Girardeau gas", arXiv:2410.20929 (v1),
   https://arxiv.org/abs/2410.20929, DOI: https://doi.org/10.1088/1402-4896/ae24c1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20929.BetheThermal
public import PaperLib.Probability.RandomMatrixUniversality.FredholmDet
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/-!
# Numerical Quadrature, Counting-Node Interpolation, and Fredholm Determinants

This module formalizes the numerical and quadrature appendix of Sant'Ana and Liu
(`arXiv:2410.20929v1`):

- Repaired change of variables for the thermal Tonks–Girardeau counting integral into the
  incomplete Fermi–Dirac integral $\mathrm{F}_{-1/2}$ on $(0, \infty)$ (with $\lambda = 0$
  splitting for $\mu \ge 0$ and prefactor $L / (4\sqrt{\pi\beta})$).
- Counting-node Vandermonde linear system for polynomial interpolation at $(j, \mu_j)$ for
  $j = 0, \dots, N$, its superfactorial determinant, and existence/uniqueness of the
  degree-$\le N$ interpolant.
- Rescaled $[a, b]$ Gauss–Legendre nodes and weights instantiated from
  `Quadrature.gaussLegendreUnitRule`, polynomial exactness, weight positivity, and discretization
  of Fredholm determinants via `ProbabilityTheory.measureFredholmDet`, symmetric similarity
  $\det(I + \lambda W K) = \det(I + \lambda \sqrt{W} K \sqrt{W})$ over `ℝ` and `ℂ`, and the
  discrete Fredholm alternative.

All declarations are proved using standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20929

open Filter MeasureTheory Topology
open scoped BigOperators Matrix Polynomial

/-! ### 1. Thermal Counting Function and Incomplete Fermi–Dirac Integral -/

/-- The thermal Tonks–Girardeau rapidity counting function
$(L / (2\pi)) \int_{-\infty}^{\mu} (1 + e^{\beta(\lambda^2 - \eta)})^{-1}\,d\lambda$. -/
def thermalCountingFn (L beta eta mu : ℝ) : ℝ :=
  (L / (2 * Real.pi)) * ∫ lam in Set.Iic mu, 1 / (1 + Real.exp (beta * (lam ^ 2 - eta)))

/-- Unapplied defining equation for `thermalCountingFn`. -/
theorem thermalCountingFn_def :
    thermalCountingFn = fun L beta eta mu ↦ (L / (2 * Real.pi)) *
      ∫ lam in Set.Iic mu, 1 / (1 + Real.exp (beta * (lam ^ 2 - eta))) := by
  ext L beta eta mu; simp [thermalCountingFn]

/-- Evaluation of `thermalCountingFn`. -/
@[simp] theorem thermalCountingFn_apply (L beta eta mu : ℝ) :
    thermalCountingFn L beta eta mu = (L / (2 * Real.pi)) *
      ∫ lam in Set.Iic mu, 1 / (1 + Real.exp (beta * (lam ^ 2 - eta))) := by
  simp [thermalCountingFn]

/-- The incomplete Fermi–Dirac energy integral
$\int_{E_0}^{\infty} E^{-1/2} / (1 + e^{E - \beta\eta})\,dE$. -/
def energyIncompleteFermiDirac (beta eta E₀ : ℝ) : ℝ :=
  ∫ E in Set.Ici E₀, E ^ (-(1 / 2 : ℝ)) / (1 + Real.exp (E - beta * eta))

/-- Unapplied defining equation for `energyIncompleteFermiDirac`. -/
theorem energyIncompleteFermiDirac_def :
    energyIncompleteFermiDirac = fun beta eta E₀ ↦
      ∫ E in Set.Ici E₀, E ^ (-(1 / 2 : ℝ)) / (1 + Real.exp (E - beta * eta)) := by
  ext beta eta E₀; simp [energyIncompleteFermiDirac]

/-- Evaluation of `energyIncompleteFermiDirac`. -/
@[simp] theorem energyIncompleteFermiDirac_apply (beta eta E₀ : ℝ) :
    energyIncompleteFermiDirac beta eta E₀ =
      ∫ E in Set.Ici E₀, E ^ (-(1 / 2 : ℝ)) / (1 + Real.exp (E - beta * eta)) := by
  simp [energyIncompleteFermiDirac]

/-- The counting integrand equals $2\pi$ times `tonksGirardeauParticleDensity`. -/
theorem countingIntegrand_eq_two_pi_mul_density (beta eta lam : ℝ) :
    1 / (1 + Real.exp (beta * (lam ^ 2 - eta))) =
      2 * Real.pi * tonksGirardeauParticleDensity beta eta lam := by
  rw [tonksGirardeauParticleDensity_apply]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp : 1 + Real.exp (beta * (lam ^ 2 - eta)) ≠ 0 := by positivity
  field_simp [hpi, hexp]

/-- Expresses `thermalCountingFn` as $L \int_{-\infty}^{\mu} \rho(\lambda)\,d\lambda$. -/
theorem thermalCountingFn_eq_integral_density (L beta eta mu : ℝ) :
    thermalCountingFn L beta eta mu =
      L * ∫ lam in Set.Iic mu, tonksGirardeauParticleDensity beta eta lam := by
  rw [thermalCountingFn_apply]
  simp_rw [countingIntegrand_eq_two_pi_mul_density, MeasureTheory.integral_const_mul]
  field_simp [Real.pi_ne_zero]

/-- Global integrability of the thermal counting integrand on $\mathbb{R}$ for $\beta > 0$. -/
theorem integrableOn_countingIntegrand {beta : ℝ} (hbeta : 0 < beta) (eta : ℝ) :
    Integrable (fun lam : ℝ ↦ 1 / (1 + Real.exp (beta * (lam ^ 2 - eta)))) := by
  have heq : (fun lam : ℝ ↦ 1 / (1 + Real.exp (beta * (lam ^ 2 - eta)))) =
      fun lam ↦ 2 * Real.pi * tonksGirardeauParticleDensity beta eta lam :=
    funext (countingIntegrand_eq_two_pi_mul_density beta eta)
  rw [heq]
  exact (integrable_tonksGirardeauParticleDensity hbeta eta).const_mul (2 * Real.pi)

/-- Integrability of the incomplete Fermi–Dirac integrand on $(0, \infty)$. -/
theorem integrableOn_energyFermiDirac (beta eta : ℝ) :
    IntegrableOn
      (fun E : ℝ ↦ E ^ (-(1 / 2 : ℝ)) / (1 + Real.exp (E - beta * eta))) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun E ↦ E ^ (-(1 / 2 : ℝ)) / (1 + Real.exp (E - beta * eta))
  have hf_meas : Measurable f := (measurable_id.pow_const _).div
    (measurable_const.add
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).measurable)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1), integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hrpow : IntegrableOn (fun E : ℝ ↦ E ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine hrpow.mono' hf_meas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with E hE
    have hpow0 : 0 ≤ E ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hE.1.le _
    rw [Real.norm_of_nonneg (div_nonneg hpow0 (by positivity))]
    exact div_le_self hpow0 (by linarith [Real.exp_pos (E - beta * eta)])
  · have hexp :
        IntegrableOn (fun E : ℝ ↦ Real.exp (beta * eta) * Real.exp (-E)) (Set.Ioi 1) :=
      (integrableOn_exp_neg_Ioi 1).const_mul (Real.exp (beta * eta))
    refine hexp.mono' hf_meas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    have hpow0 : 0 ≤ E ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg (by linarith [show (1 : ℝ) < E from hE]) _
    have hpow1 : E ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (show (1 : ℝ) ≤ E from hE.le) (by norm_num)
    rw [Real.norm_of_nonneg (div_nonneg hpow0 (by positivity))]
    calc E ^ (-(1 / 2 : ℝ)) / (1 + Real.exp (E - beta * eta))
        ≤ 1 / Real.exp (E - beta * eta) :=
          div_le_div₀ (by positivity) hpow1 (Real.exp_pos _) (by linarith)
      _ = Real.exp (beta * eta) * Real.exp (-E) := by
          rw [one_div, ← Real.exp_neg, show -(E - beta * eta) = beta * eta + (-E) by ring,
            Real.exp_add]

/-- Integrability of the incomplete Fermi–Dirac integrand on `[E₀, ∞)` for `0 ≤ E₀`. -/
theorem integrableOn_energyFermiDirac_Ici (beta eta : ℝ) {E₀ : ℝ} (hE₀ : 0 ≤ E₀) :
    IntegrableOn
      (fun E : ℝ ↦ E ^ (-(1 / 2 : ℝ)) / (1 + Real.exp (E - beta * eta))) (Set.Ici E₀) :=
  ((integrableOn_energyFermiDirac beta eta).congr_set_ae Ioi_ae_eq_Ici.symm).mono_set
    (Set.Ici_subset_Ici.mpr hE₀)

/-- Nonpositive half-line change of variables $\lambda \mapsto E = \beta \lambda^2$ for
$\beta > 0$ and $\mu \le 0$. -/
theorem integral_counting_nonpos {beta : ℝ} (hbeta : 0 < beta) (eta : ℝ)
    {mu : ℝ} (hmu : mu ≤ 0) :
    ∫ lam in Set.Iic mu, 1 / (1 + Real.exp (beta * (lam ^ 2 - eta))) =
      (1 / (2 * Real.sqrt beta)) * energyIncompleteFermiDirac beta eta (beta * mu ^ 2) := by
  let φ : ℝ → ℝ := fun lam ↦ beta * lam ^ 2
  let φ' : ℝ → ℝ := fun lam ↦ 2 * beta * lam
  let g : ℝ → ℝ := fun E ↦ E ^ (-(1 / 2 : ℝ)) / (1 + Real.exp (E - beta * eta))
  have himg : φ '' Set.Iio mu = Set.Ioi (beta * mu ^ 2) := by
    ext E; simp only [Set.mem_image, Set.mem_Iio, Set.mem_Ioi, φ]
    refine ⟨fun ⟨lam, hlam, hE⟩ ↦ hE ▸ mul_lt_mul_of_pos_left (by nlinarith) hbeta, fun hE ↦ ?_⟩
    have hEpos : 0 < E := lt_of_le_of_lt (mul_nonneg hbeta.le (sq_nonneg mu)) hE
    refine ⟨-Real.sqrt (E / beta), ?_, ?_⟩
    · have hsq_lt : (-mu) ^ 2 < E / beta := by rw [neg_sq, lt_div_iff₀ hbeta]; linarith
      linarith [Real.lt_sqrt_of_sq_lt hsq_lt]
    · rw [neg_sq, Real.sq_sqrt (div_nonneg hEpos.le hbeta.le), mul_div_cancel₀ _ hbeta.ne']
  have hinj : Set.InjOn φ (Set.Iio mu) := fun x hx y hy hxy ↦ by
    have hsq : x ^ 2 = y ^ 2 := mul_left_cancel₀ hbeta.ne' hxy
    nlinarith [lt_of_lt_of_le (Set.mem_Iio.mp hx) hmu, lt_of_lt_of_le (Set.mem_Iio.mp hy) hmu]
  have hderiv : ∀ lam ∈ Set.Iio mu, HasDerivWithinAt φ (φ' lam) (Set.Iio mu) lam := fun lam _ ↦ by
    have hd : HasDerivAt φ (beta * (2 * lam ^ 1)) lam := (hasDerivAt_pow 2 lam).const_mul beta
    rw [show beta * (2 * lam ^ 1) = φ' lam by simp [φ']; ring] at hd
    exact hd.hasDerivWithinAt
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Iio hderiv hinj g
  rw [himg] at hchg
  have hcongr : Set.EqOn (fun lam ↦ |φ' lam| • g (φ lam))
      (fun lam ↦ (2 * Real.sqrt beta) * (1 / (1 + Real.exp (beta * (lam ^ 2 - eta)))))
      (Set.Iio mu) := by
    intro lam hlam
    have hlam0 : lam < 0 := lt_of_lt_of_le (Set.mem_Iio.mp hlam) hmu
    have habs : |φ' lam| = 2 * beta * (-lam) := by
      rw [abs_of_neg (by dsimp [φ']; nlinarith)]; dsimp [φ']; ring
    have hrpow : (φ lam) ^ (-(1 / 2 : ℝ)) = (Real.sqrt beta * (-lam))⁻¹ := by
      rw [Real.rpow_neg (mul_pos hbeta (sq_pos_of_ne_zero hlam0.ne)).le, ← Real.sqrt_eq_rpow]
      congr 1; rw [Real.sqrt_mul hbeta.le, Real.sqrt_sq_eq_abs, abs_of_neg hlam0]
    have hfactor : |φ' lam| * (φ lam) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt beta := by
      have hdiv : beta / Real.sqrt beta = Real.sqrt beta := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hbeta).ne', Real.mul_self_sqrt hbeta.le]
      rw [habs, hrpow]
      calc (2 * beta * -lam) * (Real.sqrt beta * -lam)⁻¹
          = 2 * (beta / Real.sqrt beta) * (-lam * (-lam)⁻¹) := by ring
        _ = 2 * Real.sqrt beta := by rw [hdiv, mul_inv_cancel₀ (neg_pos.mpr hlam0).ne', mul_one]
    have hexp : φ lam - beta * eta = beta * (lam ^ 2 - eta) := by dsimp [φ]; ring
    simp only [smul_eq_mul, g]; rw [← mul_div_assoc, hfactor, hexp]; ring
  rw [setIntegral_congr_fun measurableSet_Iio hcongr, integral_const_mul,
    ← integral_Ici_eq_integral_Ioi] at hchg
  rw [energyIncompleteFermiDirac_apply, integral_Iic_eq_integral_Iio]
  change _ = (1 / (2 * Real.sqrt beta)) * ∫ E in Set.Ici (beta * mu ^ 2), g E
  rw [hchg]
  have hsqrt_ne : 2 * Real.sqrt beta ≠ 0 := by positivity
  field_simp [hsqrt_ne]

/-- Half-line identity at $\mu = 0$ for the thermal counting integral. -/
theorem integral_counting_halfLine {beta : ℝ} (hbeta : 0 < beta) (eta : ℝ) :
    ∫ lam in Set.Iic (0 : ℝ), 1 / (1 + Real.exp (beta * (lam ^ 2 - eta))) =
      (1 / (2 * Real.sqrt beta)) * energyIncompleteFermiDirac beta eta 0 := by
  simpa using integral_counting_nonpos hbeta eta (le_refl (0 : ℝ))

private lemma setIntegral_Ioi_eq_Iic_of_even {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x) (c : ℝ) :
    ∫ x in Set.Ioi c, f x = ∫ x in Set.Iic (-c), f x := by
  have himg : (fun x : ℝ ↦ -x) '' Set.Iio (-c) = Set.Ioi c := by
    ext y; simp only [Set.mem_image, Set.mem_Iio, Set.mem_Ioi]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by linarith, fun hy ↦ ⟨-y, by linarith, neg_neg y⟩⟩
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Iio (a := -c)) (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt)
    neg_injective.injOn f
  rw [himg] at hchg; simp only [abs_neg, abs_one, one_smul] at hchg
  rw [hchg, integral_Iic_eq_integral_Iio]
  exact setIntegral_congr_fun measurableSet_Iio fun x _ ↦ heven x

/-- Nonnegative chemical-potential change of variables for $\beta > 0$ and $\mu \ge 0$, splitting
at $\lambda = 0$. -/
theorem integral_counting_nonneg {beta : ℝ} (hbeta : 0 < beta) (eta : ℝ)
    {mu : ℝ} (hmu : 0 ≤ mu) :
    ∫ lam in Set.Iic mu, 1 / (1 + Real.exp (beta * (lam ^ 2 - eta))) =
      (1 / (2 * Real.sqrt beta)) *
        (2 * energyIncompleteFermiDirac beta eta 0 -
          energyIncompleteFermiDirac beta eta (beta * mu ^ 2)) := by
  let f : ℝ → ℝ := fun lam ↦ 1 / (1 + Real.exp (beta * (lam ^ 2 - eta)))
  have hf : Integrable f := integrableOn_countingIntegrand hbeta eta
  have heven : ∀ x : ℝ, f (-x) = f x := fun x ↦ by simp [f]
  have h0 := intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn (b := (0 : ℝ))
  have hmu_eq := intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn (b := mu)
  rw [setIntegral_Ioi_eq_Iic_of_even heven 0, neg_zero] at h0
  rw [setIntegral_Ioi_eq_Iic_of_even heven mu] at hmu_eq
  have hsplit : ∫ lam in Set.Iic mu, f lam =
      2 * (∫ lam in Set.Iic (0 : ℝ), f lam) - ∫ lam in Set.Iic (-mu), f lam := by linarith
  have hhalf := integral_counting_halfLine hbeta eta
  have hneg := integral_counting_nonpos hbeta eta (neg_nonpos.mpr hmu)
  rw [neg_sq] at hneg
  change ∫ lam in Set.Iic mu, f lam = _
  rw [hsplit, hhalf, hneg]; ring

/-- Repaired thermal counting integral formula in terms of the incomplete Fermi–Dirac integral for
$\beta > 0$ and $\mu \le 0$. -/
theorem thermalCountingFn_eq_energy_nonpos (L : ℝ) {beta : ℝ} (hbeta : 0 < beta) (eta : ℝ)
    {mu : ℝ} (hmu : mu ≤ 0) :
    thermalCountingFn L beta eta mu =
      (L / (4 * Real.pi * Real.sqrt beta)) *
        energyIncompleteFermiDirac beta eta (beta * mu ^ 2) := by
  rw [thermalCountingFn_apply, integral_counting_nonpos hbeta eta hmu]
  have hsqrt : Real.sqrt beta ≠ 0 := (Real.sqrt_pos.mpr hbeta).ne'
  field_simp [Real.pi_ne_zero, hsqrt]; ring

/-- Repaired thermal counting integral formula in terms of the incomplete Fermi–Dirac integral for
$\beta > 0$ and $\mu \ge 0$, splitting at $\lambda = 0$. -/
theorem thermalCountingFn_eq_energy_nonneg (L : ℝ) {beta : ℝ} (hbeta : 0 < beta) (eta : ℝ)
    {mu : ℝ} (hmu : 0 ≤ mu) :
    thermalCountingFn L beta eta mu =
      (L / (4 * Real.pi * Real.sqrt beta)) *
        (2 * energyIncompleteFermiDirac beta eta 0 -
          energyIncompleteFermiDirac beta eta (beta * mu ^ 2)) := by
  rw [thermalCountingFn_apply, integral_counting_nonneg hbeta eta hmu]
  have hsqrt : Real.sqrt beta ≠ 0 := (Real.sqrt_pos.mpr hbeta).ne'
  field_simp [Real.pi_ne_zero, hsqrt]; ring

/-- The incomplete Fermi–Dirac integral of order $-1/2$,
$\mathrm{F}_{-1/2}(x, b) = \Gamma(1/2)^{-1} \int_b^{\infty} E^{-1/2} / (1 + e^{E - x})\,dE$. -/
def incompleteFermiDiracNegHalf (x b : ℝ) : ℝ :=
  (Real.Gamma (1 / 2 : ℝ))⁻¹ *
    ∫ E in Set.Ici b, E ^ (-(1 / 2 : ℝ)) / (1 + Real.exp (E - x))

/-- Unapplied defining equation for `incompleteFermiDiracNegHalf`. -/
theorem incompleteFermiDiracNegHalf_def :
    incompleteFermiDiracNegHalf = fun x b ↦
      (Real.Gamma (1 / 2 : ℝ))⁻¹ *
        ∫ E in Set.Ici b, E ^ (-(1 / 2 : ℝ)) / (1 + Real.exp (E - x)) := by
  ext x b; simp [incompleteFermiDiracNegHalf]

/-- Evaluation of `incompleteFermiDiracNegHalf`. -/
@[simp] theorem incompleteFermiDiracNegHalf_apply (x b : ℝ) :
    incompleteFermiDiracNegHalf x b = (Real.Gamma (1 / 2 : ℝ))⁻¹ *
      ∫ E in Set.Ici b, E ^ (-(1 / 2 : ℝ)) / (1 + Real.exp (E - x)) := by
  simp [incompleteFermiDiracNegHalf]

/-- Expression of `incompleteFermiDiracNegHalf` via $(\sqrt{\pi})^{-1}$ using
$\Gamma(1/2) = \sqrt{\pi}$. -/
theorem incompleteFermiDiracNegHalf_eq_div_sqrt_pi (x b : ℝ) :
    incompleteFermiDiracNegHalf x b = (Real.sqrt Real.pi)⁻¹ *
      ∫ E in Set.Ici b, E ^ (-(1 / 2 : ℝ)) / (1 + Real.exp (E - x)) := by
  rw [incompleteFermiDiracNegHalf_apply, Real.Gamma_one_half_eq]

/-- Relation between `incompleteFermiDiracNegHalf` and `energyIncompleteFermiDirac`. -/
theorem incompleteFermiDiracNegHalf_eq_inv_sqrt_pi_mul_energy (beta eta E₀ : ℝ) :
    incompleteFermiDiracNegHalf (beta * eta) E₀ =
      (Real.sqrt Real.pi)⁻¹ * energyIncompleteFermiDirac beta eta E₀ := by
  rw [incompleteFermiDiracNegHalf_eq_div_sqrt_pi, energyIncompleteFermiDirac_apply]

/-- Strict positivity of `incompleteFermiDiracNegHalf x b` for all `b ≥ 0`. -/
theorem incompleteFermiDiracNegHalf_pos (x : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    0 < incompleteFermiDiracNegHalf x b := by
  rw [incompleteFermiDiracNegHalf_eq_div_sqrt_pi]
  refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) ?_
  let g : ℝ → ℝ := fun E ↦ E ^ (-(1 / 2 : ℝ)) / (1 + Real.exp (E - x))
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ici b)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with E hE
    exact div_nonneg (Real.rpow_nonneg (hb.trans hE) _) (by positivity)
  have hg_int : IntegrableOn g (Set.Ici b) := by
    simpa [g] using integrableOn_energyFermiDirac_Ici 1 x hb
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hg_nonneg hg_int]
  have hsub : Set.Ioi (max b 0) ⊆ Function.support g ∩ Set.Ici b := by
    intro E hE
    have hEb : b < E := lt_of_le_of_lt (le_max_left b 0) hE
    have hE0 : 0 < E := lt_of_le_of_lt (le_max_right b 0) hE
    have hgpos : 0 < g E := div_pos (Real.rpow_pos_of_pos hE0 _) (by positivity)
    exact ⟨hgpos.ne', hEb.le⟩
  calc (0 : ENNReal) < volume (Set.Ioi (max b 0)) := by
        rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
    _ ≤ volume (Function.support g ∩ Set.Ici b) := measure_mono hsub

/-- Repaired thermal counting integral in terms of `incompleteFermiDiracNegHalf` for
$\beta > 0$ and $\mu \le 0$. -/
theorem thermalCountingFn_eq_incompleteFermiDiracNegHalf_nonpos (L : ℝ) {beta : ℝ}
    (hbeta : 0 < beta) (eta : ℝ) {mu : ℝ} (hmu : mu ≤ 0) :
    thermalCountingFn L beta eta mu =
      (L / (4 * Real.sqrt (Real.pi * beta))) *
        incompleteFermiDiracNegHalf (beta * eta) (beta * mu ^ 2) := by
  rw [thermalCountingFn_eq_energy_nonpos L hbeta eta hmu,
    incompleteFermiDiracNegHalf_eq_inv_sqrt_pi_mul_energy, Real.sqrt_mul Real.pi_pos.le]
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hpi_s : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hb_s : Real.sqrt beta ≠ 0 := (Real.sqrt_pos.mpr hbeta).ne'
  field_simp [Real.pi_ne_zero, hpi_s, hb_s]
  rw [hsq]; ring

/-- Repaired thermal counting integral in terms of `incompleteFermiDiracNegHalf` for
$\beta > 0$ and $\mu \ge 0$, splitting at $\lambda = 0$. -/
theorem thermalCountingFn_eq_incompleteFermiDiracNegHalf_nonneg (L : ℝ) {beta : ℝ}
    (hbeta : 0 < beta) (eta : ℝ) {mu : ℝ} (hmu : 0 ≤ mu) :
    thermalCountingFn L beta eta mu =
      (L / (4 * Real.sqrt (Real.pi * beta))) *
        (2 * incompleteFermiDiracNegHalf (beta * eta) 0 -
          incompleteFermiDiracNegHalf (beta * eta) (beta * mu ^ 2)) := by
  rw [thermalCountingFn_eq_energy_nonneg L hbeta eta hmu,
    incompleteFermiDiracNegHalf_eq_inv_sqrt_pi_mul_energy beta eta 0,
    incompleteFermiDiracNegHalf_eq_inv_sqrt_pi_mul_energy]
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hpi_s : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hb_s : Real.sqrt beta ≠ 0 := (Real.sqrt_pos.mpr hbeta).ne'
  rw [Real.sqrt_mul Real.pi_pos.le]
  field_simp [Real.pi_ne_zero, hpi_s, hb_s]
  rw [hsq]; ring

/-! ### 2. Polynomial Interpolation and Counting-Node Vandermonde System -/

/-- The $(N+1) \times (N+1)$ Vandermonde matrix at the integer counting nodes $0, 1, \dots, N$. -/
def countingVandermonde (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.vandermonde (fun j : Fin (N + 1) ↦ (j.1 : ℝ))

/-- Unapplied defining equation for `countingVandermonde`. -/
theorem countingVandermonde_def :
    countingVandermonde =
      fun N ↦ Matrix.vandermonde (fun j : Fin (N + 1) ↦ (j.1 : ℝ)) := by
  ext N i j; simp [countingVandermonde]

/-- Evaluation of the entries of `countingVandermonde`. -/
@[simp] theorem countingVandermonde_apply (N : ℕ) (i j : Fin (N + 1)) :
    countingVandermonde N i j = (i.1 : ℝ) ^ j.1 := by simp [countingVandermonde]

/-- Polynomial $P_N(x) = \sum_{l = 0}^N a_l x^l$ constructed from coefficients
`a : Fin (N + 1) → ℝ`. -/
def polyFromCoeffs {N : ℕ} (a : Fin (N + 1) → ℝ) : Polynomial ℝ :=
  ∑ l : Fin (N + 1), Polynomial.C (a l) * Polynomial.X ^ l.1

/-- Unapplied defining equation for `polyFromCoeffs`. -/
theorem polyFromCoeffs_def (N : ℕ) :
    (polyFromCoeffs (N := N)) =
      fun a ↦ ∑ l : Fin (N + 1), Polynomial.C (a l) * Polynomial.X ^ l.1 := by
  ext a n; simp [polyFromCoeffs]

/-- Evaluation of `polyFromCoeffs` at any scalar $z \in \mathbb{R}$. -/
@[simp] theorem polyFromCoeffs_eval {N : ℕ} (a : Fin (N + 1) → ℝ) (z : ℝ) :
    (polyFromCoeffs a).eval z = ∑ l : Fin (N + 1), a l * z ^ l.1 := by
  simp [polyFromCoeffs, Polynomial.eval_finsetSum]

/-- Every coefficient vector of length $N + 1$ yields a polynomial of `natDegree` at most $N$. -/
theorem polyFromCoeffs_natDegree_le {N : ℕ} (a : Fin (N + 1) → ℝ) :
    (polyFromCoeffs a).natDegree ≤ N := by
  rw [polyFromCoeffs]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ ↦
    (Polynomial.natDegree_C_mul_X_pow_le (a l) l.1).trans (Nat.le_of_lt_succ l.2)

/-- Matrix-vector product of `Matrix.vandermonde x` with `a` equals polynomial evaluation at the
nodes `x i`. -/
theorem vandermonde_mulVec_eq_eval {N : ℕ} (x a : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (Matrix.vandermonde x *ᵥ a) i = (polyFromCoeffs a).eval (x i) := by
  rw [Matrix.mulVec, dotProduct, polyFromCoeffs_eval]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [mul_comm]

/-- Matrix-vector product of `countingVandermonde N` with `a` evaluates `polyFromCoeffs a` at the
integer counting nodes $0, 1, \dots, N$. -/
theorem countingVandermonde_mulVec_eq_eval {N : ℕ} (a : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (countingVandermonde N *ᵥ a) i = (polyFromCoeffs a).eval (i.1 : ℝ) :=
  vandermonde_mulVec_eq_eval _ a i

/-- Determinant of `countingVandermonde N` equals the superfactorial $\prod_{k=0}^N k!$. -/
theorem countingVandermonde_det (N : ℕ) :
    (countingVandermonde N).det = (Nat.superFactorial N : ℝ) := by
  simpa [countingVandermonde] using Matrix.det_vandermonde_id_eq_superFactorial (R := ℝ) N

/-- Nonsingularity of the counting-node Vandermonde matrix for every $N \in \mathbb{N}$. -/
theorem countingVandermonde_det_ne_zero (N : ℕ) : (countingVandermonde N).det ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr (Nat.cast_injective.comp Fin.val_injective)

/-- Explicit Vandermonde solution for polynomial interpolation at injective nodes `x`. -/
theorem interpPoly_vandermonde_eq {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Function.Injective x) (y : Fin (N + 1) → ℝ) :
    let P := polyFromCoeffs ((Matrix.vandermonde x)⁻¹ *ᵥ y)
    (P.natDegree ≤ N ∧ ∀ j : Fin (N + 1), P.eval (x j) = y j) ∧
      ∀ Q : Polynomial ℝ,
        Q.natDegree ≤ N → (∀ j : Fin (N + 1), Q.eval (x j) = y j) → Q = P := by
  intro P
  have hunit : IsUnit (Matrix.vandermonde x).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
  have hP : P.natDegree ≤ N ∧ ∀ j : Fin (N + 1), P.eval (x j) = y j := by
    refine ⟨polyFromCoeffs_natDegree_le _, fun j ↦ ?_⟩
    dsimp only [P]
    rw [← vandermonde_mulVec_eq_eval, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  refine ⟨hP, fun Q hQdeg hQeval ↦ Polynomial.eq_of_natDegree_lt_card_of_eval_eq Q P hx
    (fun j ↦ (hQeval j).trans (hP.2 j).symm) ?_⟩
  rw [Fintype.card_fin]; exact Nat.lt_succ_of_le (max_le hQdeg hP.1)

/-- Existence and uniqueness of the degree-$\le N$ interpolating polynomial at injective nodes
`x`. -/
theorem existsUnique_interpPoly_vandermonde {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Function.Injective x) (y : Fin (N + 1) → ℝ) :
    ∃! P : Polynomial ℝ, P.natDegree ≤ N ∧ ∀ j : Fin (N + 1), P.eval (x j) = y j :=
  have h := interpPoly_vandermonde_eq hx y
  ⟨_, h.1, fun Q ⟨hQdeg, hQeval⟩ ↦ h.2 Q hQdeg hQeval⟩

/-- Explicit Vandermonde solution for polynomial interpolation at the counting nodes
$(j, \mu_j)$ for $j = 0, \dots, N$. -/
theorem interpPoly_counting_eq (N : ℕ) (mu : Fin (N + 1) → ℝ) :
    let P := polyFromCoeffs ((countingVandermonde N)⁻¹ *ᵥ mu)
    (P.natDegree ≤ N ∧ ∀ j : Fin (N + 1), P.eval (j.1 : ℝ) = mu j) ∧
      ∀ Q : Polynomial ℝ,
        Q.natDegree ≤ N → (∀ j : Fin (N + 1), Q.eval (j.1 : ℝ) = mu j) → Q = P := by
  have hinj : Function.Injective (fun j : Fin (N + 1) ↦ (j.1 : ℝ)) :=
    Nat.cast_injective.comp Fin.val_injective
  simpa [countingVandermonde] using interpPoly_vandermonde_eq hinj mu

/-- Existence and uniqueness of the interpolating polynomial $P_N(x) = \sum_{l=0}^N a_l x^l$ of
degree at most $N$ through $(0, \mu_0), \dots, (N, \mu_N)$. -/
theorem existsUnique_interpPoly_counting (N : ℕ) (mu : Fin (N + 1) → ℝ) :
    ∃! P : Polynomial ℝ, P.natDegree ≤ N ∧ ∀ j : Fin (N + 1), P.eval (j.1 : ℝ) = mu j :=
  have h := interpPoly_counting_eq N mu
  ⟨_, h.1, fun Q ⟨hQdeg, hQeval⟩ ↦ h.2 Q hQdeg hQeval⟩

/-! ### 3. Fredholm Determinant Quadrature and Symmetric Similarity -/

private lemma diagonal_sqrt_mul_self {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * Matrix.diagonal (fun i ↦ Real.sqrt (w i)) =
      Matrix.diagonal w := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i; exact Real.mul_self_sqrt (hw i)

private lemma diagonal_sqrt_mul_self_complex {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    Matrix.diagonal (fun i ↦ (Real.sqrt (w i) : ℂ)) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (w i) : ℂ)) =
      Matrix.diagonal (fun i ↦ (w i : ℂ)) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw i)]

private lemma det_one_add_sq_mul_eq_conj {R : Type*} [CommRing R] {N : ℕ}
    (lam : R) (D W K : Matrix (Fin N) (Fin N) R) (hDD : D * D = W) :
    (1 + lam • (W * K)).det = (1 + lam • (D * K * D)).det := by
  calc (1 + lam • (W * K)).det
      = (1 + (lam • D) * (D * K)).det := by rw [← hDD, Matrix.mul_assoc, smul_mul_assoc]
    _ = (1 + (D * K) * (lam • D)).det := Matrix.det_one_add_mul_comm _ _
    _ = (1 + lam • (D * K * D)).det := by rw [Matrix.mul_smul, Matrix.mul_assoc]

private lemma det_one_add_mul_sq_eq_conj {R : Type*} [CommRing R] {N : ℕ}
    (lam : R) (D W K : Matrix (Fin N) (Fin N) R) (hDD : D * D = W) :
    (1 + lam • (K * W)).det = (1 + lam • (D * K * D)).det := by
  calc (1 + lam • (K * W)).det
      = (1 + (lam • (K * D)) * D).det := by rw [← hDD, ← Matrix.mul_assoc, smul_mul_assoc]
    _ = (1 + D * (lam • (K * D))).det := Matrix.det_one_add_mul_comm _ _
    _ = (1 + lam • (D * K * D)).det := by rw [Matrix.mul_smul, Matrix.mul_assoc]

/-- Symmetric similarity $\det(I + \lambda W K) = \det(I + \lambda D K D)$ over `ℝ`. -/
theorem det_one_add_diag_mul_eq_sqrt_conj {N : ℕ} (lam : ℝ) (K : Matrix (Fin N) (Fin N) ℝ)
    {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (1 + lam • (Matrix.diagonal w * K)).det =
      (1 + lam • (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * K *
        Matrix.diagonal (fun i ↦ Real.sqrt (w i)))).det :=
  det_one_add_sq_mul_eq_conj lam _ _ K (diagonal_sqrt_mul_self hw)

/-- Symmetric similarity $\det(I + \lambda K W) = \det(I + \lambda D K D)$ over `ℝ`. -/
theorem det_one_add_mul_diag_eq_sqrt_conj {N : ℕ} (lam : ℝ) (K : Matrix (Fin N) (Fin N) ℝ)
    {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (1 + lam • (K * Matrix.diagonal w)).det =
      (1 + lam • (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * K *
        Matrix.diagonal (fun i ↦ Real.sqrt (w i)))).det :=
  det_one_add_mul_sq_eq_conj lam _ _ K (diagonal_sqrt_mul_self hw)

/-- Symmetric similarity $\det(I + \lambda W K) = \det(I + \lambda D K D)$ over `ℂ`. -/
theorem det_one_add_diag_mul_eq_sqrt_conj_complex {N : ℕ} (lam : ℂ)
    (K : Matrix (Fin N) (Fin N) ℂ) {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (1 + lam • (Matrix.diagonal (fun i ↦ (w i : ℂ)) * K)).det =
      (1 + lam • (Matrix.diagonal (fun i ↦ (Real.sqrt (w i) : ℂ)) * K *
        Matrix.diagonal (fun i ↦ (Real.sqrt (w i) : ℂ)))).det :=
  det_one_add_sq_mul_eq_conj lam _ _ K (diagonal_sqrt_mul_self_complex hw)

/-- Symmetric similarity $\det(I + \lambda K W) = \det(I + \lambda D K D)$ over `ℂ`. -/
theorem det_one_add_mul_diag_eq_sqrt_conj_complex {N : ℕ} (lam : ℂ)
    (K : Matrix (Fin N) (Fin N) ℂ) {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (1 + lam • (K * Matrix.diagonal (fun i ↦ (w i : ℂ)))).det =
      (1 + lam • (Matrix.diagonal (fun i ↦ (Real.sqrt (w i) : ℂ)) * K *
        Matrix.diagonal (fun i ↦ (Real.sqrt (w i) : ℂ)))).det :=
  det_one_add_mul_sq_eq_conj lam _ _ K (diagonal_sqrt_mul_self_complex hw)

/-- Scaling property of the $k$-th Fredholm integral term under scalar multiplication. -/
theorem measureFredholmTerm_smul {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ)
    (K : α → α → ℝ) (k : ℕ) :
    ProbabilityTheory.measureFredholmTerm μ (fun x y ↦ c * K x y) k =
      c ^ k * ProbabilityTheory.measureFredholmTerm μ K k := by
  rw [ProbabilityTheory.measureFredholmTerm_def, ProbabilityTheory.measureFredholmTerm_def]
  have hdet : ∀ x : Fin k → α,
      (Matrix.of fun i j : Fin k ↦ c * K (x i) (x j)).det =
        c ^ k * (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det := fun x ↦ by
    change (c • Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det = _
    rw [Matrix.det_smul, Fintype.card_fin]
  simp_rw [hdet, integral_const_mul]

/-- Series expansion of $\det(I + \lambda K) = \mathrm{measureFredholmDet}\,\mu\,(-\lambda K)$ in
powers $\lambda^k / k!$. -/
theorem measureFredholmDet_neg_smul {α : Type*} [MeasurableSpace α] (μ : Measure α) (lam : ℝ)
    (K : α → α → ℝ) :
    ProbabilityTheory.measureFredholmDet μ (fun x y ↦ -lam * K x y) =
      ∑' k : ℕ, lam ^ k / (k.factorial : ℝ) * ProbabilityTheory.measureFredholmTerm μ K k := by
  rw [ProbabilityTheory.measureFredholmDet_def]; congr 1; funext k
  rw [measureFredholmTerm_smul]
  have hsign : (-1 : ℝ) ^ k * (-lam) ^ k = lam ^ k := by
    rw [← mul_pow, show (-1 : ℝ) * (-lam) = lam by ring]
  rw [← mul_assoc, div_mul_eq_mul_div, hsign]

/-- Exact evaluation of `ProbabilityTheory.measureFredholmDet` for a step kernel with matrix
$-\lambda K$ on pairwise disjoint finite-measure sets $E_0, \dots, E_{N-1}$. -/
theorem measureFredholmDet_step_add_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {N : ℕ} {E : Fin N → Set α} (hEm : ∀ i, MeasurableSet (E i))
    (hEd : Pairwise (fun i j ↦ Disjoint (E i) (E j))) (hEf : ∀ i, μ (E i) ≠ ⊤)
    (lam : ℝ) (K : Matrix (Fin N) (Fin N) ℝ) :
    ProbabilityTheory.measureFredholmDet μ (ProbabilityTheory.twStepKer E (-lam • K)) =
      (1 + lam • (K * Matrix.diagonal (fun j ↦ (μ (E j)).toReal))).det := by
  rw [ProbabilityTheory.measureFredholmDet_step hEm hEd hEf (-lam • K)]
  congr 1; rw [neg_smul, Matrix.neg_mul, sub_neg_eq_add, smul_mul_assoc]

/-- Symmetric quadrature form of `ProbabilityTheory.measureFredholmDet` for a step kernel on
pairwise disjoint finite-measure sets with weights $w_j = \mu(E_j)$. -/
theorem measureFredholmDet_step_sqrt_symm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {N : ℕ} {E : Fin N → Set α} (hEm : ∀ i, MeasurableSet (E i))
    (hEd : Pairwise (fun i j ↦ Disjoint (E i) (E j))) (hEf : ∀ i, μ (E i) ≠ ⊤)
    (lam : ℝ) (K : Matrix (Fin N) (Fin N) ℝ) :
    ProbabilityTheory.measureFredholmDet μ (ProbabilityTheory.twStepKer E (-lam • K)) =
      (1 + lam • (Matrix.diagonal (fun j ↦ Real.sqrt (μ (E j)).toReal) * K *
        Matrix.diagonal (fun j ↦ Real.sqrt (μ (E j)).toReal))).det := by
  rw [measureFredholmDet_step_add_smul hEm hEd hEf lam K]
  exact det_one_add_mul_diag_eq_sqrt_conj lam K (fun _ ↦ ENNReal.toReal_nonneg)

private lemma det_ne_zero_iff_forall_existsUnique_mulVec {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) :
    A.det ≠ 0 ↔ ∀ f : Fin N → ℝ, ∃! g : Fin N → ℝ, A *ᵥ g = f := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  refine ⟨fun hA f ↦ ?_, fun huniq ↦
    Matrix.mulVec_surjective_iff_isUnit.mp fun f ↦ (huniq f).exists⟩
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine ⟨A⁻¹ *ᵥ f, ?_, fun g hg ↦ ?_⟩
  · dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · dsimp only at hg
    rw [← hg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Discrete Fredholm alternative for $(I + \lambda W K) g = f$ with weights $w_i \ge 0$. -/
theorem fredholmAlternative_leftWeight {N : ℕ} (lam : ℝ) (K : Matrix (Fin N) (Fin N) ℝ)
    {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (1 + lam • (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * K *
      Matrix.diagonal (fun i ↦ Real.sqrt (w i)))).det ≠ 0 ↔
      ∀ f : Fin N → ℝ, ∃! g : Fin N → ℝ, (1 + lam • (Matrix.diagonal w * K)) *ᵥ g = f := by
  rw [← det_one_add_diag_mul_eq_sqrt_conj lam K hw]
  exact det_ne_zero_iff_forall_existsUnique_mulVec _

/-- Discrete Fredholm alternative for $(I + \lambda K W) g = f$ with weights $w_i \ge 0$. -/
theorem fredholmAlternative_rightWeight {N : ℕ} (lam : ℝ) (K : Matrix (Fin N) (Fin N) ℝ)
    {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (1 + lam • (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * K *
      Matrix.diagonal (fun i ↦ Real.sqrt (w i)))).det ≠ 0 ↔
      ∀ f : Fin N → ℝ, ∃! g : Fin N → ℝ, (1 + lam • (K * Matrix.diagonal w)) *ᵥ g = f := by
  rw [← det_one_add_mul_diag_eq_sqrt_conj lam K hw]
  exact det_ne_zero_iff_forall_existsUnique_mulVec _

/-- Componentwise formulation of $(I + \lambda K W) g = f$. -/
theorem quadratureEq_right_iff {N : ℕ} (lam : ℝ) (K : Matrix (Fin N) (Fin N) ℝ)
    (w g f : Fin N → ℝ) :
    (1 + lam • (K * Matrix.diagonal w)) *ᵥ g = f ↔
      ∀ i : Fin N, g i + lam * ∑ j : Fin N, K i j * w j * g j = f i := by
  rw [funext_iff]; refine forall_congr' fun i ↦ ?_
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.mul_diagonal, mul_assoc]

/-! ### 4. Gauss–Legendre Quadrature Discretization -/

/-- Rescaled `(n + 1)`-point Gauss–Legendre quadrature nodes on `[a, b]`. -/
def gaussLegendreNodes (a b : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  a + (b - a) * Quadrature.gaussLegendreUnitNodes n j

/-- Unapplied defining equation for `gaussLegendreNodes`. -/
theorem gaussLegendreNodes_def :
    gaussLegendreNodes =
      fun a b n j ↦ a + (b - a) * Quadrature.gaussLegendreUnitNodes n j := by
  ext a b n j; simp [gaussLegendreNodes]

/-- Evaluation of `gaussLegendreNodes`. -/
@[simp] theorem gaussLegendreNodes_apply (a b : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    gaussLegendreNodes a b n j = a + (b - a) * Quadrature.gaussLegendreUnitNodes n j := by
  simp [gaussLegendreNodes]

/-- Rescaled `(n + 1)`-point Gauss–Legendre quadrature weights on `[a, b]`. -/
def gaussLegendreWeights (a b : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  (b - a) * (Quadrature.gaussLegendreUnitRule n).weights j

/-- Unapplied defining equation for `gaussLegendreWeights`. -/
theorem gaussLegendreWeights_def :
    gaussLegendreWeights =
      fun a b n j ↦ (b - a) * (Quadrature.gaussLegendreUnitRule n).weights j := by
  ext a b n j; simp [gaussLegendreWeights]

/-- Evaluation of `gaussLegendreWeights`. -/
@[simp] theorem gaussLegendreWeights_apply (a b : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    gaussLegendreWeights a b n j = (b - a) * (Quadrature.gaussLegendreUnitRule n).weights j := by
  simp [gaussLegendreWeights]

/-- Strict positivity of rescaled Gauss–Legendre weights on `[a, b]` for `a < b`. -/
theorem gaussLegendreWeights_pos {a b : ℝ} (hab : a < b) (n : ℕ) (j : Fin (n + 1)) :
    0 < gaussLegendreWeights a b n j := by
  have hpos := Quadrature.isPositive_gaussLegendreUnitRule n
  rw [Quadrature.UnitRule.isPositive_iff] at hpos
  rw [gaussLegendreWeights_apply]
  exact mul_pos (sub_pos.mpr hab) (hpos j)

/-- Nonnegativity of rescaled Gauss–Legendre weights on `[a, b]` for `a ≤ b`. -/
theorem gaussLegendreWeights_nonneg {a b : ℝ} (hab : a ≤ b) (n : ℕ) (j : Fin (n + 1)) :
    0 ≤ gaussLegendreWeights a b n j := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [gaussLegendreWeights_apply]
  · exact (gaussLegendreWeights_pos hlt n j).le

/-- Interior membership of rescaled Gauss–Legendre nodes in `(a, b)` for `a < b`. -/
theorem gaussLegendreNodes_mem_Ioo {a b : ℝ} (hab : a < b) (n : ℕ) (j : Fin (n + 1)) :
    gaussLegendreNodes a b n j ∈ Set.Ioo a b := by
  rw [gaussLegendreNodes_apply]
  have hu := Quadrature.gaussLegendreUnitNodes_mem_Ioo n j
  exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩

/-- Strict monotonicity of rescaled Gauss–Legendre nodes on `[a, b]` for `a < b`. -/
theorem strictMono_gaussLegendreNodes {a b : ℝ} (hab : a < b) (n : ℕ) :
    StrictMono (gaussLegendreNodes a b n) := by
  intro i j hij
  rw [gaussLegendreNodes_apply, gaussLegendreNodes_apply]
  exact add_lt_add_right
    (mul_lt_mul_of_pos_left (Quadrature.strictMono_gaussLegendreUnitNodes n hij)
      (sub_pos.mpr hab)) a

/-- Sum of rescaled Gauss–Legendre weights on `[a, b]` equals `b - a`. -/
theorem sum_gaussLegendreWeights (a b : ℝ) (n : ℕ) :
    ∑ j : Fin (n + 1), gaussLegendreWeights a b n j = b - a := by
  simp_rw [gaussLegendreWeights_apply, ← Finset.mul_sum]
  rw [(Quadrature.isExactOfDegree_gaussLegendreUnitRule n).sum_weights, mul_one]

/-- Exactness of `(n + 1)`-point rescaled Gauss–Legendre quadrature on `[a, b]` for all
polynomials of degree at most `2 * n + 1`. -/
theorem gaussLegendre_exact_poly (a b : ℝ) (n : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * n + 1) :
    ∑ j : Fin (n + 1), gaussLegendreWeights a b n j * p.eval (gaussLegendreNodes a b n j) =
      ∫ t in a..b, p.eval t := by
  have hex :=
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule n).evalInterval_poly a (b - a) hp
  rw [Quadrature.UnitRule.evalInterval_apply, add_sub_cancel] at hex
  rw [← hex, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, gaussLegendreWeights_apply, gaussLegendreNodes_apply,
    Quadrature.gaussLegendreUnitRule_nodes, mul_assoc]

/-- Symmetric similarity $\det(I + \lambda W K) = \det(I + \lambda \sqrt{W} K \sqrt{W})$ over
`ℝ` instantiated at Gauss–Legendre weights on `[a, b]`. -/
theorem det_one_add_diag_mul_gaussLegendre_eq_sqrt_conj {a b : ℝ} (hab : a ≤ b) (n : ℕ)
    (lam : ℝ) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (1 + lam • (Matrix.diagonal (gaussLegendreWeights a b n) * K)).det =
      (1 + lam • (Matrix.diagonal (fun j ↦ Real.sqrt (gaussLegendreWeights a b n j)) * K *
        Matrix.diagonal (fun j ↦ Real.sqrt (gaussLegendreWeights a b n j)))).det :=
  det_one_add_diag_mul_eq_sqrt_conj lam K (gaussLegendreWeights_nonneg hab n)

/-- Symmetric similarity $\det(I + \lambda K W) = \det(I + \lambda \sqrt{W} K \sqrt{W})$ over
`ℝ` instantiated at Gauss–Legendre weights on `[a, b]`. -/
theorem det_one_add_mul_diag_gaussLegendre_eq_sqrt_conj {a b : ℝ} (hab : a ≤ b) (n : ℕ)
    (lam : ℝ) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (1 + lam • (K * Matrix.diagonal (gaussLegendreWeights a b n))).det =
      (1 + lam • (Matrix.diagonal (fun j ↦ Real.sqrt (gaussLegendreWeights a b n j)) * K *
        Matrix.diagonal (fun j ↦ Real.sqrt (gaussLegendreWeights a b n j)))).det :=
  det_one_add_mul_diag_eq_sqrt_conj lam K (gaussLegendreWeights_nonneg hab n)

/-- Symmetric similarity $\det(I + \lambda W K) = \det(I + \lambda \sqrt{W} K \sqrt{W})$ over
`ℂ` instantiated at Gauss–Legendre weights on `[a, b]`. -/
theorem det_one_add_diag_mul_gaussLegendre_eq_sqrt_conj_complex {a b : ℝ} (hab : a ≤ b)
    (n : ℕ) (lam : ℂ) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (1 + lam • (Matrix.diagonal (fun j ↦ (gaussLegendreWeights a b n j : ℂ)) * K)).det =
      (1 + lam •
        (Matrix.diagonal (fun j ↦ (Real.sqrt (gaussLegendreWeights a b n j) : ℂ)) * K *
          Matrix.diagonal (fun j ↦ (Real.sqrt (gaussLegendreWeights a b n j) : ℂ)))).det :=
  det_one_add_diag_mul_eq_sqrt_conj_complex lam K (gaussLegendreWeights_nonneg hab n)

/-- Symmetric similarity $\det(I + \lambda K W) = \det(I + \lambda \sqrt{W} K \sqrt{W})$ over
`ℂ` instantiated at Gauss–Legendre weights on `[a, b]`. -/
theorem det_one_add_mul_diag_gaussLegendre_eq_sqrt_conj_complex {a b : ℝ} (hab : a ≤ b)
    (n : ℕ) (lam : ℂ) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (1 + lam • (K * Matrix.diagonal (fun j ↦ (gaussLegendreWeights a b n j : ℂ)))).det =
      (1 + lam •
        (Matrix.diagonal (fun j ↦ (Real.sqrt (gaussLegendreWeights a b n j) : ℂ)) * K *
          Matrix.diagonal (fun j ↦ (Real.sqrt (gaussLegendreWeights a b n j) : ℂ)))).det :=
  det_one_add_mul_diag_eq_sqrt_conj_complex lam K (gaussLegendreWeights_nonneg hab n)

/-- Discrete Fredholm alternative for $(I + \lambda K W) g = f$ instantiated at Gauss–Legendre
weights on `[a, b]`. -/
theorem fredholmAlternative_gaussLegendre_rightWeight {a b : ℝ} (hab : a ≤ b) (n : ℕ)
    (lam : ℝ) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (1 + lam • (Matrix.diagonal (fun j ↦ Real.sqrt (gaussLegendreWeights a b n j)) * K *
      Matrix.diagonal (fun j ↦ Real.sqrt (gaussLegendreWeights a b n j)))).det ≠ 0 ↔
      ∀ f : Fin (n + 1) → ℝ, ∃! g : Fin (n + 1) → ℝ,
        (1 + lam • (K * Matrix.diagonal (gaussLegendreWeights a b n))) *ᵥ g = f :=
  fredholmAlternative_rightWeight lam K (gaussLegendreWeights_nonneg hab n)

/-- Exact evaluation of `ProbabilityTheory.measureFredholmDet` for a step kernel discretized by
`(n + 1)`-point Gauss–Legendre weights on `[a, b]` with `a ≤ b`. -/
theorem measureFredholmDet_gaussLegendreStep {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {a b : ℝ} (hab : a ≤ b) {n : ℕ} {E : Fin (n + 1) → Set α}
    (hEm : ∀ i, MeasurableSet (E i)) (hEd : Pairwise (fun i j ↦ Disjoint (E i) (E j)))
    (hEμ : ∀ i, μ (E i) = ENNReal.ofReal (gaussLegendreWeights a b n i))
    (lam : ℝ) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ProbabilityTheory.measureFredholmDet μ (ProbabilityTheory.twStepKer E (-lam • K)) =
      (1 + lam • (Matrix.diagonal (fun j ↦ Real.sqrt (gaussLegendreWeights a b n j)) * K *
        Matrix.diagonal (fun j ↦ Real.sqrt (gaussLegendreWeights a b n j)))).det := by
  have hEf : ∀ i, μ (E i) ≠ ⊤ := fun i ↦ by rw [hEμ i]; exact ENNReal.ofReal_ne_top
  rw [measureFredholmDet_step_sqrt_symm hEm hEd hEf lam K]
  have hw : ∀ j, (μ (E j)).toReal = gaussLegendreWeights a b n j := fun j ↦ by
    rw [hEμ j, ENNReal.toReal_ofReal (gaussLegendreWeights_nonneg hab n j)]
  simp_rw [hw]

end Papers.arxiv_2410_20929

end
