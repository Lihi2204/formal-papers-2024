module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Bramao, Ilia Tarygin, "The New Era
   of Dynamic Pricing: Synergizing Supervised Learning and Quadratic Programming",
   arXiv:2402.14844, https://arxiv.org/abs/2402.14844. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Stochastic Utilization Uncertainty, Risk Constraints, and Discrepancy Proofs

Formalization of the stochastic demand uncertainty, daily utilization law, threshold risk
probability, and logistic normal CDF approximation from the Appendix ("Dealing with uncertainty")
of Gustavo Bramao and Ilia Tarygin, "The New Era of Dynamic Pricing: Synergizing Supervised
Learning and Quadratic Programming" (`arXiv:2402.14844`), under standard Lean axioms, together
with exact counterexamples and repaired formulas for four statement discrepancies in the appendix.

## Main declarations

- **Independent normal sum and product moments**:
  `Papers.arxiv_2402_14844.indep_gaussianReal_add_hasLaw`,
  `Papers.arxiv_2402_14844.indep_gaussianReal_add_integral`,
  `Papers.arxiv_2402_14844.indep_gaussianReal_add_variance`,
  `Papers.arxiv_2402_14844.gaussianReal_mul_memLp`,
  `Papers.arxiv_2402_14844.indep_gaussianReal_mul_integral`,
  `Papers.arxiv_2402_14844.indep_gaussianReal_mul_variance`.
- **Even-density symmetry and disproof of general Bessel/even product density**:
  `Papers.arxiv_2402_14844.integral_eq_zero_of_even_pdf`,
  `Papers.arxiv_2402_14844.integral_eq_zero_of_pdf_ae_even`,
  `Papers.arxiv_2402_14844.erratum_product_normal_not_even_density`,
  `Papers.arxiv_2402_14844.erratum_product_normal_pdf_not_ae_even`,
  `Papers.arxiv_2402_14844.erratum_product_normal_counterexample`.
- **Daily utilization Gaussian law and variance discrepancy**:
  `Papers.arxiv_2402_14844.paperUtilVariance`,
  `Papers.arxiv_2402_14844.trueUtilVariance`,
  `Papers.arxiv_2402_14844.trueUtilVarianceNNReal`,
  `Papers.arxiv_2402_14844.trueUtilMean`,
  `Papers.arxiv_2402_14844.randomUtilization`,
  `Papers.arxiv_2402_14844.hasLaw_randomUtilization_gaussianReal`,
  `Papers.arxiv_2402_14844.integral_randomUtilization_eq`,
  `Papers.arxiv_2402_14844.variance_randomUtilization_eq`,
  `Papers.arxiv_2402_14844.erratum_utilization_variance_formula_false`.
- **Utilization threshold risk probability and integral normalization discrepancy**:
  `Papers.arxiv_2402_14844.paperUtilRiskIntegral`,
  `Papers.arxiv_2402_14844.trueUtilRiskIntegral`,
  `Papers.arxiv_2402_14844.trueUtilRiskIntegral_eq_cdf`,
  `Papers.arxiv_2402_14844.utilizationRiskProb_eq_cdf`,
  `Papers.arxiv_2402_14844.utilizationRiskProb_eq_trueUtilRiskIntegral`,
  `Papers.arxiv_2402_14844.paperUtilRiskIntegral_eq_cdf`,
  `Papers.arxiv_2402_14844.erratum_utilization_risk_integral_false`,
  `Papers.arxiv_2402_14844.erratum_utilization_risk_integral_witness`.
- **Logistic approximation to the standard normal CDF and chance-constraint equivalence**:
  `Papers.arxiv_2402_14844.paperLogisticCDF`,
  `Papers.arxiv_2402_14844.centeredLogisticCDF`,
  `Papers.arxiv_2402_14844.erratum_normal_cdf_logistic_approx_at_zero`,
  `Papers.arxiv_2402_14844.centeredLogisticCDF_zero`,
  `Papers.arxiv_2402_14844.centeredLogisticCDF_neg`,
  `Papers.arxiv_2402_14844.centeredLogisticCDF_pos`,
  `Papers.arxiv_2402_14844.centeredLogisticCDF_lt_one`,
  `Papers.arxiv_2402_14844.strictMono_centeredLogisticCDF`,
  `Papers.arxiv_2402_14844.centeredLogisticCDF_le_iff`,
  `Papers.arxiv_2402_14844.utilizationChanceConstraint_logistic_iff`.

## Source correspondence

Anchored to `paper.tex`, Appendix ("Dealing with uncertainty"):
- Sum and product of independent normal random variables: `indep_gaussianReal_add_hasLaw`,
  `indep_gaussianReal_mul_integral`, `indep_gaussianReal_mul_variance`, and
  `erratum_product_normal_not_even_density`.
- Daily utilization Gaussian law and variance formula: `paperUtilVariance`, `trueUtilVariance`,
  `randomUtilization`, `hasLaw_randomUtilization_gaussianReal`, `variance_randomUtilization_eq`,
  and `erratum_utilization_variance_formula_false`.
- Utilization threshold risk probability: `paperUtilRiskIntegral`, `trueUtilRiskIntegral`,
  `utilizationRiskProb_eq_trueUtilRiskIntegral`, and `erratum_utilization_risk_integral_false`.
- Logistic approximation to the standard normal CDF and deterministic chance constraints:
  `paperLogisticCDF`, `centeredLogisticCDF`, `erratum_normal_cdf_logistic_approx_at_zero`,
  `centeredLogisticCDF_le_iff`, and `utilizationChanceConstraint_logistic_iff`.

## Formalization Notes

Four statement discrepancies in the Appendix ("Dealing with uncertainty") of `arXiv:2402.14844`
are established with explicit counterexamples and repaired formulas:
1. **Product of independent normals**: the appendix states that for general independent
   $X \sim \mathcal{N}(\mu_X, \sigma_X^2)$ and $Y \sim \mathcal{N}(\mu_Y, \sigma_Y^2)$, the
   product $X \cdot Y$ has density $p_Z(z) = K_0(|z|) / \pi$. That formula holds only in the
   centered standard case $\mu_X = \mu_Y = 0$, $\sigma_X = \sigma_Y = 1$: any random variable
   admitting an even Lebesgue density has expectation $0$ (`integral_eq_zero_of_even_pdf`),
   whereas $\mathbb{E}[X \cdot Y] = \mu_X \mu_Y \ne 0$ whenever $\mu_X \ne 0$ and $\mu_Y \ne 0$
   (`erratum_product_normal_not_even_density`, `erratum_product_normal_counterexample`).
2. **Daily utilization variance**: the appendix states
   $\sigma_{u_t}^2 = \frac{1}{F_t} \sum (1 - \epsilon_{jk}(1 - \Delta P_{ijk})) \sigma_{D_{ijk}}^2$
   without squaring the fleet factor $1 / F_t$ or the demand-elasticity multipliers
   $1 - \epsilon_{jk}(1 - \Delta P_{ijk})$. Under standing assumptions ($F_t = 2 > 0$, $D > 0$,
   $\epsilon = -1 < 0$, $\Delta P = 3 > 0$, $\sigma_D^2 = 4 > 0$), the un-squared formula yields
   $-2 < 0$, whereas the true variance is $1 > 0$ (`trueUtilVariance`,
   `hasLaw_randomUtilization_gaussianReal`, `erratum_utilization_variance_formula_false`).
3. **Threshold risk integral**: the appendix writes
   $1 - \frac{1}{\sqrt{2\pi}} \int_c^{100} \exp(-u^2 / (2 \sigma_{u_i}^2)) \, \mathrm{d}u$,
   omitting both the mean $\mu_{u_i}$ in $(u - \mu_{u_i})^2$ and the standard deviation
   $\sigma_{u_i}$ in the normalizing prefactor $1 / (\sqrt{2\pi}\,\sigma_{u_i})$. At $\mu = 0$,
   $\sigma = 2$, $c = -2$, $b_{\max} = 100$, the unnormalized expression is strictly negative
   (`erratum_utilization_risk_integral_false`), while the repaired formula
   `trueUtilRiskIntegral` equals the exact two-tailed Gaussian risk probability
   (`utilizationRiskProb_eq_trueUtilRiskIntegral`).
4. **Logistic approximation to the standard normal CDF**: the appendix writes
   $\Phi(z) = (1 + e^{-y})^{-1}$ with $y = 1.526(1 + 0.1034 z)$, which evaluates at $z = 0$ to
   $(1 + e^{-1.526})^{-1} > 1/2 = \Phi(0)$ (`erratum_normal_cdf_logistic_approx_at_zero`). The
   repaired centered logistic family `centeredLogisticCDF` satisfies $\Phi_{\kappa}(0) = 1/2$,
   symmetry $\Phi_{\kappa}(-z) = 1 - \Phi_{\kappa}(z)$, strict monotonicity, and exact
   log-odds chance-constraint equivalence (`centeredLogisticCDF_le_iff`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2402_14844

/-! ### Independent Normal Sum and Product Moments -/

section NormalSumAndProduct

/-- The sum `X + Y` of two independent real Gaussian random variables `X ~ N(μX, vX)` and
`Y ~ N(μY, vY)` follows `N(μX + μY, vX + vY)`. -/
theorem indep_gaussianReal_add_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μX μY : ℝ} {vX vY : ℝ≥0} {X Y : Ω → ℝ}
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal μX vX) P)
    (hY : HasLaw Y (gaussianReal μY vY) P) :
    HasLaw (X + Y) (gaussianReal (μX + μY) (vX + vY)) P where
  aemeasurable := hX.aemeasurable.add hY.aemeasurable
  map_eq := gaussianReal_add_gaussianReal_of_indepFun hXY hX hY

/-- The expectation of the sum `X + Y` of two independent real Gaussian random variables
`X ~ N(μX, vX)` and `Y ~ N(μY, vY)` equals `μX + μY`. -/
theorem indep_gaussianReal_add_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μX μY : ℝ} {vX vY : ℝ≥0} {X Y : Ω → ℝ}
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal μX vX) P)
    (hY : HasLaw Y (gaussianReal μY vY) P) :
    ∫ ω, (X ω + Y ω) ∂P = μX + μY := by
  have hSum : HasLaw (X + Y) (gaussianReal (μX + μY) (vX + vY)) P :=
    indep_gaussianReal_add_hasLaw hXY hX hY
  change ∫ ω, (X + Y) ω ∂P = μX + μY
  rw [hSum.integral_eq, integral_id_gaussianReal]

/-- The variance of the sum `X + Y` of two independent real Gaussian random variables
`X ~ N(μX, vX)` and `Y ~ N(μY, vY)` equals `(vX : ℝ) + vY`. -/
theorem indep_gaussianReal_add_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μX μY : ℝ} {vX vY : ℝ≥0} {X Y : Ω → ℝ}
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal μX vX) P)
    (hY : HasLaw Y (gaussianReal μY vY) P) :
    Var[X + Y; P] = (vX : ℝ) + vY := by
  have hSum : HasLaw (X + Y) (gaussianReal (μX + μY) (vX + vY)) P :=
    indep_gaussianReal_add_hasLaw hXY hX hY
  rw [hSum.variance_eq, variance_id_gaussianReal, NNReal.coe_add]

/-- The pointwise product `fun ω ↦ X ω * Y ω` of two real Gaussian random variables is
square-integrable (`MemLp · 2 P`). -/
theorem gaussianReal_mul_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μX μY : ℝ} {vX vY : ℝ≥0} {X Y : Ω → ℝ}
    (hX : HasLaw X (gaussianReal μX vX) P)
    (hY : HasLaw Y (gaussianReal μY vY) P) :
    MemLp (fun ω ↦ X ω * Y ω) 2 P := by
  have hX4 : MemLp X 4 P := hX.memLp (memLp_id_gaussianReal 4)
  have hY4 : MemLp Y 4 P := hY.memLp (memLp_id_gaussianReal 4)
  have hHolder : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h : ((4 : ℝ≥0)⁻¹ + 4⁻¹ : ℝ≥0) = 2⁻¹ := by norm_num
    simpa [ENNReal.coe_inv] using congr_arg ((↑) : ℝ≥0 → ℝ≥0∞) h⟩
  exact hX4.fun_mul hY4

/-- The expectation of the product `fun ω ↦ X ω * Y ω` of two independent real Gaussian random
variables `X ~ N(μX, vX)` and `Y ~ N(μY, vY)` equals `μX * μY`. -/
theorem indep_gaussianReal_mul_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μX μY : ℝ} {vX vY : ℝ≥0} {X Y : Ω → ℝ}
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal μX vX) P)
    (hY : HasLaw Y (gaussianReal μY vY) P) :
    ∫ ω, X ω * Y ω ∂P = μX * μY := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX2 : MemLp X 2 P := hX.memLp (memLp_id_gaussianReal 2)
  have hY2 : MemLp Y 2 P := hY.memLp (memLp_id_gaussianReal 2)
  have hCov : cov[X, Y; P] = 0 := hXY.covariance_eq_zero hX2 hY2
  rw [covariance_eq_sub hX2 hY2] at hCov
  simp only [Pi.mul_apply] at hCov
  have hEX : ∫ ω, X ω ∂P = μX := by rw [hX.integral_eq, integral_id_gaussianReal]
  have hEY : ∫ ω, Y ω ∂P = μY := by rw [hY.integral_eq, integral_id_gaussianReal]
  rw [hEX, hEY] at hCov
  linarith

/-- The exact variance of the product `fun ω ↦ X ω * Y ω` of two independent real Gaussian random
variables `X ~ N(μX, vX)` and `Y ~ N(μY, vY)` equals
`μX ^ 2 * vY + μY ^ 2 * vX + vX * vY`. -/
theorem indep_gaussianReal_mul_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μX μY : ℝ} {vX vY : ℝ≥0} {X Y : Ω → ℝ}
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal μX vX) P)
    (hY : HasLaw Y (gaussianReal μY vY) P) :
    Var[fun ω ↦ X ω * Y ω; P] = μX ^ 2 * vY + μY ^ 2 * vX + vX * vY := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX2 : MemLp X 2 P := hX.memLp (memLp_id_gaussianReal 2)
  have hY2 : MemLp Y 2 P := hY.memLp (memLp_id_gaussianReal 2)
  have hX4 : MemLp X 4 P := hX.memLp (memLp_id_gaussianReal 4)
  have hY4 : MemLp Y 4 P := hY.memLp (memLp_id_gaussianReal 4)
  have hHolder : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h : ((4 : ℝ≥0)⁻¹ + 4⁻¹ : ℝ≥0) = 2⁻¹ := by norm_num
    simpa [ENNReal.coe_inv] using congr_arg ((↑) : ℝ≥0 → ℝ≥0∞) h⟩
  have hXY2 : MemLp (fun ω ↦ X ω * Y ω) 2 P := hX4.fun_mul hY4
  have hXsq2 : MemLp (fun ω ↦ X ω ^ 2) 2 P := by simpa only [sq] using hX4.fun_mul hX4
  have hYsq2 : MemLp (fun ω ↦ Y ω ^ 2) 2 P := by simpa only [sq] using hY4.fun_mul hY4
  have hEX : ∫ ω, X ω ∂P = μX := by rw [hX.integral_eq, integral_id_gaussianReal]
  have hEY : ∫ ω, Y ω ∂P = μY := by rw [hY.integral_eq, integral_id_gaussianReal]
  have hVX : Var[X; P] = vX := by rw [hX.variance_eq, variance_id_gaussianReal]
  have hVY : Var[Y; P] = vY := by rw [hY.variance_eq, variance_id_gaussianReal]
  have hEX2 : ∫ ω, X ω ^ 2 ∂P = vX + μX ^ 2 := by
    have hv := variance_eq_sub hX2
    simp only [Pi.pow_apply] at hv
    rw [hVX, hEX] at hv
    linarith
  have hEY2 : ∫ ω, Y ω ^ 2 ∂P = vY + μY ^ 2 := by
    have hv := variance_eq_sub hY2
    simp only [Pi.pow_apply] at hv
    rw [hVY, hEY] at hv
    linarith
  have hXYsq : IndepFun (fun ω ↦ X ω ^ 2) (fun ω ↦ Y ω ^ 2) P :=
    hXY.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hCovSq : cov[fun ω ↦ X ω ^ 2, fun ω ↦ Y ω ^ 2; P] = 0 :=
    hXYsq.covariance_eq_zero hXsq2 hYsq2
  rw [covariance_eq_sub hXsq2 hYsq2] at hCovSq
  simp only [Pi.mul_apply] at hCovSq
  rw [hEX2, hEY2] at hCovSq
  have hEXY2 : ∫ ω, (X ω * Y ω) ^ 2 ∂P = (vX + μX ^ 2) * (vY + μY ^ 2) := by
    simp_rw [mul_pow]
    linarith
  have hVarSub := variance_eq_sub hXY2
  simp only [Pi.pow_apply] at hVarSub
  rw [hVarSub, hEXY2, indep_gaussianReal_mul_integral hXY hX hY]
  ring

private lemma integral_odd_eq_zero {φ : ℝ → ℝ} (hφ : Integrable φ volume)
    (hodd : ∀ z : ℝ, φ (-z) = -φ z) :
    ∫ z, φ z ∂volume = 0 := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.neg ℝ).toMeasurableEquiv
  have hneg : ∫ z, φ (-z) ∂volume = ∫ z, φ z ∂volume := by
    have hmap : (volume : Measure ℝ).map e = volume := Measure.map_neg_eq_self volume
    have heq := integral_map_equiv (μ := (volume : Measure ℝ)) e φ
    rw [hmap] at heq
    exact heq.symm
  have hsum : (∫ z, φ z ∂volume) + (∫ z, φ (-z) ∂volume) = ∫ z, (φ z + φ (-z)) ∂volume :=
    (integral_add hφ hφ.comp_neg).symm
  have hzero : ∫ z, (φ z + φ (-z)) ∂volume = 0 := by
    simp [hodd]
  linarith

/-- Any integrable real random variable `Z` whose Radon–Nikodym Lebesgue density `pdf Z P volume`
agrees almost everywhere with an even function `z ↦ ENNReal.ofReal (f |z|)` has expectation `0`
by reflection symmetry `z ↦ -z` of Lebesgue measure. -/
theorem integral_eq_zero_of_pdf_ae_even {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → ℝ} [HasPDF Z P volume] {f : ℝ → ℝ}
    (hpdf : MeasureTheory.pdf Z P volume =ᵐ[volume] fun z ↦ ENNReal.ofReal (f |z|))
    (hInt : Integrable Z P) :
    ∫ ω, Z ω ∂P = 0 := by
  let φ : ℝ → ℝ := fun z ↦ (ENNReal.ofReal (f |z|)).toReal • z
  have hInt_pdf : Integrable (fun z ↦ (MeasureTheory.pdf Z P volume z).toReal • z) volume :=
    (pdf.integrable_pdf_smul_iff measurable_id.aestronglyMeasurable).mpr hInt
  have hae : (fun z ↦ (MeasureTheory.pdf Z P volume z).toReal • z) =ᵐ[volume] φ := by
    filter_upwards [hpdf] with z hz
    simp [φ, hz]
  have hInt_φ : Integrable φ volume := hInt_pdf.congr hae
  have hodd : ∀ z : ℝ, φ (-z) = -φ z := fun z ↦ by
    simp only [φ, abs_neg, smul_eq_mul, mul_neg]
  have hEq : ∫ ω, Z ω ∂P = ∫ z, φ z ∂volume := by
    rw [← pdf.integral_mul_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hpdf] with z hz
    simp [φ, hz, mul_comm]
  rw [hEq]
  exact integral_odd_eq_zero hInt_φ hodd

/-- Any integrable real random variable `Z` whose law has Lebesgue density
`fun z ↦ ENNReal.ofReal (f |z|)` (for measurable `f : ℝ → ℝ`) has expectation `0`. -/
theorem integral_eq_zero_of_even_pdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (hZ : HasLaw Z (volume.withDensity (fun z ↦ ENNReal.ofReal (f |z|))) P)
    (hInt : Integrable Z P) :
    ∫ ω, Z ω ∂P = 0 := by
  let g : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (f |z|)
  have hg_meas : Measurable g := Measurable.ennreal_ofReal (hf.comp continuous_abs.measurable)
  let φ : ℝ → ℝ := fun z ↦ (g z).toReal • z
  have hInt_map : Integrable (id : ℝ → ℝ) (P.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr hInt
  rw [hZ.map_eq] at hInt_map
  have hlt : ∀ᵐ z ∂volume, g z < ⊤ := ae_of_all volume fun z ↦ ENNReal.ofReal_lt_top
  have hInt_φ : Integrable φ volume :=
    (integrable_withDensity_iff_integrable_smul₀' hg_meas.aemeasurable hlt).mp hInt_map
  have hodd : ∀ z : ℝ, φ (-z) = -φ z := fun z ↦ by
    simp only [φ, g, abs_neg, smul_eq_mul, mul_neg]
  have hEq : ∫ ω, Z ω ∂P = ∫ z, φ z ∂volume := by
    change ∫ ω, id (Z ω) ∂P = ∫ z, φ z ∂volume
    rw [← integral_map hZ.aemeasurable aestronglyMeasurable_id, hZ.map_eq,
      integral_withDensity_eq_integral_toReal_smul hg_meas hlt]
    rfl
  rw [hEq]
  exact integral_odd_eq_zero hInt_φ hodd

/-- Disproof of the general product-normal density claim: for any independent Gaussian random
variables `X ~ N(μX, vX)` and `Y ~ N(μY, vY)` with `μX ≠ 0` and `μY ≠ 0`, and any function
`K₀ : ℝ → ℝ`, the Lebesgue density of `fun ω ↦ X ω * Y ω` cannot agree almost everywhere with
`fun z ↦ ENNReal.ofReal (K₀ |z| / Real.pi)`. -/
theorem erratum_product_normal_pdf_not_ae_even {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μX μY : ℝ} {vX vY : ℝ≥0} {X Y : Ω → ℝ}
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal μX vX) P)
    (hY : HasLaw Y (gaussianReal μY vY) P)
    (hμX : μX ≠ 0) (hμY : μY ≠ 0)
    [HasPDF (fun ω ↦ X ω * Y ω) P volume]
    (K₀ : ℝ → ℝ) :
    ¬ (MeasureTheory.pdf (fun ω ↦ X ω * Y ω) P volume =ᵐ[volume]
        fun z ↦ ENNReal.ofReal (K₀ |z| / Real.pi)) := by
  intro hpdf
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hInt : Integrable (fun ω ↦ X ω * Y ω) P :=
    (gaussianReal_mul_memLp hX hY).integrable one_le_two
  have hZero : ∫ ω, X ω * Y ω ∂P = 0 :=
    integral_eq_zero_of_pdf_ae_even (f := fun r ↦ K₀ r / Real.pi) hpdf hInt
  have hMean : ∫ ω, X ω * Y ω ∂P = μX * μY := indep_gaussianReal_mul_integral hXY hX hY
  exact mul_ne_zero hμX hμY (hMean.symm.trans hZero)

/-- Disproof of the general product-normal density claim in terms of `HasLaw`: for any independent
Gaussian random variables `X ~ N(μX, vX)` and `Y ~ N(μY, vY)` with `μX ≠ 0` and `μY ≠ 0`, and any
measurable function `K₀ : ℝ → ℝ`, `fun ω ↦ X ω * Y ω` does not have law
`volume.withDensity (fun z ↦ ENNReal.ofReal (K₀ |z| / Real.pi))`. -/
theorem erratum_product_normal_not_even_density {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μX μY : ℝ} {vX vY : ℝ≥0} {X Y : Ω → ℝ}
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal μX vX) P)
    (hY : HasLaw Y (gaussianReal μY vY) P)
    (hμX : μX ≠ 0) (hμY : μY ≠ 0)
    (K₀ : ℝ → ℝ) (hK : Measurable K₀) :
    ¬ HasLaw (fun ω ↦ X ω * Y ω)
        (volume.withDensity (fun z ↦ ENNReal.ofReal (K₀ |z| / Real.pi))) P := by
  intro hLaw
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hInt : Integrable (fun ω ↦ X ω * Y ω) P :=
    (gaussianReal_mul_memLp hX hY).integrable one_le_two
  have hf : Measurable (fun r : ℝ ↦ K₀ r / Real.pi) := hK.div_const Real.pi
  have hZero : ∫ ω, X ω * Y ω ∂P = 0 := integral_eq_zero_of_even_pdf hf hLaw hInt
  have hMean : ∫ ω, X ω * Y ω ∂P = μX * μY := indep_gaussianReal_mul_integral hXY hX hY
  exact mul_ne_zero hμX hμY (hMean.symm.trans hZero)

/-- Concrete counterexample at `μX = 1, vX = 1, μY = 1, vY = 1` on `(ℝ × ℝ, N(1, 1) × N(1, 1))`:
the coordinate projections `X = Prod.fst` and `Y = Prod.snd` are independent standard-variance
unit-mean Gaussians with `∫ ω, X ω * Y ω ∂P = 1 ≠ 0` and `Var[X * Y; P] = 3`, ruling out any
even Lebesgue density `z ↦ K₀ |z| / π`. -/
theorem erratum_product_normal_counterexample :
    let P : Measure (ℝ × ℝ) := (gaussianReal 1 1).prod (gaussianReal 1 1)
    let X : ℝ × ℝ → ℝ := Prod.fst
    let Y : ℝ × ℝ → ℝ := Prod.snd
    IsProbabilityMeasure P ∧
      IndepFun X Y P ∧
      HasLaw X (gaussianReal 1 1) P ∧
      HasLaw Y (gaussianReal 1 1) P ∧
      (∫ ω, X ω * Y ω ∂P = 1) ∧
      (∫ ω, X ω * Y ω ∂P ≠ 0) ∧
      (Var[fun ω ↦ X ω * Y ω; P] = 3) ∧
      (∀ (K₀ : ℝ → ℝ) [HasPDF (fun ω ↦ X ω * Y ω) P volume],
        ¬ (MeasureTheory.pdf (fun ω ↦ X ω * Y ω) P volume =ᵐ[volume]
            fun z ↦ ENNReal.ofReal (K₀ |z| / Real.pi))) ∧
      (∀ K₀ : ℝ → ℝ, Measurable K₀ →
        ¬ HasLaw (fun ω ↦ X ω * Y ω)
            (volume.withDensity (fun z ↦ ENNReal.ofReal (K₀ |z| / Real.pi))) P) := by
  intro P X Y
  have hP : IsProbabilityMeasure P := inferInstance
  have hXY : IndepFun X Y P := indepFun_prod measurable_id measurable_id
  have hX : HasLaw X (gaussianReal 1 1) P := measurePreserving_fst.hasLaw
  have hY : HasLaw Y (gaussianReal 1 1) P := measurePreserving_snd.hasLaw
  have hInt : ∫ ω, X ω * Y ω ∂P = 1 := by
    rw [indep_gaussianReal_mul_integral hXY hX hY, mul_one]
  have hVar : Var[fun ω ↦ X ω * Y ω; P] = 3 := by
    rw [indep_gaussianReal_mul_variance hXY hX hY]
    norm_num
  refine ⟨hP, hXY, hX, hY, hInt, ?_, hVar, ?_, ?_⟩
  · rw [hInt]
    exact one_ne_zero
  · intro K₀ _
    exact erratum_product_normal_pdf_not_ae_even hXY hX hY one_ne_zero one_ne_zero K₀
  · intro K₀ hK
    exact erratum_product_normal_not_even_density hXY hX hY one_ne_zero one_ne_zero K₀ hK

end NormalSumAndProduct

/-! ### Daily Utilization Gaussian Law and Variance Discrepancy -/

section DailyUtilizationVariance

/-- Un-squared daily utilization variance expression written in the appendix:
`(1 / F_t) * ∑ idx ∈ s, (1 - ε idx * (1 - ΔP idx)) * vD idx`. -/
noncomputable def paperUtilVariance {ι : Type*} (F_t : ℝ) (s : Finset ι)
    (ε ΔP vD : ι → ℝ) : ℝ :=
  (1 / F_t) * ∑ idx ∈ s, (1 - ε idx * (1 - ΔP idx)) * vD idx

/-- Unfolding equation for `Papers.arxiv_2402_14844.paperUtilVariance`. -/
lemma paperUtilVariance_def {ι : Type*} (F_t : ℝ) (s : Finset ι) (ε ΔP : ι → ℝ) :
    paperUtilVariance F_t s ε ΔP =
      fun vD ↦ (1 / F_t) * ∑ idx ∈ s, (1 - ε idx * (1 - ΔP idx)) * vD idx := rfl

/-- Pointwise evaluation of `Papers.arxiv_2402_14844.paperUtilVariance`. -/
@[simp, grind =]
lemma paperUtilVariance_apply {ι : Type*} (F_t : ℝ) (s : Finset ι) (ε ΔP vD : ι → ℝ) :
    paperUtilVariance F_t s ε ΔP vD =
      (1 / F_t) * ∑ idx ∈ s, (1 - ε idx * (1 - ΔP idx)) * vD idx := rfl

/-- Repaired daily utilization variance with squared fleet and demand-elasticity coefficients:
`(1 / F_t ^ 2) * ∑ idx ∈ s, (1 - ε idx * (1 - ΔP idx)) ^ 2 * vD idx`. -/
noncomputable def trueUtilVariance {ι : Type*} (F_t : ℝ) (s : Finset ι)
    (ε ΔP vD : ι → ℝ) : ℝ :=
  (1 / F_t ^ 2) * ∑ idx ∈ s, (1 - ε idx * (1 - ΔP idx)) ^ 2 * vD idx

/-- Unfolding equation for `Papers.arxiv_2402_14844.trueUtilVariance`. -/
lemma trueUtilVariance_def {ι : Type*} (F_t : ℝ) (s : Finset ι) (ε ΔP : ι → ℝ) :
    trueUtilVariance F_t s ε ΔP =
      fun vD ↦ (1 / F_t ^ 2) * ∑ idx ∈ s, (1 - ε idx * (1 - ΔP idx)) ^ 2 * vD idx := rfl

/-- Pointwise evaluation of `Papers.arxiv_2402_14844.trueUtilVariance`. -/
@[simp, grind =]
lemma trueUtilVariance_apply {ι : Type*} (F_t : ℝ) (s : Finset ι) (ε ΔP vD : ι → ℝ) :
    trueUtilVariance F_t s ε ΔP vD =
      (1 / F_t ^ 2) * ∑ idx ∈ s, (1 - ε idx * (1 - ΔP idx)) ^ 2 * vD idx := rfl

/-- Nonnegativity of `Papers.arxiv_2402_14844.trueUtilVariance` whenever slice demand variances
are nonnegative. -/
lemma trueUtilVariance_nonneg {ι : Type*} (F_t : ℝ) (s : Finset ι) (ε ΔP : ι → ℝ)
    {vD : ι → ℝ} (hv : ∀ idx ∈ s, 0 ≤ vD idx) :
    0 ≤ trueUtilVariance F_t s ε ΔP vD := by
  rw [trueUtilVariance_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun idx hidx ↦ ?_)
  exact mul_nonneg (sq_nonneg _) (hv idx hidx)

/-- Nonnegative real (`ℝ≥0`) version of `Papers.arxiv_2402_14844.trueUtilVariance` for
`ℝ≥0`-valued slice demand variances `vD : ι → ℝ≥0`. -/
noncomputable def trueUtilVarianceNNReal {ι : Type*} (F_t : ℝ) (s : Finset ι) (ε ΔP : ι → ℝ)
    (vD : ι → ℝ≥0) : ℝ≥0 :=
  ⟨trueUtilVariance F_t s ε ΔP (fun idx ↦ (vD idx : ℝ)),
    trueUtilVariance_nonneg F_t s ε ΔP fun idx _ ↦ (vD idx).coe_nonneg⟩

/-- Unfolding equation for `Papers.arxiv_2402_14844.trueUtilVarianceNNReal`. -/
lemma trueUtilVarianceNNReal_def {ι : Type*} (F_t : ℝ) (s : Finset ι) (ε ΔP : ι → ℝ) :
    trueUtilVarianceNNReal F_t s ε ΔP = fun vD ↦
      ⟨trueUtilVariance F_t s ε ΔP (fun idx ↦ (vD idx : ℝ)),
        trueUtilVariance_nonneg F_t s ε ΔP fun idx _ ↦ (vD idx).coe_nonneg⟩ := rfl

/-- Real coercion of `Papers.arxiv_2402_14844.trueUtilVarianceNNReal`. -/
@[simp, grind =]
lemma coe_trueUtilVarianceNNReal {ι : Type*} (F_t : ℝ) (s : Finset ι) (ε ΔP : ι → ℝ)
    (vD : ι → ℝ≥0) :
    (trueUtilVarianceNNReal F_t s ε ΔP vD : ℝ) =
      trueUtilVariance F_t s ε ΔP (fun idx ↦ (vD idx : ℝ)) := rfl

/-- Expected daily utilization under baseline demand forecasts `D`, elasticities `ε`, and price
multipliers `ΔP`: `(1 / F_t) * ∑ idx ∈ s, D idx * (1 - ε idx * (1 - ΔP idx))`. -/
noncomputable def trueUtilMean {ι : Type*} (F_t : ℝ) (s : Finset ι) (D ε ΔP : ι → ℝ) : ℝ :=
  (1 / F_t) * ∑ idx ∈ s, D idx * (1 - ε idx * (1 - ΔP idx))

/-- Unfolding equation for `Papers.arxiv_2402_14844.trueUtilMean`. -/
lemma trueUtilMean_def {ι : Type*} (F_t : ℝ) (s : Finset ι) (D ε : ι → ℝ) :
    trueUtilMean F_t s D ε =
      fun ΔP ↦ (1 / F_t) * ∑ idx ∈ s, D idx * (1 - ε idx * (1 - ΔP idx)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2402_14844.trueUtilMean`. -/
@[simp, grind =]
lemma trueUtilMean_apply {ι : Type*} (F_t : ℝ) (s : Finset ι) (D ε ΔP : ι → ℝ) :
    trueUtilMean F_t s D ε ΔP =
      (1 / F_t) * ∑ idx ∈ s, D idx * (1 - ε idx * (1 - ΔP idx)) := rfl

/-- Random daily utilization induced by stochastic demand forecasts `Dhat`:
`U_t(ω) = (1 / F_t) * ∑ idx ∈ s, Dhat idx ω * (1 - ε idx * (1 - ΔP idx))`. -/
noncomputable def randomUtilization {ι Ω : Type*} (F_t : ℝ) (s : Finset ι)
    (Dhat : ι → Ω → ℝ) (ε ΔP : ι → ℝ) (ω : Ω) : ℝ :=
  (1 / F_t) * ∑ idx ∈ s, Dhat idx ω * (1 - ε idx * (1 - ΔP idx))

/-- Unfolding equation for `Papers.arxiv_2402_14844.randomUtilization`. -/
lemma randomUtilization_def {ι Ω : Type*} (F_t : ℝ) (s : Finset ι)
    (Dhat : ι → Ω → ℝ) (ε ΔP : ι → ℝ) :
    randomUtilization F_t s Dhat ε ΔP =
      fun ω ↦ (1 / F_t) * ∑ idx ∈ s, Dhat idx ω * (1 - ε idx * (1 - ΔP idx)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2402_14844.randomUtilization`. -/
@[simp, grind =]
lemma randomUtilization_apply {ι Ω : Type*} (F_t : ℝ) (s : Finset ι)
    (Dhat : ι → Ω → ℝ) (ε ΔP : ι → ℝ) (ω : Ω) :
    randomUtilization F_t s Dhat ε ΔP ω =
      (1 / F_t) * ∑ idx ∈ s, Dhat idx ω * (1 - ε idx * (1 - ΔP idx)) := rfl

/-- Exact Gaussian law of random daily utilization `randomUtilization F_t s Dhat ε ΔP` under
mutually independent normal demand forecasts `Dhat idx ~ N(D idx, vD idx)`:
`U_t ~ N(trueUtilMean F_t s D ε ΔP, trueUtilVarianceNNReal F_t s ε ΔP vD)`. -/
theorem hasLaw_randomUtilization_gaussianReal {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {F_t : ℝ} (hF : 0 < F_t) (s : Finset ι)
    {Dhat : ι → Ω → ℝ} (hIndep : iIndepFun Dhat P)
    {D : ι → ℝ} {vD : ι → ℝ≥0}
    (hLaw : ∀ idx ∈ s, HasLaw (Dhat idx) (gaussianReal (D idx) (vD idx)) P)
    (ε ΔP : ι → ℝ) :
    HasLaw (randomUtilization F_t s Dhat ε ΔP)
      (gaussianReal (trueUtilMean F_t s D ε ΔP)
        (trueUtilVarianceNNReal F_t s ε ΔP vD)) P := by
  classical
  have hP : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  let w : ι → ℝ := fun idx ↦ 1 - ε idx * (1 - ΔP idx)
  let g : ι → ℝ → ℝ := fun idx x ↦ if idx ∈ s then w idx * x else 0
  have hg_meas : ∀ idx, Measurable (g idx) := fun idx ↦ by
    by_cases hidx : idx ∈ s
    · simp only [g, hidx, ↓reduceIte]
      fun_prop
    · simp only [g, hidx, ↓reduceIte]
      fun_prop
  let Y : ι → Ω → ℝ := fun idx ↦ g idx ∘ Dhat idx
  have hY_indep : iIndepFun Y P := hIndep.comp g hg_meas
  have hY_aemeas : ∀ idx, AEMeasurable (Y idx) P := fun idx ↦ by
    by_cases hidx : idx ∈ s
    · have hEq : Y idx = fun ω ↦ w idx * Dhat idx ω := by
        ext ω
        simp [Y, g, hidx]
      rw [hEq]
      exact (hLaw idx hidx).aemeasurable.const_mul (w idx)
    · have hEq : Y idx = fun _ ↦ (0 : ℝ) := by
        ext ω
        simp [Y, g, hidx]
      rw [hEq]
      exact aemeasurable_const
  have hSum_sub : ∀ t : Finset ι, t ⊆ s →
      HasLaw (∑ idx ∈ t, Y idx)
        (gaussianReal (∑ idx ∈ t, w idx * D idx)
          (∑ idx ∈ t, NNReal.mk (w idx ^ 2) (sq_nonneg _) * vD idx)) P := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty, gaussianReal_zero_var]
      exact hasLaw_dirac_of_ae_eq (ae_of_all P fun _ ↦ rfl)
    | @insert a t ha ih =>
      intro hat
      have ha_s : a ∈ s := hat (Finset.mem_insert_self a t)
      have ht_s : t ⊆ s := Finset.Subset.trans (Finset.subset_insert a t) hat
      have hIH := ih ht_s
      have hYa : HasLaw (Y a)
          (gaussianReal (w a * D a) (NNReal.mk (w a ^ 2) (sq_nonneg _) * vD a)) P := by
        have hEq : Y a = fun ω ↦ w a * Dhat a ω := by
          ext ω
          simp [Y, g, ha_s]
        rw [hEq]
        exact gaussianReal_const_mul (hLaw a ha_s) (w a)
      have hIndep_sum : IndepFun (∑ idx ∈ t, Y idx) (Y a) P :=
        hY_indep.indepFun_finsetSum_of_notMem₀ hY_aemeas ha
      have hAdd := indep_gaussianReal_add_hasLaw hIndep_sum hIH hYa
      have hSumY : (∑ idx ∈ insert a t, Y idx) = (∑ idx ∈ t, Y idx) + Y a := by
        rw [Finset.sum_insert ha, add_comm]
      have hSumM : (∑ idx ∈ insert a t, w idx * D idx) =
          (∑ idx ∈ t, w idx * D idx) + w a * D a := by
        rw [Finset.sum_insert ha, add_comm]
      have hSumV : (∑ idx ∈ insert a t, NNReal.mk (w idx ^ 2) (sq_nonneg _) * vD idx) =
          (∑ idx ∈ t, NNReal.mk (w idx ^ 2) (sq_nonneg _) * vD idx) +
            NNReal.mk (w a ^ 2) (sq_nonneg _) * vD a := by
        rw [Finset.sum_insert ha, add_comm]
      rwa [hSumY, hSumM, hSumV]
  have hS := hSum_sub s Finset.Subset.rfl
  set μS : ℝ := ∑ idx ∈ s, w idx * D idx
  set vS : ℝ≥0 := ∑ idx ∈ s, NNReal.mk (w idx ^ 2) (sq_nonneg _) * vD idx
  have hAff : HasLaw (fun x ↦ (0 : ℝ) + (1 / F_t) * x)
      (gaussianReal (0 + (1 / F_t) * μS) (NNReal.mk ((1 / F_t) ^ 2) (sq_nonneg _) * vS))
      (gaussianReal μS vS) := {
    aemeasurable := by fun_prop
    map_eq := TauCeti.Probability.gaussianReal_map_const_add_const_mul μS vS 0 (1 / F_t)
  }
  have hComp := hAff.comp hS
  have hFun : (fun x ↦ (0 : ℝ) + (1 / F_t) * x) ∘ (∑ idx ∈ s, Y idx) =
      randomUtilization F_t s Dhat ε ΔP := by
    ext ω
    simp only [Function.comp_apply, zero_add, randomUtilization_apply, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    simp [Y, g, w, hidx, mul_comm]
  have hMean : (0 : ℝ) + (1 / F_t) * μS = trueUtilMean F_t s D ε ΔP := by
    simp only [zero_add, trueUtilMean_apply, μS]
    congr 1
    exact Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _
  have hVar : NNReal.mk ((1 / F_t) ^ 2) (sq_nonneg _) * vS =
      trueUtilVarianceNNReal F_t s ε ΔP vD := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_sum, coe_trueUtilVarianceNNReal,
      trueUtilVariance_apply, vS, w]
    field_simp [hF.ne']
  rwa [hFun, hMean, hVar] at hComp

/-- Expected daily utilization equals `trueUtilMean F_t s D ε ΔP`. -/
theorem integral_randomUtilization_eq {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {F_t : ℝ} (hF : 0 < F_t) (s : Finset ι)
    {Dhat : ι → Ω → ℝ} (hIndep : iIndepFun Dhat P)
    {D : ι → ℝ} {vD : ι → ℝ≥0}
    (hLaw : ∀ idx ∈ s, HasLaw (Dhat idx) (gaussianReal (D idx) (vD idx)) P)
    (ε ΔP : ι → ℝ) :
    ∫ ω, randomUtilization F_t s Dhat ε ΔP ω ∂P = trueUtilMean F_t s D ε ΔP := by
  have hU := hasLaw_randomUtilization_gaussianReal hF s hIndep hLaw ε ΔP
  rw [hU.integral_eq, integral_id_gaussianReal]

/-- Exact variance of random daily utilization equals `trueUtilVariance`. -/
theorem variance_randomUtilization_eq {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {F_t : ℝ} (hF : 0 < F_t) (s : Finset ι)
    {Dhat : ι → Ω → ℝ} (hIndep : iIndepFun Dhat P)
    {D : ι → ℝ} {vD : ι → ℝ≥0}
    (hLaw : ∀ idx ∈ s, HasLaw (Dhat idx) (gaussianReal (D idx) (vD idx)) P)
    (ε ΔP : ι → ℝ) :
    Var[randomUtilization F_t s Dhat ε ΔP; P] =
      trueUtilVariance F_t s ε ΔP (fun idx ↦ (vD idx : ℝ)) := by
  have hU := hasLaw_randomUtilization_gaussianReal hF s hIndep hLaw ε ΔP
  rw [hU.variance_eq, variance_id_gaussianReal, coe_trueUtilVarianceNNReal]

/-- Concrete standing-assumption-compliant counterexample to the appendix's un-squared daily
utilization variance formula: with `F_t = 2 > 0`, `D = 10 > 0`, `ε = -1 < 0`, `ΔP = 3 > 0`, and
`vD = 4 > 0`, `paperUtilVariance` evaluates to `-2 < 0` whereas `Var[U_t; P] = trueUtilVariance =
1 > 0`. -/
theorem erratum_utilization_variance_formula_false :
    let F_t : ℝ := 2
    let s : Finset Unit := Finset.univ
    let D : Unit → ℝ := fun _ ↦ 10
    let ε : Unit → ℝ := fun _ ↦ -1
    let ΔP : Unit → ℝ := fun _ ↦ 3
    let vD : Unit → ℝ≥0 := fun _ ↦ 4
    let P : Measure (Unit → ℝ) := Measure.pi fun _ ↦ gaussianReal 10 4
    let Dhat : Unit → (Unit → ℝ) → ℝ := fun idx ω ↦ ω idx
    (0 < F_t) ∧
      (∀ idx, 0 < D idx) ∧
      (∀ idx, ε idx < 0) ∧
      (∀ idx, 0 < ΔP idx) ∧
      (∀ idx, 0 < (vD idx : ℝ)) ∧
      iIndepFun Dhat P ∧
      (∀ idx, HasLaw (Dhat idx) (gaussianReal (D idx) (vD idx)) P) ∧
      (paperUtilVariance F_t s ε ΔP (fun idx ↦ (vD idx : ℝ)) = -2) ∧
      (paperUtilVariance F_t s ε ΔP (fun idx ↦ (vD idx : ℝ)) < 0) ∧
      (Var[randomUtilization F_t s Dhat ε ΔP; P] = 1) ∧
      (trueUtilVariance F_t s ε ΔP (fun idx ↦ (vD idx : ℝ)) = 1) ∧
      (paperUtilVariance F_t s ε ΔP (fun idx ↦ (vD idx : ℝ)) ≠
        Var[randomUtilization F_t s Dhat ε ΔP; P]) := by
  intro F_t s D ε ΔP vD P Dhat
  have hF : 0 < F_t := by norm_num [F_t]
  have hIndep : iIndepFun Dhat P :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hLaw : ∀ idx, HasLaw (Dhat idx) (gaussianReal (D idx) (vD idx)) P :=
    fun idx ↦ (measurePreserving_eval (fun _ : Unit ↦ gaussianReal 10 4) idx).hasLaw
  have hPaper : paperUtilVariance F_t s ε ΔP (fun idx ↦ (vD idx : ℝ)) = -2 := by
    simp [paperUtilVariance, F_t, s, ε, ΔP, vD]
    norm_num
  have hTrue : trueUtilVariance F_t s ε ΔP (fun idx ↦ (vD idx : ℝ)) = 1 := by
    simp [trueUtilVariance, F_t, s, ε, ΔP, vD]
    norm_num
  have hVar : Var[randomUtilization F_t s Dhat ε ΔP; P] = 1 := by
    rw [variance_randomUtilization_eq hF s hIndep (fun idx _ ↦ hLaw idx), hTrue]
  refine ⟨hF, fun _ ↦ by norm_num [D], fun _ ↦ by norm_num [ε], fun _ ↦ by norm_num [ΔP],
    fun _ ↦ by norm_num [vD], hIndep, hLaw, hPaper, ?_, hVar, hTrue, ?_⟩
  · rw [hPaper]
    norm_num
  · rw [hPaper, hVar]
    norm_num

end DailyUtilizationVariance

/-! ### Utilization Threshold Risk Probability and Unnormalized Integral Discrepancy -/

section UtilizationRiskIntegral

/-- Unnormalized threshold risk integral expression written in the appendix:
`1 - (1 / √(2 * π)) * ∫ u in c..bMax, exp (-u ^ 2 / (2 * σ ^ 2))`. -/
noncomputable def paperUtilRiskIntegral (c bMax σ : ℝ) : ℝ :=
  1 - (1 / Real.sqrt (2 * Real.pi)) * ∫ u in c..bMax, Real.exp (-(u ^ 2) / (2 * σ ^ 2))

/-- Unfolding equation for `Papers.arxiv_2402_14844.paperUtilRiskIntegral`. -/
lemma paperUtilRiskIntegral_def (c bMax : ℝ) :
    paperUtilRiskIntegral c bMax =
      fun σ ↦ 1 - (1 / Real.sqrt (2 * Real.pi)) *
        ∫ u in c..bMax, Real.exp (-(u ^ 2) / (2 * σ ^ 2)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2402_14844.paperUtilRiskIntegral`. -/
@[simp, grind =]
lemma paperUtilRiskIntegral_apply (c bMax σ : ℝ) :
    paperUtilRiskIntegral c bMax σ =
      1 - (1 / Real.sqrt (2 * Real.pi)) *
        ∫ u in c..bMax, Real.exp (-(u ^ 2) / (2 * σ ^ 2)) := rfl

/-- Repaired two-tailed threshold risk integral with mean centering `u - μ` and standard-deviation
normalization `1 / (√(2 * π) * σ)`:
`1 - (1 / (√(2 * π) * σ)) * ∫ u in c..bMax, exp (-(u - μ) ^ 2 / (2 * σ ^ 2))`. -/
noncomputable def trueUtilRiskIntegral (μ σ c bMax : ℝ) : ℝ :=
  1 - (1 / (Real.sqrt (2 * Real.pi) * σ)) *
    ∫ u in c..bMax, Real.exp (-((u - μ) ^ 2) / (2 * σ ^ 2))

/-- Unfolding equation for `Papers.arxiv_2402_14844.trueUtilRiskIntegral`. -/
lemma trueUtilRiskIntegral_def (μ σ c : ℝ) :
    trueUtilRiskIntegral μ σ c =
      fun bMax ↦ 1 - (1 / (Real.sqrt (2 * Real.pi) * σ)) *
        ∫ u in c..bMax, Real.exp (-((u - μ) ^ 2) / (2 * σ ^ 2)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2402_14844.trueUtilRiskIntegral`. -/
@[simp, grind =]
lemma trueUtilRiskIntegral_apply (μ σ c bMax : ℝ) :
    trueUtilRiskIntegral μ σ c bMax =
      1 - (1 / (Real.sqrt (2 * Real.pi) * σ)) *
        ∫ u in c..bMax, Real.exp (-((u - μ) ^ 2) / (2 * σ ^ 2)) := rfl

/-- Closed-form standardization of `trueUtilRiskIntegral` in terms of the standard normal CDF
`Φ = cdf (gaussianReal 0 1)` for `0 < σ`:
`trueUtilRiskIntegral μ σ c bMax = Φ ((c - μ) / σ) + (1 - Φ ((bMax - μ) / σ))`. -/
theorem trueUtilRiskIntegral_eq_cdf {μ σ c bMax : ℝ} (hσ : 0 < σ) :
    trueUtilRiskIntegral μ σ c bMax =
      cdf (gaussianReal 0 1) ((c - μ) / σ) +
        (1 - cdf (gaussianReal 0 1) ((bMax - μ) / σ)) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hsqrt2v : √(2 * (v : ℝ)) = σ * √2 := by
    have hvcoe : (v : ℝ) = σ ^ 2 := rfl
    rw [hvcoe, Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le, mul_comm]
  have hsqrt2piv : √(2 * Real.pi * (v : ℝ)) = √(2 * Real.pi) * σ := by
    have hvcoe : (v : ℝ) = σ ^ 2 := rfl
    rw [hvcoe, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hint :
      (1 / (√(2 * Real.pi) * σ)) * ∫ u in c..bMax, Real.exp (-((u - μ) ^ 2) / (2 * σ ^ 2)) =
        ∫ u in c..bMax, gaussianPDFReal μ v u := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext u
    simp only [gaussianPDFReal_def, hsqrt2piv, one_div]
    rfl
  rw [trueUtilRiskIntegral_apply, hint,
    TauCeti.Probability.intervalIntegral_gaussianPDFReal μ c bMax,
    TauCeti.Probability.cdf_gaussianReal_zero_one, TauCeti.Probability.cdf_gaussianReal_zero_one,
    hsqrt2v, div_div, div_div]
  ring

/-- Exact two-tailed threshold risk probability `P(U ≤ c) + P(bMax < U)` in terms of the standard
normal CDF `Φ = cdf (gaussianReal 0 1)` for `U ~ N(μ, σ ^ 2)` (`0 < σ`). -/
theorem utilizationRiskProb_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {μ σ c bMax : ℝ} (hσ : 0 < σ)
    (hU : HasLaw U (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P) :
    P.real {ω | U ω ≤ c} + P.real {ω | bMax < U ω} =
      cdf (gaussianReal 0 1) ((c - μ) / σ) +
        (1 - cdf (gaussianReal 0 1) ((bMax - μ) / σ)) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    exact (sq_pos_of_pos hσ).ne'
  have hsqrt : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  have h1 : P.real {ω | U ω ≤ c} = cdf (gaussianReal 0 1) ((c - μ) / σ) := by
    rw [hU.measureReal_eq (p := fun x : ℝ ↦ x ≤ c) measurableSet_Iic, Set.Iic_def]
    change (gaussianReal μ v).real (Set.Iic c) = _
    rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv c, hsqrt]
  have h2 : P.real {ω | bMax < U ω} = 1 - cdf (gaussianReal 0 1) ((bMax - μ) / σ) := by
    rw [hU.measureReal_eq (p := fun x : ℝ ↦ bMax < x) measurableSet_Ioi]
    change (gaussianReal μ v).real (Set.Ioi bMax) = _
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μ hv bMax, hsqrt,
      ← TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    congr 1
    ring
  rw [h1, h2]

/-- Exact equality between the two-tailed threshold risk probability `P(U ≤ c) + P(bMax < U)` and
`trueUtilRiskIntegral μ σ c bMax` for `U ~ N(μ, σ ^ 2)` (`0 < σ`, `c ≤ bMax`). -/
theorem utilizationRiskProb_eq_trueUtilRiskIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → ℝ} {μ σ c bMax : ℝ} (hσ : 0 < σ) (hc : c ≤ bMax)
    (hU : HasLaw U (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P) :
    P.real {ω | U ω ≤ c} + P.real {ω | bMax < U ω} =
      trueUtilRiskIntegral μ σ c bMax := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    exact (sq_pos_of_pos hσ).ne'
  have hsqrt : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  have hIoc : (gaussianReal μ v).real (Set.Ioc c bMax) =
      cdf (gaussianReal 0 1) ((bMax - μ) / σ) - cdf (gaussianReal 0 1) ((c - μ) / σ) := by
    rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one μ hv hc
      Set.Ioo_subset_Ioc_self Set.Ioc_subset_Icc_self, hsqrt]
  have hCompl : (Set.Iic c ∪ Set.Ioi bMax) = (Set.Ioc c bMax)ᶜ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_Ioc, not_and,
      not_le]
    constructor
    · rintro (hxc | hbx) hcx
      · exact False.elim ((lt_irrefl c) (hcx.trans_le hxc))
      · exact hbx
    · intro h
      by_cases hcx : c < x
      · exact Or.inr (h hcx)
      · exact Or.inl (not_lt.mp hcx)
  have hDisj : Disjoint (Set.Iic c) (Set.Ioi bMax) :=
    Set.disjoint_left.2 fun _ hxc hbx ↦ not_le_of_gt hbx (hxc.trans hc)
  have hUnion : P.real {ω | U ω ≤ c} + P.real {ω | bMax < U ω} =
      1 - (gaussianReal μ v).real (Set.Ioc c bMax) := by
    rw [hU.measureReal_eq (p := fun x : ℝ ↦ x ≤ c) measurableSet_Iic,
      hU.measureReal_eq (p := fun x : ℝ ↦ bMax < x) measurableSet_Ioi]
    change (gaussianReal μ v).real (Set.Iic c) + (gaussianReal μ v).real (Set.Ioi bMax) = _
    have hcomp := measureReal_add_measureReal_compl (μ := gaussianReal μ v)
      (measurableSet_Ioc (a := c) (b := bMax))
    have huniv : (gaussianReal μ v).real Set.univ = 1 := by simp [measureReal_def]
    rw [← measureReal_union hDisj measurableSet_Ioi, hCompl]
    linarith
  rw [hUnion, hIoc, trueUtilRiskIntegral_eq_cdf hσ]
  ring

/-- Closed-form evaluation of `paperUtilRiskIntegral c bMax σ` for `0 < σ`:
`paperUtilRiskIntegral c bMax σ = 1 - σ * (Φ (bMax / σ) - Φ (c / σ))`, showing the extra
unnormalized factor `σ` multiplying the interval probability. -/
theorem paperUtilRiskIntegral_eq_cdf {c bMax σ : ℝ} (hσ : 0 < σ) :
    paperUtilRiskIntegral c bMax σ =
      1 - σ * (cdf (gaussianReal 0 1) (bMax / σ) - cdf (gaussianReal 0 1) (c / σ)) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hsqrt2v : √(2 * (v : ℝ)) = σ * √2 := by
    have hvcoe : (v : ℝ) = σ ^ 2 := rfl
    rw [hvcoe, Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le, mul_comm]
  have hsqrt2piv : √(2 * Real.pi * (v : ℝ)) = √(2 * Real.pi) * σ := by
    have hvcoe : (v : ℝ) = σ ^ 2 := rfl
    rw [hvcoe, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hint :
      (1 / √(2 * Real.pi)) * ∫ u in c..bMax, Real.exp (-(u ^ 2) / (2 * σ ^ 2)) =
        σ * ∫ u in c..bMax, gaussianPDFReal 0 v u := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1
    ext u
    simp only [gaussianPDFReal_def, hsqrt2piv, sub_zero, one_div]
    have hpi : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hσne : σ ≠ 0 := hσ.ne'
    field_simp [hpi, hσne]
    rfl
  rw [paperUtilRiskIntegral_apply, hint,
    TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 c bMax,
    TauCeti.Probability.cdf_gaussianReal_zero_one, TauCeti.Probability.cdf_gaussianReal_zero_one,
    sub_zero, sub_zero, hsqrt2v, div_div, div_div]
  ring

/-- Counterexample to the appendix's unnormalized risk integral formula: at `c = -2`, `bMax = 100`,
and `σ = 2`, `paperUtilRiskIntegral (-2) 100 2 < 0` (strictly negative, hence impossible as a
probability). -/
theorem erratum_utilization_risk_integral_false :
    paperUtilRiskIntegral (-2) 100 2 < 0 := by
  have hquad :
      (10 : ℝ) / 3 ≤ ∫ u in (-2 : ℝ)..2, Real.exp (-(u ^ 2) / (2 * (2 : ℝ) ^ 2)) := by
    have hle : ∀ u ∈ Set.Icc (-2 : ℝ) 2,
        (-(u ^ 2) / 8 + 1 : ℝ) ≤ Real.exp (-(u ^ 2) / (2 * (2 : ℝ) ^ 2)) := fun u _ ↦ by
      have h := Real.add_one_le_exp (-(u ^ 2) / 8)
      have heq : -(u ^ 2) / (2 * (2 : ℝ) ^ 2) = -(u ^ 2) / 8 := by ring
      rwa [heq]
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ -(u ^ 2) / 8 + 1) volume (-2) 2 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-(u ^ 2) / (2 * (2 : ℝ) ^ 2)))
        volume (-2) 2 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hmono := intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 hle
    have hval : (∫ u in (-2 : ℝ)..2, (-(u ^ 2) / 8 + 1 : ℝ)) = 10 / 3 := by
      have hadd : (∫ u in (-2 : ℝ)..2, (-(u ^ 2) / 8 + (1 : ℝ))) =
          (∫ u in (-2 : ℝ)..2, -(u ^ 2) / 8) + ∫ _u in (-2 : ℝ)..2, (1 : ℝ) :=
        intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hneg : (∫ u in (-2 : ℝ)..2, -(u ^ 2) / 8) =
          -(1 / 8 : ℝ) * ∫ u in (-2 : ℝ)..2, u ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        ext u
        ring
      rw [hadd, hneg, integral_pow, intervalIntegral.integral_const]
      norm_num
    linarith
  have htail :
      0 ≤ ∫ u in (2 : ℝ)..100, Real.exp (-(u ^ 2) / (2 * (2 : ℝ) ^ 2)) :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ (Real.exp_pos _).le
  have hadj :
      (∫ u in (-2 : ℝ)..2, Real.exp (-(u ^ 2) / (2 * (2 : ℝ) ^ 2))) +
        (∫ u in (2 : ℝ)..100, Real.exp (-(u ^ 2) / (2 * (2 : ℝ) ^ 2))) =
        ∫ u in (-2 : ℝ)..100, Real.exp (-(u ^ 2) / (2 * (2 : ℝ) ^ 2)) :=
    intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hInt_ge :
      (10 : ℝ) / 3 ≤ ∫ u in (-2 : ℝ)..100, Real.exp (-(u ^ 2) / (2 * (2 : ℝ) ^ 2)) := by
    linarith
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 10 / 3 := by
    have hpi : 2 * Real.pi < (10 / 3 : ℝ) ^ 2 := by
      linarith [Real.pi_lt_four]
    calc Real.sqrt (2 * Real.pi)
        < Real.sqrt ((10 / 3 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hpi
      _ = 10 / 3 := Real.sqrt_sq (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hgt :
      1 < (1 / Real.sqrt (2 * Real.pi)) *
        ∫ u in (-2 : ℝ)..100, Real.exp (-(u ^ 2) / (2 * (2 : ℝ) ^ 2)) := by
    rw [one_div, inv_mul_eq_div, one_lt_div hsqrt_pos]
    exact hsqrt_lt.trans_le hInt_ge
  rw [paperUtilRiskIntegral_apply]
  linarith

/-- Concrete probabilistic witness on `(ℝ, N(0, 2^2), id)` at `μ = 0, σ = 2, c = -2, bMax = 100`:
the true two-tailed risk probability is strictly positive while `paperUtilRiskIntegral (-2) 100 2`
is strictly negative, so the two cannot coincide. -/
theorem erratum_utilization_risk_integral_witness :
    let P : Measure ℝ := gaussianReal 0 (NNReal.mk (2 ^ 2) (sq_nonneg 2))
    let U : ℝ → ℝ := id
    HasLaw U (gaussianReal 0 (NNReal.mk (2 ^ 2) (sq_nonneg 2))) P ∧
      paperUtilRiskIntegral (-2) 100 2 < 0 ∧
      0 < P.real {ω | U ω ≤ -2} + P.real {ω | 100 < U ω} ∧
      paperUtilRiskIntegral (-2) 100 2 ≠
        P.real {ω | U ω ≤ -2} + P.real {ω | 100 < U ω} := by
  intro P U
  have hU : HasLaw U (gaussianReal 0 (NNReal.mk (2 ^ 2) (sq_nonneg 2))) P := HasLaw.id
  have hNeg : paperUtilRiskIntegral (-2) 100 2 < 0 := erratum_utilization_risk_integral_false
  have hPos : 0 < P.real {ω | U ω ≤ -2} + P.real {ω | 100 < U ω} := by
    rw [utilizationRiskProb_eq_cdf (by norm_num) hU]
    have h1 : 0 < cdf (gaussianReal 0 1) ((-2 - 0) / 2) :=
      TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
    have h2 : cdf (gaussianReal 0 1) ((100 - 0) / 2) < 1 :=
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _
    linarith
  refine ⟨hU, hNeg, hPos, ?_⟩
  linarith

end UtilizationRiskIntegral

/-! ### Logistic Approximation to Standard Normal CDF and Chance Constraints -/

section LogisticApproximation

/-- Logistic approximation formula written in the appendix:
`paperLogisticCDF z = (1 + exp (-(1.526 * (1 + 0.1034 * z))))⁻¹`. -/
noncomputable def paperLogisticCDF (z : ℝ) : ℝ :=
  (1 + Real.exp (-(1.526 * (1 + 0.1034 * z))))⁻¹

/-- Unfolding equation for `Papers.arxiv_2402_14844.paperLogisticCDF`. -/
lemma paperLogisticCDF_def :
    paperLogisticCDF =
      fun z : ℝ ↦ (1 + Real.exp (-(1.526 * (1 + 0.1034 * z))))⁻¹ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2402_14844.paperLogisticCDF`. -/
@[simp, grind =]
lemma paperLogisticCDF_apply (z : ℝ) :
    paperLogisticCDF z = (1 + Real.exp (-(1.526 * (1 + 0.1034 * z))))⁻¹ := rfl

/-- Repaired centered logistic CDF family `Φ_κ(z) = Real.sigmoid (κ * z)` with scale parameter
`κ : ℝ`. -/
noncomputable def centeredLogisticCDF (κ z : ℝ) : ℝ :=
  Real.sigmoid (κ * z)

/-- Unfolding equation for `Papers.arxiv_2402_14844.centeredLogisticCDF`. -/
lemma centeredLogisticCDF_def (κ : ℝ) :
    centeredLogisticCDF κ = fun z ↦ Real.sigmoid (κ * z) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2402_14844.centeredLogisticCDF`. -/
@[simp, grind =]
lemma centeredLogisticCDF_apply (κ z : ℝ) :
    centeredLogisticCDF κ z = Real.sigmoid (κ * z) := rfl

/-- At `z = 0`, the appendix's uncentered logistic formula exceeds `1 / 2`. -/
theorem one_half_lt_paperLogisticCDF_zero :
    (1 / 2 : ℝ) < paperLogisticCDF 0 := by
  rw [paperLogisticCDF_apply]
  have hexp : Real.exp (-(1.526 * (1 + 0.1034 * (0 : ℝ)))) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have hpos : 0 < 1 + Real.exp (-(1.526 * (1 + 0.1034 * (0 : ℝ)))) := by positivity
  rw [one_div, inv_lt_inv₀ (by norm_num) hpos]
  linarith

/-- Disproof of the appendix's logistic CDF approximation at `z = 0`:
`paperLogisticCDF 0 ≠ cdf (gaussianReal 0 1) 0` because `cdf (gaussianReal 0 1) 0 = 1 / 2`
while `1 / 2 < paperLogisticCDF 0`. -/
theorem erratum_normal_cdf_logistic_approx_at_zero :
    paperLogisticCDF 0 ≠ cdf (gaussianReal 0 1) 0 := by
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  exact one_half_lt_paperLogisticCDF_zero.ne'

/-- At `z = 0`, `centeredLogisticCDF κ 0 = 1 / 2` (matching `cdf (gaussianReal 0 1) 0`). -/
theorem centeredLogisticCDF_zero (κ : ℝ) :
    centeredLogisticCDF κ 0 = 1 / 2 := by
  simp only [centeredLogisticCDF_apply, mul_zero, Real.sigmoid_zero, one_div]

/-- Reflection symmetry of `centeredLogisticCDF`: `Φ_κ(-z) = 1 - Φ_κ(z)`. -/
theorem centeredLogisticCDF_neg (κ z : ℝ) :
    centeredLogisticCDF κ (-z) = 1 - centeredLogisticCDF κ z := by
  simp only [centeredLogisticCDF_apply, mul_neg, Real.sigmoid_neg]

/-- Strict positivity of `centeredLogisticCDF κ z` for all `κ, z : ℝ`. -/
theorem centeredLogisticCDF_pos (κ z : ℝ) :
    0 < centeredLogisticCDF κ z :=
  Real.sigmoid_pos (κ * z)

/-- Strict upper bound `centeredLogisticCDF κ z < 1` for all `κ, z : ℝ`. -/
theorem centeredLogisticCDF_lt_one (κ z : ℝ) :
    centeredLogisticCDF κ z < 1 :=
  Real.sigmoid_lt_one (κ * z)

/-- Strict monotonicity of `centeredLogisticCDF κ` whenever `0 < κ`. -/
theorem strictMono_centeredLogisticCDF {κ : ℝ} (hκ : 0 < κ) :
    StrictMono (centeredLogisticCDF κ) := by
  intro a b hab
  exact Real.sigmoid_strictMono (mul_lt_mul_of_pos_left hab hκ)

/-- Deterministic log-odds equivalence for a logistic chance constraint:
for `0 < κ` and `p ∈ Set.Ioo (0 : ℝ) 1`,
`centeredLogisticCDF κ z ≤ p ↔ z ≤ Real.log (p / (1 - p)) / κ`. -/
theorem centeredLogisticCDF_le_iff {κ z p : ℝ} (hκ : 0 < κ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    centeredLogisticCDF κ z ≤ p ↔ z ≤ Real.log (p / (1 - p)) / κ := by
  have hp0 : 0 < p := hp.1
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have hsig : Real.sigmoid (Real.log (p / (1 - p))) = p := by
    rw [Real.sigmoid_def, ← Real.log_inv, Real.exp_log (inv_pos.mpr (div_pos hp0 hp1))]
    field_simp
    ring
  rw [centeredLogisticCDF_apply]
  conv_lhs => rw [← hsig]
  rw [Real.sigmoid_le_iff, le_div_iff₀' hκ]

/-- Linearized deterministic chance-constraint equivalence for standardized Gaussian utilization:
for `0 < κ`, `0 < σ`, and `p ∈ Set.Ioo (0 : ℝ) 1`,
`centeredLogisticCDF κ ((c - μ) / σ) ≤ p ↔ c ≤ μ + σ * (Real.log (p / (1 - p)) / κ)`. -/
theorem utilizationChanceConstraint_logistic_iff {κ μ σ c p : ℝ}
    (hκ : 0 < κ) (hσ : 0 < σ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    centeredLogisticCDF κ ((c - μ) / σ) ≤ p ↔
      c ≤ μ + σ * (Real.log (p / (1 - p)) / κ) := by
  rw [centeredLogisticCDF_le_iff hκ hp, div_le_iff₀ hσ]
  constructor <;> intro h <;> linarith

end LogisticApproximation

end Papers.arxiv_2402_14844
