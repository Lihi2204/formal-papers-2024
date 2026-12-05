module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rizky Reza Fauzi, Jerremy Joelnathan
   Stevanlim, "Bayesian Chain Ladder For Cumulative Run-Off Triangle Under Half-Normal
   Distribution Assumption", arXiv:2402.16917 (v1), https://arxiv.org/abs/2402.16917v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Chi.Gaussian
public import TauCeti.Probability.Distributions.Chi.Moments
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.HasLaw

/-!
# Half-Normal Distribution and Its Moments

Formalizes the half-normal distribution with scale parameter $\omega > 0$ from Section 2.2 of
Fauzi and Stevanlim (`arXiv:2402.16917v1`) via the canonical one-degree-of-freedom chi measure
`TauCeti.Probability.chiMeasure 1 √(ω * π / 2)`:
- folding characterization $X = |Y|$ for $Y \sim \mathcal{N}(0, \omega\pi/2)$;
- probability density function $f_X(x) = \frac{2}{\pi\sqrt{\omega}} e^{-x^2/(\omega\pi)}$ for
  $x > 0$ and $0$ for $x \le 0$;
- expectation $\mathbb{E}[X] = \sqrt{\omega}$, second raw moment
  $\mathbb{E}[X^2] = \frac{\pi\omega}{2}$, and variance
  $\mathrm{Var}(X) = \omega(\frac{\pi}{2} - 1)$;
- moment generating function
  $M_X(t) = 2 \exp(\frac{\pi\omega}{4} t^2)(1 - \Phi(-t\sqrt{\frac{\pi\omega}{2}}))$ for all
  $t \in \mathbb{R}$, and existence of all exponential and positive raw moments.

## Main declarations

* `Papers.arxiv_2402_16917.halfNormalMeasure`,
  `Papers.arxiv_2402_16917.halfNormalPDFReal`: canonical half-normal measure and real PDF.
* `Papers.arxiv_2402_16917.halfNormalMeasure_eq_gaussianReal_map_abs`,
  `Papers.arxiv_2402_16917.halfNormalPDFReal_of_pos`,
  `Papers.arxiv_2402_16917.integral_id_halfNormalMeasure`,
  `Papers.arxiv_2402_16917.integral_sq_halfNormalMeasure`,
  `Papers.arxiv_2402_16917.variance_id_halfNormalMeasure`,
  `Papers.arxiv_2402_16917.mgf_id_halfNormalMeasure`: folding characterization, density,
  moments, variance, and moment generating function.

## Source correspondence

* `main.tex` (`arXiv:2402.16917v1`), Section 2.2, Equations
  (6)–(10) (`lines 127-161`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_16917

/-- The half-normal probability measure on `ℝ` with scale parameter `ω > 0`, realized as the
one-degree-of-freedom chi measure with scale `√(ω * π / 2)`. -/
@[expose] def halfNormalMeasure (ω : ℝ) : Measure ℝ :=
  chiMeasure 1 (√(ω * π / 2))

theorem halfNormalMeasure_def (ω : ℝ) :
    halfNormalMeasure ω = chiMeasure 1 (√(ω * π / 2)) :=
  rfl

/-- The real-valued probability density function of the half-normal distribution with scale
parameter `ω > 0`. -/
@[expose] def halfNormalPDFReal (ω x : ℝ) : ℝ :=
  chiPDFReal 1 (√(ω * π / 2)) x

theorem halfNormalPDFReal_def (ω x : ℝ) :
    halfNormalPDFReal ω x = chiPDFReal 1 (√(ω * π / 2)) x :=
  rfl

/-- The standard normal cumulative distribution function $\Phi(z) = \mathbb{P}(Z \le z)$ for
$Z \sim \mathcal{N}(0, 1)$. -/
@[expose] def standardNormalCDF (z : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) z

theorem standardNormalCDF_def (z : ℝ) :
    standardNormalCDF z = cdf (gaussianReal 0 1) z :=
  rfl

/-- For `ω > 0`, `halfNormalMeasure ω` is a probability measure. -/
theorem isProbabilityMeasure_halfNormalMeasure {ω : ℝ} (hω : 0 < ω) :
    IsProbabilityMeasure (halfNormalMeasure ω) :=
  isProbabilityMeasure_chiMeasure zero_le_one (sqrt_pos.mpr (by positivity))

/-- Folding a centered normal distribution with variance `ω * π / 2` across `0` yields
`halfNormalMeasure ω`. -/
theorem halfNormalMeasure_eq_gaussianReal_map_abs {ω : ℝ} (hω : 0 < ω) :
    (gaussianReal 0 ⟨ω * π / 2, by positivity⟩).map (fun x ↦ |x|) = halfNormalMeasure ω := by
  have hpos : 0 < ω * π / 2 := by positivity
  have hv : (⟨ω * π / 2, hpos.le⟩ : ℝ≥0) ≠ 0 := by
    intro h0
    exact hpos.ne' (congrArg NNReal.toReal h0)
  rw [gaussianReal_map_abs hv, halfNormalMeasure_def]
  rfl

/-- If `Y ~ N(0, ω * π / 2)` with `ω > 0`, then `|Y|` has law `halfNormalMeasure ω`. -/
theorem hasLaw_abs_halfNormalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {ω : ℝ} (hω : 0 < ω)
    (hY : HasLaw Y (gaussianReal 0 ⟨ω * π / 2, by positivity⟩) P) :
    HasLaw (fun u ↦ |Y u|) (halfNormalMeasure ω) P := by
  have hpos : 0 < ω * π / 2 := by positivity
  have hv : (⟨ω * π / 2, hpos.le⟩ : ℝ≥0) ≠ 0 := by
    intro h0
    exact hpos.ne' (congrArg NNReal.toReal h0)
  have hlaw : HasLaw (fun u ↦ |Y u|) (chiMeasure 1 √((⟨ω * π / 2, hpos.le⟩ : ℝ≥0) : ℝ)) P :=
    hY.abs_gaussianReal hv
  exact hlaw

/-- On `(0, ∞)`, the half-normal density with scale `ω > 0` equals
`(2 / (π * √ω)) * exp (-x ^ 2 / (ω * π))`. -/
@[simp]
theorem halfNormalPDFReal_of_pos {ω x : ℝ} (hω : 0 < ω) (hx : 0 < x) :
    halfNormalPDFReal ω x = 2 / (π * √ω) * Real.exp (-x ^ 2 / (ω * π)) := by
  set s : ℝ := √(ω * π / 2)
  have hs : 0 < s := sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = ω * π / 2 := sq_sqrt (by positivity)
  rw [halfNormalPDFReal_def, chiPDFReal_of_pos zero_lt_one hs hx]
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h2 : (1 : ℝ) - 1 = 0 := sub_self 1
  have hgamma : Real.Gamma (1 / 2) = √π := Real.Gamma_one_half_eq
  have hrpow : (2 : ℝ) ^ ((1 : ℝ) / 2) = √2 := (sqrt_eq_rpow 2).symm
  rw [h1, h2, hgamma, hrpow, rpow_zero, mul_one]
  have hexp : -(x / s) ^ 2 / 2 = -x ^ 2 / (ω * π) := by
    rw [div_pow, hs_sq]
    field_simp [hω.ne', pi_ne_zero]
  have hcoef : √2 / √π / s = 2 / (π * √ω) := by
    have hs_eq : s = √ω * √π / √2 := by
      simp only [s, sqrt_div (by positivity : 0 ≤ ω * π), sqrt_mul hω.le]
    rw [hs_eq]
    have hpi : √π * √π = π := mul_self_sqrt pi_pos.le
    have htwo : √2 * √2 = 2 := mul_self_sqrt zero_le_two
    field_simp [sqrt_ne_zero'.mpr hω, sqrt_ne_zero'.mpr pi_pos, sqrt_ne_zero'.mpr zero_lt_two]
    nlinarith [hpi, htwo]
  rw [hexp]
  calc √2 / √π * Real.exp (-x ^ 2 / (ω * π)) / s
      = (√2 / √π / s) * Real.exp (-x ^ 2 / (ω * π)) := by ring
    _ = 2 / (π * √ω) * Real.exp (-x ^ 2 / (ω * π)) := by rw [hcoef]

/-- On `(-∞, 0]`, the half-normal density vanishes. -/
@[simp]
theorem halfNormalPDFReal_of_nonpos (ω : ℝ) {x : ℝ} (hx : x ≤ 0) :
    halfNormalPDFReal ω x = 0 :=
  chiPDFReal_of_nonpos hx

/-- Nonnegativity of the half-normal density everywhere on `ℝ`. -/
theorem halfNormalPDFReal_nonneg (ω x : ℝ) : 0 ≤ halfNormalPDFReal ω x :=
  chiPDFReal_nonneg 1 _ x

/-- Measurability of `halfNormalPDFReal ω`. -/
theorem measurable_halfNormalPDFReal (ω : ℝ) : Measurable (halfNormalPDFReal ω) :=
  measurable_chiPDFReal 1 _

/-- `halfNormalMeasure ω` has Lebesgue density `ENNReal.ofReal (halfNormalPDFReal ω x)`. -/
theorem halfNormalMeasure_eq_withDensity (ω : ℝ) :
    halfNormalMeasure ω = volume.withDensity (fun x ↦ ENNReal.ofReal (halfNormalPDFReal ω x)) := by
  rw [halfNormalMeasure_def, chiMeasure_eq_withDensity zero_lt_one]
  congr 1
  funext x
  exact chiPDF_eq_ofReal 1 _ x

/-- Any random variable with law `halfNormalMeasure ω` admits a Lebesgue density. -/
theorem hasPDF_of_hasLaw_halfNormalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {ω : ℝ} (hX : HasLaw X (halfNormalMeasure ω) P) :
    HasPDF X P :=
  hasPDF_of_hasLaw_chiMeasure zero_lt_one hX

/-- The Lebesgue density of any random variable with law `halfNormalMeasure ω` agrees a.e.
with `ENNReal.ofReal (halfNormalPDFReal ω x)`. -/
theorem pdf_eq_ofReal_halfNormalPDFReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {ω : ℝ} (hX : HasLaw X (halfNormalMeasure ω) P) :
    pdf X P =ᵐ[volume] fun x ↦ ENNReal.ofReal (halfNormalPDFReal ω x) := by
  refine (pdf_eq_chiPDF_of_hasLaw_chiMeasure zero_lt_one hX).trans (.of_forall fun x ↦ ?_)
  exact chiPDF_eq_ofReal 1 _ x

/-- The real half-normal density integrates to `1` on `ℝ` for `ω > 0`. -/
theorem integral_halfNormalPDFReal_eq_one {ω : ℝ} (hω : 0 < ω) :
    ∫ x : ℝ, halfNormalPDFReal ω x = 1 := by
  have : IsProbabilityMeasure (halfNormalMeasure ω) := isProbabilityMeasure_halfNormalMeasure hω
  have hlint : ∫⁻ x : ℝ, ENNReal.ofReal (halfNormalPDFReal ω x) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← halfNormalMeasure_eq_withDensity ω, measure_univ]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (halfNormalPDFReal_nonneg ω))
    (measurable_halfNormalPDFReal ω).aestronglyMeasurable, hlint, ENNReal.toReal_one]

/-- The expectation of `halfNormalMeasure ω` equals `√ω` for `ω > 0`. -/
theorem integral_id_halfNormalMeasure {ω : ℝ} (hω : 0 < ω) :
    ∫ x : ℝ, x ∂halfNormalMeasure ω = √ω := by
  rw [halfNormalMeasure_def, integral_id_chiMeasure zero_le_one (sqrt_pos.mpr (by positivity))]
  have h1 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [h1, Real.Gamma_one, Real.Gamma_one_half_eq]
  have hs : √(ω * π / 2) = √ω * √π / √2 := by
    rw [sqrt_div (by positivity), sqrt_mul hω.le]
  rw [hs]
  field_simp [sqrt_ne_zero'.mpr pi_pos, sqrt_ne_zero'.mpr zero_lt_two]

/-- Any random variable with law `halfNormalMeasure ω` (`ω > 0`) has expectation `√ω`. -/
theorem integral_eq_sqrt_of_hasLaw_halfNormalMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {ω : ℝ} (hω : 0 < ω)
    (hX : HasLaw X (halfNormalMeasure ω) P) :
    ∫ u, X u ∂P = √ω := by
  calc ∫ u, X u ∂P
      = ∫ x, x ∂(P.map X) := (integral_map hX.aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ x, x ∂halfNormalMeasure ω := by rw [hX.map_eq]
    _ = √ω := integral_id_halfNormalMeasure hω

/-- The second raw moment of `halfNormalMeasure ω` equals `π * ω / 2` for `ω > 0`. -/
theorem integral_sq_halfNormalMeasure {ω : ℝ} (hω : 0 < ω) :
    ∫ x : ℝ, x ^ 2 ∂halfNormalMeasure ω = π * ω / 2 := by
  rw [halfNormalMeasure_def, integral_sq_chiMeasure zero_le_one (sqrt_pos.mpr (by positivity)),
    sq_sqrt (by positivity), mul_one]
  ring

/-- Any random variable with law `halfNormalMeasure ω` (`ω > 0`) has second raw moment
`π * ω / 2`. -/
theorem integral_sq_eq_of_hasLaw_halfNormalMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {ω : ℝ} (hω : 0 < ω)
    (hX : HasLaw X (halfNormalMeasure ω) P) :
    ∫ u, X u ^ 2 ∂P = π * ω / 2 := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (P.map X) := by fun_prop
  calc ∫ u, X u ^ 2 ∂P
      = ∫ x, x ^ 2 ∂(P.map X) := (integral_map hX.aemeasurable hmeas).symm
    _ = ∫ x, x ^ 2 ∂halfNormalMeasure ω := by rw [hX.map_eq]
    _ = π * ω / 2 := integral_sq_halfNormalMeasure hω

/-- The variance of `halfNormalMeasure ω` equals `ω * (π / 2 - 1)` for `ω > 0`. -/
theorem variance_id_halfNormalMeasure {ω : ℝ} (hω : 0 < ω) :
    variance id (halfNormalMeasure ω) = ω * (π / 2 - 1) := by
  rw [halfNormalMeasure_def, variance_id_chiMeasure zero_le_one (sqrt_pos.mpr (by positivity)),
    sq_sqrt (by positivity)]
  have h1 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [h1, Real.Gamma_one, Real.Gamma_one_half_eq, one_div, inv_pow, sq_sqrt pi_pos.le]
  field_simp [pi_ne_zero]

/-- Any random variable with law `halfNormalMeasure ω` (`ω > 0`) has variance `ω * (π / 2 - 1)`. -/
theorem variance_eq_of_hasLaw_halfNormalMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {ω : ℝ} (hω : 0 < ω)
    (hX : HasLaw X (halfNormalMeasure ω) P) :
    variance X P = ω * (π / 2 - 1) := by
  rw [← variance_id_map hX.aemeasurable, hX.map_eq, variance_id_halfNormalMeasure hω]

/-- Every exponential moment of `halfNormalMeasure ω` is finite on all of `ℝ`. -/
theorem integrableExpSet_id_halfNormalMeasure (ω : ℝ) :
    integrableExpSet id (halfNormalMeasure ω) = univ :=
  integrableExpSet_id_chiMeasure 1 _

/-- Every natural power is integrable under `halfNormalMeasure ω`. -/
theorem integrable_pow_halfNormalMeasure (ω : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (halfNormalMeasure ω) :=
  integrable_pow_chiMeasure 1 _ k

/-- The moment generating function of `halfNormalMeasure ω` (`ω > 0`) at any `t : ℝ` is
$M_X(t) = 2 \exp(\frac{\pi\omega}{4} t^2)(1 - \Phi(-t\sqrt{\frac{\pi\omega}{2}}))$. -/
theorem mgf_id_halfNormalMeasure {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    mgf id (halfNormalMeasure ω) t =
      2 * Real.exp (π * ω / 4 * t ^ 2) * (1 - standardNormalCDF (-t * √(π * ω / 2))) := by
  set s : ℝ := √(ω * π / 2)
  have hs : 0 < s := sqrt_pos.mpr (by positivity)
  have hchi : chiMeasure 1 s = (gaussianReal 0 1).map (fun x ↦ s * |x|) := by
    have hcomp : (fun x : ℝ ↦ s * |x|) = (fun y : ℝ ↦ s * y) ∘ (fun x : ℝ ↦ |x|) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_abs one_ne_zero, NNReal.coe_one, sqrt_one,
      chiMeasure_map_const_mul hs, mul_one]
  rw [mgf, halfNormalMeasure_def]
  change ∫ x, Real.exp (t * x) ∂chiMeasure 1 s = _
  rw [hchi, integral_map (by fun_prop) (by fun_prop)]
  have hmul : (fun x : ℝ ↦ Real.exp (t * (s * |x|))) = fun x ↦ Real.exp ((t * s) * |x|) := by
    funext x
    ring_nf
  rw [hmul, integral_exp_mul_abs_gaussianReal (t * s)]
  have hcdf : cdf (gaussianReal 0 1) (t * s) = 1 - standardNormalCDF (-t * √(π * ω / 2)) := by
    have hneg : -(t * s) = -t * √(π * ω / 2) := by
      simp only [s, mul_comm ω π]
      ring
    rw [standardNormalCDF_def, ← hneg, cdf_gaussianReal_zero_one_neg, sub_sub_cancel]
  have hexp : (t * s) ^ 2 / 2 = π * ω / 4 * t ^ 2 := by
    rw [mul_pow]
    simp only [s, sq_sqrt (by positivity : 0 ≤ ω * π / 2)]
    ring
  rw [hcdf, hexp]

/-- Moment generating function of any random variable with law `halfNormalMeasure ω` (`ω > 0`). -/
theorem mgf_eq_of_hasLaw_halfNormalMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {ω : ℝ} (hω : 0 < ω)
    (hX : HasLaw X (halfNormalMeasure ω) P) (t : ℝ) :
    mgf X P t =
      2 * Real.exp (π * ω / 4 * t ^ 2) * (1 - standardNormalCDF (-t * √(π * ω / 2))) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (t * x)) (P.map X) := by fun_prop
  rw [mgf]
  calc ∫ u, Real.exp (t * X u) ∂P
      = ∫ x, Real.exp (t * x) ∂(P.map X) := (integral_map hX.aemeasurable hmeas).symm
    _ = mgf id (halfNormalMeasure ω) t := by rw [hX.map_eq]; rfl
    _ = 2 * Real.exp (π * ω / 4 * t ^ 2) * (1 - standardNormalCDF (-t * √(π * ω / 2))) :=
        mgf_id_halfNormalMeasure hω t

end Papers.arxiv_2402_16917
