module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Peña, Michael Jauch, "Properties of
   the generalized inverse Gaussian with applications to Monte Carlo simulation and distribution
   function evaluation", arXiv:2401.00749 (v1), https://arxiv.org/abs/2401.00749. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
public import TauCeti.Probability.Distributions.InverseGaussian.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gamma.PDF
public import TauCeti.Probability.Distributions.Gamma.Measurability
public import TauCeti.Probability.Kernel.Disintegration.SigmaFinite
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Continuous Inverse Gaussian Mixture and Data-Augmented Gibbs Sampler

Formalization of Section 2 and Appendix A.1 (`prop:mixt1`, `prop:cond`, and the Normal--GIG
posterior example) of Peña and Jauch (2024), `arXiv:2401.00749v1`.

## Main declarations

* `mixtNegConst`, `mixtPosConst`, `mixtNegPDFReal`, `mixtPosPDFReal`, `mixtNegMeasure`,
  `mixtPosMeasure`: normalizing constants, mixing densities, and mixing probability measures on
  `(0, ∞)` for `p < -1 / 2` and `p > -1 / 2`.
* `invGauss_mul_mixtNegPDFReal_eq_gig_mul_gamma`, `invGauss_mul_mixtPosPDFReal_eq_gig_mul_gamma`:
  exact bivariate density factorizations connecting the inverse Gaussian mixture to the GIG law
  and Gamma conditionals.
* `gigPDFReal_eq_integral_invGauss_neg`, `gigPDFReal_eq_integral_invGauss_pos`: continuous
  inverse Gaussian mixture representation of `gigPDFReal`.
* `mixtNegCondXKernel`, `mixtNegCondYKernel`, `mixtPosCondXKernel`, `mixtPosCondYKernel`,
  `mixtNeg_compProd_swap_eq`, `condKernel_mixtNeg_ae_eq`, `mixtPos_compProd_swap_eq`,
  `condKernel_mixtPos_ae_eq`: transition kernels, joint reversal identities, and `condKernel`
  disintegrations.
* `normalGigSampleMean`, `normalGigPostMean`, `normalGigPostVar`, `normalGigPostShape`,
  `normalGigPostRateB`, `normalGigPosteriorMeasure`, `normalGig_density_propto_normal`,
  `normalGig_density_propto_gig`, `normalGig_cond_mu_ae_eq`, `normalGig_cond_sigmaSq_ae_eq`,
  `normalGigAugNeg_marginal_eq`, `normalGigAugPos_marginal_eq`: Normal--GIG posterior example,
  two-block conditionals, and three-block data augmentation.

## Source correspondence

* `arXiv:2401.00749v1` Section 2 (lines 91--127, 147--172) and Appendix A.1 (lines 273--410).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real

namespace Papers.arxiv_2401_00749

/-! ### Normalizing constants and mixing densities -/

/-- Normalizing constant `Z₀` of the auxiliary mixing density for `p < -1 / 2`. -/
@[expose] def mixtNegConst (p a b : ℝ) : ℝ :=
  b ^ ((p + 1) / 2) * Real.sqrt 2 * Real.Gamma (-p - 1 / 2) *
    Real.besselK p (Real.sqrt (a * b)) / (a ^ (p / 2) * Real.sqrt Real.pi)

theorem mixtNegConst_def (p a b : ℝ) :
    mixtNegConst p a b =
      b ^ ((p + 1) / 2) * Real.sqrt 2 * Real.Gamma (-p - 1 / 2) *
        Real.besselK p (Real.sqrt (a * b)) / (a ^ (p / 2) * Real.sqrt Real.pi) := rfl

/-- Strict positivity of `mixtNegConst p a b` for `0 < a`, `0 < b`, and `p < -1 / 2`. -/
theorem mixtNegConst_pos {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) :
    0 < mixtNegConst p a b := by
  have hG := Real.Gamma_pos_of_pos (by linarith : 0 < -p - 1 / 2)
  have hK := Real.besselK_pos p (Real.sqrt_pos.mpr (mul_pos ha hb))
  rw [mixtNegConst_def]; positivity

/-- Normalizing constant `Z₁` of the auxiliary mixing density for `-1 / 2 < p`. -/
@[expose] def mixtPosConst (p a b : ℝ) : ℝ :=
  b ^ (p / 2) * Real.sqrt 2 * Real.Gamma (p + 1 / 2) *
    Real.besselK p (Real.sqrt (a * b)) / (a ^ (p / 2) * Real.sqrt Real.pi)

theorem mixtPosConst_def (p a b : ℝ) :
    mixtPosConst p a b =
      b ^ (p / 2) * Real.sqrt 2 * Real.Gamma (p + 1 / 2) *
        Real.besselK p (Real.sqrt (a * b)) / (a ^ (p / 2) * Real.sqrt Real.pi) := rfl

/-- Strict positivity of `mixtPosConst p a b` for `0 < a`, `0 < b`, and `-1 / 2 < p`. -/
theorem mixtPosConst_pos {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) :
    0 < mixtPosConst p a b := by
  have hG := Real.Gamma_pos_of_pos (by linarith : 0 < p + 1 / 2)
  have hK := Real.besselK_pos p (Real.sqrt_pos.mpr (mul_pos ha hb))
  rw [mixtPosConst_def]; positivity

/-- Real-valued mixing density `f_Y(y)` for `p < -1 / 2`, supported on `(0, ∞)`. -/
@[expose] def mixtNegPDFReal (p a b y : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ p < -1 / 2 ∧ 0 < y then
    (1 / mixtNegConst p a b) * y ^ (-(p + 3 / 2)) * Real.exp (-Real.sqrt (b * (a + 2 * y)))
  else 0

theorem mixtNegPDFReal_def (p a b y : ℝ) :
    mixtNegPDFReal p a b y =
      if 0 < a ∧ 0 < b ∧ p < -1 / 2 ∧ 0 < y then
        (1 / mixtNegConst p a b) * y ^ (-(p + 3 / 2)) * Real.exp (-Real.sqrt (b * (a + 2 * y)))
      else 0 := rfl

@[simp]
theorem mixtNegPDFReal_of_pos {p a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2)
    (hy : 0 < y) :
    mixtNegPDFReal p a b y =
      (1 / mixtNegConst p a b) * y ^ (-(p + 3 / 2)) *
        Real.exp (-Real.sqrt (b * (a + 2 * y))) :=
  ite_eq_left ⟨ha, hb, hp, hy⟩

@[simp]
theorem mixtNegPDFReal_of_nonpos (p a b : ℝ) {y : ℝ} (hy : y ≤ 0) :
    mixtNegPDFReal p a b y = 0 :=
  ite_eq_right fun h ↦ (not_lt.mpr hy) h.2.2.2

theorem mixtNegPDFReal_nonneg (p a b y : ℝ) : 0 ≤ mixtNegPDFReal p a b y := by
  rw [mixtNegPDFReal_def]; split_ifs with h
  · have hZ := mixtNegConst_pos h.1 h.2.1 h.2.2.1
    exact mul_nonneg (mul_nonneg (one_div_pos.mpr hZ).le (Real.rpow_pos_of_pos h.2.2.2 _).le)
      (Real.exp_pos _).le
  · exact le_rfl

@[fun_prop]
theorem measurable_mixtNegPDFReal (p a b : ℝ) : Measurable (mixtNegPDFReal p a b) := by
  unfold mixtNegPDFReal
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  by_cases h : 0 < a ∧ 0 < b ∧ p < -1 / 2
  · convert measurableSet_Ioi (a := (0 : ℝ)) using 1; ext y; simp [h]
  · convert MeasurableSet.empty using 1
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hy ↦ h ⟨hy.1, hy.2.1, hy.2.2.1⟩

/-- `ℝ≥0∞`-valued mixing density and measure for `p < -1 / 2`. -/
@[expose] def mixtNegPDF (p a b y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (mixtNegPDFReal p a b y)

theorem mixtNegPDF_eq_ofReal (p a b y : ℝ) :
    mixtNegPDF p a b y = ENNReal.ofReal (mixtNegPDFReal p a b y) := rfl

@[fun_prop]
theorem measurable_mixtNegPDF (p a b : ℝ) : Measurable (mixtNegPDF p a b) :=
  (measurable_mixtNegPDFReal p a b).ennreal_ofReal

/-- Probability measure on `(0, ∞)` with density `mixtNegPDFReal p a b` for `p < -1 / 2`. -/
@[expose] def mixtNegMeasure (p a b : ℝ) : Measure ℝ := volume.withDensity (mixtNegPDF p a b)

theorem mixtNegMeasure_eq_withDensity (p a b : ℝ) :
    mixtNegMeasure p a b = volume.withDensity (mixtNegPDF p a b) := rfl

/-- Real-valued mixing density `f_Y(y)` for `-1 / 2 < p`, supported on `(0, ∞)`. -/
@[expose] def mixtPosPDFReal (p a b y : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ -1 / 2 < p ∧ 0 < y then
    (1 / mixtPosConst p a b) * (y ^ (p - 1 / 2) / Real.sqrt (b + 2 * y)) *
      Real.exp (-Real.sqrt (a * (b + 2 * y)))
  else 0

theorem mixtPosPDFReal_def (p a b y : ℝ) :
    mixtPosPDFReal p a b y =
      if 0 < a ∧ 0 < b ∧ -1 / 2 < p ∧ 0 < y then
        (1 / mixtPosConst p a b) * (y ^ (p - 1 / 2) / Real.sqrt (b + 2 * y)) *
          Real.exp (-Real.sqrt (a * (b + 2 * y)))
      else 0 := rfl

@[simp]
theorem mixtPosPDFReal_of_pos {p a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p)
    (hy : 0 < y) :
    mixtPosPDFReal p a b y =
      (1 / mixtPosConst p a b) * (y ^ (p - 1 / 2) / Real.sqrt (b + 2 * y)) *
        Real.exp (-Real.sqrt (a * (b + 2 * y))) :=
  ite_eq_left ⟨ha, hb, hp, hy⟩

@[simp]
theorem mixtPosPDFReal_of_nonpos (p a b : ℝ) {y : ℝ} (hy : y ≤ 0) :
    mixtPosPDFReal p a b y = 0 :=
  ite_eq_right fun h ↦ (not_lt.mpr hy) h.2.2.2

theorem mixtPosPDFReal_nonneg (p a b y : ℝ) : 0 ≤ mixtPosPDFReal p a b y := by
  rw [mixtPosPDFReal_def]; split_ifs with h
  · have hZ := mixtPosConst_pos h.1 h.2.1 h.2.2.1
    exact mul_nonneg
      (mul_nonneg (one_div_pos.mpr hZ).le
        (div_nonneg (Real.rpow_pos_of_pos h.2.2.2 _).le (Real.sqrt_nonneg _)))
      (Real.exp_pos _).le
  · exact le_rfl

@[fun_prop]
theorem measurable_mixtPosPDFReal (p a b : ℝ) : Measurable (mixtPosPDFReal p a b) := by
  unfold mixtPosPDFReal
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  by_cases h : 0 < a ∧ 0 < b ∧ -1 / 2 < p
  · convert measurableSet_Ioi (a := (0 : ℝ)) using 1; ext y; simp [h]
  · convert MeasurableSet.empty using 1
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hy ↦ h ⟨hy.1, hy.2.1, hy.2.2.1⟩

/-- `ℝ≥0∞`-valued mixing density and measure for `-1 / 2 < p`. -/
@[expose] def mixtPosPDF (p a b y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (mixtPosPDFReal p a b y)

theorem mixtPosPDF_eq_ofReal (p a b y : ℝ) :
    mixtPosPDF p a b y = ENNReal.ofReal (mixtPosPDFReal p a b y) := rfl

@[fun_prop]
theorem measurable_mixtPosPDF (p a b : ℝ) : Measurable (mixtPosPDF p a b) :=
  (measurable_mixtPosPDFReal p a b).ennreal_ofReal

/-- Probability measure on `(0, ∞)` with density `mixtPosPDFReal p a b` for `-1 / 2 < p`. -/
@[expose] def mixtPosMeasure (p a b : ℝ) : Measure ℝ := volume.withDensity (mixtPosPDF p a b)

theorem mixtPosMeasure_eq_withDensity (p a b : ℝ) :
    mixtPosMeasure p a b = volume.withDensity (mixtPosPDF p a b) := rfl

/-! ### Exact bivariate density factorization and continuous mixture representation -/

private lemma gammaPDFReal_of_neg_param {a r y : ℝ} (ha : 0 < a) (hr : 0 < r) (hy : y < 0) :
    gammaPDFReal a r y = 0 :=
  le_antisymm (ENNReal.ofReal_eq_zero.mp (gammaPDF_of_neg hy)) (gammaPDFReal_nonneg ha hr y)

private lemma integral_gammaPDFReal_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ y, gammaPDFReal a r y = 1 := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hr
  simpa using (TauCeti.Probability.integral_gammaMeasure_eq ha hr (fun _ ↦ (1 : ℝ))).symm

private lemma sqrt_div_two_pi_cube {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Real.sqrt (c / (2 * Real.pi * x ^ 3)) =
      Real.sqrt c / (Real.sqrt 2 * Real.sqrt Real.pi * x ^ (3 / 2 : ℝ)) := by
  have h3 : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
    rw [sq, ← Real.rpow_add hx, show (3 / 2 : ℝ) + 3 / 2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have hrad : c / (2 * Real.pi * x ^ 3) =
      (Real.sqrt c / (Real.sqrt 2 * Real.sqrt Real.pi * x ^ (3 / 2 : ℝ))) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt zero_le_two,
      Real.sq_sqrt Real.pi_pos.le, h3]
  rw [hrad, Real.sqrt_sq (by positivity)]

/-- Exact bivariate density factorization for `p < -1 / 2` on `(0, ∞) × (0, ∞)`. -/
theorem invGauss_mul_mixtNegPDFReal_eq_gig_mul_gamma {p a b x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) (hx : 0 < x) (hy : 0 < y) :
    inverseGaussianPDFReal (Real.sqrt (b / (a + 2 * y))) b x * mixtNegPDFReal p a b y =
      gigPDFReal p a b x * gammaPDFReal (-(p + 1 / 2)) x y := by
  have hay : 0 < a + 2 * y := by linarith
  have hμ : 0 < Real.sqrt (b / (a + 2 * y)) := Real.sqrt_pos.mpr (div_pos hb hay)
  have hs2 : Real.sqrt (b / (a + 2 * y)) ^ 2 = b / (a + 2 * y) :=
    Real.sq_sqrt (div_pos hb hay).le
  have hmul : (a + 2 * y) * Real.sqrt (b / (a + 2 * y)) = Real.sqrt (b * (a + 2 * y)) := by
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, hs2, Real.sq_sqrt (mul_pos hb hay).le]
    field_simp [hay.ne']
  have hexp_ig : -(b * (x - Real.sqrt (b / (a + 2 * y))) ^ 2) /
      (2 * (Real.sqrt (b / (a + 2 * y))) ^ 2 * x) =
      -(a * x + b / x) / 2 - x * y + Real.sqrt (b * (a + 2 * y)) := by
    rw [hs2, sub_sq, hs2]; field_simp [hay.ne', hx.ne', hb.ne']
    linear_combination 2 * x * hmul
  have hxpow : x ^ (p - 1) * x ^ (-(p + 1 / 2)) * x ^ (3 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx, show p - 1 + -(p + 1 / 2) + 3 / 2 = 0 by ring,
      Real.rpow_zero]
  have hbpow : b ^ ((p + 1) / 2) = Real.sqrt b * b ^ (p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb]; congr 1; ring
  have hexp_c : Real.exp (Real.sqrt (b * (a + 2 * y))) *
      Real.exp (-Real.sqrt (b * (a + 2 * y))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [inverseGaussianPDFReal_of_pos hμ hb hx, mixtNegPDFReal_of_pos ha hb hp hy,
    gigPDFReal_of_pos p ha hb hx, gammaPDFReal_of_nonneg hy.le, gigNormConst_def,
    mixtNegConst_def, Real.div_rpow hb.le ha.le, sqrt_div_two_pi_cube hb hx, hexp_ig,
    sub_eq_add_neg, Real.exp_add, Real.exp_add, hbpow,
    show y ^ (-(p + 3 / 2)) = y ^ (-(p + 1 / 2) - 1) by congr 1; ring,
    show -p - 1 / 2 = -(p + 1 / 2) by ring]
  have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  generalize Real.Gamma (-(p + 1 / 2)) = G, Real.besselK p (Real.sqrt (a * b)) = K
  field_simp [(Real.sqrt_pos.mpr hb).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.rpow_pos_of_pos ha (p / 2)).ne', (Real.rpow_pos_of_pos hb (p / 2)).ne']
  rw [Real.sq_sqrt zero_le_two]
  have hx3 : x ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  calc
    2 * Real.exp (Real.sqrt (b * (a + 2 * y))) * Real.exp (-Real.sqrt (b * (a + 2 * y))) /
        (G * K)
      = 2 * (Real.exp (Real.sqrt (b * (a + 2 * y))) * Real.exp (-Real.sqrt (b * (a + 2 * y)))) /
          (G * K) := by ring
    _ = 2 / (G * K) := by rw [hexp_c, mul_one]
    _ = 2 * (x ^ (p - 1) * x ^ (-(p + 1 / 2)) * x ^ (3 / 2 : ℝ)) / (G * K) := by
        rw [hxpow, mul_one]
    _ = 2 * x ^ (3 / 2 : ℝ) * x ^ (p - 1) * x ^ (-((2 * p + 1) / 2)) / (G * K) := by
        rw [show -((2 * p + 1) / 2) = -(p + 1 / 2) by ring]; ring

/-- Exact bivariate density factorization for `-1 / 2 < p` on `(0, ∞) × (0, ∞)`. -/
theorem invGauss_mul_mixtPosPDFReal_eq_gig_mul_gamma {p a b x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) (hx : 0 < x) (hy : 0 < y) :
    inverseGaussianPDFReal (Real.sqrt ((b + 2 * y) / a)) (b + 2 * y) x * mixtPosPDFReal p a b y =
      gigPDFReal p a b x * gammaPDFReal (p + 1 / 2) x⁻¹ y := by
  have hby : 0 < b + 2 * y := by linarith
  have hμ : 0 < Real.sqrt ((b + 2 * y) / a) := Real.sqrt_pos.mpr (div_pos hby ha)
  have hs2 : Real.sqrt ((b + 2 * y) / a) ^ 2 = (b + 2 * y) / a :=
    Real.sq_sqrt (div_pos hby ha).le
  have hmul : a * Real.sqrt ((b + 2 * y) / a) = Real.sqrt (a * (b + 2 * y)) := by
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, hs2, Real.sq_sqrt (mul_pos ha hby).le]
    field_simp [ha.ne']
  have hexp_ig : -((b + 2 * y) * (x - Real.sqrt ((b + 2 * y) / a)) ^ 2) /
      (2 * (Real.sqrt ((b + 2 * y) / a)) ^ 2 * x) =
      -(a * x + b / x) / 2 - x⁻¹ * y + Real.sqrt (a * (b + 2 * y)) := by
    rw [hs2, sub_sq, hs2]; field_simp [ha.ne', hx.ne', hby.ne']
    rw [mul_comm a (b + 2 * y)] at hmul
    linear_combination 2 * x * hmul
  have hxpow : x ^ (p - 1) * (x⁻¹) ^ (p + 1 / 2) * x ^ (3 / 2 : ℝ) = 1 := by
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx,
      show p - 1 + -(p + 1 / 2) + 3 / 2 = 0 by ring, Real.rpow_zero]
  have hexp_c : Real.exp (Real.sqrt (a * (b + 2 * y))) *
      Real.exp (-Real.sqrt (a * (b + 2 * y))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [inverseGaussianPDFReal_of_pos hμ hby hx, mixtPosPDFReal_of_pos ha hb hp hy,
    gigPDFReal_of_pos p ha hb hx, gammaPDFReal_of_nonneg hy.le, gigNormConst_def,
    mixtPosConst_def, Real.div_rpow hb.le ha.le, sqrt_div_two_pi_cube hby hx, hexp_ig,
    sub_eq_add_neg, Real.exp_add, Real.exp_add, show p - 1 / 2 = p + 1 / 2 - 1 by ring]
  generalize Real.Gamma (p + 1 / 2) = G, Real.besselK p (Real.sqrt (a * b)) = K
  field_simp [(Real.sqrt_pos.mpr hby).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.rpow_pos_of_pos ha (p / 2)).ne', (Real.rpow_pos_of_pos hb (p / 2)).ne']
  rw [Real.sq_sqrt zero_le_two, mul_comm (b + 2 * y) a]
  calc
    2 * Real.exp (Real.sqrt (a * (b + 2 * y))) * Real.exp (-Real.sqrt (a * (b + 2 * y))) /
        (G * K)
      = 2 * (Real.exp (Real.sqrt (a * (b + 2 * y))) * Real.exp (-Real.sqrt (a * (b + 2 * y)))) /
          (G * K) := by ring
    _ = 2 / (G * K) := by rw [hexp_c, mul_one]
    _ = 2 * (x ^ (p - 1) * (x⁻¹) ^ (p + 1 / 2) * x ^ (3 / 2 : ℝ)) / (G * K) := by
        rw [hxpow, mul_one]
    _ = 2 * x ^ (3 / 2 : ℝ) * x ^ (p - 1) * (1 / x) ^ ((2 * p + 1) / 2) / (G * K) := by
        rw [one_div x, show (2 * p + 1) / 2 = p + 1 / 2 by ring]; ring

private lemma invGauss_mul_mixtNegPDF_eq_of_ne_zero {p a b x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) (hy0 : y ≠ 0) :
    inverseGaussianPDF (Real.sqrt (b / (a + 2 * y))) b x * mixtNegPDF p a b y =
      gigPDF p a b x * gammaPDF (-(p + 1 / 2)) x y := by
  rw [inverseGaussianPDF_eq_ofReal, mixtNegPDF_eq_ofReal, gigPDF_eq_ofReal,
    ← ENNReal.ofReal_mul (inverseGaussianPDFReal_nonneg _ _ _)]
  rcases le_or_gt x 0 with hx | hx
  · rw [inverseGaussianPDFReal_of_nonpos hx, zero_mul, ENNReal.ofReal_zero,
      gigPDFReal_of_nonpos p a b hx, ENNReal.ofReal_zero, zero_mul]
  · rcases lt_or_gt_of_ne hy0 with hy | hy
    · rw [mixtNegPDFReal_of_nonpos p a b hy.le, mul_zero, ENNReal.ofReal_zero,
        gammaPDF_of_neg hy, mul_zero]
    · rw [invGauss_mul_mixtNegPDFReal_eq_gig_mul_gamma ha hb hp hx hy,
        ENNReal.ofReal_mul (gigPDFReal_nonneg p a b x)]; rfl

private lemma invGauss_mul_mixtPosPDF_eq_of_ne_zero {p a b x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) (hy0 : y ≠ 0) :
    inverseGaussianPDF (Real.sqrt ((b + 2 * y) / a)) (b + 2 * y) x * mixtPosPDF p a b y =
      gigPDF p a b x * gammaPDF (p + 1 / 2) x⁻¹ y := by
  rw [inverseGaussianPDF_eq_ofReal, mixtPosPDF_eq_ofReal, gigPDF_eq_ofReal,
    ← ENNReal.ofReal_mul (inverseGaussianPDFReal_nonneg _ _ _)]
  rcases le_or_gt x 0 with hx | hx
  · rw [inverseGaussianPDFReal_of_nonpos hx, zero_mul, ENNReal.ofReal_zero,
      gigPDFReal_of_nonpos p a b hx, ENNReal.ofReal_zero, zero_mul]
  · rcases lt_or_gt_of_ne hy0 with hy | hy
    · rw [mixtPosPDFReal_of_nonpos p a b hy.le, mul_zero, ENNReal.ofReal_zero,
        gammaPDF_of_neg hy, mul_zero]
    · rw [invGauss_mul_mixtPosPDFReal_eq_gig_mul_gamma ha hb hp hx hy,
        ENNReal.ofReal_mul (gigPDFReal_nonneg p a b x)]; rfl

private lemma lintegral_invGauss_mul_mixtNeg_rhs {p a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) :
    ∫⁻ y, inverseGaussianPDF (Real.sqrt (b / (a + 2 * y))) b x * mixtNegPDF p a b y =
      gigPDF p a b x := by
  rcases le_or_gt x 0 with hx | hx
  · simp_rw [inverseGaussianPDF_of_nonpos hx, zero_mul, lintegral_zero, gigPDF_of_nonpos p a b hx]
  · have hae : (fun y ↦ inverseGaussianPDF (Real.sqrt (b / (a + 2 * y))) b x *
        mixtNegPDF p a b y) =ᵐ[volume] fun y ↦ gigPDF p a b x * gammaPDF (-(p + 1 / 2)) x y := by
      filter_upwards [(volume : Measure ℝ).ae_ne 0] with y hy
      exact invGauss_mul_mixtNegPDF_eq_of_ne_zero ha hb hp hy
    rw [lintegral_congr_ae hae, lintegral_const_mul _ (TauCeti.Probability.measurable_gammaPDF _ _),
      lintegral_gammaPDF_eq_one (by linarith) hx, mul_one]

private lemma lintegral_invGauss_mul_mixtPos_rhs {p a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) :
    ∫⁻ y, inverseGaussianPDF (Real.sqrt ((b + 2 * y) / a)) (b + 2 * y) x * mixtPosPDF p a b y =
      gigPDF p a b x := by
  rcases le_or_gt x 0 with hx | hx
  · simp_rw [inverseGaussianPDF_of_nonpos hx, zero_mul, lintegral_zero, gigPDF_of_nonpos p a b hx]
  · have hae : (fun y ↦ inverseGaussianPDF (Real.sqrt ((b + 2 * y) / a)) (b + 2 * y) x *
        mixtPosPDF p a b y) =ᵐ[volume] fun y ↦ gigPDF p a b x * gammaPDF (p + 1 / 2) x⁻¹ y := by
      filter_upwards [(volume : Measure ℝ).ae_ne 0] with y hy
      exact invGauss_mul_mixtPosPDF_eq_of_ne_zero ha hb hp hy
    rw [lintegral_congr_ae hae, lintegral_const_mul _ (TauCeti.Probability.measurable_gammaPDF _ _),
      lintegral_gammaPDF_eq_one (by linarith) (inv_pos.mpr hx), mul_one]

@[simp]
theorem lintegral_mixtNegPDF_eq_one {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) :
    ∫⁻ y, mixtNegPDF p a b y = 1 := by
  have hm : Measurable fun q : ℝ × ℝ ↦
      inverseGaussianPDF (Real.sqrt (b / (a + 2 * q.2))) b q.1 * mixtNegPDF p a b q.2 :=
    (measurable_uncurry_inverseGaussianPDF.comp
      (((by fun_prop : Measurable fun q : ℝ × ℝ ↦ Real.sqrt (b / (a + 2 * q.2))).prodMk
        measurable_const).prodMk measurable_fst)).mul
      ((measurable_mixtNegPDF p a b).comp measurable_snd)
  have h1 := lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun q : ℝ × ℝ ↦
      inverseGaussianPDF (Real.sqrt (b / (a + 2 * q.2))) b q.1 * mixtNegPDF p a b q.2)
    hm.aemeasurable
  have h2 := lintegral_prod_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun q : ℝ × ℝ ↦
      inverseGaussianPDF (Real.sqrt (b / (a + 2 * q.2))) b q.1 * mixtNegPDF p a b q.2)
    hm.aemeasurable
  have hton := h1.symm.trans h2
  have hleft : ∀ y : ℝ, (∫⁻ x, inverseGaussianPDF (Real.sqrt (b / (a + 2 * y))) b x *
      mixtNegPDF p a b y) = mixtNegPDF p a b y := fun y ↦ by
    rw [lintegral_mul_const _ (measurable_inverseGaussianPDF _ _)]
    rcases le_or_gt y 0 with hy | hy
    · rw [mixtNegPDF_eq_ofReal, mixtNegPDFReal_of_nonpos p a b hy, ENNReal.ofReal_zero, mul_zero]
    · rw [lintegral_inverseGaussianPDF (Real.sqrt_pos.mpr (div_pos hb (by linarith))) hb, one_mul]
  simp_rw [hleft, lintegral_invGauss_mul_mixtNeg_rhs ha hb hp] at hton
  rw [← hton, lintegral_gigPDF_eq_one p ha hb]

@[simp]
theorem lintegral_mixtPosPDF_eq_one {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) :
    ∫⁻ y, mixtPosPDF p a b y = 1 := by
  have hm : Measurable fun q : ℝ × ℝ ↦
      inverseGaussianPDF (Real.sqrt ((b + 2 * q.2) / a)) (b + 2 * q.2) q.1 *
        mixtPosPDF p a b q.2 :=
    (measurable_uncurry_inverseGaussianPDF.comp
      (((by fun_prop : Measurable fun q : ℝ × ℝ ↦ Real.sqrt ((b + 2 * q.2) / a)).prodMk
        (by fun_prop)).prodMk measurable_fst)).mul
      ((measurable_mixtPosPDF p a b).comp measurable_snd)
  have h1 := lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun q : ℝ × ℝ ↦
      inverseGaussianPDF (Real.sqrt ((b + 2 * q.2) / a)) (b + 2 * q.2) q.1 *
        mixtPosPDF p a b q.2) hm.aemeasurable
  have h2 := lintegral_prod_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun q : ℝ × ℝ ↦
      inverseGaussianPDF (Real.sqrt ((b + 2 * q.2) / a)) (b + 2 * q.2) q.1 *
        mixtPosPDF p a b q.2) hm.aemeasurable
  have hton := h1.symm.trans h2
  have hleft : ∀ y : ℝ, (∫⁻ x, inverseGaussianPDF (Real.sqrt ((b + 2 * y) / a)) (b + 2 * y) x *
      mixtPosPDF p a b y) = mixtPosPDF p a b y := fun y ↦ by
    rw [lintegral_mul_const _ (measurable_inverseGaussianPDF _ _)]
    rcases le_or_gt y 0 with hy | hy
    · rw [mixtPosPDF_eq_ofReal, mixtPosPDFReal_of_nonpos p a b hy, ENNReal.ofReal_zero, mul_zero]
    · have hby : 0 < b + 2 * y := by linarith
      rw [lintegral_inverseGaussianPDF (Real.sqrt_pos.mpr (div_pos hby ha)) hby, one_mul]
  simp_rw [hleft, lintegral_invGauss_mul_mixtPos_rhs ha hb hp] at hton
  rw [← hton, lintegral_gigPDF_eq_one p ha hb]

/-- Integrability of `mixtNegPDFReal p a b` for `0 < a`, `0 < b`, and `p < -1 / 2`. -/
theorem integrable_mixtNegPDFReal {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) :
    Integrable (mixtNegPDFReal p a b) := by
  refine ⟨(measurable_mixtNegPDFReal p a b).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (mixtNegPDFReal_nonneg p a b))]
  simpa only [← mixtNegPDF_eq_ofReal, lintegral_mixtNegPDF_eq_one ha hb hp] using ENNReal.one_lt_top

/-- Total integral of `mixtNegPDFReal p a b` equals `1`. -/
theorem integral_mixtNegPDFReal_eq_one {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) :
    ∫ y, mixtNegPDFReal p a b y = 1 := by
  have h := lintegral_mixtNegPDF_eq_one ha hb hp
  simp_rw [mixtNegPDF_eq_ofReal] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_mixtNegPDFReal ha hb hp)
    (ae_of_all _ (mixtNegPDFReal_nonneg p a b)), ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (mixtNegPDFReal_nonneg p a b))
    zero_le_one).mp h

/-- `mixtNegMeasure p a b` is a probability measure for `0 < a`, `0 < b`, and `p < -1 / 2`. -/
theorem isProbabilityMeasure_mixtNegMeasure {p a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : p < -1 / 2) : IsProbabilityMeasure (mixtNegMeasure p a b) :=
  ⟨by rw [mixtNegMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_mixtNegPDF_eq_one ha hb hp]⟩

/-- Integrability of `mixtPosPDFReal p a b` for `0 < a`, `0 < b`, and `-1 / 2 < p`. -/
theorem integrable_mixtPosPDFReal {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) :
    Integrable (mixtPosPDFReal p a b) := by
  refine ⟨(measurable_mixtPosPDFReal p a b).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (mixtPosPDFReal_nonneg p a b))]
  simpa only [← mixtPosPDF_eq_ofReal, lintegral_mixtPosPDF_eq_one ha hb hp] using ENNReal.one_lt_top

/-- Total integral of `mixtPosPDFReal p a b` equals `1`. -/
theorem integral_mixtPosPDFReal_eq_one {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) :
    ∫ y, mixtPosPDFReal p a b y = 1 := by
  have h := lintegral_mixtPosPDF_eq_one ha hb hp
  simp_rw [mixtPosPDF_eq_ofReal] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_mixtPosPDFReal ha hb hp)
    (ae_of_all _ (mixtPosPDFReal_nonneg p a b)), ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (mixtPosPDFReal_nonneg p a b))
    zero_le_one).mp h

/-- `mixtPosMeasure p a b` is a probability measure for `0 < a`, `0 < b`, and `-1 / 2 < p`. -/
theorem isProbabilityMeasure_mixtPosMeasure {p a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : -1 / 2 < p) : IsProbabilityMeasure (mixtPosMeasure p a b) :=
  ⟨by rw [mixtPosMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_mixtPosPDF_eq_one ha hb hp]⟩

/-- `mixtNegMeasure p a b` is a finite measure for all parameters. -/
instance (p a b : ℝ) : IsFiniteMeasure (mixtNegMeasure p a b) := by
  by_cases h : 0 < a ∧ 0 < b ∧ p < -1 / 2
  · have _ := isProbabilityMeasure_mixtNegMeasure h.1 h.2.1 h.2.2; infer_instance
  · have h0 : mixtNegPDF p a b = 0 := funext fun y ↦ by
      rw [mixtNegPDF_eq_ofReal, mixtNegPDFReal_def,
        ite_eq_right fun hy ↦ h ⟨hy.1, hy.2.1, hy.2.2.1⟩, ENNReal.ofReal_zero]; rfl
    rw [mixtNegMeasure_eq_withDensity, h0, withDensity_zero]; infer_instance

/-- `mixtPosMeasure p a b` is a finite measure for all parameters. -/
instance (p a b : ℝ) : IsFiniteMeasure (mixtPosMeasure p a b) := by
  by_cases h : 0 < a ∧ 0 < b ∧ -1 / 2 < p
  · have _ := isProbabilityMeasure_mixtPosMeasure h.1 h.2.1 h.2.2; infer_instance
  · have h0 : mixtPosPDF p a b = 0 := funext fun y ↦ by
      rw [mixtPosPDF_eq_ofReal, mixtPosPDFReal_def,
        ite_eq_right fun hy ↦ h ⟨hy.1, hy.2.1, hy.2.2.1⟩, ENNReal.ofReal_zero]; rfl
    rw [mixtPosMeasure_eq_withDensity, h0, withDensity_zero]; infer_instance

/-- Continuous inverse Gaussian mixture representation of `gigPDFReal` for `p < -1 / 2` over
`ℝ`. -/
theorem gigPDFReal_eq_integral_invGauss_neg_univ {p a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) (hx : 0 < x) :
    gigPDFReal p a b x = ∫ y,
      inverseGaussianPDFReal (Real.sqrt (b / (a + 2 * y))) b x * mixtNegPDFReal p a b y := by
  have hae : (fun y ↦ inverseGaussianPDFReal (Real.sqrt (b / (a + 2 * y))) b x *
      mixtNegPDFReal p a b y) =ᵐ[volume]
      fun y ↦ gigPDFReal p a b x * gammaPDFReal (-(p + 1 / 2)) x y := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with y hy0
    rcases lt_or_gt_of_ne hy0 with hy | hy
    · rw [mixtNegPDFReal_of_nonpos p a b hy.le, mul_zero,
        gammaPDFReal_of_neg_param (by linarith) hx hy, mul_zero]
    · exact invGauss_mul_mixtNegPDFReal_eq_gig_mul_gamma ha hb hp hx hy
  rw [integral_congr_ae hae, integral_const_mul,
    integral_gammaPDFReal_eq_one (by linarith) hx, mul_one]

/-- Continuous inverse Gaussian mixture representation of `gigPDFReal` for `p < -1 / 2` over
`(0, ∞)`. -/
theorem gigPDFReal_eq_integral_invGauss_neg {p a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) (hx : 0 < x) :
    gigPDFReal p a b x = ∫ y in Set.Ioi 0,
      inverseGaussianPDFReal (Real.sqrt (b / (a + 2 * y))) b x * mixtNegPDFReal p a b y := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
    rw [mixtNegPDFReal_of_nonpos p a b (not_lt.mp hy), mul_zero]]
  exact gigPDFReal_eq_integral_invGauss_neg_univ ha hb hp hx

/-- Continuous inverse Gaussian mixture representation of `gigPDFReal` for `-1 / 2 < p` over
`ℝ`. -/
theorem gigPDFReal_eq_integral_invGauss_pos_univ {p a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) (hx : 0 < x) :
    gigPDFReal p a b x = ∫ y,
      inverseGaussianPDFReal (Real.sqrt ((b + 2 * y) / a)) (b + 2 * y) x *
        mixtPosPDFReal p a b y := by
  have hae : (fun y ↦ inverseGaussianPDFReal (Real.sqrt ((b + 2 * y) / a)) (b + 2 * y) x *
      mixtPosPDFReal p a b y) =ᵐ[volume]
      fun y ↦ gigPDFReal p a b x * gammaPDFReal (p + 1 / 2) x⁻¹ y := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with y hy0
    rcases lt_or_gt_of_ne hy0 with hy | hy
    · rw [mixtPosPDFReal_of_nonpos p a b hy.le, mul_zero,
        gammaPDFReal_of_neg_param (by linarith) (inv_pos.mpr hx) hy, mul_zero]
    · exact invGauss_mul_mixtPosPDFReal_eq_gig_mul_gamma ha hb hp hx hy
  rw [integral_congr_ae hae, integral_const_mul,
    integral_gammaPDFReal_eq_one (by linarith) (inv_pos.mpr hx), mul_one]

/-- Continuous inverse Gaussian mixture representation of `gigPDFReal` for `-1 / 2 < p` over
`(0, ∞)`. -/
theorem gigPDFReal_eq_integral_invGauss_pos {p a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) (hx : 0 < x) :
    gigPDFReal p a b x = ∫ y in Set.Ioi 0,
      inverseGaussianPDFReal (Real.sqrt ((b + 2 * y) / a)) (b + 2 * y) x *
        mixtPosPDFReal p a b y := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
    rw [mixtPosPDFReal_of_nonpos p a b (not_lt.mp hy), mul_zero]]
  exact gigPDFReal_eq_integral_invGauss_pos_univ ha hb hp hx

/-! ### Conditional kernels, joint reversal, and disintegration -/

private lemma measurable_uncurry_mixtNegX (a b : ℝ) :
    Measurable (Function.uncurry fun y x : ℝ ↦
      inverseGaussianPDF (Real.sqrt (b / (a + 2 * y))) b x) :=
  measurable_uncurry_inverseGaussianPDF.comp
    (((by fun_prop : Measurable fun q : ℝ × ℝ ↦ Real.sqrt (b / (a + 2 * q.1))).prodMk
      measurable_const).prodMk measurable_snd)

private lemma measurable_uncurry_mixtNegY (p : ℝ) :
    Measurable (Function.uncurry fun x y : ℝ ↦ gammaPDF (-(p + 1 / 2)) x y) :=
  measurable_uncurry_gammaPDF.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

private lemma measurable_uncurry_mixtPosX (a b : ℝ) :
    Measurable (Function.uncurry fun y x : ℝ ↦
      inverseGaussianPDF (Real.sqrt ((b + 2 * y) / a)) (b + 2 * y) x) :=
  measurable_uncurry_inverseGaussianPDF.comp
    (((by fun_prop : Measurable fun q : ℝ × ℝ ↦ Real.sqrt ((b + 2 * q.1) / a)).prodMk
      (by fun_prop)).prodMk measurable_snd)

private lemma measurable_uncurry_mixtPosY (p : ℝ) :
    Measurable (Function.uncurry fun x y : ℝ ↦ gammaPDF (p + 1 / 2) x⁻¹ y) :=
  measurable_uncurry_gammaPDF.comp
    ((measurable_const.prodMk (measurable_inv.comp measurable_fst)).prodMk measurable_snd)

/-- Inverse Gaussian transition kernel `Y ⇝ X` for `p < -1 / 2`. -/
def mixtNegCondXKernel (_p a b : ℝ) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ volume)
    (fun y x ↦ inverseGaussianPDF (Real.sqrt (b / (a + 2 * y))) b x)

@[simp]
theorem mixtNegCondXKernel_apply (p a b y : ℝ) :
    mixtNegCondXKernel p a b y = inverseGaussianMeasure (Real.sqrt (b / (a + 2 * y))) b := by
  rw [mixtNegCondXKernel, Kernel.withDensity_apply _ (measurable_uncurry_mixtNegX a b),
    Kernel.const_apply, inverseGaussianMeasure_eq_withDensity]

/-- Gamma transition kernel `X ⇝ Y` for `p < -1 / 2`. -/
def mixtNegCondYKernel (p : ℝ) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ volume) (fun x y ↦ gammaPDF (-(p + 1 / 2)) x y)

@[simp]
theorem mixtNegCondYKernel_apply (p x : ℝ) :
    mixtNegCondYKernel p x = gammaMeasure (-(p + 1 / 2)) x := by
  rw [mixtNegCondYKernel, Kernel.withDensity_apply _ (measurable_uncurry_mixtNegY p),
    Kernel.const_apply, gammaMeasure_eq_withDensity_ofReal]
  rfl

/-- Inverse Gaussian transition kernel `Y ⇝ X` for `-1 / 2 < p`. -/
def mixtPosCondXKernel (_p a b : ℝ) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ volume)
    (fun y x ↦ inverseGaussianPDF (Real.sqrt ((b + 2 * y) / a)) (b + 2 * y) x)

@[simp]
theorem mixtPosCondXKernel_apply (p a b y : ℝ) :
    mixtPosCondXKernel p a b y =
      inverseGaussianMeasure (Real.sqrt ((b + 2 * y) / a)) (b + 2 * y) := by
  rw [mixtPosCondXKernel, Kernel.withDensity_apply _ (measurable_uncurry_mixtPosX a b),
    Kernel.const_apply, inverseGaussianMeasure_eq_withDensity]

/-- Gamma transition kernel `X ⇝ Y` for `-1 / 2 < p`. -/
def mixtPosCondYKernel (p : ℝ) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ volume) (fun x y ↦ gammaPDF (p + 1 / 2) x⁻¹ y)

@[simp]
theorem mixtPosCondYKernel_apply (p x : ℝ) :
    mixtPosCondYKernel p x = gammaMeasure (p + 1 / 2) x⁻¹ := by
  rw [mixtPosCondYKernel, Kernel.withDensity_apply _ (measurable_uncurry_mixtPosY p),
    Kernel.const_apply, gammaMeasure_eq_withDensity_ofReal]
  rfl

private lemma inverseGaussianMeasure_univ_le_one (μ lam : ℝ) :
    inverseGaussianMeasure μ lam univ ≤ 1 := by
  by_cases h : 0 < μ ∧ 0 < lam
  · have := isProbabilityMeasure_inverseGaussianMeasure h.1 h.2; simp
  · simp [inverseGaussianMeasure_of_not_pos h]

/-- `mixtNegCondXKernel p a b` is a finite kernel for all parameters. -/
instance (p a b : ℝ) : IsFiniteKernel (mixtNegCondXKernel p a b) :=
  ⟨⟨1, ENNReal.one_lt_top, fun y ↦ by
    rw [mixtNegCondXKernel_apply]; exact inverseGaussianMeasure_univ_le_one _ _⟩⟩

/-- `mixtPosCondXKernel p a b` is a finite kernel for all parameters. -/
instance (p a b : ℝ) : IsFiniteKernel (mixtPosCondXKernel p a b) :=
  ⟨⟨1, ENNReal.one_lt_top, fun y ↦ by
    rw [mixtPosCondXKernel_apply]; exact inverseGaussianMeasure_univ_le_one _ _⟩⟩

private lemma gammaPDF_ne_top (a r x : ℝ) : gammaPDF a r x ≠ ⊤ := by
  rw [gammaPDF_eq]; exact ENNReal.ofReal_ne_top

/-- `mixtNegCondYKernel p` is an s-finite kernel for all `p : ℝ`. -/
instance (p : ℝ) : IsSFiniteKernel (mixtNegCondYKernel p) :=
  Kernel.IsSFiniteKernel.withDensity _ (fun _ _ ↦ gammaPDF_ne_top _ _ _)

/-- `mixtPosCondYKernel p` is an s-finite kernel for all `p : ℝ`. -/
instance (p : ℝ) : IsSFiniteKernel (mixtPosCondYKernel p) :=
  Kernel.IsSFiniteKernel.withDensity _ (fun _ _ ↦ gammaPDF_ne_top _ _ _)

/-- `mixtNegCondXKernel p a b` restricted to `(0, ∞)` is a Markov kernel. -/
theorem isMarkovKernel_mixtNegCondXKernel_Ioi {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsMarkovKernel ((mixtNegCondXKernel p a b).comap
      (Subtype.val : Ioi (0 : ℝ) → ℝ) measurable_subtype_coe) :=
  ⟨fun y ↦ by
    have hy : 0 < (y : ℝ) := y.2
    rw [Kernel.comap_apply, mixtNegCondXKernel_apply]
    exact isProbabilityMeasure_inverseGaussianMeasure
      (Real.sqrt_pos.mpr (div_pos hb (by linarith))) hb⟩

/-- `mixtNegCondYKernel p` restricted to `(0, ∞)` is a Markov kernel for `p < -1 / 2`. -/
theorem isMarkovKernel_mixtNegCondYKernel_Ioi {p : ℝ} (hp : p < -1 / 2) :
    IsMarkovKernel ((mixtNegCondYKernel p).comap
      (Subtype.val : Ioi (0 : ℝ) → ℝ) measurable_subtype_coe) :=
  ⟨fun x ↦ by
    rw [Kernel.comap_apply, mixtNegCondYKernel_apply]
    exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by linarith) x.2⟩

/-- `mixtPosCondXKernel p a b` restricted to `(0, ∞)` is a Markov kernel. -/
theorem isMarkovKernel_mixtPosCondXKernel_Ioi {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsMarkovKernel ((mixtPosCondXKernel p a b).comap
      (Subtype.val : Ioi (0 : ℝ) → ℝ) measurable_subtype_coe) :=
  ⟨fun y ↦ by
    have hy : 0 < (y : ℝ) := y.2
    rw [Kernel.comap_apply, mixtPosCondXKernel_apply]
    exact isProbabilityMeasure_inverseGaussianMeasure
      (Real.sqrt_pos.mpr (div_pos (by linarith) ha)) (by linarith)⟩

/-- `mixtPosCondYKernel p` restricted to `(0, ∞)` is a Markov kernel for `-1 / 2 < p`. -/
theorem isMarkovKernel_mixtPosCondYKernel_Ioi {p : ℝ} (hp : -1 / 2 < p) :
    IsMarkovKernel ((mixtPosCondYKernel p).comap
      (Subtype.val : Ioi (0 : ℝ) → ℝ) measurable_subtype_coe) :=
  ⟨fun x ↦ by
    rw [Kernel.comap_apply, mixtPosCondYKernel_apply]
    exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by linarith) (inv_pos.mpr x.2)⟩

private lemma map_swap_withDensity_compProd_withDensity
    {f f' : ℝ → ℝ≥0∞} {g g' : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable f) (hf' : Measurable f')
    (hg : Measurable (Function.uncurry g)) (hg' : Measurable (Function.uncurry g'))
    (hg_top : ∀ y x, g y x ≠ ⊤) (hg'_top : ∀ x y, g' x y ≠ ⊤)
    (hae : (fun q : ℝ × ℝ ↦ f q.2 * g q.2 q.1) =ᵐ[volume.prod volume]
      fun q : ℝ × ℝ ↦ f' q.1 * g' q.1 q.2) :
    ((volume.withDensity f) ⊗ₘ (Kernel.withDensity (Kernel.const ℝ volume) g)).map Prod.swap =
      (volume.withDensity f') ⊗ₘ (Kernel.withDensity (Kernel.const ℝ volume) g') := by
  have _ := Kernel.IsSFiniteKernel.withDensity (Kernel.const ℝ volume) hg_top
  have _ := Kernel.IsSFiniteKernel.withDensity (Kernel.const ℝ volume) hg'_top
  rw [Measure.withDensity_compProd_withDensity hf hg,
    Measure.withDensity_compProd_withDensity hf' hg',
    Measure.compProd_const]
  change ((volume.prod volume).withDensity fun ac ↦ f ac.1 * g ac.1 ac.2).map
      (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) = _
  rw [MeasurableEquiv.map_withDensity,
    show (volume.prod volume).map (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) =
      volume.prod volume from Measure.prod_swap]
  exact withDensity_congr_ae hae

private lemma ae_snd_ne_zero_prod : ∀ᵐ q : ℝ × ℝ ∂volume.prod volume, q.2 ≠ 0 := by
  rw [ae_iff]
  have hs : {q : ℝ × ℝ | ¬ q.2 ≠ 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext q; simp
  rw [hs, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma condKernel_ae_eq_of_eq_compProd_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ]
    {κ : Kernel ℝ ℝ} [IsSFiniteKernel κ] (κ₀ : Measure ℝ) [IsProbabilityMeasure κ₀]
    (hprob : ∀ x ∈ Ioi (0 : ℝ), IsProbabilityMeasure (κ x))
    (hρ : ρ = μ ⊗ₘ κ) : ρ.condKernel =ᵐ[μ] κ := by
  let κ_mk : Kernel ℝ ℝ := Kernel.piecewise (measurableSet_Ioi (a := (0 : ℝ))) κ
    (Kernel.const ℝ κ₀)
  have _ : IsMarkovKernel κ_mk := ⟨fun x ↦ by
    rw [Kernel.piecewise_apply]; split_ifs with hx
    · exact hprob x hx
    · rw [Kernel.const_apply]; infer_instance⟩
  have hae : κ_mk =ᵐ[μ] κ := by
    filter_upwards [hpos] with x hx; rw [Kernel.piecewise_apply, ite_eq_left (mem_Ioi.mpr hx)]
  have h1 : ρ = μ ⊗ₘ κ_mk := hρ.trans (Measure.compProd_congr hae.symm)
  have hfst : ρ.fst = μ := by rw [h1, Measure.fst_compProd]
  have huniq := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ_mk (by rwa [hfst])
  rw [hfst] at huniq
  filter_upwards [huniq, hae] with x hx1 hx2; exact hx1.symm.trans hx2

/-- Joint reversal identity for `p < -1 / 2`. -/
theorem mixtNeg_compProd_swap_eq {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) :
    ((mixtNegMeasure p a b) ⊗ₘ (mixtNegCondXKernel p a b)).map Prod.swap =
      (gigMeasure p a b) ⊗ₘ (mixtNegCondYKernel p) := by
  rw [mixtNegMeasure_eq_withDensity, gigMeasure_eq_withDensity]
  refine map_swap_withDensity_compProd_withDensity (measurable_mixtNegPDF p a b)
    (measurable_gigPDF p a b) (measurable_uncurry_mixtNegX a b) (measurable_uncurry_mixtNegY p)
    (fun _ _ ↦ by rw [inverseGaussianPDF_eq_ofReal]; exact ENNReal.ofReal_ne_top)
    (fun _ _ ↦ gammaPDF_ne_top _ _ _) ?_
  filter_upwards [ae_snd_ne_zero_prod] with q hq
  rw [mul_comm, invGauss_mul_mixtNegPDF_eq_of_ne_zero ha hb hp hq]

/-- Conditional kernel disintegration for `p < -1 / 2`. -/
theorem condKernel_mixtNeg_ae_eq {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) :
    ((mixtNegMeasure p a b ⊗ₘ mixtNegCondXKernel p a b).map Prod.swap).condKernel =ᵐ[
        gigMeasure p a b]
      mixtNegCondYKernel p := by
  have _ := isProbabilityMeasure_mixtNegMeasure ha hb hp
  have _ := isProbabilityMeasure_gigMeasure p ha hb
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by linarith : 0 < -(p + 1 / 2))
    one_pos
  exact condKernel_ae_eq_of_eq_compProd_Ioi (ae_pos_gigMeasure p a b)
    (gammaMeasure (-(p + 1 / 2)) 1)
    (fun x hx ↦ by
      rw [mixtNegCondYKernel_apply]
      exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by linarith) hx)
    (mixtNeg_compProd_swap_eq ha hb hp)

/-- Joint reversal identity for `-1 / 2 < p`. -/
theorem mixtPos_compProd_swap_eq {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) :
    ((mixtPosMeasure p a b) ⊗ₘ (mixtPosCondXKernel p a b)).map Prod.swap =
      (gigMeasure p a b) ⊗ₘ (mixtPosCondYKernel p) := by
  rw [mixtPosMeasure_eq_withDensity, gigMeasure_eq_withDensity]
  refine map_swap_withDensity_compProd_withDensity (measurable_mixtPosPDF p a b)
    (measurable_gigPDF p a b) (measurable_uncurry_mixtPosX a b) (measurable_uncurry_mixtPosY p)
    (fun _ _ ↦ by rw [inverseGaussianPDF_eq_ofReal]; exact ENNReal.ofReal_ne_top)
    (fun _ _ ↦ gammaPDF_ne_top _ _ _) ?_
  filter_upwards [ae_snd_ne_zero_prod] with q hq
  rw [mul_comm, invGauss_mul_mixtPosPDF_eq_of_ne_zero ha hb hp hq]

/-- Conditional kernel disintegration for `-1 / 2 < p`. -/
theorem condKernel_mixtPos_ae_eq {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) :
    ((mixtPosMeasure p a b ⊗ₘ mixtPosCondXKernel p a b).map Prod.swap).condKernel =ᵐ[
        gigMeasure p a b]
      mixtPosCondYKernel p := by
  have _ := isProbabilityMeasure_mixtPosMeasure ha hb hp
  have _ := isProbabilityMeasure_gigMeasure p ha hb
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by linarith : 0 < p + 1 / 2)
    one_pos
  exact condKernel_ae_eq_of_eq_compProd_Ioi (ae_pos_gigMeasure p a b)
    (gammaMeasure (p + 1 / 2) 1)
    (fun x hx ↦ by
      rw [mixtPosCondYKernel_apply]
      exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by linarith) (inv_pos.mpr hx))
    (mixtPos_compProd_swap_eq ha hb hp)

/-! ### Normal--GIG posterior example -/

/-- Sample mean `(1 / n) ∑ y_i` of the observed Normal sample `y : Fin n → ℝ`. -/
def normalGigSampleMean {n : ℕ} (y : Fin n → ℝ) : ℝ := (∑ i, y i) / n

/-- Conditional posterior mean `θ_n` of `μ` given `σ² = v`. -/
def normalGigPostMean (n : ℕ) (yBar θ₀ τ₀Sq v : ℝ) : ℝ :=
  (n / v + 1 / τ₀Sq)⁻¹ * (n / v * yBar + 1 / τ₀Sq * θ₀)

/-- Conditional posterior variance `τ_n^2` of `μ` given `σ² = v`. -/
def normalGigPostVar (n : ℕ) (τ₀Sq v : ℝ) : ℝ := (n / v + 1 / τ₀Sq)⁻¹

/-- Conditional posterior GIG shape `p_n = p₀ - n / 2` of `σ²`. -/
def normalGigPostShape (p₀ : ℝ) (n : ℕ) : ℝ := p₀ - (n : ℝ) / 2

/-- Conditional posterior GIG parameter `b_n = b₀ + ∑ (y_i - μ)^2` given `μ`. -/
def normalGigPostRateB {n : ℕ} (b₀ : ℝ) (y : Fin n → ℝ) (μ : ℝ) : ℝ :=
  b₀ + ∑ i, (y i - μ) ^ 2

/-- Positivity of the conditional posterior variance `normalGigPostVar n τ₀Sq v`. -/
theorem normalGigPostVar_pos {n : ℕ} {τ₀Sq v : ℝ} (hτ : 0 < τ₀Sq) (hv : 0 < v) :
    0 < normalGigPostVar n τ₀Sq v := by rw [normalGigPostVar]; positivity

/-- Positivity of the conditional posterior GIG parameter `normalGigPostRateB b₀ y μ`. -/
theorem normalGigPostRateB_pos {n : ℕ} {b₀ : ℝ} (hb : 0 < b₀) (y : Fin n → ℝ) (μ : ℝ) :
    0 < normalGigPostRateB b₀ y μ := by
  rw [normalGigPostRateB]
  exact add_pos_of_pos_of_nonneg hb (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Unnormalized Normal--GIG joint posterior density `(μ, v) ↦ L(y ∣ μ, v) π(μ) π(v)`. -/
def normalGigJointDensity {n : ℕ} (y : Fin n → ℝ) (θ₀ τ₀Sq p₀ a₀ b₀ μ v : ℝ) : ℝ :=
  (∏ i : Fin n, gaussianPDFReal μ v.toNNReal (y i)) *
    gaussianPDFReal θ₀ τ₀Sq.toNNReal μ * gigPDFReal p₀ a₀ b₀ v

/-- Unnormalized marginal posterior density of `σ² = v` in the Normal--GIG model. -/
def normalGigMargV {n : ℕ} (y : Fin n → ℝ) (θ₀ τ₀Sq p₀ a₀ b₀ v : ℝ) : ℝ :=
  if 0 < v then
    (2 * Real.pi) ^ (-(n : ℝ) / 2) * v ^ (-(n : ℝ) / 2) *
      Real.sqrt (normalGigPostVar n τ₀Sq v / τ₀Sq) *
      Real.exp (-((∑ i, (y i - normalGigSampleMean y) ^ 2) / (2 * v) +
        (n : ℝ) * (normalGigSampleMean y - θ₀) ^ 2 / (2 * (v + n * τ₀Sq)))) *
      gigPDFReal p₀ a₀ b₀ v
  else 0

/-- Unnormalized marginal posterior density of `μ` in the Normal--GIG model. -/
def normalGigMargMu {n : ℕ} (y : Fin n → ℝ) (θ₀ τ₀Sq p₀ a₀ b₀ μ : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) * gaussianPDFReal θ₀ τ₀Sq.toNNReal μ *
    (gigNormConst (normalGigPostShape p₀ n) a₀ (normalGigPostRateB b₀ y μ) /
      gigNormConst p₀ a₀ b₀)

/-- Strict positivity of `normalGigMargV` for `0 < v`. -/
lemma normalGigMargV_pos {n : ℕ} (y : Fin n → ℝ) {θ₀ τ₀Sq p₀ a₀ b₀ v : ℝ}
    (hτ : 0 < τ₀Sq) (ha : 0 < a₀) (hb : 0 < b₀) (hv : 0 < v) :
    0 < normalGigMargV y θ₀ τ₀Sq p₀ a₀ b₀ v := by
  rw [normalGigMargV, ite_eq_left hv]
  have hv' := normalGigPostVar_pos (n := n) hτ hv
  have hg := gigPDFReal_pos p₀ ha hb hv; positivity

/-- Strict positivity of `normalGigMargMu` for all `μ : ℝ`. -/
lemma normalGigMargMu_pos {n : ℕ} (y : Fin n → ℝ) {θ₀ τ₀Sq p₀ a₀ b₀ : ℝ}
    (hτ : 0 < τ₀Sq) (ha : 0 < a₀) (hb : 0 < b₀) (μ : ℝ) :
    0 < normalGigMargMu y θ₀ τ₀Sq p₀ a₀ b₀ μ := by
  rw [normalGigMargMu]
  have h1 := gaussianPDFReal_pos θ₀ τ₀Sq.toNNReal μ (Real.toNNReal_pos.mpr hτ).ne'
  have h2 := gigNormConst_pos (normalGigPostShape p₀ n) ha (normalGigPostRateB_pos hb y μ)
  have h3 := gigNormConst_pos p₀ ha hb; positivity

private lemma prod_gaussianPDFReal_eq {n : ℕ} (y : Fin n → ℝ) (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    (∏ i : Fin n, gaussianPDFReal μ v.toNNReal (y i)) =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * v ^ (-(n : ℝ) / 2) *
        Real.exp (-(∑ i : Fin n, (y i - μ) ^ 2) / (2 * v)) := by
  simp_rw [gaussianPDFReal_def, Real.coe_toNNReal v hv.le, neg_div]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum,
    Finset.sum_neg_distrib, ← Finset.sum_div]
  have hpref : (√(2 * Real.pi * v))⁻¹ ^ n =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * v ^ (-(n : ℝ) / 2) := by
    rw [inv_pow, ← Real.rpow_natCast (√(2 * Real.pi * v)) n, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity),
      show -(1 / 2 * (n : ℝ)) = -(n : ℝ) / 2 by ring, Real.mul_rpow (by positivity) hv.le]
  simp only [neg_div] at hpref ⊢
  rw [hpref]

private lemma sum_sq_sub_mean {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (μ : ℝ) :
    ∑ i : Fin n, (y i - μ) ^ 2 =
      ∑ i : Fin n, (y i - normalGigSampleMean y) ^ 2 +
        (n : ℝ) * (μ - normalGigSampleMean y) ^ 2 := by
  set yBar := normalGigSampleMean y
  have hsum : ∑ i : Fin n, (y i - yBar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    change ∑ i, y i - n * ((∑ i, y i) / n) = 0
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), sub_self]
  have hterm : ∀ i : Fin n, (y i - μ) ^ 2 =
      (y i - yBar) ^ 2 - 2 * (μ - yBar) * (y i - yBar) + (μ - yBar) ^ 2 := fun i ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
    mul_zero, sub_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Completing-the-square density factorization in `μ` given `v = σ² > 0`. -/
theorem normalGig_density_propto_normal {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    {θ₀ τ₀Sq p₀ a₀ b₀ μ v : ℝ} (hτ : 0 < τ₀Sq) (hv : 0 < v) :
    normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v =
      normalGigMargV y θ₀ τ₀Sq p₀ a₀ b₀ v *
        gaussianPDFReal (normalGigPostMean n (normalGigSampleMean y) θ₀ τ₀Sq v)
          (normalGigPostVar n τ₀Sq v).toNNReal μ := by
  have hvar := normalGigPostVar_pos (n := n) hτ hv
  have hpref : Real.sqrt (normalGigPostVar n τ₀Sq v / τ₀Sq) *
      (Real.sqrt (2 * Real.pi * normalGigPostVar n τ₀Sq v))⁻¹ =
      (Real.sqrt (2 * Real.pi * τ₀Sq))⁻¹ := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg hvar.le hτ.le), inv_pow,
      Real.sq_sqrt (by positivity), inv_pow, Real.sq_sqrt (by positivity)]
    field_simp [hτ.ne', hvar.ne', Real.pi_ne_zero]
  have hexp : -(∑ i : Fin n, (y i - μ) ^ 2) / (2 * v) + -((μ - θ₀) ^ 2) / (2 * τ₀Sq) =
      -((∑ i, (y i - normalGigSampleMean y) ^ 2) / (2 * v) +
        (n : ℝ) * (normalGigSampleMean y - θ₀) ^ 2 / (2 * (v + n * τ₀Sq))) +
      -((μ - normalGigPostMean n (normalGigSampleMean y) θ₀ τ₀Sq v) ^ 2) /
        (2 * normalGigPostVar n τ₀Sq v) := by
    rw [sum_sq_sub_mean hn y μ, normalGigPostMean, normalGigPostVar]
    have h1 : (n : ℝ) / v + 1 / τ₀Sq ≠ 0 := by positivity
    have h2 : v + (n : ℝ) * τ₀Sq ≠ 0 := by positivity
    field_simp [hv.ne', hτ.ne', h1, h2]; ring
  rw [normalGigJointDensity, normalGigMargV, ite_eq_left hv, prod_gaussianPDFReal_eq y μ hv]
  simp only [gaussianPDFReal_def, Real.coe_toNNReal τ₀Sq hτ.le,
    Real.coe_toNNReal (normalGigPostVar n τ₀Sq v) hvar.le]
  calc
    (2 * Real.pi) ^ (-(n : ℝ) / 2) * v ^ (-(n : ℝ) / 2) *
          Real.exp (-(∑ i, (y i - μ) ^ 2) / (2 * v)) *
        ((√(2 * Real.pi * τ₀Sq))⁻¹ * Real.exp (-((μ - θ₀) ^ 2) / (2 * τ₀Sq))) *
        gigPDFReal p₀ a₀ b₀ v
      = (2 * Real.pi) ^ (-(n : ℝ) / 2) * v ^ (-(n : ℝ) / 2) * (√(2 * Real.pi * τ₀Sq))⁻¹ *
          (Real.exp (-(∑ i, (y i - μ) ^ 2) / (2 * v)) *
            Real.exp (-((μ - θ₀) ^ 2) / (2 * τ₀Sq))) * gigPDFReal p₀ a₀ b₀ v := by ring
    _ = (2 * Real.pi) ^ (-(n : ℝ) / 2) * v ^ (-(n : ℝ) / 2) *
          (Real.sqrt (normalGigPostVar n τ₀Sq v / τ₀Sq) *
            (Real.sqrt (2 * Real.pi * normalGigPostVar n τ₀Sq v))⁻¹) *
          Real.exp (-(∑ i, (y i - μ) ^ 2) / (2 * v) + -((μ - θ₀) ^ 2) / (2 * τ₀Sq)) *
          gigPDFReal p₀ a₀ b₀ v := by rw [hpref, ← Real.exp_add]
    _ = _ := by rw [hexp, Real.exp_add]; ring

/-- Power-collecting density factorization in `v = σ²` given `μ`. -/
theorem normalGig_density_propto_gig {n : ℕ} (y : Fin n → ℝ)
    {θ₀ τ₀Sq p₀ a₀ b₀ μ v : ℝ} (ha : 0 < a₀) (hb : 0 < b₀) :
    normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v =
      normalGigMargMu y θ₀ τ₀Sq p₀ a₀ b₀ μ *
        gigPDFReal (normalGigPostShape p₀ n) a₀ (normalGigPostRateB b₀ y μ) v := by
  rcases le_or_gt v 0 with hv | hv
  · rw [normalGigJointDensity, gigPDFReal_of_nonpos p₀ a₀ b₀ hv, mul_zero,
      gigPDFReal_of_nonpos _ a₀ _ hv, mul_zero]
  · have hb' := normalGigPostRateB_pos hb y μ
    have hpow : v ^ (-(n : ℝ) / 2) * v ^ (p₀ - 1) = v ^ (normalGigPostShape p₀ n - 1) := by
      rw [← Real.rpow_add hv, normalGigPostShape]; congr 1; ring
    have hexp : -(∑ i : Fin n, (y i - μ) ^ 2) / (2 * v) + -(a₀ * v + b₀ / v) / 2 =
        -(a₀ * v + normalGigPostRateB b₀ y μ / v) / 2 := by
      rw [normalGigPostRateB]; field_simp [hv.ne']; ring
    rw [normalGigJointDensity, normalGigMargMu, prod_gaussianPDFReal_eq y μ hv,
      gigPDFReal_of_pos p₀ ha hb hv, gigPDFReal_of_pos _ ha hb' hv]
    have hZ0 := (gigNormConst_pos p₀ ha hb).ne'
    have hZ1 := (gigNormConst_pos (normalGigPostShape p₀ n) ha hb').ne'
    calc
      _ = (2 * Real.pi) ^ (-(n : ℝ) / 2) * gaussianPDFReal θ₀ τ₀Sq.toNNReal μ *
            (v ^ (-(n : ℝ) / 2) * v ^ (p₀ - 1)) *
            (Real.exp (-(∑ i, (y i - μ) ^ 2) / (2 * v)) *
              Real.exp (-(a₀ * v + b₀ / v) / 2)) / gigNormConst p₀ a₀ b₀ := by ring
      _ = _ := by rw [hpow, ← Real.exp_add, hexp]; field_simp [hZ0, hZ1]

private lemma normalGigMargV_nonneg {n : ℕ} (y : Fin n → ℝ) (θ₀ τ₀Sq p₀ a₀ b₀ v : ℝ) :
    0 ≤ normalGigMargV y θ₀ τ₀Sq p₀ a₀ b₀ v := by
  rw [normalGigMargV]; split_ifs with hv
  · have hgig := gigPDFReal_nonneg p₀ a₀ b₀ v; positivity
  · exact le_rfl

private lemma measurable_normalGigMargV {n : ℕ} (y : Fin n → ℝ) (θ₀ τ₀Sq p₀ a₀ b₀ : ℝ) :
    Measurable (normalGigMargV y θ₀ τ₀Sq p₀ a₀ b₀) := by
  unfold normalGigMargV normalGigPostVar
  exact Measurable.ite measurableSet_Ioi
    ((by fun_prop : Measurable fun v ↦ (2 * Real.pi) ^ (-(n : ℝ) / 2) * v ^ (-(n : ℝ) / 2) *
      Real.sqrt ((n / v + 1 / τ₀Sq)⁻¹ / τ₀Sq) *
      Real.exp (-((∑ i, (y i - normalGigSampleMean y) ^ 2) / (2 * v) +
        (n : ℝ) * (normalGigSampleMean y - θ₀) ^ 2 / (2 * (v + n * τ₀Sq))))).mul
      (measurable_gigPDFReal p₀ a₀ b₀)) measurable_const

private lemma integrable_normalGigMargV {n : ℕ} (y : Fin n → ℝ) {θ₀ τ₀Sq p₀ a₀ b₀ : ℝ}
    (hτ : 0 < τ₀Sq) : Integrable (normalGigMargV y θ₀ τ₀Sq p₀ a₀ b₀) := by
  have hrpow : Integrable (fun v : ℝ ↦ (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      (gigPDFReal p₀ a₀ b₀ v * v ^ (-(n : ℝ) / 2))) :=
    ((integrable_gigMeasure_iff p₀ a₀ b₀).mp
      (integrable_rpow_gigMeasure p₀ a₀ b₀ (-(n : ℝ) / 2))).const_mul _
  refine hrpow.mono' (measurable_normalGigMargV y θ₀ τ₀Sq p₀ a₀ b₀).aestronglyMeasurable
    (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_of_nonneg (normalGigMargV_nonneg y θ₀ τ₀Sq p₀ a₀ b₀ v), normalGigMargV]
  split_ifs with hv
  · have hvar : normalGigPostVar n τ₀Sq v ≤ τ₀Sq := by
      rw [normalGigPostVar]
      exact inv_le_of_inv_le₀ hτ (by rw [one_div]; linarith [div_nonneg (Nat.cast_nonneg n) hv.le])
    have hsqrt : Real.sqrt (normalGigPostVar n τ₀Sq v / τ₀Sq) ≤ 1 :=
      Real.sqrt_le_one.mpr ((div_le_one hτ).mpr hvar)
    have hexp : Real.exp (-((∑ i, (y i - normalGigSampleMean y) ^ 2) / (2 * v) +
        (n : ℝ) * (normalGigSampleMean y - θ₀) ^ 2 / (2 * (v + n * τ₀Sq)))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hss : 0 ≤ ∑ i : Fin n, (y i - normalGigSampleMean y) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hpos : 0 ≤ (n : ℝ) * (normalGigSampleMean y - θ₀) ^ 2 / (2 * (v + n * τ₀Sq)) :=
        by positivity
      linarith [div_nonneg hss (by linarith : 0 ≤ 2 * v)]
    have hgig := gigPDFReal_nonneg p₀ a₀ b₀ v
    have hbase : 0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * v ^ (-(n : ℝ) / 2) := by positivity
    calc
      _ ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * v ^ (-(n : ℝ) / 2) * 1 * 1 *
            gigPDFReal p₀ a₀ b₀ v := by gcongr
      _ = _ := by ring
  · rw [gigPDFReal_of_nonpos p₀ a₀ b₀ (not_lt.mp hv), zero_mul, mul_zero]

/-- Normalizing constant and normalized posterior measure for the Normal--GIG model. -/
def normalGigNormConst {n : ℕ} (y : Fin n → ℝ) (θ₀ τ₀Sq p₀ a₀ b₀ : ℝ) : ℝ :=
  ∫ v, normalGigMargV y θ₀ τ₀Sq p₀ a₀ b₀ v

/-- Strict positivity of `normalGigNormConst` when `0 < τ₀Sq`, `0 < a₀`, and `0 < b₀`. -/
theorem normalGigNormConst_pos {n : ℕ} (y : Fin n → ℝ) {θ₀ τ₀Sq p₀ a₀ b₀ : ℝ}
    (hτ : 0 < τ₀Sq) (ha : 0 < a₀) (hb : 0 < b₀) :
    0 < normalGigNormConst y θ₀ τ₀Sq p₀ a₀ b₀ := by
  rw [normalGigNormConst, integral_pos_iff_support_of_nonneg
    (normalGigMargV_nonneg y θ₀ τ₀Sq p₀ a₀ b₀) (integrable_normalGigMargV y hτ)]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi (0 : ℝ)) fun v hv ↦
    (normalGigMargV_pos y hτ ha hb hv).ne')
  simp

/-- Normalized joint posterior probability measure of `(μ, σ²)` in the Normal--GIG model. -/
def normalGigPosteriorMeasure {n : ℕ} (y : Fin n → ℝ) (θ₀ τ₀Sq p₀ a₀ b₀ : ℝ) :
    Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).withDensity fun p ↦ ENNReal.ofReal
    (normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ p.1 p.2 /
      normalGigNormConst y θ₀ τ₀Sq p₀ a₀ b₀)

private lemma lintegral_normalGig_eq_one {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    {θ₀ τ₀Sq p₀ a₀ b₀ : ℝ} (hτ : 0 < τ₀Sq) (ha : 0 < a₀) (hb : 0 < b₀) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ p.1 p.2 /
      normalGigNormConst y θ₀ τ₀Sq p₀ a₀ b₀) = 1 := by
  set Z := normalGigNormConst y θ₀ τ₀Sq p₀ a₀ b₀
  have hZ : 0 < Z := normalGigNormConst_pos y hτ ha hb
  have hm : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ p.1 p.2 / Z) := by
    refine Measurable.ennreal_ofReal (Measurable.div_const ?_ Z)
    have hprod : Measurable fun p : ℝ × ℝ ↦ ∏ i : Fin n, gaussianPDFReal p.1 p.2.toNNReal (y i) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ by
        have h1 : Measurable fun p : ℝ × ℝ ↦ (p.1, (p.2.toNNReal, y i)) :=
          measurable_fst.prodMk ((measurable_real_toNNReal.comp measurable_snd).prodMk
            measurable_const)
        exact measurable_uncurry_gaussianPDFReal.comp h1
    have hprior : Measurable fun p : ℝ × ℝ ↦ gaussianPDFReal θ₀ τ₀Sq.toNNReal p.1 :=
      (measurable_gaussianPDFReal θ₀ τ₀Sq.toNNReal).comp measurable_fst
    exact (hprod.mul hprior).mul ((measurable_gigPDFReal p₀ a₀ b₀).comp measurable_snd)
  rw [Measure.volume_eq_prod, lintegral_prod_symm (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) _ hm.aemeasurable]
  have hinner (v : ℝ) : (∫⁻ μ, ENNReal.ofReal (normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v / Z)) =
      ENNReal.ofReal (normalGigMargV y θ₀ τ₀Sq p₀ a₀ b₀ v / Z) := by
    rcases le_or_gt v 0 with hv | hv
    · have h0 : ∀ μ, normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v = 0 := fun μ ↦ by
        rw [normalGigJointDensity, gigPDFReal_of_nonpos p₀ a₀ b₀ hv, mul_zero]
      simp_rw [h0, zero_div, ENNReal.ofReal_zero, lintegral_zero]
      rw [normalGigMargV, ite_eq_right (not_lt.mpr hv), zero_div, ENNReal.ofReal_zero]
    · have hvar : (normalGigPostVar n τ₀Sq v).toNNReal ≠ 0 :=
        (Real.toNNReal_pos.mpr (normalGigPostVar_pos (n := n) hτ hv)).ne'
      simp_rw [normalGig_density_propto_normal hn y hτ hv, mul_div_right_comm,
        ENNReal.ofReal_mul (div_nonneg (normalGigMargV_nonneg y θ₀ τ₀Sq p₀ a₀ b₀ v) hZ.le)]
      rw [lintegral_const_mul _ (measurable_gaussianPDFReal _ _).ennreal_ofReal,
        lintegral_gaussianPDFReal_eq_one _ hvar, mul_one]
  simp_rw [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_normalGigMargV y hτ).div_const Z)
    (ae_of_all _ fun v ↦ div_nonneg (normalGigMargV_nonneg y θ₀ τ₀Sq p₀ a₀ b₀ v) hZ.le),
    integral_div, ← normalGigNormConst, div_self hZ.ne', ENNReal.ofReal_one]

/-- `normalGigPosteriorMeasure` is a probability measure for `0 < n`, `0 < τ₀Sq`, `0 < a₀`, and
`0 < b₀`. -/
theorem isProbabilityMeasure_normalGigPosteriorMeasure {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    {θ₀ τ₀Sq p₀ a₀ b₀ : ℝ} (hτ : 0 < τ₀Sq) (ha : 0 < a₀) (hb : 0 < b₀) :
    IsProbabilityMeasure (normalGigPosteriorMeasure y θ₀ τ₀Sq p₀ a₀ b₀) :=
  ⟨by rw [normalGigPosteriorMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_normalGig_eq_one hn y hτ ha hb]⟩

/-- `normalGigPosteriorMeasure` is a finite measure for all parameters. -/
instance {n : ℕ} (y : Fin n → ℝ) (θ₀ τ₀Sq p₀ a₀ b₀ : ℝ) :
    IsFiniteMeasure (normalGigPosteriorMeasure y θ₀ τ₀Sq p₀ a₀ b₀) := by
  by_cases hτ : 0 < τ₀Sq
  · set Z := normalGigNormConst y θ₀ τ₀Sq p₀ a₀ b₀
    by_cases hZ : Z = 0
    · have h0 : (fun p : ℝ × ℝ ↦ ENNReal.ofReal
          (normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ p.1 p.2 / Z)) = 0 := funext fun p ↦ by
        rw [hZ, div_zero, ENNReal.ofReal_zero]; rfl
      rw [normalGigPosteriorMeasure, h0, withDensity_zero]; infer_instance
    · have hZ_pos : 0 < Z :=
        lt_of_le_of_ne (integral_nonneg (normalGigMargV_nonneg y θ₀ τ₀Sq p₀ a₀ b₀)) (Ne.symm hZ)
      refine ⟨?_⟩
      rw [normalGigPosteriorMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        Measure.volume_eq_prod]
      have hprod_meas : Measurable fun p : ℝ × ℝ ↦
          ENNReal.ofReal (normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ p.1 p.2 / Z) := by
        refine Measurable.ennreal_ofReal (Measurable.div_const ?_ Z)
        have hprod : Measurable fun p : ℝ × ℝ ↦
            ∏ i : Fin n, gaussianPDFReal p.1 p.2.toNNReal (y i) :=
          Finset.measurable_prod Finset.univ fun i _ ↦ by
            have h1 : Measurable fun p : ℝ × ℝ ↦ (p.1, (p.2.toNNReal, y i)) :=
              measurable_fst.prodMk ((measurable_real_toNNReal.comp measurable_snd).prodMk
                measurable_const)
            exact measurable_uncurry_gaussianPDFReal.comp h1
        have hprior : Measurable fun p : ℝ × ℝ ↦ gaussianPDFReal θ₀ τ₀Sq.toNNReal p.1 :=
          (measurable_gaussianPDFReal θ₀ τ₀Sq.toNNReal).comp measurable_fst
        exact (hprod.mul hprior).mul ((measurable_gigPDFReal p₀ a₀ b₀).comp measurable_snd)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hτnn : τ₀Sq.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hτ).ne'
        rw [lintegral_prod _ hprod_meas.aemeasurable]
        have hrow (μ : ℝ) :
            (∫⁻ v : ℝ, ENNReal.ofReal (normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v / Z)) =
              ENNReal.ofReal (gaussianPDFReal θ₀ τ₀Sq.toNNReal μ) *
                (∫⁻ v : ℝ, ENNReal.ofReal (gigPDFReal p₀ a₀ b₀ v / Z)) := by
          have heq (v : ℝ) :
              ENNReal.ofReal (normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v / Z) =
                ENNReal.ofReal (gaussianPDFReal θ₀ τ₀Sq.toNNReal μ) *
                  ENNReal.ofReal (gigPDFReal p₀ a₀ b₀ v / Z) := by
            rw [normalGigJointDensity, Fin.prod_univ_zero, one_mul, mul_div_assoc,
              ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
          simp_rw [heq]
          exact lintegral_const_mul _
            (((measurable_gigPDFReal p₀ a₀ b₀).div_const Z).ennreal_ofReal)
        simp_rw [hrow]
        rw [lintegral_mul_const _ (measurable_gaussianPDFReal θ₀ τ₀Sq.toNNReal).ennreal_ofReal,
          lintegral_gaussianPDFReal_eq_one θ₀ hτnn, one_mul,
          ← ofReal_integral_eq_lintegral_ofReal
            ((integrable_gigPDFReal p₀ a₀ b₀).div_const Z)
            (ae_of_all _ fun v ↦ div_nonneg (gigPDFReal_nonneg p₀ a₀ b₀ v) hZ_pos.le)]
        exact ENNReal.ofReal_lt_top
      · rw [lintegral_prod_symm _ hprod_meas.aemeasurable]
        have hinner (v : ℝ) :
            (∫⁻ μ, ENNReal.ofReal (normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v / Z)) =
              ENNReal.ofReal (normalGigMargV y θ₀ τ₀Sq p₀ a₀ b₀ v / Z) := by
          rcases le_or_gt v 0 with hv | hv
          · have h0 : ∀ μ, normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v = 0 := fun μ ↦ by
              rw [normalGigJointDensity, gigPDFReal_of_nonpos p₀ a₀ b₀ hv, mul_zero]
            simp_rw [h0, zero_div, ENNReal.ofReal_zero, lintegral_zero]
            rw [normalGigMargV, ite_eq_right (not_lt.mpr hv), zero_div, ENNReal.ofReal_zero]
          · have hvar : (normalGigPostVar n τ₀Sq v).toNNReal ≠ 0 :=
              (Real.toNNReal_pos.mpr (normalGigPostVar_pos (n := n) hτ hv)).ne'
            simp_rw [normalGig_density_propto_normal hn y hτ hv, mul_div_right_comm,
              ENNReal.ofReal_mul (div_nonneg (normalGigMargV_nonneg y θ₀ τ₀Sq p₀ a₀ b₀ v)
                hZ_pos.le)]
            rw [lintegral_const_mul _ (measurable_gaussianPDFReal _ _).ennreal_ofReal,
              lintegral_gaussianPDFReal_eq_one _ hvar, mul_one]
        simp_rw [hinner]
        rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_normalGigMargV y hτ).div_const Z)
          (ae_of_all _ fun v ↦ div_nonneg (normalGigMargV_nonneg y θ₀ τ₀Sq p₀ a₀ b₀ v)
            hZ_pos.le)]
        exact ENNReal.ofReal_lt_top
  · have h0 : (fun p : ℝ × ℝ ↦ ENNReal.ofReal
        (normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ p.1 p.2 /
          normalGigNormConst y θ₀ τ₀Sq p₀ a₀ b₀)) = 0 := funext fun p ↦ by
      have hnn : τ₀Sq.toNNReal = 0 := Real.toNNReal_of_nonpos (not_lt.mp hτ)
      have hg0 : gaussianPDFReal θ₀ 0 p.1 = 0 := by
        simp only [gaussianPDFReal_def, NNReal.coe_zero, mul_zero, Real.sqrt_zero, inv_zero,
          zero_mul]
      rw [normalGigJointDensity, hnn, hg0, mul_zero, zero_mul, zero_div, ENNReal.ofReal_zero]
      rfl
    rw [normalGigPosteriorMeasure, h0, withDensity_zero]; infer_instance

private lemma measurable_normalGigMargMu {n : ℕ} (y : Fin n → ℝ) (θ₀ τ₀Sq p₀ a₀ b₀ : ℝ) :
    Measurable (normalGigMargMu y θ₀ τ₀Sq p₀ a₀ b₀) := by
  unfold normalGigMargMu
  have hB : Measurable fun μ : ℝ ↦ normalGigPostRateB b₀ y μ := by
    unfold normalGigPostRateB; fun_prop
  have hZ : Measurable fun μ : ℝ ↦
      gigNormConst (normalGigPostShape p₀ n) a₀ (normalGigPostRateB b₀ y μ) :=
    measurable_uncurry_gigNormConst.comp (measurable_const.prodMk (measurable_const.prodMk hB))
  exact (measurable_const.mul (measurable_gaussianPDFReal _ _)).mul (hZ.div_const _)

private lemma measurable_uncurry_gigPDF_post {n : ℕ} (y : Fin n → ℝ) (p₀ a₀ b₀ : ℝ) :
    Measurable (Function.uncurry fun μ v : ℝ ↦
      gigPDF (normalGigPostShape p₀ n) a₀ (normalGigPostRateB b₀ y μ) v) := by
  have hB : Measurable fun μ : ℝ ↦ normalGigPostRateB b₀ y μ := by
    unfold normalGigPostRateB; fun_prop
  exact measurable_uncurry_gigPDF.comp
    ((measurable_const.prodMk (measurable_const.prodMk (hB.comp measurable_fst))).prodMk
      measurable_snd)

private lemma measurable_uncurry_gaussianPDF_post (n : ℕ) (yBar θ₀ τ₀Sq : ℝ) :
    Measurable (Function.uncurry fun v μ : ℝ ↦ gaussianPDF
      (normalGigPostMean n yBar θ₀ τ₀Sq v) (normalGigPostVar n τ₀Sq v).toNNReal μ) := by
  unfold normalGigPostMean normalGigPostVar
  have h1 : Measurable fun p : ℝ × ℝ ↦
      ((n / p.1 + 1 / τ₀Sq)⁻¹ * (n / p.1 * yBar + 1 / τ₀Sq * θ₀),
        ((n / p.1 + 1 / τ₀Sq)⁻¹.toNNReal, p.2)) :=
    ((by fun_prop : Measurable fun v ↦ (n / v + 1 / τ₀Sq)⁻¹ * (n / v * yBar + 1 / τ₀Sq * θ₀)).comp
      measurable_fst).prodMk ((measurable_real_toNNReal.comp (by fun_prop)).prodMk measurable_snd)
  exact measurable_uncurry_gaussianPDF.comp h1

/-- Full conditional of `σ²` given `(μ, y)` under the Normal--GIG posterior. -/
theorem normalGig_cond_sigmaSq_ae_eq {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    {θ₀ τ₀Sq p₀ a₀ b₀ : ℝ} (hτ : 0 < τ₀Sq) (ha : 0 < a₀) (hb : 0 < b₀) :
    (normalGigPosteriorMeasure y θ₀ τ₀Sq p₀ a₀ b₀).condKernel =ᵐ[
      (normalGigPosteriorMeasure y θ₀ τ₀Sq p₀ a₀ b₀).fst]
      Kernel.withDensity (Kernel.const ℝ volume)
        (fun μ v ↦ gigPDF (normalGigPostShape p₀ n) a₀ (normalGigPostRateB b₀ y μ) v) := by
  set P := normalGigPosteriorMeasure y θ₀ τ₀Sq p₀ a₀ b₀
  have _ := isProbabilityMeasure_normalGigPosteriorMeasure hn y (θ₀ := θ₀) (p₀ := p₀) hτ ha hb
  set Z := normalGigNormConst y θ₀ τ₀Sq p₀ a₀ b₀
  have hZ : 0 < Z := normalGigNormConst_pos y hτ ha hb
  let f : ℝ → ℝ≥0∞ := fun μ ↦ ENNReal.ofReal (normalGigMargMu y θ₀ τ₀Sq p₀ a₀ b₀ μ / Z)
  let g : ℝ → ℝ → ℝ≥0∞ := fun μ v ↦
    gigPDF (normalGigPostShape p₀ n) a₀ (normalGigPostRateB b₀ y μ) v
  have hf : Measurable f :=
    ((measurable_normalGigMargMu y θ₀ τ₀Sq p₀ a₀ b₀).div_const Z).ennreal_ofReal
  have hg : Measurable (Function.uncurry g) := measurable_uncurry_gigPDF_post y p₀ a₀ b₀
  let κ : Kernel ℝ ℝ := Kernel.withDensity (Kernel.const ℝ volume) g
  have hκ_mk : IsMarkovKernel κ := ⟨fun μ ↦ by
    have hwd : κ μ = gigMeasure (normalGigPostShape p₀ n) a₀ (normalGigPostRateB b₀ y μ) := by
      dsimp only [κ, g]
      rw [Kernel.withDensity_apply _ hg, Kernel.const_apply, gigMeasure_eq_withDensity]
    rw [hwd]
    exact isProbabilityMeasure_gigMeasure _ ha (normalGigPostRateB_pos hb y μ)⟩
  have hP_eq : P = (volume.withDensity f) ⊗ₘ κ := by
    rw [Measure.withDensity_compProd_withDensity hf hg, Measure.compProd_const,
      ← Measure.volume_eq_prod]
    refine withDensity_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [f, g]
    rw [gigPDF_eq_ofReal, ← ENNReal.ofReal_mul (div_nonneg
      (normalGigMargMu_pos y hτ ha hb p.1).le hZ.le),
      normalGig_density_propto_gig y ha hb, mul_div_right_comm]
  have hfst : P.fst = volume.withDensity f := by rw [hP_eq, Measure.fst_compProd]
  have huniq := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ (by rwa [hfst])
  change P.condKernel =ᵐ[P.fst] κ
  filter_upwards [huniq] with μ hμ
  exact hμ.symm

/-- Full conditional of `μ` given `(σ², y)` under the Normal--GIG posterior. -/
theorem normalGig_cond_mu_ae_eq {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    {θ₀ τ₀Sq p₀ a₀ b₀ : ℝ} (hτ : 0 < τ₀Sq) (ha : 0 < a₀) (hb : 0 < b₀) :
    ((normalGigPosteriorMeasure y θ₀ τ₀Sq p₀ a₀ b₀).map Prod.swap).condKernel =ᵐ[
      (normalGigPosteriorMeasure y θ₀ τ₀Sq p₀ a₀ b₀).snd]
      Kernel.withDensity (Kernel.const ℝ volume) (fun v μ ↦ gaussianPDF
        (normalGigPostMean n (normalGigSampleMean y) θ₀ τ₀Sq v)
        (normalGigPostVar n τ₀Sq v).toNNReal μ) := by
  set P := normalGigPosteriorMeasure y θ₀ τ₀Sq p₀ a₀ b₀
  have _ := isProbabilityMeasure_normalGigPosteriorMeasure hn y (θ₀ := θ₀) (p₀ := p₀) hτ ha hb
  set Z := normalGigNormConst y θ₀ τ₀Sq p₀ a₀ b₀
  have hZ : 0 < Z := normalGigNormConst_pos y hτ ha hb
  let f : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (normalGigMargV y θ₀ τ₀Sq p₀ a₀ b₀ v / Z)
  let g : ℝ → ℝ → ℝ≥0∞ := fun v μ ↦ gaussianPDF
    (normalGigPostMean n (normalGigSampleMean y) θ₀ τ₀Sq v) (normalGigPostVar n τ₀Sq v).toNNReal μ
  have hf : Measurable f :=
    ((measurable_normalGigMargV y θ₀ τ₀Sq p₀ a₀ b₀).div_const Z).ennreal_ofReal
  have hg : Measurable (Function.uncurry g) :=
    measurable_uncurry_gaussianPDF_post n (normalGigSampleMean y) θ₀ τ₀Sq
  let κ : Kernel ℝ ℝ := Kernel.withDensity (Kernel.const ℝ volume) g
  have hκ_sf : IsSFiniteKernel κ := Kernel.IsSFiniteKernel.withDensity _ fun v μ ↦ by
    dsimp only [g]; rw [gaussianPDF_def]; exact ENNReal.ofReal_ne_top
  have hpos : ∀ᵐ v ∂volume.withDensity f, 0 < v := by
    rw [ae_iff, withDensity_apply _ (by measurability),
      show {a : ℝ | ¬0 < a} = Set.Iic 0 from by ext; simp,
      setLIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ (0 : ℝ≥0∞))
        fun v (hv : v ≤ 0) ↦ by
          dsimp only [f]
          rw [normalGigMargV, ite_eq_right (not_lt.mpr hv), zero_div, ENNReal.ofReal_zero],
      lintegral_zero]
  let κ_mk : Kernel ℝ ℝ := Kernel.piecewise (measurableSet_Ioi (a := (0 : ℝ))) κ
    (Kernel.const ℝ (gaussianReal 0 1))
  have hκ_mk : IsMarkovKernel κ_mk := ⟨fun v ↦ by
    rw [Kernel.piecewise_apply]; split_ifs with hv
    · have hwd : κ v = gaussianReal
          (normalGigPostMean n (normalGigSampleMean y) θ₀ τ₀Sq v)
          (normalGigPostVar n τ₀Sq v).toNNReal := by
        dsimp only [κ, g]
        rw [Kernel.withDensity_apply _ hg, Kernel.const_apply,
          gaussianReal_of_var_ne_zero _
            (Real.toNNReal_pos.mpr (normalGigPostVar_pos hτ hv)).ne']
      rw [hwd]; infer_instance
    · rw [Kernel.const_apply]; infer_instance⟩
  have hae : κ_mk =ᵐ[volume.withDensity f] κ := by
    filter_upwards [hpos] with v hv; rw [Kernel.piecewise_apply, ite_eq_left (mem_Ioi.mpr hv)]
  have hswap : P.map Prod.swap = (volume.withDensity f) ⊗ₘ κ := by
    rw [Measure.withDensity_compProd_withDensity hf hg, Measure.compProd_const]
    have hPm : P = (volume.prod volume).withDensity fun p ↦ ENNReal.ofReal
        (normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ p.1 p.2 / Z) := by
      dsimp only [P, Z]; unfold normalGigPosteriorMeasure; rw [Measure.volume_eq_prod]
    rw [hPm]
    change ((volume.prod volume).withDensity _).map
      (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) = _
    rw [MeasurableEquiv.map_withDensity,
      show (volume.prod volume).map (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) =
        volume.prod volume from Measure.prod_swap]
    refine withDensity_congr_ae (ae_of_all _ fun q ↦ ?_)
    change ENNReal.ofReal (normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ q.2 q.1 / Z) =
      f q.1 * g q.1 q.2
    dsimp only [f, g]
    rcases le_or_gt q.1 0 with hq | hq
    · rw [normalGigMargV, ite_eq_right (not_lt.mpr hq), zero_div, ENNReal.ofReal_zero, zero_mul,
        normalGigJointDensity, gigPDFReal_of_nonpos p₀ a₀ b₀ hq, mul_zero, zero_div,
        ENNReal.ofReal_zero]
    · rw [gaussianPDF_def, ← ENNReal.ofReal_mul (div_nonneg
        (normalGigMargV_nonneg y θ₀ τ₀Sq p₀ a₀ b₀ q.1) hZ.le),
        normalGig_density_propto_normal hn y hτ hq, mul_div_right_comm]
  have hswap_mk : P.map Prod.swap = (volume.withDensity f) ⊗ₘ κ_mk :=
    hswap.trans (Measure.compProd_congr hae.symm)
  have hfst : (P.map Prod.swap).fst = volume.withDensity f := by rw [hswap_mk, Measure.fst_compProd]
  have hsnd : P.snd = volume.withDensity f := by rw [← Measure.fst_map_swap]; exact hfst
  have hswap_fst : P.map Prod.swap = (P.map Prod.swap).fst ⊗ₘ κ_mk := by
    rw [hfst]; exact hswap_mk
  have huniq := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ_mk hswap_fst
  rw [hfst] at huniq
  change (P.map Prod.swap).condKernel =ᵐ[P.snd] κ
  rw [hsnd]
  filter_upwards [huniq, hae] with v hv1 hv2
  exact hv1.symm.trans hv2

/-- Three-block data-augmented joint density on `(μ, v, ω)` when `p_n < -1 / 2`. -/
def normalGigAugNegDensity {n : ℕ} (y : Fin n → ℝ) (θ₀ τ₀Sq p₀ a₀ b₀ μ v ω : ℝ) : ℝ :=
  normalGigMargMu y θ₀ τ₀Sq p₀ a₀ b₀ μ *
    inverseGaussianPDFReal (Real.sqrt (normalGigPostRateB b₀ y μ / (a₀ + 2 * ω)))
      (normalGigPostRateB b₀ y μ) v *
    mixtNegPDFReal (normalGigPostShape p₀ n) a₀ (normalGigPostRateB b₀ y μ) ω

/-- Three-block data-augmented joint density on `(μ, v, ω)` when `-1 / 2 < p_n`. -/
def normalGigAugPosDensity {n : ℕ} (y : Fin n → ℝ) (θ₀ τ₀Sq p₀ a₀ b₀ μ v ω : ℝ) : ℝ :=
  normalGigMargMu y θ₀ τ₀Sq p₀ a₀ b₀ μ *
    inverseGaussianPDFReal (Real.sqrt ((normalGigPostRateB b₀ y μ + 2 * ω) / a₀))
      (normalGigPostRateB b₀ y μ + 2 * ω) v *
    mixtPosPDFReal (normalGigPostShape p₀ n) a₀ (normalGigPostRateB b₀ y μ) ω

/-- Marginalizing `normalGigAugNegDensity` over `ω ∈ (0, ∞)` recovers `normalGigJointDensity`. -/
theorem normalGigAugNeg_marginal_eq {n : ℕ} (y : Fin n → ℝ)
    {θ₀ τ₀Sq p₀ a₀ b₀ μ v : ℝ} (ha : 0 < a₀) (hb : 0 < b₀)
    (hp : normalGigPostShape p₀ n < -1 / 2) (hv : 0 < v) :
    ∫ ω in Set.Ioi 0, normalGigAugNegDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v ω =
      normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v := by
  simp_rw [normalGigAugNegDensity, mul_assoc, integral_const_mul,
    ← gigPDFReal_eq_integral_invGauss_neg ha (normalGigPostRateB_pos hb y μ) hp hv]
  exact (normalGig_density_propto_gig y ha hb).symm

/-- Marginalizing `normalGigAugPosDensity` over `ω ∈ (0, ∞)` recovers `normalGigJointDensity`. -/
theorem normalGigAugPos_marginal_eq {n : ℕ} (y : Fin n → ℝ)
    {θ₀ τ₀Sq p₀ a₀ b₀ μ v : ℝ} (ha : 0 < a₀) (hb : 0 < b₀)
    (hp : -1 / 2 < normalGigPostShape p₀ n) (hv : 0 < v) :
    ∫ ω in Set.Ioi 0, normalGigAugPosDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v ω =
      normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v := by
  simp_rw [normalGigAugPosDensity, mul_assoc, integral_const_mul,
    ← gigPDFReal_eq_integral_invGauss_pos ha (normalGigPostRateB_pos hb y μ) hp hv]
  exact (normalGig_density_propto_gig y ha hb).symm

/-- Joint factorization `normalGigAugNegDensity = normalGigJointDensity * Gamma` on `(0, ∞)`. -/
theorem normalGigAugNeg_propto_gamma {n : ℕ} (y : Fin n → ℝ)
    {θ₀ τ₀Sq p₀ a₀ b₀ μ v ω : ℝ} (ha : 0 < a₀) (hb : 0 < b₀)
    (hp : normalGigPostShape p₀ n < -1 / 2) (hv : 0 < v) (hω : 0 < ω) :
    normalGigAugNegDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v ω =
      normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v *
        gammaPDFReal (-(normalGigPostShape p₀ n + 1 / 2)) v ω := by
  rw [normalGigAugNegDensity, mul_assoc, invGauss_mul_mixtNegPDFReal_eq_gig_mul_gamma ha
    (normalGigPostRateB_pos hb y μ) hp hv hω, ← mul_assoc, ← normalGig_density_propto_gig y ha hb]

/-- `μ`-conditional factorization of `normalGigAugNegDensity`. -/
theorem normalGigAugNeg_propto_normal {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    {θ₀ τ₀Sq p₀ a₀ b₀ μ v ω : ℝ} (hτ : 0 < τ₀Sq) (ha : 0 < a₀) (hb : 0 < b₀)
    (hp : normalGigPostShape p₀ n < -1 / 2) (hv : 0 < v) (hω : 0 < ω) :
    normalGigAugNegDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v ω =
      (normalGigMargV y θ₀ τ₀Sq p₀ a₀ b₀ v *
        gammaPDFReal (-(normalGigPostShape p₀ n + 1 / 2)) v ω) *
        gaussianPDFReal (normalGigPostMean n (normalGigSampleMean y) θ₀ τ₀Sq v)
          (normalGigPostVar n τ₀Sq v).toNNReal μ := by
  rw [normalGigAugNeg_propto_gamma y ha hb hp hv hω,
    normalGig_density_propto_normal hn y hτ hv]; ring

/-- `v`-conditional factorization of `normalGigAugNegDensity`. -/
theorem normalGigAugNeg_propto_invGauss {n : ℕ} (y : Fin n → ℝ)
    (θ₀ τ₀Sq p₀ a₀ b₀ μ v ω : ℝ) :
    normalGigAugNegDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v ω =
      (normalGigMargMu y θ₀ τ₀Sq p₀ a₀ b₀ μ *
        mixtNegPDFReal (normalGigPostShape p₀ n) a₀ (normalGigPostRateB b₀ y μ) ω) *
        inverseGaussianPDFReal (Real.sqrt (normalGigPostRateB b₀ y μ / (a₀ + 2 * ω)))
          (normalGigPostRateB b₀ y μ) v := by
  rw [normalGigAugNegDensity]; ring

/-- Joint factorization `normalGigAugPosDensity = normalGigJointDensity * Gamma` on `(0, ∞)`. -/
theorem normalGigAugPos_propto_gamma {n : ℕ} (y : Fin n → ℝ)
    {θ₀ τ₀Sq p₀ a₀ b₀ μ v ω : ℝ} (ha : 0 < a₀) (hb : 0 < b₀)
    (hp : -1 / 2 < normalGigPostShape p₀ n) (hv : 0 < v) (hω : 0 < ω) :
    normalGigAugPosDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v ω =
      normalGigJointDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v *
        gammaPDFReal (normalGigPostShape p₀ n + 1 / 2) v⁻¹ ω := by
  rw [normalGigAugPosDensity, mul_assoc, invGauss_mul_mixtPosPDFReal_eq_gig_mul_gamma ha
    (normalGigPostRateB_pos hb y μ) hp hv hω, ← mul_assoc, ← normalGig_density_propto_gig y ha hb]

/-- `μ`-conditional factorization of `normalGigAugPosDensity`. -/
theorem normalGigAugPos_propto_normal {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    {θ₀ τ₀Sq p₀ a₀ b₀ μ v ω : ℝ} (hτ : 0 < τ₀Sq) (ha : 0 < a₀) (hb : 0 < b₀)
    (hp : -1 / 2 < normalGigPostShape p₀ n) (hv : 0 < v) (hω : 0 < ω) :
    normalGigAugPosDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v ω =
      (normalGigMargV y θ₀ τ₀Sq p₀ a₀ b₀ v *
        gammaPDFReal (normalGigPostShape p₀ n + 1 / 2) v⁻¹ ω) *
        gaussianPDFReal (normalGigPostMean n (normalGigSampleMean y) θ₀ τ₀Sq v)
          (normalGigPostVar n τ₀Sq v).toNNReal μ := by
  rw [normalGigAugPos_propto_gamma y ha hb hp hv hω,
    normalGig_density_propto_normal hn y hτ hv]; ring

/-- `v`-conditional factorization of `normalGigAugPosDensity`. -/
theorem normalGigAugPos_propto_invGauss {n : ℕ} (y : Fin n → ℝ)
    (θ₀ τ₀Sq p₀ a₀ b₀ μ v ω : ℝ) :
    normalGigAugPosDensity y θ₀ τ₀Sq p₀ a₀ b₀ μ v ω =
      (normalGigMargMu y θ₀ τ₀Sq p₀ a₀ b₀ μ *
        mixtPosPDFReal (normalGigPostShape p₀ n) a₀ (normalGigPostRateB b₀ y μ) ω) *
        inverseGaussianPDFReal (Real.sqrt ((normalGigPostRateB b₀ y μ + 2 * ω) / a₀))
          (normalGigPostRateB b₀ y μ + 2 * ω) v := by
  rw [normalGigAugPosDensity]; ring

end Papers.arxiv_2401_00749
end
end
