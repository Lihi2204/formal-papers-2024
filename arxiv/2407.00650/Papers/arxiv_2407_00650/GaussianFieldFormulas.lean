module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Pic, Clément Dombry, Philippe
   Naveau, Maxime Taillardat, "Proper Scoring Rules for Multivariate Probabilistic Forecasts
   based on Aggregation and Transformation", arXiv:2407.00650 (v1),
   https://arxiv.org/abs/2407.00650v1, DOI: https://doi.org/10.5194/ascmo-11-23-2025. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import Papers.arxiv_2407_00650.SpatialDefs
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerParamDeriv
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Closed-Form Gaussian Random Field Scoring Rule Formulas

This module formalizes Winkelbauer's Gaussian absolute moment formula via Kummer's confluent
hypergeometric function `Real.kummerM` and derives the closed-form expressions for the spatial
variogram score, the $p$-variation score, and the CRPS of the spatial patch mean under the
isotropic power-exponential Gaussian random field model from Appendix E of Pic, Dombry, Naveau,
and Taillardat, *Proper Scoring Rules for Multivariate Probabilistic Forecasts based on
Aggregation and Transformation* (`arXiv:2407.00650v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_00650.integral_abs_rpow_gaussianReal` and
  `Papers.arxiv_2407_00650.integral_abs_rpow_gaussianReal_zero_mean`: Winkelbauer's Gaussian
  absolute moment identity and its centered specialization.
* `Papers.arxiv_2407_00650.map_sub_multivariateGaussian`,
  `Papers.arxiv_2407_00650.map_pVariationDiff_multivariateGaussian`, and
  `Papers.arxiv_2407_00650.map_patchMean_multivariateGaussian`: linear Gaussian pushforwards.
* `Papers.arxiv_2407_00650.gridPoint_injective`,
  `Papers.arxiv_2407_00650.powerExpPairVar_nonneg`,
  `Papers.arxiv_2407_00650.map_sub_powerExpGaussianField`,
  `Papers.arxiv_2407_00650.map_sub_powerExpGaussianField_zero`,
  `Papers.arxiv_2407_00650.integral_abs_sub_rpow_powerExpGaussianField`,
  `Papers.arxiv_2407_00650.integral_abs_sub_rpow_powerExpGaussianField_zero`,
  `Papers.arxiv_2407_00650.integral_abs_sub_rpow_powerExpGaussianField_zero_eq_two_rpow`, and
  `Papers.arxiv_2407_00650.spatialVariogramScore_powerExpGaussianField`: pairwise difference
  laws, fractional absolute moments, and closed-form spatial variogram score.
* `Papers.arxiv_2407_00650.norm_gridPoint_cell11_sub_cell10`,
  `Papers.arxiv_2407_00650.norm_gridPoint_cell11_sub_cell01`,
  `Papers.arxiv_2407_00650.norm_gridPoint_cell10_sub_cell00`,
  `Papers.arxiv_2407_00650.norm_gridPoint_cell01_sub_cell00`,
  `Papers.arxiv_2407_00650.norm_gridPoint_cell11_sub_cell00`,
  `Papers.arxiv_2407_00650.norm_gridPoint_cell10_sub_cell01`,
  `Papers.arxiv_2407_00650.pVariationCellVar`,
  `Papers.arxiv_2407_00650.pVariationCellVar_def`,
  `Papers.arxiv_2407_00650.pVariationCellVar_nonneg`,
  `Papers.arxiv_2407_00650.map_pVariationDiff_powerExpGaussianField`,
  `Papers.arxiv_2407_00650.map_pVariationDiff_powerExpGaussianField_zero`,
  `Papers.arxiv_2407_00650.integral_pVariationTransform_powerExpGaussianField`, and
  `Papers.arxiv_2407_00650.pVariationScore_powerExpGaussianField`: elementary $2 \times 2$ cell
  distances, second-difference Gaussian law, and closed-form $p$-variation score.
* `Papers.arxiv_2407_00650.patchMeanGaussianMean`,
  `Papers.arxiv_2407_00650.patchMeanGaussianMean_def`,
  `Papers.arxiv_2407_00650.patchMeanGaussianMean_apply`,
  `Papers.arxiv_2407_00650.literalLine1229Mean`,
  `Papers.arxiv_2407_00650.literalLine1229Mean_def`,
  `Papers.arxiv_2407_00650.literalLine1229Mean_apply`,
  `Papers.arxiv_2407_00650.patchMeanGaussianMean_zero_eq_literalLine1229Mean`,
  `Papers.arxiv_2407_00650.patchMeanPowerExpVar`,
  `Papers.arxiv_2407_00650.patchMeanPowerExpVar_def`,
  `Papers.arxiv_2407_00650.patchMeanPowerExpVar_apply`,
  `Papers.arxiv_2407_00650.patchMeanPowerExpVar_nonneg`,
  `Papers.arxiv_2407_00650.map_patchMean_powerExpGaussianField`,
  `Papers.arxiv_2407_00650.crpsSpatialMean_powerExpGaussianField`, and
  `Papers.arxiv_2407_00650.exists_patchMean_line1229_missing_inv_card_counterexample`: patch
  mean Gaussian law, closed-form CRPS of spatial mean, and patch-mean normalization
  counterexample.

## Source correspondence

* Appendix E, Eq. (23) (`\label{eq:absolute_moment}`, line 1167):
  `integral_abs_rpow_gaussianReal`, `integral_abs_rpow_gaussianReal_zero_mean`.
* Appendix E.1–E.3 linear Gaussian pushforward helpers:
  `map_sub_multivariateGaussian`, `map_pVariationDiff_multivariateGaussian`,
  `map_patchMean_multivariateGaussian`.
* Appendix E.1 (lines 1160–1186): `gridPoint_injective`, `powerExpPairVar_nonneg`,
  `map_sub_powerExpGaussianField`, `map_sub_powerExpGaussianField_zero`,
  `integral_abs_sub_rpow_powerExpGaussianField`,
  `integral_abs_sub_rpow_powerExpGaussianField_zero`,
  `integral_abs_sub_rpow_powerExpGaussianField_zero_eq_two_rpow`,
  `spatialVariogramScore_powerExpGaussianField`.
* Appendix E.2 (lines 1188–1218): `norm_gridPoint_cell11_sub_cell10`,
  `norm_gridPoint_cell11_sub_cell01`, `norm_gridPoint_cell10_sub_cell00`,
  `norm_gridPoint_cell01_sub_cell00`, `norm_gridPoint_cell11_sub_cell00`,
  `norm_gridPoint_cell10_sub_cell01`, `pVariationCellVar`, `pVariationCellVar_def`,
  `pVariationCellVar_nonneg`, `map_pVariationDiff_powerExpGaussianField`,
  `map_pVariationDiff_powerExpGaussianField_zero`,
  `integral_pVariationTransform_powerExpGaussianField`, `pVariationScore_powerExpGaussianField`.
* Appendix E.3 (lines 1220–1236): `patchMeanGaussianMean`, `patchMeanGaussianMean_def`,
  `patchMeanGaussianMean_apply`, `literalLine1229Mean`, `literalLine1229Mean_def`,
  `literalLine1229Mean_apply`, `patchMeanGaussianMean_zero_eq_literalLine1229Mean`,
  `patchMeanPowerExpVar`, `patchMeanPowerExpVar_def`, `patchMeanPowerExpVar_apply`,
  `patchMeanPowerExpVar_nonneg`, `map_patchMean_powerExpGaussianField`,
  `crpsSpatialMean_powerExpGaussianField`,
  `exists_patchMean_line1229_missing_inv_card_counterexample`.

## Formalization Notes

* Appendix E.3 (line 1229) writes $\mathrm{mean}_P(F) \sim \mathcal{N}(\sum_{s \in P} \mu_s,
  \frac{\sigma^2}{|P|^2} \sum_{s, s' \in P} \exp(-(\|s - s'\| / \lambda)^\beta))$, omitting the
  reciprocal cardinality factor $1 / |P|$ in the mean
  $\mu_P = \frac{1}{|P|} \sum_{s \in P} \mu_s$.
  Both `map_patchMean_powerExpGaussianField` and `crpsSpatialMean_powerExpGaussianField` use
  `patchMeanGaussianMean`, and `exists_patchMean_line1229_missing_inv_card_counterexample` proves
  non-equality for `literalLine1229Mean` on `Grid2D 20` with $\sigma_0 = 1$, $\lambda_0 = 3$,
  $\beta_0 = 1$, $|P| = 4$, and $\mu_s = 255 / 1000$.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Polynomial TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2407_00650

/-! ### Gaussian Absolute Moment Formula -/

section GaussianAbsoluteMoment

private lemma two_mul_factorial_eq (n : ℕ) :
    ((2 * n).factorial : ℝ) =
      (2 : ℝ) ^ (2 * n) * (n.factorial : ℝ) * (ascPochhammer ℝ n).eval (1 / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
    have hlhs : ((2 * (n + 1)).factorial : ℝ) =
        (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) := by
      rw [h2, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hrhs_fac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hlhs, ih, hrhs_fac, ascPochhammer_succ_eval, h2, pow_add]; ring

private lemma gamma_add_nat_eq_ascPochhammer_mul {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Real.Gamma (s + (n : ℝ)) = (ascPochhammer ℝ n).eval s * Real.Gamma s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsn : s + (n : ℝ) ≠ 0 := by positivity
    calc
      Real.Gamma (s + ((n + 1 : ℕ) : ℝ)) = Real.Gamma ((s + (n : ℝ)) + 1) := by push_cast; ring_nf
      _ = (s + (n : ℝ)) * Real.Gamma (s + (n : ℝ)) := Real.Gamma_add_one hsn
      _ = (ascPochhammer ℝ (n + 1)).eval s * Real.Gamma s := by
        rw [ih, ascPochhammer_succ_eval]; ring

private lemma hasSum_exp_add_exp_neg (u : ℝ) :
    HasSum (fun n : ℕ ↦ 2 * u ^ (2 * n) / ((2 * n).factorial : ℝ))
      (Real.exp u + Real.exp (-u)) := by
  have hexp : ∀ w : ℝ, HasSum (fun k : ℕ ↦ w ^ k / (k.factorial : ℝ)) (Real.exp w) := fun w ↦ by
    have hsum := (Real.summable_pow_div_factorial w).hasSum
    rwa [← congrFun NormedSpace.exp_eq_tsum_div w, ← Real.exp_eq_exp_ℝ] at hsum
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := mul_right_injective₀ two_ne_zero
  have hvanish : ∀ k ∉ Set.range (fun n : ℕ ↦ 2 * n),
      u ^ k / (k.factorial : ℝ) + (-u) ^ k / (k.factorial : ℝ) = 0 := by
    intro k hk
    have hodd : Odd k := Nat.not_even_iff_odd.mp fun ⟨m, hm⟩ ↦ hk ⟨m, (two_mul m).trans hm.symm⟩
    rw [hodd.neg_pow]; ring
  refine ((hinj.hasSum_iff hvanish).mpr ((hexp u).add (hexp (-u)))).congr_fun fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [pow_mul (-u), pow_mul u, neg_sq]; ring

private lemma lintegral_univ_eq_Ioi_add_neg (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x : ℝ, g x) = ∫⁻ x in Ioi (0 : ℝ), (g x + g (-x)) := by
  have hpre : Iio (0 : ℝ) = (Homeomorph.neg ℝ) ⁻¹' Ioi (0 : ℝ) := by ext x; simp
  have hneg_int : (∫⁻ x in Iic (0 : ℝ), g x) = ∫⁻ y in Ioi (0 : ℝ), g (-y) := by
    rw [setLIntegral_congr Iio_ae_eq_Iic.symm, hpre]
    simpa using
      (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (fun y : ℝ ↦ g (-y)) (Ioi (0 : ℝ))
  rw [← lintegral_add_compl g measurableSet_Ioi, compl_Ioi, hneg_int, ← lintegral_add_left hg]

private noncomputable def kummerTerm (a b x : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n.factorial : ℝ)) * x ^ n

private lemma kummerTerm_def (a b x : ℝ) (n : ℕ) :
    kummerTerm a b x n =
      (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n.factorial : ℝ)) * x ^ n :=
  rfl

private noncomputable def unitAbsMomentTerm (z ν : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
    (2 * z ^ (2 * n) / ((2 * n).factorial : ℝ)) *
    (x ^ (ν + 2 * (n : ℝ)) * Real.exp (-(1 / 2) * x ^ (2 : ℝ)))

private lemma unitAbsMomentTerm_nonneg (z ν : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ unitAbsMomentTerm z ν n x := by
  unfold unitAbsMomentTerm
  have hzpow : 0 ≤ z ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg z) n
  have hxpow : 0 ≤ x ^ (ν + 2 * (n : ℝ)) := Real.rpow_nonneg hx _
  positivity

private lemma integrableOn_and_integral_unitAbsMomentTerm {ν : ℝ} (hν : -1 < ν) (z : ℝ)
    (n : ℕ) :
    IntegrableOn (unitAbsMomentTerm z ν n) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), unitAbsMomentTerm z ν n x) =
        (2 : ℝ) ^ (ν / 2) * (Real.Gamma ((ν + 1) / 2) / Real.sqrt Real.pi) *
          Real.exp (-z ^ 2 / 2) *
          kummerTerm ((ν + 1) / 2) (1 / 2) (z ^ 2 / 2) n := by
  set q : ℝ := ν + 2 * (n : ℝ)
  have hq : -1 < q := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hgamma_int := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := q) (b := 1 / 2)
    zero_lt_two hq (by norm_num)
  have hs_pos : 0 < (ν + 1) / 2 := by linarith
  have hg_pos : 0 < ∫ x in Ioi (0 : ℝ), x ^ q * Real.exp (-(1 / 2) * x ^ (2 : ℝ)) := by
    rw [hgamma_int]
    have hgam := Real.Gamma_pos_of_pos (show 0 < (q + 1) / 2 by linarith)
    positivity
  have hg_int : IntegrableOn (fun x : ℝ ↦ x ^ q * Real.exp (-(1 / 2) * x ^ (2 : ℝ)))
      (Ioi (0 : ℝ)) := by
    by_contra hni; linarith [integral_undef hni]
  set c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
    (2 * z ^ (2 * n) / ((2 * n).factorial : ℝ))
  refine ⟨hg_int.const_mul c, ?_⟩
  change (∫ x in Ioi (0 : ℝ), c * (x ^ q * Real.exp (-(1 / 2) * x ^ (2 : ℝ)))) = _
  rw [integral_const_mul, hgamma_int]
  have hq_split : (q + 1) / 2 = (ν + 1) / 2 + (n : ℝ) := by dsimp only [q]; ring
  have hpow_half : (1 / 2 : ℝ) ^ (-(q + 1) / 2) =
      (2 : ℝ) ^ (ν / 2) * Real.sqrt 2 * (2 : ℝ) ^ n := by
    have h1 : (1 / 2 : ℝ) ^ (-(q + 1) / 2) = (2 : ℝ) ^ ((q + 1) / 2) := by
      rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; congr 1; ring
    rw [h1, hq_split, show (ν + 1) / 2 + (n : ℝ) = (ν / 2 + 1 / 2) + (n : ℝ) by ring,
      Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two, Real.rpow_natCast,
      ← Real.sqrt_eq_rpow]
  have hgam_eq : Real.Gamma ((q + 1) / 2) =
      (ascPochhammer ℝ n).eval ((ν + 1) / 2) * Real.Gamma ((ν + 1) / 2) := by
    rw [hq_split]; exact gamma_add_nat_eq_ascPochhammer_mul hs_pos n
  have hsqrt2pi : (Real.sqrt (2 * Real.pi))⁻¹ = (Real.sqrt 2)⁻¹ * (Real.sqrt Real.pi)⁻¹ := by
    rw [Real.sqrt_mul zero_le_two, mul_inv]
  have hpoch_ne : (ascPochhammer ℝ n).eval (1 / 2 : ℝ) ≠ 0 :=
    (ascPochhammer_pos n (1 / 2 : ℝ) (by positivity)).ne'
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have h2pow_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  dsimp only [c]
  rw [two_mul_factorial_eq, hpow_half, hgam_eq, hsqrt2pi, kummerTerm_def,
    show (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← pow_add, two_mul],
    pow_mul z 2 n, div_pow]
  field_simp

private lemma integral_abs_rpow_gaussianReal_unit (z : ℝ) {ν : ℝ} (hν : -1 < ν) :
    ∫ x, |x| ^ ν ∂gaussianReal z 1 =
      (2 : ℝ) ^ (ν / 2) * (Real.Gamma ((ν + 1) / 2) / Real.sqrt Real.pi) *
        Real.kummerM (-ν / 2) (1 / 2) (-z ^ 2 / 2) := by
  have hf_meas : Measurable (fun x : ℝ ↦ |x| ^ ν) := continuous_abs.measurable.pow_const ν
  have hf_nonneg : ∀ x : ℝ, 0 ≤ |x| ^ ν := fun x ↦ Real.rpow_nonneg (abs_nonneg x) ν
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nonneg)
      hf_meas.aestronglyMeasurable,
    gaussianReal_of_var_ne_zero z one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF z 1)
      hf_meas.ennreal_ofReal]
  have hmul_eq : (gaussianPDF z 1 * fun x : ℝ ↦ ENNReal.ofReal (|x| ^ ν)) =
      fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal z 1 x * |x| ^ ν) := by
    ext x; simp [gaussianPDF_def, ENNReal.ofReal_mul (gaussianPDFReal_nonneg z 1 x)]
  rw [hmul_eq]; dsimp only
  rw [lintegral_univ_eq_Ioi_add_neg (fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal z 1 x * |x| ^ ν))
    ((measurable_gaussianPDFReal z 1).mul hf_meas).ennreal_ofReal]
  have hpt : ∀ x ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (gaussianPDFReal z 1 x * |x| ^ ν) +
        ENNReal.ofReal (gaussianPDFReal z 1 (-x) * |-x| ^ ν) =
      ∑' n : ℕ, ENNReal.ofReal (unitAbsMomentTerm z ν n x) := by
    intro x hx
    have hxpos : 0 < x := hx
    rw [← ENNReal.ofReal_add (mul_nonneg (gaussianPDFReal_nonneg z 1 x) (hf_nonneg x))
      (mul_nonneg (gaussianPDFReal_nonneg z 1 (-x)) (hf_nonneg (-x)))]
    have hpdf_sum :
        gaussianPDFReal z 1 x * |x| ^ ν + gaussianPDFReal z 1 (-x) * |-x| ^ ν =
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
            (x ^ ν * Real.exp (-x ^ 2 / 2)) * (Real.exp (z * x) + Real.exp (-(z * x))) := by
      rw [abs_neg, abs_of_pos hxpos, gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one]
      rw [show -(x - z) ^ 2 / 2 = -z ^ 2 / 2 + (-x ^ 2 / 2 + z * x) by ring,
        show -(-x - z) ^ 2 / 2 = -z ^ 2 / 2 + (-x ^ 2 / 2 + -(z * x)) by ring,
        Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
      ring
    have hterm_eq : ∀ n : ℕ,
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) * (x ^ ν * Real.exp (-x ^ 2 / 2))) *
          (2 * (z * x) ^ (2 * n) / ((2 * n).factorial : ℝ)) = unitAbsMomentTerm z ν n x := by
      intro n; unfold unitAbsMomentTerm
      have hx_rpow : x ^ ν * (x : ℝ) ^ (2 * n) = x ^ (ν + 2 * (n : ℝ)) := by
        rw [← Real.rpow_natCast x (2 * n), ← Real.rpow_add hxpos]; push_cast; ring_nf
      rw [mul_pow, show Real.exp (-x ^ 2 / 2) = Real.exp (-(1 / 2) * x ^ (2 : ℝ)) by
        rw [Real.rpow_two]; ring_nf]
      rw [← hx_rpow]; ring
    have hhasSum : HasSum (fun n : ℕ ↦ unitAbsMomentTerm z ν n x)
        (gaussianPDFReal z 1 x * |x| ^ ν + gaussianPDFReal z 1 (-x) * |-x| ^ ν) := by
      rw [hpdf_sum]; exact ((hasSum_exp_add_exp_neg (z * x)).mul_left _).congr_fun
        fun n ↦ (hterm_eq n).symm
    rw [← hhasSum.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ unitAbsMomentTerm_nonneg z ν n hxpos.le)
        hhasSum.summable]
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
    lintegral_tsum (fun n ↦ by unfold unitAbsMomentTerm; fun_prop)]
  have hlint_n : ∀ n : ℕ,
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (unitAbsMomentTerm z ν n x)) =
        ENNReal.ofReal (∫ x in Ioi (0 : ℝ), unitAbsMomentTerm z ν n x) := fun n ↦ by
    refine (ofReal_integral_eq_lintegral_ofReal
      (integrableOn_and_integral_unitAbsMomentTerm hν z n).1 ?_).symm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact unitAbsMomentTerm_nonneg z ν n (le_of_lt hx)
  simp_rw [hlint_n]
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  have htoReal_n : ∀ n : ℕ,
      (ENNReal.ofReal (∫ x in Ioi (0 : ℝ), unitAbsMomentTerm z ν n x)).toReal =
        (2 : ℝ) ^ (ν / 2) * (Real.Gamma ((ν + 1) / 2) / Real.sqrt Real.pi) *
          Real.exp (-z ^ 2 / 2) *
          kummerTerm ((ν + 1) / 2) (1 / 2) (z ^ 2 / 2) n := fun n ↦ by
    have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), unitAbsMomentTerm z ν n x :=
      setIntegral_nonneg measurableSet_Ioi fun x hx ↦ unitAbsMomentTerm_nonneg z ν n (le_of_lt hx)
    rw [ENNReal.toReal_ofReal hnn, (integrableOn_and_integral_unitAbsMomentTerm hν z n).2]
  simp_rw [htoReal_n]
  rw [tsum_mul_left]
  simp_rw [kummerTerm_def]
  rw [← Real.kummerM_eq_tsum_of_pos ((ν + 1) / 2) (by positivity) (z ^ 2 / 2), mul_assoc,
    Real.kummerM_kummer_transform (-ν / 2) (fun _ ↦ by positivity) (-z ^ 2 / 2),
    show (1 / 2 : ℝ) - (-ν / 2) = (ν + 1) / 2 by ring,
    show -(-z ^ 2 / 2) = z ^ 2 / 2 by ring]

/-- Winkelbauer's absolute moment formula for a univariate Gaussian measure
$\mathcal{N}(\mu, \sigma^2)$ with $\sigma > 0$ and $\nu > -1$:
$\mathbb{E}[|X|^\nu] = \sigma^\nu 2^{\nu / 2} \frac{\Gamma((\nu + 1) / 2)}{\sqrt{\pi}}
{}_1F_1\!\left(-\frac{\nu}{2}, \frac{1}{2}; -\frac{\mu^2}{2\sigma^2}\right)$. -/
theorem integral_abs_rpow_gaussianReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {ν : ℝ} (hν : -1 < ν) :
    ∫ x, |x| ^ ν ∂gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ)) =
      σ ^ ν * (2 : ℝ) ^ (ν / 2) * (Real.Gamma ((ν + 1) / 2) / Real.sqrt Real.pi) *
        Real.kummerM (-ν / 2) (1 / 2) (-μ ^ 2 / (2 * σ ^ 2)) := by
  have hmap : (gaussianReal (μ / σ) 1).map (σ * ·) =
      gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ)) := by
    rw [gaussianReal_map_const_mul, mul_div_cancel₀ μ hσ.ne', mul_one]
  rw [← hmap, integral_map (by fun_prop)
    (continuous_abs.measurable.pow_const ν).aestronglyMeasurable]
  have hscale : (fun x : ℝ ↦ |σ * x| ^ ν) = fun x : ℝ ↦ σ ^ ν * |x| ^ ν := by
    ext x; rw [abs_mul, abs_of_pos hσ, Real.mul_rpow hσ.le (abs_nonneg x)]
  rw [hscale, integral_const_mul, integral_abs_rpow_gaussianReal_unit (μ / σ) hν, div_pow]
  rw [show -(μ ^ 2 / σ ^ 2) / 2 = -μ ^ 2 / (2 * σ ^ 2) by ring]
  ring

/-- Centered Gaussian absolute moment formula valid for every variance $v \in \mathbb{R}_{\ge 0}$
(including the degenerate case $v = 0$) and every positive exponent $\nu > 0$:
$\mathbb{E}[|X|^\nu] = v^{\nu / 2} 2^{\nu / 2} \frac{\Gamma((\nu + 1) / 2)}{\sqrt{\pi}}$. -/
theorem integral_abs_rpow_gaussianReal_zero_mean (v : ℝ≥0) {ν : ℝ} (hν : 0 < ν) :
    ∫ x, |x| ^ ν ∂gaussianReal 0 v =
      (v : ℝ) ^ (ν / 2) * (2 : ℝ) ^ (ν / 2) * (Real.Gamma ((ν + 1) / 2) / Real.sqrt Real.pi) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var, integral_dirac, abs_zero, NNReal.coe_zero,
      Real.zero_rpow hν.ne', Real.zero_rpow (half_pos hν).ne', zero_mul, zero_mul]
  · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hsqrt_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
    have hv_eq : NNReal.mk ((Real.sqrt (v : ℝ)) ^ 2) (sq_nonneg _) = v :=
      NNReal.eq (Real.sq_sqrt v.coe_nonneg)
    conv_lhs => rw [← hv_eq]
    rw [integral_abs_rpow_gaussianReal 0 hsqrt_pos (by linarith),
      show -(0 : ℝ) ^ 2 / (2 * (Real.sqrt (v : ℝ)) ^ 2) = 0 by ring,
      Real.kummerM_zero_right, mul_one, Real.sqrt_eq_rpow,
      ← Real.rpow_mul v.coe_nonneg, one_div_mul_eq_div]

end GaussianAbsoluteMoment

/-! ### Linear Pushforward Helpers for Multivariate Gaussian Measures -/

section LinearPushforwardHelpers

private lemma inner_single_one_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (x : EuclideanSpace ℝ ι) :
    ⟪EuclideanSpace.single i (1 : ℝ), x⟫ = x i := by
  simp [EuclideanSpace.inner_single_left]

private lemma inner_single_toEuclideanLin_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (i j : ι) :
    ⟪EuclideanSpace.single i (1 : ℝ), S.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))⟫ =
      S i j := by
  rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul,
    Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  change (S.mulVec (Pi.single j (1 : ℝ))) i = S i j
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

/-- Pushforward of a multivariate Gaussian measure on `EuclideanSpace ℝ ι` under a pairwise
coordinate difference $x \mapsto x_s - x_{s'}$. -/
theorem map_sub_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hSymm : S.IsSymm)
    (s s' : ι) :
    (multivariateGaussian m S).map (fun x ↦ x s - x s') =
      gaussianReal (m s - m s') (S s s + S s' s' - 2 * S s s').toNNReal := by
  let q : EuclideanSpace ℝ ι := EuclideanSpace.single s 1 - EuclideanSpace.single s' 1
  have hfun : (fun x : EuclideanSpace ℝ ι ↦ x s - x s') = fun x ↦ ⟪q, x⟫ := by
    ext x; simp [q, inner_sub_left, inner_single_one_left]
  have hmean : ⟪q, m⟫ = m s - m s' := by simp [q, inner_sub_left, inner_single_one_left]
  have hquad : ⟪q, S.toEuclideanLin q⟫ = S s s + S s' s' - 2 * S s s' := by
    simp only [q, map_sub, inner_sub_left, inner_sub_right, inner_single_toEuclideanLin_single,
      hSymm.apply s' s]
    ring
  conv_lhs => rw [hfun]
  rw [map_inner_multivariateGaussian m q hS, hmean, hquad]

/-- Pushforward of a multivariate Gaussian measure on `EuclideanSpace ℝ (Grid2D (m + 1))`
under the planar elementary second-difference transformation `pVariationDiff s`. -/
theorem map_pVariationDiff_multivariateGaussian {m : ℕ}
    (μ : EuclideanSpace ℝ (Grid2D (m + 1))) {S : Matrix (Grid2D (m + 1)) (Grid2D (m + 1)) ℝ}
    (hS : S.PosSemidef) (hSymm : S.IsSymm) (s : Grid2D m) :
    (multivariateGaussian μ S).map (pVariationDiff s) =
      gaussianReal (pVariationDiff s μ)
        (S (cell11 s) (cell11 s) + S (cell10 s) (cell10 s) +
          S (cell01 s) (cell01 s) + S (cell00 s) (cell00 s) -
          2 * S (cell11 s) (cell10 s) - 2 * S (cell11 s) (cell01 s) +
          2 * S (cell11 s) (cell00 s) + 2 * S (cell10 s) (cell01 s) -
          2 * S (cell10 s) (cell00 s) - 2 * S (cell01 s) (cell00 s)).toNNReal := by
  let q : EuclideanSpace ℝ (Grid2D (m + 1)) :=
    EuclideanSpace.single (cell11 s) 1 - EuclideanSpace.single (cell10 s) 1 -
      EuclideanSpace.single (cell01 s) 1 + EuclideanSpace.single (cell00 s) 1
  have hfun : pVariationDiff s = fun x ↦ ⟪q, x⟫ := by
    ext x; simp [q, pVariationDiff_apply, inner_add_left, inner_sub_left, inner_single_one_left]
  have hmean : ⟪q, μ⟫ = pVariationDiff s μ := by
    simp [q, pVariationDiff_apply, inner_add_left, inner_sub_left, inner_single_one_left]
  have hquad : ⟪q, S.toEuclideanLin q⟫ =
      S (cell11 s) (cell11 s) + S (cell10 s) (cell10 s) +
        S (cell01 s) (cell01 s) + S (cell00 s) (cell00 s) -
        2 * S (cell11 s) (cell10 s) - 2 * S (cell11 s) (cell01 s) +
        2 * S (cell11 s) (cell00 s) + 2 * S (cell10 s) (cell01 s) -
        2 * S (cell10 s) (cell00 s) - 2 * S (cell01 s) (cell00 s) := by
    simp only [q, map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right,
      inner_sub_right, inner_single_toEuclideanLin_single]
    rw [hSymm.apply (cell10 s) (cell11 s), hSymm.apply (cell01 s) (cell11 s),
      hSymm.apply (cell00 s) (cell11 s), hSymm.apply (cell01 s) (cell10 s),
      hSymm.apply (cell00 s) (cell10 s), hSymm.apply (cell00 s) (cell01 s)]
    ring
  conv_lhs => rw [hfun]
  rw [map_inner_multivariateGaussian μ q hS, hmean, hquad]

/-- Pushforward of a multivariate Gaussian measure on `EuclideanSpace ℝ ι` under the spatial patch
mean `patchMean P`. -/
theorem map_patchMean_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finset ι) (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian m S).map (patchMean P) =
      gaussianReal (patchMean P m)
        (((P.card : ℝ) ^ 2)⁻¹ * ∑ s ∈ P, ∑ s' ∈ P, S s s').toNNReal := by
  let q : EuclideanSpace ℝ ι := (P.card : ℝ)⁻¹ • ∑ s ∈ P, EuclideanSpace.single s (1 : ℝ)
  have hfun : patchMean P = fun x ↦ ⟪q, x⟫ := by
    ext x; simp [q, patchMean_apply, inner_smul_left, sum_inner, inner_single_one_left]
  have hmean : ⟪q, m⟫ = patchMean P m := by
    simp [q, patchMean_apply, inner_smul_left, sum_inner, inner_single_one_left]
  have hquad : ⟪q, S.toEuclideanLin q⟫ =
      ((P.card : ℝ) ^ 2)⁻¹ * ∑ s ∈ P, ∑ s' ∈ P, S s s' := by
    dsimp only [q]
    rw [map_smul, map_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      sum_inner]
    have hsum :
        (∑ s ∈ P, ⟪EuclideanSpace.single s (1 : ℝ),
          ∑ s' ∈ P, S.toEuclideanLin (EuclideanSpace.single s' (1 : ℝ))⟫) =
          ∑ s ∈ P, ∑ s' ∈ P, S s s' := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun s' _ ↦ inner_single_toEuclideanLin_single S s s'
    rw [hsum]
    ring
  conv_lhs => rw [hfun]
  rw [map_inner_multivariateGaussian m q hS, hmean, hquad]

end LinearPushforwardHelpers

/-! ### Closed-Form Variogram Score for Power-Exponential Gaussian Random Fields -/

section VariogramScoreFormulas

/-- Injectivity of the Euclidean grid embedding `gridPoint`. -/
theorem gridPoint_injective {d : ℕ} : Function.Injective (gridPoint (d := d)) := by
  intro s s' h
  have h0 : (s.1 : ℝ) + 1 = (s'.1 : ℝ) + 1 := by
    simpa using congr_fun (congr_arg WithLp.ofLp h) 0
  have h1 : (s.2 : ℝ) + 1 = (s'.2 : ℝ) + 1 := by
    simpa using congr_fun (congr_arg WithLp.ofLp h) 1
  ext
  · exact_mod_cast add_right_cancel h0
  · exact_mod_cast add_right_cancel h1

/-- Nonnegativity of the pairwise difference variance
$2\sigma^2 (1 - \exp(-(\|s - s'\|_2 / \lambda)^\beta))$ for $\lambda > 0$. -/
theorem powerExpPairVar_nonneg {d : ℕ} (σ : ℝ) {lam β : ℝ} (hlam : 0 < lam)
    (s s' : Grid2D d) :
    0 ≤ 2 * σ ^ 2 * (1 - Real.exp (-((‖gridPoint s - gridPoint s'‖ / lam) ^ β))) := by
  have hrpow : 0 ≤ (‖gridPoint s - gridPoint s'‖ / lam) ^ β :=
    Real.rpow_nonneg (div_nonneg (norm_nonneg _) hlam.le) β
  exact mul_nonneg (mul_nonneg zero_le_two (sq_nonneg σ))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hrpow)))

/-- Gaussian law of a pairwise site difference $X_s - X_{s'}$ under the power-exponential Gaussian
random field `powerExpGaussianField μ σ lam β` with general mean vector `μ`. -/
theorem map_sub_powerExpGaussianField {d : ℕ} (μ : EuclideanSpace ℝ (Grid2D d)) (σ : ℝ)
    {lam β : ℝ} (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) (s s' : Grid2D d) :
    (powerExpGaussianField μ σ lam β).map (fun x ↦ x s - x s') =
      gaussianReal (μ s - μ s')
        (.mk (2 * σ ^ 2 * (1 - Real.exp (-((‖gridPoint s - gridPoint s'‖ / lam) ^ β))))
          (powerExpPairVar_nonneg σ hlam s s')) := by
  rw [powerExpGaussianField_def,
    map_sub_multivariateGaussian μ (posSemidef_powerExpCovMatrix d σ hlam hβ₀ hβ₂)
      (isSymm_powerExpCovMatrix d σ lam β) s s']
  have hvar : powerExpCovMatrix d σ lam β s s + powerExpCovMatrix d σ lam β s' s' -
      2 * powerExpCovMatrix d σ lam β s s' =
      2 * σ ^ 2 * (1 - Real.exp (-((‖gridPoint s - gridPoint s'‖ / lam) ^ β))) := by
    rw [powerExpCovMatrix_diag σ lam hβ₀ s, powerExpCovMatrix_diag σ lam hβ₀ s',
      powerExpCovMatrix_apply]; ring
  rw [hvar, Real.toNNReal_of_nonneg (powerExpPairVar_nonneg σ hlam s s')]

/-- Centered Gaussian law of a pairwise site difference $X_s - X_{s'}$ under
`powerExpGaussianField 0 σ lam β`. -/
theorem map_sub_powerExpGaussianField_zero {d : ℕ} (σ : ℝ) {lam β : ℝ}
    (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) (s s' : Grid2D d) :
    (powerExpGaussianField (0 : EuclideanSpace ℝ (Grid2D d)) σ lam β).map
        (fun x ↦ x s - x s') =
      gaussianReal 0
        (.mk (2 * σ ^ 2 * (1 - Real.exp (-((‖gridPoint s - gridPoint s'‖ / lam) ^ β))))
          (powerExpPairVar_nonneg σ hlam s s')) := by
  simpa using map_sub_powerExpGaussianField (0 : EuclideanSpace ℝ (Grid2D d)) σ hlam hβ₀ hβ₂ s s'

/-- Fractional absolute difference moment $\mathbb{E}[|X_s - X_{s'}|^p]$ under
`powerExpGaussianField μ σ lam β` with general mean `μ`, distinct sites $s \neq s'$, $\sigma > 0$,
and $p > 0$. -/
theorem integral_abs_sub_rpow_powerExpGaussianField {d : ℕ}
    (μ : EuclideanSpace ℝ (Grid2D d)) {σ lam β p : ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) (hp : 0 < p)
    {s s' : Grid2D d} (hne : s ≠ s') :
    ∫ x, |x s - x s'| ^ p ∂powerExpGaussianField μ σ lam β =
      (2 * σ ^ 2 * (1 - Real.exp (-((‖gridPoint s - gridPoint s'‖ / lam) ^ β)))) ^ (p / 2) *
        (2 : ℝ) ^ (p / 2) * (Real.Gamma ((p + 1) / 2) / Real.sqrt Real.pi) *
        Real.kummerM (-p / 2) (1 / 2)
          (-(μ s - μ s') ^ 2 /
            (4 * σ ^ 2 * (1 - Real.exp (-((‖gridPoint s - gridPoint s'‖ / lam) ^ β))))) := by
  have hdiff_meas : Measurable (fun x : EuclideanSpace ℝ (Grid2D d) ↦ x s - x s') :=
    ((PiLp.continuous_apply 2 _ s).sub (PiLp.continuous_apply 2 _ s')).measurable
  have habs_meas : Measurable (fun z : ℝ ↦ |z| ^ p) := continuous_abs.measurable.pow_const p
  rw [← integral_map hdiff_meas.aemeasurable habs_meas.aestronglyMeasurable,
    map_sub_powerExpGaussianField μ σ hlam hβ₀ hβ₂ s s']
  set v : ℝ := 2 * σ ^ 2 * (1 - Real.exp (-((‖gridPoint s - gridPoint s'‖ / lam) ^ β)))
  have hrpow_pos : 0 < (‖gridPoint s - gridPoint s'‖ / lam) ^ β :=
    Real.rpow_pos_of_pos (div_pos (norm_sub_pos_iff.mpr (gridPoint_injective.ne hne)) hlam) β
  have hv_pos : 0 < v := mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hσ))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hrpow_pos)))
  have hv_nnreal : NNReal.mk ((Real.sqrt v) ^ 2) (sq_nonneg _) =
      NNReal.mk v (powerExpPairVar_nonneg σ hlam s s') :=
    NNReal.eq (Real.sq_sqrt hv_pos.le)
  rw [← hv_nnreal, integral_abs_rpow_gaussianReal (μ s - μ s') (Real.sqrt_pos.mpr hv_pos)
    (by linarith), Real.sq_sqrt hv_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hv_pos.le,
    one_div_mul_eq_div]
  congr 2; dsimp only [v]; ring

/-- Centered fractional absolute difference moment $\mathbb{E}[|X_s - X_{s'}|^p]$ under
`powerExpGaussianField 0 σ lam β`, valid unconditionally for all grid sites $s, s'$ (including
$s = s'$) and all $\sigma \in \mathbb{R}$. -/
theorem integral_abs_sub_rpow_powerExpGaussianField_zero {d : ℕ} (σ : ℝ)
    {lam β p : ℝ} (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) (hp : 0 < p)
    (s s' : Grid2D d) :
    ∫ x, |x s - x s'| ^ p ∂powerExpGaussianField 0 σ lam β =
      (2 * σ ^ 2 *
          (1 - Real.exp (-((‖gridPoint s - gridPoint s'‖ / lam) ^ β)))) ^ (p / 2) *
        (2 : ℝ) ^ (p / 2) * (Real.Gamma ((p + 1) / 2) / Real.sqrt Real.pi) := by
  have hdiff_meas : Measurable (fun x : EuclideanSpace ℝ (Grid2D d) ↦ x s - x s') :=
    ((PiLp.continuous_apply 2 _ s).sub (PiLp.continuous_apply 2 _ s')).measurable
  have habs_meas : Measurable (fun z : ℝ ↦ |z| ^ p) := continuous_abs.measurable.pow_const p
  rw [← integral_map hdiff_meas.aemeasurable habs_meas.aestronglyMeasurable,
    map_sub_powerExpGaussianField_zero σ hlam hβ₀ hβ₂ s s',
    integral_abs_rpow_gaussianReal_zero_mean _ hp, NNReal.coe_mk]

/-- Factored form $2^p \sigma^p (1 - \exp(-(\|s - s'\|_2 / \lambda)^\beta))^{p / 2}
\frac{\Gamma((p + 1) / 2)}{\sqrt{\pi}}$ of the centered pairwise absolute difference moment for
$\sigma \ge 0$. -/
theorem integral_abs_sub_rpow_powerExpGaussianField_zero_eq_two_rpow {d : ℕ}
    {σ lam β p : ℝ} (hσ : 0 ≤ σ) (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2)
    (hp : 0 < p) (s s' : Grid2D d) :
    ∫ x, |x s - x s'| ^ p ∂powerExpGaussianField 0 σ lam β =
      (2 : ℝ) ^ p * σ ^ p *
        (1 - Real.exp (-((‖gridPoint s - gridPoint s'‖ / lam) ^ β))) ^ (p / 2) *
        (Real.Gamma ((p + 1) / 2) / Real.sqrt Real.pi) := by
  rw [integral_abs_sub_rpow_powerExpGaussianField_zero σ hlam hβ₀ hβ₂ hp s s']
  have h1_nonneg : 0 ≤ 1 - Real.exp (-((‖gridPoint s - gridPoint s'‖ / lam) ^ β)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hlam.le) β)))
  have hσ_rpow : (σ ^ 2) ^ (p / 2) = σ ^ p := by
    rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ]; congr 1; ring
  have h2_rpow : (2 : ℝ) ^ (p / 2) * (2 : ℝ) ^ (p / 2) = (2 : ℝ) ^ p := by
    rw [← Real.rpow_add zero_lt_two, add_halves]
  rw [Real.mul_rpow (mul_nonneg zero_le_two (sq_nonneg σ)) h1_nonneg,
    Real.mul_rpow zero_le_two (sq_nonneg σ), hσ_rpow, ← h2_rpow]
  ring

/-- Closed-form expression for `spatialVariogramScore` under the centered power-exponential
Gaussian random field `powerExpGaussianField 0 σ lam β`. -/
theorem spatialVariogramScore_powerExpGaussianField {d : ℕ} {p : ℝ} (hp : 0 < p)
    (w : Grid2D d → Grid2D d → ℝ) (σ : ℝ) {lam β : ℝ}
    (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2)
    (y : EuclideanSpace ℝ (Grid2D d)) :
    spatialVariogramScore p w (powerExpGaussianField 0 σ lam β) y =
      ∑ s : Grid2D d, ∑ s' : Grid2D d,
        w s s' *
          ((2 * σ ^ 2 *
              (1 - Real.exp (-((‖gridPoint s - gridPoint s'‖ / lam) ^ β)))) ^ (p / 2) *
            (2 : ℝ) ^ (p / 2) * (Real.Gamma ((p + 1) / 2) / Real.sqrt Real.pi) -
            |y s - y s'| ^ p) ^ 2 := by
  rw [spatialVariogramScore_apply]
  simp_rw [integral_abs_sub_rpow_powerExpGaussianField_zero σ hlam hβ₀ hβ₂ hp]

end VariogramScoreFormulas

/-! ### Closed-Form $p$-Variation Score for Power-Exponential Gaussian Random Fields -/

section PVariationScoreFormulas

private lemma norm_toLp_pair (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean distance between `cell11 s` and `cell10 s` equals $1$. -/
@[simp, grind =]
theorem norm_gridPoint_cell11_sub_cell10 {m : ℕ} (s : Grid2D m) :
    ‖gridPoint (cell11 s) - gridPoint (cell10 s)‖ = 1 := by
  rw [gridPoint_sub, norm_toLp_pair]; simp [Fin.val_succ, Fin.val_castSucc]

/-- Euclidean distance between `cell11 s` and `cell01 s` equals $1$. -/
@[simp, grind =]
theorem norm_gridPoint_cell11_sub_cell01 {m : ℕ} (s : Grid2D m) :
    ‖gridPoint (cell11 s) - gridPoint (cell01 s)‖ = 1 := by
  rw [gridPoint_sub, norm_toLp_pair]; simp [Fin.val_succ, Fin.val_castSucc]

/-- Euclidean distance between `cell10 s` and `cell00 s` equals $1$. -/
@[simp, grind =]
theorem norm_gridPoint_cell10_sub_cell00 {m : ℕ} (s : Grid2D m) :
    ‖gridPoint (cell10 s) - gridPoint (cell00 s)‖ = 1 := by
  rw [gridPoint_sub, norm_toLp_pair]; simp [Fin.val_succ, Fin.val_castSucc]

/-- Euclidean distance between `cell01 s` and `cell00 s` equals $1$. -/
@[simp, grind =]
theorem norm_gridPoint_cell01_sub_cell00 {m : ℕ} (s : Grid2D m) :
    ‖gridPoint (cell01 s) - gridPoint (cell00 s)‖ = 1 := by
  rw [gridPoint_sub, norm_toLp_pair]; simp [Fin.val_succ, Fin.val_castSucc]

/-- Diagonal Euclidean distance between `cell11 s` and `cell00 s` equals $\sqrt{2}$. -/
@[simp, grind =]
theorem norm_gridPoint_cell11_sub_cell00 {m : ℕ} (s : Grid2D m) :
    ‖gridPoint (cell11 s) - gridPoint (cell00 s)‖ = Real.sqrt 2 := by
  rw [gridPoint_sub, norm_toLp_pair]
  simp only [cell11_fst, cell00_fst, cell11_snd, cell00_snd, Fin.val_succ, Fin.val_castSucc,
    Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  norm_num

/-- Anti-diagonal Euclidean distance between `cell10 s` and `cell01 s` equals $\sqrt{2}$. -/
@[simp, grind =]
theorem norm_gridPoint_cell10_sub_cell01 {m : ℕ} (s : Grid2D m) :
    ‖gridPoint (cell10 s) - gridPoint (cell01 s)‖ = Real.sqrt 2 := by
  rw [gridPoint_sub, norm_toLp_pair]
  simp only [cell10_fst, cell01_fst, cell10_snd, cell01_snd, Fin.val_succ, Fin.val_castSucc,
    Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  rw [show (s.2 : ℝ) - ((s.2 : ℝ) + 1) = -1 by ring]; norm_num

/-- Variance $4\sigma^2 (1 + \exp(-(\sqrt{2} / \lambda)^\beta) - 2\exp(-(1 / \lambda)^\beta))$ of
the elementary planar second-difference increment `pVariationDiff s` under an isotropic
power-exponential Gaussian random field. -/
noncomputable def pVariationCellVar (σ lam β : ℝ) : ℝ :=
  4 * σ ^ 2 * (1 + Real.exp (-((Real.sqrt 2 / lam) ^ β)) - 2 * Real.exp (-((1 / lam) ^ β)))

/-- Unfolding lemma for `pVariationCellVar`. -/
theorem pVariationCellVar_def (σ lam β : ℝ) :
    pVariationCellVar σ lam β =
      4 * σ ^ 2 * (1 + Real.exp (-((Real.sqrt 2 / lam) ^ β)) - 2 * Real.exp (-((1 / lam) ^ β))) :=
  by rfl

private lemma pVariation_cov_expansion_eq {m : ℕ} (σ lam : ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (s : Grid2D m) :
    let S := powerExpCovMatrix (m + 1) σ lam β
    S (cell11 s) (cell11 s) + S (cell10 s) (cell10 s) +
      S (cell01 s) (cell01 s) + S (cell00 s) (cell00 s) -
      2 * S (cell11 s) (cell10 s) - 2 * S (cell11 s) (cell01 s) +
      2 * S (cell11 s) (cell00 s) + 2 * S (cell10 s) (cell01 s) -
      2 * S (cell10 s) (cell00 s) - 2 * S (cell01 s) (cell00 s) =
    pVariationCellVar σ lam β := by
  dsimp only
  rw [powerExpCovMatrix_diag σ lam hβ₀ (cell11 s), powerExpCovMatrix_diag σ lam hβ₀ (cell10 s),
    powerExpCovMatrix_diag σ lam hβ₀ (cell01 s), powerExpCovMatrix_diag σ lam hβ₀ (cell00 s),
    powerExpCovMatrix_apply, powerExpCovMatrix_apply, powerExpCovMatrix_apply,
    powerExpCovMatrix_apply, powerExpCovMatrix_apply, powerExpCovMatrix_apply,
    norm_gridPoint_cell11_sub_cell10, norm_gridPoint_cell11_sub_cell01,
    norm_gridPoint_cell11_sub_cell00, norm_gridPoint_cell10_sub_cell01,
    norm_gridPoint_cell10_sub_cell00, norm_gridPoint_cell01_sub_cell00, pVariationCellVar_def]
  ring

/-- Nonnegativity of `pVariationCellVar σ lam β` for $\lambda > 0$ and $\beta \in (0, 2]$,
derived from positive semidefiniteness of `powerExpCovMatrix`. -/
theorem pVariationCellVar_nonneg (σ : ℝ) {lam β : ℝ}
    (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) :
    0 ≤ pVariationCellVar σ lam β := by
  let s₀ : Grid2D 1 := (0, 0)
  set S : Matrix (Grid2D (1 + 1)) (Grid2D (1 + 1)) ℝ := powerExpCovMatrix (1 + 1) σ lam β
  let q : EuclideanSpace ℝ (Grid2D (1 + 1)) :=
    EuclideanSpace.single (cell11 s₀) 1 - EuclideanSpace.single (cell10 s₀) 1 -
      EuclideanSpace.single (cell01 s₀) 1 + EuclideanSpace.single (cell00 s₀) 1
  have hpsd := posSemidef_powerExpCovMatrix (1 + 1) σ hlam hβ₀ hβ₂
  have hsymm := isSymm_powerExpCovMatrix (1 + 1) σ lam β
  have hnonneg : 0 ≤ ⟪q, S.toEuclideanLin q⟫ := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply, dotProduct_comm] using hpsd.dotProduct_mulVec_nonneg q.ofLp
  have hquad : ⟪q, S.toEuclideanLin q⟫ = pVariationCellVar σ lam β := by
    rw [← pVariation_cov_expansion_eq σ lam hβ₀ s₀]
    dsimp only [q, S]
    simp only [map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right,
      inner_sub_right, inner_single_toEuclideanLin_single]
    rw [hsymm.apply (cell10 s₀) (cell11 s₀), hsymm.apply (cell01 s₀) (cell11 s₀),
      hsymm.apply (cell00 s₀) (cell11 s₀), hsymm.apply (cell01 s₀) (cell10 s₀),
      hsymm.apply (cell00 s₀) (cell10 s₀), hsymm.apply (cell00 s₀) (cell01 s₀)]
    ring
  rwa [hquad] at hnonneg

/-- Gaussian law of the elementary second-difference increment `pVariationDiff s` under
`powerExpGaussianField μ σ lam β` with general mean vector `μ`. -/
theorem map_pVariationDiff_powerExpGaussianField {m : ℕ}
    (μ : EuclideanSpace ℝ (Grid2D (m + 1))) (σ : ℝ) {lam β : ℝ}
    (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) (s : Grid2D m) :
    (powerExpGaussianField μ σ lam β).map (pVariationDiff s) =
      gaussianReal (μ (cell11 s) - μ (cell10 s) - μ (cell01 s) + μ (cell00 s))
        (.mk (pVariationCellVar σ lam β) (pVariationCellVar_nonneg σ hlam hβ₀ hβ₂)) := by
  rw [powerExpGaussianField_def,
    map_pVariationDiff_multivariateGaussian μ
      (posSemidef_powerExpCovMatrix (m + 1) σ hlam hβ₀ hβ₂)
      (isSymm_powerExpCovMatrix (m + 1) σ lam β) s,
    pVariationDiff_apply, pVariation_cov_expansion_eq σ lam hβ₀ s,
    Real.toNNReal_of_nonneg (pVariationCellVar_nonneg σ hlam hβ₀ hβ₂)]

/-- Centered Gaussian law of `pVariationDiff s` under `powerExpGaussianField 0 σ lam β`. -/
theorem map_pVariationDiff_powerExpGaussianField_zero {m : ℕ} (σ : ℝ) {lam β : ℝ}
    (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) (s : Grid2D m) :
    (powerExpGaussianField (0 : EuclideanSpace ℝ (Grid2D (m + 1))) σ lam β).map
        (pVariationDiff s) =
      gaussianReal 0
        (.mk (pVariationCellVar σ lam β) (pVariationCellVar_nonneg σ hlam hβ₀ hβ₂)) := by
  simpa using map_pVariationDiff_powerExpGaussianField
    (0 : EuclideanSpace ℝ (Grid2D (m + 1))) σ hlam hβ₀ hβ₂ s

/-- Closed-form expectation $\mathbb{E}[T_{p\text{-var}, \bm{s}}(\bm{X})]$ under the centered
power-exponential Gaussian random field `powerExpGaussianField 0 σ lam β`. -/
theorem integral_pVariationTransform_powerExpGaussianField {m : ℕ} (σ : ℝ)
    {lam β p : ℝ} (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) (hp : 0 < p)
    (s : Grid2D m) :
    ∫ x, pVariationTransform p s x ∂powerExpGaussianField 0 σ lam β =
      (4 * σ ^ 2 *
          (1 + Real.exp (-((Real.sqrt 2 / lam) ^ β)) - 2 * Real.exp (-((1 / lam) ^ β)))) ^
        (p / 2) * (2 : ℝ) ^ (p / 2) * (Real.Gamma ((p + 1) / 2) / Real.sqrt Real.pi) := by
  have heq : pVariationTransform p s = fun x ↦ |pVariationDiff s x| ^ p :=
    funext (pVariationTransform_def p s)
  have habs_meas : Measurable (fun z : ℝ ↦ |z| ^ p) := continuous_abs.measurable.pow_const p
  rw [heq, ← integral_map (continuous_pVariationDiff s).measurable.aemeasurable
      habs_meas.aestronglyMeasurable,
    map_pVariationDiff_powerExpGaussianField_zero σ hlam hβ₀ hβ₂ s,
    integral_abs_rpow_gaussianReal_zero_mean _ hp, NNReal.coe_mk, pVariationCellVar_def]

/-- Closed-form expression for `pVariationScore` under the centered power-exponential Gaussian
random field `powerExpGaussianField 0 σ lam β`. -/
theorem pVariationScore_powerExpGaussianField {m : ℕ} {p : ℝ} (hp : 0 < p)
    (w : Grid2D m → ℝ) (σ : ℝ) {lam β : ℝ}
    (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2)
    (y : EuclideanSpace ℝ (Grid2D (m + 1))) :
    pVariationScore p w (powerExpGaussianField 0 σ lam β) y =
      ∑ s : Grid2D m,
        w s *
          ((4 * σ ^ 2 *
              (1 + Real.exp (-((Real.sqrt 2 / lam) ^ β)) -
                2 * Real.exp (-((1 / lam) ^ β)))) ^ (p / 2) *
            (2 : ℝ) ^ (p / 2) * (Real.Gamma ((p + 1) / 2) / Real.sqrt Real.pi) -
            |y (cell11 s) - y (cell10 s) - y (cell01 s) + y (cell00 s)| ^ p) ^ 2 := by
  rw [pVariationScore_apply]
  simp_rw [integral_pVariationTransform_powerExpGaussianField σ hlam hβ₀ hβ₂ hp,
    pVariationTransform_apply]

end PVariationScoreFormulas

/-! ### Closed-Form CRPS of Spatial Mean and Patch-Mean Normalization Counterexample -/

section CRPSSpatialMeanFormulas

/-- Normalized mean $\mu_P = \frac{1}{|P|} \sum_{s \in P} \mu_s$ of the spatial patch mean
$\mathrm{mean}_P(\bm{X})$ under a predictive field with mean vector $\bm{\mu}$. -/
noncomputable def patchMeanGaussianMean {ι : Type*} (P : Finset ι)
    (μ : EuclideanSpace ℝ ι) : ℝ :=
  (P.card : ℝ)⁻¹ * ∑ s ∈ P, μ s

/-- Unfolding lemma for `patchMeanGaussianMean`. -/
theorem patchMeanGaussianMean_def {ι : Type*} (P : Finset ι) (μ : EuclideanSpace ℝ ι) :
    patchMeanGaussianMean P μ = (P.card : ℝ)⁻¹ * ∑ s ∈ P, μ s := by rfl

/-- Pointwise evaluation of `patchMeanGaussianMean`. -/
@[simp, grind =]
theorem patchMeanGaussianMean_apply {ι : Type*} (P : Finset ι) (μ : EuclideanSpace ℝ ι) :
    patchMeanGaussianMean P μ = (P.card : ℝ)⁻¹ * ∑ s ∈ P, μ s := by rfl

/-- Unnormalized patch sum $\sum_{s \in P} \mu_s$ omitting the reciprocal patch-cardinality
factor $|P|^{-1}$. -/
noncomputable def literalLine1229Mean {ι : Type*} (P : Finset ι)
    (μ : EuclideanSpace ℝ ι) : ℝ :=
  ∑ s ∈ P, μ s

/-- Unfolding lemma for `literalLine1229Mean`. -/
theorem literalLine1229Mean_def {ι : Type*} (P : Finset ι) (μ : EuclideanSpace ℝ ι) :
    literalLine1229Mean P μ = ∑ s ∈ P, μ s := by rfl

/-- Pointwise evaluation of `literalLine1229Mean`. -/
@[simp, grind =]
theorem literalLine1229Mean_apply {ι : Type*} (P : Finset ι) (μ : EuclideanSpace ℝ ι) :
    literalLine1229Mean P μ = ∑ s ∈ P, μ s := by rfl

/-- When $\bm{\mu} = 0$, `patchMeanGaussianMean` and `literalLine1229Mean` both vanish. -/
theorem patchMeanGaussianMean_zero_eq_literalLine1229Mean {ι : Type*} (P : Finset ι) :
    patchMeanGaussianMean P (0 : EuclideanSpace ℝ ι) =
      literalLine1229Mean P (0 : EuclideanSpace ℝ ι) := by simp

/-- Variance $\sigma_P^2 = \frac{\sigma^2}{|P|^2} \sum_{s, s' \in P}
\exp(-(\|s - s'\|_2 / \lambda)^\beta)$ of the spatial patch mean $\mathrm{mean}_P(\bm{X})$ under
`powerExpGaussianField`. -/
noncomputable def patchMeanPowerExpVar {d : ℕ} (P : Finset (Grid2D d))
    (σ lam β : ℝ) : ℝ :=
  (σ ^ 2 / (P.card : ℝ) ^ 2) *
    ∑ s ∈ P, ∑ s' ∈ P, Real.exp (-((‖gridPoint s - gridPoint s'‖ / lam) ^ β))

/-- Unfolding lemma for `patchMeanPowerExpVar`. -/
theorem patchMeanPowerExpVar_def {d : ℕ} (P : Finset (Grid2D d)) (σ lam β : ℝ) :
    patchMeanPowerExpVar P σ lam β =
      (σ ^ 2 / (P.card : ℝ) ^ 2) *
        ∑ s ∈ P, ∑ s' ∈ P, Real.exp (-((‖gridPoint s - gridPoint s'‖ / lam) ^ β)) := by rfl

/-- Pointwise evaluation of `patchMeanPowerExpVar`. -/
@[simp, grind =]
theorem patchMeanPowerExpVar_apply {d : ℕ} (P : Finset (Grid2D d)) (σ lam β : ℝ) :
    patchMeanPowerExpVar P σ lam β =
      (σ ^ 2 / (P.card : ℝ) ^ 2) *
        ∑ s ∈ P, ∑ s' ∈ P, Real.exp (-((‖gridPoint s - gridPoint s'‖ / lam) ^ β)) := by rfl

/-- Nonnegativity of `patchMeanPowerExpVar P σ lam β`. -/
theorem patchMeanPowerExpVar_nonneg {d : ℕ} (P : Finset (Grid2D d)) (σ lam β : ℝ) :
    0 ≤ patchMeanPowerExpVar P σ lam β := by
  rw [patchMeanPowerExpVar_def]
  exact mul_nonneg (div_nonneg (sq_nonneg σ) (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- Gaussian pushforward law of `patchMean P` over a nonempty patch $P$ under
`powerExpGaussianField μ σ lam β`. -/
theorem map_patchMean_powerExpGaussianField {d : ℕ} {P : Finset (Grid2D d)} (hP : P.Nonempty)
    (μ : EuclideanSpace ℝ (Grid2D d)) (σ : ℝ) {lam β : ℝ}
    (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) :
    (powerExpGaussianField μ σ lam β).map (patchMean P) =
      gaussianReal (patchMeanGaussianMean P μ)
        (.mk (patchMeanPowerExpVar P σ lam β) (patchMeanPowerExpVar_nonneg P σ lam β)) := by
  have hcard_ne : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.card_pos.ne'
  rw [powerExpGaussianField_def,
    map_patchMean_multivariateGaussian P μ (posSemidef_powerExpCovMatrix d σ hlam hβ₀ hβ₂),
    patchMean_apply, ← patchMeanGaussianMean_def]
  have hvar : (((P.card : ℝ) ^ 2)⁻¹ *
      ∑ s ∈ P, ∑ s' ∈ P, powerExpCovMatrix d σ lam β s s') =
      patchMeanPowerExpVar P σ lam β := by
    rw [patchMeanPowerExpVar_def]
    simp_rw [powerExpCovMatrix_apply, ← Finset.mul_sum]
    field_simp [hcard_ne]
  rw [hvar, Real.toNNReal_of_nonneg (patchMeanPowerExpVar_nonneg P σ lam β)]

/-- Closed-form expression for `crpsSpatialMean` over nonempty spatial patches under
`powerExpGaussianField μ σ lam β`. -/
theorem crpsSpatialMean_powerExpGaussianField {d : ℕ}
    {patches : Finset (Finset (Grid2D d))} (hpatches : ∀ P ∈ patches, P.Nonempty)
    (w : Finset (Grid2D d) → ℝ) (μ : EuclideanSpace ℝ (Grid2D d)) (σ : ℝ) {lam β : ℝ}
    (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2)
    (y : EuclideanSpace ℝ (Grid2D d)) :
    crpsSpatialMean patches w (powerExpGaussianField μ σ lam β) y =
      ∑ P ∈ patches,
        w P *
          Statistics.crps
            (gaussianReal (patchMeanGaussianMean P μ)
              (.mk (patchMeanPowerExpVar P σ lam β) (patchMeanPowerExpVar_nonneg P σ lam β)))
            (patchMean P y) := by
  rw [crpsSpatialMean_apply]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  rw [transformScoringRule_apply,
    map_patchMean_powerExpGaussianField (hpatches P hP) μ σ hlam hβ₀ hβ₂]

/-- Counterexample on `Grid2D 20` with parameters $\sigma_0 = 1$, $\lambda_0 = 3$, $\beta_0 = 1$,
a $2 \times 2$ square patch $P$ of cardinality $|P| = 4$, and constant nonzero mean
$\mu_s = 255 / 1000$, showing that the pushforward law of `patchMean P` under
`powerExpGaussianField μ 1 3 1` does not equal the Gaussian measure with unnormalized mean
`literalLine1229Mean P μ`. -/
theorem exists_patchMean_line1229_missing_inv_card_counterexample :
    ∃ (P : Finset (Grid2D 20)) (μ : EuclideanSpace ℝ (Grid2D 20)),
      P.Nonempty ∧
      P.card = 4 ∧
      (∀ s : Grid2D 20, μ s = 255 / 1000) ∧
      (powerExpGaussianField μ 1 3 1).map (patchMean P) ≠
        gaussianReal (literalLine1229Mean P μ)
          (.mk (patchMeanPowerExpVar P 1 3 1) (patchMeanPowerExpVar_nonneg P 1 3 1)) := by
  let s₀ : Grid2D 19 := (0, 0)
  let P : Finset (Grid2D 20) := {cell00 s₀, cell10 s₀, cell01 s₀, cell11 s₀}
  let μ : EuclideanSpace ℝ (Grid2D 20) := WithLp.toLp 2 (fun _ ↦ (255 / 1000 : ℝ))
  have hP_nonempty : P.Nonempty := ⟨cell00 s₀, by simp [P]⟩
  have hP_card : P.card = 4 := by
    dsimp only [P, s₀]
    rw [cell00_def, cell10_def, cell01_def, cell11_def]
    decide
  refine ⟨P, μ, hP_nonempty, hP_card, fun _ ↦ rfl, ?_⟩
  rw [map_patchMean_powerExpGaussianField hP_nonempty μ 1
      (by norm_num) (by norm_num) (by norm_num),
    ne_eq, gaussianReal_ext_iff]
  rintro ⟨hmean, -⟩
  have hμs : ∀ s, μ s = 255 / 1000 := fun _ ↦ rfl
  have h1 : patchMeanGaussianMean P μ = 255 / 1000 := by
    rw [patchMeanGaussianMean_def]
    simp_rw [hμs]
    rw [Finset.sum_const, nsmul_eq_mul, hP_card]
    norm_num
  have h2 : literalLine1229Mean P μ = 1020 / 1000 := by
    rw [literalLine1229Mean_def]
    simp_rw [hμs]
    rw [Finset.sum_const, nsmul_eq_mul, hP_card]
    norm_num
  rw [h1, h2] at hmean
  norm_num at hmean

end CRPSSpatialMeanFormulas

end Papers.arxiv_2407_00650
