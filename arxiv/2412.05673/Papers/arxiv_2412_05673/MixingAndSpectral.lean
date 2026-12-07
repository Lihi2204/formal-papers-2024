module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Kshitij Khare,
   George Michailidis, "A generalized Bayesian approach for high-dimensional robust regression
   with serially correlated errors and predictors", arXiv:2412.05673 (v3),
   https://arxiv.org/abs/2412.05673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Ergodic.StationaryProcess
public import PaperLib.Statistics.TimeSeries.MixingMoments
public import Papers.arxiv_2412_05673.Assumptions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import PaperLib.Statistics.TimeSeries.MixingCovariance
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Error Mixing Bridges and Block-Toeplitz Spectral Bounds

Boundedness, Lipschitz continuity, mixing bridges, Chebyshev concentration for the Gaussian
curvature expectation `sphCurvatureExpectation`, and spectral bounds on `blockToeplitzCov` and
`projTimeCov` for `arXiv:2412.05673v3`:

1. Positivity, upper bound, antitonicity, continuity, measurability, and Lipschitz regularity of
   `sphCurvatureExpectation` and $(1 + a + c w^2)^{-3/2} w^2$.
2. Automatic `ErrorUniformNonDegenerate` bridges (`prefixProcess` and `AssumptionA5`),
   `AssumptionB3 → AssumptionA3`, variance bound `Var[∑ g(ε_i)] ≤ n * K_ε`, and Chebyshev
   concentration for the empirical mean of `sphCurvatureExpectation`.
3. Spectral bounds on `blockToeplitzCov` and Gaussian law / operator-norm / lower eigenvalue
   bounds for `projTimeCov`.

## Main declarations

* `Papers.arxiv_2412_05673.sphCurvatureExpectation_pos`,
  `Papers.arxiv_2412_05673.sphCurvatureExpectation_le`,
  `Papers.arxiv_2412_05673.sphCurvatureExpectation_le_of_abs_le`,
  `Papers.arxiv_2412_05673.continuous_sphCurvatureExpectation`,
  `Papers.arxiv_2412_05673.lipschitzWith_rpow_neg_three_halves_mul_sq`
* `Papers.arxiv_2412_05673.errorUniformNonDegenerate_of_prefixProcess`,
  `Papers.arxiv_2412_05673.errorUniformNonDegenerate_of_assumptionA5`,
  `Papers.arxiv_2412_05673.isFiniteStationary_prefixProcess`,
  `Papers.arxiv_2412_05673.assumptionB3_prefixProcess_of_summable_alphaMixing`,
  `Papers.arxiv_2412_05673.assumptionB3_implies_assumptionA3`,
  `Papers.arxiv_2412_05673.variance_sum_sphCurvatureExpectation_le`,
  `Papers.arxiv_2412_05673.measureReal_abs_mean_sphCurvatureExpectation_sub_ge_le`
* `Papers.arxiv_2412_05673.projTimeCov`,
  `Papers.arxiv_2412_05673.norm_blockToeplitzCov_le`,
  `Papers.arxiv_2412_05673.hasLaw_and_norm_projTimeCov`,
  `Papers.arxiv_2412_05673.posSemidef_projTimeCov_sub_smul_one`

## Source correspondence

* `paper_arxiv.tex` (`arXiv:2412.05673v3`):
  Section 3.1 (lines 402–413, 471–473) and Supplement Section S.3 (lines 1264–1348, 1420–1453,
  1570–1583, 1665–1675).

## Formalization Notes

See `README.md#formalization-notes` for notes on `ErrorUniformNonDegenerate`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_05673

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
  RealInnerProductSpace Topology

/-! ### 1. Curvature expectation, Lipschitz bound, and mixing bridges -/

/-- Boundedness and positivity $0 \le (1 + x^2 + \kappa_1^{-1} z^2)^{-3/2} z^2 \le \kappa_1$ for
`0 < κ₁`. -/
theorem curvIntegrand_bounds {κ₁ : ℝ} (hκ₁ : 0 < κ₁) (x z : ℝ) :
    0 ≤ (1 + x ^ 2 + κ₁⁻¹ * z ^ 2) ^ (-(3 / 2 : ℝ)) * z ^ 2 ∧
      (1 + x ^ 2 + κ₁⁻¹ * z ^ 2) ^ (-(3 / 2 : ℝ)) * z ^ 2 ≤ κ₁ := by
  set b : ℝ := 1 + x ^ 2 + κ₁⁻¹ * z ^ 2
  have hkz : 0 ≤ κ₁⁻¹ * z ^ 2 := mul_nonneg (inv_nonneg.mpr hκ₁.le) (sq_nonneg z)
  have hb1 : 1 ≤ b := by dsimp [b]; nlinarith [sq_nonneg x]
  have hb0 : 0 < b := by positivity
  refine ⟨mul_nonneg (rpow_nonneg hb0.le _) (sq_nonneg z),
    (mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le hb1 (by norm_num)).trans_eq
      (rpow_neg_one b)) (sq_nonneg z)).trans ((inv_mul_le_iff₀ hb0).mpr ?_)⟩
  have h1 : 0 ≤ κ₁ * (1 + x ^ 2) := by positivity
  have h2 : κ₁ * (κ₁⁻¹ * z ^ 2) = z ^ 2 := by field_simp
  dsimp [b]; linarith

private lemma integrable_curvIntegrand {κ₁ : ℝ} (hκ₁ : 0 < κ₁) (x : ℝ) :
    Integrable (fun z : ℝ ↦ (1 + x ^ 2 + κ₁⁻¹ * z ^ 2) ^ (-(3 / 2 : ℝ)) * z ^ 2)
      (gaussianReal 0 1) :=
  Integrable.of_bound (((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).mul
    (continuous_pow 2)).aestronglyMeasurable) κ₁ (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (curvIntegrand_bounds hκ₁ x z).1]
      exact (curvIntegrand_bounds hκ₁ x z).2)

/-- For `0 < κ₁`, `sphCurvatureExpectation κ₁ x` is strictly positive at every `x : ℝ`. -/
theorem sphCurvatureExpectation_pos {κ₁ : ℝ} (hκ₁ : 0 < κ₁) (x : ℝ) :
    0 < sphCurvatureExpectation κ₁ x := by
  rw [sphCurvatureExpectation_def, integral_pos_iff_support_of_nonneg
    (fun z ↦ (curvIntegrand_bounds hκ₁ x z).1) (integrable_curvIntegrand hκ₁ x)]
  have hsupp : (Function.support fun z : ℝ ↦
      (1 + x ^ 2 + κ₁⁻¹ * z ^ 2) ^ (-(3 / 2 : ℝ)) * z ^ 2) = ({0} : Set ℝ)ᶜ := by
    ext z; simp [(rpow_pos_of_pos (by positivity : 0 < 1 + x ^ 2 + κ₁⁻¹ * z ^ 2) _).ne']
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [hsupp, pos_iff_ne_zero, measure_compl (measurableSet_singleton (0 : ℝ)) (measure_ne_top _ _)]
  simp

/-- For `0 < κ₁`, `sphCurvatureExpectation κ₁ x ≤ κ₁` for all `x : ℝ`. -/
theorem sphCurvatureExpectation_le {κ₁ : ℝ} (hκ₁ : 0 < κ₁) (x : ℝ) :
    sphCurvatureExpectation κ₁ x ≤ κ₁ := by
  rw [sphCurvatureExpectation_def]
  exact (integral_mono (integrable_curvIntegrand hκ₁ x) (integrable_const κ₁)
    fun z ↦ (curvIntegrand_bounds hκ₁ x z).2).trans_eq (by simp)

/-- Radial antitonicity of `sphCurvatureExpectation κ₁` for `0 < κ₁`. -/
theorem sphCurvatureExpectation_le_of_abs_le {κ₁ x y : ℝ} (hκ₁ : 0 < κ₁) (hxy : |x| ≤ |y|) :
    sphCurvatureExpectation κ₁ y ≤ sphCurvatureExpectation κ₁ x := by
  have hsq : x ^ 2 ≤ y ^ 2 := sq_le_sq.mpr hxy
  rw [sphCurvatureExpectation_def, sphCurvatureExpectation_def]
  exact integral_mono (integrable_curvIntegrand hκ₁ y) (integrable_curvIntegrand hκ₁ x) fun z ↦
    mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num))
      (sq_nonneg z)

/-- Continuity of `sphCurvatureExpectation κ₁` for `0 < κ₁`. -/
theorem continuous_sphCurvatureExpectation {κ₁ : ℝ} (hκ₁ : 0 < κ₁) :
    Continuous (sphCurvatureExpectation κ₁) := by
  rw [show sphCurvatureExpectation κ₁ = fun x : ℝ ↦
      ∫ z : ℝ, (1 + x ^ 2 + κ₁⁻¹ * z ^ 2) ^ (-(3 / 2 : ℝ)) * z ^ 2 ∂gaussianReal 0 1 from
    funext fun x ↦ sphCurvatureExpectation_def κ₁ x]
  refine continuous_of_dominated (fun x ↦ (integrable_curvIntegrand hκ₁ x).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (curvIntegrand_bounds hκ₁ x z).1]
      exact (curvIntegrand_bounds hκ₁ x z).2)
    (integrable_const κ₁) (ae_of_all _ fun _ ↦
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).mul continuous_const)

/-- Measurability of `sphCurvatureExpectation κ₁` for `0 < κ₁`. -/
theorem measurable_sphCurvatureExpectation {κ₁ : ℝ} (hκ₁ : 0 < κ₁) :
    Measurable (sphCurvatureExpectation κ₁) :=
  (continuous_sphCurvatureExpectation hκ₁).measurable

/-- Global `5`-Lipschitz continuity of $t \mapsto (1 + a + t^2)^{-3/2} t^2$ for `0 ≤ a`. -/
theorem lipschitzWith_rpow_neg_three_halves_mul_sq_one {a : ℝ} (ha : 0 ≤ a) :
    LipschitzWith 5 (fun t : ℝ ↦ (1 + a + t ^ 2) ^ (-(3 / 2 : ℝ)) * t ^ 2) := by
  have hderiv (t : ℝ) : HasDerivAt (fun u : ℝ ↦ (1 + a + u ^ 2) ^ (-(3 / 2 : ℝ)) * u ^ 2)
      ((-(3 / 2 : ℝ) * (1 + a + t ^ 2) ^ (-(5 / 2 : ℝ)) * (2 * t)) * t ^ 2 +
        (1 + a + t ^ 2) ^ (-(3 / 2 : ℝ)) * (2 * t)) t := by
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hq : HasDerivAt (fun u : ℝ ↦ 1 + a + u ^ 2) (2 * t) t := by
      simpa using hp.const_add (1 + a)
    convert (HasDerivAt.rpow_const hq (p := -(3 / 2 : ℝ)) (Or.inl (by positivity))).mul hp using 1
    rw [show (-(3 / 2 : ℝ) - 1 : ℝ) = -(5 / 2 : ℝ) by norm_num]; ring
  refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hderiv t).differentiableAt) fun t ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hderiv t).deriv]
  set b : ℝ := 1 + a + t ^ 2; have hb1 : 1 ≤ b := by dsimp [b]; nlinarith
  have hb0 : 0 < b := by positivity
  have ht_le : |t| ≤ b ^ (3 / 2 : ℝ) := by
    rw [← sqrt_sq_eq_abs, sqrt_eq_rpow]
    exact (rpow_le_rpow (sq_nonneg t) (by dsimp [b]; linarith) (by norm_num)).trans
      (rpow_le_rpow_of_exponent_le hb1 (by norm_num))
  have ht3_le : |t| ^ 3 ≤ b ^ (5 / 2 : ℝ) := by
    rw [← sqrt_sq_eq_abs, sqrt_eq_rpow, ← rpow_natCast _ 3, ← rpow_mul (sq_nonneg t),
      show (1 / 2 : ℝ) * (3 : ℕ) = 3 / 2 by norm_num]
    exact (rpow_le_rpow (sq_nonneg t) (by dsimp [b]; linarith) (by norm_num)).trans
      (rpow_le_rpow_of_exponent_le hb1 (by norm_num))
  have h1 : |b ^ (-(3 / 2 : ℝ)) * (2 * t)| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos hb0 _), abs_of_pos two_pos, rpow_neg hb0.le,
      show (b ^ (3 / 2 : ℝ))⁻¹ * (2 * |t|) = 2 * (|t| / b ^ (3 / 2 : ℝ)) by ring]
    linarith [(div_le_one (rpow_pos_of_pos hb0 _)).mpr ht_le]
  have h2 : |(-(3 / 2 : ℝ) * b ^ (-(5 / 2 : ℝ)) * (2 * t)) * t ^ 2| ≤ 3 := by
    rw [show (-(3 / 2 : ℝ) * b ^ (-(5 / 2 : ℝ)) * (2 * t)) * t ^ 2 =
        -(3 * (t ^ 3 * b ^ (-(5 / 2 : ℝ)))) by ring, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul, abs_pow,
      abs_of_pos (rpow_pos_of_pos hb0 _), rpow_neg hb0.le, ← div_eq_mul_inv]
    linarith [(div_le_one (rpow_pos_of_pos hb0 _)).mpr ht3_le]
  exact (abs_add_le _ _).trans ((add_le_add h2 h1).trans_eq (by norm_num))

/-- Global `(5 / √c)`-Lipschitz continuity of $w \mapsto (1 + a + c w^2)^{-3/2} w^2$. -/
theorem lipschitzWith_rpow_neg_three_halves_mul_sq {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    LipschitzWith (5 / Real.sqrt c).toNNReal
      (fun w : ℝ ↦ (1 + a + c * w ^ 2) ^ (-(3 / 2 : ℝ)) * w ^ 2) := by
  have hsc : 0 < sqrt c := sqrt_pos.mpr hc
  have hbase := lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_rpow_neg_three_halves_mul_sq_one ha)
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  have hrew (w : ℝ) : (1 + a + c * w ^ 2) ^ (-(3 / 2 : ℝ)) * w ^ 2 =
      c⁻¹ * ((1 + a + (sqrt c * w) ^ 2) ^ (-(3 / 2 : ℝ)) * (sqrt c * w) ^ 2) := by
    rw [mul_pow, sq_sqrt hc.le, ← mul_assoc, mul_comm c⁻¹, mul_assoc, inv_mul_cancel_left₀ hc.ne']
  rw [hrew x, hrew y, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc), ← Real.dist_eq]
  refine (mul_le_mul_of_nonneg_left (by simpa using hbase (sqrt c * x) (sqrt c * y))
    (inv_nonneg.mpr hc.le)).trans_eq ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hsc,
    ← Real.dist_eq]; field_simp [hsc.ne', hc.ne']; rw [sq_sqrt hc.le]

/-- Automatic `ErrorUniformNonDegenerate` for `prefixProcess ε₀` of a single error sequence. -/
theorem errorUniformNonDegenerate_of_prefixProcess {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {ε₀ : ℕ → Ω → ℝ} {κ₁ : ℝ}
    (hκ₁ : 0 < κ₁) (hε₀ : Measurable (ε₀ 0)) :
    ErrorUniformNonDegenerate P₀ (prefixProcess ε₀) κ₁ := by
  rw [errorUniformNonDegenerate_def]
  have hint : Integrable (fun ω ↦ sphCurvatureExpectation κ₁ (ε₀ 0 ω)) P₀ :=
    Integrable.of_bound ((measurable_sphCurvatureExpectation hκ₁).comp hε₀).aestronglyMeasurable κ₁
      (ae_of_all _ fun _ ↦ (Real.norm_of_nonneg (sphCurvatureExpectation_pos hκ₁ _).le).trans_le
        (sphCurvatureExpectation_le hκ₁ _))
  have hpos : 0 < ∫ ω, sphCurvatureExpectation κ₁ (ε₀ 0 ω) ∂P₀ := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (sphCurvatureExpectation_pos hκ₁ _).le) hint,
      show Function.support (fun ω ↦ sphCurvatureExpectation κ₁ (ε₀ 0 ω)) = Set.univ from
        Set.eq_univ_of_forall fun ω ↦ (sphCurvatureExpectation_pos hκ₁ (ε₀ 0 ω)).ne']; simp
  exact ⟨_, hpos, fun _ _ ↦ by simp⟩

/-- Automatic `ErrorUniformNonDegenerate` under the uniform first-moment bound of `AssumptionA5`. -/
theorem errorUniformNonDegenerate_of_assumptionA5 {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {p : ℕ → ℕ} {α τ_sq : ℕ → ℝ}
    {β₀ : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₃ : ℝ}
    (hκ₁ : 0 < κ₁) (hA5 : AssumptionA5 P₀ α τ_sq β₀ ε Γ κ₃) :
    ErrorUniformNonDegenerate P₀ ε κ₁ := by
  rw [assumptionA5_def] at hA5; rcases hA5 with ⟨_, ⟨hint, M_ε, hM_nn, hM_bd⟩, _⟩
  rw [errorUniformNonDegenerate_def]
  set B : ℝ := 2 * M_ε + 1; have hB : 0 < B := by positivity
  set c₀ : ℝ := sphCurvatureExpectation κ₁ B; have hc₀ : 0 < c₀ := sphCurvatureExpectation_pos hκ₁ B
  refine ⟨c₀ / 2, half_pos hc₀, fun n hn ↦ ?_⟩
  have hε := hint n hn
  have hg_int : Integrable (fun ω ↦ sphCurvatureExpectation κ₁ (ε n ⟨0, hn⟩ ω)) P₀ :=
    Integrable.of_bound ((continuous_sphCurvatureExpectation hκ₁).comp_aestronglyMeasurable
      hε.aestronglyMeasurable) κ₁ (ae_of_all _ fun _ ↦
        (Real.norm_of_nonneg (sphCurvatureExpectation_pos hκ₁ _).le).trans_le
          (sphCurvatureExpectation_le hκ₁ _))
  have hpwise (ω : Ω) :
      c₀ * (1 - B⁻¹ * |ε n ⟨0, hn⟩ ω|) ≤ sphCurvatureExpectation κ₁ (ε n ⟨0, hn⟩ ω) := by
    rcases le_or_gt |ε n ⟨0, hn⟩ ω| B with hle | hgt
    · exact (mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ B⁻¹ * |ε n ⟨0, hn⟩ ω| by positivity])
        hc₀.le).trans ((mul_one c₀).trans_le (sphCurvatureExpectation_le_of_abs_le hκ₁
          (by rwa [abs_of_pos hB])))
    · have : 1 < B⁻¹ * |ε n ⟨0, hn⟩ ω| := (one_lt_inv_mul₀ hB).mpr hgt
      have hpos_g := (sphCurvatureExpectation_pos hκ₁ (ε n ⟨0, hn⟩ ω)).le
      exact (mul_neg_of_pos_of_neg hc₀ (by linarith)).le.trans hpos_g
  have hle := integral_mono (((integrable_const (1 : ℝ)).sub (hε.abs.const_mul B⁻¹)).const_mul c₀)
    hg_int hpwise
  have hsub : ∫ ω, (1 - B⁻¹ * |ε n ⟨0, hn⟩ ω|) ∂P₀ = 1 - B⁻¹ * ∫ ω, |ε n ⟨0, hn⟩ ω| ∂P₀ := by
    rw [integral_sub (integrable_const 1) (hε.abs.const_mul B⁻¹), integral_const, smul_eq_mul,
      probReal_univ, one_mul, integral_const_mul]
  rw [integral_const_mul] at hle
  change c₀ * ∫ ω, (1 - B⁻¹ * |ε n ⟨0, hn⟩ ω|) ∂P₀ ≤ _ at hle; rw [hsub] at hle
  have hBM : B⁻¹ * ∫ ω, |ε n ⟨0, hn⟩ ω| ∂P₀ ≤ 1 / 2 := by
    rw [inv_mul_le_iff₀ hB]; dsimp [B]; linarith [hM_bd n hn]
  nlinarith

private lemma memLp_sphCurv {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    [IsProbabilityMeasure P₀] {κ₁ : ℝ} (hκ₁ : 0 < κ₁) {W : Ω → ℝ} (hW : Measurable W) :
    MemLp (fun ω ↦ sphCurvatureExpectation κ₁ (W ω)) 2 P₀ :=
  MemLp.of_bound ((measurable_sphCurvatureExpectation hκ₁).comp hW).aestronglyMeasurable κ₁
    (ae_of_all _ fun _ ↦ (Real.norm_of_nonneg (sphCurvatureExpectation_pos hκ₁ _).le).trans_le
      (sphCurvatureExpectation_le hκ₁ _))

private lemma abs_cov_sphCurv_le {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {κ₁ : ℝ} (hκ₁ : 0 < κ₁) {U V : Ω → ℝ}
    (hU : Measurable U) (hV : Measurable V) :
    |cov[fun ω ↦ sphCurvatureExpectation κ₁ (U ω),
         fun ω ↦ sphCurvatureExpectation κ₁ (V ω); P₀]| ≤ κ₁ ^ 2 := by
  set f := fun ω ↦ sphCurvatureExpectation κ₁ (U ω)
  set g := fun ω ↦ sphCurvatureExpectation κ₁ (V ω)
  have hf := memLp_sphCurv P₀ hκ₁ hU; have hg := memLp_sphCurv P₀ hκ₁ hV
  rw [covariance_eq_sub hf hg, abs_le]
  have hfn : 0 ≤ P₀[f] := integral_nonneg fun _ ↦ (sphCurvatureExpectation_pos hκ₁ _).le
  have hgn : 0 ≤ P₀[g] := integral_nonneg fun _ ↦ (sphCurvatureExpectation_pos hκ₁ _).le
  have hfl : P₀[f] ≤ κ₁ := (integral_mono (hf.integrable one_le_two) (integrable_const κ₁)
    fun _ ↦ sphCurvatureExpectation_le hκ₁ _).trans_eq (by simp)
  have hgl : P₀[g] ≤ κ₁ := (integral_mono (hg.integrable one_le_two) (integrable_const κ₁)
    fun _ ↦ sphCurvatureExpectation_le hκ₁ _).trans_eq (by simp)
  have hmn : 0 ≤ P₀[f * g] := integral_nonneg fun _ ↦ mul_nonneg
    (sphCurvatureExpectation_pos hκ₁ _).le (sphCurvatureExpectation_pos hκ₁ _).le
  have hml : P₀[f * g] ≤ κ₁ ^ 2 := (integral_mono (hf.integrable_mul hg)
    (integrable_const (κ₁ ^ 2)) fun ω ↦ by
      have h1 := sphCurvatureExpectation_le hκ₁ (U ω)
      have h2 := sphCurvatureExpectation_le hκ₁ (V ω)
      simpa [sq] using mul_le_mul h1 h2 (sphCurvatureExpectation_pos hκ₁ _).le hκ₁.le).trans_eq
    (by simp)
  exact ⟨by nlinarith [mul_le_mul hfl hgl hgn hκ₁.le], by nlinarith [mul_nonneg hfn hgn]⟩

private lemma identDistrib_pair_of_isFiniteStationary {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} {n : ℕ} {W : Fin n → Ω → ℝ} (hW : IsFiniteStationary P₀ W)
    (hn : 1 ≤ n) {i j : Fin n} (hij : i.1 ≤ j.1) :
    IdentDistrib (fun ω ↦ (W i ω, W j ω))
      (fun ω ↦ (W ⟨0, hn⟩ ω, W ⟨j.1 - i.1, by omega⟩ ω)) P₀ P₀ := by
  rw [isFiniteStationary_def] at hW; set k : ℕ := j.1 - i.1 + 1
  let φ : (Fin k → ℝ) → ℝ × ℝ := fun x ↦ (x ⟨0, by omega⟩, x ⟨j.1 - i.1, by omega⟩)
  have hφ : Measurable φ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hb := (hW.2 k i.1 (by omega)).comp hφ
  have hfn : (fun ω ↦ (W i ω, W j ω)) =
      (φ ∘ fun ω (r : Fin k) ↦ W ⟨i.1 + r.1, by omega⟩ ω) := by
    ext ω <;> [exact congrFun (congrArg W (Fin.ext (by simp))) ω;
      exact congrFun (congrArg W (Fin.ext (by simp; omega))) ω]
  rw [hfn]; exact hb

private lemma cov_sphCurv_eq_of_identDistrib_pair {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {κ₁ : ℝ} (hκ₁ : 0 < κ₁)
    {U₁ V₁ U₂ V₂ : Ω → ℝ} (hU₁ : Measurable U₁) (hV₁ : Measurable V₁)
    (hU₂ : Measurable U₂) (hV₂ : Measurable V₂)
    (hid : IdentDistrib (fun ω ↦ (U₁ ω, V₁ ω)) (fun ω ↦ (U₂ ω, V₂ ω)) P₀ P₀) :
    cov[fun ω ↦ sphCurvatureExpectation κ₁ (U₁ ω),
        fun ω ↦ sphCurvatureExpectation κ₁ (V₁ ω); P₀] =
      cov[fun ω ↦ sphCurvatureExpectation κ₁ (U₂ ω),
          fun ω ↦ sphCurvatureExpectation κ₁ (V₂ ω); P₀] := by
  have hg := measurable_sphCurvatureExpectation hκ₁
  rw [covariance_eq_sub (memLp_sphCurv P₀ hκ₁ hU₁) (memLp_sphCurv P₀ hκ₁ hV₁),
    covariance_eq_sub (memLp_sphCurv P₀ hκ₁ hU₂) (memLp_sphCurv P₀ hκ₁ hV₂)]
  have hprod := (hid.comp ((hg.comp measurable_fst).mul (hg.comp measurable_snd))).integral_eq
  simpa [Function.comp_def, Pi.mul_apply] using
    congr_arg₂ (· - ·) hprod
      (congr_arg₂ (· * ·) (hid.comp (hg.comp measurable_fst)).integral_eq
        (hid.comp (hg.comp measurable_snd)).integral_eq)

/-- Strictly stationary sequences restrict to `IsFiniteStationary` prefixes of every length `n`. -/
theorem isFiniteStationary_prefixProcess {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {ε₀ : ℕ → Ω → ℝ} (hstat : IsStationaryProcess ε₀ P₀) (hmeas : ∀ k : ℕ, Measurable (ε₀ k))
    (n : ℕ) : IsFiniteStationary P₀ (prefixProcess ε₀ n) := by
  have hpre (r : Fin n) : prefixProcess ε₀ n r = ε₀ r.1 :=
    funext fun _ ↦ prefixProcess_apply _ _ _ _
  rw [isFiniteStationary_def]; refine ⟨fun i ↦ by rw [hpre i]; exact hmeas i.1, fun k s _ ↦ ?_⟩
  have hbl := hstat.blockLaw_add_eq_prefixLaw k s
  rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.prefixLaw_def,
    TauCeti.Probability.blockLaw_def] at hbl
  simp only [prefixProcess_apply]
  exact ⟨(measurable_pi_iff.mpr fun r : Fin k ↦ hmeas (s + r.1)).aemeasurable,
    (measurable_pi_iff.mpr fun r : Fin k ↦ hmeas r.1).aemeasurable, hbl⟩

@[instance_reducible]
def natPastSigma {Ω E : Type*} [MeasurableSpace E] (X : ℕ → Ω → E) (t : ℕ) :
    MeasurableSpace Ω :=
  ⨆ (s : ℕ) (_ : s ≤ t), MeasurableSpace.comap (X s) inferInstance

@[instance_reducible]
def natFutureSigma {Ω E : Type*} [MeasurableSpace E] (X : ℕ → Ω → E) (t : ℕ) :
    MeasurableSpace Ω :=
  ⨆ (s : ℕ) (_ : t ≤ s), MeasurableSpace.comap (X s) inferInstance

def natProcessAlphaMixing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) (k : ℕ) : ℝ :=
  sSup (Set.range fun t : ℕ ↦ alphaMixing (natPastSigma X t) (natFutureSigma X (t + k)) μ)

private lemma natProcessAlphaMixing_nonneg {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) (k : ℕ) :
    0 ≤ natProcessAlphaMixing X μ k :=
  Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ alphaMixing_nonneg _ _ _)

private lemma measurable_natPastSigma_of_le {Ω E : Type*} [MeasurableSpace E] (X : ℕ → Ω → E)
    {s t : ℕ} (hst : s ≤ t) : Measurable[natPastSigma X t] (X s) :=
  (comap_measurable (X s)).mono
    (le_iSup₂ (f := fun (u : ℕ) (_ : u ≤ t) ↦ MeasurableSpace.comap (X u) inferInstance) s hst)
    le_rfl

private lemma measurable_natFutureSigma_of_le {Ω E : Type*} [MeasurableSpace E] (X : ℕ → Ω → E)
    {s t : ℕ} (hts : t ≤ s) : Measurable[natFutureSigma X t] (X s) :=
  (comap_measurable (X s)).mono
    (le_iSup₂ (f := fun (u : ℕ) (_ : t ≤ u) ↦ MeasurableSpace.comap (X u) inferInstance) s hts)
    le_rfl

private lemma alphaMixing_natPastSigma_natFutureSigma_le
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) [IsFiniteMeasure μ] (t k : ℕ) :
    alphaMixing (natPastSigma X t) (natFutureSigma X (t + k)) μ ≤
      natProcessAlphaMixing X μ k := by
  have hbdd : BddAbove
      (Set.range fun s : ℕ ↦ alphaMixing (natPastSigma X s) (natFutureSigma X (s + k)) μ) := by
    refine ⟨μ.real Set.univ + (μ.real Set.univ) ^ 2, Set.forall_mem_range.mpr fun s ↦ ?_⟩
    refine alphaMixing_le_iff.mpr fun A B _ _ ↦ ?_
    have h1 : 0 ≤ μ.real (A ∩ B) := measureReal_nonneg
    have h2 : μ.real (A ∩ B) ≤ μ.real Set.univ :=
      measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)
    have h4 : μ.real A ≤ μ.real Set.univ :=
      measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)
    have h5 : 0 ≤ μ.real B := measureReal_nonneg
    have h6 : μ.real B ≤ μ.real Set.univ :=
      measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)
    have hprod : μ.real A * μ.real B ≤ μ.real Set.univ ^ 2 := by
      rw [sq]; exact mul_le_mul h4 h6 h5 measureReal_nonneg
    have hprod_nn : 0 ≤ μ.real A * μ.real B := mul_nonneg measureReal_nonneg h5
    rw [abs_le]
    constructor <;> linarith
  exact le_csSup hbdd ⟨t, rfl⟩

/-- Bridge from `IsStationaryProcess` with summable `natProcessAlphaMixing` to `AssumptionB3`. -/
theorem assumptionB3_prefixProcess_of_summable_alphaMixing {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {ε₀ : ℕ → Ω → ℝ}
    (hstat : IsStationaryProcess ε₀ P₀) (hmeas : ∀ k : ℕ, Measurable (ε₀ k))
    (hsum : Summable (fun k : ℕ ↦ natProcessAlphaMixing ε₀ P₀ (k + 1))) :
    AssumptionB3 P₀ (prefixProcess ε₀) := by
  have hpre (n : ℕ) (r : Fin n) : prefixProcess ε₀ n r = ε₀ r.1 :=
    funext fun _ ↦ prefixProcess_apply _ _ _ _
  rw [assumptionB3_def]
  refine ⟨fun n _ ↦ isFiniteStationary_prefixProcess hstat hmeas n, Or.inr
    ⟨natProcessAlphaMixing ε₀ P₀, natProcessAlphaMixing_nonneg ε₀ P₀, hsum, fun n t k _ _ _ ↦ ?_⟩⟩
  have hpast : finPastSigma (prefixProcess ε₀ n) t ≤ natPastSigma ε₀ t := by
    rw [finPastSigma_def]
    exact iSup₂_le fun s hs ↦ by rw [hpre n s]; exact (measurable_natPastSigma_of_le ε₀ hs).comap_le
  have hfut : finFutureSigma (prefixProcess ε₀ n) (t + k) ≤ natFutureSigma ε₀ (t + k) := by
    rw [finFutureSigma_def]
    exact iSup₂_le fun s hs ↦ by
      rw [hpre n s]; exact (measurable_natFutureSigma_of_le ε₀ hs).comap_le
  exact (alphaMixing_mono hpast hfut).trans (alphaMixing_natPastSigma_natFutureSigma_le ε₀ P₀ t k)

/-- Implication `AssumptionB3 → AssumptionA3` for $m$-dependent or summably $\alpha$-mixing
errors. -/
theorem assumptionB3_implies_assumptionA3 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {ε : ∀ n : ℕ, Fin n → Ω → ℝ} {κ₁ : ℝ}
    (hκ₁ : 0 < κ₁) (hB3 : AssumptionB3 P₀ ε) :
    ∃ K_ε ≥ 0, AssumptionA3 P₀ ε κ₁ K_ε := by
  rw [assumptionB3_def] at hB3
  rcases hB3 with ⟨hstat, ⟨m, hm⟩ | ⟨α_mix, hα_nn, hα_sum, hα_le⟩⟩
  · refine ⟨(1 + 2 * (m : ℝ)) * κ₁ ^ 2, by positivity, ?_⟩
    rw [assumptionA3_def]; refine ⟨by positivity, hstat, fun n hn ↦ ?_⟩
    have hmeas := ((isFiniteStationary_def P₀ (ε n)).mp (hstat n hn)).1
    set U : Fin n → Ω → ℝ := fun i ω ↦ sphCurvatureExpectation κ₁ (ε n i ω)
    have hvar : Var[U ⟨0, hn⟩; P₀] ≤ κ₁ ^ 2 := by
      rw [← covariance_self (memLp_sphCurv P₀ hκ₁ (hmeas ⟨0, hn⟩)).aemeasurable]
      exact (le_abs_self _).trans (abs_cov_sphCurv_le hκ₁ (hmeas ⟨0, hn⟩) (hmeas ⟨0, hn⟩))
    have hbd : ∀ i ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩,
        |cov[U ⟨0, hn⟩, U i; P₀]| ≤ if i.1 ≤ m then κ₁ ^ 2 else 0 := fun i hi ↦ by
      split_ifs with him
      · exact abs_cov_sphCurv_le hκ₁ (hmeas ⟨0, hn⟩) (hmeas i)
      · have hi0 : 0 < i.1 := Nat.pos_of_ne_zero fun h0 ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h0)
        have hcov0 : cov[U ⟨0, hn⟩, U i; P₀] = 0 :=
          (((hm n hn).indepFun (by simp; omega : m < (((⟨0, hn⟩ : Fin n) : ℤ) - i).natAbs)).comp
            (measurable_sphCurvatureExpectation hκ₁)
            (measurable_sphCurvatureExpectation hκ₁)).covariance_eq_zero
            (memLp_sphCurv P₀ hκ₁ (hmeas ⟨0, hn⟩)) (memLp_sphCurv P₀ hκ₁ (hmeas i))
        simp [hcov0]
    set S₀ := ((Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩).filter fun i ↦ i.1 ≤ m
    have hcard : (S₀.card : ℝ) ≤ m := by
      have hle : S₀.card ≤ (Finset.range m).card :=
        Finset.card_le_card_of_injOn (fun i : Fin n ↦ i.1 - 1)
          (fun i hi ↦ by
            dsimp only
            have hi' := Finset.mem_coe.mp hi; have hm1 : i.1 ≤ m := (Finset.mem_filter.mp hi').2
            have h0 : i.1 ≠ 0 := fun h ↦
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_filter i hi')) (Fin.ext h)
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
          (fun i hi j hj hij ↦ by
            have h0i : i.1 ≠ 0 := fun h ↦
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_filter i (Finset.mem_coe.mp hi)))
                (Fin.ext h)
            have h0j : j.1 ≠ 0 := fun h ↦
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_filter j (Finset.mem_coe.mp hj)))
                (Fin.ext h)
            exact Fin.ext (by dsimp only at hij; omega))
      rw [Finset.card_range] at hle; exact_mod_cast hle
    have hsum := (Finset.sum_le_sum hbd).trans (by
      simpa [Finset.sum_ite, S₀] using mul_le_mul_of_nonneg_right hcard (sq_nonneg κ₁))
    nlinarith
  · have hK_nn : 0 ≤ κ₁ ^ 2 + 8 * κ₁ ^ 2 * ∑' k : ℕ, α_mix (k + 1) :=
      add_nonneg (sq_nonneg κ₁) (mul_nonneg (by positivity) (tsum_nonneg fun k ↦ hα_nn (k + 1)))
    refine ⟨_, hK_nn, ?_⟩; rw [assumptionA3_def]; refine ⟨hK_nn, hstat, fun n hn ↦ ?_⟩
    have hmeas := ((isFiniteStationary_def P₀ (ε n)).mp (hstat n hn)).1
    set U : Fin n → Ω → ℝ := fun i ω ↦ sphCurvatureExpectation κ₁ (ε n i ω)
    have hvar : Var[U ⟨0, hn⟩; P₀] ≤ κ₁ ^ 2 := by
      rw [← covariance_self (memLp_sphCurv P₀ hκ₁ (hmeas ⟨0, hn⟩)).aemeasurable]
      exact (le_abs_self _).trans (abs_cov_sphCurv_le hκ₁ (hmeas ⟨0, hn⟩) (hmeas ⟨0, hn⟩))
    have hbd : ∀ i ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩,
        |cov[U ⟨0, hn⟩, U i; P₀]| ≤ 4 * κ₁ ^ 2 * α_mix i.1 := fun i hi ↦ by
      have hi_pos : 1 ≤ i.1 := Nat.pos_of_ne_zero fun h0 ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h0)
      have hU0 : Measurable[finPastSigma (ε n) 0] (U ⟨0, hn⟩) :=
        (measurable_sphCurvatureExpectation hκ₁).comp ((comap_measurable _).mono
          (by rw [finPastSigma_def]; exact le_iSup₂ (f := fun (s : Fin n) (_ : s.1 ≤ 0) ↦
            MeasurableSpace.comap (ε n s) inferInstance) ⟨0, hn⟩ le_rfl) le_rfl)
      have hUi : Measurable[finFutureSigma (ε n) i.1] (U i) :=
        (measurable_sphCurvatureExpectation hκ₁).comp ((comap_measurable _).mono
          (by rw [finFutureSigma_def]; exact le_iSup₂ (f := fun (s : Fin n) (_ : i.1 ≤ s.1) ↦
            MeasurableSpace.comap (ε n s) inferInstance) i le_rfl) le_rfl)
      have hbd_ae (s : Fin n) : ∀ᵐ ω ∂P₀, |U s ω| ≤ κ₁ := ae_of_all _ fun _ ↦ by
        rw [abs_of_pos (sphCurvatureExpectation_pos hκ₁ _)]; exact sphCurvatureExpectation_le hκ₁ _
      have hcov := abs_covariance_le_four_mul_alphaMixing (μ := P₀)
        (by rw [finPastSigma_def]; exact iSup₂_le fun s _ ↦ (hmeas s).comap_le)
        (by rw [finFutureSigma_def]; exact iSup₂_le fun s _ ↦ (hmeas s).comap_le)
        hU0.stronglyMeasurable hUi.stronglyMeasurable (hbd_ae ⟨0, hn⟩) (hbd_ae i)
      have hα := hα_le n 0 i.1 hn hi_pos (by simp [i.2]); simp only [zero_add] at hα
      exact hcov.trans (by nlinarith)
    have hbij : ∑ i ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩, α_mix i.1 =
        ∑ k ∈ Finset.range (n - 1), α_mix (k + 1) :=
      Finset.sum_bij (fun i _ ↦ i.1 - 1)
        (fun i hi ↦ Finset.mem_range.mpr (by
          have : i.1 ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h0); have := i.2; omega))
        (fun i hi j hj _ ↦ Fin.ext (by
          have : i.1 ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h0)
          have : j.1 ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h0); omega))
        (fun k hk ↦ ⟨⟨k + 1, by rw [Finset.mem_range] at hk; omega⟩,
          Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩, by simp⟩)
        (fun i hi ↦ by
          have : i.1 ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h0); congr 1; omega)
    have hsum_α : ∑ i ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩, α_mix i.1 ≤
        ∑' k : ℕ, α_mix (k + 1) := by
      rw [hbij]; exact hα_sum.sum_le_tsum (Finset.range (n - 1)) fun k _ ↦ hα_nn (k + 1)
    have hsum := (Finset.sum_le_sum hbd).trans
      ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hsum_α (by positivity)))
    linarith

/-- Under `AssumptionA3`, `Var[∑ i : Fin n, g(ε n i)] ≤ n * K_ε` for `1 ≤ n`. -/
theorem variance_sum_sphCurvatureExpectation_le {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {ε : ∀ n : ℕ, Fin n → Ω → ℝ} {κ₁ K_ε : ℝ}
    (hκ₁ : 0 < κ₁) (hA3 : AssumptionA3 P₀ ε κ₁ K_ε) {n : ℕ} (hn : 1 ≤ n) :
    Var[fun ω ↦ ∑ i : Fin n, sphCurvatureExpectation κ₁ (ε n i ω); P₀] ≤ (n : ℝ) * K_ε := by
  rw [assumptionA3_def] at hA3; rcases hA3 with ⟨_, hstat_all, hK⟩
  have hstat := hstat_all n hn; have hmeas := ((isFiniteStationary_def P₀ (ε n)).mp hstat).1
  set U : Fin n → Ω → ℝ := fun i ω ↦ sphCurvatureExpectation κ₁ (ε n i ω)
  have hU_lp : ∀ i : Fin n, MemLp (U i) 2 P₀ := fun i ↦ memLp_sphCurv P₀ hκ₁ (hmeas i)
  rw [variance_fun_sum hU_lp]
  suffices hrow : ∀ i : Fin n, ∑ j : Fin n, cov[U i, U j; P₀] ≤ K_ε by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ K_ε fun i _ ↦ hrow i
  intro i
  have hsplit : ∑ j : Fin n, cov[U i, U j; P₀] ≤ cov[U i, U i; P₀] +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1), |cov[U i, U j; P₀]|) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), |cov[U j, U i; P₀]|) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_assoc]
    refine add_le_add_right ((Finset.sum_le_sum fun j _ ↦ le_abs_self _).trans_eq ?_) _
    have hcomm : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), |cov[U i, U j; P₀]| =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), |cov[U j, U i; P₀]| :=
      Finset.sum_congr rfl fun j _ ↦ by rw [covariance_comm (U i) (U j)]
    rw [← hcomm, ← Finset.sum_union (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by omega)]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]
    exact ⟨fun hne ↦ by have : j.1 ≠ i.1 := fun h ↦ hne (Fin.ext h); omega,
      fun h heq ↦ by subst heq; omega⟩
  have hdiag : cov[U i, U i; P₀] = Var[U ⟨0, hn⟩; P₀] := by
    rw [cov_sphCurv_eq_of_identDistrib_pair hκ₁ (hmeas i) (hmeas i) (hmeas ⟨0, hn⟩)
      (hmeas ⟨0, hn⟩) (by simpa using identDistrib_pair_of_isFiniteStationary hstat hn le_rfl),
      covariance_self (hU_lp ⟨0, hn⟩).aemeasurable]
  have hhalf (S : Finset (Fin n)) (φ : Fin n → Fin n) (g : Fin n → ℝ)
      (hφ_eq : ∀ j ∈ S, |cov[U ⟨0, hn⟩, U (φ j); P₀]| = g j)
      (hφ_inj : Set.InjOn φ S) (hφ_mem : ∀ j ∈ S, φ j ≠ ⟨0, hn⟩) :
      ∑ j ∈ S, g j ≤
        ∑ d ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩, |cov[U ⟨0, hn⟩, U d; P₀]| := by
    rw [← Finset.sum_congr rfl hφ_eq,
      ← Finset.sum_image (f := fun d ↦ |cov[U ⟨0, hn⟩, U d; P₀]|) hφ_inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ by
      rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
      exact Finset.mem_erase.mpr ⟨hφ_mem j hj, Finset.mem_univ _⟩) fun _ _ _ ↦ abs_nonneg _
  have hup := hhalf (Finset.univ.filter fun j : Fin n ↦ i.1 < j.1)
    (fun j ↦ if h : i.1 < j.1 then ⟨j.1 - i.1, by omega⟩ else ⟨0, hn⟩)
    (fun j ↦ |cov[U i, U j; P₀]|)
    (fun j hj ↦ by
      have h := (Finset.mem_filter.mp hj).2; simp only [h, ↓reduceDIte]
      rw [cov_sphCurv_eq_of_identDistrib_pair hκ₁ (hmeas ⟨0, hn⟩) (hmeas ⟨j.1 - i.1, by omega⟩)
        (hmeas i) (hmeas j) (identDistrib_pair_of_isFiniteStationary hstat hn h.le).symm])
    (fun j₁ hj₁ j₂ hj₂ heq ↦ Fin.ext (by
      have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
      have hv := congrArg Fin.val heq; simp only [h1, h2, ↓reduceDIte] at hv; omega))
    (fun j hj h0 ↦ by
      have h := (Finset.mem_filter.mp hj).2
      have hv := congrArg Fin.val h0; simp only [h, ↓reduceDIte] at hv; omega)
  have hlo := hhalf (Finset.univ.filter fun j : Fin n ↦ j.1 < i.1)
    (fun j ↦ if h : j.1 < i.1 then ⟨i.1 - j.1, by omega⟩ else ⟨0, hn⟩)
    (fun j ↦ |cov[U j, U i; P₀]|)
    (fun j hj ↦ by
      have h := (Finset.mem_filter.mp hj).2; simp only [h, ↓reduceDIte]
      rw [cov_sphCurv_eq_of_identDistrib_pair hκ₁ (hmeas ⟨0, hn⟩) (hmeas ⟨i.1 - j.1, by omega⟩)
        (hmeas j) (hmeas i) (identDistrib_pair_of_isFiniteStationary hstat hn h.le).symm])
    (fun j₁ hj₁ j₂ hj₂ heq ↦ Fin.ext (by
      have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
      have hv := congrArg Fin.val heq; simp only [h1, h2, ↓reduceDIte] at hv; omega))
    (fun j hj h0 ↦ by
      have h := (Finset.mem_filter.mp hj).2
      have hv := congrArg Fin.val h0; simp only [h, ↓reduceDIte] at hv; omega)
  linarith [hK n hn]

/-- Chebyshev concentration bound for the empirical mean of `sphCurvatureExpectation` under
`AssumptionA3`. -/
theorem measureReal_abs_mean_sphCurvatureExpectation_sub_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {ε : ∀ n : ℕ, Fin n → Ω → ℝ} {κ₁ K_ε : ℝ}
    (hκ₁ : 0 < κ₁) (hA3 : AssumptionA3 P₀ ε κ₁ K_ε) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    P₀.real {ω | t ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, sphCurvatureExpectation κ₁ (ε n i ω) -
        ∫ ω', sphCurvatureExpectation κ₁ (ε n ⟨0, hn⟩ ω') ∂P₀|} ≤ K_ε / ((n : ℝ) * t ^ 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hstat := ((assumptionA3_def P₀ ε κ₁ K_ε).mp hA3).2.1 n hn
  have hmeas := ((isFiniteStationary_def P₀ (ε n)).mp hstat).1
  set S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, sphCurvatureExpectation κ₁ (ε n i ω)
  have hS_lp : MemLp S 2 P₀ := by
    rw [show S = ∑ i : Fin n, fun ω ↦ sphCurvatureExpectation κ₁ (ε n i ω) by ext; simp [S]]
    exact memLp_finsetSum' Finset.univ fun i _ ↦ memLp_sphCurv P₀ hκ₁ (hmeas i)
  have hmean : P₀[fun ω ↦ (n : ℝ)⁻¹ * S ω] =
      ∫ ω', sphCurvatureExpectation κ₁ (ε n ⟨0, hn⟩ ω') ∂P₀ := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      (memLp_sphCurv P₀ hκ₁ (hmeas i)).integrable one_le_two]
    have hi (i : Fin n) : ∫ ω, sphCurvatureExpectation κ₁ (ε n i ω) ∂P₀ =
        ∫ ω', sphCurvatureExpectation κ₁ (ε n ⟨0, hn⟩ ω') ∂P₀ := by
      have hid := (((isFiniteStationary_def P₀ (ε n)).mp hstat).2 1 i.1 (by omega)).comp
        ((measurable_sphCurvatureExpectation hκ₁).comp (measurable_pi_apply (0 : Fin 1)))
      simpa [Function.comp_def] using hid.integral_eq
    simp [hi, hn_pos.ne']
  have hvar : Var[fun ω ↦ (n : ℝ)⁻¹ * S ω; P₀] ≤ K_ε / (n : ℝ) := by
    rw [variance_const_mul, sq]
    exact (mul_le_mul_of_nonneg_left (variance_sum_sphCurvatureExpectation_le hκ₁ hA3 hn)
      (by positivity)).trans_eq (by field_simp)
  rw [← hmean, Measure.real]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (meas_ge_le_variance_div_sq (hS_lp.const_mul (n : ℝ)⁻¹) ht)).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_pos_of_pos ht).le)]
  exact (div_le_div_of_nonneg_right hvar (sq_pos_of_pos ht).le).trans_eq (by rw [div_div])

/-! ### 2. Spectral bounds on `blockToeplitzCov` and `projTimeCov` -/

private lemma inner_toEuclideanLin_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ ι) :
    ⟪y, A.toEuclideanLin x⟫ = ∑ i : ι, ∑ j : κ, y i * A i j * x j := by
  have hx := Matrix.ofLp_toLpLin (p := 2) (q := 2) A x
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [hx]
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Directionally projected temporal covariance matrix $Q(v) \in \mathbb{R}^{n \times n}$ with
$(i, j)$-entry $\langle v, \Gamma(i - j) v\rangle$. -/
def projTimeCov (n p : ℕ) (Γ : ℤ → Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ ⟪v, (Γ ((i : ℤ) - (j : ℤ))).toEuclideanLin v⟫

theorem projTimeCov_def (n p : ℕ) (Γ : ℤ → Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    projTimeCov n p Γ v =
      Matrix.of fun i j : Fin n ↦ ⟪v, (Γ ((i : ℤ) - (j : ℤ))).toEuclideanLin v⟫ := by rfl

@[simp, grind =]
theorem projTimeCov_apply (n p : ℕ) (Γ : ℤ → Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) (i j : Fin n) :
    projTimeCov n p Γ v i j = ⟪v, (Γ ((i : ℤ) - (j : ℤ))).toEuclideanLin v⟫ := by rfl

private def projTimeMatrix (n p : ℕ) (v : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin n) (Fin n × Fin p) ℝ :=
  Matrix.of fun i jk ↦ if i = jk.1 then v jk.2 else 0

private lemma projTimeMatrix_mul_blockToeplitzCov_mul_transpose (n p : ℕ)
    (Γ : ℤ → Matrix (Fin p) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    projTimeMatrix n p v * blockToeplitzCov n p Γ * (projTimeMatrix n p v)ᵀ =
      projTimeCov n p Γ v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, projTimeMatrix, Matrix.of_apply,
    blockToeplitzCov_apply, projTimeCov_apply, Fintype.sum_prod_type]
  rw [inner_toEuclideanLin_eq_sum]
  have h1 (c : Fin n) (d : Fin p) :
      (∑ a : Fin n, ∑ b : Fin p, (if i = a then v.ofLp b else 0) * Γ ((a : ℤ) - c) b d) =
        ∑ b : Fin p, v.ofLp b * Γ ((i : ℤ) - c) b d := by
    rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
  simp_rw [h1]
  rw [Finset.sum_eq_single j (fun c _ hc ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hc.symm])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp only [↓reduceIte, Finset.sum_mul]; rw [Finset.sum_comm]

private lemma norm_sq_projTimeMatrix_transpose_toEuclideanLin (n p : ℕ)
    (v : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin n)) :
    ‖(projTimeMatrix n p v)ᵀ.toEuclideanLin y‖ ^ 2 = ‖v‖ ^ 2 * ‖y‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Fintype.sum_prod_type (f := fun ik : Fin n × Fin p ↦
    ‖((projTimeMatrix n p v)ᵀ.toEuclideanLin y).ofLp ik‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hentry : ((projTimeMatrix n p v)ᵀ.toEuclideanLin y).ofLp (i, k) = y i * v k := by
    have h := congr_fun (Matrix.ofLp_toLpLin (p := 2) (q := 2) (projTimeMatrix n p v)ᵀ y) (i, k)
    rw [h]; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, projTimeMatrix, mul_comm]
  rw [hentry, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]; ring

private lemma inner_projTimeCov_toEuclideanLin (n p : ℕ) (Γ : ℤ → Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪y, (projTimeCov n p Γ v).toEuclideanLin y⟫ =
      ⟪(projTimeMatrix n p v)ᵀ.toEuclideanLin y,
        (blockToeplitzCov n p Γ).toEuclideanLin ((projTimeMatrix n p v)ᵀ.toEuclideanLin y)⟫ := by
  let L := projTimeMatrix n p v; let Θ := blockToeplitzCov n p Γ
  have hmul : (projTimeCov n p Γ v).toEuclideanLin y =
      L.toEuclideanLin (Θ.toEuclideanLin (Lᵀ.toEuclideanLin y)) := by
    rw [← projTimeMatrix_mul_blockToeplitzCov_mul_transpose n p Γ v]; ext i
    have h1 := Matrix.ofLp_toLpLin (p := 2) (q := 2) (L * Θ * Lᵀ) y
    have h2 := Matrix.ofLp_toLpLin (p := 2) (q := 2) L (Θ.toEuclideanLin (Lᵀ.toEuclideanLin y))
    have h3 := Matrix.ofLp_toLpLin (p := 2) (q := 2) Θ (Lᵀ.toEuclideanLin y)
    have h4 := Matrix.ofLp_toLpLin (p := 2) (q := 2) Lᵀ y
    change ((L * Θ * Lᵀ).toEuclideanLin y).ofLp i =
      (L.toEuclideanLin (Θ.toEuclideanLin (Lᵀ.toEuclideanLin y))).ofLp i
    rw [h1, h2, h3, h4]; simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hmul, ← Matrix.conjTranspose_eq_transpose_of_trivial L,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma l2_opNorm_le_of_isHermitian_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (hq : ∀ u : EuclideanSpace ℝ ι, |⟪u, B.toEuclideanLin u⟫| ≤ C * ‖u‖ ^ 2) :
    ‖B‖ ≤ C := by
  rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hB]
  refine (pi_norm_le_iff_of_nonneg hC).mpr fun i ↦ ?_
  let e := hB.eigenvectorBasis i
  have he_norm : ‖(e : EuclideanSpace ℝ ι)‖ = 1 := hB.eigenvectorBasis.orthonormal.1 i
  have he_eig : ⟪(e : EuclideanSpace ℝ ι), B.toEuclideanLin e⟫ = hB.eigenvalues i := by
    rw [Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hB, inner_smul_right,
      real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]; simp
  rw [Real.norm_eq_abs, ← he_eig]; simpa [he_norm] using hq e

/-- Positive-semidefinite block-Toeplitz covariance matrices with lag-norm sum $\le \kappa_2$ are
Hermitian and satisfy $\|\Theta_n\| \le 2\kappa_2$. -/
theorem norm_blockToeplitzCov_le {n p : ℕ} {Γ : ℤ → Matrix (Fin p) (Fin p) ℝ} {κ₂ : ℝ}
    (_hn : 1 ≤ n) (hκ₂ : 0 ≤ κ₂) (hPSD : (blockToeplitzCov n p Γ).PosSemidef)
    (hsum : ∑ h ∈ Finset.range n, ‖Γ (h : ℤ)‖ ≤ κ₂) :
    (blockToeplitzCov n p Γ).IsHermitian ∧ ‖blockToeplitzCov n p Γ‖ ≤ 2 * κ₂ := by
  have hH := hPSD.isHermitian
  refine ⟨hH, l2_opNorm_le_of_isHermitian_quad hH (by positivity) fun u ↦ ?_⟩
  let sl : Fin n → EuclideanSpace ℝ (Fin p) := fun i ↦ WithLp.toLp 2 fun k ↦ u (i, k)
  have hu_sq : ∑ i : Fin n, ‖sl i‖ ^ 2 = ‖u‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sl]
  have hsym (i j : Fin n) : Γ ((i : ℤ) - j) = (Γ ((j : ℤ) - i))ᵀ := by
    ext k l; simpa [Matrix.conjTranspose_apply] using
      (congr_fun (congr_fun hH.eq (i, k)) (j, l)).symm
  have hnorm_lag (i j : Fin n) :
      ‖Γ ((i : ℤ) - j)‖ = ‖Γ ((((i : ℤ) - j).natAbs : ℕ) : ℤ)‖ := by
    rcases le_or_gt (j : ℤ) i with hji | hij
    · conv_lhs => rw [show (i : ℤ) - j = ((((i : ℤ) - j).natAbs : ℕ) : ℤ) by omega]
    · rw [hsym i j, ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
      conv_lhs => rw [show (j : ℤ) - i = ((((i : ℤ) - j).natAbs : ℕ) : ℤ) by omega]
  have hquad : ⟪u, (blockToeplitzCov n p Γ).toEuclideanLin u⟫ =
      ∑ i : Fin n, ∑ j : Fin n, ⟪sl i, (Γ ((i : ℤ) - j)).toEuclideanLin (sl j)⟫ := by
    rw [inner_toEuclideanLin_eq_sum]
    simp_rw [inner_toEuclideanLin_eq_sum]
    simp only [Fintype.sum_prod_type, blockToeplitzCov_apply, sl]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  have hterm (i j : Fin n) :
      |⟪sl i, (Γ ((i : ℤ) - j)).toEuclideanLin (sl j)⟫| ≤
        (1 / 2 : ℝ) * ‖Γ ((((i : ℤ) - j).natAbs : ℕ) : ℤ)‖ * (‖sl i‖ ^ 2 + ‖sl j‖ ^ 2) := by
    have hop := (Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ ((i : ℤ) - j))).le_opNorm (sl j)
    rw [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM, hnorm_lag i j] at hop
    have hcs := (abs_real_inner_le_norm (sl i) _).trans
      (mul_le_mul_of_nonneg_left hop (norm_nonneg (sl i)))
    have h2 : 2 * ‖sl i‖ * ‖sl j‖ ≤ ‖sl i‖ ^ 2 + ‖sl j‖ ^ 2 := two_mul_le_add_sq _ _
    have hn0 : 0 ≤ ‖Γ ((((i : ℤ) - j).natAbs : ℕ) : ℤ)‖ := norm_nonneg _
    exact hcs.trans (by nlinarith)
  have hrow_lag (i : Fin n) : ∑ j : Fin n, ‖Γ ((((i : ℤ) - j).natAbs : ℕ) : ℤ)‖ ≤ 2 * κ₂ := by
    have hunion : (Finset.univ : Finset (Fin n)) =
        Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1) ∪
          Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1) := by ext j; simp; omega
    rw [hunion, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
    have hhalf (S : Finset (Fin n)) (φ : Fin n → ℕ)
        (hφ_eq : ∀ j ∈ S, ((i : ℤ) - j).natAbs = φ j)
        (hφ_inj : Set.InjOn φ S) (hφ_lt : ∀ j ∈ S, φ j < n) :
        ∑ j ∈ S, ‖Γ ((((i : ℤ) - j).natAbs : ℕ) : ℤ)‖ ≤ κ₂ := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hφ_eq j hj],
        ← Finset.sum_image (f := fun k : ℕ ↦ ‖Γ (k : ℤ)‖) hφ_inj]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        exact Finset.mem_range.mpr (hφ_lt j hj))
        fun _ _ _ ↦ norm_nonneg _).trans hsum
    have h1 := hhalf (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ i.1) (fun j ↦ i.1 - j.1)
      (fun j hj ↦ by have := (Finset.mem_filter.mp hj).2; omega)
      (fun a ha b hb hab ↦ Fin.ext (by
        dsimp only at hab; have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
        omega))
      (fun _ _ ↦ by have := i.2; omega)
    have h2 := hhalf (Finset.univ.filter fun j : Fin n ↦ i.1 < j.1) (fun j ↦ j.1 - i.1)
      (fun j hj ↦ by have := (Finset.mem_filter.mp hj).2; omega)
      (fun a ha b hb hab ↦ Fin.ext (by
        dsimp only at hab; have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
        omega))
      (fun j _ ↦ by have := j.2; omega)
    linarith
  rw [hquad]
  calc |∑ i : Fin n, ∑ j : Fin n, ⟪sl i, (Γ ((i : ℤ) - j)).toEuclideanLin (sl j)⟫|
      ≤ ∑ i : Fin n, ∑ j : Fin n, |⟪sl i, (Γ ((i : ℤ) - j)).toEuclideanLin (sl j)⟫| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin n, ∑ j : Fin n,
          (1 / 2 : ℝ) * ‖Γ ((((i : ℤ) - j).natAbs : ℕ) : ℤ)‖ * (‖sl i‖ ^ 2 + ‖sl j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = ∑ i : Fin n, ‖sl i‖ ^ 2 * ∑ j : Fin n, ‖Γ ((((i : ℤ) - j).natAbs : ℕ) : ℤ)‖ := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hswap : (∑ x : Fin n, ∑ y : Fin n,
            (1 / 2 : ℝ) * ‖Γ ((((x : ℤ) - y).natAbs : ℕ) : ℤ)‖ * ‖sl y‖ ^ 2) =
            ∑ i : Fin n, ∑ j : Fin n,
              (1 / 2 : ℝ) * ‖Γ ((((i : ℤ) - j).natAbs : ℕ) : ℤ)‖ * ‖sl i‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [show ((j : ℤ) - i).natAbs = ((i : ℤ) - j).natAbs by omega]
        rw [hswap, ← two_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ i : Fin n, ‖sl i‖ ^ 2 * (2 * κ₂) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow_lag i) (sq_nonneg _)
    _ = 2 * κ₂ * ‖u‖ ^ 2 := by rw [← Finset.sum_mul, hu_sq, mul_comm]

/-- Under `AssumptionA2`, `(⟪X n i ω, v⟫)_i` has law `multivariateGaussian 0 (projTimeCov ...)`,
and `projTimeCov n (p n) (Γ n) v` is positive semidefinite with norm $\le 2\kappa_2\|v\|^2$. -/
theorem hasLaw_and_norm_projTimeCov {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω} {p : ℕ → ℕ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) {n : ℕ} (hn : 1 ≤ n)
    (v : EuclideanSpace ℝ (Fin (p n))) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ ⟪X n i ω, v⟫))
        (multivariateGaussian 0 (projTimeCov n (p n) (Γ n) v)) P₀ ∧
      (projTimeCov n (p n) (Γ n) v).PosSemidef ∧
      ‖projTimeCov n (p n) (Γ n) v‖ ≤ 2 * κ₂ * ‖v‖ ^ 2 := by
  rw [assumptionA2_def] at hA2
  rcases hA2 with ⟨_, hκ₂, _, _, _, hPSD_all, hLaw_all, _, hsum_all⟩
  have hΘ_psd := hPSD_all n hn
  have hΘ_norm := (norm_blockToeplitzCov_le hn hκ₂ hΘ_psd (hsum_all n hn)).2
  set L := projTimeMatrix n (p n) v
  have hQ_eq := projTimeMatrix_mul_blockToeplitzCov_mul_transpose n (p n) (Γ n) v
  have hQ_psd : (projTimeCov n (p n) (Γ n) v).PosSemidef := by
    rw [← hQ_eq]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΘ_psd.mul_mul_conjTranspose_same L
  have hLaw : HasLaw (fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ ⟪X n i ω, v⟫))
      (multivariateGaussian 0 (projTimeCov n (p n) (Γ n) v)) P₀ := by
    have hpush := TauCeti.Probability.map_affine_multivariateGaussian 0 hΘ_psd L 0
    simp only [map_zero, add_zero] at hpush; rw [hQ_eq] at hpush
    have hL_law : HasLaw (fun z ↦ L.toEuclideanLin z)
        (multivariateGaussian 0 (projTimeCov n (p n) (Γ n) v))
        (multivariateGaussian 0 (blockToeplitzCov n (p n) (Γ n))) :=
      ⟨L.toEuclideanLin.toContinuousLinearMap.measurable.aemeasurable, hpush⟩
    refine (hL_law.fun_comp (hLaw_all n hn)).congr (.of_forall fun ω ↦ Eq.symm ?_)
    ext i
    have h := congr_fun (Matrix.ofLp_toLpLin (p := 2) (q := 2) L (stackPredictors (X n) ω)) i
    change (L.toEuclideanLin (stackPredictors (X n) ω)).ofLp i = ⟪X n i ω, v⟫
    rw [h]; simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, L,
      projTimeMatrix, Matrix.of_apply, stackPredictors_apply, PiLp.inner_apply, real_inner_comm]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [mul_comm]
  refine ⟨hLaw, hQ_psd,
    l2_opNorm_le_of_isHermitian_quad hQ_psd.isHermitian (by positivity) fun y ↦ ?_⟩
  rw [inner_projTimeCov_toEuclideanLin]
  have hop := (Matrix.toEuclideanCLM (𝕜 := ℝ) (blockToeplitzCov n (p n) (Γ n))).le_opNorm
    (Lᵀ.toEuclideanLin y)
  rw [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] at hop
  have h1 :
      |⟪Lᵀ.toEuclideanLin y, (blockToeplitzCov n (p n) (Γ n)).toEuclideanLin (Lᵀ.toEuclideanLin y)⟫|
        ≤ ‖Lᵀ.toEuclideanLin y‖ * (‖blockToeplitzCov n (p n) (Γ n)‖ * ‖Lᵀ.toEuclideanLin y‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hop (norm_nonneg _))
  rw [← mul_assoc, mul_comm ‖Lᵀ.toEuclideanLin y‖, mul_assoc, ← sq,
    norm_sq_projTimeMatrix_transpose_toEuclideanLin] at h1
  exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_right hΘ_norm (mul_nonneg (sq_nonneg ‖v‖)
    (sq_nonneg ‖y‖))])

/-- Under `AssumptionA2` and `AssumptionA5`, for any unit vector `v` (`‖v‖ = 1`),
`projTimeCov n (p n) (Γ n) v - κ₃ • 1` is positive semidefinite. -/
theorem posSemidef_projTimeCov_sub_smul_one {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {p : ℕ → ℕ} {α τ_sq : ℕ → ℝ} {β₀ : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n))}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ κ₃ : ℝ}
    (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) (hA5 : AssumptionA5 P₀ α τ_sq β₀ ε Γ κ₃)
    {n : ℕ} (hn : 1 ≤ n) {v : EuclideanSpace ℝ (Fin (p n))} (hv : ‖v‖ = 1) :
    (projTimeCov n (p n) (Γ n) v - κ₃ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have hQ_psd := (hasLaw_and_norm_projTimeCov hA2 hn v).2.1
  have hH : (projTimeCov n (p n) (Γ n) v - κ₃ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, RCLike.star_def,
      conj_trivial, Matrix.conjTranspose_one, hQ_psd.isHermitian.eq]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨hH, fun x ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hlow := ((assumptionA5_def P₀ α τ_sq β₀ ε Γ κ₃).mp hA5).2.2.2 n hn
    ((projTimeMatrix n (p n) v)ᵀ.toEuclideanLin y)
  rw [norm_sq_projTimeMatrix_transpose_toEuclideanLin, hv, one_pow, one_mul,
    ← inner_projTimeCov_toEuclideanLin] at hlow
  have hquad : star x ⬝ᵥ (projTimeCov n (p n) (Γ n) v - κ₃ • 1) *ᵥ x =
      ⟪y, (projTimeCov n (p n) (Γ n) v).toEuclideanLin y⟫ - κ₃ * ‖y‖ ^ 2 := by
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, inner_toEuclideanLin_eq_sum (projTimeCov n (p n) (Γ n) v) y y]
    congr 1
    · simp only [dotProduct, Matrix.mulVec, y]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · congr 1; simp only [EuclideanSpace.norm_sq_eq, dotProduct, y]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  linarith

end Papers.arxiv_2412_05673
