module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kim, Piotr Kokoszka, "Extremal
   correlation coefficient for functional data", arXiv:2405.17318,
   https://arxiv.org/abs/2405.17318. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17318.BivariateRV
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Real.Sqrt

/-!
# Extremal Covariance, Extremal Correlation, and Proposition `p:sglim`

Formalizes Section 4 (`ecc.tex:425-599`) of `arXiv:2405.17318` (under standard Lean axioms):

1. Population extremal covariance (`eq:cov`), marginal extremal variances and standard deviations
   (`d:cor`), extremal correlation (`eq:cor`), and symmetry/scaling identities.
2. Polar representation (`eq:cov_pol`) and marginal positivity for non-degenerate marginals.
3. Cauchy–Schwarz (`|ρ_XY| ≤ 1`), linear alignment (`ρ_XY = ±1`), Table `t:ga` regimes, and
   vanishing under asymptotic independence or component independence (`IndepFun`).
4. Proposition `p:sglim` and tail-equivalent conditional quadratic limits via
   `ProbabilityTheory.cond` and `lemma_cont_m0_open` /
   `tendsto_integral_quadratic_of_scaledTailMeasure`.
5. Empirical estimators (`eq:ec`, `eq:ecc`), Cauchy–Schwarz bound `|ρ̂_{n,k}| ≤ 1`, and the
   angular extremal dependence measure `γ_{XY}` and estimator `γ̂_{n,k}`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise InnerProductSpace Topology ProbabilityTheory

namespace Papers.arxiv_2405_17318

/-! ### 1. Population extremal covariance, variances, and correlation (`eq:cov`, `d:cor`) -/

section PopulationExtremalCorr

/-- Population extremal covariance $\sigma_{XY} = \int_{\|x\| \vee \|y\| > 1} \langle x, y \rangle
\,\mu(dx, dy)$ (`eq:cov`). -/
def extremalCov {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    (μ : Measure (H × H)) : ℝ :=
  ∫ p in openAnnulusSet (H × H) 1, ⟪p.1, p.2⟫_ℝ ∂μ

/-- Definitional unfolding of `extremalCov`. -/
theorem extremalCov_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] (μ : Measure (H × H)) :
    extremalCov μ = ∫ p in openAnnulusSet (H × H) 1, ⟪p.1, p.2⟫_ℝ ∂μ := by rfl

/-- Population first-marginal extremal second moment $\sigma_X^2$ (`d:cor`). -/
def extremalVarFst {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (μ : Measure (H × H)) : ℝ :=
  ∫ p in openAnnulusSet (H × H) 1, ‖p.1‖ ^ 2 ∂μ

/-- Definitional unfolding of `extremalVarFst`. -/
theorem extremalVarFst_def {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (μ : Measure (H × H)) :
    extremalVarFst μ = ∫ p in openAnnulusSet (H × H) 1, ‖p.1‖ ^ 2 ∂μ := by rfl

/-- Population second-marginal extremal second moment $\sigma_Y^2$ (`d:cor`). -/
def extremalVarSnd {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (μ : Measure (H × H)) : ℝ :=
  ∫ p in openAnnulusSet (H × H) 1, ‖p.2‖ ^ 2 ∂μ

/-- Definitional unfolding of `extremalVarSnd`. -/
theorem extremalVarSnd_def {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (μ : Measure (H × H)) :
    extremalVarSnd μ = ∫ p in openAnnulusSet (H × H) 1, ‖p.2‖ ^ 2 ∂μ := by rfl

/-- Population first-marginal extremal standard deviation $\sigma_X$ (`d:cor`). -/
def extremalStdFst {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (μ : Measure (H × H)) : ℝ :=
  √(extremalVarFst μ)

/-- Definitional unfolding of `extremalStdFst`. -/
theorem extremalStdFst_def {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (μ : Measure (H × H)) :
    extremalStdFst μ = √(extremalVarFst μ) := by rfl

/-- Population second-marginal extremal standard deviation $\sigma_Y$ (`d:cor`). -/
def extremalStdSnd {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (μ : Measure (H × H)) : ℝ :=
  √(extremalVarSnd μ)

/-- Definitional unfolding of `extremalStdSnd`. -/
theorem extremalStdSnd_def {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (μ : Measure (H × H)) :
    extremalStdSnd μ = √(extremalVarSnd μ) := by rfl

/-- Population extremal correlation coefficient $\rho_{XY} = \sigma_{XY} / (\sigma_X \sigma_Y)$
(`d:cor`, `eq:cor`). -/
def extremalCorr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    (μ : Measure (H × H)) : ℝ :=
  extremalCov μ / (extremalStdFst μ * extremalStdSnd μ)

/-- Definitional unfolding of `extremalCorr`. -/
theorem extremalCorr_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] (μ : Measure (H × H)) :
    extremalCorr μ = extremalCov μ / (extremalStdFst μ * extremalStdSnd μ) := by rfl

/-- Nonnegativity of `extremalVarFst`. -/
theorem extremalVarFst_nonneg {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (μ : Measure (H × H)) : 0 ≤ extremalVarFst μ := by
  rw [extremalVarFst_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `extremalVarSnd`. -/
theorem extremalVarSnd_nonneg {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (μ : Measure (H × H)) : 0 ≤ extremalVarSnd μ := by
  rw [extremalVarSnd_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `extremalStdFst`. -/
theorem extremalStdFst_nonneg {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (μ : Measure (H × H)) : 0 ≤ extremalStdFst μ :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `extremalStdSnd`. -/
theorem extremalStdSnd_nonneg {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (μ : Measure (H × H)) : 0 ≤ extremalStdSnd μ :=
  Real.sqrt_nonneg _

/-- Square of `extremalStdFst` equals `extremalVarFst`. -/
theorem extremalStdFst_sq {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (μ : Measure (H × H)) : extremalStdFst μ ^ 2 = extremalVarFst μ :=
  Real.sq_sqrt (extremalVarFst_nonneg μ)

/-- Square of `extremalStdSnd` equals `extremalVarSnd`. -/
theorem extremalStdSnd_sq {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    (μ : Measure (H × H)) : extremalStdSnd μ ^ 2 = extremalVarSnd μ :=
  Real.sq_sqrt (extremalVarSnd_nonneg μ)

/-- Symmetry of `extremalCov` under coordinate swap `Prod.swap`. -/
theorem extremalCov_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (μ : Measure (H × H)) :
    extremalCov (μ.map Prod.swap) = extremalCov μ := by
  rw [extremalCov_def, extremalCov_def,
    Measure.restrict_map measurable_swap (measurableSet_openAnnulusSet (H × H) 1)]
  have hpre : Prod.swap ⁻¹' openAnnulusSet (H × H) 1 = openAnnulusSet (H × H) 1 := by
    ext ⟨x, y⟩; simp [max_comm]
  rw [hpre, integral_map measurable_swap.aemeasurable
    (continuous_fst.inner continuous_snd).measurable.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun ⟨x, y⟩ ↦ real_inner_comm x y)

/-- Unit-modulus scalar multiplication on the first coordinate scales `extremalCov`. -/
theorem extremalCov_smul_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (μ : Measure (H × H)) {c : ℝ} (hc : |c| = 1) :
    extremalCov (μ.map fun p : H × H ↦ (c • p.1, p.2)) = c * extremalCov μ := by
  have hm : Measurable (fun p : H × H ↦ (c • p.1, p.2)) :=
    ((measurable_const_smul c).comp measurable_fst).prodMk measurable_snd
  rw [extremalCov_def, extremalCov_def,
    Measure.restrict_map hm (measurableSet_openAnnulusSet (H × H) 1)]
  have hpre : (fun p : H × H ↦ (c • p.1, p.2)) ⁻¹' openAnnulusSet (H × H) 1 =
      openAnnulusSet (H × H) 1 := by
    ext ⟨x, y⟩; simp [norm_smul, Real.norm_eq_abs, hc]
  rw [hpre, integral_map hm.aemeasurable
    (continuous_fst.inner continuous_snd).measurable.aestronglyMeasurable,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ⟨x, y⟩ ↦ real_inner_smul_left x y c)

/-- Unit-modulus scalar multiplication on the second coordinate scales `extremalCov`. -/
theorem extremalCov_smul_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (μ : Measure (H × H)) {c : ℝ} (hc : |c| = 1) :
    extremalCov (μ.map fun p : H × H ↦ (p.1, c • p.2)) = c * extremalCov μ := by
  have hm : Measurable (fun p : H × H ↦ (p.1, c • p.2)) :=
    measurable_fst.prodMk ((measurable_const_smul c).comp measurable_snd)
  rw [extremalCov_def, extremalCov_def,
    Measure.restrict_map hm (measurableSet_openAnnulusSet (H × H) 1)]
  have hpre : (fun p : H × H ↦ (p.1, c • p.2)) ⁻¹' openAnnulusSet (H × H) 1 =
      openAnnulusSet (H × H) 1 := by
    ext ⟨x, y⟩; simp [norm_smul, Real.norm_eq_abs, hc]
  rw [hpre, integral_map hm.aemeasurable
    (continuous_fst.inner continuous_snd).measurable.aestronglyMeasurable,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ⟨x, y⟩ ↦ real_inner_smul_right x y c)

/-- Scaling the exponent measure by `c : ℝ≥0∞` scales `extremalCov` by `c.toReal`. -/
theorem extremalCov_smul_measure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] (μ : Measure (H × H)) (c : ℝ≥0∞) :
    extremalCov (c • μ) = c.toReal * extremalCov μ := by
  rw [extremalCov_def, extremalCov_def, Measure.restrict_smul, integral_smul_measure, smul_eq_mul]

/-- Positive finite measure scaling leaves `extremalCorr` invariant. -/
theorem extremalCorr_smul_measure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] (μ : Measure (H × H)) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ∞) :
    extremalCorr (c • μ) = extremalCorr μ := by
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc_top
  rw [extremalCorr_def, extremalCorr_def, extremalCov_smul_measure,
    extremalStdFst_def, extremalStdSnd_def, extremalStdFst_def, extremalStdSnd_def,
    extremalVarFst_def, extremalVarSnd_def, extremalVarFst_def, extremalVarSnd_def,
    Measure.restrict_smul, integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    Real.sqrt_mul hc_pos.le, Real.sqrt_mul hc_pos.le]
  rw [show √c.toReal * √(∫ p in openAnnulusSet (H × H) 1, ‖p.1‖ ^ 2 ∂μ) *
      (√c.toReal * √(∫ p in openAnnulusSet (H × H) 1, ‖p.2‖ ^ 2 ∂μ)) =
      (√c.toReal * √c.toReal) *
        (√(∫ p in openAnnulusSet (H × H) 1, ‖p.1‖ ^ 2 ∂μ) *
          √(∫ p in openAnnulusSet (H × H) 1, ‖p.2‖ ^ 2 ∂μ)) by ring,
    Real.mul_self_sqrt hc_pos.le]
  exact mul_div_mul_left _ _ hc_pos.ne'

/-- Diagonal spatial dilation `(x, y) ↦ c • (x, y)` (`c > 0`) scales a homogeneous measure's
restriction to `{1 < ‖p‖}` by `c ^ α` and hence leaves `extremalCorr` invariant. -/
theorem extremalCorr_map_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {μ : Measure (H × H)}
    {α c : ℝ} (hμ : IsHomogeneousAwayFromZero μ α) (hc : 0 < c) :
    extremalCorr (μ.map (fun p : H × H ↦ c • p)) = extremalCorr μ := by
  have hm : Measurable (fun p : H × H ↦ c • p) := measurable_const_smul c
  have hrest : (μ.map (fun p : H × H ↦ c • p)).restrict (openAnnulusSet (H × H) 1) =
      (ENNReal.ofReal (c ^ α) • μ).restrict (openAnnulusSet (H × H) 1) := by
    ext A hA
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
      Measure.map_apply hm (hA.inter (measurableSet_openAnnulusSet (H × H) 1)), smul_apply,
      smul_eq_mul]
    have hpre : (fun p : H × H ↦ c • p) ⁻¹' (A ∩ openAnnulusSet (H × H) 1) =
        c⁻¹ • (A ∩ openAnnulusSet (H × H) 1) := by
      ext p; refine ⟨fun hp ↦ ⟨c • p, hp, inv_smul_smul₀ hc.ne' p⟩, ?_⟩
      rintro ⟨q, hq, rfl⟩
      simp only [mem_preimage, smul_inv_smul₀ hc.ne']
      exact hq
    have h0 : (0 : H × H) ∉ A ∩ openAnnulusSet (H × H) 1 := fun h ↦ by
      have h1 := (mem_openAnnulusSet 1 (0 : H × H)).mp h.2
      rw [norm_zero] at h1; linarith
    rw [hpre, hμ.measure_smul_set (inv_pos.mpr hc)
      (hA.inter (measurableSet_openAnnulusSet (H × H) 1)) h0,
      Real.inv_rpow hc.le, Real.rpow_neg hc.le, inv_inv]
  have heq : extremalCorr (μ.map (fun p : H × H ↦ c • p)) =
      extremalCorr (ENNReal.ofReal (c ^ α) • μ) := by
    simp only [extremalCorr_def, extremalCov_def, extremalStdFst_def, extremalStdSnd_def,
      extremalVarFst_def, extremalVarSnd_def, hrest, Measure.restrict_smul]
  rw [heq]
  exact extremalCorr_smul_measure μ
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc α)).ne' ENNReal.ofReal_ne_top

end PopulationExtremalCorr

/-! ### 2. Polar representation (`eq:cov_pol`) and marginal non-degeneracy -/

section PolarAndNonDegeneracy

private lemma abs_inner_sphere_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (θ : Metric.sphere (0 : H × H) 1) :
    |⟪(θ : H × H).1, (θ : H × H).2⟫_ℝ| ≤ 1 := by
  have hθ : ‖(θ : H × H)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  calc |⟪(θ : H × H).1, (θ : H × H).2⟫_ℝ|
      ≤ ‖(θ : H × H).1‖ * ‖(θ : H × H).2‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖(θ : H × H)‖ * ‖(θ : H × H)‖ :=
        mul_le_mul (norm_fst_le _) (norm_snd_le _) (norm_nonneg _) (norm_nonneg _)
    _ = 1 := by rw [hθ, mul_one]

private lemma integrable_sphere_of_norm_le_one {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} (hne : μ ≠ 0) (hfin : IsFiniteAwayFromZero μ)
    {α : ℝ} (hμ : IsHomogeneousAwayFromZero μ α) {f : H × H → ℝ}
    (hf_cont : Continuous f) (hf_le : ∀ θ : Metric.sphere (0 : H × H) 1, |f θ| ≤ 1) :
    Integrable (fun θ : Metric.sphere (0 : H × H) 1 ↦ f θ) (angularMeasure μ) := by
  let _ : IsProbabilityMeasure (angularMeasure μ) :=
    hμ.isProbabilityMeasure_angularMeasure hne hfin
  refine (integrable_const (1 : ℝ)).mono'
    (hf_cont.comp continuous_subtype_val).measurable.aestronglyMeasurable
    (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_eq_abs]; exact hf_le θ

private lemma integrable_sphere_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} (hne : μ ≠ 0) (hfin : IsFiniteAwayFromZero μ)
    {α : ℝ} (hμ : IsHomogeneousAwayFromZero μ α) :
    Integrable (fun θ : Metric.sphere (0 : H × H) 1 ↦ ⟪(θ : H × H).1, (θ : H × H).2⟫_ℝ)
      (angularMeasure μ) :=
  integrable_sphere_of_norm_le_one hne hfin hμ (continuous_fst.inner continuous_snd)
    abs_inner_sphere_le_one

private lemma integrable_sphere_fst_sq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} (hne : μ ≠ 0) (hfin : IsFiniteAwayFromZero μ)
    {α : ℝ} (hμ : IsHomogeneousAwayFromZero μ α) :
    Integrable (fun θ : Metric.sphere (0 : H × H) 1 ↦ ‖(θ : H × H).1‖ ^ 2)
      (angularMeasure μ) :=
  integrable_sphere_of_norm_le_one hne hfin hμ ((continuous_norm.comp continuous_fst).pow 2)
    fun θ ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hθ : ‖(θ : H × H)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      simpa [hθ] using pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (θ : H × H)) 2

private lemma integrable_sphere_snd_sq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} (hne : μ ≠ 0) (hfin : IsFiniteAwayFromZero μ)
    {α : ℝ} (hμ : IsHomogeneousAwayFromZero μ α) :
    Integrable (fun θ : Metric.sphere (0 : H × H) 1 ↦ ‖(θ : H × H).2‖ ^ 2)
      (angularMeasure μ) :=
  integrable_sphere_of_norm_le_one hne hfin hμ ((continuous_norm.comp continuous_snd).pow 2)
    fun θ ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hθ : ‖(θ : H × H)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      simpa [hθ] using pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (θ : H × H)) 2

/-- **Polar representation of extremal covariance (`eq:cov_pol`, `ecc.tex:448-451`)**. -/
theorem extremalCov_polar {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hne : μ ≠ 0)
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α) :
    extremalCov μ = μ.real (openAnnulusSet (H × H) 1) * (α / (α - 2)) *
      ∫ θ : Metric.sphere (0 : H × H) 1, ⟪(θ : H × H).1, (θ : H × H).2⟫_ℝ
        ∂angularMeasure μ := by
  rw [extremalCov_def, openAnnulusSet_def]
  exact hμ.setIntegral_norm_gt_one_of_sq_homogeneous hα hne hfin
    (continuous_fst.inner continuous_snd).measurable.aestronglyMeasurable
    (integrable_sphere_inner hne hfin hμ)
    fun r hr θ ↦ by
      simp [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, real_inner_smul_right, sq]; ring

/-- Unit-ball normalized polar representation of `extremalCov` (`eq:cov_pol`). -/
theorem extremalCov_polar_of_normalized {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hfin : IsFiniteAwayFromZero μ)
    (hμ : IsHomogeneousAwayFromZero μ α) (hμ1 : μ (openAnnulusSet (H × H) 1) = 1) :
    extremalCov μ = (α / (α - 2)) *
      ∫ θ : Metric.sphere (0 : H × H) 1, ⟪(θ : H × H).1, (θ : H × H).2⟫_ℝ
        ∂angularMeasure μ := by
  have hne : μ ≠ 0 := fun h0 ↦ by simp [h0] at hμ1
  have hr : μ.real (openAnnulusSet (H × H) 1) = 1 := by rw [Measure.real, hμ1, ENNReal.toReal_one]
  rw [extremalCov_polar hα hne hfin hμ, hr, one_mul]

/-- Polar representation of `extremalVarFst`. -/
theorem extremalVarFst_polar {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hne : μ ≠ 0)
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α) :
    extremalVarFst μ = μ.real (openAnnulusSet (H × H) 1) * (α / (α - 2)) *
      ∫ θ : Metric.sphere (0 : H × H) 1, ‖(θ : H × H).1‖ ^ 2 ∂angularMeasure μ := by
  rw [extremalVarFst_def, openAnnulusSet_def]
  exact hμ.setIntegral_norm_gt_one_of_sq_homogeneous hα hne hfin
    ((continuous_norm.comp continuous_fst).pow 2).measurable.aestronglyMeasurable
    (integrable_sphere_fst_sq hne hfin hμ)
    fun r hr θ ↦ by simp [Prod.smul_fst, norm_smul, Real.norm_of_nonneg hr.le, mul_pow]

/-- Unit-ball normalized polar representation of `extremalVarFst`. -/
theorem extremalVarFst_polar_of_normalized {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hfin : IsFiniteAwayFromZero μ)
    (hμ : IsHomogeneousAwayFromZero μ α) (hμ1 : μ (openAnnulusSet (H × H) 1) = 1) :
    extremalVarFst μ = (α / (α - 2)) *
      ∫ θ : Metric.sphere (0 : H × H) 1, ‖(θ : H × H).1‖ ^ 2 ∂angularMeasure μ := by
  have hne : μ ≠ 0 := fun h0 ↦ by simp [h0] at hμ1
  have hr : μ.real (openAnnulusSet (H × H) 1) = 1 := by rw [Measure.real, hμ1, ENNReal.toReal_one]
  rw [extremalVarFst_polar hα hne hfin hμ, hr, one_mul]

/-- Polar representation of `extremalVarSnd`. -/
theorem extremalVarSnd_polar {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hne : μ ≠ 0)
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α) :
    extremalVarSnd μ = μ.real (openAnnulusSet (H × H) 1) * (α / (α - 2)) *
      ∫ θ : Metric.sphere (0 : H × H) 1, ‖(θ : H × H).2‖ ^ 2 ∂angularMeasure μ := by
  rw [extremalVarSnd_def, openAnnulusSet_def]
  exact hμ.setIntegral_norm_gt_one_of_sq_homogeneous hα hne hfin
    ((continuous_norm.comp continuous_snd).pow 2).measurable.aestronglyMeasurable
    (integrable_sphere_snd_sq hne hfin hμ)
    fun r hr θ ↦ by simp [Prod.smul_snd, norm_smul, Real.norm_of_nonneg hr.le, mul_pow]

/-- Unit-ball normalized polar representation of `extremalVarSnd`. -/
theorem extremalVarSnd_polar_of_normalized {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hfin : IsFiniteAwayFromZero μ)
    (hμ : IsHomogeneousAwayFromZero μ α) (hμ1 : μ (openAnnulusSet (H × H) 1) = 1) :
    extremalVarSnd μ = (α / (α - 2)) *
      ∫ θ : Metric.sphere (0 : H × H) 1, ‖(θ : H × H).2‖ ^ 2 ∂angularMeasure μ := by
  have hne : μ ≠ 0 := fun h0 ↦ by simp [h0] at hμ1
  have hr : μ.real (openAnnulusSet (H × H) 1) = 1 := by rw [Measure.real, hμ1, ENNReal.toReal_one]
  rw [extremalVarSnd_polar hα hne hfin hμ, hr, one_mul]

/-- Integrability of `⟪p.1, p.2⟫_ℝ` on `openAnnulusSet (H × H) 1` when `2 < α`. -/
theorem integrableOn_inner_of_homogeneous {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hfin : IsFiniteAwayFromZero μ)
    (hμ : IsHomogeneousAwayFromZero μ α) :
    IntegrableOn (fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ) (openAnnulusSet (H × H) 1) μ :=
  (integrableOn_of_abs_le_sq_norm_of_homogeneous hα hfin hμ one_pos
    (continuous_fst.inner continuous_snd).measurable.aestronglyMeasurable (C := 1) fun p ↦ by
      rw [one_mul, sq]
      exact (abs_real_inner_le_norm p.1 p.2).trans
        (mul_le_mul (norm_fst_le p) (norm_snd_le p) (norm_nonneg _) (norm_nonneg _))).1

/-- Integrability of `‖p.1‖ ^ 2` on `openAnnulusSet (H × H) 1` when `2 < α`. -/
theorem integrableOn_fst_sq_of_homogeneous {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {μ : Measure (H × H)}
    {α : ℝ} (hα : 2 < α) (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α) :
    IntegrableOn (fun p : H × H ↦ ‖p.1‖ ^ 2) (openAnnulusSet (H × H) 1) μ :=
  (integrableOn_of_abs_le_sq_norm_of_homogeneous hα hfin hμ one_pos
    ((continuous_norm.comp continuous_fst).pow 2).measurable.aestronglyMeasurable (C := 1)
    fun p ↦ by
      rw [one_mul, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2).1

/-- Integrability of `‖p.2‖ ^ 2` on `openAnnulusSet (H × H) 1` when `2 < α`. -/
theorem integrableOn_snd_sq_of_homogeneous {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {μ : Measure (H × H)}
    {α : ℝ} (hα : 2 < α) (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α) :
    IntegrableOn (fun p : H × H ↦ ‖p.2‖ ^ 2) (openAnnulusSet (H × H) 1) μ :=
  (integrableOn_of_abs_le_sq_norm_of_homogeneous hα hfin hμ one_pos
    ((continuous_norm.comp continuous_snd).pow 2).measurable.aestronglyMeasurable (C := 1)
    fun p ↦ by
      rw [one_mul, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2).1

private lemma integral_annulus_clm_sq_pos {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hfin : IsFiniteAwayFromZero μ)
    (hμ : IsHomogeneousAwayFromZero μ α) (π : H × H →L[ℝ] H)
    (hπ_le : ∀ p : H × H, ‖π p‖ ≤ ‖p‖) (hπ_ne : μ {p : H × H | π p ≠ 0} ≠ 0) :
    0 < ∫ p in openAnnulusSet (H × H) 1, ‖π p‖ ^ 2 ∂μ := by
  let A : ℕ → Set (H × H) := fun k ↦ {p : H × H | 1 / ((k : ℝ) + 1) < ‖π p‖}
  have hunion : (⋃ k : ℕ, A k) = {p : H × H | π p ≠ 0} := by
    ext p; simp only [mem_iUnion, mem_ofPred_eq, ne_eq, A]
    refine ⟨fun ⟨k, hk⟩ hp0 ↦ ?_, fun hp0 ↦ exists_nat_one_div_lt (norm_pos_iff.mpr hp0)⟩
    rw [hp0, norm_zero] at hk; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  have hex : ∃ k : ℕ, μ (A k) ≠ 0 := by
    by_contra hall; push Not at hall; exact hπ_ne (hunion ▸ measure_iUnion_null hall)
  obtain ⟨k, hk⟩ := hex
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε : 0 < ε := by positivity
  have hA_meas : MeasurableSet (A k) :=
    (isOpen_lt continuous_const (continuous_norm.comp π.continuous)).measurableSet
  have h0 : (0 : H × H) ∉ A k := by
    simp only [A, mem_ofPred_eq, map_zero, norm_zero, not_lt]; exact hε.le
  let S₁ : Set (H × H) := {p : H × H | 1 < ‖π p‖}
  have hsmul : ε⁻¹ • A k = S₁ := by
    ext p; simp only [mem_smul_set, mem_ofPred_eq, A, S₁]; constructor
    · rintro ⟨q, hq, rfl⟩
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), lt_inv_mul_iff₀ hε,
        mul_one]
      exact hq
    · intro hp; refine ⟨ε • p, ?_, inv_smul_smul₀ hε.ne' p⟩
      rw [map_smul, norm_smul, Real.norm_of_nonneg hε.le]
      exact (lt_mul_iff_one_lt_right hε).mpr hp
  have hS₁_ne : μ S₁ ≠ 0 := by
    rw [← hsmul, hμ.measure_smul_set (inv_pos.mpr hε) hA_meas h0]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (inv_pos.mpr hε) _)).ne' hk
  have hS₁_sub_gt : S₁ ⊆ {p : H × H | 1 < ‖p‖} := fun p (hp : p ∈ S₁) ↦
    lt_of_lt_of_le hp (hπ_le p)
  have hS₁_lt : μ S₁ < ∞ :=
    (measure_mono hS₁_sub_gt).trans_lt hfin.measure_gt_one_lt_top
  have hS₁_sub : S₁ ⊆ openAnnulusSet (H × H) 1 := by
    rw [openAnnulusSet_def]; exact hS₁_sub_gt
  have hS₁_pos : 0 < μ.real S₁ := ENNReal.toReal_pos hS₁_ne hS₁_lt.ne
  have hS₁_meas : MeasurableSet S₁ :=
    (isOpen_lt continuous_const (continuous_norm.comp π.continuous)).measurableSet
  have hint : IntegrableOn (fun p : H × H ↦ ‖π p‖ ^ 2) (openAnnulusSet (H × H) 1) μ :=
    (integrableOn_of_abs_le_sq_norm_of_homogeneous hα hfin hμ one_pos
      (by fun_prop : Continuous fun p : H × H ↦ ‖π p‖ ^ 2).measurable.aestronglyMeasurable
      (C := 1) fun p ↦ by
        rw [one_mul, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hπ_le p) 2).1
  calc (0 : ℝ) < μ.real S₁ := hS₁_pos
    _ = ∫ _ in S₁, (1 : ℝ) ∂μ := by simp [Measure.real]
    _ ≤ ∫ p in S₁, ‖π p‖ ^ 2 ∂μ := by
        refine setIntegral_mono_on (integrableOn_const hS₁_lt.ne) (hint.mono_set hS₁_sub)
          hS₁_meas fun p hp ↦ ?_
        have h1 : (1 : ℝ) < ‖π p‖ := hp
        nlinarith
    _ ≤ ∫ p in openAnnulusSet (H × H) 1, ‖π p‖ ^ 2 ∂μ :=
        setIntegral_mono_set hint (ae_of_all _ fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hS₁_sub)

/-- Positivity of `extremalVarFst μ` when `2 < α` and `μ {p | p.1 ≠ 0} ≠ 0`. -/
theorem extremalVarFst_pos_of_fst_ne_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hfin : IsFiniteAwayFromZero μ)
    (hμ : IsHomogeneousAwayFromZero μ α) (hfst : μ {p : H × H | p.1 ≠ 0} ≠ 0) :
    0 < extremalVarFst μ := by
  rw [extremalVarFst_def]
  exact integral_annulus_clm_sq_pos hα hfin hμ (ContinuousLinearMap.fst ℝ H H) norm_fst_le hfst

/-- Positivity of `extremalVarSnd μ` when `2 < α` and `μ {p | p.2 ≠ 0} ≠ 0`. -/
theorem extremalVarSnd_pos_of_snd_ne_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hfin : IsFiniteAwayFromZero μ)
    (hμ : IsHomogeneousAwayFromZero μ α) (hsnd : μ {p : H × H | p.2 ≠ 0} ≠ 0) :
    0 < extremalVarSnd μ := by
  rw [extremalVarSnd_def]
  exact integral_annulus_clm_sq_pos hα hfin hμ (ContinuousLinearMap.snd ℝ H H) norm_snd_le hsnd

/-- Positivity of `extremalVarFst μ` when `2 < α` and `marginalFstMeasure μ ≠ 0`. -/
theorem extremalVarFst_pos_of_marginal {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hfin : IsFiniteAwayFromZero μ)
    (hμ : IsHomogeneousAwayFromZero μ α) (hmarg : marginalFstMeasure μ ≠ 0) :
    0 < extremalVarFst μ := by
  refine extremalVarFst_pos_of_fst_ne_zero hα hfin hμ fun h0 ↦ hmarg ?_
  rw [marginalFstMeasure_def, Measure.restrict_eq_zero,
    Measure.map_apply measurable_fst (measurableSet_singleton 0).compl]
  exact h0

/-- Positivity of `extremalVarSnd μ` when `2 < α` and `marginalSndMeasure μ ≠ 0`. -/
theorem extremalVarSnd_pos_of_marginal {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hfin : IsFiniteAwayFromZero μ)
    (hμ : IsHomogeneousAwayFromZero μ α) (hmarg : marginalSndMeasure μ ≠ 0) :
    0 < extremalVarSnd μ := by
  refine extremalVarSnd_pos_of_snd_ne_zero hα hfin hμ fun h0 ↦ hmarg ?_
  rw [marginalSndMeasure_def, Measure.restrict_eq_zero,
    Measure.map_apply measurable_snd (measurableSet_singleton 0).compl]
  exact h0

/-- Positivity of `extremalStdFst μ` when `2 < α` and `marginalFstMeasure μ ≠ 0`. -/
theorem extremalStdFst_pos_of_marginal {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hfin : IsFiniteAwayFromZero μ)
    (hμ : IsHomogeneousAwayFromZero μ α) (hmarg : marginalFstMeasure μ ≠ 0) :
    0 < extremalStdFst μ :=
  Real.sqrt_pos.mpr (extremalVarFst_pos_of_marginal hα hfin hμ hmarg)

/-- Positivity of `extremalStdSnd μ` when `2 < α` and `marginalSndMeasure μ ≠ 0`. -/
theorem extremalStdSnd_pos_of_marginal {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hfin : IsFiniteAwayFromZero μ)
    (hμ : IsHomogeneousAwayFromZero μ α) (hmarg : marginalSndMeasure μ ≠ 0) :
    0 < extremalStdSnd μ :=
  Real.sqrt_pos.mpr (extremalVarSnd_pos_of_marginal hα hfin hμ hmarg)

end PolarAndNonDegeneracy

/-! ### 3. Cauchy–Schwarz, alignment, Table `t:ga`, and independence -/

section CauchySchwarzAndTableGa

/-- **Extremal Cauchy–Schwarz inequality**: `|σ_XY| ≤ σ_X * σ_Y` for `α > 2`. -/
theorem abs_extremalCov_le_mul_std {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hfin : IsFiniteAwayFromZero μ)
    (hμ : IsHomogeneousAwayFromZero μ α) :
    |extremalCov μ| ≤ extremalStdFst μ * extremalStdSnd μ := by
  let ν := μ.restrict (openAnnulusSet (H × H) 1)
  have h1 : Integrable (fun p : H × H ↦ ‖p.1‖ ^ 2) ν :=
    integrableOn_fst_sq_of_homogeneous hα hfin hμ
  have h2 : Integrable (fun p : H × H ↦ ‖p.2‖ ^ 2) ν :=
    integrableOn_snd_sq_of_homogeneous hα hfin hμ
  have h12 : Integrable (fun p : H × H ↦ ‖p.1‖ * ‖p.2‖) ν :=
    (integrableOn_of_abs_le_sq_norm_of_homogeneous hα hfin hμ one_pos
      (by fun_prop : Continuous fun p : H × H ↦ ‖p.1‖ * ‖p.2‖).measurable.aestronglyMeasurable
      (C := 1) fun p ↦ by
        rw [one_mul, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), sq]
        exact mul_le_mul (norm_fst_le p) (norm_snd_le p) (norm_nonneg _) (norm_nonneg _)).1
  let A : ℝ := extremalVarFst μ
  let B : ℝ := ∫ p : H × H, ‖p.1‖ * ‖p.2‖ ∂ν
  let C : ℝ := extremalVarSnd μ
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcov_le_B : |extremalCov μ| ≤ B := by
    rw [extremalCov_def, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact integral_mono (integrableOn_inner_of_homogeneous hα hfin hμ).norm h12 fun p ↦ by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm p.1 p.2
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    have hnn : 0 ≤ ∫ p : H × H, (t * ‖p.1‖ - ‖p.2‖) ^ 2 ∂ν :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have heq : (fun p : H × H ↦ (t * ‖p.1‖ - ‖p.2‖) ^ 2) =
        fun p : H × H ↦ (t ^ 2 * ‖p.1‖ ^ 2 - 2 * t * (‖p.1‖ * ‖p.2‖)) + ‖p.2‖ ^ 2 := by
      ext p; ring
    have hsub : Integrable (fun p : H × H ↦ t ^ 2 * ‖p.1‖ ^ 2 - 2 * t * (‖p.1‖ * ‖p.2‖)) ν :=
      (h1.const_mul (t ^ 2)).sub (h12.const_mul (2 * t))
    have heval : ∫ p : H × H, (t * ‖p.1‖ - ‖p.2‖) ^ 2 ∂ν = t ^ 2 * A - 2 * t * B + C := by
      rw [heq, integral_add hsub h2,
        integral_sub (h1.const_mul (t ^ 2)) (h12.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]; rfl
    linarith
  have hB_sq : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hBne
        have hBpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hBne)
        have hq := hquad ((C + 1) / (2 * B))
        rw [hA0, mul_zero, zero_sub, show 2 * ((C + 1) / (2 * B)) * B = C + 1 by
          field_simp [hBpos.ne']] at hq
        linarith
      rw [hB0, hA0, zero_mul, sq, zero_mul]
    · have hApos : 0 < A := lt_of_le_of_ne (extremalVarFst_nonneg μ) (Ne.symm hA0)
      have hq := hquad (B / A)
      have hcalc : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
        field_simp [hApos.ne']; ring
      rw [hcalc] at hq
      exact (div_le_iff₀ hApos).mp (sub_nonneg.mp hq) |>.trans_eq (mul_comm C A)
  have hsq : |extremalCov μ| ^ 2 ≤ (extremalStdFst μ * extremalStdSnd μ) ^ 2 := by
    calc |extremalCov μ| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcov_le_B 2
      _ ≤ A * C := hB_sq
      _ = extremalStdFst μ ^ 2 * extremalStdSnd μ ^ 2 := by
          rw [extremalStdFst_sq, extremalStdSnd_sq]
      _ = (extremalStdFst μ * extremalStdSnd μ) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (extremalStdFst_nonneg μ)
    (extremalStdSnd_nonneg μ))).2

/-- **Range of extremal correlation (`ecc.tex:497`)**: `-1 ≤ ρ_XY ≤ 1` (`|ρ_XY| ≤ 1`). -/
theorem abs_extremalCorr_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hfin : IsFiniteAwayFromZero μ)
    (hμ : IsHomogeneousAwayFromZero μ α) :
    |extremalCorr μ| ≤ 1 := by
  rw [extremalCorr_def]
  by_cases hd : extremalStdFst μ * extremalStdSnd μ = 0
  · simp [hd]
  · have hd_pos : 0 < extremalStdFst μ * extremalStdSnd μ := lt_of_le_of_ne
      (mul_nonneg (extremalStdFst_nonneg μ) (extremalStdSnd_nonneg μ)) (Ne.symm hd)
    rw [abs_div, abs_of_pos hd_pos]
    exact div_le_one_of_le₀ (abs_extremalCov_le_mul_std hα hfin hμ) hd_pos.le

/-- Perfect positive linear alignment `p.2 = c • p.1` (`c > 0`) on `{1 < ‖p‖}` yields
`extremalCorr μ = 1`. -/
theorem extremalCorr_eq_one_of_aligned {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] {μ : Measure (H × H)} {c : ℝ} (hc : 0 < c)
    (h_ae : ∀ᵐ p ∂(μ.restrict (openAnnulusSet (H × H) 1)), p.2 = c • p.1)
    (hpos : 0 < extremalVarFst μ) :
    extremalCorr μ = 1 := by
  have hcov : extremalCov μ = c * extremalVarFst μ := by
    rw [extremalCov_def, extremalVarFst_def, ← integral_const_mul]
    refine integral_congr_ae (h_ae.mono fun p hp ↦ ?_)
    dsimp only; rw [hp, real_inner_smul_right, real_inner_self_eq_norm_mul_norm, sq]
  have hsnd : extremalVarSnd μ = c ^ 2 * extremalVarFst μ := by
    rw [extremalVarSnd_def, extremalVarFst_def, ← integral_const_mul]
    refine integral_congr_ae (h_ae.mono fun p hp ↦ ?_)
    dsimp only; rw [hp, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
  rw [extremalCorr_def, hcov, extremalStdSnd_def, hsnd, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc.le, ← extremalStdFst_def]
  have heq : extremalStdFst μ * (c * extremalStdFst μ) = c * extremalVarFst μ := by
    calc extremalStdFst μ * (c * extremalStdFst μ) = c * extremalStdFst μ ^ 2 := by ring
      _ = c * extremalVarFst μ := by rw [extremalStdFst_sq]
  rw [heq]; exact div_self (mul_pos hc hpos).ne'

/-- Perfect negative linear alignment `p.2 = c • p.1` (`c < 0`) on `{1 < ‖p‖}` yields
`extremalCorr μ = -1`. -/
theorem extremalCorr_eq_neg_one_of_opposite {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] {μ : Measure (H × H)} {c : ℝ} (hc : c < 0)
    (h_ae : ∀ᵐ p ∂(μ.restrict (openAnnulusSet (H × H) 1)), p.2 = c • p.1)
    (hpos : 0 < extremalVarFst μ) :
    extremalCorr μ = -1 := by
  have hcov : extremalCov μ = c * extremalVarFst μ := by
    rw [extremalCov_def, extremalVarFst_def, ← integral_const_mul]
    refine integral_congr_ae (h_ae.mono fun p hp ↦ ?_)
    dsimp only; rw [hp, real_inner_smul_right, real_inner_self_eq_norm_mul_norm, sq]
  have hsnd : extremalVarSnd μ = c ^ 2 * extremalVarFst μ := by
    rw [extremalVarSnd_def, extremalVarFst_def, ← integral_const_mul]
    refine integral_congr_ae (h_ae.mono fun p hp ↦ ?_)
    dsimp only; rw [hp, norm_smul, Real.norm_eq_abs, abs_of_neg hc, mul_pow, neg_sq]
  rw [extremalCorr_def, hcov, extremalStdSnd_def, hsnd, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, abs_of_neg hc, ← extremalStdFst_def]
  have heq : extremalStdFst μ * (-c * extremalStdFst μ) = -(c * extremalVarFst μ) := by
    calc extremalStdFst μ * (-c * extremalStdFst μ) = -(c * extremalStdFst μ ^ 2) := by ring
      _ = -(c * extremalVarFst μ) := by rw [extremalStdFst_sq]
  rw [heq, div_neg, div_self (mul_ne_zero hc.ne hpos.ne')]

/-- Table `t:ga` positive regime: `0 < ⟪p.1, p.2⟫_ℝ` a.e. on `{1 < ‖p‖}` implies
`0 < extremalCov μ`. -/
theorem extremalCov_pos_of_ae_inner_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hne : μ ≠ 0)
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α)
    (hpos : ∀ᵐ p ∂(μ.restrict (openAnnulusSet (H × H) 1)), 0 < ⟪p.1, p.2⟫_ℝ) :
    0 < extremalCov μ := by
  rw [extremalCov_def]
  refine (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h ↦ h.le)
    (integrableOn_inner_of_homogeneous hα hfin hμ)).mpr ?_
  have hsupp : μ.restrict (openAnnulusSet (H × H) 1)
      (Function.support fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ) = μ (openAnnulusSet (H × H) 1) := by
    have hcomp : μ.restrict (openAnnulusSet (H × H) 1)
        (Function.support fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ)ᶜ = 0 := by
      change (μ.restrict (openAnnulusSet (H × H) 1)) {p : H × H | ¬ ⟪p.1, p.2⟫_ℝ ≠ 0} = 0
      rw [← ae_iff]
      exact hpos.mono fun _ h ↦ h.ne'
    have h_add := measure_add_measure_compl (μ := μ.restrict (openAnnulusSet (H × H) 1))
      (s := Function.support fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ)
      (isOpen_ne.preimage (continuous_fst.inner continuous_snd)).measurableSet
    rw [hcomp, add_zero, Measure.restrict_apply_univ] at h_add; exact h_add
  rw [hsupp, openAnnulusSet_def]; exact hμ.measure_gt_one_pos hne hfin

/-- Table `t:ga` negative regime: `⟪p.1, p.2⟫_ℝ < 0` a.e. on `{1 < ‖p‖}` implies
`extremalCov μ < 0`. -/
theorem extremalCov_neg_of_ae_inner_neg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hne : μ ≠ 0)
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α)
    (hneg : ∀ᵐ p ∂(μ.restrict (openAnnulusSet (H × H) 1)), ⟪p.1, p.2⟫_ℝ < 0) :
    extremalCov μ < 0 := by
  have hpos_neg : 0 < -extremalCov μ := by
    rw [extremalCov_def, ← integral_neg]
    refine (integral_pos_iff_support_of_nonneg_ae (hneg.mono fun _ h ↦ neg_nonneg.mpr h.le)
      (integrableOn_inner_of_homogeneous hα hfin hμ).neg).mpr ?_
    have hcomp : μ.restrict (openAnnulusSet (H × H) 1)
        (Function.support fun p : H × H ↦ -⟪p.1, p.2⟫_ℝ)ᶜ = 0 := by
      change (μ.restrict (openAnnulusSet (H × H) 1)) {p : H × H | ¬ (-⟪p.1, p.2⟫_ℝ) ≠ 0} = 0
      rw [← ae_iff]; exact hneg.mono fun _ h ↦ (neg_pos.mpr h).ne'
    have h_add := measure_add_measure_compl (μ := μ.restrict (openAnnulusSet (H × H) 1))
      (s := Function.support fun p : H × H ↦ -⟪p.1, p.2⟫_ℝ)
      (isOpen_ne.preimage (continuous_fst.inner continuous_snd).neg).measurableSet
    rw [hcomp, add_zero, Measure.restrict_apply_univ] at h_add
    rw [h_add, openAnnulusSet_def]; exact hμ.measure_gt_one_pos hne hfin
  linarith

/-- Table `t:ga` orthogonal regime: `⟪p.1, p.2⟫_ℝ = 0` a.e. on `{1 < ‖p‖}` implies
`extremalCov μ = 0`. -/
theorem extremalCov_eq_zero_of_ae_inner_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] {μ : Measure (H × H)}
    (hzero : ∀ᵐ p ∂(μ.restrict (openAnnulusSet (H × H) 1)), ⟪p.1, p.2⟫_ℝ = 0) :
    extremalCov μ = 0 := by
  rw [extremalCov_def]; exact integral_eq_zero_of_ae hzero

/-- Asymptotic independence (`μ {p | p.1 ≠ 0 ∧ p.2 ≠ 0} = 0`) implies `extremalCov μ = 0`. -/
theorem extremalCov_eq_zero_of_asymptotic_indep {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] {μ : Measure (H × H)}
    (hind : μ {p : H × H | p.1 ≠ 0 ∧ p.2 ≠ 0} = 0) :
    extremalCov μ = 0 := by
  refine extremalCov_eq_zero_of_ae_inner_zero (ae_restrict_of_ae ?_)
  rw [ae_iff]; refine measure_mono_null (fun p hp ↦ ?_) hind
  by_contra hnot; simp only [mem_ofPred_eq, ne_eq, not_and_or, not_not] at hnot hp
  rcases hnot with h1 | h2
  · exact hp (by rw [h1, inner_zero_left])
  · exact hp (by rw [h2, inner_zero_right])

/-- Asymptotic independence (`μ {p | p.1 ≠ 0 ∧ p.2 ≠ 0} = 0`) implies `extremalCorr μ = 0`. -/
theorem extremalCorr_eq_zero_of_asymptotic_indep {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] {μ : Measure (H × H)}
    (hind : μ {p : H × H | p.1 ≠ 0 ∧ p.2 ≠ 0} = 0) :
    extremalCorr μ = 0 := by
  rw [extremalCorr_def, extremalCov_eq_zero_of_asymptotic_indep hind, zero_div]

/-- Angular asymptotic independence (`(θ : H × H).1 = 0 ∨ (θ : H × H).2 = 0` a.e. under
`angularMeasure μ`) implies `extremalCov μ = 0` for `α > 2`. -/
theorem extremalCov_eq_zero_of_angular_asymptotic_indep {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hne : μ ≠ 0)
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α)
    (hind : ∀ᵐ θ : Metric.sphere (0 : H × H) 1 ∂angularMeasure μ,
      (θ : H × H).1 = 0 ∨ (θ : H × H).2 = 0) :
    extremalCov μ = 0 := by
  rw [extremalCov_polar hα hne hfin hμ]
  have hint : ∫ θ : Metric.sphere (0 : H × H) 1, ⟪(θ : H × H).1, (θ : H × H).2⟫_ℝ
      ∂angularMeasure μ = 0 :=
    integral_eq_zero_of_ae (hind.mono fun θ hθ ↦ by
      dsimp only [Pi.zero_apply]
      rcases hθ with h1 | h2
      · rw [h1, inner_zero_left]
      · rw [h2, inner_zero_right])
  rw [hint, mul_zero]

/-- Angular asymptotic independence implies `extremalCorr μ = 0` for `α > 2`. -/
theorem extremalCorr_eq_zero_of_angular_asymptotic_indep {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hne : μ ≠ 0)
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α)
    (hind : ∀ᵐ θ : Metric.sphere (0 : H × H) 1 ∂angularMeasure μ,
      (θ : H × H).1 = 0 ∨ (θ : H × H).2 = 0) :
    extremalCorr μ = 0 := by
  rw [extremalCorr_def, extremalCov_eq_zero_of_angular_asymptotic_indep hα hne hfin hμ hind,
    zero_div]

/-- **Independence implies asymptotic independence (`ecc.tex:499-501`)**: if `X ⟂ᵢ[P] Y` and
`(X, Y)` is regularly varying along `(b, μ)`, then `μ {p | p.1 ≠ 0 ∧ p.2 ≠ 0} = 0`. -/
theorem asymptotic_indep_of_indepFun {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [SecondCountableTopologyEither E₁ E₂] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E₁} {Y : Ω → E₂} {α : ℝ} {b : ℕ → ℝ} {μ : Measure (E₁ × E₂)}
    (hIndep : IndepFun X Y P) (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ) :
    μ {p : E₁ × E₂ | p.1 ≠ 0 ∧ p.2 ≠ 0} = 0 := by
  let B : ℕ → Set (E₁ × E₂) := fun k ↦
    {p : E₁ × E₂ | 1 / ((k : ℝ) + 1) ≤ ‖p.1‖ ∧ 1 / ((k : ℝ) + 1) ≤ ‖p.2‖}
  have hunion : {p : E₁ × E₂ | p.1 ≠ 0 ∧ p.2 ≠ 0} = ⋃ k : ℕ, B k := by
    ext p; simp only [mem_ofPred_eq, ne_eq, mem_iUnion, B]; constructor
    · rintro ⟨hp1, hp2⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min (norm_pos_iff.mpr hp1)
        (norm_pos_iff.mpr hp2))
      exact ⟨k, (hk.trans_le (min_le_left _ _)).le, (hk.trans_le (min_le_right _ _)).le⟩
    · rintro ⟨k, h1, h2⟩
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact ⟨norm_pos_iff.mp (hpos.trans_le h1), norm_pos_iff.mp (hpos.trans_le h2)⟩
  rw [hunion]; refine measure_iUnion_null fun k ↦ ?_
  let s : ℝ := (1 / ((k : ℝ) + 1)) / 2
  have hs : 0 < s := by positivity
  let A : Set (E₁ × E₂) := {p : E₁ × E₂ | s < ‖p.1‖ ∧ s < ‖p.2‖}
  have hBk_sub : B k ⊆ A := fun p ⟨h1, h2⟩ ↦ by
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact ⟨lt_of_lt_of_le (half_lt_self hk_pos) h1, lt_of_lt_of_le (half_lt_self hk_pos) h2⟩
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
      (isOpen_lt continuous_const (continuous_norm.comp continuous_snd))
  have hfin := hAlong.isFiniteAwayFromZero_limit
  have hhom := hAlong.isHomogeneousAwayFromZero_limit
  have hfront : μ (frontier A) = 0 := by
    have hsub : frontier A ⊆ (Prod.fst ⁻¹' Metric.sphere (0 : E₁) s) ∪
        (Prod.snd ⁻¹' Metric.sphere (0 : E₂) s) := by
      intro p hp
      have hsub_cl : A ⊆ {q : E₁ × E₂ | s ≤ ‖q.1‖ ∧ s ≤ ‖q.2‖} := fun q hq ↦
        ⟨hq.1.le, hq.2.le⟩
      have hcl : p ∈ {q : E₁ × E₂ | s ≤ ‖q.1‖ ∧ s ≤ ‖q.2‖} :=
        closure_minimal hsub_cl
          ((isClosed_le continuous_const (continuous_norm.comp continuous_fst)).inter
            (isClosed_le continuous_const (continuous_norm.comp continuous_snd))) hp.1
      have hnot : ¬ (s < ‖p.1‖ ∧ s < ‖p.2‖) := fun h ↦ hp.2 (hA_open.interior_eq.symm ▸ h)
      simp only [mem_union, mem_preimage, mem_sphere_zero_iff_norm]
      rcases eq_or_lt_of_le hcl.1 with h1 | h1
      · exact Or.inl h1.symm
      · exact Or.inr ((lt_or_eq_of_le hcl.2).resolve_left fun h2 ↦ hnot ⟨h1, h2⟩).symm
    have hsph1 : μ (Prod.fst ⁻¹' Metric.sphere (0 : E₁) s) = 0 := by
      have hm := hhom.fst.sphere_measure_eq_zero hfin.fst hs
      rwa [Measure.restrict_apply Metric.isClosed_sphere.measurableSet,
        inter_eq_left.mpr (subset_compl_singleton_iff.mpr
          (by rw [mem_sphere_zero_iff_norm, norm_zero]; exact hs.ne)),
        Measure.map_apply measurable_fst Metric.isClosed_sphere.measurableSet] at hm
    have hsph2 : μ (Prod.snd ⁻¹' Metric.sphere (0 : E₂) s) = 0 := by
      have hm := hhom.snd.sphere_measure_eq_zero hfin.snd hs
      rwa [Measure.restrict_apply Metric.isClosed_sphere.measurableSet,
        inter_eq_left.mpr (subset_compl_singleton_iff.mpr
          (by rw [mem_sphere_zero_iff_norm, norm_zero]; exact hs.ne)),
        Measure.map_apply measurable_snd Metric.isClosed_sphere.measurableSet] at hm
    exact measure_mono_null hsub (measure_union_null hsph1 hsph2)
  have haway : ∃ r : ℝ, 0 < r ∧ ∀ p ∈ A, r ≤ ‖p‖ :=
    ⟨s, hs, fun p hp ↦ hp.1.le.trans (norm_fst_le p)⟩
  have hlim_A := hAlong.tendstoM0.tendsto_measureReal_of_null_frontier_of_away haway hfront
  have hlim_norm := hAlong.tendsto_mul_measureReal_norm_gt hs
  have hP_zero : Tendsto (fun n : ℕ ↦ P.real {ω | b n * s < ‖(X ω, Y ω)‖}) atTop (𝓝 0) := by
    have hprod := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hlim_norm
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [Function.comp_apply]; field_simp [hn_pos.ne']
  have h_upper_zero : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * P.real {ω | b n * s < ‖(X ω, Y ω)‖}) *
        P.real {ω | b n * s < ‖(X ω, Y ω)‖}) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim_norm.mul hP_zero
  have h_squeeze : Tendsto (fun n : ℕ ↦
      (scaledTailMeasure P (fun ω ↦ (X ω, Y ω)) (n : ℝ≥0∞) (b n)).real A) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_upper_zero
    filter_upwards [hAlong.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ)),
      hAlong.aemeasurable_inv_smul] with n hbn hmeas
    have h0A : (0 : E₁ × E₂) ∉ A := fun h ↦ by
      have h1 := h.1; simp only [Prod.fst_zero, norm_zero] at h1; linarith
    have hev : (scaledTailMeasure P (fun ω ↦ (X ω, Y ω)) (n : ℝ≥0∞) (b n)).real A =
        (n : ℝ) * (P.real {ω | b n * s < ‖X ω‖} * P.real {ω | b n * s < ‖Y ω‖}) := by
      rw [Measure.real, scaledTailMeasure_apply_of_notMem hmeas hA_open.measurableSet h0A,
        ENNReal.toReal_mul, ENNReal.toReal_natCast]
      have hpre : (fun ω ↦ (b n)⁻¹ • (X ω, Y ω)) ⁻¹' A =
          (X ⁻¹' {x : E₁ | b n * s < ‖x‖}) ∩ (Y ⁻¹' {y : E₂ | b n * s < ‖y‖}) := by
        ext ω; simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, Prod.smul_fst,
          Prod.smul_snd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbn.le),
          inv_mul_eq_div, lt_div_iff₀ hbn, mul_comm s (b n), A]
      have hX_meas : MeasurableSet {x : E₁ | b n * s < ‖x‖} :=
        (isOpen_lt continuous_const continuous_norm).measurableSet
      have hY_meas : MeasurableSet {y : E₂ | b n * s < ‖y‖} :=
        (isOpen_lt continuous_const continuous_norm).measurableSet
      rw [hpre, indepFun_iff_measure_inter_preimage_eq_mul.mp hIndep _ _ hX_meas hY_meas,
        ENNReal.toReal_mul]; rfl
    rw [hev, ← mul_assoc]
    have hle1 : (n : ℝ) * P.real {ω | b n * s < ‖X ω‖} ≤
        (n : ℝ) * P.real {ω | b n * s < ‖(X ω, Y ω)‖} :=
      mul_le_mul_of_nonneg_left (measureReal_mono (fun ω (hx : b n * s < ‖X ω‖) ↦
        hx.trans_le (norm_fst_le (X ω, Y ω))) (measure_ne_top P _)) (Nat.cast_nonneg n)
    have hle2 : P.real {ω | b n * s < ‖Y ω‖} ≤ P.real {ω | b n * s < ‖(X ω, Y ω)‖} :=
      measureReal_mono (fun ω (hy : b n * s < ‖Y ω‖) ↦
        hy.trans_le (norm_snd_le (X ω, Y ω))) (measure_ne_top P _)
    exact mul_le_mul hle1 hle2 measureReal_nonneg (mul_nonneg (Nat.cast_nonneg n)
      measureReal_nonneg)
  have hμA_real : μ.real A = 0 := tendsto_nhds_unique hlim_A h_squeeze
  have hμA : μ A = 0 := by
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hμA_real
    exact hμA_real.resolve_right (hfin.measure_lt_top_of_away haway).ne
  exact measure_mono_null hBk_sub hμA

/-- Independence `X ⟂ᵢ[P] Y` implies `extremalCov μ = 0` (`ecc.tex:499-501`). -/
theorem extremalCov_eq_zero_of_indepFun {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → H}
    {α : ℝ} {b : ℕ → ℝ} {μ : Measure (H × H)} (hIndep : IndepFun X Y P)
    (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ) :
    extremalCov μ = 0 :=
  extremalCov_eq_zero_of_asymptotic_indep (asymptotic_indep_of_indepFun hIndep hAlong)

/-- Independence `X ⟂ᵢ[P] Y` implies `extremalCorr μ = 0` (`ecc.tex:499-501`). -/
theorem extremalCorr_eq_zero_of_indepFun {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → H}
    {α : ℝ} {b : ℕ → ℝ} {μ : Measure (H × H)} (hIndep : IndepFun X Y P)
    (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ) :
    extremalCorr μ = 0 :=
  extremalCorr_eq_zero_of_asymptotic_indep (asymptotic_indep_of_indepFun hIndep hAlong)

end CauchySchwarzAndTableGa

/-! ### 4. Proposition `p:sglim` (`ecc.tex:511-534`) and conditional quadratic limits -/

section PropositionSglim

private lemma integral_cond_eq_inv_mul_setIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Set Ω) (f : Ω → ℝ) :
    ∫ ω, f ω ∂P[| S] = (P.real S)⁻¹ * ∫ ω in S, f ω ∂P := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]; rfl

private lemma mul_inv_mul_cancel_left {a b c : ℝ} (ha : a ≠ 0) :
    (a * b)⁻¹ * (a * c) = b⁻¹ * c := by
  rw [mul_inv]; calc a⁻¹ * b⁻¹ * (a * c) = a⁻¹ * a * (b⁻¹ * c) := by ring
    _ = b⁻¹ * c := by rw [inv_mul_cancel₀ ha, one_mul]

/-- General tail-equivalent conditional quadratic limit on `E` (strict exceedance `{c m < ‖Z‖}`
and weak exceedance `{c m ≤ ‖Z‖}`), proved via `tendsto_integral_quadratic_of_scaledTailMeasure`.
-/
theorem tendsto_cond_quadratic_of_equiv {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → E} (hZ : AEMeasurable Z P) {α : ℝ} (hα : 2 < α)
    {b : ℕ → ℝ} {μ : Measure E} (hAlong : IsRegularlyVaryingAlong P Z α b μ)
    (hμ1 : μ (openAnnulusSet E 1) = 1) {u c : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    (hc_top : Tendsto c atTop atTop)
    (h_norm : Tendsto (fun m ↦ u m * survivalFun (P.map fun ω ↦ ‖Z ω‖) (c m)) atTop (𝓝 1))
    {Φ : E → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_hom : ∀ t : ℝ, 0 < t → ∀ x : E, Φ (t • x) = t ^ 2 * Φ x)
    (hΦ_bd : ∃ C ≥ 0, ∀ x : E, |Φ x| ≤ C * ‖x‖ ^ 2) :
    Tendsto (fun m ↦ ∫ ω, Φ ((c m)⁻¹ • Z ω) ∂P[| {ω | c m < ‖Z ω‖}]) atTop
        (𝓝 (∫ x in openAnnulusSet E 1, Φ x ∂μ)) ∧
      Tendsto (fun m ↦ ∫ ω, Φ ((c m)⁻¹ • Z ω) ∂P[| {ω | c m ≤ ‖Z ω‖}]) atTop
        (𝓝 (∫ x in openAnnulusSet E 1, Φ x ∂μ)) := by
  have hμ1' : μ {x : E | 1 < ‖x‖} = 1 := by rwa [← openAnnulusSet_def]
  obtain ⟨ht_open, ht_closed, hlim_eq⟩ := tendsto_integral_quadratic_of_scaledTailMeasure
    hZ hα hAlong hμ1' hu hc_top h_norm hΦ_cont hΦ_bd
  have hinv_open : Tendsto (fun m ↦ (u m * P.real {ω | c m < ‖Z ω‖})⁻¹) atTop (𝓝 1) := by
    have h1 := h_norm.inv₀ one_ne_zero
    rw [inv_one] at h1
    exact h1.congr fun m ↦ by rw [survivalFun_map_eq hZ.norm]
  have h_gt : Tendsto (fun m ↦ ∫ ω, Φ ((c m)⁻¹ • Z ω) ∂P[| {ω | c m < ‖Z ω‖}]) atTop
      (𝓝 (∫ x in openAnnulusSet E 1, Φ x ∂μ)) := by
    have hmul := hinv_open.mul ht_open
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hu.eventually (eventually_gt_atTop (0 : ℝ)),
      hc_top.eventually (eventually_gt_atTop (0 : ℝ))] with m hum hcm
    have hnull : NullMeasurableSet {ω | c m < ‖Z ω‖} P :=
      (measurableSet_lt measurable_const hZ.norm.measurable_mk).nullMeasurableSet.congr
        (hZ.norm.ae_eq_mk.symm.mono fun ω h ↦
          show (c m < hZ.norm.mk (fun ω ↦ ‖Z ω‖) ω) ↔ (c m < ‖Z ω‖) by rw [h])
    have htail := integral_scaledTailMeasure_norm_gt_eq hZ hum hcm hΦ_cont.measurable hΦ_hom
    rw [htail, integral_cond_eq_inv_mul_setIntegral,
      integral_indicator₀ (f := fun ω ↦ Φ (Z ω) / c m ^ 2) hnull]
    have hcongr : ∫ ω in {ω | c m < ‖Z ω‖}, Φ (Z ω) / c m ^ 2 ∂P =
        ∫ ω in {ω | c m < ‖Z ω‖}, Φ ((c m)⁻¹ • Z ω) ∂P :=
      setIntegral_congr_ae₀ hnull (ae_of_all P fun ω _ ↦ by
        rw [hΦ_hom (c m)⁻¹ (inv_pos.mpr hcm) (Z ω), inv_pow, div_eq_inv_mul])
    rw [hcongr]
    exact mul_inv_mul_cancel_left hum.ne'
  have h_le_norm : Tendsto (fun m ↦ u m * P.real {ω | c m ≤ ‖Z ω‖}) atTop (𝓝 1) := by
    simpa only [mul_one, Real.one_rpow] using tendsto_seq_mul_measureReal_Ici_mul hZ.norm
      (hAlong.isRegularlyVarying.norm_isRegularlyVarying hZ)
      (hu.eventually (eventually_ge_atTop (0 : ℝ))) hc_top h_norm one_pos
  have hinv_closed : Tendsto (fun m ↦ (u m * P.real {ω | c m ≤ ‖Z ω‖})⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using h_le_norm.inv₀ one_ne_zero
  have h_ge : Tendsto (fun m ↦ ∫ ω, Φ ((c m)⁻¹ • Z ω) ∂P[| {ω | c m ≤ ‖Z ω‖}]) atTop
      (𝓝 (∫ x in openAnnulusSet E 1, Φ x ∂μ)) := by
    have hmul := hinv_closed.mul ht_closed
    rw [one_mul, hlim_eq] at hmul
    refine hmul.congr' ?_
    filter_upwards [hu.eventually (eventually_gt_atTop (0 : ℝ)),
      hc_top.eventually (eventually_gt_atTop (0 : ℝ))] with m hum hcm
    have hnull : NullMeasurableSet {ω | c m ≤ ‖Z ω‖} P :=
      (measurableSet_le measurable_const hZ.norm.measurable_mk).nullMeasurableSet.congr
        (hZ.norm.ae_eq_mk.symm.mono fun ω h ↦
          show (c m ≤ hZ.norm.mk (fun ω ↦ ‖Z ω‖) ω) ↔ (c m ≤ ‖Z ω‖) by rw [h])
    have htail := integral_scaledTailMeasure_norm_ge_eq hZ hum hcm hΦ_cont.measurable hΦ_hom
    rw [htail, integral_cond_eq_inv_mul_setIntegral,
      integral_indicator₀ (f := fun ω ↦ Φ (Z ω) / c m ^ 2) hnull]
    have hcongr : ∫ ω in {ω | c m ≤ ‖Z ω‖}, Φ (Z ω) / c m ^ 2 ∂P =
        ∫ ω in {ω | c m ≤ ‖Z ω‖}, Φ ((c m)⁻¹ • Z ω) ∂P :=
      setIntegral_congr_ae₀ hnull (ae_of_all P fun ω _ ↦ by
        rw [hΦ_hom (c m)⁻¹ (inv_pos.mpr hcm) (Z ω), inv_pow, div_eq_inv_mul])
    rw [hcongr]
    exact mul_inv_mul_cancel_left hum.ne'
  exact ⟨h_gt, h_ge⟩

/-- Tail-equivalent conditional extremal covariance limit (`c m < ‖(X, Y)‖` and
`c m ≤ ‖(X, Y)‖`). -/
theorem tendsto_cond_inner_of_equiv {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → H}
    (hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P) {α : ℝ} (hα : 2 < α) {b : ℕ → ℝ}
    {μ : Measure (H × H)} (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ)
    (hμ1 : μ (openAnnulusSet (H × H) 1) = 1) {u c : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) (hc_top : Tendsto c atTop atTop)
    (h_norm : Tendsto (fun m ↦ u m * survivalFun (P.map fun ω ↦ ‖(X ω, Y ω)‖) (c m))
      atTop (𝓝 1)) :
    Tendsto (fun m ↦ ∫ ω, ⟪(c m)⁻¹ • X ω, (c m)⁻¹ • Y ω⟫_ℝ
        ∂P[| {ω | c m < ‖(X ω, Y ω)‖}]) atTop (𝓝 (extremalCov μ)) ∧
      Tendsto (fun m ↦ ∫ ω, ⟪(c m)⁻¹ • X ω, (c m)⁻¹ • Y ω⟫_ℝ
        ∂P[| {ω | c m ≤ ‖(X ω, Y ω)‖}]) atTop (𝓝 (extremalCov μ)) := by
  have hbd : ∃ C ≥ 0, ∀ p : H × H, |⟪p.1, p.2⟫_ℝ| ≤ C * ‖p‖ ^ 2 := ⟨1, zero_le_one, fun p ↦ by
    rw [one_mul, sq]
    exact (abs_real_inner_le_norm p.1 p.2).trans
      (mul_le_mul (norm_fst_le p) (norm_snd_le p) (norm_nonneg _) (norm_nonneg _))⟩
  simpa only [extremalCov_def, Prod.smul_fst, Prod.smul_snd] using
    tendsto_cond_quadratic_of_equiv hXY hα hAlong hμ1 hu hc_top h_norm
      (by fun_prop : Continuous fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ)
      (fun t _ p ↦ by
        simp [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, real_inner_smul_right, sq]
        ring)
      hbd

/-- Tail-equivalent conditional first-marginal extremal variance limit. -/
theorem tendsto_cond_fst_sq_of_equiv {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → H}
    (hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P) {α : ℝ} (hα : 2 < α) {b : ℕ → ℝ}
    {μ : Measure (H × H)} (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ)
    (hμ1 : μ (openAnnulusSet (H × H) 1) = 1) {u c : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) (hc_top : Tendsto c atTop atTop)
    (h_norm : Tendsto (fun m ↦ u m * survivalFun (P.map fun ω ↦ ‖(X ω, Y ω)‖) (c m))
      atTop (𝓝 1)) :
    Tendsto (fun m ↦ ∫ ω, ‖(c m)⁻¹ • X ω‖ ^ 2
        ∂P[| {ω | c m < ‖(X ω, Y ω)‖}]) atTop (𝓝 (extremalVarFst μ)) ∧
      Tendsto (fun m ↦ ∫ ω, ‖(c m)⁻¹ • X ω‖ ^ 2
        ∂P[| {ω | c m ≤ ‖(X ω, Y ω)‖}]) atTop (𝓝 (extremalVarFst μ)) := by
  have hbd : ∃ C ≥ 0, ∀ p : H × H, |‖p.1‖ ^ 2| ≤ C * ‖p‖ ^ 2 := ⟨1, zero_le_one, fun p ↦ by
    rw [one_mul, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2⟩
  simpa only [extremalVarFst_def, Prod.smul_fst] using
    tendsto_cond_quadratic_of_equiv hXY hα hAlong hμ1 hu hc_top h_norm
      (by fun_prop : Continuous fun p : H × H ↦ ‖p.1‖ ^ 2)
      (fun t ht p ↦ by simp [Prod.smul_fst, norm_smul, Real.norm_of_nonneg ht.le, mul_pow])
      hbd

/-- Tail-equivalent conditional second-marginal extremal variance limit. -/
theorem tendsto_cond_snd_sq_of_equiv {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → H}
    (hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P) {α : ℝ} (hα : 2 < α) {b : ℕ → ℝ}
    {μ : Measure (H × H)} (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ)
    (hμ1 : μ (openAnnulusSet (H × H) 1) = 1) {u c : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) (hc_top : Tendsto c atTop atTop)
    (h_norm : Tendsto (fun m ↦ u m * survivalFun (P.map fun ω ↦ ‖(X ω, Y ω)‖) (c m))
      atTop (𝓝 1)) :
    Tendsto (fun m ↦ ∫ ω, ‖(c m)⁻¹ • Y ω‖ ^ 2
        ∂P[| {ω | c m < ‖(X ω, Y ω)‖}]) atTop (𝓝 (extremalVarSnd μ)) ∧
      Tendsto (fun m ↦ ∫ ω, ‖(c m)⁻¹ • Y ω‖ ^ 2
        ∂P[| {ω | c m ≤ ‖(X ω, Y ω)‖}]) atTop (𝓝 (extremalVarSnd μ)) := by
  have hbd : ∃ C ≥ 0, ∀ p : H × H, |‖p.2‖ ^ 2| ≤ C * ‖p‖ ^ 2 := ⟨1, zero_le_one, fun p ↦ by
    rw [one_mul, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2⟩
  simpa only [extremalVarSnd_def, Prod.smul_snd] using
    tendsto_cond_quadratic_of_equiv hXY hα hAlong hμ1 hu hc_top h_norm
      (by fun_prop : Continuous fun p : H × H ↦ ‖p.2‖ ^ 2)
      (fun t ht p ↦ by simp [Prod.smul_snd, norm_smul, Real.norm_of_nonneg ht.le, mul_pow])
      hbd

/-- **Proposition `p:sglim` (`ecc.tex:511-534`)**: for a unit-ball normalized jointly regularly
varying pair `(X, Y)` of index `-α` with `α > 2`,
`lim_{n → ∞} E[⟨b(n)⁻¹ • X, b(n)⁻¹ • Y⟩ | max ‖X‖ ‖Y‖ > b(n)] = σ_XY`, proved via
`lemma_cont_m0_open`. -/
theorem proposition_sglim {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → H}
    (hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P) {α : ℝ} (hα : 2 < α) {b : ℕ → ℝ}
    {μ : Measure (H × H)} (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ)
    (hμ1 : μ (openAnnulusSet (H × H) 1) = 1) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ⟪(b n)⁻¹ • X ω, (b n)⁻¹ • Y ω⟫_ℝ
        ∂P[| {ω | b n < max ‖X ω‖ ‖Y ω‖}]) atTop (𝓝 (extremalCov μ)) := by
  have hμ1' : μ {p : H × H | 1 < ‖p‖} = 1 := by rwa [← openAnnulusSet_def]
  have hm0 := (lemma_cont_m0_open hXY hα hAlong hμ1').1
  have hnorm_inv := (unitBallNorm_eq_one hAlong hμ1').2.inv₀ one_ne_zero
  rw [inv_one] at hnorm_inv
  have hmul := hnorm_inv.mul hm0
  rw [one_mul, ← extremalCov_def] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    hAlong.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hbn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnull : NullMeasurableSet {ω | b n < ‖(X ω, Y ω)‖} P :=
    (measurableSet_lt measurable_const hXY.norm.measurable_mk).nullMeasurableSet.congr
      (hXY.norm.ae_eq_mk.symm.mono fun ω h ↦
        show (b n < hXY.norm.mk (fun ω ↦ ‖(X ω, Y ω)‖) ω) ↔ (b n < ‖(X ω, Y ω)‖) by rw [h])
  have htail := integral_scaledTailMeasure_norm_gt_eq hXY hn_pos hbn
    (continuous_fst.inner continuous_snd).measurable
    fun t _ p ↦ by
      simp [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, real_inner_smul_right, sq]; ring
  rw [ENNReal.ofReal_natCast] at htail
  have hset : {ω | b n < max ‖X ω‖ ‖Y ω‖} = {ω | b n < ‖(X ω, Y ω)‖} := by
    ext ω; simp only [mem_ofPred_eq, norm_prod_eq_max]
  rw [htail, hset, integral_cond_eq_inv_mul_setIntegral,
    integral_indicator₀ (f := fun ω ↦ ⟪X ω, Y ω⟫_ℝ / b n ^ 2) hnull]
  have hcongr : ∫ ω in {ω | b n < ‖(X ω, Y ω)‖}, ⟪X ω, Y ω⟫_ℝ / b n ^ 2 ∂P =
      ∫ ω in {ω | b n < ‖(X ω, Y ω)‖}, ⟪(b n)⁻¹ • X ω, (b n)⁻¹ • Y ω⟫_ℝ ∂P :=
    setIntegral_congr_ae₀ hnull (ae_of_all P fun ω _ ↦ by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, inv_pow,
        div_eq_inv_mul])
  rw [hcongr]
  exact mul_inv_mul_cancel_left hn_pos.ne'

/-- Explicit `(P.real S)⁻¹ * ∫ ω in S, ...` form of Proposition `p:sglim`. -/
theorem proposition_sglim_inv_mul_setIntegral {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → H}
    (hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P) {α : ℝ} (hα : 2 < α) {b : ℕ → ℝ}
    {μ : Measure (H × H)} (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ)
    (hμ1 : μ (openAnnulusSet (H × H) 1) = 1) :
    Tendsto (fun n : ℕ ↦ (P.real {ω | b n < max ‖X ω‖ ‖Y ω‖})⁻¹ *
        ∫ ω in {ω | b n < max ‖X ω‖ ‖Y ω‖}, ⟪(b n)⁻¹ • X ω, (b n)⁻¹ • Y ω⟫_ℝ ∂P)
      atTop (𝓝 (extremalCov μ)) :=
  (proposition_sglim hXY hα hAlong hμ1).congr fun _ ↦
    integral_cond_eq_inv_mul_setIntegral _ _

end PropositionSglim

/-! ### 5. Empirical estimators (`eq:ec`, `eq:ecc`) and angular measure `γ_{XY}`, `γ̂_{n,k}` -/

section EmpiricalEstimators

/-- Empirical extremal covariance estimator $\hat{\sigma}_{n,k}$ (`eq:ec`, `ecc.tex:538`). -/
def estExtremalCov {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) : ℝ :=
  let r : Fin n → ℝ := fun i ↦ max ‖X i‖ ‖Y i‖
  let rk : ℝ := topKthOrderStat k hk1 hkn r
  (k : ℝ)⁻¹ * ∑ i : Fin n, if rk ≤ r i then ⟪rk⁻¹ • X i, rk⁻¹ • Y i⟫_ℝ else 0

/-- Definitional unfolding of `estExtremalCov`. -/
theorem estExtremalCov_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) :
    estExtremalCov k n hk1 hkn X Y =
      let r : Fin n → ℝ := fun i ↦ max ‖X i‖ ‖Y i‖
      let rk : ℝ := topKthOrderStat k hk1 hkn r
      (k : ℝ)⁻¹ * ∑ i : Fin n, if rk ≤ r i then ⟪rk⁻¹ • X i, rk⁻¹ • Y i⟫_ℝ else 0 := by rfl

/-- Empirical first-marginal extremal second-moment estimator $\hat{\sigma}_{X;n,k}^2$. -/
def estExtremalVarFst {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) : ℝ :=
  let r : Fin n → ℝ := fun i ↦ max ‖X i‖ ‖Y i‖
  let rk : ℝ := topKthOrderStat k hk1 hkn r
  (k : ℝ)⁻¹ * ∑ i : Fin n, if rk ≤ r i then ‖rk⁻¹ • X i‖ ^ 2 else 0

/-- Definitional unfolding of `estExtremalVarFst`. -/
theorem estExtremalVarFst_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) :
    estExtremalVarFst k n hk1 hkn X Y =
      let r : Fin n → ℝ := fun i ↦ max ‖X i‖ ‖Y i‖
      let rk : ℝ := topKthOrderStat k hk1 hkn r
      (k : ℝ)⁻¹ * ∑ i : Fin n, if rk ≤ r i then ‖rk⁻¹ • X i‖ ^ 2 else 0 := by rfl

/-- Empirical second-marginal extremal second-moment estimator $\hat{\sigma}_{Y;n,k}^2$. -/
def estExtremalVarSnd {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) : ℝ :=
  let r : Fin n → ℝ := fun i ↦ max ‖X i‖ ‖Y i‖
  let rk : ℝ := topKthOrderStat k hk1 hkn r
  (k : ℝ)⁻¹ * ∑ i : Fin n, if rk ≤ r i then ‖rk⁻¹ • Y i‖ ^ 2 else 0

/-- Definitional unfolding of `estExtremalVarSnd`. -/
theorem estExtremalVarSnd_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) :
    estExtremalVarSnd k n hk1 hkn X Y =
      let r : Fin n → ℝ := fun i ↦ max ‖X i‖ ‖Y i‖
      let rk : ℝ := topKthOrderStat k hk1 hkn r
      (k : ℝ)⁻¹ * ∑ i : Fin n, if rk ≤ r i then ‖rk⁻¹ • Y i‖ ^ 2 else 0 := by rfl

/-- Empirical first-marginal extremal standard deviation $\hat{\sigma}_{X;n,k}$. -/
def estExtremalStdFst {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) : ℝ :=
  √(estExtremalVarFst k n hk1 hkn X Y)

/-- Definitional unfolding of `estExtremalStdFst`. -/
theorem estExtremalStdFst_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) :
    estExtremalStdFst k n hk1 hkn X Y = √(estExtremalVarFst k n hk1 hkn X Y) := by rfl

/-- Empirical second-marginal extremal standard deviation $\hat{\sigma}_{Y;n,k}$. -/
def estExtremalStdSnd {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) : ℝ :=
  √(estExtremalVarSnd k n hk1 hkn X Y)

/-- Definitional unfolding of `estExtremalStdSnd`. -/
theorem estExtremalStdSnd_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) :
    estExtremalStdSnd k n hk1 hkn X Y = √(estExtremalVarSnd k n hk1 hkn X Y) := by rfl

/-- Empirical extremal correlation estimator $\hat{\rho}_{n,k}$ (`eq:ecc`, `ecc.tex:542`), with
the indicator $I_{R_i \ge R_{(k)}}$ inside all three sums. -/
def estExtremalCorr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) : ℝ :=
  let r : Fin n → ℝ := fun i ↦ max ‖X i‖ ‖Y i‖
  let rk : ℝ := topKthOrderStat k hk1 hkn r
  (∑ i : Fin n, if rk ≤ r i then ⟪X i, Y i⟫_ℝ else 0) /
    (√(∑ i : Fin n, if rk ≤ r i then ‖X i‖ ^ 2 else 0) *
     √(∑ i : Fin n, if rk ≤ r i then ‖Y i‖ ^ 2 else 0))

/-- Definitional unfolding of `estExtremalCorr`. -/
theorem estExtremalCorr_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) :
    estExtremalCorr k n hk1 hkn X Y =
      let r : Fin n → ℝ := fun i ↦ max ‖X i‖ ‖Y i‖
      let rk : ℝ := topKthOrderStat k hk1 hkn r
      (∑ i : Fin n, if rk ≤ r i then ⟪X i, Y i⟫_ℝ else 0) /
        (√(∑ i : Fin n, if rk ≤ r i then ‖X i‖ ^ 2 else 0) *
         √(∑ i : Fin n, if rk ≤ r i then ‖Y i‖ ^ 2 else 0)) := by rfl

/-- Nonnegativity of `estExtremalVarFst`. -/
theorem estExtremalVarFst_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) :
    0 ≤ estExtremalVarFst k n hk1 hkn X Y := by
  rw [estExtremalVarFst_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
    (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity)

/-- Nonnegativity of `estExtremalVarSnd`. -/
theorem estExtremalVarSnd_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) :
    0 ≤ estExtremalVarSnd k n hk1 hkn X Y := by
  rw [estExtremalVarSnd_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
    (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity)

/-- Nonnegativity of `estExtremalStdFst`. -/
theorem estExtremalStdFst_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) :
    0 ≤ estExtremalStdFst k n hk1 hkn X Y :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `estExtremalStdSnd`. -/
theorem estExtremalStdSnd_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) :
    0 ≤ estExtremalStdSnd k n hk1 hkn X Y :=
  Real.sqrt_nonneg _

/-- When `0 < topKthOrderStat k hk1 hkn (fun i ↦ max ‖X i‖ ‖Y i‖)`, `estExtremalCorr` equals
`estExtremalCov / (estExtremalStdFst * estExtremalStdSnd)`. -/
theorem estExtremalCorr_eq_div {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H)
    (hrk : 0 < topKthOrderStat k hk1 hkn (fun i ↦ max ‖X i‖ ‖Y i‖)) :
    estExtremalCorr k n hk1 hkn X Y =
      estExtremalCov k n hk1 hkn X Y /
        (estExtremalStdFst k n hk1 hkn X Y * estExtremalStdSnd k n hk1 hkn X Y) := by
  set r : Fin n → ℝ := fun i ↦ max ‖X i‖ ‖Y i‖
  set rk : ℝ := topKthOrderStat k hk1 hkn r
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk1)
  let c : ℝ := (k : ℝ)⁻¹ * rk⁻¹ ^ 2
  have hc_pos : 0 < c := mul_pos (inv_pos.mpr hk_pos) (sq_pos_of_pos (inv_pos.mpr hrk))
  have hcov : estExtremalCov k n hk1 hkn X Y =
      c * ∑ i : Fin n, if rk ≤ r i then ⟪X i, Y i⟫_ℝ else 0 := by
    rw [estExtremalCov_def]; dsimp only [c]; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [real_inner_smul_left, real_inner_smul_right]; ring
    · ring
  have hfst : estExtremalVarFst k n hk1 hkn X Y =
      c * ∑ i : Fin n, if rk ≤ r i then ‖X i‖ ^ 2 else 0 := by
    rw [estExtremalVarFst_def]; dsimp only [c]; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrk.le), mul_pow]; ring
    · ring
  have hsnd : estExtremalVarSnd k n hk1 hkn X Y =
      c * ∑ i : Fin n, if rk ≤ r i then ‖Y i‖ ^ 2 else 0 := by
    rw [estExtremalVarSnd_def]; dsimp only [c]; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrk.le), mul_pow]; ring
    · ring
  rw [estExtremalCorr_def, hcov, estExtremalStdFst_def, estExtremalStdSnd_def, hfst, hsnd,
    Real.sqrt_mul hc_pos.le, Real.sqrt_mul hc_pos.le]
  rw [show (√c * √(∑ i : Fin n, if rk ≤ r i then ‖X i‖ ^ 2 else 0)) *
      (√c * √(∑ i : Fin n, if rk ≤ r i then ‖Y i‖ ^ 2 else 0)) =
      (√c * √c) * (√(∑ i : Fin n, if rk ≤ r i then ‖X i‖ ^ 2 else 0) *
        √(∑ i : Fin n, if rk ≤ r i then ‖Y i‖ ^ 2 else 0)) by ring,
    Real.mul_self_sqrt hc_pos.le, mul_div_mul_left _ _ hc_pos.ne']

/-- Finite-sample Cauchy–Schwarz bound `|estExtremalCorr k n hk1 hkn X Y| ≤ 1`. -/
theorem abs_estExtremalCorr_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) :
    |estExtremalCorr k n hk1 hkn X Y| ≤ 1 := by
  set r : Fin n → ℝ := fun i ↦ max ‖X i‖ ‖Y i‖
  set rk : ℝ := topKthOrderStat k hk1 hkn r
  let a : Fin n → ℝ := fun i ↦ if rk ≤ r i then ‖X i‖ else 0
  let b : Fin n → ℝ := fun i ↦ if rk ≤ r i then ‖Y i‖ else 0
  have ha_sq : ∀ i, a i ^ 2 = if rk ≤ r i then ‖X i‖ ^ 2 else 0 := fun i ↦ by
    dsimp only [a]; split_ifs <;> simp
  have hb_sq : ∀ i, b i ^ 2 = if rk ≤ r i then ‖Y i‖ ^ 2 else 0 := fun i ↦ by
    dsimp only [b]; split_ifs <;> simp
  have hnum_le : |∑ i : Fin n, if rk ≤ r i then ⟪X i, Y i⟫_ℝ else 0| ≤
      ∑ i : Fin n, a i * b i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    dsimp only [a, b]; split_ifs
    · exact abs_real_inner_le_norm (X i) (Y i)
    · simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) a b
  have hprod_le : ∑ i : Fin n, a i * b i ≤
      √(∑ i : Fin n, a i ^ 2) * √(∑ i : Fin n, b i ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  have hle : |∑ i : Fin n, if rk ≤ r i then ⟪X i, Y i⟫_ℝ else 0| ≤
      √(∑ i : Fin n, if rk ≤ r i then ‖X i‖ ^ 2 else 0) *
      √(∑ i : Fin n, if rk ≤ r i then ‖Y i‖ ^ 2 else 0) := by
    simpa only [ha_sq, hb_sq] using hnum_le.trans hprod_le
  rw [estExtremalCorr_def]
  change |(∑ i : Fin n, if rk ≤ r i then ⟪X i, Y i⟫_ℝ else 0) /
      (√(∑ i : Fin n, if rk ≤ r i then ‖X i‖ ^ 2 else 0) *
        √(∑ i : Fin n, if rk ≤ r i then ‖Y i‖ ^ 2 else 0))| ≤ 1
  by_cases hd : √(∑ i : Fin n, if rk ≤ r i then ‖X i‖ ^ 2 else 0) *
      √(∑ i : Fin n, if rk ≤ r i then ‖Y i‖ ^ 2 else 0) = 0
  · rw [hd, div_zero, abs_zero]; exact zero_le_one
  · have hd_pos : 0 < √(∑ i : Fin n, if rk ≤ r i then ‖X i‖ ^ 2 else 0) *
        √(∑ i : Fin n, if rk ≤ r i then ‖Y i‖ ^ 2 else 0) :=
      lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hd)
    rw [abs_div, abs_of_pos hd_pos]
    exact div_le_one_of_le₀ hle hd_pos.le

/-- Angular extremal dependence measure $\gamma_{XY} = \int_{\mathbb{S}_{H \times H}}
\langle \theta_X, \theta_Y \rangle \, \Gamma(d\theta_X, d\theta_Y)$ (`ecc.tex:582`). -/
def angularExtremalCov {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] (μ : Measure (H × H)) : ℝ :=
  ∫ θ : Metric.sphere (0 : H × H) 1, ⟪(θ : H × H).1, (θ : H × H).2⟫_ℝ ∂angularMeasure μ

/-- Definitional unfolding of `angularExtremalCov`. -/
theorem angularExtremalCov_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] (μ : Measure (H × H)) :
    angularExtremalCov μ =
      ∫ θ : Metric.sphere (0 : H × H) 1, ⟪(θ : H × H).1, (θ : H × H).2⟫_ℝ
        ∂angularMeasure μ := by rfl

/-- Empirical estimator $\hat{\gamma}_{n,k}$ of $\gamma_{XY}$ (`ecc.tex:591-592`). -/
def estAngularExtremalCov {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) : ℝ :=
  let r : Fin n → ℝ := fun i ↦ max ‖X i‖ ‖Y i‖
  let rk : ℝ := topKthOrderStat k hk1 hkn r
  (k : ℝ)⁻¹ * ∑ i : Fin n, if rk ≤ r i then ⟪(r i)⁻¹ • X i, (r i)⁻¹ • Y i⟫_ℝ else 0

/-- Definitional unfolding of `estAngularExtremalCov`. -/
theorem estAngularExtremalCov_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) :
    estAngularExtremalCov k n hk1 hkn X Y =
      let r : Fin n → ℝ := fun i ↦ max ‖X i‖ ‖Y i‖
      let rk : ℝ := topKthOrderStat k hk1 hkn r
      (k : ℝ)⁻¹ * ∑ i : Fin n,
        if rk ≤ r i then ⟪(r i)⁻¹ • X i, (r i)⁻¹ • Y i⟫_ℝ else 0 := by rfl

/-- Bound `|angularExtremalCov μ| ≤ 1` for any measure finite away from zero. -/
theorem abs_angularExtremalCov_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} (hfin : IsFiniteAwayFromZero μ) :
    |angularExtremalCov μ| ≤ 1 := by
  rw [angularExtremalCov_def]
  have _ : IsFiniteMeasure (angularMeasure μ) :=
    isFiniteMeasure_angularMeasure hfin.measure_gt_one_lt_top
  by_cases hm0 : μ {p : H × H | 1 < ‖p‖} = 0
  · have h_ang0 : angularMeasure μ = 0 := Measure.measure_univ_eq_zero.mp (by
      rw [angularMeasure_apply _ MeasurableSet.univ]
      have hzero : μ {x : H × H | 1 < ‖x‖ ∧
          ‖x‖⁻¹ • x ∈ (Subtype.val '' (Set.univ : Set (Metric.sphere (0 : H × H) 1)))} = 0 :=
        measure_mono_null (fun x hx ↦ hx.1) hm0
      rw [hzero, mul_zero])
    rw [h_ang0, integral_zero_measure, abs_zero]
    exact zero_le_one
  · have _ : IsProbabilityMeasure (angularMeasure μ) :=
      isProbabilityMeasure_angularMeasure (pos_iff_ne_zero.mpr hm0) hfin.measure_gt_one_lt_top
    have hint : Integrable (fun θ : Metric.sphere (0 : H × H) 1 ↦
        ⟪(θ : H × H).1, (θ : H × H).2⟫_ℝ) (angularMeasure μ) :=
      (integrable_const (1 : ℝ)).mono'
        (((continuous_fst.inner continuous_snd).comp
          continuous_subtype_val).measurable.aestronglyMeasurable)
        (ae_of_all _ fun θ ↦ by rw [Real.norm_eq_abs]; exact abs_inner_sphere_le_one θ)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∫ θ : Metric.sphere (0 : H × H) 1, ‖⟪(θ : H × H).1, (θ : H × H).2⟫_ℝ‖
        ∂angularMeasure μ ≤ ∫ _ : Metric.sphere (0 : H × H) 1, (1 : ℝ) ∂angularMeasure μ :=
      integral_mono hint.norm (integrable_const 1) fun θ ↦ by
        rw [Real.norm_eq_abs]; exact abs_inner_sphere_le_one θ
    simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one] using hle

/-- Tail-index factorization `extremalCov μ = μ.real (openAnnulusSet 1) * (α / (α - 2)) *
angularExtremalCov μ` (`ecc.tex:584`). -/
theorem extremalCov_eq_tailFactor_mul_angularExtremalCov {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α) (hne : μ ≠ 0)
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α) :
    extremalCov μ = μ.real (openAnnulusSet (H × H) 1) * (α / (α - 2)) * angularExtremalCov μ := by
  rw [angularExtremalCov_def]; exact extremalCov_polar hα hne hfin hμ

/-- Unit-ball normalized factorization `extremalCov μ = (α / (α - 2)) * angularExtremalCov μ`. -/
theorem extremalCov_eq_tailFactor_mul_angularExtremalCov_of_normalized {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {μ : Measure (H × H)} {α : ℝ} (hα : 2 < α)
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α)
    (hμ1 : μ (openAnnulusSet (H × H) 1) = 1) :
    extremalCov μ = (α / (α - 2)) * angularExtremalCov μ := by
  rw [angularExtremalCov_def]; exact extremalCov_polar_of_normalized hα hfin hμ hμ1

/-- Bound `|estAngularExtremalCov| ≤ #{i | R_{(k)} ≤ R_i} / k` (`ecc.tex:591-592`). -/
theorem abs_estAngularExtremalCov_le_card_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (X Y : Fin n → H) :
    |estAngularExtremalCov k n hk1 hkn X Y| ≤
      ((Finset.univ.filter fun i : Fin n ↦
          topKthOrderStat k hk1 hkn (fun j ↦ max ‖X j‖ ‖Y j‖) ≤ max ‖X i‖ ‖Y i‖).card : ℝ) /
        (k : ℝ) := by
  set r : Fin n → ℝ := fun i ↦ max ‖X i‖ ‖Y i‖
  set rk : ℝ := topKthOrderStat k hk1 hkn r
  have hk_nn : (0 : ℝ) ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg k)
  rw [estAngularExtremalCov_def, abs_mul, abs_of_nonneg hk_nn, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ hk_nn
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change |if rk ≤ r i then ⟪(r i)⁻¹ • X i, (r i)⁻¹ • Y i⟫_ℝ else 0| ≤
    ((if rk ≤ r i then 1 else 0 : ℕ) : ℝ)
  split_ifs with h
  · rw [Nat.cast_one]
    have hri_nn : 0 ≤ r i := le_trans (norm_nonneg _) (le_max_left _ _)
    rcases eq_or_lt_of_le hri_nn with h0 | hpos
    · rw [← h0, inv_zero, zero_smul, inner_zero_left, abs_zero]
      exact zero_le_one
    · have hx : ‖(r i)⁻¹ • X i‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hri_nn), inv_mul_le_one₀ hpos]
        exact le_max_left _ _
      have hy : ‖(r i)⁻¹ • Y i‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hri_nn), inv_mul_le_one₀ hpos]
        exact le_max_right _ _
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  · rw [Nat.cast_zero, abs_zero]

end EmpiricalEstimators

end Papers.arxiv_2405_17318

end
end
