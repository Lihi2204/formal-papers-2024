module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hsueh Fang, Chia-Yen Lee,
   "Predictability Analysis of Regression Problems via Conditional Entropy Estimations",
   arXiv:2406.03824 (v1), https://arxiv.org/abs/2406.03824v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Core Definitions for Conditional Entropy Predictability Analysis

Formalizes the information-theoretic functionals, KNIFE Gaussian mixture densities,
LMC / LMJ / CLUB conditional entropy estimators, normalization and validation estimators,
and coefficient of determination ($R^2$) bounds from Sections 2–5 of Fang and Lee (2024),
built directly on canonical upstream carriers (`InformationTheory.densityDiffEntropy`,
`InformationTheory.densityRelEntropy`, `ProbabilityTheory.sampleMean`,
`ProbabilityTheory.sampleVariance`, `ProbabilityTheory.sampleStdDev`, and
`Statistics.varianceAccountedFor`).

## Main definitions

- `Papers.arxiv_2406_03824.empiricalMSE`, `Papers.arxiv_2406_03824.empiricalMAE`,
  `Papers.arxiv_2406_03824.popMSE`, `Papers.arxiv_2406_03824.popMAE`:
  empirical and population regression error metrics (Section 2).
- `Papers.arxiv_2406_03824.densityCrossEntropy`, `Papers.arxiv_2406_03824.densityJointEntropy`,
  `Papers.arxiv_2406_03824.densityCondEntropy`, `Papers.arxiv_2406_03824.condDensityKL`:
  cross-entropy, joint differential entropy, conditional differential entropy, and conditional KL
  divergence for densities (Section 2.2), complementing `InformationTheory.densityDiffEntropy`
  and `InformationTheory.densityRelEntropy`.
- `Papers.arxiv_2406_03824.knifeMarginalPDF`, `Papers.arxiv_2406_03824.knifeConditionalPDF`:
  KNIFE Gaussian mixture density estimators (Equations 11–12).
- `Papers.arxiv_2406_03824.clubMutualInfo`, `Papers.arxiv_2406_03824.lmcCondEntropy`,
  `Papers.arxiv_2406_03824.optLmcCondEntropy`, `Papers.arxiv_2406_03824.lmjCondEntropy`,
  `Papers.arxiv_2406_03824.lmcGap`, `Papers.arxiv_2406_03824.optLmcGap`:
  CLUB, LMC, optimal LMC, and LMJ conditional entropy lower-bound functionals and gaps
  (Sections 2.2 and 3.1–3.2).
- `Papers.arxiv_2406_03824.zScoreNormalize`, `Papers.arxiv_2406_03824.knifeCP`,
  `Papers.arxiv_2406_03824.knifeDP`, `Papers.arxiv_2406_03824.lmcP`:
  z-score normalization (on `ProbabilityTheory.sampleMean` and `ProbabilityTheory.sampleStdDev`)
  and Algorithm 1 validation estimators (Section 4.1).
- `Papers.arxiv_2406_03824.rSquaredEntropyBound`,
  `Papers.arxiv_2406_03824.rSquaredIndicator`:
  conditional-entropy predictability upper bounds for `Statistics.varianceAccountedFor`
  (Section 5.1).

## Source correspondence

- `CondEntropy.tex:91` (Section 2): `empiricalMSE`, `empiricalMAE`, `popMSE`, `popMAE`.
- `CondEntropy.tex:149-192` (Section 2.2): `InformationTheory.densityDiffEntropy`,
  `InformationTheory.densityRelEntropy`, `densityJointEntropy`, `densityCondEntropy`,
  `densityCrossEntropy`, `condDensityKL`.
- `CondEntropy.tex:197,202` (Section 2.2): `knifeMarginalPDF`, `knifeConditionalPDF`.
- `CondEntropy.tex:211-236` (Sections 2.2–3): `clubMutualInfo`,
  `clubMarginalizedCondEntropy`.
- `CondEntropy.tex:245-257` (Section 3.1): `lmcCondEntropy`, `empiricalLMC`, `lmjCondEntropy`.
- `CondEntropy.tex:268-307` (Section 3.2): `lmcGap`, `optLmcCondEntropy`, `optLmcGap`.
- `CondEntropy.tex:331,386-389` (Section 4.1, Algorithm 1): `zScoreNormalize`, `knifeCP`,
  `knifeDP`, `lmcP`.
- `CondEntropy.tex:589,600,612` (Section 5.1): `Statistics.varianceAccountedFor`,
  `rSquaredEntropyBound`, `rSquaredIndicator`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace InformationTheory

/-- Differential entropy $h_\mu(p) = -\int p(x) \log p(x)\,d\mu(x)$ of a density `p` with
respect to reference measure `μ`. -/
noncomputable def densityDiffEntropy {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : α → ℝ) : ℝ :=
  -∫ x, p x * Real.log (p x) ∂μ

/-- Definitional unfolding of `densityDiffEntropy`. -/
theorem densityDiffEntropy_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : α → ℝ) :
    densityDiffEntropy μ p = -∫ x, p x * Real.log (p x) ∂μ := rfl

/-- Relative entropy $D_\mu(p \parallel q) = \int p(x) \log(p(x)/q(x))\,d\mu(x)$ between densities
`p` and `q` with respect to reference measure `μ`. -/
noncomputable def densityRelEntropy {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p q : α → ℝ) : ℝ :=
  ∫ x, p x * Real.log (p x / q x) ∂μ

/-- Definitional unfolding of `densityRelEntropy`. -/
theorem densityRelEntropy_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (p q : α → ℝ) :
    densityRelEntropy μ p q = ∫ x, p x * Real.log (p x / q x) ∂μ := rfl

/-- Relative entropy of a density with itself vanishes. -/
theorem densityRelEntropy_self {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : α → ℝ) :
    densityRelEntropy μ p p = 0 := by
  rw [densityRelEntropy_def]
  have h : (fun x ↦ p x * Real.log (p x / p x)) = 0 := by
    ext x
    by_cases hx : p x = 0
    · simp [hx]
    · simp [div_self hx]
  rw [h, Pi.zero_def, integral_zero]

private lemma pointwise_kl_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : b = 0 → a = 0) :
    0 ≤ a * Real.log (a / b) - a + b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [hb]
  · have hb_pos : 0 < b := hb.lt_of_ne' fun h ↦ ha_pos.ne' (h0 h)
    have hlog : Real.log (b / a) ≤ b / a - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    have hmul : a * Real.log (b / a) ≤ b - a := by
      have h := mul_le_mul_of_nonneg_left hlog ha_pos.le
      have hba : a * (b / a - 1) = b - a := by
        field_simp [ha_pos.ne']
      linarith
    have hinv : Real.log (a / b) = -Real.log (b / a) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]
    linarith

private lemma pointwise_kl_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h0 : b = 0 → a = 0) :
    a * Real.log (a / b) - a + b = 0 ↔ a = b := by
  constructor
  · intro heq
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_mul, sub_zero, zero_add] at heq
      exact heq.symm
    · have hb_pos : 0 < b := hb.lt_of_ne' fun h ↦ ha_pos.ne' (h0 h)
      by_contra hne
      have hba_ne : b / a ≠ 1 := by
        intro h1
        exact hne ((div_eq_one_iff_eq ha_pos.ne').mp h1).symm
      have hlog : Real.log (b / a) < b / a - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos hb_pos ha_pos) hba_ne
      have hmul : a * Real.log (b / a) < b - a := by
        have h := mul_lt_mul_of_pos_left hlog ha_pos
        have hba : a * (b / a - 1) = b - a := by
          field_simp [ha_pos.ne']
        linarith
      have hinv : Real.log (a / b) = -Real.log (b / a) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv] at heq
      linarith
  · rintro rfl
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp
    · simp [div_self ha_pos.ne']

/-- Gibbs' inequality: relative entropy between two densities with equal total mass is
nonnegative. -/
theorem densityRelEntropy_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : α → ℝ}
    (hp_nonneg : ∀ᵐ x ∂μ, 0 ≤ p x) (hq_nonneg : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hsupp : ∀ᵐ x ∂μ, q x = 0 → p x = 0)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hint_eq : ∫ x, p x ∂μ = ∫ x, q x ∂μ)
    (hkl_int : Integrable (fun x ↦ p x * Real.log (p x / q x)) μ) :
    0 ≤ densityRelEntropy μ p q := by
  have hnn : ∀ᵐ x ∂μ, 0 ≤ p x * Real.log (p x / q x) - p x + q x := by
    filter_upwards [hp_nonneg, hq_nonneg, hsupp] with x hpx hqx hs
    exact pointwise_kl_nonneg hpx hqx hs
  have hsub_int : Integrable (fun x ↦ p x * Real.log (p x / q x) - p x) μ :=
    hkl_int.sub hp_int
  have hint_g : ∫ x, (p x * Real.log (p x / q x) - p x + q x) ∂μ =
      densityRelEntropy μ p q := by
    rw [integral_add hsub_int hq_int, integral_sub hkl_int hp_int,
      hint_eq, sub_add_cancel, densityRelEntropy_def]
  rw [← hint_g]
  exact integral_nonneg_of_ae hnn

/-- Equality case of Gibbs' inequality: relative entropy vanishes if and only if `p =ᵐ[μ] q`. -/
theorem densityRelEntropy_eq_zero_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : α → ℝ}
    (hp_nonneg : ∀ᵐ x ∂μ, 0 ≤ p x) (hq_nonneg : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hsupp : ∀ᵐ x ∂μ, q x = 0 → p x = 0)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hint_eq : ∫ x, p x ∂μ = ∫ x, q x ∂μ)
    (hkl_int : Integrable (fun x ↦ p x * Real.log (p x / q x)) μ) :
    densityRelEntropy μ p q = 0 ↔ p =ᵐ[μ] q := by
  have hnn : 0 ≤ᵐ[μ] fun x ↦ p x * Real.log (p x / q x) - p x + q x := by
    filter_upwards [hp_nonneg, hq_nonneg, hsupp] with x hpx hqx hs
    exact pointwise_kl_nonneg hpx hqx hs
  have hsub_int : Integrable (fun x ↦ p x * Real.log (p x / q x) - p x) μ :=
    hkl_int.sub hp_int
  have hg_int : Integrable (fun x ↦ p x * Real.log (p x / q x) - p x + q x) μ :=
    hsub_int.add hq_int
  have hint_g : ∫ x, (p x * Real.log (p x / q x) - p x + q x) ∂μ =
      densityRelEntropy μ p q := by
    rw [integral_add hsub_int hq_int, integral_sub hkl_int hp_int,
      hint_eq, sub_add_cancel, densityRelEntropy_def]
  rw [← hint_g, integral_eq_zero_iff_of_nonneg_ae hnn hg_int]
  constructor
  · intro hzero
    filter_upwards [hp_nonneg, hq_nonneg, hsupp, hzero] with x hpx hqx hs hz
    exact (pointwise_kl_eq_zero_iff hpx hqx hs).mp hz
  · intro heq
    filter_upwards [hp_nonneg, hq_nonneg, hsupp, heq] with x hpx hqx hs hx
    exact (pointwise_kl_eq_zero_iff hpx hqx hs).mpr hx

/-- Measure obtained by weighting `μ` with the density `fun x ↦ ENNReal.ofReal (f x)`. -/
noncomputable def weightedMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) : Measure α :=
  μ.withDensity fun x ↦ ENNReal.ofReal (f x)

/-- Definitional unfolding of `weightedMeasure`. -/
theorem weightedMeasure_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    weightedMeasure μ f = μ.withDensity fun x ↦ ENNReal.ofReal (f x) := rfl

/-- Relative differential entropy of `μ` with respect to `ν`, equal to
$-\int \frac{d\mu}{d\nu} \log \frac{d\mu}{d\nu}\,d\nu$ when `μ ≪ ν` and the integrand is
`ν`-integrable, and `⊥` otherwise. -/
noncomputable def relDiffEntropy {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : EReal :=
  open Classical in
  if μ ≪ ν ∧
      Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν then
    ((-∫ x, (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal ∂ν : ℝ) : EReal)
  else
    ⊥

/-- Evaluation of `relDiffEntropy` when `μ ≪ ν` and the entropy integrand is `ν`-integrable. -/
theorem relDiffEntropy_of_integrable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h_ac : μ ≪ ν)
    (hint : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal *
      Real.log (μ.rnDeriv ν x).toReal) ν) :
    relDiffEntropy μ ν =
      ((-∫ x, (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal ∂ν : ℝ) : EReal) := by
  classical
  simp [relDiffEntropy, h_ac, hint]

/-- Relative differential entropy of `weightedMeasure μ p` with respect to `μ` equals
`(densityDiffEntropy μ p : EReal)`. -/
theorem relDiffEntropy_withDensity_eq_densityDiffEntropy {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {p : α → ℝ}
    (hp_meas : AEMeasurable p μ) (hp_nonneg : 0 ≤ᵐ[μ] p)
    (hint : Integrable (fun x ↦ p x * Real.log (p x)) μ) :
    relDiffEntropy (weightedMeasure μ p) μ = (densityDiffEntropy μ p : EReal) := by
  have h_ac : weightedMeasure μ p ≪ μ := withDensity_absolutelyContinuous _ _
  have hrn : (weightedMeasure μ p).rnDeriv μ =ᵐ[μ] fun x ↦ ENNReal.ofReal (p x) :=
    Measure.rnDeriv_withDensity₀ μ hp_meas.ennreal_ofReal
  have hae : (fun x ↦ ((weightedMeasure μ p).rnDeriv μ x).toReal *
      Real.log ((weightedMeasure μ p).rnDeriv μ x).toReal) =ᵐ[μ]
      fun x ↦ p x * Real.log (p x) := by
    filter_upwards [hrn, hp_nonneg] with x hx hpx
    rw [hx, ENNReal.toReal_ofReal hpx]
  rw [relDiffEntropy_of_integrable h_ac (hint.congr hae.symm), integral_congr_ae hae,
    densityDiffEntropy_def]

/-- Differential entropy of a measure on `ℝ` with respect to Lebesgue measure. -/
noncomputable def diffEntropy (μ : Measure ℝ) : EReal :=
  relDiffEntropy μ volume

/-- Definitional unfolding of `diffEntropy`. -/
theorem diffEntropy_def (μ : Measure ℝ) : diffEntropy μ = relDiffEntropy μ volume := rfl

/-- Differential entropy of a nondegenerate real Gaussian $\mathcal{N}(m, v)$ is
$\frac{1}{2}\log(2\pi e v)$. -/
theorem diffEntropy_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    diffEntropy (ProbabilityTheory.gaussianReal m v) =
      ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v : ℝ)) : ℝ) : EReal) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let p := ProbabilityTheory.gaussianPDFReal m v
  have h_meas : ProbabilityTheory.gaussianReal m v = weightedMeasure volume p := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero m hv, weightedMeasure_def]
    rfl
  have h_pt : (fun x ↦ p x * Real.log (p x)) =
      fun x ↦ (-Real.log (Real.sqrt (2 * Real.pi * (v : ℝ)))) * p x -
        (2 * (v : ℝ))⁻¹ * (p x * (x - m) ^ 2) := by
    ext x
    change p x * Real.log (ProbabilityTheory.gaussianPDFReal m v x) = _
    rw [ProbabilityTheory.gaussianPDFReal_def]
    have hsqrt_ne : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
    rw [Real.log_mul hsqrt_ne (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
    ring
  have hi1 : Integrable (fun x ↦ (-Real.log (Real.sqrt (2 * Real.pi * (v : ℝ)))) * p x) volume :=
    (ProbabilityTheory.integrable_gaussianPDFReal m v).const_mul _
  have hmem : MemLp id 2 (ProbabilityTheory.gaussianReal m v) :=
    ProbabilityTheory.memLp_id_gaussianReal 2
  have hsq_gauss : Integrable (fun x : ℝ ↦ (x - m) ^ 2) (ProbabilityTheory.gaussianReal m v) := by
    have hsub : MemLp (fun x : ℝ ↦ x - m) 2 (ProbabilityTheory.gaussianReal m v) :=
      hmem.sub (memLp_const m)
    exact hsub.integrable_sq
  have hsq_vol : Integrable (fun x : ℝ ↦ p x * (x - m) ^ 2) volume := by
    have h_wd : ProbabilityTheory.gaussianReal m v =
        volume.withDensity fun x ↦ ENNReal.ofReal (p x) := by
      rw [h_meas, weightedMeasure_def]
    have hac := (integrable_withDensity_iff
      (ProbabilityTheory.measurable_gaussianPDFReal m v).ennreal_ofReal
      (ae_of_all volume fun _ ↦ ENNReal.ofReal_lt_top)).mp (h_wd ▸ hsq_gauss)
    refine hac.congr (ae_of_all volume fun x ↦ ?_)
    simp [p, ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg m v x), mul_comm]
  have hi2 : Integrable (fun x ↦ (2 * (v : ℝ))⁻¹ * (p x * (x - m) ^ 2)) volume :=
    hsq_vol.const_mul _
  have hint_log : Integrable (fun x ↦ p x * Real.log (p x)) volume := by
    rw [h_pt]
    exact hi1.sub hi2
  have hsq_int : ∫ x, p x * (x - m) ^ 2 ∂volume = (v : ℝ) := by
    have hvar : ProbabilityTheory.variance id (ProbabilityTheory.gaussianReal m v) = (v : ℝ) :=
      ProbabilityTheory.variance_id_gaussianReal
    rw [ProbabilityTheory.variance_eq_integral aemeasurable_id] at hvar
    simp only [id_eq] at hvar
    rw [ProbabilityTheory.integral_id_gaussianReal] at hvar
    have hsmul := ProbabilityTheory.integral_gaussianReal_eq_integral_smul (μ := m) (v := v)
      (f := fun x : ℝ ↦ (x - m) ^ 2) hv
    simp only [smul_eq_mul] at hsmul
    rw [← hsmul]
    exact hvar
  rw [diffEntropy_def, h_meas, relDiffEntropy_withDensity_eq_densityDiffEntropy
    (ProbabilityTheory.measurable_gaussianPDFReal m v).aemeasurable
    (ae_of_all volume (ProbabilityTheory.gaussianPDFReal_nonneg m v)) hint_log,
    densityDiffEntropy_def, h_pt, integral_sub hi1 hi2, integral_const_mul,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one m hv, mul_one,
    integral_const_mul, hsq_int]
  congr 1
  have hlog_sqrt : Real.log (Real.sqrt (2 * Real.pi * (v : ℝ))) =
      2⁻¹ * Real.log (2 * Real.pi * (v : ℝ)) := by
    rw [Real.log_sqrt (by positivity)]
    ring
  have hlog_prod : Real.log (2 * Real.pi * Real.exp 1 * (v : ℝ)) =
      Real.log (2 * Real.pi * (v : ℝ)) + 1 := by
    have hrew : 2 * Real.pi * Real.exp 1 * (v : ℝ) = (2 * Real.pi * (v : ℝ)) * Real.exp 1 := by
      ring
    rw [hrew, Real.log_mul (by positivity) (Real.exp_ne_zero 1), Real.log_exp]
  rw [hlog_sqrt, hlog_prod]
  field_simp [hv_pos.ne']
  ring

/-- A probability measure on `ℝ` with finite second moment and zero variance is a Dirac mass and
therefore has differential entropy `⊥`. -/
theorem diffEntropy_of_variance_id_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hvar : ProbabilityTheory.variance id μ = 0) :
    diffEntropy μ = ⊥ := by
  have hae : id =ᵐ[μ] fun _ ↦ ∫ x, x ∂μ :=
    ProbabilityTheory.ae_eq_integral_of_variance_eq_zero h2 hvar
  set m : ℝ := ∫ x, x ∂μ
  have hcompl : μ {m}ᶜ = 0 := by
    have hmem : ∀ᵐ x ∂μ, x ∈ ({m} : Set ℝ) := hae.mono fun x hx ↦ hx
    exact ae_iff.mp hmem
  have hsing : μ {m} = 1 := by
    have hunion := measure_add_measure_compl (μ := μ) (s := ({m} : Set ℝ))
      (measurableSet_singleton m)
    rw [hcompl, add_zero, measure_univ] at hunion
    exact hunion
  have hnot_ac : ¬ μ ≪ volume := by
    intro hac
    have h0 : μ {m} = 0 := hac Real.volume_singleton
    rw [hsing] at h0
    exact one_ne_zero h0
  classical
  simp [diffEntropy, relDiffEntropy, hnot_ac]

/-- Jaynes' Gaussian maximum-entropy theorem: among probability measures on `ℝ` with variance at
most `v > 0`, the differential entropy is bounded above by $\frac{1}{2}\log(2\pi e v)$. -/
theorem diffEntropy_le_of_variance_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {v : ℝ} (hv : 0 < v)
    (hle : ProbabilityTheory.variance id μ ≤ v) :
    diffEntropy μ ≤ ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v) : ℝ) : EReal) := by
  classical
  rw [diffEntropy_def, relDiffEntropy]
  split_ifs with h
  · rcases h with ⟨h_ac, hint_p⟩
    rw [EReal.coe_le_coe_iff]
    let p : ℝ → ℝ := fun x ↦ (μ.rnDeriv volume x).toReal
    let m : ℝ := ∫ x, x ∂μ
    let vnn : ℝ≥0 := ⟨v, hv.le⟩
    have hvnn : vnn ≠ 0 := by
      intro h0
      exact hv.ne' (congrArg NNReal.toReal h0)
    let q : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal m vnn
    have hp_nonneg : ∀ x, 0 ≤ p x := fun _ ↦ ENNReal.toReal_nonneg
    have hq_pos : ∀ x, 0 < q x := fun x ↦ ProbabilityTheory.gaussianPDFReal_pos m vnn x hvnn
    have hrn_lt : ∀ᵐ x ∂volume, μ.rnDeriv volume x < ⊤ := Measure.rnDeriv_lt_top μ volume
    have hwd : volume.withDensity (μ.rnDeriv volume) = μ :=
      Measure.withDensity_rnDeriv_eq μ volume h_ac
    have hp_int : Integrable p volume := by
      have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := integrable_const 1
      have h2' := (integrable_withDensity_iff (Measure.measurable_rnDeriv μ volume) hrn_lt).mp
        (hwd.symm ▸ h1)
      simpa [p] using h2'
    have hp_mass : ∫ x, p x ∂volume = 1 := by
      have h1 := integral_withDensity_eq_integral_toReal_smul
        (μ := volume) (f := μ.rnDeriv volume) (Measure.measurable_rnDeriv μ volume) hrn_lt
        (g := fun _ : ℝ ↦ (1 : ℝ))
      rw [hwd] at h1
      simpa [p, integral_const, probReal_univ] using h1.symm
    have hq_int : Integrable q volume := ProbabilityTheory.integrable_gaussianPDFReal m vnn
    have hq_mass : ∫ x, q x ∂volume = 1 :=
      ProbabilityTheory.integral_gaussianPDFReal_eq_one m hvnn
    have hsq_μ : Integrable (fun x : ℝ ↦ (x - m) ^ 2) μ :=
      (h2.sub (memLp_const m)).integrable_sq
    have hsq_vol : Integrable (fun x : ℝ ↦ p x * (x - m) ^ 2) volume := by
      have hac := (integrable_withDensity_iff (Measure.measurable_rnDeriv μ volume) hrn_lt).mp
        (hwd.symm ▸ hsq_μ)
      refine hac.congr (ae_of_all volume fun x ↦ ?_)
      simp [p, mul_comm]
    have hsq_int : ∫ x, p x * (x - m) ^ 2 ∂volume = ProbabilityTheory.variance id μ := by
      have hvar := ProbabilityTheory.variance_eq_integral (X := id) (μ := μ) aemeasurable_id
      have hsmul := integral_withDensity_eq_integral_toReal_smul
        (μ := volume) (f := μ.rnDeriv volume) (Measure.measurable_rnDeriv μ volume) hrn_lt
        (g := fun x : ℝ ↦ (x - m) ^ 2)
      rw [hwd] at hsmul
      simp only [smul_eq_mul] at hsmul
      rw [hvar]
      exact hsmul.symm
    have h_pq_eq : (fun x ↦ p x * Real.log (q x)) =
        fun x ↦ (-Real.log (Real.sqrt (2 * Real.pi * v))) * p x -
          (2 * v)⁻¹ * (p x * (x - m) ^ 2) := by
      ext x
      change p x * Real.log (ProbabilityTheory.gaussianPDFReal m vnn x) = _
      rw [ProbabilityTheory.gaussianPDFReal_def]
      have hsqrt_ne : (Real.sqrt (2 * Real.pi * v))⁻¹ ≠ 0 :=
        inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
      change p x * Real.log ((Real.sqrt (2 * Real.pi * v))⁻¹ *
        Real.exp (-(x - m) ^ 2 / (2 * v))) = _
      rw [Real.log_mul hsqrt_ne (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
      ring
    have hi1 : Integrable (fun x ↦ (-Real.log (Real.sqrt (2 * Real.pi * v))) * p x) volume :=
      hp_int.const_mul _
    have hi2 : Integrable (fun x ↦ (2 * v)⁻¹ * (p x * (x - m) ^ 2)) volume :=
      hsq_vol.const_mul _
    have hint_pq : Integrable (fun x ↦ p x * Real.log (q x)) volume := by
      rw [h_pq_eq]
      exact hi1.sub hi2
    have h_div_eq : (fun x ↦ p x * Real.log (p x / q x)) =
        fun x ↦ p x * Real.log (p x) - p x * Real.log (q x) := by
      ext x
      rcases (hp_nonneg x).eq_or_lt with hpx0 | hpx_pos
      · simp [← hpx0]
      · rw [Real.log_div hpx_pos.ne' (hq_pos x).ne']
        ring
    have hint_kl : Integrable (fun x ↦ p x * Real.log (p x / q x)) volume := by
      rw [h_div_eq]
      exact hint_p.sub hint_pq
    have hgibbs : 0 ≤ densityRelEntropy volume p q :=
      densityRelEntropy_nonneg
        (ae_of_all volume hp_nonneg)
        (ae_of_all volume fun x ↦ (hq_pos x).le)
        (ae_of_all volume fun x hx ↦ absurd hx (hq_pos x).ne')
        hp_int hq_int (hp_mass.trans hq_mass.symm) hint_kl
    rw [densityRelEntropy_def, h_div_eq, integral_sub hint_p hint_pq] at hgibbs
    have hint_pq_val : ∫ x, p x * Real.log (q x) ∂volume =
        -Real.log (Real.sqrt (2 * Real.pi * v)) - (2 * v)⁻¹ * ProbabilityTheory.variance id μ := by
      rw [h_pq_eq, integral_sub hi1 hi2, integral_const_mul, hp_mass, mul_one,
        integral_const_mul, hsq_int]
    have hlog_sqrt : Real.log (Real.sqrt (2 * Real.pi * v)) =
        2⁻¹ * Real.log (2 * Real.pi * v) := by
      rw [Real.log_sqrt (by positivity)]
      ring
    have hlog_prod : Real.log (2 * Real.pi * Real.exp 1 * v) =
        Real.log (2 * Real.pi * v) + 1 := by
      have hrew : 2 * Real.pi * Real.exp 1 * v = (2 * Real.pi * v) * Real.exp 1 := by ring
      rw [hrew, Real.log_mul (by positivity) (Real.exp_ne_zero 1), Real.log_exp]
    have hvar_div : (2 * v)⁻¹ * ProbabilityTheory.variance id μ ≤ 2⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * v))
      have hsimp : (2 * v)⁻¹ * v = 2⁻¹ := by
        field_simp [hv.ne']
      linarith
    rw [hlog_prod]
    linarith [hgibbs, hint_pq_val, hlog_sqrt, hvar_div]
  · exact bot_le

/-- Translation invariance of differential entropy on `ℝ`: shifting a `σ`-finite measure by a
constant `c` preserves its differential entropy. -/
theorem diffEntropy_map_add_const {μ : Measure ℝ} [SigmaFinite μ] (c : ℝ) :
    diffEntropy (μ.map (· + c)) = diffEntropy μ := by
  classical
  have hvol_add : volume.map (· + c) = volume := map_add_right_eq_self volume c
  have hvol_sub : volume.map (· + (-c)) = volume := map_add_right_eq_self volume (-c)
  have hac_iff : μ.map (· + c) ≪ volume ↔ μ ≪ volume := by
    constructor
    · intro h
      have h1 := h.map (measurable_add_const (-c))
      rw [Measure.map_map (measurable_add_const (-c)) (measurable_add_const c), hvol_sub] at h1
      have hid : ((· + (-c)) ∘ (· + c)) = id := by
        ext x
        simp
      simpa [hid] using h1
    · intro h
      have h1 := h.map (measurable_add_const c)
      rwa [hvol_add] at h1
  have hrn : (fun x ↦ (μ.map (· + c)).rnDeriv volume (x + c)) =ᵐ[volume] μ.rnDeriv volume := by
    have h := (MeasurableEquiv.addRight c).measurableEmbedding.rnDeriv_map μ volume
    simpa [MeasurableEquiv.coe_addRight, hvol_add] using h
  have hF_ae : (fun x ↦ ((μ.map (· + c)).rnDeriv volume (x + c)).toReal *
      Real.log ((μ.map (· + c)).rnDeriv volume (x + c)).toReal) =ᵐ[volume]
      fun x ↦ (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal :=
    hrn.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
  have hint_iff :
      Integrable (fun x ↦ ((μ.map (· + c)).rnDeriv volume x).toReal *
        Real.log ((μ.map (· + c)).rnDeriv volume x).toReal) volume ↔
      Integrable (fun x ↦ (μ.rnDeriv volume x).toReal *
        Real.log (μ.rnDeriv volume x).toReal) volume := by
    have hmp := (measurePreserving_add_right volume c).integrable_comp_emb
      (g := fun x ↦ ((μ.map (· + c)).rnDeriv volume x).toReal *
        Real.log ((μ.map (· + c)).rnDeriv volume x).toReal)
      (MeasurableEquiv.addRight c).measurableEmbedding
    exact hmp.symm.trans (integrable_congr hF_ae)
  have hint_eq :
      ∫ x, ((μ.map (· + c)).rnDeriv volume x).toReal *
        Real.log ((μ.map (· + c)).rnDeriv volume x).toReal ∂volume =
      ∫ x, (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal ∂volume := by
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun x ↦ ((μ.map (· + c)).rnDeriv volume x).toReal *
        Real.log ((μ.map (· + c)).rnDeriv volume x).toReal) c]
    exact integral_congr_ae hF_ae
  simp only [diffEntropy, relDiffEntropy, hac_iff, hint_iff, hint_eq]

end InformationTheory

namespace Papers.arxiv_2406_03824

/-! ### Section 2: Regression Error Metrics -/

/-- Empirical mean squared error $\varepsilon_{\mathrm{MSE}} = \frac{1}{N}\sum_{i=1}^N
(f(x_i) - y_i)^2$ (`CondEntropy.tex:91`). -/
noncomputable def empiricalMSE {α : Type*} {N : ℕ} (f : α → ℝ) (x : Fin N → α)
    (y : Fin N → ℝ) : ℝ :=
  (∑ i, (f (x i) - y i) ^ 2) / N

/-- Definitional unfolding of `empiricalMSE`. -/
@[simp] theorem empiricalMSE_def {α : Type*} {N : ℕ} (f : α → ℝ) (x : Fin N → α)
    (y : Fin N → ℝ) :
    empiricalMSE f x y = (∑ i, (f (x i) - y i) ^ 2) / N := rfl

/-- Empirical mean absolute error $\varepsilon_{\mathrm{mae}} = \frac{1}{N}\sum_{i=1}^N
|f(x_i) - y_i|$ (`CondEntropy.tex:91`). -/
noncomputable def empiricalMAE {α : Type*} {N : ℕ} (f : α → ℝ) (x : Fin N → α)
    (y : Fin N → ℝ) : ℝ :=
  (∑ i, |f (x i) - y i|) / N

/-- Definitional unfolding of `empiricalMAE`. -/
@[simp] theorem empiricalMAE_def {α : Type*} {N : ℕ} (f : α → ℝ) (x : Fin N → α)
    (y : Fin N → ℝ) :
    empiricalMAE f x y = (∑ i, |f (x i) - y i|) / N := rfl

/-- Population mean squared error $\mathbb{E}[(f(X) - Y)^2]$ (`CondEntropy.tex:91,110`). -/
noncomputable def popMSE {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → α)
    (Y : Ω → ℝ) (f : α → ℝ) : ℝ :=
  ∫ ω, (f (X ω) - Y ω) ^ 2 ∂P

/-- Definitional unfolding of `popMSE`. -/
@[simp] theorem popMSE_def {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → α)
    (Y : Ω → ℝ) (f : α → ℝ) :
    popMSE P X Y f = ∫ ω, (f (X ω) - Y ω) ^ 2 ∂P := rfl

/-- Population mean absolute error $\mathbb{E}[|f(X) - Y|]$ (`CondEntropy.tex:91,110`). -/
noncomputable def popMAE {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → α)
    (Y : Ω → ℝ) (f : α → ℝ) : ℝ :=
  ∫ ω, |f (X ω) - Y ω| ∂P

/-- Definitional unfolding of `popMAE`. -/
@[simp] theorem popMAE_def {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → α)
    (Y : Ω → ℝ) (f : α → ℝ) :
    popMAE P X Y f = ∫ ω, |f (X ω) - Y ω| ∂P := rfl

/-! ### Section 2.2: Density Cross-Entropy, Conditional Entropy, and KL Divergence Bridge -/

/-- Cross-entropy $-\int p(x) \log q(x)\,d\mu(x)$ between densities $p$ and $q$ with respect to
reference measure $\mu$ (`CondEntropy.tex:184`). -/
noncomputable def densityCrossEntropy {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p q : α → ℝ) : ℝ :=
  -∫ x, p x * Real.log (q x) ∂μ

/-- Definitional unfolding of `densityCrossEntropy`. -/
@[simp] theorem densityCrossEntropy_def {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p q : α → ℝ) :
    densityCrossEntropy μ p q = -∫ x, p x * Real.log (q x) ∂μ := rfl

/-- Joint differential entropy $H(X, Y) = h_{\mu \otimes \nu}(p_{XY})$
(`CondEntropy.tex:149`). -/
noncomputable def densityJointEntropy {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) : ℝ :=
  InformationTheory.densityDiffEntropy (μ.prod ν) pXY

/-- Definitional unfolding of `densityJointEntropy`. -/
@[simp] theorem densityJointEntropy_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) :
    densityJointEntropy μ ν pXY = -∫ z, pXY z * Real.log (pXY z) ∂(μ.prod ν) := rfl

/-- Conditional differential entropy $H(Y|X) = -\iint p(x,y) \log p(y|x)\,d(\mu \otimes \nu)$
(`CondEntropy.tex:158`). -/
noncomputable def densityCondEntropy {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) (pYGivenX : α → β → ℝ) : ℝ :=
  -∫ z, pXY z * Real.log (pYGivenX z.1 z.2) ∂(μ.prod ν)

/-- Definitional unfolding of `densityCondEntropy`. -/
@[simp] theorem densityCondEntropy_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) (pYGivenX : α → β → ℝ) :
    densityCondEntropy μ ν pXY pYGivenX =
      -∫ z, pXY z * Real.log (pYGivenX z.1 z.2) ∂(μ.prod ν) := rfl

/-- Conditional Kullback-Leibler divergence
$\mathrm{KL}(p(y|x) \parallel q(y|x)) = \iint p(x,y) \log(p(y|x)/q(y|x))\,d(\mu \otimes \nu)$
(`CondEntropy.tex:272`). -/
noncomputable def condDensityKL {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ)
    (pYGivenX qYGivenX : α → β → ℝ) : ℝ :=
  ∫ z, pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2) ∂(μ.prod ν)

/-- Definitional unfolding of `condDensityKL`. -/
@[simp] theorem condDensityKL_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ)
    (pYGivenX qYGivenX : α → β → ℝ) :
    condDensityKL μ ν pXY pYGivenX qYGivenX =
      ∫ z, pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2) ∂(μ.prod ν) := rfl

/-- Bridge between `InformationTheory.densityRelEntropy` and `InformationTheory.klDiv` for
probability densities `p` and `q` with respect to a `σ`-finite reference measure `μ`. -/
theorem klDiv_withDensity_eq_ofReal_densityRelEntropy {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {p q : α → ℝ}
    (hp : Measurable p) (hq : Measurable q)
    (hp0 : ∀ x, 0 ≤ p x) (hqpos : ∀ x, 0 < q x)
    (hp1 : ∫ x, p x ∂μ = 1) (hq1 : ∫ x, q x ∂μ = 1)
    (hint : Integrable (fun x ↦ p x * Real.log (p x / q x)) μ) :
    InformationTheory.klDiv
      (μ.withDensity fun x ↦ ENNReal.ofReal (p x))
      (μ.withDensity fun x ↦ ENNReal.ofReal (q x)) =
      ENNReal.ofReal (InformationTheory.densityRelEntropy μ p q) := by
  let P := μ.withDensity fun x ↦ ENNReal.ofReal (p x)
  let Q := μ.withDensity fun x ↦ ENNReal.ofReal (q x)
  have hq_ne : ∀ x, ENNReal.ofReal (q x) ≠ 0 := fun x ↦
    (ENNReal.ofReal_pos.mpr (hqpos x)).ne'
  have hμQ : μ ≪ Q := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hsQ ↦ ?_
    rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff' hs hq.ennreal_ofReal.aemeasurable]
      at hsQ
    have hae : ∀ᵐ x ∂μ, x ∉ s := hsQ.mono fun x hx hxs ↦ hq_ne x (hx hxs)
    rw [ae_iff] at hae
    simpa using hae
  have hPQ : P ≪ Q := (withDensity_absolutelyContinuous _ _).trans hμQ
  have hrnP : P.rnDeriv μ =ᵐ[μ] fun x ↦ ENNReal.ofReal (p x) :=
    Measure.rnDeriv_withDensity μ hp.ennreal_ofReal
  have hrnQ : Q.rnDeriv μ =ᵐ[μ] fun x ↦ ENNReal.ofReal (q x) :=
    Measure.rnDeriv_withDensity μ hq.ennreal_ofReal
  have hdiv : P.rnDeriv Q =ᵐ[μ] fun x ↦ P.rnDeriv μ x / Q.rnDeriv μ x :=
    hμQ.ae_le (Measure.rnDeriv_eq_div (withDensity_absolutelyContinuous _ _)
      (withDensity_absolutelyContinuous _ _))
  have hllr_μ : (fun x ↦ p x * MeasureTheory.llr P Q x) =ᵐ[μ]
      fun x ↦ p x * Real.log (p x / q x) := by
    filter_upwards [hdiv, hrnP, hrnQ] with x hdx hxP hxQ
    rcases (hp0 x).eq_or_lt with hpx0 | hpx_pos
    · simp [← hpx0]
    · rw [MeasureTheory.llr, hdx, hxP, hxQ, ENNReal.toReal_div,
        ENNReal.toReal_ofReal (hp0 x), ENNReal.toReal_ofReal (hqpos x).le]
  have hint_llr : Integrable (MeasureTheory.llr P Q) P := by
    rw [integrable_withDensity_iff hp.ennreal_ofReal (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hae : (fun x ↦ MeasureTheory.llr P Q x * (ENNReal.ofReal (p x)).toReal) =ᵐ[μ]
        fun x ↦ p x * Real.log (p x / q x) :=
      hllr_μ.mono fun x hx ↦ by
        dsimp only at hx ⊢
        rw [mul_comm, ENNReal.toReal_ofReal (hp0 x), hx]
    exact hint.congr hae.symm
  have hp_int : Integrable p μ := by
    by_contra hni
    rw [integral_undef hni] at hp1
    norm_num at hp1
  have hq_int : Integrable q μ := by
    by_contra hni
    rw [integral_undef hni] at hq1
    norm_num at hq1
  have hP_univ : P.real Set.univ = 1 := by
    rw [Measure.real, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all μ hp0), hp1,
      ENNReal.toReal_ofReal zero_le_one]
  have hQ_univ : Q.real Set.univ = 1 := by
    rw [Measure.real, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all μ fun x ↦ (hqpos x).le), hq1,
      ENNReal.toReal_ofReal zero_le_one]
  have h_int_eq : ∫ x, MeasureTheory.llr P Q x ∂P = InformationTheory.densityRelEntropy μ p q := by
    rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
      (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hae : (fun x ↦ (ENNReal.ofReal (p x)).toReal • MeasureTheory.llr P Q x) =ᵐ[μ]
        fun x ↦ p x * Real.log (p x / q x) :=
      hllr_μ.mono fun x hx ↦ by
        dsimp only at hx ⊢
        rw [smul_eq_mul, ENNReal.toReal_ofReal (hp0 x), hx]
    rw [integral_congr_ae hae, InformationTheory.densityRelEntropy_def]
  rw [InformationTheory.klDiv_of_ac_of_integrable hPQ hint_llr, h_int_eq, hP_univ, hQ_univ,
    add_sub_cancel_right]

/-! ### Section 2.2: KNIFE Gaussian Mixture Densities -/

/-- Marginal KNIFE Gaussian mixture density
$q_\theta(y) = \sum_{k=1}^K w_k \mathcal{N}(y; \mu_k, \sigma_k^2)$
(`CondEntropy.tex:197`, Equation 11). -/
noncomputable def knifeMarginalPDF {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → ℝ)
    (v : Fin K → ℝ≥0) (y : ℝ) : ℝ :=
  ∑ k, w k * ProbabilityTheory.gaussianPDFReal (μ k) (v k) y

/-- Definitional unfolding of `knifeMarginalPDF`. -/
@[simp] theorem knifeMarginalPDF_def {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → ℝ)
    (v : Fin K → ℝ≥0) (y : ℝ) :
    knifeMarginalPDF w μ v y =
      ∑ k, w k * ProbabilityTheory.gaussianPDFReal (μ k) (v k) y := rfl

/-- Conditional KNIFE Gaussian mixture density
$q_\theta(y|x) = \sum_{k=1}^K w_k(x) \mathcal{N}(y; \mu_k(x), \sigma_k(x)^2)$
(`CondEntropy.tex:202`, Equation 12). -/
noncomputable def knifeConditionalPDF {α : Type*} {K : ℕ} (w : α → Fin K → ℝ)
    (μ : α → Fin K → ℝ) (v : α → Fin K → ℝ≥0) (x : α) (y : ℝ) : ℝ :=
  ∑ k, w x k * ProbabilityTheory.gaussianPDFReal (μ x k) (v x k) y

/-- Definitional unfolding of `knifeConditionalPDF`. -/
@[simp] theorem knifeConditionalPDF_def {α : Type*} {K : ℕ} (w : α → Fin K → ℝ)
    (μ : α → Fin K → ℝ) (v : α → Fin K → ℝ≥0) (x : α) (y : ℝ) :
    knifeConditionalPDF w μ v x y =
      ∑ k, w x k * ProbabilityTheory.gaussianPDFReal (μ x k) (v x k) y := rfl

/-! ### Sections 2.2 & 3: CLUB, LMC, Optimal LMC, and LMJ Functionals -/

/-- Contrastive log-ratio upper bound (CLUB) mutual information functional
$I_{\mathrm{CLUB}} = \mathbb{E}_{p(x,y)}[\log q(y|x)] - \mathbb{E}_{p(x)p(y)}[\log q(y|x)]$
(`CondEntropy.tex:211`, Equation 13). -/
noncomputable def clubMutualInfo {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) (pX : α → ℝ) (pY : β → ℝ)
    (qYGivenX : α → β → ℝ) : ℝ :=
  (∫ z, pXY z * Real.log (qYGivenX z.1 z.2) ∂(μ.prod ν)) -
    (∫ z, (pX z.1 * pY z.2) * Real.log (qYGivenX z.1 z.2) ∂(μ.prod ν))

/-- Definitional unfolding of `clubMutualInfo`. -/
@[simp] theorem clubMutualInfo_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) (pX : α → ℝ) (pY : β → ℝ)
    (qYGivenX : α → β → ℝ) :
    clubMutualInfo μ ν pXY pX pY qYGivenX =
      (∫ z, pXY z * Real.log (qYGivenX z.1 z.2) ∂(μ.prod ν)) -
        (∫ z, (pX z.1 * pY z.2) * Real.log (qYGivenX z.1 z.2) ∂(μ.prod ν)) := rfl

/-- Marginalized CLUB conditional entropy lower-bound functional $H_{\mathrm{CLUB}}(Y|X)$
(`CondEntropy.tex:231`). -/
noncomputable def clubMarginalizedCondEntropy {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) (pX : α → ℝ) (pY : β → ℝ)
    (qYGivenX : α → β → ℝ) : ℝ :=
  (-∫ x, pX x * Real.log (∫ y, pY y * qYGivenX x y ∂ν) ∂μ) -
    (∫ z, pXY z * Real.log (qYGivenX z.1 z.2) ∂(μ.prod ν)) +
    (∫ z, (pX z.1 * pY z.2) * Real.log (qYGivenX z.1 z.2) ∂(μ.prod ν))

/-- Definitional unfolding of `clubMarginalizedCondEntropy`. -/
@[simp] theorem clubMarginalizedCondEntropy_def {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ)
    (pX : α → ℝ) (pY : β → ℝ) (qYGivenX : α → β → ℝ) :
    clubMarginalizedCondEntropy μ ν pXY pX pY qYGivenX =
      (-∫ x, pX x * Real.log (∫ y, pY y * qYGivenX x y ∂ν) ∂μ) -
        (∫ z, pXY z * Real.log (qYGivenX z.1 z.2) ∂(μ.prod ν)) +
        (∫ z, (pX z.1 * pY z.2) * Real.log (qYGivenX z.1 z.2) ∂(μ.prod ν)) := rfl

/-- Proposed conditional entropy lower-bound functional of marginal and conditional densities
$H_{\mathrm{LMC}}(Y|X;\theta) = -\mathbb{E}_{p(y)}[\log q_\theta(y)] -
\mathbb{E}_{p(x,y)}[\log q_\theta(y|x)] + \mathbb{E}_{p(x)p(y)}[\log q_\theta(y|x)]$
(`CondEntropy.tex:245`). -/
noncomputable def lmcCondEntropy {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) (pX : α → ℝ) (pY : β → ℝ)
    (qY : β → ℝ) (qYGivenX : α → β → ℝ) : ℝ :=
  (-∫ y, pY y * Real.log (qY y) ∂ν) -
    (∫ z, pXY z * Real.log (qYGivenX z.1 z.2) ∂(μ.prod ν)) +
    (∫ z, (pX z.1 * pY z.2) * Real.log (qYGivenX z.1 z.2) ∂(μ.prod ν))

/-- Definitional unfolding of `lmcCondEntropy`. -/
@[simp] theorem lmcCondEntropy_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) (pX : α → ℝ) (pY : β → ℝ)
    (qY : β → ℝ) (qYGivenX : α → β → ℝ) :
    lmcCondEntropy μ ν pXY pX pY qY qYGivenX =
      (-∫ y, pY y * Real.log (qY y) ∂ν) -
        (∫ z, pXY z * Real.log (qYGivenX z.1 z.2) ∂(μ.prod ν)) +
        (∫ z, (pX z.1 * pY z.2) * Real.log (qYGivenX z.1 z.2) ∂(μ.prod ν)) := rfl

/-- Empirical LMC estimator $\hat{H}_{\mathrm{LMC}}(Y|X;\theta)$ (`CondEntropy.tex:250`). -/
noncomputable def empiricalLMC {α : Type*} {N : ℕ} (qY : ℝ → ℝ) (qYGivenX : α → ℝ → ℝ)
    (x xTilde : Fin N → α) (y : Fin N → ℝ) : ℝ :=
  (∑ i, (-Real.log (qY (y i)) - Real.log (qYGivenX (x i) (y i)) +
    Real.log (qYGivenX (xTilde i) (y i)))) / N

/-- Definitional unfolding of `empiricalLMC`. -/
@[simp] theorem empiricalLMC_def {α : Type*} {N : ℕ} (qY : ℝ → ℝ) (qYGivenX : α → ℝ → ℝ)
    (x xTilde : Fin N → α) (y : Fin N → ℝ) :
    empiricalLMC qY qYGivenX x xTilde y =
      (∑ i, (-Real.log (qY (y i)) - Real.log (qYGivenX (x i) (y i)) +
        Real.log (qYGivenX (xTilde i) (y i)))) / N := rfl

/-- Conditional entropy lower-bound functional of marginal and joint densities
$H_{\mathrm{LMJ}}(Y|X;\theta) = -\mathbb{E}_{p(y)}[\log q_\theta(y)] -
\mathbb{E}_{p(x,y)}[\log q_\theta(x,y)] + \mathbb{E}_{p(x)p(y)}[\log q_\theta(x,y)]$
(`CondEntropy.tex:257`). -/
noncomputable def lmjCondEntropy {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) (pX : α → ℝ) (pY : β → ℝ)
    (qY : β → ℝ) (qXY : α × β → ℝ) : ℝ :=
  (-∫ y, pY y * Real.log (qY y) ∂ν) -
    (∫ z, pXY z * Real.log (qXY z) ∂(μ.prod ν)) +
    (∫ z, (pX z.1 * pY z.2) * Real.log (qXY z) ∂(μ.prod ν))

/-- Definitional unfolding of `lmjCondEntropy`. -/
@[simp] theorem lmjCondEntropy_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) (pX : α → ℝ) (pY : β → ℝ)
    (qY : β → ℝ) (qXY : α × β → ℝ) :
    lmjCondEntropy μ ν pXY pX pY qY qXY =
      (-∫ y, pY y * Real.log (qY y) ∂ν) -
        (∫ z, pXY z * Real.log (qXY z) ∂(μ.prod ν)) +
        (∫ z, (pX z.1 * pY z.2) * Real.log (qXY z) ∂(μ.prod ν)) := rfl

/-- General gap $\Delta_{\mathrm{LMC}} = H(Y|X) - H_{\mathrm{LMC}}(Y|X;\theta)$
(`CondEntropy.tex:268`). -/
noncomputable def lmcGap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) (pX : α → ℝ) (pY : β → ℝ)
    (pYGivenX : α → β → ℝ) (qY : β → ℝ) (qYGivenX : α → β → ℝ) : ℝ :=
  densityCondEntropy μ ν pXY pYGivenX - lmcCondEntropy μ ν pXY pX pY qY qYGivenX

/-- Definitional unfolding of `lmcGap`. -/
@[simp] theorem lmcGap_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) (pX : α → ℝ) (pY : β → ℝ)
    (pYGivenX : α → β → ℝ) (qY : β → ℝ) (qYGivenX : α → β → ℝ) :
    lmcGap μ ν pXY pX pY pYGivenX qY qYGivenX =
      densityCondEntropy μ ν pXY pYGivenX - lmcCondEntropy μ ν pXY pX pY qY qYGivenX := rfl

/-- Optimal LMC functional $H^*_{\mathrm{LMC}}(Y|X)$ when $q_\theta(y|x) = p(y|x)$ and
$q_\theta(y) = p(y)$ (`CondEntropy.tex:295`). -/
noncomputable def optLmcCondEntropy {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) (pX : α → ℝ) (pY : β → ℝ)
    (pYGivenX : α → β → ℝ) : ℝ :=
  lmcCondEntropy μ ν pXY pX pY pY pYGivenX

/-- Definitional unfolding of `optLmcCondEntropy`. -/
@[simp] theorem optLmcCondEntropy_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) (pX : α → ℝ) (pY : β → ℝ)
    (pYGivenX : α → β → ℝ) :
    optLmcCondEntropy μ ν pXY pX pY pYGivenX =
      lmcCondEntropy μ ν pXY pX pY pY pYGivenX := rfl

/-- Optimal gap $\Delta^*_{\mathrm{LMC}} = H(Y|X) - H^*_{\mathrm{LMC}}(Y|X)$
(`CondEntropy.tex:298`). -/
noncomputable def optLmcGap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) (pX : α → ℝ) (pY : β → ℝ)
    (pYGivenX : α → β → ℝ) : ℝ :=
  densityCondEntropy μ ν pXY pYGivenX - optLmcCondEntropy μ ν pXY pX pY pYGivenX

/-- Definitional unfolding of `optLmcGap`. -/
@[simp] theorem optLmcGap_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) (pX : α → ℝ) (pY : β → ℝ)
    (pYGivenX : α → β → ℝ) :
    optLmcGap μ ν pXY pX pY pYGivenX =
      densityCondEntropy μ ν pXY pYGivenX - optLmcCondEntropy μ ν pXY pX pY pYGivenX := rfl

/-! ### Section 4.1: Z-Score Normalization and Algorithm 1 Validation Estimators -/

/-- Z-score normalization $z_i^x = (x_i - \mu_x)/\sigma_x$ using canonical
`ProbabilityTheory.sampleMean` and `ProbabilityTheory.sampleStdDev` (`CondEntropy.tex:331,371`). -/
noncomputable def zScoreNormalize {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  (x i - ProbabilityTheory.sampleMean x) / ProbabilityTheory.sampleStdDev x

/-- Definitional unfolding of `zScoreNormalize`. -/
@[simp] theorem zScoreNormalize_def {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    zScoreNormalize x i =
      (x i - ProbabilityTheory.sampleMean x) / ProbabilityTheory.sampleStdDev x := rfl

/-- Validation conditional differential entropy overestimator $\hat{H}^{knifecp}$
(`CondEntropy.tex:386`, Algorithm 1). -/
noncomputable def knifeCP {α : Type*} {N : ℕ} (qCond : α → ℝ → ℝ) (zVal : Fin N → α)
    (yVal : Fin N → ℝ) : ℝ :=
  -(∑ i, Real.log (qCond (zVal i) (yVal i))) / N

/-- Definitional unfolding of `knifeCP`. -/
@[simp] theorem knifeCP_def {α : Type*} {N : ℕ} (qCond : α → ℝ → ℝ) (zVal : Fin N → α)
    (yVal : Fin N → ℝ) :
    knifeCP qCond zVal yVal = -(∑ i, Real.log (qCond (zVal i) (yVal i))) / N := rfl

/-- Validation marginal differential entropy overestimator $\hat{H}^{knifedp}$
(`CondEntropy.tex:387`, Algorithm 1). -/
noncomputable def knifeDP {N : ℕ} (qMarg : ℝ → ℝ) (yVal : Fin N → ℝ) : ℝ :=
  -(∑ i, Real.log (qMarg (yVal i))) / N

/-- Definitional unfolding of `knifeDP`. -/
@[simp] theorem knifeDP_def {N : ℕ} (qMarg : ℝ → ℝ) (yVal : Fin N → ℝ) :
    knifeDP qMarg yVal = -(∑ i, Real.log (qMarg (yVal i))) / N := rfl

/-- Validation LMC conditional entropy underestimator $\hat{H}^{lmcp}$
(`CondEntropy.tex:389`, Algorithm 1). -/
noncomputable def lmcP {α : Type*} {N : ℕ} (qCond : α → ℝ → ℝ) (qMarg : ℝ → ℝ)
    (zVal : Fin N → α) (yVal : Fin N → ℝ) (perm : Equiv.Perm (Fin N)) : ℝ :=
  knifeDP qMarg yVal + knifeCP qCond zVal yVal +
    (∑ i, Real.log (qCond (zVal (perm i)) (yVal i))) / N

/-- Definitional unfolding of `lmcP`. -/
@[simp] theorem lmcP_def {α : Type*} {N : ℕ} (qCond : α → ℝ → ℝ) (qMarg : ℝ → ℝ)
    (zVal : Fin N → α) (yVal : Fin N → ℝ) (perm : Equiv.Perm (Fin N)) :
    lmcP qCond qMarg zVal yVal perm =
      knifeDP qMarg yVal + knifeCP qCond zVal yVal +
        (∑ i, Real.log (qCond (zVal (perm i)) (yVal i))) / N := rfl

/-! ### Section 5.1: Conditional-Entropy $R^2$ Bounds -/

/-- Conditional-entropy upper bound functional $1 - \frac{e^{2h}}{c\,\sigma_y^2}$ for
`Statistics.varianceAccountedFor` (`CondEntropy.tex:600`, repaired with target variance
$\sigma_y^2$). -/
noncomputable def rSquaredEntropyBound (c sigmaYSq h : ℝ) : ℝ :=
  1 - Real.exp (2 * h) / (c * sigmaYSq)

/-- Definitional unfolding of `rSquaredEntropyBound`. -/
@[simp] theorem rSquaredEntropyBound_def (c sigmaYSq h : ℝ) :
    rSquaredEntropyBound c sigmaYSq h = 1 - Real.exp (2 * h) / (c * sigmaYSq) := rfl

/-- Empirical predictability $R^2$ indicator $R^2_E = 1 - \frac{e^{2\hat{H}^E}}{12\,\sigma_y^2}$
(`CondEntropy.tex:612`, repaired with target variance $\sigma_y^2$). -/
noncomputable def rSquaredIndicator (sigmaYSq hEst : ℝ) : ℝ :=
  rSquaredEntropyBound 12 sigmaYSq hEst

/-- Definitional unfolding of `rSquaredIndicator`. -/
@[simp] theorem rSquaredIndicator_def (sigmaYSq hEst : ℝ) :
    rSquaredIndicator sigmaYSq hEst = rSquaredEntropyBound 12 sigmaYSq hEst := rfl

end Papers.arxiv_2406_03824
