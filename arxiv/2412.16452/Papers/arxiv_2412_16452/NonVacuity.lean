module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flora C. Shi, Stephen Bates, Martin J.
   Wainwright, "Sharp Results for Hypothesis Testing with Risk-Sensitive Agents",
   arXiv:2412.16452 (v1), https://arxiv.org/abs/2412.16452. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16452.ConservativeAndLinear

import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Intended-Domain Non-Vacuity Witnesses for Risk-Sensitive and Stochastic-Reward Testing

This module proves joint non-vacuity of the principal-agent hypothesis testing theorems on
genuine continuous-evidence models matching Section 3.1.1 and Section 4.1 of Shi, Bates, and
Wainwright (`arXiv:2412.16452v1`):

1. `nonVacuity_gaussian_crra_joint`: Continuous Gaussian mean testing (`Θ = Bool`,
   `Z ~ N(θ, 1)` with `θ₁ = 2`, `p`-value `X = 1 - Φ(Z)`), strictly concave CRRA utility
   `crraUtility (1 / 2)` (`γ = 1 / 2`), `W₀ = 25`, `C = 16`, `R = 27`, `τ = 1 / 2`. Verifies
   all standing hypotheses of `thmBound_upper`, `propPriorElicit_partOne`, `corPosNull`, and
   `thmBound_sharpness` with strict Bayes FDR separation `0 < bayesFDR < knownBetaBound`.
2. `nonVacuity_stochasticReward_joint`: Continuous Gaussian mean testing (`Ω = ℝ × ℝ`) with
   genuinely non-constant stochastic rewards (`(1/2) δ₁₆ + (1/2) δ₂₇` under null and
   `(1/2) δ₂₇ + (1/2) δ₅₅` under alternative), conditionally independent via `indepFun_prod`,
   stochastically monotone, under CRRA utility `crraUtility (1 / 2)` (`W₀ = 25`, `C = 16`,
   `τ = 1 / 2`). Verifies non-constancy of rewards and all hypotheses of `thmBound_upper`,
   `propPriorElicit_partOne`, `corPosNull`, and `thmBound_sharpness`.
3. `nonVacuity_gaussian_linear_joint`: Risk-neutral Gaussian mean testing (`main.tex:725-736`:
   `θ₁ = 2`, `W₀ = 20`, `C = 10`, `Rconst = 25`, `τ = 1 / 4`, `q₀ = 3 / 10`), verifying
   `corLinearBound`, `linearBound_chain`, and `linearPriorElicitation` with strict separation
   `0 < bayesFDR < bound_I < bound_II < τ * Rconst / C`.

## Main declarations

* `Papers.arxiv_2412_16452.three_quarters_le_cdf_gaussianReal_two`,
  `Papers.arxiv_2412_16452.crraUtility_half_apply`: Gaussian Chebyshev tail bound and half-power
  CRRA identity.
* `Papers.arxiv_2412_16452.gaussianMeanKernel`,
  `Papers.arxiv_2412_16452.twoPointEquiprobable`,
  `Papers.arxiv_2412_16452.stochasticRewardLaw`,
  `Papers.arxiv_2412_16452.stochasticGaussianKernel`: continuous Gaussian and stochastic-reward
  testing kernels.
* `Papers.arxiv_2412_16452.nonVacuity_gaussian_crra_joint`,
  `Papers.arxiv_2412_16452.nonVacuity_stochasticReward_joint`,
  `Papers.arxiv_2412_16452.nonVacuity_gaussian_linear_joint`: joint non-vacuity witnesses.

## Source correspondence

* `main.tex:705-736`: `gaussianMeanKernel`,
  `nonVacuity_gaussian_linear_joint`.
* `main.tex:1526-1662`: `nonVacuity_gaussian_crra_joint`,
  `stochasticRewardLaw`, `stochasticGaussianKernel`, `nonVacuity_stochasticReward_joint`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2412_16452

/-! ### Gaussian Chebyshev bounds, CRRA half-power identities, and FDR separation -/

/-- Chebyshev lower bound on the standard Gaussian CDF at `2`: `3 / 4 ≤ Φ(2)`. -/
theorem three_quarters_le_cdf_gaussianReal_two : (3 : ℝ) / 4 ≤ cdf (gaussianReal 0 1) 2 := by
  have hcheb := meas_ge_le_variance_div_sq (μ := gaussianReal 0 1) (X := id)
    (memLp_id_gaussianReal 2) zero_lt_two
  have hmean : (gaussianReal 0 1)[id] = 0 := by simp [id]
  have hvar : Var[id; gaussianReal 0 1] = 1 := by simp
  rw [hmean, hvar] at hcheb
  have hsub : Ioi (2 : ℝ) ⊆ {x : ℝ | 2 ≤ |id x - 0|} := fun x hx ↦ by
    rw [mem_ofPred_eq, id_eq, sub_zero]
    exact le_trans (le_of_lt (mem_Ioi.mp hx)) (le_abs_self x)
  have hreal_le : (gaussianReal 0 1).real (Ioi 2) ≤ 1 / 4 := by
    have hto := ENNReal.toReal_le_of_le_ofReal (by norm_num) ((measure_mono hsub).trans hcheb)
    rw [← Measure.real] at hto
    linarith
  have htail : (gaussianReal 0 1).real (Ioi 2) = 1 - cdf (gaussianReal 0 1) 2 := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, cdf_eq_real]
  linarith

private lemma fdrCurve_strictMonoOn {β₀ β₁ q₁ q₂ : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : 0 < β₁)
    (hq₁ : q₁ ∈ Icc 0 1) (hq₂ : q₂ ∈ Icc 0 1) (hq : q₁ < q₂) :
    fdrCurve β₀ β₁ q₁ < fdrCurve β₀ β₁ q₂ := by
  have hden₁ := fdrCurve_denom_pos hq₁ (le_of_lt hβ₀) hβ₁ (Or.inr hβ₀)
  have hden₂ := fdrCurve_denom_pos hq₂ (le_of_lt hβ₀) hβ₁ (Or.inr hβ₀)
  rw [fdrCurve_def, fdrCurve_def, div_lt_div_iff₀ hden₁ hden₂]
  have hdiff : q₂ * β₀ * (q₁ * (β₀ - β₁) + β₁) - q₁ * β₀ * (q₂ * (β₀ - β₁) + β₁) =
      (q₂ - q₁) * (β₀ * β₁) := by ring
  have hpos : 0 < (q₂ - q₁) * (β₀ * β₁) := mul_pos (sub_pos.mpr hq) (mul_pos hβ₀ hβ₁)
  linarith

private lemma strict_fdr_separation {Θ : Type*} [MeasurableSpace Θ] {Ω : Type*}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P]
    {Q₀ Q₁ : Measure Θ} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (hQ₀ : Q₀ H.nullSet = 1) (hQ₁ : Q₁ H.altSet = 1) {X : Ω → ℝ} (hX : Measurable X) (τ : ℝ)
    {Δ₀ Δ₁ Δdeny q₀ : ℝ}
    (hβ₀_pos : 0 < compositeApprovalProb P Q₀ X τ)
    (hpow : compositeApprovalProb P Q₀ X τ < compositeApprovalProb P Q₁ X τ)
    (hΔle : Δ₀ ≤ Δ₁) (hΔ₁_pos : 0 < Δ₁)
    (hnondeg : compositeApprovalProb P Q₀ X τ * Δ₀ < Δdeny)
    (hideal : Δdeny < compositeApprovalProb P Q₁ X τ * Δ₁)
    (hq₀ : q₀ ∈ Icc 0 1) (hq₀_pos : 0 < q₀)
    (hq_lt : q₀ * (compositeApprovalProb P Q₁ X τ * Δ₁ -
      compositeApprovalProb P Q₀ X τ * Δ₀) < compositeApprovalProb P Q₁ X τ * Δ₁ - Δdeny) :
    0 < bayesFDR H P (mixturePrior q₀ Q₀ Q₁) X τ ∧
      bayesFDR H P (mixturePrior q₀ Q₀ Q₁) X τ <
        knownBetaBound (compositeApprovalProb P Q₀ X τ) (compositeApprovalProb P Q₁ X τ)
          Δ₀ Δ₁ Δdeny := by
  have hβ₁_pos : 0 < compositeApprovalProb P Q₁ X τ := lt_trans hβ₀_pos hpow
  have hsub_pos := altGain_mul_sub_nullGain_pos (le_of_lt hβ₀_pos) hpow hΔle hΔ₁_pos
  have hqstar_mem := priorNullBound_mem_Icc hsub_pos (le_of_lt hideal) (le_of_lt hnondeg)
  have hq_strict : q₀ < priorNullBound (compositeApprovalProb P Q₀ X τ)
      (compositeApprovalProb P Q₁ X τ) Δ₀ Δ₁ Δdeny := by
    rw [priorNullBound_def, lt_div_iff₀ hsub_pos]
    exact hq_lt
  have hfdr_eq := bayesFDR_mixturePrior_eq_fdrCurve H P hq₀ Q₀ Q₁ hQ₀ hQ₁ hX τ
  refine ⟨?_, ?_⟩
  · rw [hfdr_eq, fdrCurve_def]
    exact div_pos (mul_pos hq₀_pos hβ₀_pos)
      (fdrCurve_denom_pos hq₀ (le_of_lt hβ₀_pos) hβ₁_pos (Or.inr hβ₀_pos))
  · rw [hfdr_eq, ← fdrCurve_priorNullBound (ne_of_gt hsub_pos)]
    exact fdrCurve_strictMonoOn hβ₀_pos hβ₁_pos hq₀ hqstar_mem hq_strict

private lemma measurable_gaussianMeanPValue : Measurable gaussianMeanPValue := by
  rw [show gaussianMeanPValue = fun z ↦ 1 - cdf (gaussianReal 0 1) z from
    funext gaussianMeanPValue_def]
  exact measurable_const.sub (monotone_cdf (gaussianReal 0 1)).measurable

/-- Closed-form square-root evaluation of CRRA utility at `γ = 1 / 2`:
`crraUtility (1 / 2) w = 2 * √w`. -/
theorem crraUtility_half_apply (w : ℝ) : crraUtility (1 / 2) w = 2 * √w := by
  rw [crraUtility_of_ne_one (by norm_num), Real.sqrt_eq_rpow,
    show (1 - (1 : ℝ) / 2) = 1 / 2 by norm_num, div_eq_mul_inv]
  ring

private lemma crraUtility_half_evals :
    crraUtility (1 / 2) 9 = 6 ∧ crraUtility (1 / 2) 25 = 10 ∧
      crraUtility (1 / 2) 36 = 12 ∧ crraUtility (1 / 2) 64 = 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [crraUtility_half_apply]
  · rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

private lemma measurable_crraUtility_half : Measurable (crraUtility (1 / 2)) := by
  rw [show crraUtility (1 / 2) = fun w ↦ 2 * √w from funext crraUtility_half_apply]
  exact measurable_const.mul Real.continuous_sqrt.measurable

private lemma concaveOn_crraUtility_Ici {γ c : ℝ} (hγ : γ ∈ Icc 0 1) (hc : 0 < c) :
    ConcaveOn ℝ (Ici c) (crraUtility γ) :=
  (concaveOn_crraUtility hγ).subset (fun _ hx ↦ lt_of_lt_of_le hc hx) (convex_Ici c)

private lemma monotoneOn_crraUtility_Ici {γ c : ℝ} (hγ : γ ≤ 1) (hc : 0 < c) :
    MonotoneOn (crraUtility γ) (Ici c) :=
  (monotoneOn_crraUtility hγ).mono fun _ hx ↦ lt_of_lt_of_le hc hx

private lemma stdNormalUpperQuantile_one_half : stdNormalUpperQuantile (1 / 2) = 0 := by
  rw [stdNormalUpperQuantile_apply, show (1 - (1 : ℝ) / 2) = 1 / 2 by norm_num,
    stdNormalQuantile_one_half]

/-! ### Gaussian mean testing and stochastic-reward model definitions -/

/-- Binary Gaussian mean-testing Markov kernel sending `false` to `N(0, 1)` and `true` to
`N(θ₁, 1)`. -/
def gaussianMeanKernel (θ₁ : ℝ) : Kernel Bool ℝ :=
  Kernel.ofFunOfCountable fun b ↦ gaussianReal (if b then θ₁ else 0) 1

theorem gaussianMeanKernel_def (θ₁ : ℝ) :
    gaussianMeanKernel θ₁ =
      Kernel.ofFunOfCountable fun b ↦ gaussianReal (if b then θ₁ else 0) 1 := by rfl

@[simp]
theorem gaussianMeanKernel_apply (θ₁ : ℝ) (b : Bool) :
    gaussianMeanKernel θ₁ b = gaussianReal (if b then θ₁ else 0) 1 := by
  rw [gaussianMeanKernel_def]; rfl

instance instIsMarkovKernelGaussianMeanKernel (θ₁ : ℝ) :
    IsMarkovKernel (gaussianMeanKernel θ₁) :=
  ⟨fun b ↦ by rw [gaussianMeanKernel_apply]; infer_instance⟩

/-- Equiprobable two-atom probability measure `(1 / 2) δ_a + (1 / 2) δ_b` on `ℝ`. -/
def twoPointEquiprobable (a b : ℝ) : Measure ℝ :=
  mixturePrior (1 / 2) (Measure.dirac a) (Measure.dirac b)

theorem twoPointEquiprobable_def (a b : ℝ) :
    twoPointEquiprobable a b = mixturePrior (1 / 2) (Measure.dirac a) (Measure.dirac b) := by rfl

@[simp]
theorem twoPointEquiprobable_apply (a b : ℝ) (s : Set ℝ) :
    twoPointEquiprobable a b s = (2⁻¹ : ℝ≥0∞) * Measure.dirac a s +
      (2⁻¹ : ℝ≥0∞) * Measure.dirac b s := by
  rw [twoPointEquiprobable_def, mixturePrior_apply, one_div,
    show (1 - 2⁻¹ : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos zero_lt_two]
  norm_num

instance instIsProbabilityMeasureTwoPointEquiprobable (a b : ℝ) :
    IsProbabilityMeasure (twoPointEquiprobable a b) := by
  rw [twoPointEquiprobable_def]
  exact isProbabilityMeasure_mixturePrior (by norm_num) _ _

/-- Conditional reward distribution on `ℝ` equal to `(1 / 2) δ₁₆ + (1 / 2) δ₂₇` under null
(`false`) and `(1 / 2) δ₂₇ + (1 / 2) δ₅₅` under alternative (`true`). -/
def stochasticRewardLaw (b : Bool) : Measure ℝ :=
  if b then twoPointEquiprobable 27 55 else twoPointEquiprobable 16 27

theorem stochasticRewardLaw_def (b : Bool) :
    stochasticRewardLaw b =
      if b then twoPointEquiprobable 27 55 else twoPointEquiprobable 16 27 := by rfl

@[simp]
theorem stochasticRewardLaw_false : stochasticRewardLaw false = twoPointEquiprobable 16 27 := by
  rw [stochasticRewardLaw_def]; rfl

@[simp]
theorem stochasticRewardLaw_true : stochasticRewardLaw true = twoPointEquiprobable 27 55 := by
  rw [stochasticRewardLaw_def]; rfl

instance instIsProbabilityMeasureStochasticRewardLaw (b : Bool) :
    IsProbabilityMeasure (stochasticRewardLaw b) := by
  cases b <;> simp only [stochasticRewardLaw_false, stochasticRewardLaw_true] <;> infer_instance

/-- Joint Markov kernel on `ℝ × ℝ` generating independent Gaussian test statistics `Z ~ N(θ, 1)`
(with `θ = 0` under `false` and `θ = 2` under `true`) and stochastic rewards from
`stochasticRewardLaw`. -/
def stochasticGaussianKernel : Kernel Bool (ℝ × ℝ) :=
  Kernel.ofFunOfCountable fun b ↦ (gaussianReal (if b then (2 : ℝ) else 0) 1).prod
    (stochasticRewardLaw b)

theorem stochasticGaussianKernel_def :
    stochasticGaussianKernel =
      Kernel.ofFunOfCountable fun b ↦
        (gaussianReal (if b then (2 : ℝ) else 0) 1).prod (stochasticRewardLaw b) := by rfl

@[simp]
theorem stochasticGaussianKernel_apply (b : Bool) :
    stochasticGaussianKernel b =
      (gaussianReal (if b then (2 : ℝ) else 0) 1).prod (stochasticRewardLaw b) := by
  rw [stochasticGaussianKernel_def]; rfl

instance instIsMarkovKernelStochasticGaussianKernel :
    IsMarkovKernel stochasticGaussianKernel :=
  ⟨fun b ↦ by rw [stochasticGaussianKernel_apply]; infer_instance⟩

private lemma dirac_Ici_mono {a b r : ℝ} (hab : a ≤ b) :
    Measure.dirac a (Ici r) ≤ Measure.dirac b (Ici r) := by
  rw [Measure.dirac_apply' _ measurableSet_Ici, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases hra : r ≤ a
  · simp [hra, hra.trans hab]
  · simp [hra]

private lemma stochasticGaussianKernel_nonconst_reward (θ : Bool) :
    ¬ ∃ c : ℝ, (Prod.snd : ℝ × ℝ → ℝ) =ᵐ[stochasticGaussianKernel θ] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  have hsingle : ∀ x : ℝ, (stochasticGaussianKernel θ) {ω : ℝ × ℝ | ω.2 = x} =
      (stochasticRewardLaw θ) {x} := fun x ↦ by
    rw [show {ω : ℝ × ℝ | ω.2 = x} = univ ×ˢ ({x} : Set ℝ) by ext ω; simp,
      stochasticGaussianKernel_apply, Measure.prod_prod, measure_univ, one_mul]
  have hae_meas : ∀ x : ℝ, (stochasticRewardLaw θ) {x} ≠ 0 → c = x := fun x hx ↦ by
    by_contra hne
    have hle : (stochasticGaussianKernel θ) {ω : ℝ × ℝ | ω.2 = x} ≤ 0 :=
      (ae_iff.mp hc) ▸ measure_mono fun ω hω hωc ↦ hne (Eq.trans (Eq.symm hωc) hω)
    rw [hsingle] at hle
    exact hx (nonpos_iff_eq_zero.mp hle)
  cases θ
  · have hc16 := hae_meas 16 (by simp); have hc27 := hae_meas 27 (by simp); linarith
  · have hc27 := hae_meas 27 (by simp); have hc55 := hae_meas 55 (by simp); linarith

private lemma twoPointEquiprobable_ae_mem {a b : ℝ} :
    ∀ᵐ r ∂(twoPointEquiprobable a b), r = a ∨ r = b := by
  rw [ae_iff]
  have hcompl : {r : ℝ | ¬ (r = a ∨ r = b)} = ({a, b} : Set ℝ)ᶜ := by ext r; simp
  have hm : MeasurableSet ({a, b} : Set ℝ)ᶜ := ((MeasurableSet.singleton b).insert a).compl
  rw [hcompl, twoPointEquiprobable_apply, Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]
  simp

private lemma stochasticGaussianKernel_ae_mem (b : Bool) :
    ∀ᵐ ω ∂(stochasticGaussianKernel b),
      (if b then ω.2 = 27 ∨ ω.2 = 55 else ω.2 = 16 ∨ ω.2 = 27) := by
  have hlaw : ∀ᵐ r ∂(stochasticRewardLaw b),
      if b then r = 27 ∨ r = 55 else r = 16 ∨ r = 27 := by
    cases b <;> simp [twoPointEquiprobable_ae_mem]
  rw [ae_iff] at hlaw ⊢
  have hset : {ω : ℝ × ℝ | ¬ (if b then ω.2 = 27 ∨ ω.2 = 55 else ω.2 = 16 ∨ ω.2 = 27)} =
      univ ×ˢ {r : ℝ | ¬ (if b then r = 27 ∨ r = 55 else r = 16 ∨ r = 27)} := by ext ω; simp
  rw [hset, stochasticGaussianKernel_apply, Measure.prod_prod, hlaw, mul_zero]

private lemma integral_snd_twoPointEquiprobable (a b : ℝ) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫ ω : ℝ × ℝ, g ω.2 ∂(μ.prod (twoPointEquiprobable a b)) = (1 / 2) * g a + (1 / 2) * g b := by
  have hmap : (μ.prod (twoPointEquiprobable a b)).map Prod.snd = twoPointEquiprobable a b := by
    simp
  rw [← integral_map measurable_snd.aemeasurable hg_meas.aestronglyMeasurable, hmap,
    twoPointEquiprobable_def, integral_mixturePrior (by norm_num)
      (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac]
  ring

private lemma gaussianMean_two_power_half :
    (gaussianReal 2 1).real (approvalSet gaussianMeanPValue (1 / 2)) =
      cdf (gaussianReal 0 1) 2 := by
  rw [gaussianMeanTestPower_eq 2 (by norm_num) (by norm_num), stdNormalUpperQuantile_one_half,
    zero_sub, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-! ### Witness 1: Risk-averse CRRA Gaussian mean testing -/

/-- Joint intended-domain non-vacuity witness for risk-averse CRRA (`γ = 1 / 2`) continuous
Gaussian mean testing (`Θ = Bool`, `Z ~ N(θ, 1)` with `θ₁ = 2`, `X = 1 - Φ(Z)`, `W₀ = 25`,
`C = 16`, `R = 27`, `τ = 1 / 2`). -/
theorem nonVacuity_gaussian_crra_joint :
    let H := HypothesisPartition.twoPoint
    let P := gaussianMeanKernel 2
    let Q₀ : Measure Bool := Measure.dirac false
    let Q₁ : Measure Bool := Measure.dirac true
    let X := gaussianMeanPValue
    let R : ℝ → ℝ := fun _ ↦ 27
    let U := crraUtility (1 / 2)
    let β₀ := compositeApprovalProb P Q₀ X (1 / 2)
    let β₁ := compositeApprovalProb P Q₁ X (1 / 2)
    let Δ₀ := compositeUtilityGain P Q₀ U 25 16 R
    let Δ₁ := compositeUtilityGain P Q₁ U 25 16 R
    let Δdeny := denyUtilityLoss U 25 16
    IsSuperUniformNull H P X ∧ HasNonDominatingCost P R 16 ∧
    IsStochasticallyMonotoneReward H P R ∧ HasCondIndepEvidenceReward P X R ∧
    ConcaveOn ℝ (Ici (25 - 16)) U ∧ MonotoneOn U (Ici (25 - 16)) ∧
    HasUncorrelatedRegimeGain P Q₀ U 25 16 X R (1 / 2) ∧
    HasUncorrelatedRegimeGain P Q₁ U 25 16 X R (1 / 2) ∧
    0 < Δdeny ∧ 0 < Δ₁ ∧ β₀ < β₁ ∧ β₀ * Δ₀ < Δdeny ∧ Δdeny < β₁ * Δ₁ ∧
    (∃ q₀ ∈ Icc (0 : ℝ) 1, 0 < q₀ ∧ OptsIn P (mixturePrior q₀ Q₀ Q₁) U 25 16 X R (1 / 2) ∧
      q₀ ≤ priorNullBound β₀ β₁ Δ₀ Δ₁ Δdeny ∧
      0 < bayesFDR H P (mixturePrior q₀ Q₀ Q₁) X (1 / 2) ∧
      bayesFDR H P (mixturePrior q₀ Q₀ Q₁) X (1 / 2) < knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny ∧
      bayesFDR H P (mixturePrior q₀ Q₀ Q₁) X (1 / 2) ≤
        knownBetaBound (1 / 2) 1 (U (25 + 27 - 16) - U (25 - 16))
          (U (25 + 27 - 16) - U (25 - 16)) Δdeny) ∧
    (∃ qStar ∈ Icc (0 : ℝ) 1,
      expectedOptInUtility P (mixturePrior qStar Q₀ Q₁) U 25 16 X R (1 / 2) = U 25 ∧
      OptsIn P (mixturePrior qStar Q₀ Q₁) U 25 16 X R (1 / 2) ∧
      bayesFDR H P (mixturePrior qStar Q₀ Q₁) X (1 / 2) =
        knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny) := by
  intro H P Q₀ Q₁ X R U β₀ β₁ Δ₀ Δ₁ Δdeny
  have hQ₀ : Q₀ H.nullSet = 1 := by simp [Q₀, H]
  have hQ₁ : Q₁ H.altSet = 1 := by simp [Q₁, H]
  have hSU : IsSuperUniformNull H P X := by
    simpa [H, P, gaussianMeanKernel_def, X] using gaussianMean_isSuperUniformNull (θ₁ := 2)
  have hNDC : HasNonDominatingCost P R 16 := by
    rw [hasNonDominatingCost_iff]
    refine ⟨fun _ ↦ by dsimp [R]; exact integrable_const 27, fun θ ↦ ?_⟩
    simp [R, probReal_univ]; norm_num
  have hStoch : IsStochasticallyMonotoneReward H P R := by
    rw [isStochasticallyMonotoneReward_iff]
    intro _ _ _ _ r
    by_cases hr : r ≤ 27 <;> simp [R, hr]
  have hIndep : HasCondIndepEvidenceReward P X R := by
    rw [hasCondIndepEvidenceReward_iff]
    exact fun θ ↦ indepFun_const_right (μ := P θ) X 27
  have hU_conc :=
    concaveOn_crraUtility_Ici (γ := 1 / 2) (c := 25 - 16) (by norm_num) (by norm_num)
  have hU_mono :=
    monotoneOn_crraUtility_Ici (γ := 1 / 2) (c := 25 - 16) (by norm_num) (by norm_num)
  have hcov₀ := hasUncorrelatedRegimeGain_dirac P U 25 16 X R false (1 / 2)
  have hcov₁ := hasUncorrelatedRegimeGain_dirac P U 25 16 X R true (1 / 2)
  have hU9 : U 9 = 6 := crraUtility_half_evals.1
  have hU25 : U 25 = 10 := crraUtility_half_evals.2.1
  have hU36 : U 36 = 12 := crraUtility_half_evals.2.2.1
  have hΔdeny : Δdeny = 4 := by
    rw [show Δdeny = denyUtilityLoss U 25 16 from rfl, denyUtilityLoss_def,
      show (25 : ℝ) - 16 = 9 by norm_num, hU25, hU9]
    norm_num
  have hΔ₀ : Δ₀ = 6 := by
    rw [show Δ₀ = compositeUtilityGain P Q₀ U 25 16 R from rfl, compositeUtilityGain_dirac,
      pointwiseUtilityGain_def]
    simp only [R, show (25 : ℝ) + 27 - 16 = 36 by norm_num, show (25 : ℝ) - 16 = 9 by norm_num,
      integral_const, probReal_univ, one_smul, hU36, hU9]
    norm_num
  have hΔ₁ : Δ₁ = 6 := by
    rw [show Δ₁ = compositeUtilityGain P Q₁ U 25 16 R from rfl, compositeUtilityGain_dirac,
      pointwiseUtilityGain_def]
    simp only [R, show (25 : ℝ) + 27 - 16 = 36 by norm_num, show (25 : ℝ) - 16 = 9 by norm_num,
      integral_const, probReal_univ, one_smul, hU36, hU9]
    norm_num
  have hβ₀ : β₀ = 1 / 2 := by
    dsimp [β₀, Q₀, P, X]
    rw [compositeApprovalProb_dirac, approvalProb_def, gaussianMeanKernel_apply]
    simpa using gaussianMean_nullApprovalProb_eq (τ := 1 / 2) (by norm_num) (by norm_num)
  have hβ₁_eq : β₁ = cdf (gaussianReal 0 1) 2 := by
    dsimp [β₁, Q₁, P, X]
    rw [compositeApprovalProb_dirac, approvalProb_def, gaussianMeanKernel_apply]
    exact gaussianMean_two_power_half
  have hβ₁_ge : (3 : ℝ) / 4 ≤ β₁ := hβ₁_eq ▸ three_quarters_le_cdf_gaussianReal_two
  have hβ₁_le : β₁ ≤ 1 := hβ₁_eq ▸ cdf_le_one _ _
  have hpow : β₀ < β₁ := by linarith
  have hnondeg_lt : β₀ * Δ₀ < Δdeny := by rw [hβ₀, hΔ₀, hΔdeny]; norm_num
  have hideal_lt : Δdeny < β₁ * Δ₁ := by rw [hΔ₁, hΔdeny]; linarith
  have hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω :=
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by norm_num
  have hint : ∀ θ, Integrable (fun ω ↦ U (25 + R ω - 16)) (P θ) := fun _ ↦ by
    dsimp [R]; exact integrable_const _
  have hint₀ : Integrable (fun z : Bool × ℝ ↦ U (25 + R z.2 - 16)) (Q₀ ⊗ₘ P) := by
    dsimp [R]; exact integrable_const _
  have hint₁ : Integrable (fun z : Bool × ℝ ↦ U (25 + R z.2 - 16)) (Q₁ ⊗ₘ P) := by
    dsimp [R]; exact integrable_const _
  refine ⟨hSU, hNDC, hStoch, hIndep, hU_conc, hU_mono, hcov₀, hcov₁, by linarith, by linarith,
    hpow, hnondeg_lt, hideal_lt, ?_, ?_⟩
  · have hq₀ : (1 / 6 : ℝ) ∈ Icc 0 1 := by norm_num
    have hopt : OptsIn P (mixturePrior (1 / 6) Q₀ Q₁) U 25 16 X R (1 / 2) := by
      rw [optsIn_iff, expectedOptInUtility_mixturePrior_of_uncorrelated hq₀ Q₀ Q₁
        measurable_gaussianMeanPValue measurable_const hIndep hU_mono (1 / 2) hR_nn hint₀ hint₁
        hcov₀ hcov₁, optInLinearFun_def]
      change U 25 ≤ (1 / 6 : ℝ) * (β₀ * Δ₀ - β₁ * Δ₁) + (U (25 - 16) + β₁ * Δ₁)
      rw [hβ₀, hΔ₀, hΔ₁, show (25 : ℝ) - 16 = 9 by norm_num, hU9, hU25]
      linarith
    have hq_le := propPriorElicit_partOne hQ₀ hQ₁ measurable_gaussianMeanPValue measurable_const
      hStoch hIndep hU_mono (1 / 2) hR_nn hint hint₀ hint₁ hcov₀ hcov₁ hpow (by linarith) hq₀
      hopt
    obtain ⟨hfdr_pos, hfdr_lt⟩ := strict_fdr_separation hQ₀ hQ₁ measurable_gaussianMeanPValue
      (1 / 2) (by linarith) hpow (by linarith) (by linarith) hnondeg_lt hideal_lt hq₀
      (by norm_num) (by
        change (1 / 6 : ℝ) * (β₁ * Δ₁ - β₀ * Δ₀) < β₁ * Δ₁ - Δdeny
        rw [hβ₀, hΔ₀, hΔ₁, hΔdeny]
        linarith)
    have hcor := corPosNull hQ₀ hQ₁ measurable_gaussianMeanPValue measurable_const hSU
      hIndep hU_conc hU_mono (by linarith) (le_refl 27) (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
      (by norm_num : (1 / 2 : ℝ) < 1) hβ₁_le hR_nn (fun _ ↦ integrable_const 27)
      (fun _ _ ↦ by simp [probReal_univ]) (fun _ _ ↦ by simp [probReal_univ])
      hint hint₀ hint₁
      (by
        change (1 / 2 : ℝ) * (U (25 + 27 - 16) - U (25 - 16)) ≤ Δdeny
        rw [show (25 : ℝ) + 27 - 16 = 36 by norm_num, show (25 : ℝ) - 16 = 9 by norm_num,
          hU36, hU9, hΔdeny]
        norm_num)
      hq₀ hopt
    exact ⟨1 / 6, hq₀, by norm_num, hopt, hq_le, hfdr_pos, hfdr_lt, hcor⟩
  · exact thmBound_sharpness hQ₀ hQ₁ measurable_gaussianMeanPValue measurable_const hStoch hIndep
      hU_mono (1 / 2) hR_nn hint hint₀ hint₁ hcov₀ hcov₁ hpow (by linarith)
      (le_of_lt hideal_lt) (le_of_lt hnondeg_lt)

/-! ### Witness 2: Stochastic-reward, risk-averse, continuous Gaussian testing -/

/-- Joint intended-domain non-vacuity witness with genuinely non-constant stochastic rewards
(`rewardLaw false = (1 / 2) δ₁₆ + (1 / 2) δ₂₇`, `rewardLaw true = (1 / 2) δ₂₇ + (1 / 2) δ₅₅`),
continuous Gaussian evidence `X(z, r) = 1 - Φ(z)` (`θ₁ = 2`), and CRRA utility
`crraUtility (1 / 2)` (`W₀ = 25`, `C = 16`, `τ = 1 / 2`). -/
theorem nonVacuity_stochasticReward_joint :
    let H := HypothesisPartition.twoPoint
    let P := stochasticGaussianKernel
    let Q₀ : Measure Bool := Measure.dirac false
    let Q₁ : Measure Bool := Measure.dirac true
    let X : ℝ × ℝ → ℝ := fun ω ↦ gaussianMeanPValue ω.1
    let R : ℝ × ℝ → ℝ := Prod.snd
    let U := crraUtility (1 / 2)
    let β₀ := compositeApprovalProb P Q₀ X (1 / 2)
    let β₁ := compositeApprovalProb P Q₁ X (1 / 2)
    let Δ₀ := compositeUtilityGain P Q₀ U 25 16 R
    let Δ₁ := compositeUtilityGain P Q₁ U 25 16 R
    let Δdeny := denyUtilityLoss U 25 16
    (∀ θ : Bool, ¬ ∃ c : ℝ, R =ᵐ[P θ] fun _ ↦ c) ∧
    IsSuperUniformNull H P X ∧ HasNonDominatingCost P R 16 ∧
    IsStochasticallyMonotoneReward H P R ∧ HasCondIndepEvidenceReward P X R ∧
    ConcaveOn ℝ (Ici (25 - 16)) U ∧ MonotoneOn U (Ici (25 - 16)) ∧
    HasUncorrelatedRegimeGain P Q₀ U 25 16 X R (1 / 2) ∧
    HasUncorrelatedRegimeGain P Q₁ U 25 16 X R (1 / 2) ∧
    0 < Δdeny ∧ 0 < Δ₁ ∧ β₀ < β₁ ∧ β₀ * Δ₀ < Δdeny ∧ Δdeny < β₁ * Δ₁ ∧
    (1 / 2 : ℝ) * (U (25 + 43 / 2 - 16) - U (25 - 16)) < Δdeny ∧
    (∃ q₀ ∈ Icc (0 : ℝ) 1, 0 < q₀ ∧ OptsIn P (mixturePrior q₀ Q₀ Q₁) U 25 16 X R (1 / 2) ∧
      q₀ ≤ priorNullBound β₀ β₁ Δ₀ Δ₁ Δdeny ∧
      0 < bayesFDR H P (mixturePrior q₀ Q₀ Q₁) X (1 / 2) ∧
      bayesFDR H P (mixturePrior q₀ Q₀ Q₁) X (1 / 2) < knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny ∧
      bayesFDR H P (mixturePrior q₀ Q₀ Q₁) X (1 / 2) ≤
        knownBetaBound (1 / 2) 1 (U (25 + 43 / 2 - 16) - U (25 - 16))
          (U (25 + 41 - 16) - U (25 - 16)) Δdeny) ∧
    (∃ qStar ∈ Icc (0 : ℝ) 1,
      expectedOptInUtility P (mixturePrior qStar Q₀ Q₁) U 25 16 X R (1 / 2) = U 25 ∧
      OptsIn P (mixturePrior qStar Q₀ Q₁) U 25 16 X R (1 / 2) ∧
      bayesFDR H P (mixturePrior qStar Q₀ Q₁) X (1 / 2) =
        knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny) := by
  intro H P Q₀ Q₁ X R U β₀ β₁ Δ₀ Δ₁ Δdeny
  have hQ₀ : Q₀ H.nullSet = 1 := by simp [Q₀, H]
  have hQ₁ : Q₁ H.altSet = 1 := by simp [Q₁, H]
  have hX_meas : Measurable X := measurable_gaussianMeanPValue.comp measurable_fst
  have hR_meas : Measurable R := measurable_snd
  have happ_eq : ∀ b : Bool, ∀ τ : ℝ,
      approvalProb P X b τ =
        (gaussianReal (if b then (2 : ℝ) else 0) 1).real (approvalSet gaussianMeanPValue τ) := by
    intro b τ
    have hset : approvalSet X τ = approvalSet gaussianMeanPValue τ ×ˢ univ := by ext ω; simp [X]
    dsimp [P]
    rw [approvalProb_def, hset, stochasticGaussianKernel_apply, Measure.real, Measure.prod_prod,
      measure_univ, mul_one, Measure.real]
  have hSU : IsSuperUniformNull H P X := by
    rw [isSuperUniformNull_iff]
    intro b hb τ hτ
    have hb' : b = false := by simpa [H] using hb
    subst hb'
    rw [happ_eq false τ]
    have hbase := (isSuperUniformNull_iff.mp (gaussianMean_isSuperUniformNull (θ₁ := 2)))
      false (by simp) τ hτ
    rw [approvalProb_def] at hbase
    exact hbase
  have hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω := fun θ ↦ by
    filter_upwards [stochasticGaussianKernel_ae_mem θ] with ω hω
    cases θ <;> simp only [↓reduceIte, Bool.false_eq_true] at hω <;> rcases hω with h | h <;>
      dsimp [R] <;> linarith
  have hR_le55 : ∀ θ, ∀ᵐ ω ∂(P θ), R ω ≤ 55 := fun θ ↦ by
    filter_upwards [stochasticGaussianKernel_ae_mem θ] with ω hω
    cases θ <;> simp only [↓reduceIte, Bool.false_eq_true] at hω <;> rcases hω with h | h <;>
      dsimp [R] <;> linarith
  have hR_int : ∀ θ, Integrable R (P θ) := fun θ ↦ by
    refine (integrable_const (55 : ℝ)).mono' hR_meas.aestronglyMeasurable ?_
    filter_upwards [hR_nn θ, hR_le55 θ] with ω h0 h55
    rw [Real.norm_of_nonneg h0]; exact h55
  have hmean₀ : ∫ ω, R ω ∂(P false) = 43 / 2 := by
    dsimp [P, R]
    rw [stochasticGaussianKernel_apply, stochasticRewardLaw_false,
      show (∫ ω : ℝ × ℝ, ω.2 ∂_) = (1 / 2 : ℝ) * id 16 + (1 / 2) * id 27 from
        integral_snd_twoPointEquiprobable 16 27 measurable_id _]
    norm_num
  have hmean₁ : ∫ ω, R ω ∂(P true) = 41 := by
    dsimp [P, R]
    rw [stochasticGaussianKernel_apply, stochasticRewardLaw_true,
      show (∫ ω : ℝ × ℝ, ω.2 ∂_) = (1 / 2 : ℝ) * id 27 + (1 / 2) * id 55 from
        integral_snd_twoPointEquiprobable 27 55 measurable_id _]
    norm_num
  have hNDC : HasNonDominatingCost P R 16 := by
    rw [hasNonDominatingCost_iff]
    refine ⟨hR_int, fun θ ↦ ?_⟩
    cases θ <;> simp [hmean₀, hmean₁] <;> norm_num
  have hStoch : IsStochasticallyMonotoneReward H P R := by
    rw [isStochasticallyMonotoneReward_iff]
    intro θ₀ h₀ θ₁ h₁ r
    have h0' : θ₀ = false := by simpa [H] using h₀
    have h1' : θ₁ = true := by simpa [H] using h₁
    subst h0' h1'
    have hset : {ω : ℝ × ℝ | r ≤ R ω} = univ ×ˢ Ici r := by ext ω; simp [R]
    dsimp [P]
    rw [hset, stochasticGaussianKernel_apply, stochasticGaussianKernel_apply, Measure.prod_prod,
      Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul]
    simp only [stochasticRewardLaw_false, stochasticRewardLaw_true, twoPointEquiprobable_apply]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (dirac_Ici_mono (by norm_num)) (by positivity))
      (mul_le_mul_of_nonneg_left (dirac_Ici_mono (by norm_num)) (by positivity))
  have hIndep : HasCondIndepEvidenceReward P X R := by
    rw [hasCondIndepEvidenceReward_iff]
    intro θ; dsimp [P, X, R]; rw [stochasticGaussianKernel_apply]
    exact indepFun_prod measurable_gaussianMeanPValue measurable_id
  have hU_conc :=
    concaveOn_crraUtility_Ici (γ := 1 / 2) (c := 25 - 16) (by norm_num) (by norm_num)
  have hU_mono :=
    monotoneOn_crraUtility_Ici (γ := 1 / 2) (c := 25 - 16) (by norm_num) (by norm_num)
  have hU9 : U 9 = 6 := crraUtility_half_evals.1
  have hU25 : U 25 = 10 := crraUtility_half_evals.2.1
  have hU36 : U 36 = 12 := crraUtility_half_evals.2.2.1
  have hU64 : U 64 = 16 := crraUtility_half_evals.2.2.2
  have hU_int : ∀ θ, Integrable (fun ω ↦ U (25 + R ω - 16)) (P θ) := fun θ ↦ by
    have hm : Measurable (fun ω : ℝ × ℝ ↦ U (25 + R ω - 16)) :=
      measurable_crraUtility_half.comp ((measurable_const.add hR_meas).sub measurable_const)
    refine (integrable_const (16 : ℝ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hR_nn θ, hR_le55 θ] with ω h0 h55
    have hnn : 0 ≤ U (25 + R ω - 16) := by dsimp [U]; rw [crraUtility_half_apply]; positivity
    have hle : U (25 + R ω - 16) ≤ 16 := hU64 ▸ hU_mono (by norm_num; linarith) (by norm_num)
      (by linarith)
    rw [Real.norm_of_nonneg hnn]; exact hle
  have hint_prod : ∀ (Q : Measure Bool) [IsProbabilityMeasure Q],
      Integrable (fun z : Bool × (ℝ × ℝ) ↦ U (25 + R z.2 - 16)) (Q ⊗ₘ P) := fun Q _ ↦ by
    have hm_f : Measurable (fun z : Bool × (ℝ × ℝ) ↦ U (25 + R z.2 - 16)) :=
      measurable_crraUtility_half.comp
        ((measurable_const.add (hR_meas.comp measurable_snd)).sub measurable_const)
    have hm_set : MeasurableSet {z : Bool × (ℝ × ℝ) | 0 ≤ R z.2 ∧ R z.2 ≤ 55} :=
      (measurableSet_le measurable_const (hR_meas.comp measurable_snd)).inter
        (measurableSet_le (hR_meas.comp measurable_snd) measurable_const)
    have hae : ∀ᵐ z ∂(Q ⊗ₘ P), 0 ≤ R z.2 ∧ R z.2 ≤ 55 :=
      Measure.ae_compProd_of_ae_ae hm_set (Filter.Eventually.of_forall fun θ ↦
        (hR_nn θ).and (hR_le55 θ))
    refine (integrable_const (16 : ℝ)).mono' hm_f.aestronglyMeasurable ?_
    filter_upwards [hae] with z ⟨h0, h55⟩
    have hnn : 0 ≤ U (25 + R z.2 - 16) := by dsimp [U]; rw [crraUtility_half_apply]; positivity
    have hle : U (25 + R z.2 - 16) ≤ 16 := hU64 ▸ hU_mono (by norm_num; linarith) (by norm_num)
      (by linarith)
    rw [Real.norm_of_nonneg hnn]; exact hle
  have hint₀ := hint_prod Q₀
  have hint₁ := hint_prod Q₁
  have hcov₀ := hasUncorrelatedRegimeGain_dirac P U 25 16 X R false (1 / 2)
  have hcov₁ := hasUncorrelatedRegimeGain_dirac P U 25 16 X R true (1 / 2)
  have hΔdeny : Δdeny = 4 := by
    rw [show Δdeny = denyUtilityLoss U 25 16 from rfl, denyUtilityLoss_def,
      show (25 : ℝ) - 16 = 9 by norm_num, hU25, hU9]
    norm_num
  have hg_meas : Measurable (fun r : ℝ ↦ U (25 + r - 16)) :=
    measurable_crraUtility_half.comp ((measurable_const.add measurable_id).sub measurable_const)
  have hΔ₀ : Δ₀ = 5 := by
    rw [show Δ₀ = compositeUtilityGain P Q₀ U 25 16 R from rfl, compositeUtilityGain_dirac,
      pointwiseUtilityGain_def]
    dsimp [P, R]
    rw [stochasticGaussianKernel_apply, stochasticRewardLaw_false,
      integral_snd_twoPointEquiprobable 16 27 hg_meas _, show (25 : ℝ) + 16 - 16 = 25 by norm_num,
      show (25 : ℝ) + 27 - 16 = 36 by norm_num, show (25 : ℝ) - 16 = 9 by norm_num, hU25, hU36,
      hU9]
    norm_num
  have hΔ₁ : Δ₁ = 8 := by
    rw [show Δ₁ = compositeUtilityGain P Q₁ U 25 16 R from rfl, compositeUtilityGain_dirac,
      pointwiseUtilityGain_def]
    dsimp [P, R]
    rw [stochasticGaussianKernel_apply, stochasticRewardLaw_true,
      integral_snd_twoPointEquiprobable 27 55 hg_meas _, show (25 : ℝ) + 27 - 16 = 36 by norm_num,
      show (25 : ℝ) + 55 - 16 = 64 by norm_num, show (25 : ℝ) - 16 = 9 by norm_num, hU36, hU64,
      hU9]
    norm_num
  have hβ₀ : β₀ = 1 / 2 := by
    dsimp [β₀, Q₀]
    rw [compositeApprovalProb_dirac, happ_eq false (1 / 2)]
    simpa using gaussianMean_nullApprovalProb_eq (τ := 1 / 2) (by norm_num) (by norm_num)
  have hβ₁_eq : β₁ = cdf (gaussianReal 0 1) 2 := by
    dsimp [β₁, Q₁]
    rw [compositeApprovalProb_dirac, happ_eq true (1 / 2)]
    exact gaussianMean_two_power_half
  have hβ₁_ge : (3 : ℝ) / 4 ≤ β₁ := hβ₁_eq ▸ three_quarters_le_cdf_gaussianReal_two
  have hβ₁_le : β₁ ≤ 1 := hβ₁_eq ▸ cdf_le_one _ _
  have hpow : β₀ < β₁ := by linarith
  have hnondeg_lt : β₀ * Δ₀ < Δdeny := by rw [hβ₀, hΔ₀, hΔdeny]; norm_num
  have hideal_lt : Δdeny < β₁ * Δ₁ := by rw [hΔ₁, hΔdeny]; linarith
  have hjensen_lt : (1 / 2 : ℝ) * (U (25 + 43 / 2 - 16) - U (25 - 16)) < Δdeny := by
    have hsqrt : √(25 + 43 / 2 - 16 : ℝ) < 6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hU_lt : U (25 + 43 / 2 - 16) < 12 := by dsimp [U]; rw [crraUtility_half_apply]; linarith
    rw [show (25 : ℝ) - 16 = 9 by norm_num, hU9, hΔdeny]
    linarith
  refine ⟨stochasticGaussianKernel_nonconst_reward, hSU, hNDC, hStoch, hIndep, hU_conc, hU_mono,
    hcov₀, hcov₁, by linarith, by linarith, hpow, hnondeg_lt, hideal_lt, hjensen_lt, ?_, ?_⟩
  · have hq₀ : (1 / 4 : ℝ) ∈ Icc 0 1 := by norm_num
    have hopt : OptsIn P (mixturePrior (1 / 4) Q₀ Q₁) U 25 16 X R (1 / 2) := by
      rw [optsIn_iff, expectedOptInUtility_mixturePrior_of_uncorrelated hq₀ Q₀ Q₁ hX_meas hR_meas
        hIndep hU_mono (1 / 2) hR_nn hint₀ hint₁ hcov₀ hcov₁, optInLinearFun_def]
      change U 25 ≤ (1 / 4 : ℝ) * (β₀ * Δ₀ - β₁ * Δ₁) + (U (25 - 16) + β₁ * Δ₁)
      rw [hβ₀, hΔ₀, hΔ₁, show (25 : ℝ) - 16 = 9 by norm_num, hU9, hU25]
      linarith
    have hq_le := propPriorElicit_partOne hQ₀ hQ₁ hX_meas hR_meas hStoch hIndep hU_mono (1 / 2)
      hR_nn hU_int hint₀ hint₁ hcov₀ hcov₁ hpow (by linarith) hq₀ hopt
    obtain ⟨hfdr_pos, hfdr_lt⟩ := strict_fdr_separation hQ₀ hQ₁ hX_meas (1 / 2) (by linarith)
      hpow (by linarith) (by linarith) hnondeg_lt hideal_lt hq₀ (by norm_num) (by
        change (1 / 4 : ℝ) * (β₁ * Δ₁ - β₀ * Δ₀) < β₁ * Δ₁ - Δdeny
        rw [hβ₀, hΔ₀, hΔ₁, hΔdeny]
        linarith)
    have hcor := corPosNull hQ₀ hQ₁ hX_meas hR_meas hSU hIndep hU_conc hU_mono
      (by linarith) (by norm_num : (43 / 2 : ℝ) ≤ 41) (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
      (by norm_num : (1 / 2 : ℝ) < 1) hβ₁_le hR_nn hR_int
      (fun θ hθ ↦ by obtain rfl : θ = false := (by simpa [H] using hθ); exact hmean₀.le)
      (fun θ hθ ↦ by obtain rfl : θ = true := (by simpa [H] using hθ); exact hmean₁.le)
      hU_int hint₀ hint₁ (le_of_lt hjensen_lt) hq₀ hopt
    exact ⟨1 / 4, hq₀, by norm_num, hopt, hq_le, hfdr_pos, hfdr_lt, hcor⟩
  · exact thmBound_sharpness hQ₀ hQ₁ hX_meas hR_meas hStoch hIndep hU_mono (1 / 2) hR_nn hU_int
      hint₀ hint₁ hcov₀ hcov₁ hpow (by linarith) (le_of_lt hideal_lt) (le_of_lt hnondeg_lt)

/-! ### Witness 3: Risk-neutral Gaussian mean testing (`main.tex:725-736`) -/

/-- Joint intended-domain non-vacuity witness for risk-neutral (`γ = 0`, `U = id`) Gaussian mean
testing (`θ₁ = 2`, `W₀ = 20`, `C = 10`, `Rconst = 25`, `τ = 1 / 4`, good agent `q₀ = 3 / 10`). -/
theorem nonVacuity_gaussian_linear_joint :
    let H := HypothesisPartition.twoPoint
    let P := gaussianMeanKernel 2
    let Q := mixturePrior (3 / 10) (Measure.dirac false) (Measure.dirac true)
    let X := gaussianMeanPValue
    let R : ℝ → ℝ := fun _ ↦ 25
    let τ : ℝ := 1 / 4
    let C : ℝ := 10
    let Rconst : ℝ := 25
    let boundI :=
      (approvalProb P X false τ * Rconst / C) *
        ((approvalProb P X true τ * Rconst - C) /
          ((approvalProb P X true τ - approvalProb P X false τ) * Rconst))
    let boundII := (τ * Rconst / C) * ((Rconst - C) / ((1 - τ) * Rconst))
    IsSuperUniformNull H P X ∧ HasCondIndepEvidenceReward P X R ∧
    approvalProb P X false τ < approvalProb P X true τ ∧ OptsIn P Q id 20 C X R τ ∧
    0 < bayesFDR H P Q X τ ∧ bayesFDR H P Q X τ < boundI ∧ boundI < boundII ∧
    boundII < τ * (Rconst / C) ∧
    H.priorNullProb Q ≤ (approvalProb P X true τ * Rconst - C) /
      (approvalProb P X true τ * Rconst - approvalProb P X false τ * Rconst) ∧
    (approvalProb P X true τ * Rconst - C) /
      (approvalProb P X true τ * Rconst - approvalProb P X false τ * Rconst) ≤
      (Rconst - C) / (Rconst - τ * Rconst) := by
  intro H P Q X R τ C Rconst boundI boundII
  have hQ₀ : (Measure.dirac false : Measure Bool) H.nullSet = 1 := by simp [H]
  have hQ₁ : (Measure.dirac true : Measure Bool) H.altSet = 1 := by simp [H]
  have hSU : IsSuperUniformNull H P X := by
    simpa [H, P, gaussianMeanKernel_def, X] using gaussianMean_isSuperUniformNull (θ₁ := 2)
  have hIndep : HasCondIndepEvidenceReward P X R := by
    rw [hasCondIndepEvidenceReward_iff]
    exact fun θ ↦ indepFun_const_right (μ := P θ) X 25
  have hβ₀ : approvalProb P X false τ = 1 / 4 := by
    dsimp [P, X, τ]
    rw [approvalProb_def, gaussianMeanKernel_apply]
    simpa using gaussianMean_nullApprovalProb_eq (τ := 1 / 4) (by norm_num) (by norm_num)
  have hβ₁_eq : approvalProb P X true τ =
      1 - cdf (gaussianReal 0 1) (stdNormalUpperQuantile (1 / 4) - 2) := by
    dsimp [P, X, τ]
    rw [approvalProb_def, gaussianMeanKernel_apply]
    exact gaussianMeanTestPower_eq 2 (by norm_num) (by norm_num)
  have hq_le2 : stdNormalUpperQuantile (1 / 4) ≤ 2 := by
    have hstrict := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
    rw [← hstrict.le_iff_le, cdf_gaussianReal_stdNormalUpperQuantile (by norm_num) (by norm_num)]
    linarith [three_quarters_le_cdf_gaussianReal_two]
  have hβ₁_ge : (1 / 2 : ℝ) ≤ approvalProb P X true τ := by
    rw [hβ₁_eq]
    have hmono := (monotone_cdf (gaussianReal 0 1))
      (by linarith : stdNormalUpperQuantile (1 / 4) - 2 ≤ 0)
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hmono
    linarith
  have hβ₁_lt_one : approvalProb P X true τ < 1 := by
    rw [hβ₁_eq]
    linarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero
      (stdNormalUpperQuantile (1 / 4) - 2)]
  have hpow : approvalProb P X false τ < approvalProb P X true τ := by linarith
  have hq₀ : (3 / 10 : ℝ) ∈ Icc 0 1 := by norm_num
  have hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω :=
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by norm_num
  have hint₀ :
      Integrable (fun z : Bool × ℝ ↦ id (20 + R z.2 - C)) (Measure.dirac false ⊗ₘ P) := by
    dsimp [R]; exact integrable_const _
  have hint₁ : Integrable (fun z : Bool × ℝ ↦ id (20 + R z.2 - C)) (Measure.dirac true ⊗ₘ P) := by
    dsimp [R]; exact integrable_const _
  have hcov₀ := hasUncorrelatedRegimeGain_dirac P id 20 C X R false τ
  have hcov₁ := hasUncorrelatedRegimeGain_dirac P id 20 C X R true τ
  have hΔ₀ : compositeUtilityGain P (Measure.dirac false) id 20 C R = 25 := by
    rw [compositeUtilityGain_dirac, pointwiseUtilityGain_def]; simp [R, C, probReal_univ]
  have hΔ₁ : compositeUtilityGain P (Measure.dirac true) id 20 C R = 25 := by
    rw [compositeUtilityGain_dirac, pointwiseUtilityGain_def]; simp [R, C, probReal_univ]
  have hopt : OptsIn P Q id 20 C X R τ := by
    rw [optsIn_iff]
    dsimp [Q]
    rw [expectedOptInUtility_mixturePrior_of_uncorrelated hq₀ (Measure.dirac false)
      (Measure.dirac true) measurable_gaussianMeanPValue measurable_const hIndep monotoneOn_id τ
      hR_nn hint₀ hint₁ hcov₀ hcov₁, optInLinearFun_def, compositeApprovalProb_dirac,
      compositeApprovalProb_dirac, hΔ₀, hΔ₁, hβ₀]
    dsimp [id, C]; linarith
  have hboundI_eq :
      knownBetaBound (compositeApprovalProb P (Measure.dirac false) X τ)
        (compositeApprovalProb P (Measure.dirac true) X τ) 25 25 C = boundI := by
    rw [knownBetaBound_def, compositeApprovalProb_dirac, compositeApprovalProb_dirac]
    dsimp [boundI, C, Rconst]
    have hβdiff : approvalProb P X true τ - approvalProb P X false τ ≠ 0 :=
      ne_of_gt (sub_pos.mpr hpow)
    field_simp [hβdiff]; ring
  obtain ⟨hfdr_pos, hfdr_lt_I⟩ := strict_fdr_separation (Δ₀ := 25) (Δ₁ := 25) (Δdeny := C)
    (q₀ := 3 / 10) hQ₀ hQ₁ measurable_gaussianMeanPValue τ
    (by rw [compositeApprovalProb_dirac, hβ₀]; norm_num)
    (by rw [compositeApprovalProb_dirac, compositeApprovalProb_dirac]; exact hpow)
    (le_refl 25) (by norm_num)
    (by rw [compositeApprovalProb_dirac, hβ₀]; dsimp [C]; norm_num)
    (by rw [compositeApprovalProb_dirac]; dsimp [C]; linarith)
    hq₀ (by norm_num) (by
      rw [compositeApprovalProb_dirac, compositeApprovalProb_dirac, hβ₀]
      dsimp [C]; linarith)
  rw [hboundI_eq] at hfdr_lt_I
  have hI_lt_II : boundI < boundII := by
    dsimp [boundI, boundII, C, Rconst]; rw [hβ₀]
    have hden1 : 0 < (approvalProb P X true (1 / 4) - 1 / 4) * 25 := by linarith
    have hden2 : 0 < (1 - (1 / 4 : ℝ)) * 25 := by norm_num
    rw [show (1 / 4 : ℝ) * 25 / 10 * ((approvalProb P X true (1 / 4) * 25 - 10) /
          ((approvalProb P X true (1 / 4) - 1 / 4) * 25)) =
        (5 / 8) * ((approvalProb P X true (1 / 4) * 25 - 10) /
          ((approvalProb P X true (1 / 4) - 1 / 4) * 25)) by ring,
      show ((1 / 4 : ℝ) * 25 / 10) * ((25 - 10) / ((1 - 1 / 4) * 25)) =
        (5 / 8) * (15 / ((1 - 1 / 4) * 25)) by ring]
    refine mul_lt_mul_of_pos_left ?_ (by norm_num)
    rw [div_lt_div_iff₀ hden1 hden2]; nlinarith [hβ₁_lt_one]
  have hII_lt_chain : boundII < τ * (Rconst / C) := by dsimp [boundII, τ, Rconst, C]; norm_num
  have : IsProbabilityMeasure Q := isProbabilityMeasure_mixturePrior hq₀ _ _
  have hlin_elicit := linearPriorElicitation (Θ := Bool) (Ω := ℝ) (H := H) (P := P)
    (h₀ := by simp [H]) (h₁ := by simp [H]) measurable_gaussianMeanPValue measurable_const
    hSU hIndep (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) < 25)
    (fun _ ↦ Filter.EventuallyEq.rfl) (by norm_num : (1 / 4 : ℝ) ∈ Icc 0 1)
    (by norm_num : (1 / 4 : ℝ) < 1) hpow (by norm_num : (1 / 4 : ℝ) * 25 ≤ 10) Q hopt
  exact ⟨hSU, hIndep, hpow, hopt, hfdr_pos, hfdr_lt_I, hI_lt_II, hII_lt_chain,
    hlin_elicit.1, hlin_elicit.2⟩

end Papers.arxiv_2412_16452
