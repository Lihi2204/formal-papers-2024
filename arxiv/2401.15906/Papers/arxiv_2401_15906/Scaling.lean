module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   Prajjwal Gupta, Aditya Vikram Singh, Novoneel Chakraborty, Abhay Sharma, "Mean Estimation
   with User-Level Privacy for Spatio-Temporal IoT Datasets", arXiv:2401.15906 (v7),
   https://arxiv.org/abs/2401.15906. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15906.LevyQuantile
public import Papers.arxiv_2401_15906.Minimax

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FinCases

/-!
# Scaling Analysis for User-Level Private Mean Estimation

Formalization of Section IV (`results.tex`, lines 1–282) of *Mean
Estimation with User-Level Privacy for Spatio-Temporal IoT Datasets* (`arXiv:2401.15906v7`).

## Main declarations

- **Setup, MAE & censored Gaussian (`results.tex:26-30, 90-98`)**: `userSampleMean`,
  `userMeanDatabase`, `sampleAverage_userMeanDatabase`, `maeMetric`,
  `expectedMAE_laplaceMechanism`, `expectedMAE_baselineMechanism`,
  `expected_maeMetric_iid_laplace`, `sampleVariance`, `truncGaussianLaw`,
  `truncGaussianLaw_singleton_zero_eq`, `truncGaussianLaw_singleton_U_eq`,
  `truncGaussianLaw_singleton_zero_lt_one_half`.
- **Sample scaling (`results.tex:100, 111-134`, Lemma IV.1 & Prop. IV.1)**: `sampleScaledCounts`,
  `wrapAroundArrayCount_sampleScaledCounts`, `bestFitCount_sampleScaledCounts`,
  `medianUserSamples_sampleScaledCounts_of_odd`, `isUbOptimLevy_mem_range`,
  `isUbOptimLevy_sampleScaledCounts_iff`, `ubOptimLevyCanon_sampleScaledCounts`,
  `levyHeuristicSens`, `prop_sampleScaling_sensitivities`,
  `exists_levyHeuristicSens_sampleScaled_ne`.
- **User scaling (`results.tex:101, 215-276`, Lemma IV.2 & Prop. IV.2)**: `userScaledCounts`,
  `isUbOptimLevy_userScaledCounts_iff`, `mul_wrapAroundArrayCount_le_bestFitCount_userScaled`,
  `wrapAroundArrayCount_userScaled_eq_of_dvd`, `not_wrapAroundArrayCount_userScaled_eq`,
  `not_bestFitCount_userScaled_le`, `not_bestFitCount_userScaled_ge`, `laplaceStdDev`,
  `std_arrayAvgBest_lt_std_levy_userScaled`, `std_arrayAvgBest_lt_std_levy_actual_userScaled`,
  `userScaledArrayMeasure`, `arrayMeanRV`, `prop_userScaling_arrayAvg_dominates`,
  `prop_userScaling_arrayAvg_dominates_actual`, `not_not_Icc_subset_implies_width_ge`.

## Source notes (`results.tex`)

- `results.tex:100`: writes `10 * m_\ell` alongside `\widehat{m}^\star = \lambda m^\star`.
- `results.tex:115, 117` (Lemma IV.1): floored median needs odd `L` (`![1, 2]` at `λ = 2`).
- `results.tex:129` (Prop. IV.1): `\Delta^{(s)}_{f_{Levy}} = \Delta_{f_{Levy}}/\sqrt{\lambda}` needs
  `3τ ≤ U` (`exists_levyHeuristicSens_sampleScaled_ne`).
- `results.tex:219` (Lemma IV.2): `\widehat{K} = \lambda K` needs `mUB ∣ ∑ min` (`![10, 1]`);
  `\widehat{\overline{K}} = \lambda \overline{K}` fails both ways (`![2, 2, 3]`, `![10, 1]`).
- `results.tex:251`: writes `(1 - Q(μ/σ))^{w(\widehat{A}_{i^\star})}` instead of
  `Q(μ/σ)^{w(\widehat{A}_{i^\star})}`.
- `results.tex:238-271`: defines `B` as `[a', b'] ⊆ [δ, U - δ]` rather than `δ < a' ∨ b' < U - δ`.
-/

@[expose] public section

namespace Papers.arxiv_2401_15906

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

section PrivateUnfoldingHelpers

private lemma maxUserSamples_eq {L : ℕ} (m : Fin L → ℕ) : maxUserSamples m = if hL : 0 < L then
    (Finset.univ : Finset (Fin L)).sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ m else 0 := rfl

private lemma minUserSamples_eq {L : ℕ} (m : Fin L → ℕ) : minUserSamples m = if hL : 0 < L then
    (Finset.univ : Finset (Fin L)).inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ m else 0 := rfl

private lemma gammaSumReal_eq {L : ℕ} (m : Fin L → ℕ) (x : ℝ) :
    gammaSumReal m x = ∑ ℓ : Fin L, min (m ℓ : ℝ) x := rfl

private lemma medianUserSamples_eq {L : ℕ} [NeZero L] (m : Fin L → ℕ) :
    medianUserSamples m = Nat.floor (centralSampleMedian fun ℓ : Fin L ↦ (m ℓ : ℝ)) := rfl

private lemma bestFitCandidates_eq {L : ℕ} (mUB r : ℕ) (bins : Fin L → BinArray L) :
    bestFitCandidates mUB r bins = Finset.univ.filter fun i ↦ r ≤ mUB - (bins i).length := rfl

private lemma bestFitChooseIdx_eq {L : ℕ} (mUB r : ℕ) (bins : Fin L → BinArray L)
    (hc : (bestFitCandidates mUB r bins).Nonempty) :
    bestFitChooseIdx mUB r bins hc = let cands := bestFitCandidates mUB r bins
      (cands.filter fun i ↦ (bins i).length = cands.sup' hc fun i ↦ (bins i).length).min'
        (let ⟨i, hi, hm⟩ := Finset.exists_mem_eq_sup' hc fun i ↦ (bins i).length
         ⟨i, Finset.mem_filter.mpr ⟨hi, hm.symm⟩⟩) := rfl

private lemma finRange_take_succ (L : ℕ) {t : ℕ} (ht : t < L) :
    (List.finRange L).take (t + 1) = (List.finRange L).take t ++ [⟨t, ht⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp [ht])]; simp

private lemma bestFitBinsPrefix_zero_eq {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ) :
    bestFitBinsPrefix D mUB 0 = fun _ ↦ [] := rfl

private lemma bestFitBinsPrefix_succ_eq_local {L : ℕ} {m : Fin L → ℕ}
    (D : UserDatabase m) (mUB : ℕ) {t : ℕ} (ht_lt : t < L) :
    bestFitBinsPrefix D mUB (t + 1) = bestFitStep mUB (bestFitBinsPrefix D mUB t)
      (clippedUserEntries D mUB (sortedUserPerm m ⟨t, ht_lt⟩)) := by
  change (((List.finRange L).take (t + 1)).map _).foldl _ _ = _
  rw [finRange_take_succ L ht_lt, List.map_append, List.foldl_append]; rfl

private lemma bestFitNonEmptyFinset_eq_filter {L : ℕ} {m : Fin L → ℕ}
    (D : UserDatabase m) (mUB : ℕ) : bestFitNonEmptyFinset D mUB =
      Finset.univ.filter fun i ↦ 0 < (bestFitFinalBins D mUB i).length := rfl

end PrivateUnfoldingHelpers

section SetupAndTruncatedGaussian

/-- Per-user sample mean `\mu_\ell = m_\ell^{-1} \sum_{j=1}^{m_\ell} S_j^{(\ell)}`
(`results.tex:26`). -/
noncomputable def userSampleMean {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (ℓ : Fin L) : ℝ :=
  (∑ j : Fin (m ℓ), D ℓ j) / (m ℓ : ℝ)

lemma userSampleMean_def {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (ℓ : Fin L) :
    userSampleMean D ℓ = (∑ j : Fin (m ℓ), D ℓ j) / (m ℓ : ℝ) := rfl

lemma userSampleMean_mem_Icc {L : ℕ} {m : Fin L → ℕ} {U : ℝ} {D : UserDatabase m}
    (hD : InBoundedRange U D) {ℓ : Fin L} (hm : 0 < m ℓ) : userSampleMean D ℓ ∈ Set.Icc 0 U := by
  have hp : (0 : ℝ) < m ℓ := Nat.cast_pos.mpr hm
  have hb := (inBoundedRange_iff U D).mp hD ℓ; rw [Set.mem_Icc, userSampleMean_def]
  exact ⟨div_nonneg (Finset.sum_nonneg fun j _ ↦ (hb j).1) hp.le,
    (div_le_iff₀ hp).mpr ((Finset.sum_le_sum fun j _ ↦ (hb j).2).trans_eq (by simp [mul_comm]))⟩

/-- Preprocessed user-mean database replacing every user's samples by `userSampleMean D ℓ`
(`results.tex:26`). -/
noncomputable def userMeanDatabase {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) :
    UserDatabase m := fun ℓ _ ↦ userSampleMean D ℓ

lemma userMeanDatabase_def {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (ℓ : Fin L)
    (j : Fin (m ℓ)) : userMeanDatabase D ℓ j = userSampleMean D ℓ := rfl

lemma userMeanDatabase_mem_bounded {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ}
    {D : UserDatabase m} (hD : InBoundedRange U D) : InBoundedRange U (userMeanDatabase D) :=
  (inBoundedRange_iff U _).mpr fun ℓ _ ↦ userSampleMean_mem_Icc hD (hm ℓ)

/-- User-mean substitution preserves the overall sample average `f(D)` (`results.tex:26`). -/
theorem sampleAverage_userMeanDatabase {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (D : UserDatabase m) : sampleAverage (userMeanDatabase D) = sampleAverage D := by
  rw [sampleAverage_def, sampleAverage_def]; congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp only [userMeanDatabase_def, userSampleMean_def, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hm ℓ).ne')

lemma userLevelNeighbors_userMeanDatabase_adjacent {L : ℕ} {m : Fin L → ℕ}
    {D₁ D₂ : UserDatabase m} (hnbr : UserLevelNeighbors D₁ D₂) :
    UserLevelAdjacent (userMeanDatabase D₁) (userMeanDatabase D₂) := by
  rcases (userLevelNeighbors_iff D₁ D₂).mp hnbr with ⟨ℓ₀, _, heq⟩
  exact ⟨ℓ₀, fun ℓ hℓ ↦ funext fun _ ↦ by simp [userMeanDatabase_def, userSampleMean_def, heq ℓ hℓ]⟩

/-- Mean absolute error `E_\text{MAE}` across `N` Monte Carlo evaluations (`results.tex:30`). -/
noncomputable def maeMetric {N : ℕ} (samples : Fin N → ℝ) (truth : ℝ) : ℝ :=
  (∑ i : Fin N, |samples i - truth|) / (N : ℝ)

lemma maeMetric_def {N : ℕ} (samples : Fin N → ℝ) (truth : ℝ) :
    maeMetric samples truth = (∑ i : Fin N, |samples i - truth|) / (N : ℝ) := rfl

/-- Expected MAE of `laplaceMechanism g Δ ε` equals `Δ / ε` (`results.tex:30`). -/
theorem expectedMAE_laplaceMechanism {L : ℕ} {m : Fin L → ℕ} (g : UserDatabase m → ℝ)
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (D : UserDatabase m) :
    ∫ y, |y - g D| ∂laplaceMechanism g Δ ε D = Δ / ε := by
  rw [laplaceMechanism_def]; exact integral_abs_sub_laplaceMeasure (div_pos hΔ hε)

/-- Expected MAE of `baselineMechanism U ε` equals `Δ_f / ε` (`results.tex:30`). -/
theorem expectedMAE_baselineMechanism {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) (D : UserDatabase m) :
    ∫ y, |y - sampleAverage D| ∂baselineMechanism U ε D =
      userLevelSensitivity U (sampleAverage (m := m)) / ε := by
  have hΔ : 0 < userLevelSensitivity U (sampleAverage (m := m)) := by
    rw [userLevelSensitivity_sampleAverage hL hm hU]; exact div_pos (mul_pos hU
      (Nat.cast_pos.mpr (maxUserSamples_pos hL hm))) (Nat.cast_pos.mpr (totalSamples_pos hL hm))
  rw [baselineMechanism_def]; exact expectedMAE_laplaceMechanism (sampleAverage (m := m)) hΔ hε D

/-- Expected empirical MAE over `N` i.i.d. draws from `Lap(g D, Δ / ε)` equals `Δ / ε`
(`results.tex:30`). -/
theorem expected_maeMetric_iid_laplace {N L : ℕ} (hN : 0 < N) {m : Fin L → ℕ}
    (g : UserDatabase m → ℝ) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (D : UserDatabase m) :
    ∫ x : Fin N → ℝ, maeMetric x (g D)
        ∂Measure.pi (fun _ : Fin N ↦ TauCeti.Probability.laplaceMeasure (g D) (Δ / ε)) =
      Δ / ε := by
  let μ := TauCeti.Probability.laplaceMeasure (g D) (Δ / ε); have hb : 0 < Δ / ε := div_pos hΔ hε
  let P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ μ
  have _ := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (g D)
  have hint (i : Fin N) : Integrable (fun x : Fin N → ℝ ↦ |x i - g D|) P := by
    have h0 : Integrable (fun y : ℝ ↦ |y - g D|) μ := by
      simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := Δ / ε) (g D) 1
    simpa [Function.comp_def] using
      (measurePreserving_eval (fun _ ↦ μ) i).integrable_comp_of_integrable h0
  have heval (i : Fin N) : ∫ x : Fin N → ℝ, |x i - g D| ∂P = Δ / ε := by
    rw [← integral_map (μ := P) (φ := Function.eval i) (f := fun y : ℝ ↦ |y - g D|)
      (measurable_pi_apply i).aemeasurable (continuous_abs.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable,
      (measurePreserving_eval (fun _ ↦ μ) i).map_eq]
    exact integral_abs_sub_laplaceMeasure hb
  change ∫ x : Fin N → ℝ, maeMetric x (g D) ∂P = Δ / ε
  simp_rw [maeMetric_def, integral_div]; rw [integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hN.ne')

/-- True sample variance `\sigma^2(D)` across all records (`results.tex:92`). -/
noncomputable def sampleVariance {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) : ℝ :=
  (∑ ℓ : Fin L, ∑ j : Fin (m ℓ), (D ℓ j - sampleAverage D) ^ 2) / (totalSamples m : ℝ)

lemma sampleVariance_def {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) : sampleVariance D =
    (∑ ℓ : Fin L, ∑ j : Fin (m ℓ), (D ℓ j - sampleAverage D) ^ 2) / (totalSamples m : ℝ) := rfl

lemma sampleVariance_nonneg {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) : 0 ≤ sampleVariance D :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_nonneg _)

/-- Censored/projected Gaussian distribution `\Pi_{[0, U]}(X)` for `X ~ N(μ, v)`
(`results.tex:90-97`). -/
noncomputable def truncGaussianLaw (μ : ℝ) (v : ℝ≥0) (U : ℝ) : Measure ℝ :=
  (gaussianReal μ v).map (intervalProj 0 U)

lemma truncGaussianLaw_def (μ : ℝ) (v : ℝ≥0) (U : ℝ) :
    truncGaussianLaw μ v U = (gaussianReal μ v).map (intervalProj 0 U) := rfl

private lemma measurable_intervalProj_const (a b : ℝ) : Measurable (intervalProj a b) :=
  measurable_intervalProj.comp ((measurable_const (a := (a, b))).prodMk measurable_id)

lemma isProbabilityMeasure_truncGaussianLaw (μ : ℝ) (v : ℝ≥0) (U : ℝ) :
    IsProbabilityMeasure (truncGaussianLaw μ v U) := by rw [truncGaussianLaw_def]; infer_instance

lemma truncGaussianLaw_ae_mem_Icc (μ : ℝ) (v : ℝ≥0) {U : ℝ} (hU : 0 ≤ U) :
    ∀ᵐ x ∂truncGaussianLaw μ v U, x ∈ Set.Icc 0 U :=
  (ae_map_iff (measurable_intervalProj_const 0 U).aemeasurable measurableSet_Icc).mpr
    (ae_of_all _ fun x ↦ intervalProj_mem_Icc hU x)

private lemma intervalProj_eq_zero_iff {U : ℝ} (hU : 0 < U) (x : ℝ) :
    intervalProj 0 U x = 0 ↔ x ≤ 0 := by
  rw [intervalProj_def]; rcases le_or_gt x 0 with hx | hx
  · simp [hx, hU.le]
  · simp only [max_eq_right hx.le]; refine ⟨fun h ↦ ?_, fun _ ↦ by linarith⟩
    rcases min_eq_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private lemma intervalProj_eq_U_iff {U : ℝ} (hU : 0 < U) (x : ℝ) :
    intervalProj 0 U x = U ↔ U ≤ x := by
  rw [intervalProj_def]; rcases le_or_gt U x with hx | hx
  · simp [hx, hU.le.trans hx]
  · refine ⟨fun h ↦ ?_, fun _ ↦ by linarith⟩
    rcases le_max_iff.mp (h ▸ min_le_right U (max 0 x)) with _ | _ <;> linarith

/-- Exact zero-atom mass `\Pr[\widehat{S} = 0] = Q(\mu / \sigma)` (`results.tex:96`). -/
theorem truncGaussianLaw_singleton_zero_eq (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {U : ℝ} (hU : 0 < U) :
    (truncGaussianLaw μ v U).real {0} = gaussianCCDF (μ / √(v : ℝ)) := by
  have hpre : intervalProj 0 U ⁻¹' {0} = Set.Iic 0 := by ext x; simp [intervalProj_eq_zero_iff hU]
  rw [truncGaussianLaw_def, map_measureReal_apply (measurable_intervalProj_const 0 U)
      (measurableSet_singleton 0), hpre, ← cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv 0, zero_sub, neg_div,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg, gaussianCCDF_def]

/-- Exact `U`-atom mass `\Pr[\widehat{S} = U] = Q((U - \mu) / \sigma)` (`results.tex:96`). -/
theorem truncGaussianLaw_singleton_U_eq (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {U : ℝ} (hU : 0 < U) :
    (truncGaussianLaw μ v U).real {U} = gaussianCCDF ((U - μ) / √(v : ℝ)) := by
  have hpre : intervalProj 0 U ⁻¹' {U} = Set.Ici U := by ext x; simp [intervalProj_eq_U_iff hU]
  have hdiff : Set.Ici U \ {U} = Set.Ioi U := by ext y; simp [lt_iff_le_and_ne]
  have hnull : (gaussianReal μ v) {U} = 0 := gaussianReal_absolutelyContinuous μ hv (by simp)
  have hmeas : (gaussianReal μ v).real (Set.Ici U) = (gaussianReal μ v).real (Set.Ioi U) := by
    rw [← hdiff, measureReal_sdiff (by simp) (measurableSet_singleton U)]
    simp [measureReal_def, hnull]
  rw [truncGaussianLaw_def, map_measureReal_apply (measurable_intervalProj_const 0 U)
      (measurableSet_singleton U), hpre, hmeas, measureReal_Ioi_gaussianReal_eq_gaussianCCDF μ hv U]

lemma truncGaussianLaw_singleton_zero_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {U : ℝ} (hU : 0 < U) :
    0 < (truncGaussianLaw μ v U).real {0} :=
  (truncGaussianLaw_singleton_zero_eq μ hv hU).symm ▸ gaussianCCDF_pos _

lemma truncGaussianLaw_singleton_zero_lt_one (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {U : ℝ} (hU : 0 < U) :
    (truncGaussianLaw μ v U).real {0} < 1 :=
  (truncGaussianLaw_singleton_zero_eq μ hv hU).symm ▸ gaussianCCDF_lt_one _

lemma truncGaussianLaw_singleton_U_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {U : ℝ} (hU : 0 < U) :
    0 < (truncGaussianLaw μ v U).real {U} :=
  (truncGaussianLaw_singleton_U_eq μ hv hU).symm ▸ gaussianCCDF_pos _

lemma truncGaussianLaw_singleton_U_lt_one (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {U : ℝ} (hU : 0 < U) :
    (truncGaussianLaw μ v U).real {U} < 1 :=
  (truncGaussianLaw_singleton_U_eq μ hv hU).symm ▸ gaussianCCDF_lt_one _

/-- Source-note witness for `results.tex:251` vs `results.tex:96`: whenever `0 < μ`, `0 < U`, and
`v ≠ 0`, `(truncGaussianLaw μ v U).real {0} < 1 / 2 ≠ 1 - Q(μ / √v)`. -/
theorem truncGaussianLaw_singleton_zero_lt_one_half {μ : ℝ} (hμ : 0 < μ) {v : ℝ≥0} (hv : v ≠ 0)
    {U : ℝ} (hU : 0 < U) :
    (truncGaussianLaw μ v U).real {0} < 1 / 2 ∧
      (truncGaussianLaw μ v U).real {0} ≠ 1 - gaussianCCDF (μ / √(v : ℝ)) := by
  have hvpos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hq : gaussianCCDF (μ / √(v : ℝ)) < 1 / 2 := by
    rw [gaussianCCDF_def]
    linarith [show 1 / 2 < cdf (gaussianReal 0 1) (μ / √(v : ℝ)) by
      simpa [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] using
        TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (div_pos hμ hvpos)]
  rw [truncGaussianLaw_singleton_zero_eq μ hv hU]; exact ⟨hq, by linarith⟩

end SetupAndTruncatedGaussian

section SampleScaling

/-- Sample-scaled user record counts `\widehat{m}_\ell = \lambda \cdot m_\ell`
(`results.tex:100`). -/
def sampleScaledCounts {L : ℕ} (lam : ℕ) (m : Fin L → ℕ) : Fin L → ℕ := fun ℓ ↦ lam * m ℓ

lemma sampleScaledCounts_def {L : ℕ} (lam : ℕ) (m : Fin L → ℕ) (ℓ : Fin L) :
    sampleScaledCounts lam m ℓ = lam * m ℓ := rfl

lemma totalSamples_sampleScaledCounts {L : ℕ} (lam : ℕ) (m : Fin L → ℕ) :
    totalSamples (sampleScaledCounts lam m) = lam * totalSamples m := by
  rw [totalSamples_def, totalSamples_def, Finset.mul_sum]; rfl

lemma maxUserSamples_sampleScaledCounts {L : ℕ} (lam : ℕ) (m : Fin L → ℕ) :
    maxUserSamples (sampleScaledCounts lam m) = lam * maxUserSamples m := by
  conv_lhs => rw [maxUserSamples_eq]
  split_ifs with hL
  · obtain ⟨ℓ, hℓ⟩ := exists_eq_maxUserSamples hL m
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ Nat.mul_le_mul_left lam (le_maxUserSamples m i))
      ((show lam * maxUserSamples m = sampleScaledCounts lam m ℓ by rw [← hℓ]; rfl).le.trans
        (Finset.le_sup' _ (Finset.mem_univ ℓ)))
  · simp [maxUserSamples_eq, hL]

lemma minUserSamples_sampleScaledCounts {L : ℕ} (lam : ℕ) (m : Fin L → ℕ) :
    minUserSamples (sampleScaledCounts lam m) = lam * minUserSamples m := by
  conv_lhs => rw [minUserSamples_eq]
  split_ifs with hL
  · obtain ⟨ℓ, hℓ⟩ := exists_eq_minUserSamples hL m
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ ℓ)).trans_eq (by rw [← hℓ]; rfl))
      (Finset.le_inf' _ _ fun i _ ↦ Nat.mul_le_mul_left lam (minUserSamples_le m i))
  · simp [minUserSamples_eq, hL]

lemma clippedSampleSum_sampleScaledCounts {L : ℕ} (lam : ℕ) (m : Fin L → ℕ) (mUB : ℕ) :
    clippedSampleSum (sampleScaledCounts lam m) (lam * mUB) = lam * clippedSampleSum m mUB := by
  rw [clippedSampleSum_def, clippedSampleSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [sampleScaledCounts_def, Nat.mul_min_mul_left]

lemma wrapAroundArrayCount_sampleScaledCounts {L : ℕ} {lam : ℕ} (hlam : 0 < lam)
    (m : Fin L → ℕ) (mUB : ℕ) :
    wrapAroundArrayCount (sampleScaledCounts lam m) (lam * mUB) = wrapAroundArrayCount m mUB := by
  rw [wrapAroundArrayCount_def, wrapAroundArrayCount_def, clippedSampleSum_sampleScaledCounts,
    Nat.mul_div_mul_left _ _ hlam]

private lemma card_filter_perm_local {α : Type*} [Fintype α] (e : Equiv.Perm α)
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (hpq : ∀ a, q a ↔ p (e a)) :
    (Finset.univ.filter q).card = (Finset.univ.filter p).card :=
  Finset.card_bij (fun a _ ↦ e a) (fun _ ha ↦ by simpa [hpq] using ha)
    (fun _ _ _ _ h ↦ e.injective h) (fun b hb ↦ ⟨e.symm b, by simpa [hpq] using hb, by simp⟩)

private lemma card_filter_lt_of_le_local {L : ℕ} (k : ℕ) (hk : k ≤ L) :
    (Finset.univ.filter fun i : Fin L ↦ (i : ℕ) < k).card = k :=
  (Finset.card_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) fun j _ ↦
      ⟨⟨j.1, j.2.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩).trans
    (Fintype.card_fin k)

private lemma antitone_perm_le_local {L : ℕ} {f g : Fin L → ℕ} (hf : Antitone f) (hg : Antitone g)
    (hc : ∀ c, (Finset.univ.filter fun j ↦ c ≤ f j).card =
      (Finset.univ.filter fun j ↦ c ≤ g j).card) (i : Fin L) : f i ≤ g i := by
  by_contra hgt; push Not at hgt
  have h1 := (card_filter_lt_of_le_local (i.1 + 1) i.isLt).symm.trans_le (Finset.card_le_card
    (t := Finset.univ.filter fun j : Fin L ↦ f i ≤ f j) fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hf (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2))⟩)
  have h2 := (Finset.card_le_card (s := Finset.univ.filter fun j : Fin L ↦ f i ≤ g j)
    (t := Finset.univ.filter fun j : Fin L ↦ (j : ℕ) < i.1) fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by_contra fun hji ↦ by
        have := hg (Fin.le_def.mpr (not_lt.mp hji)); have := (Finset.mem_filter.mp hj).2; omega⟩
    ).trans_eq (card_filter_lt_of_le_local i.1 i.isLt.le)
  rw [hc (f i)] at h1; omega

private lemma sortedUserCount_sampleScaled {L : ℕ} (lam : ℕ) (m : Fin L → ℕ) (i : Fin L) :
    sampleScaledCounts lam m (sortedUserPerm (sampleScaledCounts lam m) i) =
      lam * m (sortedUserPerm m i) := by
  classical
  let f := fun j ↦ sampleScaledCounts lam m (sortedUserPerm (sampleScaledCounts lam m) j)
  let g := fun j ↦ lam * m (sortedUserPerm m j)
  have hc (c : ℕ) : (Finset.univ.filter fun j ↦ c ≤ f j).card =
      (Finset.univ.filter fun j ↦ c ≤ g j).card := by
    rw [card_filter_perm_local (sortedUserPerm _) (fun ℓ ↦ c ≤ sampleScaledCounts lam m ℓ) _
      fun _ ↦ Iff.rfl, card_filter_perm_local (sortedUserPerm m) (fun ℓ ↦ c ≤ lam * m ℓ) _
      fun _ ↦ Iff.rfl]; rfl
  have hg : Antitone g := fun _ _ hab ↦ Nat.mul_le_mul_left lam (sortedUserPerm_antitone m hab)
  exact le_antisymm (antitone_perm_le_local (sortedUserPerm_antitone _) hg hc i)
    (antitone_perm_le_local hg (sortedUserPerm_antitone _) (fun c ↦ (hc c).symm) i)

private lemma bestFitChooseIdx_spec {L : ℕ} (mUB r : ℕ) (bins : Fin L → BinArray L)
    (hc : (bestFitCandidates mUB r bins).Nonempty) :
    let j := bestFitChooseIdx mUB r bins hc
    j ∈ bestFitCandidates mUB r bins ∧
      ∀ i ∈ bestFitCandidates mUB r bins, (bins i).length ≤ (bins j).length ∧
        ((bins i).length = (bins j).length → j ≤ i) := by
  rw [bestFitChooseIdx_eq]; dsimp only
  set cands := bestFitCandidates mUB r bins
  set bestCands := cands.filter fun i ↦ (bins i).length = cands.sup' hc fun i ↦ (bins i).length
  have hbc : bestCands.Nonempty :=
    let ⟨i, hi, hm⟩ := Finset.exists_mem_eq_sup' hc fun i ↦ (bins i).length
    ⟨i, Finset.mem_filter.mpr ⟨hi, hm.symm⟩⟩
  obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp (Finset.min'_mem bestCands hbc)
  refine ⟨hj1, fun i hi ↦ ⟨hj2.symm ▸ Finset.le_sup' (fun k ↦ (bins k).length) hi, fun heq ↦
    Finset.min'_le bestCands i (Finset.mem_filter.mpr ⟨hi, heq.trans hj2⟩)⟩⟩

private lemma eq_bestFitChooseIdx {L : ℕ} (mUB r : ℕ) (bins : Fin L → BinArray L)
    (hc : (bestFitCandidates mUB r bins).Nonempty) {j : Fin L}
    (hj1 : j ∈ bestFitCandidates mUB r bins)
    (hj2 : ∀ i ∈ bestFitCandidates mUB r bins, (bins i).length ≤ (bins j).length ∧
      ((bins i).length = (bins j).length → j ≤ i)) :
    j = bestFitChooseIdx mUB r bins hc := by
  obtain ⟨hk1, hk2⟩ := bestFitChooseIdx_spec mUB r bins hc
  set k := bestFitChooseIdx mUB r bins hc; have hlen := le_antisymm (hk2 j hj1).1 (hj2 k hk1).1
  exact le_antisymm ((hj2 k hk1).2 hlen.symm) ((hk2 j hj1).2 hlen)

private lemma bestFitStep_scale_length {L : ℕ} {lam : ℕ} (hlam : 0 < lam) (mUB : ℕ)
    (b₀ b₁ : Fin L → BinArray L) (xs₀ xs₁ : BinArray L)
    (hb : ∀ i, (b₁ i).length = lam * (b₀ i).length) (hxs : xs₁.length = lam * xs₀.length) :
    ∀ i, (bestFitStep (lam * mUB) b₁ xs₁ i).length = lam * (bestFitStep mUB b₀ xs₀ i).length := by
  have hcands : bestFitCandidates (lam * mUB) xs₁.length b₁ =
      bestFitCandidates mUB xs₀.length b₀ := by
    ext i; simp only [bestFitCandidates_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      hb i, hxs, ← Nat.mul_sub]
    exact ⟨fun h ↦ Nat.le_of_mul_le_mul_left h hlam, Nat.mul_le_mul_left lam⟩
  by_cases hc₀ : (bestFitCandidates mUB xs₀.length b₀).Nonempty
  · have hc₁ : (bestFitCandidates (lam * mUB) xs₁.length b₁).Nonempty := hcands ▸ hc₀
    obtain ⟨hj1, hj2⟩ := bestFitChooseIdx_spec mUB xs₀.length b₀ hc₀
    have hidx : bestFitChooseIdx (lam * mUB) xs₁.length b₁ hc₁ =
        bestFitChooseIdx mUB xs₀.length b₀ hc₀ := (eq_bestFitChooseIdx (lam * mUB) xs₁.length b₁
      hc₁ (hcands ▸ hj1) fun i hi ↦ by
        obtain ⟨hle, htie⟩ := hj2 i (hcands ▸ hi); rw [hb i, hb _]
        exact ⟨Nat.mul_le_mul_left lam hle, fun h ↦ htie (mul_left_cancel₀ hlam.ne' h)⟩).symm
    intro i; rw [bestFitStep_eq_of_nonempty _ _ _ hc₁ i, bestFitStep_eq_of_nonempty _ _ _ hc₀ i,
      hidx]; split_ifs
    · rw [List.length_append, List.length_append, hb _, hxs, Nat.mul_add]
    · exact hb i
  · intro i; rw [bestFitStep_eq_of_empty _ _ _ (hcands ▸ hc₀),
      bestFitStep_eq_of_empty _ _ _ hc₀, hb i]

/-- Under sample scaling (`lam > 0`) with scaled threshold `lam * mUB`, `BestFit` produces the
exact same number of arrays: `\widehat{\overline{K}} = \overline{K}` (`results.tex:115`). -/
theorem bestFitCount_sampleScaledCounts {L : ℕ} {lam : ℕ} (hlam : 0 < lam)
    (m : Fin L → ℕ) (mUB : ℕ) :
    bestFitCount (sampleScaledCounts lam m) (lam * mUB) = bestFitCount m mUB := by
  let D₀ : UserDatabase m := fun _ _ ↦ 0
  let D₁ : UserDatabase (sampleScaledCounts lam m) := fun _ _ ↦ 0
  have hpref : ∀ t ≤ L, ∀ i : Fin L, (bestFitBinsPrefix D₁ (lam * mUB) t i).length =
      lam * (bestFitBinsPrefix D₀ mUB t i).length := by
    intro t ht; induction t with
    | zero => intro i; simp
    | succ t ih =>
      have ht_lt : t < L := by omega
      rw [bestFitBinsPrefix_succ_eq_local D₁ _ ht_lt, bestFitBinsPrefix_succ_eq_local D₀ _ ht_lt]
      refine bestFitStep_scale_length hlam mUB _ _ _ _ (ih ht_lt.le) ?_
      rw [length_clippedUserEntries, length_clippedUserEntries,
        sortedUserCount_sampleScaled lam m ⟨t, ht_lt⟩, Nat.mul_min_mul_left]
  rw [bestFitCount_def, bestFitCount_def, bestFitArrayCount_def, bestFitArrayCount_def,
    bestFitNonEmptyFinset_eq_filter, bestFitNonEmptyFinset_eq_filter]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change 0 < (bestFitFinalBins D₁ (lam * mUB) i).length ↔ 0 < (bestFitFinalBins D₀ mUB i).length
  rw [bestFitFinalBins_eq_prefix, bestFitFinalBins_eq_prefix, hpref L le_rfl i]
  exact ⟨fun h ↦ Nat.pos_of_mul_pos_left h, fun h ↦ Nat.mul_pos hlam h⟩

theorem centralSampleMedian_sampleScaledCounts {L : ℕ} [NeZero L] (lam : ℕ) (m : Fin L → ℕ) :
    centralSampleMedian (fun ℓ : Fin L ↦ (sampleScaledCounts lam m ℓ : ℝ)) =
      (lam : ℝ) * centralSampleMedian (fun ℓ : Fin L ↦ (m ℓ : ℝ)) := by
  simpa [sampleScaledCounts_def, Nat.cast_mul] using
    centralSampleMedian_smul (Nat.cast_nonneg lam) (fun ℓ : Fin L ↦ (m ℓ : ℝ))

/-- For odd `L`, the floored median user count `medianUserSamples` scales linearly under
`sampleScaledCounts` (`results.tex:115, 117`). -/
theorem medianUserSamples_sampleScaledCounts_of_odd {L : ℕ} [NeZero L] (hodd : Odd L)
    (lam : ℕ) (m : Fin L → ℕ) :
    medianUserSamples (sampleScaledCounts lam m) = lam * medianUserSamples m := by
  rcases hodd with ⟨k, rfl⟩
  have ⟨ℓ₀, hℓ₀⟩ : ∃ ℓ₀ : Fin (2 * k + 1),
      centralSampleMedian (fun ℓ : Fin (2 * k + 1) ↦ (m ℓ : ℝ)) = (m ℓ₀ : ℝ) := by
    rw [centralSampleMedian_two_mul_add_one, TauCeti.orderStatistic_def]; exact ⟨_, rfl⟩
  rw [medianUserSamples_eq, medianUserSamples_eq, centralSampleMedian_sampleScaledCounts, hℓ₀,
    ← Nat.cast_mul, Nat.floor_natCast, Nat.floor_natCast]

/-- For even `L = 2`, flooring the midpoint median breaks scaling (`![1, 2]` at `lam = 2`). -/
theorem exists_medianUserSamples_sampleScaledCounts_ne :
    let m : Fin 2 → ℕ := ![1, 2]
    medianUserSamples (sampleScaledCounts 2 m) ≠ 2 * medianUserSamples m := by
  intro m
  have h1 : medianUserSamples m = 1 := by
    rw [medianUserSamples_eq, show (fun ℓ : Fin 2 ↦ (m ℓ : ℝ)) = ![(1 : ℝ), 2] from by
      ext i; fin_cases i <;> simp [m], centralSampleMedian_fin_two, Nat.floor_eq_iff (by norm_num)]
    norm_num
  have h2 : medianUserSamples (sampleScaledCounts 2 m) = 3 := by
    rw [medianUserSamples_eq, show (fun ℓ : Fin 2 ↦ (sampleScaledCounts 2 m ℓ : ℝ)) = ![(2 : ℝ), 4]
      from by ext i; fin_cases i <;> simp [sampleScaledCounts_def, m],
      centralSampleMedian_fin_two]; norm_num
  omega

private lemma exists_sorted_interval_of_not_mem_range_local {L : ℕ} (hL : 0 < L) (m : Fin L → ℕ)
    {k : ℕ} (hk1 : minUserSamples m ≤ k) (hk2 : k ≤ maxUserSamples m) (hk_not : k ∉ Set.range m) :
    ∃ (t : ℕ) (ht : t + 1 < L),
      m (orderPermDesc m ⟨t + 1, ht⟩) < k ∧ k < m (orderPermDesc m ⟨t, by omega⟩) := by
  let σ := orderPermDesc m; let S := Finset.univ.filter fun i : Fin L ↦ k < m (σ i)
  have hS_ne : S.Nonempty := let ⟨ℓ, hℓ⟩ := exists_eq_maxUserSamples hL m
    ⟨σ.symm ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Equiv.apply_symm_apply, hℓ]
      exact lt_of_le_of_ne hk2 fun h ↦ hk_not ⟨ℓ, hℓ.trans h.symm⟩⟩⟩
  let imax : Fin L := S.max' hS_ne
  have himax_mem : k < m (σ imax) := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have himax_lt : (imax : ℕ) + 1 < L := by
    by_contra hge; obtain ⟨ℓmin, hℓmin⟩ := exists_eq_minUserSamples hL m
    have hlt := lt_of_lt_of_le himax_mem (show m (σ imax) ≤ m (σ (σ.symm ℓmin)) from
      orderPermDesc_antitone m (Fin.le_def.mpr
        (Nat.le_of_lt_succ (lt_of_lt_of_le (σ.symm ℓmin).isLt (Nat.le_of_not_lt hge)))))
    simp only [Equiv.apply_symm_apply, hℓmin] at hlt; omega
  have hnext_le : m (σ ⟨(imax : ℕ) + 1, himax_lt⟩) ≤ k := by
    by_contra hgt; push Not at hgt
    have := Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    change (imax : ℕ) + 1 ≤ (imax : ℕ) at this; omega
  exact ⟨(imax : ℕ), himax_lt,
    lt_of_le_of_ne hnext_le fun h ↦ hk_not ⟨σ ⟨(imax : ℕ) + 1, himax_lt⟩, h⟩, himax_mem⟩

private lemma inv_strict_convex_comb {u₁ u₂ α : ℝ} (hu1 : 0 < u₁) (hu2 : 0 < u₂) (hne : u₁ ≠ u₂)
    (hα0 : 0 < α) (hα1 : α < 1) : 1 / (α * u₁ + (1 - α) * u₂) < α / u₁ + (1 - α) / u₂ := by
  rw [div_lt_iff₀ (by nlinarith)]
  have hid : (α / u₁ + (1 - α) / u₂) * (α * u₁ + (1 - α) * u₂) =
      1 + α * (1 - α) * (u₁ - u₂) ^ 2 / (u₁ * u₂) := by field_simp [hu1.ne', hu2.ne']; ring
  linarith [div_pos (mul_pos (mul_pos hα0 (sub_pos.mpr hα1))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (mul_pos hu1 hu2)]

/-- Every maximizer of `levyObj m` over `[m_⋆, m^★]` lies in `{m_1, ..., m_L}`. -/
theorem isUbOptimLevy_mem_range {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {mUB : ℕ} (hmUB : IsUbOptimLevy m mUB) : mUB ∈ Set.range m := by
  by_contra hnot; obtain ⟨hk1, hk2, hmax⟩ := hmUB
  obtain ⟨t, ht, hlt1, hlt2⟩ := exists_sorted_interval_of_not_mem_range_local hL m hk1 hk2 hnot
  let σ := orderPermDesc m; let aNat := m (σ ⟨t + 1, ht⟩); let bNat := m (σ ⟨t, by omega⟩)
  have ha_pos : (0 : ℝ) < aNat := Nat.cast_pos.mpr (hm _)
  have hx_pos : (0 : ℝ) < mUB := lt_trans ha_pos (Nat.cast_lt.mpr hlt1)
  let s₁ : ℝ := ∑ i : Fin L, if t + 1 ≤ (i : ℕ) then (m (σ i) : ℝ) else 0
  let s₂ : ℝ := ((t + 1 : ℕ) : ℝ)
  have hs1_pos : 0 < s₁ := ha_pos.trans_le ((Finset.single_le_sum (f := fun i : Fin L ↦
    if t + 1 ≤ (i : ℕ) then (m (σ i) : ℝ) else 0) (fun _ _ ↦ by split_ifs <;> positivity)
    (Finset.mem_univ ⟨t + 1, ht⟩)).trans_eq' (by simp [aNat]))
  have hobj : ∀ k : ℕ, 0 < k → aNat ≤ k → k ≤ bNat →
      levyObj m k = s₁ / √(k : ℝ) + s₂ * √(k : ℝ) := fun k hk0 hk1' hk2' ↦ by
    have heq := gammaSumReal_eq_on_sortedInterval m ht
      (show (k : ℝ) ∈ Set.Icc (aNat : ℝ) bNat from ⟨Nat.cast_le.mpr hk1', Nat.cast_le.mpr hk2'⟩)
    have hgam : (clippedSampleSum m k : ℝ) = s₁ + s₂ * (k : ℝ) := by
      dsimp only at heq; rw [← heq, gammaSumReal_eq, clippedSampleSum_def, Nat.cast_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [Nat.cast_min]
    rw [levyObj_def, hgam, add_div, mul_div_assoc, (div_eq_iff (Real.sqrt_pos.mpr
      (Nat.cast_pos.mpr hk0)).ne').mpr (Real.mul_self_sqrt (Nat.cast_nonneg k)).symm]
  let u₁ : ℝ := √(aNat : ℝ); let u₂ : ℝ := √(bNat : ℝ); let u : ℝ := √(mUB : ℝ)
  have hu1 : u₁ < u := Real.sqrt_lt_sqrt ha_pos.le (Nat.cast_lt.mpr hlt1)
  have hu2 : u < u₂ := Real.sqrt_lt_sqrt hx_pos.le (Nat.cast_lt.mpr hlt2)
  let α : ℝ := (u₂ - u) / (u₂ - u₁)
  have hu_comb : α * u₁ + (1 - α) * u₂ = u := by
    dsimp [α]; field_simp [sub_ne_zero.mpr (hu1.trans hu2).ne']; ring
  have hconv := inv_strict_convex_comb (Real.sqrt_pos.mpr ha_pos)
    (Real.sqrt_pos.mpr (lt_trans hx_pos (Nat.cast_lt.mpr hlt2))) (hu1.trans hu2).ne
    (div_pos (sub_pos.mpr hu2) (sub_pos.mpr (hu1.trans hu2)))
    ((div_lt_one (sub_pos.mpr (hu1.trans hu2))).mpr (by linarith))
  rw [hu_comb] at hconv
  have hlt_comb : levyObj m mUB < α * levyObj m aNat + (1 - α) * levyObj m bNat := by
    rw [hobj mUB (lt_trans (hm _) hlt1) hlt1.le hlt2.le,
      hobj aNat (hm _) le_rfl (hlt1.trans hlt2).le, hobj bNat (hm _) (hlt1.trans hlt2).le le_rfl]
    change s₁ / u + s₂ * u < α * (s₁ / u₁ + s₂ * u₁) + (1 - α) * (s₁ / u₂ + s₂ * u₂)
    have hmul : s₁ / u < α * (s₁ / u₁) + (1 - α) * (s₁ / u₂) := (by ring : s₁ / u =
      s₁ * (1 / u)).trans_lt ((mul_lt_mul_of_pos_left hconv hs1_pos).trans_eq (by ring))
    linarith [show s₂ * u = α * (s₂ * u₁) + (1 - α) * (s₂ * u₂) by rw [← hu_comb]; ring]
  nlinarith [hmax aNat (minUserSamples_le m _) (le_maxUserSamples m _),
    hmax bNat (minUserSamples_le m _) (le_maxUserSamples m _)]

lemma levyObj_sampleScaledCounts {L : ℕ} (lam : ℕ) (m : Fin L → ℕ) (mUB : ℕ) :
    levyObj (sampleScaledCounts lam m) (lam * mUB) = √(lam : ℝ) * levyObj m mUB := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp [levyObj_def]
  · have hp : (0 : ℝ) < lam := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hlam)
    rw [levyObj_def, levyObj_def, clippedSampleSum_sampleScaledCounts, Nat.cast_mul, Nat.cast_mul,
      Real.sqrt_mul hp.le, show (lam : ℝ) * (clippedSampleSum m mUB : ℝ) /
        (√(lam : ℝ) * √(mUB : ℝ)) = ((lam : ℝ) / √(lam : ℝ)) *
        ((clippedSampleSum m mUB : ℝ) / √(mUB : ℝ)) by ring,
      (div_eq_iff (Real.sqrt_pos.mpr hp).ne').mpr (Real.mul_self_sqrt hp.le).symm]

/-- Exact characterization of `IsUbOptimLevy` maximizers under sample scaling (`results.tex:115`).
-/
theorem isUbOptimLevy_sampleScaledCounts_iff {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {lam : ℕ} (hlam : 0 < lam) (mUB' : ℕ) :
    IsUbOptimLevy (sampleScaledCounts lam m) mUB' ↔
      ∃ mUB : ℕ, IsUbOptimLevy m mUB ∧ mUB' = lam * mUB := by
  have hm' : ∀ ℓ, 0 < sampleScaledCounts lam m ℓ := fun ℓ ↦ Nat.mul_pos hlam (hm ℓ)
  have hsq : 0 < √(lam : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hlam)
  constructor
  · intro hopt; obtain ⟨ℓ, hℓ⟩ := isUbOptimLevy_mem_range hL hm' hopt
    refine ⟨m ℓ, ⟨minUserSamples_le m ℓ, le_maxUserSamples m ℓ, fun k hk1 hk2 ↦ ?_⟩, hℓ.symm⟩
    have hle := hopt.2.2 (lam * k) (minUserSamples_sampleScaledCounts lam m ▸
      Nat.mul_le_mul_left lam hk1) (maxUserSamples_sampleScaledCounts lam m ▸
      Nat.mul_le_mul_left lam hk2)
    rw [← hℓ, show sampleScaledCounts lam m ℓ = lam * m ℓ from rfl, levyObj_sampleScaledCounts,
      levyObj_sampleScaledCounts] at hle; exact le_of_mul_le_mul_left hle hsq
  · rintro ⟨mUB, ⟨h1, h2, hmax⟩, rfl⟩
    refine ⟨minUserSamples_sampleScaledCounts lam m ▸ Nat.mul_le_mul_left lam h1,
      maxUserSamples_sampleScaledCounts lam m ▸ Nat.mul_le_mul_left lam h2, fun k' hk1' hk2' ↦ ?_⟩
    obtain ⟨kStar, hkStar⟩ := exists_isUbOptimLevy (sampleScaledCounts lam m)
    obtain ⟨ℓStar, hℓStar⟩ := isUbOptimLevy_mem_range hL hm' hkStar
    have h1' := hkStar.2.2 k' hk1' hk2'; rw [← hℓStar] at h1'; refine h1'.trans ?_
    rw [show sampleScaledCounts lam m ℓStar = lam * m ℓStar from rfl, levyObj_sampleScaledCounts,
      levyObj_sampleScaledCounts]
    exact mul_le_mul_of_nonneg_left
      (hmax (m ℓStar) (minUserSamples_le m _) (le_maxUserSamples m _)) hsq.le

/-- Canonical smallest maximizer of `levyObj m` over `[m_⋆, m^★]`. -/
noncomputable def ubOptimLevyCanon {L : ℕ} (m : Fin L → ℕ) : ℕ :=
  ((Finset.Icc (minUserSamples m) (maxUserSamples m)).filter
    fun k ↦ levyObj m k = levyObj m (ubOptimLevy m)).min' ⟨ubOptimLevy m, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(ubOptimLevy_spec m).1, (ubOptimLevy_spec m).2.1⟩, rfl⟩⟩

lemma isUbOptimLevy_ubOptimLevyCanon {L : ℕ} (m : Fin L → ℕ) :
    IsUbOptimLevy m (ubOptimLevyCanon m) := by
  let S := (Finset.Icc (minUserSamples m) (maxUserSamples m)).filter
    fun k ↦ levyObj m k = levyObj m (ubOptimLevy m)
  have hmem := Finset.mem_filter.mp (Finset.min'_mem S ⟨ubOptimLevy m, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨(ubOptimLevy_spec m).1, (ubOptimLevy_spec m).2.1⟩, rfl⟩⟩)
  exact ⟨(Finset.mem_Icc.mp hmem.1).1, (Finset.mem_Icc.mp hmem.1).2,
    fun k' hk1 hk2 ↦ ((ubOptimLevy_spec m).2.2 k' hk1 hk2).trans_eq hmem.2.symm⟩

lemma ubOptimLevyCanon_le_of_isUbOptimLevy {L : ℕ} (m : Fin L → ℕ) {k : ℕ}
    (hk : IsUbOptimLevy m k) : ubOptimLevyCanon m ≤ k := by
  let S := (Finset.Icc (minUserSamples m) (maxUserSamples m)).filter
    fun j ↦ levyObj m j = levyObj m (ubOptimLevy m)
  have heq : levyObj m k = levyObj m (ubOptimLevy m) := le_antisymm
    ((ubOptimLevy_spec m).2.2 k hk.1 hk.2.1)
    (hk.2.2 (ubOptimLevy m) (ubOptimLevy_spec m).1 (ubOptimLevy_spec m).2.1)
  exact Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk.1, hk.2.1⟩, heq⟩)

/-- Exact scaling of `ubOptimLevyCanon` under sample scaling (`results.tex:115`). -/
theorem ubOptimLevyCanon_sampleScaledCounts {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {lam : ℕ} (hlam : 0 < lam) :
    ubOptimLevyCanon (sampleScaledCounts lam m) = lam * ubOptimLevyCanon m := by
  refine le_antisymm (ubOptimLevyCanon_le_of_isUbOptimLevy _
    ((isUbOptimLevy_sampleScaledCounts_iff hL hm hlam _).mpr
      ⟨ubOptimLevyCanon m, isUbOptimLevy_ubOptimLevyCanon m, rfl⟩)) ?_
  obtain ⟨k, hk, heq⟩ := (isUbOptimLevy_sampleScaledCounts_iff hL hm hlam _).mp
    (isUbOptimLevy_ubOptimLevyCanon (sampleScaledCounts lam m))
  rw [heq]; exact Nat.mul_le_mul_left lam (ubOptimLevyCanon_le_of_isUbOptimLevy m hk)

theorem exists_isUbOptimLevy_of_ubOptimLevy_sampleScaled {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {lam : ℕ} (hlam : 0 < lam) :
    ∃ mUB : ℕ, IsUbOptimLevy m mUB ∧ ubOptimLevy (sampleScaledCounts lam m) = lam * mUB :=
  (isUbOptimLevy_sampleScaledCounts_iff hL hm hlam _).mp
    (ubOptimLevy_spec (sampleScaledCounts lam m))

/-- Heuristic sensitivity formula `\min\{3\tau / \overline{K}, U / \overline{K}\}` for `Levy`
(`alg.tex:253`). -/
noncomputable def levyHeuristicSens (U : ℝ) (Kbar mUB : ℕ) (γ : ℝ) : ℝ :=
  min (3 * levyRadius U Kbar mUB γ / (Kbar : ℝ)) (U / (Kbar : ℝ))

lemma levyHeuristicSens_def (U : ℝ) (Kbar mUB : ℕ) (γ : ℝ) : levyHeuristicSens U Kbar mUB γ =
    min (3 * levyRadius U Kbar mUB γ / (Kbar : ℝ)) (U / (Kbar : ℝ)) := rfl

lemma levyRadius_sampleScaled {lam : ℕ} (hlam : 0 < lam) (U : ℝ) (Kbar mUB : ℕ) (γ : ℝ) :
    levyRadius U Kbar (lam * mUB) γ = (1 / √(lam : ℝ)) * levyRadius U Kbar mUB γ := by
  have hdiv : Real.log (2 * (Kbar : ℝ) / γ) / (2 * ((lam * mUB : ℕ) : ℝ)) =
      (Real.log (2 * (Kbar : ℝ) / γ) / (2 * (mUB : ℝ))) / (lam : ℝ) := by rw [Nat.cast_mul]; ring
  rw [levyRadius_def, levyRadius_def, hdiv, Real.sqrt_div' _ (Nat.cast_pos.mpr hlam).le]; ring

/-- Proposition IV.1 (`results.tex:121-134`): sensitivity behavior under sample scaling. -/
theorem prop_sampleScaling_sensitivities {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) {lam mUB : ℕ} (hlam : 0 < lam) (hmUB : 0 < mUB)
    (hle : mUB ≤ maxUserSamples m) (Kbar : ℕ) (γ : ℝ) :
    userLevelSensitivity U (sampleAverage (m := sampleScaledCounts lam m)) =
        userLevelSensitivity U (sampleAverage (m := m)) ∧
      userLevelSensitivity U (arrayAvgWrap (m := sampleScaledCounts lam m) (lam * mUB)) =
        userLevelSensitivity U (arrayAvgWrap (m := m) mUB) ∧
      userLevelSensitivity U (arrayAvgBest (m := sampleScaledCounts lam m) (lam * mUB)) =
        userLevelSensitivity U (arrayAvgBest (m := m) mUB) ∧
      (1 / √(lam : ℝ)) * levyHeuristicSens U Kbar mUB γ ≤
        levyHeuristicSens U Kbar (lam * mUB) γ ∧
      levyHeuristicSens U Kbar (lam * mUB) γ ≤ levyHeuristicSens U Kbar mUB γ ∧
      (3 * levyRadius U Kbar mUB γ ≤ U →
        levyHeuristicSens U Kbar (lam * mUB) γ =
          (1 / √(lam : ℝ)) * levyHeuristicSens U Kbar mUB γ) := by
  have hm' : ∀ ℓ, 0 < sampleScaledCounts lam m ℓ := fun ℓ ↦ Nat.mul_pos hlam (hm ℓ)
  have hle' : lam * mUB ≤ maxUserSamples (sampleScaledCounts lam m) :=
    (maxUserSamples_sampleScaledCounts lam m).symm ▸ Nat.mul_le_mul_left lam hle
  have hlam_pos : (0 : ℝ) < lam := Nat.cast_pos.mpr hlam
  have hinv_le1 : 1 / √(lam : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hlam)) (Real.sqrt_nonneg _)
  have hrad := levyRadius_sampleScaled hlam U Kbar mUB γ
  have hrad_nn := levyRadius_nonneg hU.le Kbar mUB γ
  refine ⟨?_, ?_, ?_, ?_, ?_, fun h3 ↦ ?_⟩
  · rw [userLevelSensitivity_sampleAverage hL hm' hU, userLevelSensitivity_sampleAverage hL hm hU,
      maxUserSamples_sampleScaledCounts, totalSamples_sampleScaledCounts, Nat.cast_mul,
      Nat.cast_mul]; field_simp [hlam_pos.ne']
  · rw [userLevelSensitivity_arrayAvgWrap_eq hL hm' hU (Nat.mul_pos hlam hmUB) hle',
      userLevelSensitivity_arrayAvgWrap_eq hL hm hU hmUB hle,
      wrapAroundArrayCount_sampleScaledCounts hlam]
  · rw [userLevelSensitivity_arrayAvgBest_eq hL hm' hU (Nat.mul_pos hlam hmUB) hle',
      userLevelSensitivity_arrayAvgBest_eq hL hm hU hmUB hle, bestFitCount_sampleScaledCounts hlam]
  · rw [levyHeuristicSens_def, levyHeuristicSens_def, hrad, mul_min_of_nonneg _ _ (by positivity)]
    exact le_min ((min_le_left _ _).trans (by ring_nf; rfl))
      ((min_le_right _ _).trans (mul_le_of_le_one_left (by positivity) hinv_le1))
  · rw [levyHeuristicSens_def, levyHeuristicSens_def, hrad]
    refine le_min ?_ (min_le_right _ _)
    rw [show 3 * ((1 / √(lam : ℝ)) * levyRadius U Kbar mUB γ) / (Kbar : ℝ) =
        (1 / √(lam : ℝ)) * (3 * levyRadius U Kbar mUB γ / (Kbar : ℝ)) by ring]
    exact (min_le_left _ _).trans (mul_le_of_le_one_left
      (div_nonneg (mul_nonneg (by norm_num) hrad_nn) (Nat.cast_nonneg _)) hinv_le1)
  · have h3' : 3 * levyRadius U Kbar (lam * mUB) γ ≤ U :=
      (show 3 * levyRadius U Kbar (lam * mUB) γ =
        (1 / √(lam : ℝ)) * (3 * levyRadius U Kbar mUB γ) by rw [hrad]; ring).symm ▸
      (mul_le_of_le_one_left (mul_nonneg (by norm_num) hrad_nn) hinv_le1).trans h3
    rw [levyHeuristicSens_def, levyHeuristicSens_def,
      min_eq_left (div_le_div_of_nonneg_right h3' (Nat.cast_nonneg _)),
      min_eq_left (div_le_div_of_nonneg_right h3 (Nat.cast_nonneg _)), hrad]; ring

/-- Counterexample showing `levyHeuristicSens` does not scale by `1 / √λ` when `3τ > U`
(`results.tex:129`): `U = 1, Kbar = 1, mUB = 1, γ = 2 * exp(-2), lam = 4` gives `1 ≠ 1 / 2`. -/
theorem exists_levyHeuristicSens_sampleScaled_ne :
    let γ : ℝ := 2 * Real.exp (-2)
    0 < γ ∧ γ ≤ 1 ∧
      levyHeuristicSens 1 1 (4 * 1) γ ≠ (1 / √(4 : ℝ)) * levyHeuristicSens 1 1 1 γ := by
  intro γ
  have hexp : 3 < Real.exp 2 := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hγ1 : γ ≤ 1 := by
    dsimp [γ]; rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos 2)]; linarith
  have hlog : Real.log (2 * (1 : ℝ) / γ) = 2 := by
    dsimp [γ]; rw [show 2 * (1 : ℝ) / (2 * Real.exp (-2)) = Real.exp 2 by
      rw [Real.exp_neg]; field_simp, Real.log_exp]
  have hrad1 : levyRadius 1 1 1 γ = 1 := by
    rw [levyRadius_def]; simp only [Nat.cast_one, mul_one, one_mul] at hlog ⊢; rw [hlog]; norm_num
  have hsq4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrad4 : levyRadius 1 1 (4 * 1) γ = 1 / 2 := by
    rw [levyRadius_sampleScaled (by decide), hrad1, Nat.cast_ofNat, hsq4]; norm_num
  refine ⟨by positivity, hγ1, ?_⟩
  rw [levyHeuristicSens_def, levyHeuristicSens_def, hrad1, hrad4, hsq4]; norm_num

end SampleScaling

section UserScaling

/-- User-scaled user record counts replicating each of `L` users `lam` times (`results.tex:101`).
-/
def userScaledCounts {L : ℕ} (lam : ℕ) (m : Fin L → ℕ) : Fin (lam * L) → ℕ :=
  fun idx ↦ m ⟨idx.1 / lam, Nat.div_lt_of_lt_mul idx.isLt⟩

lemma userScaledCounts_def {L : ℕ} (lam : ℕ) (m : Fin L → ℕ) (idx : Fin (lam * L)) :
    userScaledCounts lam m idx = m ⟨idx.1 / lam, Nat.div_lt_of_lt_mul idx.isLt⟩ := rfl

lemma userScaledCounts_pos {L : ℕ} (lam : ℕ) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) :
    ∀ idx : Fin (lam * L), 0 < userScaledCounts lam m idx := fun _ ↦ hm _

private def userScaledEquiv (L lam : ℕ) : Fin (lam * L) ≃ Fin L × Fin lam where
  toFun idx :=
    have hlam : 0 < lam := Nat.pos_of_ne_zero fun h ↦ by have := idx.isLt; simp [h] at this
    (⟨idx.1 / lam, Nat.div_lt_of_lt_mul idx.isLt⟩, ⟨idx.1 % lam, Nat.mod_lt _ hlam⟩)
  invFun p := ⟨p.1.1 * lam + p.2.1, by have := p.1.isLt; have := p.2.isLt; nlinarith⟩
  left_inv idx := Fin.ext (by simpa [mul_comm] using Nat.div_add_mod idx.1 lam)
  right_inv p := by
    have hlam : 0 < lam := Nat.pos_of_ne_zero fun h ↦ by have := p.2.isLt; omega
    ext <;> dsimp
    · rw [mul_comm p.1.1 lam, Nat.mul_add_div hlam, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]

private lemma sum_userScaledCounts {L : ℕ} (lam : ℕ) (m : Fin L → ℕ) (f : ℕ → ℕ) :
    ∑ idx : Fin (lam * L), f (userScaledCounts lam m idx) = lam * ∑ ℓ : Fin L, f (m ℓ) := by
  have he : ∀ idx : Fin (lam * L),
      f (userScaledCounts lam m idx) = f (m (userScaledEquiv L lam idx).1) := fun _ ↦ rfl
  simp_rw [he, Equiv.sum_comp (userScaledEquiv L lam) (fun p : Fin L × Fin lam ↦ f (m p.1)),
    Fintype.sum_prod_type]; simp [Finset.sum_const, ← Finset.mul_sum]

lemma totalSamples_userScaledCounts {L : ℕ} (lam : ℕ) (m : Fin L → ℕ) :
    totalSamples (userScaledCounts lam m) = lam * totalSamples m := by
  rw [totalSamples_def, totalSamples_def]; exact sum_userScaledCounts lam m id

lemma clippedSampleSum_userScaledCounts {L : ℕ} (lam : ℕ) (m : Fin L → ℕ) (mUB : ℕ) :
    clippedSampleSum (userScaledCounts lam m) mUB = lam * clippedSampleSum m mUB := by
  rw [clippedSampleSum_def, clippedSampleSum_def]; exact sum_userScaledCounts lam m (min · mUB)

lemma maxUserSamples_userScaledCounts {L : ℕ} (hL : 0 < L) {lam : ℕ} (hlam : 0 < lam)
    (m : Fin L → ℕ) : maxUserSamples (userScaledCounts lam m) = maxUserSamples m := by
  obtain ⟨ℓ, hℓ⟩ := exists_eq_maxUserSamples hL m
  let idx : Fin (lam * L) := (userScaledEquiv L lam).symm (ℓ, ⟨0, hlam⟩)
  exact le_antisymm ((maxUserSamples_le_iff (Nat.mul_pos hlam hL) _ _).mpr
    fun j ↦ le_maxUserSamples m _) (hℓ.symm.le.trans ((show m ℓ = userScaledCounts lam m idx
    from congrArg m (by simp [idx] : (userScaledEquiv L lam idx).1 = ℓ).symm).le.trans
    (le_maxUserSamples _ idx)))

lemma minUserSamples_userScaledCounts {L : ℕ} (hL : 0 < L) {lam : ℕ} (hlam : 0 < lam)
    (m : Fin L → ℕ) : minUserSamples (userScaledCounts lam m) = minUserSamples m := by
  obtain ⟨ℓ, hℓ⟩ := exists_eq_minUserSamples hL m
  let idx : Fin (lam * L) := (userScaledEquiv L lam).symm (ℓ, ⟨0, hlam⟩)
  exact le_antisymm ((minUserSamples_le _ idx).trans ((show userScaledCounts lam m idx = m ℓ from
    congrArg m (by simp [idx] : (userScaledEquiv L lam idx).1 = ℓ)).le.trans hℓ.le))
    ((le_minUserSamples_iff (Nat.mul_pos hlam hL) _ _).mpr fun j ↦ minUserSamples_le m _)

lemma levyObj_userScaledCounts {L : ℕ} (lam : ℕ) (m : Fin L → ℕ) (mUB : ℕ) :
    levyObj (userScaledCounts lam m) mUB = (lam : ℝ) * levyObj m mUB := by
  rw [levyObj_def, levyObj_def, clippedSampleSum_userScaledCounts, Nat.cast_mul, mul_div_assoc]

theorem isUbOptimLevy_userScaledCounts_iff {L : ℕ} (hL : 0 < L) {lam : ℕ} (hlam : 0 < lam)
    (m : Fin L → ℕ) (mUB : ℕ) :
    IsUbOptimLevy (userScaledCounts lam m) mUB ↔ IsUbOptimLevy m mUB := by
  have hp : (0 : ℝ) < lam := Nat.cast_pos.mpr hlam
  have hmin := minUserSamples_userScaledCounts hL hlam m
  have hmax := maxUserSamples_userScaledCounts hL hlam m
  refine ⟨fun ⟨h1, h2, hopt⟩ ↦ ⟨hmin ▸ h1, hmax ▸ h2, fun k hk1 hk2 ↦ ?_⟩,
    fun ⟨h1, h2, hopt⟩ ↦ ⟨hmin.symm ▸ h1, hmax.symm ▸ h2, fun k hk1 hk2 ↦ ?_⟩⟩
  · have hle := hopt k (hmin.symm ▸ hk1) (hmax.symm ▸ hk2)
    rw [levyObj_userScaledCounts, levyObj_userScaledCounts] at hle
    exact le_of_mul_le_mul_left hle hp
  · rw [levyObj_userScaledCounts, levyObj_userScaledCounts]
    exact mul_le_mul_of_nonneg_left (hopt k (hmin ▸ hk1) (hmax ▸ hk2)) hp.le

theorem ubOptimLevyCanon_userScaledCounts_eq {L : ℕ} (hL : 0 < L) {lam : ℕ} (hlam : 0 < lam)
    (m : Fin L → ℕ) : ubOptimLevyCanon (userScaledCounts lam m) = ubOptimLevyCanon m :=
  le_antisymm (ubOptimLevyCanon_le_of_isUbOptimLevy _ ((isUbOptimLevy_userScaledCounts_iff
    hL hlam m _).mpr (isUbOptimLevy_ubOptimLevyCanon m))) (ubOptimLevyCanon_le_of_isUbOptimLevy _
    ((isUbOptimLevy_userScaledCounts_iff hL hlam m _).mp
      (isUbOptimLevy_ubOptimLevyCanon (userScaledCounts lam m))))

theorem exists_isUbOptimLevy_of_ubOptimLevy_userScaled {L : ℕ} (hL : 0 < L) {lam : ℕ}
    (hlam : 0 < lam) (m : Fin L → ℕ) :
    IsUbOptimLevy m (ubOptimLevy (userScaledCounts lam m)) :=
  (isUbOptimLevy_userScaledCounts_iff hL hlam m _).mp (ubOptimLevy_spec (userScaledCounts lam m))

lemma mul_wrapAroundArrayCount_le_userScaled {L : ℕ} (lam : ℕ) (m : Fin L → ℕ) {mUB : ℕ}
    (hmUB : 0 < mUB) :
    lam * wrapAroundArrayCount m mUB ≤ wrapAroundArrayCount (userScaledCounts lam m) mUB := by
  rw [wrapAroundArrayCount_def, wrapAroundArrayCount_def, clippedSampleSum_userScaledCounts,
    Nat.le_div_iff_mul_le hmUB, mul_assoc]
  exact Nat.mul_le_mul_left lam (Nat.div_mul_le_self _ _)

lemma wrapAroundArrayCount_userScaled_le_bestFitCount {L : ℕ} (lam : ℕ) (m : Fin L → ℕ)
    {mUB : ℕ} (hmUB : 0 < mUB) :
    wrapAroundArrayCount (userScaledCounts lam m) mUB ≤
      bestFitCount (userScaledCounts lam m) mUB :=
  wrapAroundArrayCount_le_bestFitCount (userScaledCounts lam m) hmUB

lemma mul_wrapAroundArrayCount_le_bestFitCount_userScaled {L : ℕ} (lam : ℕ) (m : Fin L → ℕ)
    {mUB : ℕ} (hmUB : 0 < mUB) :
    lam * wrapAroundArrayCount m mUB ≤ bestFitCount (userScaledCounts lam m) mUB :=
  (mul_wrapAroundArrayCount_le_userScaled lam m hmUB).trans
    (wrapAroundArrayCount_userScaled_le_bestFitCount lam m hmUB)

lemma bestFitCount_userScaled_le {L : ℕ} (lam : ℕ) (m : Fin L → ℕ) (mUB : ℕ) :
    bestFitCount (userScaledCounts lam m) mUB ≤ lam * L :=
  bestFitCount_le_users (userScaledCounts lam m) mUB

lemma wrapAroundArrayCount_userScaled_eq_of_dvd {L : ℕ} (lam : ℕ) (m : Fin L → ℕ) (mUB : ℕ)
    (hdvd : mUB ∣ clippedSampleSum m mUB) :
    wrapAroundArrayCount (userScaledCounts lam m) mUB = lam * wrapAroundArrayCount m mUB := by
  rcases hdvd with ⟨q, hq⟩; rcases eq_or_ne mUB 0 with rfl | hmUB
  · simp [wrapAroundArrayCount_def]
  · have hp : 0 < mUB := Nat.pos_of_ne_zero hmUB
    rw [wrapAroundArrayCount_def, wrapAroundArrayCount_def, clippedSampleSum_userScaledCounts, hq,
      Nat.mul_div_right q hp, show lam * (mUB * q) = lam * q * mUB by ring, Nat.mul_div_left _ hp]

private def bestFitPickStep {L : ℕ} (mUB r : ℕ) (lens : Fin L → ℕ)
    (acc : Option (Fin L)) (i : Fin L) : Option (Fin L) :=
  if r ≤ mUB - lens i then match acc with
    | none => some i | some b => if lens b < lens i then some i else some b
  else acc

private def bestFitPick? {L : ℕ} (mUB r : ℕ) (lens : Fin L → ℕ) : Option (Fin L) :=
  (List.finRange L).foldl (bestFitPickStep mUB r lens) none

private def bestFitLenStep (L mUB : ℕ) (lens : Fin L → ℕ) (r : ℕ) : Fin L → ℕ :=
  match bestFitPick? mUB r lens with
  | some j => fun i ↦ if i = j then lens j + r else lens i
  | none => lens

private def bestFitLenRun {L : ℕ} (mUB : ℕ) (sorted : Fin L → ℕ) : Fin L → ℕ :=
  (List.finRange L).foldl (fun lens s ↦ bestFitLenStep L mUB lens (min (sorted s) mUB))
    (fun _ ↦ 0)

private lemma bestFitPick?_spec {L : ℕ} (mUB r : ℕ) (lens : Fin L → ℕ) :
    match bestFitPick? mUB r lens with
    | none => ∀ i : Fin L, ¬ (r ≤ mUB - lens i)
    | some b => r ≤ mUB - lens b ∧
        ∀ i : Fin L, r ≤ mUB - lens i → lens i ≤ lens b ∧ (lens i = lens b → b ≤ i) := by
  have h : ∀ t ≤ L, match ((List.finRange L).take t).foldl (bestFitPickStep mUB r lens) none with
      | none => ∀ i : Fin L, i.1 < t → ¬ (r ≤ mUB - lens i)
      | some b => b.1 < t ∧ r ≤ mUB - lens b ∧ ∀ i : Fin L, i.1 < t → r ≤ mUB - lens i →
          lens i ≤ lens b ∧ (lens i = lens b → b ≤ i) := by
    intro t ht; induction t with
    | zero => simp
    | succ t ih =>
      have ht_lt : t < L := by omega
      rw [finRange_take_succ L ht_lt, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have ih' := ih (Nat.le_of_lt ht_lt)
      cases hcur : ((List.finRange L).take t).foldl (bestFitPickStep mUB r lens) none <;>
        rw [hcur] at ih' <;> dsimp only [bestFitPickStep]
      · split_ifs with hfit
        · refine ⟨Nat.lt_succ_self t, hfit, fun i hi hif ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact False.elim (ih' i hlt hif)
          · rw [(Fin.ext heq : i = ⟨t, ht_lt⟩)]; exact ⟨le_rfl, fun _ ↦ le_rfl⟩
        · exact fun i hi hif ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (fun hlt ↦ ih' i hlt hif)
            fun heq ↦ hfit ((Fin.ext heq : i = ⟨t, ht_lt⟩) ▸ hif)
      · obtain ⟨hb_lt, hbfit, hball⟩ := ih'
        split_ifs with hfit hlt_len
        · refine ⟨Nat.lt_succ_self t, hfit, fun i hi hif ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact ⟨(hball i hlt hif).1.trans hlt_len.le, fun heql ↦
              absurd (heql ▸ (hball i hlt hif).1) (not_le_of_gt hlt_len)⟩
          · rw [(Fin.ext heq : i = ⟨t, ht_lt⟩)]; exact ⟨le_rfl, fun _ ↦ le_rfl⟩
        · exact ⟨Nat.lt_succ_of_lt hb_lt, hbfit, fun i hi hif ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi
            ).elim (fun hlt ↦ hball i hlt hif) fun heq ↦ (Fin.ext heq : i = ⟨t, ht_lt⟩) ▸
            ⟨not_lt.mp hlt_len, fun _ ↦ Fin.mk_le_mk.mpr hb_lt.le⟩⟩
        · exact ⟨Nat.lt_succ_of_lt hb_lt, hbfit, fun i hi hif ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi
            ).elim (fun hlt ↦ hball i hlt hif) fun heq ↦
            False.elim (hfit ((Fin.ext heq : i = ⟨t, ht_lt⟩) ▸ hif))⟩
  have hL := h L le_rfl
  rw [List.take_of_length_le (by simp : (List.finRange L).length ≤ L)] at hL
  change match bestFitPick? mUB r lens with | none => _ | some b => _ at hL
  cases hres : bestFitPick? mUB r lens <;> rw [hres] at hL
  · exact fun i ↦ hL i i.isLt
  · exact ⟨hL.2.1, fun i ↦ hL.2.2 i i.isLt⟩

private lemma bestFitLenStep_eq {L : ℕ} (mUB : ℕ) (bins : Fin L → BinArray L) (xs : BinArray L)
    (i : Fin L) : (bestFitStep mUB bins xs i).length =
      bestFitLenStep L mUB (fun k ↦ (bins k).length) xs.length i := by
  have hspec := bestFitPick?_spec mUB xs.length (fun k ↦ (bins k).length); dsimp [bestFitLenStep]
  cases hp : bestFitPick? mUB xs.length (fun k ↦ (bins k).length) <;> rw [hp] at hspec
  · rw [bestFitStep_eq_of_empty mUB bins xs fun ⟨k, hk⟩ ↦ hspec k (Finset.mem_filter.mp hk).2]
  · rename_i b; have hc : (bestFitCandidates mUB xs.length bins).Nonempty :=
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1⟩⟩
    have hjb := eq_bestFitChooseIdx mUB xs.length bins hc (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hspec.1⟩) fun k hk ↦ hspec.2 k (Finset.mem_filter.mp hk).2
    rw [bestFitStep_eq_of_nonempty mUB bins xs hc i, ← hjb]
    by_cases hi : i = b <;> simp [hi, List.length_append]

private lemma countP_eq_sum_ite {α : Type*} (p : α → Prop) [DecidablePred p] :
    ∀ l : List α, l.countP (fun a ↦ decide (p a)) = (l.map fun a ↦ if p a then 1 else 0).sum
  | [] => rfl
  | a :: t => by by_cases h : p a <;> simp [countP_eq_sum_ite p t, h, Nat.add_comm]

private lemma bestFitCount_eq_countP_bestFitLenRun {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ)
    (sorted : Fin L → ℕ) (hanti : Antitone sorted) (e : Equiv.Perm (Fin L))
    (he : ∀ i, sorted i = m (e i)) : bestFitCount m mUB =
      (List.finRange L).countP (fun i : Fin L ↦ decide (0 < bestFitLenRun mUB sorted i)) := by
  classical
  have hsort (s : Fin L) : m (sortedUserPerm m s) = sorted s := by
    have hc' (c : ℕ) : (Finset.univ.filter fun j ↦ c ≤ m (sortedUserPerm m j)).card =
        (Finset.univ.filter fun j ↦ c ≤ sorted j).card :=
      (card_filter_perm_local (sortedUserPerm m) (fun ℓ ↦ c ≤ m ℓ) _ fun _ ↦ Iff.rfl).trans
        (card_filter_perm_local e (fun ℓ ↦ c ≤ m ℓ) _ fun j ↦ by rw [he j]).symm
    exact le_antisymm (antitone_perm_le_local (sortedUserPerm_antitone m) hanti hc' s)
      (antitone_perm_le_local hanti (sortedUserPerm_antitone m) (fun c ↦ (hc' c).symm) s)
  let D₀ : UserDatabase m := fun _ _ ↦ 0
  have hpref : ∀ t ≤ L, ∀ i : Fin L, (bestFitBinsPrefix D₀ mUB t i).length =
      (((List.finRange L).take t).foldl (fun lens s ↦
        bestFitLenStep L mUB lens (min (sorted s) mUB)) (fun _ ↦ 0)) i := by
    intro t ht; induction t with
    | zero => intro i; simp
    | succ t ih =>
      have ht_lt : t < L := by omega
      intro i; rw [bestFitBinsPrefix_succ_eq_local D₀ mUB ht_lt, bestFitLenStep_eq,
        finRange_take_succ L ht_lt, List.foldl_append, List.foldl_cons, List.foldl_nil,
        length_clippedUserEntries, hsort ⟨t, ht_lt⟩, show (fun k : Fin L ↦
          (bestFitBinsPrefix D₀ mUB t k).length) = ((List.finRange L).take t).foldl
          (fun lens s ↦ bestFitLenStep L mUB lens (min (sorted s) mUB)) (fun _ ↦ 0)
          from funext (ih (Nat.le_of_lt ht_lt))]
  have hfinal (i : Fin L) : (bestFitFinalBins D₀ mUB i).length = bestFitLenRun mUB sorted i := by
    rw [bestFitFinalBins_eq_prefix, bestFitLenRun,
      ← List.take_of_length_le (by simp : (List.finRange L).length ≤ L)]; exact hpref L le_rfl i
  rw [bestFitCount_def, bestFitArrayCount_def, bestFitNonEmptyFinset_eq_filter,
    countP_eq_sum_ite, ← Fin.sum_univ_def, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hfinal i]

private def revPerm (L : ℕ) : Equiv.Perm (Fin L) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

/-- Refutation of Lemma IV.2 (`results.tex:219`) for `WrapAround`: `m = ![10, 1]`, `mUB = 10`,
`lam = 10` yields `Khat = 11 ≠ 10 = 10 * 1`. -/
theorem not_wrapAroundArrayCount_userScaled_eq :
    let m : Fin 2 → ℕ := ![10, 1]
    wrapAroundArrayCount (userScaledCounts 10 m) 10 ≠ 10 * wrapAroundArrayCount m 10 := by
  intro m
  rw [wrapAroundArrayCount_def, wrapAroundArrayCount_def, clippedSampleSum_userScaledCounts,
    clippedSampleSum_def, Fin.sum_univ_two]; decide

/-- Refutation of Lemma IV.2 (`results.tex:219`, upper bound): `m = ![2, 2, 3]`, `mUB = 7`,
`lam = 2` yields `Kbar_hat = 3 > 2 * 1 = 2 * Kbar`. -/
theorem not_bestFitCount_userScaled_le :
    let m : Fin 3 → ℕ := ![2, 2, 3]
    bestFitCount (userScaledCounts 2 m) 7 > 2 * bestFitCount m 7 := by
  intro m
  rw [bestFitCount_eq_countP_bestFitLenRun m 7 ![3, 2, 2] (by decide) (revPerm 3) (by decide),
    bestFitCount_eq_countP_bestFitLenRun _ 7 ![3, 3, 2, 2, 2, 2] (by decide) (revPerm 6)
      (by decide)]; decide

/-- Refutation of Lemma IV.2 (`results.tex:219`, lower bound): `m = ![10, 1]`, `mUB = 10`,
`lam = 2` yields `Kbar_hat = 3 < 2 * 2 = 2 * Kbar`. -/
theorem not_bestFitCount_userScaled_ge :
    let m : Fin 2 → ℕ := ![10, 1]
    bestFitCount (userScaledCounts 2 m) 10 < 2 * bestFitCount m 10 := by
  intro m
  rw [bestFitCount_eq_countP_bestFitLenRun m 10 ![10, 1] (by decide) (Equiv.refl _) (by decide),
    bestFitCount_eq_countP_bestFitLenRun _ 10 ![10, 10, 1, 1] (by decide) (Equiv.refl _)
      (by decide)]; decide

end UserScaling

section UserScalingDominance

/-- Standard deviation `\sigma = \sqrt{2} \Delta / \varepsilon` of Laplace mechanism noise
`Lap(\Delta / \varepsilon)` (`results.tex:223`). -/
noncomputable def laplaceStdDev (Δ ε : ℝ) : ℝ := √2 * (Δ / ε)

lemma laplaceStdDev_def (Δ ε : ℝ) : laplaceStdDev Δ ε = √2 * (Δ / ε) := rfl

lemma laplaceStdDev_sq_eq_variance {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (μ : ℝ) :
    (laplaceStdDev Δ ε) ^ 2 = variance id (TauCeti.Probability.laplaceMeasure μ (Δ / ε)) := by
  rw [TauCeti.Probability.variance_id_laplaceMeasure (div_pos hΔ hε) μ, laplaceStdDev_def, mul_pow,
    Real.sq_sqrt (by norm_num)]

/-- Whenever `KbarHat ≥ (γ / 2) * exp(2 * mUB / 9)`, `Levy`'s interval width saturates to `U` and
`Array-Averaging` strictly beats `Levy` in noise standard deviation (`results.tex:231-237`). -/
lemma std_arrayAvgBest_lt_std_levy_of_bound {KbarHat mUB : ℕ} (hK : 0 < KbarHat)
    (hmUB : 0 < mUB) {U ε γ : ℝ} (hU : 0 < U) (hε : 0 < ε) (hγ0 : 0 < γ)
    (hbound : (γ / 2) * Real.exp (2 * (mUB : ℝ) / 9) ≤ (KbarHat : ℝ)) :
    U ≤ 3 * levyRadius U KbarHat mUB γ ∧ levyHeuristicSens U KbarHat mUB γ = U / (KbarHat : ℝ) ∧
      laplaceStdDev (U / (KbarHat : ℝ)) ε <
        laplaceStdDev (2 * levyHeuristicSens U KbarHat mUB γ) ε := by
  have hmUB_pos : (0 : ℝ) < mUB := Nat.cast_pos.mpr hmUB
  have hK_pos : (0 : ℝ) < KbarHat := Nat.cast_pos.mpr hK
  have hlog_ge : 2 * (mUB : ℝ) / 9 ≤ Real.log (2 * (KbarHat : ℝ) / γ) := by
    rw [← Real.exp_le_exp, Real.exp_log (div_pos (mul_pos two_pos hK_pos) hγ0)]
    exact (le_div_iff₀ hγ0).mpr (by linarith)
  have h19 : (1 / 3 : ℝ) ^ 2 ≤ Real.log (2 * (KbarHat : ℝ) / γ) / (2 * (mUB : ℝ)) := by
    rw [show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hsqrt_ge : 1 / 3 ≤ √(Real.log (2 * (KbarHat : ℝ) / γ) / (2 * (mUB : ℝ))) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)).symm.le.trans (Real.sqrt_le_sqrt h19)
  have h3τ : U ≤ 3 * levyRadius U KbarHat mUB γ := by rw [levyRadius_def]; nlinarith
  have hsens : levyHeuristicSens U KbarHat mUB γ = U / (KbarHat : ℝ) := by
    rw [levyHeuristicSens_def, min_eq_right (div_le_div_of_nonneg_right h3τ hK_pos.le)]
  refine ⟨h3τ, hsens, ?_⟩; rw [hsens, laplaceStdDev_def, laplaceStdDev_def,
    show √2 * (2 * (U / (KbarHat : ℝ)) / ε) = 2 * (√2 * (U / (KbarHat : ℝ) / ε)) by ring]
  linarith [show 0 < √2 * (U / (KbarHat : ℝ) / ε) by positivity]

/-- Proposition IV.2 (Levy comparison, `results.tex:229-237`): under user scaling with
`lam ≥ (γ / (2 * K)) * exp(2 * mUB / 9)`, `σ_{f_arr,best}^{(u)} < σ_{f_Levy}^{(u)}`. -/
theorem std_arrayAvgBest_lt_std_levy_userScaled {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε γ : ℝ} (hU : 0 < U) (hε : 0 < ε) (hγ0 : 0 < γ)
    {mUB : ℕ} (hmUB : 0 < mUB) (hle : mUB ≤ maxUserSamples m) (lam : ℕ)
    (hlam_bound : (γ / (2 * (wrapAroundArrayCount m mUB : ℝ))) *
      Real.exp (2 * (mUB : ℝ) / 9) ≤ (lam : ℝ)) :
    let KbarHat := bestFitCount (userScaledCounts lam m) mUB
    U ≤ 3 * levyRadius U KbarHat mUB γ ∧ levyHeuristicSens U KbarHat mUB γ = U / (KbarHat : ℝ) ∧
      laplaceStdDev (U / (KbarHat : ℝ)) ε <
        laplaceStdDev (2 * levyHeuristicSens U KbarHat mUB γ) ε := by
  have hK_pos : (0 : ℝ) < wrapAroundArrayCount m mUB :=
    Nat.cast_pos.mpr (wrapAroundArrayCount_pos hL m hmUB hle)
  have hlam : 0 < lam := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hlam_bound)
  have hprod : (γ / 2) * Real.exp (2 * (mUB : ℝ) / 9) ≤
      (lam : ℝ) * (wrapAroundArrayCount m mUB : ℝ) := by
    have heq : (γ / 2) * Real.exp (2 * (mUB : ℝ) / 9) = (γ / (2 * (wrapAroundArrayCount m mUB :
        ℝ))) * Real.exp (2 * (mUB : ℝ) / 9) * (wrapAroundArrayCount m mUB : ℝ) := by
      field_simp [hK_pos.ne']
    exact heq.trans_le (mul_le_mul_of_nonneg_right hlam_bound hK_pos.le)
  exact std_arrayAvgBest_lt_std_levy_of_bound (bestFitCount_pos (Nat.mul_pos hlam hL)
    (userScaledCounts_pos lam hm) hmUB) hmUB hU hε hγ0 (hprod.trans (by
      exact_mod_cast mul_wrapAroundArrayCount_le_bestFitCount_userScaled lam m hmUB))

/-- Whenever `KbarHat ≥ (γ / 2) * exp(2 * mUB)`, `Levy`'s concentration radius satisfies
`U ≤ τHat`, so the actual Algorithm-3 interval `privateIntervalBounds U τHat μhat` equals `(0, U)`
at every `μhat ∈ [0, U]` and `Array-Averaging` strictly beats `Levy` in Laplace noise standard
deviation (`results.tex:231-237`). -/
lemma std_arrayAvgBest_lt_std_levy_actual_of_bound {KbarHat mUB : ℕ} (hK : 0 < KbarHat)
    (hmUB : 0 < mUB) {U ε γ : ℝ} (hU : 0 < U) (hε : 0 < ε) (hγ0 : 0 < γ)
    (hbound : (γ / 2) * Real.exp (2 * (mUB : ℝ)) ≤ (KbarHat : ℝ)) :
    U ≤ levyRadius U KbarHat mUB γ ∧ ∀ μhat ∈ Set.Icc 0 U,
      let ab := privateIntervalBounds U (levyRadius U KbarHat mUB γ) μhat
      (ab.2 - ab.1) / (KbarHat : ℝ) = U / (KbarHat : ℝ) ∧
        laplaceStdDev (U / (KbarHat : ℝ)) ε <
          laplaceStdDev (2 * ((ab.2 - ab.1) / (KbarHat : ℝ))) ε := by
  have hmUB_pos : (0 : ℝ) < mUB := Nat.cast_pos.mpr hmUB
  have hK_pos : (0 : ℝ) < KbarHat := Nat.cast_pos.mpr hK
  have hlog_ge : 2 * (mUB : ℝ) ≤ Real.log (2 * (KbarHat : ℝ) / γ) := by
    rw [← Real.exp_le_exp, Real.exp_log (div_pos (mul_pos two_pos hK_pos) hγ0)]
    exact (le_div_iff₀ hγ0).mpr (by linarith)
  have hτ : U ≤ levyRadius U KbarHat mUB γ := by
    rw [levyRadius_def]
    exact le_mul_of_one_le_right hU.le
      (Real.one_le_sqrt.mpr ((one_le_div (by positivity)).mpr hlog_ge))
  refine ⟨hτ, fun μhat hμ ↦ ?_⟩
  have hsens : ((privateIntervalBounds U (levyRadius U KbarHat mUB γ) μhat).2 -
      (privateIntervalBounds U (levyRadius U KbarHat mUB γ) μhat).1) / (KbarHat : ℝ) =
      U / (KbarHat : ℝ) :=
    (levyIntervalSens_eq_of_wide (by linarith) (by linarith [hμ.2]) (by linarith [hμ.1]) hK).trans
      (min_eq_right (div_le_div_of_nonneg_right (by linarith) hK_pos.le))
  refine ⟨hsens, ?_⟩
  rw [hsens, laplaceStdDev_def, laplaceStdDev_def,
    show √2 * (2 * (U / (KbarHat : ℝ)) / ε) = 2 * (√2 * (U / (KbarHat : ℝ) / ε)) by ring]
  linarith [show 0 < √2 * (U / (KbarHat : ℝ) / ε) by positivity]

/-- Proposition IV.2 (actual Algorithm-3 Levy comparison, `results.tex:229-237`): under user
scaling with `lam ≥ (γ / (2 * K)) * exp(2 * mUB)`, `U ≤ τHat`, so `σ_{f_arr,best}^{(u)}`
strictly beats `σ_{f_Levy}^{(u)}` across all `μhat ∈ [0, U]` in `privateIntervalBounds`. -/
theorem std_arrayAvgBest_lt_std_levy_actual_userScaled {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε γ : ℝ} (hU : 0 < U) (hε : 0 < ε) (hγ0 : 0 < γ)
    {mUB : ℕ} (hmUB : 0 < mUB) (hle : mUB ≤ maxUserSamples m) (lam : ℕ)
    (hlam_bound : (γ / (2 * (wrapAroundArrayCount m mUB : ℝ))) *
      Real.exp (2 * (mUB : ℝ)) ≤ (lam : ℝ)) :
    let KbarHat := bestFitCount (userScaledCounts lam m) mUB
    U ≤ levyRadius U KbarHat mUB γ ∧ ∀ μhat ∈ Set.Icc 0 U,
      let ab := privateIntervalBounds U (levyRadius U KbarHat mUB γ) μhat
      (ab.2 - ab.1) / (KbarHat : ℝ) = U / (KbarHat : ℝ) ∧
        laplaceStdDev (U / (KbarHat : ℝ)) ε <
          laplaceStdDev (2 * ((ab.2 - ab.1) / (KbarHat : ℝ))) ε := by
  have hK_pos : (0 : ℝ) < wrapAroundArrayCount m mUB :=
    Nat.cast_pos.mpr (wrapAroundArrayCount_pos hL m hmUB hle)
  have hlam : 0 < lam := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hlam_bound)
  have hprod : (γ / 2) * Real.exp (2 * (mUB : ℝ)) ≤
      (lam : ℝ) * (wrapAroundArrayCount m mUB : ℝ) := by
    have heq : (γ / 2) * Real.exp (2 * (mUB : ℝ)) = (γ / (2 * (wrapAroundArrayCount m mUB :
        ℝ))) * Real.exp (2 * (mUB : ℝ)) * (wrapAroundArrayCount m mUB : ℝ) := by
      field_simp [hK_pos.ne']
    exact heq.trans_le (mul_le_mul_of_nonneg_right hlam_bound hK_pos.le)
  exact std_arrayAvgBest_lt_std_levy_actual_of_bound (bestFitCount_pos (Nat.mul_pos hlam hL)
    (userScaledCounts_pos lam hm) hmUB) hmUB hU hε hγ0 (hprod.trans (by
      exact_mod_cast mul_wrapAroundArrayCount_le_bestFitCount_userScaled lam m hmUB))

/-- Product probability space for `K` independent BestFit arrays of lengths `w i` populated with
i.i.d. `truncGaussianLaw μ v U` speed samples (`results.tex:90-97, 238-276`). -/
noncomputable def userScaledArrayMeasure (K : ℕ) (w : Fin K → ℕ) (μ : ℝ) (v : ℝ≥0)
    (U : ℝ) : Measure ((i : Fin K) → Fin (w i) → ℝ) :=
  Measure.pi fun i : Fin K ↦ Measure.pi fun _ : Fin (w i) ↦ truncGaussianLaw μ v U

lemma isProbabilityMeasure_userScaledArrayMeasure (K : ℕ) (w : Fin K → ℕ) (μ : ℝ) (v : ℝ≥0)
    (U : ℝ) : IsProbabilityMeasure (userScaledArrayMeasure K w μ v U) := by
  have _ := isProbabilityMeasure_truncGaussianLaw μ v U; rw [userScaledArrayMeasure]; infer_instance

/-- Empirical mean `\widehat{\overline{A}}_i` of the `i`-th array (`results.tex:243`). -/
noncomputable def arrayMeanRV {K : ℕ} {w : Fin K → ℕ} (i : Fin K)
    (ω : (i : Fin K) → Fin (w i) → ℝ) : ℝ := (∑ j : Fin (w i), ω i j) / (w i : ℝ)

private lemma measurable_arrayMeanRV {K : ℕ} {w : Fin K → ℕ} (i : Fin K) :
    Measurable (arrayMeanRV (w := w) i) :=
  (Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_pi_apply j).comp (measurable_pi_apply i)).div_const _

/-- Empirical lower `(t / K)`-quantile (`t`-th smallest value, 0-indexed `min (t - 1) (K - 1)`). -/
noncomputable def empiricalLowerQuantile {K : ℕ} (hK : 0 < K) (t : ℕ) (x : Fin K → ℝ) : ℝ :=
  TauCeti.orderStatistic ⟨min (t - 1) (K - 1),
    Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hK Nat.zero_lt_one)⟩ x

/-- Empirical upper `(1 - t / K)`-quantile (`t`-th largest value, 0-indexed
`K - 1 - min (t - 1) (K - 1)`). -/
noncomputable def empiricalUpperQuantile {K : ℕ} (hK : 0 < K) (t : ℕ) (x : Fin K → ℝ) : ℝ :=
  TauCeti.orderStatistic ⟨K - 1 - min (t - 1) (K - 1),
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hK Nat.zero_lt_one)⟩ x

lemma arrayMeanRV_atom_prob {K : ℕ} {w : Fin K → ℕ} (i : Fin K) (hwi : 0 < w i)
    (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {U : ℝ} (hU : 0 < U) :
    let P := userScaledArrayMeasure K w μ v U
    P.real {ω | arrayMeanRV i ω = 0} = (gaussianCCDF (μ / √(v : ℝ))) ^ (w i) ∧
    P.real {ω | arrayMeanRV i ω = U} = (gaussianCCDF ((U - μ) / √(v : ℝ))) ^ (w i) := by
  intro P; let ν := truncGaussianLaw μ v U; have _ := isProbabilityMeasure_truncGaussianLaw μ v U
  let μi : Measure (Fin (w i) → ℝ) := Measure.pi fun _ : Fin (w i) ↦ ν
  let f : (Fin (w i) → ℝ) → ℝ := fun x ↦ (∑ j : Fin (w i), x j) / (w i : ℝ)
  have hf_meas : Measurable f :=
    (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j).div_const _
  have hmap : P.map (Function.eval i) = μi :=
    (measurePreserving_eval (fun k : Fin K ↦ Measure.pi fun _ : Fin (w k) ↦ ν) i).map_eq
  have hae : ∀ᵐ x ∂μi, ∀ j : Fin (w i), x j ∈ Set.Icc 0 U := ae_all_iff.mpr fun j ↦
    (measurePreserving_eval (fun _ : Fin (w i) ↦ ν) j).quasiMeasurePreserving.ae
      (truncGaussianLaw_ae_mem_Icc μ v hU.le)
  have hw_pos : (0 : ℝ) < w i := Nat.cast_pos.mpr hwi
  have hpi_real (c : ℝ) : μi.real (Set.univ.pi fun _ ↦ {c}) = (ν.real {c}) ^ (w i) := by
    rw [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow]; rfl
  have h0_ae : {x : Fin (w i) → ℝ | f x = 0} =ᵐ[μi] Set.univ.pi fun _ ↦ {0} := by
    filter_upwards [hae] with x hx
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff, true_implies, f,
      div_eq_zero_iff, hw_pos.ne', or_false]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hx j).1]; simp
  have hU_ae : {x : Fin (w i) → ℝ | f x = U} =ᵐ[μi] Set.univ.pi fun _ ↦ {U} := by
    filter_upwards [hae] with x hx
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff, true_implies, f,
      div_eq_iff hw_pos.ne']
    refine ⟨fun hsum j ↦ ?_, fun hall ↦ by simp [hall, mul_comm]⟩
    have hdiff : ∑ k : Fin (w i), (U - x k) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hsum, mul_comm, sub_self]
    exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      sub_nonneg.mpr (hx k).2).mp hdiff j (Finset.mem_univ j))).symm
  have hpre (c : ℝ) : P.real {ω | arrayMeanRV i ω = c} = μi.real {x | f x = c} := by
    change P.real ((Function.eval i) ⁻¹' {x | f x = c}) = μi.real {x | f x = c}
    rw [← map_measureReal_apply (measurable_pi_apply i) (hf_meas (measurableSet_singleton c)), hmap]
  exact ⟨by rw [hpre 0, measureReal_congr h0_ae, hpi_real 0, truncGaussianLaw_singleton_zero_eq _ hv
      hU], by rw [hpre U, measureReal_congr hU_ae, hpi_real U, truncGaussianLaw_singleton_U_eq _ hv
      hU]⟩

private lemma arrayMeanRV_tail_bounds {K : ℕ} {w : Fin K → ℕ} {mUB : ℕ}
    (hw_pos : ∀ i, 0 < w i) (hw_le : ∀ i, w i ≤ mUB) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {U δ : ℝ} (hU : 0 < U) (hδ0 : 0 < δ) :
    let P := userScaledArrayMeasure K w μ v U
    let p₀ := 1 - gaussianCCDF (μ / √(v : ℝ)) ^ mUB
    let pU := 1 - gaussianCCDF ((U - μ) / √(v : ℝ)) ^ mUB
    0 ≤ p₀ ∧ p₀ < 1 ∧ 0 ≤ pU ∧ pU < 1 ∧
      (∀ i : Fin K, P.real {ω | δ < arrayMeanRV i ω} ≤ p₀) ∧
      (∀ i : Fin K, P.real {ω | arrayMeanRV i ω < U - δ} ≤ pU) := by
  intro P p₀ pU; have _ := isProbabilityMeasure_userScaledArrayMeasure K w μ v U
  have h0p := gaussianCCDF_pos (μ / √(v : ℝ)); have h0l := gaussianCCDF_lt_one (μ / √(v : ℝ))
  have hUp := gaussianCCDF_pos ((U - μ) / √(v : ℝ))
  have hUl := gaussianCCDF_lt_one ((U - μ) / √(v : ℝ))
  refine ⟨sub_nonneg.mpr (pow_le_one₀ h0p.le h0l.le), sub_lt_self 1 (pow_pos h0p mUB),
    sub_nonneg.mpr (pow_le_one₀ hUp.le hUl.le), sub_lt_self 1 (pow_pos hUp mUB),
    fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [show {ω | δ < arrayMeanRV (w := w) i ω} = {ω | arrayMeanRV (w := w) i ω ≤ δ}ᶜ by
        simp only [Set.compl_ofPred, not_le],
      probReal_compl_eq_one_sub (measurableSet_le (measurable_arrayMeanRV i) measurable_const)]
    have hm := measureReal_mono (show {ω | arrayMeanRV (w := w) i ω = 0} ⊆
      {ω | arrayMeanRV (w := w) i ω ≤ δ} from fun _ hω ↦ hω.le.trans hδ0.le) (measure_ne_top P _)
    linarith [(arrayMeanRV_atom_prob i (hw_pos i) μ hv hU).1,
      pow_le_pow_of_le_one h0p.le h0l.le (hw_le i)]
  · rw [show {ω | arrayMeanRV (w := w) i ω < U - δ} = {ω | U - δ ≤ arrayMeanRV (w := w) i ω}ᶜ by
        simp only [Set.compl_ofPred, not_le],
      probReal_compl_eq_one_sub (measurableSet_le measurable_const (measurable_arrayMeanRV i))]
    have hm := measureReal_mono (show {ω | arrayMeanRV (w := w) i ω = U} ⊆
      {ω | U - δ ≤ arrayMeanRV (w := w) i ω} from fun _ (hω : _ = U) ↦ by dsimp; linarith)
      (measure_ne_top P _)
    linarith [(arrayMeanRV_atom_prob i (hw_pos i) μ hv hU).2,
      pow_le_pow_of_le_one hUp.le hUl.le (hw_le i)]

private lemma prob_quantile_outside_Icc_le {K t : ℕ} (hK : 0 < K) (ht1 : 1 ≤ t)
    (ht2 : 2 * t ≤ K) {w : Fin K → ℕ} {mUB : ℕ} (hw_pos : ∀ i, 0 < w i)
    (hw_le : ∀ i, w i ≤ mUB) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {U δ : ℝ} (hU : 0 < U)
    (hδ0 : 0 < δ) :
    let P := userScaledArrayMeasure K w μ v U
    let p₀ := 1 - gaussianCCDF (μ / √(v : ℝ)) ^ mUB
    let pU := 1 - gaussianCCDF ((U - μ) / √(v : ℝ)) ^ mUB
    let a' : ((i : Fin K) → Fin (w i) → ℝ) → ℝ :=
      fun ω ↦ empiricalLowerQuantile hK t (fun i ↦ arrayMeanRV i ω)
    let b' : ((i : Fin K) → Fin (w i) → ℝ) → ℝ :=
      fun ω ↦ empiricalUpperQuantile hK t (fun i ↦ arrayMeanRV i ω)
    P.real {ω | δ < a' ω ∨ b' ω < U - δ} ≤
      (Nat.choose K t : ℝ) * (p₀ ^ (K - t) + pU ^ (K - t)) := by
  intro P p₀ pU a' b'; have _ := isProbabilityMeasure_userScaledArrayMeasure K w μ v U
  have _ := isProbabilityMeasure_truncGaussianLaw μ v U
  have hindep : iIndepFun (fun (i : Fin K) ω ↦ arrayMeanRV (w := w) i ω) P := iIndepFun_pi fun i ↦
    ((Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j).div_const _).aemeasurable
  obtain ⟨_, _, _, _, htail0, htailU⟩ := arrayMeanRV_tail_bounds hw_pos hw_le μ hv hU hδ0
  let fam := (Finset.univ : Finset (Fin K)).powersetCard (K - t)
  have hmem_fam : ∀ (q : Fin K → Prop) [DecidablePred q], K - t ≤ (Finset.univ.filter q).card →
      ∃ S ∈ fam, ∀ i ∈ S, q i := fun q _ hc ↦
    let ⟨S, hSub, hSc⟩ := Finset.exists_subset_card_eq hc
    ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩,
      fun i hi ↦ (Finset.mem_filter.mp (hSub hi)).2⟩
  have hsub_low : {ω | δ < a' ω} ⊆ ⋃ S ∈ fam, ⋂ i ∈ S, {ω | δ < arrayMeanRV (w := w) i ω} := by
    intro ω hω
    have hnot : ¬ (t - 1 < (Finset.univ.filter fun i : Fin K ↦ arrayMeanRV i ω ≤ δ).card) := by
      have := TauCeti.orderStatistic_le_iff ⟨min (t - 1) (K - 1), by omega⟩
        (fun i ↦ arrayMeanRV i ω) δ
      rw [show (⟨min (t - 1) (K - 1), by omega⟩ : Fin K).1 = t - 1 by simp; omega] at this
      exact fun hc ↦ (not_le_of_gt hω) (this.mpr hc)
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
      (p := fun i : Fin K ↦ arrayMeanRV i ω ≤ δ)
    simp only [Finset.card_univ, Fintype.card_fin, not_le] at hpart
    obtain ⟨S, hS, hSi⟩ := hmem_fam (fun i : Fin K ↦ δ < arrayMeanRV i ω) (by omega)
    exact Set.mem_iUnion₂.mpr ⟨S, hS, Set.mem_iInter₂.mpr hSi⟩
  have hsub_upp : {ω | b' ω < U - δ} ⊆
      ⋃ S ∈ fam, ⋂ i ∈ S, {ω | arrayMeanRV (w := w) i ω < U - δ} := by
    intro ω hω
    have hlt : K - t < (Finset.univ.filter fun i : Fin K ↦ arrayMeanRV i ω < U - δ).card := by
      have := TauCeti.orderStatistic_lt_iff ⟨K - 1 - min (t - 1) (K - 1), by omega⟩
        (fun i ↦ arrayMeanRV i ω) (U - δ)
      rw [show (⟨K - 1 - min (t - 1) (K - 1), by omega⟩ : Fin K).1 = K - t by simp; omega] at this
      exact this.mp hω
    obtain ⟨S, hS, hSi⟩ := hmem_fam (fun i : Fin K ↦ arrayMeanRV i ω < U - δ) hlt.le
    exact Set.mem_iUnion₂.mpr ⟨S, hS, Set.mem_iInter₂.mpr hSi⟩
  have hbound (E : Set ℝ) (hE : MeasurableSet E) (p : ℝ)
      (hp : ∀ i : Fin K, P.real (arrayMeanRV (w := w) i ⁻¹' E) ≤ p)
      (A : Set ((i : Fin K) → Fin (w i) → ℝ))
      (hA : A ⊆ ⋃ S ∈ fam, ⋂ i ∈ S, arrayMeanRV (w := w) i ⁻¹' E) :
      P.real A ≤ (Nat.choose K t : ℝ) * p ^ (K - t) := by
    refine (measureReal_mono hA (measure_ne_top P _)).trans
      ((measureReal_biUnion_finset_le fam _).trans ?_)
    have hS : ∀ S ∈ fam, P.real (⋂ i ∈ S, arrayMeanRV (w := w) i ⁻¹' E) ≤ p ^ (K - t) := by
      intro S hS; have hm_eq := hindep.meas_biInter (S := S) (fun i _ ↦ ⟨E, hE, rfl⟩)
      rw [show P.real (⋂ i ∈ S, arrayMeanRV (w := w) i ⁻¹' E) =
        ∏ i ∈ S, P.real (arrayMeanRV (w := w) i ⁻¹' E) by simp [measureReal_def, hm_eq]]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun i _ ↦ hp i).trans_eq
        (by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2])
    exact (Finset.sum_le_sum hS).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_symm (by omega)])
  have hb0 := hbound (Set.Ioi δ) measurableSet_Ioi p₀ htail0 _ hsub_low
  have hbU := hbound (Set.Iio (U - δ)) measurableSet_Iio pU htailU _ hsub_upp
  rw [show {ω | δ < a' ω ∨ b' ω < U - δ} = {ω | δ < a' ω} ∪ {ω | b' ω < U - δ} from rfl]
  exact (measureReal_union_le _ _).trans (by linarith)

private lemma tendsto_choose_mul_pow_sub_zero (t : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Tendsto (fun K : ℕ ↦ (Nat.choose K t : ℝ) * p ^ (K - t)) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨t + 1, fun K hK ↦ by
      dsimp; rw [zero_pow (by omega), mul_zero]⟩)
  · let c : ℝ := -Real.log p; have hc : 0 < c := neg_pos.mpr (Real.log_neg hp_pos hp1)
    have hupper : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ t * p ^ (K - t)) atTop (𝓝 0) := by
      have hscale := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero t).comp
        (Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)).const_mul (c⁻¹ ^ t / p ^ t)
      rw [mul_zero] at hscale
      refine hscale.congr' (Filter.eventually_atTop.mpr ⟨t, fun K hK ↦ ?_⟩)
      have hpow : p ^ (K - t) = p ^ K / p ^ t := by
        rw [eq_div_iff (pow_ne_zero t hp_pos.ne'), ← pow_add, Nat.sub_add_cancel hK]
      have hexp : Real.exp (-(c * (K : ℝ))) = p ^ K := by
        rw [show -(c * (K : ℝ)) = (K : ℝ) * Real.log p by dsimp [c]; ring,
          Real.exp_nat_mul, Real.exp_log hp_pos]
      have hcinv : c⁻¹ ^ t * c ^ t = 1 := by rw [← mul_pow, inv_mul_cancel₀ hc.ne', one_pow]
      dsimp only [Function.comp_def]; rw [hpow, hexp, mul_pow, show c⁻¹ ^ t / p ^ t *
        (c ^ t * (K : ℝ) ^ t * p ^ K) = (c⁻¹ ^ t * c ^ t) * ((K : ℝ) ^ t * (p ^ K / p ^ t)) by
        ring, hcinv, one_mul]
    have hch (K : ℕ) : (Nat.choose K t : ℝ) ≤ (K : ℝ) ^ t := by
      exact_mod_cast ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos t)).trans_eq
        (Nat.descFactorial_eq_factorial_mul_choose K t).symm).trans (Nat.descFactorial_le_pow K t)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ by positivity) fun K ↦ mul_le_mul_of_nonneg_right (hch K) (pow_nonneg hp0 _)

/-- Proposition IV.2 (`results.tex:224-276`): for `\delta \in (0, U/4)` and `\beta > 0`,
there exists `\lambda_0 \ge 1` such that for `\lambda \ge \lambda_0`, `Array-Averaging` beats
`Levy` in Laplace noise standard deviation, and with probability `> 1 - \beta`, the
`(t/\widehat{\overline{K}}, 1 - t/\widehat{\overline{K}})` interquantile interval
(`t = \lceil 2/\varepsilon \rceil`) contains `[\delta, U - \delta]` and satisfies
`\sigma_{f_{\mathrm{arr,best}}}^{(u)} < \sigma_{f_{\mathrm{Quantile}}}^{(u)}`. -/
theorem prop_userScaling_arrayAvg_dominates {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε γ : ℝ} (hU : 0 < U) (hε : 0 < ε) (hγ0 : 0 < γ)
    {mUB : ℕ} (hmUB : 0 < mUB) (hle : mUB ≤ maxUserSamples m) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {δ β : ℝ} (hδ0 : 0 < δ) (hδU : δ < U / 4) (hβ0 : 0 < β) :
    ∃ lam₀ : ℕ, 1 ≤ lam₀ ∧ ∀ lam : ℕ, lam₀ ≤ lam →
      let mHat := userScaledCounts lam m; let KbarHat := bestFitCount mHat mUB
      let D₀ : UserDatabase mHat := fun _ _ ↦ 0
      let w : Fin KbarHat → ℕ := fun i ↦ (bestFitArrays D₀ mUB i).length
      let P := userScaledArrayMeasure KbarHat w μ v U; let t := Nat.ceil (2 / ε)
      ∃ hK : 0 < KbarHat,
        let a' : ((i : Fin KbarHat) → Fin (w i) → ℝ) → ℝ :=
          fun ω ↦ empiricalLowerQuantile hK t (fun i ↦ arrayMeanRV i ω)
        let b' : ((i : Fin KbarHat) → Fin (w i) → ℝ) → ℝ :=
          fun ω ↦ empiricalUpperQuantile hK t (fun i ↦ arrayMeanRV i ω)
        laplaceStdDev (U / (KbarHat : ℝ)) ε <
            laplaceStdDev (2 * levyHeuristicSens U KbarHat mUB γ) ε ∧
          1 - β < P.real {ω | a' ω ≤ δ ∧ U - δ ≤ b' ω ∧
            laplaceStdDev (U / (KbarHat : ℝ)) ε <
              laplaceStdDev (2 * ((b' ω - a' ω) / (KbarHat : ℝ))) ε} := by
  let t : ℕ := Nat.ceil (2 / ε); have ht1 : 1 ≤ t := Nat.one_le_ceil_iff.mpr (div_pos two_pos hε)
  let p₀ : ℝ := 1 - gaussianCCDF (μ / √(v : ℝ)) ^ mUB
  let pU : ℝ := 1 - gaussianCCDF ((U - μ) / √(v : ℝ)) ^ mUB
  have htend : Tendsto (fun K : ℕ ↦ (Nat.choose K t : ℝ) * (p₀ ^ (K - t) + pU ^ (K - t)))
      atTop (𝓝 0) := by
    have ht0 : ∀ x : ℝ, Tendsto (fun K : ℕ ↦ (Nat.choose K t : ℝ) *
        (1 - gaussianCCDF x ^ mUB) ^ (K - t)) atTop (𝓝 0) := fun x ↦
      tendsto_choose_mul_pow_sub_zero t (sub_nonneg.mpr (pow_le_one₀ (gaussianCCDF_pos _).le
        (gaussianCCDF_lt_one _).le)) (sub_lt_self 1 (pow_pos (gaussianCCDF_pos _) mUB))
    simpa [mul_add, add_zero] using (ht0 _).add (ht0 _)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hβ0))
  have hKwrap : 0 < wrapAroundArrayCount m mUB := wrapAroundArrayCount_pos hL m hmUB hle
  let th : ℝ := (γ / (2 * (wrapAroundArrayCount m mUB : ℝ))) * Real.exp (2 * (mUB : ℝ) / 9)
  refine ⟨max 1 (max (Nat.ceil th) (max K₀ (2 * t))), le_max_left _ _, fun lam hlam ↦ ?_⟩
  have hlevy := std_arrayAvgBest_lt_std_levy_userScaled hL hm hU hε hγ0 hmUB hle lam
    ((Nat.le_ceil th).trans (Nat.cast_le.mpr (by omega)))
  let mHat := userScaledCounts lam m; let KbarHat := bestFitCount mHat mUB
  let D₀ : UserDatabase mHat := fun _ _ ↦ 0
  let w : Fin KbarHat → ℕ := fun i ↦ (bestFitArrays D₀ mUB i).length
  let P := userScaledArrayMeasure KbarHat w μ v U
  have _ := isProbabilityMeasure_userScaledArrayMeasure KbarHat w μ v U
  have hK : 0 < KbarHat :=
    bestFitCount_pos (Nat.mul_pos (by omega) hL) (userScaledCounts_pos lam hm) hmUB
  have hK_ge : max K₀ (2 * t) ≤ KbarHat := (show max K₀ (2 * t) ≤ lam * 1 by omega).trans
    ((Nat.mul_le_mul_left lam hKwrap).trans (mul_wrapAroundArrayCount_le_bestFitCount_userScaled
      lam m hmUB))
  refine ⟨hK, hlevy.2.2, ?_⟩
  let a' : ((i : Fin KbarHat) → Fin (w i) → ℝ) → ℝ :=
    fun ω ↦ empiricalLowerQuantile hK t (fun i ↦ arrayMeanRV i ω)
  let b' : ((i : Fin KbarHat) → Fin (w i) → ℝ) → ℝ :=
    fun ω ↦ empiricalUpperQuantile hK t (fun i ↦ arrayMeanRV i ω)
  have hbad_lt : P.real {ω | δ < a' ω ∨ b' ω < U - δ} < β :=
    (prob_quantile_outside_Icc_le hK ht1 ((le_max_right _ _).trans hK_ge)
      (fun i ↦ bestFitArrays_fill_pos D₀ mUB i) (fun i ↦ bestFitArrays_fill_le D₀ mUB i)
      μ hv hU hδ0).trans_lt (hK₀ KbarHat ((le_max_left _ _).trans hK_ge))
  have hm_mean : Measurable fun (ω : (i : Fin KbarHat) → Fin (w i) → ℝ) (i : Fin KbarHat) ↦
      arrayMeanRV i ω := measurable_pi_iff.mpr fun i ↦ measurable_arrayMeanRV i
  have hm_bad : MeasurableSet {ω | δ < a' ω ∨ b' ω < U - δ} :=
    (measurableSet_lt measurable_const ((TauCeti.measurable_orderStatistic _).comp hm_mean)).union
      (measurableSet_lt ((TauCeti.measurable_orderStatistic _).comp hm_mean) measurable_const)
  have hgood_sub : {ω | a' ω ≤ δ ∧ U - δ ≤ b' ω} ⊆ {ω | a' ω ≤ δ ∧ U - δ ≤ b' ω ∧
      laplaceStdDev (U / (KbarHat : ℝ)) ε <
        laplaceStdDev (2 * ((b' ω - a' ω) / (KbarHat : ℝ))) ε} := fun ω ⟨ha, hb⟩ ↦ by
    refine ⟨ha, hb, ?_⟩; rw [laplaceStdDev_def, laplaceStdDev_def]
    have hdiv : U / (KbarHat : ℝ) < 2 * ((b' ω - a' ω) / (KbarHat : ℝ)) := by
      rw [← mul_div_assoc]; exact div_lt_div_of_pos_right (by linarith) (Nat.cast_pos.mpr hK)
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hdiv hε) (Real.sqrt_pos.mpr (by norm_num))
  exact (show 1 - β < P.real {ω | a' ω ≤ δ ∧ U - δ ≤ b' ω} by
    rw [show {ω | a' ω ≤ δ ∧ U - δ ≤ b' ω} = {ω | δ < a' ω ∨ b' ω < U - δ}ᶜ from by
      ext ω; simp [not_or, not_lt], probReal_compl_eq_one_sub hm_bad]; linarith).trans_le
    (measureReal_mono hgood_sub (measure_ne_top P _))

/-- Proposition IV.2 (`results.tex:224-276`, strengthened for actual Algorithm-3 intervals):
for `\delta \in (0, U/4)` and `\beta > 0`, there exists `\lambda_0 \ge 1` such that for
`\lambda \ge \lambda_0`, `Array-Averaging` strictly beats `Levy` both under `levyHeuristicSens`
and for the actual Algorithm-3 interval `privateIntervalBounds U \widehat{\tau} \widehat{\mu}` at
every `\widehat{\mu} \in [0, U]`, and with probability `> 1 - \beta` the
`(t/\widehat{\overline{K}}, 1 - t/\widehat{\overline{K}})` interquantile interval
(`t = \lceil 2/\varepsilon \rceil`) contains `[\delta, U - \delta]` and satisfies
`\sigma_{f_{\mathrm{arr,best}}}^{(u)} < \sigma_{f_{\mathrm{Quantile}}}^{(u)}`. -/
theorem prop_userScaling_arrayAvg_dominates_actual {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε γ : ℝ} (hU : 0 < U) (hε : 0 < ε) (hγ0 : 0 < γ)
    {mUB : ℕ} (hmUB : 0 < mUB) (hle : mUB ≤ maxUserSamples m) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {δ β : ℝ} (hδ0 : 0 < δ) (hδU : δ < U / 4) (hβ0 : 0 < β) :
    ∃ lam₀ : ℕ, 1 ≤ lam₀ ∧ ∀ lam : ℕ, lam₀ ≤ lam →
      let mHat := userScaledCounts lam m; let KbarHat := bestFitCount mHat mUB
      let D₀ : UserDatabase mHat := fun _ _ ↦ 0
      let w : Fin KbarHat → ℕ := fun i ↦ (bestFitArrays D₀ mUB i).length
      let P := userScaledArrayMeasure KbarHat w μ v U; let t := Nat.ceil (2 / ε)
      ∃ hK : 0 < KbarHat,
        let a' : ((i : Fin KbarHat) → Fin (w i) → ℝ) → ℝ :=
          fun ω ↦ empiricalLowerQuantile hK t (fun i ↦ arrayMeanRV i ω)
        let b' : ((i : Fin KbarHat) → Fin (w i) → ℝ) → ℝ :=
          fun ω ↦ empiricalUpperQuantile hK t (fun i ↦ arrayMeanRV i ω)
        laplaceStdDev (U / (KbarHat : ℝ)) ε <
            laplaceStdDev (2 * levyHeuristicSens U KbarHat mUB γ) ε ∧
          (∀ μhat ∈ Set.Icc 0 U,
            let ab := privateIntervalBounds U (levyRadius U KbarHat mUB γ) μhat
            laplaceStdDev (U / (KbarHat : ℝ)) ε <
              laplaceStdDev (2 * ((ab.2 - ab.1) / (KbarHat : ℝ))) ε) ∧
          1 - β < P.real {ω | a' ω ≤ δ ∧ U - δ ≤ b' ω ∧
            laplaceStdDev (U / (KbarHat : ℝ)) ε <
              laplaceStdDev (2 * ((b' ω - a' ω) / (KbarHat : ℝ))) ε} := by
  obtain ⟨lam₁, hlam₁, hdom₁⟩ :=
    prop_userScaling_arrayAvg_dominates hL hm hU hε hγ0 hmUB hle μ hv hδ0 hδU hβ0
  let th : ℝ := (γ / (2 * (wrapAroundArrayCount m mUB : ℝ))) * Real.exp (2 * (mUB : ℝ))
  refine ⟨max lam₁ (Nat.ceil th), le_trans hlam₁ (le_max_left _ _), fun lam hlam ↦ ?_⟩
  obtain ⟨hK, hheur, hquant⟩ := hdom₁ lam ((le_max_left _ _).trans hlam)
  have hact := std_arrayAvgBest_lt_std_levy_actual_userScaled hL hm hU hε hγ0 hmUB hle lam
    ((Nat.le_ceil th).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hlam)))
  exact ⟨hK, hheur, fun μhat hμ ↦ (hact.2 μhat hμ).2, hquant⟩

/-- Source-note witness for `results.tex:238-271`: defining `B` as `[a', b'] ⊆ [δ, U - δ]` does not
imply `U - 2δ ≤ b' - a'` on `Bᶜ`, whereas the repaired event `a' ≤ δ ∧ U - δ ≤ b'` does. -/
theorem not_not_Icc_subset_implies_width_ge {U δ : ℝ} (hδ0 : 0 < δ) (hδU : δ < U / 4) :
    let a' : ℝ := 0; let b' : ℝ := 0
    0 ≤ a' ∧ a' ≤ b' ∧ b' ≤ U ∧ ¬ (Set.Icc a' b' ⊆ Set.Icc δ (U - δ)) ∧
      b' - a' < U - 2 * δ := by
  refine ⟨le_rfl, le_rfl, by linarith, fun hsub ↦ ?_, by linarith⟩
  linarith [(hsub (Set.left_mem_Icc.mpr le_rfl)).1]

lemma width_ge_of_Icc_subset {U δ a' b' : ℝ} (ha : a' ≤ δ) (hb : U - δ ≤ b') :
    Set.Icc δ (U - δ) ⊆ Set.Icc a' b' ∧ U - 2 * δ ≤ b' - a' :=
  ⟨Set.Icc_subset_Icc ha hb, by linarith⟩

end UserScalingDominance

end Papers.arxiv_2401_15906
