module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Arsenteva, Mohamed Amine Benadjaoud,
   Hervé Cardot, "Bootstrap inference for linear regression between variables that are never
   jointly observed: application in in vivo experiments", arXiv:2403.00140 (v1),
   https://arxiv.org/abs/2403.00140. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00140.TwoGroupCounterexampleBase

import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Method-of-Moments Identification, Consistency, and Sampling-Rate Counterexamples

This module constructs genuine-carrier counterexamples demonstrating the necessity of the errata
repairs for `\label{lem:mm_ident}`, and `\label{hyp:sampling_rate}` in
Polina Arsenteva, Mohamed Amine Benadjaoud, and Hervé Cardot, *"Bootstrap inference for linear
regression between variables that are never jointly observed: application in in vivo experiments"*,
`arXiv:2403.00140v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00140.exists_mm_ident_withinGroupCov_counterexample`: counterexample to the
  within-group-only covariate covariance formula in `\label{lem:mm_ident}`.
- `Papers.arxiv_2403_00140.exists_mm_consist_mismatched_proportions_counterexample`:
  counterexample showing inconsistency of `momentSigmaSqEst` under mismatched asymptotic cohort
  proportions in `\label{lem:mm_consist}`.
- `Papers.arxiv_2403_00140.exists_sampling_rate_oscillating_counterexample`: counterexample
  showing failure of asymptotic normality under bounded oscillating sampling ratios in
  `\label{hyp:sampling_rate}`.

## Source correspondence

Source: `Vivo_LR_11-24.tex` (`arXiv:2403.00140v1`).

- `\label{lem:mm_ident}` (`Vivo_LR_11-24.tex:147-153`):
  `exists_mm_ident_withinGroupCov_counterexample`.
- `\label{lem:mm_consist}` (`Vivo_LR_11-24.tex:238-241, 571-573`):
  `exists_mm_consist_mismatched_proportions_counterexample`.
- `\label{hyp:sampling_rate}` (`Vivo_LR_11-24.tex:261-268`):
  `exists_sampling_rate_oscillating_counterexample`.
-/

public section

namespace Papers.arxiv_2403_00140

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal

section MomentVarianceErratumCounterexample

/-- **Counterexample to the within-group covariance formula in `\label{lem:mm_ident}`**:
for a two-group model with constant within-group covariate `X | G = k ≡ μX k` (`μX = ![0, 1]`),
`β = (1, 2)`, and Rademacher noise (`Var[ε; P] = 1`), all standing model, second-moment, and
full-rank hypotheses hold, `Var[ε; P] = sigmaSqFromMoments (Var[Y; P]) (TauCeti.covMatrix
(P.map X)) β`, yet substituting the within-group average `∑ k, groupProb P G k • condCovX P X G k
= 0` gives `Var[Y; P] = 2 ≠ 1 = Var[ε; P]`. -/
theorem exists_mm_ident_withinGroupCov_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → EuclideanSpace ℝ (Fin 1)) (Y : Ω → ℝ) (G : Ω → Fin 2) (ε : Ω → ℝ)
      (β : EuclideanSpace ℝ (Fin 2)),
      IsGroupedLinearModel P X Y G ε β ∧
      MemLp X 2 P ∧ MemLp Y 2 P ∧
      HasFullDesignRank (condMeanX P X G) ∧
      0 < Var[ε; P] ∧
      Var[ε; P] = sigmaSqFromMoments (Var[Y; P]) (TauCeti.covMatrix (P.map X)) β ∧
      Var[ε; P] ≠ sigmaSqFromMoments (Var[Y; P])
        (∑ k : Fin 2, groupProb P G k • condCovX P X G k) β := by
  let μX : Fin 2 → ℝ := ![0, 1]
  let P := twoGroupMeasure (Measure.dirac 0) TauCeti.Probability.rademacherMeasure
  let X := twoGroupX μX; let Y := twoGroupY μX 1 2; let β := joinBeta 1 (WithLp.toLp 2 ![2])
  obtain ⟨hmodel, hX2, hY2, hvar_eq, hmeanX, hRank, _, _, hcov0⟩ := twoGroup_dirac_setup μX
    (by simp [μX]) 1 2 le_rfl (rademacher_memLp 2) TauCeti.Probability.integral_id_rademacherMeasure
  have hvar : Var[twoGroupEps; P] = 1 :=
    hvar_eq.trans TauCeti.Probability.variance_id_rademacherMeasure
  have hident := mm_ident_sigmaSq hmodel hX2
  have hcov_tot : TauCeti.covMatrix (P.map X) 0 0 = 1 / 4 := by
    have hdec := covMatrix_eq_sum_groupProb_condCovX_add_between (P := P) (X := X) (G := twoGroupG)
      (measurable_twoGroupX μX) measurable_twoGroupG
      (fun k ↦ by rw [show P = twoGroupMeasure _ _ from rfl, twoGroupMeasure_group_eq]; norm_num)
      hX2 0 0
    have hint0 : (∫ ω, X ω ∂P) 0 = 1 / 2 := by
      rw [eval_integral_piLp ((hX2.integrable one_le_two).eval_piLp) 0,
        integral_twoGroupX_zero_of_dirac]; simp [μX]
    have hgp (k : Fin 2) : groupProb P twoGroupG k = 1 / 2 := by
      rw [groupProb_apply, Measure.real, show P = twoGroupMeasure _ _ from rfl,
        twoGroupMeasure_group_eq]; norm_num
    have hcov_k (k : Fin 2) : condCovX P X twoGroupG k 0 0 = 0 := by rw [hcov0 k]; rfl
    rw [hdec, Fin.sum_univ_two, Fin.sum_univ_two, hcov_k 0, hcov_k 1, hgp 0, hgp 1, hint0,
      show condMeanX P X twoGroupG = fun k ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k from hmeanX]
    simp [μX]; norm_num
  have hquad_tot : quadFormSymm (TauCeti.covMatrix (P.map X)) (slopeVec β) = 1 := by
    rw [quadFormSymm_fin_one, hcov_tot]; simp [β]; norm_num
  have hVarY : Var[Y; P] = 2 := by
    have h1 := hident; rw [sigmaSqFromMoments_apply, hquad_tot, hvar] at h1; linarith
  have hcov_within : (∑ k : Fin 2, groupProb P twoGroupG k • condCovX P X twoGroupG k) = 0 := by
    rw [Fin.sum_univ_two, hcov0 0, hcov0 1, smul_zero, smul_zero, add_zero]
  have hneq : Var[twoGroupEps; P] ≠ sigmaSqFromMoments (Var[Y; P])
      (∑ k : Fin 2, groupProb P twoGroupG k • condCovX P X twoGroupG k) β := by
    rw [hcov_within, sigmaSqFromMoments_apply, quadFormSymm_fin_one]; simp [hvar, hVarY]
  exact ⟨(Fin 2 × ℝ) × ℝ, inferInstance, P, inferInstance, X, Y, twoGroupG, twoGroupEps, β,
    hmodel, hX2, hY2, hRank, hvar ▸ zero_lt_one, hident, hneq⟩

end MomentVarianceErratumCounterexample

section MismatchedProportionsCounterexample

/-- **Counterexample to `\label{lem:mm_consist}` under mismatched cohort proportions**:
with `PX = Measure.dirac 0`, `Pε = rademacherMeasure`, `μX = ![0, 2]`, `β = (1, 2)`,
`w = uniformGroupWeights 2`, `nx m = ![3 * (m + 1), m + 1]`, and `ny m = ![m + 1, m + 1]`,
`minSampleSize (nx m) (ny m) → ∞`, yet `momentSigmaSqEst` converges a.s. to `2 ≠ 1 = Var[ε; P]`
and therefore fails to converge in probability to `Var[ε; P]`. -/
theorem exists_mm_consist_mismatched_proportions_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Ωs : Type) (_ : MeasurableSpace Ωs) (Ps : Measure Ωs) (_ : IsProbabilityMeasure Ps)
      (X : Ω → EuclideanSpace ℝ (Fin 1)) (Y : Ω → ℝ) (G : Ω → Fin 2) (ε : Ω → ℝ)
      (β : EuclideanSpace ℝ (Fin 2)) (w : Fin 2 → ℝ)
      (Xs : Fin 2 → ℕ → Ωs → EuclideanSpace ℝ (Fin 1)) (Ys : Fin 2 → ℕ → Ωs → ℝ)
      (nx ny : ℕ → Fin 2 → ℕ),
      IsGroupedLinearModel P X Y G ε β ∧
      MemLp X 2 P ∧ MemLp Y 2 P ∧ 0 < Var[ε; P] ∧
      HasFullDesignRank (condMeanX P X G) ∧
      IsProbabilityWeights w ∧
      IsTwoCohortSample P Ps X Y G Xs Ys ∧
      Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop ∧
      ¬ TendstoInMeasure Ps
          (fun m ω ↦ momentSigmaSqEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω))
          atTop (fun _ ↦ Var[ε; P]) := by
  let μX : Fin 2 → ℝ := ![0, 2]
  let P := twoGroupMeasure (Measure.dirac 0) TauCeti.Probability.rademacherMeasure
  let X := twoGroupX μX; let Y := twoGroupY μX 1 2; let β := joinBeta 1 (WithLp.toLp 2 ![2])
  let w : Fin 2 → ℝ := uniformGroupWeights 2
  let nx : ℕ → Fin 2 → ℕ := fun m ↦ ![3 * (m + 1), m + 1]
  let ny : ℕ → Fin 2 → ℕ := fun m ↦ ![m + 1, m + 1]
  obtain ⟨hmodel, hX2, hY2, hvar_eq, _, hRank, hmeanY, hvarY, _⟩ := twoGroup_dirac_setup μX
    (by simp [μX]) 1 2 le_rfl (rademacher_memLp 2) TauCeti.Probability.integral_id_rademacherMeasure
  have hvar : Var[twoGroupEps; P] = 1 :=
    hvar_eq.trans TauCeti.Probability.variance_id_rademacherMeasure
  have hw := uniformGroupWeights_two_isProb
  obtain ⟨Ωs, mΩs, Ps, Xs, Ys, hPs_prob, hsamp⟩ :=
    exists_isTwoCohortSample P X Y twoGroupG twoGroupEps β hmodel
  have hnx_pos : ∀ m k, 0 < nx m k := fun m k ↦ by fin_cases k <;> simp [nx]
  have hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by
      rw [minSampleSize_def, le_min_iff]
      exact ⟨Finset.le_inf' _ _ fun k _ ↦ by fin_cases k <;> simp [nx],
        Finset.le_inf' _ _ fun k _ ↦ by fin_cases k <;> simp [ny]⟩) (tendsto_add_atTop_nat 1)
  have hae_two : ∀ᵐ ω ∂Ps,
      Tendsto (fun m ↦ momentSigmaSqEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω))
        atTop (𝓝 (2 : ℝ)) := by
    filter_upwards [ae_sampleGroupMeanX_and_covX_dirac_zero μX hsamp,
      ae_tendsto_sampleGroupMeanY hmodel (hX2.integrable one_le_two) hsamp hmin,
      ae_tendsto_sampleGroupVarY hmodel hX2 hsamp hmin] with ω hX_c hμY hσY
    have hm (k : Fin 2) : Tendsto (fun m ↦ sampleGroupMeanY (prefixY Ys (ny m) ω) k) atTop
        (𝓝 (1 + 2 * μX k)) := by
      simpa [← hmeanY k] using tendsto_pi_nhds.mp hμY k
    have hv (k : Fin 2) :
        Tendsto (fun m ↦ sampleGroupVarY (prefixY Ys (ny m) ω) k) atTop (𝓝 1) := by
      have hk := tendsto_pi_nhds.mp hσY k
      rwa [show condVarY P Y twoGroupG k = 1 from
        (hvarY k).trans TauCeti.Probability.variance_id_rademacherMeasure] at hk
    have hm0 : Tendsto (fun m ↦ sampleGroupMeanY (prefixY Ys (ny m) ω) 0) atTop (𝓝 1) := by
      simpa [μX] using hm 0
    have hm1 : Tendsto (fun m ↦ sampleGroupMeanY (prefixY Ys (ny m) ω) 1) atTop (𝓝 5) := by
      simpa [μX, show (1 : ℝ) + 2 * 2 = 5 by norm_num] using hm 1
    have hcw (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : Fin 2 → ℕ) (m : ℕ)
        (h0 : (n 0 : ℝ) = a * ((m : ℝ) + 1)) (h1 : (n 1 : ℝ) = b * ((m : ℝ) + 1)) :
        cohortWeights n 0 = a / (a + b) ∧ cohortWeights n 1 = b / (a + b) := by
      have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hab : a + b ≠ 0 := by positivity
      simp only [cohortWeights_apply, totalObs_apply, Fin.sum_univ_two]
      push_cast; rw [h0, h1]
      exact ⟨by field_simp [hm_ne, hab], by field_simp [hm_ne, hab]⟩
    have hvarY_lim : Tendsto (fun m ↦ pooledSampleVarY (prefixY Ys (ny m) ω)) atTop (𝓝 5) := by
      have heq (m : ℕ) : pooledSampleVarY (prefixY Ys (ny m) ω) =
          (1 / 2 : ℝ) * sampleGroupVarY (prefixY Ys (ny m) ω) 0 +
          (1 / 2 : ℝ) * sampleGroupVarY (prefixY Ys (ny m) ω) 1 +
          (1 / 4 : ℝ) * (sampleGroupMeanY (prefixY Ys (ny m) ω) 0 -
            sampleGroupMeanY (prefixY Ys (ny m) ω) 1) ^ 2 := by
        obtain ⟨hc0, hc1⟩ := hcw 1 1 zero_lt_one zero_lt_one (ny m) m (by simp [ny]) (by simp [ny])
        rw [pooledSampleVarY_eq_weightedPopVarY (by simp [totalObs_apply, ny]),
          weightedPopVarY_apply, weightedMean1D_apply, Fin.sum_univ_two, Fin.sum_univ_two,
          Fin.sum_univ_two, hc0, hc1]
        ring
      simp_rw [heq]
      rw [show (5 : ℝ) = (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 + (1 / 4 : ℝ) * (1 - 5) ^ 2 by norm_num]
      exact ((tendsto_const_nhds.mul (hv 0)).add (tendsto_const_nhds.mul (hv 1))).add
        (tendsto_const_nhds.mul ((hm0.sub hm1).pow 2))
    have hcovX_c (m : ℕ) : pooledSampleCovX (prefixX Xs (nx m) ω) 0 0 = 3 / 4 := by
      obtain ⟨hc0, hc1⟩ := hcw 3 1 (by norm_num) zero_lt_one (nx m) m (by simp [nx]) (by simp [nx])
      obtain ⟨hmX, hGX⟩ := hX_c (nx m) (hnx_pos m)
      rw [pooledSampleCovX_eq_weightedPopCovX (by simp [totalObs_apply, nx]),
        weightedPopCovX_apply, hmX, hGX, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
        hc0, hc1]
      simp [μX]; norm_num
    have hslope_lim : Tendsto (fun m ↦ slopeVec (momentBetaEst w (prefixX Xs (nx m) ω)
        (prefixY Ys (ny m) ω)) 0) atTop (𝓝 2) := by
      have heq (m : ℕ) : slopeVec (momentBetaEst w (prefixX Xs (nx m) ω)
          (prefixY Ys (ny m) ω)) 0 = (sampleGroupMeanY (prefixY Ys (ny m) ω) 1 -
            sampleGroupMeanY (prefixY Ys (ny m) ω) 0) / 2 := by
        obtain ⟨hmX, _⟩ := hX_c (nx m) (hnx_pos m)
        rw [momentBetaEst_def, hmX,
          momentMap_fin_one_twoGroup (isProbabilityWeights_iff.mp hw).1 (by simp [μX])]
        simp [μX]
      simp_rw [heq, show (𝓝 (2 : ℝ)) = 𝓝 (((5 : ℝ) - 1) / 2) by norm_num]
      exact (hm1.sub hm0).div_const 2
    have hsig_eq (m : ℕ) : momentSigmaSqEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω) =
        pooledSampleVarY (prefixY Ys (ny m) ω) -
          (slopeVec (momentBetaEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω)) 0) ^ 2 *
            (3 / 4 : ℝ) := by
      rw [momentSigmaSqEst_def, sigmaSqFromMoments_apply, quadFormSymm_fin_one, hcovX_c m]
    simp_rw [hsig_eq]
    rw [show (2 : ℝ) = 5 - 2 ^ 2 * (3 / 4 : ℝ) by norm_num]
    exact hvarY_lim.sub ((hslope_lim.pow 2).mul tendsto_const_nhds)
  have hs := isTwoCohortSample_def P Ps X Y twoGroupG Xs Ys ▸ hsamp
  let S (m : ℕ) (ω : Ωs) : ℝ := momentSigmaSqEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω)
  have htm2 : TendstoInMeasure Ps S atTop (fun _ ↦ (2 : ℝ)) := tendstoInMeasure_of_tendsto_ae
    (fun m ↦ (measurable_momentSigmaSqEst_prefix hs.1 hs.2.1 w (nx m) (ny m)).aestronglyMeasurable)
    hae_two
  refine ⟨(Fin 2 × ℝ) × ℝ, inferInstance, P, inferInstance, Ωs, mΩs, Ps, hPs_prob,
    X, Y, twoGroupG, twoGroupEps, β, w, Xs, Ys, nx, ny, hmodel, hX2, hY2, hvar ▸ zero_lt_one,
    hRank, hw, hsamp, hmin, fun htm1 ↦ ?_⟩
  rw [hvar] at htm1
  have hle (m : ℕ) : (1 : ℝ≥0∞) ≤
      Ps {ω | (1 / 2 : ℝ≥0∞) ≤ edist (S m ω) 2} + Ps {ω | (1 / 2 : ℝ≥0∞) ≤ edist (S m ω) 1} := by
    refine (measure_univ.symm.trans_le (measure_mono fun ω _ ↦ ?_)).trans (measure_union_le _ _)
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have h21 : edist (2 : ℝ) 1 = 1 := by rw [edist_dist, Real.dist_eq]; norm_num
    have hed : (1 : ℝ≥0∞) ≤ edist (S m ω) 2 + edist (S m ω) 1 := by
      rw [← h21, edist_comm _ (2 : ℝ)]; exact edist_triangle _ _ _
    exact (not_le_of_gt (ENNReal.add_halves 1 ▸ ENNReal.add_lt_add hnot.1 hnot.2)) hed
  have hsum0 := (htm2 (1 / 2 : ℝ≥0∞) (by norm_num)).add (htm1 (1 / 2 : ℝ≥0∞) (by norm_num))
  rw [zero_add] at hsum0
  have hbot := ge_of_tendsto' hsum0 hle
  norm_num at hbot

end MismatchedProportionsCounterexample

section SamplingRateOscillatingCounterexample

private lemma tendstoInDistribution_subseq {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ℕ → Ω → E} {Z : Ω' → E} (h : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoInDistribution (fun m ↦ X (φ m)) atTop Z (fun _ ↦ P) P' :=
  ⟨fun m ↦ h.forall_aemeasurable (φ m), h.aemeasurable_limit, h.tendsto.comp hφ⟩

private lemma tendstoInDistribution_ae_congr {Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X Y : ℕ → Ω → E} {Z : Ω' → E} (h : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    (hY : ∀ m, AEMeasurable (Y m) P) (hae : ∀ m, X m =ᵐ[P] Y m) :
    TendstoInDistribution Y atTop Z (fun _ ↦ P) P' :=
  ⟨hY, h.aemeasurable_limit, h.tendsto.congr fun m ↦ Subtype.ext (Measure.map_congr (hae m))⟩

/-- **Counterexample to `\label{hyp:sampling_rate}` under bounded oscillating sampling ratios**:
with `PX = Measure.dirac 0`, `Pε = rademacherMeasure`, `μX = ![0, 1]`, `β = (0, 1)`,
`w = uniformGroupWeights 2`, `nx m = ![m + 1, m + 1]`, and
`ny m = if Even m then ![m + 1, m + 1] else ![2 * (m + 1), 2 * (m + 1)]`, every cohort sample
size diverges and stays within ratio `[1, 2]` of `minSampleSize (nx m) (ny m) = m + 1`, yet the
second coordinate of `√(minSampleSize (nx m) (ny m)) • (momentBetaEst ... - β)` converges to
`gaussianReal 0 2` along even indices and `gaussianReal 0 1` along odd indices, so no limiting
distribution exists. -/
theorem exists_sampling_rate_oscillating_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Ωs : Type) (_ : MeasurableSpace Ωs) (Ps : Measure Ωs) (_ : IsProbabilityMeasure Ps)
      (X : Ω → EuclideanSpace ℝ (Fin 1)) (Y : Ω → ℝ) (G : Ω → Fin 2) (ε : Ω → ℝ)
      (β : EuclideanSpace ℝ (Fin 2)) (w : Fin 2 → ℝ)
      (Xs : Fin 2 → ℕ → Ωs → EuclideanSpace ℝ (Fin 1)) (Ys : Fin 2 → ℕ → Ωs → ℝ)
      (nx ny : ℕ → Fin 2 → ℕ),
      IsGroupedLinearModel P X Y G ε β ∧
      MemLp X 2 P ∧ MemLp Y 2 P ∧ 0 < Var[ε; P] ∧
      HasFullDesignRank (condMeanX P X G) ∧
      IsProbabilityWeights w ∧
      IsTwoCohortSample P Ps X Y G Xs Ys ∧
      Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop ∧
      (∀ m, minSampleSize (nx m) (ny m) = m + 1) ∧
      (∀ m k, (nx m k : ℝ) / (minSampleSize (nx m) (ny m) : ℝ) ∈ Set.Icc 1 2 ∧
        (ny m k : ℝ) / (minSampleSize (nx m) (ny m) : ℝ) ∈ Set.Icc 1 2) ∧
      ¬ ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
          (Z : Ω' → EuclideanSpace ℝ (Fin 2)),
          TendstoInDistribution
            (fun m ω ↦ √(minSampleSize (nx m) (ny m) : ℝ) •
              (momentBetaEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω) - β))
            atTop Z (fun _ ↦ Ps) P' := by
  let μX : Fin 2 → ℝ := ![0, 1]
  let P := twoGroupMeasure (Measure.dirac 0) TauCeti.Probability.rademacherMeasure
  let X := twoGroupX μX; let Y := twoGroupY μX 0 1; let β := joinBeta 0 (WithLp.toLp 2 ![1])
  let w : Fin 2 → ℝ := uniformGroupWeights 2
  let nx : ℕ → Fin 2 → ℕ := fun m ↦ ![m + 1, m + 1]
  let ny : ℕ → Fin 2 → ℕ :=
    fun m ↦ if Even m then ![m + 1, m + 1] else ![2 * (m + 1), 2 * (m + 1)]
  obtain ⟨hmodel, hX2, hY2, hvar_eq, _, hRank, hmeanY, hvarY, _⟩ := twoGroup_dirac_setup μX
    (by simp [μX]) 0 1 le_rfl (rademacher_memLp 2) TauCeti.Probability.integral_id_rademacherMeasure
  have hvar : Var[twoGroupEps; P] = 1 :=
    hvar_eq.trans TauCeti.Probability.variance_id_rademacherMeasure
  have hw := uniformGroupWeights_two_isProb
  obtain ⟨Ωs, mΩs, Ps, Xs, Ys, hPs_prob, hsamp⟩ :=
    exists_isTwoCohortSample P X Y twoGroupG twoGroupEps β hmodel
  have hmin_eq (m : ℕ) : minSampleSize (nx m) (ny m) = m + 1 := by
    rw [minSampleSize_def]
    have hx : Finset.univ.inf' Finset.univ_nonempty (nx m) = m + 1 := le_antisymm
      ((Finset.inf'_le _ (Finset.mem_univ 0)).trans (by simp [nx]))
      (Finset.le_inf' _ _ fun k _ ↦ by fin_cases k <;> simp [nx])
    rw [hx]
    exact min_eq_left (Finset.le_inf' _ _ fun k _ ↦ by
      by_cases hm : Even m <;> fin_cases k <;> simp [ny, hm])
  have hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop := by
    simp_rw [hmin_eq]; exact tendsto_add_atTop_nat 1
  have hratio (m : ℕ) (k : Fin 2) :
      (nx m k : ℝ) / (minSampleSize (nx m) (ny m) : ℝ) ∈ Set.Icc 1 2 ∧
      (ny m k : ℝ) / (minSampleSize (nx m) (ny m) : ℝ) ∈ Set.Icc 1 2 := by
    rw [hmin_eq m]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [Set.mem_Icc, Set.mem_Icc,
      show (nx m k : ℝ) = (m : ℝ) + 1 from by fin_cases k <;> simp [nx],
      Nat.cast_add, Nat.cast_one, div_self hm_pos.ne']
    refine ⟨⟨le_rfl, one_le_two⟩, ?_⟩
    by_cases hm : Even m
    · rw [show (ny m k : ℝ) = (m : ℝ) + 1 from by fin_cases k <;> simp [ny, hm],
        div_self hm_pos.ne']
      exact ⟨le_rfl, one_le_two⟩
    · rw [show (ny m k : ℝ) = 2 * ((m : ℝ) + 1) from by fin_cases k <;> simp [ny, hm],
        mul_div_cancel_right₀ _ hm_pos.ne']
      exact ⟨one_le_two, le_rfl⟩
  refine ⟨(Fin 2 × ℝ) × ℝ, inferInstance, P, inferInstance, Ωs, mΩs, Ps, hPs_prob,
    X, Y, twoGroupG, twoGroupEps, β, w, Xs, Ys, nx, ny, hmodel, hX2, hY2, hvar ▸ zero_lt_one,
    hRank, hw, hsamp, hmin, hmin_eq, hratio, ?_⟩
  rintro ⟨Ω', mΩ', P', hP', Z, hlim⟩
  let u : EuclideanSpace ℝ ((Σ _ : Fin 2, Fin 1) ⊕ Fin 2) :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) ![(-1 : ℝ), 1])
  have hS_psd := posSemidef_jointMeanCovMatrix hmodel hX2
  have hquad_u : u.ofLp ⬝ᵥ (jointMeanCovMatrix P X Y twoGroupG).mulVec u.ofLp = 2 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, jointMeanCovMatrix_inl_inr,
      jointMeanCovMatrix_inr_inr, u, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul,
      Finset.sum_const_zero, zero_add]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [hvarY 0, hvarY 1, TauCeti.Probability.variance_id_rademacherMeasure]; norm_num
  have hU_law : HasLaw (fun z ↦ ⟪z, u⟫_ℝ) (gaussianReal 0 2)
      (multivariateGaussian 0 (jointMeanCovMatrix P X Y twoGroupG)) := by
    have h := hasLaw_inner_right_multivariateGaussian hS_psd
      (HasLaw.id (μ := multivariateGaussian 0 (jointMeanCovMatrix P X Y twoGroupG))) u
    have hv : (⟨u.ofLp ⬝ᵥ (jointMeanCovMatrix P X Y twoGroupG).mulVec u.ofLp,
        hS_psd.dotProduct_mulVec_nonneg u.ofLp⟩ : ℝ≥0) = 2 := by ext; exact hquad_u
    rwa [inner_zero_left, hv] at h
  let U : ℕ → Ωs → ℝ := fun n ω ↦ √(n + 1 : ℝ) *
    (sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω) 1 -
      sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω) 0 - 1)
  have hU_clt : TendstoInDistribution U atTop (fun z ↦ ⟪z, u⟫_ℝ)
      (fun _ ↦ Ps) (multivariateGaussian 0 (jointMeanCovMatrix P X Y twoGroupG)) := by
    have hclt :=
      (sample_groupMeans_tendstoInDistribution_multivariateGaussian hmodel hX2 hsamp
        (HasLaw.id (μ := multivariateGaussian 0
          (jointMeanCovMatrix P X Y twoGroupG)))).continuous_comp
        (g := fun z ↦ ⟪z, u⟫_ℝ) (continuous_id.inner continuous_const)
    rwa [show (fun (n : ℕ) ↦ (fun z ↦ ⟪z, u⟫_ℝ) ∘ fun ω ↦ √(n + 1 : ℝ) •
        (packGroupMeans (sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω))
            (sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω)) -
          packGroupMeans (condMeanX P X twoGroupG) (condMeanY P Y twoGroupG))) = U from by
      funext n ω
      simp only [Function.comp_apply, PiLp.inner_apply, Fintype.sum_sum_type, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, packGroupMeans_inr, RCLike.inner_apply, conj_trivial, u,
        Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Fin.sum_univ_two, hmeanY 0, hmeanY 1]; simp [μX, U]; ring] at hclt
  let D : ℕ → Ωs → ℝ := fun m ω ↦ √(minSampleSize (nx m) (ny m) : ℝ) *
    (momentBetaEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω) 1 - β 1)
  let S : ℕ → Ωs → ℝ := fun m ω ↦ √(m + 1 : ℝ) *
    (sampleGroupMeanY (prefixY Ys (ny m) ω) 1 - sampleGroupMeanY (prefixY Ys (ny m) ω) 0 - 1)
  have hD_lim : TendstoInDistribution D atTop (fun ω' ↦ Z ω' 1) (fun _ ↦ Ps) P' := by
    have hp := hlim.continuous_comp (g := fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
    rwa [show (fun m ↦ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ∘ fun ω ↦
        √(minSampleSize (nx m) (ny m) : ℝ) •
          (momentBetaEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω) - β)) = D from
      funext fun m ↦ funext fun ω ↦ by simp [D, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]] at hp
  have hS_meas (m : ℕ) : AEMeasurable (S m) Ps := by
    have hm := measurable_sampleGroupMeanY_prefix
      (isTwoCohortSample_def P Ps X Y twoGroupG Xs Ys ▸ hsamp).2.1 (ny m)
    exact ((((measurable_pi_apply 1).comp hm).sub ((measurable_pi_apply 0).comp hm)).sub_const
      1).const_mul _ |>.aemeasurable
  have hD_ae_S (m : ℕ) : D m =ᵐ[Ps] S m := by
    filter_upwards [ae_sampleGroupMeanX_and_covX_dirac_zero μX hsamp] with ω hX_c
    obtain ⟨hmX, _⟩ := hX_c (nx m) fun k ↦ by fin_cases k <;> simp [nx]
    have h1eq : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    have hslope : momentBetaEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω) 1 =
        sampleGroupMeanY (prefixY Ys (ny m) ω) 1 - sampleGroupMeanY (prefixY Ys (ny m) ω) 0 := by
      rw [h1eq, ← slopeVec_apply, momentBetaEst_def, hmX,
        momentMap_fin_one_twoGroup (isProbabilityWeights_iff.mp hw).1 (by simp [μX])]
      simp [μX]
    have hβ1 : β 1 = 1 := by rw [h1eq, ← slopeVec_apply]; simp [β]
    simp only [D, S, hmin_eq m, Nat.cast_add, Nat.cast_one, hslope, hβ1]
  have hS_lim := tendstoInDistribution_ae_congr hD_lim hS_meas hD_ae_S
  have hsub_nat (a b : ℕ) (ha : 0 < a) : Tendsto (fun m ↦ a * m + b) atTop atTop :=
    tendsto_atTop_atTop.mpr fun c ↦ ⟨c, fun _ hm ↦ by nlinarith⟩
  have hS_even : TendstoInDistribution (fun m ↦ S (2 * m)) atTop (fun z ↦ ⟪z, u⟫_ℝ)
      (fun _ ↦ Ps) (multivariateGaussian 0 (jointMeanCovMatrix P X Y twoGroupG)) := by
    rw [show (fun m ↦ S (2 * m)) = fun m ↦ U (2 * m) from funext fun m ↦ funext fun ω ↦ by
      have hny : ny (2 * m) = fun _ : Fin 2 ↦ 2 * m + 1 := by ext k; fin_cases k <;> simp [ny]
      dsimp only [S, U]; rw [hny]]
    exact tendstoInDistribution_subseq hU_clt (hsub_nat 2 0 two_pos)
  have hS_odd : TendstoInDistribution (fun m ↦ S (2 * m + 1)) atTop
      (fun z ↦ (√2)⁻¹ * ⟪z, u⟫_ℝ) (fun _ ↦ Ps)
      (multivariateGaussian 0 (jointMeanCovMatrix P X Y twoGroupG)) := by
    have hsub := (tendstoInDistribution_subseq hU_clt (hsub_nat 4 3 (by norm_num))).continuous_comp
      (g := fun r : ℝ ↦ (√2)⁻¹ * r) (continuous_const.mul continuous_id)
    rwa [show (fun n ↦ (fun r : ℝ ↦ (√2)⁻¹ * r) ∘ U (4 * n + 3)) = fun m ↦ S (2 * m + 1) from by
      funext m ω
      have hnot : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
      have hny : ny (2 * m + 1) = fun _ : Fin 2 ↦ (4 * m + 3) + 1 := by
        ext k; fin_cases k <;> simp [ny, hnot] <;> omega
      have hsq : (√2)⁻¹ * √((4 * m + 3 : ℕ) + 1 : ℝ) = √((2 * m + 1 : ℕ) + 1 : ℝ) := by
        have hpos : (0 : ℝ) ≤ (2 * m + 1 : ℕ) + 1 := by positivity
        rw [show ((4 * m + 3 : ℕ) + 1 : ℝ) = 2 * ((2 * m + 1 : ℕ) + 1 : ℝ) by push_cast; ring,
          Real.sqrt_mul zero_le_two, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      dsimp only [Function.comp_apply, U, S]; rw [← mul_assoc, hsq, hny]] at hsub
  have hP2 : (⟨P'.map (fun ω' ↦ Z ω' 1), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨gaussianReal 0 2, inferInstance⟩ :=
    (tendsto_nhds_unique (tendstoInDistribution_subseq hS_lim (hsub_nat 2 0 two_pos)).tendsto
      hS_even.tendsto).trans (Subtype.ext hU_law.map_eq)
  have hlaw1 : HasLaw (fun z ↦ (√2)⁻¹ * ⟪z, u⟫_ℝ) (gaussianReal 0 1)
      (multivariateGaussian 0 (jointMeanCovMatrix P X Y twoGroupG)) := by
    have hg := gaussianReal_const_mul hU_law (√2)⁻¹
    rwa [mul_zero, show NNReal.mk (((√2)⁻¹) ^ 2) (sq_nonneg _) * 2 = 1 from by ext; simp] at hg
  have hP1 : (⟨P'.map (fun ω' ↦ Z ω' 1), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨gaussianReal 0 1, inferInstance⟩ :=
    (tendsto_nhds_unique (tendstoInDistribution_subseq hS_lim (hsub_nat 2 1 two_pos)).tendsto
      hS_odd.tendsto).trans (Subtype.ext hlaw1.map_eq)
  have hcf := congrArg (fun μ : ProbabilityMeasure ℝ ↦ charFun (μ : Measure ℝ) (1 : ℝ))
    (hP2.symm.trans hP1)
  simp only [ProbabilityMeasure.coe_mk, charFun_gaussianReal, Complex.ofReal_one,
    Complex.ofReal_zero, NNReal.coe_ofNat, NNReal.coe_one, Complex.ofReal_ofNat] at hcf
  rw [show (1 : ℂ) * 0 * Complex.I - (2 : ℂ) * 1 ^ 2 / 2 = ((-1 : ℝ) : ℂ) by norm_num,
    show (1 : ℂ) * 0 * Complex.I - (1 : ℂ) * 1 ^ 2 / 2 = ((-1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_exp, ← Complex.ofReal_exp] at hcf
  have hre := Real.exp_injective (Complex.ofReal_injective hcf)
  norm_num at hre

end SamplingRateOscillatingCounterexample

end Papers.arxiv_2403_00140
