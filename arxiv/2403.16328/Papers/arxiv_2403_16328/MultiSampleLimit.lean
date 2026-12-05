module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2403_16328.Basic
public import Papers.arxiv_2403_16328.EigenWeights
public import Papers.arxiv_2403_16328.LocationKernels
public import Papers.arxiv_2403_16328.MultiSampleApprox
public import Papers.arxiv_2403_16328.MultiSampleCov
public import Papers.arxiv_2403_16328.MultiSampleSetup
public import Papers.arxiv_2403_16328.QuadraticForm
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Papers.arxiv_2403_16328.Slutsky
import Papers.arxiv_2403_16328.Tightness
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Multi-Sample Uniform-over-Dimension Limiting Distribution

This module formalizes Theorem of `arXiv:2403.16328` and its specializations to
the null location shift model, the linear difference kernel, and the spatial sign
kernel under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_16328.norm_asympHajekSum_sq_div`,
  `Papers.arxiv_2403_16328.tendstoUniformlyInProb_centeredMultiSampleStat_div_sub`: relation to
  `multiGroupNormSqStatUncentered` and uniform-over-`ι` `L¹` / in-probability equivalence.
* `Papers.arxiv_2403_16328.tendstoUniformlyInDistributionRV_centeredMultiSampleStat`: main
  theorem establishing uniform-over-dimension weak convergence of the normalized
  centered multi-sample statistic to `∑ i, normalizedWeights γ i * W i`.
* `Papers.arxiv_2403_16328.tendstoUniformlyInDistributionRV_multiSampleStat_of_null`,
  `Papers.arxiv_2403_16328.tendstoUniformlyInDistributionRV_multiSampleStat_linearKernel_of_null`,
  `tendstoUniformlyInDistributionRV_multiSampleStat_spatialSignKernel_of_null`:
  specializations under `NullLocationHyp` and the concrete location-test kernels.

## Source correspondence

Formalizes Theorem and the Section `\label{sec:multisample}` discussion of the
linear difference and spatial sign kernels from `arXiv:2403.16328`.

## Formalization Notes

Uniform-over-`p` negligibility of the normalized degenerate Hoeffding remainder requires uniform
boundedness of `E[‖degenerateKernel‖²] / √(2 * ∑ γ_{p,i}²)` (added explicitly here via `M_deg` and
satisfied with `M_deg = 0` for `linearKernel` and `M_deg = 16 / σ_min` for `spatialSignKernel`;
see `TestCounterexamples.lean`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16328

local notation:max "E[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Main Theorem and Kernel Specializations -/

section MainTheoremAndCorollaries

/-- Relating `‖asympHajekSum‖² / √(2 ∑ γ²)` to `multiGroupNormSqStatUncentered`. -/
theorem norm_asympHajekSum_sq_div {p K : ℕ} (nk : Fin K → ℕ) (lam : Fin K → ℝ)
    (ν : Fin K → Measure E[p]) (h : E[p] → E[p] → E[p]) (γ : Fin (K * p) → ℝ)
    (Y : MultiSampleSpace p K nk) :
    ‖asympHajekSum nk lam ν h Y‖ ^ 2 / √(2 * ∑ i : Fin (K * p), γ i ^ 2) =
      multiGroupNormSqStatUncentered nk (hajekSummandVec lam ν h) γ Y := by
  rw [asympHajekSum_def, multiGroupNormSqStatUncentered_def]

/-- Uniform-over-`ι` `L¹` and in-probability equivalence between the normalized centered
multi-sample statistic and `multiGroupNormSqStatUncentered`. -/
theorem tendstoUniformlyInProb_centeredMultiSampleStat_div_sub
    {ι : Type*} {K : ℕ} {d : ι → ℕ} {nk : ℕ → Fin K → ℕ} (hnk : ∀ n k, 0 < nk n k)
    (hn_top : Tendsto (fun n ↦ ∑ r : Fin K, nk n r) atTop atTop)
    {lam : Fin K → ℝ} (hlam_pos : ∀ r, 0 < lam r)
    (hlam_tend : ∀ r : Fin K,
      Tendsto (fun n ↦ (nk n r : ℝ) / ((∑ s : Fin K, nk n s : ℕ) : ℝ)) atTop (𝓝 (lam r)))
    {ν : (p : ι) → (r : Fin K) → Measure E[d p]} [∀ p r, IsProbabilityMeasure (ν p r)]
    {h : (p : ι) → E[d p] → E[d p] → E[d p]}
    (hh_mem4 : ∀ p k l, MemLp (fun z : E[d p] × E[d p] ↦ h p z.1 z.2) 4 ((ν p k).prod (ν p l)))
    (hh_anti : ∀ p, IsAntisymmetricKernel (h p))
    (hcov_ne : ∀ p : ι, multiSampleCovMatrix lam (ν p) (h p) ≠ 0)
    (htail : IsUniformEigenvalueTail (fun p ↦ K * d p)
      (fun p ↦ multiSampleCovEigenvalues lam (ν p) (h p)))
    {M_deg : ℝ} (hdeg : ∀ p k l, k ≠ l →
      ∫ z : E[d p] × E[d p], ‖degenerateKernel (ν p) (h p) k l z.1 z.2‖ ^ 2
        ∂((ν p k).prod (ν p l)) ≤
      M_deg * √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam (ν p) (h p) i) ^ 2)) :
    let γ : (p : ι) → Fin (K * d p) → ℝ := fun p ↦ multiSampleCovEigenvalues lam (ν p) (h p)
    let σ : ι → ℝ := fun p ↦ √(2 * ∑ i : Fin (K * d p), (γ p i) ^ 2)
    (∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p : ι,
      ∫ Y : MultiSampleSpace (d p) K (nk n),
          |centeredMultiSampleStat (nk n) (ν p) (h p) Y / σ p -
            multiGroupNormSqStatUncentered (nk n) (hajekSummandVec lam (ν p) (h p)) (γ p) Y|
        ∂(multiSampleMeasure (nk n) (ν p)) < δ) ∧
    TendstoUniformlyInProb (fun n p ↦ multiSampleMeasure (nk n) (ν p))
      (fun n p Y ↦ centeredMultiSampleStat (nk n) (ν p) (h p) Y / σ p)
      (fun n p Y ↦
        multiGroupNormSqStatUncentered (nk n) (hajekSummandVec lam (ν p) (h p)) (γ p) Y) := by
  simpa only [← norm_asympHajekSum_sq_div] using
    tendstoUniformlyInProb_centeredMultiSampleStat_div_sub_asymp hnk hn_top hlam_pos hlam_tend
      hh_mem4 hh_anti hcov_ne htail hdeg

/-- **Uniform-over-dimension asymptotic distribution of the centered multi-sample kernel
statistic** (`\label{thm:1}` of `arXiv:2403.16328`). -/
theorem tendstoUniformlyInDistributionRV_centeredMultiSampleStat
    {ι : Type*} {K : ℕ} {d : ι → ℕ} {nk : ℕ → Fin K → ℕ} (hnk : ∀ n k, 0 < nk n k)
    (hn_top : Tendsto (fun n ↦ ∑ r : Fin K, nk n r) atTop atTop)
    {lam : Fin K → ℝ} (hlam_pos : ∀ r, 0 < lam r)
    (hlam_tend : ∀ r : Fin K,
      Tendsto (fun n ↦ (nk n r : ℝ) / ((∑ s : Fin K, nk n s : ℕ) : ℝ)) atTop (𝓝 (lam r)))
    {ν : (p : ι) → (r : Fin K) → Measure E[d p]} [∀ p r, IsProbabilityMeasure (ν p r)]
    {h : (p : ι) → E[d p] → E[d p] → E[d p]}
    (hh_mem4 : ∀ p k l, MemLp (fun z : E[d p] × E[d p] ↦ h p z.1 z.2) 4 ((ν p k).prod (ν p l)))
    (hh_anti : ∀ p, IsAntisymmetricKernel (h p))
    (hcov_ne : ∀ p : ι, multiSampleCovMatrix lam (ν p) (h p) ≠ 0)
    {M : ℝ} (hmom4 : ∀ p r i,
      ∫ z, ⟪hajekSummandVec lam (ν p) (h p) r z,
        multiSampleCovEigenbasis lam (ν p) (h p) i⟫ ^ 4 ∂(ν p r) ≤
        M * (multiSampleCovEigenvalues lam (ν p) (h p) i) ^ 2)
    (htail : IsUniformEigenvalueTail (fun p ↦ K * d p)
      (fun p ↦ multiSampleCovEigenvalues lam (ν p) (h p)))
    {M_deg : ℝ} (hdeg : ∀ p k l, k ≠ l →
      ∫ z : E[d p] × E[d p], ‖degenerateKernel (ν p) (h p) k l z.1 z.2‖ ^ 2
        ∂((ν p k).prod (ν p l)) ≤
      M_deg * √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam (ν p) (h p) i) ^ 2)) :
    let γ : (p : ι) → Fin (K * d p) → ℝ := fun p ↦ multiSampleCovEigenvalues lam (ν p) (h p)
    let σ : ι → ℝ := fun p ↦ √(2 * ∑ i : Fin (K * d p), (γ p i) ^ 2)
    TendstoUniformlyInDistributionRV (fun n p ↦ multiSampleMeasure (nk n) (ν p))
      (fun p : ι ↦ Measure.pi fun _ : Fin (K * d p) ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (fun n p Y ↦ centeredMultiSampleStat (nk n) (ν p) (h p) Y / σ p)
      (fun p W ↦ ∑ i : Fin (K * d p), normalizedWeights (γ p) i * W i) := by
  intro γ σ
  have hh_mem2 : ∀ p k l, MemLp (fun z : E[d p] × E[d p] ↦ h p z.1 z.2) 2 ((ν p k).prod (ν p l)) :=
    fun p k l ↦ (hh_mem4 p k l).mono_exponent (by norm_num)
  have hh_int : ∀ p k l, Integrable (fun z : E[d p] × E[d p] ↦ h p z.1 z.2)
      ((ν p k).prod (ν p l)) := fun p k l ↦ (hh_mem2 p k l).integrable one_le_two
  have hγ_nn : ∀ p i, 0 ≤ γ p i := fun p i ↦
    multiSampleCovEigenvalues_nonneg (fun m ↦ (hlam_pos m).le) (hh_mem2 p) i
  have hγ_sum_pos : ∀ p, 0 < ∑ i : Fin (K * d p), (γ p i) ^ 2 := fun p ↦
    sum_sq_multiSampleCovEigenvalues_pos_of_ne_zero (hcov_ne p)
  have hlam_nn : ∀ m, 0 ≤ lam m := fun m ↦ (hlam_pos m).le
  have hΨ4 : ∀ p r, MemLp (hajekSummandVec lam (ν p) (h p) r) 4 (ν p r) := fun p r ↦
    memLp_hajekSummandVec (by norm_num) ENNReal.ofNat_ne_top lam (hh_mem4 p) r
  have hΨ_mean : ∀ p r, ∫ z, hajekSummandVec lam (ν p) (h p) r z ∂(ν p r) = 0 := fun p r ↦
    integral_hajekSummandVec_eq_zero lam (hh_int p) r
  have hcov : ∀ p (k l : Fin (K * d p)),
      ∑ r : Fin K, ∫ z, ⟪hajekSummandVec lam (ν p) (h p) r z,
          multiSampleCovEigenbasis lam (ν p) (h p) k⟫ *
        ⟪hajekSummandVec lam (ν p) (h p) r z,
          multiSampleCovEigenbasis lam (ν p) (h p) l⟫ ∂(ν p r) =
        if k = l then γ p k else 0 := fun p k l ↦
    sum_integral_inner_hajekSummandVec_mul_eq hlam_nn (hh_mem2 p) k l
  have hq_dist := tendstoUniformlyInDistributionRV_multiGroupNormSqStatUncentered
    (tendsto_nk_atTop_of_tendsto_ratio hn_top hlam_pos hlam_tend)
    ν (fun p ↦ hajekSummandVec lam (ν p) (h p))
    (fun p ↦ multiSampleCovEigenbasis lam (ν p) (h p)) γ M hΨ4 hΨ_mean hγ_nn hγ_sum_pos
    hcov hmom4 htail
  have hq_dist' : TendstoUniformlyInDistributionRV (fun n p ↦ multiSampleMeasure (nk n) (ν p))
      (fun p : ι ↦ Measure.pi fun _ : Fin (K * d p) ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (fun n p Y ↦ multiGroupNormSqStatUncentered (nk n) (hajekSummandVec lam (ν p) (h p)) (γ p) Y)
      (fun p W ↦ ∑ i : Fin (K * d p), normalizedWeights (γ p) i * W i) := by
    rw [tendstoUniformlyInDistributionRV_def] at hq_dist ⊢
    simpa only [multiSampleMeasure_def] using hq_dist
  have hX_meas : ∀ n p, AEMeasurable
      (fun Y ↦ centeredMultiSampleStat (nk n) (ν p) (h p) Y / σ p)
      (multiSampleMeasure (nk n) (ν p)) := fun n p ↦
    ((memLp_centeredMultiSampleStat_two (hh_mem4 p)
      (hh_anti p)).aestronglyMeasurable.aemeasurable).div_const (σ p)
  have hY_meas : ∀ n p, AEMeasurable
      (fun Y ↦ multiGroupNormSqStatUncentered (nk n) (hajekSummandVec lam (ν p) (h p)) (γ p) Y)
      (multiSampleMeasure (nk n) (ν p)) := fun n p ↦ by
    have hae : ∀ Y, multiGroupNormSqStatUncentered (nk n)
        (hajekSummandVec lam (ν p) (h p)) (γ p) Y = ‖asympHajekSum (nk n) lam (ν p) (h p) Y‖ ^ 2 /
          σ p := fun Y ↦ (norm_asympHajekSum_sq_div (nk n) lam (ν p) (h p) (γ p) Y).symm
    simp_rw [hae]
    exact (integral_norm_sq_asympHajekSum_eq (hnk n) hlam_nn (hh_mem2 p)).1.div_const
      (σ p) |>.aestronglyMeasurable.aemeasurable
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hlim_meas : ∀ p : ι, AEMeasurable
      (fun W : Fin (K * d p) → ℝ ↦ ∑ i : Fin (K * d p), normalizedWeights (γ p) i * W i)
      (Measure.pi fun _ : Fin (K * d p) ↦ TauCeti.Probability.chiSquaredMeasure 1) := fun p ↦
    (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (measurable_pi_apply i)).aemeasurable
  have htight : IsTightFamilyMeasures (fun p : ι ↦
      (Measure.pi fun _ : Fin (K * d p) ↦ TauCeti.Probability.chiSquaredMeasure 1).map
        (fun W ↦ ∑ i : Fin (K * d p), normalizedWeights (γ p) i * W i)) := by
    simpa only [← weightedChiSqLaw_def] using
      isTightFamilyMeasures_weightedChiSqLaw_of_isUniformEigenvalueTail hγ_nn hγ_sum_pos htail
  have hprob :=
    (tendstoUniformlyInProb_centeredMultiSampleStat_div_sub hnk hn_top hlam_pos hlam_tend
      hh_mem4 hh_anti hcov_ne htail hdeg).2
  exact tendstoUniformlyInDistributionRV_of_tendstoUniformlyInProb_of_isTight
    hX_meas hY_meas hlim_meas htight hq_dist' hprob

/-- **Uniform-over-dimension null asymptotic distribution of the uncentered test statistic**
under `NullLocationHyp (ν₀ p) (a p)`. -/
theorem tendstoUniformlyInDistributionRV_multiSampleStat_of_null
    {ι : Type*} {K : ℕ} {d : ι → ℕ} {nk : ℕ → Fin K → ℕ} (hnk : ∀ n k, 0 < nk n k)
    (hn_top : Tendsto (fun n ↦ ∑ r : Fin K, nk n r) atTop atTop)
    {lam : Fin K → ℝ} (hlam_pos : ∀ r, 0 < lam r)
    (hlam_tend : ∀ r : Fin K,
      Tendsto (fun n ↦ (nk n r : ℝ) / ((∑ s : Fin K, nk n s : ℕ) : ℝ)) atTop (𝓝 (lam r)))
    {ν₀ : (p : ι) → Measure E[d p]} [∀ p, IsProbabilityMeasure (ν₀ p)]
    {a : (p : ι) → Fin K → E[d p]} (ha : ∀ p, NullLocationHyp (ν₀ p) (a p))
    {h : (p : ι) → E[d p] → E[d p] → E[d p]}
    (hh_mem4 : ∀ p k l, MemLp (fun z : E[d p] × E[d p] ↦ h p z.1 z.2) 4
      ((shiftedMeasure (ν₀ p) (a p k)).prod (shiftedMeasure (ν₀ p) (a p l))))
    (hh_anti : ∀ p, IsAntisymmetricKernel (h p))
    (hcov_ne : ∀ p : ι, multiSampleCovMatrix lam (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) (h p) ≠ 0)
    {M : ℝ} (hmom4 : ∀ p r i,
      ∫ z, ⟪hajekSummandVec lam (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) (h p) r z,
        multiSampleCovEigenbasis lam (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) (h p) i⟫ ^ 4
        ∂(shiftedMeasure (ν₀ p) (a p r)) ≤
        M * (multiSampleCovEigenvalues lam (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) (h p) i) ^ 2)
    (htail : IsUniformEigenvalueTail (fun p ↦ K * d p)
      (fun p ↦ multiSampleCovEigenvalues lam (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) (h p)))
    {M_deg : ℝ} (hdeg : ∀ p k l, k ≠ l →
      ∫ z : E[d p] × E[d p],
        ‖degenerateKernel (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) (h p) k l z.1 z.2‖ ^ 2
        ∂((shiftedMeasure (ν₀ p) (a p k)).prod (shiftedMeasure (ν₀ p) (a p l))) ≤
      M_deg * √(2 * ∑ i : Fin (K * d p),
        (multiSampleCovEigenvalues lam (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) (h p) i) ^ 2)) :
    let ν : (p : ι) → Fin K → Measure E[d p] := fun p r ↦ shiftedMeasure (ν₀ p) (a p r)
    let γ : (p : ι) → Fin (K * d p) → ℝ := fun p ↦ multiSampleCovEigenvalues lam (ν p) (h p)
    let σ : ι → ℝ := fun p ↦ √(2 * ∑ i : Fin (K * d p), (γ p i) ^ 2)
    TendstoUniformlyInDistributionRV (fun n p ↦ multiSampleMeasure (nk n) (ν p))
      (fun p : ι ↦ Measure.pi fun _ : Fin (K * d p) ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (fun n p Y ↦ multiSampleStat (nk n) (h p) Y / σ p)
      (fun p W ↦ ∑ i : Fin (K * d p), normalizedWeights (γ p) i * W i) := by
  intro ν γ σ
  have hh_int : ∀ p k l, Integrable (fun z : E[d p] × E[d p] ↦ h p z.1 z.2)
      ((ν p k).prod (ν p l)) := fun p k l ↦ (hh_mem4 p k l).integrable (by norm_num)
  have hmain := tendstoUniformlyInDistributionRV_centeredMultiSampleStat hnk hn_top hlam_pos
    hlam_tend hh_mem4 hh_anti hcov_ne hmom4 htail hdeg
  have hcongr : (fun n p Y ↦ centeredMultiSampleStat (nk n) (ν p) (h p) Y / σ p) =
      (fun n p Y ↦ multiSampleStat (nk n) (h p) Y / σ p) := by
    ext n p Y
    rw [centeredMultiSampleStat_eq_multiSampleStat_of_null (hnk n) (ha p) (hh_int p) (hh_anti p)]
  rw [← hcongr]
  exact hmain

/-- Specialization of Theorem `\label{thm:1}` under `NullLocationHyp` to the
linear difference kernel `linearKernel x y = x - y`, requiring only finite fourth moments on
`ν₀ p` (with `M_deg = 0` automatically since `degenerateKernel = 0`). -/
theorem tendstoUniformlyInDistributionRV_multiSampleStat_linearKernel_of_null
    {ι : Type*} {K : ℕ} {d : ι → ℕ} {nk : ℕ → Fin K → ℕ} (hnk : ∀ n k, 0 < nk n k)
    (hn_top : Tendsto (fun n ↦ ∑ r : Fin K, nk n r) atTop atTop)
    {lam : Fin K → ℝ} (hlam_pos : ∀ r, 0 < lam r)
    (hlam_tend : ∀ r : Fin K,
      Tendsto (fun n ↦ (nk n r : ℝ) / ((∑ s : Fin K, nk n s : ℕ) : ℝ)) atTop (𝓝 (lam r)))
    {ν₀ : (p : ι) → Measure E[d p]} [∀ p, IsProbabilityMeasure (ν₀ p)]
    (h4_id : ∀ p, MemLp id 4 (ν₀ p))
    {a : (p : ι) → Fin K → E[d p]} (ha : ∀ p, NullLocationHyp (ν₀ p) (a p))
    (hcov_ne : ∀ p : ι,
      multiSampleCovMatrix lam (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel ≠ 0)
    {M : ℝ} (hmom4 : ∀ p r i,
      ∫ z, ⟪hajekSummandVec lam (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) linearKernel r z,
        multiSampleCovEigenbasis lam (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) linearKernel i⟫ ^ 4
        ∂(shiftedMeasure (ν₀ p) (a p r)) ≤
        M * (multiSampleCovEigenvalues lam
          (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) linearKernel i) ^ 2)
    (htail : IsUniformEigenvalueTail (fun p ↦ K * d p)
      (fun p ↦ multiSampleCovEigenvalues lam
        (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) linearKernel)) :
    let ν : (p : ι) → Fin K → Measure E[d p] := fun p r ↦ shiftedMeasure (ν₀ p) (a p r)
    let γ : (p : ι) → Fin (K * d p) → ℝ := fun p ↦
      multiSampleCovEigenvalues lam (ν p) linearKernel
    let σ : ι → ℝ := fun p ↦ √(2 * ∑ i : Fin (K * d p), (γ p i) ^ 2)
    TendstoUniformlyInDistributionRV (fun n p ↦ multiSampleMeasure (nk n) (ν p))
      (fun p : ι ↦ Measure.pi fun _ : Fin (K * d p) ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (fun n p Y ↦ multiSampleStat (nk n) linearKernel Y / σ p)
      (fun p W ↦ ∑ i : Fin (K * d p), normalizedWeights (γ p) i * W i) := by
  have hshift4 : ∀ p r, MemLp id 4 (shiftedMeasure (ν₀ p) (a p r)) := fun p r ↦ by
    rw [shiftedMeasure_def, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
    exact (h4_id p).add (memLp_const _)
  have hh_mem4 : ∀ p k l, MemLp (fun z : E[d p] × E[d p] ↦ linearKernel z.1 z.2) 4
      ((shiftedMeasure (ν₀ p) (a p k)).prod (shiftedMeasure (ν₀ p) (a p l))) := fun p k l ↦
    memLp_linearKernel (hshift4 p k) (hshift4 p l)
  have hdeg0 : ∀ p k l, k ≠ l →
      ∫ z : E[d p] × E[d p], ‖degenerateKernel
          (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel k l z.1 z.2‖ ^ 2
        ∂((shiftedMeasure (ν₀ p) (a p k)).prod (shiftedMeasure (ν₀ p) (a p l))) ≤
      0 * √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam
        (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) linearKernel i) ^ 2) := fun p k l _ ↦ by
    have hint_s : ∀ r, Integrable id (shiftedMeasure (ν₀ p) (a p r)) := fun r ↦
      (hshift4 p r).integrable (by norm_num)
    simp_rw [degenerateKernel_linearKernel_eq_zero hint_s k l, norm_zero, zero_pow two_ne_zero,
      integral_zero, zero_mul, le_rfl]
  exact tendstoUniformlyInDistributionRV_multiSampleStat_of_null hnk hn_top hlam_pos hlam_tend
    ha hh_mem4 (fun _ ↦ isAntisymmetricKernel_linearKernel) hcov_ne hmom4 htail hdeg0

/-- Specialization of Theorem `\label{thm:1}` under `NullLocationHyp` to the
spatial sign kernel `spatialSignKernel x y = (x - y) / ‖x - y‖`, requiring no moments on `ν₀ p`
and assuming a positive uniform lower bound `σ_min ≤ √(2 * ∑ γ_{p,i}²)`. -/
theorem tendstoUniformlyInDistributionRV_multiSampleStat_spatialSignKernel_of_null
    {ι : Type*} {K : ℕ} {d : ι → ℕ} {nk : ℕ → Fin K → ℕ} (hnk : ∀ n k, 0 < nk n k)
    (hn_top : Tendsto (fun n ↦ ∑ r : Fin K, nk n r) atTop atTop)
    {lam : Fin K → ℝ} (hlam_pos : ∀ r, 0 < lam r)
    (hlam_tend : ∀ r : Fin K,
      Tendsto (fun n ↦ (nk n r : ℝ) / ((∑ s : Fin K, nk n s : ℕ) : ℝ)) atTop (𝓝 (lam r)))
    {ν₀ : (p : ι) → Measure E[d p]} [∀ p, IsProbabilityMeasure (ν₀ p)]
    {a : (p : ι) → Fin K → E[d p]} (ha : ∀ p, NullLocationHyp (ν₀ p) (a p))
    {σ_min : ℝ} (hσ_min : 0 < σ_min)
    (hσ_lb : ∀ p : ι, σ_min ≤ √(2 * ∑ i : Fin (K * d p),
      (multiSampleCovEigenvalues lam
        (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) spatialSignKernel i) ^ 2))
    {M : ℝ} (hmom4 : ∀ p r i,
      ∫ z, ⟪hajekSummandVec lam (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) spatialSignKernel r z,
        multiSampleCovEigenbasis lam (fun k ↦ shiftedMeasure (ν₀ p) (a p k))
          spatialSignKernel i⟫ ^ 4 ∂(shiftedMeasure (ν₀ p) (a p r)) ≤
        M * (multiSampleCovEigenvalues lam
          (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) spatialSignKernel i) ^ 2)
    (htail : IsUniformEigenvalueTail (fun p ↦ K * d p)
      (fun p ↦ multiSampleCovEigenvalues lam
        (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) spatialSignKernel)) :
    let ν : (p : ι) → Fin K → Measure E[d p] := fun p r ↦ shiftedMeasure (ν₀ p) (a p r)
    let γ : (p : ι) → Fin (K * d p) → ℝ := fun p ↦
      multiSampleCovEigenvalues lam (ν p) spatialSignKernel
    let σ : ι → ℝ := fun p ↦ √(2 * ∑ i : Fin (K * d p), (γ p i) ^ 2)
    TendstoUniformlyInDistributionRV (fun n p ↦ multiSampleMeasure (nk n) (ν p))
      (fun p : ι ↦ Measure.pi fun _ : Fin (K * d p) ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (fun n p Y ↦ multiSampleStat (nk n) spatialSignKernel Y / σ p)
      (fun p W ↦ ∑ i : Fin (K * d p), normalizedWeights (γ p) i * W i) := by
  have hcov_ne : ∀ p : ι,
      multiSampleCovMatrix lam (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) spatialSignKernel ≠ 0 :=
    fun p hzero ↦ by
      have heig : ∀ i, multiSampleCovEigenvalues lam
          (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) spatialSignKernel i = 0 := fun i ↦ by
        have h := toEuclideanLin_multiSampleCovMatrix_eigenbasis lam
          (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) spatialSignKernel i
        rw [hzero, map_zero, LinearMap.zero_apply] at h
        exact (smul_eq_zero.mp h.symm).resolve_right
          ((multiSampleCovEigenbasis lam (fun k ↦ shiftedMeasure (ν₀ p) (a p k))
            spatialSignKernel).orthonormal.ne_zero i)
      have h0 : √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam
          (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) spatialSignKernel i) ^ 2) = 0 := by
        simp [heig]
      linarith [hσ_lb p]
  have hh_mem4 : ∀ p k l, MemLp (fun z : E[d p] × E[d p] ↦ spatialSignKernel z.1 z.2) 4
      ((shiftedMeasure (ν₀ p) (a p k)).prod (shiftedMeasure (ν₀ p) (a p l))) := fun p k l ↦
    memLp_spatialSignKernel _ _ 4
  have hdeg16 : ∀ p k l, k ≠ l →
      ∫ z : E[d p] × E[d p], ‖degenerateKernel
          (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) spatialSignKernel k l z.1 z.2‖ ^ 2
        ∂((shiftedMeasure (ν₀ p) (a p k)).prod (shiftedMeasure (ν₀ p) (a p l))) ≤
      (16 / σ_min) * √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam
        (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) spatialSignKernel i) ^ 2) := fun p k l _ ↦ by
    have h16 := integral_norm_sq_degenerateKernel_spatialSignKernel_le
      (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) k l
    have hle : (16 : ℝ) ≤ (16 / σ_min) * √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam
        (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) spatialSignKernel i) ^ 2) := by
      calc (16 : ℝ) = (16 / σ_min) * σ_min := by field_simp [hσ_min.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (hσ_lb p) (div_nonneg (by norm_num) hσ_min.le)
    exact h16.trans hle
  exact tendstoUniformlyInDistributionRV_multiSampleStat_of_null hnk hn_top hlam_pos hlam_tend
    ha hh_mem4 (fun _ ↦ isAntisymmetricKernel_spatialSignKernel) hcov_ne hmom4 htail hdeg16

end MainTheoremAndCorollaries

/-! ### 2. Joint Non-Vacuity Witness -/

section NonVacuity

private lemma ae_zero_add_one_eq_id {p : ℕ} (μ : Measure E[p]) :
    shiftedMeasure μ 0 = μ := by
  rw [shiftedMeasure_def]; simp

private lemma covMatrix_diagonal_apply {d : ℕ} {δ : Fin d → ℝ} (hδ : ∀ k, 0 ≤ δ k) :
    TauCeti.covMatrix (ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal δ)) =
      Matrix.diagonal δ :=
  TauCeti.Probability.covMatrix_multivariateGaussian 0 (.diagonal hδ)

private noncomputable def twoSampleNonVacBasis (d : ℕ) [NeZero d] :
    OrthonormalBasis (Fin 2 × Fin d) ℝ E[2 * d] :=
  let v : Fin 2 × Fin d → E[2 * d] := fun ⟨r, j⟩ ↦
    stackEquiv 2 d fun k ↦
      (if r = 0 then (√(2 : ℝ))⁻¹ else if k = 0 then (√(2 : ℝ))⁻¹ else -(√(2 : ℝ))⁻¹) •
        EuclideanSpace.basisFun (Fin d) ℝ j
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩
    dsimp only [v]
    rw [inner_stackEquiv]
    simp_rw [real_inner_smul_left, real_inner_smul_right, OrthonormalBasis.inner_eq_ite]
    rw [Fin.sum_univ_two]
    have hsq : (√(2 : ℝ))⁻¹ * (√(2 : ℝ))⁻¹ = 2⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
    fin_cases r₁ <;> fin_cases r₂ <;> by_cases hj : j₁ = j₂ <;> simp [hj, hsq] <;> norm_num
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    have hcard : Fintype.card (Fin 2 × Fin d) = Module.finrank ℝ E[2 * d] := by
      simp [Fintype.card_prod]
    exact (hon.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge
  OrthonormalBasis.mk hon hsp

private example :
    let d : ℕ → ℕ := fun p ↦ p + 1
    let δ : (p : ℕ) → Fin (d p) → ℝ := fun _ k ↦ (2 : ℝ)⁻¹ ^ k.1
    let ν₀ : (p : ℕ) → Measure E[d p] := fun p ↦
      ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal (δ p))
    let nk : ℕ → Fin 2 → ℕ := fun n _ ↦ n + 1
    let lam : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
    let a : (p : ℕ) → Fin 2 → E[d p] := fun _ _ ↦ 0
    (∀ n k, 0 < nk n k) ∧
    Tendsto (fun n ↦ ∑ r : Fin 2, nk n r) atTop atTop ∧
    (∀ r, 0 < lam r) ∧
    (∀ r : Fin 2, Tendsto (fun n ↦ (nk n r : ℝ) / ((∑ s : Fin 2, nk n s : ℕ) : ℝ))
      atTop (𝓝 (lam r))) ∧
    (∀ p, MemLp id 4 (ν₀ p)) ∧
    (∀ p, NullLocationHyp (ν₀ p) (a p)) ∧
    (∀ p, multiSampleCovMatrix lam (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel ≠ 0) ∧
    IsUniformEigenvalueTail (fun p ↦ 2 * d p)
      (fun p ↦ multiSampleCovEigenvalues lam
        (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel) ∧
    (∀ p r i,
      ∫ z, ⟪hajekSummandVec lam (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) linearKernel r z,
        multiSampleCovEigenbasis lam (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) linearKernel i⟫ ^ 4
        ∂(shiftedMeasure (ν₀ p) (a p r)) ≤
        (3 : ℝ) * (multiSampleCovEigenvalues lam
          (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) linearKernel i) ^ 2) ∧
    (let ν : (p : ℕ) → Fin 2 → Measure E[d p] := fun p r ↦ shiftedMeasure (ν₀ p) (a p r)
     let γ : (p : ℕ) → Fin (2 * d p) → ℝ := fun p ↦
       multiSampleCovEigenvalues lam (ν p) linearKernel
     let σ : ℕ → ℝ := fun p ↦ √(2 * ∑ i : Fin (2 * d p), (γ p i) ^ 2)
     TendstoUniformlyInDistributionRV (fun n p ↦ multiSampleMeasure (nk n) (ν p))
       (fun p : ℕ ↦ Measure.pi fun _ : Fin (2 * d p) ↦ TauCeti.Probability.chiSquaredMeasure 1)
       (fun n p Y ↦ multiSampleStat (nk n) linearKernel Y / σ p)
       (fun p W ↦ ∑ i : Fin (2 * d p), normalizedWeights (γ p) i * W i)) := by
  intro d δ ν₀ nk lam a
  have hnk_pos : ∀ n k, 0 < nk n k := fun _ _ ↦ Nat.succ_pos _
  have hn_top : Tendsto (fun n ↦ ∑ r : Fin 2, nk n r) atTop atTop := by
    simp_rw [Fin.sum_univ_two, nk]
    exact tendsto_atTop_mono (fun n ↦ by omega : ∀ n : ℕ, n + 1 ≤ (n + 1) + (n + 1))
      (tendsto_add_atTop_nat 1)
  have hlam_pos : ∀ r, 0 < lam r := fun _ ↦ by norm_num [lam]
  have hlam_tend : ∀ r : Fin 2,
      Tendsto (fun n ↦ (nk n r : ℝ) / ((∑ s : Fin 2, nk n s : ℕ) : ℝ)) atTop (𝓝 (lam r)) :=
    fun r ↦ by
      have heq : (fun n : ℕ ↦ (nk n r : ℝ) / ((∑ s : Fin 2, nk n s : ℕ) : ℝ)) =
          fun _ ↦ lam r := by
        ext n
        simp only [nk, lam, Fin.sum_univ_two]
        push_cast
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        field_simp [hpos.ne']
        ring
      rw [heq]
      exact tendsto_const_nhds
  have hδ_nn : ∀ p k, 0 ≤ δ p k := fun _ _ ↦ by positivity
  have h4 : ∀ p, MemLp id 4 (ν₀ p) := fun p ↦ IsGaussian.memLp_id (ν₀ p) 4 (by simp)
  have hmean : ∀ p, ∫ z, z ∂(ν₀ p) = 0 := fun _ ↦ integral_id_multivariateGaussian
  have hshift0 : ∀ p r, shiftedMeasure (ν₀ p) (a p r) = ν₀ p := fun p r ↦
    ae_zero_add_one_eq_id (ν₀ p)
  have hnull : ∀ p, NullLocationHyp (ν₀ p) (a p) := fun p ↦ by
    rw [nullLocationHyp_def]; intro _ _; rfl
  have hcov_diag : ∀ p, TauCeti.covMatrix (ν₀ p) = Matrix.diagonal (δ p) := fun p ↦
    covMatrix_diagonal_apply (hδ_nn p)
  have hcov_blk : ∀ p (k₁ k₂ : Fin 2),
      multiSampleCovBlock lam (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel k₁ k₂ =
        ((if k₁ = k₂ then (1 : ℝ) else 0) - 2⁻¹) • Matrix.diagonal (δ p) := by
    intro p k₁ k₂
    rw [multiSampleCovBlock_def]
    simp only [hshift0]
    have hkern : ∀ i j k : Fin 2, kernelCovBlock (fun _ ↦ ν₀ p) linearKernel i j k =
        Matrix.diagonal (δ p) := fun i j k ↦ by
      rw [← hcov_diag p]
      ext u v; rw [kernelCovBlock_apply, TauCeti.covMatrix_apply]
      have hid : ∀ m z, condKernelRight (fun _ ↦ ν₀ p) linearKernel m k z = -z := fun m z ↦ by
        rw [condKernelRight_linearKernel (fun _ ↦ (h4 p).integrable (by norm_num)) m k z,
          hmean p, sub_zero]
      simp_rw [hid]
      have hid_neg : ∀ z : E[d p], (-z) u * (-z) v = z u * z v := fun z ↦ by
        simp [PiLp.neg_apply]
      simp_rw [hid_neg]
      have hzu : ∫ w : E[d p], w u ∂(ν₀ p) = 0 := by
        have hv := eval_integral_piLp (fun r ↦ ((h4 p).integrable (by norm_num)).eval_piLp r) u
        change (∫ w : E[d p], w ∂(ν₀ p)) u = ∫ w : E[d p], w u ∂(ν₀ p) at hv
        rw [← hv, hmean p, PiLp.zero_apply]
      have hzv : ∫ w : E[d p], w v ∂(ν₀ p) = 0 := by
        have hv := eval_integral_piLp (fun r ↦ ((h4 p).integrable (by norm_num)).eval_piLp r) v
        change (∫ w : E[d p], w ∂(ν₀ p)) v = ∫ w : E[d p], w v ∂(ν₀ p) at hv
        rw [← hv, hmean p, PiLp.zero_apply]
      have hcov_uv := covariance_eq_sub (((h4 p).mono_exponent (by norm_num)).eval_piLp u)
        (((h4 p).mono_exponent (by norm_num)).eval_piLp v)
      change cov[fun w : E[d p] ↦ w u, fun w : E[d p] ↦ w v; ν₀ p] =
        ∫ w : E[d p], w u * w v ∂(ν₀ p) - (∫ w : E[d p], w u ∂(ν₀ p)) *
          ∫ w : E[d p], w v ∂(ν₀ p) at hcov_uv
      rw [hcov_uv, hzu, hzv, mul_zero, sub_zero]
    simp_rw [hkern]
    have hlam2 : ∑ l : Fin 2, lam l • (Matrix.diagonal (δ p) - Matrix.diagonal (δ p) -
        Matrix.diagonal (δ p)) = (-1 : ℝ) • Matrix.diagonal (δ p) := by
      simp only [sub_self, zero_sub, smul_neg, Fin.sum_univ_two, lam]
      ext u v
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply]
      ring
    have hsqrt_lam : √(lam k₁ * lam k₂) = 2⁻¹ := by
      dsimp only [lam]
      rw [← sq, Real.sqrt_sq (by norm_num)]
    have hlam_sq : ∑ l₁ : Fin 2, ∑ l₂ : Fin 2, (lam l₁ * lam l₂) • Matrix.diagonal (δ p) =
        Matrix.diagonal (δ p) := by
      simp only [Fin.sum_univ_two, lam]
      ext u v
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
      ring
    rw [hlam2, hsqrt_lam, smul_smul]
    by_cases h12 : k₁ = k₂
    · simp only [h12, ↓reduceIte, hlam_sq]
      ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
      split_ifs <;> ring
    · simp only [h12, ↓reduceIte, add_zero]
      ext u v; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
      split_ifs <;> ring
  have hcov_ne : ∀ p : ℕ,
      multiSampleCovMatrix lam (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel ≠ 0 := by
    intro p hzero
    have hent := congrFun (congrFun hzero (finProdFinEquiv (0, 0))) (finProdFinEquiv (0, 0))
    rw [multiSampleCovMatrix_finProdFinEquiv, hcov_blk p 0 0] at hent
    norm_num [Matrix.diagonal_apply, δ] at hent
  have htail : IsUniformEigenvalueTail (fun p ↦ 2 * d p)
      (fun p ↦ multiSampleCovEigenvalues lam
        (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel) := by
    have hsorted_eq : ∀ p : ℕ,
        multiSampleCovEigenvalues lam (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel =
          fun m : Fin (2 * d p) ↦ if hm : m.1 < d p then δ p ⟨m.1, hm⟩ else 0 := by
      intro p
      have _ : NeZero (d p) := ⟨Nat.succ_ne_zero p⟩
      let γ := multiSampleCovEigenvalues lam (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel
      let targetF : Fin (2 * d p) → ℝ := fun m ↦ if hm : m.1 < d p then δ p ⟨m.1, hm⟩ else 0
      let T : E[2 * d p] →ₗ[ℝ] E[2 * d p] :=
        (multiSampleCovMatrix lam (fun r ↦ shiftedMeasure (ν₀ p) (a p r))
          linearKernel).toEuclideanLin
      have hT_symm : T.IsSymmetric :=
        Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_multiSampleCovMatrix _ _ _)
      let b0 := twoSampleNonVacBasis (d p)
      let f0 : Fin 2 × Fin (d p) → ℝ := fun rj ↦ if rj.1 = 0 then 0 else δ p rj.2
      have hT_b0 : ∀ rj : Fin 2 × Fin (d p), T (b0 rj) = f0 rj • b0 rj := by
        rintro ⟨r, j⟩
        apply PiLp.ext; intro idx
        rw [← finProdFinEquiv.apply_symm_apply idx]
        rcases finProdFinEquiv.symm idx with ⟨k, u⟩
        have hT_apply : T (b0 (r, j)) (finProdFinEquiv (k, u)) =
            ∑ l : Fin 2, ∑ v : Fin (d p),
              multiSampleCovBlock lam (fun s ↦ shiftedMeasure (ν₀ p) (a p s)) linearKernel k l u v *
                b0 (r, j) (finProdFinEquiv (l, v)) := by
          dsimp only [T]
          rw [Matrix.toLpLin_apply]
          change ∑ idx₂ : Fin (2 * d p), multiSampleCovMatrix lam _ linearKernel
            (finProdFinEquiv (k, u)) idx₂ * b0 (r, j) idx₂ = _
          rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun v _ ↦ by
            rw [multiSampleCovMatrix_finProdFinEquiv]
        have hb0_apply : ∀ (k' : Fin 2) (u' : Fin (d p)),
            b0 (r, j) (finProdFinEquiv (k', u')) =
              (if r = 0 then (√(2 : ℝ))⁻¹ else if k' = 0 then (√(2 : ℝ))⁻¹
                else -(√(2 : ℝ))⁻¹) * (if u' = j then 1 else 0) := fun k' u' ↦ by
          dsimp only [b0, twoSampleNonVacBasis]
          rw [OrthonormalBasis.coe_mk, stackEquiv_apply_finProdFinEquiv, PiLp.smul_apply,
            smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.single_apply]
        rw [hT_apply, PiLp.smul_apply, smul_eq_mul, hb0_apply k u]
        simp_rw [hcov_blk, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, hb0_apply]
        have hsum_v : ∀ l : Fin 2,
            (∑ v : Fin (d p),
              (((if k = l then (1 : ℝ) else 0) - 2⁻¹) * (if u = v then δ p u else 0)) *
                ((if r = 0 then (√(2 : ℝ))⁻¹ else if l = 0 then (√(2 : ℝ))⁻¹
                  else -(√(2 : ℝ))⁻¹) * (if v = j then 1 else 0))) =
            ((if k = l then (1 : ℝ) else 0) - 2⁻¹) *
              (if r = 0 then (√(2 : ℝ))⁻¹ else if l = 0 then (√(2 : ℝ))⁻¹ else -(√(2 : ℝ))⁻¹) *
              (if u = j then δ p u else 0) := fun l ↦ by
          by_cases huj : u = j
          · subst huj
            rw [Finset.sum_eq_single u (fun v _ hvu ↦ by simp [hvu.symm]) (by simp)]
            simp [mul_assoc, mul_comm]
          · simp only [huj, ↓reduceIte, mul_zero]
            refine Finset.sum_eq_zero fun v _ ↦ ?_
            by_cases huv : u = v
            · subst huv; simp [huj]
            · simp [huv]
        simp_rw [hsum_v, Fin.sum_univ_two]
        fin_cases r <;> fin_cases k <;> dsimp only [f0] <;>
          simp only [Fin.reduceEq, ↓reduceIte] <;>
          by_cases hju : u = j <;> simp [hju, δ] <;> ring
      let b1 := b0.reindex finProdFinEquiv
      let f1 : Fin (2 * d p) → ℝ := fun idx ↦ f0 (finProdFinEquiv.symm idx)
      have hT_b1 : ∀ idx, T (b1 idx) = f1 idx • b1 idx := fun idx ↦ by
        simpa [b1, f1] using hT_b0 (finProdFinEquiv.symm idx)
      have hchar : T.charpoly = ∏ idx : Fin (2 * d p), (Polynomial.X - Polynomial.C (f1 idx)) := by
        have hmat : LinearMap.toMatrix b1.toBasis b1.toBasis T = Matrix.diagonal f1 := by
          ext i j
          rw [LinearMap.toMatrix_apply]
          have hb1j : T (b1.toBasis j) = f1 j • b1.toBasis j := by
            simpa only [OrthonormalBasis.coe_toBasis] using hT_b1 j
          rw [hb1j, map_smul, Finsupp.smul_apply, smul_eq_mul, b1.toBasis.repr_self,
            Finsupp.single_apply, Matrix.diagonal_apply]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        rw [← LinearMap.charpoly_toMatrix T b1.toBasis, hmat, Matrix.charpoly_diagonal]
      have hroots : Multiset.map γ Finset.univ.val = Multiset.map f1 Finset.univ.val := by
        have hr1 : T.charpoly.roots = Multiset.map γ Finset.univ.val := by
          simpa [γ, multiSampleCovEigenvalues_def, T, RCLike.ofReal_real_eq_id] using
            hT_symm.roots_charpoly_eq_eigenvalues finrank_euclideanSpace_fin
        have hr2 : T.charpoly.roots = Multiset.map f1 Finset.univ.val := by
          rw [hchar, Polynomial.roots_prod]
          · simp
          · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
        exact hr1.symm.trans hr2
      have hant_f : Antitone targetF := fun a b hab ↦ by
        dsimp only [targetF]
        by_cases ha : a.1 < d p <;> by_cases hb : b.1 < d p
        · simp only [dite_eq_left_iff.mpr fun h ↦ absurd ha h,
            dite_eq_left_iff.mpr fun h ↦ absurd hb h, δ]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Fin.le_def.mp hab)
        · simp only [dite_eq_left_iff.mpr fun h ↦ absurd ha h,
            dite_eq_right_iff.mpr fun h ↦ absurd h hb, δ]
          positivity
        · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hab) hb) ha
        · simp only [dite_eq_right_iff.mpr fun h ↦ absurd h ha,
            dite_eq_right_iff.mpr fun h ↦ absurd h hb, le_rfl]
      have hperm_list : List.Perm (List.ofFn γ) (List.ofFn targetF) := by
        let g : Fin (2 * d p) → Fin 2 × Fin (d p) := fun m ↦
          if hm : m.1 < d p then (1, ⟨m.1, hm⟩) else (0, ⟨m.1 - d p, by omega⟩)
        have hg_inj : Function.Injective g := fun a b hab ↦ by
          dsimp only [g] at hab
          split_ifs at hab with ha hb hb <;> simp only [Prod.mk.injEq, Fin.ext_iff] at hab
          · exact Fin.ext hab.2
          · simp at hab
          · simp at hab
          · exact Fin.ext (by omega)
        let e2 : Fin (2 * d p) ≃ Fin 2 × Fin (d p) :=
          Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
            ⟨hg_inj, by simp [Fintype.card_prod]⟩)
        have hf_eq : ∀ m, f0 (e2 m) = targetF m := fun m ↦ by
          change f0 (g m) = targetF m
          dsimp only [f0, g, targetF]
          by_cases hm : m.1 < d p <;> simp [hm]
        rw [← Multiset.coe_eq_coe, List.ofFn_eq_map, List.ofFn_eq_map, ← Multiset.map_coe,
          ← Multiset.map_coe]
        change Multiset.map γ Finset.univ.val = Multiset.map targetF Finset.univ.val
        rw [hroots]
        have heq_f1 : Multiset.map f1 Finset.univ.val =
            Multiset.map (fun m ↦ f0 (e2 m)) Finset.univ.val := by
          let σ : Fin (2 * d p) ≃ Fin (2 * d p) := finProdFinEquiv.symm.trans e2.symm
          have huniv : Finset.univ.map σ.toEmbedding = Finset.univ := Finset.map_univ_equiv σ
          calc Multiset.map f1 Finset.univ.val
            _ = Multiset.map ((fun m ↦ f0 (e2 m)) ∘ σ) Finset.univ.val := by
                refine congrArg (Multiset.map · Finset.univ.val) (funext fun m ↦ ?_)
                simp [f1, σ]
            _ = Multiset.map (fun m ↦ f0 (e2 m)) (Multiset.map σ Finset.univ.val) :=
                (Multiset.map_map _ _ _).symm
            _ = Multiset.map (fun m ↦ f0 (e2 m)) Finset.univ.val := by
                congr 1; exact congrArg Finset.val huniv
        rw [heq_f1]
        exact congrArg (Multiset.map · Finset.univ.val) (funext hf_eq)
      have hant_γ : Antitone γ := multiSampleCovEigenvalues_antitone _ _ _
      have hp₁ : (List.ofFn γ).Pairwise (· ≥ ·) :=
        List.sortedGE_iff_pairwise.mp hant_γ.sortedGE_ofFn
      have hp₂ : (List.ofFn targetF).Pairwise (· ≥ ·) :=
        List.sortedGE_iff_pairwise.mp hant_f.sortedGE_ofFn
      have heq_list : List.ofFn γ = List.ofFn targetF :=
        hperm_list.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁) hp₁ hp₂
      exact List.ofFn_inj.mp heq_list
    refine isUniformEigenvalueTail_of_le_summable (ρ := fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k)
      (by simpa only [one_div] using summable_geometric_two) fun p k ↦ ?_
    have hsum1 : 1 ≤ ∑ j : Fin (2 * d p),
        (multiSampleCovEigenvalues lam (fun r ↦ shiftedMeasure (ν₀ p) (a p r))
          linearKernel j) ^ 2 := by
      have hk0 : (0 : Fin (2 * d p)).1 < d p := by dsimp [d]; omega
      have h0 : multiSampleCovEigenvalues lam (fun r ↦ shiftedMeasure (ν₀ p) (a p r))
          linearKernel 0 = 1 := by
        rw [hsorted_eq p]
        simp [δ]
      calc (1 : ℝ) = (multiSampleCovEigenvalues lam
          (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel 0) ^ 2 := by rw [h0, one_pow]
        _ ≤ _ := Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
    refine (div_le_self (multiSampleCovEigenvalues_nonneg (fun r ↦ (hlam_pos r).le)
      (fun r s ↦ memLp_linearKernel
        (by rw [hshift0 p r]; exact (h4 p).mono_exponent (by norm_num))
        (by rw [hshift0 p s]; exact (h4 p).mono_exponent (by norm_num))) k)
      (Real.one_le_sqrt.mpr hsum1)).trans ?_
    rw [hsorted_eq p]
    dsimp only
    split_ifs with hlt
    · rfl
    · positivity
  have hmom4 : ∀ p r i,
      ∫ z, ⟪hajekSummandVec lam (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) linearKernel r z,
        multiSampleCovEigenbasis lam (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) linearKernel i⟫ ^ 4
        ∂(shiftedMeasure (ν₀ p) (a p r)) ≤
        (3 : ℝ) * (multiSampleCovEigenvalues lam
          (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) linearKernel i) ^ 2 := by
    intro p r i
    let νp : Fin 2 → Measure E[d p] := fun k ↦ shiftedMeasure (ν₀ p) (a p k)
    let b := multiSampleCovEigenbasis lam νp linearKernel i
    let u := (stackEquiv 2 (d p)).symm b
    let c : Fin 2 → ℝ := fun k ↦ if k = r then (2⁻¹ : ℝ) else -(2⁻¹ : ℝ)
    let w : E[d p] := ∑ k : Fin 2, c k • u k
    let L : StrongDual ℝ E[d p] := innerSL ℝ w
    have hint_p : ∀ k, Integrable id (νp k) := fun k ↦ by
      rw [show νp k = ν₀ p from hshift0 p k]
      exact (h4 p).integrable (by norm_num)
    have hcond : ∀ m k z, condKernelRight νp linearKernel m k z = -z := fun m k z ↦ by
      rw [condKernelRight_linearKernel hint_p m k z,
        show νp k = ν₀ p from hshift0 p k, hmean p, sub_zero]
    have hblk : ∀ k z, hajekSummandBlock lam νp linearKernel r z k = c k • z := fun k z ↦ by
      rw [hajekSummandBlock_def]
      simp_rw [hcond, Fin.sum_univ_two, lam, c]
      have hsqrt : √((2 : ℝ)⁻¹ * 2⁻¹) = 2⁻¹ := by rw [← sq, Real.sqrt_sq (by norm_num)]
      fin_cases r <;> fin_cases k <;> simp [hsqrt]
    have hL : ∀ z, ⟪hajekSummandVec lam νp linearKernel r z, b⟫ = L z := fun z ↦ by
      rw [hajekSummandVec_def, show b = stackEquiv 2 (d p) u from
        ((stackEquiv 2 (d p)).apply_symm_apply b).symm, inner_stackEquiv]
      simp_rw [hblk, real_inner_smul_left]
      dsimp only [L, w]
      rw [show (innerSL ℝ (∑ k : Fin 2, c k • u k)) z = ⟪∑ k : Fin 2, c k • u k, z⟫ from rfl,
        real_inner_comm, inner_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_right]
    have h4_eq : ∫ z, L z ^ 4 ∂(ν₀ p) = (∫ z, L z ^ 2 ∂(ν₀ p)) ^ 2 * 3 := by
      have hmom := ProbabilityTheory.IsGaussian.integral_pow_two_mul_sub_dual (ν₀ p) L 2
      have hmean_id : (ν₀ p)[id] = 0 := hmean p
      have h3 : (Nat.doubleFactorial (2 * 2 - 1) : ℝ) = 3 := by
        norm_num [Nat.doubleFactorial]
      simp only [hmean_id, sub_zero, show (2 * 2 : ℕ) = 4 from rfl, h3] at hmom
      have hcov_eq : covarianceBilinDual (ν₀ p) L L = ∫ z, L z ^ 2 ∂(ν₀ p) := by
        rw [covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id,
          variance_eq_sub (IsGaussian.memLp_dual (ν₀ p) L 2 (by simp)),
          show ∫ z, L z ∂(ν₀ p) = 0 from
            (L.integral_comp_comm (IsGaussian.integrable_id (μ := ν₀ p))).trans
              (by rw [hmean_id, map_zero])]
        simp
      simpa only [hcov_eq] using hmom
    have h2_le : ∫ z, L z ^ 2 ∂(ν₀ p) ≤ multiSampleCovEigenvalues lam νp linearKernel i := by
      have hh_mem2 : ∀ k l, MemLp (fun z : E[d p] × E[d p] ↦ linearKernel z.1 z.2) 2
          ((νp k).prod (νp l)) := fun k l ↦ memLp_linearKernel
        (by rw [show νp k = ν₀ p from hshift0 p k]; exact (h4 p).mono_exponent (by norm_num))
        (by rw [show νp l = ν₀ p from hshift0 p l]; exact (h4 p).mono_exponent (by norm_num))
      have hsum_eq := sum_integral_inner_hajekSummandVec_mul_eq (fun m ↦ (hlam_pos m).le)
        hh_mem2 i i
      simp only [↓reduceIte, ← sq] at hsum_eq
      have hle_sum := Finset.single_le_sum
        (f := fun m : Fin 2 ↦ ∫ z, ⟪hajekSummandVec lam νp linearKernel m z, b⟫ ^ 2 ∂(νp m))
        (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ r)
      rw [hsum_eq] at hle_sum
      simpa only [show νp r = ν₀ p from hshift0 p r, hL] using hle_sum
    have h2_nn : 0 ≤ ∫ z, L z ^ 2 ∂(ν₀ p) := integral_nonneg fun _ ↦ sq_nonneg _
    have hsq_le : (∫ z, L z ^ 2 ∂(ν₀ p)) ^ 2 ≤
        (multiSampleCovEigenvalues lam νp linearKernel i) ^ 2 :=
      pow_le_pow_left₀ h2_nn h2_le 2
    change ∫ z, ⟪hajekSummandVec lam νp linearKernel r z, b⟫ ^ 4 ∂(νp r) ≤
      (3 : ℝ) * (multiSampleCovEigenvalues lam νp linearKernel i) ^ 2
    rw [show νp r = ν₀ p from hshift0 p r]
    simp_rw [hL]
    rw [h4_eq]
    linarith
  have hlimit := tendstoUniformlyInDistributionRV_multiSampleStat_linearKernel_of_null
    hnk_pos hn_top hlam_pos hlam_tend h4 hnull hcov_ne hmom4 htail
  exact ⟨hnk_pos, hn_top, hlam_pos, hlam_tend, h4, hnull, hcov_ne, htail, hmom4, hlimit⟩

end NonVacuity

end Papers.arxiv_2403_16328
