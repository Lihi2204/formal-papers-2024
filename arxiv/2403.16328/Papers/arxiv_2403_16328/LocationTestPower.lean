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
public import Papers.arxiv_2403_16328.MultiSampleCov
public import Papers.arxiv_2403_16328.MultiSampleSetup
public import Papers.arxiv_2403_16328.WeightedChiSqCdf

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Papers.arxiv_2403_16328.MultiSampleApprox
import Papers.arxiv_2403_16328.MultiSampleLimit
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Asymptotic Size and Uniform-over-Dimension Consistency

This module formalizes Theorem of `arXiv:2403.16328`:
* Part (a): under the null location shift hypothesis `NullLocationHyp`, the
  rejection probability of the level-`α` kernel-based multi-sample test converges to `α` uniformly
  over `p : ι`, with specializations to `linearKernel` and `spatialSignKernel`.
* Part (b): under uniform normalized signal separation `c_alt ≤ ∑ k, lam k * ‖∑ l, lam l •
  pairKernelMean ...‖² / σ p` (satisfied unconditionally for every nontrivial `linearKernel` or
  `spatialSignKernel` alternative at any fixed dimension `p`, and uniformly across dimensions under
  an explicit uniform signal-to-noise ratio `c_alt > 0`), the asymptotic power converges to `1`
  uniformly over `p : ι`.

## Formalization Notes

Uniform-over-`p` consistency in `\label{thm:2}`(b) requires the normalized mean drift
`∑ k, lam k * ‖∑ l, lam l • μ_{p,k,l}‖² / √(2 ∑ γ_{p,i}²)` to be bounded away from zero uniformly
across `p` (since `n / √(∑ γ_{p,i}²) * signal` must grow uniformly in `p`, and `σ p` scales with
dimension); see `TestCounterexamples.lean` and Section 2 for the exact non-vacuous witnesses.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16328

local notation:max "E[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Asymptotic Level-`α` Size Convergence (`\label{thm:2}`(a)) -/

section AsymptoticSize

/-- Exact level-`α` null rejection probability of `multiSampleStat / σ` under
`multiSampleMeasure (nk n) (fun r ↦ shiftedMeasure (ν₀ p) (a p r))`. -/
def kernelLocationTestRejectionProb {p K : ℕ} (nk : Fin K → ℕ)
    (lam : Fin K → ℝ) (ν₀ : Measure E[p]) (a : Fin K → E[p]) (h : E[p] → E[p] → E[p])
    (α : ℝ) : ℝ :=
  let ν : Fin K → Measure E[p] := fun r ↦ shiftedMeasure ν₀ (a r)
  let γ : Fin (K * p) → ℝ := multiSampleCovEigenvalues lam ν h
  let σ : ℝ := √(2 * ∑ i : Fin (K * p), (γ i) ^ 2)
  (multiSampleMeasure nk ν).real
    {Y : MultiSampleSpace p K nk |
      weightedChiSqCriticalValue (normalizedWeights γ) α < multiSampleStat nk h Y / σ}

/-- Definitional unfolding of `kernelLocationTestRejectionProb`. -/
theorem kernelLocationTestRejectionProb_def {p K : ℕ} (nk : Fin K → ℕ)
    (lam : Fin K → ℝ) (ν₀ : Measure E[p]) (a : Fin K → E[p]) (h : E[p] → E[p] → E[p])
    (α : ℝ) :
    kernelLocationTestRejectionProb nk lam ν₀ a h α =
      (multiSampleMeasure nk (fun r ↦ shiftedMeasure ν₀ (a r))).real
        {Y : MultiSampleSpace p K nk |
          weightedChiSqCriticalValue (normalizedWeights
            (multiSampleCovEigenvalues lam (fun r ↦ shiftedMeasure ν₀ (a r)) h)) α <
            multiSampleStat nk h Y /
              √(2 * ∑ i : Fin (K * p), (multiSampleCovEigenvalues lam
                (fun r ↦ shiftedMeasure ν₀ (a r)) h i) ^ 2)} := by rfl

private lemma aemeasurable_multiSampleStat {p K : ℕ} (nk : Fin K → ℕ)
    {ν : Fin K → Measure E[p]} [∀ r, IsProbabilityMeasure (ν r)]
    {h : E[p] → E[p] → E[p]}
    (hh_mem4 : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) 4 ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h) :
    AEMeasurable (multiSampleStat nk h) (multiSampleMeasure nk ν) :=
  (memLp_multiSampleStat_two hh_mem4 hh_anti).aestronglyMeasurable.aemeasurable

/-- **Uniform-over-dimension null asymptotic size convergence** (`\label{thm:2}`(a) of
`arXiv:2403.16328`). -/
theorem tendsto_sup_abs_kernelLocationTest_size_sub {ι : Type*} {K : ℕ} {d : ι → ℕ}
    {nk : ℕ → Fin K → ℕ} (hnk : ∀ n k, 0 < nk n k)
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
    (hcov_ne : ∀ p : ι,
      multiSampleCovMatrix lam (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) (h p) ≠ 0)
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
        (multiSampleCovEigenvalues lam (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) (h p) i) ^ 2))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ ⨆ p : ι,
      |kernelLocationTestRejectionProb (nk n) lam (ν₀ p) (a p) (h p) α - α|) atTop (𝓝 0) := by
  let ν : (p : ι) → Fin K → Measure E[d p] := fun p r ↦ shiftedMeasure (ν₀ p) (a p r)
  let γ : (p : ι) → Fin (K * d p) → ℝ := fun p ↦ multiSampleCovEigenvalues lam (ν p) (h p)
  let σ : ι → ℝ := fun p ↦ √(2 * ∑ i : Fin (K * d p), (γ p i) ^ 2)
  let P : ℕ → ι → Measure ℝ := fun n p ↦
    (multiSampleMeasure (nk n) (ν p)).map (fun Y ↦ multiSampleStat (nk n) (h p) Y / σ p)
  have hP_ae : ∀ n p, AEMeasurable (fun Y ↦ multiSampleStat (nk n) (h p) Y / σ p)
      (multiSampleMeasure (nk n) (ν p)) := fun n p ↦
    (aemeasurable_multiSampleStat (nk n) (hh_mem4 p) (hh_anti p)).div_const (σ p)
  have _ : ∀ n p, IsProbabilityMeasure (P n p) := fun n p ↦
    (Measure.isProbabilityMeasure_map_iff (hP_ae n p)).mpr inferInstance
  have hdist := tendstoUniformlyInDistributionRV_multiSampleStat_of_null hnk hn_top hlam_pos
    hlam_tend ha hh_mem4 hh_anti hcov_ne hmom4 htail hdeg
  rw [tendstoUniformlyInDistributionRV_def,
    ← funext (fun p ↦ weightedChiSqLaw_def (normalizedWeights (γ p)))] at hdist
  have hσ_eq : ∀ p, √2 * √(∑ i : Fin (K * d p), (γ p i) ^ 2) = σ p := fun p ↦ by
    dsimp only [σ]
    rw [← Real.sqrt_mul zero_le_two]
  have hdist' : TendstoUniformlyInDistribution P
      (fun p ↦ weightedChiSqLaw (normalizedWeights (γ p))) := by
    simpa only [P, ν, γ, σ, ← hσ_eq] using hdist
  have hγ_nn : ∀ p i, 0 ≤ γ p i := fun p i ↦
    multiSampleCovEigenvalues_nonneg (fun r ↦ (hlam_pos r).le)
      (fun k l ↦ (hh_mem4 p k l).mono_exponent (by norm_num)) i
  have hγ_pos : ∀ p, 0 < ∑ i : Fin (K * d p), (γ p i) ^ 2 := fun p ↦
    sum_sq_multiSampleCovEigenvalues_pos_of_ne_zero (hcov_ne p)
  have hconv := tendsto_sup_abs_tail_criticalValue_eq_alpha (X_law := P) hγ_nn hγ_pos htail
    hdist' hα0 hα1
  refine hconv.congr fun n ↦ congrArg iSup <| funext fun p ↦ ?_
  rw [kernelLocationTestRejectionProb_def]
  have hmap_real : (P n p).real (Ioi (weightedChiSqCriticalValue (normalizedWeights (γ p)) α)) =
      (multiSampleMeasure (nk n) (ν p)).real
        {Y | weightedChiSqCriticalValue (normalizedWeights (γ p)) α <
          multiSampleStat (nk n) (h p) Y / σ p} := by
    simp only [P, measureReal_def,
      Measure.map_apply_of_aemeasurable (hP_ae n p) measurableSet_Ioi]
    rfl
  rw [hmap_real]

/-- Null size convergence (`\label{thm:2}`(a)) specialized to `linearKernel x y = x - y`. -/
theorem tendsto_sup_abs_kernelLocationTest_linearKernel_size_sub {ι : Type*} {K : ℕ} {d : ι → ℕ}
    {nk : ℕ → Fin K → ℕ} (hnk : ∀ n k, 0 < nk n k)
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
        (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) linearKernel))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ ⨆ p : ι,
      |kernelLocationTestRejectionProb (nk n) lam (ν₀ p) (a p) linearKernel α - α|)
      atTop (𝓝 0) := by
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
  exact tendsto_sup_abs_kernelLocationTest_size_sub hnk hn_top hlam_pos hlam_tend ha hh_mem4
    (fun _ ↦ isAntisymmetricKernel_linearKernel) hcov_ne hmom4 htail hdeg0 hα0 hα1

/-- Null size convergence (`\label{thm:2}`(a)) specialized to `spatialSignKernel`. -/
theorem tendsto_sup_abs_kernelLocationTest_spatialSignKernel_size_sub {ι : Type*} {K : ℕ}
    {d : ι → ℕ} {nk : ℕ → Fin K → ℕ} (hnk : ∀ n k, 0 < nk n k)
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
        (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) spatialSignKernel))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ ⨆ p : ι,
      |kernelLocationTestRejectionProb (nk n) lam (ν₀ p) (a p) spatialSignKernel α - α|)
      atTop (𝓝 0) := by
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
  exact tendsto_sup_abs_kernelLocationTest_size_sub hnk hn_top hlam_pos hlam_tend ha hh_mem4
    (fun _ ↦ isAntisymmetricKernel_spatialSignKernel) hcov_ne hmom4 htail hdeg16 hα0 hα1

end AsymptoticSize

/-! ### 2. Asymptotic Power and Consistency (`\label{thm:2}`(b)) -/

section AsymptoticPower

private lemma one_sub_norm_sq_div_le_stat {d K : ℕ} (nk : Fin K → ℕ)
    (ν : Fin K → Measure E[d]) (h : E[d] → E[d] → E[d]) (Y : MultiSampleSpace d K nk)
    (σ : ℝ) (hσ : 0 < σ) :
    (∑ k : Fin K, (nk k : ℝ) * ‖∫ Y', groupMeanRankVec nk h Y' k ∂(multiSampleMeasure nk ν)‖ ^ 2) /
        σ / 2 -
      centeredMultiSampleStat nk ν h Y / σ ≤ multiSampleStat nk h Y / σ := by
  have hpt : ∀ k : Fin K,
      ‖∫ Y', groupMeanRankVec nk h Y' k ∂(multiSampleMeasure nk ν)‖ ^ 2 / 2 -
        ‖groupMeanRankVec nk h Y k -
          ∫ Y', groupMeanRankVec nk h Y' k ∂(multiSampleMeasure nk ν)‖ ^ 2 ≤
        ‖groupMeanRankVec nk h Y k‖ ^ 2 := fun k ↦ by
    set u := groupMeanRankVec nk h Y k
    set m := ∫ Y', groupMeanRankVec nk h Y' k ∂(multiSampleMeasure nk ν)
    have htri : ‖m‖ ≤ ‖u‖ + ‖u - m‖ := by
      have hsub := norm_sub_le u (u - m)
      have hm_eq : u - (u - m) = m := by abel
      rwa [hm_eq] at hsub
    have hsq : ‖m‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖u - m‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u‖ - ‖u - m‖), pow_le_pow_left₀ (norm_nonneg m) htri 2]
    linarith
  have hsum : (∑ k : Fin K, (nk k : ℝ) *
        ‖∫ Y', groupMeanRankVec nk h Y' k ∂(multiSampleMeasure nk ν)‖ ^ 2) / 2 -
      centeredMultiSampleStat nk ν h Y ≤ multiSampleStat nk h Y := by
    rw [Finset.sum_div, centeredMultiSampleStat_def, multiSampleStat_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (hpt k) (Nat.cast_nonneg (nk k))
    linarith [show (nk k : ℝ) * ‖∫ Y', groupMeanRankVec nk h Y' k ∂(multiSampleMeasure nk ν)‖ ^ 2 /
        2 - (nk k : ℝ) * ‖groupMeanRankVec nk h Y k -
          ∫ Y', groupMeanRankVec nk h Y' k ∂(multiSampleMeasure nk ν)‖ ^ 2 =
      (nk k : ℝ) * (‖∫ Y', groupMeanRankVec nk h Y' k ∂(multiSampleMeasure nk ν)‖ ^ 2 / 2 -
        ‖groupMeanRankVec nk h Y k -
          ∫ Y', groupMeanRankVec nk h Y' k ∂(multiSampleMeasure nk ν)‖ ^ 2) by ring]
  have hdiv := div_le_div_of_nonneg_right hsum hσ.le
  linarith [show ((∑ k : Fin K, (nk k : ℝ) *
      ‖∫ Y', groupMeanRankVec nk h Y' k ∂(multiSampleMeasure nk ν)‖ ^ 2) / 2 -
      centeredMultiSampleStat nk ν h Y) / σ =
    (∑ k : Fin K, (nk k : ℝ) *
      ‖∫ Y', groupMeanRankVec nk h Y' k ∂(multiSampleMeasure nk ν)‖ ^ 2) / σ / 2 -
      centeredMultiSampleStat nk ν h Y / σ by ring]

private lemma sum_lam_eq_one_of_tendsto {K : ℕ} {nk : ℕ → Fin K → ℕ}
    (hn_top : Tendsto (fun n ↦ ∑ r : Fin K, nk n r) atTop atTop) {lam : Fin K → ℝ}
    (hlam_tend : ∀ r : Fin K,
      Tendsto (fun n ↦ (nk n r : ℝ) / ((∑ s : Fin K, nk n s : ℕ) : ℝ)) atTop (𝓝 (lam r))) :
    ∑ l : Fin K, lam l = 1 := by
  have hconst : ∀ᶠ n in atTop,
      ∑ l : Fin K, (nk n l : ℝ) / ((∑ s : Fin K, nk n s : ℕ) : ℝ) = 1 := by
    have hN_pos : ∀ᶠ n in atTop, (1 : ℝ) ≤ ((∑ s : Fin K, nk n s : ℕ) : ℝ) :=
      tendsto_atTop.mp (tendsto_natCast_atTop_atTop.comp hn_top) 1
    refine hN_pos.mono fun n hn ↦ ?_
    have hne : ((∑ s : Fin K, nk n s : ℕ) : ℝ) ≠ 0 := (lt_of_lt_of_le zero_lt_one hn).ne'
    rw [← Finset.sum_div]
    push_cast
    exact div_self (by exact_mod_cast hne)
  have hsum_tend : Tendsto (fun n ↦ ∑ l : Fin K, (nk n l : ℝ) /
      ((∑ s : Fin K, nk n s : ℕ) : ℝ)) atTop (𝓝 (∑ l : Fin K, lam l)) :=
    tendsto_finsetSum Finset.univ fun l _ ↦ hlam_tend l
  exact tendsto_nhds_unique hsum_tend (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))

private lemma vec_weighted_sum_lam_sq_le {K d : ℕ} (lam r : Fin K → ℝ) (μ : Fin K → Fin K → E[d])
    (k : Fin K) :
    ‖∑ l : Fin K, lam l • μ k l‖ ^ 2 ≤
      2 * ‖∑ l : Fin K, r l • μ k l‖ ^ 2 +
        2 * ((K : ℝ) * ∑ l : Fin K, (r l - lam l) ^ 2 * ‖μ k l‖ ^ 2) := by
  have hsub_eq : (∑ l : Fin K, lam l • μ k l) =
      (∑ l : Fin K, r l • μ k l) - ∑ l : Fin K, (r l - lam l) • μ k l := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [sub_smul]; abel
  have htri : ‖∑ l : Fin K, lam l • μ k l‖ ≤
      ‖∑ l : Fin K, r l • μ k l‖ + ‖∑ l : Fin K, (r l - lam l) • μ k l‖ := by
    rw [hsub_eq]; exact norm_sub_le _ _
  have hsq2 : ‖∑ l : Fin K, lam l • μ k l‖ ^ 2 ≤
      2 * ‖∑ l : Fin K, r l • μ k l‖ ^ 2 +
        2 * ‖∑ l : Fin K, (r l - lam l) • μ k l‖ ^ 2 := by
    have hp2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖∑ l : Fin K, r l • μ k l‖ - ‖∑ l : Fin K, (r l - lam l) • μ k l‖)]
  have hcs : ‖∑ l : Fin K, (r l - lam l) • μ k l‖ ^ 2 ≤
      (K : ℝ) * ∑ l : Fin K, (r l - lam l) ^ 2 * ‖μ k l‖ ^ 2 := by
    have hnorm : ‖∑ l : Fin K, (r l - lam l) • μ k l‖ ^ 2 ≤
        (∑ l : Fin K, ‖(r l - lam l) • μ k l‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have hcard := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin K)))
      (f := fun l ↦ ‖(r l - lam l) • μ k l‖)
    refine (hnorm.trans hcard).trans_eq ?_
    rw [Finset.card_fin]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  linarith

private lemma eventually_signal_drift_ge {ι : Type*} {K : ℕ} {d : ι → ℕ} {nk : ℕ → Fin K → ℕ}
    (hnk : ∀ n k, 0 < nk n k) (hn_top : Tendsto (fun n ↦ ∑ r : Fin K, nk n r) atTop atTop)
    {lam : Fin K → ℝ} (hlam_pos : ∀ r, 0 < lam r)
    (hlam_tend : ∀ r : Fin K,
      Tendsto (fun n ↦ (nk n r : ℝ) / ((∑ s : Fin K, nk n s : ℕ) : ℝ)) atTop (𝓝 (lam r)))
    {ν : (p : ι) → Fin K → Measure E[d p]} [∀ p r, IsProbabilityMeasure (ν p r)]
    {h : (p : ι) → E[d p] → E[d p] → E[d p]}
    (hh_int : ∀ p k l, Integrable (fun z : E[d p] × E[d p] ↦ h p z.1 z.2) ((ν p k).prod (ν p l)))
    (hh_anti : ∀ p, IsAntisymmetricKernel (h p))
    {σ : ι → ℝ} (hσ_pos : ∀ p, 0 < σ p)
    {c_alt : ℝ} (hc_pos : 0 < c_alt)
    (hc_sep : ∀ p : ι, c_alt ≤ (∑ k : Fin K, lam k *
      ‖∑ l : Fin K, lam l • pairKernelMean (ν p) (h p) k l‖ ^ 2) / σ p)
    {C_pw : ℝ} (hC_pw : ∀ (p : ι) (k l : Fin K),
      ‖pairKernelMean (ν p) (h p) k l‖ ^ 2 / σ p ≤
        C_pw * ((∑ r : Fin K, lam r *
          ‖∑ s : Fin K, lam s • pairKernelMean (ν p) (h p) r s‖ ^ 2) / σ p)) :
    ∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ p : ι, R ≤
      (∑ k : Fin K, (nk n k : ℝ) *
        ‖∫ Y', groupMeanRankVec (nk n) (h p) Y' k ∂(multiSampleMeasure (nk n) (ν p))‖ ^ 2) /
        σ p / 2 := by
  intro R
  by_cases hK : K = 0
  · subst hK
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨0, fun _ _ p ↦ hι.elim p⟩
    · have hp := hc_sep hι.some
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_div] at hp
      linarith
  have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
  let r : ℕ → Fin K → ℝ := fun n l ↦ (nk n l : ℝ) / ((∑ s : Fin K, nk n s : ℕ) : ℝ)
  have hsum_lam : ∑ l : Fin K, lam l = 1 := sum_lam_eq_one_of_tendsto hn_top hlam_tend
  have hall_half : ∀ᶠ n in atTop, ∀ l : Fin K, lam l / 2 ≤ r n l :=
    eventually_all.mpr fun l ↦
      ((hlam_tend l).eventually (Ici_mem_nhds (half_lt_self (hlam_pos l)))).mono fun _ h ↦ h
  let epsSum : ℕ → ℝ := fun n ↦ ∑ l : Fin K, (r n l - lam l) ^ 2
  have heps_tend : Tendsto epsSum atTop (𝓝 0) := by
    have hlim : Tendsto epsSum atTop (𝓝 (∑ l : Fin K, (lam l - lam l) ^ 2)) :=
      tendsto_finsetSum Finset.univ fun l _ ↦ ((hlam_tend l).sub tendsto_const_nhds).pow 2
    simpa [sub_self, sq] using hlim
  have heps_small : ∀ᶠ n in atTop, 4 * (K : ℝ) * C_pw * epsSum n ≤ 1 := by
    have hmul : Tendsto (fun n ↦ 4 * (K : ℝ) * C_pw * epsSum n) atTop
        (𝓝 (4 * (K : ℝ) * C_pw * 0)) := tendsto_const_nhds.mul heps_tend
    rw [mul_zero] at hmul
    exact (hmul.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  let thresh : ℝ := 16 * max R 0 / c_alt + 1
  have hN_big : ∀ᶠ n in atTop, thresh ≤ ((∑ s : Fin K, nk n s : ℕ) : ℝ) :=
    tendsto_atTop.mp (tendsto_natCast_atTop_atTop.comp hn_top) thresh
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hall_half.and (heps_small.and hN_big))
  refine ⟨N, fun n hn p ↦ ?_⟩
  obtain ⟨hn_half, hn_eps, hn_N⟩ := hN n hn
  let μ_p : Fin K → Fin K → E[d p] := fun k l ↦ pairKernelMean (ν p) (h p) k l
  let S_p : ℝ := (∑ k : Fin K, lam k * ‖∑ l : Fin K, lam l • μ_p k l‖ ^ 2) / σ p
  have hS_ge : c_alt ≤ S_p := hc_sep p
  have hS_nn : 0 ≤ S_p := hc_pos.le.trans hS_ge
  have hmean_eq : ∀ k : Fin K,
      ∫ Y', groupMeanRankVec (nk n) (h p) Y' k ∂(multiSampleMeasure (nk n) (ν p)) =
        ∑ l : Fin K, r n l • μ_p k l := fun k ↦ by
    rw [integral_groupMeanRankVec (hnk n) (hh_int p) (hh_anti p) k, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_smul, inv_mul_eq_div]
    simp only [r, Nat.cast_sum, μ_p, pairKernelMean_def]
  have hpt : ∀ k : Fin K,
      ‖∑ l : Fin K, lam l • μ_p k l‖ ^ 2 ≤
        2 * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2 +
          2 * ((K : ℝ) * ∑ l : Fin K, (r n l - lam l) ^ 2 * ‖μ_p k l‖ ^ 2) := fun k ↦
    vec_weighted_sum_lam_sq_le lam (r n) μ_p k
  have hsum_lam_le : ∑ k : Fin K, lam k * ‖∑ l : Fin K, lam l • μ_p k l‖ ^ 2 ≤
      2 * (∑ k : Fin K, lam k * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2) +
        2 * (K : ℝ) * ∑ k : Fin K, lam k *
          ∑ l : Fin K, (r n l - lam l) ^ 2 * ‖μ_p k l‖ ^ 2 := by
    have h1 : ∑ k : Fin K, lam k * ‖∑ l : Fin K, lam l • μ_p k l‖ ^ 2 ≤
        ∑ k : Fin K, lam k * (2 * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2 +
          2 * ((K : ℝ) * ∑ l : Fin K, (r n l - lam l) ^ 2 * ‖μ_p k l‖ ^ 2)) :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hpt k) (hlam_pos k).le
    refine h1.trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiv_le : S_p ≤
      2 * (∑ k : Fin K, lam k * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2) / σ p +
        2 * (K : ℝ) * C_pw * epsSum n * S_p := by
    have hdiv1 := div_le_div_of_nonneg_right hsum_lam_le (hσ_pos p).le
    have hrem_le : (2 * (K : ℝ) * ∑ k : Fin K, lam k *
          ∑ l : Fin K, (r n l - lam l) ^ 2 * ‖μ_p k l‖ ^ 2) / σ p ≤
        2 * (K : ℝ) * C_pw * epsSum n * S_p := by
      have hrew : (2 * (K : ℝ) * ∑ k : Fin K, lam k *
            ∑ l : Fin K, (r n l - lam l) ^ 2 * ‖μ_p k l‖ ^ 2) / σ p =
          2 * (K : ℝ) * ∑ k : Fin K, lam k *
            ∑ l : Fin K, (r n l - lam l) ^ 2 * (‖μ_p k l‖ ^ 2 / σ p) := by
        rw [mul_div_assoc, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_div_assoc, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      rw [hrew]
      have hterm : ∑ k : Fin K, lam k * ∑ l : Fin K, (r n l - lam l) ^ 2 * (‖μ_p k l‖ ^ 2 / σ p) ≤
          ∑ k : Fin K, lam k * ∑ l : Fin K, (r n l - lam l) ^ 2 * (C_pw * S_p) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hC_pw p k l) (sq_nonneg _))
          (hlam_pos k).le
      have hrhs : ∑ k : Fin K, lam k * ∑ l : Fin K, (r n l - lam l) ^ 2 * (C_pw * S_p) =
          C_pw * epsSum n * S_p := by
        have hinner : ∀ k : Fin K, ∑ l : Fin K, (r n l - lam l) ^ 2 * (C_pw * S_p) =
            epsSum n * (C_pw * S_p) := fun _ ↦ (Finset.sum_mul _ _ _).symm
        calc ∑ k : Fin K, lam k * ∑ l : Fin K, (r n l - lam l) ^ 2 * (C_pw * S_p)
          _ = ∑ k : Fin K, lam k * (epsSum n * (C_pw * S_p)) :=
              Finset.sum_congr rfl fun k _ ↦ by rw [hinner k]
          _ = (∑ k : Fin K, lam k) * (epsSum n * (C_pw * S_p)) := (Finset.sum_mul _ _ _).symm
          _ = C_pw * epsSum n * S_p := by rw [hsum_lam, one_mul]; ring
      rw [hrhs] at hterm
      calc 2 * (K : ℝ) *
            ∑ k : Fin K, lam k * ∑ l : Fin K, (r n l - lam l) ^ 2 * (‖μ_p k l‖ ^ 2 / σ p)
        _ ≤ 2 * (K : ℝ) * (C_pw * epsSum n * S_p) :=
            mul_le_mul_of_nonneg_left hterm (by positivity)
        _ = 2 * (K : ℝ) * C_pw * epsSum n * S_p := by ring
    have hsum_div : (2 * (∑ k : Fin K, lam k * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2) +
          2 * (K : ℝ) * ∑ k : Fin K, lam k *
            ∑ l : Fin K, (r n l - lam l) ^ 2 * ‖μ_p k l‖ ^ 2) / σ p =
        2 * (∑ k : Fin K, lam k * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2) / σ p +
          (2 * (K : ℝ) * ∑ k : Fin K, lam k *
            ∑ l : Fin K, (r n l - lam l) ^ 2 * ‖μ_p k l‖ ^ 2) / σ p := by
      rw [add_div]
    exact hdiv1.trans (by rw [hsum_div]; exact add_le_add le_rfl hrem_le)
  have hS_half : S_p / 2 ≤
      2 * (∑ k : Fin K, lam k * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2) / σ p := by
    have heps_half : 2 * (K : ℝ) * C_pw * epsSum n * S_p ≤ S_p / 2 := by
      have h1 : 2 * (K : ℝ) * C_pw * epsSum n ≤ 1 / 2 := by linarith
      calc 2 * (K : ℝ) * C_pw * epsSum n * S_p ≤ (1 / 2) * S_p :=
          mul_le_mul_of_nonneg_right h1 hS_nn
        _ = S_p / 2 := by ring
    linarith
  have hc_div : c_alt / 4 ≤ (∑ k : Fin K, lam k * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2) / σ p := by
    have h1 : c_alt / 2 ≤ 2 * (∑ k : Fin K, lam k * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2) / σ p :=
      (div_le_div_of_nonneg_right hS_ge zero_le_two).trans hS_half
    linarith [show 2 * (∑ k : Fin K, lam k * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2) / σ p =
      2 * ((∑ k : Fin K, lam k * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2) / σ p) by ring]
  have hr_le : ∑ k : Fin K, lam k * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2 ≤
      2 * ∑ k : Fin K, r n k * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_le : lam k ≤ 2 * r n k := by linarith [hn_half k]
    calc lam k * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2
      _ ≤ (2 * r n k) * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hk_le (sq_nonneg _)
      _ = 2 * (r n k * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2) := by ring
  have hdiv_r : c_alt / 8 ≤ (∑ k : Fin K, r n k * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2) / σ p := by
    have h := (div_le_div_of_nonneg_right hr_le (hσ_pos p).le)
    linarith [show (2 * ∑ k : Fin K, r n k * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2) / σ p =
      2 * ((∑ k : Fin K, r n k * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2) / σ p) by ring]
  let N_tot : ℝ := ((∑ s : Fin K, nk n s : ℕ) : ℝ)
  have hN_pos : 0 < N_tot := by
    have : 0 < ∑ s : Fin K, nk n s := Finset.sum_pos (fun s _ ↦ hnk n s)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK_pos⟩⟩)
    exact Nat.cast_pos.mpr this
  have hstat_eq : (∑ k : Fin K, (nk n k : ℝ) *
        ‖∫ Y', groupMeanRankVec (nk n) (h p) Y' k ∂(multiSampleMeasure (nk n) (ν p))‖ ^ 2) /
      σ p / 2 =
      N_tot * ((∑ k : Fin K, r n k * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2) / σ p) / 2 := by
    have hsum_nk : ∑ k : Fin K, (nk n k : ℝ) *
          ‖∫ Y', groupMeanRankVec (nk n) (h p) Y' k ∂(multiSampleMeasure (nk n) (ν p))‖ ^ 2 =
        N_tot * ∑ k : Fin K, r n k * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hmean_eq k]
      dsimp only [r, N_tot]
      rw [← mul_assoc, mul_div_cancel₀ _ hN_pos.ne']
    rw [hsum_nk, mul_div_assoc]
  rw [hstat_eq]
  have hN_ge' : 16 * max R 0 / c_alt ≤ N_tot := by linarith [hn_N]
  calc R ≤ max R 0 := le_max_left R 0
    _ = (16 * max R 0 / c_alt) * (c_alt / 8) / 2 := by field_simp [hc_pos.ne']; ring
    _ ≤ N_tot * (c_alt / 8) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN_ge' (by positivity)) zero_le_two
    _ ≤ N_tot * ((∑ k : Fin K, r n k * ‖∑ l : Fin K, r n l • μ_p k l‖ ^ 2) / σ p) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_r hN_pos.le) zero_le_two

/-- **Uniform-over-dimension asymptotic consistency / power convergence to `1`**
(`\label{thm:2}`(b) of `arXiv:2403.16328`) for general antisymmetric kernels `h p` under uniform
normalized signal separation `c_alt > 0` and uniform pairwise signal dominance `C_pw`. -/
theorem tendsto_sup_abs_kernelLocationTest_power_sub_one {ι : Type*} {K : ℕ} {d : ι → ℕ}
    {nk : ℕ → Fin K → ℕ} (hnk : ∀ n k, 0 < nk n k)
    (hn_top : Tendsto (fun n ↦ ∑ r : Fin K, nk n r) atTop atTop)
    {lam : Fin K → ℝ} (hlam_pos : ∀ r, 0 < lam r)
    (hlam_tend : ∀ r : Fin K,
      Tendsto (fun n ↦ (nk n r : ℝ) / ((∑ s : Fin K, nk n s : ℕ) : ℝ)) atTop (𝓝 (lam r)))
    {ν₀ : (p : ι) → Measure E[d p]} [∀ p, IsProbabilityMeasure (ν₀ p)]
    (a : (p : ι) → Fin K → E[d p])
    {h : (p : ι) → E[d p] → E[d p] → E[d p]}
    (hh_mem4 : ∀ p k l, MemLp (fun z : E[d p] × E[d p] ↦ h p z.1 z.2) 4
      ((shiftedMeasure (ν₀ p) (a p k)).prod (shiftedMeasure (ν₀ p) (a p l))))
    (hh_anti : ∀ p, IsAntisymmetricKernel (h p))
    (hcov_ne : ∀ p : ι,
      multiSampleCovMatrix lam (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) (h p) ≠ 0)
    (htail : IsUniformEigenvalueTail (fun p ↦ K * d p)
      (fun p ↦ multiSampleCovEigenvalues lam (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) (h p)))
    {M_deg : ℝ} (hdeg : ∀ p k l, k ≠ l →
      ∫ z : E[d p] × E[d p],
        ‖degenerateKernel (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) (h p) k l z.1 z.2‖ ^ 2
        ∂((shiftedMeasure (ν₀ p) (a p k)).prod (shiftedMeasure (ν₀ p) (a p l))) ≤
      M_deg * √(2 * ∑ i : Fin (K * d p),
        (multiSampleCovEigenvalues lam (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) (h p) i) ^ 2))
    {c_alt : ℝ} (hc_pos : 0 < c_alt)
    (hc_sep : ∀ p : ι, c_alt ≤ (∑ k : Fin K, lam k *
      ‖∑ l : Fin K, lam l •
        pairKernelMean (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) (h p) k l‖ ^ 2) /
      √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam
        (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) (h p) i) ^ 2))
    {C_pw : ℝ} (hC_pw : ∀ (p : ι) (k l : Fin K),
      ‖pairKernelMean (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) (h p) k l‖ ^ 2 /
        √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam
          (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) (h p) i) ^ 2) ≤
        C_pw * ((∑ r : Fin K, lam r *
          ‖∑ s : Fin K, lam s •
            pairKernelMean (fun q ↦ shiftedMeasure (ν₀ p) (a p q)) (h p) r s‖ ^ 2) /
          √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam
            (fun q ↦ shiftedMeasure (ν₀ p) (a p q)) (h p) i) ^ 2)))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ ⨆ p : ι,
      |kernelLocationTestRejectionProb (nk n) lam (ν₀ p) (a p) (h p) α - 1|) atTop (𝓝 0) := by
  let ν : (p : ι) → Fin K → Measure E[d p] := fun p r ↦ shiftedMeasure (ν₀ p) (a p r)
  let γ : (p : ι) → Fin (K * d p) → ℝ := fun p ↦ multiSampleCovEigenvalues lam (ν p) (h p)
  let σ : ι → ℝ := fun p ↦ √(2 * ∑ i : Fin (K * d p), (γ p i) ^ 2)
  have hh_mem2 : ∀ p k l, MemLp (fun z : E[d p] × E[d p] ↦ h p z.1 z.2) 2 ((ν p k).prod (ν p l)) :=
    fun p k l ↦ (hh_mem4 p k l).mono_exponent (by norm_num)
  have hh_int : ∀ p k l, Integrable (fun z : E[d p] × E[d p] ↦ h p z.1 z.2)
      ((ν p k).prod (ν p l)) := fun p k l ↦ (hh_mem2 p k l).integrable one_le_two
  have hγ_nn : ∀ p i, 0 ≤ γ p i := fun p i ↦
    multiSampleCovEigenvalues_nonneg (fun r ↦ (hlam_pos r).le) (hh_mem2 p) i
  have hγ_pos : ∀ p, 0 < ∑ i : Fin (K * d p), (γ p i) ^ 2 := fun p ↦
    sum_sq_multiSampleCovEigenvalues_pos_of_ne_zero (hcov_ne p)
  have hσ_pos : ∀ p, 0 < σ p := fun p ↦ Real.sqrt_pos.mpr (mul_pos zero_lt_two (hγ_pos p))
  obtain ⟨B_q, hBq_nn, hBq⟩ := exists_weightedChiSqCriticalValue_le hγ_nn hγ_pos htail hα0 hα1
  obtain ⟨C₀, hC₀_nn, N₁, hN₁⟩ := eventually_integral_centeredMultiSampleStat_div_le hnk hn_top
    hlam_pos hlam_tend hh_mem4 hh_anti hcov_ne htail hdeg
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hι : IsEmpty ι
  · exact ⟨0, fun n _ ↦ by simp [hε]⟩
  rw [not_isEmpty_iff] at hι
  let δ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
  let C₁ : ℝ := C₀ + 1
  have hC₁_pos : 0 < C₁ := by linarith
  let R : ℝ := B_q + C₁ / δ + 1
  obtain ⟨N₂, hN₂⟩ := eventually_signal_drift_ge hnk hn_top hlam_pos hlam_tend hh_int hh_anti
    hσ_pos hc_pos hc_sep hC_pw R
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hpt : ∀ p : ι,
      |kernelLocationTestRejectionProb (nk n) lam (ν₀ p) (a p) (h p) α - 1| ≤ δ := by
    intro p
    let P := multiSampleMeasure (nk n) (ν p)
    let q_p := weightedChiSqCriticalValue (normalizedWeights (γ p)) α
    let A : Set (MultiSampleSpace (d p) K (nk n)) :=
      {Y | q_p < multiSampleStat (nk n) (h p) Y / σ p}
    have hA_meas : NullMeasurableSet A P := by
      have hm : AEMeasurable (fun Y ↦ multiSampleStat (nk n) (h p) Y / σ p) P :=
        (aemeasurable_multiSampleStat (nk n) (hh_mem4 p) (hh_anti p)).div_const (σ p)
      exact nullMeasurableSet_lt aemeasurable_const hm
    let B : Set (MultiSampleSpace (d p) K (nk n)) :=
      {Y | C₁ / δ ≤ centeredMultiSampleStat (nk n) (ν p) (h p) Y / σ p}
    have hsub : Aᶜ ⊆ B := by
      intro Y hYA
      simp only [mem_compl_iff, mem_ofPred_eq, not_lt, A] at hYA
      simp only [mem_ofPred_eq, B]
      have hdrift := hN₂ n (le_of_max_le_right hn) p
      have hlow := one_sub_norm_sq_div_le_stat (nk n) (ν p) (h p) Y (σ p) (hσ_pos p)
      have hq_le := (hBq p).2
      dsimp only [R] at hdrift
      linarith
    have hprob_B : P.real B ≤ δ := by
      have hnonneg : ∀ Y, 0 ≤ centeredMultiSampleStat (nk n) (ν p) (h p) Y / σ p := fun Y ↦ by
        rw [centeredMultiSampleStat_def]
        exact div_nonneg (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (hσ_pos p).le
      have hint : Integrable
          (fun Y ↦ centeredMultiSampleStat (nk n) (ν p) (h p) Y / σ p) P :=
        ((memLp_centeredMultiSampleStat_two (hh_mem4 p) (hh_anti p)).integrable
          one_le_two).div_const (σ p)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hnonneg) hint
        (C₁ / δ)
      have hC_le : ∫ Y, centeredMultiSampleStat (nk n) (ν p) (h p) Y / σ p ∂P ≤ C₁ :=
        (hN₁ n (le_of_max_le_left hn) p).trans (by linarith)
      have hmul : (C₁ / δ) * P.real B ≤ (C₁ / δ) * δ := by
        calc (C₁ / δ) * P.real B ≤ ∫ Y, centeredMultiSampleStat (nk n) (ν p) (h p) Y / σ p ∂P :=
            hmarkov
          _ ≤ C₁ := hC_le
          _ = (C₁ / δ) * δ := by field_simp [hδ_pos.ne']
      exact (mul_le_mul_iff_of_pos_left (div_pos hC₁_pos hδ_pos)).mp hmul
    have hcompl : 1 - P.real A = P.real Aᶜ := by
      rw [measureReal_def, measureReal_def, measure_compl₀ hA_meas (measure_ne_top P A),
        ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ A)) (measure_ne_top P univ),
        measure_univ, ENNReal.toReal_one]
    have hle1 : P.real A ≤ 1 := measureReal_le_one
    rw [kernelLocationTestRejectionProb_def]
    change |P.real A - 1| ≤ δ
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle1), hcompl]
    exact (measureReal_mono hsub).trans hprob_B
  have hbdd : BddAbove (range fun p : ι ↦
      |kernelLocationTestRejectionProb (nk n) lam (ν₀ p) (a p) (h p) α - 1|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨p, rfl⟩
    dsimp only
    rw [kernelLocationTestRejectionProb_def, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr measureReal_le_one)]
    linarith [measureReal_nonneg (μ := multiSampleMeasure (nk n) (ν p))
      (s := {Y | weightedChiSqCriticalValue (normalizedWeights (γ p)) α <
        multiSampleStat (nk n) (h p) Y / σ p})]
  have hsup_nn : 0 ≤ ⨆ p : ι,
      |kernelLocationTestRejectionProb (nk n) lam (ν₀ p) (a p) (h p) α - 1| :=
    (abs_nonneg _).trans (le_ciSup hbdd hι.some)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  exact (ciSup_le hpt).trans_lt ((min_le_left (ε / 2) 1).trans_lt (half_lt_self hε))

/-- Uniform-over-dimension asymptotic consistency (`\label{thm:2}`(b)) specialized to
`linearKernel`, where `norm_pairKernelMean_shifted_linearKernel_sq_le_weighted` automatically
supplies pairwise signal dominance from the group weights `lam`. -/
theorem tendsto_sup_abs_kernelLocationTest_linearKernel_power_sub_one {ι : Type*} {K : ℕ}
    {d : ι → ℕ} {nk : ℕ → Fin K → ℕ} (hnk : ∀ n k, 0 < nk n k)
    (hn_top : Tendsto (fun n ↦ ∑ r : Fin K, nk n r) atTop atTop)
    {lam : Fin K → ℝ} (hlam_pos : ∀ r, 0 < lam r)
    (hlam_tend : ∀ r : Fin K,
      Tendsto (fun n ↦ (nk n r : ℝ) / ((∑ s : Fin K, nk n s : ℕ) : ℝ)) atTop (𝓝 (lam r)))
    {ν₀ : (p : ι) → Measure E[d p]} [∀ p, IsProbabilityMeasure (ν₀ p)]
    (h4_id : ∀ p, MemLp id 4 (ν₀ p)) (a : (p : ι) → Fin K → E[d p])
    (hcov_ne : ∀ p : ι,
      multiSampleCovMatrix lam (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel ≠ 0)
    (htail : IsUniformEigenvalueTail (fun p ↦ K * d p)
      (fun p ↦ multiSampleCovEigenvalues lam
        (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) linearKernel))
    {c_alt : ℝ} (hc_pos : 0 < c_alt)
    (hc_sep : ∀ p : ι, c_alt ≤ (∑ k : Fin K, lam k *
      ‖∑ l : Fin K, lam l •
        pairKernelMean (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel k l‖ ^ 2) /
      √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam
        (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel i) ^ 2))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ ⨆ p : ι,
      |kernelLocationTestRejectionProb (nk n) lam (ν₀ p) (a p) linearKernel α - 1|)
      atTop (𝓝 0) := by
  by_cases hK : K = 0
  · subst hK
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp
    · have hp := hc_sep hι.some
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_div] at hp
      linarith
  have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
  have hlam_sum : ∑ s : Fin K, lam s = 1 := sum_lam_eq_one_of_tendsto hn_top hlam_tend
  let c_lam : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK_pos⟩⟩) lam
  have hc_lam_pos : 0 < c_lam := by
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK_pos⟩⟩) lam
    dsimp only [c_lam]
    rw [hr₀]
    exact hlam_pos r₀
  have hc_lam_le : ∀ r : Fin K, c_lam ≤ lam r := fun r ↦ Finset.inf'_le lam (Finset.mem_univ r)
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
  have hpw : ∀ (p : ι) (k l : Fin K),
      ‖pairKernelMean (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel k l‖ ^ 2 /
        √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam
          (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel i) ^ 2) ≤
        (2 * c_lam⁻¹) * ((∑ r : Fin K, lam r *
          ‖∑ s : Fin K, lam s •
            pairKernelMean (fun q ↦ shiftedMeasure (ν₀ p) (a p q)) linearKernel r s‖ ^ 2) /
          √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam
            (fun q ↦ shiftedMeasure (ν₀ p) (a p q)) linearKernel i) ^ 2)) := by
    intro p k l
    have hint0 : Integrable id (ν₀ p) := (h4_id p).integrable (by norm_num)
    have hbd := norm_pairKernelMean_shifted_linearKernel_sq_le_weighted hint0 (a p) hc_lam_pos
      hc_lam_le hlam_sum k l
    have hdiv := div_le_div_of_nonneg_right hbd (Real.sqrt_nonneg (2 * ∑ i : Fin (K * d p),
      (multiSampleCovEigenvalues lam (fun q ↦ shiftedMeasure (ν₀ p) (a p q)) linearKernel i) ^ 2))
    rwa [← mul_div_assoc]
  exact tendsto_sup_abs_kernelLocationTest_power_sub_one hnk hn_top hlam_pos hlam_tend a
    hh_mem4 (fun _ ↦ isAntisymmetricKernel_linearKernel) hcov_ne htail hdeg0 hc_pos hc_sep
    hpw hα0 hα1

/-- Uniform-over-dimension asymptotic consistency (`\label{thm:2}`(b)) specialized to
`spatialSignKernel`, where `‖pairKernelMean ... spatialSignKernel k l‖ ≤ 1` automatically
supplies pairwise signal dominance against `σ_p * c_alt`. -/
theorem tendsto_sup_abs_kernelLocationTest_spatialSignKernel_power_sub_one {ι : Type*} {K : ℕ}
    {d : ι → ℕ} {nk : ℕ → Fin K → ℕ} (hnk : ∀ n k, 0 < nk n k)
    (hn_top : Tendsto (fun n ↦ ∑ r : Fin K, nk n r) atTop atTop)
    {lam : Fin K → ℝ} (hlam_pos : ∀ r, 0 < lam r)
    (hlam_tend : ∀ r : Fin K,
      Tendsto (fun n ↦ (nk n r : ℝ) / ((∑ s : Fin K, nk n s : ℕ) : ℝ)) atTop (𝓝 (lam r)))
    {ν₀ : (p : ι) → Measure E[d p]} [∀ p, IsProbabilityMeasure (ν₀ p)]
    (a : (p : ι) → Fin K → E[d p])
    {σ_min : ℝ} (hσ_min : 0 < σ_min)
    (hσ_lb : ∀ p : ι, σ_min ≤ √(2 * ∑ i : Fin (K * d p),
      (multiSampleCovEigenvalues lam
        (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) spatialSignKernel i) ^ 2))
    (htail : IsUniformEigenvalueTail (fun p ↦ K * d p)
      (fun p ↦ multiSampleCovEigenvalues lam
        (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) spatialSignKernel))
    {c_alt : ℝ} (hc_pos : 0 < c_alt)
    (hc_sep : ∀ p : ι, c_alt ≤ (∑ k : Fin K, lam k *
      ‖∑ l : Fin K, lam l •
        pairKernelMean (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) spatialSignKernel k l‖ ^ 2) /
      √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam
        (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) spatialSignKernel i) ^ 2))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ ⨆ p : ι,
      |kernelLocationTestRejectionProb (nk n) lam (ν₀ p) (a p) spatialSignKernel α - 1|)
      atTop (𝓝 0) := by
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
  have hpw : ∀ (p : ι) (k l : Fin K),
      ‖pairKernelMean (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) spatialSignKernel k l‖ ^ 2 /
        √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam
          (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) spatialSignKernel i) ^ 2) ≤
        (σ_min⁻¹ * c_alt⁻¹) * ((∑ r : Fin K, lam r *
          ‖∑ s : Fin K, lam s •
            pairKernelMean (fun q ↦ shiftedMeasure (ν₀ p) (a p q)) spatialSignKernel r s‖ ^ 2) /
          √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam
            (fun q ↦ shiftedMeasure (ν₀ p) (a p q)) spatialSignKernel i) ^ 2)) := by
    intro p k l
    have hn1 : ‖pairKernelMean (fun r ↦ shiftedMeasure (ν₀ p) (a p r))
        spatialSignKernel k l‖ ^ 2 ≤ 1 := by
      have hb := norm_pairKernelMean_spatialSignKernel_le_one
        (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) k l
      nlinarith [norm_nonneg (pairKernelMean (fun r ↦ shiftedMeasure (ν₀ p) (a p r))
        spatialSignKernel k l)]
    have hdiv_σ : ‖pairKernelMean (fun r ↦ shiftedMeasure (ν₀ p) (a p r))
        spatialSignKernel k l‖ ^ 2 / √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam
          (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) spatialSignKernel i) ^ 2) ≤ σ_min⁻¹ := by
      calc _ ≤ 1 / √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam
              (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) spatialSignKernel i) ^ 2) :=
            div_le_div_of_nonneg_right hn1 (Real.sqrt_nonneg _)
        _ ≤ 1 / σ_min := one_div_le_one_div_of_le hσ_min (hσ_lb p)
        _ = σ_min⁻¹ := one_div σ_min
    have hmul : σ_min⁻¹ ≤ (σ_min⁻¹ * c_alt⁻¹) * ((∑ r : Fin K, lam r *
        ‖∑ s : Fin K, lam s •
          pairKernelMean (fun q ↦ shiftedMeasure (ν₀ p) (a p q)) spatialSignKernel r s‖ ^ 2) /
        √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam
          (fun q ↦ shiftedMeasure (ν₀ p) (a p q)) spatialSignKernel i) ^ 2)) := by
      calc σ_min⁻¹ = (σ_min⁻¹ * c_alt⁻¹) * c_alt := by field_simp [hσ_min.ne', hc_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (hc_sep p) (by positivity)
    exact hdiv_σ.trans hmul
  exact tendsto_sup_abs_kernelLocationTest_power_sub_one hnk hn_top hlam_pos hlam_tend a
    hh_mem4 (fun _ ↦ isAntisymmetricKernel_spatialSignKernel) hcov_ne htail hdeg16 hc_pos hc_sep
    hpw hα0 hα1

/-- Two-sample (`K = 2`) specialization of `linearKernel` asymptotic consistency under uniform
normalized location separation `c_alt ≤ ‖a p 0 - a p 1‖² / σ p` (`\label{thm:2}`(b)). -/
theorem tendsto_sup_abs_kernelLocationTest_linearKernel_twoSample_power_sub_one {ι : Type*}
    {d : ι → ℕ} {nk : ℕ → Fin 2 → ℕ} (hnk : ∀ n k, 0 < nk n k)
    (hn_top : Tendsto (fun n ↦ ∑ r : Fin 2, nk n r) atTop atTop)
    {lam : Fin 2 → ℝ} (hlam_pos : ∀ r, 0 < lam r)
    (hlam_tend : ∀ r : Fin 2,
      Tendsto (fun n ↦ (nk n r : ℝ) / ((∑ s : Fin 2, nk n s : ℕ) : ℝ)) atTop (𝓝 (lam r)))
    {ν₀ : (p : ι) → Measure E[d p]} [∀ p, IsProbabilityMeasure (ν₀ p)]
    (h4_id : ∀ p, MemLp id 4 (ν₀ p)) (a : (p : ι) → Fin 2 → E[d p])
    (hcov_ne : ∀ p : ι,
      multiSampleCovMatrix lam (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel ≠ 0)
    (htail : IsUniformEigenvalueTail (fun p ↦ 2 * d p)
      (fun p ↦ multiSampleCovEigenvalues lam
        (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) linearKernel))
    {c_alt : ℝ} (hc_pos : 0 < c_alt)
    (hsep : ∀ p : ι, c_alt ≤ ‖a p 0 - a p 1‖ ^ 2 /
      √(2 * ∑ i : Fin (2 * d p), (multiSampleCovEigenvalues lam
        (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel i) ^ 2))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ ⨆ p : ι,
      |kernelLocationTestRejectionProb (nk n) lam (ν₀ p) (a p) linearKernel α - 1|)
      atTop (𝓝 0) := by
  have hlam_sum : lam 0 + lam 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_lam_eq_one_of_tendsto hn_top hlam_tend
  let c' : ℝ := lam 0 * lam 1 * c_alt
  have hc'_pos : 0 < c' := mul_pos (mul_pos (hlam_pos 0) (hlam_pos 1)) hc_pos
  have hc_sep : ∀ p : ι, c' ≤ (∑ k : Fin 2, lam k *
      ‖∑ l : Fin 2, lam l •
        pairKernelMean (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel k l‖ ^ 2) /
      √(2 * ∑ i : Fin (2 * d p), (multiSampleCovEigenvalues lam
        (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel i) ^ 2) := by
    intro p
    have hint0 : Integrable id (ν₀ p) := (h4_id p).integrable (by norm_num)
    have hsum_id := sum_lam_norm_sq_pairKernelMean_shifted_linearKernel hint0 (a p)
      (by simpa [Fin.sum_univ_two] using hlam_sum)
    have hval : ∑ k : Fin 2, lam k * ‖∑ l : Fin 2, lam l •
          pairKernelMean (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel k l‖ ^ 2 =
        lam 0 * lam 1 * ‖a p 0 - a p 1‖ ^ 2 := by
      rw [hsum_id]
      simp only [Fin.sum_univ_two, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
        zero_add, add_zero]
      rw [norm_sub_rev (a p 1) (a p 0)]
      ring
    rw [hval, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hsep p) (mul_pos (hlam_pos 0) (hlam_pos 1)).le
  exact tendsto_sup_abs_kernelLocationTest_linearKernel_power_sub_one hnk hn_top hlam_pos
    hlam_tend h4_id a hcov_ne htail hc'_pos hc_sep hα0 hα1

/-- Two-sample (`K = 2`) specialization of `spatialSignKernel` asymptotic consistency under uniform
normalized signal `c_alt ≤ ‖∫ spatialSignKernel (a p 0 + z.1) (a p 1 + z.2) d(ν₀×ν₀)‖² / σ p`
(`\label{thm:2}`(b)), which holds automatically at any fixed `p` whenever `a p 0 ≠ a p 1` via
`spatialSignKernel_shifted_integral_ne_zero`. -/
theorem tendsto_sup_abs_kernelLocationTest_spatialSignKernel_twoSample_power_sub_one {ι : Type*}
    {d : ι → ℕ} {nk : ℕ → Fin 2 → ℕ} (hnk : ∀ n k, 0 < nk n k)
    (hn_top : Tendsto (fun n ↦ ∑ r : Fin 2, nk n r) atTop atTop)
    {lam : Fin 2 → ℝ} (hlam_pos : ∀ r, 0 < lam r)
    (hlam_tend : ∀ r : Fin 2,
      Tendsto (fun n ↦ (nk n r : ℝ) / ((∑ s : Fin 2, nk n s : ℕ) : ℝ)) atTop (𝓝 (lam r)))
    {ν₀ : (p : ι) → Measure E[d p]} [∀ p, IsProbabilityMeasure (ν₀ p)]
    (a : (p : ι) → Fin 2 → E[d p])
    {σ_min : ℝ} (hσ_min : 0 < σ_min)
    (hσ_lb : ∀ p : ι, σ_min ≤ √(2 * ∑ i : Fin (2 * d p),
      (multiSampleCovEigenvalues lam
        (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) spatialSignKernel i) ^ 2))
    (htail : IsUniformEigenvalueTail (fun p ↦ 2 * d p)
      (fun p ↦ multiSampleCovEigenvalues lam
        (fun k ↦ shiftedMeasure (ν₀ p) (a p k)) spatialSignKernel))
    {c_alt : ℝ} (hc_pos : 0 < c_alt)
    (hsep : ∀ p : ι, c_alt ≤ ‖∫ z : E[d p] × E[d p],
        spatialSignKernel (a p 0 + z.1) (a p 1 + z.2) ∂((ν₀ p).prod (ν₀ p))‖ ^ 2 /
      √(2 * ∑ i : Fin (2 * d p), (multiSampleCovEigenvalues lam
        (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) spatialSignKernel i) ^ 2))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ ⨆ p : ι,
      |kernelLocationTestRejectionProb (nk n) lam (ν₀ p) (a p) spatialSignKernel α - 1|)
      atTop (𝓝 0) := by
  let c' : ℝ := lam 0 * lam 1 * (lam 0 + lam 1) * c_alt
  have hc'_pos : 0 < c' :=
    mul_pos (mul_pos (mul_pos (hlam_pos 0) (hlam_pos 1)) (add_pos (hlam_pos 0) (hlam_pos 1)))
      hc_pos
  have hc_sep : ∀ p : ι, c' ≤ (∑ k : Fin 2, lam k *
      ‖∑ l : Fin 2, lam l •
        pairKernelMean (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) spatialSignKernel k l‖ ^ 2) /
      √(2 * ∑ i : Fin (2 * d p), (multiSampleCovEigenvalues lam
        (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) spatialSignKernel i) ^ 2) := by
    intro p
    let νp := fun r ↦ shiftedMeasure (ν₀ p) (a p r)
    let μ₀₁ := pairKernelMean νp spatialSignKernel 0 1
    have h00 : pairKernelMean νp spatialSignKernel 0 0 = 0 :=
      pairKernelMean_self_eq_zero νp isAntisymmetricKernel_spatialSignKernel 0
    have h11 : pairKernelMean νp spatialSignKernel 1 1 = 0 :=
      pairKernelMean_self_eq_zero νp isAntisymmetricKernel_spatialSignKernel 1
    have h10 : pairKernelMean νp spatialSignKernel 1 0 = -μ₀₁ :=
      pairKernelMean_swap νp isAntisymmetricKernel_spatialSignKernel 1 0
    have hval : ∑ k : Fin 2, lam k *
          ‖∑ l : Fin 2, lam l • pairKernelMean νp spatialSignKernel k l‖ ^ 2 =
        lam 0 * lam 1 * (lam 0 + lam 1) * ‖μ₀₁‖ ^ 2 := by
      simp only [Fin.sum_univ_two, h00, h11, h10, smul_zero, zero_add, add_zero, smul_neg,
        norm_neg, norm_smul, Real.norm_of_nonneg (hlam_pos 0).le,
        Real.norm_of_nonneg (hlam_pos 1).le, mul_pow]
      ring
    have hμ₀₁ : μ₀₁ = ∫ z : E[d p] × E[d p],
        spatialSignKernel (a p 0 + z.1) (a p 1 + z.2) ∂((ν₀ p).prod (ν₀ p)) :=
      pairKernelMean_shiftedMeasure (ν₀ p) (a p) spatialSignKernel 0 1
    rw [hval, mul_div_assoc]
    dsimp only [c']
    have hμ_le := mul_le_mul_of_nonneg_left (hsep p)
      (mul_pos (mul_pos (hlam_pos 0) (hlam_pos 1)) (add_pos (hlam_pos 0) (hlam_pos 1))).le
    rw [← hμ₀₁] at hμ_le
    exact hμ_le
  exact tendsto_sup_abs_kernelLocationTest_spatialSignKernel_power_sub_one hnk hn_top hlam_pos
    hlam_tend a hσ_min hσ_lb htail hc'_pos hc_sep hα0 hα1

end AsymptoticPower

/-! ### 3. Joint Non-Vacuity Witness under the Alternative Hypothesis -/

section NonVacuity

private lemma covMatrix_shifted_gaussian {p : ℕ} {δ : Fin p → ℝ} (hδ : ∀ k, 0 ≤ δ k) (a : E[p]) :
    TauCeti.covMatrix (shiftedMeasure (ProbabilityTheory.multivariateGaussian 0
      (Matrix.diagonal δ)) a) = Matrix.diagonal δ := by
  let μ := ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal δ)
  have h4 : MemLp id 4 μ := IsGaussian.memLp_id μ 4 (by simp)
  have hcov_μ : TauCeti.covMatrix μ = Matrix.diagonal δ :=
    TauCeti.Probability.covMatrix_multivariateGaussian 0 (.diagonal hδ)
  suffices h : TauCeti.covMatrix (shiftedMeasure μ a) = TauCeti.covMatrix μ from h.trans hcov_μ
  ext u v
  rw [TauCeti.covMatrix_apply, TauCeti.covMatrix_apply, shiftedMeasure_def]
  have hu : AEStronglyMeasurable (fun w : E[p] ↦ w u) (μ.map (· + a)) :=
    (EuclideanSpace.proj u).continuous.measurable.aestronglyMeasurable
  have hv : AEStronglyMeasurable (fun w : E[p] ↦ w v) (μ.map (· + a)) :=
    (EuclideanSpace.proj v).continuous.measurable.aestronglyMeasurable
  rw [covariance_map_fun (μ := μ) hu hv (continuous_id.add continuous_const).aemeasurable]
  simp only [PiLp.add_apply]
  have hint_u : Integrable (fun w : E[p] ↦ w u) μ :=
    (h4.mono_exponent (by norm_num)).eval_piLp u |>.integrable one_le_two
  have hint_v : Integrable (fun w : E[p] ↦ w v) μ :=
    (h4.mono_exponent (by norm_num)).eval_piLp v |>.integrable one_le_two
  rw [covariance_add_const_left (Y := fun ω : E[p] ↦ ω v + a v) hint_u (a u),
    covariance_add_const_right (X := fun ω : E[p] ↦ ω u) hint_v (a v)]

private noncomputable def twoSampleAltNonVacBasis (d : ℕ) [NeZero d] :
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
    let a : (p : ℕ) → Fin 2 → E[d p] := fun p r ↦
      if r = 0 then 0 else (2 : ℝ) • EuclideanSpace.basisFun (Fin (d p)) ℝ 0
    (∀ n k, 0 < nk n k) ∧
    Tendsto (fun n ↦ ∑ r : Fin 2, nk n r) atTop atTop ∧
    (∀ r, 0 < lam r) ∧
    (∀ r : Fin 2, Tendsto (fun n ↦ (nk n r : ℝ) / ((∑ s : Fin 2, nk n s : ℕ) : ℝ))
      atTop (𝓝 (lam r))) ∧
    (∀ p, MemLp id 4 (ν₀ p)) ∧
    (∀ p, ¬ NullLocationHyp (ν₀ p) (a p)) ∧
    (∀ p, multiSampleCovMatrix lam (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel ≠ 0) ∧
    IsUniformEigenvalueTail (fun p ↦ 2 * d p)
      (fun p ↦ multiSampleCovEigenvalues lam
        (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel) ∧
    (∀ p, (1 : ℝ) ≤ ‖a p 0 - a p 1‖ ^ 2 /
      √(2 * ∑ i : Fin (2 * d p), (multiSampleCovEigenvalues lam
        (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel i) ^ 2)) ∧
    (∀ {α : ℝ}, 0 < α → α < 1 →
      Tendsto (fun n : ℕ ↦ ⨆ p : ℕ,
        |kernelLocationTestRejectionProb (nk n) lam (ν₀ p) (a p) linearKernel α - 1|)
        atTop (𝓝 0)) := by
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
        field_simp [hpos.ne']; ring
      rw [heq]; exact tendsto_const_nhds
  have hδ_nn : ∀ p k, 0 ≤ δ p k := fun _ _ ↦ by positivity
  have h4 : ∀ p, MemLp id 4 (ν₀ p) := fun p ↦ IsGaussian.memLp_id (ν₀ p) 4 (by simp)
  have hmean0 : ∀ p, ∫ z, z ∂(ν₀ p) = 0 := fun _ ↦ integral_id_multivariateGaussian
  have hnot_null : ∀ p, ¬ NullLocationHyp (ν₀ p) (a p) := fun p hnull ↦ by
    rw [nullLocationHyp_def] at hnull
    have h01 := hnull 0 1
    have h0 : a p 0 = 0 := by simp [a]
    have h1 : a p 1 = (2 : ℝ) • EuclideanSpace.basisFun (Fin (d p)) ℝ 0 := by simp [a]
    rw [h0, h1] at h01
    have hne : ((2 : ℝ) • EuclideanSpace.basisFun (Fin (d p)) ℝ 0) ≠ 0 := by
      intro hz
      have hcoord := congrArg (fun x : E[d p] ↦ x 0) hz
      simp [EuclideanSpace.basisFun_apply] at hcoord
    exact hne h01.symm
  have hshift_cov : ∀ p r, TauCeti.covMatrix (shiftedMeasure (ν₀ p) (a p r)) =
      Matrix.diagonal (δ p) := fun p r ↦ covMatrix_shifted_gaussian (hδ_nn p) (a p r)
  have hshift_mean : ∀ p r, ∫ z, z ∂(shiftedMeasure (ν₀ p) (a p r)) = a p r := fun p r ↦ by
    rw [shiftedMeasure_def]
    have hmap : ∫ z, z ∂((ν₀ p).map (· + a p r)) = ∫ x, (x + a p r) ∂(ν₀ p) :=
      integral_map (continuous_id.add continuous_const).aemeasurable
        aestronglyMeasurable_id
    have h1 : Integrable (fun x : E[d p] ↦ x) (ν₀ p) := (h4 p).integrable (by norm_num)
    rw [hmap, integral_add h1 (integrable_const _), hmean0 p, zero_add, integral_const,
      probReal_univ, one_smul]
  have hshift4 : ∀ p r, MemLp id 4 (shiftedMeasure (ν₀ p) (a p r)) := fun p r ↦ by
    rw [shiftedMeasure_def, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
    exact (h4 p).add (memLp_const _)
  have hcov_blk : ∀ p (k₁ k₂ : Fin 2),
      multiSampleCovBlock lam (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel k₁ k₂ =
        ((if k₁ = k₂ then (1 : ℝ) else 0) - 2⁻¹) • Matrix.diagonal (δ p) := by
    intro p k₁ k₂
    rw [multiSampleCovBlock_def]
    have hkern : ∀ i j k : Fin 2,
        kernelCovBlock (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel i j k =
          Matrix.diagonal (δ p) := fun i j k ↦ by
      rw [← hshift_cov p k]
      ext u v; rw [kernelCovBlock_apply, TauCeti.covMatrix_apply]
      have hint_r : ∀ r, Integrable id (shiftedMeasure (ν₀ p) (a p r)) := fun r ↦
        (hshift4 p r).integrable (by norm_num)
      have hid : ∀ m z, condKernelRight (fun r ↦ shiftedMeasure (ν₀ p) (a p r))
          linearKernel m k z = -(z - a p k) := fun m z ↦ by
        have hmean_k : ∫ x, x ∂(shiftedMeasure (ν₀ p) (a p k)) = a p k := hshift_mean p k
        rw [condKernelRight_linearKernel hint_r m k z, hmean_k]
      simp_rw [hid]
      let νp := fun r ↦ shiftedMeasure (ν₀ p) (a p r)
      have hid_neg : ∀ z : E[d p], (-(z - a p k)) u * (-(z - a p k)) v =
          (z - a p k) u * (z - a p k) v := fun z ↦ by
        rw [PiLp.neg_apply, PiLp.neg_apply, neg_mul_neg]
      simp_rw [hid_neg]
      have hint_ku : Integrable (fun w : E[d p] ↦ w u) (νp k) := (hint_r k).eval_piLp u
      have hint_kv : Integrable (fun w : E[d p] ↦ w v) (νp k) := (hint_r k).eval_piLp v
      have hadd_l := covariance_add_const_left (Y := fun w : E[d p] ↦ w v)
        hint_ku (-(a p k u))
      have hadd_r := covariance_add_const_right (X := fun w : E[d p] ↦ w u + -(a p k u))
        hint_kv (-(a p k v))
      have hsub_cov : cov[fun w : E[d p] ↦ (w - a p k) u, fun w : E[d p] ↦ (w - a p k) v; νp k] =
          cov[fun w : E[d p] ↦ w u, fun w : E[d p] ↦ w v; νp k] := by
        have hf : (fun w : E[d p] ↦ (w - a p k) u) = fun w ↦ w u + -(a p k u) := by
          ext w; simp [sub_eq_add_neg]
        have hg : (fun w : E[d p] ↦ (w - a p k) v) = fun w ↦ w v + -(a p k v) := by
          ext w; simp [sub_eq_add_neg]
        rw [hf, hg, hadd_r, hadd_l]
      have hsub_mem2 : MemLp (fun w : E[d p] ↦ w - a p k) 2 (νp k) :=
        ((hshift4 p k).mono_exponent (by norm_num)).sub (memLp_const (a p k))
      have hcov_sub := covariance_eq_sub (hsub_mem2.eval_piLp u) (hsub_mem2.eval_piLp v)
      have hsub0 : ∀ s : Fin (d p), ∫ w : E[d p], (w - a p k) s ∂(νp k) = 0 := fun s ↦ by
        have h1 : Integrable (fun w : E[d p] ↦ w s) (νp k) := (hint_r k).eval_piLp s
        simp_rw [PiLp.sub_apply]
        rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
          one_mul]
        have hv := eval_integral_piLp (fun r ↦ (hint_r k).eval_piLp r) s
        change (∫ w : E[d p], w ∂(νp k)) s = ∫ w : E[d p], w s ∂(νp k) at hv
        rw [← hv]; dsimp only [νp]; rw [hshift_mean p k, sub_self]
      have hcov_sub' : cov[fun w : E[d p] ↦ (w - a p k) u, fun w : E[d p] ↦ (w - a p k) v; νp k] =
          ∫ w : E[d p], (w - a p k) u * (w - a p k) v ∂(νp k) -
            (∫ w : E[d p], (w - a p k) u ∂(νp k)) * ∫ w : E[d p], (w - a p k) v ∂(νp k) :=
        hcov_sub
      change ∫ w : E[d p], (w - a p k) u * (w - a p k) v ∂(νp k) =
        cov[fun w : E[d p] ↦ w u, fun w : E[d p] ↦ w v; νp k]
      rw [← hsub_cov, hcov_sub', hsub0 u, hsub0 v, mul_zero, sub_zero]
    simp_rw [hkern]
    have hlam2 : ∑ l : Fin 2, lam l • (Matrix.diagonal (δ p) - Matrix.diagonal (δ p) -
        Matrix.diagonal (δ p)) = (-1 : ℝ) • Matrix.diagonal (δ p) := by
      simp only [sub_self, zero_sub, smul_neg, Fin.sum_univ_two, lam]
      ext u v
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply]
      ring
    have hsqrt_lam : √(lam k₁ * lam k₂) = 2⁻¹ := by
      dsimp only [lam]; rw [← sq, Real.sqrt_sq (by norm_num)]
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
    let b0 := twoSampleAltNonVacBasis (d p)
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
        dsimp only [b0, twoSampleAltNonVacBasis]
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
  have htail : IsUniformEigenvalueTail (fun p ↦ 2 * d p)
      (fun p ↦ multiSampleCovEigenvalues lam
        (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel) := by
    refine isUniformEigenvalueTail_of_le_summable (ρ := fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k)
      (by simpa only [one_div] using summable_geometric_two) fun p k ↦ ?_
    have hsum1 : 1 ≤ ∑ j : Fin (2 * d p),
        (multiSampleCovEigenvalues lam (fun r ↦ shiftedMeasure (ν₀ p) (a p r))
          linearKernel j) ^ 2 := by
      have hk0 : (0 : Fin (2 * d p)).1 < d p := by dsimp [d]; omega
      have h0 : multiSampleCovEigenvalues lam (fun r ↦ shiftedMeasure (ν₀ p) (a p r))
          linearKernel 0 = 1 := by rw [hsorted_eq p]; simp [δ]
      calc (1 : ℝ) = (multiSampleCovEigenvalues lam
          (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel 0) ^ 2 := by rw [h0, one_pow]
        _ ≤ _ := Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
    refine (div_le_self (multiSampleCovEigenvalues_nonneg (fun r ↦ (hlam_pos r).le)
      (fun r s ↦ memLp_linearKernel ((hshift4 p r).mono_exponent (by norm_num))
        ((hshift4 p s).mono_exponent (by norm_num))) k) (Real.one_le_sqrt.mpr hsum1)).trans ?_
    rw [hsorted_eq p]; dsimp only
    split_ifs with hlt
    · rfl
    · positivity
  have hsep : ∀ p : ℕ, (1 : ℝ) ≤ ‖a p 0 - a p 1‖ ^ 2 /
      √(2 * ∑ i : Fin (2 * d p), (multiSampleCovEigenvalues lam
        (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel i) ^ 2) := fun p ↦ by
    have hdiff_norm : ‖a p 0 - a p 1‖ ^ 2 = 4 := by
      have ha0 : a p 0 = 0 := by simp [a]
      have ha1 : a p 1 = (2 : ℝ) • EuclideanSpace.basisFun (Fin (d p)) ℝ 0 := by simp [a]
      rw [ha0, zero_sub, norm_neg, ha1, norm_smul, Real.norm_of_nonneg zero_le_two,
        (EuclideanSpace.basisFun (Fin (d p)) ℝ).norm_eq_one, mul_one]
      norm_num
    have hsum_sq_le : ∑ i : Fin (2 * d p), (multiSampleCovEigenvalues lam
        (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel i) ^ 2 ≤ 4 / 3 := by
      rw [hsorted_eq p]
      have hle_sum : ∑ i : Fin (2 * d p),
          (if hm : i.1 < d p then δ p ⟨i.1, hm⟩ else 0) ^ 2 ≤
          ∑ k ∈ Finset.range (d p), ((4 : ℝ)⁻¹ ^ k) := by
        have hpt : ∀ i : Fin (2 * d p),
            (if hm : i.1 < d p then δ p ⟨i.1, hm⟩ else 0) ^ 2 =
              if i.1 < d p then (4 : ℝ)⁻¹ ^ i.1 else 0 := fun i ↦ by
          by_cases hm : i.1 < d p
          · simp only [hm, ↓reduceDIte, ↓reduceIte, δ]
            rw [← pow_mul, mul_comm i.1 2, pow_mul]
            norm_num
          · simp [hm]
        simp_rw [hpt]
        have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin (2 * d p) ↦ i.1 < d p)
          (fun i ↦ if i.1 < d p then (4 : ℝ)⁻¹ ^ i.1 else 0)).symm
        have hzeros : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * d p) ↦ ¬i.1 < d p),
            (if i.1 < d p then (4 : ℝ)⁻¹ ^ i.1 else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [hi]
        have hhead : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * d p) ↦ i.1 < d p),
            (if i.1 < d p then (4 : ℝ)⁻¹ ^ i.1 else 0) =
            ∑ k ∈ Finset.range (d p), (4 : ℝ)⁻¹ ^ k := by
          have heq1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * d p) ↦ i.1 < d p),
              (if i.1 < d p then (4 : ℝ)⁻¹ ^ i.1 else 0) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * d p) ↦ i.1 < d p), (4 : ℝ)⁻¹ ^ i.1 :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
          rw [heq1, ← Finset.sum_image (f := fun k : ℕ ↦ (4 : ℝ)⁻¹ ^ k)
            (fun _ _ _ _ h ↦ Fin.ext h)]
          refine Finset.sum_congr (Finset.ext fun m ↦ ?_) fun _ _ ↦ rfl
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hm; exact ⟨⟨m, by dsimp [d] at hm ⊢; omega⟩, hm, rfl⟩
        linarith [hsplit]
      have hgeom : ∑ k ∈ Finset.range (d p), ((4 : ℝ)⁻¹ ^ k) ≤ 4 / 3 := by
        rw [geom_sum_eq (by norm_num : (4 : ℝ)⁻¹ ≠ 1)]
        have hp : 0 ≤ (4 : ℝ)⁻¹ ^ d p := by positivity
        have h1 : 1 - (4 : ℝ)⁻¹ ^ d p ≤ 1 := by linarith
        calc ((4 : ℝ)⁻¹ ^ d p - 1) / ((4 : ℝ)⁻¹ - 1) = (1 - (4 : ℝ)⁻¹ ^ d p) * (4 / 3) := by ring
          _ ≤ 1 * (4 / 3) := mul_le_mul_of_nonneg_right h1 (by norm_num)
          _ = 4 / 3 := one_mul _
      exact hle_sum.trans hgeom
    have hσ_le : √(2 * ∑ i : Fin (2 * d p), (multiSampleCovEigenvalues lam
        (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel i) ^ 2) ≤ 4 := by
      calc _ ≤ √(2 * (4 / 3)) := Real.sqrt_le_sqrt (by linarith)
        _ ≤ √(16 : ℝ) := Real.sqrt_le_sqrt (by norm_num)
        _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hσ_pos : 0 < √(2 * ∑ i : Fin (2 * d p), (multiSampleCovEigenvalues lam
        (fun r ↦ shiftedMeasure (ν₀ p) (a p r)) linearKernel i) ^ 2) :=
      Real.sqrt_pos.mpr (mul_pos zero_lt_two (sum_sq_multiSampleCovEigenvalues_pos_of_ne_zero
        (hcov_ne p)))
    rw [hdiff_norm]
    exact (one_le_div hσ_pos).mpr hσ_le
  have hpower : ∀ {α : ℝ}, 0 < α → α < 1 →
      Tendsto (fun n : ℕ ↦ ⨆ p : ℕ,
        |kernelLocationTestRejectionProb (nk n) lam (ν₀ p) (a p) linearKernel α - 1|)
        atTop (𝓝 0) := fun hα0 hα1 ↦
    tendsto_sup_abs_kernelLocationTest_linearKernel_twoSample_power_sub_one hnk_pos hn_top
      hlam_pos hlam_tend h4 a hcov_ne htail zero_lt_one hsep hα0 hα1
  exact ⟨hnk_pos, hn_top, hlam_pos, hlam_tend, h4, hnot_null, hcov_ne, htail, hsep, hpower⟩

end NonVacuity

end Papers.arxiv_2403_16328
