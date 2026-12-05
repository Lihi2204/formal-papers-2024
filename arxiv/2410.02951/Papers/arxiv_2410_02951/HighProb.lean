module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators with $L$-mixing Time-series Data",
   arXiv:2410.02951, https://arxiv.org/abs/2410.02951v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02951.Defs
public import Papers.arxiv_2410_02951.SubgaussianComparison

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Papers.arxiv_2410_02951.Convergence
import Papers.arxiv_2410_02951.SpectralMixing

/-!
# High-Probability Spectral Error Bounds and Sub-Gaussian Moment Corollary

Proves the high-probability Frobenius-norm concentration theorem from
polynomial growth in `q` of the $L^q$ bound constant `b_q`, together with the full sub-Gaussian
corollary combining `prop:comparison` and `thm:highProb`,
under standard Lean axioms, for both `repairedBq` and the literal `arXiv:2410.02951v2` constant
`paperBq` in the overlapping Welch (`1 ≤ K ≤ M`) and Bartlett (`K = M ≥ 1`) regimes.

## Main declarations

- `Papers.arxiv_2410_02951.thm_highProb_of_lpNorm_bound`,
  `Papers.arxiv_2410_02951.thm_highProb_of_lpNorm_bound_real`:
  optimized Markov concentration bounds from polynomial $L^q$ moment growth
  `lpNorm μ q g ≤ f₀ * q ^ r`.
- `Papers.arxiv_2410_02951.thm_highProb_centered`,
  `Papers.arxiv_2410_02951.thm_highProb`,
  `Papers.arxiv_2410_02951.thm_highProb_batch`,
  `Papers.arxiv_2410_02951.thm_highProb_batch_real`,
  `Papers.arxiv_2410_02951.thm_highProb_bartlett`,
  `Papers.arxiv_2410_02951.thm_highProb_welch`:
  high-probability concentration bounds for iterative and batch spectral
  estimators under `repairedBq` polynomial growth.
- `Papers.arxiv_2410_02951.thm_highProb_centered_paperBq`,
  `Papers.arxiv_2410_02951.thm_highProb_paperBq`,
  `Papers.arxiv_2410_02951.thm_highProb_batch_paperBq`,
  `Papers.arxiv_2410_02951.thm_highProb_batch_real_paperBq`,
  `Papers.arxiv_2410_02951.thm_highProb_bartlett_paperBq`,
  `Papers.arxiv_2410_02951.thm_highProb_welch_overlap_paperBq`:
  literal `arXiv:2410.02951v2` (`paperBq`) high-probability concentration bounds in the
  overlapping Welch (`1 ≤ K ≤ M`) and Bartlett (`K = M ≥ 1`)
  regimes.
- `Papers.arxiv_2410_02951.cor_subGaussianMoments_centered`,
  `Papers.arxiv_2410_02951.cor_subGaussianMoments`:
  full statement of Corollary 1 under `repairedBq`.
- `Papers.arxiv_2410_02951.cor_subGaussianMoments_centered_paperBq`,
  `Papers.arxiv_2410_02951.cor_subGaussianMoments_paperBq`:
  literal `arXiv:2410.02951v2` (`paperBq`) statement of Corollary 1 in the overlapping Welch
  regime (`1 ≤ K ≤ M`).

## Source correspondence

Corresponds to Theorem 2, Corollary 1,
and Section 5.3 of `main.tex` (`arXiv:2410.02951v2`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Matrix.Norms.Frobenius

namespace Papers.arxiv_2410_02951

/-! ### Section 1: Optimized Markov inequality from polynomial $L^q$ growth -/

section HighProbMarkov

private lemma one_le_logb_two_logb_two_hp {k : ℕ} (hk : 4 ≤ k) :
    1 ≤ Real.logb 2 (Real.logb 2 k) := by
  have hk_real : (2 : ℝ) ^ (2 : ℕ) ≤ k := by
    have h4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h2_le : 2 ≤ Real.logb 2 k := by
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
      _ ≤ Real.logb 2 k := Real.logb_le_logb_of_le one_lt_two (by norm_num) hk_real
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
    _ ≤ Real.logb 2 (Real.logb 2 k) :=
        Real.logb_le_logb_of_le one_lt_two (by norm_num) h2_le

/-- Optimized Markov tail inequality: if `lpNorm μ q g ≤ f₀ * q ^ r` for all `q ≥ 1`, then
`μ {ω | f₀ * exp r * max 1 ((log ν⁻¹)^r / r^r) < ‖g ω‖} ≤ ENNReal.ofReal ν`. -/
theorem thm_highProb_of_lpNorm_bound {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {g : Ω → E}
    (hg_mem : ∀ q : ℝ, 1 ≤ q → MemLp g (ENNReal.ofReal q) μ)
    {f₀ r ν : ℝ} (hf₀ : 0 < f₀) (hr : 0 < r) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hbound : ∀ q : ℝ, 1 ≤ q → lpNorm μ q g ≤ f₀ * q ^ r) :
    let thresh : ℝ := f₀ * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r)
    μ {ω | thresh < ‖g ω‖} ≤ ENNReal.ofReal ν := by
  intro thresh
  have hinv_gt : 1 < ν⁻¹ := one_lt_inv₀ hν0 |>.mpr hν1
  have hlog_pos : 0 < Real.log ν⁻¹ := Real.log_pos hinv_gt
  let q : ℝ := max 1 (Real.log ν⁻¹ / r)
  have hq1 : 1 ≤ q := le_max_left 1 _
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  have hq_pow : q ^ r = max 1 ((Real.log ν⁻¹) ^ r / r ^ r) := by
    dsimp only [q]
    by_cases hcase : 1 ≤ Real.log ν⁻¹ / r
    · have hpow_ge : 1 ≤ (Real.log ν⁻¹ / r) ^ r := Real.one_le_rpow hcase hr.le
      rw [max_eq_right hcase, Real.div_rpow hlog_pos.le hr.le]
      rw [← Real.div_rpow hlog_pos.le hr.le, max_eq_right hpow_ge]
    · have hle : Real.log ν⁻¹ / r ≤ 1 := (not_le.mp hcase).le
      have hpow_le : (Real.log ν⁻¹ / r) ^ r ≤ 1 := by
        calc (Real.log ν⁻¹ / r) ^ r ≤ 1 ^ r :=
              Real.rpow_le_rpow (div_nonneg hlog_pos.le hr.le) hle hr.le
          _ = 1 := Real.one_rpow r
      rw [max_eq_left hle, Real.one_rpow]
      rw [← Real.div_rpow hlog_pos.le hr.le, max_eq_left hpow_le]
  have hthresh_eq : thresh = f₀ * Real.exp r * q ^ r := by
    dsimp [thresh]
    rw [hq_pow]
  have hthresh_pos : 0 < thresh := by
    rw [hthresh_eq]
    exact mul_pos (mul_pos hf₀ (Real.exp_pos r)) (Real.rpow_pos_of_pos hq_pos r)
  have hmem := hg_mem q hq1
  have hmarkov : μ {ω | ENNReal.ofReal thresh ≤ ‖g ω‖ₑ} ≤
      (eLpNorm g (ENNReal.ofReal q) μ / ENNReal.ofReal thresh) ^ q := by
    have h1 := meas_ge_le_mul_pow_eLpNorm_eNorm μ
      (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
      (f := g) (ε := ENNReal.ofReal thresh)
      (ENNReal.ofReal_pos.mpr hthresh_pos).ne' (fun htop ↦ absurd htop ENNReal.ofReal_ne_top)
    rw [ENNReal.toReal_ofReal hq_pos.le] at h1
    refine h1.trans_eq ?_
    rw [ENNReal.div_rpow_of_nonneg _ _ hq_pos.le, div_eq_mul_inv, mul_comm, ENNReal.inv_rpow]
  have hsub : {ω | thresh < ‖g ω‖} ⊆ {ω | ENNReal.ofReal thresh ≤ ‖g ω‖ₑ} := by
    intro ω hω
    change thresh < ‖g ω‖ at hω
    change ENNReal.ofReal thresh ≤ ‖g ω‖ₑ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hω.le
  have hel_le : eLpNorm g (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (f₀ * q ^ r) := by
    have hb := hbound q hq1
    rw [lpNorm_def] at hb
    rw [← ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal hb
  have hdiv_le : eLpNorm g (ENNReal.ofReal q) μ / ENNReal.ofReal thresh ≤
      ENNReal.ofReal (Real.exp (-r)) := by
    calc eLpNorm g (ENNReal.ofReal q) μ / ENNReal.ofReal thresh
        ≤ ENNReal.ofReal (f₀ * q ^ r) / ENNReal.ofReal thresh :=
          ENNReal.div_le_div_right hel_le _
      _ = ENNReal.ofReal ((f₀ * q ^ r) / thresh) :=
          (ENNReal.ofReal_div_of_pos hthresh_pos).symm
      _ = ENNReal.ofReal (Real.exp (-r)) := by
          congr 1
          rw [hthresh_eq, Real.exp_neg]
          have hqr : q ^ r ≠ 0 := (Real.rpow_pos_of_pos hq_pos r).ne'
          field_simp [hf₀.ne', hqr]
  have hpow_le : (eLpNorm g (ENNReal.ofReal q) μ / ENNReal.ofReal thresh) ^ q ≤
      ENNReal.ofReal (Real.exp (-r * q)) := by
    calc (eLpNorm g (ENNReal.ofReal q) μ / ENNReal.ofReal thresh) ^ q
        ≤ (ENNReal.ofReal (Real.exp (-r))) ^ q :=
          ENNReal.rpow_le_rpow hdiv_le hq_pos.le
      _ = ENNReal.ofReal ((Real.exp (-r)) ^ q) :=
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos (-r)).le hq_pos.le
      _ = ENNReal.ofReal (Real.exp (-r * q)) := by
          rw [← Real.exp_mul]
  have hexp_le : Real.exp (-r * q) ≤ ν := by
    have hlog_le : Real.log ν⁻¹ ≤ r * q := by
      have hdiv : Real.log ν⁻¹ / r ≤ q := le_max_right 1 _
      exact ((div_le_iff₀ hr).mp hdiv).trans_eq (mul_comm q r)
    have hneg : -r * q ≤ Real.log ν := by
      rw [Real.log_inv] at hlog_le
      linarith
    calc Real.exp (-r * q) ≤ Real.exp (Real.log ν) := Real.exp_le_exp.mpr hneg
      _ = ν := Real.exp_log hν0
  exact (measure_mono hsub).trans (hmarkov.trans (hpow_le.trans (ENNReal.ofReal_le_ofReal hexp_le)))

/-- Probability-real (`μ.real`) version of `thm_highProb_of_lpNorm_bound`. -/
theorem thm_highProb_of_lpNorm_bound_real {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {g : Ω → E}
    (hg_mem : ∀ q : ℝ, 1 ≤ q → MemLp g (ENNReal.ofReal q) μ)
    {f₀ r ν : ℝ} (hf₀ : 0 < f₀) (hr : 0 < r) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hbound : ∀ q : ℝ, 1 ≤ q → lpNorm μ q g ≤ f₀ * q ^ r) :
    let thresh : ℝ := f₀ * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r)
    μ.real {ω | thresh < ‖g ω‖} ≤ ν := by
  intro thresh
  have h_enn := thm_highProb_of_lpNorm_bound hg_mem hf₀ hr hν0 hν1 hbound
  dsimp only at h_enn
  rw [Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn).trans_eq (ENNReal.toReal_ofReal hν0.le)

end HighProbMarkov

/-! ### Section 2: High-probability estimator bounds -/

section EstimatorHighProb

private lemma memLp_iterSpectralEstimator_sub {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n M K k : ℕ} (hK : 1 ≤ K)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1) (C : Matrix (Fin n) (Fin n) ℂ)
    {q : ℝ} (hq : 1 ≤ q) :
    MemLp (fun ω ↦ iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - C)
      (ENNReal.ofReal q) μ := by
  have hZ_mix := prop_mixingMatrices_isDiscLMixing hy hzero hK hw
  have hsum_mem : MemLp (fun ω ↦ ((k : ℂ)⁻¹) • ∑ i ∈ Finset.range k,
      matrixFrobeniusEquiv n (spectralMatrix y M K w i ω) - matrixFrobeniusEquiv n C)
      (ENNReal.ofReal q) μ := by
    have h_each : ∀ i : ℕ, MemLp (fun ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω))
        (ENNReal.ofReal q) μ := fun i ↦ by
      rw [memLp_iff]
      refine lt_of_le_of_lt ?_ (isDiscMBounded_iff.mp hZ_mix.mBounded q hq)
      rw [discMomentBoundENN_def]
      exact le_iSup (fun r : ℕ ↦ eLpNorm
        (fun ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w r ω))
        (ENNReal.ofReal q) μ) i
    exact ((memLp_finsetSum (Finset.range k) fun i _ ↦ h_each i).const_smul ((k : ℂ)⁻¹)).sub
      (memLp_const (matrixFrobeniusEquiv n C))
  have hpt : ∀ ω, matrixFrobeniusEquiv n
      (iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - C) =
      ((k : ℂ)⁻¹) • ∑ i ∈ Finset.range k,
        matrixFrobeniusEquiv n (spectralMatrix y M K w i ω) - matrixFrobeniusEquiv n C := fun ω ↦ by
    rw [iterSpectralEstimator_eq_avg, map_sub, map_smul, map_sum]
  have hsm : AEStronglyMeasurable
      (fun ω ↦ iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - C) μ := by
    have hpre := (matrixFrobeniusEquiv n).symm.continuous.comp_aestronglyMeasurable
      hsum_mem.aestronglyMeasurable
    refine hpre.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← hpt ω, LinearIsometryEquiv.symm_apply_apply]
  have hel_eq : eLpNorm (fun ω ↦ iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - C)
      (ENNReal.ofReal q) μ =
      eLpNorm (fun ω ↦ ((k : ℂ)⁻¹) • ∑ i ∈ Finset.range k,
        matrixFrobeniusEquiv n (spectralMatrix y M K w i ω) - matrixFrobeniusEquiv n C)
        (ENNReal.ofReal q) μ :=
    eLpNorm_congr_norm_ae hsm hsum_mem.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [← hpt ω, (matrixFrobeniusEquiv n).norm_map])
  rw [memLp_iff, hel_eq]
  exact hsum_mem.eLpNorm_lt_top

private lemma highProb_of_lpNorm_logb_bound {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1) (C : Matrix (Fin n) (Fin n) ℂ)
    {bq : ℝ → ℝ} {c r ν : ℝ} (hc : 0 < c) (hr : 0 < r) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hmain : ∀ q : ℝ, 1 ≤ q →
      lpNorm μ q (fun ω ↦ iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - C) ≤
        bq q * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k))
    (hpoly : ∀ q : ℝ, 1 ≤ q → bq q ≤ c * q ^ r) :
    let fk : ℝ := c * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k)
    μ {ω | fk * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
        ‖iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - C‖} ≤
      ENNReal.ofReal ν := by
  intro fk
  have hlog_ge : 1 ≤ Real.logb 2 (Real.logb 2 k) := one_le_logb_two_logb_two_hp hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hfk_pos : 0 < fk :=
    mul_pos hc (div_pos (zero_lt_one.trans_le hlog_ge) (Real.sqrt_pos.mpr hk_pos))
  have hlog_nn : 0 ≤ Real.logb 2 (Real.logb 2 k) / Real.sqrt k :=
    div_nonneg (zero_lt_one.trans_le hlog_ge).le (Real.sqrt_nonneg k)
  refine thm_highProb_of_lpNorm_bound
    (fun q hq ↦ memLp_iterSpectralEstimator_sub hK hy hzero hw C hq)
    hfk_pos hr hν0 hν1 fun q hq ↦ ?_
  calc lpNorm μ q (fun ω ↦
        iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - C)
      ≤ bq q * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k) := hmain q hq
    _ ≤ (c * q ^ r) * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k) :=
        mul_le_mul_of_nonneg_right (hpoly q hq) hlog_nn
    _ = fk * q ^ r := by dsimp [fk]; ring

/-- Centered high-probability bound (`\label{thm:highProb}` without stationarity) for
`iterSpectralEstimator` around `expEst = 𝔼[Φ̂_k(s)]`. -/
theorem thm_highProb_centered {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1)
    {c r ν : ℝ} (hc : 0 < c) (hr : 0 < r) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hpoly : ∀ q : ℝ, 1 ≤ q →
      repairedBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) ≤
        c * q ^ r) :
    let expEst : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ
    let fk : ℝ := c * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k)
    μ {ω | fk * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
        ‖iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst‖} ≤
      ENNReal.ofReal ν :=
  highProb_of_lpNorm_logb_bound hk hK hy hzero hw _ hc hr hν0 hν1
    (fun _ hq ↦ theorem_main_centered hk hK hy hzero hw hq) hpoly

/-- High-probability concentration theorem: under polynomial growth of
`repairedBq` in `q`, `‖iterSpectralEstimator ... - barZ‖_F` exceeds
`c * (log₂(log₂ k) / √k) * e^r * max 1 ((ln ν⁻¹)^r / r^r)` with probability `≤ ν`. -/
theorem thm_highProb {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1)
    {c r ν : ℝ} (hc : 0 < c) (hr : 0 < r) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hpoly : ∀ q : ℝ, 1 ≤ q →
      repairedBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) ≤
        c * q ^ r) :
    let barZ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ
    let fk : ℝ := c * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k)
    μ {ω | fk * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
        ‖iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - barZ‖} ≤
      ENNReal.ofReal ν :=
  highProb_of_lpNorm_logb_bound hk hK hy hzero hw _ hc hr hν0 hν1
    (fun _ hq ↦ theorem_main hk hK hy hzero hstat hw hq) hpoly

/-- Batch-estimator (`spectralEstimator`) version of `thm_highProb`. -/
theorem thm_highProb_batch {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1)
    {c r ν : ℝ} (hc : 0 < c) (hr : 0 < r) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hpoly : ∀ q : ℝ, 1 ≤ q →
      repairedBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) ≤
        c * q ^ r) :
    let barZ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ
    let fk : ℝ := c * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k)
    μ {ω | fk * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
        ‖spectralEstimator y M K w k ω - barZ‖} ≤
      ENNReal.ofReal ν := by
  have heq : (fun ω ↦ spectralEstimator y M K w k ω) =
      fun ω ↦ iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k := by
    ext ω a b
    rw [iterSpectralEstimator_eq_avg, spectralEstimator_def]
  simpa only [heq] using thm_highProb hk hK hy hzero hstat hw hc hr hν0 hν1 hpoly

/-- `μ.real`-valued version of `thm_highProb_batch`. -/
theorem thm_highProb_batch_real {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1)
    {c r ν : ℝ} (hc : 0 < c) (hr : 0 < r) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hpoly : ∀ q : ℝ, 1 ≤ q →
      repairedBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) ≤
        c * q ^ r) :
    let barZ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ
    let fk : ℝ := c * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k)
    μ.real {ω | fk * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
        ‖spectralEstimator y M K w k ω - barZ‖} ≤ ν := by
  have h := thm_highProb_batch hk hK hy hzero hstat hw hc hr hν0 hν1 hpoly
  dsimp only at h ⊢
  rw [Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hν0.le)

/-- Bartlett specialization (`K = M ≥ 1`) of `thm_highProb`. -/
theorem thm_highProb_bartlett {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M k : ℕ} (hM : 1 ≤ M) (hk : 4 ≤ k)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R) (s : ℝ)
    {c r ν : ℝ} (hc : 0 < c) (hr : 0 < r) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hpoly : ∀ q : ℝ, 1 ≤ q →
      repairedBq M M q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) ≤
        c * q ^ r) :
    let w := bartlettFourierWeight M s
    let barZ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M M w 0 ω a b ∂μ
    let fk : ℝ := c * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k)
    μ {ω | fk * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
        ‖spectralEstimator y M M w k ω - barZ‖} ≤
      ENNReal.ofReal ν :=
  thm_highProb_batch hk hM hy hzero hstat (sum_norm_sq_bartlettFourierWeight hM s)
    hc hr hν0 hν1 hpoly

/-- Welch specialization (`w = welchFourierWeight v s` for nonzero `v`) of `thm_highProb`. -/
theorem thm_highProb_welch {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R) {v : Fin M → ℝ} (hv : v ≠ 0) (s : ℝ)
    {c r ν : ℝ} (hc : 0 < c) (hr : 0 < r) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hpoly : ∀ q : ℝ, 1 ≤ q →
      repairedBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) ≤
        c * q ^ r) :
    let w := welchFourierWeight v s
    let barZ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ
    let fk : ℝ := c * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k)
    μ {ω | fk * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
        ‖spectralEstimator y M K w k ω - barZ‖} ≤
      ENNReal.ofReal ν :=
  thm_highProb_batch hk hK hy hzero hstat (sum_norm_sq_welchFourierWeight hv s)
    hc hr hν0 hν1 hpoly

/-- Centered high-probability bound (`\label{thm:highProb}` without stationarity) for
`iterSpectralEstimator` around `expEst = 𝔼[Φ̂_k(s)]` under literal `paperBq` polynomial growth
in the overlapping Welch regime (`1 ≤ K ≤ M`). -/
theorem thm_highProb_centered_paperBq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K) (hKM : K ≤ M)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1)
    {c r ν : ℝ} (hc : 0 < c) (hr : 0 < r) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hpoly : ∀ q : ℝ, 1 ≤ q →
      paperBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) ≤
        c * q ^ r) :
    let expEst : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ
    let fk : ℝ := c * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k)
    μ {ω | fk * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
        ‖iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst‖} ≤
      ENNReal.ofReal ν :=
  highProb_of_lpNorm_logb_bound hk hK hy hzero hw _ hc hr hν0 hν1
    (fun _ hq ↦ theorem_main_centered_paperBq hk hK hKM hy hzero hw hq) hpoly

/-- Literal `arXiv:2410.02951v2` high-probability concentration theorem:
under polynomial growth of `paperBq` in `q` in the overlapping Welch regime (`1 ≤ K ≤ M`),
`‖iterSpectralEstimator ... - barZ‖_F` exceeds
`c * (log₂(log₂ k) / √k) * e^r * max 1 ((ln ν⁻¹)^r / r^r)` with probability `≤ ν`. -/
theorem thm_highProb_paperBq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K) (hKM : K ≤ M)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1)
    {c r ν : ℝ} (hc : 0 < c) (hr : 0 < r) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hpoly : ∀ q : ℝ, 1 ≤ q →
      paperBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) ≤
        c * q ^ r) :
    let barZ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ
    let fk : ℝ := c * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k)
    μ {ω | fk * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
        ‖iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - barZ‖} ≤
      ENNReal.ofReal ν :=
  highProb_of_lpNorm_logb_bound hk hK hy hzero hw _ hc hr hν0 hν1
    (fun _ hq ↦ theorem_main_paperBq hk hK hKM hy hzero hstat hw hq) hpoly

/-- Batch-estimator (`spectralEstimator`) version of `thm_highProb_paperBq` (`1 ≤ K ≤ M`). -/
theorem thm_highProb_batch_paperBq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K) (hKM : K ≤ M)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1)
    {c r ν : ℝ} (hc : 0 < c) (hr : 0 < r) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hpoly : ∀ q : ℝ, 1 ≤ q →
      paperBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) ≤
        c * q ^ r) :
    let barZ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ
    let fk : ℝ := c * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k)
    μ {ω | fk * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
        ‖spectralEstimator y M K w k ω - barZ‖} ≤
      ENNReal.ofReal ν := by
  have heq : (fun ω ↦ spectralEstimator y M K w k ω) =
      fun ω ↦ iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k := by
    ext ω a b
    rw [iterSpectralEstimator_eq_avg, spectralEstimator_def]
  simpa only [heq] using thm_highProb_paperBq hk hK hKM hy hzero hstat hw hc hr hν0 hν1 hpoly

/-- `μ.real`-valued version of `thm_highProb_batch_paperBq` (`1 ≤ K ≤ M`). -/
theorem thm_highProb_batch_real_paperBq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K) (hKM : K ≤ M)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R)
    {w : Fin M → ℂ} (hw : ∑ m : Fin M, ‖w m‖ ^ 2 = 1)
    {c r ν : ℝ} (hc : 0 < c) (hr : 0 < r) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hpoly : ∀ q : ℝ, 1 ≤ q →
      paperBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) ≤
        c * q ^ r) :
    let barZ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ
    let fk : ℝ := c * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k)
    μ.real {ω | fk * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
        ‖spectralEstimator y M K w k ω - barZ‖} ≤ ν := by
  have h := thm_highProb_batch_paperBq hk hK hKM hy hzero hstat hw hc hr hν0 hν1 hpoly
  dsimp only at h ⊢
  rw [Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hν0.le)

/-- Bartlett specialization (`K = M ≥ 1`) of `thm_highProb_batch_paperBq`. -/
theorem thm_highProb_bartlett_paperBq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M k : ℕ} (hM : 1 ≤ M) (hk : 4 ≤ k)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R) (s : ℝ)
    {c r ν : ℝ} (hc : 0 < c) (hr : 0 < r) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hpoly : ∀ q : ℝ, 1 ≤ q →
      paperBq M M q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) ≤
        c * q ^ r) :
    let w := bartlettFourierWeight M s
    let barZ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M M w 0 ω a b ∂μ
    let fk : ℝ := c * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k)
    μ {ω | fk * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
        ‖spectralEstimator y M M w k ω - barZ‖} ≤
      ENNReal.ofReal ν :=
  thm_highProb_batch_paperBq hk hM le_rfl hy hzero hstat (sum_norm_sq_bartlettFourierWeight hM s)
    hc hr hν0 hν1 hpoly

/-- Overlapping Welch specialization (`1 ≤ K ≤ M`, `w = welchFourierWeight v s` for nonzero
`v : Fin M → ℝ`) of `thm_highProb_batch_paperBq`. -/
theorem thm_highProb_welch_overlap_paperBq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M K k : ℕ} (hk : 4 ≤ k) (hK : 1 ≤ K) (hKM : K ≤ M)
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (hstat : IsSecondOrderStationary μ y R) {v : Fin M → ℝ} (hv : v ≠ 0) (s : ℝ)
    {c r ν : ℝ} (hc : 0 < c) (hr : 0 < r) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hpoly : ∀ q : ℝ, 1 ≤ q →
      paperBq M K q (discMomentBound μ y (4 * q)) (discMixingSum μ ℱplus y (4 * q)) ≤
        c * q ^ r) :
    let w := welchFourierWeight v s
    let barZ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ
    let fk : ℝ := c * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k)
    μ {ω | fk * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
        ‖spectralEstimator y M K w k ω - barZ‖} ≤
      ENNReal.ofReal ν :=
  thm_highProb_batch_paperBq hk hK hKM hy hzero hstat (sum_norm_sq_welchFourierWeight hv s)
    hc hr hν0 hν1 hpoly

end EstimatorHighProb

/-! ### Section 3: Sub-Gaussian high-probability corollary -/

section SubGaussianCorollary

/-- Centered statement of Corollary 1: a causally filtered
sub-Gaussian process with `∑' ℓ, ‖h ℓ‖₂ (ℓ + 1) < ∞` exhibits polynomial growth `b_q ≤ c q^r`
for `repairedBq` and therefore satisfies the high-probability tail bound of `thm_highProb_centered`
for all `k ≥ 4` and `ν ∈ (0, 1)`. -/
theorem cor_subGaussianMoments_centered {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    {ζ : ℤ → Ω → Fin m → ℝ}
    (hζ_meas : ∀ k : ℤ, ∀ i : Fin m, Measurable (fun ω ↦ ζ k ω i))
    (hζ_indep : iIndepFun (fun (p : ℤ × Fin m) ω ↦ ζ p.1 ω p.2) μ)
    (hζ_subg : ∀ k : ℤ, ∀ i : Fin m, HasSubgaussianMGF (fun ω ↦ ζ k ω i) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    {h : ℤ → Matrix (Fin n) (Fin m) ℝ}
    (hcausal : ∀ ℓ : ℤ, ℓ < 0 → h ℓ = 0)
    (hh_sum : Summable (fun ℓ : ℕ ↦ spectralNorm (h ℓ) * ((ℓ : ℝ) + 1)))
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy_eq : ∀ k : ℕ, ∀ ω : Ω, y k ω =
      ∑' ℓ : ℤ, Matrix.toEuclideanLin (h ((k : ℤ) - ℓ)) (WithLp.toLp 2 (ζ ℓ ω)))
    {M K : ℕ} (hK : 1 ≤ K) {w : Fin M → ℂ} (hw : ∑ m₀ : Fin M, ‖w m₀‖ ^ 2 = 1) :
    ∃ c > 0, ∃ r : ℝ, 0 < r ∧
      (∀ q : ℝ, 1 ≤ q →
        repairedBq M K q (discMomentBound μ y (4 * q))
          (discMixingSum μ (subgaussianFutureSigma ζ) y (4 * q)) ≤ c * q ^ r) ∧
      (∀ (k : ℕ), 4 ≤ k → ∀ (ν : ℝ), 0 < ν → ν < 1 →
        let expEst : Matrix (Fin n) (Fin n) ℂ :=
          Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ
        let fk : ℝ := c * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k)
        μ {ω | fk * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
            ‖iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst‖} ≤
          ENNReal.ofReal ν) := by
  have hy_mix := prop_comparison hσ hζ_meas hζ_indep hζ_subg hcausal hh_sum hy_eq
  have hzero := prop_comparison_zeroMean_of_eq hσ hζ_meas hζ_subg hcausal hh_sum hy_eq
  obtain ⟨c, hc, r, hr, hpoly⟩ :=
    cor_subGaussianMoments_polyBound_of_eq hσ hζ_meas hζ_indep hζ_subg hcausal hh_sum hy_eq M K hK
  have hpolyR : ∀ q : ℝ, 1 ≤ q →
      repairedBq M K q (discMomentBound μ y (4 * q))
        (discMixingSum μ (subgaussianFutureSigma ζ) y (4 * q)) ≤ c * q ^ (r : ℝ) :=
    fun q hq ↦ (hpoly q hq).trans_eq (by rw [Real.rpow_natCast])
  refine ⟨c, hc, (r : ℝ), Nat.cast_pos.mpr hr, hpolyR, fun k hk ν hν0 hν1 ↦ ?_⟩
  exact thm_highProb_centered hk hK hy_mix hzero hw hc (Nat.cast_pos.mpr hr) hν0 hν1 hpolyR

/-- Full stationary statement of Corollary 1: under A2 and
second-order stationarity, `repairedBq` grows polynomially in `q` and the `thm:highProb` tail
bound holds against `barZ = 𝔼[z₀]`. -/
theorem cor_subGaussianMoments {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    {ζ : ℤ → Ω → Fin m → ℝ}
    (hζ_meas : ∀ k : ℤ, ∀ i : Fin m, Measurable (fun ω ↦ ζ k ω i))
    (hζ_indep : iIndepFun (fun (p : ℤ × Fin m) ω ↦ ζ p.1 ω p.2) μ)
    (hζ_subg : ∀ k : ℤ, ∀ i : Fin m, HasSubgaussianMGF (fun ω ↦ ζ k ω i) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    {h : ℤ → Matrix (Fin n) (Fin m) ℝ}
    (hcausal : ∀ ℓ : ℤ, ℓ < 0 → h ℓ = 0)
    (hh_sum : Summable (fun ℓ : ℕ ↦ spectralNorm (h ℓ) * ((ℓ : ℝ) + 1)))
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy_eq : ∀ k : ℕ, ∀ ω : Ω, y k ω =
      ∑' ℓ : ℤ, Matrix.toEuclideanLin (h ((k : ℤ) - ℓ)) (WithLp.toLp 2 (ζ ℓ ω)))
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ} (hstat : IsSecondOrderStationary μ y R)
    {M K : ℕ} (hK : 1 ≤ K) {w : Fin M → ℂ} (hw : ∑ m₀ : Fin M, ‖w m₀‖ ^ 2 = 1) :
    ∃ c > 0, ∃ r : ℝ, 0 < r ∧
      (∀ q : ℝ, 1 ≤ q →
        repairedBq M K q (discMomentBound μ y (4 * q))
          (discMixingSum μ (subgaussianFutureSigma ζ) y (4 * q)) ≤ c * q ^ r) ∧
      (∀ (k : ℕ), 4 ≤ k → ∀ (ν : ℝ), 0 < ν → ν < 1 →
        let barZ : Matrix (Fin n) (Fin n) ℂ :=
          Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ
        let fk : ℝ := c * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k)
        μ {ω | fk * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
            ‖spectralEstimator y M K w k ω - barZ‖} ≤
          ENNReal.ofReal ν) := by
  have hy_mix := prop_comparison hσ hζ_meas hζ_indep hζ_subg hcausal hh_sum hy_eq
  have hzero := prop_comparison_zeroMean_of_eq hσ hζ_meas hζ_subg hcausal hh_sum hy_eq
  obtain ⟨c, hc, r, hr, hpoly⟩ :=
    cor_subGaussianMoments_polyBound_of_eq hσ hζ_meas hζ_indep hζ_subg hcausal hh_sum hy_eq M K hK
  have hpolyR : ∀ q : ℝ, 1 ≤ q →
      repairedBq M K q (discMomentBound μ y (4 * q))
        (discMixingSum μ (subgaussianFutureSigma ζ) y (4 * q)) ≤ c * q ^ (r : ℝ) :=
    fun q hq ↦ (hpoly q hq).trans_eq (by rw [Real.rpow_natCast])
  refine ⟨c, hc, (r : ℝ), Nat.cast_pos.mpr hr, hpolyR, fun k hk ν hν0 hν1 ↦ ?_⟩
  exact thm_highProb_batch hk hK hy_mix hzero hstat hw hc (Nat.cast_pos.mpr hr) hν0 hν1 hpolyR

/-- Centered statement of Corollary 1 for literal
`arXiv:2410.02951v2` `paperBq`: in the overlapping Welch regime (`1 ≤ K ≤ M`), a causally
filtered sub-Gaussian process with `∑' ℓ, ‖h ℓ‖₂ (ℓ + 1) < ∞` exhibits polynomial growth
`paperBq ≤ c q^r` and satisfies the high-probability tail bound of `thm_highProb_centered_paperBq`
for all `k ≥ 4` and `ν ∈ (0, 1)`. -/
theorem cor_subGaussianMoments_centered_paperBq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    {ζ : ℤ → Ω → Fin m → ℝ}
    (hζ_meas : ∀ k : ℤ, ∀ i : Fin m, Measurable (fun ω ↦ ζ k ω i))
    (hζ_indep : iIndepFun (fun (p : ℤ × Fin m) ω ↦ ζ p.1 ω p.2) μ)
    (hζ_subg : ∀ k : ℤ, ∀ i : Fin m, HasSubgaussianMGF (fun ω ↦ ζ k ω i) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    {h : ℤ → Matrix (Fin n) (Fin m) ℝ}
    (hcausal : ∀ ℓ : ℤ, ℓ < 0 → h ℓ = 0)
    (hh_sum : Summable (fun ℓ : ℕ ↦ spectralNorm (h ℓ) * ((ℓ : ℝ) + 1)))
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy_eq : ∀ k : ℕ, ∀ ω : Ω, y k ω =
      ∑' ℓ : ℤ, Matrix.toEuclideanLin (h ((k : ℤ) - ℓ)) (WithLp.toLp 2 (ζ ℓ ω)))
    {M K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) {w : Fin M → ℂ} (hw : ∑ m₀ : Fin M, ‖w m₀‖ ^ 2 = 1) :
    ∃ c > 0, ∃ r : ℝ, 0 < r ∧
      (∀ q : ℝ, 1 ≤ q →
        paperBq M K q (discMomentBound μ y (4 * q))
          (discMixingSum μ (subgaussianFutureSigma ζ) y (4 * q)) ≤ c * q ^ r) ∧
      (∀ (k : ℕ), 4 ≤ k → ∀ (ν : ℝ), 0 < ν → ν < 1 →
        let expEst : Matrix (Fin n) (Fin n) ℂ :=
          Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ
        let fk : ℝ := c * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k)
        μ {ω | fk * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
            ‖iterSpectralEstimator (fun i ↦ spectralMatrix y M K w i ω) k - expEst‖} ≤
          ENNReal.ofReal ν) := by
  have hy_mix := prop_comparison hσ hζ_meas hζ_indep hζ_subg hcausal hh_sum hy_eq
  have hzero := prop_comparison_zeroMean_of_eq hσ hζ_meas hζ_subg hcausal hh_sum hy_eq
  obtain ⟨c, hc, r, hr, hpoly⟩ :=
    cor_subGaussianMoments_paperBq_polyBound_of_eq
      hσ hζ_meas hζ_indep hζ_subg hcausal hh_sum hy_eq M K hK
  have hpolyR : ∀ q : ℝ, 1 ≤ q →
      paperBq M K q (discMomentBound μ y (4 * q))
        (discMixingSum μ (subgaussianFutureSigma ζ) y (4 * q)) ≤ c * q ^ (r : ℝ) :=
    fun q hq ↦ (hpoly q hq).trans_eq (by rw [Real.rpow_natCast])
  refine ⟨c, hc, (r : ℝ), Nat.cast_pos.mpr hr, hpolyR, fun k hk ν hν0 hν1 ↦ ?_⟩
  exact thm_highProb_centered_paperBq hk hK hKM hy_mix hzero hw hc (Nat.cast_pos.mpr hr) hν0 hν1
    hpolyR

/-- Full stationary statement of Corollary 1 for literal
`arXiv:2410.02951v2` `paperBq`: under A2, second-order stationarity, and `1 ≤ K ≤ M`,
`paperBq` grows polynomially in `q` and the `thm:highProb` tail bound holds against
`barZ = 𝔼[z₀]`. -/
theorem cor_subGaussianMoments_paperBq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    {ζ : ℤ → Ω → Fin m → ℝ}
    (hζ_meas : ∀ k : ℤ, ∀ i : Fin m, Measurable (fun ω ↦ ζ k ω i))
    (hζ_indep : iIndepFun (fun (p : ℤ × Fin m) ω ↦ ζ p.1 ω p.2) μ)
    (hζ_subg : ∀ k : ℤ, ∀ i : Fin m, HasSubgaussianMGF (fun ω ↦ ζ k ω i) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    {h : ℤ → Matrix (Fin n) (Fin m) ℝ}
    (hcausal : ∀ ℓ : ℤ, ℓ < 0 → h ℓ = 0)
    (hh_sum : Summable (fun ℓ : ℕ ↦ spectralNorm (h ℓ) * ((ℓ : ℝ) + 1)))
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy_eq : ∀ k : ℕ, ∀ ω : Ω, y k ω =
      ∑' ℓ : ℤ, Matrix.toEuclideanLin (h ((k : ℤ) - ℓ)) (WithLp.toLp 2 (ζ ℓ ω)))
    {R : ℤ → Matrix (Fin n) (Fin n) ℝ} (hstat : IsSecondOrderStationary μ y R)
    {M K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) {w : Fin M → ℂ} (hw : ∑ m₀ : Fin M, ‖w m₀‖ ^ 2 = 1) :
    ∃ c > 0, ∃ r : ℝ, 0 < r ∧
      (∀ q : ℝ, 1 ≤ q →
        paperBq M K q (discMomentBound μ y (4 * q))
          (discMixingSum μ (subgaussianFutureSigma ζ) y (4 * q)) ≤ c * q ^ r) ∧
      (∀ (k : ℕ), 4 ≤ k → ∀ (ν : ℝ), 0 < ν → ν < 1 →
        let barZ : Matrix (Fin n) (Fin n) ℂ :=
          Matrix.of fun a b ↦ ∫ ω, spectralMatrix y M K w 0 ω a b ∂μ
        let fk : ℝ := c * (Real.logb 2 (Real.logb 2 k) / Real.sqrt k)
        μ {ω | fk * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
            ‖spectralEstimator y M K w k ω - barZ‖} ≤
          ENNReal.ofReal ν) := by
  have hy_mix := prop_comparison hσ hζ_meas hζ_indep hζ_subg hcausal hh_sum hy_eq
  have hzero := prop_comparison_zeroMean_of_eq hσ hζ_meas hζ_subg hcausal hh_sum hy_eq
  obtain ⟨c, hc, r, hr, hpoly⟩ :=
    cor_subGaussianMoments_paperBq_polyBound_of_eq
      hσ hζ_meas hζ_indep hζ_subg hcausal hh_sum hy_eq M K hK
  have hpolyR : ∀ q : ℝ, 1 ≤ q →
      paperBq M K q (discMomentBound μ y (4 * q))
        (discMixingSum μ (subgaussianFutureSigma ζ) y (4 * q)) ≤ c * q ^ (r : ℝ) :=
    fun q hq ↦ (hpoly q hq).trans_eq (by rw [Real.rpow_natCast])
  refine ⟨c, hc, (r : ℝ), Nat.cast_pos.mpr hr, hpolyR, fun k hk ν hν0 hν1 ↦ ?_⟩
  exact thm_highProb_batch_paperBq hk hK hKM hy_mix hzero hstat hw hc (Nat.cast_pos.mpr hr) hν0 hν1
    hpolyR

end SubGaussianCorollary

end Papers.arxiv_2410_02951
