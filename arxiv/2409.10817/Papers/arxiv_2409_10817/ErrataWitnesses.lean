module

public import Papers.arxiv_2409_10817.MainTheorem

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Compiling Counterexamples for Source Discrepancies (`arXiv:2409.10817v1`)

This module provides compiling Lean counterexamples on canonical carriers satisfying all standing
and local hypotheses of Masato Hoshino's *"A note on the Taylor estimates of iterated paraproducts"*
(`arXiv:2409.10817v1`, `2024-09-16`) for the two mathematical discrepancies documented in
`README.md#formalization-notes`:

* **Erratum #1 (`prp_paraproduct_pos_counterexample`, `main.tex` lines 249–252)**: in
  Proposition 2.2(1), the stated integrability condition $1/q = 1/q_1 + 1/q_2$ fails in the
  $\alpha > 0$ regime when $q_1 < \infty$. In $d = 1$ with $\alpha = \beta = 1$,
  $p_1 = p_2 = p = \infty$, and $q_1 = q_2 = 2, q = 1$, we construct
  $f \in B^1_{\infty, 2} \setminus \{0\}$ and $g \in B^1_{\infty, 2} \setminus \{0\}$ such that
  $f \prec g = g \notin B^1_{\infty, 1}$, refuting any uniform bound
  $\|f \prec g\|_{B^{\alpha \wedge 0 + \beta}_{p, q}} \le C \|f\|_{B^\alpha_{p_1, q_1}}
  \|g\|_{B^\beta_{p_2, q_2}}$.
* **Erratum #2 (`lmm_R_zero_moment_nonvanishing`, `lmm_R_zero_moment_nonvanishing_canonical`,
  `lmm_R_j_zero_identity_counterexample`, `main.tex` lines 613–615)**: in the proof of Lemma 3.1
  (`lmm:R`), the claim that $\int (\mathcal{F}^{-1} \rho_{j - 1})(x) x^k\,dx = 0$ for all $j \ge 0$
  and $k \in \mathbb{N}^d$ fails at $(j, k) = (0, 0)$ because $\rho_{-1} = \chi$ has
  $\int (\mathcal{F}^{-1} \chi)(z)\,dz = \chi(0) = 1 \neq 0$ for every Littlewood–Paley partition,
  and the resulting `j = 0` identity at lines 614–617 fails for $f = g = 1$ and $\alpha = \beta =
  1/3$.
-/

@[expose] public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff Convolution ENNReal NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section Erratum1Prop22

private lemma holderTriple_top_top_top : (∞ : ℝ≥0∞).HolderTriple ∞ ∞ := ⟨by simp⟩

private lemma holderTriple_two_two_one : (2 : ℝ≥0∞).HolderTriple 2 1 :=
  ⟨by simp [← two_mul, ENNReal.mul_inv_cancel]⟩

private noncomputable def bumpFreqBase :
    ContDiffBump (EuclideanSpace.single (0 : Fin 1) (142 / 100 : ℝ)) where
  rIn := 4 / 100
  rOut := 8 / 100
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def schwartzFreqBase : 𝓢(CoordinateSpace 1, ℂ) :=
  (bumpFreqBase.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bumpFreqBase.contDiff)

private lemma schwartzFreqBase_apply (ξ : CoordinateSpace 1) :
    (schwartzFreqBase : CoordinateSpace 1 → ℂ) ξ = ((bumpFreqBase : CoordinateSpace 1 → ℝ) ξ : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

private lemma norm_range_of_mem_tsupport_schwartzFreqBase {ξ : CoordinateSpace 1}
    (hξ : ξ ∈ tsupport (schwartzFreqBase : CoordinateSpace 1 → ℂ)) :
    134 / 100 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 150 / 100 := by
  have hts : tsupport (schwartzFreqBase : CoordinateSpace 1 → ℂ) ⊆
      closedBall (EuclideanSpace.single (0 : Fin 1) (142 / 100 : ℝ)) (8 / 100) := by
    have hcoe : (schwartzFreqBase : CoordinateSpace 1 → ℂ) =
        fun y ↦ ((bumpFreqBase : CoordinateSpace 1 → ℝ) y : ℂ) :=
      funext schwartzFreqBase_apply
    rw [hcoe]
    exact (tsupport_comp_subset Complex.ofReal_zero
      (bumpFreqBase : CoordinateSpace 1 → ℝ)).trans bumpFreqBase.tsupport_eq.subset
  have hdist : dist ξ (EuclideanSpace.single (0 : Fin 1) (142 / 100 : ℝ)) ≤ 8 / 100 :=
    mem_closedBall.1 (hts hξ)
  have hnorm_v : ‖EuclideanSpace.single (0 : Fin 1) (142 / 100 : ℝ)‖ = 142 / 100 := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
  have hsub : ‖ξ - EuclideanSpace.single (0 : Fin 1) (142 / 100 : ℝ)‖ ≤ 8 / 100 := by
    simpa [dist_eq_norm] using hdist
  constructor
  · have h1 := norm_sub_norm_le (EuclideanSpace.single (0 : Fin 1) (142 / 100 : ℝ)) ξ
    rw [norm_sub_rev] at h1
    linarith
  · have h2 := norm_sub_norm_le ξ (EuclideanSpace.single (0 : Fin 1) (142 / 100 : ℝ))
    linarith

private noncomputable def schwartzFreqMode (m : ℕ) : 𝓢(CoordinateSpace 1, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft
      (Units.mk0 (((2 : ℝ) ^ (m - 1 : ℕ))⁻¹) (inv_ne_zero (pow_ne_zero _ two_ne_zero))))
    schwartzFreqBase

private lemma schwartzFreqMode_apply (m : ℕ) (ξ : CoordinateSpace 1) :
    (schwartzFreqMode m : CoordinateSpace 1 → ℂ) ξ =
      (schwartzFreqBase : CoordinateSpace 1 → ℂ) (((2 : ℝ) ^ (m - 1 : ℕ))⁻¹ • ξ) :=
  rfl

private lemma lpSymbol_mul_schwartzFreqMode_eq {n m : ℕ} (hm : 2 ≤ m) (ξ : CoordinateSpace 1) :
    (lpSymbol (canonicalLPChi 1) (canonicalLPRho 1) ((n : ℤ) - 1) ξ : ℂ) *
        (schwartzFreqMode m : CoordinateSpace 1 → ℂ) ξ =
      if n = m then (schwartzFreqMode m : CoordinateSpace 1 → ℂ) ξ else 0 := by
  by_cases hsupp : (((2 : ℝ) ^ (m - 1 : ℕ))⁻¹ • ξ) ∈
      tsupport (schwartzFreqBase : CoordinateSpace 1 → ℂ)
  · obtain ⟨hlo, hhi⟩ := norm_range_of_mem_tsupport_schwartzFreqBase hsupp
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hlo hhi
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1 : ℕ) := pow_pos two_pos _
    have hξ_lo : (134 / 100 : ℝ) * 2 ^ (m - 1 : ℕ) ≤ ‖ξ‖ := by
      rw [mul_comm]
      exact (le_inv_mul_iff₀ h2pos).1 hlo
    have hξ_hi : ‖ξ‖ ≤ (150 / 100 : ℝ) * 2 ^ (m - 1 : ℕ) := by
      rw [mul_comm]
      exact (inv_mul_le_iff₀ h2pos).1 hhi
    by_cases hnm : n = m
    · subst hnm
      simp only [↓reduceIte]
      have hn0 : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
      have hpow : (2 : ℝ) ^ (-((n : ℤ) - 1)) = ((2 : ℝ) ^ (n - 1 : ℕ))⁻¹ := by
        rw [show ((n : ℤ) - 1 : ℤ) = ((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      have hχ1 : canonicalLPChi 1 ((1 / 2 : ℝ) • (((2 : ℝ) ^ (n - 1 : ℕ))⁻¹ • ξ)) = 1 := by
        refine canonicalLPChi_eq_one_of_norm_le ?_
        rw [norm_smul, Real.norm_of_nonneg (by norm_num),
          norm_smul, Real.norm_of_nonneg (by positivity)]
        linarith
      have hχ0 : canonicalLPChi 1 (((2 : ℝ) ^ (n - 1 : ℕ))⁻¹ • ξ) = 0 := by
        refine canonicalLPChi_eq_zero_of_le_norm ?_
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        linarith
      have hrho : canonicalLPRho 1 (((2 : ℝ) ^ (n - 1 : ℕ))⁻¹ • ξ) =
          canonicalLPChi 1 ((1 / 2 : ℝ) • (((2 : ℝ) ^ (n - 1 : ℕ))⁻¹ • ξ)) -
            canonicalLPChi 1 (((2 : ℝ) ^ (n - 1 : ℕ))⁻¹ • ξ) := rfl
      rw [lpSymbol_of_nonneg _ _ hn0, hpow, hrho, hχ1, hχ0, sub_zero,
        Complex.ofReal_one, one_mul]
    · simp only [hnm, ↓reduceIte]
      suffices hsym0 : lpSymbol (canonicalLPChi 1) (canonicalLPRho 1) ((n : ℤ) - 1) ξ = 0 by
        rw [hsym0, Complex.ofReal_zero, zero_mul]
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [Nat.cast_zero, zero_sub]
        refine lpSymbol_neg_one_eq_zero_of_le_norm (isLPPartition_canonical 1) ?_
        have h2ge : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (m - 1 : ℕ) :=
          pow_le_pow_right₀ one_le_two (by omega)
        nlinarith
      · have hn_nonneg : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
        have hpow_n : (2 : ℝ) ^ ((n : ℤ) - 1) = (2 : ℝ) ^ (n - 1 : ℕ) := by
          rw [show ((n : ℤ) - 1 : ℤ) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
        rcases lt_or_gt_of_ne hnm with hlt | hgt
        · refine lpSymbol_nonneg_eq_zero_of_le_norm (isLPPartition_canonical 1) hn_nonneg ?_
          rw [hpow_n]
          have h2 : (2 : ℝ) ^ (n - 1 + 1) ≤ (2 : ℝ) ^ (m - 1 : ℕ) :=
            pow_le_pow_right₀ one_le_two (by omega)
          rw [pow_succ] at h2
          have hp : (0 : ℝ) < (2 : ℝ) ^ (n - 1 : ℕ) := pow_pos two_pos _
          nlinarith
        · refine lpSymbol_nonneg_eq_zero_of_norm_le (isLPPartition_canonical 1) hn_nonneg ?_
          rw [hpow_n]
          have h2 : (2 : ℝ) ^ (m - 1 + 1) ≤ (2 : ℝ) ^ (n - 1 : ℕ) :=
            pow_le_pow_right₀ one_le_two (by omega)
          rw [pow_succ] at h2
          have hp : (0 : ℝ) < (2 : ℝ) ^ (m - 1 : ℕ) := pow_pos two_pos _
          nlinarith
  · have hzero : (schwartzFreqMode m : CoordinateSpace 1 → ℂ) ξ = 0 := by
      rw [schwartzFreqMode_apply]
      exact image_eq_zero_of_notMem_tsupport hsupp
    rw [hzero, mul_zero]
    split_ifs <;> rfl

private lemma lpBlock_fourierInv_schwartzFreqMode {n m : ℕ} (hm : 2 ≤ m) :
    lpBlock (canonicalLPChi 1) (canonicalLPRho 1) ((n : ℤ) - 1)
        ((𝓕⁻ (schwartzFreqMode m) : 𝓢(CoordinateSpace 1, ℂ)) : 𝓢'(CoordinateSpace 1, ℂ)) =
      if n = m then
        ((𝓕⁻ (schwartzFreqMode m) : 𝓢(CoordinateSpace 1, ℂ)) : 𝓢'(CoordinateSpace 1, ℂ))
      else 0 := by
  have htg :=
    (hasCompactSupport_lpSymbol (isLPPartition_canonical 1) ((n : ℤ) - 1)).hasTemperateGrowth
      (contDiff_lpSymbol (isLPPartition_canonical 1) ((n : ℤ) - 1))
  ext ψ
  rw [lpBlock_apply, TemperedDistribution.fourierMultiplierCLM_apply_apply,
    SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
  simp_rw [smul_eq_mul, mul_comm _ ((𝓕⁻ (schwartzFreqMode m) : 𝓢(CoordinateSpace 1, ℂ)) _),
    ← smul_eq_mul]
  rw [SchwartzMap.integral_fourierInv_smul_eq, FourierTransform.fourierInv_fourier_eq]
  have hintegrand :
      (fun ξ : CoordinateSpace 1 ↦
        (schwartzFreqMode m : CoordinateSpace 1 → ℂ) ξ •
          (SchwartzMap.smulLeftCLM ℂ
            (fun ξ' ↦ (lpSymbol (canonicalLPChi 1) (canonicalLPRho 1) ((n : ℤ) - 1) ξ' : ℂ))
            (𝓕⁻ ψ)) ξ) =
      fun ξ ↦
        ((if n = m then schwartzFreqMode m else 0 : 𝓢(CoordinateSpace 1, ℂ)) :
          CoordinateSpace 1 → ℂ) ξ •
          ((𝓕⁻ ψ : 𝓢(CoordinateSpace 1, ℂ)) : CoordinateSpace 1 → ℂ) ξ := by
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, mul_comm ((schwartzFreqMode m : CoordinateSpace 1 → ℂ) ξ),
      lpSymbol_mul_schwartzFreqMode_eq hm ξ]
    split_ifs <;> simp
  rw [hintegrand]
  split_ifs with hnm
  · rw [SchwartzMap.toTemperedDistributionCLM_apply_apply volume,
      ← SchwartzMap.integral_fourierInv_smul_eq ψ (schwartzFreqMode m)]
    congr 1
    ext x
    exact mul_comm ((schwartzFreqMode m) x) ((𝓕⁻ ψ) x)
  · simp

private lemma fourierInv_schwartzFreqBase_zero_pos :
    0 < ((𝓕⁻ schwartzFreqBase : 𝓢(CoordinateSpace 1, ℂ)) 0).re := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  have hval : (∫ v : CoordinateSpace 1,
      𝐞 (inner ℝ v (0 : CoordinateSpace 1)) •
        (schwartzFreqBase : CoordinateSpace 1 → ℂ) v).re =
      ∫ v : CoordinateSpace 1, (bumpFreqBase : CoordinateSpace 1 → ℝ) v := by
    have hint : Integrable (fun v : CoordinateSpace 1 ↦
        𝐞 (inner ℝ v (0 : CoordinateSpace 1)) •
          (schwartzFreqBase : CoordinateSpace 1 → ℂ) v) volume :=
      (schwartzFreqBase.integrable (μ := volume)).congr (.of_forall fun v ↦ by simp)
    change Complex.reCLM (∫ v : CoordinateSpace 1,
      𝐞 (inner ℝ v (0 : CoordinateSpace 1)) •
        (schwartzFreqBase : CoordinateSpace 1 → ℂ) v) = _
    rw [← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    simp [schwartzFreqBase_apply]
  rw [hval]
  refine (integral_pos_iff_support_of_nonneg (μ := volume)
    (fun v ↦ bumpFreqBase.nonneg' v) ?_).2 ?_
  · exact ContinuousLinearMap.integrable_comp Complex.reCLM
      (schwartzFreqBase.integrable (μ := volume))
  · rw [bumpFreqBase.support_eq]
    exact measure_ball_pos volume (EuclideanSpace.single (0 : Fin 1) (142 / 100 : ℝ))
      bumpFreqBase.rOut_pos

private noncomputable def freqModeLp (m : ℕ) : Lp ℂ ∞ (volume : Measure (CoordinateSpace 1)) :=
  (𝓕⁻ (schwartzFreqMode m)).toLp ∞ volume

private noncomputable def counterexampleWeight (m : ℕ) : ℝ :=
  if m < 2 then 0 else (2 : ℝ) ^ (-(2 * (m - 1) : ℕ) : ℤ) * ((m + 1 : ℝ)⁻¹)

private noncomputable def counterexampleTermLp (m : ℕ) :
    Lp ℂ ∞ (volume : Measure (CoordinateSpace 1)) :=
  ((counterexampleWeight m : ℝ) : ℂ) • freqModeLp m

private lemma norm_freqModeLp_bounds :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ {m : ℕ}, 2 ≤ m →
        c₁ * (2 : ℝ) ^ (m - 1 : ℕ) ≤ ‖freqModeLp m‖ ∧
          ‖freqModeLp m‖ ≤ c₂ * (2 : ℝ) ^ (m - 1 : ℕ) := by
  let I₀ : ℝ := ((𝓕⁻ schwartzFreqBase : 𝓢(CoordinateSpace 1, ℂ)) 0).re
  have hI₀ : 0 < I₀ := fourierInv_schwartzFreqBase_zero_pos
  have hcont_norm : Continuous (fun z : CoordinateSpace 1 ↦
      ‖(𝓕⁻ schwartzFreqBase : 𝓢(CoordinateSpace 1, ℂ)) z‖) :=
    (𝓕⁻ schwartzFreqBase).continuous.norm
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont_norm.continuousAt (I₀ / 2) (half_pos hI₀)
  let c₂ : ℝ := max (∫ v : CoordinateSpace 1, ‖(schwartzFreqBase : CoordinateSpace 1 → ℂ) v‖) I₀
  refine ⟨I₀ / 2, c₂, half_pos hI₀, (half_lt_self hI₀).le.trans (le_max_right _ _), fun {m} _ ↦ ?_⟩
  have hscale (z : CoordinateSpace 1) :
      (𝓕⁻ (schwartzFreqMode m) : 𝓢(CoordinateSpace 1, ℂ)) z =
        ((2 : ℝ) ^ (m - 1 : ℕ) : ℂ) *
          (𝓕⁻ schwartzFreqBase : 𝓢(CoordinateSpace 1, ℂ)) (((2 : ℝ) ^ (m - 1 : ℕ)) • z) := by
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe]
    have hcoe : (schwartzFreqMode m : CoordinateSpace 1 → ℂ) =
        fun ξ ↦ (schwartzFreqBase : CoordinateSpace 1 → ℂ) (((2 : ℝ) ^ (m - 1 : ℕ))⁻¹ • ξ) :=
      funext (schwartzFreqMode_apply m)
    rw [hcoe, TauCeti.fourierInv_comp_smul, finrank_euclideanSpace_fin, pow_one,
      abs_of_pos (inv_pos.2 (pow_pos two_pos _)), inv_inv, Complex.real_smul]
    norm_cast
  have hhi_pt (z : CoordinateSpace 1) :
      ‖(𝓕⁻ (schwartzFreqMode m) : 𝓢(CoordinateSpace 1, ℂ)) z‖ ≤ c₂ * (2 : ℝ) ^ (m - 1 : ℕ) := by
    rw [hscale z, norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg zero_le_two]
    have hbase : ‖(𝓕⁻ schwartzFreqBase : 𝓢(CoordinateSpace 1, ℂ))
        (((2 : ℝ) ^ (m - 1 : ℕ)) • z)‖ ≤ c₂ := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_eq : (∫ v : CoordinateSpace 1,
          ‖𝐞 (inner ℝ v (((2 : ℝ) ^ (m - 1 : ℕ)) • z)) •
            (schwartzFreqBase : CoordinateSpace 1 → ℂ) v‖) =
          ∫ v : CoordinateSpace 1, ‖(schwartzFreqBase : CoordinateSpace 1 → ℂ) v‖ :=
        integral_congr_ae (.of_forall fun v ↦ by simp)
      rw [hint_eq]
      exact le_max_left _ _
    calc (2 : ℝ) ^ (m - 1 : ℕ) *
          ‖(𝓕⁻ schwartzFreqBase : 𝓢(CoordinateSpace 1, ℂ)) (((2 : ℝ) ^ (m - 1 : ℕ)) • z)‖
        ≤ (2 : ℝ) ^ (m - 1 : ℕ) * c₂ :=
          mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = c₂ * (2 : ℝ) ^ (m - 1 : ℕ) := mul_comm _ _
  have hupper : ‖freqModeLp m‖ ≤ c₂ * (2 : ℝ) ^ (m - 1 : ℕ) := by
    dsimp only [freqModeLp]
    exact Lp.norm_top_le_of_ae_bound (by positivity)
      ((𝓕⁻ (schwartzFreqMode m)).coeFn_toLp ∞ volume |>.mono fun z hz ↦ by
        rw [hz]; exact hhi_pt z)
  have hlower : (I₀ / 2) * (2 : ℝ) ^ (m - 1 : ℕ) ≤ ‖freqModeLp m‖ := by
    by_contra! hlt
    let r : ℝ := δ * ((2 : ℝ) ^ (m - 1 : ℕ))⁻¹
    have hr : 0 < r := by positivity
    have hmeas_pos : 0 < volume (ball (0 : CoordinateSpace 1) r) :=
      measure_ball_pos volume 0 hr
    have hae : ∀ᵐ z ∂volume, ‖(freqModeLp m : CoordinateSpace 1 → ℂ) z‖ ≤ ‖freqModeLp m‖ ∧
        (freqModeLp m : CoordinateSpace 1 → ℂ) z =
          (𝓕⁻ (schwartzFreqMode m) : 𝓢(CoordinateSpace 1, ℂ)) z :=
      (Lp.ae_norm_le_norm_top (freqModeLp m)).and
        ((𝓕⁻ (schwartzFreqMode m)).coeFn_toLp ∞ volume)
    have hae0 : volume {z | ¬(‖(freqModeLp m : CoordinateSpace 1 → ℂ) z‖ ≤ ‖freqModeLp m‖ ∧
        (freqModeLp m : CoordinateSpace 1 → ℂ) z =
          (𝓕⁻ (schwartzFreqMode m) : 𝓢(CoordinateSpace 1, ℂ)) z)} = 0 :=
      MeasureTheory.ae_iff.1 hae
    have hnonempty : (ball (0 : CoordinateSpace 1) r ∩
        {z | ‖(freqModeLp m : CoordinateSpace 1 → ℂ) z‖ ≤ ‖freqModeLp m‖ ∧
          (freqModeLp m : CoordinateSpace 1 → ℂ) z =
            (𝓕⁻ (schwartzFreqMode m) : 𝓢(CoordinateSpace 1, ℂ)) z}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : ball (0 : CoordinateSpace 1) r ⊆
          {z | ¬(‖(freqModeLp m : CoordinateSpace 1 → ℂ) z‖ ≤ ‖freqModeLp m‖ ∧
            (freqModeLp m : CoordinateSpace 1 → ℂ) z =
              (𝓕⁻ (schwartzFreqMode m) : 𝓢(CoordinateSpace 1, ℂ)) z)} := by
        intro z hz hmem
        exact Set.eq_empty_iff_forall_notMem.1 hempty z ⟨hz, hmem⟩
      exact hmeas_pos.ne' (measure_mono_null hsub hae0)
    obtain ⟨z, hz_ball, hz_norm, hz_eq⟩ := hnonempty
    have hz_scaled : dist (((2 : ℝ) ^ (m - 1 : ℕ)) • z) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [mem_ball_zero_iff] at hz_ball
      calc (2 : ℝ) ^ (m - 1 : ℕ) * ‖z‖ < (2 : ℝ) ^ (m - 1 : ℕ) * r :=
            mul_lt_mul_of_pos_left hz_ball (by positivity)
        _ = δ := by
            dsimp only [r]
            rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (m - 1 : ℕ)) δ, mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), mul_one]
    have hdiff := hball hz_scaled
    rw [Real.dist_eq, abs_sub_lt_iff] at hdiff
    have hre : I₀ ≤ ‖(𝓕⁻ schwartzFreqBase : 𝓢(CoordinateSpace 1, ℂ)) 0‖ :=
      Complex.re_le_norm _
    have hlow_base : I₀ / 2 ≤
        ‖(𝓕⁻ schwartzFreqBase : 𝓢(CoordinateSpace 1, ℂ)) (((2 : ℝ) ^ (m - 1 : ℕ)) • z)‖ := by
      linarith [hdiff.2, hre]
    have hlow_z : (I₀ / 2) * (2 : ℝ) ^ (m - 1 : ℕ) ≤ ‖freqModeLp m‖ := by
      calc (I₀ / 2) * (2 : ℝ) ^ (m - 1 : ℕ)
          ≤ ‖(𝓕⁻ schwartzFreqBase : 𝓢(CoordinateSpace 1, ℂ)) (((2 : ℝ) ^ (m - 1 : ℕ)) • z)‖ *
              (2 : ℝ) ^ (m - 1 : ℕ) :=
            mul_le_mul_of_nonneg_right hlow_base (by positivity)
        _ = ‖(𝓕⁻ (schwartzFreqMode m) : 𝓢(CoordinateSpace 1, ℂ)) z‖ := by
            rw [hscale z, norm_mul, Complex.norm_pow, Complex.norm_real,
              Real.norm_of_nonneg zero_le_two, mul_comm]
        _ = ‖(freqModeLp m : CoordinateSpace 1 → ℂ) z‖ := by rw [hz_eq]
        _ ≤ ‖freqModeLp m‖ := hz_norm
    linarith
  exact ⟨hlower, hupper⟩

private lemma summable_counterexampleTermLp : Summable counterexampleTermLp := by
  obtain ⟨c₁, c₂, _, hc₁₂, hmode⟩ := norm_freqModeLp_bounds
  have hc₂ : 0 < c₂ := lt_of_lt_of_le (by positivity) hc₁₂
  refine Summable.of_norm_bounded (g := fun m : ℕ ↦ c₂ * ((2 : ℝ) ^ (m - 1 : ℕ))⁻¹) ?_ fun m ↦ ?_
  · have hgeom : Summable (fun m : ℕ ↦ ((2 : ℝ) ^ (m - 1 : ℕ))⁻¹) := by
      refine (summable_nat_add_iff 1).1 ?_
      simpa only [Nat.add_sub_cancel, one_div, inv_pow] using
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    exact hgeom.mul_left c₂
  · dsimp only [counterexampleTermLp, counterexampleWeight]
    split_ifs with hm
    · simp only [Complex.ofReal_zero, zero_smul, norm_zero]
      positivity
    · push Not at hm
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hup := (hmode hm).2
      have hpow : (2 : ℝ) ^ (-(2 * (m - 1) : ℕ) : ℤ) * (2 : ℝ) ^ (m - 1 : ℕ) =
          ((2 : ℝ) ^ (m - 1 : ℕ))⁻¹ := by
        rw [← zpow_natCast (2 : ℝ) (m - 1), ← zpow_add₀ two_ne_zero, ← zpow_neg]
        congr 1
        omega
      have hm_le : (m + 1 : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
      calc (2 : ℝ) ^ (-(2 * (m - 1) : ℕ) : ℤ) * (m + 1 : ℝ)⁻¹ * ‖freqModeLp m‖
          ≤ (2 : ℝ) ^ (-(2 * (m - 1) : ℕ) : ℤ) * (m + 1 : ℝ)⁻¹ * (c₂ * (2 : ℝ) ^ (m - 1 : ℕ)) :=
            mul_le_mul_of_nonneg_left hup (by positivity)
        _ = c₂ * ((2 : ℝ) ^ (-(2 * (m - 1) : ℕ) : ℤ) * (2 : ℝ) ^ (m - 1 : ℕ)) * (m + 1 : ℝ)⁻¹ := by
            ring
        _ = c₂ * ((2 : ℝ) ^ (m - 1 : ℕ))⁻¹ * (m + 1 : ℝ)⁻¹ := by rw [hpow]
        _ ≤ c₂ * ((2 : ℝ) ^ (m - 1 : ℕ))⁻¹ * 1 := mul_le_mul_of_nonneg_left hm_le (by positivity)
        _ = c₂ * ((2 : ℝ) ^ (m - 1 : ℕ))⁻¹ := mul_one _

private lemma lpBlock_tsum_counterexampleTermLp (n : ℕ) :
    lpBlock (canonicalLPChi 1) (canonicalLPRho 1) ((n : ℤ) - 1)
        ((∑' m : ℕ, counterexampleTermLp m : Lp ℂ ∞ (volume : Measure (CoordinateSpace 1))) :
          𝓢'(CoordinateSpace 1, ℂ)) =
      (counterexampleTermLp n : 𝓢'(CoordinateSpace 1, ℂ)) := by
  let L : Lp ℂ ∞ (volume : Measure (CoordinateSpace 1)) →L[ℂ] 𝓢'(CoordinateSpace 1, ℂ) :=
    lpBlock (canonicalLPChi 1) (canonicalLPRho 1) ((n : ℤ) - 1) ∘L
      Lp.toTemperedDistributionCLM ℂ (volume : Measure (CoordinateSpace 1)) ∞
  have hlim : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, L (counterexampleTermLp m))
      atTop (𝓝 (L (∑' m : ℕ, counterexampleTermLp m))) := by
    have hsum_L := summable_counterexampleTermLp.hasSum.map L L.continuous
    simpa only [Function.comp_def, map_sum] using hsum_L.tendsto_sum_nat
  have hterm (m : ℕ) : L (counterexampleTermLp m) =
      if m = n then (counterexampleTermLp n : 𝓢'(CoordinateSpace 1, ℂ)) else 0 := by
    by_cases hm : m < 2
    · have hm0 : counterexampleTermLp m = 0 := by
        simp [counterexampleTermLp, counterexampleWeight, hm]
      rw [hm0, map_zero]
      split_ifs with hmn
      · subst hmn
        rw [hm0, Lp.toTemperedDistribution_zero]
      · rfl
    · push Not at hm
      by_cases hmn : m = n
      · subst hmn
        simp only [↓reduceIte, L, ContinuousLinearMap.comp_apply,
          Lp.toTemperedDistributionCLM_apply]
        dsimp only [counterexampleTermLp, counterexampleWeight, freqModeLp]
        simp only [show ¬ m < 2 by omega, ↓reduceIte]
        rw [Lp.toTemperedDistribution_smul, map_smul,
          (Lp.toTemperedDistribution_toLp_eq (p := ∞) (μ := volume) _),
          lpBlock_fourierInv_schwartzFreqMode hm]
        simp only [↓reduceIte]
      · simp only [hmn, ↓reduceIte, L, ContinuousLinearMap.comp_apply,
          Lp.toTemperedDistributionCLM_apply]
        dsimp only [counterexampleTermLp, counterexampleWeight, freqModeLp]
        simp only [show ¬ m < 2 by omega, ↓reduceIte]
        rw [Lp.toTemperedDistribution_smul, map_smul,
          (Lp.toTemperedDistribution_toLp_eq (p := ∞) (μ := volume) _),
          lpBlock_fourierInv_schwartzFreqMode hm]
        simp [Ne.symm hmn]
  have hev : ∀ᶠ N : ℕ in atTop,
      ∑ m ∈ Finset.range N, L (counterexampleTermLp m) =
        (counterexampleTermLp n : 𝓢'(CoordinateSpace 1, ℂ)) := by
    filter_upwards [eventually_gt_atTop n] with N hN
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' (Finset.range N) n]
    simp [Finset.mem_range.2 hN]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

private lemma lpBlock_const_one (n : ℕ) :
    lpBlock (canonicalLPChi 1) (canonicalLPRho 1) ((n : ℤ) - 1)
        (((memLp_top_const (1 : ℂ)).toLp (fun _ : CoordinateSpace 1 ↦ (1 : ℂ)) :
          Lp ℂ ∞ (volume : Measure (CoordinateSpace 1))) : 𝓢'(CoordinateSpace 1, ℂ)) =
      if n = 0 then
        (((memLp_top_const (1 : ℂ)).toLp (fun _ : CoordinateSpace 1 ↦ (1 : ℂ)) :
          Lp ℂ ∞ (volume : Measure (CoordinateSpace 1))) : 𝓢'(CoordinateSpace 1, ℂ))
      else 0 := by
  let f1 : Lp ℂ ∞ (volume : Measure (CoordinateSpace 1)) :=
    (memLp_top_const (1 : ℂ)).toLp (fun _ : CoordinateSpace 1 ↦ (1 : ℂ))
  obtain ⟨g, hg_eq, hg_ae⟩ :=
    lpBlock_toLp_top_ae_eq_conv (isLPPartition_canonical 1) ((n : ℤ) - 1) f1
  rw [hg_eq]
  have hconv_ae :
      (g : CoordinateSpace 1 → ℂ) =ᵐ[volume]
        fun _ : CoordinateSpace 1 ↦ (lpSymbol (canonicalLPChi 1) (canonicalLPRho 1)
          ((n : ℤ) - 1) 0 : ℂ) := by
    refine hg_ae.trans (.of_forall fun x ↦ ?_)
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hint_eq : (fun t : CoordinateSpace 1 ↦
        𝓕⁻ (⇑(lpSymbolSchwartz (isLPPartition_canonical 1) ((n : ℤ) - 1))) t *
          (f1 : CoordinateSpace 1 → ℂ) (x - t)) =ᵐ[volume]
        fun t ↦ 𝓕⁻ (⇑(lpSymbolSchwartz (isLPPartition_canonical 1) ((n : ℤ) - 1))) t := by
      have hae1 : ∀ᵐ y ∂volume, (f1 : CoordinateSpace 1 → ℂ) y = 1 :=
        (memLp_top_const (1 : ℂ)).coeFn_toLp
      filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hae1]
        with t ht
      rw [ht, mul_one]
    rw [integral_congr_ae hint_eq]
    have hfour0 : ∫ t : CoordinateSpace 1,
        𝓕⁻ (⇑(lpSymbolSchwartz (isLPPartition_canonical 1) ((n : ℤ) - 1))) t =
        (𝓕 (𝓕⁻ (lpSymbolSchwartz (isLPPartition_canonical 1) ((n : ℤ) - 1))) :
          𝓢(CoordinateSpace 1, ℂ)) 0 := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp [SchwartzMap.fourierInv_coe]
    rw [hfour0, FourierTransform.fourier_fourierInv_eq, coe_lpSymbolSchwartz]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [↓reduceIte]
    congr 1
    refine Lp.ext (hconv_ae.trans ?_)
    filter_upwards [(memLp_top_const (1 : ℂ)).coeFn_toLp] with x hx
    rw [hx, show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, lpSymbol_neg_one,
      canonicalLPChi_eq_one_of_norm_le (by norm_num), Complex.ofReal_one]
  · simp only [hn0, ↓reduceIte]
    have hglp : g = 0 := by
      refine Lp.ext (hconv_ae.trans ((Lp.coeFn_zero ℂ ∞ volume).mono fun x hx0 ↦ ?_))
      rw [hx0, lpSymbol_nonneg_eq_zero_of_norm_le (isLPPartition_canonical 1) (by omega)
        (by rw [norm_zero]; positivity), Complex.ofReal_zero]
      rfl
    rw [hglp, Lp.toTemperedDistribution_zero]

/-- Counterexample showing that for $\alpha > 0$ and $q_1 < \infty$, Bony's paraproduct does not in
general satisfy a uniform $B^{\alpha \wedge 0 + \beta}_{p, q}$ bound under $1/q = 1/q_1 + 1/q_2$:
in $d = 1$ with $\alpha = \beta = 1$, $p_1 = p_2 = p = \infty$, $q_1 = q_2 = 2$, and $q = 1$,
there exist nonzero $f, g \in B^1_{\infty, 2}(\mathbb{R}^1, \mathbb{C})$ such that
$f \prec g \notin B^1_{\infty, 1}(\mathbb{R}^1, \mathbb{C})$. -/
theorem prp_paraproduct_pos_counterexample :
    ∃ (χ ϱ : CoordinateSpace 1 → ℝ), IsLPPartition 1 χ ϱ ∧
      let α : ℝ := 1
      let β : ℝ := 1
      let p₁ : ℝ≥0∞ := ∞
      let p₂ : ℝ≥0∞ := ∞
      let p : ℝ≥0∞ := ∞
      let q₁ : ℝ≥0∞ := 2
      let q₂ : ℝ≥0∞ := 2
      let q : ℝ≥0∞ := 1
      p₁.HolderTriple p₂ p ∧ q₁.HolderTriple q₂ q ∧
      ¬ ∃ C : ℝ, ∀ {f g : 𝓢'(CoordinateSpace 1, ℂ)},
        MemLPBesov χ ϱ α p₁ q₁ f → MemLPBesov χ ϱ β p₂ q₂ g →
        MemLPBesov χ ϱ (min α 0 + β) p q (bonyParaproduct χ ϱ f g) ∧
          lpBesovNorm χ ϱ (min α 0 + β) p q (bonyParaproduct χ ϱ f g) ≤
            C * lpBesovNorm χ ϱ α p₁ q₁ f * lpBesovNorm χ ϱ β p₂ q₂ g := by
  refine ⟨canonicalLPChi 1, canonicalLPRho 1, isLPPartition_canonical 1, ?_⟩
  dsimp only
  refine ⟨holderTriple_top_top_top, holderTriple_two_two_one, ?_⟩
  rintro ⟨C, hC⟩
  let fLp : Lp ℂ ∞ (volume : Measure (CoordinateSpace 1)) :=
    (memLp_top_const (1 : ℂ)).toLp (fun _ : CoordinateSpace 1 ↦ (1 : ℂ))
  let f : 𝓢'(CoordinateSpace 1, ℂ) := (fLp : 𝓢'(CoordinateSpace 1, ℂ))
  let gLp : Lp ℂ ∞ (volume : Measure (CoordinateSpace 1)) := ∑' m : ℕ, counterexampleTermLp m
  let g : 𝓢'(CoordinateSpace 1, ℂ) := (gLp : 𝓢'(CoordinateSpace 1, ℂ))
  have hf_blk (n : ℕ) :
      lpBlock (canonicalLPChi 1) (canonicalLPRho 1) ((n : ℤ) - 1) f =
        if n = 0 then fLp else 0 := by
    dsimp only [f]
    rw [lpBlock_const_one n]
    split_ifs
    · rfl
    · exact Lp.toTemperedDistribution_zero.symm
  have hf_mem : MemLPBesov (canonicalLPChi 1) (canonicalLPRho 1) 1 ∞ 2 f := by
    refine memLPBesov_iff.2 ⟨fun n ↦ if n = 0 then fLp else 0, hf_blk, ?_⟩
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn
    simp [hn]
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hmode⟩ := norm_freqModeLp_bounds
  have hg_blk (n : ℕ) :
      lpBlock (canonicalLPChi 1) (canonicalLPRho 1) ((n : ℤ) - 1) g =
        counterexampleTermLp n :=
    lpBlock_tsum_counterexampleTermLp n
  have hterm_bounds : ∀ n : ℕ, 2 ≤ n →
      (c₁ / 2) * ((n + 1 : ℝ)⁻¹) ≤
          (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * 1) * ‖counterexampleTermLp n‖ ∧
        (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * 1) * ‖counterexampleTermLp n‖ ≤
          c₂ * ((n + 1 : ℝ)⁻¹) := by
    intro n hn
    have hn_exp : ((n : ℤ) - 1 : ℝ) * 1 = ((n - 1 : ℕ) : ℝ) := by
      rw [mul_one, Nat.cast_sub (by omega : 1 ≤ n), Int.cast_natCast, Nat.cast_one]
    have hpow : (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * 1) *
        (2 : ℝ) ^ (-(2 * (n - 1) : ℕ) : ℤ) * (2 : ℝ) ^ (n - 1 : ℕ) = 1 := by
      rw [hn_exp, Real.rpow_natCast, ← zpow_natCast (2 : ℝ) (n - 1),
        ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
      have hexp' : ((n - 1 : ℕ) : ℤ) + (-(2 * (n - 1) : ℕ) : ℤ) + ((n - 1 : ℕ) : ℤ) = 0 := by
        push_cast
        ring
      rw [hexp', zpow_zero]
    dsimp only [counterexampleTermLp, counterexampleWeight]
    simp only [show ¬ n < 2 by omega, ↓reduceIte, norm_smul, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
    obtain ⟨hlo, hhi⟩ := hmode hn
    constructor
    · calc (c₁ / 2) * (n + 1 : ℝ)⁻¹
          ≤ c₁ * (n + 1 : ℝ)⁻¹ := by gcongr; linarith
        _ = ((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * 1) *
              (2 : ℝ) ^ (-(2 * (n - 1) : ℕ) : ℤ) * (2 : ℝ) ^ (n - 1 : ℕ)) *
              (c₁ * (n + 1 : ℝ)⁻¹) := by rw [hpow, one_mul]
        _ = (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * 1) *
              ((2 : ℝ) ^ (-(2 * (n - 1) : ℕ) : ℤ) * (n + 1 : ℝ)⁻¹ *
                (c₁ * (2 : ℝ) ^ (n - 1 : ℕ))) := by
            ring
        _ ≤ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * 1) *
              ((2 : ℝ) ^ (-(2 * (n - 1) : ℕ) : ℤ) * (n + 1 : ℝ)⁻¹ * ‖freqModeLp n‖) := by
            gcongr
    · calc (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * 1) *
            ((2 : ℝ) ^ (-(2 * (n - 1) : ℕ) : ℤ) * (n + 1 : ℝ)⁻¹ * ‖freqModeLp n‖)
          ≤ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * 1) *
              ((2 : ℝ) ^ (-(2 * (n - 1) : ℕ) : ℤ) * (n + 1 : ℝ)⁻¹ *
                (c₂ * (2 : ℝ) ^ (n - 1 : ℕ))) := by
            gcongr
        _ = ((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * 1) *
              (2 : ℝ) ^ (-(2 * (n - 1) : ℕ) : ℤ) * (2 : ℝ) ^ (n - 1 : ℕ)) *
              (c₂ * (n + 1 : ℝ)⁻¹) := by ring
        _ = c₂ * (n + 1 : ℝ)⁻¹ := by rw [hpow, one_mul]
  have hg_mem : MemLPBesov (canonicalLPChi 1) (canonicalLPRho 1) 1 ∞ 2 g := by
    refine memLPBesov_iff.2 ⟨counterexampleTermLp, hg_blk, ?_⟩
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have hsum2 : Summable (fun n : ℕ ↦ (c₂ ^ 2) * ((n + 1 : ℝ) ^ 2)⁻¹) := by
      have h1 : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹) := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          (summable_nat_add_iff (f := fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) 1).2
            (Real.summable_nat_pow_inv.2 one_lt_two)
      exact h1.mul_left (c₂ ^ 2)
    refine hsum2.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    rcases lt_or_ge n 2 with hn | hn
    · have h0 : counterexampleTermLp n = 0 := by
        simp only [counterexampleTermLp, counterexampleWeight, hn, ↓reduceIte, Complex.ofReal_zero,
          zero_smul]
      simp only [h0, norm_zero, mul_zero, zero_pow two_ne_zero]
      positivity
    · have hhi := (hterm_bounds n hn).2
      have hsq : ((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * 1) * ‖counterexampleTermLp n‖) ^ (2 : ℕ) ≤
          (c₂ * (n + 1 : ℝ)⁻¹) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hhi 2
      simpa [mul_pow, inv_pow] using hsq
  have hfg_mem : MemLPBesov (canonicalLPChi 1) (canonicalLPRho 1) (min 1 0 + 1) ∞ 1
      (bonyParaproduct (canonicalLPChi 1) (canonicalLPRho 1) f g) :=
    (hC hf_mem hg_mem).1
  have hfg_eq : bonyParaproduct (canonicalLPChi 1) (canonicalLPRho 1) f g = g := by
    have hlim := ((bonyParaproduct_memLPBesov_of_pos (isLPPartition_canonical 1) zero_lt_one
      (p₁ := ∞) (p₂ := ∞) (p := ∞) (q₁ := 2) (q₂ := 2)).choose_spec.2 hf_mem hg_mem).1
    have hterm_eq (n : ℕ) :
        bonyParaproductTerm (canonicalLPChi 1) (canonicalLPRho 1) f g n =
          lpBlock (canonicalLPChi 1) (canonicalLPRho 1) ((n : ℤ) - 1) g := by
      rw [bonyParaproductTerm_def]
      split_ifs with hn
      · rw [hg_blk n]
        simp [counterexampleTermLp, counterexampleWeight, hn]
      · push Not at hn
        have hsum_f : (∑ m ∈ Finset.range (n - 1),
            lpBlock (canonicalLPChi 1) (canonicalLPRho 1) ((m : ℤ) - 1) f) = f := by
          obtain ⟨k, hk⟩ : ∃ k, n - 1 = k + 1 := Nat.exists_eq_add_one.2 (by omega)
          rw [hk, Finset.sum_range_succ', hf_blk 0,
            Finset.sum_eq_zero fun m _ ↦ by
              rw [hf_blk (m + 1)]
              simp [Lp.toTemperedDistribution_zero],
            zero_add]
          simp [f]
        rw [hsum_f, hg_blk n, distrMul_eq_holderL (p₁ := ∞) (p₂ := ∞) (p := ∞) rfl rfl]
        congr 1
        refine Lp.ext ?_
        filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := ∞) fLp
          (counterexampleTermLp n), (memLp_top_const (1 : ℂ)).coeFn_toLp] with x hx h1
        dsimp only [ContinuousLinearMap.mul_apply'] at hx
        rw [ContinuousLinearMap.holderL_apply_apply, hx, h1, one_mul]
    have hlim_g : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        bonyParaproductTerm (canonicalLPChi 1) (canonicalLPRho 1) f g n) atTop (𝓝 g) := by
      simpa only [hterm_eq] using tendsto_sum_lpBlock (isLPPartition_canonical 1) g
    exact tendsto_nhds_unique hlim hlim_g
  rw [hfg_eq, show min (1 : ℝ) 0 + 1 = 1 by norm_num] at hfg_mem
  obtain ⟨hBlk, hBlk_eq, hBlk_ell⟩ := memLPBesov_iff.1 hfg_mem
  have hBlk_norm (n : ℕ) : ‖hBlk n‖ = ‖counterexampleTermLp n‖ := by
    have heq : hBlk n = counterexampleTermLp n :=
      LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
          Lp.toTemperedDistributionCLM_apply, ← hBlk_eq n, hg_blk n]
    rw [heq]
  have hsum_tail : Summable (fun m : ℕ ↦ (c₁ / 2) * (((m + 2 : ℕ) + 1 : ℝ)⁻¹)) := by
    have h1 : Summable (fun n : ℕ ↦ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * 1) * ‖hBlk n‖) := by
      have h1' := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 hBlk_ell
      refine h1'.congr fun n ↦ ?_
      rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg (by positivity)]
    refine ((summable_nat_add_iff 2).2 h1).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    rw [hBlk_norm (m + 2)]
    exact (hterm_bounds (m + 2) (by omega)).1
  have hharm : Summable (fun n : ℕ ↦ (1 / (n : ℝ))) := by
    have hshift : Summable (fun m : ℕ ↦ ((m + 3 : ℕ) : ℝ)⁻¹) := by
      have hdiv := hsum_tail.div_const (c₁ / 2)
      refine hdiv.congr fun m ↦ ?_
      rw [mul_div_cancel_left₀ _ (half_pos hc₁).ne']
      push_cast
      ring_nf
    have hcast : Summable (fun m : ℕ ↦ (((m + 3 : ℕ) : ℝ))⁻¹) := hshift
    have h0 := (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 3).1 hcast
    simpa only [one_div] using h0
  exact Real.not_summable_one_div_natCast hharm

end Erratum1Prop22

section Erratum2Lemma31

/-- For every dimension `d : ℕ` and every Littlewood–Paley partition `(χ, ϱ)`, the zeroth
polynomial moment of `𝓕⁻¹ ρ_{-1} = 𝓕⁻¹ χ` at `j = 0, k = 0` equals `χ(0) = 1 ≠ 0`. -/
theorem lmm_R_zero_moment_nonvanishing {d : ℕ} {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) :
    (∫ z : CoordinateSpace d,
        ((𝓕⁻ (lpSymbolSchwartz hLP (-1 : ℤ)) : 𝓢(CoordinateSpace d, ℂ)) :
          CoordinateSpace d → ℂ) z *
          ((((0 : MultiIndex d).factorial : ℝ)⁻¹ *
            MultiIndex.monomial (-z).ofLp (0 : MultiIndex d) : ℝ) : ℂ)) = 1 ∧
      (∫ z : CoordinateSpace d,
        ((𝓕⁻ (lpSymbolSchwartz hLP (-1 : ℤ)) : 𝓢(CoordinateSpace d, ℂ)) :
          CoordinateSpace d → ℂ) z *
          ((((0 : MultiIndex d).factorial : ℝ)⁻¹ *
            MultiIndex.monomial (-z).ofLp (0 : MultiIndex d) : ℝ) : ℂ)) ≠ 0 := by
  have hchi0 : χ 0 = 1 := by
    have hs := hLP.2.2.2.2.2.2.2.2 0
    have hzero : ∀ j : ℕ, ϱ (((2 : ℝ) ^ (-(j : ℤ))) • (0 : CoordinateSpace d)) = 0 := fun j ↦ by
      rw [smul_zero]
      by_contra hne
      have hmem := (hLP.2.2.2.2.2.2.2.1 (subset_tsupport ϱ hne)).1
      rw [norm_zero] at hmem
      linarith
    simp_rw [hzero] at hs
    have hsum0 : (0 : ℝ) = 1 - χ 0 := tsum_zero.symm.trans hs.tsum_eq
    linarith
  have hint :
      (∫ z : CoordinateSpace d,
        ((𝓕⁻ (lpSymbolSchwartz hLP (-1 : ℤ)) : 𝓢(CoordinateSpace d, ℂ)) :
          CoordinateSpace d → ℂ) z *
          ((((0 : MultiIndex d).factorial : ℝ)⁻¹ *
            MultiIndex.monomial (-z).ofLp (0 : MultiIndex d) : ℝ) : ℂ)) = 1 := by
    have hcongr :
        (fun z : CoordinateSpace d ↦
          ((𝓕⁻ (lpSymbolSchwartz hLP (-1 : ℤ)) : 𝓢(CoordinateSpace d, ℂ)) :
            CoordinateSpace d → ℂ) z *
            ((((0 : MultiIndex d).factorial : ℝ)⁻¹ *
              MultiIndex.monomial (-z).ofLp (0 : MultiIndex d) : ℝ) : ℂ)) =
        fun z ↦ ((𝓕⁻ (lpSymbolSchwartz hLP (-1)) : 𝓢(CoordinateSpace d, ℂ)) :
          CoordinateSpace d → ℂ) z := by
      ext z
      simp [MultiIndex.factorial_zero, MultiIndex.monomial_zero_right]
    rw [hcongr]
    have hfour0 :
        ∫ z : CoordinateSpace d,
          ((𝓕⁻ (lpSymbolSchwartz hLP (-1)) : 𝓢(CoordinateSpace d, ℂ)) :
            CoordinateSpace d → ℂ) z =
        (𝓕 (𝓕⁻ (lpSymbolSchwartz hLP (-1))) : 𝓢(CoordinateSpace d, ℂ)) 0 := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp
    rw [hfour0, FourierTransform.fourier_fourierInv_eq, coe_lpSymbolSchwartz,
      lpSymbol_neg_one, hchi0, Complex.ofReal_one]
  exact ⟨hint, hint ▸ one_ne_zero⟩

/-- Concrete `d = 1` specialization of `lmm_R_zero_moment_nonvanishing` on the canonical
Littlewood–Paley partition `(canonicalLPChi 1, canonicalLPRho 1)`. -/
theorem lmm_R_zero_moment_nonvanishing_canonical :
    (∫ z : CoordinateSpace 1,
        ((𝓕⁻ (lpSymbolSchwartz (isLPPartition_canonical 1) (-1 : ℤ)) :
          𝓢(CoordinateSpace 1, ℂ)) : CoordinateSpace 1 → ℂ) z *
          ((((0 : MultiIndex 1).factorial : ℝ)⁻¹ *
            MultiIndex.monomial (-z).ofLp (0 : MultiIndex 1) : ℝ) : ℂ)) = 1 ∧
      (∫ z : CoordinateSpace 1,
        ((𝓕⁻ (lpSymbolSchwartz (isLPPartition_canonical 1) (-1 : ℤ)) :
          𝓢(CoordinateSpace 1, ℂ)) : CoordinateSpace 1 → ℂ) z *
          ((((0 : MultiIndex 1).factorial : ℝ)⁻¹ *
            MultiIndex.monomial (-z).ofLp (0 : MultiIndex 1) : ℝ) : ℂ)) ≠ 0 :=
  lmm_R_zero_moment_nonvanishing (isLPPartition_canonical 1)

/-- Counterexample showing that at low-frequency scale `j = 0`, integrating `Ω^{α, β}(f, g)`
against `𝓕⁻¹ ρ_{-1}` does not equal `Δ_{-1}(f ≺ g)(x) - ∑_{|k| < α} ∂^k f(x) Δ_{-1}^k g(x)`: for
`d = 1`, `(canonicalLPChi 1, canonicalLPRho 1)`, `α = β = 1/3` (`α, β, α + β ∉ ℕ`), and
`f = g = 1`, the integral vanishes while the right-hand side equals `-1 ≠ 0`. -/
theorem lmm_R_j_zero_identity_counterexample :
    ∃ (χ ϱ : CoordinateSpace 1 → ℝ) (hLP : IsLPPartition 1 χ ϱ)
      (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
      (f g : 𝓢'(CoordinateSpace 1, ℂ))
      (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
      (x : CoordinateSpace 1),
      (∀ n : ℕ, α ≠ ↑n) ∧
      (∀ n : ℕ, β ≠ ↑n) ∧
      (∀ n : ℕ, α + β ≠ ↑n) ∧
      let hfg : MemLPBesov χ ϱ β ∞ ∞ (bonyParaproduct χ ϱ f g) :=
        ((bonyParaproduct_memLPBesov_of_pos hLP hα).choose_spec.2 hf hg).2.1
      let fgBlk := (memLPBesov_iff.1 hfg).choose
      (∫ y : CoordinateSpace 1,
        ((𝓕⁻ (lpSymbolSchwartz hLP (-1 : ℤ)) : 𝓢(CoordinateSpace 1, ℂ)) :
          CoordinateSpace 1 → ℂ) (x - y) * omegaTwo hLP hα hβ hf hg y x) ≠
        lpSmoothSeq hLP fgBlk 0 x -
          ∑ k ∈ multiIndexLt 1 α,
            partialDeriv k (besovRep hLP hα hf) x *
              momentBlockSeq hLP k (besovRep hLP hβ hg) 0 x := by
  let χ := canonicalLPChi 1
  let ϱ := canonicalLPRho 1
  let hLP := isLPPartition_canonical 1
  let fLp : Lp ℂ ∞ (volume : Measure (CoordinateSpace 1)) :=
    (memLp_top_const (1 : ℂ)).toLp (fun _ : CoordinateSpace 1 ↦ (1 : ℂ))
  let f : 𝓢'(CoordinateSpace 1, ℂ) := (fLp : 𝓢'(CoordinateSpace 1, ℂ))
  have hf_blk (n : ℕ) : lpBlock χ ϱ ((n : ℤ) - 1) f = if n = 0 then fLp else 0 := by
    dsimp only [f, χ, ϱ]
    rw [lpBlock_const_one n]
    split_ifs
    · rfl
    · exact Lp.toTemperedDistribution_zero.symm
  have hf_mem : MemLPBesov χ ϱ (1 / 3 : ℝ) ∞ ∞ f := by
    refine memLPBesov_and_norm_le_of_top (fun n ↦ if n = 0 then fLp else 0) hf_blk
      (C := (2 : ℝ) ^ (-(1 / 3 : ℝ)) * ‖fLp‖) (fun n ↦ ?_) |>.1
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [hn0, ↓reduceIte, norm_zero, mul_zero]
      positivity
  have hbony_zero : bonyParaproduct χ ϱ f f = 0 := by
    have hlim := ((bonyParaproduct_memLPBesov_of_pos hLP (by norm_num : (0 : ℝ) < 1 / 3)
      (p₁ := ∞) (p₂ := ∞) (p := ∞) (q₁ := ∞) (q₂ := ∞)).choose_spec.2 hf_mem hf_mem).1
    have hterm0 (n : ℕ) : bonyParaproductTerm χ ϱ f f n = 0 := by
      rw [bonyParaproductTerm_def]
      split_ifs with hn
      · rfl
      · have hsum_eq : (∑ m ∈ Finset.range (n - 1), lpBlock χ ϱ ((m : ℤ) - 1) f) =
            Lp.toTemperedDistribution (∑ m ∈ Finset.range (n - 1), if m = 0 then fLp else 0) := by
          rw [Lp.toTemperedDistribution_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [hf_blk m]
        rw [hf_blk n, ite_eq_right (by omega), Lp.toTemperedDistribution_zero,
          distrMul_eq_holderL (p₁ := ∞) (p₂ := ∞) (p := ∞)
            (uL := ∑ m ∈ Finset.range (n - 1), if m = 0 then fLp else 0)
            (vL := 0) hsum_eq.symm Lp.toTemperedDistribution_zero,
          map_zero, Lp.toTemperedDistribution_zero]
    have hzsum : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, bonyParaproductTerm χ ϱ f f n) = fun _ ↦ 0 :=
      funext fun _ ↦ Finset.sum_eq_zero fun n _ ↦ hterm0 n
    rw [hzsum] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hf_rep : besovRep hLP (by norm_num : (0 : ℝ) < 1 / 3) hf_mem = fun _ ↦ 1 := by
    symm
    exact besovRep_eq_of_memLp hLP (by norm_num : (0 : ℝ) < 1 / 3) hf_mem continuous_const
      (memLp_top_const (1 : ℂ)) rfl
  let hfg : MemLPBesov χ ϱ (1 / 3 : ℝ) ∞ ∞ (bonyParaproduct χ ϱ f f) :=
    ((bonyParaproduct_memLPBesov_of_pos hLP (by norm_num : (0 : ℝ) < 1 / 3)).choose_spec.2
      hf_mem hf_mem).2.1
  have hfg_rep : besovRep hLP (by norm_num : (0 : ℝ) < 1 / 3) hfg = 0 := by
    symm
    refine besovRep_eq_of_memLp hLP (by norm_num : (0 : ℝ) < 1 / 3) hfg continuous_zero
      (memLp_top_const (0 : ℂ)) ?_
    have hzLp : (memLp_top_const (0 : ℂ)).toLp (0 : CoordinateSpace 1 → ℂ) = 0 :=
      Lp.ext ((memLp_top_const (0 : ℂ)).coeFn_toLp.trans (Lp.coeFn_zero ℂ ∞ volume).symm)
    rw [hbony_zero, hzLp, Lp.toTemperedDistribution_zero]
  have hD_zero : ∀ k : MultiIndex 1,
      DTwoFunc hLP hf_mem hf_mem k = 0 := fun k ↦ by
    ext x
    rw [DTwoFunc_def, DFunc_def]
    refine (tsum_congr fun j ↦ ?_).trans tsum_zero
    rw [DSeq_eq 1 _ _ (by decide : 0 + 1 < 2) k j x,
      show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton]
    have hprod0 : iteratedProd 1
        (pairSeq (lpSmoothSeq hLP (memLPBesov_iff.1 hf_mem).choose)
          (lpSmoothSeq hLP (memLPBesov_iff.1 hf_mem).choose)) 0 2 j = 0 := by
      ext z
      rw [iteratedProd_def, show (2 - 0 - 1 : ℕ) = 1 by decide,
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : 0 < 2)),
        iteratedProdLen_succ, iteratedProdLen_zero, bpairProd_apply, partialSumLt_apply]
      have hseq_eq : ∀ m : ℕ, lpSmoothSeq hLP (memLPBesov_iff.1 hf_mem).choose m =
          if m = 0 then fun _ : CoordinateSpace 1 ↦ (1 : ℂ) else 0 := fun m ↦ by
        have hblk_m : (memLPBesov_iff.1 hf_mem).choose m = if m = 0 then fLp else 0 :=
          LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
            rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
              Lp.toTemperedDistributionCLM_apply, ← (memLPBesov_iff.1 hf_mem).choose_spec.1 m,
              hf_blk m]
        rw [lpSmoothSeq_apply, hblk_m]
        split_ifs with hm0
        · subst hm0
          have hvan : IsVanishingOn (𝓕 (fLp : 𝓢'(CoordinateSpace 1, ℂ)) :
              𝓢'(CoordinateSpace 1, ℂ)) (closedBall 0 ((4 / 3 : ℝ) * 2 ^ (0 : ℕ)))ᶜ := by
            have hb0 := isVanishingOn_fourier_lpBlock_shifted hLP 0 f
            rw [hf_blk 0] at hb0
            simpa only [↓reduceIte] using hb0
          exact ((contDiff_smoothBandRep _ fLp).continuous.ae_eq_iff_eq volume
            continuous_const).1
            ((smoothBandRep_ae_eq (R := (4 / 3 : ℝ) * 2 ^ (0 : ℕ)) (by positivity) hvan).trans
              ((memLp_top_const (1 : ℂ)).coeFn_toLp))
        · exact ((contDiff_smoothBandRep _ (0 : Lp ℂ ∞ volume)).continuous.ae_eq_iff_eq volume
            continuous_zero).1
            ((smoothBandRep_ae_eq (R := (4 / 3 : ℝ) * 2 ^ m) (by positivity) (by
              rw [Lp.toTemperedDistribution_zero,
                ← fourierCLM_apply (R := ℂ) (E := 𝓢'(CoordinateSpace 1, ℂ))
                  (F := 𝓢'(CoordinateSpace 1, ℂ)), map_zero]
              exact fun _ _ ↦ rfl)).trans (Lp.coeFn_zero ℂ ∞ volume))
      simp only [pairSeq_def, show ¬ (0 + 0 + 1 : ℕ) = 0 by omega, ↓reduceIte, hseq_eq]
      split_ifs with hj0
      · subst hj0; simp
      · simp
    rw [hprod0, partialDeriv_zero_fun, Pi.zero_apply, zero_sub]
    suffices hsum0 : ∑ k₁ ∈ (MultiIndex.iicFinset k).filter
          (fun k₁ ↦ (k₁.degree : ℝ) < alphaSum (pairSeq (1 / 3 : ℝ) (1 / 3 : ℝ)) 0 1 ∧
            alphaSum (pairSeq (1 / 3 : ℝ) (1 / 3 : ℝ)) 1 2 ≤ ((k - k₁).degree : ℝ)),
          (MultiIndex.choose k k₁ : ℝ) •
            (DFunc 1 (pairSeq (lpSmoothSeq hLP (memLPBesov_iff.1 hf_mem).choose)
              (lpSmoothSeq hLP (memLPBesov_iff.1 hf_mem).choose))
              (pairSeq (1 / 3 : ℝ) (1 / 3 : ℝ)) 0 1 k₁ x *
            DSeq 1 (pairSeq (lpSmoothSeq hLP (memLPBesov_iff.1 hf_mem).choose)
              (lpSmoothSeq hLP (memLPBesov_iff.1 hf_mem).choose))
              (pairSeq (1 / 3 : ℝ) (1 / 3 : ℝ)) 1 2 (k - k₁) j x) = 0 by
      rw [hsum0, neg_zero]
    refine Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
    have hk₁_lt : (k₁.degree : ℝ) < 1 / 3 := by
      simpa [alphaSum_singleton] using (Finset.mem_filter.1 hk₁).2.1
    have hseq0 : IsDyadicBlockSeq (pairSeq (4 / 3 : ℝ) (4 / 3 : ℝ) 0)
        (pairSeq (1 / 3 : ℝ) (1 / 3 : ℝ) 0) ∞ ∞
        (lpSmoothSeq hLP (memLPBesov_iff.1 hf_mem).choose) :=
      (isDyadicBlockSeq_lpSmoothSeq hLP hf_mem (memLPBesov_iff.1 hf_mem).choose_spec.1).1
    have hDF1 := DFunc_singleton_eq (d := 1) 1
      (f := pairSeq (lpSmoothSeq hLP (memLPBesov_iff.1 hf_mem).choose)
        (lpSmoothSeq hLP (memLPBesov_iff.1 hf_mem).choose))
      (R := pairSeq (4 / 3 : ℝ) (4 / 3 : ℝ)) (α := pairSeq (1 / 3 : ℝ) (1 / 3 : ℝ))
      (a := 0) (by norm_num) hseq0 hk₁_lt x
    have hrep1 : dyadicSum (lpSmoothSeq hLP (memLPBesov_iff.1 hf_mem).choose) =
        besovRep hLP (by norm_num : (0 : ℝ) < 1 / 3) hf_mem :=
      (besovRep_eq_dyadicSum hLP (by norm_num : (0 : ℝ) < 1 / 3) hf_mem
        (memLPBesov_iff.1 hf_mem).choose_spec.1).symm
    rw [hDF1, pairSeq_zero, hrep1, hf_rep]
    rcases eq_or_ne k₁ 0 with rfl | hk₁0
    · have hk_ge0 : (1 / 3 : ℝ) ≤ ((k - 0 : MultiIndex 1).degree : ℝ) := by
        simpa [alphaSum_singleton] using (Finset.mem_filter.1 hk₁).2.2
      have hk_ne : k ≠ 0 := by
        intro h0
        subst h0
        have hz0 : (0 - 0 : MultiIndex 1) = 0 := by ext i; simp
        rw [hz0, MultiIndex.degree_zero, CharP.cast_eq_zero] at hk_ge0
        norm_num at hk_ge0
      have hk0_sub : (k - 0 : MultiIndex 1) = k := by
        ext i; simp
      rw [partialDeriv_zero, one_mul, DSeq_singleton, pairSeq_one, hk0_sub]
      have hseq_k : partialDeriv k (lpSmoothSeq hLP (memLPBesov_iff.1 hf_mem).choose j) = 0 := by
        have hblk_j : (memLPBesov_iff.1 hf_mem).choose j = if j = 0 then fLp else 0 :=
          LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
            rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
              Lp.toTemperedDistributionCLM_apply, ← (memLPBesov_iff.1 hf_mem).choose_spec.1 j,
              hf_blk j]
        by_cases hj0 : j = 0
        · subst hj0
          have h1 : lpSmoothSeq hLP (memLPBesov_iff.1 hf_mem).choose 0 = fun _ ↦ (1 : ℂ) := by
            have hvan : IsVanishingOn (𝓕 (fLp : 𝓢'(CoordinateSpace 1, ℂ)) :
                𝓢'(CoordinateSpace 1, ℂ)) (closedBall 0 ((4 / 3 : ℝ) * 2 ^ (0 : ℕ)))ᶜ := by
              have hb0 := isVanishingOn_fourier_lpBlock_shifted hLP 0 f
              rw [hf_blk 0] at hb0
              simpa only [↓reduceIte] using hb0
            rw [lpSmoothSeq_apply, hblk_j]
            simp only [↓reduceIte]
            exact ((contDiff_smoothBandRep _ fLp).continuous.ae_eq_iff_eq volume
              continuous_const).1
              ((smoothBandRep_ae_eq (R := (4 / 3 : ℝ) * 2 ^ (0 : ℕ)) (by positivity) hvan).trans
                ((memLp_top_const (1 : ℂ)).coeFn_toLp))
          rw [h1]
          exact partialDeriv_const (1 : ℂ) hk_ne
        · have h0 : lpSmoothSeq hLP (memLPBesov_iff.1 hf_mem).choose j = 0 := by
            rw [lpSmoothSeq_apply, hblk_j]
            simp only [hj0, ↓reduceIte]
            exact ((contDiff_smoothBandRep _ (0 : Lp ℂ ∞ volume)).continuous.ae_eq_iff_eq volume
              continuous_zero).1
              ((smoothBandRep_ae_eq (R := (4 / 3 : ℝ) * 2 ^ j) (by positivity) (by
                rw [Lp.toTemperedDistribution_zero,
                  ← fourierCLM_apply (R := ℂ) (E := 𝓢'(CoordinateSpace 1, ℂ))
                    (F := 𝓢'(CoordinateSpace 1, ℂ)), map_zero]
                exact fun _ _ ↦ rfl)).trans (Lp.coeFn_zero ℂ ∞ volume))
          rw [h0, partialDeriv_zero_fun]
      rw [hseq_k, Pi.zero_apply, smul_zero]
    · rw [congrFun (partialDeriv_const (1 : ℂ) hk₁0) x, Pi.zero_apply, zero_mul, smul_zero]
  have hω_zero : ∀ y x : CoordinateSpace 1,
      omegaTwo hLP (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1 / 3)
        hf_mem hf_mem y x = 0 := fun y x ↦ by
    rw [omegaTwo_def, hfg_rep, Pi.zero_apply]
    have hsum1 : ∑ k ∈ multiIndexLt 1 (1 / 3 + 1 / 3),
        ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
          DTwoFunc hLP hf_mem hf_mem k x = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hD_zero k, Pi.zero_apply, smul_zero]
    have hsum2 : ∑ k ∈ multiIndexLt 1 (1 / 3),
        ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
          (partialDeriv k (besovRep hLP (by norm_num : (0 : ℝ) < 1 / 3) hf_mem) x *
            taylorRemainder (1 / 3)
              (besovRep hLP (by norm_num : (0 : ℝ) < 1 / 3) hf_mem) y x) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : (k.degree : ℝ) < 1 / 3 := mem_multiIndexLt_iff.1 hk
      have hk0 : k = 0 := by
        have hdeg0 : k.degree = 0 := by
          have : (k.degree : ℝ) < 1 := by linarith
          exact Nat.lt_one_iff.1 (by exact_mod_cast this)
        exact MultiIndex.degree_eq_zero_iff.1 hdeg0
      subst hk0
      rw [taylorRemainder_def, taylorPoly_def, hf_rep]
      have hml : multiIndexLt 1 (1 / 3) = {0} := by
        ext m
        rw [mem_multiIndexLt_iff, Finset.mem_singleton]
        constructor
        · intro hm
          have : (m.degree : ℝ) < 1 := by linarith
          exact MultiIndex.degree_eq_zero_iff.1 (Nat.lt_one_iff.1 (by exact_mod_cast this))
        · rintro rfl; norm_num
      rw [hml, Finset.sum_singleton]
      simp [MultiIndex.factorial_zero, MultiIndex.monomial_zero_right]
    rw [hsum1, hsum2, sub_zero, sub_zero]
  refine ⟨χ, ϱ, hLP, 1 / 3, 1 / 3, by norm_num, by norm_num, f, f, hf_mem, hf_mem, 0, ?_⟩
  dsimp only
  simp_rw [hω_zero, mul_zero, integral_zero]
  have hfg0 : lpSmoothSeq hLP (memLPBesov_iff.1 hfg).choose 0 0 = 0 := by
    have hblk0 : (memLPBesov_iff.1 hfg).choose 0 = 0 :=
      LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
          Lp.toTemperedDistributionCLM_apply, ← (memLPBesov_iff.1 hfg).choose_spec.1 0,
          hbony_zero, map_zero, Lp.toTemperedDistribution_zero]
    rw [lpSmoothSeq_apply, hblk0]
    exact congrFun (((contDiff_smoothBandRep _ (0 : Lp ℂ ∞ volume)).continuous.ae_eq_iff_eq volume
      continuous_zero).1
      ((smoothBandRep_ae_eq (R := (4 / 3 : ℝ) * 2 ^ (0 : ℕ)) (by positivity) (by
        rw [Lp.toTemperedDistribution_zero,
          ← fourierCLM_apply (R := ℂ) (E := 𝓢'(CoordinateSpace 1, ℂ))
            (F := 𝓢'(CoordinateSpace 1, ℂ)), map_zero]
        exact fun _ _ ↦ rfl)).trans (Lp.coeFn_zero ℂ ∞ volume))) 0
  have hml : multiIndexLt 1 (1 / 3) = {0} := by
    ext m
    rw [mem_multiIndexLt_iff, Finset.mem_singleton]
    constructor
    · intro hm
      have : (m.degree : ℝ) < 1 := by linarith
      exact MultiIndex.degree_eq_zero_iff.1 (Nat.lt_one_iff.1 (by exact_mod_cast this))
    · rintro rfl; norm_num
  rw [hfg0, hml, Finset.sum_singleton, hf_rep, partialDeriv_zero, one_mul,
    momentBlockSeq_apply, momentBlock_eq_integral]
  let F : CoordinateSpace 1 → ℂ := fun z ↦
    ((𝓕⁻ (lpSymbolSchwartz hLP (-1 : ℤ)) : 𝓢(CoordinateSpace 1, ℂ)) :
      CoordinateSpace 1 → ℂ) z *
      ((((0 : MultiIndex 1).factorial : ℝ)⁻¹ *
        MultiIndex.monomial (-z).ofLp (0 : MultiIndex 1) : ℝ) : ℂ)
  have hm0 :
      (∫ y : CoordinateSpace 1,
        (𝓕⁻ (lpSymbolSchwartz hLP (((0 : ℕ) : ℤ) - 1)) : 𝓢(CoordinateSpace 1, ℂ)) (0 - y) *
          (((((0 : MultiIndex 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) *
            ((MultiIndex.monomial (y - 0).ofLp (0 : MultiIndex 1) : ℝ) : ℂ) * 1)) = 1 := by
    have hcongr :
        (fun y : CoordinateSpace 1 ↦
          (𝓕⁻ (lpSymbolSchwartz hLP (((0 : ℕ) : ℤ) - 1)) : 𝓢(CoordinateSpace 1, ℂ)) (0 - y) *
            (((((0 : MultiIndex 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) *
              ((MultiIndex.monomial (y - 0).ofLp (0 : MultiIndex 1) : ℝ) : ℂ) * 1)) =
        fun y ↦ F (-y) := by
      ext y
      simp [F, MultiIndex.factorial_zero, MultiIndex.monomial_zero_right]
    rw [hcongr,
      (Measure.measurePreserving_neg (volume : Measure (CoordinateSpace 1))).integral_comp
        (Homeomorph.neg (CoordinateSpace 1)).isClosedEmbedding.measurableEmbedding F]
    exact (lmm_R_zero_moment_nonvanishing hLP).1
  rw [hm0]
  refine ⟨fun n h ↦ ?_, fun n h ↦ ?_, fun n h ↦ ?_, by norm_num⟩
  · have : (n : ℝ) < 1 := by linarith
    obtain rfl : n = 0 := Nat.lt_one_iff.1 (by exact_mod_cast this)
    norm_num at h
  · have : (n : ℝ) < 1 := by linarith
    obtain rfl : n = 0 := Nat.lt_one_iff.1 (by exact_mod_cast this)
    norm_num at h
  · have : (n : ℝ) < 1 := by linarith
    obtain rfl : n = 0 := Nat.lt_one_iff.1 (by exact_mod_cast this)
    norm_num at h

end Erratum2Lemma31

end Papers.arxiv_2409_10817
