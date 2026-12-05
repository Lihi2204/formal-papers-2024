module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Hao Ling, Jonathan Scarlett, "Exact
   Error Exponents of Concatenated Codes for DNA Storage", arXiv:2409.01223,
   https://arxiv.org/abs/2409.01223, DOI: https://doi.org/10.1109/tit.2025.3581559. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01223.LowRateAdversarial
public import Papers.arxiv_2409_01223.LowRateNoiseless
public import Papers.arxiv_2409_01223.LowRateNoisy
public import Papers.arxiv_2409_01223.LowRateRandom

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Comparison of Low-Rate Sequencing Error Models (`sec:compare_models`)

This module formalizes Section V.D (`sec:compare_models`, `main.tex:938-955`) of Ling and
Scarlett (`arXiv:2409.01223`) under standard Lean axioms:

1. **Non-asymptotic channel-ordering chains**:
   - `optNoiselessErrProb_le_optErasureErrProb` and
     `optNoiselessErrProbNoMultiset_le_optErasureErrProbNoMultiset`;
   - `optRandomErrProbNoMultiset_le_optAdversarialErrProbNoMultiset`;
   - complete 4-model ordering chains `noiseless ≤ erasure ≤ random ≤ adversarial` for both
     general codebooks (`channel_error_ordering_chain`) and multiset-free codebooks
     (`channel_error_ordering_chain_noMultiset`).
2. **Asymptotic joint-dominance comparison (`main.tex:950-954`)**:
   - `tendsto_compare_models_same_exponent` and
     `tendsto_compare_models_noMultiset_same_exponent`: in the low-rate regime
     (`1 < α`, `c > 0`, `N ≥ c_N * M`, `log Q / log M → α`, `exp(M ^ (2 - α + c)) ≤ J`,
     `log J / log M → ∞`, `log J / (M * log M) → 0`, `0 < p`, `p → 0`), whenever
     `log (M * log M / log J) / log (1 / sqrt p) → 0` (so `M * log M / log J` is eventually
     dominated by `1 / p` and `1 / sqrt p`), all four optimal error probabilities (noiseless,
     erasure, random, adversarial) share the exact normalized error exponent `1` against
     `N M * log (M * log M / log (J M))`.
3. **Non-vacuity witness (`main.tex:950-952`)**:
   - `witness_compare_models_same_exponent`: concrete scaling functions
     `Q M = M ^ 2`, `J M = ⌊exp (M / Real.log M)⌋₊`, `N M = M`,
     `p M = 1 / ((M : ℝ) + 2) ^ (1 / 100 : ℝ)` satisfying every joint hypothesis of Section V.D
     simultaneously.

## Main declarations

- `Papers.arxiv_2409_01223.optNoiselessErrProb_le_optErasureErrProb`,
  `Papers.arxiv_2409_01223.optNoiselessErrProbNoMultiset_le_optErasureErrProbNoMultiset`,
  `Papers.arxiv_2409_01223.optRandomErrProbNoMultiset_le_optAdversarialErrProbNoMultiset`,
  `Papers.arxiv_2409_01223.channel_error_ordering_chain`,
  `Papers.arxiv_2409_01223.channel_error_ordering_chain_noMultiset`.
- `Papers.arxiv_2409_01223.tendsto_compare_models_same_exponent`,
  `Papers.arxiv_2409_01223.tendsto_compare_models_noMultiset_same_exponent`,
  `Papers.arxiv_2409_01223.witness_compare_models_same_exponent`.

## Source correspondence (`main.tex`, `arXiv:2409.01223`)

- `\label{sec:compare_models}` (`main.tex:938-955`): all theorems in this module.
-/

public section

namespace Papers.arxiv_2409_01223

open Filter unitInterval
open scoped BigOperators ENNReal Finset Topology

/-! ### 1. Non-Asymptotic Ordering Chains Across Sequencing Error Models -/

section NonAsymptoticOrdering

/-- The noiseless optimal error probability is at most the erasure optimal error probability. -/
theorem optNoiselessErrProb_le_optErasureErrProb {Q M J N : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 0 < J) (p : I) :
    optNoiselessErrProb Q M J N hM ≤ optErasureErrProb Q M J N hM p := by
  rw [optErasureErrProb_def]
  exact optNoiselessErrProb_le_optErrProb hQ hM hJ (erasureChannel Q p)

/-- Multiset-free noiseless optimal error probability is at most multiset-free erasure optimal
error probability (`M ≤ Q`, `0 < M`, `0 < J`). -/
theorem optNoiselessErrProbNoMultiset_le_optErasureErrProbNoMultiset {Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 0 < J) (p : I) :
    optNoiselessErrProbNoMultiset Q M J N hM ≤ optErasureErrProbNoMultiset Q M J N hM p := by
  have hT : (fun x : Fin Q ↦ (noiselessChannel Q x).bind (erasureChannel Q p)) =
      erasureChannel Q p := funext fun x ↦ by
    rw [noiselessChannel_apply]
    exact PMF.pure_bind x (erasureChannel Q p)
  simpa [optNoiselessErrProbNoMultiset_def, optErasureErrProbNoMultiset_def, hT] using
    optErrProbNoMultiset_mono_postprocess hMQ hM hJ (noiselessChannel Q) (erasureChannel Q p)

/-- Multiset-free random-replacement optimal error probability is at most multiset-free
adversarial optimal error probability (`M ≤ Q`, `0 < M`, `0 < J`). -/
theorem optRandomErrProbNoMultiset_le_optAdversarialErrProbNoMultiset {Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 0 < J) (p : I) :
    optRandomErrProbNoMultiset Q M J N hM (lt_of_lt_of_le hM hMQ) p ≤
      optAdversarialErrProbNoMultiset Q M J N hM p := by
  classical
  have hQ : 0 < Q := lt_of_lt_of_le hM hMQ
  let randStep : Fin Q → Bool → PMF (Fin Q) :=
    fun x b ↦ if b then uniformFinPMF hQ else PMF.pure x
  let randAdv : Fin J → (Fin N → Fin Q) → (Fin N → Bool) → PMF (Fin N → Fin Q) :=
    fun _ x e ↦ prodKernelPMF (fun q : Fin Q × Bool ↦ randStep q.1 q.2) (fun r ↦ (x r, e r))
  have hrandAdv : IsAdversarialStrategy randAdv := by
    rw [isAdversarialStrategy_iff]
    intro _ x e y hy r hr
    by_contra hne
    apply hy
    rw [prodKernelPMF_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [randStep, hr, PMF.pure_apply, hne])
  have hlaw : ∀ (A : OuterCodeword Q M) (m : Fin J),
      advOutputLaw N hM A p randAdv m = outputLaw N A.1 A.2 hM (randomChannel Q hQ p) := by
    intro A m
    have hinner : ∀ x : Fin N → Fin Q,
        (bernoulliErrorsPMF N p).bind (fun e ↦ randAdv m x e) =
          prodKernelPMF (randomChannel Q hQ p) x := by
      intro x
      ext y
      rw [PMF.bind_apply, tsum_fintype, prodKernelPMF_apply]
      have hcoord : ∀ r : Fin N,
          randomChannel Q hQ p (x r) (y r) =
            ∑ b : Bool, bernoulliBoolPMF p b * randStep (x r) b (y r) := fun r ↦ by
        rw [Fintype.sum_bool, bernoulliBoolPMF_true, bernoulliBoolPMF_false, randomChannel_apply,
          add_comm]
        simp [randStep, uniformFinPMF_apply, PMF.pure_apply]
      simp_rw [hcoord]
      rw [Fintype.prod_sum (fun r : Fin N ↦ fun b : Bool ↦
        bernoulliBoolPMF p b * randStep (x r) b (y r))]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [bernoulliErrorsPMF_def, sampleLaw_apply, prodKernelPMF_apply, Finset.prod_mul_distrib]
    rw [advOutputLaw_def, outputLaw_def]
    simp_rw [hinner]
    exact sampleLaw_bind N (singleSamplePMF A.1 A.2 hM) (randomChannel Q hQ p)
  rw [optAdversarialErrProbNoMultiset_def]
  have hne : ({e | ∃ (C : OuterCodebook Q M J) (dec : (Fin N → Fin Q) → PMF (Fin J)),
      IsMultisetFree C ∧ e = worstCaseAdvErrProb hM C dec p}).Nonempty := by
    let C₀ : OuterCodebook Q M J := fun _ ↦ ⟨Finset.univ.val.map (Fin.castLE hMQ), by simp⟩
    have hC₀ : IsMultisetFree C₀ := (isMultisetFree_iff _).mpr fun _ ↦
      (Multiset.nodup_map_iff_of_injective (Fin.castLE_injective hMQ)).mpr Finset.univ.nodup
    exact ⟨_, C₀, fun _ ↦ PMF.pure ⟨0, hJ⟩, hC₀, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨C, dec, hC_free, rfl⟩
  have heq : avgErrProb hM C (randomChannel Q hQ p) dec = advErrProb hM C dec p randAdv := by
    rw [avgErrProb_def, advErrProb_def]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [condErrProb_def, hlaw (C m) m]
  calc
    optRandomErrProbNoMultiset Q M J N hM hQ p ≤ avgErrProb hM C (randomChannel Q hQ p) dec := by
      rw [optRandomErrProbNoMultiset_def]
      exact optErrProbNoMultiset_le_avgErrProb hM (randomChannel Q hQ p) hC_free dec
    _ = advErrProb hM C dec p randAdv := heq
    _ ≤ worstCaseAdvErrProb hM C dec p :=
      advErrProb_le_worstCaseAdvErrProb hM C dec p hrandAdv

/-- Complete channel-ordering chain (`sec:compare_models`, `main.tex:940`): for general outer
codebooks (`0 < Q, 0 < M, 0 < J`),
`optNoiselessErrProb ≤ optErasureErrProb ≤ optRandomErrProb ≤ optAdversarialErrProb`. -/
theorem channel_error_ordering_chain {Q M J N : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 0 < J) (p : I) :
    optNoiselessErrProb Q M J N hM ≤ optErasureErrProb Q M J N hM p ∧
      optErasureErrProb Q M J N hM p ≤ optRandomErrProb Q M J N hM hQ p ∧
      optRandomErrProb Q M J N hM hQ p ≤ optAdversarialErrProb Q M J N hM p :=
  ⟨optNoiselessErrProb_le_optErasureErrProb hQ hM hJ p,
    optErasureErrProb_le_optRandomErrProb hQ hM hJ p,
    optRandomErrProb_le_optAdversarialErrProb hQ hM hJ p⟩

/-- Complete multiset-free channel-ordering chain (`sec:compare_models`, `main.tex:940`): for
multiset-free outer codebooks (`M ≤ Q, 0 < M, 0 < J`),
`optNoiseless ≤ optErasure ≤ optRandom ≤ optAdversarial`. -/
theorem channel_error_ordering_chain_noMultiset {Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 0 < J) (p : I) :
    let hQ : 0 < Q := lt_of_lt_of_le hM hMQ
    optNoiselessErrProbNoMultiset Q M J N hM ≤ optErasureErrProbNoMultiset Q M J N hM p ∧
      optErasureErrProbNoMultiset Q M J N hM p ≤ optRandomErrProbNoMultiset Q M J N hM hQ p ∧
      optRandomErrProbNoMultiset Q M J N hM hQ p ≤
        optAdversarialErrProbNoMultiset Q M J N hM p :=
  ⟨optNoiselessErrProbNoMultiset_le_optErasureErrProbNoMultiset hMQ hM hJ p,
    optErasureErrProbNoMultiset_le_optRandomErrProbNoMultiset hMQ hM hJ p,
    optRandomErrProbNoMultiset_le_optAdversarialErrProbNoMultiset hMQ hM hJ p⟩

end NonAsymptoticOrdering

/-! ### 2. Joint-Regime Comparison of Exponents (`sec:compare_models`) -/

section JointExponentComparison

private lemma eventually_min_eq_TJ_of_ratio_tendsto {J : ℕ → ℕ} {p : ℕ → I}
    (hJ_hi : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop)
    (hJ_sub : Tendsto (fun M : ℕ ↦ Real.log (J M) / ((M : ℝ) * Real.log M)) atTop (𝓝 0))
    (hp_pos : ∀ᶠ M : ℕ in atTop, 0 < (p M : ℝ))
    (hp_lim : Tendsto (fun M : ℕ ↦ (p M : ℝ)) atTop (𝓝 0))
    (hdom : Tendsto (fun M : ℕ ↦
      Real.log ((M : ℝ) * Real.log M / Real.log (J M)) / Real.log (1 / Real.sqrt (p M : ℝ)))
      atTop (𝓝 0)) :
    (∀ᶠ M : ℕ in atTop,
      min (1 / Real.sqrt (p M : ℝ)) ((M : ℝ) * Real.log M / Real.log (J M)) =
        (M : ℝ) * Real.log M / Real.log (J M)) ∧
      (∀ᶠ M : ℕ in atTop,
        min (1 / (p M : ℝ)) ((M : ℝ) * Real.log M / Real.log (J M)) =
          (M : ℝ) * Real.log M / Real.log (J M)) := by
  let T_J : ℕ → ℝ := fun M ↦ (M : ℝ) * Real.log M / Real.log (J M)
  have hTJ_pos_ev : ∀ᶠ M : ℕ in atTop, 0 < T_J M := by
    have hJ_pos : ∀ᶠ M : ℕ in atTop, 1 < Real.log (J M) := by
      filter_upwards [eventually_ge_atTop 2, hJ_hi.eventually_gt_atTop (2 / Real.log 2)]
        with M hM2 hJM
      have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
      have h1 : 2 ≤ (2 / Real.log 2) * Real.log M := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num))]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by exact_mod_cast hM2))
          (by norm_num)
      nlinarith [(lt_div_iff₀ hlogM).mp hJM]
    filter_upwards [eventually_ge_atTop 2, hJ_pos] with M hM2 hlogJ
    exact div_pos (mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hM2))) (by linarith)
  have hTJ_atTop : Tendsto T_J atTop atTop := by
    have hinv :
        Tendsto (fun M : ℕ ↦ (Real.log (J M) / ((M : ℝ) * Real.log M))⁻¹) atTop atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hJ_sub, ?_⟩)
      filter_upwards [hTJ_pos_ev] with M hTJ
      have hpos : 0 < (T_J M)⁻¹ := inv_pos.mpr hTJ
      simpa [T_J, inv_div] using hpos
    exact hinv.congr' (Eventually.of_forall fun M ↦ inv_div _ _)
  have hlogTJ_gt : ∀ᶠ M : ℕ in atTop, 1 < Real.log (T_J M) :=
    (Real.tendsto_log_atTop.comp hTJ_atTop).eventually_gt_atTop 1
  have hsqrt_le : ∀ᶠ M : ℕ in atTop, T_J M ≤ 1 / Real.sqrt (p M : ℝ) := by
    filter_upwards [hp_pos, hp_lim.eventually (Iio_mem_nhds one_pos),
      hTJ_pos_ev, hlogTJ_gt, hdom.eventually (Iio_mem_nhds one_pos)]
      with M hpp hp_lt1 hTJ hlogTJ hrat
    have hsqrt_pos : 0 < Real.sqrt (p M : ℝ) := Real.sqrt_pos.mpr hpp
    have hsqrt_lt1 : Real.sqrt (p M : ℝ) < 1 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hp_lt1)
    have hlog_inv_pos : 0 < Real.log (1 / Real.sqrt (p M : ℝ)) :=
      Real.log_pos ((one_lt_div hsqrt_pos).mpr hsqrt_lt1)
    have hlog_le : Real.log (T_J M) ≤ Real.log (1 / Real.sqrt (p M : ℝ)) := by
      have h1 := (div_lt_one hlog_inv_pos).mp hrat
      linarith
    exact (Real.log_le_log_iff hTJ (div_pos one_pos hsqrt_pos)).mp hlog_le
  refine ⟨hsqrt_le.mono fun M h ↦ min_eq_right h, ?_⟩
  filter_upwards [hp_pos, hsqrt_le] with M hpp hle
  have hsqrt_le1 : Real.sqrt (p M : ℝ) ≤ 1 := Real.sqrt_le_one.mpr (p M).2.2
  have hp_le_sqrt : (p M : ℝ) ≤ Real.sqrt (p M : ℝ) := by
    nlinarith [Real.sqrt_nonneg (p M : ℝ), Real.mul_self_sqrt hpp.le]
  have hinv_le : 1 / Real.sqrt (p M : ℝ) ≤ 1 / (p M : ℝ) :=
    one_div_le_one_div_of_le hpp hp_le_sqrt
  exact min_eq_right (hle.trans hinv_le)

/-- Joint-regime comparison across all four sequencing error models (`sec:compare_models`,
`main.tex:950-954`) for general outer codes: when `M * log M / log (J M)` is asymptotically
dominated by `1 / sqrt (p M)` (in log scale: `log (M * log M / log J) / log (1 / sqrt p) → 0`),
all four models (noiseless, erasure, random, adversarial) converge to the exact same normalized
exponent `1` against `N M * log (M * log M / log (J M))`. -/
theorem tendsto_compare_models_same_exponent {α c cN : ℝ} {Q J N : ℕ → ℕ} {p : ℕ → I}
    (hα : 1 < α) (hc : 0 < c) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α))
    (hJ_lo : ∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ (2 - α + c)) ≤ J M)
    (hJ_hi : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop)
    (hJ_sub : Tendsto (fun M : ℕ ↦ Real.log (J M) / ((M : ℝ) * Real.log M)) atTop (𝓝 0))
    (hp_pos : ∀ᶠ M : ℕ in atTop, 0 < (p M : ℝ))
    (hp_lim : Tendsto (fun M : ℕ ↦ (p M : ℝ)) atTop (𝓝 0))
    (hdom : Tendsto (fun M : ℕ ↦
      Real.log ((M : ℝ) * Real.log M / Real.log (J M)) / Real.log (1 / Real.sqrt (p M : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦
        if hM : 0 < M then
          Real.log (1 / optNoiselessErrProb (Q M) M (J M) (N M) hM) /
            ((N M : ℝ) * Real.log ((M : ℝ) * Real.log M / Real.log (J M)))
        else 0) atTop (𝓝 1) ∧
      Tendsto (fun M : ℕ ↦
        if hM : 0 < M then
          Real.log (1 / optErasureErrProb (Q M) M (J M) (N M) hM (p M)) /
            ((N M : ℝ) * Real.log ((M : ℝ) * Real.log M / Real.log (J M)))
        else 0) atTop (𝓝 1) ∧
      Tendsto (fun M : ℕ ↦
        if h : 0 < M ∧ 0 < Q M then
          Real.log (1 / optRandomErrProb (Q M) M (J M) (N M) h.1 h.2 (p M)) /
            ((N M : ℝ) * Real.log ((M : ℝ) * Real.log M / Real.log (J M)))
        else 0) atTop (𝓝 1) ∧
      Tendsto (fun M : ℕ ↦
        if hM : 0 < M then
          Real.log (1 / optAdversarialErrProb (Q M) M (J M) (N M) hM (p M)) /
            ((N M : ℝ) * Real.log ((M : ℝ) * Real.log M / Real.log (J M)))
        else 0) atTop (𝓝 1) := by
  obtain ⟨hmin_sqrt, hmin_p⟩ :=
    eventually_min_eq_TJ_of_ratio_tendsto hJ_hi hJ_sub hp_pos hp_lim hdom
  refine ⟨tendsto_lowRate_noiseless_large_J hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub, ?_, ?_, ?_⟩
  · refine (tendsto_lowRate_erasure_exponent hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub
      hp_pos hp_lim).congr' ?_
    filter_upwards [hmin_p] with M hmin
    rw [one_div] at hmin
    by_cases hM : 0 < M <;> simp [hM, hmin]
  · refine (tendsto_lowRate_random_exponent hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub
      hp_pos hp_lim).congr' ?_
    filter_upwards [hmin_p] with M hmin
    rw [one_div] at hmin
    by_cases h : 0 < M ∧ 0 < Q M <;> simp [h, hmin]
  · refine (tendsto_lowRate_adversarial_exponent hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub
      hp_pos hp_lim).congr' ?_
    filter_upwards [hmin_sqrt] with M hmin
    rw [one_div] at hmin
    by_cases hM : 0 < M <;> simp [hM, hmin]

/-- Multiset-free companion to `tendsto_compare_models_same_exponent` (`sec:compare_models`,
`main.tex:950-954`). -/
theorem tendsto_compare_models_noMultiset_same_exponent {α c cN : ℝ} {Q J N : ℕ → ℕ}
    {p : ℕ → I} (hα : 1 < α) (hc : 0 < c) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α))
    (hJ_lo : ∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ (2 - α + c)) ≤ J M)
    (hJ_hi : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop)
    (hJ_sub : Tendsto (fun M : ℕ ↦ Real.log (J M) / ((M : ℝ) * Real.log M)) atTop (𝓝 0))
    (hp_pos : ∀ᶠ M : ℕ in atTop, 0 < (p M : ℝ))
    (hp_lim : Tendsto (fun M : ℕ ↦ (p M : ℝ)) atTop (𝓝 0))
    (hdom : Tendsto (fun M : ℕ ↦
      Real.log ((M : ℝ) * Real.log M / Real.log (J M)) / Real.log (1 / Real.sqrt (p M : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦
        if hM : 0 < M then
          Real.log (1 / optNoiselessErrProbNoMultiset (Q M) M (J M) (N M) hM) /
            ((N M : ℝ) * Real.log ((M : ℝ) * Real.log M / Real.log (J M)))
        else 0) atTop (𝓝 1) ∧
      Tendsto (fun M : ℕ ↦
        if hM : 0 < M then
          Real.log (1 / optErasureErrProbNoMultiset (Q M) M (J M) (N M) hM (p M)) /
            ((N M : ℝ) * Real.log ((M : ℝ) * Real.log M / Real.log (J M)))
        else 0) atTop (𝓝 1) ∧
      Tendsto (fun M : ℕ ↦
        if h : 0 < M ∧ 0 < Q M then
          Real.log (1 / optRandomErrProbNoMultiset (Q M) M (J M) (N M) h.1 h.2 (p M)) /
            ((N M : ℝ) * Real.log ((M : ℝ) * Real.log M / Real.log (J M)))
        else 0) atTop (𝓝 1) ∧
      Tendsto (fun M : ℕ ↦
        if hM : 0 < M then
          Real.log (1 / optAdversarialErrProbNoMultiset (Q M) M (J M) (N M) hM (p M)) /
            ((N M : ℝ) * Real.log ((M : ℝ) * Real.log M / Real.log (J M)))
        else 0) atTop (𝓝 1) := by
  obtain ⟨hmin_sqrt, hmin_p⟩ :=
    eventually_min_eq_TJ_of_ratio_tendsto hJ_hi hJ_sub hp_pos hp_lim hdom
  refine ⟨tendsto_lowRate_noiselessNoMultiset_large_J hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub,
    ?_, ?_, ?_⟩
  · refine (tendsto_lowRate_erasureNoMultiset_exponent hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub
      hp_pos hp_lim).congr' ?_
    filter_upwards [hmin_p] with M hmin
    rw [one_div] at hmin
    by_cases hM : 0 < M <;> simp [hM, hmin]
  · refine (tendsto_lowRate_randomNoMultiset_exponent hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub
      hp_pos hp_lim).congr' ?_
    filter_upwards [hmin_p] with M hmin
    rw [one_div] at hmin
    by_cases h : 0 < M ∧ 0 < Q M <;> simp [h, hmin]
  · refine (tendsto_lowRate_adversarialNoMultiset_exponent hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub
      hp_pos hp_lim).congr' ?_
    filter_upwards [hmin_sqrt] with M hmin
    rw [one_div] at hmin
    by_cases hM : 0 < M <;> simp [hM, hmin]

end JointExponentComparison

/-! ### 3. Joint-Regime Non-Vacuity Witness -/

section Witness

/-- Concrete sequencing error rate `p(M) = ((M : ℝ) + 2) ^ (-1 / 100)` in `unitInterval` used in
`witness_compare_models_same_exponent`. -/
noncomputable def witnessCompareP (M : ℕ) : I :=
  ⟨1 / ((M : ℝ) + 2) ^ (1 / 100 : ℝ), by positivity, by
    rw [div_le_one (by positivity)]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) + 2 := by linarith
    simpa using Real.one_le_rpow hM1 (by norm_num : (0 : ℝ) ≤ 1 / 100)⟩

/-- Non-vacuity witness for Section V.D (`sec:compare_models`, `main.tex:950-954`):
taking `α = 2`, `c = 1 / 2`, `cN = 1`, `Q M = M ^ 2`, `J M = ⌊exp (M / Real.log M)⌋₊`,
`N M = M`, and `p M = ((M : ℝ) + 2) ^ (-1 / 100)` jointly satisfies every hypothesis of
`tendsto_compare_models_same_exponent` and yields convergence to `1` across all four models
(noiseless, erasure, random, adversarial). -/
theorem witness_compare_models_same_exponent :
    let Q : ℕ → ℕ := fun M ↦ M ^ 2
    let J : ℕ → ℕ := fun M ↦ ⌊Real.exp ((M : ℝ) / Real.log M)⌋₊
    let N : ℕ → ℕ := fun M ↦ M
    let p : ℕ → I := witnessCompareP
    Tendsto (fun M : ℕ ↦
        if hM : 0 < M then
          Real.log (1 / optNoiselessErrProb (Q M) M (J M) (N M) hM) /
            ((N M : ℝ) * Real.log ((M : ℝ) * Real.log M / Real.log (J M)))
        else 0) atTop (𝓝 1) ∧
      Tendsto (fun M : ℕ ↦
        if hM : 0 < M then
          Real.log (1 / optErasureErrProb (Q M) M (J M) (N M) hM (p M)) /
            ((N M : ℝ) * Real.log ((M : ℝ) * Real.log M / Real.log (J M)))
        else 0) atTop (𝓝 1) ∧
      Tendsto (fun M : ℕ ↦
        if h : 0 < M ∧ 0 < Q M then
          Real.log (1 / optRandomErrProb (Q M) M (J M) (N M) h.1 h.2 (p M)) /
            ((N M : ℝ) * Real.log ((M : ℝ) * Real.log M / Real.log (J M)))
        else 0) atTop (𝓝 1) ∧
      Tendsto (fun M : ℕ ↦
        if hM : 0 < M then
          Real.log (1 / optAdversarialErrProb (Q M) M (J M) (N M) hM (p M)) /
            ((N M : ℝ) * Real.log ((M : ℝ) * Real.log M / Real.log (J M)))
        else 0) atTop (𝓝 1) := by
  intro Q J N p
  have hlogM_atTop : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with M hM2
    have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM2)
    have hQM : (Q M : ℝ) = (M : ℝ) ^ 2 := by dsimp [Q]; push_cast; ring
    rw [hQM, Real.log_pow, Nat.cast_ofNat]
    field_simp [hlogM.ne']
  have hM_div_log : Tendsto (fun M : ℕ ↦ (M : ℝ) / Real.log M) atTop atTop := by
    have hpow : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    have hrat : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ?_ hpow
    filter_upwards [eventually_ge_atTop 2, hrat.eventually_le_const (by norm_num : (0 : ℝ) < 1)]
      with M hM2 hle
    have hMpos : (0 : ℝ) < M := by positivity
    have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    have h1 : Real.log M ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
      simpa using (div_le_one (by positivity : (0 : ℝ) < (M : ℝ) ^ (1 / 2 : ℝ))).mp hle
    have hsq : (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) = M := by
      rw [← Real.rpow_add hMpos]; norm_num
    rw [le_div_iff₀ hlogM]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq hsq
  have hJ_half : ∀ᶠ M : ℕ in atTop, (1 / 2 : ℝ) * Real.exp ((M : ℝ) / Real.log M) ≤ J M := by
    filter_upwards [(Real.tendsto_exp_atTop.comp hM_div_log).eventually_ge_atTop 2] with M hM2
    dsimp [J]
    have hfloor := Nat.sub_one_lt_floor (Real.exp ((M : ℝ) / Real.log M))
    have h2 : (2 : ℝ) ≤ Real.exp ((M : ℝ) / Real.log M) := hM2
    linarith
  have hlogJ_half : ∀ᶠ M : ℕ in atTop, (1 / 2 : ℝ) * ((M : ℝ) / Real.log M) ≤ Real.log (J M) := by
    filter_upwards [eventually_ge_atTop 2, hJ_half,
      hM_div_log.eventually_ge_atTop (2 * Real.log 2)] with M _ hJh hMd
    have hlog := Real.log_le_log (by positivity) hJh
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv]
      at hlog
    linarith
  have hlogJ_le : ∀ᶠ M : ℕ in atTop, Real.log (J M) ≤ (M : ℝ) / Real.log M := by
    filter_upwards [eventually_ge_atTop 2,
      hM_div_log.eventually_ge_atTop (Real.log 2)] with M _ hMd
    have hJpos : 0 < (J M : ℝ) := by
      have hexp2 : 2 ≤ Real.exp ((M : ℝ) / Real.log M) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 2)]
        exact Real.exp_le_exp.mpr hMd
      have hfloor_lt := Nat.sub_one_lt_floor (Real.exp ((M : ℝ) / Real.log M))
      linarith
    exact (Real.log_le_log hJpos (Nat.floor_le (Real.exp_pos _).le)).trans_eq (Real.log_exp _)
  have hJ_lo : ∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ (2 - 2 + (1 / 2 : ℝ))) ≤ J M := by
    have hlog_div : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 2, hJ_half,
      hlog_div.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
      hM_div_log.eventually_ge_atTop (2 * Real.log 2)] with M hM2 hJh hlogd hMd
    have hMpos : (0 : ℝ) < M := by positivity
    have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    have hlog_le : Real.log M ≤ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) :=
      (div_le_iff₀ (by positivity)).mp hlogd
    have hpow_le : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * ((M : ℝ) / Real.log M) := by
      have hsq : (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) = M := by
        rw [← Real.rpow_add hMpos]; norm_num
      have h1 : (M : ℝ) ^ (1 / 2 : ℝ) * Real.log M ≤ (1 / 2 : ℝ) * M := calc
        (M : ℝ) ^ (1 / 2 : ℝ) * Real.log M
            ≤ (M : ℝ) ^ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
        _ = (1 / 2 : ℝ) * M := by linarith [hsq]
      calc (M : ℝ) ^ (1 / 2 : ℝ)
          = ((M : ℝ) ^ (1 / 2 : ℝ) * Real.log M) / Real.log M := by field_simp [hlogM.ne']
        _ ≤ ((1 / 2 : ℝ) * M) / Real.log M := div_le_div_of_nonneg_right h1 hlogM.le
        _ = (1 / 2 : ℝ) * ((M : ℝ) / Real.log M) := by ring
    have hsum_le : Real.log 2 + (M : ℝ) ^ (2 - 2 + (1 / 2 : ℝ)) ≤ (M : ℝ) / Real.log M := by
      rw [show (2 - 2 + (1 / 2 : ℝ)) = 1 / 2 by norm_num]; linarith
    have hexp := Real.exp_le_exp.mpr hsum_le
    rw [Real.exp_add, Real.exp_log (by norm_num)] at hexp
    linarith
  have hJ_hi : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop := by
    have h1 : Tendsto (fun M : ℕ ↦ (1 / 2 : ℝ) * ((M : ℝ) / (Real.log M) ^ 2)) atTop atTop := by
      have hrat : Tendsto (fun M : ℕ ↦ (Real.log (M : ℝ)) ^ 2 / (M : ℝ)) atTop (𝓝 0) := by
        have h := ((isLittleO_log_rpow_atTop
          (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
        have hsq := h.mul h
        rw [mul_zero] at hsq
        refine hsq.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with M hM1
        have hMpos : (0 : ℝ) < M := by positivity
        have hmul : (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) = M := by
          rw [← Real.rpow_add hMpos]; norm_num
        dsimp [Function.comp]
        rw [div_mul_div_comm, ← sq, hmul]
      have hinv : Tendsto (fun M : ℕ ↦ ((Real.log (M : ℝ)) ^ 2 / (M : ℝ))⁻¹) atTop atTop := by
        refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hrat, ?_⟩)
        filter_upwards [eventually_ge_atTop 2] with M hM2
        exact div_pos (sq_pos_of_pos (Real.log_pos (by exact_mod_cast hM2))) (by positivity)
      exact (hinv.congr' (Eventually.of_forall fun M ↦ inv_div _ _)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [eventually_ge_atTop 2, hlogJ_half] with M hM2 hlogJ
    have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    exact (div_le_div_of_nonneg_right hlogJ hlogM.le).trans_eq' (by ring)
  have hJ_sub : Tendsto (fun M : ℕ ↦ Real.log (J M) / ((M : ℝ) * Real.log M)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (Real.log (M : ℝ)) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hlogM_atTop.atTop_mul_atTop₀ hlogM_atTop |>.congr'
        (Eventually.of_forall fun M ↦ (sq _).symm))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop 2, hlogJ_half] with M hM2 hlogJ
      have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
      exact div_nonneg (le_trans (by positivity) hlogJ) (by positivity)
    · filter_upwards [eventually_ge_atTop 2, hlogJ_le] with M hM2 hlogJ
      have hMpos : (0 : ℝ) < M := by positivity
      have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
      exact (div_le_div_of_nonneg_right hlogJ (by positivity)).trans_eq
        (by field_simp [hMpos.ne', hlogM.ne'])
  have hp_pos : ∀ᶠ M : ℕ in atTop, 0 < (p M : ℝ) :=
    Eventually.of_forall fun M ↦ div_pos one_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hp_lim : Tendsto (fun M : ℕ ↦ (p M : ℝ)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 2) ^ (1 / 100 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop hpow
  have hdom : Tendsto (fun M : ℕ ↦
      Real.log ((M : ℝ) * Real.log M / Real.log (J M)) / Real.log (1 / Real.sqrt (p M : ℝ)))
      atTop (𝓝 0) := by
    have hnum_div : Tendsto (fun M : ℕ ↦
        (Real.log 2 + 2 * Real.log (Real.log (M : ℝ))) / Real.log M) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ ↦ Real.log 2 / Real.log M) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlogM_atTop
      have h2 : Tendsto (fun M : ℕ ↦ 2 * (Real.log (Real.log (M : ℝ)) / Real.log M))
          atTop (𝓝 (2 * 0)) := by
        have h := ((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero).comp hlogM_atTop
        have hc : Tendsto (fun M : ℕ ↦ Real.log (Real.log (M : ℝ)) / Real.log M) atTop (𝓝 0) :=
          h.congr' (Eventually.of_forall fun M ↦ by dsimp [Function.comp]; simp [Real.rpow_one])
        exact hc.const_mul 2
      rw [mul_zero] at h2
      simpa [add_div, mul_div_assoc] using h1.add h2
    have hlim : Tendsto (fun M : ℕ ↦
        200 * ((Real.log 2 + 2 * Real.log (Real.log (M : ℝ))) / Real.log M)) atTop (𝓝 0) := by
      simpa using hnum_div.const_mul 200
    have hexp_lt4 : Real.exp 1 < 4 := by
      have h1 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
      have h2 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
        have hm : Real.exp (1 / 3 : ℝ) * Real.exp (-1 / 3 : ℝ) = 1 := by
          rw [← Real.exp_add]; ring_nf; simp
        nlinarith [Real.exp_pos (1 / 3 : ℝ)]
      have h3 : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith [pow_le_pow_left₀ (Real.exp_pos _).le h2 3]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop 4, hlogJ_le, hlogJ_half] with M hM4 hJub hJlb
      have hMpos : (0 : ℝ) < M := by positivity
      have hlogM : 1 < Real.log (M : ℝ) := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) (hexp_lt4.trans_le (by exact_mod_cast hM4))
      have hlogJ_pos : 0 < Real.log (J M) := by
        have : (0 : ℝ) < (1 / 2 : ℝ) * ((M : ℝ) / Real.log M) :=
          mul_pos (by norm_num) (div_pos hMpos (by linarith))
        linarith
      have hTJ_ge : 1 ≤ (M : ℝ) * Real.log M / Real.log (J M) := by
        rw [one_le_div hlogJ_pos]
        exact hJub.trans (le_trans (div_le_self hMpos.le hlogM.le)
          (le_mul_of_one_le_right hMpos.le hlogM.le))
      have hdenom_pos : 0 < Real.log (1 / Real.sqrt (p M : ℝ)) := by
        have hp_lt1 : (p M : ℝ) < 1 := by
          dsimp [p, witnessCompareP]
          rw [div_lt_one (by positivity)]
          exact Real.one_lt_rpow (by linarith : (1 : ℝ) < (M : ℝ) + 2) (by norm_num)
        have hsqrt_lt1 : Real.sqrt (p M : ℝ) < 1 :=
          (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hp_lt1)
        have hsqrt_pos : 0 < Real.sqrt (p M : ℝ) :=
          Real.sqrt_pos.mpr (div_pos one_pos (Real.rpow_pos_of_pos (by positivity) _))
        exact Real.log_pos ((one_lt_div hsqrt_pos).mpr hsqrt_lt1)
      exact div_nonneg (Real.log_nonneg hTJ_ge) hdenom_pos.le
    · filter_upwards [eventually_ge_atTop 4, hlogJ_half] with M hM4 hJlb
      have hMpos : (0 : ℝ) < M := by positivity
      have hlogM : 1 < Real.log (M : ℝ) := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) (hexp_lt4.trans_le (by exact_mod_cast hM4))
      have hlogM0 : 0 < Real.log (M : ℝ) := by linarith
      have hlogJ_pos : 0 < Real.log (J M) := by
        have : (0 : ℝ) < (1 / 2 : ℝ) * ((M : ℝ) / Real.log M) :=
          mul_pos (by norm_num) (div_pos hMpos hlogM0)
        linarith
      have hTJ_ub : (M : ℝ) * Real.log M / Real.log (J M) ≤ 2 * (Real.log M) ^ 2 := by
        rw [div_le_iff₀ hlogJ_pos]
        calc (M : ℝ) * Real.log M
            = (2 * (Real.log M) ^ 2) * ((1 / 2 : ℝ) * ((M : ℝ) / Real.log M)) := by
              field_simp [hlogM0.ne']
          _ ≤ (2 * (Real.log M) ^ 2) * Real.log (J M) := by gcongr
      have hnum_ub :
          Real.log ((M : ℝ) * Real.log M / Real.log (J M)) ≤
            Real.log 2 + 2 * Real.log (Real.log (M : ℝ)) := by
        have h1 := Real.log_le_log (div_pos (mul_pos hMpos hlogM0) hlogJ_pos) hTJ_ub
        rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hlogM0.ne'), Real.log_pow] at h1
        simpa using h1
      have hdenom_lb : (1 / 200 : ℝ) * Real.log M ≤ Real.log (1 / Real.sqrt (p M : ℝ)) := by
        have hpeq : (p M : ℝ) = ((M : ℝ) + 2) ^ (-(1 / 100 : ℝ)) := by
          dsimp [p, witnessCompareP]
          rw [one_div, ← Real.rpow_neg (by positivity)]
        have hinv : Real.log (1 / Real.sqrt (p M : ℝ)) =
            (1 / 200 : ℝ) * Real.log ((M : ℝ) + 2) := by
          rw [one_div, Real.log_inv, Real.sqrt_eq_rpow, hpeq,
            Real.log_rpow (Real.rpow_pos_of_pos (by positivity) _), Real.log_rpow (by positivity)]
          ring
        rw [hinv]
        have hlog_ge : Real.log M ≤ Real.log ((M : ℝ) + 2) :=
          Real.log_le_log hMpos (by linarith)
        linarith
      have hdenom_pos : 0 < Real.log (1 / Real.sqrt (p M : ℝ)) := by
        have : (0 : ℝ) < (1 / 200 : ℝ) * Real.log M := by positivity
        linarith
      have hlog_logM_pos : 0 < Real.log (Real.log (M : ℝ)) := Real.log_pos hlogM
      have hnum_nn : 0 ≤ Real.log 2 + 2 * Real.log (Real.log (M : ℝ)) :=
        add_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
      calc Real.log ((M : ℝ) * Real.log M / Real.log (J M)) / Real.log (1 / Real.sqrt (p M : ℝ))
          ≤ (Real.log 2 + 2 * Real.log (Real.log (M : ℝ))) / ((1 / 200 : ℝ) * Real.log M) :=
            div_le_div₀ hnum_nn hnum_ub (by positivity) hdenom_lb
        _ = 200 * ((Real.log 2 + 2 * Real.log (Real.log (M : ℝ))) / Real.log M) := by ring
  exact tendsto_compare_models_same_exponent (α := 2) (c := 1 / 2) (cN := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (Eventually.of_forall fun M ↦ by dsimp [N]; rw [one_mul])
    hQ hJ_lo hJ_hi hJ_sub hp_pos hp_lim hdom

end Witness

end Papers.arxiv_2409_01223

