module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Tsiamis, Mohamed Abdalmoaty, Roy
   S. Smith, John Lygeros, "Finite Sample Frequency Domain Identification", arXiv:2404.01100
   (v1), https://arxiv.org/abs/2404.01100. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01100.NoiseConcentration
public import Papers.arxiv_2404_01100.TransientAndExcitation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Finite-Sample Guarantees for the Empirical Transfer Function Estimate

Formalizes non-degeneracy of the aliased noise power spectral density and signal-to-noise ratio
under $h \ne 0$, the frequency-domain ETFE error decomposition, the single-bin noise DFT tail
bound, and the simultaneous finite-sample ETFE guarantees over the $M$-point periodic excitation
frequency grid under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2404.01100».aliasedPSD_trace_pos_of_ne_zero`,
  `Papers.«arxiv-2404.01100».aliasedPSD_trace_le_dim_mul_opNorm`,
  `Papers.«arxiv-2404.01100».aliasedPSD_opNorm_pos_of_ne_zero`,
  `Papers.«arxiv-2404.01100».inv_snr_eq`, `Papers.«arxiv-2404.01100».snr_pos_of_ne_zero`,
  `Papers.«arxiv-2404.01100».worstCaseSNR_pos_of_ne_zero`,
  `Papers.«arxiv-2404.01100».noise_concentration_of_ne_zero`,
  `Papers.«arxiv-2404.01100».inv_snr_le_of_isStrictlyStable_autocorr`.
* `Papers.«arxiv-2404.01100».gridFreq_eq_two_pi_mul_div`,
  `Papers.«arxiv-2404.01100».etfe_sub_freqResp_eq`,
  `Papers.«arxiv-2404.01100».norm_freqResp_sub_etfe_le`.
* `Papers.«arxiv-2404.01100».etfeUniversalConst`,
  `Papers.«arxiv-2404.01100».measureReal_opNorm_noiseDft_gt_le`,
  `Papers.«arxiv-2404.01100».etfeGridBound`, `Papers.«arxiv-2404.01100».etfeGridBound_pos`,
  `Papers.«arxiv-2404.01100».finite_sample_etfe_tail`,
  `Papers.«arxiv-2404.01100».finite_sample_etfe`.

## Source correspondence

From `arXiv:2404.01100v1` (`sections/formulation.tex`, `sections/analysis.tex`,
`sections/appendix.tex`):

* `\label{prob:ETFE}`: `etfeGridBound`, `etfeGridBound_pos`, `finite_sample_etfe_tail`.
* `\label{eq:estimation_error}`: `etfe_sub_freqResp_eq`, `norm_freqResp_sub_etfe_le`.
* `\label{eq:pre_union_bound}`: `etfeUniversalConst`, `measureReal_opNorm_noiseDft_gt_le`.
* `\label{thm:finite_sample_ETFE}`, `\label{eq:HW_ETFE}`: `finite_sample_etfe`,
  `inv_snr_le_of_isStrictlyStable_autocorr`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ENNReal NNReal Topology

namespace Papers.arxiv_2404_01100

/-! ### 1. Non-degeneracy of Aliased PSD and Positivity of SNR -/

section Nondegeneracy

private lemma tendsto_integral_mul_const_right_of_tendsto_eLpNorm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {fSeq : ℕ → Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hfSeq : ∀ M, MemLp (fSeq M) 2 P)
    (htf : Tendsto (fun M ↦ eLpNorm (fun ω ↦ fSeq M ω - f ω) 2 P) atTop (𝓝 0)) :
    Tendsto (fun M ↦ ∫ ω, fSeq M ω * g ω ∂P) atTop (𝓝 (∫ ω, f ω * g ω ∂P)) := by
  have hLp_f : Tendsto (fun M ↦ (hfSeq M).toLp (fSeq M)) atTop (𝓝 (hf.toLp f)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [Lp.edist_toLp_toLp, Pi.sub_def] using htf
  have heq_in : ∀ (u : Ω → ℝ) (hu : MemLp u 2 P),
      ⟪hg.toLp g, hu.toLp u⟫_ℝ = ∫ ω, u ω * g ω ∂P := fun u hu ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hu.coeFn_toLp] with ω hωg hωu; simp [hωg, hωu]
  simpa only [heq_in] using
    Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hg.toLp g)) hLp_f

private lemma integral_noise_coord_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_e : ℕ} {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ}
    (he : IsSubgaussianNoise P e σ_e K) (i : Fin d_u) (z₁ z₂ : ℤ) (q₁ q₂ : Fin d_e) :
    ∫ ω, e i z₁ q₁ ω * e i z₂ q₂ ω ∂P = if z₁ = z₂ ∧ q₁ = q₂ then σ_e ^ 2 else 0 := by
  have he' := (isSubgaussianNoise_iff P e σ_e K).mp he
  have hprob : IsProbabilityMeasure P := he'.2.2.1.isProbabilityMeasure
  by_cases hzq : z₁ = z₂ ∧ q₁ = q₂
  · rcases hzq with ⟨rfl, rfl⟩
    simpa only [and_self, ↓reduceIte, sq] using he'.2.2.2.2.1 i z₁ q₁
  · simp only [hzq, ↓reduceIte]
    have hne : (i, z₁, q₁) ≠ (i, z₂, q₂) := fun heq ↦
      hzq ⟨congrArg (fun x ↦ x.2.1) heq, congrArg (fun x ↦ x.2.2) heq⟩
    rw [(he'.2.2.1.indepFun hne).integral_fun_mul_eq_mul_integral
      ((he'.2.2.2.2.2 i z₁ q₁).memLp 2).aestronglyMeasurable
      ((he'.2.2.2.2.2 i z₂ q₂).memLp 2).aestronglyMeasurable,
      he'.2.2.2.1 i z₁ q₁, zero_mul]

private lemma integral_filteredNoise_mul_firstTap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} [NeZero d_u]
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    {N s₀ : ℕ} (hN : 0 < N) (hs₀_min : ∀ s < s₀, h s = 0)
    (r₀ : Fin d_y) (q₀ : Fin d_e) {t : ℕ} (ht : t < N) :
    ∫ ω, filteredNoise h e 0 (t : ℤ) ω r₀ * e 0 ((N : ℤ) - 1 - (s₀ : ℤ)) q₀ ω ∂P =
      if t = N - 1 then h s₀ r₀ q₀ * σ_e ^ 2 else 0 := by
  have he' := (isSubgaussianNoise_iff P e σ_e K).mp he
  have hprob : IsProbabilityMeasure P := he'.2.2.1.isProbabilityMeasure
  have hm : ∀ z q, MemLp (e 0 z q) 2 P := fun z q ↦ (he'.2.2.2.2.2 0 z q).memLp 2
  let z₀ : ℤ := (N : ℤ) - 1 - (s₀ : ℤ)
  let W : Ω → ℝ := e 0 z₀ q₀
  have hW_mem : MemLp W 2 P := hm z₀ q₀
  let fSeq : ℕ → Ω → ℝ := fun M ω ↦
    ∑ s ∈ Finset.range M, (h s *ᵥ fun q ↦ e 0 ((t : ℤ) - (s : ℤ)) q ω) r₀
  have hfSeq_mem : ∀ M, MemLp (fSeq M) 2 P := fun M ↦ by
    have hexp : fSeq M = ∑ s ∈ Finset.range M, ∑ q : Fin d_e,
        fun ω ↦ h s r₀ q * e 0 ((t : ℤ) - (s : ℤ)) q ω := by
      ext ω; simp [fSeq, Matrix.mulVec, dotProduct]
    rw [hexp]
    exact memLp_finsetSum' (Finset.range M) fun s _ ↦
      memLp_finsetSum' Finset.univ fun q _ ↦ (hm ((t : ℤ) - (s : ℤ)) q).const_mul (h s r₀ q)
  have htend := tendsto_integral_mul_const_right_of_tendsto_eLpNorm
    (memLp_filteredNoise hh he 0 (t : ℤ) r₀) hW_mem hfSeq_mem
    (tendsto_eLpNorm_filteredNoise hh he 0 (t : ℤ) r₀)
  have hM_eval : ∀ M : ℕ, ∫ ω, fSeq M ω * W ω ∂P =
      ∑ s ∈ Finset.range M, ∑ q : Fin d_e,
        h s r₀ q * (if (t : ℤ) - (s : ℤ) = z₀ ∧ q = q₀ then σ_e ^ 2 else 0) := fun M ↦ by
    have hexp : ∀ ω, fSeq M ω * W ω =
        ∑ s ∈ Finset.range M, ∑ q : Fin d_e,
          h s r₀ q * (e 0 ((t : ℤ) - (s : ℤ)) q ω * W ω) := fun ω ↦ by
      dsimp only [fSeq, Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ ↦ by ring
    simp_rw [hexp]
    refine (integral_finsetSum (Finset.range M) fun s _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦
        ((hm ((t : ℤ) - (s : ℤ)) q).integrable_mul hW_mem).const_mul _).trans ?_
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    refine (integral_finsetSum Finset.univ fun q _ ↦
      ((hm ((t : ℤ) - (s : ℤ)) q).integrable_mul hW_mem).const_mul _).trans ?_
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [integral_const_mul]
    dsimp only [Pi.mul_apply, W]
    rw [integral_noise_coord_mul he]
  by_cases ht_last : t = N - 1
  · subst ht_last
    simp only [↓reduceIte]
    have hev : ∀ᶠ M in atTop, ∫ ω, fSeq M ω * W ω ∂P = h s₀ r₀ q₀ * σ_e ^ 2 := by
      filter_upwards [eventually_gt_atTop s₀] with M hM
      rw [hM_eval M, Finset.sum_eq_single s₀]
      · rw [Finset.sum_eq_single q₀]
        · have hz : ((N - 1 : ℕ) : ℤ) - (s₀ : ℤ) = z₀ := by dsimp [z₀]; omega
          simp [hz]
        · intro q _ hq; simp [hq]
        · intro hq₀; exact absurd (Finset.mem_univ q₀) hq₀
      · intro s _ hs_ne
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        have hz : ((N - 1 : ℕ) : ℤ) - (s : ℤ) ≠ z₀ := by dsimp [z₀]; omega
        simp [hz]
      · intro hs₀; exact absurd (Finset.mem_range.mpr hM) hs₀
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  · simp only [ht_last, ↓reduceIte]
    have hzero : ∀ M : ℕ, ∫ ω, fSeq M ω * W ω ∂P = 0 := fun M ↦ by
      rw [hM_eval M]
      refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      split_ifs with hcond
      · have hs_lt : s < s₀ := by have hz := hcond.1; dsimp [z₀] at hz; omega
        rw [hs₀_min s hs_lt, Matrix.zero_apply, zero_mul]
      · simp
    simp_rw [hzero] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds

private lemma memLp_vecNormDft_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} [NeZero d_u]
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    (N k : ℕ) (r : Fin d_y) :
    MemLp (fun ω ↦ vecNormDft N (fun t r' ↦ (filteredNoise h e 0 (t : ℤ) ω r' : ℂ)) k r) 2 P := by
  have heq : (fun ω ↦ vecNormDft N (fun t r' ↦ (filteredNoise h e 0 (t : ℤ) ω r' : ℂ)) k r) =
      ∑ t ∈ Finset.range N, fun ω ↦
        ((Real.sqrt N : ℂ)⁻¹ *
          Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ))) *
          (filteredNoise h e 0 (t : ℤ) ω r : ℂ) := by
    ext ω; simp only [vecNormDft_def, normDft_def, Finset.mul_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [heq]
  exact memLp_finsetSum' (Finset.range N) fun t _ ↦
    (Complex.ofRealCLM.comp_memLp' (memLp_filteredNoise hh he 0 (t : ℤ) r)).const_mul _

/-- Strict positivity $\mathrm{tr}(\Phi_{v,N}(k)) > 0$ of the aliased noise power spectral density
trace at every frequency bin $k$ whenever $N > 0$ and the square-summable filter $h$ is nonzero. -/
theorem aliasedPSD_trace_pos_of_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} [NeZero d_u]
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h) (hh_ne : h ≠ 0)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    {N : ℕ} (hN : 0 < N) (k : ℕ) :
    0 < (aliasedPSD P h e N k).trace.re := by
  classical
  have hex_s : ∃ s : ℕ, h s ≠ 0 := by
    by_contra hall; push Not at hall; exact hh_ne (funext hall)
  let s₀ : ℕ := Nat.find hex_s
  have hs₀_ne : h s₀ ≠ 0 := Nat.find_spec hex_s
  have hs₀_min : ∀ s < s₀, h s = 0 := fun s hs ↦ not_not.mp (Nat.find_min hex_s hs)
  have hex_rq : ∃ (r : Fin d_y) (q : Fin d_e), h s₀ r q ≠ 0 := by
    by_contra hall; push Not at hall; exact hs₀_ne (Matrix.ext hall)
  obtain ⟨r₀, q₀, hrq_ne⟩ := hex_rq
  have he' := (isSubgaussianNoise_iff P e σ_e K).mp he
  have hσ_pos : 0 < σ_e := he'.1
  have hprob : IsProbabilityMeasure P := he'.2.2.1.isProbabilityMeasure
  let z₀ : ℤ := (N : ℤ) - 1 - (s₀ : ℤ)
  let W : Ω → ℝ := e 0 z₀ q₀
  have hW_mem : MemLp W 2 P := (he'.2.2.2.2.2 0 z₀ q₀).memLp 2
  have hW_sq : ∫ ω, W ω ^ 2 ∂P = σ_e ^ 2 := he'.2.2.2.2.1 0 z₀ q₀
  let Z : Fin d_y → Ω → ℂ :=
    fun r ω ↦ vecNormDft N (fun t r' ↦ (filteredNoise h e 0 (t : ℤ) ω r' : ℂ)) k r
  have hZ_mem : ∀ r : Fin d_y, MemLp (Z r) 2 P := fun r ↦ memLp_vecNormDft_noise hh he N k r
  have hint_prod : ∀ t : ℕ, Integrable (fun ω ↦ filteredNoise h e 0 (t : ℤ) ω r₀ * W ω) P :=
    fun t ↦ (memLp_filteredNoise hh he 0 (t : ℤ) r₀).integrable_mul hW_mem
  have hof_prod : ∀ t : ℕ,
      (∫ a, ((filteredNoise h e 0 (t : ℤ) a r₀ * W a : ℝ) : ℂ) ∂P) =
        ((∫ a, filteredNoise h e 0 (t : ℤ) a r₀ * W a ∂P : ℝ) : ℂ) :=
    fun t ↦ by simpa using Complex.ofRealCLM.integral_comp_comm (hint_prod t)
  have hcross_eq : ∫ ω, Z r₀ ω * (W ω : ℂ) ∂P =
      (Real.sqrt (N : ℝ) : ℂ)⁻¹ *
        (Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * ((N - 1 : ℕ) : ℂ)) *
          ((h s₀ r₀ q₀ * σ_e ^ 2 : ℝ) : ℂ)) := by
    have hexp_Z : ∀ ω, Z r₀ ω * (W ω : ℂ) =
        (Real.sqrt (N : ℝ) : ℂ)⁻¹ * ∑ t ∈ Finset.range N,
          Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * (t : ℂ)) *
            ((filteredNoise h e 0 (t : ℤ) ω r₀ * W ω : ℝ) : ℂ) := fun ω ↦ by
      dsimp only [Z]; rw [vecNormDft_def, normDft_def, mul_assoc, Finset.sum_mul]
      exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ by rw [Complex.ofReal_mul]; ring)
    simp_rw [hexp_Z]; rw [integral_const_mul]; congr 1
    rw [integral_finsetSum (Finset.range N) fun t _ ↦ ((hint_prod t).ofReal).const_mul _,
      Finset.sum_eq_single (N - 1)]
    · rw [integral_const_mul, hof_prod (N - 1),
        integral_filteredNoise_mul_firstTap hh he hN hs₀_min r₀ q₀ (by omega)]
      simp
    · intro t ht hne
      rw [integral_const_mul, hof_prod t,
        integral_filteredNoise_mul_firstTap hh he hN hs₀_min r₀ q₀ (Finset.mem_range.mp ht)]
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hcross_pos : 0 < ‖∫ ω, Z r₀ ω * (W ω : ℂ) ∂P‖ := by
    rw [hcross_eq, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, Real.norm_eq_abs]
    have hexp_norm :
        ‖Complex.exp (-Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * ((N - 1 : ℕ) : ℂ))‖ = 1 := by
      rw [show -Complex.I * (2 * Real.pi * (k : ℂ) / (N : ℂ)) * ((N - 1 : ℕ) : ℂ) =
        ((-(2 * Real.pi * (k : ℝ) / (N : ℝ) * ((N - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp_norm, one_mul, abs_mul, abs_of_nonneg (sq_nonneg σ_e)]
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
    have habs_pos : 0 < |h s₀ r₀ q₀| := abs_pos.mpr hrq_ne
    positivity
  have htr_eq : (aliasedPSD P h e N k).trace.re = ∑ r : Fin d_y, ∫ ω, ‖Z r ω‖ ^ 2 ∂P := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum, aliasedPSD_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hz : ∀ ω, Z r ω * star (Z r ω) = ((‖Z r ω‖ ^ 2 : ℝ) : ℂ) := fun ω ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change (∫ ω, Z r ω * star (Z r ω) ∂P).re = ∫ ω, ‖Z r ω‖ ^ 2 ∂P
    simp_rw [hz]
    simpa using congrArg Complex.re
      (Complex.ofRealCLM.integral_comp_comm (hZ_mem r).norm.integrable_sq)
  have hZr₀_pos : 0 < ∫ ω, ‖Z r₀ ω‖ ^ 2 ∂P := by
    by_contra hnp; push Not at hnp
    have hZr₀_zero : ∫ ω, ‖Z r₀ ω‖ ^ 2 ∂P = 0 :=
      le_antisymm hnp (integral_nonneg fun _ ↦ sq_nonneg _)
    let L : ℝ := ‖∫ ω, Z r₀ ω * (W ω : ℂ) ∂P‖
    let c : ℝ := L / σ_e ^ 2
    have hc_pos : 0 < c := div_pos hcross_pos (sq_pos_of_pos hσ_pos)
    have hint_ZW : Integrable (fun ω ↦ Z r₀ ω * (W ω : ℂ)) P :=
      (hZ_mem r₀).integrable_mul (Complex.ofRealCLM.comp_memLp' hW_mem)
    have hint_Z2 : Integrable (fun ω ↦ ‖Z r₀ ω‖ ^ 2) P := (hZ_mem r₀).norm.integrable_sq
    have hint_W2 : Integrable (fun ω ↦ W ω ^ 2) P := by
      simpa only [Real.norm_eq_abs, sq_abs] using hW_mem.norm.integrable_sq
    have hpwise : ∀ ω, 2 * c * ‖Z r₀ ω * (W ω : ℂ)‖ ≤ ‖Z r₀ ω‖ ^ 2 + c ^ 2 * W ω ^ 2 := fun ω ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [sq_nonneg (‖Z r₀ ω‖ - c * |W ω|), sq_abs (W ω)]
    have hbound : 2 * c * L ≤ c ^ 2 * σ_e ^ 2 := by
      calc 2 * c * L ≤ 2 * c * ∫ ω, ‖Z r₀ ω * (W ω : ℂ)‖ ∂P :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
        _ = ∫ ω, 2 * c * ‖Z r₀ ω * (W ω : ℂ)‖ ∂P := (integral_const_mul _ _).symm
        _ ≤ ∫ ω, (‖Z r₀ ω‖ ^ 2 + c ^ 2 * W ω ^ 2) ∂P :=
            integral_mono (hint_ZW.norm.const_mul _) (hint_Z2.add (hint_W2.const_mul _)) hpwise
        _ = c ^ 2 * σ_e ^ 2 := by
            rw [integral_add hint_Z2 (hint_W2.const_mul _), integral_const_mul, hZr₀_zero, hW_sq,
              zero_add]
    have hcsig : c * σ_e ^ 2 = L := div_mul_cancel₀ L (sq_pos_of_pos hσ_pos).ne'
    nlinarith [mul_pos hc_pos hcross_pos, show c ^ 2 * σ_e ^ 2 = c * (c * σ_e ^ 2) by ring]
  rw [htr_eq]
  exact hZr₀_pos.trans_le
    (Finset.single_le_sum (f := fun r : Fin d_y ↦ ∫ ω, ‖Z r ω‖ ^ 2 ∂P)
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ r₀))

/-- Dimensional trace bound $\mathrm{tr}(\Phi_{v,N}(k)) \le d_y \|\Phi_{v,N}(k)\|_{\mathrm{op}}$
on the aliased noise power spectral density. -/
theorem aliasedPSD_trace_le_dim_mul_opNorm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d_u d_y d_e : ℕ} [NeZero d_u]
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (N k : ℕ) :
    (aliasedPSD P h e N k).trace.re ≤ (d_y : ℝ) * ‖aliasedPSD P h e N k‖ := by
  calc (aliasedPSD P h e N k).trace.re
      ≤ ‖(aliasedPSD P h e N k).trace‖ := Complex.re_le_norm _
    _ ≤ (Fintype.card (Fin d_y) : ℝ) * ‖aliasedPSD P h e N k‖ :=
        Matrix.norm_trace_le_card_mul_l2_opNorm (aliasedPSD P h e N k)
    _ = (d_y : ℝ) * ‖aliasedPSD P h e N k‖ := by simp

/-- Strict positivity $\|\Phi_{v,N}(k)\|_{\mathrm{op}} > 0$ of the aliased noise power spectral
density operator norm whenever $N > 0$ and the square-summable filter $h$ is nonzero. -/
theorem aliasedPSD_opNorm_pos_of_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} [NeZero d_u]
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h) (hh_ne : h ≠ 0)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    {N : ℕ} (hN : 0 < N) (k : ℕ) :
    0 < ‖aliasedPSD P h e N k‖ := by
  have htr := aliasedPSD_trace_pos_of_ne_zero hh hh_ne he hN k
  have hle := aliasedPSD_trace_le_dim_mul_opNorm P h e N k
  by_contra hnp; push Not at hnp
  rw [le_antisymm hnp (norm_nonneg _), mul_zero] at hle; linarith

/-- Reciprocal formula $\mathrm{SNR}_{\ell N_p, N}^{-1} =
\sqrt{\|\Phi_{v,N}(\ell N_p)\|_{\mathrm{op}}} / \sigma_{u,\ell}$. -/
theorem inv_snr_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d_u d_y d_e M : ℕ} [NeZero d_u]
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (σ_u : Fin M → ℝ) (N : ℕ) (l : Fin M) :
    (snr P h e σ_u N l)⁻¹ =
      Real.sqrt ‖aliasedPSD P h e N (l.val * (N / M))‖ / σ_u l := by
  rw [snr_def, inv_div]

/-- Strict positivity $\mathrm{SNR}_{\ell N_p, N} > 0$ of the frequency-wise signal-to-noise ratio
under periodic excitation and a nonzero square-summable noise filter. -/
theorem snr_pos_of_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e M N : ℕ} [NeZero d_u]
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {σ_u : Fin M → ℝ}
    (hu : IsPeriodicExcitation u M N σ_u)
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h) (hh_ne : h ≠ 0)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    (l : Fin M) :
    0 < snr P h e σ_u N l := by
  obtain ⟨hM, hMN, -, -, hσ, -⟩ := (isPeriodicExcitation_iff u M N σ_u).mp hu
  rw [snr_def]
  exact div_pos (hσ l)
    (Real.sqrt_pos.mpr (aliasedPSD_opNorm_pos_of_ne_zero hh hh_ne he (lt_trans hM hMN) _))

/-- Strict positivity $\underline{\mathrm{SNR}}_N > 0$ of the worst-case signal-to-noise ratio
across the $M$-point frequency grid under periodic excitation and a nonzero square-summable
filter. -/
theorem worstCaseSNR_pos_of_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e M N : ℕ} [NeZero d_u]
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {σ_u : Fin M → ℝ}
    (hu : IsPeriodicExcitation u M N σ_u)
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h) (hh_ne : h ≠ 0)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K) :
    0 < worstCaseSNR P h e σ_u N := by
  obtain ⟨hM, -, -, -, -, -⟩ := (isPeriodicExcitation_iff u M N σ_u).mp hu
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨l, hl⟩ := exists_eq_ciInf_of_finite (f := snr P h e σ_u N)
  rw [worstCaseSNR_def, ← hl]
  exact snr_pos_of_ne_zero hu hh hh_ne he l

/-- Concentration of the stacked frequency-domain noise matrix $V_k$ around
$\sqrt{\mathrm{tr}(\Phi_{v,N}(k))}$ for any nonzero square-summable filter $h \ne 0$. -/
theorem noise_concentration_of_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} [NeZero d_u]
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h) (hh_ne : h ≠ 0)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    {N : ℕ} (hN : 0 < N) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    P.real {ω | 2 * s * Real.sqrt ((aliasedPSD P h e N k).trace.re) <
        |‖stackedRealDft N (fun i t r ↦ filteredNoise h e i (t : ℤ) ω r) k‖ -
          Real.sqrt ((aliasedPSD P h e N k).trace.re)|} ≤
      (9 : ℝ) ^ (2 * d_u) * 2 *
        Real.exp (-(1 / 144 : ℝ) * s ^ 2 * (σ_e ^ 4 / K ^ 4) *
          ((aliasedPSD P h e N k).trace.re / ‖aliasedPSD P h e N k‖)) :=
  noise_concentration hh he hN k (aliasedPSD_trace_pos_of_ne_zero hh hh_ne he hN k) hs

/-- Non-asymptotic upper bound on the inverse signal-to-noise ratio
$\mathrm{SNR}_{\ell N_p, N}^{-1} \le \sqrt{\|\Phi_v(\ell N_p)\|_{\mathrm{op}} +
2 \|R\|_\star / N} / \sigma_{u,\ell}$ when the noise autocovariance is strictly stable. -/
theorem inv_snr_le_of_isStrictlyStable_autocorr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e M N : ℕ} [NeZero d_u]
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {σ_u : Fin M → ℝ}
    (hu_exc : IsPeriodicExcitation u M N σ_u)
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    (hR : IsStrictlyStable (autocorr P h e)) (l : Fin M) :
    (snr P h e σ_u N l)⁻¹ ≤
      Real.sqrt (‖powerSpec (autocorr P h e) N (l.val * (N / M))‖ +
        2 * strictStabilityNorm (autocorr P h e) / (N : ℝ)) / σ_u l := by
  obtain ⟨hM, hMN, -, -, hσ, -⟩ := (isPeriodicExcitation_iff u M N σ_u).mp hu_exc
  let k : ℕ := l.val * (N / M)
  have hdiff := norm_powerSpec_sub_aliasedPSD_le hh he hR (lt_trans hM hMN) k
  have htri : ‖aliasedPSD P h e N k‖ ≤
      ‖powerSpec (autocorr P h e) N k‖ +
        ‖powerSpec (autocorr P h e) N k - aliasedPSD P h e N k‖ := by
    simpa only [sub_sub_cancel] using
      norm_sub_le (powerSpec (autocorr P h e) N k)
        (powerSpec (autocorr P h e) N k - aliasedPSD P h e N k)
  rw [inv_snr_eq]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (hσ l).le

end Nondegeneracy

/-! ### 2. Frequency-Domain Estimation Error Decomposition -/

section ErrorDecomposition

/-- Under periodic excitation with $M \mid N$, the DFT frequency $2 \pi (\ell (N / M)) / N$ at bin
$k = \ell (N / M)$ simplifies to the grid frequency $2 \pi \ell / M$. -/
theorem gridFreq_eq_two_pi_mul_div {d_u M N : ℕ}
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {σ_u : Fin M → ℝ}
    (hu : IsPeriodicExcitation u M N σ_u) (l : Fin M) :
    2 * Real.pi * ((l.val * (N / M) : ℕ) : ℝ) / (N : ℝ) =
      2 * Real.pi * (l.val : ℝ) / (M : ℝ) := by
  obtain ⟨hM, hMN, hdvd, -, -, -⟩ := (isPeriodicExcitation_iff u M N σ_u).mp hu
  have hNp_mul : N / M * M = N := Nat.div_mul_cancel hdvd
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hNp_ne : ((N / M : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.div_pos hMN.le hM).ne'
  conv_lhs => rhs; rw [← hNp_mul]
  push_cast
  field_simp

/-- Frequency-domain ETFE estimation error decomposition
$\hat{G}_k - G(e^{j\omega_k}) = V_k U_k^{-1} + T_{k,N} U_k^{-1}$ at grid bin $k = \ell (N / M)$
under `IsPeriodicExcitation`. -/
theorem etfe_sub_freqResp_eq {Ω : Type*} {d_u d_y d_e M N : ℕ}
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {σ_u : Fin M → ℝ}
    (hu : IsPeriodicExcitation u M N σ_u)
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (l : Fin M) (ω : Ω) :
    etfe u (fun i t r ↦ observedOutput g u h e i t ω r) N (l.val * (N / M)) -
        freqResp g (2 * Real.pi * ((l.val * (N / M) : ℕ) : ℝ) / (N : ℝ)) =
      stackedRealDft N (fun i t r ↦ filteredNoise h e i (t : ℤ) ω r) (l.val * (N / M)) *
          (stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) (l.val * (N / M)))⁻¹ +
        transientMatrix g u N (l.val * (N / M)) *
          (stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) (l.val * (N / M)))⁻¹ := by
  let _ : Invertible (stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) (l.val * (N / M))) :=
    invertible_stackedRealDft_periodic hu l
  rw [etfe_def, stackedRealDft_observedOutput_eq g u h e N (l.val * (N / M)) ω,
    Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  abel

/-- Deterministic samplewise operator-norm bound on $G(e^{j\omega_k}) - \hat{G}_k$ at grid bin
$k = \ell (N / M)$ under `IsPeriodicExcitation`. -/
theorem norm_freqResp_sub_etfe_le {Ω : Type*} {d_u d_y d_e M N : ℕ}
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {σ_u : Fin M → ℝ}
    (hu : IsPeriodicExcitation u M N σ_u)
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ) (l : Fin M) (ω : Ω) :
    ‖freqResp g (2 * Real.pi * ((l.val * (N / M) : ℕ) : ℝ) / (N : ℝ)) -
        etfe u (fun i t r ↦ observedOutput g u h e i t ω r) N (l.val * (N / M))‖ ≤
      (‖stackedRealDft N (fun i t r ↦ filteredNoise h e i (t : ℤ) ω r) (l.val * (N / M))‖ +
          ‖transientMatrix g u N (l.val * (N / M))‖) *
        (Real.sqrt (M : ℝ) / (σ_u l * Real.sqrt (N : ℝ))) := by
  let k : ℕ := l.val * (N / M)
  let V_k := stackedRealDft N (fun i t r ↦ filteredNoise h e i (t : ℤ) ω r) k
  let T_k := transientMatrix g u N k
  let U_k := stackedRealDft N (fun i t r ↦ u i (t : ℤ) r) k
  rw [norm_sub_rev, etfe_sub_freqResp_eq g hu h e l ω]
  calc ‖V_k * U_k⁻¹ + T_k * U_k⁻¹‖
      ≤ ‖V_k * U_k⁻¹‖ + ‖T_k * U_k⁻¹‖ := norm_add_le _ _
    _ ≤ ‖V_k‖ * ‖U_k⁻¹‖ + ‖T_k‖ * ‖U_k⁻¹‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ = (‖V_k‖ + ‖T_k‖) * ‖U_k⁻¹‖ := (add_mul _ _ _).symm
    _ ≤ (‖V_k‖ + ‖T_k‖) * (Real.sqrt (M : ℝ) / (σ_u l * Real.sqrt (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (l2_opNorm_stackedRealDft_periodic_inv_le hu l)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))

end ErrorDecomposition

/-! ### 3. Universal Constant, Single-Bin Tail, and Finite-Sample ETFE Guarantees -/

section FiniteSampleGuarantees

/-- Universal constant $c = 48 \sqrt{\log 9}$ governing the finite-sample ETFE concentration
bounds. -/
noncomputable def etfeUniversalConst : ℝ := 48 * Real.sqrt (Real.log 9)

/-- Definitional unfolding of `etfeUniversalConst`. -/
theorem etfeUniversalConst_def : etfeUniversalConst = 48 * Real.sqrt (Real.log 9) := by
  rfl

private lemma one_lt_log_nine : 1 < Real.log 9 := by
  have hexp : Real.exp 1 < 9 := by linarith [Real.exp_one_lt_d9]
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp

/-- The universal constant `etfeUniversalConst` strictly exceeds $1$. -/
theorem one_lt_etfeUniversalConst : 1 < etfeUniversalConst := by
  rw [etfeUniversalConst_def]
  have hsqrt : 1 < Real.sqrt (Real.log 9) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_log_nine
  linarith

/-- Strict positivity of `etfeUniversalConst`. -/
theorem etfeUniversalConst_pos : 0 < etfeUniversalConst :=
  zero_lt_one.trans one_lt_etfeUniversalConst

/-- Single-frequency high-probability upper tail bound on the stacked noise DFT
$\|V_k\|_{\mathrm{op}}$ for any nonzero square-summable filter $h \ne 0$ and failure probability
$\tilde{\delta} \in (0, 1]$. -/
theorem measureReal_opNorm_noiseDft_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e : ℕ} [NeZero d_u]
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h) (hh_ne : h ≠ 0)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    {N : ℕ} (hN : 0 < N) (k : ℕ) {δ_tilde : ℝ} (hδ0 : 0 < δ_tilde) (hδ1 : δ_tilde ≤ 1) :
    P.real {ω |
        Real.sqrt ((aliasedPSD P h e N k).trace.re) +
          etfeUniversalConst * (K ^ 2 / σ_e ^ 2) * Real.sqrt ‖aliasedPSD P h e N k‖ *
            Real.sqrt ((d_u : ℝ) + Real.log (1 / δ_tilde)) <
        ‖stackedRealDft N (fun i t r ↦ filteredNoise h e i (t : ℤ) ω r) k‖} ≤ δ_tilde := by
  have he' := (isSubgaussianNoise_iff P e σ_e K).mp he
  have hσ_pos : 0 < σ_e := he'.1
  have hK_pos : 0 < K := he'.2.1
  have hprob : IsProbabilityMeasure P := he'.2.2.1.isProbabilityMeasure
  let Φ := aliasedPSD P h e N k
  let tr : ℝ := Φ.trace.re
  let V : Ω → Matrix (Fin d_y) (Fin d_u) ℂ :=
    fun ω ↦ stackedRealDft N (fun i t r ↦ filteredNoise h e i (t : ℤ) ω r) k
  have htr_pos : 0 < tr := aliasedPSD_trace_pos_of_ne_zero hh hh_ne he hN k
  have hΦ_pos : 0 < ‖Φ‖ := aliasedPSD_opNorm_pos_of_ne_zero hh hh_ne he hN k
  have hlog9_pos : 0 < Real.log 9 := zero_lt_one.trans one_lt_log_nine
  have hdu_pos : (0 : ℝ) < (d_u : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d_u))
  have hlogδ_nonneg : 0 ≤ Real.log (1 / δ_tilde) := Real.log_nonneg (one_le_one_div hδ0 hδ1)
  let R : ℝ := (d_u : ℝ) + Real.log (1 / δ_tilde)
  let L : ℝ := 4 * Real.log 9 * (d_u : ℝ) + Real.log (1 / δ_tilde)
  have hL_pos : 0 < L := by positivity
  let s : ℝ := 12 * (K ^ 2 / σ_e ^ 2) * (Real.sqrt ‖Φ‖ / Real.sqrt tr) * Real.sqrt L
  have hs_pos : 0 < s := by positivity
  have h2s_le :
      2 * s * Real.sqrt tr ≤
        etfeUniversalConst * (K ^ 2 / σ_e ^ 2) * Real.sqrt ‖Φ‖ * Real.sqrt R := by
    have hsqrt_tr_ne : Real.sqrt tr ≠ 0 := (Real.sqrt_pos.mpr htr_pos).ne'
    have h2s_eq : 2 * s * Real.sqrt tr = 24 * (K ^ 2 / σ_e ^ 2) * Real.sqrt ‖Φ‖ * Real.sqrt L := by
      dsimp only [s]; field_simp; ring
    have hc_eq : etfeUniversalConst * Real.sqrt R = 24 * Real.sqrt (4 * Real.log 9 * R) := by
      have h4 : Real.sqrt (4 * Real.log 9) = 2 * Real.sqrt (Real.log 9) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [etfeUniversalConst_def, Real.sqrt_mul (by positivity), h4]; ring
    have hL_le : L ≤ 4 * Real.log 9 * R := by dsimp only [L, R]; nlinarith [one_lt_log_nine]
    rw [h2s_eq, show etfeUniversalConst * (K ^ 2 / σ_e ^ 2) * Real.sqrt ‖Φ‖ * Real.sqrt R =
        (K ^ 2 / σ_e ^ 2) * Real.sqrt ‖Φ‖ * (etfeUniversalConst * Real.sqrt R) by ring, hc_eq]
    calc 24 * (K ^ 2 / σ_e ^ 2) * Real.sqrt ‖Φ‖ * Real.sqrt L
        = (K ^ 2 / σ_e ^ 2) * Real.sqrt ‖Φ‖ * (24 * Real.sqrt L) := by ring
      _ ≤ (K ^ 2 / σ_e ^ 2) * Real.sqrt ‖Φ‖ * (24 * Real.sqrt (4 * Real.log 9 * R)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL_le) (by norm_num)) (by positivity)
  have hsub : {ω | Real.sqrt tr +
        etfeUniversalConst * (K ^ 2 / σ_e ^ 2) * Real.sqrt ‖Φ‖ * Real.sqrt R < ‖V ω‖} ⊆
      {ω | 2 * s * Real.sqrt tr < |‖V ω‖ - Real.sqrt tr|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact (by linarith : 2 * s * Real.sqrt tr < ‖V ω‖ - Real.sqrt tr).trans_le (le_abs_self _)
  have hexp_eq : -(1 / 144 : ℝ) * s ^ 2 * (σ_e ^ 4 / K ^ 4) * (tr / ‖Φ‖) = -L := by
    have hs2 : s ^ 2 = 144 * (K ^ 4 / σ_e ^ 4) * (‖Φ‖ / tr) * L := by
      dsimp only [s]
      rw [mul_pow, mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt hΦ_pos.le,
        Real.sq_sqrt htr_pos.le, Real.sq_sqrt hL_pos.le]; ring
    rw [hs2]; field_simp [hσ_pos.ne', hK_pos.ne', htr_pos.ne', hΦ_pos.ne']
  have h9_pow : (9 : ℝ) ^ (2 * d_u) = Real.exp (2 * Real.log 9 * (d_u : ℝ)) := by
    rw [← Real.exp_log (show (0 : ℝ) < (9 : ℝ) ^ (2 * d_u) by positivity), Real.log_pow]
    congr 1; push_cast; ring
  have h2_le : (2 : ℝ) ≤ (9 : ℝ) ^ (2 * d_u) := by
    have hdu_ge : 1 ≤ 2 * d_u := by have := NeZero.ne d_u; omega
    exact (show (2 : ℝ) ≤ (9 : ℝ) ^ 1 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hdu_ge)
  calc P.real {ω | Real.sqrt tr +
          etfeUniversalConst * (K ^ 2 / σ_e ^ 2) * Real.sqrt ‖Φ‖ * Real.sqrt R < ‖V ω‖}
      ≤ P.real {ω | 2 * s * Real.sqrt tr < |‖V ω‖ - Real.sqrt tr|} :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ (9 : ℝ) ^ (2 * d_u) * 2 *
          Real.exp (-(1 / 144 : ℝ) * s ^ 2 * (σ_e ^ 4 / K ^ 4) * (tr / ‖Φ‖)) :=
        noise_concentration hh he hN k htr_pos hs_pos
    _ = (9 : ℝ) ^ (2 * d_u) * 2 * Real.exp (-L) := by rw [hexp_eq]
    _ ≤ (9 : ℝ) ^ (2 * d_u) * (9 : ℝ) ^ (2 * d_u) * Real.exp (-L) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2_le (by positivity)) (Real.exp_nonneg _)
    _ = δ_tilde := by
        rw [h9_pow, ← Real.exp_add, ← Real.exp_add]
        have hsum_exp :
            2 * Real.log 9 * (d_u : ℝ) + 2 * Real.log 9 * (d_u : ℝ) + (-L) =
              -Real.log (1 / δ_tilde) := by dsimp only [L]; ring
        rw [hsum_exp, Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]

/-- Frequency-wise finite-sample ETFE error bound at grid index $\ell \in \mathrm{Fin}\,M$:
$$\varepsilon_\ell = \frac{2 \|G\|_\star D_u \sqrt{d_u} \sqrt{M}}{\sigma_{u,\ell} N} +
\frac{\sqrt{M}}{\sqrt{N}} \mathrm{SNR}_{\ell N_p, N}^{-1} \left(\sqrt{d_y} +
c \frac{K^2}{\sigma_e^2} \sqrt{d_u + \log(M / \delta)}\right).$$ -/
noncomputable def etfeGridBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d_u d_y d_e M : ℕ} [NeZero d_u]
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ)
    (D_u σ_e K : ℝ) (σ_u : Fin M → ℝ) (N : ℕ) (δ : ℝ) (l : Fin M) : ℝ :=
  2 * strictStabilityNorm g * D_u * Real.sqrt (d_u : ℝ) * Real.sqrt (M : ℝ) /
      (σ_u l * (N : ℝ)) +
    (Real.sqrt (M : ℝ) / Real.sqrt (N : ℝ)) * (snr P h e σ_u N l)⁻¹ *
      (Real.sqrt (d_y : ℝ) +
        etfeUniversalConst * (K ^ 2 / σ_e ^ 2) *
          Real.sqrt ((d_u : ℝ) + Real.log ((M : ℝ) / δ)))

/-- Definitional unfolding of `etfeGridBound`. -/
theorem etfeGridBound_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d_u d_y d_e M : ℕ} [NeZero d_u]
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ)
    (D_u σ_e K : ℝ) (σ_u : Fin M → ℝ) (N : ℕ) (δ : ℝ) (l : Fin M) :
    etfeGridBound P g h e D_u σ_e K σ_u N δ l =
      2 * strictStabilityNorm g * D_u * Real.sqrt (d_u : ℝ) * Real.sqrt (M : ℝ) /
          (σ_u l * (N : ℝ)) +
        (Real.sqrt (M : ℝ) / Real.sqrt (N : ℝ)) * (snr P h e σ_u N l)⁻¹ *
          (Real.sqrt (d_y : ℝ) +
            etfeUniversalConst * (K ^ 2 / σ_e ^ 2) *
              Real.sqrt ((d_u : ℝ) + Real.log ((M : ℝ) / δ))) := by
  rfl

/-- Strict positivity $\varepsilon_\ell > 0$ of `etfeGridBound` at every grid index
$\ell \in \mathrm{Fin}\,M$ for $\delta \in (0, 1)$ and $h \ne 0$. -/
theorem etfeGridBound_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e M N : ℕ} [NeZero d_u]
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {D_u : ℝ} (hu_bdd : IsBoundedInput u D_u)
    {σ_u : Fin M → ℝ} (hu_exc : IsPeriodicExcitation u M N σ_u)
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h) (hh_ne : h ≠ 0)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (l : Fin M) :
    0 < etfeGridBound P g h e D_u σ_e K σ_u N δ l := by
  obtain ⟨hDu, -⟩ := (isBoundedInput_iff u D_u).mp hu_bdd
  obtain ⟨hM, hMN, -, -, hσ, -⟩ := (isPeriodicExcitation_iff u M N σ_u).mp hu_exc
  have he' := (isSubgaussianNoise_iff P e σ_e K).mp he
  have hσe_pos : 0 < σ_e := he'.1
  have hK_pos : 0 < K := he'.2.1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_trans hM hMN)
  have hdu_pos : (0 : ℝ) < (d_u : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d_u))
  have hM_ge_one : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlog_pos : 0 < Real.log ((M : ℝ) / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (hδ1.trans_le hM_ge_one))
  have hsnr_pos : 0 < snr P h e σ_u N l := snr_pos_of_ne_zero hu_exc hh hh_ne he l
  have hc_pos : 0 < etfeUniversalConst := etfeUniversalConst_pos
  have hg_nonneg : 0 ≤ strictStabilityNorm g := strictStabilityNorm_nonneg g
  have hσl_pos : 0 < σ_u l := hσ l
  rw [etfeGridBound_def]
  positivity

/-- Union-failure tail bound across the $M$-point periodic excitation frequency grid: the
probability that $\|G(e^{j\omega_{\ell N_p}}) - \hat{G}_{\ell N_p}\|_{\mathrm{op}}$ exceeds
`etfeGridBound` at any $\ell \in \mathrm{Fin}\,M$ is at most $\delta$. -/
theorem finite_sample_etfe_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e M N : ℕ} [NeZero d_u]
    {g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ} (hg : IsStrictlyStable g)
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {D_u : ℝ} (hu_bdd : IsBoundedInput u D_u)
    {σ_u : Fin M → ℝ} (hu_exc : IsPeriodicExcitation u M N σ_u)
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h) (hh_ne : h ≠ 0)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | ∃ l : Fin M,
        etfeGridBound P g h e D_u σ_e K σ_u N δ l <
          ‖freqResp g (2 * Real.pi * ((l.val * (N / M) : ℕ) : ℝ) / (N : ℝ)) -
            etfe u (fun i t r ↦ observedOutput g u h e i t ω r) N (l.val * (N / M))‖} ≤ δ := by
  obtain ⟨hM, hMN, -, -, hσ, -⟩ := (isPeriodicExcitation_iff u M N σ_u).mp hu_exc
  have hprob : IsProbabilityMeasure P :=
    ((isSubgaussianNoise_iff P e σ_e K).mp he).2.2.1.isProbabilityMeasure
  have hN : 0 < N := lt_trans hM hMN
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM_ge_one : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  let δ_tilde : ℝ := δ / (M : ℝ)
  have hδt0 : 0 < δ_tilde := div_pos hδ0 hM_pos
  have hδt1 : δ_tilde ≤ 1 := (div_le_one hM_pos).mpr (hδ1.le.trans hM_ge_one)
  have hinv_δt : 1 / δ_tilde = (M : ℝ) / δ := one_div_div δ (M : ℝ)
  let err (l : Fin M) (ω : Ω) : ℝ :=
    ‖freqResp g (2 * Real.pi * ((l.val * (N / M) : ℕ) : ℝ) / (N : ℝ)) -
      etfe u (fun i t r ↦ observedOutput g u h e i t ω r) N (l.val * (N / M))‖
  let badBin : Fin M → Set Ω := fun l ↦
    let k := l.val * (N / M)
    {ω | Real.sqrt ((aliasedPSD P h e N k).trace.re) +
        etfeUniversalConst * (K ^ 2 / σ_e ^ 2) * Real.sqrt ‖aliasedPSD P h e N k‖ *
          Real.sqrt ((d_u : ℝ) + Real.log (1 / δ_tilde)) <
      ‖stackedRealDft N (fun i t r ↦ filteredNoise h e i (t : ℤ) ω r) k‖}
  have hsub : {ω | ∃ l : Fin M, etfeGridBound P g h e D_u σ_e K σ_u N δ l < err l ω} ⊆
      ⋃ l ∈ (Finset.univ : Finset (Fin M)), badBin l := by
    rintro ω ⟨l, hl⟩
    refine Set.mem_iUnion₂.mpr ⟨l, Finset.mem_univ l, ?_⟩
    by_contra hnot
    simp only [badBin, Set.mem_ofPred_eq, not_lt] at hnot
    let k : ℕ := l.val * (N / M)
    let Φ := aliasedPSD P h e N k
    let B : ℝ := Real.sqrt (d_y : ℝ) +
      etfeUniversalConst * (K ^ 2 / σ_e ^ 2) * Real.sqrt ((d_u : ℝ) + Real.log ((M : ℝ) / δ))
    have htr_le : Real.sqrt (Φ.trace.re) ≤ Real.sqrt (d_y : ℝ) * Real.sqrt ‖Φ‖ := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg d_y)]
      exact Real.sqrt_le_sqrt (aliasedPSD_trace_le_dim_mul_opNorm P h e N k)
    have hVk_le :
        ‖stackedRealDft N (fun i t r ↦ filteredNoise h e i (t : ℤ) ω r) k‖ ≤
          Real.sqrt ‖Φ‖ * B := by
      rw [hinv_δt] at hnot
      have hmul : Real.sqrt (d_y : ℝ) * Real.sqrt ‖Φ‖ +
          etfeUniversalConst * (K ^ 2 / σ_e ^ 2) * Real.sqrt ‖Φ‖ *
            Real.sqrt ((d_u : ℝ) + Real.log ((M : ℝ) / δ)) = Real.sqrt ‖Φ‖ * B := by
        dsimp only [B]; ring
      linarith
    have hTk_le := norm_transientMatrix_le hg hu_bdd hN k
    have herr_le := norm_freqResp_sub_etfe_le g hu_exc h e l ω
    have hscale_nonneg : 0 ≤ Real.sqrt (M : ℝ) / (σ_u l * Real.sqrt (N : ℝ)) :=
      div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (hσ l).le (Real.sqrt_nonneg _))
    have hbound_eq :
        (Real.sqrt ‖Φ‖ * B +
          2 * strictStabilityNorm g * D_u * Real.sqrt (d_u : ℝ) / Real.sqrt (N : ℝ)) *
          (Real.sqrt (M : ℝ) / (σ_u l * Real.sqrt (N : ℝ))) =
        etfeGridBound P g h e D_u σ_e K σ_u N δ l := by
      have hden : Real.sqrt (N : ℝ) * (σ_u l * Real.sqrt (N : ℝ)) = σ_u l * (N : ℝ) := by
        calc Real.sqrt (N : ℝ) * (σ_u l * Real.sqrt (N : ℝ))
            = σ_u l * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
          _ = σ_u l * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
      have hterm1 :
          (2 * strictStabilityNorm g * D_u * Real.sqrt (d_u : ℝ) / Real.sqrt (N : ℝ)) *
              (Real.sqrt (M : ℝ) / (σ_u l * Real.sqrt (N : ℝ))) =
            2 * strictStabilityNorm g * D_u * Real.sqrt (d_u : ℝ) * Real.sqrt (M : ℝ) /
              (σ_u l * (N : ℝ)) := by
        rw [div_mul_div_comm, hden]
      have hterm2 :
          Real.sqrt ‖Φ‖ * B * (Real.sqrt (M : ℝ) / (σ_u l * Real.sqrt (N : ℝ))) =
            (Real.sqrt (M : ℝ) / Real.sqrt (N : ℝ)) * (Real.sqrt ‖Φ‖ / σ_u l) * B := by
        rw [div_mul_div_comm]; ring
      rw [add_mul, hterm2, hterm1, add_comm]
      dsimp only [Φ, k, B]
      rw [etfeGridBound_def, inv_snr_eq]
    have hle_grid : err l ω ≤ etfeGridBound P g h e D_u σ_e K σ_u N δ l :=
      (herr_le.trans (mul_le_mul_of_nonneg_right (add_le_add hVk_le hTk_le) hscale_nonneg)).trans_eq
        hbound_eq
    exact not_lt_of_ge hle_grid hl
  calc P.real {ω | ∃ l : Fin M, etfeGridBound P g h e D_u σ_e K σ_u N δ l < err l ω}
      ≤ P.real (⋃ l ∈ (Finset.univ : Finset (Fin M)), badBin l) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin M)), P.real (badBin l) :=
        measureReal_biUnion_finset_le Finset.univ badBin
    _ ≤ ∑ _l ∈ (Finset.univ : Finset (Fin M)), δ_tilde :=
        Finset.sum_le_sum fun l _ ↦
          measureReal_opNorm_noiseDft_gt_le hh hh_ne he hN (l.val * (N / M)) hδt0 hδt1
    _ = (M : ℝ) * (δ / (M : ℝ)) := by simp [δ_tilde, Finset.sum_const, nsmul_eq_mul]
    _ = δ := mul_div_cancel₀ δ hM_pos.ne'

/-- Simultaneous $(1 - \delta)$-confidence finite-sample ETFE guarantee across all $M$ periodic
excitation grid frequencies $k = \ell (N / M)$, $\ell \in \mathrm{Fin}\,M$. -/
theorem finite_sample_etfe {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e M N : ℕ} [NeZero d_u]
    {g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ} (hg : IsStrictlyStable g)
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {D_u : ℝ} (hu_bdd : IsBoundedInput u D_u)
    {σ_u : Fin M → ℝ} (hu_exc : IsPeriodicExcitation u M N σ_u)
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h) (hh_ne : h ≠ 0)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ P.real {ω | ∀ l : Fin M,
        ‖freqResp g (2 * Real.pi * ((l.val * (N / M) : ℕ) : ℝ) / (N : ℝ)) -
          etfe u (fun i t r ↦ observedOutput g u h e i t ω r) N (l.val * (N / M))‖ ≤
          etfeGridBound P g h e D_u σ_e K σ_u N δ l} := by
  have hprob : IsProbabilityMeasure P :=
    ((isSubgaussianNoise_iff P e σ_e K).mp he).2.2.1.isProbabilityMeasure
  let err (l : Fin M) (ω : Ω) : ℝ :=
    ‖freqResp g (2 * Real.pi * ((l.val * (N / M) : ℕ) : ℝ) / (N : ℝ)) -
      etfe u (fun i t r ↦ observedOutput g u h e i t ω r) N (l.val * (N / M))‖
  let G : Set Ω := {ω | ∀ l : Fin M, err l ω ≤ etfeGridBound P g h e D_u σ_e K σ_u N δ l}
  have hcompl : Gᶜ = {ω | ∃ l : Fin M, etfeGridBound P g h e D_u σ_e K σ_u N δ l < err l ω} := by
    ext ω; simp [G]
  have htail : P.real Gᶜ ≤ δ :=
    hcompl ▸ finite_sample_etfe_tail hg hu_bdd hu_exc hh hh_ne he hδ0 hδ1
  have huniv : 1 ≤ P.real G + P.real Gᶜ := by
    calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ = P.real (G ∪ Gᶜ) := by rw [Set.union_compl_self]
      _ ≤ P.real G + P.real Gᶜ := measureReal_union_le G Gᶜ
  linarith

end FiniteSampleGuarantees

end Papers.arxiv_2404_01100
