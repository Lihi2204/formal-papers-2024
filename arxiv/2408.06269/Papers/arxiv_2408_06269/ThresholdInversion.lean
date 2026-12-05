module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou-Faycal, Ibrahim
   Issa, "Testing the Isotropic Cauchy Hypothesis", arXiv:2408.06269 (v1),
   https://arxiv.org/abs/2408.06269, DOI: https://doi.org/10.3390/e26121084. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06269.FalseAlarmIntegrals

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity, Strict Monotonicity, and Unique Threshold Inversion

This module establishes global continuity of the likelihood-ratio test false-alarm and
missed-detection probabilities $P_F(\eta)$ and $1 - P_D(\eta)$ on $\mathbb{R}$, strict
monotonicity (respectively strict antitonicity) on the non-degenerate threshold interval
$[0, \eta_{\mathrm{peak}}]$, and existence and uniqueness of the Neyman–Pearson threshold
inverting $P_F(\eta) = \varepsilon$ or $(1 - P_D(\eta)) = \varepsilon$ for $\varepsilon \in (0, 1)$,
supporting Section 4.3 (`\label{lem:regime}` and `\label{th:error}`) of Fahs, Abou-Faycal, and
Issa (`arXiv:2408.06269v1`).

## Main declarations

* `Papers.«arxiv-2408.06269».etaPeak`: effective peak threshold ($\eta_{\max}$ when
  $\xi^2 (n + 1) \ge 2$, and $\eta_0$ otherwise).
* `Papers.«arxiv-2408.06269».pFalseAlarm_of_nonpos`,
  `Papers.«arxiv-2408.06269».pFalseAlarm_of_etaPeak_le`,
  `Papers.«arxiv-2408.06269».pMiss_of_nonpos`,
  `Papers.«arxiv-2408.06269».pMiss_of_etaPeak_le`: boundary values outside
  $(0, \eta_{\mathrm{peak}})$.
* `Papers.«arxiv-2408.06269».continuous_pFalseAlarm`,
  `Papers.«arxiv-2408.06269».continuous_pMiss`: global continuity in the threshold $\eta$.
* `Papers.«arxiv-2408.06269».strictMonoOn_pFalseAlarm_Icc`,
  `Papers.«arxiv-2408.06269».strictAntiOn_pMiss_Icc`: strict monotonicity on
  $[0, \eta_{\mathrm{peak}}]$.
* `Papers.«arxiv-2408.06269».existsUnique_threshold_pFalseAlarm`,
  `Papers.«arxiv-2408.06269».existsUnique_threshold_pMiss`: unique threshold inversion for
  $\varepsilon \in (0, 1)$.

## Source correspondence

* `Arxiv.tex`:
  - Section 2 (`\label{sec:PF}`) and Section 4.1 (`Preliminaries`): monotonicity of $P_F$ and $P_D$
    in $\eta$.
  - Section 4.3 (`\label{th:error}`): well-posedness of threshold inversion $P_F = \varepsilon$
    and $1 - P_D = \varepsilon$.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology

open scoped Interval

namespace Papers.arxiv_2408_06269

/-! ### Effective peak threshold `etaPeak` -/

/-- Effective upper threshold beyond which `lrtAcceptGaussian` has measure zero: `etaMax n ξ`
when `2 ≤ ξ^2 * (n + 1)` and `etaZero n ξ` otherwise. -/
def etaPeak (n : ℕ) (ξ : ℝ) : ℝ :=
  if 2 ≤ ξ ^ 2 * ((n : ℝ) + 1) then etaMax n ξ else etaZero n ξ

/-- Unfolding lemma for `etaPeak`. -/
theorem etaPeak_def (n : ℕ) (ξ : ℝ) :
    etaPeak n ξ = if 2 ≤ ξ ^ 2 * ((n : ℝ) + 1) then etaMax n ξ else etaZero n ξ := by rfl

/-- Positivity of `etaPeak` for `ξ > 0`. -/
theorem etaPeak_pos (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) : 0 < etaPeak n ξ := by
  rw [etaPeak_def]
  split_ifs
  · exact etaMax_pos n hξ
  · exact etaZero_pos n hξ

/-- Upper bound `etaPeak n ξ ≤ etaMax n ξ` for `ξ > 0`. -/
theorem etaPeak_le_etaMax (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) : etaPeak n ξ ≤ etaMax n ξ := by
  rw [etaPeak_def]
  split_ifs
  · exact le_rfl
  · rw [← radialLikelihoodRatio_zero n ξ]
    exact radialLikelihoodRatio_le_etaMax n hξ 0

/-- Lower bound `etaZero n ξ ≤ etaPeak n ξ` for `ξ > 0`. -/
theorem etaZero_le_etaPeak (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) : etaZero n ξ ≤ etaPeak n ξ := by
  rw [etaPeak_def]
  split_ifs
  · rw [← radialLikelihoodRatio_zero n ξ]
    exact radialLikelihoodRatio_le_etaMax n hξ 0
  · exact le_rfl

private lemma max_zero_rootR1Sq_eq_rootR2Sq_etaPeak (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    max 0 (rootR1Sq n ξ (etaPeak n ξ)) = max 0 (rootR2Sq n ξ (etaPeak n ξ)) := by
  rw [etaPeak_def]
  split_ifs with h
  · rw [rootR1Sq_etaMax n hξ, rootR2Sq_etaMax n hξ]
  · push Not at h
    have hle : rootR1Sq n ξ (etaZero n ξ) ≤ 0 :=
      rootR1Sq_nonpos_of_le_etaZero n hξ (etaZero_pos n hξ) le_rfl
    have hhm : -(2 / (((n : ℝ) + 1) * ξ ^ 2)) ≤ -1 := by
      rw [neg_le_neg_iff, one_le_div (by positivity)]
      linarith
    have hr2 : rootR2Sq n ξ (etaZero n ξ) = 0 := by
      rw [rootR2Sq_apply, argW_etaZero n hξ, Real.lambertWNeg_mul_exp_self hhm]
      field_simp [hξ.ne']
      ring
    rw [hr2, max_eq_left hle, max_eq_left le_rfl]

/-! ### Boundary values of `pFalseAlarm` and `pMiss` -/

/-- For `η ≤ 0`, `pFalseAlarm n σ γ η = 0`. -/
theorem pFalseAlarm_of_nonpos (n : ℕ) (σ γ : ℝ) {η : ℝ} (hη : η ≤ 0) :
    pFalseAlarm n σ γ η = 0 := by
  have hprob := isProbabilityMeasure_gaussianLaw n σ
  rw [pFalseAlarm_def, lrtAcceptGaussian_eq_univ_of_nonpos n σ γ hη, compl_univ, measureReal_empty]

/-- For `η ≤ 0`, `pMiss n σ γ η = 1`. -/
theorem pMiss_of_nonpos (n : ℕ) (σ : ℝ) {γ η : ℝ} (hγ : 0 < γ) (hη : η ≤ 0) :
    pMiss n σ γ η = 1 := by
  have hprob := isProbabilityMeasure_cauchyLaw n hγ
  rw [pMiss_def, lrtAcceptGaussian_eq_univ_of_nonpos n σ γ hη, probReal_univ]

/-- At `η = etaPeak`, `pFalseAlarm = 1` when `1 ≤ n`. -/
theorem pFalseAlarm_etaPeak {n : ℕ} (hn : 1 ≤ n) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    pFalseAlarm n σ γ (etaPeak n (xiParam σ γ)) = 1 := by
  have hξ : 0 < xiParam σ γ := xiParam_pos hσ hγ
  have h1 := one_sub_pFalseAlarm_eq_regularizedUpperGamma hn hσ hγ
    (etaPeak_pos n hξ) (etaPeak_le_etaMax n hξ)
  rw [max_zero_rootR1Sq_eq_rootR2Sq_etaPeak n hξ, sub_self] at h1
  linarith

/-- At `η = etaPeak`, `pMiss = 0` when `1 ≤ n`. -/
theorem pMiss_etaPeak {n : ℕ} (hn : 1 ≤ n) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    pMiss n σ γ (etaPeak n (xiParam σ γ)) = 0 := by
  have hξ : 0 < xiParam σ γ := xiParam_pos hσ hγ
  have h1 := pMiss_eq_radial_integral hn hσ hγ (etaPeak_pos n hξ) (etaPeak_le_etaMax n hξ)
  rw [max_zero_rootR1Sq_eq_rootR2Sq_etaPeak n hξ, intervalIntegral.integral_same, mul_zero] at h1
  exact h1

/-- For `etaPeak < η`, `pFalseAlarm = 1`. -/
theorem pFalseAlarm_of_etaPeak_lt (n : ℕ) {σ γ η : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hη : etaPeak n (xiParam σ γ) < η) : pFalseAlarm n σ γ η = 1 := by
  have hprob := isProbabilityMeasure_gaussianLaw n σ
  have hS : lrtAcceptGaussian n σ γ η = ∅ := by
    rw [etaPeak_def] at hη
    split_ifs at hη with h
    · exact lrtAcceptGaussian_eq_empty_of_etaMax_lt n hσ hγ hη
    · exact lrtAcceptGaussian_eq_empty_of_small_dim n hσ hγ (le_of_not_ge h) hη
  rw [pFalseAlarm_def, hS, compl_empty, probReal_univ]

/-- For `etaPeak ≤ η` (with `1 ≤ n`), `pFalseAlarm = 1`. -/
theorem pFalseAlarm_of_etaPeak_le {n : ℕ} (hn : 1 ≤ n) {σ γ η : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hη : etaPeak n (xiParam σ γ) ≤ η) : pFalseAlarm n σ γ η = 1 := by
  rcases eq_or_lt_of_le hη with rfl | hlt
  · exact pFalseAlarm_etaPeak hn hσ hγ
  · exact pFalseAlarm_of_etaPeak_lt n hσ hγ hlt

/-- For `etaPeak < η`, `pMiss = 0`. -/
theorem pMiss_of_etaPeak_lt (n : ℕ) {σ γ η : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hη : etaPeak n (xiParam σ γ) < η) : pMiss n σ γ η = 0 := by
  have hprob := isProbabilityMeasure_cauchyLaw n hγ
  have hS : lrtAcceptGaussian n σ γ η = ∅ := by
    rw [etaPeak_def] at hη
    split_ifs at hη with h
    · exact lrtAcceptGaussian_eq_empty_of_etaMax_lt n hσ hγ hη
    · exact lrtAcceptGaussian_eq_empty_of_small_dim n hσ hγ (le_of_not_ge h) hη
  rw [pMiss_def, hS, measureReal_empty]

/-- For `etaPeak ≤ η` (with `1 ≤ n`), `pMiss = 0`. -/
theorem pMiss_of_etaPeak_le {n : ℕ} (hn : 1 ≤ n) {σ γ η : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hη : etaPeak n (xiParam σ γ) ≤ η) : pMiss n σ γ η = 0 := by
  rcases eq_or_lt_of_le hη with rfl | hlt
  · exact pMiss_etaPeak hn hσ hγ
  · exact pMiss_of_etaPeak_lt n hσ hγ hlt

/-! ### Right limits at `0⁺` and global continuity -/

private lemma eventually_rootR1Sq_eq_zero (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), max 0 (rootR1Sq n ξ η) = 0 ∧ η ≤ etaMax n ξ := by
  filter_upwards [Ioo_mem_nhdsGT (etaZero_pos n hξ)] with η hη
  refine ⟨max_eq_left (rootR1Sq_nonpos_of_le_etaZero n hξ hη.1 hη.2.le), ?_⟩
  exact hη.2.le.trans
    (by rw [← radialLikelihoodRatio_zero n ξ]; exact radialLikelihoodRatio_le_etaMax n hξ 0)

/-- As `η → 0⁺`, `pFalseAlarm n σ γ η → 0`. -/
theorem tendsto_pFalseAlarm_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n) {σ γ : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) : Tendsto (pFalseAlarm n σ γ) (𝓝[>] 0) (𝓝 0) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have htend_r2 : Tendsto (fun η ↦ max 0 (rootR2Sq n ξ η) / ξ ^ 2) (𝓝[>] 0) atTop := by
    have ht1 := tendsto_rootR2Sq_nhdsGT_zero n hξ
    have ht2 : Tendsto (fun η ↦ max 0 (rootR2Sq n ξ η)) (𝓝[>] 0) atTop :=
      tendsto_atTop_mono (fun η ↦ le_max_right 0 _) ht1
    exact ht2.atTop_div_const (sq_pos_of_pos hξ)
  have htend_Q : Tendsto (fun η ↦ Real.regularizedUpperGamma ((n : ℝ) / 2)
      (max 0 (rootR2Sq n ξ η) / ξ ^ 2)) (𝓝[>] 0) (𝓝 0) :=
    (Real.tendsto_regularizedUpperGamma_atTop ((n : ℝ) / 2)).comp htend_r2
  refine htend_Q.congr' ?_
  filter_upwards [eventually_rootR1Sq_eq_zero n hξ, self_mem_nhdsWithin] with η ⟨hr1, hηm⟩ hη₀
  have hpf := pFalseAlarm_eq_regularizedUpperGamma hn hσ hγ hη₀ hηm
  dsimp only [ξ] at hr1 ⊢
  rw [hpf, hr1, zero_div, Real.regularizedUpperGamma_zero_right hn_pos, sub_self, zero_add]

/-- As `η → 0⁺`, `pMiss n σ γ η → 1`. -/
theorem tendsto_pMiss_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    Tendsto (pMiss n σ γ) (𝓝[>] 0) (𝓝 1) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  let g : ℝ → ℝ := fun r ↦ (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) * r ^ (n - 1)
  let c : ℝ := (2 / Real.sqrt Real.pi) *
    (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2))
  have hint_g : IntegrableOn g (Ioi 0) volume := by
    have heq : g = fun r : ℝ ↦ r ^ (n - 1) * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by
      ext r; dsimp [g]; ring
    rw [heq]
    exact cauchy_radial_integrableOn hn
  have hint_val : ∫ r in Ioi (0 : ℝ), g r =
      Real.sqrt Real.pi * Real.Gamma ((n : ℝ) / 2) / (2 * Real.Gamma (((n : ℝ) + 1) / 2)) := by
    have heq : g = fun r : ℝ ↦ r ^ (n - 1) * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by
      ext r; dsimp [g]; ring
    rw [heq]
    exact integral_Ioi_cauchy_radial hn
  have hsqrt_tend : Tendsto (fun η ↦ Real.sqrt (max 0 (rootR2Sq n ξ η))) (𝓝[>] 0) atTop := by
    have ht2 : Tendsto (fun η ↦ max 0 (rootR2Sq n ξ η)) (𝓝[>] 0) atTop :=
      tendsto_atTop_mono (fun η ↦ le_max_right 0 _) (tendsto_rootR2Sq_nhdsGT_zero n hξ)
    exact Real.tendsto_sqrt_atTop.comp ht2
  have htend_int : Tendsto (fun η ↦ c * ∫ r in (0 : ℝ)..Real.sqrt (max 0 (rootR2Sq n ξ η)), g r)
      (𝓝[>] 0) (𝓝 1) := by
    have hc_int : c * ∫ r in Ioi (0 : ℝ), g r = 1 := by
      rw [hint_val]
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hgn : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hgn1 : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      dsimp [c]
      field_simp [hpi, hgn, hgn1]
    rw [← hc_int]
    exact tendsto_const_nhds.mul (intervalIntegral_tendsto_integral_Ioi 0 hint_g hsqrt_tend)
  refine htend_int.congr' ?_
  filter_upwards [eventually_rootR1Sq_eq_zero n hξ, self_mem_nhdsWithin] with η ⟨hr1, hηm⟩ hη₀
  have hpm := pMiss_eq_radial_integral hn hσ hγ hη₀ hηm
  dsimp only [ξ] at hr1 ⊢
  rw [hpm, hr1, Real.sqrt_zero]

private lemma continuousOn_pFalseAlarm_Ioc {n : ℕ} (hn : 1 ≤ n) {σ γ : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) : ContinuousOn (pFalseAlarm n σ γ) (Ioc 0 (etaPeak n (xiParam σ γ))) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  have hsub : Ioc 0 (etaPeak n ξ) ⊆ Ioc 0 (etaMax n ξ) :=
    Ioc_subset_Ioc_right (etaPeak_le_etaMax n hξ)
  have hr1 : ContinuousOn (fun η ↦ max 0 (rootR1Sq n ξ η) / ξ ^ 2) (Ioc 0 (etaPeak n ξ)) :=
    ((continuous_const.max continuous_id).comp_continuousOn
      ((continuousOn_rootR1Sq n hξ).mono hsub)).div_const _
  have hr2 : ContinuousOn (fun η ↦ max 0 (rootR2Sq n ξ η) / ξ ^ 2) (Ioc 0 (etaPeak n ξ)) :=
    ((continuous_const.max continuous_id).comp_continuousOn
      ((continuousOn_rootR2Sq n hξ).mono hsub)).div_const _
  have hQ : Continuous (Real.regularizedUpperGamma ((n : ℝ) / 2)) :=
    Real.continuous_regularizedUpperGamma ((n : ℝ) / 2)
  have hcont : ContinuousOn (fun η ↦ 1 - Real.regularizedUpperGamma ((n : ℝ) / 2)
      (max 0 (rootR1Sq n ξ η) / ξ ^ 2) +
      Real.regularizedUpperGamma ((n : ℝ) / 2) (max 0 (rootR2Sq n ξ η) / ξ ^ 2))
      (Ioc 0 (etaPeak n ξ)) :=
    (continuousOn_const.sub (hQ.comp_continuousOn hr1)).add (hQ.comp_continuousOn hr2)
  refine hcont.congr fun η hη ↦ ?_
  dsimp only [ξ]
  exact pFalseAlarm_eq_regularizedUpperGamma hn hσ hγ hη.1 (hη.2.trans (etaPeak_le_etaMax n hξ))

private lemma continuous_cauchyRadial (n : ℕ) :
    Continuous (fun r : ℝ ↦ (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) * r ^ (n - 1)) := by
  refine Continuous.mul ?_ (continuous_pow (n - 1))
  exact Continuous.rpow (continuous_const.add (continuous_pow 2)) continuous_const fun r ↦
    Or.inl (by positivity)

private lemma continuousOn_pMiss_Ioc {n : ℕ} (hn : 1 ≤ n) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    ContinuousOn (pMiss n σ γ) (Ioc 0 (etaPeak n (xiParam σ γ))) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  let g : ℝ → ℝ := fun r ↦ (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) * r ^ (n - 1)
  have hg_cont : Continuous g := continuous_cauchyRadial n
  let G : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, g r
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable (μ := volume) a b) 0
  let c : ℝ := (2 / Real.sqrt Real.pi) *
    (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2))
  have hsub : Ioc 0 (etaPeak n ξ) ⊆ Ioc 0 (etaMax n ξ) :=
    Ioc_subset_Ioc_right (etaPeak_le_etaMax n hξ)
  have ha : ContinuousOn (fun η ↦ Real.sqrt (max 0 (rootR1Sq n ξ η))) (Ioc 0 (etaPeak n ξ)) :=
    ((continuous_const.max continuous_id).comp_continuousOn
      ((continuousOn_rootR1Sq n hξ).mono hsub)).sqrt
  have hb : ContinuousOn (fun η ↦ Real.sqrt (max 0 (rootR2Sq n ξ η))) (Ioc 0 (etaPeak n ξ)) :=
    ((continuous_const.max continuous_id).comp_continuousOn
      ((continuousOn_rootR2Sq n hξ).mono hsub)).sqrt
  have hcont : ContinuousOn (fun η ↦ c * (G (Real.sqrt (max 0 (rootR2Sq n ξ η))) -
      G (Real.sqrt (max 0 (rootR1Sq n ξ η))))) (Ioc 0 (etaPeak n ξ)) :=
    continuousOn_const.mul ((hG_cont.comp_continuousOn hb).sub (hG_cont.comp_continuousOn ha))
  refine hcont.congr fun η hη ↦ ?_
  rw [pMiss_eq_radial_integral hn hσ hγ hη.1 (hη.2.trans (etaPeak_le_etaMax n hξ))]
  congr 1
  dsimp only [ξ, G]
  have hint1 := hg_cont.intervalIntegrable (μ := volume) 0
    (Real.sqrt (max 0 (rootR1Sq n (xiParam σ γ) η)))
  have hint2 := hg_cont.intervalIntegrable (μ := volume)
    (Real.sqrt (max 0 (rootR1Sq n (xiParam σ γ) η)))
    (Real.sqrt (max 0 (rootR2Sq n (xiParam σ γ) η)))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  exact eq_sub_of_add_eq' hadd

/-- Global continuity of `pFalseAlarm n σ γ` on `ℝ` for `1 ≤ n`, `σ > 0`, `γ > 0`. -/
theorem continuous_pFalseAlarm {n : ℕ} (hn : 1 ≤ n) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    Continuous (pFalseAlarm n σ γ) := by
  have hpeak : 0 < etaPeak n (xiParam σ γ) := etaPeak_pos n (xiParam_pos hσ hγ)
  rw [continuous_iff_continuousAt]
  intro η
  rcases lt_trichotomy η 0 with hlt0 | rfl | hgt0
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Eventually.mono (Iio_mem_nhds hlt0) fun x hx ↦ (pFalseAlarm_of_nonpos n σ γ hx.le).symm)
  · rw [ContinuousAt, pFalseAlarm_of_nonpos n σ γ le_rfl]
    nth_rw 1 [← nhdsWithin_univ]
    rw [← Iic_union_Ioi (a := (0 : ℝ)), nhdsWithin_union, tendsto_sup]
    refine ⟨?_, tendsto_pFalseAlarm_nhdsGT_zero hn hσ hγ⟩
    exact (tendsto_const_nhds (x := (0 : ℝ))).congr'
      (Eventually.mono self_mem_nhdsWithin fun x hx ↦ (pFalseAlarm_of_nonpos n σ γ hx).symm)
  · rcases lt_trichotomy η (etaPeak n (xiParam σ γ)) with hltP | rfl | hgtP
    · exact (continuousOn_pFalseAlarm_Ioc hn hσ hγ η ⟨hgt0, hltP.le⟩).continuousAt
        (mem_of_superset (Ioo_mem_nhds hgt0 hltP) Ioo_subset_Ioc_self)
    · rw [ContinuousAt, pFalseAlarm_etaPeak hn hσ hγ]
      nth_rw 1 [← nhdsWithin_univ]
      rw [← Iic_union_Ici (a := etaPeak n (xiParam σ γ)), nhdsWithin_union, tendsto_sup]
      refine ⟨?_, ?_⟩
      · have hleft := (continuousOn_pFalseAlarm_Ioc hn hσ hγ).continuousWithinAt ⟨hpeak, le_rfl⟩
        rw [ContinuousWithinAt, pFalseAlarm_etaPeak hn hσ hγ] at hleft
        exact hleft.mono_left (nhdsWithin_le_iff.mpr
          (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpeak)) self_mem_nhdsWithin))
      · exact (tendsto_const_nhds (x := (1 : ℝ))).congr'
          (Eventually.mono self_mem_nhdsWithin fun x hx ↦
            (pFalseAlarm_of_etaPeak_le hn hσ hγ hx).symm)
    · exact (continuousAt_const (y := (1 : ℝ))).congr
        (Eventually.mono (Ioi_mem_nhds hgtP) fun x hx ↦
          (pFalseAlarm_of_etaPeak_le hn hσ hγ hx.le).symm)

/-- Global continuity of `pMiss n σ γ` on `ℝ` for `1 ≤ n`, `σ > 0`, `γ > 0`. -/
theorem continuous_pMiss {n : ℕ} (hn : 1 ≤ n) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    Continuous (pMiss n σ γ) := by
  have hpeak : 0 < etaPeak n (xiParam σ γ) := etaPeak_pos n (xiParam_pos hσ hγ)
  rw [continuous_iff_continuousAt]
  intro η
  rcases lt_trichotomy η 0 with hlt0 | rfl | hgt0
  · exact (continuousAt_const (y := (1 : ℝ))).congr
      (Eventually.mono (Iio_mem_nhds hlt0) fun x hx ↦ (pMiss_of_nonpos n σ hγ hx.le).symm)
  · rw [ContinuousAt, pMiss_of_nonpos n σ hγ le_rfl]
    nth_rw 1 [← nhdsWithin_univ]
    rw [← Iic_union_Ioi (a := (0 : ℝ)), nhdsWithin_union, tendsto_sup]
    refine ⟨?_, tendsto_pMiss_nhdsGT_zero hn hσ hγ⟩
    exact (tendsto_const_nhds (x := (1 : ℝ))).congr'
      (Eventually.mono self_mem_nhdsWithin fun x hx ↦ (pMiss_of_nonpos n σ hγ hx).symm)
  · rcases lt_trichotomy η (etaPeak n (xiParam σ γ)) with hltP | rfl | hgtP
    · exact (continuousOn_pMiss_Ioc hn hσ hγ η ⟨hgt0, hltP.le⟩).continuousAt
        (mem_of_superset (Ioo_mem_nhds hgt0 hltP) Ioo_subset_Ioc_self)
    · rw [ContinuousAt, pMiss_etaPeak hn hσ hγ]
      nth_rw 1 [← nhdsWithin_univ]
      rw [← Iic_union_Ici (a := etaPeak n (xiParam σ γ)), nhdsWithin_union, tendsto_sup]
      refine ⟨?_, ?_⟩
      · have hleft := (continuousOn_pMiss_Ioc hn hσ hγ).continuousWithinAt ⟨hpeak, le_rfl⟩
        rw [ContinuousWithinAt, pMiss_etaPeak hn hσ hγ] at hleft
        exact hleft.mono_left (nhdsWithin_le_iff.mpr
          (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpeak)) self_mem_nhdsWithin))
      · exact (tendsto_const_nhds (x := (0 : ℝ))).congr'
          (Eventually.mono self_mem_nhdsWithin fun x hx ↦
            (pMiss_of_etaPeak_le hn hσ hγ hx).symm)
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (Eventually.mono (Ioi_mem_nhds hgtP) fun x hx ↦
          (pMiss_of_etaPeak_le hn hσ hγ hx.le).symm)

/-! ### Strict monotonicity and unique threshold inversion -/

private lemma roots_strict_nested {n : ℕ} {ξ η₁ η₂ : ℝ} (hξ : 0 < ξ) (h1 : 0 < η₁)
    (h12 : η₁ < η₂) (h2 : η₂ ≤ etaPeak n ξ) :
    max 0 (rootR1Sq n ξ η₁) ≤ max 0 (rootR1Sq n ξ η₂) ∧
      max 0 (rootR1Sq n ξ η₂) ≤ max 0 (rootR2Sq n ξ η₂) ∧
      max 0 (rootR2Sq n ξ η₂) < max 0 (rootR2Sq n ξ η₁) := by
  have h1m : η₁ ≤ etaMax n ξ := h12.le.trans (h2.trans (etaPeak_le_etaMax n hξ))
  have h2m : η₂ ≤ etaMax n ξ := h2.trans (etaPeak_le_etaMax n hξ)
  have hr1_lt := strictMonoOn_rootR1Sq n hξ ⟨h1, h1m⟩ ⟨h1.trans h12, h2m⟩ h12
  have hr2_lt := strictAntiOn_rootR2Sq n hξ ⟨h1, h1m⟩ ⟨h1.trans h12, h2m⟩ h12
  have h12_2 := rootR1Sq_le_rootR2Sq n hξ (h1.trans h12) h2m
  refine ⟨max_le_max le_rfl hr1_lt.le, max_le_max le_rfl h12_2, ?_⟩
  have hpos1 : 0 < rootR2Sq n ξ η₁ := by
    by_cases h0 : η₁ < etaZero n ξ
    · exact rootR2Sq_pos_of_lt_etaZero n hξ h1 h0
    · push Not at h0
      have hdim : 2 ≤ ξ ^ 2 * ((n : ℝ) + 1) := by
        by_contra hlt
        push Not at hlt
        have hp : etaPeak n ξ = etaZero n ξ := by
          rw [etaPeak_def, ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h)]
        linarith
      have hr1_nn : 0 ≤ rootR1Sq n ξ η₁ := rootR1Sq_nonneg_of_etaZero_le n hξ hdim h0 h1m
      exact lt_of_le_of_lt (hr1_nn.trans hr1_lt.le) (h12_2.trans_lt hr2_lt)
  exact max_lt (lt_max_of_lt_right hpos1) (lt_max_of_lt_right hr2_lt)

private lemma integral_cauchy_radial_pos (n : ℕ) {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) :
    0 < ∫ r in c..d, (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) * r ^ (n - 1) := by
  let g : ℝ → ℝ := fun r ↦ (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) * r ^ (n - 1)
  have hg_cont : Continuous g := continuous_cauchyRadial n
  have hg_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r := fun r hr ↦ by
    dsimp [g]; exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg hr _)
  have hg_pos : ∀ r : ℝ, 0 < r → 0 < g r := fun r hr ↦ by
    dsimp [g]; exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (pow_pos hr _)
  let m : ℝ := (c + d) / 2
  have hcm : c ≤ m := by dsimp [m]; linarith
  have hm0 : 0 < m := by dsimp [m]; linarith
  have hmd : m < d := by dsimp [m]; linarith
  have hI1 : 0 ≤ ∫ r in c..m, g r :=
    intervalIntegral.integral_nonneg hcm fun r hr ↦ hg_nn r (hc.trans hr.1)
  obtain ⟨x0, hx0, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨m, le_rfl, hmd.le⟩ hg_cont.continuousOn
  have hδ : 0 < g x0 := hg_pos x0 (lt_of_lt_of_le hm0 hx0.1)
  have hmono : ∫ r in m..d, g x0 ≤ ∫ r in m..d, g r :=
    intervalIntegral.integral_mono_on hmd.le (intervalIntegrable_const (μ := volume))
      (hg_cont.intervalIntegrable (μ := volume) m d) fun r hr ↦ hmin hr
  have hconst : ∫ _r in m..d, g x0 = (d - m) * g x0 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hI2 : 0 < ∫ r in m..d, g r := by
    have : 0 < (d - m) * g x0 := mul_pos (sub_pos.mpr hmd) hδ
    linarith
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) c m) (hg_cont.intervalIntegrable (μ := volume) m d)
  dsimp only [g] at hI1 hI2 hadd
  linarith

/-- Strict monotonicity of `pFalseAlarm n σ γ` on `[0, etaPeak n ξ]` for `1 ≤ n`. -/
theorem strictMonoOn_pFalseAlarm_Icc {n : ℕ} (hn : 1 ≤ n) {σ γ : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) : StrictMonoOn (pFalseAlarm n σ γ) (Icc 0 (etaPeak n (xiParam σ γ))) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  have hIoc : StrictMonoOn (pFalseAlarm n σ γ) (Ioc 0 (etaPeak n ξ)) := by
    intro η₁ h₁ η₂ h₂ h12
    obtain ⟨hr1, hr12, hr2⟩ := roots_strict_nested hξ h₁.1 h12 h₂.2
    have h1m := h₁.2.trans (etaPeak_le_etaMax n hξ)
    have h2m := h₂.2.trans (etaPeak_le_etaMax n hξ)
    have hp1 := one_sub_pFalseAlarm_eq_regularizedUpperGamma hn hσ hγ h₁.1 h1m
    have hp2 := one_sub_pFalseAlarm_eq_regularizedUpperGamma hn hσ hγ h₂.1 h2m
    have hQanti := Real.strictAntiOn_regularizedUpperGamma (s := (n : ℝ) / 2) (by positivity)
    have hQ1 : Real.regularizedUpperGamma ((n : ℝ) / 2) (max 0 (rootR1Sq n ξ η₂) / ξ ^ 2) ≤
        Real.regularizedUpperGamma ((n : ℝ) / 2) (max 0 (rootR1Sq n ξ η₁) / ξ ^ 2) :=
      hQanti.antitoneOn (div_nonneg (le_max_left 0 _) (sq_nonneg ξ))
        (div_nonneg (le_max_left 0 _) (sq_nonneg ξ))
        (div_le_div_of_nonneg_right hr1 (sq_nonneg ξ))
    have hQ2 : Real.regularizedUpperGamma ((n : ℝ) / 2) (max 0 (rootR2Sq n ξ η₁) / ξ ^ 2) <
        Real.regularizedUpperGamma ((n : ℝ) / 2) (max 0 (rootR2Sq n ξ η₂) / ξ ^ 2) :=
      hQanti (div_nonneg (le_max_left 0 _) (sq_nonneg ξ))
        (div_nonneg (le_max_left 0 _) (sq_nonneg ξ))
        (div_lt_div_of_pos_right hr2 (sq_pos_of_pos hξ))
    dsimp only [ξ] at hQ1 hQ2
    linarith
  intro η₁ h₁ η₂ h₂ h12
  rcases eq_or_lt_of_le h₁.1 with rfl | h1_pos
  · have hm : 0 < η₂ / 2 ∧ η₂ / 2 ≤ etaPeak n ξ := ⟨half_pos h12, by linarith [h₂.2]⟩
    have hlt := hIoc ⟨hm.1, hm.2⟩ ⟨h12, h₂.2⟩ (by linarith)
    have h0 : pFalseAlarm n σ γ 0 = 0 := pFalseAlarm_of_nonpos n σ γ le_rfl
    have hnn := (pFalseAlarm_mem_Icc n σ γ (η₂ / 2)).1
    linarith
  · exact hIoc ⟨h1_pos, h₁.2⟩ ⟨h1_pos.trans h12, h₂.2⟩ h12

/-- Strict antitonicity of `pMiss n σ γ` on `[0, etaPeak n ξ]` for `1 ≤ n`. -/
theorem strictAntiOn_pMiss_Icc {n : ℕ} (hn : 1 ≤ n) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    StrictAntiOn (pMiss n σ γ) (Icc 0 (etaPeak n (xiParam σ γ))) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  let g : ℝ → ℝ := fun r ↦ (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) * r ^ (n - 1)
  have hg_cont : Continuous g := continuous_cauchyRadial n
  have hIoc : StrictAntiOn (pMiss n σ γ) (Ioc 0 (etaPeak n ξ)) := by
    intro η₁ h₁ η₂ h₂ h12
    obtain ⟨hr1, hr12, hr2⟩ := roots_strict_nested hξ h₁.1 h12 h₂.2
    have h1m := h₁.2.trans (etaPeak_le_etaMax n hξ)
    have h2m := h₂.2.trans (etaPeak_le_etaMax n hξ)
    have hp1 := pMiss_eq_radial_integral hn hσ hγ h₁.1 h1m
    have hp2 := pMiss_eq_radial_integral hn hσ hγ h₂.1 h2m
    let a₁ := Real.sqrt (max 0 (rootR1Sq n ξ η₁))
    let a₂ := Real.sqrt (max 0 (rootR1Sq n ξ η₂))
    let b₂ := Real.sqrt (max 0 (rootR2Sq n ξ η₂))
    let b₁ := Real.sqrt (max 0 (rootR2Sq n ξ η₁))
    have ha₁ : 0 ≤ a₁ := Real.sqrt_nonneg _
    have ha₁₂ : a₁ ≤ a₂ := Real.sqrt_le_sqrt hr1
    have hb₂ : 0 ≤ b₂ := Real.sqrt_nonneg _
    have hb₂₁ : b₂ < b₁ := Real.sqrt_lt_sqrt (le_max_left 0 _) hr2
    have hleft_nn : 0 ≤ ∫ r in a₁..a₂, g r :=
      intervalIntegral.integral_nonneg ha₁₂ fun r hr ↦ by
        dsimp [g]
        exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg (ha₁.trans hr.1) _)
    have hright_pos : 0 < ∫ r in b₂..b₁, g r := integral_cauchy_radial_pos n hb₂ hb₂₁
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) a₁ a₂)
      (hg_cont.intervalIntegrable (μ := volume) a₂ b₂)
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) a₁ b₂)
      (hg_cont.intervalIntegrable (μ := volume) b₂ b₁)
    have hdiff : ∫ r in a₂..b₂, g r < ∫ r in a₁..b₁, g r := by
      dsimp only [g] at hleft_nn hright_pos hadd1 hadd2 ⊢
      linarith
    have hgn : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hgn1 : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hc : 0 < (2 / Real.sqrt Real.pi) *
        (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) := by positivity
    rw [hp1, hp2]
    exact mul_lt_mul_of_pos_left hdiff hc
  intro η₁ h₁ η₂ h₂ h12
  rcases eq_or_lt_of_le h₁.1 with rfl | h1_pos
  · have hm : 0 < η₂ / 2 ∧ η₂ / 2 ≤ etaPeak n ξ := ⟨half_pos h12, by linarith [h₂.2]⟩
    have hlt := hIoc ⟨hm.1, hm.2⟩ ⟨h12, h₂.2⟩ (by linarith)
    have h0 : pMiss n σ γ 0 = 1 := pMiss_of_nonpos n σ hγ le_rfl
    have hle1 := (pMiss_mem_Icc n hγ σ (η₂ / 2)).2
    linarith
  · exact hIoc ⟨h1_pos, h₁.2⟩ ⟨h1_pos.trans h12, h₂.2⟩ h12

/-- For every `ε ∈ (0, 1)`, there exists a unique threshold `η ∈ ℝ` with `pFalseAlarm n σ γ η = ε`,
and this unique threshold lies strictly inside `(0, etaPeak n (xiParam σ γ))`. -/
theorem existsUnique_threshold_pFalseAlarm {n : ℕ} (hn : 1 ≤ n) {σ γ ε : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1) :
    ∃! η : ℝ, pFalseAlarm n σ γ η = ε := by
  let ξ := xiParam σ γ
  have hpeak : 0 < etaPeak n ξ := etaPeak_pos n (xiParam_pos hσ hγ)
  have hcont : ContinuousOn (pFalseAlarm n σ γ) (Icc 0 (etaPeak n ξ)) :=
    (continuous_pFalseAlarm hn hσ hγ).continuousOn
  have hivt : Icc (0 : ℝ) 1 ⊆ pFalseAlarm n σ γ '' Icc 0 (etaPeak n ξ) := by
    nth_rw 1 [← pFalseAlarm_of_nonpos n σ γ le_rfl, ← pFalseAlarm_etaPeak hn hσ hγ]
    exact intermediate_value_Icc hpeak.le hcont
  obtain ⟨η, hηIcc, hηeq⟩ := hivt ⟨hε.1.le, hε.2.le⟩
  refine ⟨η, hηeq, fun η' hη' ↦ ?_⟩
  dsimp only at hη'
  have hη'_Icc : η' ∈ Icc 0 (etaPeak n ξ) := by
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      rw [pFalseAlarm_of_nonpos n σ γ hlt.le] at hη'
      linarith [hε.1]
    · by_contra hlt
      push Not at hlt
      rw [pFalseAlarm_of_etaPeak_le hn hσ hγ hlt.le] at hη'
      linarith [hε.2]
  exact (strictMonoOn_pFalseAlarm_Icc hn hσ hγ).injOn hη'_Icc hηIcc (hη'.trans hηeq.symm)

/-- The unique threshold `η` solving `pFalseAlarm n σ γ η = ε` for `ε ∈ (0, 1)` lies in
`(0, etaPeak n (xiParam σ γ))`. -/
theorem threshold_mem_Ioo_of_pFalseAlarm_eq {n : ℕ} (hn : 1 ≤ n) {σ γ η ε : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1) (hpf : pFalseAlarm n σ γ η = ε) :
    η ∈ Ioo 0 (etaPeak n (xiParam σ γ)) := by
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    rw [pFalseAlarm_of_nonpos n σ γ hle] at hpf; linarith [hε.1]
  · by_contra hle; push Not at hle
    rw [pFalseAlarm_of_etaPeak_le hn hσ hγ hle] at hpf; linarith [hε.2]

/-- For every `ε ∈ (0, 1)`, there exists a unique threshold `η ∈ ℝ` with `pMiss n σ γ η = ε`,
and this unique threshold lies strictly inside `(0, etaPeak n (xiParam σ γ))`. -/
theorem existsUnique_threshold_pMiss {n : ℕ} (hn : 1 ≤ n) {σ γ ε : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hε : ε ∈ Ioo 0 1) :
    ∃! η : ℝ, pMiss n σ γ η = ε := by
  let ξ := xiParam σ γ
  have hpeak : 0 < etaPeak n ξ := etaPeak_pos n (xiParam_pos hσ hγ)
  have hcont : ContinuousOn (pMiss n σ γ) (Icc 0 (etaPeak n ξ)) :=
    (continuous_pMiss hn hσ hγ).continuousOn
  have hivt : Icc (0 : ℝ) 1 ⊆ pMiss n σ γ '' Icc 0 (etaPeak n ξ) := by
    nth_rw 1 [← pMiss_of_nonpos n σ hγ le_rfl, ← pMiss_etaPeak hn hσ hγ]
    exact intermediate_value_Icc' hpeak.le hcont
  obtain ⟨η, hηIcc, hηeq⟩ := hivt ⟨hε.1.le, hε.2.le⟩
  refine ⟨η, hηeq, fun η' hη' ↦ ?_⟩
  dsimp only at hη'
  have hη'_Icc : η' ∈ Icc 0 (etaPeak n ξ) := by
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      rw [pMiss_of_nonpos n σ hγ hlt.le] at hη'
      linarith [hε.2]
    · by_contra hlt
      push Not at hlt
      rw [pMiss_of_etaPeak_le hn hσ hγ hlt.le] at hη'
      linarith [hε.1]
  exact (strictAntiOn_pMiss_Icc hn hσ hγ).injOn hη'_Icc hηIcc (hη'.trans hηeq.symm)

/-- The unique threshold `η` solving `pMiss n σ γ η = ε` for `ε ∈ (0, 1)` lies in
`(0, etaPeak n (xiParam σ γ))`. -/
theorem threshold_mem_Ioo_of_pMiss_eq {n : ℕ} (hn : 1 ≤ n) {σ γ η ε : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1) (hpm : pMiss n σ γ η = ε) :
    η ∈ Ioo 0 (etaPeak n (xiParam σ γ)) := by
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    rw [pMiss_of_nonpos n σ hγ hle] at hpm; linarith [hε.2]
  · by_contra hle; push Not at hle
    rw [pMiss_of_etaPeak_le hn hσ hγ hle] at hpm; linarith [hε.1]

end Papers.arxiv_2408_06269
