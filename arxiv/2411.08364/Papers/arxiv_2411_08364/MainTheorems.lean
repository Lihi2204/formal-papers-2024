module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Roy, Kevin You, "Non-zero values of
   a family of approximations of a class of $L$-functions", arXiv:2411.08364,
   https://arxiv.org/abs/2411.08364. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2411_08364.Defs

import PaperLib.Analysis.SpecialFunctions.SectorialStirling
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Papers.arxiv_2411_08364.Cluster
import Papers.arxiv_2411_08364.ClusterBounds
import Papers.arxiv_2411_08364.Count
import Papers.arxiv_2411_08364.Critical
import Papers.arxiv_2411_08364.CriticalZero
import Papers.arxiv_2411_08364.DirichletEstimates
import Papers.arxiv_2411_08364.GammaRatio
import Papers.arxiv_2411_08364.Strip
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.SpecialFunctions.Gamma.Log

/-!
# Main Proportion Theorems and Specialization to $\tilde{Z}_N(s)$

This module establishes the headline proportion theorems of Roy and You (`arXiv:2411.08364`,
Section 1) by combining Theorems 1.3–1.7 under standard Lean axioms, together with a standing
non-vacuity witness (`riemannZetaSeries`).

## Main declarations

* `Papers.arxiv_2411_08364.GeneralDirichletSeries.aValueCriticalCount_le_aValueCount`:
  monotonicity $N_{a,0}(T, U) \le N_a(T, U)$ in the upper half-plane ($T > 0$).
* `Papers.arxiv_2411_08364.GeneralDirichletSeries.tendsto_aValueStripCount_div_aValueCount`:
  almost all $a$-values lie within $\varepsilon$-distance of the critical line
  ($N_{a,\varepsilon}(T, U) / N_a(T, U) \to 1$ for $N \le T^{o(1)}$ and $U \ge T^b$, $b > 0$).
* `Papers.arxiv_2411_08364.GeneralDirichletSeries.tendsto_critical_zero_proportion`:
  $100\%$ of zeros lie on the critical line ($N_{0,0}(T, U) / N_0(T, U) \to 1$, hence
  $\liminf = 1$, for real $a_n$, $N \le T^{o(1)}$, and $U \ge T^b$, $b > 0$).
* `Papers.arxiv_2411_08364.GeneralDirichletSeries.tendsto_critical_aValue_proportion_zero`:
  $0\%$ of non-zero $a$-values lie on the critical line ($N_{a,0}(T, U) / N_a(T, U) \to 0$ for
  real $a_n$, $a \neq 0$, $N \le T^{o(1)}$, and $U \ge T^b$, $b > 0$).
* `Papers.arxiv_2411_08364.tendsto_riemannZetaSeries_critical_aValue_proportion_zero`,
  `Papers.arxiv_2411_08364.tendsto_zetaTilde_critical_aValue_proportion_zero_fixed`:
  Theorem 1.2 for $\tilde{Z}_N(s)$ ($N \ge 2$), both in the
  growing-$N$ / $U(T) \ge T^b$ regime and for fixed $N \ge 2$ on $(T_0, T)$.
* `Papers.arxiv_2411_08364.generalDirichletSeries_nonvacuity`: non-vacuity witness
  `riemannZetaSeries` with real coefficients.

## Source correspondence

`main.tex` (`arXiv:2411.08364`, Section 1):
* Clustering limit (`main.tex:254-257`):
  `GeneralDirichletSeries.tendsto_aValueStripCount_div_aValueCount`
* $100\%$ critical-line zero proportion (`main.tex:265-269`):
  `GeneralDirichletSeries.tendsto_critical_zero_proportion`
* $0\%$ critical-line $a$-value proportion (`main.tex:282-286`):
  `GeneralDirichletSeries.tendsto_critical_aValue_proportion_zero`
* Theorem 1.2 (`\label{firstmainthm}`, `main.tex:171-173`, `286`):
  `tendsto_riemannZetaSeries_critical_aValue_proportion_zero`,
  `tendsto_zetaTilde_critical_aValue_proportion_zero_fixed`
-/

public section

namespace Papers.arxiv_2411_08364

open Complex Filter Metric Set Topology

private lemma tendsto_zero_inv_log : Tendsto (fun T : ℝ ↦ (Real.log T)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop

namespace GeneralDirichletSeries

/-! ### 1. Monotonicity and Shared Asymptotic Normalization -/

/-- Monotonicity $N_{a,0}(T, U) \le N_a(T, U)$ for all $N \in \mathbb{N}$, $a \in \mathbb{C}$,
$T > 0$, and $U \in \mathbb{R}$. -/
theorem aValueCriticalCount_le_aValueCount (d : GeneralDirichletSeries)
    (N : ℕ) (a : ℂ) {T : ℝ} (hT : 0 < T) (U : ℝ) :
    d.aValueCriticalCount N a T U ≤ d.aValueCount N a T U := by
  have h1 : d.aValueCriticalCount N a T U ≤ d.aValueStripCount N a 1 T U := by
    rw [d.aValueCriticalCount_def, d.aValueStripCount_def]
    rcases le_or_gt U 0 with hU | hU
    · have hemp : {s : ℂ | s.re = d.δ / 2 ∧ T < s.im ∧ s.im < T + U} = ∅ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ h1; linarith
      rw [hemp, TauCeti.zeroCount_empty]
      exact Nat.zero_le _
    · let K : Set ℂ :=
        Complex.Rectangle (((d.δ / 2 - 1 : ℝ) : ℂ) + (T : ℂ) * I)
          (((d.δ / 2 + 1 : ℝ) : ℂ) + ((T + U : ℝ) : ℂ) * I)
      have hK : IsCompact K := isCompact_uIcc.reProdIm isCompact_uIcc
      have hKU : K ⊆ {w : ℂ | 0 < w.im} := by
        intro s hs
        have him := hs.2
        rw [show (((d.δ / 2 - 1 : ℝ) : ℂ) + (T : ℂ) * I).im = T by simp,
          show (((d.δ / 2 + 1 : ℝ) : ℂ) + ((T + U : ℝ) : ℂ) * I).im = T + U by simp,
          uIcc_of_le (by linarith : T ≤ T + U)] at him
        exact lt_of_lt_of_le hT him.1
      have hfinK :
          (K ∩ Function.support (MeromorphicOn.divisor (d.h N a) {w : ℂ | 0 < w.im})).Finite :=
        MeromorphicOn.divisor_finite_inter_support_of_isCompact hK hKU Subset.rfl
      have hfin_strip : ({s : ℂ | |s.re - d.δ / 2| < 1 ∧ T < s.im ∧ s.im < T + U} ∩
          Function.support (fun s ↦
            (MeromorphicOn.divisor (d.h N a) {w : ℂ | 0 < w.im} s).toNat)).Finite := by
        refine hfinK.subset fun s ⟨⟨hre, him1, him2⟩, hsg⟩ ↦ ⟨⟨?_, ?_⟩, fun hd ↦ hsg (by simp [hd])⟩
        · rw [show (((d.δ / 2 - 1 : ℝ) : ℂ) + (T : ℂ) * I).re = d.δ / 2 - 1 by simp,
            show (((d.δ / 2 + 1 : ℝ) : ℂ) + ((T + U : ℝ) : ℂ) * I).re = d.δ / 2 + 1 by simp,
            uIcc_of_le (by linarith)]
          exact ⟨by linarith [(abs_lt.mp hre).1], by linarith [(abs_lt.mp hre).2]⟩
        · rw [show (((d.δ / 2 - 1 : ℝ) : ℂ) + (T : ℂ) * I).im = T by simp,
            show (((d.δ / 2 + 1 : ℝ) : ℂ) + ((T + U : ℝ) : ℂ) * I).im = T + U by simp,
            uIcc_of_le (by linarith)]
          exact ⟨him1.le, him2.le⟩
      exact TauCeti.zeroCount_mono
        (fun s ⟨hre, him1, him2⟩ ↦ ⟨by rw [hre, sub_self, abs_zero]; exact zero_lt_one,
          him1, him2⟩)
        hfin_strip
  exact h1.trans (d.aValueStripCount_le_aValueCount N a 1 hT U)

private lemma eventually_growth_regime {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) {N : ℝ → ℕ} (hN_ge : ∀ᶠ T in atTop, 2 ≤ N T)
    (hN_le : ∀ᶠ T in atTop, (N T : ℝ) ≤ T ^ f T) {U : ℝ → ℝ} (hU_ge : ∀ᶠ T in atTop, T ^ b ≤ U T)
    {γ₁ ν₁ T₁ U₁ : ℝ} (hγ₁ : 0 < γ₁) (hν₁ : 0 < ν₁) (hT₁ : 0 < T₁) (_hU₁ : 0 < U₁) :
    ∀ᶠ T in atTop,
      4 ≤ T ∧ 2 ≤ N T ∧ 0 < U T ∧ U₁ * (N T : ℝ) ^ ν₁ ≤ U T ∧ T₁ * (N T : ℝ) ^ γ₁ ≤ T ∧
        0 ≤ Real.log (N T : ℝ) ∧ Real.log (N T : ℝ) / Real.log T ≤ f T ∧
        0 < Real.log T ∧ Real.log T ≤ Real.log (T + U T) ∧
        U T * Real.log (T + U T) ≤ (T + U T) * Real.log (T + U T) - T * Real.log T ∧
        (N T : ℝ) ^ γ₁ / U T ≤ T ^ (-b / 2) := by
  let e1 : ℝ := 1 / (2 * γ₁)
  let e2 : ℝ := b / (2 * max γ₁ ν₁)
  have he1 : 0 < e1 := by positivity
  have he2 : 0 < e2 := by positivity
  have hf_e1 : ∀ᶠ T in atTop, f T ≤ e1 := by
    obtain ⟨T', hT'⟩ := Metric.tendsto_atTop.mp hf e1 he1
    exact eventually_atTop.mpr ⟨T', fun T hT ↦ by
      have h := hT' T hT; rw [Real.dist_eq, sub_zero] at h; exact (le_abs_self _).trans h.le⟩
  have hf_e2 : ∀ᶠ T in atTop, f T ≤ e2 := by
    obtain ⟨T', hT'⟩ := Metric.tendsto_atTop.mp hf e2 he2
    exact eventually_atTop.mpr ⟨T', fun T hT ↦ by
      have h := hT' T hT; rw [Real.dist_eq, sub_zero] at h; exact (le_abs_self _).trans h.le⟩
  have hTb2 : ∀ᶠ T in atTop, U₁ ≤ T ^ (b / 2) :=
    (tendsto_rpow_atTop (by positivity : 0 < b / 2)).eventually_ge_atTop U₁
  have hT_big : ∀ᶠ T in atTop, max 4 (T₁ ^ 2) ≤ T := eventually_ge_atTop _
  filter_upwards [hN_ge, hN_le, hU_ge, hf_e1, hf_e2, hTb2, hT_big] with
    T hNT2 hNT_le hUT_ge hfe1 hfe2 hU1_bd hT_ge
  have hT4 : 4 ≤ T := (le_max_left _ _).trans hT_ge
  have hT1_sq : T₁ ^ 2 ≤ T := (le_max_right _ _).trans hT_ge
  have hT1_lt : 1 < T := by linarith
  have hT_pos : 0 < T := by linarith
  have hNT_ge2 : (2 : ℝ) ≤ (N T : ℝ) := by exact_mod_cast hNT2
  have hNT_ge1 : (1 : ℝ) ≤ (N T : ℝ) := by linarith
  have hNT_pos : 0 < (N T : ℝ) := by linarith
  have hUT_pos : 0 < U T := lt_of_lt_of_le (Real.rpow_pos_of_pos hT_pos b) hUT_ge
  have hNT_rpow_half : (N T : ℝ) ^ γ₁ ≤ T ^ (1 / 2 : ℝ) := by
    have h1 : (N T : ℝ) ^ γ₁ ≤ (T ^ f T) ^ γ₁ := Real.rpow_le_rpow hNT_pos.le hNT_le hγ₁.le
    rw [← Real.rpow_mul hT_pos.le] at h1
    have hexp : f T * γ₁ ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hfe1 hγ₁.le
      dsimp [e1] at this
      have heq : (1 / (2 * γ₁)) * γ₁ = 1 / 2 := by field_simp [hγ₁.ne']
      linarith
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hT1_lt.le hexp)
  have hT1_N : T₁ * (N T : ℝ) ^ γ₁ ≤ T := by
    have h1 : T₁ * (N T : ℝ) ^ γ₁ ≤ T₁ * T ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hNT_rpow_half hT₁.le
    have hsq : (T₁ * T ^ (1 / 2 : ℝ)) ^ 2 ≤ T ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (T ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hT_pos.le]
      norm_num [Real.rpow_one]
      nlinarith
    have hle_T : T₁ * T ^ (1 / 2 : ℝ) ≤ T := by nlinarith [sq_nonneg T]
    exact h1.trans hle_T
  have hNT_ν_half : (N T : ℝ) ^ ν₁ ≤ T ^ (b / 2) := by
    have h1 : (N T : ℝ) ^ ν₁ ≤ (T ^ f T) ^ ν₁ := Real.rpow_le_rpow hNT_pos.le hNT_le hν₁.le
    rw [← Real.rpow_mul hT_pos.le] at h1
    have hexp : f T * ν₁ ≤ b / 2 := by
      have hmax : ν₁ ≤ max γ₁ ν₁ := le_max_right _ _
      have hmax_pos : 0 < max γ₁ ν₁ := lt_of_lt_of_le hν₁ hmax
      have hf_nn : 0 ≤ f T := by
        have hlogT_pos : 0 < Real.log T := Real.log_pos hT1_lt
        have hlogN : 0 < Real.log (N T : ℝ) := Real.log_pos (by linarith)
        have h2 := Real.log_le_log hNT_pos hNT_le
        rw [Real.log_rpow hT_pos] at h2
        nlinarith [mul_le_mul_of_nonneg_left (le_of_lt hlogT_pos) (by positivity : (0 : ℝ) ≤ 1)]
      calc f T * ν₁ ≤ f T * max γ₁ ν₁ := mul_le_mul_of_nonneg_left hmax hf_nn
        _ ≤ e2 * max γ₁ ν₁ := mul_le_mul_of_nonneg_right hfe2 hmax_pos.le
        _ = b / 2 := by dsimp [e2]; field_simp [hmax_pos.ne']
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hT1_lt.le hexp)
  have hU1_N : U₁ * (N T : ℝ) ^ ν₁ ≤ U T := by
    have h1 : U₁ * (N T : ℝ) ^ ν₁ ≤ T ^ (b / 2) * T ^ (b / 2) :=
      mul_le_mul hU1_bd hNT_ν_half (Real.rpow_nonneg hNT_pos.le _) (Real.rpow_nonneg hT_pos.le _)
    rw [← Real.rpow_add hT_pos, show b / 2 + b / 2 = b by ring] at h1
    exact h1.trans hUT_ge
  have hNT_γ_half : (N T : ℝ) ^ γ₁ ≤ T ^ (b / 2) := by
    have h1 : (N T : ℝ) ^ γ₁ ≤ (T ^ f T) ^ γ₁ := Real.rpow_le_rpow hNT_pos.le hNT_le hγ₁.le
    rw [← Real.rpow_mul hT_pos.le] at h1
    have hexp : f T * γ₁ ≤ b / 2 := by
      have hmax : γ₁ ≤ max γ₁ ν₁ := le_max_left _ _
      have hmax_pos : 0 < max γ₁ ν₁ := lt_of_lt_of_le hγ₁ hmax
      have hf_nn : 0 ≤ f T := by
        have hlogT_pos : 0 < Real.log T := Real.log_pos hT1_lt
        have hlogN : 0 < Real.log (N T : ℝ) := Real.log_pos (by linarith)
        have h2 := Real.log_le_log hNT_pos hNT_le
        rw [Real.log_rpow hT_pos] at h2
        nlinarith
      calc f T * γ₁ ≤ f T * max γ₁ ν₁ := mul_le_mul_of_nonneg_left hmax hf_nn
        _ ≤ e2 * max γ₁ ν₁ := mul_le_mul_of_nonneg_right hfe2 hmax_pos.le
        _ = b / 2 := by dsimp [e2]; field_simp [hmax_pos.ne']
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hT1_lt.le hexp)
  have hNγ_div_U : (N T : ℝ) ^ γ₁ / U T ≤ T ^ (-b / 2) := by
    calc (N T : ℝ) ^ γ₁ / U T ≤ T ^ (b / 2) / T ^ b :=
          div_le_div₀ (Real.rpow_nonneg hT_pos.le _) hNT_γ_half
            (Real.rpow_pos_of_pos hT_pos b) hUT_ge
      _ = T ^ (b / 2 - b) := (Real.rpow_sub hT_pos _ _).symm
      _ = T ^ (-b / 2) := by congr 1; ring
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT1_lt
  have hlog_mono : Real.log T ≤ Real.log (T + U T) := Real.log_le_log hT_pos (by linarith)
  have hlogN_nn : 0 ≤ Real.log (N T : ℝ) := Real.log_nonneg hNT_ge1
  have hlogN_div : Real.log (N T : ℝ) / Real.log T ≤ f T := by
    rw [div_le_iff₀ hlogT_pos]
    calc Real.log (N T : ℝ) ≤ Real.log (T ^ f T) := Real.log_le_log hNT_pos hNT_le
      _ = f T * Real.log T := Real.log_rpow hT_pos (f T)
  have hM_ge : U T * Real.log (T + U T) ≤ (T + U T) * Real.log (T + U T) - T * Real.log T := by
    have hdiff : 0 ≤ T * (Real.log (T + U T) - Real.log T) :=
      mul_nonneg hT_pos.le (sub_nonneg.mpr hlog_mono)
    linarith
  exact ⟨hT4, hNT2, hUT_pos, hU1_N, hT1_N, hlogN_nn, hlogN_div, hlogT_pos, hlog_mono, hM_ge,
    hNγ_div_U⟩

private lemma mul_log_N_div_main_le {U M logN f T : ℝ} (hUT_pos : 0 < U)
    (hlogN_nn : 0 ≤ logN) (hlogN_div : logN / Real.log T ≤ f) (hlogT_pos : 0 < Real.log T)
    (hlog_mono : Real.log T ≤ Real.log (T + U))
    (hM_ge : U * Real.log (T + U) ≤ M) :
    U * logN / M ≤ f := by
  have hlogTU_pos : 0 < Real.log (T + U) := lt_of_lt_of_le hlogT_pos hlog_mono
  calc U * logN / M
      ≤ U * logN / (U * Real.log (T + U)) :=
        div_le_div_of_nonneg_left (mul_nonneg hUT_pos.le hlogN_nn)
          (mul_pos hUT_pos hlogTU_pos) hM_ge
    _ = logN / Real.log (T + U) := by field_simp [hUT_pos.ne', hlogTU_pos.ne']
    _ ≤ logN / Real.log T := div_le_div_of_nonneg_left hlogN_nn hlogT_pos hlog_mono
    _ ≤ f := hlogN_div

private lemma tendsto_ratio_of_div {num den D : ℝ → ℝ} {L : ℝ}
    (hnum : Tendsto (fun T ↦ num T / D T) atTop (𝓝 L))
    (hden : Tendsto (fun T ↦ den T / D T) atTop (𝓝 1))
    (hD_ne : ∀ᶠ T in atTop, D T ≠ 0) :
    Tendsto (fun T ↦ num T / den T) atTop (𝓝 L) := by
  have hdiv : Tendsto (fun T ↦ (num T / D T) / (den T / D T)) atTop (𝓝 L) := by
    simpa only [div_one] using show Tendsto (fun T ↦ (num T / D T) / (den T / D T))
      atTop (𝓝 (L / 1)) from hnum.div hden one_ne_zero
  refine hdiv.congr' ?_
  filter_upwards [hD_ne] with T hne
  rw [div_div_div_cancel_right₀ hne]

private lemma eventually_D_ne_of_regime (d : GeneralDirichletSeries) {f : ℝ → ℝ}
    {N : ℝ → ℕ} {U : ℝ → ℝ} {γ₁ ν₁ T₁ U₁ b : ℝ}
    (hreg : ∀ᶠ T in atTop,
      4 ≤ T ∧ 2 ≤ N T ∧ 0 < U T ∧ U₁ * (N T : ℝ) ^ ν₁ ≤ U T ∧ T₁ * (N T : ℝ) ^ γ₁ ≤ T ∧
        0 ≤ Real.log (N T : ℝ) ∧ Real.log (N T : ℝ) / Real.log T ≤ f T ∧
        0 < Real.log T ∧ Real.log T ≤ Real.log (T + U T) ∧
        U T * Real.log (T + U T) ≤ (T + U T) * Real.log (T + U T) - T * Real.log T ∧
        (N T : ℝ) ^ γ₁ / U T ≤ T ^ (-b / 2)) :
    ∀ᶠ T in atTop,
      (d.A / Real.pi) * ((T + U T) * Real.log (T + U T) - T * Real.log T) ≠ 0 := by
  filter_upwards [hreg] with T ⟨_, _, hUT_pos, _, _, _, _, hlogT_pos, hlog_mono, hM_ge, _⟩
  have hlogTU_pos : 0 < Real.log (T + U T) := lt_of_lt_of_le hlogT_pos hlog_mono
  exact (mul_pos (div_pos d.A_pos Real.pi_pos)
    (lt_of_lt_of_le (mul_pos hUT_pos hlogTU_pos) hM_ge)).ne'

private lemma abs_count_div_sub_one_le {A c_ψ C_a N_γ U T b : ℝ}
    {cnt : ℝ} (hA : 0 < A) (hUT_pos : 0 < U) (hlogT_pos : 0 < Real.log T)
    (hlog_mono : Real.log T ≤ Real.log (T + U))
    (hM_ge : U * Real.log (T + U) ≤ (T + U) * Real.log (T + U) - T * Real.log T)
    (hNγ_nn : 0 ≤ N_γ) (hNγ_U : N_γ / U ≤ T ^ (-b / 2)) (hCa : 0 ≤ C_a)
    (hasymp : |cnt - (A / Real.pi * ((T + U) * Real.log (T + U) - T * Real.log T) +
      c_ψ * U)| ≤ C_a * N_γ * Real.log (T + U)) :
    |cnt / ((A / Real.pi) * ((T + U) * Real.log (T + U) - T * Real.log T)) - 1| ≤
      (Real.pi / A) * (|c_ψ| * (Real.log T)⁻¹ + C_a * T ^ (-b / 2)) := by
  let M : ℝ := (T + U) * Real.log (T + U) - T * Real.log T
  have hasymp' : |cnt - ((A / Real.pi) * M + c_ψ * U)| ≤ C_a * N_γ * Real.log (T + U) := hasymp
  have hlogTU_pos : 0 < Real.log (T + U) := lt_of_lt_of_le hlogT_pos hlog_mono
  have hM_pos : 0 < M := lt_of_lt_of_le (mul_pos hUT_pos hlogTU_pos) hM_ge
  have hD_pos : 0 < (A / Real.pi) * M := mul_pos (div_pos hA Real.pi_pos) hM_pos
  have hsub_le : |cnt - (A / Real.pi) * M| ≤ |c_ψ| * U + C_a * N_γ * Real.log (T + U) := by
    have heq : cnt - (A / Real.pi) * M =
        (cnt - ((A / Real.pi) * M + c_ψ * U)) + c_ψ * U := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hUT_pos, add_comm (|c_ψ| * U)]
    exact add_le_add hasymp' le_rfl
  have h1 : U / M ≤ (Real.log T)⁻¹ := by
    calc U / M ≤ U / (U * Real.log (T + U)) :=
          div_le_div_of_nonneg_left hUT_pos.le (mul_pos hUT_pos hlogTU_pos) hM_ge
      _ = (Real.log (T + U))⁻¹ := by field_simp [hUT_pos.ne', hlogTU_pos.ne']
      _ ≤ (Real.log T)⁻¹ := inv_anti₀ hlogT_pos hlog_mono
  have h2 : N_γ * Real.log (T + U) / M ≤ T ^ (-b / 2) := by
    calc N_γ * Real.log (T + U) / M
        ≤ N_γ * Real.log (T + U) / (U * Real.log (T + U)) :=
          div_le_div_of_nonneg_left (mul_nonneg hNγ_nn hlogTU_pos.le)
            (mul_pos hUT_pos hlogTU_pos) hM_ge
      _ = N_γ / U := by field_simp [hUT_pos.ne', hlogTU_pos.ne']
      _ ≤ T ^ (-b / 2) := hNγ_U
  have heq : (|c_ψ| * U + C_a * N_γ * Real.log (T + U)) / ((A / Real.pi) * M) =
      (Real.pi / A) * (|c_ψ| * (U / M) + C_a * (N_γ * Real.log (T + U) / M)) := by
    field_simp [hA.ne', Real.pi_pos.ne', hM_pos.ne']
  have hpiA_nn : 0 ≤ Real.pi / A := div_nonneg Real.pi_pos.le hA.le
  have hdiv_err : (|c_ψ| * U + C_a * N_γ * Real.log (T + U)) / ((A / Real.pi) * M) ≤
      (Real.pi / A) * (|c_ψ| * (Real.log T)⁻¹ + C_a * T ^ (-b / 2)) := by
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h2 hCa)) hpiA_nn
  rw [div_sub_one hD_pos.ne', abs_div, abs_of_pos hD_pos]
  exact (div_le_div_of_nonneg_right hsub_le hD_pos.le).trans hdiv_err

private lemma tendsto_count_div_main (d : GeneralDirichletSeries) (a : ℂ)
    {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    {N : ℝ → ℕ} (hN_ge : ∀ᶠ T in atTop, 2 ≤ N T)
    (hN_le : ∀ᶠ T in atTop, (N T : ℝ) ≤ T ^ f T)
    {U : ℝ → ℝ} (hU_ge : ∀ᶠ T in atTop, T ^ b ≤ U T) :
    Tendsto (fun T : ℝ ↦
        (d.aValueCount (N T) a T (U T) : ℝ) /
        ((d.A / Real.pi) * ((T + U T) * Real.log (T + U T) - T * Real.log T)))
      atTop (𝓝 1) := by
  obtain ⟨T_a, γ, C_a, hTa, hγ, hCa, hbd⟩ := d.aValueCount_asymptotic a
  let c_ψ : ℝ := (d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi
  let M : ℝ → ℝ := fun T ↦ (T + U T) * Real.log (T + U T) - T * Real.log T
  let err : ℝ → ℝ := fun T ↦ (Real.pi / d.A) * (|c_ψ| * (Real.log T)⁻¹ + C_a * T ^ (-b / 2))
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ |c_ψ| * (Real.log T)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul tendsto_zero_inv_log
    have h2 : Tendsto (fun T : ℝ ↦ C_a * T ^ (-b / 2)) atTop (𝓝 0) := by
      rw [show (fun T : ℝ ↦ C_a * T ^ (-b / 2)) = fun T ↦ C_a * T ^ (-(b / 2)) by
        ext T; rw [neg_div]]
      simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by positivity : 0 < b / 2))
    simpa [err] using tendsto_const_nhds.mul (h1.add h2)
  have hlo_tend : Tendsto (fun T : ℝ ↦ 1 - err T) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub herr_tend
  have hhi_tend : Tendsto (fun T : ℝ ↦ 1 + err T) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add herr_tend
  have hreg := eventually_growth_regime hb hf hN_ge hN_le hU_ge hγ one_pos hTa one_pos
  have habs : ∀ᶠ T in atTop,
      |(d.aValueCount (N T) a T (U T) : ℝ) / ((d.A / Real.pi) * M T) - 1| ≤ err T := by
    filter_upwards [hreg] with T ⟨_, hNT2, hUT_pos, _, hTa_N, _, _, hlogT_pos, hlog_mono,
      hM_ge, hNγ_U⟩
    exact abs_count_div_sub_one_le d.A_pos hUT_pos hlogT_pos hlog_mono hM_ge
      (by positivity) hNγ_U hCa.le (hbd hNT2 hTa_N hUT_pos.le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend
    (habs.mono fun _ h ↦ by linarith [(abs_le.mp h).1])
    (habs.mono fun _ h ↦ by linarith [(abs_le.mp h).2])

/-! ### 2. Headline Proportion Theorems (`GeneralDirichletSeries`) -/

/-- For any fixed $\varepsilon > 0$, almost all $a$-values of $\zeta_N(s)$ lie within
$\varepsilon$-distance of the critical line:
$\lim_{T \to \infty} N_{a,\varepsilon}(T, U) / N_a(T, U) = 1$ whenever $2 \le N(T) \le T^{f(T)}$
with $f(T) \to 0$ and $U(T) \ge T^b$ for some $b > 0$. -/
theorem tendsto_aValueStripCount_div_aValueCount (d : GeneralDirichletSeries) (a : ℂ)
    {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    {N : ℝ → ℕ} (hN_ge : ∀ᶠ T in atTop, 2 ≤ N T)
    (hN_le : ∀ᶠ T in atTop, (N T : ℝ) ≤ T ^ f T)
    {U : ℝ → ℝ} (hU_ge : ∀ᶠ T in atTop, T ^ b ≤ U T) :
    Tendsto (fun T : ℝ ↦
        (d.aValueStripCount (N T) a ε T (U T) : ℝ) /
        (d.aValueCount (N T) a T (U T) : ℝ))
      atTop (𝓝 1) := by
  obtain ⟨T_c, γ, C₁, C₂, hTc, hγ, hC₁, hC₂, hclus⟩ := d.aValue_cluster_bound a
  let M : ℝ → ℝ := fun T ↦ (T + U T) * Real.log (T + U T) - T * Real.log T
  let D : ℝ → ℝ := fun T ↦ (d.A / Real.pi) * M T
  have hD_tend : Tendsto (fun T ↦ (d.aValueCount (N T) a T (U T) : ℝ) / D T) atTop (𝓝 1) := by
    dsimp [D, M]; exact d.tendsto_count_div_main a hb hf hN_ge hN_le hU_ge
  let err : ℝ → ℝ := fun T ↦ (Real.pi / (d.A * ε)) * (C₁ * f T + C₂ * T ^ (-b / 2))
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ C₁ * f T) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hf
    have h2 : Tendsto (fun T : ℝ ↦ C₂ * T ^ (-b / 2)) atTop (𝓝 0) := by
      rw [show (fun T : ℝ ↦ C₂ * T ^ (-b / 2)) = fun T ↦ C₂ * T ^ (-(b / 2)) by
        ext T; rw [neg_div]]
      simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by positivity : 0 < b / 2))
    simpa [err] using tendsto_const_nhds.mul (h1.add h2)
  have hreg := eventually_growth_regime hb hf hN_ge hN_le hU_ge (by positivity : 0 < 2 * γ)
    one_pos hTc one_pos
  have hdiff_tend : Tendsto (fun T : ℝ ↦
      ((d.aValueCount (N T) a T (U T) : ℝ) -
        (d.aValueStripCount (N T) a ε T (U T) : ℝ)) / D T) atTop (𝓝 0) := by
    have hle_0 : ∀ᶠ T in atTop, (0 : ℝ) ≤
        ((d.aValueCount (N T) a T (U T) : ℝ) -
          (d.aValueStripCount (N T) a ε T (U T) : ℝ)) / D T := by
      filter_upwards [hreg] with T ⟨hT4, _, hUT_pos, _, _, _, _, hlogT_pos, hlog_mono, hM_ge, _⟩
      have hlogTU_pos : 0 < Real.log (T + U T) := lt_of_lt_of_le hlogT_pos hlog_mono
      have hD_pos : 0 < D T := mul_pos (div_pos d.A_pos Real.pi_pos)
        (lt_of_lt_of_le (mul_pos hUT_pos hlogTU_pos) hM_ge)
      have hmono : (d.aValueStripCount (N T) a ε T (U T) : ℝ) ≤
          (d.aValueCount (N T) a T (U T) : ℝ) := by
        exact_mod_cast d.aValueStripCount_le_aValueCount (N T) a ε (by linarith) (U T)
      exact div_nonneg (sub_nonneg.mpr hmono) hD_pos.le
    have hle_err : ∀ᶠ T in atTop,
        ((d.aValueCount (N T) a T (U T) : ℝ) -
          (d.aValueStripCount (N T) a ε T (U T) : ℝ)) / D T ≤ err T := by
      filter_upwards [hreg] with T ⟨_, hNT2, hUT_pos, _, hTc_N2, hlogN_nn, hlogN_div, hlogT_pos,
        hlog_mono, hM_ge, hN2γ_U⟩
      have hNγ_le : (N T : ℝ) ^ γ ≤ (N T : ℝ) ^ (2 * γ) := by
        have hNT1 : (1 : ℝ) ≤ (N T : ℝ) := by exact_mod_cast (by omega : 1 ≤ N T)
        exact Real.rpow_le_rpow_of_exponent_le hNT1 (by linarith)
      have hTc_N : T_c * (N T : ℝ) ^ γ ≤ T :=
        (mul_le_mul_of_nonneg_left hNγ_le hTc.le).trans hTc_N2
      have hbd := hclus hNT2 hTc_N hUT_pos.le hε
      have hlogTU_pos : 0 < Real.log (T + U T) := lt_of_lt_of_le hlogT_pos hlog_mono
      have hM_pos : 0 < M T := lt_of_lt_of_le (mul_pos hUT_pos hlogTU_pos) hM_ge
      have hD_pos : 0 < D T := mul_pos (div_pos d.A_pos Real.pi_pos) hM_pos
      have h1 := mul_log_N_div_main_le hUT_pos hlogN_nn hlogN_div hlogT_pos hlog_mono hM_ge
      have h2 : (N T : ℝ) ^ (2 * γ) * Real.log (T + U T) / M T ≤ T ^ (-b / 2) := by
        calc (N T : ℝ) ^ (2 * γ) * Real.log (T + U T) / M T
            ≤ (N T : ℝ) ^ (2 * γ) * Real.log (T + U T) / (U T * Real.log (T + U T)) :=
              div_le_div_of_nonneg_left (by positivity) (mul_pos hUT_pos hlogTU_pos) hM_ge
          _ = (N T : ℝ) ^ (2 * γ) / U T := by field_simp [hUT_pos.ne', hlogTU_pos.ne']
          _ ≤ T ^ (-b / 2) := hN2γ_U
      have hrhs : (C₁ * (U T * Real.log (N T : ℝ)) / ε +
            C₂ * ((N T : ℝ) ^ (2 * γ) * Real.log (T + U T)) / ε) / D T =
          (Real.pi / (d.A * ε)) * (C₁ * (U T * Real.log (N T : ℝ) / M T) +
            C₂ * ((N T : ℝ) ^ (2 * γ) * Real.log (T + U T) / M T)) := by
        dsimp [D]; field_simp [d.A_pos.ne', Real.pi_pos.ne', hε.ne', hM_pos.ne']
      have hpi_nn : 0 ≤ Real.pi / (d.A * ε) := div_nonneg Real.pi_pos.le (mul_pos d.A_pos hε).le
      calc ((d.aValueCount (N T) a T (U T) : ℝ) -
              (d.aValueStripCount (N T) a ε T (U T) : ℝ)) / D T
          ≤ (C₁ * (U T * Real.log (N T : ℝ)) / ε +
              C₂ * ((N T : ℝ) ^ (2 * γ) * Real.log (T + U T)) / ε) / D T :=
            div_le_div_of_nonneg_right hbd hD_pos.le
        _ = (Real.pi / (d.A * ε)) * (C₁ * (U T * Real.log (N T : ℝ) / M T) +
              C₂ * ((N T : ℝ) ^ (2 * γ) * Real.log (T + U T) / M T)) := hrhs
        _ ≤ err T := by
            dsimp [err]
            exact mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left h1 hC₁.le)
                (mul_le_mul_of_nonneg_left h2 hC₂.le)) hpi_nn
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_tend hle_0 hle_err
  have hnum_tend : Tendsto (fun T : ℝ ↦ (d.aValueStripCount (N T) a ε T (U T) : ℝ) / D T)
      atTop (𝓝 1) := by
    have heq : (fun T : ℝ ↦ (d.aValueStripCount (N T) a ε T (U T) : ℝ) / D T) =
        fun T : ℝ ↦ (d.aValueCount (N T) a T (U T) : ℝ) / D T -
          ((d.aValueCount (N T) a T (U T) : ℝ) -
            (d.aValueStripCount (N T) a ε T (U T) : ℝ)) / D T := by
      ext T; ring
    rw [heq]; simpa using hD_tend.sub hdiff_tend
  exact tendsto_ratio_of_div hnum_tend hD_tend (d.eventually_D_ne_of_regime hreg)

/-- For real coefficients $a_n$, $100\%$ of the zeros of $\zeta_N(s)$ lie on the critical line:
$\lim_{T \to \infty} N_{0,0}(T, U) / N_0(T, U) = 1$ (hence $\liminf = 1$) whenever
$2 \le N(T) \le T^{f(T)}$ with $f(T) \to 0$ and $U(T) \ge T^b$ for some $b > 0$. -/
theorem tendsto_critical_zero_proportion (d : GeneralDirichletSeries) (hreal : d.IsRealCoeff)
    {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    {N : ℝ → ℕ} (hN_ge : ∀ᶠ T in atTop, 2 ≤ N T)
    (hN_le : ∀ᶠ T in atTop, (N T : ℝ) ≤ T ^ f T)
    {U : ℝ → ℝ} (hU_ge : ∀ᶠ T in atTop, T ^ b ≤ U T) :
    Tendsto (fun T : ℝ ↦
        (d.aValueCriticalCount (N T) 0 T (U T) : ℝ) /
        (d.aValueCount (N T) 0 T (U T) : ℝ))
      atTop (𝓝 1) := by
  obtain ⟨T₀, U₀, C₀, hT₀, hU₀, hC₀, hcrit⟩ := d.critical_zero_lower_bound hreal
  let M : ℝ → ℝ := fun T ↦ (T + U T) * Real.log (T + U T) - T * Real.log T
  let D : ℝ → ℝ := fun T ↦ (d.A / Real.pi) * M T
  have hD_tend : Tendsto (fun T ↦ (d.aValueCount (N T) 0 T (U T) : ℝ) / D T) atTop (𝓝 1) := by
    dsimp [D, M]; exact d.tendsto_count_div_main 0 hb hf hN_ge hN_le hU_ge
  let err : ℝ → ℝ := fun T ↦ (Real.pi / d.A) * (C₀ * f T)
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    simpa [err] using tendsto_const_nhds.mul (tendsto_const_nhds.mul hf)
  have hlo_tend : Tendsto (fun T : ℝ ↦ 1 - err T) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub herr_tend
  have hreg := eventually_growth_regime hb hf hN_ge hN_le hU_ge one_pos one_pos hT₀ hU₀
  have hnum_tend : Tendsto (fun T : ℝ ↦ (d.aValueCriticalCount (N T) 0 T (U T) : ℝ) / D T)
      atTop (𝓝 1) := by
    have hT_big : ∀ᶠ T in atTop, T₀ ≤ T := eventually_ge_atTop T₀
    have hle_lo : ∀ᶠ T in atTop,
        1 - err T ≤ (d.aValueCriticalCount (N T) 0 T (U T) : ℝ) / D T := by
      filter_upwards [hreg, hT_big] with T ⟨_, hNT2, hUT_pos, hU0_N, _, hlogN_nn, hlogN_div,
        hlogT_pos, hlog_mono, hM_ge, _⟩ hT_T₀
      have hN1 : (1 : ℝ) ≤ (N T : ℝ) := by exact_mod_cast (by omega : 1 ≤ N T)
      rw [Real.rpow_one] at hU0_N
      have hU0_le : U₀ ≤ U T := (le_mul_of_one_le_right hU₀.le hN1).trans hU0_N
      have hbd := hcrit hNT2 hT_T₀ hU0_le
      have hlogTU_pos : 0 < Real.log (T + U T) := lt_of_lt_of_le hlogT_pos hlog_mono
      have hM_pos : 0 < M T := lt_of_lt_of_le (mul_pos hUT_pos hlogTU_pos) hM_ge
      have hD_pos : 0 < D T := mul_pos (div_pos d.A_pos Real.pi_pos) hM_pos
      have h1 := mul_log_N_div_main_le hUT_pos hlogN_nn hlogN_div hlogT_pos hlog_mono hM_ge
      have h2 : (D T - C₀ * (U T * Real.log (N T : ℝ))) / D T =
          1 - (Real.pi / d.A) * (C₀ * (U T * Real.log (N T : ℝ) / M T)) := by
        dsimp [D]; field_simp [d.A_pos.ne', Real.pi_pos.ne', hM_pos.ne']
      have hpi_nn : 0 ≤ Real.pi / d.A := div_nonneg Real.pi_pos.le d.A_pos.le
      calc 1 - err T
          ≤ 1 - (Real.pi / d.A) * (C₀ * (U T * Real.log (N T : ℝ) / M T)) := by
            dsimp [err]
            exact sub_le_sub_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hC₀.le) hpi_nn) 1
        _ = (D T - C₀ * (U T * Real.log (N T : ℝ))) / D T := h2.symm
        _ ≤ (d.aValueCriticalCount (N T) 0 T (U T) : ℝ) / D T :=
            div_le_div_of_nonneg_right hbd hD_pos.le
    have hle_hi : ∀ᶠ T in atTop,
        (d.aValueCriticalCount (N T) 0 T (U T) : ℝ) / D T ≤
          (d.aValueCount (N T) 0 T (U T) : ℝ) / D T := by
      filter_upwards [hreg] with T ⟨hT4, _, hUT_pos, _, _, _, _, hlogT_pos, hlog_mono, hM_ge, _⟩
      have hlogTU_pos : 0 < Real.log (T + U T) := lt_of_lt_of_le hlogT_pos hlog_mono
      have hD_pos : 0 < D T := mul_pos (div_pos d.A_pos Real.pi_pos)
        (lt_of_lt_of_le (mul_pos hUT_pos hlogTU_pos) hM_ge)
      have hmono : (d.aValueCriticalCount (N T) 0 T (U T) : ℝ) ≤
          (d.aValueCount (N T) 0 T (U T) : ℝ) := by
        exact_mod_cast d.aValueCriticalCount_le_aValueCount (N T) 0 (by linarith) (U T)
      exact div_le_div_of_nonneg_right hmono hD_pos.le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hD_tend hle_lo hle_hi
  exact tendsto_ratio_of_div hnum_tend hD_tend (d.eventually_D_ne_of_regime hreg)

/-- For real coefficients $a_n$ and any non-zero $a \in \mathbb{C}$, $0\%$ of the $a$-values of
$\zeta_N(s)$ lie on the critical line: $\lim_{T \to \infty} N_{a,0}(T, U) / N_a(T, U) = 0$
whenever $2 \le N(T) \le T^{f(T)}$ with $f(T) \to 0$ and $U(T) \ge T^b$ for some $b > 0$. -/
theorem tendsto_critical_aValue_proportion_zero (d : GeneralDirichletSeries)
    (hreal : d.IsRealCoeff) {a : ℂ} (ha : a ≠ 0) {b : ℝ} (hb : 0 < b)
    {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    {N : ℝ → ℕ} (hN_ge : ∀ᶠ T in atTop, 2 ≤ N T)
    (hN_le : ∀ᶠ T in atTop, (N T : ℝ) ≤ T ^ f T)
    {U : ℝ → ℝ} (hU_ge : ∀ᶠ T in atTop, T ^ b ≤ U T) :
    Tendsto (fun T : ℝ ↦
        (d.aValueCriticalCount (N T) a T (U T) : ℝ) /
        (d.aValueCount (N T) a T (U T) : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨T₀, U₀, ν, C_c, hT₀, hU₀, hν, hCc, _, hcrit⟩ := d.critical_aValue_upper_bound hreal
  let M : ℝ → ℝ := fun T ↦ (T + U T) * Real.log (T + U T) - T * Real.log T
  let D : ℝ → ℝ := fun T ↦ (d.A / Real.pi) * M T
  have hD_tend : Tendsto (fun T ↦ (d.aValueCount (N T) a T (U T) : ℝ) / D T) atTop (𝓝 1) := by
    dsimp [D, M]; exact d.tendsto_count_div_main a hb hf hN_ge hN_le hU_ge
  let err : ℝ → ℝ := fun T ↦ (Real.pi / d.A) * (C_c * f T)
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    simpa [err] using tendsto_const_nhds.mul (tendsto_const_nhds.mul hf)
  have hreg := eventually_growth_regime hb hf hN_ge hN_le hU_ge one_pos hν hT₀ hU₀
  have hnum_tend : Tendsto (fun T : ℝ ↦ (d.aValueCriticalCount (N T) a T (U T) : ℝ) / D T)
      atTop (𝓝 0) := by
    have hT_big : ∀ᶠ T in atTop, T₀ ≤ T := eventually_ge_atTop T₀
    have hle_0 : ∀ᶠ T in atTop,
        (0 : ℝ) ≤ (d.aValueCriticalCount (N T) a T (U T) : ℝ) / D T := by
      filter_upwards [hreg] with T ⟨_, _, hUT_pos, _, _, _, _, hlogT_pos, hlog_mono, hM_ge, _⟩
      have hlogTU_pos : 0 < Real.log (T + U T) := lt_of_lt_of_le hlogT_pos hlog_mono
      have hD_pos : 0 < D T := mul_pos (div_pos d.A_pos Real.pi_pos)
        (lt_of_lt_of_le (mul_pos hUT_pos hlogTU_pos) hM_ge)
      exact div_nonneg (Nat.cast_nonneg _) hD_pos.le
    have hle_err : ∀ᶠ T in atTop,
        (d.aValueCriticalCount (N T) a T (U T) : ℝ) / D T ≤ err T := by
      filter_upwards [hreg, hT_big] with T ⟨_, hNT2, hUT_pos, hU0_N, _, hlogN_nn, hlogN_div,
        hlogT_pos, hlog_mono, hM_ge, _⟩ hT_T₀
      have hbd := hcrit hNT2 ha hT_T₀ hU0_N
      have hlogTU_pos : 0 < Real.log (T + U T) := lt_of_lt_of_le hlogT_pos hlog_mono
      have hM_pos : 0 < M T := lt_of_lt_of_le (mul_pos hUT_pos hlogTU_pos) hM_ge
      have hD_pos : 0 < D T := mul_pos (div_pos d.A_pos Real.pi_pos) hM_pos
      have h1 := mul_log_N_div_main_le hUT_pos hlogN_nn hlogN_div hlogT_pos hlog_mono hM_ge
      have hpi_nn : 0 ≤ Real.pi / d.A := div_nonneg Real.pi_pos.le d.A_pos.le
      calc (d.aValueCriticalCount (N T) a T (U T) : ℝ) / D T
          ≤ C_c * (U T * Real.log (N T : ℝ)) / D T := div_le_div_of_nonneg_right hbd hD_pos.le
        _ = (Real.pi / d.A) * (C_c * (U T * Real.log (N T : ℝ) / M T)) := by
            dsimp [D]; field_simp [d.A_pos.ne', Real.pi_pos.ne', hM_pos.ne']
        _ ≤ err T := by
            dsimp [err]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCc.le) hpi_nn
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_tend hle_0 hle_err
  exact tendsto_ratio_of_div hnum_tend hD_tend (d.eventually_D_ne_of_regime hreg)

end GeneralDirichletSeries

/-! ### 3. Theorem 1.2 on $\tilde{Z}_N(s)$ and Non-Vacuity -/

/-- **Theorem 1.2**: For any $a \neq 0$, $0\%$ of the $a$-values of
$\tilde{Z}_N(s)$ lie on the critical line $\mathrm{Re}(s) = 1/2$ (in the general regime
$2 \le N(T) \le T^{f(T)}$ with $f(T) \to 0$ and $U(T) \ge T^b$, $b > 0$). -/
theorem tendsto_riemannZetaSeries_critical_aValue_proportion_zero
    {a : ℂ} (ha : a ≠ 0) {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    {N : ℝ → ℕ} (hN_ge : ∀ᶠ T in atTop, 2 ≤ N T)
    (hN_le : ∀ᶠ T in atTop, (N T : ℝ) ≤ T ^ f T)
    {U : ℝ → ℝ} (hU_ge : ∀ᶠ T in atTop, T ^ b ≤ U T) :
    Tendsto (fun T : ℝ ↦
        (TauCeti.zeroCount (fun s ↦ zetaTilde (N T) s - a) {s : ℂ | 0 < s.im}
          {s : ℂ | s.re = 1 / 2 ∧ T < s.im ∧ s.im < T + U T} : ℝ) /
        (TauCeti.zeroCount (fun s ↦ zetaTilde (N T) s - a) {s : ℂ | 0 < s.im}
          {s : ℂ | T < s.im ∧ s.im < T + U T} : ℝ))
      atTop (𝓝 0) := by
  have hfun : ∀ n : ℕ, (fun s ↦ zetaTilde n s - a) = riemannZetaSeries.h n a := fun n ↦ by
    ext s; rw [GeneralDirichletSeries.h_def, riemannZetaSeries_zetaApprox_eq]
  have h := riemannZetaSeries.tendsto_critical_aValue_proportion_zero
    riemannZetaSeries_isRealCoeff ha hb hf hN_ge hN_le hU_ge
  simpa only [GeneralDirichletSeries.aValueCriticalCount_def,
    GeneralDirichletSeries.aValueCount_def, riemannZetaSeries_δ, hfun] using h

private lemma sinh_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < Real.sinh y := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -y < y)]

private lemma sinh_ne_zero_of_ne_zero {y : ℝ} (hy : y ≠ 0) : Real.sinh y ≠ 0 := by
  rw [Real.sinh_eq]
  rcases lt_or_gt_of_ne hy with h | h
  · linarith [Real.exp_lt_exp.mpr (by linarith : y < -y)]
  · linarith [Real.exp_lt_exp.mpr (by linarith : -y < y)]

private lemma sinh_le_sinh_of_le {a b : ℝ} (hab : a ≤ b) : Real.sinh a ≤ Real.sinh b := by
  rw [Real.sinh_eq, Real.sinh_eq]
  linarith [Real.exp_le_exp.mpr hab, Real.exp_le_exp.mpr (neg_le_neg hab)]

private lemma abs_sinh_le_norm_sin (x y : ℝ) :
    |Real.sinh y| ≤ ‖Complex.sin ((x : ℂ) + (y : ℂ) * I)‖ := by
  have hsin : Complex.sin ((x : ℂ) + (y : ℂ) * I) =
      ((Real.sin x * Real.cosh y : ℝ) : ℂ) + ((Real.cos x * Real.sinh y : ℝ) : ℂ) * I := by
    rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sinh]; push_cast; ring
  have hre : (Complex.sin ((x : ℂ) + (y : ℂ) * I)).re = Real.sin x * Real.cosh y := by
    rw [hsin]; simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have him : (Complex.sin ((x : ℂ) + (y : ℂ) * I)).im = Real.cos x * Real.sinh y := by
    rw [hsin]; simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hcosh_ge : Real.sinh y ^ 2 ≤ Real.cosh y ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq y]
  have hlo : Real.sinh y ^ 2 ≤ ‖Complex.sin ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have : Real.sinh y ^ 2 = (Real.sin x ^ 2 + Real.cos x ^ 2) * Real.sinh y ^ 2 := by
      rw [Real.sin_sq_add_cos_sq, one_mul]
    nlinarith [sq_nonneg (Real.sin x)]
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hlo

private lemma abs_log_norm_Gamma_sub_stirling_le_two {z : ℂ} (hzre : 1 ≤ z.re) :
    |Real.log ‖Complex.Gamma z‖ -
      ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2)| ≤
      2 := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hzre; linarith
  have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have hnorm1 : 1 ≤ ‖z‖ :=
    hzre.trans (le_trans (le_abs_self z.re) (Complex.abs_re_le_norm z))
  have harg_le : |z.arg| ≤ Real.pi - Real.pi / 2 := by
    linarith [Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith : 0 ≤ z.re)]
  have hst := Complex.norm_logGamma_sub_stirlingApprox_le 0
    (by positivity : (0 : ℝ) < Real.pi / 2) (by linarith [Real.pi_pos]) harg_le hz0
  have hconst : Complex.stirlingSectorConst 0 (Real.pi / 2) = 2 := by
    rw [Complex.stirlingSectorConst_zero, Real.cos_pi_div_two]; norm_num
  rw [hconst, show max (0 : ℕ) 1 = 1 by rfl, pow_one] at hst
  have hre_sub : |(TauCeti.logGamma z - Complex.stirlingApprox 0 z).re| ≤ 2 :=
    (Complex.abs_re_le_norm _).trans (hst.trans (div_le_self zero_le_two hnorm1))
  have hre_st : (Complex.stirlingApprox 0 z).re =
      (z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2 := by
    rw [Complex.stirlingApprox_zero]
    simp only [add_re, sub_re, mul_re, ofReal_re, Complex.log_re, Complex.log_im,
      div_ofNat_re, one_re]
    norm_num
  simpa only [sub_re, TauCeti.logGamma_re hslit, hre_st] using hre_sub

private lemma gamma_half_div_reflection {s : ℂ} (hs : s.im ≠ 0) :
    Complex.Gamma (s / 2) / Complex.Gamma ((1 - s) / 2) =
      Complex.Gamma (s / 2) * Complex.Gamma ((s + 1) / 2) *
        (Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) / (Real.pi : ℂ)) := by
  have h1s : 1 - (s + 1) / 2 = (1 - s) / 2 := by ring
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) ≠ 0 := by
    have him_ne : ((s + 1) / 2).im ≠ 0 := by simp [hs]
    have hsplit : (Real.pi : ℂ) * ((s + 1) / 2) =
        ((Real.pi * ((s + 1) / 2).re : ℝ) : ℂ) +
          ((Real.pi * ((s + 1) / 2).im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    have hsinh_pos : 0 < |Real.sinh (Real.pi * ((s + 1) / 2).im)| :=
      abs_pos.mpr (sinh_ne_zero_of_ne_zero (mul_ne_zero Real.pi_pos.ne' him_ne))
    have hbd := abs_sinh_le_norm_sin (Real.pi * ((s + 1) / 2).re) (Real.pi * ((s + 1) / 2).im)
    rw [← hsplit] at hbd
    exact norm_pos_iff.mp (lt_of_lt_of_le hsinh_pos hbd)
  have hrefl := Complex.Gamma_mul_Gamma_one_sub ((s + 1) / 2)
  rw [h1s] at hrefl
  have hmul : Complex.Gamma ((1 - s) / 2) * (Complex.Gamma ((s + 1) / 2) *
      (Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) / (Real.pi : ℂ))) = 1 := by
    calc Complex.Gamma ((1 - s) / 2) * (Complex.Gamma ((s + 1) / 2) *
          (Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) / (Real.pi : ℂ)))
        = (Complex.Gamma ((s + 1) / 2) * Complex.Gamma ((1 - s) / 2)) *
            (Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) / (Real.pi : ℂ)) := by ring
      _ = ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2))) *
            (Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) / (Real.pi : ℂ)) := by rw [hrefl]
      _ = 1 := by
          rw [div_mul_div_comm, mul_comm (Real.pi : ℂ), div_self (mul_ne_zero hsin_ne hpi_ne)]
  rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right hmul, mul_assoc]

private lemma riemannChi_norm_le_exp_neg_on_band {T₀ T₁ : ℝ} (hT₀ : 0 < T₀) (_hT₁ : T₀ ≤ T₁)
    (M : ℝ) :
    ∃ σ₁ : ℝ, 2 ≤ σ₁ ∧ ∀ s : ℂ, σ₁ ≤ s.re → T₀ ≤ |s.im| → |s.im| ≤ T₁ →
      ‖riemannChi s‖ ≤ Real.exp (-M * s.re) := by
  have hsinh_pos : 0 < Real.sinh (Real.pi * T₀ / 2) :=
    sinh_pos_of_pos (by positivity [Real.pi_pos])
  let C_band : ℝ :=
    T₁ * Real.pi / 2 + 11 / 2 - Real.log (2 * Real.pi) -
      Real.log (Real.sinh (Real.pi * T₀ / 2) / Real.pi)
  let A_t : ℝ := Real.log Real.pi + 2 * |M| + 2
  let σ₁ : ℝ := max 2 (max (2 * Real.exp A_t) C_band)
  refine ⟨σ₁, le_max_left _ _, fun s hsre hsim_lo hsim_hi ↦ ?_⟩
  let w : ℂ := ((s.re : ℝ) : ℂ) + ((|s.im| : ℝ) : ℂ) * I
  have hchi_norm : ‖riemannChi s‖ = ‖riemannChi w‖ := by
    rw [← riemannZetaSeries_G_eq s, ← riemannZetaSeries_G_eq w]
    rcases le_total 0 s.im with him | him
    · have hw : w = s := Complex.ext (by simp [w]) (by simp [w, abs_of_nonneg him])
      rw [hw]
    · have hw : w = starRingEnd ℂ s := Complex.ext (by simp [w]) (by simp [w, abs_of_nonpos him])
      rw [hw, riemannZetaSeries.G_conj, Complex.norm_conj]
  rw [hchi_norm]
  have hw_re : w.re = s.re := by simp [w]
  have hw_im : w.im = |s.im| := by simp [w]
  have hσ2 : 2 ≤ s.re := (le_max_left _ _).trans hsre
  have hσ_exp : 2 * Real.exp A_t ≤ s.re :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hsre
  have hσ_C : C_band ≤ s.re :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hsre
  have hw_im_pos : 0 < w.im := lt_of_lt_of_le hT₀ (by rw [hw_im]; exact hsim_lo)
  let z₁ : ℂ := w / 2
  let z₂ : ℂ := (w + 1) / 2
  have hz₁_re : 1 ≤ z₁.re := by simp [z₁, hw_re]; linarith only [hσ2]
  have hz₂_re : 1 ≤ z₂.re := by simp [z₂, hw_re]; linarith only [hσ2]
  have hchi_ne : riemannChi w ≠ 0 := by
    rw [← riemannZetaSeries_G_eq]; exact riemannZetaSeries.G_ne_zero_of_im_ne_zero hw_im_pos.ne'
  have hinv_eq : (riemannChi w)⁻¹ =
      (Real.pi : ℂ) ^ (-(w - 1 / 2)) *
        (Complex.Gamma (w / 2) / Complex.Gamma ((1 - w) / 2)) := by
    rw [riemannChi_def, mul_inv, inv_div, ← Complex.cpow_neg, mul_comm]
  have hchi_inv : ‖(riemannChi w)⁻¹‖ =
      Real.pi ^ (1 / 2 - s.re) *
        (‖Complex.Gamma z₁‖ * ‖Complex.Gamma z₂‖ *
          (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi)) := by
    rw [hinv_eq, gamma_half_div_reflection hw_im_pos.ne', norm_mul, norm_mul, norm_mul, norm_div,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    congr 1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]; congr 1; simp [w, hw_re]
  have hsin_ge : Real.sinh (Real.pi * T₀ / 2) / Real.pi ≤
      ‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi := by
    have h1 := abs_sinh_le_norm_sin (Real.pi * z₂.re) (Real.pi * z₂.im)
    have hsplit : (Real.pi : ℂ) * z₂ =
        ((Real.pi * z₂.re : ℝ) : ℂ) + ((Real.pi * z₂.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [← hsplit] at h1
    have hz₂_im : z₂.im = |s.im| / 2 := by simp [z₂, hw_im]
    have hsinh_mono : Real.sinh (Real.pi * T₀ / 2) ≤ Real.sinh (Real.pi * z₂.im) :=
      sinh_le_sinh_of_le (by
        rw [hz₂_im, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsim_lo Real.pi_pos.le) zero_le_two)
    exact div_le_div_of_nonneg_right (hsinh_mono.trans ((le_abs_self _).trans h1)) Real.pi_pos.le
  have hsin_pos : 0 < ‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi :=
    lt_of_lt_of_le (div_pos hsinh_pos Real.pi_pos) hsin_ge
  have hGamma1_pos : 0 < ‖Complex.Gamma z₁‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith only [hz₁_re]))
  have hGamma2_pos : 0 < ‖Complex.Gamma z₂‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith only [hz₂_re]))
  have hlog_inv : Real.log ‖(riemannChi w)⁻¹‖ =
      (1 / 2 - s.re) * Real.log Real.pi + Real.log ‖Complex.Gamma z₁‖ +
        Real.log ‖Complex.Gamma z₂‖ +
        Real.log (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi) := by
    rw [hchi_inv, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hsin_pos.ne', Real.log_mul hGamma1_pos.ne' hGamma2_pos.ne',
      Real.log_rpow Real.pi_pos]; ring
  have hst1 := (abs_le.mp (abs_log_norm_Gamma_sub_stirling_le_two hz₁_re)).1
  have hst2 := (abs_le.mp (abs_log_norm_Gamma_sub_stirling_le_two hz₂_re)).1
  have him_arg1 : z₁.im * z₁.arg ≤ (T₁ / 2) * (Real.pi / 2) := by
    rw [show z₁.im = |s.im| / 2 by simp [z₁, hw_im]]
    exact (mul_le_mul_of_nonneg_left ((abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr
      (by linarith only [hz₁_re]))).2) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsim_hi zero_le_two)
        (div_nonneg Real.pi_pos.le zero_le_two))
  have him_arg2 : z₂.im * z₂.arg ≤ (T₁ / 2) * (Real.pi / 2) := by
    rw [show z₂.im = |s.im| / 2 by simp [z₂, hw_im]]
    exact (mul_le_mul_of_nonneg_left ((abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr
      (by linarith only [hz₂_re]))).2) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsim_hi zero_le_two)
        (div_nonneg Real.pi_pos.le zero_le_two))
  have hz1_re_eq : z₁.re = s.re / 2 := by simp [z₁, hw_re]
  have hz2_re_eq : z₂.re = (s.re + 1) / 2 := by simp [z₂, hw_re]
  have hnorm1_ge : s.re / 2 ≤ ‖z₁‖ := by
    rw [← hz1_re_eq]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hnorm2_ge : s.re / 2 ≤ ‖z₂‖ := by
    have h1 : (s.re + 1) / 2 ≤ ‖z₂‖ := by
      rw [← hz2_re_eq]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    linarith only [h1]
  have hlog_σ2 : A_t ≤ Real.log (s.re / 2) := by
    calc A_t = Real.log (Real.exp A_t) := (Real.log_exp _).symm
      _ ≤ Real.log (s.re / 2) := Real.log_le_log (Real.exp_pos _) (by linarith only [hσ_exp])
  have hlog1_mul : (s.re / 2 - 1 / 2) * A_t ≤ (z₁.re - 1 / 2) * Real.log ‖z₁‖ := by
    rw [hz1_re_eq]
    exact mul_le_mul_of_nonneg_left
      (hlog_σ2.trans (Real.log_le_log (by linarith only [hσ2]) hnorm1_ge))
      (by linarith only [hσ2])
  have hlog2_mul : (s.re / 2) * A_t ≤ (z₂.re - 1 / 2) * Real.log ‖z₂‖ := by
    rw [show z₂.re - 1 / 2 = s.re / 2 by rw [hz2_re_eq]; ring]
    exact mul_le_mul_of_nonneg_left
      (hlog_σ2.trans (Real.log_le_log (by linarith only [hσ2]) hnorm2_ge))
      (by linarith only [hσ2])
  have hlog_sin : Real.log (Real.sinh (Real.pi * T₀ / 2) / Real.pi) ≤
      Real.log (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi) :=
    Real.log_le_log (div_pos hsinh_pos Real.pi_pos) hsin_ge
  have hgam1 : (s.re / 2 - 1 / 2) * A_t - (T₁ / 2) * (Real.pi / 2) - z₁.re +
      Real.log (2 * Real.pi) / 2 - 2 ≤ Real.log ‖Complex.Gamma z₁‖ := by
    linarith only [hst1, him_arg1, hlog1_mul]
  have hgam2 : (s.re / 2) * A_t - (T₁ / 2) * (Real.pi / 2) - z₂.re +
      Real.log (2 * Real.pi) / 2 - 2 ≤ Real.log ‖Complex.Gamma z₂‖ := by
    linarith only [hst2, him_arg2, hlog2_mul]
  have hlin_comb : (1 / 2 - s.re) * Real.log Real.pi + (s.re / 2 - 1 / 2) * A_t +
      (s.re / 2) * A_t - z₁.re - z₂.re - (T₁ / 2) * (Real.pi / 2) -
      (T₁ / 2) * (Real.pi / 2) + Real.log (2 * Real.pi) / 2 + Real.log (2 * Real.pi) / 2 - 4 +
      Real.log (Real.sinh (Real.pi * T₀ / 2) / Real.pi) =
      2 * |M| * s.re - |M| + (s.re - C_band) := by
    rw [hz1_re_eq, hz2_re_eq]; dsimp [A_t, C_band]; ring
  have hM_bound : M * s.re ≤ |M| * s.re :=
    mul_le_mul_of_nonneg_right (le_abs_self M) (by linarith only [hσ2])
  have hM_twice : |M| * s.re ≤ 2 * |M| * s.re - |M| := by
    have h1 : |M| ≤ |M| * s.re := le_mul_of_one_le_right (abs_nonneg M) (by linarith only [hσ2])
    linarith only [h1]
  have hlog_ge : M * s.re ≤ Real.log ‖(riemannChi w)⁻¹‖ := by
    have hlhs : (1 / 2 - s.re) * Real.log Real.pi + (s.re / 2 - 1 / 2) * A_t +
        (s.re / 2) * A_t - z₁.re - z₂.re - (T₁ / 2) * (Real.pi / 2) -
        (T₁ / 2) * (Real.pi / 2) + Real.log (2 * Real.pi) / 2 + Real.log (2 * Real.pi) / 2 - 4 +
        Real.log (Real.sinh (Real.pi * T₀ / 2) / Real.pi) =
        (1 / 2 - s.re) * Real.log Real.pi +
          ((s.re / 2 - 1 / 2) * A_t - (T₁ / 2) * (Real.pi / 2) - z₁.re +
            Real.log (2 * Real.pi) / 2 - 2) +
          ((s.re / 2) * A_t - (T₁ / 2) * (Real.pi / 2) - z₂.re +
            Real.log (2 * Real.pi) / 2 - 2) +
          Real.log (Real.sinh (Real.pi * T₀ / 2) / Real.pi) := by ring
    have hsum : (1 / 2 - s.re) * Real.log Real.pi + (s.re / 2 - 1 / 2) * A_t +
        (s.re / 2) * A_t - z₁.re - z₂.re - (T₁ / 2) * (Real.pi / 2) -
        (T₁ / 2) * (Real.pi / 2) + Real.log (2 * Real.pi) / 2 + Real.log (2 * Real.pi) / 2 - 4 +
        Real.log (Real.sinh (Real.pi * T₀ / 2) / Real.pi) ≤ Real.log ‖(riemannChi w)⁻¹‖ := by
      rw [hlhs, hlog_inv]
      exact add_le_add (add_le_add (add_le_add le_rfl hgam1) hgam2) hlog_sin
    rw [hlin_comb] at hsum
    have h1 : M * s.re ≤ 2 * |M| * s.re - |M| + (s.re - C_band) :=
      (hM_bound.trans hM_twice).trans (le_add_of_nonneg_right (sub_nonneg.mpr hσ_C))
    exact h1.trans hsum
  have hinv_pos : 0 < ‖(riemannChi w)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hchi_ne)
  have hinv_ge : Real.exp (M * s.re) ≤ ‖(riemannChi w)⁻¹‖ := by
    calc Real.exp (M * s.re) ≤ Real.exp (Real.log ‖(riemannChi w)⁻¹‖) :=
          Real.exp_le_exp.mpr hlog_ge
      _ = ‖(riemannChi w)⁻¹‖ := Real.exp_log hinv_pos
  rw [norm_inv] at hinv_ge
  calc ‖riemannChi w‖ = (‖riemannChi w‖⁻¹)⁻¹ := (inv_inv _).symm
    _ ≤ (Real.exp (M * s.re))⁻¹ := inv_anti₀ (Real.exp_pos _) hinv_ge
    _ = Real.exp (-M * s.re) := by rw [← Real.exp_neg]; congr 1; ring

private lemma exists_right_zero_free_band (d : GeneralDirichletSeries)
    (hG : d.G = riemannChi) {N : ℕ} (hN : 2 ≤ N) (a : ℂ)
    {T₀ T₁ : ℝ} (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ T₁) :
    ∃ σ_R : ℝ, 1 ≤ σ_R ∧ ∀ s : ℂ, σ_R ≤ s.re → T₀ ≤ |s.im| → |s.im| ≤ T₁ →
      d.h N a s ≠ 0 := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨C_F, μ, ν, hC_F, _, _, hF⟩ := d.exists_norm_F_rpow_bound
  by_cases ha : a = d.a 1
  · set δ₂ : ℝ := ‖d.a 2‖
    have hδ₂ : 0 < δ₂ := norm_pos_iff.mpr d.a_two_ne_zero
    obtain ⟨σ_F, C₂, hC₂, hF₂⟩ := d.exists_norm_F_sub_a_one_mul_lam_two_sub_a_two_le
    have hlam2_pos : 0 < d.lam 2 := d.lam_pos (by norm_num)
    have hratio : 1 < d.lam 3 / d.lam 2 := (one_lt_div hlam2_pos).mpr d.lam_two_lt_lam_three
    let M : ℝ := μ * Real.log (N : ℝ) + Real.log (d.lam 2) + 1
    obtain ⟨σ_G, hσ_G, hchi⟩ := riemannChi_norm_le_exp_neg_on_band hT₀ hT₁ M
    let B : ℝ := C_F * (N : ℝ) ^ ν
    have hB : 0 < B := by positivity
    let σ_R : ℝ := max (max 1 σ_G)
      (max σ_F (max ((Real.log (C₂ / (δ₂ / 4)) + 1) / Real.log (d.lam 3 / d.lam 2))
        (|Real.log (δ₂ / (4 * B))| + 1)))
    refine ⟨σ_R, le_trans (le_max_left 1 σ_G) (le_max_left _ _),
      fun s hsre hsim_lo hsim_hi hz ↦ ?_⟩
    have hs_ge1 : 1 ≤ s.re := (le_trans (le_max_left 1 σ_G) (le_max_left _ _)).trans hsre
    have hs_σG : σ_G ≤ s.re := (le_trans (le_max_right 1 σ_G) (le_max_left _ _)).trans hsre
    have hs_σF : σ_F ≤ s.re := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hsre
    have hs_F2 : (Real.log (C₂ / (δ₂ / 4)) + 1) / Real.log (d.lam 3 / d.lam 2) ≤ s.re :=
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hsre
    have hs_G2 : |Real.log (δ₂ / (4 * B))| + 1 ≤ s.re :=
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hsre
    have hterm1 : ‖(d.F N s - d.a 1) * (d.lam 2 : ℂ) ^ s - d.a 2‖ < δ₂ / 4 := by
      have h1 := hF₂ N hN s hs_σF
      have hlogr : 0 < Real.log (d.lam 3 / d.lam 2) := Real.log_pos hratio
      have h2 : Real.log (C₂ / (δ₂ / 4)) + 1 ≤ s.re * Real.log (d.lam 3 / d.lam 2) :=
        (div_le_iff₀ hlogr).mp hs_F2
      have h3 : Real.log (d.lam 3 / d.lam 2) * (-s.re) < Real.log ((δ₂ / 4) / C₂) := by
        rw [show Real.log ((δ₂ / 4) / C₂) = -Real.log (C₂ / (δ₂ / 4)) by
          rw [← Real.log_inv, inv_div]]; linarith
      have h4 : (d.lam 3 / d.lam 2) ^ (-s.re) < (δ₂ / 4) / C₂ := by
        rw [Real.rpow_def_of_pos (zero_lt_one.trans hratio),
          ← Real.exp_log (div_pos (by positivity) hC₂)]
        exact Real.exp_lt_exp.mpr h3
      exact h1.trans_lt (by
        calc C₂ * (d.lam 3 / d.lam 2) ^ (-s.re) < C₂ * ((δ₂ / 4) / C₂) :=
              mul_lt_mul_of_pos_left h4 hC₂
          _ = δ₂ / 4 := mul_div_cancel₀ _ hC₂.ne')
    have hterm2 : ‖d.G s * d.F N ((d.δ : ℂ) - s) * (d.lam 2 : ℂ) ^ s‖ < δ₂ / 4 := by
      have hG_bd : ‖d.G s‖ ≤ Real.exp (-M * s.re) := by
        rw [hG]; exact hchi s hs_σG hsim_lo hsim_hi
      have hF_bd := (hF N hN1 s).2
      rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hs_ge1)] at hF_bd
      have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN1
      have hN_pow : (N : ℝ) ^ (μ * s.re + ν) =
          (N : ℝ) ^ ν * Real.exp ((μ * Real.log (N : ℝ)) * s.re) := by
        rw [add_comm, Real.rpow_add hN_pos]; congr 1
        rw [Real.rpow_def_of_pos hN_pos]; congr 1; ring
      have hlam_pow : ‖(d.lam 2 : ℂ) ^ s‖ = Real.exp (Real.log (d.lam 2) * s.re) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hlam2_pos s, Real.rpow_def_of_pos hlam2_pos]
      have hexp_prod : Real.exp (-M * s.re) * Real.exp ((μ * Real.log (N : ℝ)) * s.re) *
          Real.exp (Real.log (d.lam 2) * s.re) = Real.exp (-s.re) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [M]; ring
      have hexp_lt : Real.exp (-s.re) < δ₂ / (4 * B) := by
        have hlt : -s.re < Real.log (δ₂ / (4 * B)) := by
          linarith [neg_abs_le (Real.log (δ₂ / (4 * B)))]
        calc Real.exp (-s.re) < Real.exp (Real.log (δ₂ / (4 * B))) := Real.exp_lt_exp.mpr hlt
          _ = δ₂ / (4 * B) := Real.exp_log (by positivity)
      rw [norm_mul, norm_mul, hlam_pow]
      calc ‖d.G s‖ * ‖d.F N ((d.δ : ℂ) - s)‖ * Real.exp (Real.log (d.lam 2) * s.re)
          ≤ Real.exp (-M * s.re) *
              (C_F * ((N : ℝ) ^ ν * Real.exp ((μ * Real.log (N : ℝ)) * s.re))) *
              Real.exp (Real.log (d.lam 2) * s.re) := by rw [← hN_pow]; gcongr
        _ = B * (Real.exp (-M * s.re) * Real.exp ((μ * Real.log (N : ℝ)) * s.re) *
              Real.exp (Real.log (d.lam 2) * s.re)) := by dsimp [B]; ring
        _ = B * Real.exp (-s.re) := by rw [hexp_prod]
        _ < B * (δ₂ / (4 * B)) := mul_lt_mul_of_pos_left hexp_lt hB
        _ = δ₂ / 4 := by field_simp [hB.ne']
    have heq : d.h N a s * (d.lam 2 : ℂ) ^ s - d.a 2 =
        ((d.F N s - d.a 1) * (d.lam 2 : ℂ) ^ s - d.a 2) +
          d.G s * d.F N ((d.δ : ℂ) - s) * (d.lam 2 : ℂ) ^ s := by
      rw [d.h_def, d.zetaApprox_def, ha]; ring
    have hlt : ‖d.h N a s * (d.lam 2 : ℂ) ^ s - d.a 2‖ < δ₂ / 2 := by
      rw [heq]
      exact (norm_add_le _ _).trans_lt (by linarith [hterm1, hterm2])
    rw [hz, zero_mul, zero_sub, norm_neg] at hlt
    linarith
  · set δ₁ : ℝ := ‖d.a 1 - a‖
    have hδ₁ : 0 < δ₁ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ha))
    obtain ⟨σ_F, C₁, hC₁, hF₁⟩ := d.exists_norm_F_sub_a_one_le
    let M : ℝ := μ * Real.log (N : ℝ) + 1
    obtain ⟨σ_G, hσ_G, hchi⟩ := riemannChi_norm_le_exp_neg_on_band hT₀ hT₁ M
    let B : ℝ := C_F * (N : ℝ) ^ ν
    have hB : 0 < B := by positivity
    let σ_R : ℝ := max (max 1 σ_G)
      (max σ_F (max ((Real.log (C₁ / (δ₁ / 4)) + 1) / Real.log (d.lam 2))
        (|Real.log (δ₁ / (4 * B))| + 1)))
    refine ⟨σ_R, le_trans (le_max_left 1 σ_G) (le_max_left _ _),
      fun s hsre hsim_lo hsim_hi hz ↦ ?_⟩
    have hs_ge1 : 1 ≤ s.re := (le_trans (le_max_left 1 σ_G) (le_max_left _ _)).trans hsre
    have hs_σG : σ_G ≤ s.re := (le_trans (le_max_right 1 σ_G) (le_max_left _ _)).trans hsre
    have hs_σF : σ_F ≤ s.re := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hsre
    have hs_F1 : (Real.log (C₁ / (δ₁ / 4)) + 1) / Real.log (d.lam 2) ≤ s.re :=
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hsre
    have hs_G2 : |Real.log (δ₁ / (4 * B))| + 1 ≤ s.re :=
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hsre
    have hterm1 : ‖d.F N s - d.a 1‖ < δ₁ / 4 := by
      have h1 := hF₁ N hN1 s hs_σF
      have hlogr : 0 < Real.log (d.lam 2) := d.log_lam_two_pos
      have h2 : Real.log (C₁ / (δ₁ / 4)) + 1 ≤ s.re * Real.log (d.lam 2) :=
        (div_le_iff₀ hlogr).mp hs_F1
      have h3 : Real.log (d.lam 2) * (-s.re) < Real.log ((δ₁ / 4) / C₁) := by
        rw [show Real.log ((δ₁ / 4) / C₁) = -Real.log (C₁ / (δ₁ / 4)) by
          rw [← Real.log_inv, inv_div]]; linarith
      have h4 : (d.lam 2) ^ (-s.re) < (δ₁ / 4) / C₁ := by
        rw [Real.rpow_def_of_pos (d.lam_pos (by norm_num)),
          ← Real.exp_log (div_pos (by positivity) hC₁)]
        exact Real.exp_lt_exp.mpr h3
      exact h1.trans_lt (by
        calc C₁ * (d.lam 2) ^ (-s.re) < C₁ * ((δ₁ / 4) / C₁) :=
              mul_lt_mul_of_pos_left h4 hC₁
          _ = δ₁ / 4 := mul_div_cancel₀ _ hC₁.ne')
    have hterm2 : ‖d.G s * d.F N ((d.δ : ℂ) - s)‖ < δ₁ / 4 := by
      have hG_bd : ‖d.G s‖ ≤ Real.exp (-M * s.re) := by
        rw [hG]; exact hchi s hs_σG hsim_lo hsim_hi
      have hF_bd := (hF N hN1 s).2
      rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hs_ge1)] at hF_bd
      have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN1
      have hN_pow : (N : ℝ) ^ (μ * s.re + ν) =
          (N : ℝ) ^ ν * Real.exp ((μ * Real.log (N : ℝ)) * s.re) := by
        rw [add_comm, Real.rpow_add hN_pos]; congr 1
        rw [Real.rpow_def_of_pos hN_pos]; congr 1; ring
      have hexp_prod : Real.exp (-M * s.re) * Real.exp ((μ * Real.log (N : ℝ)) * s.re) =
          Real.exp (-s.re) := by
        rw [← Real.exp_add]; congr 1; dsimp [M]; ring
      have hexp_lt : Real.exp (-s.re) < δ₁ / (4 * B) := by
        have hlt : -s.re < Real.log (δ₁ / (4 * B)) := by
          linarith [neg_abs_le (Real.log (δ₁ / (4 * B)))]
        calc Real.exp (-s.re) < Real.exp (Real.log (δ₁ / (4 * B))) := Real.exp_lt_exp.mpr hlt
          _ = δ₁ / (4 * B) := Real.exp_log (by positivity)
      rw [norm_mul]
      calc ‖d.G s‖ * ‖d.F N ((d.δ : ℂ) - s)‖
          ≤ Real.exp (-M * s.re) *
              (C_F * ((N : ℝ) ^ ν * Real.exp ((μ * Real.log (N : ℝ)) * s.re))) := by
            rw [← hN_pow]; gcongr
        _ = B * (Real.exp (-M * s.re) * Real.exp ((μ * Real.log (N : ℝ)) * s.re)) := by
            dsimp [B]; ring
        _ = B * Real.exp (-s.re) := by rw [hexp_prod]
        _ < B * (δ₁ / (4 * B)) := mul_lt_mul_of_pos_left hexp_lt hB
        _ = δ₁ / 4 := by field_simp [hB.ne']
    have heq : d.h N a s - (d.a 1 - a) = (d.F N s - d.a 1) + d.G s * d.F N ((d.δ : ℂ) - s) := by
      rw [d.h_def, d.zetaApprox_def]; ring
    have hlt : ‖d.h N a s - (d.a 1 - a)‖ < δ₁ / 2 := by
      rw [heq]
      exact (norm_add_le _ _).trans_lt (by linarith [hterm1, hterm2])
    rw [hz, zero_sub, norm_neg] at hlt
    linarith

private lemma finite_strip_support_zetaTilde {N : ℕ} (hN : 2 ≤ N) (a : ℂ)
    {T₀ T₁ : ℝ} (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ T₁) :
    ({s : ℂ | T₀ < s.im ∧ s.im < T₁} ∩
      Function.support (fun s ↦
        (MeromorphicOn.divisor (riemannZetaSeries.h N a) {w : ℂ | 0 < w.im} s).toNat)).Finite := by
  obtain ⟨σ_R, _, hR⟩ := exists_right_zero_free_band riemannZetaSeries
    (funext fun s ↦ riemannZetaSeries_G_eq s) hN a hT₀ hT₁
  obtain ⟨σ_L, _, hL⟩ := exists_right_zero_free_band (riemannZetaSeries.shift a)
    (funext fun s ↦ by rw [GeneralDirichletSeries.shift_G, riemannZetaSeries_G_eq s])
    hN (-a) hT₀ hT₁
  let R : ℝ := max σ_R (σ_L + 1)
  have hR_pos : 0 < R := by linarith [le_max_left σ_R (σ_L + 1)]
  let K : Set ℂ := Complex.Rectangle (((-R : ℝ) : ℂ) + (T₀ : ℂ) * I) ((R : ℂ) + (T₁ : ℂ) * I)
  have hK : IsCompact K := isCompact_uIcc.reProdIm isCompact_uIcc
  have hKU : K ⊆ {w : ℂ | 0 < w.im} := by
    intro s hs
    have him := hs.2
    rw [show (((-R : ℝ) : ℂ) + (T₀ : ℂ) * I).im = T₀ by simp,
      show ((R : ℂ) + (T₁ : ℂ) * I).im = T₁ by simp, uIcc_of_le hT₁] at him
    exact lt_of_lt_of_le hT₀ him.1
  have hfinK :
      (K ∩ Function.support
        (MeromorphicOn.divisor (riemannZetaSeries.h N a) {w : ℂ | 0 < w.im})).Finite :=
    MeromorphicOn.divisor_finite_inter_support_of_isCompact hK hKU Subset.rfl
  refine hfinK.subset fun s ⟨hsS, hsg⟩ ↦ ?_
  have hs_uhp : s ∈ {w : ℂ | 0 < w.im} := lt_trans hT₀ hsS.1
  have ha_an : AnalyticAt ℂ (riemannZetaSeries.h N a) s :=
    riemannZetaSeries.analyticOnNhd_h_upperHalfPlane N a s hs_uhp
  have hm : MeromorphicOn (riemannZetaSeries.h N a) {w : ℂ | 0 < w.im} :=
    (riemannZetaSeries.analyticOnNhd_h_upperHalfPlane N a).meromorphicOn
  have hz : riemannZetaSeries.h N a s = 0 := by
    by_contra hnz
    have hd0 : MeromorphicOn.divisor (riemannZetaSeries.h N a) {w : ℂ | 0 < w.im} s = 0 := by
      rw [hm.divisor_eq_analyticOrderNatAt ha_an hs_uhp, analyticOrderNatAt,
        ha_an.analyticOrderAt_eq_zero.mpr hnz]; rfl
    exact hsg (by simp [hd0])
  have hre : |s.re| < R := by
    by_contra hnot
    have habs_im : T₀ ≤ |s.im| ∧ |s.im| ≤ T₁ := by
      rw [abs_of_pos hs_uhp]; exact ⟨hsS.1.le, hsS.2.le⟩
    rcases le_abs.mp (not_lt.mp hnot) with hpos | hneg
    · exact hR s ((le_max_left _ _).trans hpos) habs_im.1 habs_im.2 hz
    · have hsim_ne : s.im ≠ 0 := hs_uhp.ne'
      rw [riemannZetaSeries.h_reflection (by omega : 1 ≤ N) a hsim_ne] at hz
      rcases mul_eq_zero.mp hz with hG0 | hrem
      · exact riemannZetaSeries.G_ne_zero_of_im_ne_zero hsim_ne hG0
      · have hw_re : σ_L ≤ ((riemannZetaSeries.δ : ℂ) - s).re := by
          have : σ_L + 1 ≤ -s.re := (le_max_right _ _).trans hneg
          simp only [riemannZetaSeries_δ]
          rw [sub_re]
          norm_num
          linarith
        have hw_im : T₀ ≤ |((riemannZetaSeries.δ : ℂ) - s).im| ∧
            |((riemannZetaSeries.δ : ℂ) - s).im| ≤ T₁ := by
          simpa [riemannZetaSeries_δ, abs_neg] using habs_im
        have hshift_eq : (riemannZetaSeries.shift a).zetaApprox N
              ((riemannZetaSeries.δ : ℂ) - s) + a =
            (riemannZetaSeries.shift a).h N (-a) ((riemannZetaSeries.δ : ℂ) - s) := by
          rw [(riemannZetaSeries.shift a).h_def]; ring
        rw [hshift_eq] at hrem
        exact hL ((riemannZetaSeries.δ : ℂ) - s) hw_re hw_im.1 hw_im.2 hrem
  refine ⟨⟨?_, ?_⟩, fun hd ↦ hsg (by simp [hd])⟩
  · rw [show (((-R : ℝ) : ℂ) + (T₀ : ℂ) * I).re = -R by simp,
      show ((R : ℂ) + (T₁ : ℂ) * I).re = R by simp, uIcc_of_le (by linarith : -R ≤ R)]
    exact ⟨by linarith [(abs_lt.mp hre).1], by linarith [(abs_lt.mp hre).2]⟩
  · rw [show (((-R : ℝ) : ℂ) + (T₀ : ℂ) * I).im = T₀ by simp,
      show ((R : ℂ) + (T₁ : ℂ) * I).im = T₁ by simp, uIcc_of_le hT₁]
    exact ⟨hsS.1.le, hsS.2.le⟩

/-- **Theorem 1.2** (`\label{firstmainthm}`, fixed $N \ge 2$): For any fixed $N \ge 2$, $a \neq 0$,
and $T_0 > 0$, $0\%$ of the $a$-values of $\tilde{Z}_N(s)$ in $T_0 < \mathrm{Im}(s) < T$ lie on
the critical line $\mathrm{Re}(s) = 1/2$ as $T \to \infty$, complementing the $N = 1$
counterexample `errata_N_eq_one_counterexample`. -/
theorem tendsto_zetaTilde_critical_aValue_proportion_zero_fixed
    {N : ℕ} (hN : 2 ≤ N) {a : ℂ} (ha : a ≠ 0) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    Tendsto (fun T : ℝ ↦
        (TauCeti.zeroCount (fun s ↦ zetaTilde N s - a) {s : ℂ | 0 < s.im}
          {s : ℂ | s.re = 1 / 2 ∧ T₀ < s.im ∧ s.im < T} : ℝ) /
        (TauCeti.zeroCount (fun s ↦ zetaTilde N s - a) {s : ℂ | 0 < s.im}
          {s : ℂ | T₀ < s.im ∧ s.im < T} : ℝ))
      atTop (𝓝 0) := by
  have hfun : (fun s ↦ zetaTilde N s - a) = riemannZetaSeries.h N a := by
    ext s; rw [GeneralDirichletSeries.h_def, riemannZetaSeries_zetaApprox_eq]
  rw [hfun]
  obtain ⟨T_c, U₀, C_c, hTc, hU0, hCc, hcrit⟩ := riemannZetaSeries_critical_of_one_half_lt_nu
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨T_a, C_a, hTa, hCa, hcnt⟩ := riemannZetaSeries_count_asymptotic_of_one_lt_gamma
    (by norm_num : (1 : ℝ) < 2) a
  let T₁ : ℝ := max T₀ (max T_c (max (T_a * (N : ℝ) ^ (2 : ℝ)) 4))
  have hT₀_T₁ : T₀ ≤ T₁ := le_max_left _ _
  have hTc_T₁ : T_c ≤ T₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hTa_T₁ : T_a * (N : ℝ) ^ (2 : ℝ) ≤ T₁ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h4_T₁ : 4 ≤ T₁ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT₁_pos : 0 < T₁ := by linarith
  let M₀ : ℕ := TauCeti.zeroCount (riemannZetaSeries.h N a) {s : ℂ | 0 < s.im}
    {s : ℂ | s.re = 1 / 2 ∧ T₀ < s.im ∧ s.im ≤ T₁}
  let c_shift : ℝ := (1 / (2 * Real.pi)) * Real.log (1 / (2 * Real.pi)) +
    (2 * riemannZetaSeries.psiShift a - 1) / (2 * Real.pi)
  let K_err : ℝ := 16 * Real.pi * (|c_shift| + C_a * (N : ℝ) ^ (2 : ℝ) +
    |T₁ * Real.log T₁| / (2 * Real.pi) + 1)
  let T_min : ℝ := max (2 * T₁) (max (T₁ + U₀ * (N : ℝ) ^ (1 : ℝ)) (max (Real.exp K_err) K_err))
  have hnorm_tend : Tendsto (fun T : ℝ ↦
      ((M₀ : ℝ) + C_c * ((T - T₁) * Real.log (N : ℝ))) /
        ((1 / (4 * Real.pi)) * (T * Real.log T))) atTop (𝓝 0) := by
    have hinv_tlog : Tendsto (fun T : ℝ ↦ (M₀ : ℝ) / ((1 / (4 * Real.pi)) * (T * Real.log T)))
        atTop (𝓝 0) := by
      have hmul : Tendsto (fun T : ℝ ↦ T * Real.log T) atTop atTop := by
        have hlog1 : ∀ᶠ T : ℝ in atTop, 1 ≤ Real.log T :=
          Real.tendsto_log_atTop.eventually_ge_atTop 1
        refine tendsto_atTop_mono' atTop ?_ tendsto_id
        filter_upwards [hlog1, eventually_ge_atTop (0 : ℝ)] with T hlogT hT0
        exact le_mul_of_one_le_right hT0 hlogT
      have hdiv0 : Tendsto (fun T : ℝ ↦ (4 * Real.pi) * (T * Real.log T)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 4 * Real.pi)).mul (tendsto_inv_atTop_zero.comp hmul)
      have hdiv : Tendsto (fun T : ℝ ↦ ((1 / (4 * Real.pi)) * (T * Real.log T))⁻¹)
          atTop (𝓝 0) :=
        hdiv0.congr fun T ↦ by simp only [one_div, mul_inv_rev, inv_inv]; ring
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (M₀ : ℝ))).mul hdiv
    have hinv_log : Tendsto (fun T : ℝ ↦
        (C_c * ((T - T₁) * Real.log (N : ℝ))) / ((1 / (4 * Real.pi)) * (T * Real.log T)))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun T : ℝ ↦ (4 * Real.pi * C_c * Real.log (N : ℝ)) *
          ((1 - T₁ / T) * (Real.log T)⁻¹)) atTop (𝓝 0) := by
        have hT_inv : Tendsto (fun T : ℝ ↦ (1 : ℝ) - T₁ / T) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := T₁)).div_atTop tendsto_id)
        have hzero : Tendsto (fun T : ℝ ↦ ((1 : ℝ) - T₁ / T) * (Real.log T)⁻¹)
            atTop (𝓝 0) := by
          simpa using hT_inv.mul tendsto_zero_inv_log
        simpa using
          (tendsto_const_nhds (x := 4 * Real.pi * C_c * Real.log (N : ℝ))).mul hzero
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT1
      have hT_ne : T ≠ 0 := (by linarith : 0 < T).ne'
      have hlogT_ne : Real.log T ≠ 0 := (Real.log_pos hT1).ne'
      field_simp [Real.pi_pos.ne', hT_ne, hlogT_ne]
    have hsum : Tendsto (fun T : ℝ ↦
        (M₀ : ℝ) / ((1 / (4 * Real.pi)) * (T * Real.log T)) +
        (C_c * ((T - T₁) * Real.log (N : ℝ))) / ((1 / (4 * Real.pi)) * (T * Real.log T)))
        atTop (𝓝 0) := by
      simpa using hinv_tlog.add hinv_log
    refine hsum.congr fun T ↦ ?_
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop T_min] with _ _
    positivity
  · filter_upwards [eventually_ge_atTop T_min] with T hT_min
    have h2T₁ : 2 * T₁ ≤ T := (le_max_left _ _).trans hT_min
    have hU₀_le : U₀ * (N : ℝ) ^ (1 : ℝ) ≤ T - T₁ := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hT_min
      linarith
    have hK_T : K_err ≤ T :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_min
    have hlogT_ge : K_err ≤ Real.log T := by
      calc K_err = Real.log (Real.exp K_err) := (Real.log_exp _).symm
        _ ≤ Real.log T := Real.log_le_log (Real.exp_pos _)
            (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_min)
    have hT₁_lt_T : T₁ < T := by linarith only [h2T₁, h4_T₁]
    have hT₁_le_T : T₁ ≤ T := hT₁_lt_T.le
    have hT_gt : T₀ < T := lt_of_le_of_lt hT₀_T₁ hT₁_lt_T
    have hfin_all := finite_strip_support_zetaTilde hN a hT₀ hT_gt.le
    have hnum_le : (TauCeti.zeroCount (riemannZetaSeries.h N a) {s : ℂ | 0 < s.im}
          {s : ℂ | s.re = 1 / 2 ∧ T₀ < s.im ∧ s.im < T} : ℝ) ≤
        (M₀ : ℝ) + C_c * ((T - T₁) * Real.log (N : ℝ)) := by
      let S₀ := {s : ℂ | s.re = 1 / 2 ∧ T₀ < s.im ∧ s.im < T}
      let S₁ := {s : ℂ | s.re = 1 / 2 ∧ T₀ < s.im ∧ s.im ≤ T₁}
      let S₂ := {s : ℂ | s.re = 1 / 2 ∧ T₁ < s.im ∧ s.im < T}
      have hS_split : S₀ = S₁ ∪ S₂ := by
        ext s; constructor
        · rintro ⟨hre, h1, h2⟩
          rcases le_or_gt s.im T₁ with h | h
          · exact Or.inl ⟨hre, h1, h⟩
          · exact Or.inr ⟨hre, h, h2⟩
        · rintro (⟨hre, h1, h2⟩ | ⟨hre, h1, h2⟩)
          · exact ⟨hre, h1, lt_of_le_of_lt h2 hT₁_lt_T⟩
          · exact ⟨hre, lt_of_le_of_lt hT₀_T₁ h1, h2⟩
      have hdisj : Disjoint S₁ S₂ :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2.2, h2.2.1]
      have hfin1 : (S₁ ∩ Function.support (fun s ↦
          (MeromorphicOn.divisor (riemannZetaSeries.h N a) {w : ℂ | 0 < w.im} s).toNat)).Finite :=
        hfin_all.subset (Set.inter_subset_inter_left _ fun _ h ↦ ⟨h.2.1, by linarith [h.2.2]⟩)
      have hfin2 : (S₂ ∩ Function.support (fun s ↦
          (MeromorphicOn.divisor (riemannZetaSeries.h N a) {w : ℂ | 0 < w.im} s).toNat)).Finite :=
        hfin_all.subset (Set.inter_subset_inter_left _ fun _ h ↦ ⟨by linarith [h.2.1], h.2.2⟩)
      have hunion : TauCeti.zeroCount (riemannZetaSeries.h N a) {s : ℂ | 0 < s.im} S₀ =
          M₀ + riemannZetaSeries.aValueCriticalCount N a T₁ (T - T₁) := by
        rw [hS_split, TauCeti.zeroCount_union hdisj hfin1 hfin2,
          GeneralDirichletSeries.aValueCriticalCount_def, riemannZetaSeries_δ]
        have hS2_eq : S₂ = {s : ℂ | s.re = (1 : ℝ) / 2 ∧ T₁ < s.im ∧ s.im < T₁ + (T - T₁)} := by
          ext s; simp [S₂]
        rw [← hS2_eq]
      have hcrit_bd := hcrit hN ha hTc_T₁ hU₀_le
      have hunion_real : (TauCeti.zeroCount (riemannZetaSeries.h N a) {s : ℂ | 0 < s.im}
            S₀ : ℝ) = (M₀ : ℝ) + (riemannZetaSeries.aValueCriticalCount N a T₁ (T - T₁) : ℝ) := by
        exact_mod_cast hunion
      linarith
    have hT_pos : 0 < T := by linarith
    have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
    have hden_ge : (1 / (4 * Real.pi)) * (T * Real.log T) ≤
        (TauCeti.zeroCount (riemannZetaSeries.h N a) {s : ℂ | 0 < s.im}
          {s : ℂ | T₀ < s.im ∧ s.im < T} : ℝ) := by
      have hmono : riemannZetaSeries.aValueCount N a T₁ (T - T₁) ≤
          TauCeti.zeroCount (riemannZetaSeries.h N a) {s : ℂ | 0 < s.im}
            {s : ℂ | T₀ < s.im ∧ s.im < T} := by
        rw [GeneralDirichletSeries.aValueCount_def]
        exact TauCeti.zeroCount_mono
          (fun _ ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_lt hT₀_T₁ h1, by linarith⟩) hfin_all
      have hasymp := hcnt hN hTa_T₁ (by linarith : 0 ≤ T - T₁)
      rw [show T₁ + (T - T₁) = T by ring] at hasymp
      have hlo := (abs_le.mp hasymp).1
      have hc_eq : (T - T₁) / (2 * Real.pi) * Real.log (1 / (2 * Real.pi)) +
          (2 * riemannZetaSeries.psiShift a - 1) / (2 * Real.pi) * (T - T₁) =
          c_shift * (T - T₁) := by
        dsimp [c_shift]; ring
      have hc_bd : -(|c_shift| * T) ≤ c_shift * (T - T₁) := by
        have h1 : |c_shift * (T - T₁)| = |c_shift| * (T - T₁) := by
          rw [abs_mul, abs_of_nonneg (by linarith only [hT₁_le_T] : 0 ≤ T - T₁)]
        have h2 : |c_shift| * (T - T₁) ≤ |c_shift| * T :=
          mul_le_mul_of_nonneg_left (by linarith only [hT₁_pos]) (abs_nonneg _)
        linarith only [neg_abs_le (c_shift * (T - T₁)), h1, h2]
      have hT1_bd : -|T₁ * Real.log T₁| ≤ -(T₁ * Real.log T₁) := by
        linarith only [le_abs_self (T₁ * Real.log T₁)]
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have h16pi_pos : 0 < 16 * Real.pi := by positivity
      have h16_c : 16 * Real.pi * |c_shift| ≤ Real.log T := by
        have hnn : 0 ≤ C_a * (N : ℝ) ^ (2 : ℝ) + |T₁ * Real.log T₁| / (2 * Real.pi) + 1 := by
          positivity
        have hle : 16 * Real.pi * |c_shift| ≤ K_err := by
          dsimp [K_err]
          exact mul_le_mul_of_nonneg_left (by linarith only [hnn]) h16pi_pos.le
        exact hle.trans hlogT_ge
      have h16_ca : 16 * Real.pi * (C_a * (N : ℝ) ^ (2 : ℝ)) ≤ T := by
        have hnn1 : 0 ≤ |c_shift| := abs_nonneg _
        have hnn2 : 0 ≤ |T₁ * Real.log T₁| / (2 * Real.pi) + 1 := by positivity
        have hle : 16 * Real.pi * (C_a * (N : ℝ) ^ (2 : ℝ)) ≤ K_err := by
          dsimp [K_err]
          exact mul_le_mul_of_nonneg_left (by linarith only [hnn1, hnn2]) h16pi_pos.le
        exact hle.trans hK_T
      have h16_t1 : 16 * Real.pi * (|T₁ * Real.log T₁| / (2 * Real.pi)) ≤ Real.log T := by
        have hnn : 0 ≤ |c_shift| + C_a * (N : ℝ) ^ (2 : ℝ) := by positivity
        have hle : 16 * Real.pi * (|T₁ * Real.log T₁| / (2 * Real.pi)) ≤ K_err := by
          dsimp [K_err]
          exact mul_le_mul_of_nonneg_left (by linarith only [hnn]) h16pi_pos.le
        exact hle.trans hlogT_ge
      have herr1 : |c_shift| * T ≤ (1 / (16 * Real.pi)) * (T * Real.log T) := by
        have hmul := mul_le_mul_of_nonneg_right h16_c hT_pos.le
        rw [mul_assoc] at hmul
        have hdiv := (le_div_iff₀' h16pi_pos).mpr hmul
        rwa [show Real.log T * T / (16 * Real.pi) =
          (1 / (16 * Real.pi)) * (T * Real.log T) by ring] at hdiv
      have herr2 : C_a * (N : ℝ) ^ (2 : ℝ) * Real.log T ≤
          (1 / (16 * Real.pi)) * (T * Real.log T) := by
        have hmul := mul_le_mul_of_nonneg_right h16_ca hlogT_pos.le
        rw [mul_assoc] at hmul
        have hdiv := (le_div_iff₀' h16pi_pos).mpr hmul
        rwa [show T * Real.log T / (16 * Real.pi) =
          (1 / (16 * Real.pi)) * (T * Real.log T) by ring] at hdiv
      have herr3 : |T₁ * Real.log T₁| / (2 * Real.pi) ≤
          (1 / (16 * Real.pi)) * (T * Real.log T) := by
        have h1 : |T₁ * Real.log T₁| / (2 * Real.pi) ≤ Real.log T / (16 * Real.pi) :=
          (le_div_iff₀' h16pi_pos).mpr h16_t1
        have h2 : Real.log T / (16 * Real.pi) ≤ (T * Real.log T) / (16 * Real.pi) :=
          div_le_div_of_nonneg_right
            (le_mul_of_one_le_left hlogT_pos.le (by linarith only [h2T₁, h4_T₁]))
            h16pi_pos.le
        have h3 := h1.trans h2
        rwa [show (T * Real.log T) / (16 * Real.pi) =
          (1 / (16 * Real.pi)) * (T * Real.log T) by ring] at h3
      have hcnt_real : (riemannZetaSeries.aValueCount N a T₁ (T - T₁) : ℝ) ≤
          (TauCeti.zeroCount (riemannZetaSeries.h N a) {s : ℂ | 0 < s.im}
            {s : ℂ | T₀ < s.im ∧ s.im < T} : ℝ) := by exact_mod_cast hmono
      have hmain_coeff : (1 / (2 * Real.pi)) * (T * Real.log T) -
          (3 / (16 * Real.pi)) * (T * Real.log T) =
          (5 / (16 * Real.pi)) * (T * Real.log T) := by ring
      have h54 : (1 / (4 * Real.pi)) * (T * Real.log T) ≤
          (5 / (16 * Real.pi)) * (T * Real.log T) := by
        have hle : 1 / (4 * Real.pi) ≤ 5 / (16 * Real.pi) := by
          rw [div_le_div_iff₀ (by positivity) h16pi_pos]
          linarith only [hpi_pos]
        exact mul_le_mul_of_nonneg_right hle (mul_nonneg hT_pos.le hlogT_pos.le)
      have hdiv_t1 : -(|T₁ * Real.log T₁| / (2 * Real.pi)) ≤
          -(1 / (2 * Real.pi) * (T₁ * Real.log T₁)) := by
        have h1 : -|T₁ * Real.log T₁| / (2 * Real.pi) ≤ -(T₁ * Real.log T₁) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hT1_bd (by positivity)
        rw [neg_div, neg_div] at h1
        rwa [show -(T₁ * Real.log T₁ / (2 * Real.pi)) =
          -(1 / (2 * Real.pi) * (T₁ * Real.log T₁)) by ring] at h1
      have h3 : 3 * (1 / (16 * Real.pi) * (T * Real.log T)) =
          (3 / (16 * Real.pi)) * (T * Real.log T) := by ring
      rw [add_assoc, hc_eq, mul_sub] at hlo
      linarith only [hlo, hc_bd, herr1, herr2, herr3, hcnt_real, h3, hmain_coeff, h54, hdiv_t1]
    have hden_pos : 0 < (1 / (4 * Real.pi)) * (T * Real.log T) :=
      mul_pos (by positivity [Real.pi_pos]) (mul_pos hT_pos hlogT_pos)
    have hnum_nn : 0 ≤ (M₀ : ℝ) + C_c * ((T - T₁) * Real.log (N : ℝ)) :=
      (Nat.cast_nonneg _).trans hnum_le
    exact div_le_div₀ hnum_nn hnum_le hden_pos hden_ge

/-- Non-vacuity witness for `GeneralDirichletSeries` with real coefficients:
`riemannZetaSeries` ($\tilde{Z}_N(s)$). -/
theorem generalDirichletSeries_nonvacuity :
    ∃ d : GeneralDirichletSeries, d.IsRealCoeff :=
  ⟨riemannZetaSeries, riemannZetaSeries_isRealCoeff⟩

end Papers.arxiv_2411_08364
