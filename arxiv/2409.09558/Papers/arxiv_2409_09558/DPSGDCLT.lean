module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie J. Su, "A Statistical Viewpoint on
   Differential Privacy: Hypothesis Testing, Representation and Blackwell's Theorem",
   arXiv:2409.09558 (v2), https://arxiv.org/abs/2409.09558. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09558.DPSGD

import Papers.arxiv_2409_09558.DPSGDCLTMoments
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Functional Privacy Central Limit Theorem for DP-SGD

This module formalizes the functional Privacy Central Limit Theorem convergence for DP-SGD in
Section 4.1 of Weijie J. Su (2024), *A Statistical Viewpoint on Differential Privacy: Hypothesis
Testing, Representation and Blackwell's Theorem* (`arXiv:2409.09558v2`, `application.tex:25-33`),
under standard Lean axioms:

1. **Asymmetric Subsampled Gaussian Composition Limit
   (`tendsto_dpSgd_tradeOffTensorFin_gaussianTradeOff`)**:
   Under $p_T \in (0, 1)$ and $p_T \sqrt{T} \to \nu > 0$, the $T$-fold tensor product
   $(p_T G_{1/\sigma} + (1 - p_T)\mathrm{id})^{\otimes T}$ converges pointwise to
   $G_\mu$ where $\mu = \nu \sqrt{e^{1/\sigma^2} - 1}$ (`dpSgdCltMu ν σ`).
2. **Symmetrized DP-SGD Privacy CLT (`tendsto_dpSgdTradeOff_gaussianTradeOff`)**:
   Pointwise convergence of the symmetrized double-conjugate DP-SGD trade-off
   `dpSgdTradeOff (p T) σ T = tradeOffSymmHull f_T` to
   $\min\{G_\mu, G_\mu^{-1}\}^{**} = G_\mu$.

## Main declarations

- `Papers.arxiv_2409_09558.tendsto_dpSgd_tradeOffTensorFin_gaussianTradeOff`: pointwise
  functional convergence $(p_T G_{1/\sigma} + (1 - p_T)\mathrm{id})^{\otimes T} \to G_\mu$.
- `Papers.arxiv_2409_09558.tendsto_dpSgdTradeOff_gaussianTradeOff`: pointwise functional
  convergence `dpSgdTradeOff (p T) σ T → gaussianTradeOff (dpSgdCltMu ν σ)`.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_09558

public section

section DPSGDCLTMain

private lemma cdf_gaussianReal_quantile {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile u) = u := by
  rw [cdf_gaussianReal_zero_one, quantile_gaussianReal_zero_one hu,
    mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos),
    Real.erf_erfInv ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  ring

private lemma strictAntiOn_gaussianTradeOff {μ : ℝ} (hμ : 0 < μ) :
    StrictAntiOn (gaussianTradeOff μ) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · simp [gaussianTradeOff_apply_zero, gaussianTradeOff_apply_one]
    · rw [gaussianTradeOff_apply_zero, gaussianTradeOff_apply_of_mem_Ioo hμ.le ⟨hxy, hy1⟩]
      exact cdf_gaussianReal_lt_one 0 one_ne_zero _
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · rw [gaussianTradeOff_apply_one,
        gaussianTradeOff_apply_of_mem_Ioo hμ.le ⟨hx0, hx.2.lt_of_ne (by linarith)⟩]
      exact cdf_gaussianReal_pos 0 one_ne_zero _
    · have hx_ioo : x ∈ Set.Ioo 0 1 := ⟨hx0, hxy.trans hy1⟩
      have hy_ioo : y ∈ Set.Ioo 0 1 := ⟨hx0.trans hxy, hy1⟩
      rw [gaussianTradeOff_apply_of_mem_Ioo hμ.le hx_ioo,
        gaussianTradeOff_apply_of_mem_Ioo hμ.le hy_ioo]
      refine strictMono_cdf_gaussianReal 0 one_ne_zero (sub_lt_sub_right ?_ μ)
      by_contra! hle
      have hcdf := (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hle
      rw [cdf_gaussianReal_quantile ⟨sub_pos.mpr hy1, sub_lt_self 1 (hx0.trans hxy)⟩,
        cdf_gaussianReal_quantile ⟨sub_pos.mpr (hxy.trans hy1), sub_lt_self 1 hx0⟩] at hcdf
      linarith

/-- **DP-SGD Functional Privacy Central Limit Theorem (Section 4.1)**: for any noise scale
$\sigma > 0$, limit $\nu > 0$, and subsampling sequence $p_T \in (0, 1)$ with $p_T \sqrt{T} \to \nu$
as $T \to \infty$, the asymmetric $T$-fold DP-SGD trade-off function converges pointwise on
$\mathbb{R}$ to the Gaussian trade-off function $G_\mu$ with
$\mu = \nu \sqrt{e^{1/\sigma^2} - 1}$ (`dpSgdCltMu ν σ`). -/
theorem tendsto_dpSgd_tradeOffTensorFin_gaussianTradeOff {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 < ν)
    {p : ℕ → ℝ} (hp_mem : ∀ T : ℕ, p T ∈ Set.Ioo 0 1)
    (hp_lim : Tendsto (fun T : ℕ ↦ p T * √(T : ℝ)) atTop (𝓝 ν)) (α : ℝ) :
    Tendsto (fun T : ℕ ↦
        tradeOffTensorFin (fun _ : Fin T ↦ subsampleTradeOff (p T) (gaussianTradeOff (1 / σ))) α)
      atTop (𝓝 (gaussianTradeOff (dpSgdCltMu ν σ) α)) := by
  let μ : ℝ := dpSgdCltMu ν σ
  have hc_pos : 0 < Real.exp (1 / σ ^ 2) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (div_pos zero_lt_one (sq_pos_of_pos hσ))]
  have hμ : 0 < μ := by
    dsimp only [μ]
    rw [dpSgdCltMu_def]
    exact mul_pos hν (Real.sqrt_pos.mpr hc_pos)
  let f : ℕ → ℝ → ℝ := fun T ↦
    tradeOffTensorFin (fun _ : Fin T ↦ subsampleTradeOff (p T) (gaussianTradeOff (1 / σ)))
  have hf_eq : ∀ T : ℕ, f T =
      tradeOff (Measure.pi fun _ : Fin T ↦ gaussianReal 0 1)
        (Measure.pi fun _ : Fin T ↦ dpSgdAlt (p T) σ) := fun T ↦ by
    have : IsProbabilityMeasure (dpSgdAlt (p T) σ) :=
      isProbabilityMeasure_dpSgdAlt ⟨(hp_mem T).1.le, (hp_mem T).2.le⟩
    rw [tradeOff_pi_eq_tradeOffTensorFin]
    refine congr_arg tradeOffTensorFin (funext fun _ ↦ ?_)
    rw [dpSgdAlt_def]
    exact (tradeOff_gaussianReal_subsampleMixture ⟨(hp_mem T).1.le, (hp_mem T).2.le⟩).symm
  rw [← (isTradeOffFun_gaussianTradeOff μ).apply_unitClamp α]
  have hf_clamp : ∀ T : ℕ, f T α = f T (unitClamp α) := fun T ↦
    ((isTradeOffFun_tradeOffTensorFin _).apply_unitClamp α).symm
  change Tendsto (fun T : ℕ ↦ f T α) atTop (𝓝 (gaussianTradeOff μ (unitClamp α)))
  simp_rw [hf_clamp]
  let α₀ : ℝ := unitClamp α
  have hα₀ : α₀ ∈ Set.Icc (0 : ℝ) 1 := unitClamp_mem_Icc α
  change Tendsto (fun T : ℕ ↦ f T α₀) atTop (𝓝 (gaussianTradeOff μ α₀))
  rcases eq_or_lt_of_le hα₀.1 with h0 | hα_pos
  · rw [← h0, gaussianTradeOff_apply_zero]
    refine tendsto_const_nhds.congr fun T ↦ ?_
    rw [hf_eq T]
    exact (dpSgd_tradeOff_bounds (hp_mem T) hσ 0).2.2.symm
  rcases eq_or_lt_of_le hα₀.2 with h1 | hα_lt1
  · rw [h1, gaussianTradeOff_apply_one]
    refine tendsto_const_nhds.congr fun T ↦ ?_
    exact (isTradeOffFun_tradeOffTensorFin _).apply_one.symm
  have hα_ioo : α₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, hα_lt1⟩
  obtain ⟨hm4_null, hmean_null, hvar_null, hm4_alt, hmean_alt, hvar_alt⟩ :=
    tendsto_dpSgd_null_and_alt_moments hσ hν hp_mem hp_lim
  have h_cdf_null : ∀ t : ℝ,
      Tendsto (fun T : ℕ ↦ cdf ((Measure.pi fun _ : Fin T ↦ gaussianReal 0 1).map
        (fun ω ↦ ∑ i : Fin T, dpSgdLLR₁ (p T) σ (ω i))) t)
      atTop (𝓝 (cdf (gaussianReal 0 1) ((t - (-(μ ^ 2 / 2))) / μ))) := fun t ↦
    tendsto_cdf_dpSgdLLR₁_sum hν hμ hp_lim (fun _ ↦ gaussianReal 0 1)
      (fun T ↦ integrable_dpSgdLLR₁_pow_four_null (hp_mem T) hσ) hm4_null hmean_null hvar_null t
  have h_cdf_alt : ∀ t : ℝ,
      Tendsto (fun T : ℕ ↦ cdf ((Measure.pi fun _ : Fin T ↦ dpSgdAlt (p T) σ).map
        (fun ω ↦ ∑ i : Fin T, dpSgdLLR₁ (p T) σ (ω i))) t)
      atTop (𝓝 (cdf (gaussianReal 0 1) ((t - (μ ^ 2 / 2)) / μ))) := fun t ↦
    have : ∀ T, IsProbabilityMeasure (dpSgdAlt (p T) σ) :=
      fun T ↦ isProbabilityMeasure_dpSgdAlt ⟨(hp_mem T).1.le, (hp_mem T).2.le⟩
    tendsto_cdf_dpSgdLLR₁_sum hν hμ hp_lim (fun T ↦ dpSgdAlt (p T) σ)
      (fun T ↦ integrable_dpSgdLLR₁_pow_four_alt (hp_mem T) hσ) hm4_alt hmean_alt hvar_alt t
  have ht_null : ∀ {β : ℝ} (_hβ : β ∈ Set.Ioo 0 1),
      let t := μ * (gaussianReal 0 1).quantile (1 - β) - μ ^ 2 / 2
      (t - (-(μ ^ 2 / 2))) / μ = (gaussianReal 0 1).quantile (1 - β) ∧
      (t - (μ ^ 2 / 2)) / μ = (gaussianReal 0 1).quantile (1 - β) - μ := by
    intro β _ t
    constructor <;> field_simp [hμ.ne'] <;> ring
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let tL : ℝ := μ * (gaussianReal 0 1).quantile (1 - α₀) - μ ^ 2 / 2
  have hlow_lim :
      Tendsto (fun T : ℕ ↦
        cdf ((Measure.pi fun _ : Fin T ↦ dpSgdAlt (p T) σ).map
          (fun ω ↦ ∑ i : Fin T, dpSgdLLR₁ (p T) σ (ω i))) tL -
        Real.exp tL * (α₀ - (1 -
          cdf ((Measure.pi fun _ : Fin T ↦ gaussianReal 0 1).map
            (fun ω ↦ ∑ i : Fin T, dpSgdLLR₁ (p T) σ (ω i))) tL)))
      atTop (𝓝 (gaussianTradeOff μ α₀)) := by
    have hq_lim := h_cdf_alt tL
    have hp_lim' := h_cdf_null tL
    rw [(ht_null hα_ioo).2, ← gaussianTradeOff_apply_of_mem_Ioo hμ.le hα_ioo] at hq_lim
    rw [(ht_null hα_ioo).1,
      cdf_gaussianReal_quantile ⟨sub_pos.mpr hα_lt1, sub_lt_self 1 hα_pos⟩] at hp_lim'
    simpa [sub_sub_cancel, mul_zero, sub_zero] using
      hq_lim.sub ((tendsto_const_nhds (x := Real.exp tL)).mul
        ((tendsto_const_nhds (x := α₀)).sub ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_lim')))
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp (hlow_lim.eventually (eventually_gt_nhds (sub_lt_self _ hε)))
  obtain ⟨δ₀, hδ₀, hcont⟩ :=
    Metric.continuousWithinAt_iff.mp
      ((isTradeOffFun_gaussianTradeOff μ).continuousOn α₀ hα₀) (ε / 2) (half_pos hε)
  let β : ℝ := α₀ - min (α₀ / 2) (δ₀ / 2)
  have hβ_lt : β < α₀ := by
    dsimp only [β]
    linarith [lt_min (half_pos hα_pos) (half_pos hδ₀)]
  have hβ_pos : 0 < β := by
    dsimp only [β]
    linarith [min_le_left (α₀ / 2) (δ₀ / 2)]
  have hβ_ioo : β ∈ Set.Ioo 0 1 := ⟨hβ_pos, hβ_lt.trans hα_lt1⟩
  have hGβ_lt : gaussianTradeOff μ β < gaussianTradeOff μ α₀ + ε / 2 := by
    have hdist : dist β α₀ < δ₀ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hβ_lt)]
      dsimp only [β]
      linarith [min_le_right (α₀ / 2) (δ₀ / 2)]
    have hb := hcont ⟨hβ_ioo.1.le, hβ_ioo.2.le⟩ hdist
    rw [Real.dist_eq, abs_lt] at hb
    linarith
  let tU : ℝ := μ * (gaussianReal 0 1).quantile (1 - β) - μ ^ 2 / 2
  have hP_tU :
      Tendsto (fun T : ℕ ↦ 1 - cdf ((Measure.pi fun _ : Fin T ↦ gaussianReal 0 1).map
        (fun ω ↦ ∑ i : Fin T, dpSgdLLR₁ (p T) σ (ω i))) tU)
      atTop (𝓝 β) := by
    have h1 := h_cdf_null tU
    rw [(ht_null hβ_ioo).1,
      cdf_gaussianReal_quantile ⟨sub_pos.mpr hβ_ioo.2, sub_lt_self 1 hβ_pos⟩] at h1
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hQ_tU :
      Tendsto (fun T : ℕ ↦ cdf ((Measure.pi fun _ : Fin T ↦ dpSgdAlt (p T) σ).map
        (fun ω ↦ ∑ i : Fin T, dpSgdLLR₁ (p T) σ (ω i))) tU)
      atTop (𝓝 (gaussianTradeOff μ β)) := by
    have h1 := h_cdf_alt tU
    rwa [(ht_null hβ_ioo).2, ← gaussianTradeOff_apply_of_mem_Ioo hμ.le hβ_ioo] at h1
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hP_tU.eventually (eventually_le_nhds hβ_lt))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (hQ_tU.eventually (eventually_lt_nhds
    (lt_trans hGβ_lt (by linarith : gaussianTradeOff μ α₀ + ε / 2 < gaussianTradeOff μ α₀ + ε))))
  refine ⟨max N₁ (max N₂ N₃), fun T hT ↦ ?_⟩
  have hT1 : N₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : N₂ ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hT)
  have hT3 : N₃ ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT)
  have hlow_T : gaussianTradeOff μ α₀ - ε < f T α₀ := by
    have hb := (dpSgd_tradeOff_bounds (T := T) (hp_mem T) hσ tL).1 α₀ hα₀
    rw [← hf_eq T] at hb
    linarith [hN₁ T hT1]
  have hup_T : f T α₀ < gaussianTradeOff μ α₀ + ε := by
    have hb := (dpSgd_tradeOff_bounds (T := T) (hp_mem T) hσ tU).2.1 α₀ hα₀ (hN₂ T hT2)
    rw [← hf_eq T] at hb
    linarith [hN₃ T hT3]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Symmetrized DP-SGD Functional Privacy Central Limit Theorem (Section 4.1)**: under $p_T \in
(0, 1)$ and $p_T \sqrt{T} \to \nu > 0$ as $T \to \infty$, the symmetrized DP-SGD trade-off function
`dpSgdTradeOff (p T) σ T = min{f_T, f_T⁻¹}**` converges pointwise on $\mathbb{R}$ to
$\min\{G_\mu, G_\mu^{-1}\}^{**} = G_\mu$ where $\mu = \nu \sqrt{e^{1/\sigma^2} - 1}$. -/
theorem tendsto_dpSgdTradeOff_gaussianTradeOff {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 < ν)
    {p : ℕ → ℝ} (hp_mem : ∀ T : ℕ, p T ∈ Set.Ioo 0 1)
    (hp_lim : Tendsto (fun T : ℕ ↦ p T * √(T : ℝ)) atTop (𝓝 ν)) (α : ℝ) :
    Tendsto (fun T : ℕ ↦ dpSgdTradeOff (p T) σ T α)
      atTop (𝓝 (gaussianTradeOff (dpSgdCltMu ν σ) α)) := by
  let μ : ℝ := dpSgdCltMu ν σ
  have hc_pos : 0 < Real.exp (1 / σ ^ 2) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (div_pos zero_lt_one (sq_pos_of_pos hσ))]
  have hμ : 0 < μ := by
    dsimp only [μ]
    rw [dpSgdCltMu_def]
    exact mul_pos hν (Real.sqrt_pos.mpr hc_pos)
  let f : ℕ → ℝ → ℝ := fun T ↦
    tradeOffTensorFin (fun _ : Fin T ↦ subsampleTradeOff (p T) (gaussianTradeOff (1 / σ)))
  have hf_trade : ∀ T : ℕ, IsTradeOffFun (f T) := fun T ↦ isTradeOffFun_tradeOffTensorFin _
  have hf_lim : ∀ y : ℝ, Tendsto (fun T : ℕ ↦ f T y) atTop (𝓝 (gaussianTradeOff μ y)) :=
    tendsto_dpSgd_tradeOffTensorFin_gaussianTradeOff hσ hν hp_mem hp_lim
  have hg := isTradeOffFun_gaussianTradeOff μ
  rw [← hg.apply_unitClamp α]
  have hd_clamp : ∀ T : ℕ, dpSgdTradeOff (p T) σ T α = dpSgdTradeOff (p T) σ T (unitClamp α) :=
    fun T ↦ by
      simp only [dpSgdTradeOff_def]
      exact (tradeOffSymmHull_unitClamp _ α).symm
  simp_rw [hd_clamp]
  let α₀ : ℝ := unitClamp α
  have hα₀ : α₀ ∈ Set.Icc (0 : ℝ) 1 := unitClamp_mem_Icc α
  have hinv_lim : ∀ β ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun T : ℕ ↦ tradeOffInv (f T) β) atTop (𝓝 (gaussianTradeOff μ β)) := by
    intro β hβ
    rcases eq_or_lt_of_le hβ.2 with rfl | hβ_lt1
    · rw [gaussianTradeOff_apply_one]
      refine tendsto_const_nhds.congr fun T ↦ ?_
      refine le_antisymm ((hf_trade T).tradeOffInv.nonneg 1) ?_
      rw [(hf_trade T).tradeOffInv_le_iff ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩]
      exact (hf_trade T).le_one 0
    rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
    · rw [gaussianTradeOff_apply_zero]
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      let α₁ : ℝ := max (1 / 2) (1 - ε / 2)
      have hα₁_ioo : α₁ ∈ Set.Ioo 0 1 :=
        ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
          max_lt (by norm_num) (sub_lt_self 1 (half_pos hε))⟩
      have hG_pos : 0 < gaussianTradeOff μ α₁ := by
        rw [gaussianTradeOff_apply_of_mem_Ioo hμ.le hα₁_ioo]
        exact cdf_gaussianReal_pos 0 one_ne_zero _
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((hf_lim α₁).eventually (eventually_gt_nhds hG_pos))
      refine ⟨N, fun T hT ↦ ?_⟩
      have hinv_le1 : tradeOffInv (f T) 0 ≤ 1 := (hf_trade T).tradeOffInv.le_one 0
      have hgt : α₁ < tradeOffInv (f T) 0 := by
        by_contra! hle
        have := ((hf_trade T).tradeOffInv_le_iff ⟨hα₁_ioo.1.le, hα₁_ioo.2.le⟩
          ⟨le_rfl, zero_le_one⟩).mp hle
        linarith [hN T hT]
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)], by linarith⟩
    have hβ_ioo : β ∈ Set.Ioo 0 1 := ⟨hβ_pos, hβ_lt1⟩
    have hGβ_ioo : gaussianTradeOff μ β ∈ Set.Ioo 0 1 := by
      rw [gaussianTradeOff_apply_of_mem_Ioo hμ.le hβ_ioo]
      exact ⟨cdf_gaussianReal_pos 0 one_ne_zero _, cdf_gaussianReal_lt_one 0 one_ne_zero _⟩
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    let α₁ : ℝ := max 0 (gaussianTradeOff μ β - ε / 2)
    let α₂ : ℝ := min 1 (gaussianTradeOff μ β + ε / 2)
    have hα₁_icc : α₁ ∈ Set.Icc 0 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [hGβ_ioo.2])⟩
    have hα₂_icc : α₂ ∈ Set.Icc 0 1 :=
      ⟨le_min zero_le_one (by linarith [hGβ_ioo.1]), min_le_left _ _⟩
    have hα₁_lt : α₁ < gaussianTradeOff μ β := max_lt hGβ_ioo.1 (sub_lt_self _ (half_pos hε))
    have hα₂_gt : gaussianTradeOff μ β < α₂ :=
      lt_min hGβ_ioo.2 (lt_add_of_pos_right _ (half_pos hε))
    have hG₁_gt : β < gaussianTradeOff μ α₁ := by
      by_contra! hle
      have hgal : tradeOffInv (gaussianTradeOff μ) β ≤ α₁ :=
        (hg.tradeOffInv_le_iff hα₁_icc hβ).mpr hle
      rw [tradeOffInv_gaussianTradeOff] at hgal
      linarith
    have hG₂_lt : gaussianTradeOff μ α₂ < β := by
      have hGG : gaussianTradeOff μ (gaussianTradeOff μ β) ≤ β :=
        (hg.tradeOffInv_le_iff ⟨hGβ_ioo.1.le, hGβ_ioo.2.le⟩ hβ).mp
          (by rw [tradeOffInv_gaussianTradeOff])
      exact (strictAntiOn_gaussianTradeOff hμ
        ⟨hGβ_ioo.1.le, hGβ_ioo.2.le⟩ hα₂_icc hα₂_gt).trans_le hGG
    obtain ⟨N₁, hN₁⟩ :=
      eventually_atTop.mp ((hf_lim α₁).eventually (eventually_gt_nhds hG₁_gt))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((hf_lim α₂).eventually (eventually_le_nhds hG₂_lt))
    refine ⟨max N₁ N₂, fun T hT ↦ ?_⟩
    have hT1 : N₁ ≤ T := le_trans (le_max_left _ _) hT
    have hT2 : N₂ ≤ T := le_trans (le_max_right _ _) hT
    have hle : tradeOffInv (f T) β ≤ α₂ :=
      ((hf_trade T).tradeOffInv_le_iff hα₂_icc hβ).mpr (hN₂ T hT2)
    have hlt : α₁ < tradeOffInv (f T) β := by
      by_contra! h
      have := ((hf_trade T).tradeOffInv_le_iff hα₁_icc hβ).mp h
      linarith [hN₁ T hT1]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right (0 : ℝ) (gaussianTradeOff μ β - ε / 2)],
      by linarith [min_le_right (1 : ℝ) (gaussianTradeOff μ β + ε / 2)]⟩
  let g : ℕ → ℝ → ℝ := fun T y ↦ min (f T y) (tradeOffInv (f T) y)
  have hg_unif : ∀ ε > 0, ∀ᶠ T in atTop, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      gaussianTradeOff μ y - ε ≤ g T y := by
    intro ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    let N₁ : ℕ := N + 1
    have hN₁_pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr (Nat.succ_pos N)
    have hgrid : ∀ᶠ T in atTop, ∀ k : Fin (N₁ + 1),
        |g T ((k : ℝ) / N₁) - gaussianTradeOff μ ((k : ℝ) / N₁)| < ε / 2 := by
      refine eventually_all.mpr fun k ↦ ?_
      have hk_mem : ((k : ℝ) / N₁) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg k) hN₁_pos.le,
          div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)) hN₁_pos.le⟩
      have hgk :
          Tendsto (fun T ↦ g T ((k : ℝ) / N₁)) atTop (𝓝 (gaussianTradeOff μ ((k : ℝ) / N₁))) := by
        simpa [min_self] using (hf_lim ((k : ℝ) / N₁)).min (hinv_lim _ hk_mem)
      simpa only [Real.dist_eq] using
        eventually_atTop.mpr (Metric.tendsto_atTop.mp hgk (ε / 2) (half_pos hε))
    filter_upwards [hgrid] with T hT y hy
    have hg_anti : AntitoneOn (g T) (Set.Icc 0 1) := fun a ha b hb hab ↦
      min_le_min ((hf_trade T).antitoneOn ha hb hab)
        ((hf_trade T).tradeOffInv.antitoneOn ha hb hab)
    let k : ℕ := Nat.floor ((N₁ : ℝ) * y)
    let k' : ℕ := min (k + 1) N₁
    have hk'_lt : k' < N₁ + 1 := Nat.lt_succ_of_le (min_le_right _ _)
    have hk'_mem : ((k' : ℝ) / N₁) ∈ Set.Icc 0 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k') hN₁_pos.le,
        div_le_one_of_le₀ (Nat.cast_le.mpr (min_le_right _ _)) hN₁_pos.le⟩
    have hy_le_k' : y ≤ (k' : ℝ) / N₁ := by
      rw [le_div_iff₀ hN₁_pos]
      rcases eq_or_lt_of_le hy.2 with rfl | hy1
      · have hk_eq : k = N₁ := by
          dsimp only [k]
          rw [mul_one, Nat.floor_natCast]
        have hk'_eq : k' = N₁ := min_eq_right (by omega)
        rw [hk'_eq, one_mul]
      · have hk_lt : k < N₁ :=
          (Nat.floor_lt (mul_nonneg hN₁_pos.le hy.1)).mpr (by nlinarith)
        have : k' = k + 1 := min_eq_left hk_lt
        rw [this, Nat.cast_add, Nat.cast_one, mul_comm y]
        simpa [k, N₁] using (Nat.lt_floor_add_one ((N₁ : ℝ) * y)).le
    have hk'_dist : dist ((k' : ℝ) / N₁) y < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy_le_k')]
      have hk_floor : (k : ℝ) ≤ (N₁ : ℝ) * y := Nat.floor_le (mul_nonneg hN₁_pos.le hy.1)
      have hk'_le_k1 : (k' : ℝ) ≤ k + 1 := by exact_mod_cast min_le_left (k + 1) N₁
      calc (k' : ℝ) / N₁ - y ≤ ((N₁ : ℝ) * y + 1) / N₁ - y := by
            gcongr; linarith
        _ = 1 / ((N : ℝ) + 1) := by
            push_cast [N₁]
            field_simp [hN₁_pos.ne']
            ring
        _ < δ := hN
    have hGk' := huc _ hk'_mem _ hy hk'_dist
    have hgrid_k' := hT ⟨k', hk'_lt⟩
    rw [Real.dist_eq, abs_lt] at hGk'
    rw [abs_lt] at hgrid_k'
    have hg_mono := hg_anti hy hk'_mem hy_le_k'
    linarith
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hg_unif (ε / 2) (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((hf_lim α₀).eventually (eventually_lt_nhds (lt_add_of_pos_right _ hε)))
  refine ⟨max N₁ N₂, fun T hT ↦ ?_⟩
  have hT1 : N₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : N₂ ≤ T := le_trans (le_max_right _ _) hT
  have hup : dpSgdTradeOff (p T) σ T α₀ < gaussianTradeOff μ α₀ + ε := by
    rw [dpSgdTradeOff_def]
    exact (tradeOffSymmHull_le_left (hf_trade T) hα₀).trans_lt (hN₂ T hT2)
  have hlow : gaussianTradeOff μ α₀ - ε < dpSgdTradeOff (p T) σ T α₀ := by
    have hunif_T := hN₁ T hT1
    have hconj_le : ∀ x ∈ Set.Iic (0 : ℝ),
        tradeOffConj (g T) x ≤ tradeOffConj (gaussianTradeOff μ) x + ε / 2 := by
      intro x hx
      rw [tradeOffConj_def, tradeOffConj_def]
      refine csSup_le ⟨x * 0 - g T 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hG_le : x * y - gaussianTradeOff μ y ≤
          sSup ((fun y ↦ x * y - gaussianTradeOff μ y) '' Set.Icc 0 1) := by
        refine le_csSup ⟨0, ?_⟩ ⟨y, hy, rfl⟩
        rintro _ ⟨z, hz, rfl⟩
        have hxz : x * z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx hz.1
        linarith [hg.nonneg z]
      linarith [hunif_T y hy]
    have hG_eq : gaussianTradeOff μ α₀ = tradeOffSymmHull (gaussianTradeOff μ) α₀ := by
      rw [tradeOffSymmHull_gaussianTradeOff hμ.le]
    have hfT_bdd : BddAbove ((fun x ↦ x * α₀ - tradeOffConj (g T) x) '' Set.Iic 0) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hconj_lb : x * 0 - g T 0 ≤ tradeOffConj (g T) x := by
        rw [tradeOffConj_def]
        refine le_csSup ⟨1, ?_⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
        rintro _ ⟨z, hz, rfl⟩
        have : x * z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx hz.1
        have hg_nonneg : 0 ≤ g T z :=
          le_min ((hf_trade T).nonneg z) ((hf_trade T).tradeOffInv.nonneg z)
        linarith
      have hg0 : g T 0 ≤ 1 := (min_le_left _ _).trans ((hf_trade T).le_one 0)
      have hxα : x * α₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx hα₀.1
      linarith
    have hsSup_le :
        tradeOffSymmHull (gaussianTradeOff μ) α₀ ≤ dpSgdTradeOff (p T) σ T α₀ + ε / 2 := by
      rw [tradeOffSymmHull_def, dpSgdTradeOff_def, tradeOffSymmHull_def, unitClamp_of_mem_Icc hα₀]
      refine csSup_le ⟨0 * α₀ - _, ⟨0, le_rfl, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have hmin_G : (fun y ↦ min (gaussianTradeOff μ y) (tradeOffInv (gaussianTradeOff μ) y)) =
          gaussianTradeOff μ := by
        ext y; rw [tradeOffInv_gaussianTradeOff, min_self]
      rw [hmin_G]
      have hxT : x * α₀ - tradeOffConj (g T) x ≤
          sSup ((fun x ↦ x * α₀ - tradeOffConj (g T) x) '' Set.Iic 0) :=
        le_csSup hfT_bdd ⟨x, hx, rfl⟩
      linarith [hconj_le x hx]
    linarith [hG_eq]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end DPSGDCLTMain

end

end Papers.arxiv_2409_09558
