module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v1,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09498.LinearProcessCLT
public import Papers.arxiv_2409_09498.SampledCovarianceAsymptotics

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import PaperLib.Statistics.Dependence.Correlation
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Moments.Variance

/-!
# Critical Weights and Unconditional Variance Asymptotics ($\alpha = 1 - 2d$)

Formalizes cumulative weights $V_n = \sum_{h=1}^n b_h^{-\alpha}$, maximal slow-weight
negligibility (`\label{maxout}`), sampled autocovariance asymptotics (`\label{asymp1}`), and
unconditional variance growth in the critical non-summable regime (`arXiv:2409.09498`).

* `criticalWeightSum`, `criticalSlowWeight`
* `tendsto_criticalWeightSum_atTop`, `tendsto_max_criticalSlowWeight_div_zero`
* `tendsto_sampledLinearAutocov_div_rpow`, `tendsto_variance_sampledLinearSum_critical`
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_09498

/-! ### 1. Critical Weight Sums and Maximal Slow-Weight Negligibility (`\label{maxout}`) -/

section CriticalWeights

/-- Cumulative critical weight sum $V_n = \sum_{h = 1}^n b_h^{-\alpha}$. -/
@[expose] def criticalWeightSum (μ : Measure ℝ) (α : ℝ) (n : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 n, (renewalQuantile μ h) ^ (-α)

lemma criticalWeightSum_def (μ : Measure ℝ) (α : ℝ) (n : ℕ) :
    criticalWeightSum μ α n = ∑ h ∈ Finset.Icc 1 n, (renewalQuantile μ h) ^ (-α) := rfl

@[simp, grind =] lemma criticalWeightSum_apply (μ : Measure ℝ) (α : ℝ) (n : ℕ) :
    criticalWeightSum μ α n = ∑ h ∈ Finset.Icc 1 n, (renewalQuantile μ h) ^ (-α) := rfl

/-- Critical slow-weight sequence $g(h) = (h + 1) b_h^{-\alpha}$. -/
@[expose] def criticalSlowWeight (μ : Measure ℝ) (α : ℝ) (h : ℕ) : ℝ :=
  ((h : ℝ) + 1) * (renewalQuantile μ h) ^ (-α)

lemma criticalSlowWeight_def (μ : Measure ℝ) (α : ℝ) (h : ℕ) :
    criticalSlowWeight μ α h = ((h : ℝ) + 1) * (renewalQuantile μ h) ^ (-α) := rfl

@[simp, grind =] lemma criticalSlowWeight_apply (μ : Measure ℝ) (α : ℝ) (h : ℕ) :
    criticalSlowWeight μ α h = ((h : ℝ) + 1) * (renewalQuantile μ h) ^ (-α) := rfl

lemma renewalQuantile_nonneg_of_heavyTail {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hht : HasHeavyTail μ α ℓ) (h : ℕ) : 0 ≤ renewalQuantile μ h := by
  have := hht.isProbabilityMeasure
  rcases Nat.lt_trichotomy h 1 with h0 | rfl | h2
  · obtain rfl : h = 0 := by omega
    rw [renewalQuantile_def, Nat.cast_zero, inv_zero, sub_zero, genInvCdf_apply]
    have hemp : {x : ℝ | 1 ≤ cdf μ x} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hp := hht.measureReal_Ioi_pos x
      rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real] at hp
      linarith
    rw [hemp, Real.sInf_empty]
  · rw [renewalQuantile_def, (isCdf_cdf μ).genInvCdf_of_nonpos (by simp)]
  · exact (hht.renewalQuantile_pos h2).le

private lemma criticalWeightSum_eq_sum_range_succ (μ : Measure ℝ) (α : ℝ) (n : ℕ) :
    criticalWeightSum μ α n = ∑ h ∈ Finset.range n, (renewalQuantile μ (h + 1)) ^ (-α) := by
  rw [criticalWeightSum_apply]
  exact Finset.sum_bij (fun h _ ↦ h - 1)
    (fun h hh ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hh; omega))
    (fun h₁ hh₁ h₂ hh₂ h ↦ by rw [Finset.mem_Icc] at hh₁ hh₂; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
      by omega⟩)
    (fun h hh ↦ by rw [Finset.mem_Icc] at hh; congr 2; omega)

/-- Divergence $V_n = \sum_{h = 1}^n b_h^{-\alpha} \to \infty$ when $b_h^{-\alpha}$ is not
summable. -/
theorem tendsto_criticalWeightSum_atTop {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hht : HasHeavyTail μ α ℓ) (hnot : ¬ Summable (fun h : ℕ ↦ (renewalQuantile μ h) ^ (-α))) :
    Tendsto (criticalWeightSum μ α) atTop atTop := by
  have hnot_s : ¬ Summable (fun h : ℕ ↦ (renewalQuantile μ (h + 1)) ^ (-α)) :=
    fun h ↦ hnot ((summable_nat_add_iff 1).mp h)
  have hnn : ∀ h : ℕ, 0 ≤ (renewalQuantile μ (h + 1)) ^ (-α) := fun h ↦
    Real.rpow_nonneg (renewalQuantile_nonneg_of_heavyTail hht (h + 1)) _
  exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp hnot_s).congr
    fun n ↦ (criticalWeightSum_eq_sum_range_succ μ α n).symm

lemma antitoneOn_rpow_neg_renewalQuantile {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hht : HasHeavyTail μ α ℓ) :
    AntitoneOn (fun h : ℕ ↦ (renewalQuantile μ h) ^ (-α)) (Set.Ici 2) := fun m hm _ _ hmn ↦
  Real.rpow_le_rpow_of_nonpos (hht.renewalQuantile_pos (Set.mem_Ici.mp hm))
    (hht.monotoneOn_renewalQuantile (Set.mem_Ici.mpr (by have := Set.mem_Ici.mp hm; omega))
      (Set.mem_Ici.mpr (by have := Set.mem_Ici.mp hm; omega)) hmn) (neg_nonpos.mpr hht.alpha_pos.le)

private lemma monotone_realTailInv {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hht : HasHeavyTail μ α ℓ) : Monotone (realTailInv μ) := fun _ y hxy ↦ by
  have := hht.isProbabilityMeasure
  obtain ⟨n, hn⟩ := exists_nat_ge y
  have hne : {z : ℝ | 0 < z ∧ y ≤ (μ.real (Set.Ioi z))⁻¹}.Nonempty :=
    ⟨renewalQuantile μ (max 2 n), hht.renewalQuantile_pos (le_max_left _ _),
      (hn.trans (Nat.cast_le.mpr (le_max_right 2 n))).trans
        ((le_inv_comm₀ (by positivity : (0 : ℝ) < (max 2 n : ℕ))
          (hht.measureReal_Ioi_pos _)).mpr (hht.measureReal_Ioi_renewalQuantile_le (by omega)))⟩
  exact csInf_le_csInf ⟨0, fun _ hz ↦ hz.1.le⟩ hne fun z hz ↦ ⟨hz.1, hxy.trans hz.2⟩

lemma tendsto_rpow_neg_renewalQuantile_div_floor {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hht : HasHeavyTail μ α ℓ) {c : ℝ} (hc0 : 0 < c) :
    Tendsto (fun n : ℕ ↦
        (renewalQuantile μ ⌊c * (n : ℝ)⌋₊) ^ (-α) / (renewalQuantile μ n) ^ (-α))
      atTop (𝓝 c⁻¹) := by
  have hrv := hht.isRegularlyVarying_realTailInv; have hmono := monotone_realTailInv hht
  have h_b_ratio : Tendsto (fun n : ℕ ↦
      renewalQuantile μ ⌊c * (n : ℝ)⌋₊ / renewalQuantile μ n) atTop (𝓝 (c ^ (1 / α))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp
      (Real.continuousAt_rpow_const c (1 / α) (Or.inl hc0.ne')) (ε / 2) (half_pos hε)
    let δ : ℝ := min (c / 2) (min (δ₀ / 2) (ε / 2))
    have hδ : 0 < δ := lt_min (half_pos hc0) (lt_min (half_pos hδ₀) (half_pos hε))
    have hδ_lt : δ < δ₀ := (min_le_right _ _ |>.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀)
    have hc_lo_pos : 0 < c - δ := by linarith [min_le_left (c / 2) (min (δ₀ / 2) (ε / 2))]
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and
      ((((hrv.tendsto_div (add_pos hc0 hδ)).comp tendsto_natCast_atTop_atTop).eventually
        (Iio_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))).and
      ((((hrv.tendsto_div hc_lo_pos).comp tendsto_natCast_atTop_atTop).eventually
        (Ioi_mem_nhds (sub_lt_self _ (half_pos hε)))).and
      (((tendsto_nat_floor_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hc0)).eventually (eventually_ge_atTop 2)).and
      ((tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually (eventually_ge_atTop 1))))))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hn2, hhi, hlo, hfl2, hδn⟩ := hN n hn
    dsimp only [Function.comp_def, Function.comp_apply] at hfl2 hhi hlo
    have hb_pos : 0 < renewalQuantile μ n := hht.renewalQuantile_pos hn2
    have hq_le : renewalQuantile μ ⌊c * (n : ℝ)⌋₊ ≤ realTailInv μ ((c + δ) * (n : ℝ)) := by
      rw [← hht.realTailInv_eq_renewalQuantile hfl2]
      exact hmono ((Nat.floor_le (by positivity)).trans (by nlinarith))
    have hq_ge : realTailInv μ ((c - δ) * (n : ℝ)) ≤ renewalQuantile μ ⌊c * (n : ℝ)⌋₊ := by
      rw [← hht.realTailInv_eq_renewalQuantile hfl2]
      exact hmono (by linarith [Nat.lt_floor_add_one (c * (n : ℝ))])
    rw [hht.realTailInv_eq_renewalQuantile hn2] at hhi hlo
    have h_hi_pow : (c + δ) ^ (1 / α) - c ^ (1 / α) < ε / 2 := (le_abs_self _).trans_lt (by
      rw [← Real.dist_eq]
      exact hball (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact hδ_lt))
    have h_lo_pow : c ^ (1 / α) - (c - δ) ^ (1 / α) < ε / 2 := (le_abs_self _).trans_lt (by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact hball (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]; exact hδ_lt))
    have hdiv_le := (div_le_div_of_nonneg_right hq_le hb_pos.le).trans hhi.le
    have hdiv_ge := hlo.le.trans (div_le_div_of_nonneg_right hq_ge hb_pos.le)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hc_pow : (c ^ (1 / α)) ^ (-α) = c⁻¹ := by
    rw [← Real.rpow_mul hc0.le, show (1 / α) * -α = -1 by field_simp [hht.alpha_pos.ne'],
      Real.rpow_neg_one]
  have hcont := (Real.continuousAt_rpow_const (c ^ (1 / α)) (-α)
    (Or.inl (Real.rpow_pos_of_pos hc0 _).ne')).tendsto.comp h_b_ratio
  rw [hc_pow] at hcont
  refine hcont.congr' ((eventually_ge_atTop 2).and ((tendsto_nat_floor_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc0)).eventually (eventually_ge_atTop 2)) |>.mono
    fun n ⟨hn2, hfl2⟩ ↦ ?_)
  dsimp only [Function.comp_def] at hfl2 ⊢
  rw [Real.div_rpow (hht.renewalQuantile_pos hfl2).le (hht.renewalQuantile_pos hn2).le]

private lemma tendsto_criticalSlowWeight_div_zero {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hht : HasHeavyTail μ α ℓ)
    (hnot : ¬ Summable (fun h : ℕ ↦ (renewalQuantile μ h) ^ (-α))) :
    Tendsto (fun n : ℕ ↦ criticalSlowWeight μ α n / criticalWeightSum μ α n) atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun h ↦ (renewalQuantile μ h) ^ (-α)
  have hf_nn : ∀ h : ℕ, 0 ≤ f h := fun h ↦
    Real.rpow_nonneg (renewalQuantile_nonneg_of_heavyTail hht h) _
  have hf_anti := antitoneOn_rpow_neg_renewalQuantile hht
  have hV_top := tendsto_criticalWeightSum_atTop hht hnot
  have hnf_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) * f n) / criticalWeightSum μ α n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
    have hK_pos : 1 ≤ K := Nat.pos_of_ne_zero fun h0 ↦ by
      simp only [h0, Nat.cast_zero] at hK; linarith [show 0 < 4 / ε by positivity]
    have h_fl_div : ∀ c : ℝ, 0 < c →
        Tendsto (fun n : ℕ ↦ (⌊c * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 c) := fun c hc ↦ by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
          simpa using (tendsto_const_nhds (x := c)).sub
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
        tendsto_const_nhds
        (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
          have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          rw [le_div_iff₀ hn0, sub_mul, inv_mul_cancel₀ hn0.ne']
          linarith [Nat.lt_floor_add_one (c * (n : ℝ))])
        (eventually_ge_atTop 1 |>.mono fun n _ ↦
          div_le_of_le_mul₀ (Nat.cast_nonneg n) hc.le (Nat.floor_le (by positivity)))
    have h_j_lim : ∀ j : ℕ, Tendsto (fun n : ℕ ↦
        (((⌊(n : ℝ) / (2 : ℝ) ^ j⌋₊ : ℝ) - (⌊(n : ℝ) / (2 : ℝ) ^ (j + 1)⌋₊ : ℝ)) / n) *
          (f ⌊(n : ℝ) / (2 : ℝ) ^ j⌋₊ / f n)) atTop (𝓝 (1 / 2 : ℝ)) := fun j ↦ by
      have hc1 : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := inv_pos.mpr (pow_pos zero_lt_two j)
      have hc2 : (0 : ℝ) < ((2 : ℝ) ^ (j + 1))⁻¹ := inv_pos.mpr (pow_pos zero_lt_two (j + 1))
      have h1 : Tendsto (fun n : ℕ ↦
          ((⌊((2 : ℝ) ^ j)⁻¹ * (n : ℝ)⌋₊ : ℝ) - (⌊((2 : ℝ) ^ (j + 1))⁻¹ * (n : ℝ)⌋₊ : ℝ)) / n)
          atTop (𝓝 ((2 : ℝ)⁻¹ ^ (j + 1))) := by
        rw [← show ((2 : ℝ) ^ j)⁻¹ - ((2 : ℝ) ^ (j + 1))⁻¹ = (2 : ℝ)⁻¹ ^ (j + 1) by
          rw [pow_succ', mul_inv, inv_pow]; ring]
        exact ((h_fl_div _ hc1).sub (h_fl_div _ hc2)).congr fun n ↦ by ring
      have h2 := tendsto_rpow_neg_renewalQuantile_div_floor hht hc1; rw [inv_inv] at h2
      have hlim_eq : (2 : ℝ)⁻¹ ^ (j + 1) * (2 : ℝ) ^ j = 1 / 2 := by
        rw [pow_succ', mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero j two_ne_zero), mul_one,
          one_div]
      rw [← hlim_eq]
      exact (h1.mul h2).congr fun n ↦ by simp only [f, inv_mul_eq_div]
    have hsum_lim : ∀ m : ℕ, Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range m,
          (((⌊(n : ℝ) / (2 : ℝ) ^ j⌋₊ : ℝ) - (⌊(n : ℝ) / (2 : ℝ) ^ (j + 1)⌋₊ : ℝ)) / n) *
            (f ⌊(n : ℝ) / (2 : ℝ) ^ j⌋₊ / f n)) atTop (𝓝 ((m : ℝ) / 2)) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show ((m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 + 1 / 2 by push_cast; ring]
        simp_rw [Finset.sum_range_succ]; exact ih.add (h_j_lim m)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((hsum_lim K).eventually
      (Ioi_mem_nhds (show (K : ℝ) / 4 < (K : ℝ) / 2 by
        linarith [show (1 : ℝ) ≤ K by exact_mod_cast hK_pos])))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hV_top.eventually (eventually_gt_atTop 0))
    refine ⟨max N₁ (max N₂ (2 ^ (K + 2))), fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
    have hn_pow : 2 ^ (K + 2) ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hV_pos : 0 < criticalWeightSum μ α n :=
      hN₂ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.one_le_two_pow.trans hn_pow)
    have hf_n_pos : 0 < f n := Real.rpow_pos_of_pos
      (hht.renewalQuantile_pos ((Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ 1 ≤ _).trans
        hn_pow)) _
    let B : ℕ → Finset ℕ := fun j ↦
      Finset.Ioc ⌊(n : ℝ) / (2 : ℝ) ^ (j + 1)⌋₊ ⌊(n : ℝ) / (2 : ℝ) ^ j⌋₊
    have h_fl_ge2 : ∀ j ∈ Finset.range (K + 1), 2 ≤ ⌊(n : ℝ) / (2 : ℝ) ^ j⌋₊ := fun j hj ↦ by
      rw [Finset.mem_range] at hj; refine Nat.le_floor ?_
      rw [le_div_iff₀ (pow_pos zero_lt_two j)]
      calc (2 : ℝ) * (2 : ℝ) ^ j = ((2 ^ (j + 1) : ℕ) : ℝ) := by push_cast; ring
        _ ≤ n := by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega) :
            2 ^ (j + 1) ≤ _).trans hn_pow
    have h_disj : Set.PairwiseDisjoint (↑(Finset.range K)) B := fun i _ j _ hij ↦ by
      have hm : ∀ {u v : ℕ}, u < v → Disjoint (B v) (B u) := fun {u v} huv ↦
        Finset.Ioc_disjoint_Ioc_of_le (Nat.floor_mono (div_le_div_of_nonneg_left hn_pos.le
          (pow_pos zero_lt_two (u + 1)) (pow_le_pow_right₀ one_le_two (by omega))))
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (hm hlt).symm
      · exact hm hgt
    have hV_ge_bi : ∑ j ∈ Finset.range K, ∑ h ∈ B j, f h ≤ criticalWeightSum μ α n := by
      rw [← Finset.sum_biUnion h_disj, criticalWeightSum_apply]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh ↦ ?_) (fun h _ _ ↦ hf_nn h)
      obtain ⟨j, hj, hmem⟩ := Finset.mem_biUnion.mp hh
      rw [Finset.mem_range] at hj; rw [Finset.mem_Ioc] at hmem
      have hlo := h_fl_ge2 (j + 1) (Finset.mem_range.mpr (by omega))
      have hhi : ⌊(n : ℝ) / (2 : ℝ) ^ j⌋₊ ≤ n :=
        Nat.floor_le_of_le (div_le_self hn_pos.le (one_le_pow₀ one_le_two))
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hV_div_ge : (K : ℝ) / 4 < criticalWeightSum μ α n / ((n : ℝ) * f n) := by
      refine (hN₁ n hn1).trans_le ?_
      rw [le_div_iff₀ (mul_pos hn_pos hf_n_pos), Finset.sum_mul]
      refine (Finset.sum_le_sum fun j hj ↦ ?_).trans hV_ge_bi
      rw [Finset.mem_range] at hj
      have h_fl_mono : ⌊(n : ℝ) / (2 : ℝ) ^ (j + 1)⌋₊ ≤ ⌊(n : ℝ) / (2 : ℝ) ^ j⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_left hn_pos.le (pow_pos zero_lt_two j)
          (pow_le_pow_right₀ one_le_two (Nat.le_succ j)))
      have heq_t : (((⌊(n : ℝ) / (2 : ℝ) ^ j⌋₊ : ℝ) - (⌊(n : ℝ) / (2 : ℝ) ^ (j + 1)⌋₊ : ℝ)) / n) *
          (f ⌊(n : ℝ) / (2 : ℝ) ^ j⌋₊ / f n) * ((n : ℝ) * f n) =
          ((B j).card : ℝ) * f ⌊(n : ℝ) / (2 : ℝ) ^ j⌋₊ := by
        rw [Nat.card_Ioc, Nat.cast_sub h_fl_mono]; field_simp [hn_pos.ne', hf_n_pos.ne']
      rw [heq_t, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun h hh ↦ hf_anti
        (Set.mem_Ici.mpr (le_trans (h_fl_ge2 (j + 1) (Finset.mem_range.mpr (by omega)))
          (Finset.mem_Ioc.mp hh).1.le))
        (Set.mem_Ici.mpr (h_fl_ge2 j (Finset.mem_range.mpr (by omega)))) (Finset.mem_Ioc.mp hh).2
    have h_eps_lt : ε⁻¹ < (K : ℝ) / 4 := by
      rw [inv_eq_one_div, lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), div_mul_eq_mul_div,
        div_lt_iff₀ hε]
      linarith [(div_lt_iff₀ hε).mp hK]
    have hprod := mul_lt_mul_of_pos_right (h_eps_lt.trans hV_div_ge)
      (div_pos (mul_pos hn_pos hf_n_pos) hV_pos)
    rw [show criticalWeightSum μ α n / ((n : ℝ) * f n) *
        (((n : ℝ) * f n) / criticalWeightSum μ α n) = 1 by
      field_simp [hV_pos.ne', hn_pos.ne', hf_n_pos.ne']] at hprod
    have hratio_lt := mul_lt_mul_of_pos_left hprod hε
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at hratio_lt
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (mul_nonneg hn_pos.le (hf_nn n)) hV_pos.le)]
  have h1_lim : Tendsto (fun n : ℕ ↦ f n / criticalWeightSum μ α n) atTop (𝓝 0) :=
    squeeze_zero_norm' (eventually_ge_atTop 1 |>.and (hV_top.eventually (eventually_gt_atTop 0))
      |>.mono fun n ⟨hn, hV⟩ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hf_nn n) hV.le)]
        exact div_le_div_of_nonneg_right
          (le_mul_of_one_le_left (hf_nn n) (by exact_mod_cast hn)) hV.le) hnf_lim
  simpa only [add_zero] using (hnf_lim.add h1_lim).congr fun n ↦ by
    rw [criticalSlowWeight_apply, add_mul, one_mul, add_div]

/-- Negligibility of the maximal slow weight (`\label{maxout}`, `subsampling.tex:581`):
$\max_{1 \le h \le n} g(h) / V_n \to 0$ as $n \to \infty$, where $g(h) = (h + 1) b_h^{-\alpha}$ and
$V_n = \sum_{h = 1}^n b_h^{-\alpha}$. -/
theorem tendsto_max_criticalSlowWeight_div_zero {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hht : HasHeavyTail μ α ℓ)
    (hnot : ¬ Summable (fun h : ℕ ↦ (renewalQuantile μ h) ^ (-α))) :
    Tendsto (fun n : ℕ ↦
        (if h : 1 ≤ n then
          (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr h) (criticalSlowWeight μ α)
        else 0) / criticalWeightSum μ α n)
      atTop (𝓝 0) := by
  have hmono_V : Monotone (criticalWeightSum μ α) := fun _ _ hmn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn) fun h _ _ ↦
      Real.rpow_nonneg (renewalQuantile_nonneg_of_heavyTail hht h) _
  have hV_top := tendsto_criticalWeightSum_atTop hht hnot
  have hg_nn : ∀ h : ℕ, 0 ≤ criticalSlowWeight μ α h := fun h ↦
    mul_nonneg (by positivity) (Real.rpow_nonneg (renewalQuantile_nonneg_of_heavyTail hht h) _)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (((tendsto_criticalSlowWeight_div_zero hht hnot).eventually (Metric.ball_mem_nhds 0 hε)).and
      (eventually_ge_atTop 1))
  let M₀ : ℝ := (Finset.Icc 1 (max 1 N₀)).sup'
    (Finset.nonempty_Icc.mpr (le_max_left 1 N₀)) (criticalSlowWeight μ α)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_const_nhds (x := M₀)).div_atTop hV_top |>.eventually (Iio_mem_nhds hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hV_top.eventually (eventually_gt_atTop 0))
  refine ⟨max (max 1 N₀) (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans ((le_max_left _ _).trans hn)
  have hV_pos : 0 < criticalWeightSum μ α n :=
    hN₂ n ((le_max_right N₁ N₂).trans ((le_max_right _ _).trans hn))
  have hM₀_div : M₀ / criticalWeightSum μ α n < ε :=
    hN₁ n ((le_max_left N₁ N₂).trans ((le_max_right _ _).trans hn))
  rw [dite_eq_left hn1, Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
    ((hg_nn 1).trans (Finset.le_sup' (criticalSlowWeight μ α) (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩)))
    hV_pos.le), div_lt_iff₀ hV_pos]
  refine (Finset.sup'_lt_iff (Finset.nonempty_Icc.mpr hn1)).mpr fun h hh ↦ ?_
  rw [Finset.mem_Icc] at hh
  by_cases hle : h ≤ max 1 N₀
  · exact (Finset.le_sup' (criticalSlowWeight μ α)
      (Finset.mem_Icc.mpr ⟨hh.1, hle⟩)).trans_lt ((div_lt_iff₀ hV_pos).mp hM₀_div)
  · have hVh_pos : 0 < criticalWeightSum μ α h := by
      rw [criticalWeightSum_apply]
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos (hht.renewalQuantile_pos le_rfl) _)
        (Finset.single_le_sum (fun k _ ↦ Real.rpow_nonneg
          (renewalQuantile_nonneg_of_heavyTail hht k) _)
          (Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩))
    have hball := (hN₀ h (by omega)).1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hg_nn h) hVh_pos.le)] at hball
    nlinarith [(div_lt_iff₀ hVh_pos).mp hball, hmono_V hh.2]

end CriticalWeights

/-! ### 2. Unconditional Variance Asymptotics (`\label{asymp1}`) -/

section CriticalAsymptotics

private lemma isWeaklyStationary_linearProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_mem : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0) :
    IsWeaklyStationary (linearProcess a ε) P := by
  refine ⟨memLp_two_linearProcess ha.summable_sq hε_indep hε_ident hε_mem hε_mean,
    fun t ↦ by
      rw [integral_linearProcess_eq_zero ha.summable_sq hε_indep hε_ident hε_mem hε_mean t,
        integral_linearProcess_eq_zero ha.summable_sq hε_indep hε_ident hε_mem hε_mean 0],
    fun t s ↦ ?_⟩
  rw [covariance_linearProcess_eq ha.summable_sq hε_indep hε_ident hε_mem hε_mean t s,
    covariance_linearProcess_eq ha.summable_sq hε_indep hε_ident hε_mem hε_mean (t - s) 0,
    zero_sub, neg_sub]

private lemma autocovariance_linearProcess_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_mem : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    {σSq : ℝ} (hε_var : Var[ε 0; P] = σSq) (h : ℤ) :
    autocovariance (linearProcess a ε) P h = linearAutocov a σSq h := by
  rw [autocovariance_apply,
    covariance_linearProcess_eq ha.summable_sq hε_indep hε_ident hε_mem hε_mean h 0,
    hε_var, zero_sub, linearAutocov_neg]

lemma rpow_neg_alpha_limit_pos {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    let α : ℝ := 1 - 2 * d
    0 < Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
        (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d))) := by
  intro α
  have hα0 : 0 < α := by dsimp only [α]; linarith
  exact mul_pos (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by dsimp only [α]; linarith)) _)
    (div_pos (Real.Gamma_pos_of_pos (div_pos (by linarith) hα0))
      (mul_pos hα0 (Real.Gamma_pos_of_pos (by linarith))))

/-- Asymptotics of the sampled autocovariance in the critical regime $\alpha = 1 - 2d$
(`subsampling.tex:560-563`, `\label{asymp1}`):
$\sigma_Y(h) / b_h^{-(1 - 2d)} \to
\tilde{C}_d \Gamma(1 - \alpha)^{-1} \mathbb{E}(L_1^{-\alpha}) > 0$. -/
theorem tendsto_sampledLinearAutocov_div_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_mem : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_indep : iIndepFun τ P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) {ℓ : ℝ → ℝ}
    (hht : HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) (1 - 2 * d) ℓ) :
    let α : ℝ := 1 - 2 * d
    let μ := P.map (fun ω ↦ (τ 0 ω : ℝ))
    let L_lim : ℝ := surgailisCoeff σSq d C_d * Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
      (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d)))
    Tendsto (fun h : ℕ ↦ sampledLinearAutocov P a σSq τ (h : ℤ) /
        (renewalQuantile μ h) ^ (-α))
      atTop (𝓝 L_lim) := by
  intro α μ L_lim
  have hX := isWeaklyStationary_linearProcess ha hε_indep hε_ident hε_mem hε_mean
  have hσ_eq : autocovariance (linearProcess a ε) P = linearAutocov a σSq :=
    funext (autocovariance_linearProcess_eq ha hε_indep hε_ident hε_mem hε_mean hε_var)
  have hasymp : Tendsto (fun h : ℕ ↦
      autocovariance (linearProcess a ε) P (h : ℤ) / (h : ℝ) ^ (2 * d - 1))
      atTop (𝓝 (surgailisCoeff σSq d C_d)) := by
    simpa only [hσ_eq] using tendsto_linearAutocov_div_rpow ha σSq
  have hlim := tendsto_sampledDiscAutocov_of_lt_one hX ha.1 ha.2.1
    (surgailisCoeff_pos hσ ha.1 ha.2.1 ha.2.2.1) hasymp
    hτ_indep hτ_meas hτ_ident hht (by dsimp only [α]; linarith [ha.1] : α < 1)
  refine hlim.congr fun h ↦ ?_
  dsimp only [μ]
  simp only [hσ_eq, sampledDiscAutocov_apply, sampledLinearAutocov_apply, Int.natAbs_natCast,
    show -(α : ℝ) = 2 * d - 1 by dsimp only [α]; ring]

private lemma sum_fejer_symm (g : ℤ → ℝ) (hg : ∀ j, g (-j) = g j) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1), ((n : ℝ) - |j|) * g j =
      (n : ℝ) * g 0 + 2 * ∑ h ∈ Finset.Icc 1 (n - 1), ((n : ℝ) - (h : ℝ)) * g (h : ℤ) := by
  rw [show Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1) =
      insert 0 (Finset.Icc (-((n : ℤ) - 1)) (-1) ∪ Finset.Icc 1 ((n : ℤ) - 1)) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega,
    Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_Icc]; omega),
    Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_Icc] at hj1 hj2; omega)]
  have hneg : ∑ j ∈ Finset.Icc (-((n : ℤ) - 1)) (-1), ((n : ℝ) - |j|) * g j =
      ∑ j ∈ Finset.Icc (1 : ℤ) ((n : ℤ) - 1), ((n : ℝ) - |j|) * g j :=
    Finset.sum_bij (fun j _ ↦ -j) (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨-j, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega), by omega⟩)
      (fun j _ ↦ by simp only [abs_neg, hg])
  have hpos : ∑ j ∈ Finset.Icc (1 : ℤ) ((n : ℤ) - 1), ((n : ℝ) - |j|) * g j =
      ∑ h ∈ Finset.Icc 1 (n - 1), ((n : ℝ) - (h : ℝ)) * g (h : ℤ) :=
    Finset.sum_bij (fun j _ ↦ j.toNat) (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun h hh ↦ ⟨(h : ℤ), Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hh; omega), by simp⟩)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; have hj_nn : 0 ≤ j := by omega
        rw [abs_of_nonneg hj_nn, show ((j.toNat : ℕ) : ℝ) = (j : ℝ) by
          exact_mod_cast Int.toNat_of_nonneg hj_nn, Int.toNat_of_nonneg hj_nn])
  rw [hneg, hpos, abs_zero, Int.cast_zero, sub_zero, two_mul]

/-- Unconditional variance asymptotics in the critical non-summable regime
(`subsampling.tex:573-577`): $\mathrm{Var}(\sum_{k = 1}^n Y_k) / (n V_n) \to 2 L_{\lim} > 0$. -/
theorem tendsto_variance_sampledLinearSum_critical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_meas : ∀ j : ℤ, Measurable (ε j))
    (hε_mem : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_indep : iIndepFun τ P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P)
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P) {ℓ : ℝ → ℝ}
    (hht : HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) (1 - 2 * d) ℓ)
    (hnot : ¬ Summable (fun h : ℕ ↦
      (renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ)) h) ^ (-(1 - 2 * d)))) :
    let α : ℝ := 1 - 2 * d
    let μ := P.map (fun ω ↦ (τ 0 ω : ℝ))
    let L_lim : ℝ := surgailisCoeff σSq d C_d * Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
      (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d)))
    Tendsto (fun n : ℕ ↦ Var[sampledLinearSum a ε τ n; P] / ((n : ℝ) * criticalWeightSum μ α n))
      atTop (𝓝 (2 * L_lim)) := by
  intro α μ L_lim
  have hV_top := tendsto_criticalWeightSum_atTop hht hnot
  have hσ_lim := tendsto_sampledLinearAutocov_div_rpow ha hε_indep hε_ident hε_mem hε_mean hσ
    hε_var hτ_indep hτ_meas hτ_ident hht
  have hmax_zero := tendsto_max_criticalSlowWeight_div_zero hht hnot
  let w : ℕ → ℝ := fun k ↦ (renewalQuantile μ (k + 1)) ^ (-α)
  let u : ℕ → ℝ := fun k ↦ sampledLinearAutocov P a σSq τ ((k + 1 : ℕ) : ℤ) / w k
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k ↦
    Real.rpow_nonneg (renewalQuantile_nonneg_of_heavyTail hht (k + 1)) _
  have hriesz := ((hσ_lim.comp (tendsto_add_atTop_nat 1)).congr (fun _ ↦ rfl) :
    Tendsto u atTop (𝓝 L_lim)).rieszMean hw_nn
    (hV_top.congr fun n ↦ criticalWeightSum_eq_sum_range_succ μ α n)
  have hw_zero : w 0 = 0 := by
    rw [show w 0 = (renewalQuantile μ 1) ^ (-α) from rfl, renewalQuantile_def,
      (isCdf_cdf μ).genInvCdf_of_nonpos (by simp),
      Real.zero_rpow (neg_ne_zero.mpr (by linarith [ha.1, ha.2.1]))]
  have hriesz_shift : Tendsto (fun n : ℕ ↦
      (∑ h ∈ Finset.Icc 1 (n - 1), sampledLinearAutocov P a σSq τ (h : ℤ)) /
        criticalWeightSum μ α n) atTop (𝓝 L_lim) := by
    have hriesz_m : Tendsto (fun n : ℕ ↦
        (∑ h ∈ Finset.Icc 1 (n - 1), sampledLinearAutocov P a σSq τ (h : ℤ)) /
          criticalWeightSum μ α (n - 1)) atTop (𝓝 L_lim) := by
      have hadd := (hriesz.comp (tendsto_sub_atTop_nat 1)).add
        ((tendsto_const_nhds (x := sampledLinearAutocov P a σSq τ 1)).div_atTop
          (hV_top.comp (tendsto_sub_atTop_nat 1)))
      rw [add_zero] at hadd
      refine hadd.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
      have hm_eq : ∑ k ∈ Finset.range (n - 1), w k * u k =
          (∑ h ∈ Finset.Icc 1 (n - 1), sampledLinearAutocov P a σSq τ (h : ℤ)) -
            sampledLinearAutocov P a σSq τ 1 := by
        rw [Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ n - 1),
          hw_zero, zero_mul, zero_add]
        have h_eq : ∑ k ∈ Finset.Ico 1 (n - 1), w k * u k =
            ∑ h ∈ Finset.Icc 2 (n - 1), sampledLinearAutocov P a σSq τ (h : ℤ) :=
          Finset.sum_bij (fun k _ ↦ k + 1)
            (fun k hk ↦ by rw [Finset.mem_Ico] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun _ _ _ _ h ↦ by omega)
            (fun h hh ↦ ⟨h - 1, Finset.mem_Ico.mpr
              (by rw [Finset.mem_Icc] at hh; omega), by rw [Finset.mem_Icc] at hh; omega⟩)
            (fun k hk ↦ by
              rw [Finset.mem_Ico] at hk
              have hw_pos : 0 < w k := Real.rpow_pos_of_pos (hht.renewalQuantile_pos (by omega)) _
              dsimp only [u]; rw [mul_div_cancel₀ _ hw_pos.ne'])
        rw [h_eq, show Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) by
          ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
        ring_nf
      dsimp only [Function.comp_def]; rw [Filter.rieszMean_def]
      simp_rw [smul_eq_mul]
      rw [← criticalWeightSum_eq_sum_range_succ, hm_eq, inv_mul_eq_div, sub_div, sub_add_cancel]
    have hV_ratio : Tendsto (fun n : ℕ ↦
        criticalWeightSum μ α (n - 1) / criticalWeightSum μ α n) atTop (𝓝 1) := by
      have h_last : Tendsto (fun n : ℕ ↦
          (renewalQuantile μ n) ^ (-α) / criticalWeightSum μ α n) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (tendsto_criticalSlowWeight_div_zero hht hnot)
        filter_upwards [eventually_ge_atTop 1, hV_top.eventually (eventually_gt_atTop 0)]
          with n _ hVn
        have hf_nn := Real.rpow_nonneg (renewalQuantile_nonneg_of_heavyTail hht n) (-α)
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hf_nn hVn.le), criticalSlowWeight_apply]
        exact div_le_div_of_nonneg_right
          (le_mul_of_one_le_left hf_nn (by linarith [Nat.cast_nonneg (α := ℝ) n])) hVn.le
      refine (tendsto_const_nhds (x := (1 : ℝ)).sub h_last).congr'
        ((eventually_ge_atTop 1).and (hV_top.eventually (eventually_gt_atTop 0))
          |>.mono fun n ⟨_, hVn⟩ ↦ ?_) |>.trans (by rw [sub_zero])
      have hsplit : criticalWeightSum μ α n =
          criticalWeightSum μ α (n - 1) + (renewalQuantile μ n) ^ (-α) := by
        rw [criticalWeightSum_eq_sum_range_succ, criticalWeightSum_eq_sum_range_succ,
          show n = (n - 1) + 1 by omega, Finset.sum_range_succ, ← show n = (n - 1) + 1 by omega]
      rw [← div_self hVn.ne', ← sub_div, hsplit, add_sub_cancel_right, ← hsplit]
    simpa only [mul_one] using (hriesz_m.mul hV_ratio).congr'
      ((hV_top.comp (tendsto_sub_atTop_nat 1)).eventually (eventually_gt_atTop 0) |>.mono
        fun n hVn1 ↦ by dsimp only [Function.comp_def] at hVn1 ⊢; rw [div_mul_div_cancel₀ hVn1.ne'])
  have hfejer_zero : Tendsto (fun n : ℕ ↦
      (∑ h ∈ Finset.Icc 1 (n - 1), ((h : ℝ) / n) * sampledLinearAutocov P a σSq τ (h : ℤ)) /
        criticalWeightSum μ α n) atTop (𝓝 0) := by
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (hσ_lim.eventually (Metric.ball_mem_nhds L_lim zero_lt_one))
    let M : ℕ := max 2 M₀
    let C₀ : ℝ := (M : ℝ) * ∑ h ∈ Finset.Icc 1 M, |sampledLinearAutocov P a σSq τ (h : ℤ)|
    have h_dom : Tendsto (fun n : ℕ ↦ C₀ / ((n : ℝ) * criticalWeightSum μ α n) +
        (|L_lim| + 1) * ((if h : 1 ≤ n then (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr h)
          (criticalSlowWeight μ α) else 0) / criticalWeightSum μ α n)) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (tendsto_const_nhds (x := C₀).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hV_top)).add
        (hmax_zero.const_mul (|L_lim| + 1))
    refine squeeze_zero_norm' ?_ h_dom
    filter_upwards [eventually_ge_atTop 1, hV_top.eventually (eventually_gt_atTop 0)] with n hn1 hVn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let S_max : ℝ :=
      (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn1) (criticalSlowWeight μ α)
    have hS_nn : 0 ≤ S_max := le_trans (mul_nonneg (by positivity)
      (Real.rpow_nonneg (renewalQuantile_nonneg_of_heavyTail hht 1) _))
      (Finset.le_sup' (criticalSlowWeight μ α) (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩))
    have hsum_bd : ∑ h ∈ Finset.Icc 1 (n - 1),
          ((h : ℝ) / n) * |sampledLinearAutocov P a σSq τ (h : ℤ)| ≤
        C₀ / n + (|L_lim| + 1) * S_max := by
      have hterm : ∀ h ∈ Finset.Icc 1 (n - 1),
          ((h : ℝ) / n) * |sampledLinearAutocov P a σSq τ (h : ℤ)| ≤
            (if h ≤ M then ((M : ℝ) / n) * |sampledLinearAutocov P a σSq τ (h : ℤ)| else 0) +
              (|L_lim| + 1) * S_max / n := fun h hh ↦ by
        rw [Finset.mem_Icc] at hh
        split_ifs with hle
        · have hhM := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hn_pos.le)
            (abs_nonneg (sampledLinearAutocov P a σSq τ (h : ℤ)))
          linarith [div_nonneg (mul_nonneg (by positivity : 0 ≤ |L_lim| + 1) hS_nn) hn_pos.le]
        · rw [zero_add]
          have hq_pos : 0 < (renewalQuantile μ h) ^ (-α) :=
            Real.rpow_pos_of_pos (hht.renewalQuantile_pos ((le_max_left 2 M₀).trans (by omega))) _
          have hball := Real.dist_eq _ _ ▸ hM₀ h ((le_max_right 2 M₀).trans (by omega))
          have h_abs_le : |sampledLinearAutocov P a σSq τ (h : ℤ)| ≤
              (|L_lim| + 1) * (renewalQuantile μ h) ^ (-α) := by
            have hsub := abs_sub_abs_le_abs_sub
              (sampledLinearAutocov P a σSq τ (h : ℤ) / (renewalQuantile μ h) ^ (-α)) L_lim
            have h1 : |sampledLinearAutocov P a σSq τ (h : ℤ) / (renewalQuantile μ h) ^ (-α)| ≤
                |L_lim| + 1 := by linarith
            rwa [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos] at h1
          have hh_le_S : (h : ℝ) * (renewalQuantile μ h) ^ (-α) ≤ S_max :=
            (mul_le_mul_of_nonneg_right (by linarith) hq_pos.le).trans
              (Finset.le_sup' (criticalSlowWeight μ α) (Finset.mem_Icc.mpr ⟨hh.1, by omega⟩))
          calc ((h : ℝ) / n) * |sampledLinearAutocov P a σSq τ (h : ℤ)|
              ≤ ((h : ℝ) / n) * ((|L_lim| + 1) * (renewalQuantile μ h) ^ (-α)) :=
                mul_le_mul_of_nonneg_left h_abs_le (div_nonneg (Nat.cast_nonneg h) hn_pos.le)
            _ = (|L_lim| + 1) * ((h : ℝ) * (renewalQuantile μ h) ^ (-α)) / n := by ring
            _ ≤ (|L_lim| + 1) * S_max / n :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hh_le_S (by positivity)) hn_pos.le
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ← Finset.sum_filter]
      refine add_le_add ?_ ?_
      · refine (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh ↦ by
            rw [Finset.mem_filter, Finset.mem_Icc] at hh
            exact Finset.mem_Icc.mpr ⟨hh.1.1, hh.2⟩) fun _ _ _ ↦ by positivity).trans_eq ?_
        rw [← Finset.mul_sum]; dsimp only [C₀]; ring
      · have hcard : (((n - 1 + 1 - 1 : ℕ) : ℝ)) ≤ n := by
          rw [Nat.sub_add_cancel hn1]; exact_mod_cast Nat.sub_le n 1
        calc (((n - 1 + 1 - 1 : ℕ) : ℝ)) * ((|L_lim| + 1) * S_max / n)
            ≤ (n : ℝ) * ((|L_lim| + 1) * S_max / n) :=
              mul_le_mul_of_nonneg_right hcard (div_nonneg (mul_nonneg (by positivity) hS_nn)
                hn_pos.le)
          _ = (|L_lim| + 1) * S_max := by field_simp [hn_pos.ne']
    have hsum_abs : |∑ h ∈ Finset.Icc 1 (n - 1),
          ((h : ℝ) / n) * sampledLinearAutocov P a σSq τ (h : ℤ)| ≤
        ∑ h ∈ Finset.Icc 1 (n - 1),
          ((h : ℝ) / n) * |sampledLinearAutocov P a σSq τ (h : ℤ)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun h _ ↦ by
        rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg h) hn_pos.le)])
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hVn]
    refine (div_le_div_of_nonneg_right (hsum_abs.trans hsum_bd) hVn.le).trans_eq ?_
    rw [dite_eq_left hn1]; ring
  have hcomb := ((tendsto_const_nhds (x := linearAutocov a σSq 0)).div_atTop hV_top).add
    ((hriesz_shift.sub hfejer_zero).const_mul 2)
  rw [zero_add, sub_zero] at hcomb
  refine hcomb.congr' (eventually_ge_atTop 1 |>.mono fun n hn1 ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hvar_eq := variance_sampledLinearSum_eq_sum_sampledLinearAutocov ha.summable_sq hε_indep
    hε_ident hε_meas hε_mem hε_mean hτ_indep hτ_ident hτ_meas hτε n
  rw [hε_var] at hvar_eq
  change _ = Var[sampledLinearSum a ε τ n; P] / ((n : ℝ) * criticalWeightSum μ α n)
  rw [hvar_eq, sum_sum_eq_fejer _ n,
    sum_fejer_symm _ (sampledLinearAutocov_neg P a σSq τ) hn1]
  have hlag0 : sampledLinearAutocov P a σSq τ 0 = linearAutocov a σSq 0 := by
    simp [sampledLinearAutocov_apply]
  have hsum_diff : ∑ h ∈ Finset.Icc 1 (n - 1),
        ((n : ℝ) - (h : ℝ)) * sampledLinearAutocov P a σSq τ (h : ℤ) =
      (n : ℝ) * ((∑ h ∈ Finset.Icc 1 (n - 1), sampledLinearAutocov P a σSq τ (h : ℤ)) -
        ∑ h ∈ Finset.Icc 1 (n - 1), ((h : ℝ) / n) * sampledLinearAutocov P a σSq τ (h : ℤ)) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun h _ ↦ by field_simp [hn_pos.ne']
  rw [hlag0, hsum_diff]; dsimp only [μ, α]; field_simp [hn_pos.ne']

end CriticalAsymptotics

end Papers.arxiv_2409_09498

end
