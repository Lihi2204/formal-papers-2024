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

public import Papers.arxiv_2409_09498.VarianceRatioCriticalCov

import PaperLib.Statistics.Dependence.Correlation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Moments.Variance

/-!
# Critical Non-Summable Heavy-Tail Variance Ratio Convergence (`\label{conditional2}`)

Formalizes uniform block-sum variance decay (`\label{uniform_kk}`) and convergence in
probability $R_n(T) \xrightarrow{P} 1$ in the critical non-summable boundary regime
$\alpha = 1 - 2d$, $\sum_{h=1}^\infty b_h^{-\alpha} = \infty$ (`arXiv:2409.09498`).

* `tendsto_max_var_criticalBlockSum_zero`
* `tendstoInMeasure_condVarRatio_critical_nonsummable`
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_09498

section CriticalBlockVariance

private lemma finset_sum_abs_union_le {ι : Type*} [DecidableEq ι] (A B : Finset ι) (g : ι → ℝ) :
    ∑ p ∈ A ∪ B, |g p| ≤ (∑ p ∈ A, |g p|) + ∑ p ∈ B, |g p| := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun p ↦ |g p|)
  have hi : 0 ≤ ∑ p ∈ A ∩ B, |g p| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith

private lemma finset_sum_sq_split_upper (K_cov : ℕ → ℕ → ℝ) (S : Finset ℕ) (m : ℕ) (ε₀ : ℝ)
    (hε0_le1 : ε₀ ≤ 1) :
    let P_all := S ×ˢ S
    let R0 := P_all.filter fun p : ℕ × ℕ ↦ p.1 ≤ m ∨ p.2 ≤ m
    let R2 := P_all.filter fun p : ℕ × ℕ ↦
      m < p.1 ∧ m < p.2 ∧ ε₀ * (max p.1 p.2 : ℝ) ≤ (min p.1 p.2 : ℝ)
    let R1a := P_all.filter fun p : ℕ × ℕ ↦ m < p.1 ∧ m < p.2 ∧ (p.1 : ℝ) < ε₀ * (p.2 : ℝ)
    let R1b := P_all.filter fun p : ℕ × ℕ ↦ m < p.1 ∧ m < p.2 ∧ (p.2 : ℝ) < ε₀ * (p.1 : ℝ)
    ∑ h₁ ∈ S, ∑ h₂ ∈ S, K_cov h₁ h₂ ≤
      (∑ p ∈ R0, |K_cov p.1 p.2|) + (∑ p ∈ R2, |K_cov p.1 p.2|) +
        (∑ p ∈ R1a, K_cov p.1 p.2) + (∑ p ∈ R1b, K_cov p.1 p.2) := by
  intro P_all R0 R2 R1a R1b
  rw [← Finset.sum_product']
  have hle_pt : ∀ p ∈ P_all, K_cov p.1 p.2 ≤
      (if p ∈ R0 then |K_cov p.1 p.2| else 0) + (if p ∈ R2 then |K_cov p.1 p.2| else 0) +
        (if p ∈ R1a then K_cov p.1 p.2 else 0) + (if p ∈ R1b then K_cov p.1 p.2 else 0) :=
    fun p hp ↦ by
      by_cases h0 : p ∈ R0
      · have hn0 : p ∉ R2 ∧ p ∉ R1a ∧ p ∉ R1b := by
          simp only [R0, R2, R1a, R1b, Finset.mem_filter] at h0 ⊢; omega
        simp [h0, hn0.1, hn0.2.1, hn0.2.2, le_abs_self]
      · have hp_gt : m < p.1 ∧ m < p.2 := by
          simp only [R0, Finset.mem_filter, not_and, not_or, not_le] at h0; exact h0 hp
        by_cases h2 : p ∈ R2
        · have hn2 : p ∉ R1a ∧ p ∉ R1b := by
            simp only [R2, R1a, R1b, Finset.mem_filter] at h2 ⊢
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · have hε_pos : 0 < ε₀ := by
                have hp1 : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (by omega)
                have hp2 : (0 : ℝ) < p.2 := Nat.cast_pos.mpr (by omega)
                nlinarith [h.2.2.2]
              have hm1 := mul_le_mul_of_nonneg_left (le_max_right (p.1 : ℝ) p.2) hε_pos.le
              linarith [h2.2.2.2, h.2.2.2, hm1, min_le_left (p.1 : ℝ) p.2]
            · have hε_pos : 0 < ε₀ := by
                have hp1 : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (by omega)
                have hp2 : (0 : ℝ) < p.2 := Nat.cast_pos.mpr (by omega)
                nlinarith [h.2.2.2]
              have hm1 := mul_le_mul_of_nonneg_left (le_max_left (p.1 : ℝ) p.2) hε_pos.le
              linarith [h2.2.2.2, h.2.2.2, hm1, min_le_right (p.1 : ℝ) p.2]
          simp [h0, h2, hn2.1, hn2.2, le_abs_self]
        · have h2n : min (p.1 : ℝ) (p.2 : ℝ) < ε₀ * max (p.1 : ℝ) (p.2 : ℝ) := by
            simp only [R2, Finset.mem_filter, not_and, not_le] at h2
            exact h2 hp hp_gt.1 hp_gt.2
          rcases le_total p.1 p.2 with h12 | h21
          · have h1a : p ∈ R1a := Finset.mem_filter.mpr ⟨hp, hp_gt.1, hp_gt.2, by
              rwa [max_eq_right (Nat.cast_le.mpr h12), min_eq_left (Nat.cast_le.mpr h12)] at h2n⟩
            have hnb : p ∉ R1b := fun hb ↦ by
              simp only [R1a, R1b, Finset.mem_filter] at h1a hb
              linarith [h1a.2.2.2, hb.2.2.2, (by exact_mod_cast h12 : (p.1 : ℝ) ≤ p.2),
                mul_le_of_le_one_left (Nat.cast_nonneg p.1) hε0_le1]
            simp [h0, h2, h1a, hnb]
          · have h1b : p ∈ R1b := Finset.mem_filter.mpr ⟨hp, hp_gt.1, hp_gt.2, by
              rwa [max_eq_left (Nat.cast_le.mpr h21), min_eq_right (Nat.cast_le.mpr h21)] at h2n⟩
            have hna : p ∉ R1a := fun ha' ↦ by
              simp only [R1a, R1b, Finset.mem_filter] at ha' h1b
              linarith [ha'.2.2.2, h1b.2.2.2, (by exact_mod_cast h21 : (p.2 : ℝ) ≤ p.1),
                mul_le_of_le_one_left (Nat.cast_nonneg p.2) hε0_le1]
            simp [h0, h2, hna, h1b]
  refine (Finset.sum_le_sum hle_pt).trans ?_
  have hs0 : (∑ p ∈ P_all, if p ∈ R0 then |K_cov p.1 p.2| else 0) = ∑ p ∈ R0, |K_cov p.1 p.2| := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  have hs2 : (∑ p ∈ P_all, if p ∈ R2 then |K_cov p.1 p.2| else 0) = ∑ p ∈ R2, |K_cov p.1 p.2| := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  have hs1a : (∑ p ∈ P_all, if p ∈ R1a then K_cov p.1 p.2 else 0) = ∑ p ∈ R1a, K_cov p.1 p.2 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  have hs1b : (∑ p ∈ P_all, if p ∈ R1b then K_cov p.1 p.2 else 0) = ∑ p ∈ R1b, K_cov p.1 p.2 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  simp only [Finset.sum_add_distrib, hs0, hs2, hs1a, hs1b]; exact le_rfl

/-- Uniform convergence of block-sum variances (`\label{uniform_kk}`, `subsampling.tex:588-675`):
$\max_{0 \le k < n} \mathrm{Var}(Z'_{n, k}) \to 0$ as $n \to \infty$ in the critical non-summable
regime $\alpha = 1 - 2d$ with $\sum_{h = 1}^\infty b_h^{-\alpha} = \infty$. -/
theorem tendsto_max_var_criticalBlockSum_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_mem : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_indep : iIndepFun τ P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_pos : ∀ i ω, 1 ≤ τ i ω)
    {ℓ : ℝ → ℝ} (hht : HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) (1 - 2 * d) ℓ)
    (hnot : ¬ Summable (fun h : ℕ ↦
      (renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ)) h) ^ (-(1 - 2 * d)))) :
    let α : ℝ := 1 - 2 * d
    let μ := P.map (fun ω ↦ (τ 0 ω : ℝ))
    Tendsto (fun n : ℕ ↦
        if h : 1 ≤ n then
          (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
            (fun k ↦ Var[criticalBlockSum a σSq τ μ α n k; P])
        else 0)
      atTop (𝓝 0) := by
  intro α μ
  let f : ℕ → ℝ := fun h ↦ (renewalQuantile μ h) ^ (-α)
  let V := criticalWeightSum μ α
  let C_tilde : ℝ := surgailisCoeff σSq d C_d
  let L₀ : ℝ := Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
    (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d)))
  have hC_pos : 0 < C_tilde := surgailisCoeff_pos hσ ha.1 ha.2.1 ha.2.2.1
  have hL₀_pos : 0 < L₀ := rpow_neg_alpha_limit_pos ha.1 ha.2.1
  have hf_nn : ∀ h, 0 ≤ f h :=
    fun h ↦ Real.rpow_nonneg (renewalQuantile_nonneg_of_heavyTail hht h) _
  have hV_top := tendsto_criticalWeightSum_atTop hht hnot
  have hmax_zero := tendsto_max_criticalSlowWeight_div_zero hht hnot
  obtain ⟨⟨C₁, hC₁_pos, hbd₁⟩, ⟨C₂, hC₂_pos, hbd₂⟩⟩ :=
    exists_bound_integral_abs_sq_linearAutocov ha hσ.le hτ_indep hτ_meas hτ_ident hht
  obtain ⟨m_pos, _, hm_pos⟩ := eventually_linearAutocov_pos ha hσ
  have hC_ratio := tendsto_linearAutocov_div_add_one_rpow ha σSq
  have hL_ratio := tendsto_integral_rpow_neg_renewalTime_div ha hε_indep hε_ident hε_mem
    hε_mean hσ hε_var hτ_indep hτ_meas hτ_ident hτ_pos hht
  have hσ0_nn : 0 ≤ linearAutocov a σSq 0 := by
    rw [linearAutocov_zero]; exact mul_nonneg hσ.le (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hL_pos : 0 < C_tilde * L₀ := mul_pos hC_pos hL₀_pos
  rw [Metric.tendsto_atTop]; intro δ hδ
  let M_coef : ℝ := 4 * (C_tilde * L₀) * C₁ + 1
  have hM_pos : 0 < M_coef := by positivity
  let ε₀ : ℝ := min (1 / 4) (δ / (64 * M_coef))
  let η : ℝ := min (1 / 16) (δ / (64 * M_coef))
  have hε0_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have h1ε_pos : 0 < 1 - ε₀ := by linarith [min_le_left (1 / 4 : ℝ) (δ / (64 * M_coef))]
  obtain ⟨H₁, hH₁⟩ := eventually_atTop.mp
    (hC_ratio.eventually (Metric.ball_mem_nhds C_tilde (mul_pos hη_pos hC_pos)))
  obtain ⟨H₂, hH₂⟩ := eventually_atTop.mp
    (hL_ratio.eventually (Metric.ball_mem_nhds L₀ (mul_pos hη_pos hL₀_pos)))
  obtain ⟨H₃, hH₃⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_renewalQuantile_div_floor hht h1ε_pos).eventually
      (Metric.ball_mem_nhds (1 - ε₀)⁻¹ (mul_pos hη_pos (inv_pos.mpr h1ε_pos))))
  let H₀ : ℕ := max 2 (max m_pos (max H₁ (max H₂ H₃)))
  let m_seq : ℕ → ℕ := fun n ↦ max 2 ⌊Real.sqrt (V n)⌋₊
  have hm_top : Tendsto m_seq atTop atTop := tendsto_atTop_mono (fun n ↦ le_max_right 2 _)
    (tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp hV_top))
  have hm_div_V : Tendsto (fun n : ℕ ↦ (m_seq n : ℝ) / V n) atTop (𝓝 0) := by
    have hsqrt_div : Tendsto (fun n : ℕ ↦ Real.sqrt (V n) / V n) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hV_top)).congr'
        ((hV_top.eventually (eventually_gt_atTop 0)).mono fun n hVn ↦ by
          dsimp only [Function.comp_def]
          calc (Real.sqrt (V n))⁻¹ = Real.sqrt (V n) / (Real.sqrt (V n) * Real.sqrt (V n)) := by
                field_simp [(Real.sqrt_pos.mpr hVn).ne']
            _ = Real.sqrt (V n) / V n := by rw [Real.mul_self_sqrt hVn.le])
    refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun n _ ↦
        div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun h _ ↦ hf_nn h)⟩)
      (hV_top.eventually (eventually_gt_atTop 0) |>.mono fun n hVn ↦ by
        have hcast : (m_seq n : ℝ) ≤ 2 + Real.sqrt (V n) := by
          dsimp only [m_seq]
          rcases le_or_gt ⌊Real.sqrt (V n)⌋₊ 2 with hle | hgt
          · rw [max_eq_left hle]; norm_num
          · rw [max_eq_right hgt.le]; linarith [Nat.floor_le (Real.sqrt_nonneg (V n))]
        exact (div_le_div_of_nonneg_right hcast hVn.le).trans_eq (add_div _ _ _))
      (by simpa only [add_zero] using (tendsto_const_nhds.div_atTop hV_top).add hsqrt_div)
  let C_reg0 : ℝ := 4 * linearAutocov a σSq 0 * (linearAutocov a σSq 0 + C₁ + 1) + 1
  let C_reg2 : ℝ := 4 * C₂ / ε₀ + 1
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    ((hV_top.eventually (eventually_ge_atTop 1)).and
    ((hm_div_V.eventually (Iio_mem_nhds (by positivity : 0 < δ / (4 * C_reg0)))).and
    ((hmax_zero.eventually (Iio_mem_nhds (by positivity : 0 < δ / (4 * C_reg2)))).and
    (((tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp hm_top).const_mul_atTop
      h1ε_pos)).eventually (eventually_ge_atTop (max 2 (max H₂ H₃)))).and
    (hm_top.eventually (eventually_ge_atTop H₀)))))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hV1, hmV_lt, hmax_lt, hfl_H0, hm_H0⟩ := hN n hn
  have hVn_pos : 0 < V n := lt_of_lt_of_le zero_lt_one hV1
  rw [dite_eq_left hn1, Real.dist_eq, sub_zero, abs_of_nonneg
    (le_trans (variance_nonneg _ _) (Finset.le_sup'
      (fun k ↦ Var[criticalBlockSum a σSq τ μ α n k; P]) (Finset.mem_range.mpr hn1)))]
  refine (Finset.sup'_lt_iff _).mpr fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [variance_criticalBlockSum_eq ha.summable_sq hσ.le hτ_indep hτ_meas hτ_ident μ α n k]
  let M : ℕ := n - 1 - k; have hMn : M ≤ n := by omega
  let m : ℕ := m_seq n
  let S_max : ℝ := (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn1) (criticalSlowWeight μ α)
  have hS_nn : 0 ≤ S_max := le_trans (mul_nonneg (by positivity) (hf_nn 1))
    (Finset.le_sup' (criticalSlowWeight μ α) (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩))
  have hm_ge2 : 2 ≤ m := hm_H0.trans' (le_max_left _ _)
  let K_cov : ℕ → ℕ → ℝ := fun h₁ h₂ ↦
    cov[fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ),
      fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h₂ ω : ℤ); P]
  have hK_symm : ∀ h₁ h₂, K_cov h₁ h₂ = K_cov h₂ h₁ := fun h₁ h₂ ↦ covariance_comm _ _
  let S := Finset.Icc 1 M; let P_all := S ×ˢ S
  let R0 := P_all.filter fun p : ℕ × ℕ ↦ p.1 ≤ m ∨ p.2 ≤ m
  let R2 := P_all.filter fun p : ℕ × ℕ ↦
    m < p.1 ∧ m < p.2 ∧ ε₀ * (max p.1 p.2 : ℝ) ≤ (min p.1 p.2 : ℝ)
  let R1a := P_all.filter fun p : ℕ × ℕ ↦ m < p.1 ∧ m < p.2 ∧ (p.1 : ℝ) < ε₀ * (p.2 : ℝ)
  let R1b := P_all.filter fun p : ℕ × ℕ ↦ m < p.1 ∧ m < p.2 ∧ (p.2 : ℝ) < ε₀ * (p.1 : ℝ)
  have hsum_split := finset_sum_sq_split_upper K_cov S m ε₀
    ((min_le_left (1 / 4 : ℝ) (δ / (64 * M_coef))).trans (by norm_num))
  have h1_sum : ∑ h ∈ Finset.Icc 1 n, ∫ ω, |linearAutocov a σSq (linearRenewalTime τ h ω : ℤ)| ∂P ≤
      linearAutocov a σSq 0 + C₁ * V n := by
    rw [show Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) by
        ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    refine add_le_add ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (integrable_const _) (ae_of_all _ fun _ ↦
          abs_linearAutocov_le ha.summable_sq hσ.le _)).trans (by simp)) ?_
    refine (Finset.sum_le_sum fun h hh ↦ (hbd₁ h (Finset.mem_Icc.mp hh).1).trans_eq (by
      rw [show 2 * d - 1 = -α by dsimp [α]; ring])).trans ?_
    rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hC₁_pos.le
    dsimp only [V]; rw [criticalWeightSum_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun h hh ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega,
        (Finset.mem_Icc.mp hh).2⟩) fun h _ _ ↦ hf_nn h
  have hR0_bd : ∑ p ∈ R0, |K_cov p.1 p.2| ≤ C_reg0 * (m : ℝ) * V n := by
    let Sn := Finset.Icc 1 n
    have hsub : R0 ⊆ (Finset.Icc 1 m ×ˢ Sn) ∪ (Sn ×ˢ Finset.Icc 1 m) := fun p hp ↦ by
      simp only [R0, P_all, S, Sn, Finset.mem_filter, Finset.mem_union, Finset.mem_product,
        Finset.mem_Icc] at hp ⊢
      exact hp.2.elim (fun h1 ↦ Or.inl ⟨⟨hp.1.1.1, h1⟩, hp.1.2.1, hp.1.2.2.trans hMn⟩)
        (fun h2 ↦ Or.inr ⟨⟨hp.1.1.1, hp.1.1.2.trans hMn⟩, hp.1.2.1, h2⟩)
    have hbd_half : ∑ p ∈ Finset.Icc 1 m ×ˢ Sn, |K_cov p.1 p.2| ≤
        2 * linearAutocov a σSq 0 * (m : ℝ) * (linearAutocov a σSq 0 + C₁ * V n) := by
      rw [Finset.sum_product]
      calc ∑ h₁ ∈ Finset.Icc 1 m, ∑ h₂ ∈ Sn, |K_cov h₁ h₂|
          ≤ ∑ h₁ ∈ Finset.Icc 1 m, ∑ h₂ ∈ Sn,
              2 * linearAutocov a σSq 0 *
                ∫ ω, |linearAutocov a σSq (linearRenewalTime τ h₂ ω : ℤ)| ∂P :=
            Finset.sum_le_sum fun h₁ _ ↦ Finset.sum_le_sum fun h₂ _ ↦
              critical_cov_bd_0 ha.summable_sq hσ.le hτ_meas h₁ h₂
        _ = (m : ℝ) * (2 * linearAutocov a σSq 0 *
              ∑ h₂ ∈ Sn, ∫ ω, |linearAutocov a σSq (linearRenewalTime τ h₂ ω : ℤ)| ∂P) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Finset.mul_sum]
            simp only [Finset.mul_sum]
        _ ≤ (m : ℝ) * (2 * linearAutocov a σSq 0 * (linearAutocov a σSq 0 + C₁ * V n)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1_sum (by positivity))
              (Nat.cast_nonneg _)
        _ = 2 * linearAutocov a σSq 0 * (m : ℝ) * (linearAutocov a σSq 0 + C₁ * V n) := by ring
    have hbd_half2 : ∑ p ∈ Sn ×ˢ Finset.Icc 1 m, |K_cov p.1 p.2| ≤
        2 * linearAutocov a σSq 0 * (m : ℝ) * (linearAutocov a σSq 0 + C₁ * V n) := by
      rw [Finset.sum_product_right]
      calc ∑ h₂ ∈ Finset.Icc 1 m, ∑ h₁ ∈ Sn, |K_cov h₁ h₂|
          = ∑ h₂ ∈ Finset.Icc 1 m, ∑ h₁ ∈ Sn, |K_cov h₂ h₁| :=
            Finset.sum_congr rfl fun h₂ _ ↦ Finset.sum_congr rfl fun h₁ _ ↦ by rw [hK_symm]
        _ ≤ _ := by rw [← Finset.sum_product']; exact hbd_half
    have h1 : linearAutocov a σSq 0 + C₁ * V n ≤ (linearAutocov a σSq 0 + C₁ + 1) * V n := by
      have := mul_le_mul_of_nonneg_left hV1 hσ0_nn; linarith
    have h2 : 4 * linearAutocov a σSq 0 * (m : ℝ) * (linearAutocov a σSq 0 + C₁ * V n) ≤
        4 * linearAutocov a σSq 0 * (m : ℝ) * ((linearAutocov a σSq 0 + C₁ + 1) * V n) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg zero_le_four hσ0_nn)
        (Nat.cast_nonneg (α := ℝ) m))
    have h3 : 4 * linearAutocov a σSq 0 * (linearAutocov a σSq 0 + C₁ + 1) ≤ C_reg0 := by
      dsimp only [C_reg0]; linarith
    have hsum4 : 4 * linearAutocov a σSq 0 * (m : ℝ) * (linearAutocov a σSq 0 + C₁ * V n) ≤
        C_reg0 * (m : ℝ) * V n := by
      have hmul := mul_le_mul_of_nonneg_right h3
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hVn_pos.le)
      linarith
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans
      (((finset_sum_abs_union_le _ _ _).trans (add_le_add hbd_half hbd_half2)).trans
        ((by linarith : _ ≤ 4 * linearAutocov a σSq 0 * (m : ℝ) *
          (linearAutocov a σSq 0 + C₁ * V n)).trans hsum4))
  have hR2_bd : ∑ p ∈ R2, |K_cov p.1 p.2| ≤ C_reg2 * S_max * V n := by
    let R2a := R2.filter fun p : ℕ × ℕ ↦ p.1 ≤ p.2
    let R2b := R2.filter fun p : ℕ × ℕ ↦ p.2 ≤ p.1
    have hK_cs : ∀ h₁ ≥ 2, ∀ h₂ ≥ 2, |K_cov h₁ h₂| ≤ 2 * C₂ * f h₁ * f h₂ :=
      fun h₁ hh₁ h₂ hh₂ ↦
        critical_cov_bd_cs ha.summable_sq hσ.le hτ_meas hht hC₂_pos.le hbd₂ hh₁ hh₂
    have hV_eq : ∑ h ∈ Finset.Icc 1 n, f h = V n := rfl
    have hg_le : ∀ h ∈ Finset.Icc 1 n, criticalSlowWeight μ α h ≤ S_max :=
      fun h hh ↦ Finset.le_sup' (criticalSlowWeight μ α) hh
    have hR2a_bd : ∑ p ∈ R2a, |K_cov p.1 p.2| ≤ (2 * C₂ / ε₀) * S_max * V n := by
      refine critical_R2a_bound K_cov f (V n) (criticalSlowWeight μ α) hC₂_pos.le hε0_pos hS_nn
        hf_nn hm_ge2 hMn hV_eq (criticalSlowWeight_apply μ α) hg_le hK_cs R2a fun p hp ↦ ?_
      have hp1 := Finset.mem_filter.mp hp; have hp2 := Finset.mem_filter.mp hp1.1
      have hpp := Finset.mem_product.mp hp2.1
      refine ⟨hpp.1, hpp.2, hp2.2.1, hp1.2, ?_⟩
      have hle := hp2.2.2.2
      rwa [max_eq_right (Nat.cast_le.mpr hp1.2), min_eq_left (Nat.cast_le.mpr hp1.2)] at hle
    have hR2b_bd : ∑ p ∈ R2b, |K_cov p.1 p.2| ≤ (2 * C₂ / ε₀) * S_max * V n := by
      have hswap_bd : ∑ p ∈ R2b.map ⟨Prod.swap, Prod.swap_injective⟩, |K_cov p.1 p.2| ≤
          (2 * C₂ / ε₀) * S_max * V n := by
        refine critical_R2a_bound K_cov f (V n) (criticalSlowWeight μ α) hC₂_pos.le hε0_pos hS_nn
          hf_nn hm_ge2 hMn hV_eq (criticalSlowWeight_apply μ α) hg_le hK_cs _ fun q hq ↦ ?_
        rcases Finset.mem_map.mp hq with ⟨p, hp, rfl⟩
        have hp1 := Finset.mem_filter.mp hp; have hp2 := Finset.mem_filter.mp hp1.1
        have hpp := Finset.mem_product.mp hp2.1
        refine ⟨hpp.2, hpp.1, hp2.2.2.1, hp1.2, ?_⟩
        have hle := hp2.2.2.2
        rwa [max_eq_left (Nat.cast_le.mpr hp1.2), min_eq_right (Nat.cast_le.mpr hp1.2)] at hle
      calc ∑ p ∈ R2b, |K_cov p.1 p.2|
          = ∑ q ∈ R2b.map ⟨Prod.swap, Prod.swap_injective⟩, |K_cov q.1 q.2| := by
            rw [Finset.sum_map]; exact Finset.sum_congr rfl fun p _ ↦ by simp [hK_symm]
        _ ≤ _ := hswap_bd
    have hR2_sub : R2 ⊆ R2a ∪ R2b := fun p hp ↦
      (le_total p.1 p.2).elim (fun h12 ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h12⟩))
        (fun h21 ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h21⟩))
    calc ∑ p ∈ R2, |K_cov p.1 p.2|
        ≤ ∑ p ∈ R2a ∪ R2b, |K_cov p.1 p.2| :=
          Finset.sum_le_sum_of_subset_of_nonneg hR2_sub fun _ _ _ ↦ abs_nonneg _
      _ ≤ (∑ p ∈ R2a, |K_cov p.1 p.2|) + (∑ p ∈ R2b, |K_cov p.1 p.2|) :=
          finset_sum_abs_union_le R2a R2b (fun p ↦ K_cov p.1 p.2)
      _ ≤ (4 * C₂ / ε₀) * S_max * V n := by
          linarith [show (4 * C₂ / ε₀) * S_max * V n =
            (2 * C₂ / ε₀) * S_max * V n + (2 * C₂ / ε₀) * S_max * V n by ring]
      _ ≤ C_reg2 * S_max * V n := by
          dsimp only [C_reg2]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hS_nn)
            hVn_pos.le
  let C_err : ℝ := (1 + η) ^ 3 * (1 - ε₀)⁻¹ - (1 - η) ^ 2
  obtain ⟨hCerr_nn, hCerr_lt⟩ := critical_C_err_bound hδ hM_pos
  have hR1_half : ∀ R : Finset (ℕ × ℕ),
      (∀ p ∈ R, p.1 ∈ S ∧ p.2 ∈ S ∧ m < p.1 ∧ (p.1 : ℝ) < ε₀ * (p.2 : ℝ)) →
      ∑ p ∈ R, K_cov p.1 p.2 ≤ C_err * (C_tilde * L₀) * C₁ * V n ^ 2 := fun R hR ↦ by
    have hsub1 : R ⊆ Finset.Icc 2 n ×ˢ Finset.Icc 1 n := fun p hp ↦ by
      obtain ⟨hp1, hp2, hm1, _⟩ := hR p hp
      rw [Finset.mem_Icc] at hp1 hp2
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm_ge2.trans hm1.le, hp1.2.trans hMn⟩,
        Finset.mem_Icc.mpr ⟨hp2.1, hp2.2.trans hMn⟩⟩
    have hm_mpos : m_pos ≤ m := hm_H0.trans' ((le_max_left _ _).trans (le_max_right _ _))
    have hm_H1 : H₁ ≤ m := hm_H0.trans' ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
    have hm_H2 : H₂ ≤ m := hm_H0.trans' ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    have hm_H3 : H₃ ≤ m := hm_H0.trans' ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    have hle_pt : ∀ p ∈ R, K_cov p.1 p.2 ≤ C_err * (C_tilde * L₀) *
        (∫ ω, |linearAutocov a σSq (linearRenewalTime τ p.1 ω : ℤ)| ∂P) * f p.2 := fun p hp ↦
      critical_cov_regI ha.summable_sq hσ ha.2.1 hC_pos hL₀_pos (min_le_left _ _)
        (le_min (by norm_num) (by positivity)) (min_le_left _ _)
        hτ_indep hτ_meas hτ_ident hτ_pos hht hm_mpos hm_H1 hm_H2 hm_H3 hm_ge2 hfl_H0 hm_pos hH₁ hH₂
        hH₃ (hR p hp).2.2.1 (hR p hp).2.2.2
    calc ∑ p ∈ R, K_cov p.1 p.2
        ≤ ∑ p ∈ R, C_err * (C_tilde * L₀) *
            (∫ ω, |linearAutocov a σSq (linearRenewalTime τ p.1 ω : ℤ)| ∂P) * f p.2 :=
          Finset.sum_le_sum hle_pt
      _ ≤ ∑ p ∈ Finset.Icc 2 n ×ˢ Finset.Icc 1 n, C_err * (C_tilde * L₀) *
            (∫ ω, |linearAutocov a σSq (linearRenewalTime τ p.1 ω : ℤ)| ∂P) * f p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦
            mul_nonneg (mul_nonneg (mul_nonneg hCerr_nn hL_pos.le) (integral_nonneg fun _ ↦
              abs_nonneg _)) (hf_nn _)
      _ = C_err * (C_tilde * L₀) *
            (∑ h₁ ∈ Finset.Icc 2 n,
              ∫ ω, |linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ)| ∂P) *
            (∑ h₂ ∈ Finset.Icc 1 n, f h₂) := by
          rw [Finset.sum_product]; simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ C_err * (C_tilde * L₀) * (C₁ * V n) * V n := by
          have h1 : ∑ h₁ ∈ Finset.Icc 2 n,
                ∫ ω, |linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ)| ∂P ≤ C₁ * V n := by
            refine (Finset.sum_le_sum fun h₁ hh₁ ↦ (hbd₁ h₁ (Finset.mem_Icc.mp hh₁).1).trans_eq
              (by rw [show 2 * d - 1 = -α by dsimp [α]; ring])).trans ?_
            rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hC₁_pos.le
            dsimp only [V]; rw [criticalWeightSum_apply]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun h hh ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega,
                (Finset.mem_Icc.mp hh).2⟩) fun h _ _ ↦ hf_nn h
          have h2 : ∑ h₂ ∈ Finset.Icc 1 n, f h₂ = V n := rfl
          rw [h2]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (mul_nonneg hCerr_nn hL_pos.le)) hVn_pos.le
      _ = C_err * (C_tilde * L₀) * C₁ * V n ^ 2 := by ring
  have hR1a_bd : ∑ p ∈ R1a, K_cov p.1 p.2 ≤ C_err * (C_tilde * L₀) * C₁ * V n ^ 2 :=
    hR1_half R1a fun p hp ↦ by
      have hp' := Finset.mem_filter.mp hp; have hpp := Finset.mem_product.mp hp'.1
      exact ⟨hpp.1, hpp.2, hp'.2.1, hp'.2.2.2⟩
  have hR1b_bd : ∑ p ∈ R1b, K_cov p.1 p.2 ≤ C_err * (C_tilde * L₀) * C₁ * V n ^ 2 := by
    rw [show ∑ p ∈ R1b, K_cov p.1 p.2 =
        ∑ q ∈ R1b.map ⟨Prod.swap, Prod.swap_injective⟩, K_cov q.1 q.2 by
      rw [Finset.sum_map]; exact Finset.sum_congr rfl fun p _ ↦ hK_symm p.1 p.2]
    refine hR1_half _ fun q hq ↦ ?_
    rcases Finset.mem_map.mp hq with ⟨p, hp, rfl⟩
    have hp' := Finset.mem_filter.mp hp; have hpp := Finset.mem_product.mp hp'.1
    exact ⟨hpp.2, hpp.1, hp'.2.2.1, hp'.2.2.2⟩
  have h1ab : C_err * ((C_tilde * L₀) * C₁) ≤ C_err * M_coef :=
    mul_le_mul_of_nonneg_left (by dsimp only [M_coef]; nlinarith [mul_nonneg hL_pos.le hC₁_pos.le])
      hCerr_nn
  have h0_lt : (V n)⁻¹ ^ 2 * (C_reg0 * (m : ℝ) * V n) < δ / 4 := by
    have hC0_pos : 0 < C_reg0 := by positivity
    rw [show (V n)⁻¹ ^ 2 * (C_reg0 * (m : ℝ) * V n) = C_reg0 * ((m : ℝ) / V n) by
      field_simp [hVn_pos.ne']]
    exact (mul_lt_mul_of_pos_left hmV_lt hC0_pos).trans_eq (by field_simp [hC0_pos.ne'])
  have h2_lt : (V n)⁻¹ ^ 2 * (C_reg2 * S_max * V n) < δ / 4 := by
    have hC2_pos : 0 < C_reg2 := by positivity
    rw [show (V n)⁻¹ ^ 2 * (C_reg2 * S_max * V n) = C_reg2 * (S_max / V n) by
      field_simp [hVn_pos.ne']]
    rw [dite_eq_left hn1] at hmax_lt
    exact (mul_lt_mul_of_pos_left hmax_lt hC2_pos).trans_eq (by field_simp [hC2_pos.ne'])
  have h1_lt : (V n)⁻¹ ^ 2 * (2 * (C_err * (C_tilde * L₀) * C₁ * V n ^ 2)) < δ / 2 := by
    rw [show (V n)⁻¹ ^ 2 * (2 * (C_err * (C_tilde * L₀) * C₁ * V n ^ 2)) =
      2 * (C_err * ((C_tilde * L₀) * C₁)) by field_simp [hVn_pos.ne']]
    linarith
  have htot := hsum_split.trans (add_le_add (add_le_add (add_le_add hR0_bd hR2_bd) hR1a_bd) hR1b_bd)
  calc (V n)⁻¹ ^ 2 * ∑ h₁ ∈ S, ∑ h₂ ∈ S, K_cov h₁ h₂
      ≤ (V n)⁻¹ ^ 2 * (C_reg0 * (m : ℝ) * V n + C_reg2 * S_max * V n +
          2 * (C_err * (C_tilde * L₀) * C₁ * V n ^ 2)) :=
        mul_le_mul_of_nonneg_left (htot.trans_eq (by ring)) (sq_nonneg _)
    _ = (V n)⁻¹ ^ 2 * (C_reg0 * (m : ℝ) * V n) + (V n)⁻¹ ^ 2 * (C_reg2 * S_max * V n) +
          (V n)⁻¹ ^ 2 * (2 * (C_err * (C_tilde * L₀) * C₁ * V n ^ 2)) := by ring
    _ < δ / 4 + δ / 4 + δ / 2 := by linarith
    _ = δ := by ring

private lemma condVariance_sampledLinearSum_ae_eq_criticalBlockSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ}
    (ha : Summable (fun i : ℕ ↦ (a i) ^ 2)) {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_meas : ∀ j : ℤ, Measurable (ε j))
    (hε_mem : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ}
    (hε_var : Var[ε 0; P] = σSq) {τ : ℕ → Ω → ℕ} (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    (μ : Measure ℝ) (α : ℝ) {n : ℕ} (hVn : criticalWeightSum μ α n ≠ 0) :
    Var[sampledLinearSum a ε τ n; P | renewalSigma τ] =ᵐ[P] fun ω ↦
      (n : ℝ) * linearAutocov a σSq 0 +
        2 * criticalWeightSum μ α n * ∑ k ∈ Finset.range n, criticalBlockSum a σSq τ μ α n k ω := by
  filter_upwards [condVariance_sampledLinearSum_ae_eq_sum_autocov ha hε_indep hε_ident hε_meas
    hε_mem hε_mean hτ_meas hτε n] with ω hω
  rw [hω, hε_var]
  let g : ℕ → ℕ → ℝ := fun k k' ↦ linearAutocov a σSq
    ((linearRenewalTime τ (k + 1) ω : ℤ) - (linearRenewalTime τ (k' + 1) ω : ℤ))
  have hg_symm : ∀ k k', g k k' = g k' k := fun k k' ↦ by
    dsimp only [g]; rw [← linearAutocov_neg, neg_sub]
  have hsplit : ∀ m : ℕ, ∑ k ∈ Finset.range m, ∑ k' ∈ Finset.range m, g k k' =
      (m : ℝ) * g 0 0 + 2 * ∑ k ∈ Finset.range m, ∑ k' ∈ Finset.Ico (k + 1) m, g k k' := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have h_ico : ∀ k ∈ Finset.range m, ∑ k' ∈ Finset.Ico (k + 1) (m + 1), g k k' =
          (∑ k' ∈ Finset.Ico (k + 1) m, g k k') + g k m := fun k hk ↦ by
        rw [Finset.sum_Ico_succ_top (by rw [Finset.mem_range] at hk; omega)]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
      have htail : ∑ k ∈ Finset.range m, g m k = ∑ k ∈ Finset.range m, g k m :=
        Finset.sum_congr rfl fun k _ ↦ hg_symm m k
      have hdiag : g m m = g 0 0 := by simp [g]
      have htop : ∑ k' ∈ Finset.Ico (m + 1) (m + 1), g m k' = 0 := by simp
      rw [ih, Finset.sum_congr rfl h_ico, Finset.sum_add_distrib, htail, hdiag, htop, add_zero]
      push_cast; ring
  have hinner : ∀ k ∈ Finset.range n, ∑ k' ∈ Finset.Ico (k + 1) n, g k k' =
      ∑ h ∈ Finset.Icc 1 (n - 1 - k),
        linearAutocov a σSq ((∑ i ∈ Finset.Ico (k + 1) (k + 1 + h), τ i ω : ℕ) : ℤ) :=
    fun k hk ↦ by
      rw [Finset.mem_range] at hk
      refine Finset.sum_bij (fun k' _ ↦ k' - k)
        (fun k' hk' ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Ico] at hk'; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
        (fun h hh ↦ ⟨k + h, Finset.mem_Ico.mpr
          (by rw [Finset.mem_Icc] at hh; omega), by omega⟩)
        (fun k' hk' ↦ by
          rw [Finset.mem_Ico] at hk'
          have hsub : linearRenewalTime τ (k' + 1) ω - linearRenewalTime τ (k + 1) ω =
              ∑ i ∈ Finset.Ico (k + 1) (k + 1 + (k' - k)), τ i ω := by
            rw [show k + 1 + (k' - k) = k' + 1 by omega,
              ← linearRenewalTime_sub_eq_sum τ (by omega : k + 1 ≤ k' + 1) ω]
          have hle := linearRenewalTime_mono τ (by omega : k + 1 ≤ k' + 1) ω
          dsimp only [g]
          rw [← linearAutocov_neg, neg_sub,
            show (linearRenewalTime τ (k' + 1) ω : ℤ) - (linearRenewalTime τ (k + 1) ω : ℤ) =
              ((linearRenewalTime τ (k' + 1) ω - linearRenewalTime τ (k + 1) ω : ℕ) : ℤ) by omega,
            hsub])
  rw [hsplit n, show g 0 0 = linearAutocov a σSq 0 by simp [g], Finset.mul_sum]; congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hinner k hk, criticalBlockSum_apply, ← mul_assoc, mul_assoc 2, mul_inv_cancel₀ hVn, mul_one]

/-- Convergence in probability of the conditional-to-unconditional variance ratio
$R_n(T) = \mathrm{Var}(\sum_{k=1}^n Y_k \mid T) / \mathrm{Var}(\sum_{k=1}^n Y_k) \xrightarrow{P} 1$
in the critical non-summable boundary regime $\alpha = 1 - 2d$ with
$\sum_{h=1}^\infty b_h^{-\alpha} = \infty$ (`\label{conditional2}`, `subsampling.tex:552-675`). -/
theorem tendstoInMeasure_condVarRatio_critical_nonsummable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_meas : ∀ j : ℤ, Measurable (ε j))
    (hε_mem : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_indep : iIndepFun τ P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_pos : ∀ i ω, 1 ≤ τ i ω)
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P) {ℓ : ℝ → ℝ}
    (hht : HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) (1 - 2 * d) ℓ)
    (hnot : ¬ Summable (fun h : ℕ ↦
      (renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ)) h) ^ (-(1 - 2 * d)))) :
    TendstoInMeasure P (fun n ω ↦
      (Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω /
        Var[sampledLinearSum a ε τ n; P])
      atTop (fun _ ↦ 1) := by
  let α : ℝ := 1 - 2 * d; let μ := P.map (fun ω ↦ (τ 0 ω : ℝ))
  let L_lim : ℝ := surgailisCoeff σSq d C_d * Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
    (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d)))
  have hL_pos' : 0 < L_lim := lt_of_lt_of_eq
    (mul_pos (surgailisCoeff_pos hσ ha.1 ha.2.1 ha.2.2.1) (rpow_neg_alpha_limit_pos ha.1 ha.2.1))
    (mul_assoc _ _ _).symm
  have hL_pos : 0 < 2 * L_lim := mul_pos zero_lt_two hL_pos'
  have hV_top := tendsto_criticalWeightSum_atTop hht hnot
  have hvar_lim := tendsto_variance_sampledLinearSum_critical ha hε_indep hε_ident hε_meas hε_mem
    hε_mean hσ hε_var hτ_indep hτ_meas hτ_ident hτε hht hnot
  have hblock_lim := tendsto_max_var_criticalBlockSum_zero ha hε_indep hε_ident hε_mem hε_mean hσ
    hε_var hτ_indep hτ_meas hτ_ident hτ_pos hht hnot
  have hL1_zero : Tendsto (fun n : ℕ ↦ ∫ ω, |(Var[sampledLinearSum a ε τ n; P | renewalSigma τ])
      ω / Var[sampledLinearSum a ε τ n; P] - 1| ∂P) atTop (𝓝 0) := by
    let denRatio : ℕ → ℝ := fun n ↦
      2 * ((n : ℝ) * criticalWeightSum μ α n) / |Var[sampledLinearSum a ε τ n; P]|
    have hden_lim : Tendsto denRatio atTop (𝓝 L_lim⁻¹) := by
      have hvar_abs := hvar_lim.abs; rw [abs_of_pos hL_pos] at hvar_abs
      have hinv := (hvar_abs.inv₀ hL_pos.ne').const_mul 2
      rw [show 2 * (2 * L_lim)⁻¹ = L_lim⁻¹ by field_simp [hL_pos'.ne']] at hinv
      exact hinv.congr' ((eventually_ge_atTop 1).and (hV_top.eventually (eventually_gt_atTop 0))
        |>.mono fun n ⟨hn1, hVn⟩ ↦ by
          dsimp only [denRatio, μ, α]
          rw [abs_div, abs_of_pos (mul_pos (Nat.cast_pos.mpr hn1) hVn), inv_div, ← mul_div_assoc])
    have hsup_sqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (if h : 1 ≤ n then
        (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
          (fun k ↦ Var[criticalBlockSum a σSq τ μ α n k; P]) else 0)) atTop (𝓝 0) := by
      dsimp only [α, μ]
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hblock_lim
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      ((eventually_ge_atTop 1).and ((hV_top.eventually (eventually_gt_atTop 0)).and
        (hvar_lim.eventually (Ioi_mem_nhds (half_lt_self hL_pos)))) |>.mono
        fun n ⟨hn1, hVn, hvn⟩ ↦ ?_)
      (by simpa only [mul_zero] using hden_lim.mul hsup_sqrt)
    have hden_pos : 0 < (n : ℝ) * criticalWeightSum μ α n := mul_pos (Nat.cast_pos.mpr hn1) hVn
    have hvar_pos : 0 < Var[sampledLinearSum a ε τ n; P] := by
      dsimp only [α, μ] at hden_pos
      have h1 : 0 < (2 * L_lim / 2) * ((n : ℝ) * criticalWeightSum
          (Measure.map (fun ω ↦ (τ 0 ω : ℝ)) P) (1 - 2 * d) n) :=
        mul_pos (half_pos hL_pos) hden_pos
      have hlt := h1.trans (mul_lt_mul_of_pos_right hvn hden_pos)
      rwa [div_mul_cancel₀ _ hden_pos.ne'] at hlt
    have hae_Z := condVariance_sampledLinearSum_ae_eq_criticalBlockSum ha.summable_sq hε_indep
      hε_ident hε_meas hε_mem hε_mean hε_var hτ_meas hτε μ α hVn.ne'
    have hZ_mem : ∀ k, MemLp (criticalBlockSum a σSq τ μ α n k) 2 P := fun k ↦
      memLp_criticalBlockSum ha.summable_sq hσ.le hτ_meas μ α n k
    have hZ_int : ∀ k, Integrable (criticalBlockSum a σSq τ μ α n k) P :=
      fun k ↦ (hZ_mem k).integrable one_le_two
    have hvar_sum_eq : Var[sampledLinearSum a ε τ n; P] = (n : ℝ) * linearAutocov a σSq 0 +
        2 * criticalWeightSum μ α n *
          ∑ k ∈ Finset.range n, ∫ ω, criticalBlockSum a σSq τ μ α n k ω ∂P := by
      have hS_mem := memLp_two_sampledLinearSum ha.summable_sq hε_indep hε_ident hε_meas hε_mem
        hε_mean hτ_meas hτε n
      have hce0 := condExp_sampledLinearSum_ae_eq_zero ha.summable_sq hε_indep hε_ident hε_meas
        hε_mem hε_mean hτ_meas hτε n
      have hmean0 : ∫ ω, sampledLinearSum a ε τ n ω ∂P = 0 := by
        rw [← integral_condExp (renewalSigma_le hτ_meas), integral_congr_ae hce0]; simp
      have hsq_eq : (fun ω ↦ sampledLinearSum a ε τ n ω ^ 2) =ᵐ[P] fun ω ↦
          (sampledLinearSum a ε τ n ω - P[sampledLinearSum a ε τ n | renewalSigma τ] ω) ^ 2 := by
        filter_upwards [hce0] with ω h0; rw [h0, Pi.zero_apply, sub_zero]
      rw [variance_eq_integral hS_mem.aemeasurable, hmean0]
      simp_rw [sub_zero]
      rw [integral_congr_ae hsq_eq, ← integral_condExp (renewalSigma_le hτ_meas)]
      have hcv_eq : ∫ ω, P[(fun ω' ↦ (sampledLinearSum a ε τ n ω' -
            P[sampledLinearSum a ε τ n | renewalSigma τ] ω') ^ 2) | renewalSigma τ] ω ∂P =
          ∫ ω, (Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω ∂P := rfl
      rw [hcv_eq, integral_congr_ae hae_Z,
        integral_add (integrable_const _)
          ((integrable_finsetSum _ fun k _ ↦ hZ_int k).const_mul _),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
        integral_finsetSum _ fun k _ ↦ hZ_int k]
    have hae_sub : (fun ω ↦ (Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω /
          Var[sampledLinearSum a ε τ n; P] - 1) =ᵐ[P] fun ω ↦
        (2 * criticalWeightSum μ α n / Var[sampledLinearSum a ε τ n; P]) *
          ∑ k ∈ Finset.range n, (criticalBlockSum a σSq τ μ α n k ω -
            ∫ ω', criticalBlockSum a σSq τ μ α n k ω' ∂P) := by
      filter_upwards [hae_Z] with ω hω
      rw [hω, hvar_sum_eq]
      have hne := hvar_pos.ne'; rw [hvar_sum_eq] at hne
      rw [← div_self hne, ← sub_div, add_sub_add_left_eq_sub, ← mul_sub,
        ← Finset.sum_sub_distrib]; ring
    rw [integral_congr_ae (hae_sub.mono fun _ h ↦ congrArg abs h)]
    have h2Vn_pos : 0 < 2 * criticalWeightSum μ α n := mul_pos zero_lt_two hVn
    simp_rw [abs_mul, integral_const_mul, abs_div, abs_of_pos h2Vn_pos, abs_of_pos hvar_pos]
    have hsum_abs_int : ∫ ω, |∑ k ∈ Finset.range n, (criticalBlockSum a σSq τ μ α n k ω -
          ∫ ω', criticalBlockSum a σSq τ μ α n k ω' ∂P)| ∂P ≤
        ∑ k ∈ Finset.range n, ∫ ω, |criticalBlockSum a σSq τ μ α n k ω -
          ∫ ω', criticalBlockSum a σSq τ μ α n k ω' ∂P| ∂P := by
      have hint_k : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ |criticalBlockSum a σSq τ μ α n k ω -
          ∫ ω', criticalBlockSum a σSq τ μ α n k ω' ∂P|) P :=
        fun k _ ↦ ((hZ_mem k).sub (memLp_const _)).integrable one_le_two |>.abs
      rw [← integral_finsetSum _ hint_k]
      exact integral_mono_ae ((integrable_finsetSum _ fun k _ ↦
        ((hZ_mem k).sub (memLp_const _)).integrable one_le_two).abs) (integrable_finsetSum _ hint_k)
        (ae_of_all _ fun ω ↦ Finset.abs_sum_le_sum_abs _ _)
    have hk_bd : ∀ k ∈ Finset.range n, ∫ ω, |criticalBlockSum a σSq τ μ α n k ω -
          ∫ ω', criticalBlockSum a σSq τ μ α n k ω' ∂P| ∂P ≤
        Real.sqrt ((Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
          (fun j ↦ Var[criticalBlockSum a σSq τ μ α n j; P])) := fun k hk ↦ by
      let W : Ω → ℝ := fun ω ↦ |criticalBlockSum a σSq τ μ α n k ω -
        ∫ ω', criticalBlockSum a σSq τ μ α n k ω' ∂P|
      have hW_sq : ∫ ω, W ω ^ 2 ∂P = Var[criticalBlockSum a σSq τ μ α n k; P] := by
        simp_rw [W, sq_abs]; exact (variance_eq_integral (hZ_mem k).aemeasurable).symm
      exact (integral_le_sqrt_integral_sq ((hZ_mem k).sub (memLp_const _)).abs).trans
        (hW_sq ▸ Real.sqrt_le_sqrt (Finset.le_sup'
          (fun j ↦ Var[criticalBlockSum a σSq τ μ α n j; P]) hk))
    rw [dite_eq_left hn1]
    calc 2 * criticalWeightSum μ α n / Var[sampledLinearSum a ε τ n; P] *
          ∫ ω, |∑ k ∈ Finset.range n, (criticalBlockSum a σSq τ μ α n k ω -
            ∫ ω', criticalBlockSum a σSq τ μ α n k ω' ∂P)| ∂P
        ≤ 2 * criticalWeightSum μ α n / Var[sampledLinearSum a ε τ n; P] *
            ((n : ℝ) * Real.sqrt ((Finset.range n).sup'
              (Finset.nonempty_range_iff.mpr (by omega))
              (fun j ↦ Var[criticalBlockSum a σSq τ μ α n j; P]))) :=
          mul_le_mul_of_nonneg_left (hsum_abs_int.trans
            ((Finset.sum_le_sum hk_bd).trans_eq (by rw [Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]))) (by positivity)
      _ = denRatio n * Real.sqrt ((Finset.range n).sup'
            (Finset.nonempty_range_iff.mpr (by omega))
            (fun j ↦ Var[criticalBlockSum a σSq τ μ α n j; P])) := by
          dsimp only [denRatio]; rw [abs_of_pos hvar_pos]; ring
  let F : ℕ → Ω → ℝ := fun n ω ↦
    (Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω /
      Var[sampledLinearSum a ε τ n; P]
  have heLp_zero : Tendsto (fun n : ℕ ↦ eLpNorm (F n - fun _ : Ω ↦ (1 : ℝ)) 1 P) atTop (𝓝 0) := by
    have haesm : ∀ m : ℕ, AEStronglyMeasurable (F m - fun _ : Ω ↦ (1 : ℝ)) P := fun m ↦
      (((stronglyMeasurable_condVar.mono (renewalSigma_le hτ_meas)).measurable.div_const
        _).aestronglyMeasurable).sub aestronglyMeasurable_const
    have hnorm : ∀ m : ℕ, Integrable (F m - fun _ : Ω ↦ (1 : ℝ)) P := fun m ↦
      (integrable_condVar.div_const _).sub (integrable_const _)
    refine ((ENNReal.tendsto_ofReal hL1_zero).congr fun m ↦ ?_).trans (by simp)
    have h1 : ∫ ω, |F m ω - 1| ∂P = ∫ ω, ‖(F m - fun _ : Ω ↦ (1 : ℝ)) ω‖ ∂P :=
      integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [Real.norm_eq_abs]; rfl)
    rw [eLpNorm_one_eq_lintegral_eNorm (haesm m), h1,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hnorm m)]
  exact tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero heLp_zero

end CriticalBlockVariance

end Papers.arxiv_2409_09498

end
