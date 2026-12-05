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

public import Papers.arxiv_2409_09498.VarianceRatioIntermediateBlocks

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Intermediate Heavy-Tail Conditional Variance Ratio and Joint Limit Law (`\label{conditional3}`)

Formalizes distributional convergence of `scaledRenewalDoubleSum` (`\label{limit_ind_dist}`),
$R_n(T) \xrightarrow{\mathcal{D}} Z(\alpha, d)$, and joint asymptotic independence
$(R_n(T), S'_n(X, T)) \xrightarrow{\mathcal{D}} (Z(\alpha, d), N)$ for $0 < d < 1/2$ and
$1 - 2d < \alpha < 1$ (`arXiv:2409.09498`).

* `tendstoInDistribution_scaledRenewalDoubleSum`
* `tendstoInDistribution_ratio_scaledRenewalDoubleSum`
* `tendstoInDistribution_condVarRatio_prod_normalizedSum`
* `tendstoInDistribution_condVarRatio_prod_normalizedSum_canonical`
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_09498

section DistributionalConvergence

private lemma tendstoInDistribution_pureRenewalKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℕ → Ω → ℕ}
    (hτ_indep : iIndepFun τ P) (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hτ_meas : ∀ i, Measurable (τ i))
    {α : ℝ} {ℓ : ℝ → ℝ} (hht : HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) α ℓ)
    (hα1 : α < 1) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) :
    TendstoInDistribution
      (pureRenewalKernel (fun i ω' ↦ (τ (i + 1) ω' : ℝ))
        (renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ))) (1 - 2 * d)) atTop
      (fun ω' ↦ Real.Gamma (1 - α) ^ (-(1 - 2 * d) / α) *
        subordinatorDoubleIntegral (stableSubordinator α) d ω')
      (fun _ ↦ P) (stableSubordinatorProb α) := by
  let r : ℝ := 1 - 2 * d
  have hr0 : 0 < r := by dsimp [r]; linarith
  let μ : Measure ℝ := P.map fun ω ↦ (τ 0 ω : ℝ)
  let b : ℕ → ℝ := renewalQuantile μ
  let Δ' : ℕ → Ω → ℝ := fun i ω ↦ (τ (i + 1) ω : ℝ)
  have hΔ'_indep := shiftedRenewal_iIndepFun hτ_indep
  have hΔ'_meas : ∀ j, Measurable (Δ' j) := fun j ↦
    (Measurable.of_discrete : Measurable fun m : ℕ ↦ (m : ℝ)).comp (hτ_meas (j + 1))
  have hΔ'_law := shiftedRenewal_hasLaw hτ_ident hτ_meas
  have hΔ'_nn : ∀ j ω, 0 ≤ Δ' j ω := fun _ _ ↦ Nat.cast_nonneg _
  let W_n := pureRenewalKernel Δ' b r
  let P' := stableSubordinatorProb α
  let L := stableSubordinator α
  have hL := isUnitAlphaStableSubordinator_stableSubordinator hht.alpha_pos hα1
  let W_lim : Measure (ℝ × ℝ) → ℝ :=
    fun ω' ↦ Real.Gamma (1 - α) ^ (-r / α) * subordinatorDoubleIntegral L d ω'
  have hW_n_meas (n : ℕ) : AEMeasurable (W_n n) P := by
    rcases n with _ | n
    · have h0 : W_n 0 = fun _ ↦ (1 / b 0) ^ (-r) := funext fun ω ↦ by
        dsimp only [W_n]; rw [pureRenewalKernel_apply]
        simp only [Nat.cast_zero, zero_mul, Nat.floor_zero, sub_self, abs_zero, zero_add]
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Measure.volume_eq_prod,
          Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
          ENNReal.toReal_one, one_mul, one_div]
      rw [h0]; exact measurable_const.aemeasurable
    · rw [show W_n (n + 1) = fun ω ↦ ((n + 1 : ℕ) ^ 2 : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (n + 1), ∑ k' ∈ Finset.range (n + 1),
            ((|renewalWalk Δ' k ω - renewalWalk Δ' k' ω| + 1) / b (n + 1)) ^ (-r) from
          funext (pureRenewalKernel_eq_sum Δ' b r (Nat.succ_pos n))]
      exact (measurable_const.mul (Finset.measurable_sum (Finset.range (n + 1)) fun k _ ↦
        Finset.measurable_sum (Finset.range (n + 1)) fun k' _ ↦
          (((measurable_renewalWalk_sub_abs hΔ'_meas k k').add_const 1).div_const
            (b (n + 1))).pow_const (-r))).aemeasurable
  have hW_lim_meas : Measurable W_lim := (hL.measurable_subordinatorDoubleIntegral d).const_mul _
  have hΓ_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let S_n (m n : ℕ) (ω : Ω) : ℝ :=
    (2 / (((m + 3 : ℕ) : ℝ) ^ 2)) * ∑ q ∈ upperBlocks (m + 3),
      clampNegRpow r ((m + 1 : ℕ) : ℝ)
        ((renewalWalk Δ' ⌊(n : ℝ) * (((q.2.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ))⌋₊ ω -
          renewalWalk Δ' ⌊(n : ℝ) * ((q.1.1 : ℝ) / (m + 3 : ℕ))⌋₊ ω + 1) / b n)
  let S_lim (m : ℕ) (ω' : Measure (ℝ × ℝ)) : ℝ :=
    (2 / (((m + 3 : ℕ) : ℝ) ^ 2)) * ∑ q ∈ upperBlocks (m + 3),
      clampNegRpow r ((m + 1 : ℕ) : ℝ)
        (Real.Gamma (1 - α) ^ (1 / α) *
          (L (((q.2.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ)) ω' - L ((q.1.1 : ℝ) / (m + 3 : ℕ)) ω'))
  have hSn_meas (m n : ℕ) : Measurable (S_n m n) :=
    measurable_const.mul (Finset.measurable_sum _ fun q _ ↦
      (continuous_clampNegRpow (by positivity)).measurable.comp
        ((((measurable_renewalWalk hΔ'_meas _).sub (measurable_renewalWalk hΔ'_meas _)).add_const
          1).div_const _))
  have hSlim_meas (m : ℕ) : Measurable (S_lim m) :=
    measurable_const.mul (Finset.measurable_sum _ fun q _ ↦
      (continuous_clampNegRpow (by positivity)).measurable.comp (measurable_const.mul
        ((hL.measurable_eval (by positivity)).sub (hL.measurable_eval (by positivity)))))
  have hbdd_sum (m : ℕ) (f_q : Fin (m + 3) × Fin (m + 3) → ℝ)
      (h_nn : ∀ q, 0 ≤ f_q q) (h_le : ∀ q, f_q q ≤ ((m + 1 : ℕ) : ℝ)) :
      0 ≤ (2 / (((m + 3 : ℕ) : ℝ) ^ 2)) * ∑ q ∈ upperBlocks (m + 3), f_q q ∧
        (2 / (((m + 3 : ℕ) : ℝ) ^ 2)) * ∑ q ∈ upperBlocks (m + 3), f_q q ≤
          2 * ((m + 1 : ℕ) : ℝ) := by
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ ↦ h_nn q), ?_⟩
    have hcard : (upperBlocks (m + 3)).card ≤ (m + 3) ^ 2 :=
      (Finset.card_filter_le _ _).trans_eq (by simp [sq])
    have hsum_le : ∑ q ∈ upperBlocks (m + 3), f_q q ≤ ((m + 3 : ℕ) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) :=
      (Finset.sum_le_sum fun q _ ↦ h_le q).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity))
    have hm3 : ((m + 3 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp [hm3])
  have hSn_bdd (m n : ℕ) (ω : Ω) : 0 ≤ S_n m n ω ∧ S_n m n ω ≤ 2 * ((m + 1 : ℕ) : ℝ) :=
    hbdd_sum m _ (fun _ ↦ clampNegRpow_nonneg (by positivity) _)
      (fun _ ↦ clampNegRpow_le hr0 (by positivity) _)
  have hSlim_bdd (m : ℕ) (ω' : Measure (ℝ × ℝ)) :
      0 ≤ S_lim m ω' ∧ S_lim m ω' ≤ 2 * ((m + 1 : ℕ) : ℝ) :=
    hbdd_sum m _ (fun _ ↦ clampNegRpow_nonneg (by positivity) _)
      (fun _ ↦ clampNegRpow_le hr0 (by positivity) _)
  have hSn_le_W (m : ℕ) {n : ℕ} (hn : 2 ≤ n) (ω : Ω) : S_n m n ω ≤ W_n n ω := by
    have hbn_pos := hht.renewalQuantile_pos hn
    let K_n : ℝ × ℝ → ℝ := fun p ↦
      ((|renewalWalk Δ' ⌊(n : ℝ) * p.1⌋₊ ω - renewalWalk Δ' ⌊(n : ℝ) * p.2⌋₊ ω| + 1) / b n) ^ (-r)
    have hInt : IntegrableOn K_n S volume :=
      integrableOn_prod_Icc_floor_mul n fun k k' ↦
        ((|renewalWalk Δ' k ω - renewalWalk Δ' k' ω| + 1) / b n) ^ (-r)
    have h_nn : ∀ p ∈ S, 0 ≤ K_n p :=
      fun _ _ ↦ Real.rpow_nonneg (div_nonneg (by positivity) hbn_pos.le) _
    have h_symm : ∀ p : ℝ × ℝ, K_n (Prod.swap p) = K_n p := fun p ↦ by
      dsimp only [K_n, Prod.swap]; rw [abs_sub_comm]
    refine two_div_sq_sum_upperBlocks_le_setIntegral (by omega) hInt h_nn h_symm fun q hq ↦ ?_
    refine (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
      (ae_of_all _ fun p hp ↦ ?_)
    have hq_le : q.1.1 + 2 ≤ q.2.1 := (Finset.mem_filter.mp hq).2
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hm3_pos : (0 : ℝ) < (m + 3 : ℕ) := by positivity
    have h1_le := Nat.floor_mono (mul_le_mul_of_nonneg_left hp.1.1.le hn_nn)
    have h2_le := Nat.floor_mono (mul_le_mul_of_nonneg_left hp.2.2.le hn_nn)
    have hq_step : ((q.1.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ) ≤ (q.2.1 : ℝ) / (m + 3 : ℕ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : q.1.1 + 1 ≤ q.2.1)) hm3_pos.le
    have hp12 : ⌊(n : ℝ) * p.1⌋₊ ≤ ⌊(n : ℝ) * p.2⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left (hp.1.2.le.trans (hq_step.trans hp.2.1.le)) hn_nn)
    have hmono_walk {a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) : renewalWalk Δ' a₁ ω ≤ renewalWalk Δ' a₂ ω := by
      simpa only [renewalWalk_apply] using Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono ha) fun i _ _ ↦ hΔ'_nn i ω
    have hwalk_le :
        |renewalWalk Δ' ⌊(n : ℝ) * p.1⌋₊ ω - renewalWalk Δ' ⌊(n : ℝ) * p.2⌋₊ ω| ≤
          renewalWalk Δ' ⌊(n : ℝ) * (((q.2.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ))⌋₊ ω -
            renewalWalk Δ' ⌊(n : ℝ) * ((q.1.1 : ℝ) / (m + 3 : ℕ))⌋₊ ω := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono_walk hp12))]
      linarith [hmono_walk h1_le, hmono_walk h2_le]
    have harg_le :
        (|renewalWalk Δ' ⌊(n : ℝ) * p.1⌋₊ ω - renewalWalk Δ' ⌊(n : ℝ) * p.2⌋₊ ω| + 1) / b n ≤
          (renewalWalk Δ' ⌊(n : ℝ) * (((q.2.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ))⌋₊ ω -
            renewalWalk Δ' ⌊(n : ℝ) * ((q.1.1 : ℝ) / (m + 3 : ℕ))⌋₊ ω + 1) / b n :=
      div_le_div_of_nonneg_right (by linarith) hbn_pos.le
    exact (clampNegRpow_anti hr0 (by positivity) harg_le).trans
      (clampNegRpow_le_rpow_neg hr0 (div_pos (by positivity) hbn_pos))
  have hSlim_le_W (m : ℕ) : S_lim m ≤ᵐ[P'] W_lim := by
    filter_upwards [hL.ae_integrableOn_subordinatorDoubleIntegral hd1 hrα,
      ae_diag_ne_unitSquare hL] with ω' hω'_int hω'_ne
    let K : ℝ × ℝ → ℝ :=
      fun p ↦ Real.Gamma (1 - α) ^ (-(1 - 2 * d) / α) * |L p.1 ω' - L p.2 ω'| ^ (2 * d - 1)
    have hInt : IntegrableOn K S volume := hω'_int.const_mul _
    have h_nn : ∀ p ∈ S, 0 ≤ K p := fun _ _ ↦ mul_nonneg (Real.rpow_nonneg hΓ_pos.le _)
      (Real.rpow_nonneg (abs_nonneg _) _)
    have h_symm : ∀ p : ℝ × ℝ, K (Prod.swap p) = K p := fun p ↦ by
      dsimp only [K, Prod.swap]; rw [abs_sub_comm]
    have hW_eq : ∫ p in S, K p = W_lim ω' := by
      dsimp only [K, W_lim]; rw [integral_const_mul]; rfl
    rw [← hW_eq]
    refine two_div_sq_sum_upperBlocks_le_setIntegral (by omega) hInt h_nn h_symm fun q hq ↦ ?_
    have hq_le : q.1.1 + 2 ≤ q.2.1 := (Finset.mem_filter.mp hq).2
    have hsub_ae :=
      ae_mono (Measure.restrict_mono (blockRect_subset_unitSquare (by omega) q) le_rfl) hω'_ne
    filter_upwards [hsub_ae, (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
      (ae_of_all _ fun _ hp ↦ hp)] with p hp_ne hp_q
    have hm3_pos : (0 : ℝ) < (m + 3 : ℕ) := by positivity
    have hp_S := blockRect_subset_unitSquare (by omega) q hp_q
    have hle_inc : |L p.1 ω' - L p.2 ω'| ≤
        L (((q.2.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ)) ω' - L ((q.1.1 : ℝ) / (m + 3 : ℕ)) ω' := by
      have hp12 : p.1 ≤ p.2 := hp_q.1.2.le.trans ((div_le_div_of_nonneg_right
        (by exact_mod_cast (by omega : q.1.1 + 1 ≤ q.2.1)) hm3_pos.le).trans hp_q.2.1.le)
      have hL1 := hL.monotoneOn ω' (mem_Ici.mpr (by positivity)) hp_S.1.1 hp_q.1.1.le
      have hL2 := hL.monotoneOn ω' hp_S.2.1 (mem_Ici.mpr (by positivity)) hp_q.2.2.le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hL.monotoneOn ω' hp_S.1.1 hp_S.2.1 hp12))]
      linarith
    have hK_eq_p : (Real.Gamma (1 - α) ^ (1 / α) * |L p.1 ω' - L p.2 ω'|) ^ (-r) = K p := by
      dsimp [K, r]; rw [Real.mul_rpow (Real.rpow_nonneg hΓ_pos.le _) (abs_nonneg _),
        ← Real.rpow_mul hΓ_pos.le, show (1 / α) * (-(1 - 2 * d)) = -(1 - 2 * d) / α by ring,
        show -(1 - 2 * d) = 2 * d - 1 by ring]
    exact (clampNegRpow_anti hr0 (by positivity) (mul_le_mul_of_nonneg_left hle_inc
      (Real.rpow_nonneg hΓ_pos.le _))).trans ((clampNegRpow_le_rpow_neg hr0 (mul_pos
        (Real.rpow_pos_of_pos hΓ_pos _) (abs_pos.mpr (sub_ne_zero.mpr hp_ne)))).trans_eq hK_eq_p)
  have hS_dist (m : ℕ) : TendstoInDistribution (S_n m) atTop (S_lim m) (fun _ ↦ P) P' := by
    let t : Fin (m + 4) → ℝ := fun k ↦ (k.1 : ℝ) / (m + 3 : ℕ)
    have h_fidi := tendstoInDistribution_renewalWalk_fidi hΔ'_indep hΔ'_meas hΔ'_law hht hα1 hL t
      fun k ↦ by positivity
    let F : (Fin (m + 4) → ℝ) → ℝ := fun v ↦
      (2 / (((m + 3 : ℕ) : ℝ) ^ 2)) * ∑ q ∈ upperBlocks (m + 3),
        clampNegRpow r ((m + 1 : ℕ) : ℝ)
          (v ⟨q.2.1 + 1, by omega⟩ - v ⟨q.1.1, by omega⟩)
    have hF_cont : Continuous F := continuous_const.mul (continuous_finsetSum _ fun q _ ↦
      (continuous_clampNegRpow (by positivity)).comp
        ((continuous_apply (⟨q.2.1 + 1, by omega⟩ : Fin (m + 4))).sub
          (continuous_apply (⟨q.1.1, by omega⟩ : Fin (m + 4)))))
    let X_tilde (n : ℕ) (ω : Ω) : ℝ := F (fun k ↦ renewalWalk Δ' ⌊(n : ℝ) * t k⌋₊ ω / b n)
    have hX_dist : TendstoInDistribution X_tilde atTop (S_lim m) (fun _ ↦ P) P' := by
      have hc := h_fidi.continuous_comp hF_cont
      refine hc.congr (fun n ↦ Eventually.of_forall fun ω ↦ by
          dsimp only [Function.comp_apply, X_tilde, F, t, Δ', b])
        (Eventually.of_forall fun ω' ↦ by
          dsimp only [Function.comp_apply, S_lim, F, t, L]
          congr 1; exact Finset.sum_congr rfl fun q _ ↦ by rw [mul_sub])
    have h1_bn : Tendsto (fun n : ℕ ↦ 1 / b n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hht.tendsto_renewalQuantile_atTop
    have huc := Metric.uniformContinuous_iff.mp (uniformContinuous_clampNegRpow hr0
      (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)))
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hX_dist
      (fun n ↦ (hSn_meas m n).aemeasurable) fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 4) (by positivity)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2, h1_bn.eventually (gt_mem_nhds hδ_pos)] with n hn2 hlt
    have hempty : {ω | ε ≤ dist (S_n m n ω) (X_tilde n ω)} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, Real.dist_eq]
      have hterm (q : Fin (m + 3) × Fin (m + 3)) (_hq : q ∈ upperBlocks (m + 3)) :
          |clampNegRpow r ((m + 1 : ℕ) : ℝ)
              ((renewalWalk Δ' ⌊(n : ℝ) * (((q.2.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ))⌋₊ ω -
                renewalWalk Δ' ⌊(n : ℝ) * ((q.1.1 : ℝ) / (m + 3 : ℕ))⌋₊ ω + 1) / b n) -
            clampNegRpow r ((m + 1 : ℕ) : ℝ)
              (renewalWalk Δ' ⌊(n : ℝ) * t ⟨q.2.1 + 1, by omega⟩⌋₊ ω / b n -
                renewalWalk Δ' ⌊(n : ℝ) * t ⟨q.1.1, by omega⟩⌋₊ ω / b n)| < ε / 4 := by
        refine hδ ?_
        rw [Real.dist_eq, show (renewalWalk Δ'
            ⌊(n : ℝ) * (((q.2.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ))⌋₊ ω -
            renewalWalk Δ' ⌊(n : ℝ) * ((q.1.1 : ℝ) / (m + 3 : ℕ))⌋₊ ω + 1) / b n -
            (renewalWalk Δ' ⌊(n : ℝ) * t ⟨q.2.1 + 1, by omega⟩⌋₊ ω / b n -
              renewalWalk Δ' ⌊(n : ℝ) * t ⟨q.1.1, by omega⟩⌋₊ ω / b n) = 1 / b n by
            dsimp [t]; ring, abs_of_pos (one_div_pos.mpr (hht.renewalQuantile_pos hn2))]
        exact hlt
      have hcard : (upperBlocks (m + 3)).card ≤ (m + 3) ^ 2 :=
        (Finset.card_filter_le _ _).trans_eq (by simp [sq])
      have hm3_ne : ((m + 3 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
      calc |S_n m n ω - X_tilde n ω|
          = (2 / (((m + 3 : ℕ) : ℝ) ^ 2)) * |∑ q ∈ upperBlocks (m + 3),
              (clampNegRpow r ((m + 1 : ℕ) : ℝ)
                  ((renewalWalk Δ' ⌊(n : ℝ) * (((q.2.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ))⌋₊ ω -
                    renewalWalk Δ' ⌊(n : ℝ) * ((q.1.1 : ℝ) / (m + 3 : ℕ))⌋₊ ω + 1) / b n) -
                clampNegRpow r ((m + 1 : ℕ) : ℝ)
                  (renewalWalk Δ' ⌊(n : ℝ) * t ⟨q.2.1 + 1, by omega⟩⌋₊ ω / b n -
                    renewalWalk Δ' ⌊(n : ℝ) * t ⟨q.1.1, by omega⟩⌋₊ ω / b n))| := by
            dsimp only [S_n, X_tilde, F]
            rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), Finset.sum_sub_distrib]
        _ ≤ (2 / (((m + 3 : ℕ) : ℝ) ^ 2)) * ∑ q ∈ upperBlocks (m + 3), (ε / 4) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun q hq ↦ (hterm q hq).le)) (by positivity)
        _ ≤ (2 / (((m + 3 : ℕ) : ℝ) ^ 2)) * (((m + 3 : ℕ) : ℝ) ^ 2 * (ε / 4)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)) (by positivity)
        _ = ε / 2 := by field_simp [hm3_ne]; ring
        _ < ε := half_lt_self hε
    rw [hempty, measureReal_empty]
  have hS_int_lim (m : ℕ) :
      Tendsto (fun n : ℕ ↦ ∫ ω, S_n m n ω ∂P) atTop (𝓝 (∫ ω', S_lim m ω' ∂P')) := by
    let g_bnd : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun x : ℝ ↦ max 0 (min x (2 * ((m + 1 : ℕ) : ℝ))), by fun_prop⟩
      (2 * ((m + 1 : ℕ) : ℝ)) fun x y ↦ by
        rw [Real.dist_eq, abs_le]
        have hx0 : 0 ≤ max 0 (min x (2 * ((m + 1 : ℕ) : ℝ))) := le_max_left _ _
        have hx1 : max 0 (min x (2 * ((m + 1 : ℕ) : ℝ))) ≤ 2 * ((m + 1 : ℕ) : ℝ) :=
          max_le (by positivity) (min_le_right _ _)
        have hy0 : 0 ≤ max 0 (min y (2 * ((m + 1 : ℕ) : ℝ))) := le_max_left _ _
        have hy1 : max 0 (min y (2 * ((m + 1 : ℕ) : ℝ))) ≤ 2 * ((m + 1 : ℕ) : ℝ) :=
          max_le (by positivity) (min_le_right _ _)
        change -(2 * ((m + 1 : ℕ) : ℝ)) ≤
            max 0 (min x (2 * ((m + 1 : ℕ) : ℝ))) - max 0 (min y (2 * ((m + 1 : ℕ) : ℝ))) ∧
          max 0 (min x (2 * ((m + 1 : ℕ) : ℝ))) - max 0 (min y (2 * ((m + 1 : ℕ) : ℝ))) ≤
            2 * ((m + 1 : ℕ) : ℝ)
        constructor <;> linarith
    have hg_lim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n ↦ (hSn_meas m n).aemeasurable) (hSlim_meas m).aemeasurable).mp (hS_dist m) g_bnd
    have h_lhs (n : ℕ) : ∫ ω, g_bnd (S_n m n ω) ∂P = ∫ ω, S_n m n ω ∂P :=
      integral_congr_ae (ae_of_all _ fun ω ↦ by
        change max 0 (min (S_n m n ω) (2 * ((m + 1 : ℕ) : ℝ))) = S_n m n ω
        rw [min_eq_left (hSn_bdd m n ω).2, max_eq_right (hSn_bdd m n ω).1])
    have h_rhs : ∫ ω', g_bnd (S_lim m ω') ∂P' = ∫ ω', S_lim m ω' ∂P' :=
      integral_congr_ae (ae_of_all _ fun ω' ↦ by
        change max 0 (min (S_lim m ω') (2 * ((m + 1 : ℕ) : ℝ))) = S_lim m ω'
        rw [min_eq_left (hSlim_bdd m ω').2, max_eq_right (hSlim_bdd m ω').1])
    simp_rw [h_lhs] at hg_lim; rwa [h_rhs] at hg_lim
  have hW_eq_const : W_lim = fun ω' ↦ (Real.Gamma (1 - α) ^ (-r / α) * (nvmNormConst α r)⁻¹) *
      randomVarianceZ L α d ω' := by
    ext ω'; dsimp only [W_lim, r]; rw [randomVarianceZ_def]
    have hN_ne : nvmNormConst α (1 - 2 * d) ≠ 0 := (nvmNormConst_pos hr0 hrα).ne'
    field_simp [hN_ne]
  have hW_int_P' : Integrable W_lim P' := by
    rw [hW_eq_const]; exact (hL.integrable_randomVarianceZ hd1 hrα).const_mul _
  have hSlim_int_lim : Tendsto (fun m : ℕ ↦ ∫ ω', S_lim m ω' ∂P') atTop (𝓝 (∫ ω', W_lim ω' ∂P')) :=
    tendsto_integral_of_dominated_convergence W_lim (fun m ↦ (hSlim_meas m).aestronglyMeasurable)
      hW_int_P' (fun m ↦ (hSlim_le_W m).mono fun ω' hle ↦ by
        rw [Real.norm_of_nonneg (hSlim_bdd m ω').1]; exact hle)
      (ae_tendsto_upperBlock_indicator hL hd0 hd1 hrα)
  have hW_int_lim := tendsto_integral_pureRenewalKernel hτ_indep hτ_ident hτ_meas hht hα1 hr0 hrα
  have hW_lim_eval : ∫ ω', W_lim ω' ∂P' = Real.Gamma (1 - α) ^ (-r / α) * (nvmNormConst α r)⁻¹ := by
    rw [hW_eq_const, integral_const_mul, hL.integral_randomVarianceZ hd1 hrα, mul_one]
  refine TendstoInDistribution.of_tendsto_charFun hW_n_meas hW_lim_meas.aemeasurable fun u ↦ ?_
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases eq_or_ne u 0 with rfl | hu_ne
  · simp only [charFun_zero]; exact ⟨0, fun _ _ ↦ by simpa using hε⟩
  have hu_pos : 0 < |u| := abs_pos.mpr hu_ne
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp <|
    hSlim_int_lim.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / (4 * |u|)))
  have hm₀_diff : |∫ ω', W_lim ω' ∂P' - ∫ ω', S_lim m₀ ω' ∂P'| < ε / (4 * |u|) := by
    rw [abs_sub_comm]; simpa [Real.dist_eq] using hm₀ m₀ le_rfl
  obtain ⟨N_cf, hN_cf⟩ := eventually_atTop.mp
    (((hS_dist m₀).tendsto_charFun u).eventually
      (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4)))
  obtain ⟨N_W, hN_W⟩ := eventually_atTop.mp (hW_int_lim.eventually (Metric.ball_mem_nhds _
    (by positivity : 0 < ε / (8 * |u|))))
  obtain ⟨N_S, hN_S⟩ := eventually_atTop.mp ((hS_int_lim m₀).eventually (Metric.ball_mem_nhds _
    (by positivity : 0 < ε / (8 * |u|))))
  refine ⟨max 2 (max N_cf (max N_W N_S)), fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_cf : N_cf ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_W : N_W ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn_S : N_S ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hint_Sm₀ : Integrable (S_n m₀ n) P := Integrable.of_bound
    (hSn_meas m₀ n).aestronglyMeasurable (2 * ((m₀ + 1 : ℕ) : ℝ))
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hSn_bdd m₀ n ω).1]; exact (hSn_bdd m₀ n ω).2)
  have hint_Slim_m₀ : Integrable (S_lim m₀) P' := Integrable.of_bound
    (hSlim_meas m₀).aestronglyMeasurable (2 * ((m₀ + 1 : ℕ) : ℝ))
    (ae_of_all _ fun ω' ↦ by
      rw [Real.norm_of_nonneg (hSlim_bdd m₀ ω').1]; exact (hSlim_bdd m₀ ω').2)
  have h1 : ‖charFun (P.map (W_n n)) u - charFun (P.map (S_n m₀ n)) u‖ ≤
      |u| * (∫ ω, W_n n ω ∂P - ∫ ω, S_n m₀ n ω ∂P) := by
    have hW_int_n := integrable_pureRenewalKernel (P := P) hΔ'_meas hr0 (by omega)
      (hht.renewalQuantile_pos hn2)
    have h_eq : ∫ ω, |W_n n ω - S_n m₀ n ω| ∂P = ∫ ω, W_n n ω ∂P - ∫ ω, S_n m₀ n ω ∂P := by
      rw [integral_congr_ae
          (ae_of_all _ fun ω ↦ abs_of_nonneg (sub_nonneg.mpr (hSn_le_W m₀ hn2 ω))),
        integral_sub hW_int_n hint_Sm₀]
    rw [← h_eq]
    exact norm_charFun_sub_le (hW_n_meas n) (hSn_meas m₀ n).aemeasurable
      (hW_int_n.sub hint_Sm₀).abs u
  have h2 : ‖charFun (P'.map (S_lim m₀)) u - charFun (P'.map W_lim) u‖ ≤
      |u| * (∫ ω', W_lim ω' ∂P' - ∫ ω', S_lim m₀ ω' ∂P') := by
    have h_eq :
        ∫ ω', |S_lim m₀ ω' - W_lim ω'| ∂P' = ∫ ω', W_lim ω' ∂P' - ∫ ω', S_lim m₀ ω' ∂P' := by
      rw [integral_congr_ae ((hSlim_le_W m₀).mono fun ω' hle ↦ by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]),
        integral_sub hW_int_P' hint_Slim_m₀]
    rw [← h_eq]
    exact norm_charFun_sub_le (hSlim_meas m₀).aemeasurable hW_lim_meas.aemeasurable
      (hint_Slim_m₀.sub hW_int_P').abs u
  have h1_lt : |u| * (∫ ω, W_n n ω ∂P - ∫ ω, S_n m₀ n ω ∂P) < ε / 2 := by
    have hdW : |∫ ω, W_n n ω ∂P - ∫ ω', W_lim ω' ∂P'| < ε / (8 * |u|) := by
      rw [hW_lim_eval]; simpa [Real.dist_eq] using hN_W n hn_W
    have hdS : |∫ ω, S_n m₀ n ω ∂P - ∫ ω', S_lim m₀ ω' ∂P'| < ε / (8 * |u|) := by
      simpa [Real.dist_eq] using hN_S n hn_S
    have hsum : (∫ ω, W_n n ω ∂P - ∫ ω, S_n m₀ n ω ∂P) <
        ε / (8 * |u|) + ε / (8 * |u|) + ε / (4 * |u|) := by
      linarith [(abs_lt.mp hdW).2, (abs_lt.mp hdS).1, (abs_lt.mp hm₀_diff).2]
    calc |u| * (∫ ω, W_n n ω ∂P - ∫ ω, S_n m₀ n ω ∂P)
        < |u| * (ε / (8 * |u|) + ε / (8 * |u|) + ε / (4 * |u|)) :=
          mul_lt_mul_of_pos_left hsum hu_pos
      _ = ε / 2 := by field_simp [hu_pos.ne']; ring
  have h2_lt : |u| * (∫ ω', W_lim ω' ∂P' - ∫ ω', S_lim m₀ ω' ∂P') < ε / 4 :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hu_pos.le).trans_lt
      ((mul_lt_mul_of_pos_left hm₀_diff hu_pos).trans_eq (by field_simp [hu_pos.ne']))
  have h1_d : dist (charFun (P.map (W_n n)) u) (charFun (P.map (S_n m₀ n)) u) < ε / 2 := by
    simpa [dist_eq_norm] using h1.trans_lt h1_lt
  have h2_d : dist (charFun (P'.map (S_lim m₀)) u) (charFun (P'.map W_lim) u) < ε / 4 := by
    simpa [dist_eq_norm] using h2.trans_lt h2_lt
  have hmid_d : dist (charFun (P.map (S_n m₀ n)) u) (charFun (P'.map (S_lim m₀)) u) < ε / 4 :=
    hN_cf n hn_cf
  have htri1 := dist_triangle (charFun (P.map (W_n n)) u) (charFun (P.map (S_n m₀ n)) u)
    (charFun (P'.map W_lim) u)
  have htri2 := dist_triangle (charFun (P.map (S_n m₀ n)) u) (charFun (P'.map (S_lim m₀)) u)
    (charFun (P'.map W_lim) u)
  linarith

/-- **Distributional convergence of the scaled renewal double sum (`\label{limit_ind_dist}`,
`subsampling.tex:698-701`)**: for $0 < d < 1 / 2$ and $1 - 2d < \alpha < 1$,
`scaledRenewalDoubleSum σ_X τ b d n` converges in distribution to
$\tilde{C}_d \Gamma(1 - \alpha)^{(2d - 1) / \alpha} \int_{[0, 1]^2} |L_x - L_y|^{2d - 1}\,dx\,dy$
under `stableSubordinatorProb α`. -/
theorem tendstoInDistribution_scaledRenewalDoubleSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ_X : ℤ → ℝ} (hσ_symm : ∀ h : ℤ, σ_X (-h) = σ_X h)
    {d C_tilde : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2)
    (hasymp : Tendsto (fun h : ℕ ↦ σ_X (h : ℤ) / (h : ℝ) ^ (2 * d - 1)) atTop (𝓝 C_tilde))
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    {α : ℝ} {ℓ : ℝ → ℝ} (hht : HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) α ℓ)
    (hrα : 1 - 2 * d < α) (hα1 : α < 1) :
    TendstoInDistribution
      (scaledRenewalDoubleSum σ_X τ (renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ))) d) atTop
      (fun ω' ↦ C_tilde * Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
        subordinatorDoubleIntegral (stableSubordinator α) d ω')
      (fun _ ↦ P) (stableSubordinatorProb α) := by
  let r : ℝ := 1 - 2 * d
  have hr0 : 0 < r := by dsimp [r]; linarith
  let b : ℕ → ℝ := renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ))
  let Δ' : ℕ → Ω → ℝ := fun i ω ↦ (τ (i + 1) ω : ℝ)
  have hΔ'_meas : ∀ j, Measurable (Δ' j) := fun j ↦
    (Measurable.of_discrete : Measurable fun m : ℕ ↦ (m : ℝ)).comp (hτ_meas (j + 1))
  have hW_dist :=
    tendstoInDistribution_pureRenewalKernel hτ_indep hτ_ident hτ_meas hht hα1 hd0 hd1 hrα
  have hCW_dist := hW_dist.continuous_comp
    (continuous_const.mul continuous_id : Continuous fun x : ℝ ↦ C_tilde * x)
  have hL1 := tendsto_integral_abs_scaledRenewalDoubleSum_sub hσ_symm hd1 hasymp hτ_pos hτ_indep
    hτ_ident hτ_meas hht hrα hα1
  have hlim_eq : (fun ω' ↦ C_tilde * (Real.Gamma (1 - α) ^ (-r / α) *
        subordinatorDoubleIntegral (stableSubordinator α) d ω')) =
      fun ω' ↦ C_tilde * Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
        subordinatorDoubleIntegral (stableSubordinator α) d ω' := by
    ext ω'; dsimp [r]; rw [show -(1 - 2 * d) / α = (2 * d - 1) / α by ring, mul_assoc]
  rw [← hlim_eq]
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hCW_dist
    (fun n ↦ (measurable_scaledRenewalDoubleSum σ_X hτ_meas b d n).aemeasurable) fun ε hε ↦ ?_
  have hmark : Tendsto (fun n : ℕ ↦ ε⁻¹ * ∫ ω, |scaledRenewalDoubleSum σ_X τ b d n ω -
      C_tilde * pureRenewalKernel Δ' b r n ω| ∂P) atTop (𝓝 0) := by
    simpa only [mul_zero] using hL1.const_mul ε⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmark
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hbn_pos := hht.renewalQuantile_pos hn2
  have hint_abs := ((integrable_scaledRenewalDoubleSum (P := P) hσ_symm hd1 hasymp hτ_meas
    (by omega) hbn_pos).sub
    ((integrable_pureRenewalKernel (P := P) hΔ'_meas hr0 (by omega) hbn_pos).const_mul C_tilde)).abs
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ abs_nonneg _) hint_abs ε
  have hset_eq :
      {ω | ε ≤ dist (scaledRenewalDoubleSum σ_X τ b d n ω)
        (((fun _ : ℝ ↦ C_tilde) * fun x : ℝ ↦ x) (pureRenewalKernel Δ' b r n ω))} =
      {ω | ε ≤ |scaledRenewalDoubleSum σ_X τ b d n ω -
        C_tilde * pureRenewalKernel Δ' b r n ω|} := by
    ext ω; simp [Real.dist_eq]
  change P.real {ω | ε ≤ dist (scaledRenewalDoubleSum σ_X τ b d n ω)
      (((fun _ : ℝ ↦ C_tilde) * fun x : ℝ ↦ x) (pureRenewalKernel Δ' b r n ω))} ≤ _
  rw [hset_eq]
  exact (le_inv_mul_iff₀ hε).mpr (by simpa [mul_comm ε] using hmarkov)

end DistributionalConvergence

/-! ### 4. Ratio Convergence and Joint Normal Variance Mixture Limit (`\label{conditional3}`) -/

section RatioAndJointConvergence

/-- **Ratio convergence (`\label{conditional3}`, Step 1)**: dividing `scaledRenewalDoubleSum`
by its expectation cancels $\tilde{C}_d \Gamma(1 - \alpha)^{(2d - 1) / \alpha}$ and converges in
distribution to `canonicalRandomVarianceZ α d` under `stableSubordinatorProb α`. -/
theorem tendstoInDistribution_ratio_scaledRenewalDoubleSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ_X : ℤ → ℝ} (hσ_symm : ∀ h : ℤ, σ_X (-h) = σ_X h)
    {d C_tilde : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) (hC : 0 < C_tilde)
    (hasymp : Tendsto (fun h : ℕ ↦ σ_X (h : ℤ) / (h : ℝ) ^ (2 * d - 1)) atTop (𝓝 C_tilde))
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    {α : ℝ} {ℓ : ℝ → ℝ} (hht : HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) α ℓ)
    (hrα : 1 - 2 * d < α) (hα1 : α < 1) :
    let b := renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ))
    TendstoInDistribution
      (fun n ω ↦ scaledRenewalDoubleSum σ_X τ b d n ω /
        ∫ ω', scaledRenewalDoubleSum σ_X τ b d n ω' ∂P)
      atTop (canonicalRandomVarianceZ α d) (fun _ ↦ P) (stableSubordinatorProb α) := by
  intro b
  let r : ℝ := 1 - 2 * d
  have hr0 : 0 < r := by dsimp [r]; linarith
  let c : ℝ := C_tilde * Real.Gamma (1 - α) ^ ((2 * d - 1) / α) * (nvmNormConst α (1 - 2 * d))⁻¹
  have hΓ_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hc_pos : 0 < c :=
    mul_pos (mul_pos hC (Real.rpow_pos_of_pos hΓ_pos _)) (inv_pos.mpr (nvmNormConst_pos hr0 hrα))
  have hnum := tendstoInDistribution_scaledRenewalDoubleSum hσ_symm hd0 hd1 hasymp hτ_pos hτ_indep
    hτ_ident hτ_meas hht hrα hα1
  have hden := tendsto_integral_scaledRenewalDoubleSum hσ_symm hd0 hd1 hasymp hτ_pos hτ_indep
    hτ_ident hτ_meas hht hrα hα1
  have hdiv := hnum.div_of_tendsto_measure_abs_sub_ge hc_pos.ne' (s := fun n _ ↦
    ∫ ω', scaledRenewalDoubleSum σ_X τ b d n ω' ∂P) (fun _ ↦ aemeasurable_const) fun ε hε ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hden.eventually (Metric.ball_mem_nhds c hε)] with n hn
    rw [Real.dist_eq] at hn
    have hemp : {ω : Ω | ε ≤ |∫ ω', scaledRenewalDoubleSum σ_X τ b d n ω' ∂P - c|} = ∅ := by
      ext ω; exact ⟨fun h ↦ absurd h (not_le_of_gt hn), False.elim⟩
    rw [hemp, measureReal_empty]
  have hlim_eq : (fun ω' ↦ C_tilde * Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
        subordinatorDoubleIntegral (stableSubordinator α) d ω' / c) =
      canonicalRandomVarianceZ α d := by
    ext ω'
    rw [canonicalRandomVarianceZ_def, randomVarianceZ_def]
    dsimp only [c]
    have hΓr_ne : Real.Gamma (1 - α) ^ ((2 * d - 1) / α) ≠ 0 :=
      (Real.rpow_pos_of_pos hΓ_pos _).ne'
    have hN_ne : nvmNormConst α (1 - 2 * d) ≠ 0 := (nvmNormConst_pos hr0 hrα).ne'
    field_simp [hC.ne', hΓr_ne, hN_ne]
  exact hlim_eq ▸ hdiv

/-- **Joint conditional variance ratio and normalized sum limit (`\label{conditional3}`)**:
for a causal long-memory linear process (`IsLongMemoryFilter a d C_d`, $0 < d < 1 / 2$) sampled at
i.i.d. heavy-tailed renewal epochs ($1 - 2d < \alpha < 1$), the pair
$(R_n(T), S'_n(X, T))$ converges in distribution to $(Z_{\lim}, N_{\lim})$ where
$Z_{\lim} \sim Z(\alpha, d)$ and $N_{\lim} \sim \mathcal{N}(0, 1)$ are independent. -/
theorem tendstoInDistribution_condVarRatio_prod_normalizedSum {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq)
    (hε_var : Var[ε 0; P] = σSq) {τ : ℕ → Ω → ℕ}
    (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    {α : ℝ} {ℓ : ℝ → ℝ} (hht : HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) α ℓ)
    (hrα : 1 - 2 * d < α) (hα1 : α < 1)
    {Z_lim N_lim : Ω' → ℝ}
    (hZ_law : HasLaw Z_lim ((stableSubordinatorProb α).map (canonicalRandomVarianceZ α d)) P')
    (hN_law : HasLaw N_lim (gaussianReal 0 1) P') (hIndep : IndepFun Z_lim N_lim P') :
    TendstoInDistribution
      (fun n ω ↦ ((Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω /
          Var[sampledLinearSum a ε τ n; P],
        sampledLinearNormalizedSum a ε τ P n ω))
      atTop (fun ω' ↦ (Z_lim ω', N_lim ω')) (fun _ ↦ P) P' := by
  have hd0 := ha.1; have hd1 := ha.2.1; have hCd := ha.2.2.1
  have ha_sq := ha.summable_sq
  let σ_X : ℤ → ℝ := linearAutocov a σSq
  have hσ_symm : ∀ h : ℤ, σ_X (-h) = σ_X h := linearAutocov_neg a σSq
  let C_tilde : ℝ := surgailisCoeff σSq d C_d
  have hC_pos : 0 < C_tilde := surgailisCoeff_pos hσ hd0 hd1 hCd
  have hasymp := tendsto_linearAutocov_div_rpow ha σSq
  let b : ℕ → ℝ := renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ))
  let W : ℕ → Ω → ℝ := fun n ω ↦
    scaledRenewalDoubleSum σ_X τ b d n ω / ∫ ω', scaledRenewalDoubleSum σ_X τ b d n ω' ∂P
  have hW_meas : ∀ n, Measurable[renewalSigma τ] (W n) := fun n ↦
    (measurable_renewalSigma_scaledRenewalDoubleSum σ_X τ b d n).div_const _
  have hZ_meas : Measurable (hZ_law.aemeasurable.mk Z_lim) := hZ_law.aemeasurable.measurable_mk
  have hW_can := tendstoInDistribution_ratio_scaledRenewalDoubleSum hσ_symm hd0 hd1 hC_pos hasymp
    hτ_pos hτ_indep hτ_ident hτ_meas hht hrα hα1
  have hW_dist : TendstoInDistribution W atTop (hZ_law.aemeasurable.mk Z_lim) (fun _ ↦ P) P' := by
    refine ⟨fun n ↦ ((hW_meas n).mono (renewalSigma_le hτ_meas) le_rfl).aemeasurable,
      hZ_meas.aemeasurable, ?_⟩
    have hmap : (⟨P'.map (hZ_law.aemeasurable.mk Z_lim), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(stableSubordinatorProb α).map (canonicalRandomVarianceZ α d), inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective
        ((Measure.map_congr hZ_law.aemeasurable.ae_eq_mk.symm).trans hZ_law.map_eq)
    rw [hmap]; exact hW_can.tendsto
  have hIndep' : IndepFun (hZ_law.aemeasurable.mk Z_lim) N_lim P' :=
    hIndep.congr hZ_law.aemeasurable.ae_eq_mk EventuallyEq.rfl
  have hprod_mk := tendstoInDistribution_prod_of_renewalSigma_measurable ha hε_indep hε_ident
    hε_meas hε_mem hε_mean hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hW_meas hZ_meas
    hW_dist hN_law hIndep'
  have hR_meas (n : ℕ) : Measurable
      (fun ω ↦ (Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω /
        Var[sampledLinearSum a ε τ n; P]) :=
    ((stronglyMeasurable_condVar.mono (renewalSigma_le hτ_meas)).measurable).div_const _
  have hS_meas (n : ℕ) : Measurable (sampledLinearNormalizedSum a ε τ P n) := by
    rw [show sampledLinearNormalizedSum a ε τ P n = fun ω ↦
        (√((Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω))⁻¹ *
          detRenewalSum a n ((fun ω i ↦ τ i ω) ω, (fun ω j ↦ ε j ω) ω) by
      ext ω; rw [sampledLinearNormalizedSum_apply, detRenewalSum_comp_eq]]
    exact ((stronglyMeasurable_condVar.mono (renewalSigma_le hτ_meas)).measurable.sqrt.inv).mul
      ((measurable_detRenewalSum a n).comp ((measurable_pi_iff.mpr hτ_meas).prodMk
        (measurable_pi_iff.mpr hε_meas)))
  have hcv_ae (n : ℕ) (hn : 2 ≤ n) :
      Var[sampledLinearSum a ε τ n; P | renewalSigma τ] =ᵐ[P] fun ω ↦
        ((n : ℝ) ^ 2 * b n ^ (2 * d - 1)) * scaledRenewalDoubleSum σ_X τ b d n ω := by
    have hbn_pos := hht.renewalQuantile_pos hn
    have hfac_ne : (n : ℝ) ^ 2 * b n ^ (2 * d - 1) ≠ 0 :=
      (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (by omega)))
        (Real.rpow_pos_of_pos hbn_pos _)).ne'
    filter_upwards [condVariance_sampledLinearSum_ae_eq_sum_autocov ha_sq hε_indep hε_ident
      hε_meas hε_mem hε_mean hτ_meas hτε n] with ω hω
    rw [hω, scaledRenewalDoubleSum_apply, ← mul_assoc, mul_inv_cancel₀ hfac_ne, one_mul, hε_var]
  have hvar_eq (n : ℕ) (hn : 2 ≤ n) :
      Var[sampledLinearSum a ε τ n; P] =
        ((n : ℝ) ^ 2 * b n ^ (2 * d - 1)) * ∫ ω, scaledRenewalDoubleSum σ_X τ b d n ω ∂P := by
    have hmem :=
      memLp_two_sampledLinearSum ha_sq hε_indep hε_ident hε_meas hε_mem hε_mean hτ_meas hτε n
    have hce0 := condExp_sampledLinearSum_ae_eq_zero ha_sq hε_indep hε_ident hε_meas hε_mem
      hε_mean hτ_meas hτε n
    have hmean : ∫ ω, sampledLinearSum a ε τ n ω ∂P = 0 := by
      rw [← integral_condExp (renewalSigma_le hτ_meas), integral_congr_ae hce0]; simp
    have hsq_eq : (fun ω ↦ sampledLinearSum a ε τ n ω ^ 2) =ᵐ[P] fun ω ↦
        (sampledLinearSum a ε τ n ω - P[sampledLinearSum a ε τ n | renewalSigma τ] ω) ^ 2 := by
      filter_upwards [hce0] with ω h0; rw [h0, Pi.zero_apply, sub_zero]
    rw [variance_eq_integral hmem.aemeasurable, hmean]
    simp_rw [sub_zero]
    rw [integral_congr_ae hsq_eq, ← integral_condExp (renewalSigma_le hτ_meas)]
    change ∫ ω, (Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω ∂P = _
    rw [integral_congr_ae (hcv_ae n hn), integral_const_mul]
  have hae_pair : ∀ᶠ n : ℕ in atTop,
      (fun ω ↦ (W n ω, sampledLinearNormalizedSum a ε τ P n ω)) =ᵐ[P]
        fun ω ↦ ((Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω /
          Var[sampledLinearSum a ε τ n; P], sampledLinearNormalizedSum a ε τ P n ω) := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hbn_pos := hht.renewalQuantile_pos hn2
    have hfac_ne : (n : ℝ) ^ 2 * b n ^ (2 * d - 1) ≠ 0 :=
      (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (by omega)))
        (Real.rpow_pos_of_pos hbn_pos _)).ne'
    filter_upwards [hcv_ae n hn2] with ω hω
    ext <;> [skip; rfl]
    dsimp only [W]
    rw [hω, hvar_eq n hn2, mul_div_mul_left _ _ hfac_ne]
  refine ⟨fun n ↦ ((hR_meas n).prodMk (hS_meas n)).aemeasurable,
    hZ_law.aemeasurable.prodMk hN_law.aemeasurable, ?_⟩
  have hlim_eq : (⟨P'.map (fun ω' ↦ (Z_lim ω', N_lim ω')), inferInstance⟩ :
        ProbabilityMeasure (ℝ × ℝ)) =
      ⟨P'.map (fun ω' ↦ (hZ_law.aemeasurable.mk Z_lim ω', N_lim ω')), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_congr
      (hZ_law.aemeasurable.ae_eq_mk.mono fun ω' hω' ↦ Prod.ext hω' rfl))
  rw [hlim_eq]
  refine hprod_mk.tendsto.congr' (hae_pair.mono fun n hn ↦ ?_)
  exact ProbabilityMeasure.toMeasure_injective (Measure.map_congr hn)

/-- **Canonical target-space form of `\label{conditional3}`**: specializes
`tendstoInDistribution_condVarRatio_prod_normalizedSum` to the product probability space
`(stableSubordinatorProb α).prod (gaussianReal 0 1)` with first coordinate
`canonicalRandomVarianceZ α d` and second coordinate standard normal. -/
theorem tendstoInDistribution_condVarRatio_prod_normalizedSum_canonical {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq)
    (hε_var : Var[ε 0; P] = σSq) {τ : ℕ → Ω → ℕ}
    (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    {α : ℝ} {ℓ : ℝ → ℝ} (hht : HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) α ℓ)
    (hrα : 1 - 2 * d < α) (hα1 : α < 1) :
    TendstoInDistribution
      (fun n ω ↦ ((Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω /
          Var[sampledLinearSum a ε τ n; P],
        sampledLinearNormalizedSum a ε τ P n ω))
      atTop (fun ω' : Measure (ℝ × ℝ) × ℝ ↦ (canonicalRandomVarianceZ α d ω'.1, ω'.2))
      (fun _ ↦ P) ((stableSubordinatorProb α).prod (gaussianReal 0 1)) := by
  let P' : Measure (Measure (ℝ × ℝ) × ℝ) := (stableSubordinatorProb α).prod (gaussianReal 0 1)
  have hZ_law : HasLaw (fun ω' : Measure (ℝ × ℝ) × ℝ ↦ canonicalRandomVarianceZ α d ω'.1)
      ((stableSubordinatorProb α).map (canonicalRandomVarianceZ α d)) P' := by
    refine ⟨((measurable_canonicalRandomVarianceZ α d).comp measurable_fst).aemeasurable, ?_⟩
    rw [show (fun ω' : Measure (ℝ × ℝ) × ℝ ↦ canonicalRandomVarianceZ α d ω'.1) =
        canonicalRandomVarianceZ α d ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_canonicalRandomVarianceZ α d) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hN_law : HasLaw (Prod.snd : Measure (ℝ × ℝ) × ℝ → ℝ) (gaussianReal 0 1) P' :=
    ⟨measurable_snd.aemeasurable, by simp [P', Measure.map_snd_prod]⟩
  have hIndep : IndepFun (fun ω' : Measure (ℝ × ℝ) × ℝ ↦ canonicalRandomVarianceZ α d ω'.1)
      Prod.snd P' := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B _ _
    have hpre1 : (fun ω' : Measure (ℝ × ℝ) × ℝ ↦ canonicalRandomVarianceZ α d ω'.1) ⁻¹' A =
        (canonicalRandomVarianceZ α d ⁻¹' A) ×ˢ Set.univ := by ext ⟨_, _⟩; simp
    have hpre2 : (Prod.snd : Measure (ℝ × ℝ) × ℝ → ℝ) ⁻¹' B = Set.univ ×ˢ B := by
      ext ⟨_, _⟩; simp
    rw [hpre1, hpre2, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, Measure.prod_prod,
      Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
  exact tendstoInDistribution_condVarRatio_prod_normalizedSum ha hε_indep hε_ident hε_meas hε_mem
    hε_mean hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hht hrα hα1 hZ_law hN_law hIndep

end RatioAndJointConvergence

end Papers.arxiv_2409_09498

end
