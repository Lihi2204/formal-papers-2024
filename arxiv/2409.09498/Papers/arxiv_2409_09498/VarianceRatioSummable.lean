module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v2,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09498.VarianceRatioCore

import PaperLib.Probability.Ergodic.StationaryProcess
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries

/-!
# Summable and Extreme Heavy-Tail Variance Ratio Convergence

Formalizes $R_n(T) \xrightarrow{P} 1$ under absolute summability of sampled autocovariances,
for $0 < \alpha < 1 - 2d$, and at the critical summable boundary $\alpha = 1 - 2d$ with
$\sum b_h^{-(1-2d)} < \infty$ (`arXiv:2409.09498`).

* `tendsto_inv_nat_mul_variance_and_ratio_summable`
* `tendstoInMeasure_sampledVarianceRatio_summable`
* `tendstoInMeasure_sampledVarianceRatio_of_lt_one_sub_two_d`
* `tendstoInMeasure_sampledVarianceRatio_critical_summable`
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_09498

/-! ### 3. Regime 2: Summable Autocovariance and $0 < \alpha \le 1 - 2d$ -/

section SummableAndExtremeHeavyTailRegime

lemma tendsto_den_and_ratio_of_tendsto_l1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hε_var : Var[ε 0; P] = σSq) {τ : ℕ → Ω → ℕ}
    (hτ_indep : iIndepFun τ P) (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P)
    (hτ_meas : ∀ i, Measurable (τ i)) (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    {a_scale : ℕ → ℝ} (ha_pos : ∀ᶠ n : ℕ in atTop, 0 < a_scale n) {L : ℝ} (hL : 0 < L)
    (hl1 : Tendsto (fun n : ℕ ↦
      ∫ ω, |scaledAutocovDoubleSum a σSq τ a_scale n ω - L| ∂P) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Var[sampledLinearSum a ε τ n; P] / a_scale n) atTop (𝓝 L) ∧
      TendstoInMeasure P (sampledVarianceRatio a ε τ P) atTop (fun _ ↦ (1 : ℝ)) := by
  have hnum_int := integrable_scaledAutocovDoubleSum (P := P) ha σSq hτ_meas a_scale
  have hden_eq (n : ℕ) : Var[sampledLinearSum a ε τ n; P] / a_scale n =
      ∫ ω, scaledAutocovDoubleSum a σSq τ a_scale n ω ∂P := by
    rw [variance_sampledLinearSum_eq_sum_sampledLinearAutocov ha.summable_sq hε_indep hε_ident
      hε_meas hε_mem hε_mean hτ_indep hτ_ident hτ_meas hτε n, hε_var,
      sum_sampledLinearAutocov_div_eq_integral ha σSq hτ_indep hτ_ident hτ_meas a_scale n]
  have hden_diff : Tendsto (fun n : ℕ ↦ |Var[sampledLinearSum a ε τ n; P] / a_scale n - L|)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl1
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun n ↦ by
        rw [hden_eq n, show (∫ ω, scaledAutocovDoubleSum a σSq τ a_scale n ω ∂P) - L =
            ∫ ω, (scaledAutocovDoubleSum a σSq τ a_scale n ω - L) ∂P by
          rw [integral_sub (hnum_int n) (integrable_const L)]; simp]
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun ω ↦ scaledAutocovDoubleSum a σSq τ a_scale n ω - L))
  have hden_lim :
      Tendsto (fun n : ℕ ↦ Var[sampledLinearSum a ε τ n; P] / a_scale n) atTop (𝓝 L) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simpa only [Real.norm_eq_abs] using hden_diff
  refine ⟨hden_lim, MeasureTheory.tendstoInMeasure_iff_measureReal_norm.mpr fun δ hδ ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [add_zero, zero_div] using (hl1.add hden_diff).div_const (δ * (L / 2)))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [ha_pos, hden_lim.eventually (Ici_mem_nhds (half_lt_self hL))] with n han hdn
  set den_n := Var[sampledLinearSum a ε τ n; P] / a_scale n
  have hdn_pos : 0 < den_n := (half_pos hL).trans_le hdn
  have hae_ratio : sampledVarianceRatio a ε τ P n =ᵐ[P]
      fun ω ↦ scaledAutocovDoubleSum a σSq τ a_scale n ω / den_n := by
    filter_upwards [sampledVarianceRatio_ae_eq ha.summable_sq hε_indep hε_ident hε_meas hε_mem
      hε_mean hε_var hτ_indep hτ_ident hτ_meas hτε n] with ω hω
    rw [scaledAutocovDoubleSum_apply, hω]
    have hden_n : den_n = (∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
        sampledLinearAutocov P a σSq τ ((k : ℤ) - (k' : ℤ))) / a_scale n := by
      dsimp only [den_n]
      rw [variance_sampledLinearSum_eq_sum_sampledLinearAutocov ha.summable_sq hε_indep
        hε_ident hε_meas hε_mem hε_mean hτ_indep hτ_ident hτ_meas hτε n, hε_var]
    rw [hden_n, div_div_div_cancel_right₀ han.ne']
  rw [measureReal_congr (s := {ω | δ ≤ ‖sampledVarianceRatio a ε τ P n ω - 1‖})
    (t := {ω | δ ≤ |scaledAutocovDoubleSum a σSq τ a_scale n ω / den_n - 1|})
    (hae_ratio.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, hω])]
  have hf_int : Integrable (fun ω ↦ |scaledAutocovDoubleSum a σSq τ a_scale n ω / den_n - 1|) P :=
    by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (((hnum_int n).div_const den_n).sub (integrable_const 1)).norm
  have hdiff_int : Integrable (fun ω ↦ |scaledAutocovDoubleSum a σSq τ a_scale n ω - L|) P := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hnum_int n).sub (integrable_const L)).norm
  have hint_le : ∫ ω, |scaledAutocovDoubleSum a σSq τ a_scale n ω / den_n - 1| ∂P ≤
      ((∫ ω, |scaledAutocovDoubleSum a σSq τ a_scale n ω - L| ∂P) + |den_n - L|) / (L / 2) := by
    refine (integral_mono hf_int
      ((hdiff_int.add (integrable_const |den_n - L|)).div_const (L / 2)) fun ω ↦ ?_).trans_eq
      (by
        dsimp only [Pi.add_apply]; rw [integral_div, integral_add hdiff_int (integrable_const _)]
        simp [integral_const])
    rw [div_sub_one hdn_pos.ne', abs_div, abs_of_pos hdn_pos]
    refine (div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hL) hdn).trans
      (div_le_div_of_nonneg_right ?_ (half_pos hL).le)
    dsimp only [Pi.add_apply]
    simpa only [sub_sub_sub_cancel_right] using
      abs_sub (scaledAutocovDoubleSum a σSq τ a_scale n ω - L) (den_n - L)
  rw [le_div_iff₀ (mul_pos hδ (half_pos hL)),
    show P.real _ * (δ * (L / 2)) = (δ * P.real _) * (L / 2) by ring]
  exact (mul_le_mul_of_nonneg_right (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ ↦ abs_nonneg _) hf_int δ) (half_pos hL).le).trans
    ((le_div_iff₀ (half_pos hL)).mp hint_le)

private lemma sum_sum_symm_triangular (n : ℕ) {H : ℕ → ℕ → ℝ} (hsym : ∀ k k', H k k' = H k' k)
    {g₀ : ℝ} (hdiag : ∀ k, H k k = g₀) :
    ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, H k k' =
      (n : ℝ) * g₀ + 2 * ∑ k ∈ Finset.range n, ∑ h ∈ Finset.range (n - 1 - k), H (k + 1 + h) k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ n, hdiag n]
    simp_rw [Finset.sum_range_succ (fun k' ↦ H _ k') n]
    rw [Finset.sum_add_distrib, ih, Finset.sum_congr rfl fun k _ ↦ hsym k n]
    have htri : ∑ k ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (n + 1 - 1 - k), H (k + 1 + h) k =
        ∑ k ∈ Finset.range n, ∑ h ∈ Finset.range (n - 1 - k), H (k + 1 + h) k +
          ∑ k ∈ Finset.range n, H n k := by
      rw [Finset.sum_range_succ, show n + 1 - 1 - n = 0 by omega, Finset.range_zero,
        Finset.sum_empty, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show n + 1 - 1 - k = (n - 1 - k) + 1 by omega, Finset.sum_range_succ,
        show k + 1 + (n - 1 - k) = n by omega]
    rw [htri, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_Icc_neg_symm (m : ℕ) {g : ℤ → ℝ} (hsym : ∀ j : ℤ, g (-j) = g j) :
    ∑ j ∈ Finset.Icc (-(m : ℤ)) m, g j = g 0 + 2 * ∑ h ∈ Finset.range m, g ((h + 1 : ℕ) : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hset : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) m)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hsym ((m + 1 : ℕ) : ℤ), ih,
      Finset.sum_range_succ]; ring

private lemma integrable_tsum_of_lintegral_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ m, Measurable (f m)) (hlt : ∑' m : ℕ, ∫⁻ ω, ‖f m ω‖ₑ ∂P < ∞) :
    Integrable (fun ω ↦ ∑' m : ℕ, f m ω) P := by
  refine ⟨(Measurable.tsum hf).aestronglyMeasurable, ?_⟩
  change ∫⁻ ω, ‖∑' m : ℕ, f m ω‖ₑ ∂P < ∞
  have hsum_lt := (lintegral_tsum fun m ↦ (hf m).eNorm.aemeasurable).trans_lt hlt
  refine (lintegral_mono_ae ?_).trans_lt hsum_lt
  filter_upwards [ae_lt_top (Measurable.tsum fun m ↦ (hf m).eNorm) hsum_lt.ne] with ω hω
  have hs : Summable (fun m : ℕ ↦ ‖f m ω‖) := (ENNReal.summable_toReal hω.ne).congr fun m ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]
  rw [Real.eNorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_le_ofReal (by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs)).trans_eq (by
    simp_rw [Real.norm_eq_abs] at hs ⊢
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hs]
    simp_rw [Real.eNorm_eq_ofReal_abs])

private lemma tendsto_l1_scaledAutocovDoubleSum_summable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d σSq : ℝ}
    (ha : IsLongMemoryFilter a d C_d) {τ : ℕ → Ω → ℕ} (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hsumm : Summable (fun h : ℕ ↦
      ∫ ω, |linearAutocov a σSq (linearRenewalTime τ h ω : ℤ)| ∂P)) :
    Tendsto (fun n : ℕ ↦ ∫ ω,
      |scaledAutocovDoubleSum a σSq τ (fun m : ℕ ↦ (m : ℝ)) n ω -
        (linearAutocov a σSq 0 +
          2 * ∑' h : ℕ, sampledLinearAutocov P a σSq τ ((h + 1 : ℕ) : ℤ))| ∂P)
      atTop (𝓝 0) := by
  obtain ⟨K, _, hbd⟩ := exists_const_bound_abs_linearAutocov ha σSq
  let c : ℕ → ℝ := fun h ↦ ∫ ω, |linearAutocov a σSq (linearRenewalTime τ (h + 1) ω : ℤ)| ∂P
  have hc_summ : Summable c := (summable_nat_add_iff 1).mpr hsumm
  let term (k h : ℕ) (ω : Ω) : ℝ :=
    linearAutocov a σSq ((∑ j ∈ Finset.range (h + 1), τ (k + 1 + j) ω : ℕ) : ℤ)
  let Z : ℕ → Ω → ℝ := ProbabilityTheory.slidingBlockFactor
    (fun x : ℕ → ℕ ↦ ∑' h : ℕ, linearAutocov a σSq ((∑ j ∈ Finset.range (h + 1), x j : ℕ) : ℤ))
    (fun i ω ↦ τ (i + 1) ω)
  have hZ_erg : ProbabilityTheory.IsErgodicProcess Z P :=
    (ProbabilityTheory.isErgodicProcess_of_iIndepFun_identDistrib
      (X := fun i ω ↦ τ (i + 1) ω) (hτ_indep.precomp Nat.succ_injective)
      (fun i ↦ (hτ_ident (i + 1)).trans (hτ_ident 1).symm)).slidingBlockFactor
      (Measurable.tsum fun _ ↦
        (Measurable.of_discrete (f := fun s : ℕ ↦ linearAutocov a σSq (s : ℤ))).comp
          (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j))
  have hf_meas : ∀ k h : ℕ, Measurable (term k h) := fun k _ ↦
    (Measurable.of_discrete (f := fun s : ℕ ↦ linearAutocov a σSq (s : ℤ))).comp
      (Finset.measurable_sum _ fun j _ ↦ hτ_meas (k + 1 + j))
  have hf_int : ∀ k h : ℕ, Integrable (term k h) P := fun k h ↦
    Integrable.of_bound (hf_meas k h).aestronglyMeasurable K
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hbd _)
  have hf_ident : ∀ k h : ℕ, IdentDistrib (fun ω ↦ ∑ j ∈ Finset.range (h + 1), τ (k + 1 + j) ω)
      (linearRenewalTime τ (h + 1)) P P := fun k h ↦ by
    rw [show (fun ω ↦ ∑ j ∈ Finset.range (h + 1), τ (k + 1 + j) ω) =
        fun ω ↦ ∑ i ∈ Finset.Ico (k + 1) ((k + 1) + (h + 1)), τ i ω by
      ext ω; simpa only [Nat.add_sub_cancel_left] using
        (Finset.sum_Ico_eq_sum_range (fun i ↦ τ i ω) (k + 1) ((k + 1) + (h + 1))).symm,
      funext (linearRenewalTime_apply τ (h + 1))]
    exact identDistrib_sum_Ico_range hτ_indep hτ_ident hτ_meas (k + 1) (h + 1)
  have hf_abs_eq : ∀ k h : ℕ, ∫ ω, |term k h ω| ∂P = c h := fun k h ↦
    ((hf_ident k h).comp (u := fun s : ℕ ↦ |linearAutocov a σSq (s : ℤ)|)
      Measurable.of_discrete).integral_eq
  have hZ_eq : ∀ k (ω : Ω), Z k ω = ∑' h : ℕ, term k h ω := fun _ ω ↦ by
    simp only [Z, ProbabilityTheory.slidingBlockFactor_apply, term]
    congr 1; ext _; congr 1; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TauCeti.Probability.processShift_apply]; exact congrArg (fun idx ↦ τ idx ω) (by omega)
  have hlint_lt : ∀ k q : ℕ, ∑' m : ℕ, ∫⁻ ω, ‖|term k (m + q) ω|‖ₑ ∂P < ∞ := fun k q ↦ by
    have heq (m : ℕ) : ∫⁻ ω, ‖|term k (m + q) ω|‖ₑ ∂P = ENNReal.ofReal (c (m + q)) := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (by
        simpa only [Real.norm_eq_abs] using (hf_int k (m + q)).norm)]
      simpa only [Real.norm_eq_abs, abs_abs] using congrArg ENNReal.ofReal (hf_abs_eq k (m + q))
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      ((summable_nat_add_iff q).mpr hc_summ)]
    exact ENNReal.ofReal_lt_top
  have hlint_lt0 (k : ℕ) : ∑' h : ℕ, ∫⁻ ω, ‖term k h ω‖ₑ ∂P < ∞ := by
    simpa only [Nat.add_zero, Real.eNorm_eq_ofReal_abs, abs_abs] using hlint_lt k 0
  have hae_summ (k : ℕ) : ∀ᵐ ω ∂P, Summable (fun h : ℕ ↦ ‖term k h ω‖) := by
    have hlt := (lintegral_tsum fun h ↦ (hf_meas k h).eNorm.aemeasurable).trans_lt (hlint_lt0 k)
    filter_upwards [ae_lt_top (Measurable.tsum fun h ↦ (hf_meas k h).eNorm) hlt.ne] with ω hω
    exact (ENNReal.summable_toReal hω.ne).congr fun _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]
  have hZ_k_int (k : ℕ) : Integrable (Z k) P :=
    (integrable_tsum_of_lintegral_lt_top (hf_meas k) (hlint_lt0 k)).congr
      (ae_of_all _ fun ω ↦ (hZ_eq k ω).symm)
  have hZ0_mean : ∫ ω, Z 0 ω ∂P = ∑' h : ℕ, sampledLinearAutocov P a σSq τ ((h + 1 : ℕ) : ℤ) := by
    rw [funext (hZ_eq 0),
      integral_tsum (fun h ↦ (hf_meas 0 h).aestronglyMeasurable) (hlint_lt0 0).ne]
    exact tsum_congr fun h ↦ by
      simpa only [Function.comp_def, term, sampledLinearAutocov_apply, Int.natAbs_natCast]
        using ((hf_ident 0 h).comp (u := fun s : ℕ ↦ linearAutocov a σSq (s : ℤ))
          Measurable.of_discrete).integral_eq
  have hcesaro_Z : Tendsto (fun n : ℕ ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Z k ω -
      ∑' h : ℕ, sampledLinearAutocov P a σSq τ ((h + 1 : ℕ) : ℤ)| ∂P) atTop (𝓝 0) := by
    simpa only [id_eq, hZ0_mean] using hZ_erg.tendsto_l1_cesaro_integral measurable_id (hZ_k_int 0)
  have htail_lim : Tendsto (fun q : ℕ ↦ ∑' m : ℕ, c (m + q)) atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := ∑' h : ℕ, c h)).sub hc_summ.hasSum.tendsto_sum_nat
    rw [sub_self] at hsub; exact hsub.congr fun q ↦ by linarith [hc_summ.sum_add_tsum_nat_add q]
  have hsum_rem_int (n : ℕ) : Integrable (fun ω ↦ ∑ k ∈ Finset.range n,
      ((∑ h ∈ Finset.range (n - 1 - k), term k h ω) - Z k ω)) P :=
    integrable_finsetSum _ fun k _ ↦ (integrable_finsetSum _ fun h _ ↦ hf_int k h).sub (hZ_k_int k)
  have hrem_l1 : Tendsto (fun n : ℕ ↦ ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      ((∑ h ∈ Finset.range (n - 1 - k), term k h ω) - Z k ω)| ∂P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail_lim.cesaro
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (eventually_ge_atTop 1 |>.mono fun n _ ↦ ?_)
    have hdiff_int (k : ℕ) : Integrable
        (fun ω ↦ |(∑ h ∈ Finset.range (n - 1 - k), term k h ω) - Z k ω|) P := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        ((integrable_finsetSum _ fun h _ ↦ hf_int k h).sub (hZ_k_int k)).norm
    have hstep_k (k : ℕ) : ∫ ω, |(∑ h ∈ Finset.range (n - 1 - k), term k h ω) - Z k ω| ∂P ≤
        ∑' m : ℕ, c (m + (n - 1 - k)) := by
      let q := n - 1 - k
      have hm_abs : ∀ m : ℕ, Measurable (fun ω ↦ |term k (m + q) ω|) :=
        fun m ↦ continuous_abs.measurable.comp (hf_meas k (m + q))
      have hae_le : ∀ᵐ ω ∂P, |(∑ h ∈ Finset.range q, term k h ω) - Z k ω| ≤
          ∑' m : ℕ, |term k (m + q) ω| := by
        filter_upwards [hae_summ k] with ω hω
        have := (Summable.of_norm hω).sum_add_tsum_nat_add q
        rw [show (∑ h ∈ Finset.range q, term k h ω) - Z k ω =
            -(∑' m : ℕ, term k (m + q) ω) by rw [hZ_eq k ω]; linarith, abs_neg]
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
          ((summable_nat_add_iff (f := fun h ↦ ‖term k h ω‖) q).mpr hω)
      exact (integral_mono_ae (hdiff_int k)
        (integrable_tsum_of_lintegral_lt_top hm_abs (hlint_lt k q)) hae_le).trans_eq
        ((integral_tsum (fun m ↦ (hm_abs m).aestronglyMeasurable) (hlint_lt k q).ne).trans
          (by simp_rw [hf_abs_eq]; rfl))
    have hlhs_int : Integrable (fun ω ↦ |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        ((∑ h ∈ Finset.range (n - 1 - k), term k h ω) - Z k ω)|) P := by
      simpa only [Real.norm_eq_abs] using ((hsum_rem_int n).const_mul (n : ℝ)⁻¹).norm
    calc ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            ((∑ h ∈ Finset.range (n - 1 - k), term k h ω) - Z k ω)| ∂P
        ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ ω,
            |(∑ h ∈ Finset.range (n - 1 - k), term k h ω) - Z k ω| ∂P :=
          (integral_mono hlhs_int
            ((integrable_finsetSum _ fun k _ ↦ hdiff_int k).const_mul (n : ℝ)⁻¹) fun ω ↦ by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
            (by rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hdiff_int k])
      _ ≤ (n : ℝ)⁻¹ * ∑ q ∈ Finset.range n, ∑' m : ℕ, c (m + q) := by
          rw [← Finset.sum_range_reflect (fun q ↦ ∑' m : ℕ, c (m + q)) n]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hstep_k k)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hub := (hrem_l1.add hcesaro_Z).const_mul 2; rw [add_zero, mul_zero] at hub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set A : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
    ((∑ h ∈ Finset.range (n - 1 - k), term k h ω) - Z k ω)
  set B : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Z k ω -
    ∑' h : ℕ, sampledLinearAutocov P a σSq τ ((h + 1 : ℕ) : ℤ)
  have hdecomp (ω : Ω) : scaledAutocovDoubleSum a σSq τ (fun m : ℕ ↦ (m : ℝ)) n ω -
      (linearAutocov a σSq 0 + 2 * ∑' h : ℕ, sampledLinearAutocov P a σSq τ ((h + 1 : ℕ) : ℤ)) =
      2 * A ω + 2 * B ω := by
    rw [scaledAutocovDoubleSum_apply]
    dsimp only [A, B]
    have htri := sum_sum_symm_triangular n
      (H := fun k k' ↦ linearAutocov a σSq
        ((linearRenewalTime τ (k + 1) ω : ℤ) - (linearRenewalTime τ (k' + 1) ω : ℤ)))
      (fun _ _ ↦ by rw [← linearAutocov_neg, neg_sub])
      (g₀ := linearAutocov a σSq 0) (fun _ ↦ by rw [sub_self])
    have htr_eq : ∑ k ∈ Finset.range n, ∑ h ∈ Finset.range (n - 1 - k),
        linearAutocov a σSq ((linearRenewalTime τ (k + 1 + h + 1) ω : ℤ) -
          (linearRenewalTime τ (k + 1) ω : ℤ)) =
        ∑ k ∈ Finset.range n, ∑ h ∈ Finset.range (n - 1 - k), term k h ω :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun h _ ↦ by
        dsimp only [term]; congr 1
        have := linearRenewalTime_sub_eq_sum τ (by omega : k + 1 ≤ k + 1 + (h + 1)) ω
        have := linearRenewalTime_mono τ (by omega : k + 1 ≤ k + 1 + (h + 1)) ω
        have := Finset.sum_Ico_eq_sum_range (fun i ↦ τ i ω) (k + 1) (k + 1 + (h + 1))
        rw [Nat.add_sub_cancel_left] at this
        rw [show k + 1 + h + 1 = k + 1 + (h + 1) by omega]; omega
    rw [htri, htr_eq, Finset.sum_sub_distrib]; field_simp [hn_pos.ne']; ring
  simp_rw [hdecomp]
  have h1_int : Integrable A P := (hsum_rem_int n).const_mul _
  have h2_int : Integrable B P :=
    ((integrable_finsetSum _ fun k _ ↦ hZ_k_int k).const_mul _).sub (integrable_const _)
  have h1_abs : Integrable (fun ω ↦ |A ω|) P := by simpa only [Real.norm_eq_abs] using h1_int.norm
  have h2_abs : Integrable (fun ω ↦ |B ω|) P := by simpa only [Real.norm_eq_abs] using h2_int.norm
  have hlhs_int : Integrable (fun ω ↦ |2 * A ω + 2 * B ω|) P := by
    simpa only [Real.norm_eq_abs, Pi.add_apply] using
      ((h1_int.const_mul 2).add (h2_int.const_mul 2)).norm
  refine (integral_mono hlhs_int ((h1_abs.add h2_abs).const_mul 2) fun ω ↦
    (abs_add_le _ _).trans_eq (by simp [abs_mul]; ring)).trans_eq ?_
  rw [integral_const_mul]; exact congrArg (2 * ·) (integral_add h1_abs h2_abs)

/-- Under absolute summability of the renewal-sampled autocovariances, the $n^{-1}$-scaled
unconditional variance converges to the strictly positive long-run variance
$\sigma_X(0) + 2 \sum_{h = 1}^\infty \sigma_Y(h) > 0$, and $R_n(T) \xrightarrow{P} 1$. -/
theorem tendsto_inv_nat_mul_variance_and_ratio_summable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_meas : ∀ j : ℤ, Measurable (ε j))
    (hε_mem : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq)
    (hε_var : Var[ε 0; P] = σSq) {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω)
    (hτ_indep : iIndepFun τ P) (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P)
    (hτ_meas : ∀ i, Measurable (τ i)) (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    (hsumm : Summable (fun h : ℕ ↦
      ∫ ω, |linearAutocov a σSq (linearRenewalTime τ h ω : ℤ)| ∂P)) :
    0 < linearAutocov a σSq 0 +
        2 * ∑' h : ℕ, sampledLinearAutocov P a σSq τ ((h + 1 : ℕ) : ℤ) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Var[sampledLinearSum a ε τ n; P]) atTop
        (𝓝 (linearAutocov a σSq 0 +
          2 * ∑' h : ℕ, sampledLinearAutocov P a σSq τ ((h + 1 : ℕ) : ℤ))) ∧
      TendstoInMeasure P (sampledVarianceRatio a ε τ P) atTop (fun _ ↦ (1 : ℝ)) := by
  have hcov_summ : Summable (fun h : ℕ ↦ sampledLinearAutocov P a σSq τ ((h + 1 : ℕ) : ℤ)) :=
    Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr hsumm) fun h ↦ by
      rw [Real.norm_eq_abs, sampledLinearAutocov_apply, Int.natAbs_natCast]
      exact abs_integral_le_integral_abs
  obtain ⟨m, _, hpos_tail, hpos_sum⟩ := lemma2_part_i ha hσ hτ_pos hτ_indep hτ_ident hτ_meas
  rw [sum_Icc_neg_symm m (sampledLinearAutocov_neg P a σSq τ),
    show sampledLinearAutocov P a σSq τ 0 = linearAutocov a σSq 0 by
      simp [sampledLinearAutocov_apply]] at hpos_sum
  have hle_tsum : ∑ h ∈ Finset.range m, sampledLinearAutocov P a σSq τ ((h + 1 : ℕ) : ℤ) ≤
      ∑' h : ℕ, sampledLinearAutocov P a σSq τ ((h + 1 : ℕ) : ℤ) :=
    hcov_summ.sum_le_tsum (Finset.range m) fun h hh ↦ by
      rw [Finset.mem_range, not_lt] at hh; rw [sampledLinearAutocov_apply, Int.natAbs_natCast]
      refine integral_nonneg fun ω ↦ (hpos_tail _ ?_).le
      have hT_ge : h + 1 ≤ linearRenewalTime τ (h + 1) ω := by
        simpa [linearRenewalTime_apply] using Finset.sum_le_sum (s := Finset.range (h + 1))
          (f := fun _ ↦ 1) (g := fun i ↦ τ i ω) fun i _ ↦ hτ_pos i ω
      rw [Int.natAbs_natCast]; exact_mod_cast (by omega : m - 1 ≤ linearRenewalTime τ (h + 1) ω)
  have hV_pos : 0 < linearAutocov a σSq 0 +
      2 * ∑' h : ℕ, sampledLinearAutocov P a σSq τ ((h + 1 : ℕ) : ℤ) := by linarith
  obtain ⟨hden, hrat⟩ := tendsto_den_and_ratio_of_tendsto_l1 ha hε_indep hε_ident hε_meas hε_mem
    hε_mean hε_var hτ_indep hτ_ident hτ_meas hτε
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ Nat.cast_pos.mpr hn) hV_pos
    (tendsto_l1_scaledAutocovDoubleSum_summable ha hτ_indep hτ_ident hτ_meas hsumm)
  exact ⟨hV_pos, hden.congr fun _ ↦ by rw [div_eq_inv_mul], hrat⟩

/-- Convergence in probability $R_n(T) \xrightarrow{P} 1$ under absolute summability of the
renewal-sampled autocovariances. -/
theorem tendstoInMeasure_sampledVarianceRatio_summable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_meas : ∀ j : ℤ, Measurable (ε j))
    (hε_mem : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq)
    (hε_var : Var[ε 0; P] = σSq) {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω)
    (hτ_indep : iIndepFun τ P) (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P)
    (hτ_meas : ∀ i, Measurable (τ i)) (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    (hsumm : Summable (fun h : ℕ ↦
      ∫ ω, |linearAutocov a σSq (linearRenewalTime τ h ω : ℤ)| ∂P)) :
    TendstoInMeasure P (sampledVarianceRatio a ε τ P) atTop (fun _ ↦ (1 : ℝ)) :=
  (tendsto_inv_nat_mul_variance_and_ratio_summable ha hε_indep hε_ident hε_meas hε_mem hε_mean hσ
    hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hsumm).2.2

private lemma summable_integral_abs_linearAutocov_of_summable_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) (σSq : ℝ) {τ : ℕ → Ω → ℕ}
    (hτ_indep : iIndepFun τ P) (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P)
    (hτ_meas : ∀ i, Measurable (τ i)) {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hτ_law : HasLaw (fun ω ↦ (τ 0 ω : ℝ)) μ P) (hht : HasHeavyTail μ α ℓ)
    (hb_summ : Summable (fun h : ℕ ↦ (renewalQuantile μ h) ^ (2 * d - 1))) :
    Summable (fun h : ℕ ↦ ∫ ω, |linearAutocov a σSq (linearRenewalTime τ h ω : ℤ)| ∂P) := by
  obtain ⟨hΔ_meas, hΔ_indep, hΔ_law⟩ := hasLaw_natCast_renewal hτ_indep hτ_ident hτ_meas hτ_law
  obtain ⟨K, hK, hbd_cov⟩ := exists_bound_abs_linearAutocov ha σSq
  obtain ⟨C₁, hC₁⟩ := lemma_technical_i hΔ_indep hΔ_meas hΔ_law hht (r := 1 - 2 * d)
    (by linarith [ha.2.1])
  obtain ⟨n₀, hn₀2, hbn₀⟩ := hht.exists_one_lt_renewalQuantile
  rw [← summable_nat_add_iff n₀]
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun h ↦ ?_)
    (((summable_nat_add_iff n₀).mpr hb_summ).mul_left (K * max C₁ 1))
  let m := h + n₀
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hbm_pos : 0 < renewalQuantile μ m := zero_lt_one.trans (hbn₀ m (by omega)).1
  have hint_lhs : Integrable (fun ω ↦ |linearAutocov a σSq (linearRenewalTime τ m ω : ℤ)|) P := by
    simpa only [Real.norm_eq_abs, linearRenewalTime_zero, Int.natCast_zero, sub_zero] using
      (integrable_linearAutocov_renewal_sub ha σSq hτ_meas m 0).norm
  have hint_rhs : Integrable (fun ω ↦ K * (renewalQuantile μ m) ^ (2 * d - 1) *
      ((runningMax (fun j ω ↦ (τ j ω : ℝ)) m ω + 1) / renewalQuantile μ m) ^ (-(1 - 2 * d))) P := by
    refine Integrable.of_bound
      ((measurable_const.mul ((((measurable_runningMax hΔ_meas m).add_const 1).div_const
        _).pow_const _)).aestronglyMeasurable)
      (K * (renewalQuantile μ m) ^ (2 * d - 1) * (1 / renewalQuantile μ m) ^ (-(1 - 2 * d)))
      (ae_of_all _ fun ω ↦ ?_)
    have hrm_nn := (Nat.cast_nonneg (τ 0 ω)).trans
      (le_runningMax (Δ := fun j ω ↦ (τ j ω : ℝ)) hm1 ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hK.le
      (Real.rpow_nonneg hbm_pos.le _)) (Real.rpow_nonneg (div_nonneg (by linarith) hbm_pos.le) _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hbm_pos)
      (div_le_div_of_nonneg_right (by linarith) hbm_pos.le) (by linarith [ha.2.1]))
      (mul_nonneg hK.le (Real.rpow_nonneg hbm_pos.le _))
  have hpt (ω : Ω) : |linearAutocov a σSq (linearRenewalTime τ m ω : ℤ)| ≤
      K * (renewalQuantile μ m) ^ (2 * d - 1) *
        ((runningMax (fun j ω ↦ (τ j ω : ℝ)) m ω + 1) / renewalQuantile μ m) ^ (-(1 - 2 * d)) := by
    have hwalk_eq : (linearRenewalTime τ m ω : ℝ) = renewalWalk (fun j ω ↦ (τ j ω : ℝ)) m ω := by
      simp [linearRenewalTime_apply]
    have hwalk_nn : 0 ≤ renewalWalk (fun j ω ↦ (τ j ω : ℝ)) m ω := by
      rw [← hwalk_eq]; exact Nat.cast_nonneg _
    have hrp_le : ((renewalWalk (fun j ω ↦ (τ j ω : ℝ)) m ω + 1) / renewalQuantile μ m) ^
        (2 * d - 1) ≤
        ((runningMax (fun j ω ↦ (τ j ω : ℝ)) m ω + 1) / renewalQuantile μ m) ^ (-(1 - 2 * d)) := by
      rw [show -(1 - 2 * d) = 2 * d - 1 by ring]
      exact Real.rpow_le_rpow_of_nonpos
        (div_pos (by linarith [le_runningMax (Δ := fun j ω ↦ (τ j ω : ℝ)) hm1 ω,
          Nat.cast_nonneg (α := ℝ) (τ 0 ω)]) hbm_pos)
        (div_le_div_of_nonneg_right (add_le_add (runningMax_le_renewalWalk (ω := ω) m
          fun j ↦ Nat.cast_nonneg (α := ℝ) (τ j ω)) le_rfl) hbm_pos.le) (by linarith [ha.2.1])
    calc |linearAutocov a σSq (linearRenewalTime τ m ω : ℤ)|
        ≤ K * ((linearRenewalTime τ m ω : ℝ) + 1) ^ (2 * d - 1) := by
          simpa only [Int.natAbs_natCast] using hbd_cov (linearRenewalTime τ m ω : ℤ)
      _ = K * (renewalQuantile μ m) ^ (2 * d - 1) *
            ((renewalWalk (fun j ω ↦ (τ j ω : ℝ)) m ω + 1) / renewalQuantile μ m) ^
              (2 * d - 1) := by
          rw [hwalk_eq, mul_assoc, ← Real.mul_rpow hbm_pos.le
            (div_nonneg (by linarith) hbm_pos.le), mul_div_cancel₀ _ hbm_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hrp_le (mul_nonneg hK.le (Real.rpow_nonneg hbm_pos.le _))
  exact (integral_mono hint_lhs hint_rhs hpt).trans
    ((integral_const_mul _ _).trans_le ((mul_le_mul_of_nonneg_left
      ((hC₁ m hm2).trans (le_max_left _ _))
      (mul_nonneg hK.le (Real.rpow_nonneg hbm_pos.le _))).trans_eq (by ring)))

/-- Convergence in probability $R_n(T) \xrightarrow{P} 1$ in the extreme heavy-tail regime
$0 < \alpha < 1 - 2d$. -/
theorem tendstoInMeasure_sampledVarianceRatio_of_lt_one_sub_two_d {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_meas : ∀ j : ℤ, Measurable (ε j))
    (hε_mem : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq)
    (hε_var : Var[ε 0; P] = σSq) {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω)
    (hτ_indep : iIndepFun τ P) (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P)
    (hτ_meas : ∀ i, Measurable (τ i)) (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ} (hτ_law : HasLaw (fun ω ↦ (τ 0 ω : ℝ)) μ P)
    (hht : HasHeavyTail μ α ℓ) (hα : α < 1 - 2 * d) :
    TendstoInMeasure P (sampledVarianceRatio a ε τ P) atTop (fun _ ↦ (1 : ℝ)) := by
  have := hht.isProbabilityMeasure
  let q : ℝ := (α + (1 - 2 * d)) / 2
  have hq_pos : 0 < q := by dsimp only [q]; linarith [hht.alpha_pos]
  let p_exp : ℝ := (1 - 2 * d) / q
  have hp_gt1 : 1 < p_exp := (one_lt_div hq_pos).mpr (by dsimp only [q]; linarith)
  have htop := (hht.isSlowlyVarying_tailFactor.tendsto_rpow_mul_atTop (measurable_tailFactor μ α)
    (by dsimp only [q]; linarith : 0 < q - α)).comp hht.tendsto_renewalQuantile_atTop
  obtain ⟨n₀, _, hbn₀⟩ := hht.exists_one_lt_renewalQuantile
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htop.eventually (eventually_ge_atTop (1 : ℝ)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hht.tendsto_natCast_mul_rpow_neg_mul_ell_renewalQuantile.eventually
      (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  let N₀ := max n₀ (max N₁ N₂)
  have hb_summ : Summable (fun h : ℕ ↦ (renewalQuantile μ h) ^ (2 * d - 1)) := by
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg
      (zero_lt_one.trans (hbn₀ (k + N₀) (by omega)).1).le _) (fun k ↦ ?_)
      (((summable_nat_add_iff N₀).mpr (Real.summable_nat_rpow_inv.mpr hp_gt1)).mul_left
        ((2 : ℝ) ^ p_exp))
    let n := k + N₀; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hbn1 : 1 < renewalQuantile μ n := (hbn₀ n (by omega)).1
    have hbn_pos : 0 < renewalQuantile μ n := zero_lt_one.trans hbn1
    have h1 := hN₁ n (((le_max_left N₁ N₂).trans (le_max_right n₀ _)).trans (Nat.le_add_left _ _))
    dsimp only [Function.comp_def] at h1; rw [← hht.eq_tailFactor_of_one_le hbn1.le] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hbn_pos.le (-q))
    rw [mul_one, ← mul_assoc, ← Real.rpow_add hbn_pos, show -q + (q - α) = -α by ring] at hmul
    have := hN₂ n (((le_max_right N₁ N₂).trans (le_max_right n₀ _)).trans (Nat.le_add_left _ _))
    have hbq_le : (renewalQuantile μ n) ^ (-q) ≤ 2 * (n : ℝ)⁻¹ := by
      rw [le_mul_inv_iff₀ hn_pos, mul_comm]
      exact (mul_le_mul_of_nonneg_left hmul hn_pos.le).trans
        (by linarith [mul_assoc (n : ℝ) ((renewalQuantile μ n) ^ (-α)) (ℓ (renewalQuantile μ n))])
    have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hbn_pos.le (-q)) hbq_le
      (zero_lt_one.trans hp_gt1).le
    rwa [← Real.rpow_mul hbn_pos.le, show -q * p_exp = 2 * d - 1 by
        dsimp only [p_exp]; field_simp [hq_pos.ne']; ring,
      Real.mul_rpow zero_le_two (inv_nonneg.mpr hn_pos.le), Real.inv_rpow hn_pos.le] at hrp
  exact tendstoInMeasure_sampledVarianceRatio_summable ha hε_indep hε_ident hε_meas hε_mem hε_mean
    hσ hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε
    (summable_integral_abs_linearAutocov_of_summable_rpow ha σSq hτ_indep hτ_ident hτ_meas hτ_law
      hht hb_summ)

/-- Convergence in probability $R_n(T) \xrightarrow{P} 1$ at the critical exponent
$\alpha = 1 - 2d$ when $\sum_{h = 1}^\infty b_h^{-(1 - 2d)} < \infty$. -/
theorem tendstoInMeasure_sampledVarianceRatio_critical_summable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_meas : ∀ j : ℤ, Measurable (ε j))
    (hε_mem : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq)
    (hε_var : Var[ε 0; P] = σSq) {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω)
    (hτ_indep : iIndepFun τ P) (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P)
    (hτ_meas : ∀ i, Measurable (τ i)) (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    {μ : Measure ℝ} {ℓ : ℝ → ℝ} (hτ_law : HasLaw (fun ω ↦ (τ 0 ω : ℝ)) μ P)
    (hht : HasHeavyTail μ (1 - 2 * d) ℓ)
    (hb_summ : Summable (fun h : ℕ ↦ (renewalQuantile μ h) ^ (-(1 - 2 * d)))) :
    TendstoInMeasure P (sampledVarianceRatio a ε τ P) atTop (fun _ ↦ (1 : ℝ)) :=
  tendstoInMeasure_sampledVarianceRatio_summable ha hε_indep hε_ident hε_meas hε_mem hε_mean hσ
    hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε
    (summable_integral_abs_linearAutocov_of_summable_rpow ha σSq hτ_indep hτ_ident hτ_meas hτ_law
      hht (by simpa only [show -(1 - 2 * d) = 2 * d - 1 by ring] using hb_summ))

end SummableAndExtremeHeavyTailRegime

end Papers.arxiv_2409_09498
