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

public import Papers.arxiv_2409_09498.VarianceRatioCriticalWeights

import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Critical Block-Sum Variance Identities and Covariance Bounds

Formalizes block autocovariance sums $Z'_{n, k}$, inverse-moment ratio limits, and region-split
covariance estimates supporting `\label{uniform_kk}` in `arXiv:2409.09498`.

* `criticalBlockSum`, `memLp_criticalBlockSum`, `variance_criticalBlockSum_eq`
* `critical_cov_bd_0`, `critical_cov_bd_cs`, `critical_cov_regI`, `critical_R2a_bound`
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_09498

/-! ### 3. Uniform Block-Sum Variance Decay (`\label{uniform_kk}`) and $R_n(T) \xrightarrow{P} 1$ -/

section CriticalBlockVariance

/-- Normalized block autocovariance sum
$Z'_{n, k}(\omega) = V_n^{-1} \sum_{h = 1}^{n - 1 - k} \sigma_X(\sum_{i = k+1}^{k+h} \tau_i)$. -/
@[expose] def criticalBlockSum {Ω : Type*} (a : ℕ → ℝ) (σSq : ℝ) (τ : ℕ → Ω → ℕ)
    (μ : Measure ℝ) (α : ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  (criticalWeightSum μ α n)⁻¹ * ∑ h ∈ Finset.Icc 1 (n - 1 - k),
    linearAutocov a σSq ((∑ i ∈ Finset.Ico (k + 1) (k + 1 + h), τ i ω : ℕ) : ℤ)

lemma criticalBlockSum_def {Ω : Type*} (a : ℕ → ℝ) (σSq : ℝ) (τ : ℕ → Ω → ℕ)
    (μ : Measure ℝ) (α : ℝ) (n k : ℕ) :
    criticalBlockSum a σSq τ μ α n k = fun ω ↦ (criticalWeightSum μ α n)⁻¹ *
      ∑ h ∈ Finset.Icc 1 (n - 1 - k),
        linearAutocov a σSq ((∑ i ∈ Finset.Ico (k + 1) (k + 1 + h), τ i ω : ℕ) : ℤ) := rfl

@[simp, grind =] lemma criticalBlockSum_apply {Ω : Type*} (a : ℕ → ℝ) (σSq : ℝ) (τ : ℕ → Ω → ℕ)
    (μ : Measure ℝ) (α : ℝ) (n k : ℕ) (ω : Ω) :
    criticalBlockSum a σSq τ μ α n k ω = (criticalWeightSum μ α n)⁻¹ *
      ∑ h ∈ Finset.Icc 1 (n - 1 - k),
        linearAutocov a σSq ((∑ i ∈ Finset.Ico (k + 1) (k + 1 + h), τ i ω : ℕ) : ℤ) := rfl

private lemma memLp_linearAutocov_renewalTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {σSq : ℝ} (hσ : 0 ≤ σSq) {τ : ℕ → Ω → ℕ} (hτ_meas : ∀ i, Measurable (τ i)) (h : ℕ) :
    MemLp (fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h ω : ℤ)) 2 P :=
  MemLp.of_bound (((Measurable.of_discrete (f := fun m : ℕ ↦ linearAutocov a σSq (m : ℤ))).comp
      (Finset.measurable_sum (Finset.range h) fun i _ ↦ hτ_meas i)).aestronglyMeasurable)
    (linearAutocov a σSq 0) (ae_of_all _ fun _ ↦ abs_linearAutocov_le ha hσ _)

lemma memLp_criticalBlockSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {σSq : ℝ} (hσ : 0 ≤ σSq) {τ : ℕ → Ω → ℕ} (hτ_meas : ∀ i, Measurable (τ i))
    (μ : Measure ℝ) (α : ℝ) (n k : ℕ) : MemLp (criticalBlockSum a σSq τ μ α n k) 2 P := by
  rw [criticalBlockSum_def]
  exact (memLp_finsetSum (μ := P) (Finset.Icc 1 (n - 1 - k)) fun h _ ↦ MemLp.of_bound
    (((Measurable.of_discrete (f := fun m : ℕ ↦ linearAutocov a σSq (m : ℤ))).comp
      (Finset.measurable_sum (Finset.Ico (k + 1) (k + 1 + h))
        fun i _ ↦ hτ_meas i)).aestronglyMeasurable)
    (linearAutocov a σSq 0) (ae_of_all _ fun _ ↦ abs_linearAutocov_le ha hσ _)).const_mul _

private lemma integrable_add_one_rpow_neg_renewalTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℕ → Ω → ℕ}
    (hτ_meas : ∀ i, Measurable (τ i)) (h : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun ω ↦ ((linearRenewalTime τ h ω : ℝ) + 1) ^ (-r)) P :=
  Integrable.of_bound
    ((Measurable.of_discrete (f := fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-r))).comp
      (Finset.measurable_sum (Finset.range h) fun i _ ↦ hτ_meas i)).aestronglyMeasurable
    1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [Nat.cast_nonneg (α := ℝ) (linearRenewalTime τ h ω)]) (neg_nonpos.mpr hr))

private lemma exists_bound_integral_rpow_neg_renewalTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℕ → Ω → ℕ} (hτ_indep : iIndepFun τ P)
    (hτ_meas : ∀ i, Measurable (τ i)) (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    {α : ℝ} {ℓ : ℝ → ℝ} (hht : HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) α ℓ)
    {r : ℝ} (hr : 0 < r) :
    ∃ C > 0, ∀ h ≥ 2,
      ∫ ω, ((linearRenewalTime τ h ω : ℝ) + 1) ^ (-r) ∂P ≤
        C * (renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ)) h) ^ (-r) := by
  let μ := P.map (fun ω ↦ (τ 0 ω : ℝ))
  let Δ : ℕ → Ω → ℝ := fun i ω ↦ (τ i ω : ℝ)
  have hc : Measurable (fun n : ℕ ↦ (n : ℝ)) := Measurable.of_discrete
  have hΔ_meas : ∀ i, Measurable (Δ i) := fun i ↦ hc.comp (hτ_meas i)
  obtain ⟨C₀, hC₀⟩ := lemma_technical_i (hτ_indep.comp (fun _ n ↦ (n : ℝ)) (fun _ ↦ hc))
    hΔ_meas (fun i ↦ ⟨(hΔ_meas i).aemeasurable, ((hτ_ident i).comp hc).map_eq⟩) hht hr
  refine ⟨max 1 C₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun h hh ↦ ?_⟩
  have hb_pos : 0 < renewalQuantile μ h := hht.renewalQuantile_pos hh
  have hT_eq : ∀ ω, (linearRenewalTime τ h ω : ℝ) = renewalWalk Δ h ω :=
    fun ω ↦ by simp [linearRenewalTime_apply, renewalWalk_apply, Δ]
  have heq : (fun ω ↦ ((linearRenewalTime τ h ω : ℝ) + 1) ^ (-r)) =
      fun ω ↦ (renewalQuantile μ h) ^ (-r) *
        (((renewalWalk Δ h ω + 1) / renewalQuantile μ h) ^ (-r)) := funext fun ω ↦ by
    have hT0 : 0 ≤ renewalWalk Δ h ω :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    rw [hT_eq ω, Real.div_rpow (by linarith) hb_pos.le, div_eq_mul_inv,
      mul_comm ((renewalWalk Δ h ω + 1) ^ (-r)), ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hb_pos _).ne', one_mul]
  rw [heq, integral_const_mul]
  have hint1 : Integrable (fun ω ↦ ((renewalWalk Δ h ω + 1) / renewalQuantile μ h) ^ (-r)) P := by
    have hmul : (fun ω ↦ ((renewalWalk Δ h ω + 1) / renewalQuantile μ h) ^ (-r)) =
        fun ω ↦ (renewalQuantile μ h) ^ r * ((linearRenewalTime τ h ω : ℝ) + 1) ^ (-r) :=
      funext fun ω ↦ by
        rw [← hT_eq ω, Real.div_rpow (by positivity) hb_pos.le, Real.rpow_neg hb_pos.le,
          div_eq_mul_inv, inv_inv, mul_comm]
    rw [hmul]; exact (integrable_add_one_rpow_neg_renewalTime hτ_meas h hr.le).const_mul _
  have hM_nn : ∀ ω, 0 ≤ runningMax Δ h ω := fun ω ↦ by
    rw [runningMax_of_pos Δ (by omega)]
    exact (Nat.cast_nonneg _).trans
      (Finset.le_sup' (Δ · ω) (Finset.mem_range.mpr (lt_of_lt_of_le zero_lt_two hh)))
  have hint2 : Integrable (fun ω ↦ ((runningMax Δ h ω + 1) / renewalQuantile μ h) ^ (-r)) P :=
    (integrable_const ((renewalQuantile μ h) ^ r)).mono'
      ((((measurable_runningMax hΔ_meas h).add_const 1).div_const _).pow_const
        (-r)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (by linarith [hM_nn ω]) hb_pos.le) _),
          show renewalQuantile μ h ^ r = (1 / renewalQuantile μ h) ^ (-r) by
            rw [one_div, Real.inv_rpow hb_pos.le, ← Real.rpow_neg hb_pos.le, neg_neg]]
        exact Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hb_pos)
          (div_le_div_of_nonneg_right (by linarith [hM_nn ω]) hb_pos.le) (neg_nonpos.mpr hr.le))
  rw [mul_comm (max 1 C₀)]
  refine mul_le_mul_of_nonneg_left ((integral_mono_ae hint1 hint2 (ae_of_all _ fun ω ↦ ?_)).trans
    ((hC₀ h (by omega)).trans (le_max_right 1 C₀))) (Real.rpow_nonneg hb_pos.le _)
  have hM_le := runningMax_le_renewalWalk (Δ := Δ) h fun j ↦ Nat.cast_nonneg (τ j ω)
  exact Real.rpow_le_rpow_of_nonpos (div_pos (by linarith [hM_nn ω]) hb_pos)
    (div_le_div_of_nonneg_right (by linarith [hM_nn ω]) hb_pos.le) (neg_nonpos.mpr hr.le)

lemma exists_bound_integral_abs_sq_linearAutocov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) {σSq : ℝ} (hσ : 0 ≤ σSq) {τ : ℕ → Ω → ℕ}
    (hτ_indep : iIndepFun τ P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P) {α : ℝ} {ℓ : ℝ → ℝ}
    (hht : HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) α ℓ) :
    (∃ C₁ > 0, ∀ h ≥ 2,
      ∫ ω, |linearAutocov a σSq (linearRenewalTime τ h ω : ℤ)| ∂P ≤
        C₁ * (renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ)) h) ^ (2 * d - 1)) ∧
    (∃ C₂ > 0, ∀ h ≥ 2,
      ∫ ω, (linearAutocov a σSq (linearRenewalTime τ h ω : ℤ)) ^ 2 ∂P ≤
        C₂ * (renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ)) h) ^ (2 * (2 * d - 1))) := by
  obtain ⟨K, hK, hbd⟩ := exists_bound_abs_linearAutocov ha σSq
  obtain ⟨C₁, hC₁, hm₁⟩ := exists_bound_integral_rpow_neg_renewalTime hτ_indep hτ_meas hτ_ident
    hht (show 0 < 1 - 2 * d by linarith [ha.1, ha.2.1])
  obtain ⟨C₂, hC₂, hm₂⟩ := exists_bound_integral_rpow_neg_renewalTime hτ_indep hτ_meas hτ_ident
    hht (show 0 < 2 * (1 - 2 * d) by linarith [ha.1, ha.2.1])
  refine ⟨⟨K * C₁, mul_pos hK hC₁, fun h hh ↦ ?_⟩,
    ⟨K ^ 2 * C₂, mul_pos (sq_pos_of_pos hK) hC₂, fun h hh ↦ ?_⟩⟩
  · have hle : ∫ ω, |linearAutocov a σSq (linearRenewalTime τ h ω : ℤ)| ∂P ≤
        K * ∫ ω, ((linearRenewalTime τ h ω : ℝ) + 1) ^ (-(1 - 2 * d)) ∂P := by
      rw [← integral_const_mul]
      refine integral_mono_ae
        ((memLp_linearAutocov_renewalTime (P := P) ha.summable_sq hσ hτ_meas h).integrable
          one_le_two).abs
        ((integrable_add_one_rpow_neg_renewalTime (P := P) hτ_meas h
          (by linarith [ha.1, ha.2.1])).const_mul K) (ae_of_all _ fun ω ↦ by
            simpa only [Int.natAbs_natCast, show -(1 - 2 * d) = 2 * d - 1 by ring] using
              hbd (linearRenewalTime τ h ω : ℤ))
    exact hle.trans (by
      rw [mul_assoc, show 2 * d - 1 = -(1 - 2 * d) by ring]
      exact mul_le_mul_of_nonneg_left (hm₁ h hh) hK.le)
  · have hle : ∫ ω, (linearAutocov a σSq (linearRenewalTime τ h ω : ℤ)) ^ 2 ∂P ≤
        K ^ 2 * ∫ ω, ((linearRenewalTime τ h ω : ℝ) + 1) ^ (-(2 * (1 - 2 * d))) ∂P := by
      rw [← integral_const_mul]
      refine integral_mono_ae
        (memLp_linearAutocov_renewalTime (P := P) ha.summable_sq hσ hτ_meas h).integrable_sq
        ((integrable_add_one_rpow_neg_renewalTime (P := P) hτ_meas h
          (by linarith [ha.1, ha.2.1])).const_mul (K ^ 2)) (ae_of_all _ fun ω ↦ by
            have h1 := hbd (linearRenewalTime τ h ω : ℤ); rw [Int.natAbs_natCast] at h1
            have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
            rw [sq_abs, mul_pow,
              ← Real.rpow_natCast (((linearRenewalTime τ h ω : ℝ) + 1) ^ (2 * d - 1)),
              ← Real.rpow_mul (by positivity)] at hsq
            simpa only [show (2 * d - 1) * ((2 : ℕ) : ℝ) = -(2 * (1 - 2 * d)) by norm_num; ring]
              using hsq)
    exact hle.trans (by
      rw [mul_assoc, show 2 * (2 * d - 1) = -(2 * (1 - 2 * d)) by ring]
      exact mul_le_mul_of_nonneg_left (hm₂ h hh) (sq_nonneg K))

private lemma identDistrib_shift_pair_renewalTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → ℕ} (hτ_indep : iIndepFun τ P)
    (hτ_meas : ∀ i, Measurable (τ i)) (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (k n h₁ h₂ : ℕ) (hh₁ : h₁ ≤ n - 1 - k) (hh₂ : h₂ ≤ n - 1 - k) :
    IdentDistrib
      (fun ω ↦ (∑ i ∈ Finset.Ico (k + 1) (k + 1 + h₁), τ i ω,
        ∑ i ∈ Finset.Ico (k + 1) (k + 1 + h₂), τ i ω))
      (fun ω ↦ (linearRenewalTime τ h₁ ω, linearRenewalTime τ h₂ ω)) P P := by
  let m : ℕ := n - 1 - k
  let e₁ : Fin m → ℕ := fun i ↦ k + 1 + i.1; let e₂ : Fin m → ℕ := fun i ↦ i.1
  have he₁ : Function.Injective e₁ := fun _ _ h ↦ Fin.ext (by dsimp [e₁] at h; omega)
  have he₂ : Function.Injective e₂ := fun _ _ h ↦ Fin.ext (by dsimp [e₂] at h; exact h)
  have hid₁ : P.map (fun ω (i : Fin m) ↦ τ (e₁ i) ω) =
      Measure.pi (fun _ : Fin m ↦ P.map (τ 0)) := by
    rw [(hτ_indep.precomp he₁).map_fun_eq_pi_map fun i ↦ (hτ_meas (e₁ i)).aemeasurable]
    exact congrArg Measure.pi (funext fun i ↦ (hτ_ident (e₁ i)).map_eq)
  have hid₂ : P.map (fun ω (i : Fin m) ↦ τ (e₂ i) ω) =
      Measure.pi (fun _ : Fin m ↦ P.map (τ 0)) := by
    rw [(hτ_indep.precomp he₂).map_fun_eq_pi_map fun i ↦ (hτ_meas (e₂ i)).aemeasurable]
    exact congrArg Measure.pi (funext fun i ↦ (hτ_ident (e₂ i)).map_eq)
  let g : (Fin m → ℕ) → ℕ × ℕ := fun v ↦
    (∑ i : Fin m, if i.1 < h₁ then v i else 0, ∑ i : Fin m, if i.1 < h₂ then v i else 0)
  have hsum : ∀ (f : ℕ → ℕ) (h : ℕ), h ≤ m →
      ∑ i : Fin m, (if i.1 < h then f i.1 else 0) = ∑ j ∈ Finset.range h, f j := fun f h hh ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun i _ ↦ i.1)
      (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi])
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hh⟩,
        by simp [Finset.mem_range.mp hj], rfl⟩) (fun _ _ ↦ rfl)
  have hshift : ∀ ω h, ∑ i ∈ Finset.Ico (k + 1) (k + 1 + h), τ i ω =
      ∑ j ∈ Finset.range h, τ (k + 1 + j) ω := fun ω h ↦ by
    rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
  have heq₁ : (fun ω ↦ (∑ i ∈ Finset.Ico (k + 1) (k + 1 + h₁), τ i ω,
        ∑ i ∈ Finset.Ico (k + 1) (k + 1 + h₂), τ i ω)) =
      g ∘ (fun ω (i : Fin m) ↦ τ (e₁ i) ω) := by
    ext ω <;> dsimp only [Function.comp_def, g]
    · exact (hshift ω h₁).trans (hsum (fun j ↦ τ (k + 1 + j) ω) h₁ hh₁).symm
    · exact (hshift ω h₂).trans (hsum (fun j ↦ τ (k + 1 + j) ω) h₂ hh₂).symm
  have heq₂ : (fun ω ↦ (linearRenewalTime τ h₁ ω, linearRenewalTime τ h₂ ω)) =
      g ∘ (fun ω (i : Fin m) ↦ τ (e₂ i) ω) := by
    ext ω <;> simp only [Function.comp_def, g, linearRenewalTime_apply]
    · exact (hsum (fun j ↦ τ j ω) h₁ hh₁).symm
    · exact (hsum (fun j ↦ τ j ω) h₂ hh₂).symm
  rw [heq₁, heq₂]
  exact (⟨(measurable_pi_iff.mpr fun i ↦ hτ_meas (e₁ i)).aemeasurable,
    (measurable_pi_iff.mpr fun i ↦ hτ_meas (e₂ i)).aemeasurable,
    hid₁.trans hid₂.symm⟩ : IdentDistrib _ _ P P).comp Measurable.of_discrete

lemma variance_criticalBlockSum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {σSq : ℝ} (hσ : 0 ≤ σSq) {τ : ℕ → Ω → ℕ} (hτ_indep : iIndepFun τ P)
    (hτ_meas : ∀ i, Measurable (τ i)) (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (μ : Measure ℝ) (α : ℝ) (n k : ℕ) :
    Var[criticalBlockSum a σSq τ μ α n k; P] = (criticalWeightSum μ α n)⁻¹ ^ 2 *
      ∑ h₁ ∈ Finset.Icc 1 (n - 1 - k), ∑ h₂ ∈ Finset.Icc 1 (n - 1 - k),
        cov[fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ),
          fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h₂ ω : ℤ); P] := by
  let X : ℕ → Ω → ℝ := fun h ω ↦
    linearAutocov a σSq ((∑ i ∈ Finset.Ico (k + 1) (k + 1 + h), τ i ω : ℕ) : ℤ)
  have hX_mem : ∀ h : ℕ, MemLp (X h) 2 P := fun h ↦ MemLp.of_bound
    (((Measurable.of_discrete (f := fun m : ℕ ↦ linearAutocov a σSq (m : ℤ))).comp
      (Finset.measurable_sum (Finset.Ico (k + 1) (k + 1 + h))
        fun i _ ↦ hτ_meas i)).aestronglyMeasurable)
    (linearAutocov a σSq 0) (ae_of_all _ fun _ ↦ abs_linearAutocov_le ha hσ _)
  rw [criticalBlockSum_def, variance_const_mul, variance_fun_sum' fun h _ ↦ hX_mem h]
  congr 1; refine Finset.sum_congr rfl fun h₁ hh₁ ↦ Finset.sum_congr rfl fun h₂ hh₂ ↦ ?_
  rw [Finset.mem_Icc] at hh₁ hh₂
  have hid := identDistrib_shift_pair_renewalTime hτ_indep hτ_meas hτ_ident k n h₁ h₂ hh₁.2 hh₂.2
  let φ : ℕ × ℕ → ℝ × ℝ := fun p ↦ (linearAutocov a σSq (p.1 : ℤ), linearAutocov a σSq (p.2 : ℤ))
  have hψ : Measurable (fun ω ↦ (∑ i ∈ Finset.Ico (k + 1) (k + 1 + h₁), τ i ω,
      ∑ i ∈ Finset.Ico (k + 1) (k + 1 + h₂), τ i ω)) :=
    (Finset.measurable_sum _ fun i _ ↦ hτ_meas i).prodMk
      (Finset.measurable_sum _ fun i _ ↦ hτ_meas i)
  have hψ₀ : Measurable (fun ω ↦ (linearRenewalTime τ h₁ ω, linearRenewalTime τ h₂ ω)) :=
    (Finset.measurable_sum _ fun i _ ↦ hτ_meas i).prodMk
      (Finset.measurable_sum _ fun i _ ↦ hτ_meas i)
  rw [show cov[X h₁, X h₂; P] = cov[Prod.fst, Prod.snd; P.map (φ ∘ fun ω ↦
        (∑ i ∈ Finset.Ico (k + 1) (k + 1 + h₁), τ i ω,
          ∑ i ∈ Finset.Ico (k + 1) (k + 1 + h₂), τ i ω))] from by
      rw [covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
        ((Measurable.of_discrete (f := φ)).comp hψ).aemeasurable]; rfl,
    show cov[fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ),
        fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h₂ ω : ℤ); P] =
        cov[Prod.fst, Prod.snd; P.map (φ ∘ fun ω ↦
          (linearRenewalTime τ h₁ ω, linearRenewalTime τ h₂ ω))] from by
      rw [covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
        ((Measurable.of_discrete (f := φ)).comp hψ₀).aemeasurable]; rfl,
    (hid.comp (Measurable.of_discrete (f := φ))).map_eq]

lemma tendsto_integral_rpow_neg_renewalTime_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_indep : iIndepFun τ P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P) (hτ_pos : ∀ i ω, 1 ≤ τ i ω) {ℓ : ℝ → ℝ}
    (hht : HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) (1 - 2 * d) ℓ) :
    let α : ℝ := 1 - 2 * d
    let μ := P.map (fun ω ↦ (τ 0 ω : ℝ))
    let L₀ : ℝ := Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
      (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d)))
    Tendsto (fun h : ℕ ↦
        (∫ ω, ((linearRenewalTime τ h ω : ℝ) + 1) ^ (-α) ∂P) / (renewalQuantile μ h) ^ (-α))
      atTop (𝓝 L₀) := by
  intro α μ L₀
  let C_tilde : ℝ := surgailisCoeff σSq d C_d
  have hC_pos : 0 < C_tilde := surgailisCoeff_pos hσ ha.1 ha.2.1 ha.2.2.1
  have hσ_lim := tendsto_sampledLinearAutocov_div_rpow ha hε_indep hε_ident hε_mem hε_mean hσ
    hε_var hτ_indep hτ_meas hτ_ident hht
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_bound_integral_rpow_neg_renewalTime hτ_indep hτ_meas hτ_ident
    hht (show 0 < α by dsimp [α]; linarith [ha.1, ha.2.1])
  have hdiff_zero : Tendsto (fun h : ℕ ↦
      (sampledLinearAutocov P a σSq τ (h : ℤ) -
        C_tilde * ∫ ω, ((linearRenewalTime τ h ω : ℝ) + 1) ^ (-α) ∂P) /
        (renewalQuantile μ h) ^ (-α)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      ((tendsto_linearAutocov_div_add_one_rpow ha σSq).eventually
        (Metric.ball_mem_nhds C_tilde (by positivity : 0 < η / (2 * C₁))))
    refine ⟨max 2 M₀, fun h hh ↦ ?_⟩
    have hh2 : 2 ≤ h := (le_max_left _ _).trans hh
    have hq_pos : 0 < (renewalQuantile μ h) ^ (-α) :=
      Real.rpow_pos_of_pos (hht.renewalQuantile_pos hh2) _
    have hint1 :=
      ((memLp_linearAutocov_renewalTime (P := P) ha.summable_sq hσ.le hτ_meas h).integrable
        one_le_two)
    have hint_rpow := integrable_add_one_rpow_neg_renewalTime (P := P) hτ_meas h
      (show 0 ≤ α by dsimp [α]; linarith [ha.1, ha.2.1])
    have hsub_eq : sampledLinearAutocov P a σSq τ (h : ℤ) -
        C_tilde * ∫ ω, ((linearRenewalTime τ h ω : ℝ) + 1) ^ (-α) ∂P =
        ∫ ω, (linearAutocov a σSq (linearRenewalTime τ h ω : ℤ) -
          C_tilde * ((linearRenewalTime τ h ω : ℝ) + 1) ^ (-α)) ∂P := by
      rw [sampledLinearAutocov_apply, Int.natAbs_natCast, ← integral_const_mul,
        ← integral_sub hint1 (hint_rpow.const_mul C_tilde)]
    have hpt : ∀ ω : Ω, |linearAutocov a σSq (linearRenewalTime τ h ω : ℤ) -
        C_tilde * ((linearRenewalTime τ h ω : ℝ) + 1) ^ (-α)| ≤
        (η / (2 * C₁)) * ((linearRenewalTime τ h ω : ℝ) + 1) ^ (-α) := fun ω ↦ by
      have hball := hM₀ (linearRenewalTime τ h ω)
        (((le_max_right _ _).trans hh).trans (le_linearRenewalTime_of_pos hτ_pos h ω))
      rw [Real.dist_eq] at hball
      have hp : 0 < ((linearRenewalTime τ h ω : ℝ) + 1) ^ (-α) := by positivity
      have h1 : |linearAutocov a σSq (linearRenewalTime τ h ω : ℤ) /
          ((linearRenewalTime τ h ω : ℝ) + 1) ^ (-α) - C_tilde| < η / (2 * C₁) := by
        simpa only [show -α = 2 * d - 1 by dsimp [α]; ring] using hball
      rw [show linearAutocov a σSq (linearRenewalTime τ h ω : ℤ) -
          C_tilde * ((linearRenewalTime τ h ω : ℝ) + 1) ^ (-α) =
          (linearAutocov a σSq (linearRenewalTime τ h ω : ℤ) /
            ((linearRenewalTime τ h ω : ℝ) + 1) ^ (-α) - C_tilde) *
            ((linearRenewalTime τ h ω : ℝ) + 1) ^ (-α) by field_simp [hp.ne'],
        abs_mul, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_right h1.le hp.le
    have hbd : |sampledLinearAutocov P a σSq τ (h : ℤ) -
        C_tilde * ∫ ω, ((linearRenewalTime τ h ω : ℝ) + 1) ^ (-α) ∂P| ≤
        (η / (2 * C₁)) * (C₁ * (renewalQuantile μ h) ^ (-α)) := by
      rw [hsub_eq]
      refine abs_integral_le_integral_abs.trans
        ((integral_mono_ae (hint1.sub (hint_rpow.const_mul C_tilde)).abs
          (hint_rpow.const_mul (η / (2 * C₁))) (ae_of_all _ hpt)).trans ?_)
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hC₁ h hh2) (by positivity)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hq_pos, div_lt_iff₀ hq_pos]
    calc _ ≤ (η / (2 * C₁)) * (C₁ * (renewalQuantile μ h) ^ (-α)) := hbd
      _ = (η / 2) * (renewalQuantile μ h) ^ (-α) := by field_simp [hC₁_pos.ne']
      _ < η * (renewalQuantile μ h) ^ (-α) := mul_lt_mul_of_pos_right (half_lt_self hη) hq_pos
  have hmain := (hσ_lim.sub hdiff_zero).const_mul C_tilde⁻¹
  have heq_lim : C_tilde⁻¹ *
      (surgailisCoeff σSq d C_d * Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
        (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d))) - 0) = L₀ := by
    dsimp only [C_tilde, L₀]; rw [sub_zero, ← mul_assoc, inv_mul_cancel_left₀ hC_pos.ne']
  rw [heq_lim] at hmain
  refine hmain.congr fun h ↦ ?_
  dsimp only [C_tilde, μ, α]
  have hdiv : ∀ (x y z w : ℝ), w ≠ 0 →
      w⁻¹ * (x / z - (x - w * y) / z) = y / z := fun x y z w hw ↦ by
    rw [← div_sub_div_same, sub_sub_cancel, mul_div_assoc', ← mul_assoc,
      inv_mul_cancel₀ hw, one_mul]
  exact hdiv _ _ _ _ hC_pos.ne'

lemma critical_cov_bd_0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {σSq : ℝ} (hσ : 0 ≤ σSq) {τ : ℕ → Ω → ℕ} (hτ_meas : ∀ i, Measurable (τ i)) (h₁ h₂ : ℕ) :
    |cov[fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ),
        fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h₂ ω : ℤ); P]| ≤
      2 * linearAutocov a σSq 0 * ∫ ω, |linearAutocov a σSq (linearRenewalTime τ h₂ ω : ℤ)| ∂P := by
  let Y₁ : Ω → ℝ := fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ)
  let Y₂ : Ω → ℝ := fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h₂ ω : ℤ)
  have hY1_mem := memLp_linearAutocov_renewalTime (P := P) ha hσ hτ_meas h₁
  have hY2_mem := memLp_linearAutocov_renewalTime (P := P) ha hσ hτ_meas h₂
  have hY2_int := hY2_mem.integrable one_le_two
  rw [covariance_eq_sub hY1_mem hY2_mem, ← integral_const_mul,
    ← integral_sub (hY1_mem.integrable_mul hY2_mem) (hY2_int.const_mul _)]
  have heq : (fun ω ↦ (Y₁ * Y₂) ω - (∫ ω', Y₁ ω' ∂P) * Y₂ ω) =
      fun ω ↦ (Y₁ ω - ∫ ω', Y₁ ω' ∂P) * Y₂ ω := funext fun ω ↦ by
    dsimp only [Pi.mul_apply]; ring
  rw [heq]
  have hy1_mean : |∫ ω', Y₁ ω' ∂P| ≤ linearAutocov a σSq 0 :=
    abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
      (ae_of_all _ fun _ ↦ abs_linearAutocov_le ha hσ _)).trans (by simp))
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae
    ((hY1_mem.sub (memLp_const _)).integrable_mul hY2_mem).abs (hY2_int.abs.const_mul _)
    (ae_of_all _ fun ω ↦ by
      change |(Y₁ ω - ∫ ω', Y₁ ω' ∂P) * Y₂ ω| ≤ 2 * linearAutocov a σSq 0 * |Y₂ ω|
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (by
        linarith [abs_sub (Y₁ ω) (∫ ω', Y₁ ω' ∂P),
          abs_linearAutocov_le ha hσ (linearRenewalTime τ h₁ ω : ℤ)])
        (abs_nonneg _))).trans_eq (integral_const_mul _ _))

lemma critical_cov_bd_cs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {σSq : ℝ} (hσ : 0 ≤ σSq) {τ : ℕ → Ω → ℕ} (hτ_meas : ∀ i, Measurable (τ i))
    {μ : Measure ℝ} {ℓ : ℝ → ℝ} {d C₂ : ℝ} (hht : HasHeavyTail μ (1 - 2 * d) ℓ) (hC₂ : 0 ≤ C₂)
    (hbd₂ : ∀ h ≥ 2, ∫ ω, (linearAutocov a σSq (linearRenewalTime τ h ω : ℤ)) ^ 2 ∂P ≤
      C₂ * (renewalQuantile μ h) ^ (2 * (2 * d - 1)))
    {h₁ h₂ : ℕ} (hh₁ : 2 ≤ h₁) (hh₂ : 2 ≤ h₂) :
    |cov[fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ),
        fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h₂ ω : ℤ); P]| ≤
      2 * C₂ * ((renewalQuantile μ h₁) ^ (-(1 - 2 * d))) *
        ((renewalQuantile μ h₂) ^ (-(1 - 2 * d))) := by
  let f : ℕ → ℝ := fun h ↦ (renewalQuantile μ h) ^ (-(1 - 2 * d))
  have hf_nn : ∀ h, 0 ≤ f h :=
    fun h ↦ Real.rpow_nonneg (renewalQuantile_nonneg_of_heavyTail hht h) _
  have hs : ∀ h ≥ 2, √(Var[fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h ω : ℤ); P]) ≤
      √C₂ * f h := fun h hh ↦ by
    have hv : Var[fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h ω : ℤ); P] ≤ C₂ * f h ^ 2 :=
      (variance_le_expectation_sq
        (memLp_linearAutocov_renewalTime (P := P) ha hσ hτ_meas h).aestronglyMeasurable).trans
        ((hbd₂ h hh).trans_eq (by
          dsimp only [f]; rw [← Real.rpow_two, ← Real.rpow_mul (hht.renewalQuantile_pos hh).le]
          congr 2; ring))
    exact (Real.sqrt_le_sqrt hv).trans_eq (by rw [Real.sqrt_mul hC₂, Real.sqrt_sq (hf_nn h)])
  have hle1 := (abs_covariance_le_sqrt_variance_mul
    (memLp_linearAutocov_renewalTime (P := P) ha hσ hτ_meas h₁)
    (memLp_linearAutocov_renewalTime (P := P) ha hσ hτ_meas h₂)).trans
    (mul_le_mul (hs h₁ hh₁) (hs h₂ hh₂) (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (hf_nn h₁)))
  have heq : (√C₂ * f h₁) * (√C₂ * f h₂) = C₂ * f h₁ * f h₂ := by
    rw [show (√C₂ * f h₁) * (√C₂ * f h₂) = (√C₂ * √C₂) * f h₁ * f h₂ by ring,
      Real.mul_self_sqrt hC₂]
  have hnn : 0 ≤ C₂ * f h₁ * f h₂ := mul_nonneg (mul_nonneg hC₂ (hf_nn h₁)) (hf_nn h₂)
  change _ ≤ 2 * C₂ * f h₁ * f h₂; linarith

lemma critical_cov_regI {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {σSq d C_tilde L₀ ε₀ η : ℝ} (hσ : 0 < σSq) (hd1 : d < 1 / 2)
    (hC_pos : 0 < C_tilde) (hL₀_pos : 0 < L₀) (hε0_lt : ε₀ ≤ 1 / 4)
    (hη_nn : 0 ≤ η) (hη_lt : η ≤ 1 / 16)
    {τ : ℕ → Ω → ℕ} (hτ_indep : iIndepFun τ P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P) (hτ_pos : ∀ i ω, 1 ≤ τ i ω)
    {ℓ : ℝ → ℝ} (hht : HasHeavyTail (P.map fun ω ↦ (τ 0 ω : ℝ)) (1 - 2 * d) ℓ)
    {m_pos H₁ H₂ H₃ m : ℕ} (hm_mpos : m_pos ≤ m) (hm_H1 : H₁ ≤ m) (hm_H2 : H₂ ≤ m)
    (hm_H3 : H₃ ≤ m) (hm_ge2 : 2 ≤ m) (hfl_m : max 2 (max H₂ H₃) ≤ ⌊(1 - ε₀) * (m : ℝ)⌋₊)
    (hm_pos : ∀ h : ℤ, (m_pos : ℤ) - 1 ≤ h.natAbs → 0 < linearAutocov a σSq h)
    (hH₁ : ∀ b : ℕ, H₁ ≤ b →
      dist (linearAutocov a σSq (b : ℤ) / ((b : ℝ) + 1) ^ (2 * d - 1)) C_tilde < η * C_tilde)
    (hH₂ : ∀ b : ℕ, H₂ ≤ b →
      dist ((∫ ω, ((linearRenewalTime τ b ω : ℝ) + 1) ^ (-(1 - 2 * d)) ∂P) /
        (renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ)) b) ^ (-(1 - 2 * d))) L₀ < η * L₀)
    (hH₃ : ∀ b : ℕ, H₃ ≤ b →
      dist ((renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ)) ⌊(1 - ε₀) * (b : ℝ)⌋₊) ^ (-(1 - 2 * d)) /
        (renewalQuantile (P.map fun ω ↦ (τ 0 ω : ℝ)) b) ^ (-(1 - 2 * d))) (1 - ε₀)⁻¹ <
        η * (1 - ε₀)⁻¹)
    {h₁ h₂ : ℕ} (hh₁ : m < h₁) (hh₁₂ : (h₁ : ℝ) < ε₀ * (h₂ : ℝ)) :
    let α : ℝ := 1 - 2 * d
    let μ := P.map (fun ω ↦ (τ 0 ω : ℝ))
    cov[fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ),
        fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h₂ ω : ℤ); P] ≤
      ((1 + η) ^ 3 * (1 - ε₀)⁻¹ - (1 - η) ^ 2) * (C_tilde * L₀) *
        (∫ ω, |linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ)| ∂P) *
        (renewalQuantile μ h₂) ^ (-α) := by
  intro α μ
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα_eq : -α = 2 * d - 1 := by dsimp [α]; ring
  have h1ε_pos : 0 < 1 - ε₀ := by linarith
  have h1η_nn : 0 ≤ 1 - η := by linarith
  have h12 : h₁ ≤ h₂ := Nat.le_of_lt (by
    have hε_le1 : ε₀ * (h₂ : ℝ) ≤ (h₂ : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
    exact_mod_cast hh₁₂.trans_le hε_le1)
  have hh₂_gt : m < h₂ := lt_of_lt_of_le hh₁ h12
  have hh₂_ge2 : 2 ≤ h₂ := hm_ge2.trans hh₂_gt.le
  have hdiff_ge_fl : ⌊(1 - ε₀) * (h₂ : ℝ)⌋₊ ≤ h₂ - h₁ :=
    Nat.floor_le_of_le (by rw [Nat.cast_sub h12]; linarith)
  have hfl_ge : max 2 (max H₂ H₃) ≤ ⌊(1 - ε₀) * (h₂ : ℝ)⌋₊ := hfl_m.trans
    (Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast hh₂_gt.le) h1ε_pos.le))
  have hdiff_ge : max 2 (max H₂ H₃) ≤ h₂ - h₁ := hfl_ge.trans hdiff_ge_fl
  have hC_band : ∀ ω, (1 - η) * C_tilde * ((linearRenewalTime τ h₂ ω : ℝ) + 1) ^ (-α) ≤
      linearAutocov a σSq (linearRenewalTime τ h₂ ω : ℤ) ∧
      linearAutocov a σSq (linearRenewalTime τ h₂ ω : ℤ) ≤
      (1 + η) * C_tilde * ((linearRenewalTime τ h₂ ω : ℝ) + 1) ^ (-α) := fun ω ↦ by
    have hb := hH₁ (linearRenewalTime τ h₂ ω)
      ((hm_H1.trans hh₂_gt.le).trans (le_linearRenewalTime_of_pos hτ_pos h₂ ω))
    rw [Real.dist_eq, abs_lt, ← hα_eq] at hb
    have hp : 0 < ((linearRenewalTime τ h₂ ω : ℝ) + 1) ^ (-α) := by positivity
    exact ⟨((lt_div_iff₀ hp).mp (show (1 - η) * C_tilde < linearAutocov a σSq
        (linearRenewalTime τ h₂ ω : ℤ) / ((linearRenewalTime τ h₂ ω : ℝ) + 1) ^ (-α) by
      linarith [hb.1])).le,
      ((div_lt_iff₀ hp).mp (show linearAutocov a σSq (linearRenewalTime τ h₂ ω : ℤ) /
          ((linearRenewalTime τ h₂ ω : ℝ) + 1) ^ (-α) < (1 + η) * C_tilde by
        linarith [hb.2])).le⟩
  have hY1_pos : ∀ ω, 0 < linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ) := fun ω ↦ by
    have hT : (m_pos : ℤ) - 1 ≤ (linearRenewalTime τ h₁ ω : ℤ).natAbs := by
      rw [Int.natAbs_natCast]
      have := (hm_mpos.trans hh₁.le).trans (le_linearRenewalTime_of_pos hτ_pos h₁ ω); omega
    exact hm_pos _ hT
  have heq_abs : ∫ ω, linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ) ∂P =
      ∫ ω, |linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ)| ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ (abs_of_pos (hY1_pos ω)).symm)
  have hEY1_nn : 0 ≤ ∫ ω, linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ) ∂P :=
    integral_nonneg fun ω ↦ (hY1_pos ω).le
  have hprod_le : ∫ ω, linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ) *
        linearAutocov a σSq (linearRenewalTime τ h₂ ω : ℤ) ∂P ≤
      (1 + η) * C_tilde * ((∫ ω, linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ) ∂P) *
        ∫ ω, ((linearRenewalTime τ (h₂ - h₁) ω : ℝ) + 1) ^ (-α) ∂P) := by
    let F₁ : Ω → ℝ := fun ω ↦ linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ)
    let F₂ : Ω → ℝ := fun ω ↦
      (1 + η) * C_tilde * (((∑ i ∈ Finset.Ico h₁ h₂, τ i ω : ℕ) : ℝ) + 1) ^ (-α)
    have hF1_mem := memLp_linearAutocov_renewalTime (P := P) ha hσ.le hτ_meas h₁
    have hY2_mem := memLp_linearAutocov_renewalTime (P := P) ha hσ.le hτ_meas h₂
    have hF2_meas : Measurable F₂ := measurable_const.mul ((Measurable.of_discrete
      (f := fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-α))).comp
      (Finset.measurable_sum (Finset.Ico h₁ h₂) fun i _ ↦ hτ_meas i))
    have hF2_mem : MemLp F₂ 2 P := MemLp.of_bound hF2_meas.aestronglyMeasurable ((1 + η) * C_tilde)
      (ae_of_all _ fun ω ↦ by
        dsimp only [F₂]
        have h1η_pos : 0 < 1 + η := by linarith
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h1η_pos.le hC_pos.le)
          (Real.rpow_nonneg (by positivity) _))]
        exact mul_le_of_le_one_right (mul_nonneg h1η_pos.le hC_pos.le)
          (Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [Nat.cast_nonneg (α := ℝ) (∑ i ∈ Finset.Ico h₁ h₂, τ i ω)])
          (neg_nonpos.mpr hα0.le)))
    have hdisj : Disjoint (Finset.range h₁) (Finset.Ico h₁ h₂) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
    have hind : IndepFun F₁ F₂ P :=
      ((hτ_indep.indepFun_finset (Finset.range h₁) (Finset.Ico h₁ h₂) hdisj hτ_meas).comp
        ((Measurable.of_discrete (f := fun m : ℕ ↦ linearAutocov a σSq (m : ℤ))).comp
          (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i))
        ((measurable_const (a := (1 + η) * C_tilde)).mul
          ((Measurable.of_discrete (f := fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-α))).comp
            (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)))).congr
        (ae_of_all _ fun ω ↦ by
          dsimp only [Function.comp_def, F₁]
          rw [Finset.sum_coe_sort (Finset.range h₁) (fun i ↦ τ i ω), ← linearRenewalTime_apply])
        (ae_of_all _ fun ω ↦ by
          dsimp only [Function.comp_def, Pi.mul_apply, F₂]
          rw [Finset.sum_coe_sort (Finset.Ico h₁ h₂) (fun i ↦ τ i ω)])
    have hF2_int : ∫ ω, F₂ ω ∂P =
        (1 + η) * C_tilde * ∫ ω, ((linearRenewalTime τ (h₂ - h₁) ω : ℝ) + 1) ^ (-α) ∂P := by
      dsimp only [F₂]; rw [integral_const_mul]; congr 1
      have hid := identDistrib_sum_Ico_range hτ_indep hτ_ident hτ_meas h₁ (h₂ - h₁)
      rw [show h₁ + (h₂ - h₁) = h₂ by omega] at hid
      exact (hid.comp (Measurable.of_discrete (f := fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-α)))).integral_eq
    calc ∫ ω, F₁ ω * linearAutocov a σSq (linearRenewalTime τ h₂ ω : ℤ) ∂P
        ≤ ∫ ω, F₁ ω * F₂ ω ∂P :=
          integral_mono_ae (hF1_mem.integrable_mul hY2_mem) (hF1_mem.integrable_mul hF2_mem)
            (ae_of_all _ fun ω ↦ by
              have hsum_le : ∑ i ∈ Finset.Ico h₁ h₂, τ i ω ≤ linearRenewalTime τ h₂ ω := by
                rw [linearRenewalTime_apply, ← Finset.sum_range_add_sum_Ico (fun i ↦ τ i ω) h12]
                omega
              have hm_diff : ((linearRenewalTime τ h₂ ω : ℝ) + 1) ^ (-α) ≤
                  (((∑ i ∈ Finset.Ico h₁ h₂, τ i ω : ℕ) : ℝ) + 1) ^ (-α) :=
                Real.rpow_le_rpow_of_nonpos (by positivity)
                  (by exact_mod_cast Nat.add_le_add_right hsum_le 1) (neg_nonpos.mpr hα0.le)
              exact mul_le_mul_of_nonneg_left
                ((hC_band ω).2.trans (mul_le_mul_of_nonneg_left hm_diff
                  (mul_nonneg (by linarith) hC_pos.le)))
                (hY1_pos ω).le)
      _ = (∫ ω, F₁ ω ∂P) * (∫ ω, F₂ ω ∂P) :=
          hind.integral_mul_eq_mul_integral (hF1_mem.integrable one_le_two).aestronglyMeasurable
            (hF2_mem.integrable one_le_two).aestronglyMeasurable
      _ = _ := by rw [hF2_int]; ring
  let f : ℕ → ℝ := fun h ↦ (renewalQuantile μ h) ^ (-α)
  have hL_diff : ∫ ω, ((linearRenewalTime τ (h₂ - h₁) ω : ℝ) + 1) ^ (-α) ∂P ≤
      (1 + η) * L₀ * f (h₂ - h₁) := by
    have hb := hH₂ (h₂ - h₁) ((le_max_left _ _).trans ((le_max_right _ _).trans hdiff_ge))
    rw [Real.dist_eq, abs_lt] at hb
    have hp : 0 < f (h₂ - h₁) :=
      Real.rpow_pos_of_pos (hht.renewalQuantile_pos ((le_max_left _ _).trans hdiff_ge)) _
    have hdiv : (∫ ω, ((linearRenewalTime τ (h₂ - h₁) ω : ℝ) + 1) ^ (-α) ∂P) / f (h₂ - h₁) <
        (1 + η) * L₀ := by dsimp only [f, μ, α] at hp ⊢; linarith [hb.2]
    exact ((div_lt_iff₀ hp).mp hdiv).le.trans_eq (by ring)
  have hL_h2 : (1 - η) * L₀ * f h₂ ≤ ∫ ω, ((linearRenewalTime τ h₂ ω : ℝ) + 1) ^ (-α) ∂P := by
    have hb := hH₂ h₂ (hm_H2.trans hh₂_gt.le); rw [Real.dist_eq, abs_lt] at hb
    have hp : 0 < f h₂ := Real.rpow_pos_of_pos (hht.renewalQuantile_pos hh₂_ge2) _
    have hdiv : (1 - η) * L₀ <
        (∫ ω, ((linearRenewalTime τ h₂ ω : ℝ) + 1) ^ (-α) ∂P) / f h₂ := by
      dsimp only [f, μ, α] at hp ⊢; linarith [hb.1]
    exact ((lt_div_iff₀ hp).mp hdiv).le.trans_eq' (by ring)
  have hf_ratio : f (h₂ - h₁) ≤ (1 + η) * (1 - ε₀)⁻¹ * f h₂ := by
    have hb := hH₃ h₂ (hm_H3.trans hh₂_gt.le); rw [Real.dist_eq, abs_lt] at hb
    have hp : 0 < f h₂ := Real.rpow_pos_of_pos (hht.renewalQuantile_pos hh₂_ge2) _
    have hdiv : f ⌊(1 - ε₀) * (h₂ : ℝ)⌋₊ / f h₂ < (1 + η) * (1 - ε₀)⁻¹ := by
      dsimp only [f, μ, α]; linarith [hb.2]
    exact (antitoneOn_rpow_neg_renewalQuantile hht
      (Set.mem_Ici.mpr ((le_max_left _ _).trans hfl_ge))
      (Set.mem_Ici.mpr ((le_max_left _ _).trans hdiff_ge)) hdiff_ge_fl).trans
      (((div_lt_iff₀ hp).mp hdiv).le.trans_eq (by ring))
  have h2_le : (1 - η) * C_tilde * ∫ ω, ((linearRenewalTime τ h₂ ω : ℝ) + 1) ^ (-α) ∂P ≤
      ∫ ω, linearAutocov a σSq (linearRenewalTime τ h₂ ω : ℤ) ∂P := by
    rw [← integral_const_mul]
    exact integral_mono_ae ((integrable_add_one_rpow_neg_renewalTime hτ_meas h₂ hα0.le).const_mul _)
      ((memLp_linearAutocov_renewalTime (P := P) ha hσ.le hτ_meas h₂).integrable one_le_two)
      (ae_of_all _ fun ω ↦ (hC_band ω).1)
  rw [covariance_eq_sub (memLp_linearAutocov_renewalTime (P := P) ha hσ.le hτ_meas h₁)
    (memLp_linearAutocov_renewalTime (P := P) ha hσ.le hτ_meas h₂)]
  have hhi_final : ∫ ω, linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ) *
        linearAutocov a σSq (linearRenewalTime τ h₂ ω : ℤ) ∂P ≤
      (1 + η) ^ 3 * (1 - ε₀)⁻¹ * (C_tilde * L₀) *
        (∫ ω, |linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ)| ∂P) * f h₂ := by
    have h1η_nn : 0 ≤ 1 + η := by linarith
    have h1 := hL_diff.trans (mul_le_mul_of_nonneg_left hf_ratio
      (mul_nonneg h1η_nn hL₀_pos.le))
    rw [← heq_abs]
    exact (hprod_le.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 hEY1_nn) (mul_nonneg h1η_nn hC_pos.le))).trans_eq (by ring)
  have hlo_final : (1 - η) ^ 2 * (C_tilde * L₀) *
        (∫ ω, |linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ)| ∂P) * f h₂ ≤
      (∫ ω, linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ) ∂P) *
        ∫ ω, linearAutocov a σSq (linearRenewalTime τ h₂ ω : ℤ) ∂P := by
    rw [← heq_abs]
    calc (1 - η) ^ 2 * (C_tilde * L₀) *
          (∫ ω, linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ) ∂P) * f h₂
        = (1 - η) * C_tilde * ((∫ ω, linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ) ∂P) *
            ((1 - η) * L₀ * f h₂)) := by ring
      _ ≤ (1 - η) * C_tilde * ((∫ ω, linearAutocov a σSq (linearRenewalTime τ h₁ ω : ℤ) ∂P) *
            ∫ ω, ((linearRenewalTime τ h₂ ω : ℝ) + 1) ^ (-α) ∂P) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_h2 hEY1_nn)
            (mul_nonneg h1η_nn hC_pos.le)
      _ ≤ _ := (mul_le_mul_of_nonneg_left h2_le hEY1_nn).trans_eq' (by ring)
  exact (sub_le_sub hhi_final hlo_final).trans_eq (by dsimp only [f]; ring)

lemma critical_R2a_bound (K_cov : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (V_n : ℝ) (g : ℕ → ℝ)
    {C₂ ε₀ S_max : ℝ} (hC₂ : 0 ≤ C₂) (hε0 : 0 < ε₀) (hS_nn : 0 ≤ S_max)
    (hf_nn : ∀ h, 0 ≤ f h) {m M n : ℕ} (hm2 : 2 ≤ m) (hMn : M ≤ n)
    (hV_eq : ∑ h ∈ Finset.Icc 1 n, f h = V_n)
    (hg_eq : ∀ h, g h = ((h : ℝ) + 1) * f h) (hg_le : ∀ h ∈ Finset.Icc 1 n, g h ≤ S_max)
    (hK_cs : ∀ h₁ ≥ 2, ∀ h₂ ≥ 2, |K_cov h₁ h₂| ≤ 2 * C₂ * f h₁ * f h₂)
    (R : Finset (ℕ × ℕ))
    (hR_sub : ∀ p ∈ R, p.1 ∈ Finset.Icc 1 M ∧ p.2 ∈ Finset.Icc 1 M ∧
      m < p.1 ∧ p.1 ≤ p.2 ∧ ε₀ * (p.2 : ℝ) ≤ (p.1 : ℝ)) :
    ∑ p ∈ R, |K_cov p.1 p.2| ≤ (2 * C₂ / ε₀) * S_max * V_n := by
  let Sn := Finset.Icc 1 n
  let T : Finset (ℕ × ℕ) := Sn.biUnion fun h₂ ↦ (Sn.filter fun h₁ ↦
    m < h₁ ∧ h₁ ≤ h₂ ∧ ε₀ * (h₂ : ℝ) ≤ (h₁ : ℝ)).map
    ⟨fun h₁ ↦ (h₁, h₂), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  have hsub_T : R ⊆ T := fun p hp ↦ by
    obtain ⟨hp1, hp2, hm1, h12, hεp⟩ := hR_sub p hp
    rw [Finset.mem_Icc] at hp1 hp2
    exact Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_Icc.mpr ⟨hp2.1, hp2.2.trans hMn⟩,
      Finset.mem_map.mpr ⟨p.1, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp1.1, hp1.2.trans hMn⟩, hm1, h12, hεp⟩, rfl⟩⟩
  have hinner : ∀ h₂ ∈ Sn,
      ∑ p ∈ (Sn.filter fun h₁ ↦ m < h₁ ∧ h₁ ≤ h₂ ∧ ε₀ * (h₂ : ℝ) ≤ (h₁ : ℝ)).map
          ⟨fun h₁ ↦ (h₁, h₂), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩, |K_cov p.1 p.2| ≤
        f h₂ * (2 * C₂ / ε₀ * S_max) := fun h₂ hh₂ ↦ by
    rw [Finset.sum_map]
    let F := Sn.filter fun h₁ ↦ m < h₁ ∧ h₁ ≤ h₂ ∧ ε₀ * (h₂ : ℝ) ≤ (h₁ : ℝ)
    have hh₂_pos : (0 : ℝ) < h₂ := Nat.cast_pos.mpr (Finset.mem_Icc.mp hh₂).1
    have hle_pt : ∀ h₁ ∈ F, |K_cov h₁ h₂| ≤ 2 * C₂ * f h₂ * (S_max / (ε₀ * (h₂ : ℝ))) :=
      fun h₁ hh₁ ↦ by
        simp only [F, Finset.mem_filter, Sn, Finset.mem_Icc] at hh₁
        have hf1 : f h₁ ≤ S_max / (ε₀ * (h₂ : ℝ)) := by
          have hg1 : ((h₁ : ℝ) + 1) * f h₁ ≤ S_max :=
            (hg_eq h₁).symm ▸ hg_le h₁ (Finset.mem_Icc.mpr hh₁.1)
          have h2 : ε₀ * (h₂ : ℝ) * f h₁ ≤ S_max :=
            (mul_le_mul_of_nonneg_right (by linarith : ε₀ * (h₂ : ℝ) ≤ (h₁ : ℝ) + 1)
              (hf_nn h₁)).trans hg1
          exact (le_div_iff₀ (mul_pos hε0 hh₂_pos)).mpr (by linarith)
        exact (hK_cs h₁ (hm2.trans hh₁.2.1.le) h₂ ((hm2.trans hh₁.2.1.le).trans hh₁.2.2.1)).trans
          (by rw [show 2 * C₂ * f h₁ * f h₂ = 2 * C₂ * f h₂ * f h₁ by ring]
              exact mul_le_mul_of_nonneg_left hf1 (mul_nonneg (mul_nonneg zero_le_two hC₂)
                (hf_nn h₂)))
    have hcard : (F.card : ℝ) ≤ h₂ := by
      refine (Nat.cast_le.mpr (Finset.card_le_card (s := F) (t := Finset.Icc 1 h₂)
        fun x hx ↦ ?_)).trans_eq (by simp)
      simp only [F, Finset.mem_filter, Sn, Finset.mem_Icc] at hx ⊢
      exact ⟨hx.1.1, hx.2.2.1⟩
    calc ∑ h₁ ∈ F, |K_cov h₁ h₂|
        ≤ (F.card : ℝ) * (2 * C₂ * f h₂ * (S_max / (ε₀ * (h₂ : ℝ)))) :=
          (Finset.sum_le_sum hle_pt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (h₂ : ℝ) * (2 * C₂ * f h₂ * (S_max / (ε₀ * (h₂ : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC₂)
            (hf_nn h₂)) (div_nonneg hS_nn (mul_pos hε0 hh₂_pos).le))
      _ = f h₂ * (2 * C₂ / ε₀ * S_max) := by field_simp [hh₂_pos.ne', hε0.ne']
  calc ∑ p ∈ R, |K_cov p.1 p.2|
      ≤ ∑ p ∈ T, |K_cov p.1 p.2| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_T fun _ _ _ ↦ abs_nonneg _
    _ = ∑ h₂ ∈ Sn, ∑ p ∈ (Sn.filter fun h₁ ↦
          m < h₁ ∧ h₁ ≤ h₂ ∧ ε₀ * (h₂ : ℝ) ≤ (h₁ : ℝ)).map
          ⟨fun h₁ ↦ (h₁, h₂), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩, |K_cov p.1 p.2| :=
        Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
          simp only [Finset.mem_map] at hp1 hp2
          rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, heq⟩
          exact hij (Prod.ext_iff.mp heq).2.symm
    _ ≤ ∑ h₂ ∈ Sn, f h₂ * (2 * C₂ / ε₀ * S_max) := Finset.sum_le_sum hinner
    _ = (2 * C₂ / ε₀) * S_max * V_n := by rw [← Finset.sum_mul, hV_eq]; ring

lemma critical_C_err_bound {δ M_coef : ℝ} (hδ : 0 < δ) (hM : 0 < M_coef) :
    let ε₀ : ℝ := min (1 / 4) (δ / (64 * M_coef))
    let η : ℝ := min (1 / 16) (δ / (64 * M_coef))
    let C_err : ℝ := (1 + η) ^ 3 * (1 - ε₀)⁻¹ - (1 - η) ^ 2
    0 ≤ C_err ∧ C_err * M_coef < δ / 4 := by
  intro ε₀ η C_err
  have hε_le : ε₀ ≤ 1 / 4 := min_le_left _ _
  have hη_le : η ≤ 1 / 16 := min_le_left _ _
  have hε_bd : ε₀ ≤ δ / (64 * M_coef) := min_le_right _ _
  have hη_bd : η ≤ δ / (64 * M_coef) := min_le_right _ _
  have hε_nn : 0 ≤ ε₀ := le_min (by norm_num) (by positivity)
  have hη_nn : 0 ≤ η := le_min (by norm_num) (by positivity)
  have h1ε_pos : 0 < 1 - ε₀ := by linarith
  have hC_nn : 0 ≤ C_err := by
    have h1 : (1 - η) ^ 2 ≤ 1 := by nlinarith
    have hinv : 1 ≤ (1 - ε₀)⁻¹ := one_le_inv₀ h1ε_pos |>.mpr (by linarith)
    have hp : 1 ≤ (1 + η) ^ 3 := by nlinarith
    have h2 : 1 ≤ (1 + η) ^ 3 * (1 - ε₀)⁻¹ := by nlinarith
    linarith
  have hinv_le : (1 - ε₀)⁻¹ ≤ 1 + 2 * ε₀ := by rw [inv_le_iff_one_le_mul₀ h1ε_pos]; nlinarith
  have hcub : (1 + η) ^ 3 ≤ 1 + 4 * η := by
    have hsq : η ^ 2 ≤ η / 16 := by nlinarith
    have hcu : η ^ 3 ≤ η / 256 := by nlinarith
    nlinarith [show (1 + η) ^ 3 = 1 + 3 * η + 3 * η ^ 2 + η ^ 3 by ring]
  have hlo : 1 - 2 * η ≤ (1 - η) ^ 2 := by
    nlinarith [sq_nonneg η, show (1 - η) ^ 2 = 1 - 2 * η + η ^ 2 by ring]
  have hC_lin : C_err ≤ 8 * η + 4 * ε₀ := by
    have hC_le : C_err ≤ (1 + 4 * η) * (1 + 2 * ε₀) - (1 - 2 * η) :=
      sub_le_sub (mul_le_mul hcub hinv_le (by positivity) (by positivity)) hlo
    have heq : (1 + 4 * η) * (1 + 2 * ε₀) - (1 - 2 * η) = 6 * η + 2 * ε₀ + 8 * η * ε₀ := by ring
    nlinarith [show 8 * η * ε₀ ≤ 2 * η by nlinarith]
  refine ⟨hC_nn, ?_⟩
  calc C_err * M_coef ≤ (8 * η + 4 * ε₀) * M_coef := mul_le_mul_of_nonneg_right hC_lin hM.le
    _ = 8 * (η * M_coef) + 4 * (ε₀ * M_coef) := by ring
    _ ≤ 8 * (δ / 64) + 4 * (δ / 64) := by
        have h1 : η * M_coef ≤ δ / 64 :=
          (mul_le_mul_of_nonneg_right hη_bd hM.le).trans_eq (by field_simp [hM.ne'])
        have h2 : ε₀ * M_coef ≤ δ / 64 :=
          (mul_le_mul_of_nonneg_right hε_bd hM.le).trans_eq (by field_simp [hM.ne'])
        linarith
    _ = 3 * δ / 16 := by ring
    _ < δ / 4 := by linarith


end CriticalBlockVariance

end Papers.arxiv_2409_09498

end
