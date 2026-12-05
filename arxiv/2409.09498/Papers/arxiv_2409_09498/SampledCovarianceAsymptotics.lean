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

public import Papers.arxiv_2409_09498.SampledCovariance

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Sampled Autocovariance Asymptotics

Formalizes the asymptotic behavior of the autocovariance function of renewal-sampled long-memory
processes across the heavy-tail regimes ($0 < \alpha < 1$ and $\alpha = 1$ with infinite mean) and
the finite-mean renewal regime, together with a discrete-time $\alpha = 1/2$, $d = 1/4$
counterexample to the unscaled constant under the quantile convention $1 / (1 - F(b_n)) = n$,
from Section 2 of Ould-Haye and Philippe (`arXiv:2409.09498`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2409.09498».tendsto_sampledContAutocov_of_lt_one`,
  `Papers.«arxiv-2409.09498».tendsto_sampledDiscAutocov_of_lt_one`,
  `Papers.«arxiv-2409.09498».tendsto_sampledDiscAutocov_of_discrete_lt_one`.
- `Papers.«arxiv-2409.09498».tendsto_sampledContAutocov_alpha_one`,
  `Papers.«arxiv-2409.09498».tendsto_sampledDiscAutocov_alpha_one`.
- `Papers.«arxiv-2409.09498».tendsto_sampledContAutocov_finite_mean`,
  `Papers.«arxiv-2409.09498».tendsto_sampledDiscAutocov_finite_mean`.
- `Papers.«arxiv-2409.09498».propSigmaY_pareto_half_counterexample`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2409_09498

section PropositionOne

private lemma rpow_neg_le_one_add_rpow_neg' {a p x : ℝ} (ha : 0 < a) (hap : a < p) (hx : 0 < x) :
    x ^ (-a) ≤ 1 + x ^ (-p) := by
  rcases le_or_gt 1 x with hx1 | hx1
  · have h1 : x ^ (-a) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hx1 (neg_nonpos.mpr ha.le)
    linarith [Real.rpow_nonneg hx.le (-p)]
  · linarith [Real.rpow_le_rpow_of_exponent_ge hx hx1.le (by linarith : -p ≤ -a)]

private lemma tendsto_rpow_neg_one_limit_of_lt_one {α d : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (_hd0 : 0 < d) (hd1 : d < 1 / 2) :
    ∫ ω', (Real.Gamma (1 - α) ^ (1 / α) * stableSubordinator α 1 ω') ^ (2 * d - 1)
      ∂(stableSubordinatorProb α) = Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
        (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d))) := by
  have hL := isUnitAlphaStableSubordinator_stableSubordinator hα0 hα1
  have hΓ_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have h_eq : (fun ω' ↦ (Real.Gamma (1 - α) ^ (1 / α) * stableSubordinator α 1 ω') ^ (2 * d - 1)) =
      fun ω' ↦ Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
        (stableSubordinator α 1 ω') ^ (-(1 - 2 * d)) := by
    ext ω'; rw [Real.mul_rpow (Real.rpow_pos_of_pos hΓ_pos _).le (hL.nonneg ω' zero_le_one),
      ← Real.rpow_mul hΓ_pos.le, one_div_mul_eq_div, show 2 * d - 1 = -(1 - 2 * d) by ring]
  rw [h_eq, integral_const_mul, hL.integral_rpow_neg_one (a := 1 - 2 * d) (by linarith)]

private lemma tendsto_slowFactor_mul_rpow_neg_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} {b : ℕ → ℝ} {u : ℝ → ℝ}
    {r C_tilde L_r K C_p : ℝ} {n₀ : ℕ} (hr : 0 < r) (hK : 0 < K) (_hCp : 0 ≤ C_p)
    (hT_meas : ∀ n, Measurable (T n)) (hT_nn : ∀ n ≥ n₀, ∀ᵐ ω ∂P, 0 ≤ T n ω)
    (hb_pos : ∀ n ≥ n₀, 0 < b n) (hb_top : Tendsto b atTop atTop)
    (hu_meas : Measurable u) (hu_lim : Tendsto u atTop (𝓝 C_tilde)) (hu_bd : ∀ y ≥ 1, |u y| ≤ K)
    (h_int_r : Tendsto (fun n ↦ ∫ ω, ((T n ω + 1) / b n) ^ (-r) ∂P) atTop (𝓝 L_r))
    (h_int_p : ∀ n ≥ n₀, Integrable (fun ω ↦ ((T n ω + 1) / b n) ^ (-(r + 1))) P ∧
        ∫ ω, ((T n ω + 1) / b n) ^ (-(r + 1)) ∂P ≤ C_p) :
    Tendsto (fun n ↦ ∫ ω, u (T n ω + 1) * ((T n ω + 1) / b n) ^ (-r) ∂P) atTop
      (𝓝 (C_tilde * L_r)) := by
  let Z : ℕ → Ω → ℝ := fun n ω ↦ (T n ω + 1) / b n
  have hZ_meas : ∀ n, Measurable (Z n) := fun n ↦ ((hT_meas n).add measurable_const).div_const _
  have h_ae_ge1 : ∀ n ≥ n₀, ∀ᵐ ω ∂P, 1 ≤ T n ω + 1 :=
    fun n hn ↦ (hT_nn n hn).mono fun _ hω ↦ by linarith
  have h_ae_pos : ∀ n ≥ n₀, ∀ᵐ ω ∂P, 0 < Z n ω :=
    fun n hn ↦ (h_ae_ge1 n hn).mono fun _ hω ↦ div_pos (by linarith) (hb_pos n hn)
  have hZ_r_int : ∀ n ≥ n₀, Integrable (fun ω ↦ (Z n ω) ^ (-r)) P := fun n hn ↦
    ((integrable_const (1 : ℝ)).add (h_int_p n hn).1).mono'
      ((hZ_meas n).pow_const (-r)).aestronglyMeasurable ((h_ae_pos n hn).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hω.le _)]
        exact rpow_neg_le_one_add_rpow_neg' hr (lt_add_one r) hω)
  have huZ_int : ∀ n ≥ n₀, Integrable (fun ω ↦ u (T n ω + 1) * (Z n ω) ^ (-r)) P := fun n hn ↦
    ((hZ_r_int n hn).const_mul K).mono'
      ((hu_meas.comp ((hT_meas n).add measurable_const)).mul
        ((hZ_meas n).pow_const (-r))).aestronglyMeasurable
      (((h_ae_ge1 n hn).and (h_ae_pos n hn)).mono fun ω ⟨h1, hpos⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
        exact mul_le_mul_of_nonneg_right (hu_bd _ h1) (Real.rpow_nonneg hpos.le _))
  have h_sub_int : ∀ n ≥ n₀, Integrable (fun ω ↦ (u (T n ω + 1) - C_tilde) * (Z n ω) ^ (-r)) P :=
    fun n hn ↦ by
      have heq : (fun ω ↦ (u (T n ω + 1) - C_tilde) * (Z n ω) ^ (-r)) =
          fun ω ↦ u (T n ω + 1) * (Z n ω) ^ (-r) - C_tilde * (Z n ω) ^ (-r) := by ext ω; ring
      rw [heq]; exact (huZ_int n hn).sub ((hZ_r_int n hn).const_mul C_tilde)
  have h_err_lim : Tendsto (fun n ↦ ∫ ω, (u (T n ω + 1) - C_tilde) * (Z n ω) ^ (-r) ∂P)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let L_abs : ℝ := |L_r| + 1; have hL_abs : 0 < L_abs := by positivity
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (hu_lim.eventually (Metric.ball_mem_nhds C_tilde (by positivity : 0 < ε / (4 * L_abs))))
    let M : ℝ := max 1 M₀
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (h_int_r.eventually (Metric.ball_mem_nhds L_r zero_lt_one))
    let C_err : ℝ := (K + |C_tilde|) * M * (C_p ^ 2 + 1)
    have h_inv_lim : Tendsto (fun n ↦ C_err * (b n)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hb_top).const_mul C_err
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (h_inv_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 4)))
    refine ⟨max n₀ (max N₁ N₂), fun n hn ↦ ?_⟩
    rcases max_le_iff.mp hn with ⟨hn₀', hN⟩; rcases max_le_iff.mp hN with ⟨hN₁', hN₂'⟩
    rw [Real.dist_eq, sub_zero]; have hb_n : 0 < b n := hb_pos n hn₀'
    have h_dom_int : Integrable (fun ω ↦ (ε / (4 * L_abs)) * (Z n ω) ^ (-r) +
        ((K + |C_tilde|) * M * (b n)⁻¹) * (Z n ω) ^ (-(r + 1))) P :=
      ((hZ_r_int n hn₀').const_mul _).add ((h_int_p n hn₀').1.const_mul _)
    refine abs_integral_le_integral_abs.trans_lt
      ((integral_mono_ae (h_sub_int n hn₀').abs h_dom_int ?_).trans_lt ?_)
    · filter_upwards [h_ae_ge1 n hn₀', h_ae_pos n hn₀'] with ω h1 hpos
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
      have hZr_nn := Real.rpow_nonneg hpos.le (-r)
      have hZp_nn := Real.rpow_nonneg hpos.le (-(r + 1))
      rcases le_or_gt M (T n ω + 1) with hM_le | hM_gt
      · have hsm : |u (T n ω + 1) - C_tilde| ≤ ε / (4 * L_abs) := by
          have hb := hM₀ _ ((le_max_right 1 M₀).trans hM_le); rw [Real.dist_eq] at hb; exact hb.le
        linarith [mul_le_mul_of_nonneg_right hsm hZr_nn,
          show 0 ≤ ((K + |C_tilde|) * M * (b n)⁻¹) * (Z n ω) ^ (-(r + 1)) from
            mul_nonneg (by positivity) hZp_nn]
      · have h_bd : |u (T n ω + 1) - C_tilde| ≤ K + |C_tilde| := by
          linarith [abs_sub (u (T n ω + 1)) C_tilde, hu_bd _ h1]
        have h_pow_le : (Z n ω) ^ (-r) ≤ (M / b n) * (Z n ω) ^ (-(r + 1)) := by
          rw [show (Z n ω) ^ (-r) = Z n ω * (Z n ω) ^ (-(r + 1)) by
            rw [← Real.rpow_one_add' hpos.le (by linarith : 1 + -(r + 1) ≠ 0)]; congr 1; ring]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM_gt.le hb_n.le) hZp_nn
        have h_prod := mul_le_mul h_bd h_pow_le hZr_nn (by positivity)
        have h_eq : (K + |C_tilde|) * ((M / b n) * (Z n ω) ^ (-(r + 1))) =
            ((K + |C_tilde|) * M * (b n)⁻¹) * (Z n ω) ^ (-(r + 1)) := by rw [div_eq_mul_inv]; ring
        linarith [mul_nonneg (by positivity : 0 ≤ ε / (4 * L_abs)) hZr_nn]
    · rw [integral_add ((hZ_r_int n hn₀').const_mul _) ((h_int_p n hn₀').1.const_mul _),
        integral_const_mul, integral_const_mul]
      have h_int_r_le : ∫ ω, (Z n ω) ^ (-r) ∂P ≤ L_abs := by
        have hb := hN₁ n hN₁'; rw [Real.dist_eq, abs_lt] at hb
        dsimp only [L_abs]; linarith [le_abs_self L_r]
      have h_first : (ε / (4 * L_abs)) * ∫ ω, (Z n ω) ^ (-r) ∂P ≤ ε / 4 :=
        (mul_le_mul_of_nonneg_left h_int_r_le (by positivity)).trans_eq (by field_simp [hL_abs.ne'])
      have h_second : ((K + |C_tilde|) * M * (b n)⁻¹) * ∫ ω, (Z n ω) ^ (-(r + 1)) ∂P ≤ ε / 4 := by
        have hb := hN₂ n hN₂'; rw [Real.dist_eq, sub_zero, abs_lt] at hb
        have h_le : ((K + |C_tilde|) * M * (b n)⁻¹) * C_p ≤ C_err * (b n)⁻¹ := by
          dsimp only [C_err]
          nlinarith [sq_nonneg (C_p - 1), show 0 ≤ (K + |C_tilde|) * M * (b n)⁻¹ by positivity]
        exact ((mul_le_mul_of_nonneg_left (h_int_p n hn₀').2 (by positivity)).trans h_le).trans
          hb.2.le
      linarith
  have h_main := h_err_lim.add (h_int_r.const_mul C_tilde); rw [zero_add] at h_main
  refine h_main.congr' ((eventually_ge_atTop n₀).mono fun n hn ↦ ?_)
  dsimp only
  rw [← integral_const_mul, ← integral_add (h_sub_int n hn) ((hZ_r_int n hn).const_mul C_tilde)]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; ring)

private def contSlowFactorMeas (σ_X : ℝ → ℝ) (d y : ℝ) : ℝ := σ_X (|y - 1|) * y ^ (1 - 2 * d)

private lemma contSlowFactorMeas_spec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ_X : ℝ → ℝ} (hX : IsContCovStationary P X σ_X)
    {d C_tilde : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) (hC : 0 < C_tilde)
    (hasymp : Tendsto (fun h : ℝ ↦ σ_X h / h ^ (2 * d - 1)) atTop (𝓝 C_tilde)) :
    Measurable (contSlowFactorMeas σ_X d) ∧ Tendsto (contSlowFactorMeas σ_X d) atTop (𝓝 C_tilde) ∧
      (∃ K > 0, ∀ y ≥ 1, |contSlowFactorMeas σ_X d y| ≤ K) ∧ ∀ s ≥ 0, ∀ b > 0,
        σ_X s / b ^ (2 * d - 1) =
          contSlowFactorMeas σ_X d (s + 1) * ((s + 1) / b) ^ (2 * d - 1) := by
  obtain ⟨h_id, hu_lim, K, hK, hu_bd⟩ := hX.covSlowFactor_spec hd0 hd1 hC hasymp
  have heq : ∀ y ≥ 1, contSlowFactorMeas σ_X d y = covSlowFactor σ_X d y := fun y hy ↦ by
    simp only [contSlowFactorMeas, covSlowFactor_apply, abs_of_nonneg (sub_nonneg.mpr hy)]
  refine ⟨(hX.measurable_autocov_abs.comp (continuous_id.sub continuous_const).measurable).mul
      (measurable_id.pow_const _),
    hu_lim.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun y hy ↦ (heq y hy).symm),
    ⟨K, hK, fun y hy ↦ (heq y hy).symm ▸ hu_bd y hy⟩, fun s hs b hb ↦ ?_⟩
  rw [h_id s hs, ← heq (s + 1) (by linarith), mul_div_assoc, Real.div_rpow (by linarith) hb.le]

private def discSlowFactorMeas (σ_X : ℤ → ℝ) (d y : ℝ) : ℝ := discCovSlowFactor σ_X d ⌊y⌋₊

private lemma discSlowFactorMeas_spec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P)
    {d C_tilde : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) (hC : 0 < C_tilde)
    (hasymp : Tendsto (fun h : ℕ ↦ autocovariance X P (h : ℤ) / (h : ℝ) ^ (2 * d - 1))
      atTop (𝓝 C_tilde)) :
    Measurable (discSlowFactorMeas (autocovariance X P) d) ∧
      Tendsto (discSlowFactorMeas (autocovariance X P) d) atTop (𝓝 C_tilde) ∧
      (∃ K > 0, ∀ y ≥ 1, |discSlowFactorMeas (autocovariance X P) d y| ≤ K) ∧
      ∀ m : ℕ, ∀ b > 0, autocovariance X P (m : ℤ) / b ^ (2 * d - 1) =
        discSlowFactorMeas (autocovariance X P) d ((m : ℝ) + 1) *
          (((m : ℝ) + 1) / b) ^ (2 * d - 1) := by
  let σ_X : ℤ → ℝ := autocovariance X P
  obtain ⟨h_id, hu_lim, K, hK, hu_bd⟩ := discCovSlowFactor_spec hX hd0 hd1 hC hasymp
  refine ⟨(Measurable.of_discrete (f := discCovSlowFactor σ_X d)).comp
      (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h), hu_lim.comp tendsto_nat_floor_atTop,
    ⟨K, hK, fun y hy ↦ hu_bd ⌊y⌋₊ (Nat.le_floor (by exact_mod_cast hy))⟩, fun m b hb ↦ ?_⟩
  have hfl : ⌊(m : ℝ) + 1⌋₊ = m + 1 := by exact_mod_cast Nat.floor_natCast (m + 1)
  rw [h_id m, discSlowFactorMeas, hfl, mul_div_assoc, Real.div_rpow (by positivity) hb.le]

private lemma discInterarrival_real_spec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → ℕ} (hindep : iIndepFun τ P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P) :
    let Δ : ℕ → Ω → ℝ := fun i ω ↦ (τ i ω : ℝ)
    iIndepFun Δ P ∧ (∀ i, Measurable (Δ i)) ∧ (∀ i, HasLaw (Δ i) (P.map (Δ 0)) P) ∧
      ∀ h ω, renewalWalk Δ h ω = (linearRenewalTime τ h ω : ℝ) := by
  intro Δ; have hc : Measurable (fun n : ℕ ↦ (n : ℝ)) := Measurable.of_discrete
  have hΔ : ∀ i, Measurable (Δ i) := fun i ↦ hc.comp (hτ_meas i)
  exact ⟨hindep.comp (fun _ n ↦ (n : ℝ)) (fun _ ↦ hc), hΔ,
    fun i ↦ ⟨(hΔ i).aemeasurable, ((hτ_ident i).comp hc).map_eq⟩,
    fun h ω ↦ by simp [Δ, renewalWalk_apply, linearRenewalTime_apply]⟩

private lemma tendstoInDistribution_add_one_div {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {T : ℕ → Ω → ℝ} {a : ℕ → ℝ} {W : Ω' → ℝ}
    (hd : TendstoInDistribution (fun n ω ↦ T n ω / a n) atTop W (fun _ ↦ P) P')
    (hT_meas : ∀ n, Measurable (T n)) (ha_top : Tendsto a atTop atTop) :
    TendstoInDistribution (fun n ω ↦ (T n ω + 1) / a n) atTop W (fun _ ↦ P) P' := by
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hd
    (fun n ↦ (((hT_meas n).add_const 1).div_const _).aemeasurable) fun ε hε ↦
      tendsto_const_nhds.congr' ((ha_top.eventually (eventually_gt_atTop (1 / ε))).mono
        fun n han ↦ ?_)
  have ha_pos : 0 < a n := (one_div_pos.mpr hε).trans han
  have hemp : {ω : Ω | ε ≤ dist ((T n ω + 1) / a n) (T n ω / a n)} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, Real.dist_eq]
    rw [show (T n ω + 1) / a n - T n ω / a n = 1 / a n by ring, abs_of_pos (one_div_pos.mpr ha_pos)]
    exact (div_lt_comm₀ ha_pos hε).mpr han
  dsimp only; simp [hemp]

private lemma ae_nonneg_renewalWalk_of_heavyTail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hΔ_meas : ∀ j, Measurable (Δ j)) (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ α ℓ) :
    (∀ j, ∀ᵐ ω ∂P, 0 ≤ Δ j ω) ∧ ∀ n, ∀ᵐ ω ∂P, 0 ≤ renewalWalk Δ n ω := by
  have hΔ_nn : ∀ j, ∀ᵐ ω ∂P, 0 ≤ Δ j ω := fun j ↦ by
    have h0 := (hlaw j).map_eq ▸ hht.measure_Iic_zero
    rw [Measure.map_apply (hΔ_meas j) measurableSet_Iic, measure_eq_zero_iff_ae_notMem] at h0
    exact h0.mono fun _ hω ↦ (not_le.mp hω).le
  refine ⟨hΔ_nn, fun n ↦ ((ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr
    fun j _ ↦ hΔ_nn j).mono fun ω hω ↦ by
      rw [renewalWalk_apply]; exact Finset.sum_nonneg fun j hj ↦ hω j hj⟩

private lemma integrable_add_one_div_rpow_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {a p : ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ᵐ ω ∂P, 0 ≤ f ω) (ha : 0 < a) (hp : 0 < p) :
    Integrable (fun ω ↦ ((f ω + 1) / a) ^ (-p)) P :=
  (integrable_const (a ^ p)).mono'
    (((hf_meas.add_const 1).div_const a).pow_const (-p)).aestronglyMeasurable
    (hf_nn.mono fun ω h0 ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) ha.le) _),
        show a ^ p = (1 / a) ^ (-p) by
          rw [one_div, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, neg_neg]]
      exact Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr ha)
        (div_le_div_of_nonneg_right (by linarith) ha.le) (by linarith))

private lemma tendsto_integral_slowFactor_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} {α : ℝ}
    {ℓ u : ℝ → ℝ} {d C_tilde K : ℝ} (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ α ℓ) (hα1 : α < 1)
    (hd0 : 0 < d) (hd1 : d < 1 / 2) (hu_meas : Measurable u)
    (hu_lim : Tendsto u atTop (𝓝 C_tilde)) (hK : 0 < K) (hu_bd : ∀ y ≥ 1, |u y| ≤ K) :
    Tendsto (fun h : ℕ ↦ ∫ ω, u (renewalWalk Δ h ω + 1) *
        ((renewalWalk Δ h ω + 1) / renewalQuantile μ h) ^ (2 * d - 1) ∂P) atTop
      (𝓝 (C_tilde * Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
        (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d))))) := by
  have := hht.isProbabilityMeasure; let r : ℝ := 1 - 2 * d
  have hr : 0 < r := by dsimp only [r]; linarith
  have hL := isUnitAlphaStableSubordinator_stableSubordinator hht.alpha_pos hα1
  obtain ⟨hΔ_nn, hT_nn⟩ := ae_nonneg_renewalWalk_of_heavyTail hΔ_meas hlaw hht
  obtain ⟨C_M, hC_M⟩ := lemma_technical_i hindep hΔ_meas hlaw hht (r := r + 1) (by positivity)
  have hZ_int_bd : ∀ n ≥ 2,
      Integrable (fun ω ↦ ((renewalWalk Δ n ω + 1) / renewalQuantile μ n) ^ (-(r + 1))) P ∧
        ∫ ω, ((renewalWalk Δ n ω + 1) / renewalQuantile μ n) ^ (-(r + 1)) ∂P ≤ max 0 C_M :=
    fun n hn ↦ by
      have hb_pos := hht.renewalQuantile_pos hn
      have hall := (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr fun j _ ↦ hΔ_nn j
      have hM_nn : ∀ᵐ ω ∂P, 0 ≤ runningMax Δ n ω := hall.mono fun ω hω ↦ by
        rw [runningMax_of_pos Δ (by omega)]
        exact (hω 0 (Finset.mem_range.mpr (by omega))).trans
          (Finset.le_sup' (Δ · ω) (Finset.mem_range.mpr (by omega)))
      have hM_le_T : ∀ᵐ ω ∂P, runningMax Δ n ω ≤ renewalWalk Δ n ω := hall.mono fun ω hω ↦ by
        rw [runningMax_of_pos Δ (by omega), renewalWalk_apply]
        exact Finset.sup'_le _ _ fun j hj ↦ Finset.single_le_sum (fun k hk ↦ hω k hk) hj
      have hT_int := integrable_add_one_div_rpow_neg (measurable_renewalWalk hΔ_meas n) (hT_nn n)
        hb_pos (by positivity : 0 < r + 1)
      refine ⟨hT_int, (integral_mono_ae hT_int (integrable_add_one_div_rpow_neg
        (measurable_runningMax hΔ_meas n) hM_nn hb_pos (by positivity : 0 < r + 1)) ?_).trans
        ((hC_M n (by omega)).trans (le_max_right _ _))⟩
      filter_upwards [hM_nn, hM_le_T] with ω hM hMT
      exact Real.rpow_le_rpow_of_nonpos (div_pos (by linarith) hb_pos)
        (div_le_div_of_nonneg_right (by linarith) hb_pos.le) (by linarith)
  have hd_shift := tendstoInDistribution_add_one_div
    (tendstoInDistribution_renewalWalk_div_gamma hindep hΔ_meas hlaw hht hα1 hL)
    (measurable_renewalWalk hΔ_meas) hht.tendsto_renewalQuantile_atTop
  let cΓ : ℝ := Real.Gamma (1 - α) ^ (1 / α)
  have hcΓ_pos : 0 < cΓ := Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)) _
  have hW_int_p : Integrable
      (fun ω' ↦ (cΓ * stableSubordinator α 1 ω') ^ (-(r + 1))) (stableSubordinatorProb α) := by
    have heq : (fun ω' ↦ (cΓ * stableSubordinator α 1 ω') ^ (-(r + 1))) =
        fun ω' ↦ cΓ ^ (-(r + 1)) * (stableSubordinator α 1 ω') ^ (-(r + 1)) :=
      funext fun ω' ↦ Real.mul_rpow hcΓ_pos.le (hL.nonneg ω' zero_le_one)
    rw [heq]; exact (hL.integrable_rpow_neg_one (by positivity)).const_mul _
  have h_int_r := tendsto_integral_rpow_neg_of_tendstoInDistribution hr (lt_add_one r)
    (fun n ↦ ((measurable_renewalWalk hΔ_meas n).add_const 1).div_const _)
    ((hL.measurable_eval zero_le_one).const_mul cΓ) hd_shift
    (fun n hn ↦ (hT_nn n).mono fun _ hT ↦ div_pos (by linarith) (hht.renewalQuantile_pos hn))
    (fun n hn ↦ (hZ_int_bd n hn).1) (fun n hn ↦ (hZ_int_bd n hn).2)
    ((hL.ae_pos zero_lt_one).mono fun _ hpos ↦ mul_pos hcΓ_pos hpos) hW_int_p
  have h_lim_eval : ∫ ω', (cΓ * stableSubordinator α 1 ω') ^ (-r) ∂(stableSubordinatorProb α) =
      Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
        (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d))) := by
    simpa only [show -r = 2 * d - 1 by dsimp only [r]; ring, cΓ] using
      tendsto_rpow_neg_one_limit_of_lt_one hht.alpha_pos hα1 hd0 hd1
  rw [h_lim_eval] at h_int_r
  have h_main := tendsto_slowFactor_mul_rpow_neg_general hr hK (le_max_left 0 C_M)
    (measurable_renewalWalk hΔ_meas) (fun n _ ↦ hT_nn n)
    (fun _ hn ↦ hht.renewalQuantile_pos hn) hht.tendsto_renewalQuantile_atTop
    hu_meas hu_lim hu_bd h_int_r hZ_int_bd
  rwa [show -r = 2 * d - 1 by dsimp only [r]; ring, ← mul_assoc] at h_main

private lemma tendsto_integral_slowFactor_alpha_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} {ℓ u : ℝ → ℝ}
    {d C_tilde K : ℝ} (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ 1 ℓ) (hnot : ¬ Integrable id μ)
    (hd0 : 0 < d) (hd1 : d < 1 / 2) (hu_meas : Measurable u)
    (hu_lim : Tendsto u atTop (𝓝 C_tilde)) (hK : 0 < K) (hu_bd : ∀ y ≥ 1, |u y| ≤ K) :
    Tendsto (fun h : ℕ ↦ ∫ ω, u (renewalWalk Δ h ω + 1) * ((renewalWalk Δ h ω + 1) /
        (renewalQuantile μ h *
          (logSlowVar ℓ (renewalQuantile μ h) / ℓ (renewalQuantile μ h)))) ^ (2 * d - 1) ∂P)
      atTop (𝓝 C_tilde) := by
  have := hht.isProbabilityMeasure; let r : ℝ := 1 - 2 * d
  have hr : 0 < r := by dsimp only [r]; linarith
  obtain ⟨_, hT_nn⟩ := ae_nonneg_renewalWalk_of_heavyTail hΔ_meas hlaw hht
  obtain ⟨n₀, _, hn₀_pos, C_iii, hC_iii⟩ := lemma_technical_iii hindep hΔ_meas hlaw hht
  let a : ℕ → ℝ := fun n ↦
    renewalQuantile μ n * (logSlowVar ℓ (renewalQuantile μ n) / ℓ (renewalQuantile μ n))
  have ha_pos : ∀ n ≥ n₀, 0 < a n := fun n hn ↦ by
    obtain ⟨hb1, hℓ_pos, hls_pos⟩ := hn₀_pos n hn
    exact mul_pos (zero_lt_one.trans hb1) (div_pos hls_pos hℓ_pos)
  have ha_top : Tendsto a atTop atTop := by
    have hb_top := hht.tendsto_renewalQuantile_atTop
    refine tendsto_atTop_mono' atTop ?_ hb_top
    filter_upwards [eventually_ge_atTop n₀,
      (hht.tendsto_div_logSlowVar_zero.comp hb_top).eventually (gt_mem_nhds zero_lt_one)]
      with n hn hlt
    obtain ⟨hb1, hℓ_pos, hls_pos⟩ := hn₀_pos n hn
    exact le_mul_of_one_le_right (zero_lt_one.trans hb1).le
      ((one_le_div hℓ_pos).mpr ((div_lt_one hls_pos).mp hlt).le)
  have hZ_eq : ∀ n ≥ n₀, ∀ x : ℝ, x / a n = (x / renewalQuantile μ n) *
      (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n)) := fun n hn x ↦ by
    obtain ⟨hb1, hℓ_pos, hls_pos⟩ := hn₀_pos n hn
    dsimp only [a]; field_simp [(zero_lt_one.trans hb1).ne', hℓ_pos.ne', hls_pos.ne']
  have hZ_int2 : ∀ n ≥ n₀,
      Integrable (fun ω ↦ ((renewalWalk Δ n ω + 1) / a n) ^ (-2 : ℝ)) P ∧
        ∫ ω, ((renewalWalk Δ n ω + 1) / a n) ^ (-2 : ℝ) ∂P ≤ max 0 C_iii := fun n hn ↦ by
    refine ⟨integrable_add_one_div_rpow_neg (measurable_renewalWalk hΔ_meas n) (hT_nn n)
      (ha_pos n hn) zero_lt_two, ?_⟩
    have heq : (fun ω ↦ ((renewalWalk Δ n ω + 1) / a n) ^ (-2 : ℝ)) =
        fun ω ↦ ((renewalWalk Δ n ω + 1) / renewalQuantile μ n *
          (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))) ^ (-2 : ℝ) :=
      funext fun ω ↦ by rw [hZ_eq n hn]
    rw [heq]; exact (hC_iii n hn).trans (le_max_right _ _)
  have hZ_int_p : ∀ n ≥ n₀,
      Integrable (fun ω ↦ ((renewalWalk Δ n ω + 1) / a n) ^ (-(r + 1))) P ∧
        ∫ ω, ((renewalWalk Δ n ω + 1) / a n) ^ (-(r + 1)) ∂P ≤ 1 + max 0 C_iii := fun n hn ↦ by
    have hdom_int : Integrable (fun ω ↦ 1 + ((renewalWalk Δ n ω + 1) / a n) ^ (-2 : ℝ)) P :=
      (integrable_const (1 : ℝ)).add (hZ_int2 n hn).1
    have hle_ae : ∀ᵐ ω ∂P, ((renewalWalk Δ n ω + 1) / a n) ^ (-(r + 1)) ≤
        1 + ((renewalWalk Δ n ω + 1) / a n) ^ (-2 : ℝ) :=
      (hT_nn n).mono fun _ hT ↦ rpow_neg_le_one_add_rpow_neg' (by positivity)
        (by dsimp only [r]; linarith) (div_pos (by linarith) (ha_pos n hn))
    have hint := integrable_add_one_div_rpow_neg (measurable_renewalWalk hΔ_meas n) (hT_nn n)
      (ha_pos n hn) (by positivity : 0 < r + 1)
    refine ⟨hint, (integral_mono_ae hint hdom_int hle_ae).trans ?_⟩
    rw [integral_add (integrable_const 1) (hZ_int2 n hn).1, integral_const, probReal_univ,
      smul_eq_mul, one_mul]; linarith [(hZ_int2 n hn).2]
  have hd_walk : TendstoInDistribution (fun n ω ↦ renewalWalk Δ n ω / a n) atTop
      (fun _ : Ω ↦ (1 : ℝ)) (fun _ ↦ P) P :=
    tendstoInDistribution_of_tendsto_measure_dist_ge
      ⟨fun _ ↦ aemeasurable_const, aemeasurable_const, tendsto_const_nhds⟩
      (fun n ↦ ((measurable_renewalWalk hΔ_meas n).div_const _).aemeasurable) fun ε hε ↦
      (((tendstoInMeasure_iff_measureReal_norm.mp
        (tendstoInMeasure_renewalWalk_div_alpha_one hindep hΔ_meas hlaw hht hnot)) ε hε).congr'
        ((eventually_ge_atTop n₀).mono fun n hn ↦ by
          congr 1; ext ω; simp only [Set.mem_ofPred_eq, Real.dist_eq, Real.norm_eq_abs,
            hZ_eq n hn]))
  have h_int_r := tendsto_integral_rpow_neg_of_tendstoInDistribution hr (by linarith : r < 2)
    (fun n ↦ ((measurable_renewalWalk hΔ_meas n).add_const 1).div_const _) measurable_const
    (tendstoInDistribution_add_one_div hd_walk (measurable_renewalWalk hΔ_meas) ha_top)
    (fun n hn ↦ (hT_nn n).mono fun _ hT ↦ div_pos (by linarith) (ha_pos n hn))
    (fun n hn ↦ (hZ_int2 n hn).1) (fun n hn ↦ (hZ_int2 n hn).2)
    (ae_of_all _ fun _ ↦ zero_lt_one) (integrable_const _)
  simp only [Real.one_rpow, integral_const, probReal_univ, smul_eq_mul, one_mul] at h_int_r
  have h_main := tendsto_slowFactor_mul_rpow_neg_general hr hK (by positivity)
    (measurable_renewalWalk hΔ_meas) (fun n _ ↦ hT_nn n) ha_pos ha_top hu_meas hu_lim hu_bd
    h_int_r hZ_int_p
  rwa [mul_one, show -r = 2 * d - 1 by dsimp only [r]; ring] at h_main

/-- Asymptotics of the renewal-sampled continuous-time autocovariance in the heavy-tail regime
`0 < α < 1`: if `(X_t)` is covariance stationary with `σ_X(h) / h^{2d - 1} → C_tilde`
(`0 < d < 1 / 2`, `0 < C_tilde`) and `(Δ_j)` are i.i.d. with law `μ` (`HasHeavyTail μ α ℓ`,
`α < 1`), then `σ_Y(h) / b_h^{2d - 1} → C_tilde * Γ(1 - α)^{(2d - 1)/α} * (Γ((1 - 2d)/α) /
(α * Γ(1 - 2d)))`. -/
theorem tendsto_sampledContAutocov_of_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ_X : ℝ → ℝ} (hX : IsContCovStationary P X σ_X)
    {d C_tilde : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) (hC : 0 < C_tilde)
    (hasymp : Tendsto (fun h : ℝ ↦ σ_X h / h ^ (2 * d - 1)) atTop (𝓝 C_tilde))
    {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ} (hindep : iIndepFun Δ P)
    (hΔ_meas : ∀ j, Measurable (Δ j)) (hlaw : ∀ j, HasLaw (Δ j) μ P)
    (hht : HasHeavyTail μ α ℓ) (hα1 : α < 1) :
    Tendsto (fun h : ℕ ↦ sampledContAutocov P σ_X Δ h / (renewalQuantile μ h) ^ (2 * d - 1))
      atTop (𝓝 (C_tilde * Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
        (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d))))) := by
  have := hX.isProbabilityMeasure
  obtain ⟨hu_meas, hu_lim, ⟨K, hK, hu_bd⟩, h_eq⟩ := contSlowFactorMeas_spec hX hd0 hd1 hC hasymp
  obtain ⟨_, hT_nn⟩ := ae_nonneg_renewalWalk_of_heavyTail hΔ_meas hlaw hht
  refine (tendsto_integral_slowFactor_of_lt_one hindep hΔ_meas hlaw hht hα1 hd0 hd1
    hu_meas hu_lim hK hu_bd).congr' ((eventually_ge_atTop 2).mono fun h hh ↦ ?_)
  dsimp only; rw [sampledContAutocov_apply, ← integral_div]
  exact integral_congr_ae ((hT_nn h).mono fun ω hT ↦
    (h_eq (renewalWalk Δ h ω) hT _ (hht.renewalQuantile_pos hh)).symm)

/-- Asymptotics of the renewal-sampled discrete-time autocovariance in the heavy-tail regime
`0 < α < 1`: if `(X_t)` is weakly stationary on `ℤ` with `σ_X(h) / h^{2d - 1} → C_tilde`
(`0 < d < 1 / 2`, `0 < C_tilde`) and `(τ_i)` are i.i.d. in `ℕ` with real law `μ`
(`HasHeavyTail μ α ℓ`, `α < 1`), then `σ_Y(h) / b_h^{2d - 1}` converges to
`C_tilde * Γ(1 - α)^{(2d - 1) / α} * (Γ((1 - 2d) / α) / (α * Γ(1 - 2d)))`. -/
theorem tendsto_sampledDiscAutocov_of_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P)
    {d C_tilde : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) (hC : 0 < C_tilde)
    (hasymp : Tendsto (fun h : ℕ ↦ autocovariance X P (h : ℤ) / (h : ℝ) ^ (2 * d - 1))
      atTop (𝓝 C_tilde))
    {τ : ℕ → Ω → ℕ} {α : ℝ} {ℓ : ℝ → ℝ} (hindep : iIndepFun τ P)
    (hτ_meas : ∀ i, Measurable (τ i)) (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hht : HasHeavyTail (P.map (fun ω ↦ (τ 0 ω : ℝ))) α ℓ) (hα1 : α < 1) :
    Tendsto (fun h : ℕ ↦ sampledDiscAutocov P (autocovariance X P) τ h /
        (renewalQuantile (P.map (fun ω ↦ (τ 0 ω : ℝ))) h) ^ (2 * d - 1))
      atTop (𝓝 (C_tilde * Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
        (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d))))) := by
  obtain ⟨hu_meas, hu_lim, ⟨K, hK, hu_bd⟩, h_eq⟩ := discSlowFactorMeas_spec hX hd0 hd1 hC hasymp
  obtain ⟨hΔ_indep, hΔ_meas, hΔ_law, hT_eq⟩ := discInterarrival_real_spec hindep hτ_meas hτ_ident
  refine (tendsto_integral_slowFactor_of_lt_one hΔ_indep hΔ_meas hΔ_law hht hα1 hd0 hd1
    hu_meas hu_lim hK hu_bd).congr' ((eventually_ge_atTop 2).mono fun h hh ↦ ?_)
  dsimp only; rw [sampledDiscAutocov_apply, ← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    dsimp only; rw [hT_eq h ω, h_eq (linearRenewalTime τ h ω) _ (hht.renewalQuantile_pos hh)])

/-- Discrete-lattice-tail wrapper for `tendsto_sampledDiscAutocov_of_lt_one` for positive integer
interarrivals `τ_i ≥ 1` with `P(τ_0 > k) = k^{-α} ℓ₀(k)` (`k ≥ 1`) and slowly varying `ℓ₀`. -/
theorem tendsto_sampledDiscAutocov_of_discrete_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P)
    {d C_tilde : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) (hC : 0 < C_tilde)
    (hasymp : Tendsto (fun h : ℕ ↦ autocovariance X P (h : ℤ) / (h : ℝ) ^ (2 * d - 1))
      atTop (𝓝 C_tilde))
    {τ : ℕ → Ω → ℕ} {α : ℝ} {ℓ₀ : ℝ → ℝ} (hindep : iIndepFun τ P)
    (hτ_meas : ∀ i, Measurable (τ i)) (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hα0 : 0 < α) (hα1 : α < 1) (hℓ₀ : Asymptotics.IsSlowlyVarying ℓ₀)
    (htail : ∀ k : ℕ, 1 ≤ k → P.real {ω | (k : ℝ) < (τ 0 ω : ℝ)} = (k : ℝ) ^ (-α) * ℓ₀ k) :
    Tendsto (fun h : ℕ ↦ sampledDiscAutocov P (autocovariance X P) τ h /
        (renewalQuantile (P.map (fun ω ↦ (τ 0 ω : ℝ))) h) ^ (2 * d - 1))
      atTop (𝓝 (C_tilde * Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
        (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d))))) :=
  tendsto_sampledDiscAutocov_of_lt_one hX hd0 hd1 hC hasymp hindep hτ_meas hτ_ident
    (HasHeavyTail.of_discrete_Ioi_unconditional
      ((Measurable.of_discrete : Measurable fun n : ℕ ↦ (n : ℝ)).comp (hτ_meas 0))
      (ae_of_all _ fun ω ↦ ⟨τ 0 ω, hτ_pos 0 ω, rfl⟩) hα0 hα1.le hℓ₀ htail).1 hα1

/-- Asymptotics of the renewal-sampled continuous-time autocovariance at `α = 1` with infinite mean
(`¬ Integrable id μ`): `σ_Y(h) / (b_h * (ℓ*(b_h) / ℓ(b_h)))^{2d - 1} → C_tilde`. -/
theorem tendsto_sampledContAutocov_alpha_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ_X : ℝ → ℝ} (hX : IsContCovStationary P X σ_X)
    {d C_tilde : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) (hC : 0 < C_tilde)
    (hasymp : Tendsto (fun h : ℝ ↦ σ_X h / h ^ (2 * d - 1)) atTop (𝓝 C_tilde))
    {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} {ℓ : ℝ → ℝ} (hindep : iIndepFun Δ P)
    (hΔ_meas : ∀ j, Measurable (Δ j)) (hlaw : ∀ j, HasLaw (Δ j) μ P)
    (hht : HasHeavyTail μ 1 ℓ) (hnot : ¬ Integrable id μ) :
    Tendsto (fun h : ℕ ↦ sampledContAutocov P σ_X Δ h /
        (renewalQuantile μ h *
          (logSlowVar ℓ (renewalQuantile μ h) / ℓ (renewalQuantile μ h))) ^ (2 * d - 1))
      atTop (𝓝 C_tilde) := by
  have := hX.isProbabilityMeasure
  obtain ⟨hu_meas, hu_lim, ⟨K, hK, hu_bd⟩, h_eq⟩ := contSlowFactorMeas_spec hX hd0 hd1 hC hasymp
  obtain ⟨_, hT_nn⟩ := ae_nonneg_renewalWalk_of_heavyTail hΔ_meas hlaw hht
  obtain ⟨n₀, _, hn₀_pos⟩ := hht.exists_one_lt_renewalQuantile
  refine (tendsto_integral_slowFactor_alpha_one hindep hΔ_meas hlaw hht hnot hd0 hd1
    hu_meas hu_lim hK hu_bd).congr' ((eventually_ge_atTop n₀).mono fun h hh ↦ ?_)
  obtain ⟨hb1, hℓ_pos, hls_pos⟩ := hn₀_pos h hh
  dsimp only; rw [sampledContAutocov_apply, ← integral_div]
  exact integral_congr_ae ((hT_nn h).mono fun ω hT ↦
    (h_eq (renewalWalk Δ h ω) hT _ (mul_pos (zero_lt_one.trans hb1) (div_pos hls_pos hℓ_pos))).symm)

/-- Asymptotics of the renewal-sampled discrete-time autocovariance at `α = 1` with infinite mean
(`¬ Integrable id μ`): `σ_Y(h) / (b_h * (ℓ*(b_h) / ℓ(b_h)))^{2d - 1} → C_tilde`. -/
theorem tendsto_sampledDiscAutocov_alpha_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P)
    {d C_tilde : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) (hC : 0 < C_tilde)
    (hasymp : Tendsto (fun h : ℕ ↦ autocovariance X P (h : ℤ) / (h : ℝ) ^ (2 * d - 1))
      atTop (𝓝 C_tilde))
    {τ : ℕ → Ω → ℕ} {ℓ : ℝ → ℝ} (hindep : iIndepFun τ P)
    (hτ_meas : ∀ i, Measurable (τ i)) (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hht : HasHeavyTail (P.map (fun ω ↦ (τ 0 ω : ℝ))) 1 ℓ)
    (hnot : ¬ Integrable id (P.map (fun ω ↦ (τ 0 ω : ℝ)))) :
    Tendsto (fun h : ℕ ↦ sampledDiscAutocov P (autocovariance X P) τ h /
        (renewalQuantile (P.map (fun ω ↦ (τ 0 ω : ℝ))) h *
          (logSlowVar ℓ (renewalQuantile (P.map (fun ω ↦ (τ 0 ω : ℝ))) h) /
            ℓ (renewalQuantile (P.map (fun ω ↦ (τ 0 ω : ℝ))) h))) ^ (2 * d - 1))
      atTop (𝓝 C_tilde) := by
  obtain ⟨hu_meas, hu_lim, ⟨K, hK, hu_bd⟩, h_eq⟩ := discSlowFactorMeas_spec hX hd0 hd1 hC hasymp
  obtain ⟨hΔ_indep, hΔ_meas, hΔ_law, hT_eq⟩ := discInterarrival_real_spec hindep hτ_meas hτ_ident
  obtain ⟨n₀, _, hn₀_pos⟩ := hht.exists_one_lt_renewalQuantile
  refine (tendsto_integral_slowFactor_alpha_one hΔ_indep hΔ_meas hΔ_law hht hnot hd0 hd1
    hu_meas hu_lim hK hu_bd).congr' ((eventually_ge_atTop n₀).mono fun h hh ↦ ?_)
  obtain ⟨hb1, hℓ_pos, hls_pos⟩ := hn₀_pos h hh
  dsimp only; rw [sampledDiscAutocov_apply, ← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    dsimp only; rw [hT_eq h ω, h_eq (linearRenewalTime τ h ω) _
      (mul_pos (zero_lt_one.trans hb1) (div_pos hls_pos hℓ_pos))])

end PropositionOne

section FiniteMeanRegime

private lemma tendsto_integral_slowFactor_finite_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℕ → Ω → ℝ} {u : ℝ → ℝ} {d C_tilde K : ℝ}
    (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hΔ_ident : ∀ j, IdentDistrib (Δ j) (Δ 0) P P) (hΔ_nn0 : ∀ᵐ ω ∂P, 0 ≤ Δ 0 ω)
    (hint : Integrable (Δ 0) P) (hmean : 0 < ∫ ω, Δ 0 ω ∂P) (_hd0 : 0 < d) (hd1 : d < 1 / 2)
    (hu_meas : Measurable u) (hu_lim : Tendsto u atTop (𝓝 C_tilde)) (hK : 0 < K)
    (hu_bd : ∀ y ≥ 1, |u y| ≤ K) :
    Tendsto (fun h : ℕ ↦ ∫ ω,
        u (renewalWalk Δ h ω + 1) * ((renewalWalk Δ h ω + 1) / (h : ℝ)) ^ (2 * d - 1) ∂P)
      atTop (𝓝 (C_tilde * (∫ ω, Δ 0 ω ∂P) ^ (2 * d - 1))) := by
  let m : ℝ := ∫ ω, Δ 0 ω ∂P; let r : ℝ := 1 - 2 * d
  have hr : 0 < r := by dsimp only [r]; linarith
  have hΔ_nn : ∀ j, ∀ᵐ ω ∂P, 0 ≤ Δ j ω := fun j ↦ (hΔ_ident j).symm.ae_snd measurableSet_Ici hΔ_nn0
  have hT_nn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ renewalWalk Δ n ω := fun n ↦
    ((ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr fun j _ ↦ hΔ_nn j).mono
      fun ω hω ↦ by rw [renewalWalk_apply]; exact Finset.sum_nonneg fun j hj ↦ hω j hj
  let ρ : ℝ := ∫ ω, Real.exp (-Δ 0 ω) ∂P
  have hρ_nn : 0 ≤ ρ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hexp_int : ∀ j, Integrable (fun ω ↦ Real.exp (-Δ j ω)) P := fun j ↦
    (integrable_const (1 : ℝ)).mono'
      ((Real.continuous_exp.comp continuous_neg).measurable.comp (hΔ_meas j)).aestronglyMeasurable
      ((hΔ_nn j).mono fun _ h0 ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; linarith)
  have hρ_lt_1 : ρ < 1 := by
    by_contra hge; push Not at hge; let g : Ω → ℝ := fun ω ↦ 1 - Real.exp (-Δ 0 ω)
    have hg_nn : 0 ≤ᵐ[P] g := hΔ_nn0.mono fun ω h0 ↦ by
      change 0 ≤ 1 - Real.exp (-Δ 0 ω); rw [sub_nonneg, Real.exp_le_one_iff]; linarith
    have hg_eq0 : ∫ ω, g ω ∂P = 0 := le_antisymm (by
      have : ∫ ω, g ω ∂P = 1 - ρ := by
        dsimp only [g, ρ]; rw [integral_sub (integrable_const 1) (hexp_int 0), integral_const,
          probReal_univ, smul_eq_mul, one_mul]
      linarith) (integral_nonneg_of_ae hg_nn)
    have hΔ_ae0 : Δ 0 =ᵐ[P] 0 :=
      ((integral_eq_zero_iff_of_nonneg_ae hg_nn ((integrable_const 1).sub (hexp_int 0))).mp
        hg_eq0).mono fun ω hω ↦ by
          change 1 - Real.exp (-Δ 0 ω) = 0 at hω
          have h0 : Real.exp (-Δ 0 ω) = Real.exp 0 := by rw [Real.exp_zero]; linarith
          change Δ 0 ω = 0; linarith [Real.exp_injective h0]
    exact hmean.ne' (by rw [integral_congr_ae hΔ_ae0]; simp)
  let c : ℝ := min (m / 4) ((1 - ρ) / 2)
  have hc_pos : 0 < c := lt_min (by positivity) (by linarith)
  let θ : ℝ := Real.exp c * ρ; have hθ_nn : 0 ≤ θ := by positivity
  have hθ_lt_1 : θ < 1 := by
    have hexp_c : Real.exp c * (1 - c) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-c)] : 1 - c ≤ Real.exp (-c))
        (Real.exp_pos c).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    refine (mul_lt_iff_lt_one_left (by linarith [min_le_right (m / 4) ((1 - ρ) / 2)] :
      0 < 1 - c)).mp ?_
    calc θ * (1 - c) = (Real.exp c * (1 - c)) * ρ := by dsimp only [θ]; ring
      _ ≤ 1 * ρ := mul_le_mul_of_nonneg_right hexp_c hρ_nn
      _ < 1 - c := by linarith [min_le_right (m / 4) ((1 - ρ) / 2)]
  have hchernoff : ∀ n : ℕ, P.real {ω | renewalWalk Δ n ω ≤ c * (n : ℝ)} ≤ θ ^ n := fun n ↦ by
    let f : ℕ → Ω → ℝ := fun j ω ↦ Real.exp (-Δ j ω)
    have hf_indep : iIndepFun f P := hindep.comp (fun _ x ↦ Real.exp (-x)) (fun _ ↦ by fun_prop)
    have hprod_int : Integrable (fun ω ↦ Real.exp (c * (n : ℝ)) *
        ∏ j ∈ Finset.range n, f j ω) P := by
      refine (integrable_const (Real.exp (c * (n : ℝ)))).mono'
        (measurable_const.mul (Finset.measurable_prod (Finset.range n) fun j _ ↦
          ((Real.continuous_exp.comp continuous_neg).measurable.comp
            (hΔ_meas j)))).aestronglyMeasurable
        (((ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr fun j _ ↦ hΔ_nn j).mono
          fun ω hω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (by
        rw [← Real.exp_sum, Real.exp_le_one_iff]
        exact Finset.sum_nonpos fun j hj ↦ by linarith [hω j hj])
    have hS_meas : MeasurableSet {ω | renewalWalk Δ n ω ≤ c * (n : ℝ)} :=
      measurableSet_le (measurable_renewalWalk hΔ_meas n) measurable_const
    calc P.real {ω | renewalWalk Δ n ω ≤ c * (n : ℝ)}
        = ∫ ω, {ω | renewalWalk Δ n ω ≤ c * (n : ℝ)}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
          rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ ω, Real.exp (c * (n : ℝ)) * (∏ j ∈ Finset.range n, f j ω) ∂P :=
          integral_mono ((integrable_const 1).indicator hS_meas) hprod_int fun ω ↦ by
            rw [Set.indicator_apply]; split_ifs with hω
            · rw [← Real.exp_sum, show (∑ j ∈ Finset.range n, -Δ j ω) = -renewalWalk Δ n ω by
                rw [renewalWalk_apply, Finset.sum_neg_distrib], ← Real.exp_add]
              exact Real.one_le_exp (by linarith [show renewalWalk Δ n ω ≤ c * (n : ℝ) from hω])
            · exact mul_nonneg (Real.exp_pos _).le
                (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      _ = θ ^ n := by
          rw [integral_const_mul, show (fun ω ↦ ∏ j ∈ Finset.range n, f j ω) =
              fun ω ↦ ∏ j : Finset.range n, (Finset.range n).restrict f j ω by
            ext ω; rw [Finset.restrict_def, Finset.prod_coe_sort (Finset.range n) (fun j ↦ f j ω)],
            (hf_indep.restrict (Finset.range n)).integral_fun_prod_eq_prod_integral
              (fun j ↦ (hexp_int j.1).aestronglyMeasurable)]
          have hf_mean : ∀ j, ∫ ω, f j ω ∂P = ρ := fun j ↦
            ((hΔ_ident j).comp (u := fun x : ℝ ↦ Real.exp (-x)) (by fun_prop)).integral_eq
          simp_rw [Finset.restrict_def, hf_mean, Finset.prod_const, Finset.card_univ,
            Fintype.card_coe, Finset.card_range]
          dsimp only [θ]; rw [mul_pow, ← Real.exp_nat_mul, mul_comm (n : ℝ) c]
  have h_unif_p : ∃ C_p ≥ 0, ∀ n ≥ 1,
      Integrable (fun ω ↦ ((renewalWalk Δ n ω + 1) / (n : ℝ)) ^ (-(r + 1))) P ∧
        ∫ ω, ((renewalWalk Δ n ω + 1) / (n : ℝ)) ^ (-(r + 1)) ∂P ≤ C_p := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_pow_const_mul_const_pow_of_lt_one 2 hθ_nn
      hθ_lt_1).eventually (gt_mem_nhds zero_lt_one))
    let C_tail : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, by simp⟩
      fun n ↦ (n : ℝ) ^ (2 : ℕ) * θ ^ n)
    have hC_tail : ∀ n : ℕ, (n : ℝ) ^ (2 : ℕ) * θ ^ n ≤ C_tail := fun n ↦ by
      by_cases hn : N ≤ n
      · exact (hN n hn).le.trans (le_max_left _ _)
      · exact (Finset.le_sup' (s := Finset.range (N + 1)) (f := fun k ↦ (k : ℝ) ^ (2 : ℕ) * θ ^ k)
          (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    refine ⟨c ^ (-(r + 1)) + C_tail, add_nonneg (Real.rpow_nonneg hc_pos.le _)
      (zero_le_one.trans (le_max_left _ _)), fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hint_n := integrable_add_one_div_rpow_neg (measurable_renewalWalk hΔ_meas n) (hT_nn n)
      hn_pos (by positivity : 0 < r + 1)
    let S : Set Ω := {ω | renewalWalk Δ n ω ≤ c * (n : ℝ)}
    have hS_meas : MeasurableSet S :=
      measurableSet_le (measurable_renewalWalk hΔ_meas n) measurable_const
    have hdom_int : Integrable
        (fun ω ↦ c ^ (-(r + 1)) + S.indicator (fun _ ↦ (n : ℝ) ^ (2 : ℕ)) ω) P :=
      (integrable_const _).add ((integrable_const _).indicator hS_meas)
    refine ⟨hint_n, (integral_mono_ae hint_n hdom_int ((hT_nn n).mono fun ω hT ↦ ?_)).trans ?_⟩
    · dsimp only; rw [Set.indicator_apply]; split_ifs with hω
      · have hle : ((renewalWalk Δ n ω + 1) / (n : ℝ)) ^ (-(r + 1)) ≤ (n : ℝ) ^ (2 : ℕ) :=
          (Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hn_pos)
            (div_le_div_of_nonneg_right (by linarith) hn_pos.le) (by linarith)).trans <| by
              rw [one_div, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le, neg_neg,
                ← Real.rpow_natCast _ 2]
              exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by dsimp only [r]; push_cast; linarith)
        linarith [Real.rpow_nonneg hc_pos.le (-(r + 1))]
      · have hgt : c < (renewalWalk Δ n ω + 1) / (n : ℝ) := (lt_div_iff₀ hn_pos).mpr
          (by linarith [not_le.mp (show ¬ renewalWalk Δ n ω ≤ c * n from hω)])
        linarith [Real.rpow_le_rpow_of_nonpos hc_pos hgt.le (by linarith : -(r + 1) ≤ 0)]
    · rw [integral_add (integrable_const _) ((integrable_const _).indicator hS_meas),
        integral_const, integral_indicator hS_meas, setIntegral_const, probReal_univ,
        smul_eq_mul, smul_eq_mul, one_mul, mul_comm (P.real S)]
      linarith [(mul_le_mul_of_nonneg_left (hchernoff n) (sq_nonneg _)).trans (hC_tail n)]
  obtain ⟨C_p, hCp, hZ_int_p⟩ := h_unif_p
  have hmeas_in : TendstoInMeasure P (fun n ω ↦ renewalWalk Δ n ω / (n : ℝ)) atTop
      (fun _ : Ω ↦ m) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ ((measurable_renewalWalk hΔ_meas n).div_const
      _).aestronglyMeasurable)
      (ProbabilityTheory.strong_law_ae_real Δ hint (fun _ _ hij ↦ hindep.indepFun hij) hΔ_ident)
  have hd_walk : TendstoInDistribution (fun n ω ↦ renewalWalk Δ n ω / (n : ℝ)) atTop
      (fun _ : Ω ↦ m) (fun _ ↦ P) P :=
    tendstoInDistribution_of_tendsto_measure_dist_ge
      ⟨fun _ ↦ aemeasurable_const, aemeasurable_const, tendsto_const_nhds⟩
      (fun n ↦ ((measurable_renewalWalk hΔ_meas n).div_const _).aemeasurable) fun ε hε ↦ by
        simpa only [Real.dist_eq, Real.norm_eq_abs] using
          (tendstoInMeasure_iff_measureReal_norm.mp hmeas_in) ε hε
  have h_int_r := tendsto_integral_rpow_neg_of_tendstoInDistribution hr (lt_add_one r)
    (fun n ↦ ((measurable_renewalWalk hΔ_meas n).add_const 1).div_const _) measurable_const
    (tendstoInDistribution_add_one_div hd_walk (measurable_renewalWalk hΔ_meas)
      tendsto_natCast_atTop_atTop)
    (fun n hn ↦ (hT_nn n).mono fun _ hT ↦ div_pos (by linarith) (Nat.cast_pos.mpr hn))
    (fun n hn ↦ (hZ_int_p n hn).1) (fun n hn ↦ (hZ_int_p n hn).2)
    (ae_of_all _ fun _ ↦ hmean) (integrable_const _)
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h_int_r
  have h_main := tendsto_slowFactor_mul_rpow_neg_general hr hK hCp
    (measurable_renewalWalk hΔ_meas) (fun n _ ↦ hT_nn n) (fun _ hn ↦ Nat.cast_pos.mpr hn)
    tendsto_natCast_atTop_atTop hu_meas hu_lim hu_bd h_int_r hZ_int_p
  rwa [show -r = 2 * d - 1 by dsimp only [r]; ring] at h_main

/-- Finite-mean regime for the renewal-sampled continuous-time autocovariance: when `(Δ_j)` are
i.i.d. a.e.-nonnegative interarrivals with finite positive mean `0 < ∫ ω, Δ 0 ω ∂P < ∞`,
`σ_Y(h) / h^{2d - 1} → C_tilde * (∫ ω, Δ 0 ω ∂P)^{2d - 1}`. -/
theorem tendsto_sampledContAutocov_finite_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ_X : ℝ → ℝ} (hX : IsContCovStationary P X σ_X)
    {d C_tilde : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) (hC : 0 < C_tilde)
    (hasymp : Tendsto (fun h : ℝ ↦ σ_X h / h ^ (2 * d - 1)) atTop (𝓝 C_tilde))
    {Δ : ℕ → Ω → ℝ} (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hΔ_ident : ∀ j, IdentDistrib (Δ j) (Δ 0) P P) (hΔ_nn : ∀ᵐ ω ∂P, 0 ≤ Δ 0 ω)
    (hint : Integrable (Δ 0) P) (hmean : 0 < ∫ ω, Δ 0 ω ∂P) :
    Tendsto (fun h : ℕ ↦ sampledContAutocov P σ_X Δ h / (h : ℝ) ^ (2 * d - 1))
      atTop (𝓝 (C_tilde * (∫ ω, Δ 0 ω ∂P) ^ (2 * d - 1))) := by
  have := hX.isProbabilityMeasure
  obtain ⟨hu_meas, hu_lim, ⟨K, hK, hu_bd⟩, h_eq⟩ := contSlowFactorMeas_spec hX hd0 hd1 hC hasymp
  have hΔ_nn_all : ∀ j, ∀ᵐ ω ∂P, 0 ≤ Δ j ω :=
    fun j ↦ (hΔ_ident j).symm.ae_snd measurableSet_Ici hΔ_nn
  refine (tendsto_integral_slowFactor_finite_mean hindep hΔ_meas hΔ_ident hΔ_nn hint hmean
    hd0 hd1 hu_meas hu_lim hK hu_bd).congr' ((eventually_ge_atTop 1).mono fun h hh ↦ ?_)
  have hall := (ae_ball_iff (Finset.countable_toSet (Finset.range h))).mpr fun j _ ↦ hΔ_nn_all j
  dsimp only; rw [sampledContAutocov_apply, ← integral_div]
  exact integral_congr_ae (hall.mono fun ω hω ↦ (h_eq (renewalWalk Δ h ω)
    (by rw [renewalWalk_apply]; exact Finset.sum_nonneg fun j hj ↦ hω j hj)
    (h : ℝ) (Nat.cast_pos.mpr hh)).symm)

/-- Finite-mean regime for the renewal-sampled discrete-time autocovariance: when `(τ_i)` are
i.i.d. positive-integer interarrivals (`τ_i ≥ 1`) with `Integrable (fun ω ↦ (τ 0 ω : ℝ)) P`,
`σ_Y(h) / h^{2d - 1} → C_tilde * (∫ ω, (τ 0 ω : ℝ) ∂P)^{2d - 1}`. -/
theorem tendsto_sampledDiscAutocov_finite_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P)
    {d C_tilde : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) (hC : 0 < C_tilde)
    (hasymp : Tendsto (fun h : ℕ ↦ autocovariance X P (h : ℤ) / (h : ℝ) ^ (2 * d - 1))
      atTop (𝓝 C_tilde))
    {τ : ℕ → Ω → ℕ} (hindep : iIndepFun τ P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P) (hτ_pos : ∀ i ω, 1 ≤ τ i ω)
    (hint : Integrable (fun ω ↦ (τ 0 ω : ℝ)) P) :
    Tendsto (fun h : ℕ ↦ sampledDiscAutocov P (autocovariance X P) τ h / (h : ℝ) ^ (2 * d - 1))
      atTop (𝓝 (C_tilde * (∫ ω, (τ 0 ω : ℝ) ∂P) ^ (2 * d - 1))) := by
  obtain ⟨hu_meas, hu_lim, ⟨K, hK, hu_bd⟩, h_eq⟩ := discSlowFactorMeas_spec hX hd0 hd1 hC hasymp
  obtain ⟨hΔ_indep, hΔ_meas, hΔ_law, hT_eq⟩ := discInterarrival_real_spec hindep hτ_meas hτ_ident
  have hmean : 0 < ∫ ω, (τ 0 ω : ℝ) ∂P := zero_lt_one.trans_le
    (by simpa using integral_mono (integrable_const (1 : ℝ)) hint fun ω ↦
      by exact_mod_cast hτ_pos 0 ω)
  refine (tendsto_integral_slowFactor_finite_mean hΔ_indep hΔ_meas
    (fun i ↦ (hΔ_law i).identDistrib (hΔ_law 0)) (ae_of_all _ fun ω ↦ Nat.cast_nonneg (τ 0 ω))
    hint hmean hd0 hd1 hu_meas hu_lim hK hu_bd).congr' ((eventually_ge_atTop 1).mono fun h hh ↦ ?_)
  dsimp only; rw [sampledDiscAutocov_apply, ← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    dsimp only; rw [hT_eq h ω, h_eq (linearRenewalTime τ h ω) (h : ℝ) (Nat.cast_pos.mpr hh)])

end FiniteMeanRegime

section Counterexample

private lemma iIndepFun_comp_measurePreserving {Ω Ω' ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {f : ι → Ω' → ℝ} {proj : Ω → Ω'}
    (hf : iIndepFun f P') (hf_meas : ∀ i, Measurable (f i)) (hproj : MeasurePreserving proj P P') :
    iIndepFun (fun i ω ↦ f i (proj ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s E hE
  have hms := Finset.measurableSet_biInter s fun i hi ↦ (hE i hi).preimage (hf_meas i)
  rw [show (⋂ i ∈ s, (fun ω ↦ f i (proj ω)) ⁻¹' E i) = proj ⁻¹' (⋂ i ∈ s, f i ⁻¹' E i) by
      ext ω; simp, ← Measure.map_apply hproj.measurable hms, hproj.map_eq,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hf) s hE]
  exact Finset.prod_congr rfl fun i hi ↦ by
    rw [show (fun ω ↦ f i (proj ω)) ⁻¹' E i = proj ⁻¹' (f i ⁻¹' E i) from rfl,
      ← Measure.map_apply hproj.measurable ((hE i hi).preimage (hf_meas i)), hproj.map_eq]

/-- Concrete discrete-time counterexample at `α = 1 / 2`, `d = 1 / 4` demonstrating the missing
`Γ(1 - α)^{(2d - 1) / α}` factor in the unscaled asymptotic formula under the quantile convention
`1 / (1 - F(b_n)) = n`: for the causal long-memory linear process `X_t = ∑_{i ≥ 0} i^{-3/4} ε_{t-i}`
with i.i.d. Rademacher innovations and independent discrete Pareto-`1/2` interarrivals
`P(τ_0 > k) = k^{-1/2}` (`k ≥ 1`), every standing and local hypothesis holds, yet
`σ_Y(h) / b_h^{2d - 1}` converges to `C_tilde * (2 / π)` rather than the unscaled value
`C_tilde * (2 / √π)`. -/
theorem propSigmaY_pareto_half_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℤ → Ω → ℝ) (C_tilde : ℝ) (τ : ℕ → Ω → ℕ) (ℓ : ℝ → ℝ),
      let α : ℝ := 1 / 2; let d : ℝ := 1 / 4; let μ : Measure ℝ := P.map (fun ω ↦ (τ 0 ω : ℝ))
      let σ_X : ℤ → ℝ := autocovariance X P
      IsWeaklyStationary X P ∧ 0 < C_tilde ∧
      Tendsto (fun h : ℕ ↦ σ_X (h : ℤ) / (h : ℝ) ^ (2 * d - 1)) atTop (𝓝 C_tilde) ∧
      IndepFun (fun ω (t : ℤ) ↦ X t ω) (fun ω (i : ℕ) ↦ τ i ω) P ∧
      iIndepFun τ P ∧ (∀ i, Measurable (τ i)) ∧
      (∀ i, IdentDistrib (τ i) (τ 0) P P) ∧ (∀ i ω, 1 ≤ τ i ω) ∧
      (∀ k : ℕ, 1 ≤ k → P.real {ω | (k : ℝ) < (τ 0 ω : ℝ)} = (k : ℝ) ^ (-α)) ∧
      HasHeavyTail μ α ℓ ∧ ¬ Integrable id μ ∧
      (∀ k h : ℕ, cov[sampledDiscProcess X τ (k + h), sampledDiscProcess X τ k; P] =
        sampledDiscAutocov P σ_X τ h) ∧
      Tendsto (fun h : ℕ ↦ sampledDiscAutocov P σ_X τ h / (renewalQuantile μ h) ^ (2 * d - 1))
        atTop (𝓝 (C_tilde * (2 / Real.pi))) ∧
      C_tilde * (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d))) =
        C_tilde * (2 / Real.sqrt Real.pi) ∧
      C_tilde * (2 / Real.pi) ≠ C_tilde * (2 / Real.sqrt Real.pi) ∧
      ¬ Tendsto (fun h : ℕ ↦ sampledDiscAutocov P σ_X τ h / (renewalQuantile μ h) ^ (2 * d - 1))
          atTop (𝓝 (C_tilde * (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d))))) := by
  let ν : Measure ℝ := paretoMeasure 1 (1 / 2 : ℝ)
  have _ : IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure one_pos (by norm_num)
  let P₁ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let P₂ : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ ↦ TauCeti.Probability.rademacherMeasure)
  let Ω := (ℕ → ℝ) × (ℤ → ℝ); let P : Measure Ω := P₁.prod P₂
  have hP : IsProbabilityMeasure P := inferInstance
  let a : ℕ → ℝ := fun i ↦ (i : ℝ) ^ (-(3 : ℝ) / 4)
  have ha : IsLongMemoryFilter a (1 / 4) 1 := ⟨by norm_num, by norm_num, zero_lt_one,
    tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun i hi ↦ by
      dsimp only [a]; rw [one_mul, show (1 / 4 : ℝ) - 1 = -(3 : ℝ) / 4 by norm_num,
        div_self (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hi) _).ne'])⟩
  let ε : ℤ → Ω → ℝ := fun j ω ↦ ω.2 j
  have hε_meas : ∀ j : ℤ, Measurable (ε j) := fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hε_law : ∀ j : ℤ, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P := fun j ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℤ ↦ TauCeti.Probability.rademacherMeasure) j).comp
      measurePreserving_snd).hasLaw
  have hε_indep : iIndepFun ε P := iIndepFun_comp_measurePreserving
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℤ ↦ TauCeti.Probability.rademacherMeasure)) measurable_pi_apply measurePreserving_snd
  have hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P :=
    fun j ↦ (hε_law j).identDistrib (hε_law 0)
  have hε_mem : MemLp (ε 0) 2 P :=
    (memLp_two_iff_integrable_sq (hε_meas 0).aestronglyMeasurable).mpr
      ((hε_law 0).integrable_comp (f := fun x : ℝ ↦ x ^ 2)
        (TauCeti.Probability.integrable_pow_rademacherMeasure 2))
  have hε_mean : ∫ ω, ε 0 ω ∂P = 0 :=
    (hε_law 0).integral_eq.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hε_var : Var[ε 0; P] = 1 := by
    rw [variance_eq_integral (hε_meas 0).aemeasurable, hε_mean]
    change ∫ ω, ((fun x : ℝ ↦ (x - 0) ^ 2) ∘ ε 0) ω ∂P = 1
    rw [(hε_law 0).integral_comp (f := fun x : ℝ ↦ (x - 0) ^ 2) (by fun_prop)]
    simp [TauCeti.Probability.integral_pow_rademacherMeasure 2]
  let X : ℤ → Ω → ℝ := linearProcess a ε
  let C_tilde : ℝ := surgailisCoeff 1 (1 / 4) 1
  have hC_pos : 0 < C_tilde :=
    surgailisCoeff_pos zero_lt_one (by norm_num) (by norm_num) zero_lt_one
  have hX_stat : IsWeaklyStationary X P := by
    have h0 := integral_linearProcess_eq_zero ha.summable_sq hε_indep hε_ident hε_mem hε_mean
    refine ⟨memLp_two_linearProcess ha.summable_sq hε_indep hε_ident hε_mem hε_mean,
      fun t ↦ by rw [h0 t, h0 0], fun t s ↦ ?_⟩
    rw [covariance_linearProcess_eq ha.summable_sq hε_indep hε_ident hε_mem hε_mean t s,
      covariance_linearProcess_eq ha.summable_sq hε_indep hε_ident hε_mem hε_mean (t - s) 0,
      zero_sub, neg_sub]
  have hσ_X : autocovariance X P = linearAutocov a 1 := funext fun h ↦ by
    rw [autocovariance_apply,
      covariance_linearProcess_eq ha.summable_sq hε_indep hε_ident hε_mem hε_mean h 0,
      hε_var, zero_sub, linearAutocov_neg]
  let φ : ℝ → ℕ := fun x ↦ max 1 ⌈x⌉₊
  have hφ_meas : Measurable φ := Monotone.measurable fun _ _ h ↦ max_le_max_left 1 (Nat.ceil_mono h)
  let τ : ℕ → Ω → ℕ := fun i ω ↦ φ (ω.1 i)
  have hτ_pos : ∀ i ω, 1 ≤ τ i ω := fun _ _ ↦ le_max_left 1 _
  have hτ_meas : ∀ i, Measurable (τ i) :=
    fun i ↦ hφ_meas.comp ((measurable_pi_apply i).comp measurable_fst)
  have hτ_indep : iIndepFun τ P := (iIndepFun_comp_measurePreserving
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν))
    measurable_pi_apply measurePreserving_fst).comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hω1_law : ∀ i : ℕ, HasLaw (fun ω : Ω ↦ ω.1 i) ν P := fun i ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).comp measurePreserving_fst).hasLaw
  have hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P :=
    fun i ↦ ((hω1_law i).identDistrib (hω1_law 0)).comp hφ_meas
  have hXτ_indep : IndepFun (fun ω (t : ℤ) ↦ X t ω) (fun ω (i : ℕ) ↦ τ i ω) P :=
    (show IndepFun (Prod.snd : Ω → ℤ → ℝ) (Prod.fst : Ω → ℕ → ℝ) P by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B hA hB
      rw [show Prod.snd ⁻¹' A ∩ Prod.fst ⁻¹' B = B ×ˢ A by ext ⟨u, v⟩; simp [and_comm],
        show P (B ×ˢ A) = P₁ B * P₂ A from Measure.prod_prod B A, mul_comm,
        ← Measure.map_apply measurable_snd hA, ← Measure.map_apply measurable_fst hB]
      simp [P, Measure.map_fst_prod, Measure.map_snd_prod]).comp
      (measurable_pi_iff.mpr fun t ↦ measurable_linearProcess_of_measurable a measurable_pi_apply t)
      (measurable_pi_iff.mpr fun i ↦ hφ_meas.comp (measurable_pi_apply i))
  have htail : ∀ k : ℕ, 1 ≤ k →
      P.real {ω | (k : ℝ) < (τ 0 ω : ℝ)} = (k : ℝ) ^ (-(1 / 2 : ℝ)) := fun k hk ↦ by
    have hset : {ω : Ω | (k : ℝ) < (τ 0 ω : ℝ)} = (fun ω : Ω ↦ ω.1 0) ⁻¹' Set.Ioi (k : ℝ) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, τ, φ, Nat.cast_lt,
        lt_max_iff]
      exact ⟨fun h ↦ h.elim (fun _ ↦ by omega) Nat.lt_ceil.mp, fun h ↦ Or.inr (Nat.lt_ceil.mpr h)⟩
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hf0 : Measurable (fun ω : Ω ↦ ω.1 0) := (measurable_pi_apply 0).comp measurable_fst
    rw [hset, ← map_measureReal_apply hf0 measurableSet_Ioi, (hω1_law 0).map_eq, ← Set.compl_Iic,
      measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      TauCeti.Probability.cdf_paretoMeasure_eq one_pos (by norm_num) (k : ℝ),
      ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hk1), sub_sub_cancel, one_div,
      Real.inv_rpow (zero_le_one.trans hk1), ← Real.rpow_neg (zero_le_one.trans hk1)]
  let μ : Measure ℝ := P.map (fun ω ↦ (τ 0 ω : ℝ)); let ℓ : ℝ → ℝ := tailFactor μ (1 / 2)
  have hht : HasHeavyTail μ (1 / 2) ℓ := (HasHeavyTail.of_discrete_Ioi_unconditional
    ((Measurable.of_discrete : Measurable fun n : ℕ ↦ (n : ℝ)).comp (hτ_meas 0))
    (ae_of_all _ fun ω ↦ ⟨τ 0 ω, hτ_pos 0 ω, rfl⟩) (by norm_num) (by norm_num)
    (isSlowlyVarying_const one_pos) fun k hk ↦ by
      dsimp only [Function.comp_apply]; rw [htail k hk, mul_one]).1
  have hasymp_X : Tendsto (fun h : ℕ ↦ autocovariance X P (h : ℤ) / (h : ℝ) ^ (2 * (1 / 4 : ℝ) - 1))
      atTop (𝓝 C_tilde) := by
    simpa only [hσ_X] using tendsto_linearAutocov_div_rpow ha 1
  have hlim_raw := tendsto_sampledDiscAutocov_of_lt_one hX_stat (d := 1 / 4) (C_tilde := C_tilde)
    (by norm_num) (by norm_num) hC_pos hasymp_X hτ_indep hτ_meas hτ_ident hht (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hunscaled_eq : C_tilde * (Real.Gamma ((1 - 2 * (1 / 4 : ℝ)) / (1 / 2 : ℝ)) /
      ((1 / 2 : ℝ) * Real.Gamma (1 - 2 * (1 / 4 : ℝ)))) = C_tilde * (2 / Real.sqrt Real.pi) := by
    rw [show (1 - 2 * (1 / 4 : ℝ)) / (1 / 2 : ℝ) = 1 by norm_num,
      show (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num, Real.Gamma_one, Real.Gamma_one_half_eq]
    field_simp [hsqrt_pos.ne']
  have htrue_eq : C_tilde * Real.Gamma (1 - (1 / 2 : ℝ)) ^ ((2 * (1 / 4 : ℝ) - 1) / (1 / 2 : ℝ)) *
      (Real.Gamma ((1 - 2 * (1 / 4 : ℝ)) / (1 / 2 : ℝ)) /
        ((1 / 2 : ℝ) * Real.Gamma (1 - 2 * (1 / 4 : ℝ)))) = C_tilde * (2 / Real.pi) := by
    rw [mul_assoc, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
      show (2 * (1 / 4 : ℝ) - 1) / (1 / 2 : ℝ) = -1 by norm_num,
      show (1 - 2 * (1 / 4 : ℝ)) / (1 / 2 : ℝ) = 1 by norm_num,
      show (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num,
      Real.Gamma_one, Real.Gamma_one_half_eq, Real.rpow_neg_one]
    field_simp [hsqrt_pos.ne', Real.pi_pos.ne']; nlinarith [Real.mul_self_sqrt Real.pi_pos.le]
  rw [htrue_eq] at hlim_raw
  have hne : C_tilde * (2 / Real.pi) ≠ C_tilde * (2 / Real.sqrt Real.pi) := fun heq ↦ by
    have h1 := mul_left_cancel₀ hC_pos.ne' heq
    have h2 : Real.pi = Real.sqrt Real.pi := by
      field_simp [Real.pi_pos.ne', hsqrt_pos.ne'] at h1; linarith
    nlinarith [Real.pi_pos, Real.two_le_pi,
      (congrArg (· ^ 2) h2).trans (Real.sq_sqrt Real.pi_pos.le)]
  exact ⟨Ω, inferInstance, P, hP, X, C_tilde, τ, ℓ, hX_stat, hC_pos, hasymp_X, hXτ_indep,
    hτ_indep, hτ_meas, hτ_ident, hτ_pos, htail, hht, hht.not_integrable_of_lt_one (by norm_num),
    (sampledDiscProcess_moments hX_stat hXτ_indep hτ_indep hτ_meas hτ_ident).2.2, hlim_raw,
    hunscaled_eq, hne, fun hbad ↦ hne (tendsto_nhds_unique hlim_raw (hunscaled_eq ▸ hbad))⟩

end Counterexample

end Papers.arxiv_2409_09498

end
