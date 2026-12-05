module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koulik Khamaru, Cun-Hui Zhang, "Inference
   with the Upper Confidence Bound Algorithm", arXiv:2408.04595 (v1),
   https://arxiv.org/abs/2408.04595. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04595.Stability

/-!
# Arm-Pull Stability with Growing Number of Arms (Section 4, Theorem 4.1)

This module formalizes Section 4 of Khamaru and Zhang (arXiv:2408.04595v1), extending arm-pull
stability of the UCB algorithm to the regime where the number of arms `K = K(T)` grows with the
horizon `T` at sub-polynomial rate `log K(T) / log T → 0` and the fraction of `B₀`-near-optimal
arms satisfies `|S(B₀)| / K(T) ≥ α > 0` for all sufficiently large `T`.

## Main declarations

* `Papers.«arxiv-2408.04595».tendsto_natCast_div_self_of_tendsto_log_div_log`,
  `Papers.«arxiv-2408.04595».tendsto_self_div_natCast_of_tendsto_log_div_log`: sub-polynomial
  growth `log K(T) / log T → 0` implies `K(T) / T → 0` and `T / K(T) → ∞`.
* `Papers.«arxiv-2408.04595».nearOptimalArms_density_ge_inv_K`: fixed-`K` specialization showing
  `1 / K ≤ |(nearOptimalArms K Δ T B₀)| / K` for every `B₀ ≥ 0` (Section 4).
* `Papers.«arxiv-2408.04595».growing_arms_bandit_stability`: **Theorem 4.1**,
  establishing `IsArmStable` for any sequence of arms `a(T) : Fin (K T)` as `T → ∞`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2408_04595

public section

section SubpolynomialGrowth

/-- If `K(T) > 0` and `log K(T) / log T → 0` as `T → ∞`, then `K(T) / T → 0`. -/
theorem tendsto_natCast_div_self_of_tendsto_log_div_log {K : ℕ → ℕ} (hK : ∀ T, 0 < K T)
    (hK_growth : Tendsto (fun T : ℕ ↦ Real.log (K T) / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ (K T : ℝ) / (T : ℝ)) atTop (𝓝 0) := by
  have hlogT : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp_lim : Tendsto (fun T : ℕ ↦ Real.exp (-(1 / 2 : ℝ) * Real.log T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hlogT)).congr
        fun T ↦ by dsimp only [Function.comp_apply]; ring)
  refine squeeze_zero' ?_ ?_ hexp_lim
  · exact Eventually.of_forall fun T ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 2,
      hK_growth.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with T hT hlog_le
    have hK_pos : (0 : ℝ) < (K T : ℝ) := Nat.cast_pos.mpr (hK T)
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    have hlogK_le : Real.log (K T) ≤ (1 / 2 : ℝ) * Real.log T :=
      (div_le_iff₀ hlog_pos).mp hlog_le
    have hlog_div : Real.log ((K T : ℝ) / (T : ℝ)) ≤ -(1 / 2 : ℝ) * Real.log T := by
      rw [Real.log_div hK_pos.ne' hT_pos.ne']
      linarith
    calc (K T : ℝ) / (T : ℝ)
        = Real.exp (Real.log ((K T : ℝ) / (T : ℝ))) := (Real.exp_log (div_pos hK_pos hT_pos)).symm
      _ ≤ Real.exp (-(1 / 2 : ℝ) * Real.log T) := Real.exp_le_exp.mpr hlog_div

/-- If `K(T) > 0` and `log K(T) / log T → 0` as `T → ∞`, then `T / K(T) → ∞`. -/
theorem tendsto_self_div_natCast_of_tendsto_log_div_log {K : ℕ → ℕ} (hK : ∀ T, 0 < K T)
    (hK_growth : Tendsto (fun T : ℕ ↦ Real.log (K T) / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) / (K T : ℝ)) atTop atTop := by
  have hKT_nhdsGT : Tendsto (fun T : ℕ ↦ (K T : ℝ) / (T : ℝ)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_natCast_div_self_of_tendsto_log_div_log hK hK_growth, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with T hT
    exact div_pos (Nat.cast_pos.mpr (hK T)) (Nat.cast_pos.mpr (by omega))
  exact (tendsto_inv_nhdsGT_zero.comp hKT_nhdsGT).congr fun T ↦ by
    simp [Function.comp_apply, inv_div]

/-- For fixed `K > 0` and any `B₀ ≥ 0`, arm `0` belongs to `nearOptimalArms K Δ T B₀`, so the
near-optimal fraction is at least `1 / K > 0` (Section 4). -/
theorem nearOptimalArms_density_ge_inv_K {K T : ℕ} (hK : 0 < K) {Δ : Fin K → ℝ}
    (hΔ₀ : Δ ⟨0, hK⟩ = 0) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    1 / (K : ℝ) ≤ ((nearOptimalArms K Δ T B₀).card : ℝ) / (K : ℝ) := by
  have hmem : (⟨0, hK⟩ : Fin K) ∈ nearOptimalArms K Δ T B₀ := by
    rw [nearOptimalArms_def]
    simp [hΔ₀, hB₀]
  have hcard : (1 : ℝ) ≤ ((nearOptimalArms K Δ T B₀).card : ℝ) :=
    Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨⟨0, hK⟩, hmem⟩)
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)

end SubpolynomialGrowth

section GrowingArmsTheorem

/-- **Theorem 4.1**: when the number of arms `K = K(T)` grows
with `T` at sub-polynomial rate `log K(T) / log T → 0`, the suboptimality gaps satisfy
`0 ≤ Δ_{b, T} / √(2 log T) → 0` uniformly across `b : Fin (K T)`, the reward distributions are
`lam T b`-sub-Gaussian with `0 ≤ lam T b ≤ B`, and the fraction of `B₀`-near-optimal arms satisfies
`|S(B₀)| / K(T) ≥ α > 0` for all `T ≥ T₀`, every sequence of arms `a(T) : Fin (K T)` satisfies
the asymptotic stability condition `IsArmStable`. -/
theorem growing_arms_bandit_stability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ → ℕ} (hK : ∀ T, 0 < K T)
    (hK_growth : Tendsto (fun T : ℕ ↦ Real.log (K T) / Real.log T) atTop (𝓝 0))
    {A : (T : ℕ) → ℕ → Ω → Fin (K T)} {X : (T : ℕ) → ℕ → Ω → ℝ}
    {Y : (T : ℕ) → Fin (K T) → ℕ → Ω → ℝ}
    {μ σSq lam : (T : ℕ) → Fin (K T) → ℝ} {B B₀ α : ℝ} {T₀ : ℕ}
    (henv : ∀ T, IsSubgaussianBanditEnv P (μ T) (σSq T) (lam T) (Y T))
    (hreal : ∀ T, K T ≤ T → ∀ ω, IsRewardTableRealization (A T) (X T) (Y T) T ω)
    (hucb : ∀ T, K T ≤ T → ∀ ω, IsUCBAllocation (A T) (X T) T ω)
    (hopt : ∀ T (b : Fin (K T)), μ T b ≤ μ T ⟨0, hK T⟩)
    (hlam_nn : ∀ T (b : Fin (K T)), 0 ≤ lam T b)
    (hlam_le : ∀ T (b : Fin (K T)), lam T b ≤ B)
    (hgap_unif : ∀ ε > 0, ∀ᶠ T : ℕ in atTop, ∀ b : Fin (K T),
      (μ T ⟨0, hK T⟩ - μ T b) / Real.sqrt (2 * Real.log T) < ε)
    (hB₀ : 0 ≤ B₀) (hα : 0 < α)
    (hdense : ∀ T ≥ T₀,
      α ≤ ((nearOptimalArms (K T) (fun b ↦ μ T ⟨0, hK T⟩ - μ T b) T B₀).card : ℝ) /
        (K T : ℝ))
    (a : (T : ℕ) → Fin (K T)) :
    IsArmStable P A a
      (fun T ↦ armTargetPulls (K T) (fun b ↦ μ T ⟨0, hK T⟩ - μ T b) T (a T)) := by
  obtain ⟨Δ, hΔ_def⟩ :
      ∃ Δ : (T : ℕ) → Fin (K T) → ℝ, ∀ T b, Δ T b = μ T ⟨0, hK T⟩ - μ T b :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hΔ_T : ∀ T, (fun b ↦ μ T ⟨0, hK T⟩ - μ T b) = Δ T :=
    fun T ↦ funext fun b ↦ (hΔ_def T b).symm
  have hΔ₀ : ∀ T, Δ T ⟨0, hK T⟩ = 0 := fun T ↦ by rw [hΔ_def, sub_self]
  have hΔ_nn : ∀ T (b : Fin (K T)), 0 ≤ Δ T b := fun T b ↦ by
    rw [hΔ_def]; exact sub_nonneg.mpr (hopt T b)
  have hB_nn : 0 ≤ B := (hlam_nn 0 ⟨0, hK 0⟩).trans (hlam_le 0 ⟨0, hK 0⟩)
  have hTK_lim : Tendsto (fun T : ℕ ↦ (T : ℝ) / (K T : ℝ)) atTop atTop :=
    tendsto_self_div_natCast_of_tendsto_log_div_log hK hK_growth
  have hTK2_lim : Tendsto (fun T : ℕ ↦ (T : ℝ) / (2 * (K T : ℝ))) atTop atTop := by
    simpa [div_div, mul_comm] using Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hTK_lim
  have h2KT_lim : Tendsto (fun T : ℕ ↦ 2 * (K T : ℝ) / (T : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using
      (tendsto_natCast_div_self_of_tendsto_log_div_log hK hK_growth).const_mul (2 : ℝ)
  have hρ_lim :
      Tendsto (fun T : ℕ ↦ B * lilScale (K T) T / Real.sqrt (2 * Real.log T)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (tendsto_lilScale_div_sqrt_two_log hK_growth).const_mul B
  have hgap_a :
      Tendsto (fun T : ℕ ↦ Δ T (a T) / Real.sqrt (2 * Real.log T)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_ge_atTop 2, hgap_unif ε hε] with T hT hgapT
    have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    have hnn : 0 ≤ Δ T (a T) / Real.sqrt (2 * Real.log T) :=
      div_nonneg (hΔ_nn T (a T)) (Real.sqrt_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, hΔ_def]
    exact hgapT (a T)
  refine ⟨?_, by
    simp_rw [hΔ_T]
    exact tendsto_armTargetPulls_atTop hK hΔ₀ hTK_lim hgap_a⟩
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = min ((ε / 2) / 32) (1 / 2) := ⟨_, rfl⟩
  have hη_pos : 0 < η := by rw [hη_def]; exact lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ 1 / 2 := by rw [hη_def]; exact min_le_right _ _
  obtain ⟨thresh, hthresh_def⟩ :
      ∃ thresh : ℝ, thresh = α * (η / (6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2)) :=
    ⟨_, rfl⟩
  have hthresh_pos : 0 < thresh := by rw [hthresh_def]; positivity
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = max 3 (1 / (thresh / 4) + 1 / (η / 4) + 1) := ⟨_, rfl⟩
  have hM_ge3 : 3 ≤ M := by rw [hM_def]; exact le_max_left _ _
  have hM1_pos : 0 < M - 1 := by linarith
  have hinvM1_thresh : 1 / (M - 1) ≤ thresh / 4 := by
    rw [one_div_le hM1_pos (by positivity)]
    have : 1 / (thresh / 4) + 1 / (η / 4) + 1 ≤ M := by rw [hM_def]; exact le_max_right _ _
    have : 0 < 1 / (η / 4) := by positivity
    linarith
  have hinvM1_η : 1 / (M - 1) ≤ η / 4 := by
    rw [one_div_le hM1_pos (by positivity)]
    have : 1 / (thresh / 4) + 1 / (η / 4) + 1 ≤ M := by rw [hM_def]; exact le_max_right _ _
    have : 0 < 1 / (thresh / 4) := by positivity
    linarith
  have hev_KT4 : ∀ᶠ T : ℕ in atTop, 4 * K T ≤ T := by
    filter_upwards [hTK_lim.eventually (eventually_ge_atTop (4 : ℝ))] with T hTK4
    have hK_pos : (0 : ℝ) < (K T : ℝ) := Nat.cast_pos.mpr (hK T)
    have h4 : (4 : ℝ) * (K T : ℝ) ≤ (T : ℝ) := by
      have := (le_div_iff₀ hK_pos).mp hTK4
      linarith
    exact_mod_cast h4
  have hinv_sqrt_lim :
      Tendsto (fun T : ℕ ↦ 1 / Real.sqrt ((T : ℝ) / (2 * (K T : ℝ)))) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hTK2_lim).congr
        fun T ↦ (Real.sqrt_eq_rpow _).symm)).congr fun T ↦ (one_div _).symm
  have hev_inv_sqrt : ∀ᶠ T : ℕ in atTop,
      1 / Real.sqrt ((T : ℝ) / (2 * (K T : ℝ))) ≤ 1 / (12 * Real.sqrt M) :=
    hinv_sqrt_lim.eventually (eventually_le_nhds (by positivity))
  have hev_gap_all : ∀ᶠ T : ℕ in atTop, ∀ b : Fin (K T),
      (μ T ⟨0, hK T⟩ - μ T b) / Real.sqrt (2 * Real.log T) < 1 / (12 * Real.sqrt M) :=
    hgap_unif (1 / (12 * Real.sqrt M)) (by positivity)
  have hev_ρ : ∀ᶠ T : ℕ in atTop,
      B * lilScale (K T) T / Real.sqrt (2 * Real.log T) ≤
        min (1 / 12) (min (thresh / 32) (η / 32)) :=
    hρ_lim.eventually (eventually_le_nhds (by positivity))
  have hev_2KT : ∀ᶠ T : ℕ in atTop,
      2 * (K T : ℝ) / (T : ℝ) ≤ min (thresh / 4) (η / 4) :=
    h2KT_lim.eventually (eventually_le_nhds (by positivity))
  have hev_prob : ∀ᶠ T : ℕ in atTop, 6 / Real.log T < δ := by
    have hlim : Tendsto (fun T : ℕ ↦ 6 / Real.log T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact hlim.eventually (eventually_lt_nhds hδ)
  filter_upwards [eventually_ge_atTop (max T₀ 2), hev_KT4, hev_inv_sqrt, hev_gap_all,
    hev_ρ, hev_2KT, hev_prob] with
    T hT_ge hKT4 hinv_small hgap_small hρ_small h2KT_small hprob_lt
  have hT_ge_T0 : T₀ ≤ T := le_trans (le_max_left _ _) hT_ge
  have hT2 : 2 ≤ T := le_trans (le_max_right _ _) hT_ge
  have hKT : K T ≤ T := by have := hK T; omega
  have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hsqrt2log_pos : 0 < Real.sqrt (2 * Real.log T) := Real.sqrt_pos.mpr (by positivity)
  have hg_nn : 0 ≤ lilScale (K T) T := Real.sqrt_nonneg _
  have hsmall_all : ∀ b : Fin (K T),
      1 / Real.sqrt ((T : ℝ) / (2 * (K T : ℝ))) +
        (μ T ⟨0, hK T⟩ - μ T b) / Real.sqrt (2 * Real.log T) ≤ 1 / (6 * Real.sqrt M) := by
    intro b
    have h1 := (hgap_small b).le
    have hhalf : 1 / (12 * Real.sqrt M) + 1 / (12 * Real.sqrt M) = 1 / (6 * Real.sqrt M) := by
      ring
    linarith
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = B * lilScale (K T) T / Real.sqrt (2 * Real.log T) := ⟨_, rfl⟩
  have hρ_nn : 0 ≤ ρ := by rw [hρ_def]; positivity
  have hρ_12 : ρ ≤ 1 / 12 := (hρ_def ▸ hρ_small).trans (min_le_left _ _)
  have hρ_th : ρ ≤ thresh / 32 :=
    (hρ_def ▸ hρ_small).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_η : ρ ≤ η / 32 :=
    (hρ_def ▸ hρ_small).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h2KT_th : 2 * (K T : ℝ) / (T : ℝ) ≤ thresh / 4 := h2KT_small.trans (min_le_left _ _)
  have h2KT_η : 2 * (K T : ℝ) / (T : ℝ) ≤ η / 4 := h2KT_small.trans (min_le_right _ _)
  have hB_twelve : B * lilScale (K T) T ≤ (1 / 12) * Real.sqrt (2 * Real.log T) :=
    (div_le_iff₀ hsqrt2log_pos).mp (hρ_def ▸ hρ_12)
  have h2KT_nn : 0 ≤ 2 * (K T : ℝ) / (T : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg (K T))) (Nat.cast_nonneg T)
  have hρ_q : ρ ≤ 1 / 4 := hρ_12.trans (by norm_num)
  have hpert :=
    small_perturbation_bounds hB₀ hα hη_pos hη_le hM1_pos hρ_nn
      hρ_q h2KT_nn hthresh_def hinvM1_thresh hinvM1_η hρ_th hρ_η h2KT_th h2KT_η
  have hsub :
      {ω | ε ≤ ‖(pullCount (A T) (a T) T ω : ℝ) /
        armTargetPulls (K T) (fun b ↦ μ T ⟨0, hK T⟩ - μ T b) T (a T) - 1‖} ⊆
        (goodEvent (Y T) (μ T) (lam T) T)ᶜ := by
    intro ω hω hgood
    have hbound :=
      armPull_ratio_sub_one_le_on_goodEvent (hK T) hKT4 (hucb T hKT ω) (hreal T hKT ω) hgood
        (hlam_nn T) (hlam_le T) (fun b ↦ sub_nonneg.mpr (hopt T b)) hB₀ hα
        (hdense T hT_ge_T0) (by positivity : 0 < ε / 2) hM_ge3 hρ_def hη_def hB_twelve
        hsmall_all hpert.1 hpert.2 (a T)
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
    linarith only [hω, hbound, hε]
  have hmeas_le :
      P.real
          {ω | ε ≤ ‖(pullCount (A T) (a T) T ω : ℝ) /
            armTargetPulls (K T) (fun b ↦ μ T ⟨0, hK T⟩ - μ T b) T (a T) - 1‖} ≤
        P.real (goodEvent (Y T) (μ T) (lam T) T)ᶜ :=
    measureReal_mono hsub
  have hgood_compl := measureReal_compl_goodEvent_le (hK T) hT2 (hlam_nn T) (henv T)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith only [hmeas_le, hgood_compl, hprob_lt]

end GrowingArmsTheorem

end

end Papers.arxiv_2408_04595

end
