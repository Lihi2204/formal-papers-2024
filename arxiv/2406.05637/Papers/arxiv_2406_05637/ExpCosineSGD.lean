module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Jiang, Xiao Li, Andre Milzarek, Junwen
   Qiu, "A Generalized Version of Chung's Lemma and its Applications", arXiv:2406.05637,
   https://arxiv.org/abs/2406.05637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05637.ConstStep
public import Papers.arxiv_2406_05637.DescentBase
public import Papers.arxiv_2406_05637.ExpCosine
public import Papers.arxiv_2406_05637.PLRelaxation

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# SGD Convergence under Exponential and Cosine Step Sizes

This module formalizes the non-asymptotic and asymptotic convergence theorems for Stochastic
Gradient Descent (`SGD`) with exponential and cosine step-size schedules under the
domain-restricted $(\theta, \mu)$-PL condition (`SatisfiesThetaPLOn D`) in Lean 4 under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05637.sgd_exp_rate`, `Papers.arxiv_2406_05637.sgd_exp_asymptotic`:
  non-asymptotic convergence rate and $\mathcal{O}((\log(K/\beta)/K)^{\omega_s})$ scaling for SGD
  with exponential step sizes.
* `Papers.arxiv_2406_05637.sgd_cos_rate`, `Papers.arxiv_2406_05637.sgd_cos_asymptotic`,
  `Papers.arxiv_2406_05637.sgd_cos_tuned_asymptotic`:
  non-asymptotic convergence rate, untuned $\mathcal{O}(K^{-2p\omega_s/(2p+\varrho_s)})$ bound, and
  horizon-tuned $\mathcal{O}(((\log K)^{\varrho_s/(2p+\varrho_s)}/K)^{\omega_s})$ rate for SGD
  with cosine step sizes.

## Source correspondence

From `main.tex`:

* `\label{thm:sgd_exp}`: `sgd_exp_rate`, `sgd_exp_asymptotic`.
* `\label{thm:sgd_cos}`:
  `sgd_cos_rate`, `sgd_cos_asymptotic`, `sgd_cos_tuned_asymptotic`.

## Formalization Notes

* Because global `HasLipschitzGrad` (`0 < L`) and global `SatisfiesThetaPL` (`1/2 < θ`) force
  `f = fStar f` (`eq_fStar_of_hasLipschitzGrad_of_thetaPL_gt_half`), all SGD statements are
  formulated on a convex domain `D : Set E` via `SGDAssumptionsOn D` and `SatisfiesThetaPLOn D`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_05637

/-! ### SGD Convergence under Exponential Step Sizes -/

private lemma sgd_params_pos_aux {L θ μ σ : ℝ} (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1)
    (_hL : 0 < L) (hμ : 0 < μ) :
    0 < sgdVarro θ ∧ 0 < sgdOmega θ ∧ 0 ≤ sgdZeta θ L μ σ ∧ 0 < sgdXi θ L μ σ := by
  have hmatch := sgd_params_eq_generic θ L μ σ
  have hp_all := pl_params_pos hθ one_lt_two zero_lt_one hμ (show 0 ≤ L * σ ^ 2 / 2 by positivity)
  exact ⟨by rw [hmatch.1]; exact hp_all.1, by rw [hmatch.2.1]; exact hp_all.2.1,
    by rw [hmatch.2.2.1]; exact hp_all.2.2.1, by rw [hmatch.2.2.2]; exact hp_all.2.2.2⟩

private lemma sgd_pl_step_aux {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) {D : Set E} {K : ℕ} {L A σ θ μ : ℝ} {step : ℕ → ℝ}
    {f : E → ℝ} {gradF : E → E} {x g : ℕ → Ω → E}
    (htraj : IsSGDTrajectory K step x g)
    (hassm : SGDAssumptionsOn D P ℱ K L A σ f gradF x g)
    (hPL : SatisfiesThetaPLOn D θ μ f gradF)
    (hstep : ∀ k < K, 0 < step k ∧ step k ≤ sgdAlphaBar θ L A μ σ) :
    (∀ k < K,
      optGap P f (x (k + 1)) ≤
        (1 + (A * L / 2) * (step k) ^ (2 : ℝ)) * optGap P f (x k) -
          μ * (step k) * (optGap P f (x k)) ^ (2 * θ) +
            (L * σ ^ 2 / 2) * (step k) ^ (2 : ℝ)) := by
  obtain ⟨_, hbar_le_L, _⟩ :=
    sgdAlphaBar_pos_and_relaxation hPL.1 hassm.1 hassm.2.2.1 hPL.2.1
  intro k hk
  have hbds := hstep k hk
  have hd := sgd_descent_step P ℱ htraj hassm hPL hk hbds.1 (hbds.2.trans hbar_le_L)
  have hrpow2 : (step k) ^ (2 : ℝ) = (step k) ^ 2 := by
    exact_mod_cast Real.rpow_natCast (step k) 2
  rw [hrpow2]
  have heq : (1 + (A * L / 2) * (step k) ^ 2) * optGap P f (x k) -
      μ * (step k) * (optGap P f (x k)) ^ (2 * θ) +
        (L * σ ^ 2 / 2) * (step k) ^ 2 =
      (1 + A * L * (step k) ^ 2 / 2) * optGap P f (x k) -
        μ * (step k) * (optGap P f (x k)) ^ (2 * θ) +
          L * σ ^ 2 * (step k) ^ 2 / 2 := by ring
  linarith

/-- Non-asymptotic convergence rate for SGD with exponential step sizes
`expStep K α β p k = α * (β / K) ^ (p * k / K)` (`1 ≤ K`, `0 < β < K`, `0 < p`,
`0 < α ≤ sgdAlphaBar`). -/
theorem sgd_exp_rate {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) {D : Set E} {K : ℕ} (hK : 1 ≤ K) {L A σ θ μ α β p : ℝ}
    {f : E → ℝ} {gradF : E → E} {x g : ℕ → Ω → E}
    (htraj : IsSGDTrajectory K (expStep K α β p) x g)
    (hassm : SGDAssumptionsOn D P ℱ K L A σ f gradF x g)
    (hPL : SatisfiesThetaPLOn D θ μ f gradF)
    (hα_pos : 0 < α) (hα_le : α ≤ sgdAlphaBar θ L A μ σ)
    (hβ0 : 0 < β) (hβK : β < (K : ℝ)) (hp : 0 < p) :
    let ϱs := sgdVarro θ
    let ωs := sgdOmega θ
    let ζs := sgdZeta θ L μ σ
    let ξs := sgdXi θ L μ σ
    optGap P f (x K) ≤
      4 * ζs * max (((p * Real.log ((K : ℝ) / β)) / (θ * ξs * (K : ℝ))) ^ ωs)
          (α ^ (1 / (2 * θ)) * (β / (K : ℝ)) ^ (p / (2 * θ))) +
        optGap P f (x 0) * Real.exp
          (-(ϱs * ξs * α ^ (1 / ϱs) / p) *
            ((1 - (β / (K : ℝ)) ^ (p / ϱs)) * (K : ℝ) / Real.log ((K : ℝ) / β))) := by
  intro ϱs ωs ζs ξs
  obtain ⟨hbar_pos, _, hbar_rel⟩ :=
    sgdAlphaBar_pos_and_relaxation hPL.1 hassm.1 hassm.2.2.1 hPL.2.1
  have hmatch := sgd_params_eq_generic θ L μ σ
  have hrec := sgd_pl_step_aux P ℱ htraj hassm hPL fun k _ ↦
    ⟨(expStep_pos_and_le hK hα_pos hβ0 hβK hp k).1,
      (expStep_pos_and_le hK hα_pos hβ0 hβK hp k).2.trans hα_le⟩
  have hgen := pl_exp_recursion_rate (y := fun k ↦ optGap P f (x k))
    hK hPL.1 one_lt_two zero_lt_one
    (show 0 ≤ A * L / 2 by have := hassm.1; have := hassm.2.2.1; positivity)
    hPL.2.1 (show 0 ≤ L * σ ^ 2 / 2 by have := hassm.1; positivity) hbar_pos hbar_rel
    hα_pos hα_le hβ0 hβK hp (fun k _ ↦ optGap_nonneg P hPL.2.2.1 (x k)) hrec
  dsimp only at hgen
  rw [← hmatch.1, ← hmatch.2.1, ← hmatch.2.2.1, ← hmatch.2.2.2] at hgen
  have hquot : ωs / ϱs = 1 / (2 * θ) := by
    dsimp [ωs, ϱs]; rw [sgdOmega_def, sgdVarro_def]
    have hθ_ne : θ ≠ 0 := by linarith [hPL.1.1]
    have h4θ : 4 * θ - 1 ≠ 0 := by linarith [hPL.1.1]
    field_simp [hθ_ne, h4θ]
  have h1 : 2 * p * (1 / (2 * θ)) * Real.log ((K : ℝ) / β) / (ξs * (K : ℝ)) =
      (p * Real.log ((K : ℝ) / β)) / (θ * ξs * (K : ℝ)) := by
    have hθ_ne : θ ≠ 0 := by linarith [hPL.1.1]
    field_simp [hθ_ne]
  have h3 : -(ξs * α ^ (1 / ϱs) / (p / ϱs)) = -(ϱs * ξs * α ^ (1 / ϱs) / p) := by
    field_simp [hp.ne']
  change optGap P f (x K) ≤ _ at hgen
  rw [hquot] at hgen
  rw [h1, h3] at hgen
  rwa [show p * (1 / (2 * θ)) = p / (2 * θ) by ring] at hgen

/-- Asymptotic complexity rate `O((log(K / β) / K) ^ ωs)` for SGD with exponential step sizes
when `p ≥ 2 * θ * ωs` (`= sgdVarro θ`). -/
theorem sgd_exp_asymptotic {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℕ → Filtration ℕ m) {D : Set E} {L A σ θ μ α β p Δ₀ : ℝ} {f : E → ℝ} {gradF : E → E}
    {x g : ℕ → ℕ → Ω → E}
    (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1) (hL : 0 < L) (hμ : 0 < μ)
    (hα_pos : 0 < α) (hα_le : α ≤ sgdAlphaBar θ L A μ σ)
    (hβ0 : 0 < β) (hp : 2 * θ * sgdOmega θ ≤ p) (hΔ₀ : 0 ≤ Δ₀)
    (hPL : SatisfiesThetaPLOn D θ μ f gradF)
    (htraj : ∀ K : ℕ, β < (K : ℝ) → IsSGDTrajectory K (expStep K α β p) (x K) (g K))
    (hassm : ∀ K : ℕ, β < (K : ℝ) → SGDAssumptionsOn D P (ℱ K) K L A σ f gradF (x K) (g K))
    (hinit : ∀ K : ℕ, β < (K : ℝ) → optGap P f (x K 0) ≤ Δ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ K : ℕ in atTop,
      optGap P f (x K K) ≤ C * (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ (sgdOmega θ) := by
  let ϱs := sgdVarro θ
  let ωs := sgdOmega θ
  let ζs := sgdZeta θ L μ σ
  let ξs := sgdXi θ L μ σ
  obtain ⟨(hϱ_pos : 0 < ϱs), (hω_pos : 0 < ωs), (hζ_nn : 0 ≤ ζs), (hξ_pos : 0 < ξs)⟩ :=
    sgd_params_pos_aux hθ hL hμ
  have hp_pos : 0 < p := lt_of_lt_of_le (by
    have : 0 < θ := by linarith [hθ.1]
    positivity) hp
  let c0 : ℝ := (ϱs * ξs * α ^ (1 / ϱs) / p) * (1 / 2) * β
  have hc0_pos : 0 < c0 := by dsimp [c0]; positivity
  have htend_ratio : Tendsto (fun K : ℕ ↦ (K : ℝ) / β) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hβ0
  have htend_u : Tendsto (fun y : ℝ ↦ y / Real.log y) atTop atTop := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hev : (fun y : ℝ ↦ (Real.log y) ^ 1 / (1 * y + 0)) =ᶠ[atTop]
        fun y : ℝ ↦ (y / Real.log y)⁻¹ := by
      filter_upwards [Filter.eventually_gt_atTop 1] with y hy
      simp [inv_div]
    have hinv := (tendsto_congr' hev).mp h1
    have hpos : ∀ᶠ y : ℝ in atTop, 0 < (y / Real.log y)⁻¹ := by
      filter_upwards [Filter.eventually_gt_atTop 1] with y hy
      have : 0 < Real.log y := Real.log_pos hy
      positivity
    have htop := Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv hpos)
    refine htop.congr' ?_
    filter_upwards with y; simp
  have htend_exp : Tendsto (fun u : ℝ ↦ u ^ ωs * Real.exp (-c0 * u)) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ωs c0 hc0_pos)
    simpa [neg_mul] using h0
  have hev_exp : ∀ᶠ K : ℕ in atTop,
      Real.exp (-c0 * (((K : ℝ) / β) / Real.log ((K : ℝ) / β))) ≤
        (β ^ ωs) * (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ ωs := by
    have hev1 : ∀ᶠ u : ℝ in atTop, u ^ ωs * Real.exp (-c0 * u) ≤ 1 :=
      (htend_exp.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    filter_upwards [(htend_u.comp htend_ratio).eventually hev1,
      htend_ratio.eventually (Filter.eventually_gt_atTop 1)] with K hKu hKβ
    dsimp [Function.comp_def] at hKu
    have hlog_pos : 0 < Real.log ((K : ℝ) / β) := Real.log_pos hKβ
    have hu_pos : 0 < ((K : ℝ) / β) / Real.log ((K : ℝ) / β) := div_pos (by linarith) hlog_pos
    have hu_pow_pos : 0 < (((K : ℝ) / β) / Real.log ((K : ℝ) / β)) ^ ωs :=
      Real.rpow_pos_of_pos hu_pos _
    have hexp_le : Real.exp (-c0 * (((K : ℝ) / β) / Real.log ((K : ℝ) / β))) ≤
        ((((K : ℝ) / β) / Real.log ((K : ℝ) / β)) ^ ωs)⁻¹ := by
      have hm := (le_div_iff₀' hu_pow_pos).mpr hKu
      rwa [one_div] at hm
    have hinv_eq : ((((K : ℝ) / β) / Real.log ((K : ℝ) / β)) ^ ωs)⁻¹ =
        β ^ ωs * (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ ωs := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := by
        have : 1 < (K : ℝ) / β := hKβ
        have : β < (K : ℝ) := (one_lt_div hβ0).mp this
        linarith
      rw [← Real.inv_rpow hu_pos.le]
      have halg : (((K : ℝ) / β) / Real.log ((K : ℝ) / β))⁻¹ =
          β * (Real.log ((K : ℝ) / β) / (K : ℝ)) := by
        field_simp [hK_pos.ne', hβ0.ne', hlog_pos.ne']
      rw [halg, Real.mul_rpow hβ0.le (by positivity)]
    exact hexp_le.trans_eq hinv_eq
  let C1 : ℝ := (p / (θ * ξs)) ^ ωs
  let C2 : ℝ := α ^ (1 / (2 * θ)) * β ^ (p / (2 * θ))
  refine ⟨4 * ζs * max C1 C2 + Δ₀ * β ^ ωs, by positivity, ?_⟩
  filter_upwards [hev_exp,
    htend_ratio.eventually (Filter.eventually_ge_atTop (Real.exp 1)),
    htend_ratio.eventually (Filter.eventually_ge_atTop ((2 : ℝ) ^ (ϱs / p))),
    Filter.eventually_ge_atTop 1] with K hKexp hKe hK2 hK1
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hexp1_gt1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hKβ_gt1 : 1 < (K : ℝ) / β := lt_of_lt_of_le hexp1_gt1 hKe
  have hβK : β < (K : ℝ) := (one_lt_div hβ0).mp hKβ_gt1
  have hlog_ge1 : 1 ≤ Real.log ((K : ℝ) / β) := by
    have := Real.log_le_log (Real.exp_pos 1) hKe
    rwa [Real.log_exp] at this
  have hrate := sgd_exp_rate P (ℱ K) hK1 (htraj K hβK) (hassm K hβK) hPL
    hα_pos hα_le hβ0 hβK hp_pos
  dsimp only at hrate
  have hθ_pos : 0 < θ := by linarith [hθ.1]
  have hb1 : (((p * Real.log ((K : ℝ) / β)) / (θ * ξs * (K : ℝ))) ^ ωs) =
      C1 * (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ ωs := by
    dsimp [C1]
    have hsplit : (p * Real.log ((K : ℝ) / β)) / (θ * ξs * (K : ℝ)) =
        (p / (θ * ξs)) * (Real.log ((K : ℝ) / β) / (K : ℝ)) := by field_simp
    rw [hsplit, Real.mul_rpow (by positivity) (by positivity)]
  have hp_div : ωs ≤ p / (2 * θ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hb2 : α ^ (1 / (2 * θ)) * (β / (K : ℝ)) ^ (p / (2 * θ)) ≤
      C2 * (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ ωs := by
    dsimp [C2]
    rw [div_eq_mul_inv β (K : ℝ), Real.mul_rpow hβ0.le (inv_nonneg.mpr hKpos.le)]
    have hinvK_le1 : ((K : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hK1)
    have hpow_K : ((K : ℝ))⁻¹ ^ (p / (2 * θ)) ≤ ((K : ℝ))⁻¹ ^ ωs :=
      Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hKpos) hinvK_le1 hp_div
    have hlog_pow : ((K : ℝ))⁻¹ ^ ωs ≤ (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ ωs :=
      Real.rpow_le_rpow (by positivity)
        (by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hlog_ge1 hKpos.le) hω_pos.le
    calc α ^ (1 / (2 * θ)) * (β ^ (p / (2 * θ)) * ((K : ℝ))⁻¹ ^ (p / (2 * θ)))
        = (α ^ (1 / (2 * θ)) * β ^ (p / (2 * θ))) * ((K : ℝ))⁻¹ ^ (p / (2 * θ)) := by ring
      _ ≤ (α ^ (1 / (2 * θ)) * β ^ (p / (2 * θ))) * (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ ωs :=
          mul_le_mul_of_nonneg_left (hpow_K.trans hlog_pow) (by positivity)
  have hmax_le : max (((p * Real.log ((K : ℝ) / β)) / (θ * ξs * (K : ℝ))) ^ ωs)
      (α ^ (1 / (2 * θ)) * (β / (K : ℝ)) ^ (p / (2 * θ))) ≤
      max C1 C2 * (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ ωs := by
    rw [max_le_iff, hb1]
    exact ⟨mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity),
      hb2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  have hβK_pow_half : (β / (K : ℝ)) ^ (p / ϱs) ≤ 1 / 2 := by
    have hp1 := Real.rpow_le_rpow (by positivity) hK2 (div_nonneg hp_pos.le hϱ_pos.le)
    rw [← Real.rpow_mul zero_le_two,
      show (ϱs / p) * (p / ϱs) = 1 by field_simp [hp_pos.ne', hϱ_pos.ne'],
      Real.rpow_one] at hp1
    have hinv : ((K : ℝ) / β) ^ (p / ϱs) = ((β / (K : ℝ)) ^ (p / ϱs))⁻¹ := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    rw [hinv] at hp1
    have hpos_b : 0 < (β / (K : ℝ)) ^ (p / ϱs) := Real.rpow_pos_of_pos (div_pos hβ0 hKpos) _
    have hm := mul_le_mul_of_nonneg_left hp1 hpos_b.le
    rw [mul_inv_cancel₀ hpos_b.ne'] at hm
    linarith
  have hexp_transient : Real.exp
      (-(ϱs * ξs * α ^ (1 / ϱs) / p) *
        ((1 - (β / (K : ℝ)) ^ (p / ϱs)) * (K : ℝ) / Real.log ((K : ℝ) / β))) ≤
      β ^ ωs * (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ ωs := by
    refine le_trans ?_ hKexp
    rw [Real.exp_le_exp]
    have hhalf_ge : (1 / 2 : ℝ) ≤ 1 - (β / (K : ℝ)) ^ (p / ϱs) := by linarith
    have hm := mul_le_mul_of_nonneg_right hhalf_ge
      (show 0 ≤ (ϱs * ξs * α ^ (1 / ϱs) / p) * ((K : ℝ) / Real.log ((K : ℝ) / β)) by positivity)
    have hlhs : (1 / 2 : ℝ) *
        ((ϱs * ξs * α ^ (1 / ϱs) / p) * ((K : ℝ) / Real.log ((K : ℝ) / β))) =
        c0 * (((K : ℝ) / β) / Real.log ((K : ℝ) / β)) := by
      dsimp [c0]; field_simp [hβ0.ne']
    have hrhs : (1 - (β / (K : ℝ)) ^ (p / ϱs)) *
        ((ϱs * ξs * α ^ (1 / ϱs) / p) * ((K : ℝ) / Real.log ((K : ℝ) / β))) =
        (ϱs * ξs * α ^ (1 / ϱs) / p) *
          ((1 - (β / (K : ℝ)) ^ (p / ϱs)) * (K : ℝ) / Real.log ((K : ℝ) / β)) := by ring
    linarith
  have hinitK := hinit K hβK
  have hprod_tr : optGap P f (x K 0) *
      Real.exp (-(ϱs * ξs * α ^ (1 / ϱs) / p) *
        ((1 - (β / (K : ℝ)) ^ (p / ϱs)) * (K : ℝ) / Real.log ((K : ℝ) / β))) ≤
      Δ₀ * β ^ ωs * (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ ωs := by
    calc optGap P f (x K 0) * Real.exp _
        ≤ Δ₀ * (β ^ ωs * (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ ωs) :=
          mul_le_mul hinitK hexp_transient (Real.exp_nonneg _) hΔ₀
      _ = Δ₀ * β ^ ωs * (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ ωs := by ring
  have h1 := mul_le_mul_of_nonneg_left hmax_le (show 0 ≤ 4 * ζs by positivity)
  linarith [show (4 * ζs * max C1 C2 + Δ₀ * β ^ ωs) *
      (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ ωs =
    4 * ζs * (max C1 C2 * (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ ωs) +
      Δ₀ * β ^ ωs * (Real.log ((K : ℝ) / β) / (K : ℝ)) ^ ωs by ring]

/-! ### SGD Convergence under Cosine Step Sizes -/

/-- Non-asymptotic convergence rate for SGD with cosine step sizes
`cosStep K α p k = α * ((1 + cos(k * π / K)) / 2) ^ p` (`1 ≤ K`, `0 < p`,
`0 < α ≤ sgdAlphaBar`). -/
theorem sgd_cos_rate {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) {D : Set E} {K : ℕ} (hK : 1 ≤ K) {L A σ θ μ α p : ℝ}
    {f : E → ℝ} {gradF : E → E} {x g : ℕ → Ω → E}
    (htraj : IsSGDTrajectory K (cosStep K α p) x g)
    (hassm : SGDAssumptionsOn D P ℱ K L A σ f gradF x g)
    (hPL : SatisfiesThetaPLOn D θ μ f gradF)
    (hα_pos : 0 < α) (hα_le : α ≤ sgdAlphaBar θ L A μ σ) (hp : 0 < p) :
    let ϱs := sgdVarro θ
    let ωs := sgdOmega θ
    let ζs := sgdZeta θ L μ σ
    let ξs := sgdXi θ L μ σ
    let Ds := max (1 : ℝ) (p * Real.pi ^ 2 / θ)
    optGap P f (x K) ≤
      2 * ζs * max (((2 * Ds) / (ξs * (K : ℝ))) ^ ωs)
          (2 * (Real.pi ^ 2 / 4) ^ (p / (2 * θ)) * α ^ (ωs / (2 * p + ϱs)) *
            ((2 * Ds) / (ξs * (K : ℝ))) ^ ((2 * p * ωs) / (2 * p + ϱs))) +
        optGap P f (x 0) * Real.exp
          (-(ξs * α ^ (1 / ϱs) / (2 : ℝ) ^ max (1 : ℝ) (p / ϱs)) * (K : ℝ)) := by
  intro ϱs ωs ζs ξs Ds
  obtain ⟨hbar_pos, _, hbar_rel⟩ :=
    sgdAlphaBar_pos_and_relaxation hPL.1 hassm.1 hassm.2.2.1 hPL.2.1
  have hmatch := sgd_params_eq_generic θ L μ σ
  have hrec := sgd_pl_step_aux P ℱ htraj hassm hPL fun k hk ↦
    ⟨(cosStep_pos_and_le hK hk hα_pos hp).1,
      (cosStep_pos_and_le hK hk hα_pos hp).2.trans hα_le⟩
  have hgen := pl_cos_recursion_rate (y := fun k ↦ optGap P f (x k))
    hK hPL.1 one_lt_two zero_lt_one
    (show 0 ≤ A * L / 2 by have := hassm.1; have := hassm.2.2.1; positivity)
    hPL.2.1 (show 0 ≤ L * σ ^ 2 / 2 by have := hassm.1; positivity) hbar_pos hbar_rel
    hα_pos hα_le hp (fun k _ ↦ optGap_nonneg P hPL.2.2.1 (x k)) hrec
  dsimp only at hgen
  rw [← hmatch.1, ← hmatch.2.1, ← hmatch.2.2.1, ← hmatch.2.2.2] at hgen
  have hθ_ne : θ ≠ 0 := by linarith [hPL.1.1]
  have h4θ : 4 * θ - 1 ≠ 0 := by linarith [hPL.1.1]
  have hquot : ωs / ϱs = 1 / (2 * θ) := by
    dsimp [ωs, ϱs]; rw [sgdOmega_def, sgdVarro_def]; field_simp [hθ_ne, h4θ]
  have hDs_eq : max (1 : ℝ) (2 * p * (ωs / ϱs) * Real.pi ^ 2) = Ds := by
    dsimp [Ds]; rw [hquot]
    congr 1; field_simp [hθ_ne]
  have hp_div : p * (ωs / ϱs) = p / (2 * θ) := by rw [hquot]; ring
  rw [hDs_eq, hp_div] at hgen
  exact hgen

/-- Untuned rate `O(K ^ (-2 * p * ωs / (2 * p + ϱs)))` for SGD with cosine step sizes across all
`K ≥ 1`, `0 < α ≤ sgdAlphaBar`, and `0 < p`. -/
theorem sgd_cos_asymptotic {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) {D : Set E} {K : ℕ} (hK : 1 ≤ K) {L A σ θ μ α p : ℝ}
    {f : E → ℝ} {gradF : E → E} {x g : ℕ → Ω → E}
    (htraj : IsSGDTrajectory K (cosStep K α p) x g)
    (hassm : SGDAssumptionsOn D P ℱ K L A σ f gradF x g)
    (hPL : SatisfiesThetaPLOn D θ μ f gradF)
    (hα_pos : 0 < α) (hα_le : α ≤ sgdAlphaBar θ L A μ σ) (hp : 0 < p) :
    let ϱs := sgdVarro θ
    let ωs := sgdOmega θ
    let ζs := sgdZeta θ L μ σ
    let ξs := sgdXi θ L μ σ
    let Ds := max (1 : ℝ) (p * Real.pi ^ 2 / θ)
    let e := (2 * p * ωs) / (2 * p + ϱs)
    let c := ξs * α ^ (1 / ϱs) / (2 : ℝ) ^ max (1 : ℝ) (p / ϱs)
    optGap P f (x K) ≤
      (2 * ζs * max ((2 * Ds / ξs) ^ ωs)
          (2 * (Real.pi ^ 2 / 4) ^ (p / (2 * θ)) * α ^ (ωs / (2 * p + ϱs)) *
            (2 * Ds / ξs) ^ e) +
        optGap P f (x 0) * (e / c) ^ e) * (K : ℝ) ^ (-e) := by
  intro ϱs ωs ζs ξs Ds e c
  have hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1 := hPL.1
  have hμ : 0 < μ := hPL.2.1
  have hbdd : BddBelow (Set.range f) := hPL.2.2.1
  have hL : 0 < L := hassm.1
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  obtain ⟨(hϱ_pos : 0 < ϱs), (hω_pos : 0 < ωs), (hζ_nn : 0 ≤ ζs), (hξ_pos : 0 < ξs)⟩ :=
    sgd_params_pos_aux hθ hL hμ
  have hDs_pos : 0 < Ds := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have he_pos : 0 < e := by dsimp [e]; positivity
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have he_le_ω : e ≤ ωs := by
    dsimp [e]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hrate := sgd_cos_rate P ℱ hK htraj hassm hPL hα_pos hα_le hp
  dsimp only at hrate
  have hb1 : ((2 * Ds) / (ξs * (K : ℝ))) ^ ωs ≤ (2 * Ds / ξs) ^ ωs * (K : ℝ) ^ (-e) := by
    have hd : (2 * Ds) / (ξs * (K : ℝ)) = (2 * Ds / ξs) * ((K : ℝ))⁻¹ := by
      field_simp [hξ_pos.ne', hKpos.ne']
    rw [hd, Real.mul_rpow (by positivity) (inv_nonneg.mpr hKpos.le),
      Real.inv_rpow hKpos.le, ← Real.rpow_neg hKpos.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hK_ge1 (by linarith)) (by positivity)
  have hb2 : 2 * (Real.pi ^ 2 / 4) ^ (p / (2 * θ)) * α ^ (ωs / (2 * p + ϱs)) *
      ((2 * Ds) / (ξs * (K : ℝ))) ^ e =
      (2 * (Real.pi ^ 2 / 4) ^ (p / (2 * θ)) * α ^ (ωs / (2 * p + ϱs)) *
        (2 * Ds / ξs) ^ e) * (K : ℝ) ^ (-e) := by
    have hd : (2 * Ds) / (ξs * (K : ℝ)) = (2 * Ds / ξs) * ((K : ℝ))⁻¹ := by
      field_simp [hξ_pos.ne', hKpos.ne']
    rw [hd, Real.mul_rpow (by positivity) (inv_nonneg.mpr hKpos.le),
      Real.inv_rpow hKpos.le, ← Real.rpow_neg hKpos.le]
    ring
  have hmax_le : max (((2 * Ds) / (ξs * (K : ℝ))) ^ ωs)
      (2 * (Real.pi ^ 2 / 4) ^ (p / (2 * θ)) * α ^ (ωs / (2 * p + ϱs)) *
        ((2 * Ds) / (ξs * (K : ℝ))) ^ e) ≤
      max ((2 * Ds / ξs) ^ ωs)
        (2 * (Real.pi ^ 2 / 4) ^ (p / (2 * θ)) * α ^ (ωs / (2 * p + ϱs)) *
          (2 * Ds / ξs) ^ e) * (K : ℝ) ^ (-e) := by
    rw [max_le_iff, hb2]
    exact ⟨hb1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)⟩
  have hexp_le : Real.exp (-c * (K : ℝ)) ≤ (e / c) ^ e * (K : ℝ) ^ (-e) := by
    let u : ℝ := c * (K : ℝ) / e
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hu_le_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hpow := Real.rpow_le_rpow hu_pos.le hu_le_exp he_pos.le
    rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp] at hpow
    have hpow2 : u ^ e ≤ Real.exp (c * (K : ℝ)) := by
      simpa [show u * e = c * (K : ℝ) by dsimp [u]; field_simp [he_pos.ne']] using hpow
    have hinv : Real.exp (-c * (K : ℝ)) ≤ u ^ (-e) := by
      rw [show -c * (K : ℝ) = -(c * (K : ℝ)) by ring, Real.exp_neg, Real.rpow_neg hu_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hu_pos _) hpow2
    have hu_eq : u ^ (-e) = (e / c) ^ e * (K : ℝ) ^ (-e) := by
      rw [Real.rpow_neg hu_pos.le, ← Real.inv_rpow hu_pos.le]
      have hinv_u : u⁻¹ = (e / c) * ((K : ℝ))⁻¹ := by dsimp [u]; field_simp [hc_pos.ne', hKpos.ne']
      rw [hinv_u, Real.mul_rpow (by positivity) (inv_nonneg.mpr hKpos.le),
        Real.inv_rpow hKpos.le, ← Real.rpow_neg hKpos.le]
    exact hinv.trans_eq hu_eq
  have hy0_nn : 0 ≤ optGap P f (x 0) := optGap_nonneg P hbdd (x 0)
  have hm1 := mul_le_mul_of_nonneg_left hmax_le (show 0 ≤ 2 * ζs by positivity)
  have hm2 := mul_le_mul_of_nonneg_left hexp_le hy0_nn
  change optGap P f (x K) ≤ _ * (K : ℝ) ^ (-e)
  linarith [show (2 * ζs * max ((2 * Ds / ξs) ^ ωs)
      (2 * (Real.pi ^ 2 / 4) ^ (p / (2 * θ)) * α ^ (ωs / (2 * p + ϱs)) * (2 * Ds / ξs) ^ e) +
      optGap P f (x 0) * (e / c) ^ e) * (K : ℝ) ^ (-e) =
    2 * ζs * (max ((2 * Ds / ξs) ^ ωs)
      (2 * (Real.pi ^ 2 / 4) ^ (p / (2 * θ)) * α ^ (ωs / (2 * p + ϱs)) * (2 * Ds / ξs) ^ e) *
      (K : ℝ) ^ (-e)) + optGap P f (x 0) * ((e / c) ^ e * (K : ℝ) ^ (-e)) by ring]

/-- Horizon-tuned convergence rate for SGD with cosine step sizes
`α = (β * log K / K) ^ (sgdVarro θ)` (`2 ≤ K`, `β ≥ 2 ^ max(1, p / ϱs) * ωs / ξs`,
`β * log K / sgdAlphaBar ^ (1 / ϱs) ≤ K`), achieving the improved rate
`O(((log K) ^ (ϱs / (2 * p + ϱs)) / K) ^ ωs)`. -/
theorem sgd_cos_tuned_asymptotic {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) {D : Set E} {K : ℕ} (hK : 2 ≤ K) {L A σ θ μ β p : ℝ}
    {f : E → ℝ} {gradF : E → E} {x g : ℕ → Ω → E}
    (htraj : IsSGDTrajectory K
      (cosStep K ((β * Real.log (K : ℝ) / (K : ℝ)) ^ (sgdVarro θ)) p) x g)
    (hassm : SGDAssumptionsOn D P ℱ K L A σ f gradF x g)
    (hPL : SatisfiesThetaPLOn D θ μ f gradF)
    (hp : 0 < p)
    (hβ : (2 : ℝ) ^ max (1 : ℝ) (p / sgdVarro θ) * sgdOmega θ / sgdXi θ L μ σ ≤ β)
    (hK_large : β * Real.log (K : ℝ) / (sgdAlphaBar θ L A μ σ) ^ (1 / sgdVarro θ) ≤ (K : ℝ)) :
    let ϱs := sgdVarro θ
    let ωs := sgdOmega θ
    let ζs := sgdZeta θ L μ σ
    let ξs := sgdXi θ L μ σ
    let Ds := max (1 : ℝ) (p * Real.pi ^ 2 / θ)
    optGap P f (x K) ≤
      (2 * ζs * max ((2 * Ds / ξs) ^ ωs * (Real.log 2) ^ (-(ϱs * ωs / (2 * p + ϱs))))
          (2 * (Real.pi ^ 2 / 4) ^ (p / (2 * θ)) *
            β ^ ((ϱs * ωs) / (2 * p + ϱs)) *
            (2 * Ds / ξs) ^ ((2 * p * ωs) / (2 * p + ϱs))) +
        optGap P f (x 0) * (Real.log 2) ^ (-(ϱs * ωs / (2 * p + ϱs)))) *
        ((Real.log (K : ℝ)) ^ (ϱs / (2 * p + ϱs)) / (K : ℝ)) ^ ωs := by
  intro ϱs ωs ζs ξs Ds
  have hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1 := hPL.1
  have hμ : 0 < μ := hPL.2.1
  have hbdd : BddBelow (Set.range f) := hPL.2.2.1
  have hL : 0 < L := hassm.1
  have hA : 0 ≤ A := hassm.2.2.1
  have hK1 : 1 ≤ K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hK_gt1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge2 : Real.log 2 ≤ Real.log (K : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hK)
  have hlogK_pos : 0 < Real.log (K : ℝ) := lt_of_lt_of_le hlog2_pos hlog_ge2
  obtain ⟨(hϱ_pos : 0 < ϱs), (hω_pos : 0 < ωs), (hζ_nn : 0 ≤ ζs), (hξ_pos : 0 < ξs)⟩ :=
    sgd_params_pos_aux hθ hL hμ
  have hDs_pos : 0 < Ds := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  obtain ⟨hbar_pos, _, _⟩ := sgdAlphaBar_pos_and_relaxation hθ hL hA hμ
  let base : ℝ := β * Real.log (K : ℝ) / (K : ℝ)
  let α : ℝ := base ^ ϱs
  have hbase_pos : 0 < base := by dsimp [base]; positivity
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hbase_pos _
  have hα_le : α ≤ sgdAlphaBar θ L A μ σ := by
    have hdiv_le : base ≤ (sgdAlphaBar θ L A μ σ) ^ (1 / ϱs) := by
      dsimp [base]; rw [div_le_iff₀ hKpos]
      have hm := (div_le_iff₀ (Real.rpow_pos_of_pos hbar_pos _)).mp hK_large
      linarith [show (K : ℝ) * (sgdAlphaBar θ L A μ σ) ^ (1 / ϱs) =
        (sgdAlphaBar θ L A μ σ) ^ (1 / ϱs) * (K : ℝ) by ring]
    have hp1 := Real.rpow_le_rpow hbase_pos.le hdiv_le hϱ_pos.le
    rwa [← Real.rpow_mul hbar_pos.le,
      show (1 / ϱs) * ϱs = 1 by field_simp [hϱ_pos.ne'], Real.rpow_one] at hp1
  have hrate := sgd_cos_rate P ℱ hK1 htraj hassm hPL hα_pos hα_le hp
  dsimp only at hrate
  let S : ℝ := ((Real.log (K : ℝ)) ^ (ϱs / (2 * p + ϱs)) / (K : ℝ)) ^ ωs
  have hS_eq : S = (Real.log (K : ℝ)) ^ (ϱs * ωs / (2 * p + ϱs)) * (K : ℝ) ^ (-ωs) := by
    dsimp [S]
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hKpos.le),
      ← Real.rpow_mul hlogK_pos.le, show (ϱs / (2 * p + ϱs)) * ωs = ϱs * ωs / (2 * p + ϱs) by ring,
      Real.inv_rpow hKpos.le, ← Real.rpow_neg hKpos.le]
  have hK_neg_le : (K : ℝ) ^ (-ωs) ≤ (Real.log 2) ^ (-(ϱs * ωs / (2 * p + ϱs))) * S := by
    rw [hS_eq, ← mul_assoc]
    have hexp_nn : 0 ≤ ϱs * ωs / (2 * p + ϱs) := by positivity
    have hlog_pow : (Real.log 2) ^ (ϱs * ωs / (2 * p + ϱs)) ≤
        (Real.log (K : ℝ)) ^ (ϱs * ωs / (2 * p + ϱs)) :=
      Real.rpow_le_rpow hlog2_pos.le hlog_ge2 hexp_nn
    have hprod_ge1 : 1 ≤ (Real.log 2) ^ (-(ϱs * ωs / (2 * p + ϱs))) *
        (Real.log (K : ℝ)) ^ (ϱs * ωs / (2 * p + ϱs)) := by
      have h1 : (Real.log 2) ^ (-(ϱs * ωs / (2 * p + ϱs))) *
          (Real.log 2) ^ (ϱs * ωs / (2 * p + ϱs)) = 1 := by
        rw [← Real.rpow_add hlog2_pos, neg_add_cancel, Real.rpow_zero]
      calc (1 : ℝ) = (Real.log 2) ^ (-(ϱs * ωs / (2 * p + ϱs))) *
            (Real.log 2) ^ (ϱs * ωs / (2 * p + ϱs)) := h1.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog_pow (by positivity)
    calc (K : ℝ) ^ (-ωs) = 1 * (K : ℝ) ^ (-ωs) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hprod_ge1 (by positivity)
  have hb1 : ((2 * Ds) / (ξs * (K : ℝ))) ^ ωs ≤
      ((2 * Ds / ξs) ^ ωs * (Real.log 2) ^ (-(ϱs * ωs / (2 * p + ϱs)))) * S := by
    have hd : (2 * Ds) / (ξs * (K : ℝ)) = (2 * Ds / ξs) * ((K : ℝ))⁻¹ := by
      field_simp [hξ_pos.ne', hKpos.ne']
    rw [hd, Real.mul_rpow (by positivity) (inv_nonneg.mpr hKpos.le),
      Real.inv_rpow hKpos.le, ← Real.rpow_neg hKpos.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left hK_neg_le (by positivity)
  have hb2 : 2 * (Real.pi ^ 2 / 4) ^ (p / (2 * θ)) * α ^ (ωs / (2 * p + ϱs)) *
      ((2 * Ds) / (ξs * (K : ℝ))) ^ ((2 * p * ωs) / (2 * p + ϱs)) =
      (2 * (Real.pi ^ 2 / 4) ^ (p / (2 * θ)) * β ^ ((ϱs * ωs) / (2 * p + ϱs)) *
        (2 * Ds / ξs) ^ ((2 * p * ωs) / (2 * p + ϱs))) * S := by
    have hα_pow : α ^ (ωs / (2 * p + ϱs)) =
        β ^ ((ϱs * ωs) / (2 * p + ϱs)) * (Real.log (K : ℝ)) ^ ((ϱs * ωs) / (2 * p + ϱs)) *
          (K : ℝ) ^ (-((ϱs * ωs) / (2 * p + ϱs))) := by
      change (base ^ ϱs) ^ (ωs / (2 * p + ϱs)) = _
      rw [← Real.rpow_mul hbase_pos.le,
        show ϱs * (ωs / (2 * p + ϱs)) = (ϱs * ωs) / (2 * p + ϱs) by ring]
      have hsp : base = (β * Real.log (K : ℝ)) * ((K : ℝ))⁻¹ := by
        dsimp [base]; exact div_eq_mul_inv _ _
      rw [hsp, Real.mul_rpow (by positivity) (inv_nonneg.mpr hKpos.le),
        Real.mul_rpow hβ_pos.le hlogK_pos.le, Real.inv_rpow hKpos.le, ← Real.rpow_neg hKpos.le]
    have hD_pow : ((2 * Ds) / (ξs * (K : ℝ))) ^ ((2 * p * ωs) / (2 * p + ϱs)) =
        (2 * Ds / ξs) ^ ((2 * p * ωs) / (2 * p + ϱs)) *
          (K : ℝ) ^ (-((2 * p * ωs) / (2 * p + ϱs))) := by
      have hd : (2 * Ds) / (ξs * (K : ℝ)) = (2 * Ds / ξs) * ((K : ℝ))⁻¹ := by
        field_simp [hξ_pos.ne', hKpos.ne']
      rw [hd, Real.mul_rpow (by positivity) (inv_nonneg.mpr hKpos.le),
        Real.inv_rpow hKpos.le, ← Real.rpow_neg hKpos.le]
    have hK_comb : (K : ℝ) ^ (-((ϱs * ωs) / (2 * p + ϱs))) *
        (K : ℝ) ^ (-((2 * p * ωs) / (2 * p + ϱs))) = (K : ℝ) ^ (-ωs) := by
      rw [← Real.rpow_add hKpos]
      congr 1
      have hden_ne : 2 * p + ϱs ≠ 0 := (by positivity : 0 < 2 * p + ϱs).ne'
      field_simp [hden_ne]; ring
    rw [hα_pow, hD_pow, hS_eq]
    calc 2 * (Real.pi ^ 2 / 4) ^ (p / (2 * θ)) *
          (β ^ ((ϱs * ωs) / (2 * p + ϱs)) * (Real.log (K : ℝ)) ^ ((ϱs * ωs) / (2 * p + ϱs)) *
            (K : ℝ) ^ (-((ϱs * ωs) / (2 * p + ϱs)))) *
          ((2 * Ds / ξs) ^ ((2 * p * ωs) / (2 * p + ϱs)) *
            (K : ℝ) ^ (-((2 * p * ωs) / (2 * p + ϱs))))
        = (2 * (Real.pi ^ 2 / 4) ^ (p / (2 * θ)) * β ^ ((ϱs * ωs) / (2 * p + ϱs)) *
            (2 * Ds / ξs) ^ ((2 * p * ωs) / (2 * p + ϱs))) *
          ((Real.log (K : ℝ)) ^ (ϱs * ωs / (2 * p + ϱs)) *
            ((K : ℝ) ^ (-((ϱs * ωs) / (2 * p + ϱs))) *
              (K : ℝ) ^ (-((2 * p * ωs) / (2 * p + ϱs))))) := by ring
      _ = _ := by rw [hK_comb]
  have hmax_le : max (((2 * Ds) / (ξs * (K : ℝ))) ^ ωs)
      (2 * (Real.pi ^ 2 / 4) ^ (p / (2 * θ)) * α ^ (ωs / (2 * p + ϱs)) *
        ((2 * Ds) / (ξs * (K : ℝ))) ^ ((2 * p * ωs) / (2 * p + ϱs))) ≤
      max ((2 * Ds / ξs) ^ ωs * (Real.log 2) ^ (-(ϱs * ωs / (2 * p + ϱs))))
        (2 * (Real.pi ^ 2 / 4) ^ (p / (2 * θ)) * β ^ ((ϱs * ωs) / (2 * p + ϱs)) *
          (2 * Ds / ξs) ^ ((2 * p * ωs) / (2 * p + ϱs))) * S := by
    have hS_nn : 0 ≤ S := by dsimp [S]; positivity
    rw [max_le_iff, hb2]
    exact ⟨hb1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS_nn),
      mul_le_mul_of_nonneg_right (le_max_right _ _) hS_nn⟩
  have hα_root : α ^ (1 / ϱs) = base := by
    dsimp [α]
    rw [← Real.rpow_mul hbase_pos.le,
      show ϱs * (1 / ϱs) = 1 by field_simp [hϱ_pos.ne'], Real.rpow_one]
  have hexp_eq : Real.exp (-(ξs * α ^ (1 / ϱs) / (2 : ℝ) ^ max (1 : ℝ) (p / ϱs)) * (K : ℝ)) =
      (K : ℝ) ^ (-(β * ξs / (2 : ℝ) ^ max (1 : ℝ) (p / ϱs))) := by
    rw [hα_root, Real.rpow_def_of_pos hKpos]
    congr 1; dsimp [base]; field_simp [hKpos.ne']
  have hβ_exp : ωs ≤ β * ξs / (2 : ℝ) ^ max (1 : ℝ) (p / ϱs) := by
    have hm := (div_le_iff₀ hξ_pos).mp hβ
    rw [le_div_iff₀ (by positivity)]
    linarith [show ωs * (2 : ℝ) ^ max (1 : ℝ) (p / ϱs) =
      (2 : ℝ) ^ max (1 : ℝ) (p / ϱs) * ωs by ring]
  have hexp_le : Real.exp (-(ξs * α ^ (1 / ϱs) / (2 : ℝ) ^ max (1 : ℝ) (p / ϱs)) * (K : ℝ)) ≤
      (Real.log 2) ^ (-(ϱs * ωs / (2 * p + ϱs))) * S := by
    rw [hexp_eq]
    exact (Real.rpow_le_rpow_of_exponent_le hK_gt1.le (by linarith)).trans hK_neg_le
  have hy0_nn : 0 ≤ optGap P f (x 0) := optGap_nonneg P hbdd (x 0)
  have hm1 := mul_le_mul_of_nonneg_left hmax_le (show 0 ≤ 2 * ζs by positivity)
  have hm2 := mul_le_mul_of_nonneg_left hexp_le hy0_nn
  change optGap P f (x K) ≤ _ * S
  linarith [show (2 * ζs * max ((2 * Ds / ξs) ^ ωs * (Real.log 2) ^ (-(ϱs * ωs / (2 * p + ϱs))))
      (2 * (Real.pi ^ 2 / 4) ^ (p / (2 * θ)) * β ^ ((ϱs * ωs) / (2 * p + ϱs)) *
        (2 * Ds / ξs) ^ ((2 * p * ωs) / (2 * p + ϱs))) +
      optGap P f (x 0) * (Real.log 2) ^ (-(ϱs * ωs / (2 * p + ϱs)))) * S =
    2 * ζs * (max ((2 * Ds / ξs) ^ ωs * (Real.log 2) ^ (-(ϱs * ωs / (2 * p + ϱs))))
      (2 * (Real.pi ^ 2 / 4) ^ (p / (2 * θ)) * β ^ ((ϱs * ωs) / (2 * p + ϱs)) *
        (2 * Ds / ξs) ^ ((2 * p * ωs) / (2 * p + ϱs))) * S) +
      optGap P f (x 0) * ((Real.log 2) ^ (-(ϱs * ωs / (2 * p + ϱs))) * S) by ring]

end Papers.arxiv_2406_05637

end
