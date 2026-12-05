module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gayoung An, Jin Woo Jang, Donghyun Lee,
   "Quantitative pointwise estimates of the cooling process for inelastic Boltzmann equation",
   arXiv:2406.15077v2, https://arxiv.org/abs/2406.15077, DOI:
   https://doi.org/10.1007/s10955-025-03494-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.15077/README.md.
-/

public import Papers.arxiv_2406_15077.PlaneAndRieszBounds

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Main Pointwise Estimates (Theorem 1.1), Infinite Cooling Time, and Sub-Cooling `L^∞_2` Bounds

Main pointwise `L^∞` upper bounds (`theorem_1_1`, `\label{L_infty_thm}`), infinite cooling time
(`corollary_1_1`, `\label{Tc_Cor}`), and uniform-in-`t ∈ (0, T_α)` `L^∞_2` decay
(`remark_1_3_weighted_linfty`) for normalized solutions of the spatially homogeneous inelastic
Boltzmann equation for hard spheres (`arXiv:2406.15077v2`), under standard Lean axioms.

## Main declarations

- `ae_gainLI_self_lt_top_of_bounds`, `ae_gainLI_self_lt_top_of_memWeightedLp_top`: a.e. finiteness
  and quantitative upper bounds on the gain lintegral/operator.
- `theorem_1_1_i_ge_zero_of_bounds`, `theorem_1_1_i_ge_zero`, `theorem_1_1_i`, `theorem_1_1_ii`,
  `theorem_1_1`: Theorem 1.1 (`\label{L_infty_thm}`) with uniform-in-`(α, f₀, f)` variants.
- `kineticEnergy_pos_of_memWeightedLp_top`, `corollary_1_1`: Corollary 1.1 (`\label{Tc_Cor}`).
- `remark_1_3_weighted_linfty`: uniform `L^∞_2` control on `(0, α² / (1 - α²))` for `0 < α < 1`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2406_15077

open KineticTransport MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => UnitSphere 3
local notation "μS" => sphereMeasure 3
local notation "preV" => inelasticPreVel
local notation "preVStar" => inelasticPreVelStar
local notation "cPt" => carlemanPoint
local notation "pMeas" => planeMeasure
local notation "gainLI" => inelasticGainLIntegral
local notation "gainOp" => inelasticGainOp
local notation "lossF" => inelasticLossFreq
local notation "collOp" => inelasticCollisionOp
local notation "ofR" => ENNReal.ofReal

/-! ### 1. Main Pointwise Estimates (Theorem 1.1), Cooling Time, and `L^∞_2` on `(0, T_α)` -/

/-- Uniform-constant a.e. gain lintegral and gain operator upper bound for `s > 2`, with constants
`K₁, K₂ > 0` depending strictly on `s, H_max, L_max` (independent of `α, f₀, f`). -/
theorem ae_gainLI_self_lt_top_of_bounds {s H_max L_max : ℝ} (hs : 2 < s) (hL_max : 0 ≤ L_max) :
    ∃ K₁ > 0, ∃ K₂ > 0, ∀ {α : ℝ}, 0 < α → α ≤ 1 → ∀ {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ},
      IsNormalizedInitialDatum f₀ → IsInelasticBoltzmannSolution α f₀ f →
      MemWeightedLp ⊤ s f₀ → weightedLpNorm ⊤ s f₀ ≤ L_max → boltzmannEntropy f₀ ≤ H_max →
      ∀ᵐ v₁ ∂volume, ∀ t ≥ 0,
        gainLI α (fun w ↦ ofR (f t w)) (fun w ↦ ofR (f t w)) v₁ ≤
            ofR (K₁ * (1 + ‖v₁‖)⁻¹ * min ((1 + t) ^ 2) (Real.exp (K₂ * (1 / α ^ 2 - 1) * t))) ∧
          gainOp α (f t) (f t) v₁ ≤
            K₁ * (1 + ‖v₁‖)⁻¹ * min ((1 + t) ^ 2) (Real.exp (K₂ * (1 / α ^ 2 - 1) * t)) := by
  obtain ⟨CE₁, hCE₁, CE₂, _, hE_u⟩ :=
    plane_integral_f_le_of_planeMeasure_null_of_bounds (H_max := H_max) (L_max := L_max) hs hL_max
  obtain ⟨CR₁, hCR₁, CR₂, _, hR_u⟩ :=
    lemma_2_9_global_of_bounds (H_max := H_max) (L₀_max := L_max) hL_max
  let K₁ : ℝ := 4 * CE₁ * CR₁
  let K₂ : ℝ := CE₂ + CR₂
  refine ⟨K₁, by positivity, K₂, by positivity,
    fun {α} hα0 hα1 {f₀ f} h₀ h hf₀_top hL_le hH_le ↦ ?_⟩
  let β := restitutionBeta α
  have hβ_half : 1 / 2 < β := half_lt_restitutionBeta hα0
  have hβ_pos : 0 < β := by linarith
  have hf₀_0 : MemWeightedLp ⊤ 0 f₀ := hf₀_top.mono_exponent (by linarith : (0 : ℝ) ≤ s)
  have hL₀_le : weightedLpNorm ⊤ 0 f₀ ≤ L_max :=
    (weightedLpNorm_mono_exponent (by linarith : (0 : ℝ) ≤ s) hf₀_top).trans hL_le
  have hE {P u : R3} := hE_u hα0 hα1 h₀ h hf₀_top hL_le hH_le (P := P) (u := u)
  have hR := hR_u hα0 hα1 h₀ h hf₀_0 hL₀_le hH_le
  filter_upwards [ae_carlemanPlane_measure_eq_zero hα0
    (null_weightedLpNorm_top_exc hf₀_top)] with v₁ hv₁ t ht
  have hriesz := hR v₁ t ht
  have hplane_ae : ∀ᵐ v ∂volume, (∫⁻ vStar, ofR (f t vStar) ∂pMeas (cPt β v v₁) (v - v₁)) ≤
      ofR (CE₁ * min (1 + t) (Real.exp (CE₂ * (1 / α ^ 2 - 1) * t))) := by
    have hae_ne : ∀ᵐ v : R3 ∂volume, v ≠ v₁ := by
      rw [ae_iff, show {v : R3 | ¬v ≠ v₁} = {v₁} by ext; simp]; exact measure_singleton v₁
    filter_upwards [hv₁, hae_ne] with v hvn hne
    obtain ⟨hint_v, hle_v⟩ := hE (P := cPt β v v₁) (u := v - v₁) (sub_ne_zero.mpr hne) hvn t ht
    rw [← ofReal_integral_eq_lintegral_ofReal hint_v (ae_of_all _ (h.nonneg t ht))]
    exact ENNReal.ofReal_le_ofReal hle_v
  have hcarl := inelasticGainOp_le_carleman_ae hα0 (h.measurable_time_slice t)
    (h.measurable_time_slice t) (h.nonneg t ht) (h.nonneg t ht) v₁
    (mul_nonneg hCE₁.le (le_min (by linarith) (Real.exp_pos _).le)) hplane_ae hriesz.1
  have hr_eq : (∫ v, f t v * ‖v₁ - v‖⁻¹) = ∫ v, f t v * ‖v - v₁‖⁻¹ :=
    integral_congr_ae (ae_of_all _ fun v ↦ by dsimp only; rw [norm_sub_rev])
  rw [hr_eq] at hcarl
  have hβ_le : 1 / β ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos hβ_pos)]; nlinarith
  have hprod_le : (1 / β ^ 2) * (CE₁ * min (1 + t) (Real.exp (CE₂ * (1 / α ^ 2 - 1) * t))) *
      (∫ v, f t v * ‖v - v₁‖⁻¹) ≤
      K₁ * (1 + ‖v₁‖)⁻¹ * min ((1 + t) ^ 2) (Real.exp (K₂ * (1 / α ^ 2 - 1) * t)) := by
    have hE_nn : 0 ≤ CE₁ * min (1 + t) (Real.exp (CE₂ * (1 / α ^ 2 - 1) * t)) :=
      mul_nonneg hCE₁.le (le_min (by linarith) (Real.exp_pos _).le)
    have hstep : (1 / β ^ 2) * (CE₁ * min (1 + t) (Real.exp (CE₂ * (1 / α ^ 2 - 1) * t))) *
        (∫ v, f t v * ‖v - v₁‖⁻¹) ≤
        (1 / β ^ 2) * (CE₁ * min (1 + t) (Real.exp (CE₂ * (1 / α ^ 2 - 1) * t))) *
          (CR₁ * (1 + ‖v₁‖)⁻¹ * min (1 + t) (Real.exp (CR₂ * (1 / α ^ 2 - 1) * t))) :=
      mul_le_mul_of_nonneg_left (hr_eq ▸ hriesz.2) (mul_nonneg (by positivity) hE_nn)
    have hmin_poly : min (1 + t) (Real.exp (CE₂ * (1 / α ^ 2 - 1) * t)) *
        min (1 + t) (Real.exp (CR₂ * (1 / α ^ 2 - 1) * t)) ≤ (1 + t) ^ 2 := by
      calc min (1 + t) (Real.exp (CE₂ * (1 / α ^ 2 - 1) * t)) *
              min (1 + t) (Real.exp (CR₂ * (1 / α ^ 2 - 1) * t))
          ≤ (1 + t) * (1 + t) := mul_le_mul (min_le_left _ _) (min_le_left _ _)
              (le_min (by linarith : (0 : ℝ) ≤ 1 + t) (Real.exp_pos _).le) (by linarith)
        _ = (1 + t) ^ 2 := by ring
    have hmin_exp : min (1 + t) (Real.exp (CE₂ * (1 / α ^ 2 - 1) * t)) *
        min (1 + t) (Real.exp (CR₂ * (1 / α ^ 2 - 1) * t)) ≤
        Real.exp (K₂ * (1 / α ^ 2 - 1) * t) := by
      calc min (1 + t) (Real.exp (CE₂ * (1 / α ^ 2 - 1) * t)) *
              min (1 + t) (Real.exp (CR₂ * (1 / α ^ 2 - 1) * t))
          ≤ Real.exp (CE₂ * (1 / α ^ 2 - 1) * t) * Real.exp (CR₂ * (1 / α ^ 2 - 1) * t) :=
            mul_le_mul (min_le_right _ _) (min_le_right _ _)
              (le_min (by linarith : (0 : ℝ) ≤ 1 + t) (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (K₂ * (1 / α ^ 2 - 1) * t) := by
            rw [← Real.exp_add]; congr 1; dsimp only [K₂]; ring
    have hm_le := le_min hmin_poly hmin_exp
    have hm1 : (1 / β ^ 2) * (CE₁ * min (1 + t) (Real.exp (CE₂ * (1 / α ^ 2 - 1) * t))) *
        (CR₁ * (1 + ‖v₁‖)⁻¹ * min (1 + t) (Real.exp (CR₂ * (1 / α ^ 2 - 1) * t))) ≤
        4 * (CE₁ * min (1 + t) (Real.exp (CE₂ * (1 / α ^ 2 - 1) * t))) *
          (CR₁ * (1 + ‖v₁‖)⁻¹ * min (1 + t) (Real.exp (CR₂ * (1 / α ^ 2 - 1) * t))) := by
      rw [mul_assoc (1 / β ^ 2), mul_assoc 4]
      exact mul_le_mul_of_nonneg_right hβ_le
        (mul_nonneg hE_nn (mul_nonneg (mul_nonneg hCR₁.le
          (inv_nonneg.mpr (by linarith [norm_nonneg v₁])))
          (le_min (by linarith : (0 : ℝ) ≤ 1 + t) (Real.exp_pos _).le)))
    have hrew : 4 * (CE₁ * min (1 + t) (Real.exp (CE₂ * (1 / α ^ 2 - 1) * t))) *
        (CR₁ * (1 + ‖v₁‖)⁻¹ * min (1 + t) (Real.exp (CR₂ * (1 / α ^ 2 - 1) * t))) =
        K₁ * (1 + ‖v₁‖)⁻¹ * (min (1 + t) (Real.exp (CE₂ * (1 / α ^ 2 - 1) * t)) *
          min (1 + t) (Real.exp (CR₂ * (1 / α ^ 2 - 1) * t))) := by
      dsimp only [K₁]; ring
    exact hstep.trans (hm1.trans (hrew ▸ mul_le_mul_of_nonneg_left hm_le (by positivity)))
  exact ⟨hcarl.1.trans (ENNReal.ofReal_le_ofReal hprod_le), hcarl.2.trans hprod_le⟩

/-- For `s > 2` and `f₀ ∈ L^∞_s(ℝ³)`, almost every `v₁ ∈ ℝ³` has `gainLI α (f t) (f t) v₁ < ⊤`
for all `t ≥ 0` together with explicit Carleman upper bounds. -/
theorem ae_gainLI_self_lt_top_of_memWeightedLp_top {α s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hs : 2 < s) {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f) (hf₀_top : MemWeightedLp ⊤ s f₀) :
    ∃ K₁ > 0, ∃ K₂ > 0, ∀ᵐ v₁ ∂volume, ∀ t ≥ 0,
      gainLI α (fun w ↦ ofR (f t w)) (fun w ↦ ofR (f t w)) v₁ ≤
          ofR (K₁ * (1 + ‖v₁‖)⁻¹ * min ((1 + t) ^ 2) (Real.exp (K₂ * (1 / α ^ 2 - 1) * t))) ∧
        gainOp α (f t) (f t) v₁ ≤
          K₁ * (1 + ‖v₁‖)⁻¹ * min ((1 + t) ^ 2) (Real.exp (K₂ * (1 / α ^ 2 - 1) * t)) :=
  let ⟨K₁, hK₁, K₂, hK₂, hmain⟩ := ae_gainLI_self_lt_top_of_bounds
    (H_max := boltzmannEntropy f₀) (L_max := weightedLpNorm ⊤ s f₀) hs
    (weightedLpNorm_nonneg ⊤ s f₀)
  ⟨K₁, hK₁, K₂, hK₂, hmain hα0 hα1 h₀ h hf₀_top le_rfl le_rfl⟩

/-- **Uniform-constant Theorem 1.1-(i)** (`\label{L_infty_thm}` part (i), all `t ≥ 0`):
provides constants `C₁, C₂ > 0` depending strictly on `s, H_max, L_max` (independent of
`α ∈ (0, 1]`, `f₀`, and `f`). -/
theorem theorem_1_1_i_ge_zero_of_bounds {s H_max L_max : ℝ} (hs : 2 < s) (hL_max : 0 ≤ L_max) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {α : ℝ}, 0 < α → α ≤ 1 → ∀ {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ},
      IsNormalizedInitialDatum f₀ → IsInelasticBoltzmannSolution α f₀ f →
      MemWeightedLp ⊤ s f₀ → weightedLpNorm ⊤ s f₀ ≤ L_max → boltzmannEntropy f₀ ≤ H_max →
      ∀ᵐ v ∂volume, ∀ t ≥ 0,
        f t v ≤ C₁ * min ((1 + t) ^ 3 / (1 + ‖v‖))
          (Real.exp (C₂ * (1 / α ^ 2 - 1) * t) / (1 + ‖v‖) ^ 2) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hloss_u⟩ :=
    inelasticLossFreq_lower_bound_of_entropy_le (H_max := H_max)
  obtain ⟨K₁, hK₁, K₂, hK₂, hgain_u⟩ :=
    ae_gainLI_self_lt_top_of_bounds (H_max := H_max) (L_max := L_max) hs hL_max
  let C₁ : ℝ := 2 * L_max + K₁ + K₁ / c₁ + 1
  let C₂ : ℝ := K₂ + c₂
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁_pos, C₂, by positivity,
    fun {α} hα0 hα1 {f₀ f} h₀ h hf₀_top hL_le hH_le ↦ ?_⟩
  have hH₀ : Integrable (fun v ↦ f₀ v * Real.log (f₀ v)) volume :=
    (integrable_mul_log_of_memWeightedLp_top h₀.measurable h₀.nonneg h₀.memWeightedLp_one_two
      (hf₀_top.mono_exponent (by linarith : (0 : ℝ) ≤ s))).1
  have hloss := hloss_u hα0 hα1 h₀ h hH₀ hH_le
  have hgain_ae := hgain_u hα0 hα1 h₀ h hf₀_top hL_le hH_le
  filter_upwards [ae_abs_le_weightedLpNorm_top_mul hf₀_top, hgain_ae] with v hv_init hv_gain t ht
  have hf₀_sq : f₀ v ≤ 2 * L_max / (1 + ‖v‖) ^ 2 := by
    have h1 := ((le_abs_self (f₀ v)).trans hv_init).trans
      (mul_le_mul_of_nonneg_left (rpow_neg_le_two_div_sq hs v) (weightedLpNorm_nonneg ⊤ s f₀))
    have h2 : weightedLpNorm ⊤ s f₀ * (2 / (1 + ‖v‖) ^ 2) ≤ 2 * L_max / (1 + ‖v‖) ^ 2 :=
      (mul_le_mul_of_nonneg_right hL_le (by positivity)).trans_eq (by ring)
    exact h1.trans h2
  have hf₀_lin : f₀ v ≤ 2 * L_max / (1 + ‖v‖) := by
    refine hf₀_sq.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    have : 0 ≤ ‖v‖ := norm_nonneg v; nlinarith
  have hpoly : f t v ≤ C₁ * ((1 + t) ^ 3 / (1 + ‖v‖)) := by
    obtain ⟨hg, hl, hm⟩ := h.mild_eq t ht v
    have hG_le : (∫ τ in (0 : ℝ)..t, collOp α (f τ) (f τ) v) ≤
        ∫ τ in (0 : ℝ)..t, gainOp α (f τ) (f τ) v := by
      rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
      refine setIntegral_mono_on (hg.sub hl |>.mono_set Ioc_subset_Icc_self |>.congr_fun
        (fun τ _ ↦ by dsimp only [Pi.sub_apply]; rw [inelasticCollisionOp_def]; ring)
        measurableSet_Ioc) (hg.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun τ hτ ↦ ?_
      rw [inelasticCollisionOp_def]
      linarith [mul_nonneg (inelasticLossFreq_nonneg (h.nonneg τ hτ.1.le) v)
        (h.nonneg τ hτ.1.le v)]
    have hG_int_le : (∫ τ in (0 : ℝ)..t, gainOp α (f τ) (f τ) v) ≤
        K₁ * (1 + ‖v‖)⁻¹ * (1 + t) ^ 2 * t := by
      rw [intervalIntegral.integral_of_le ht]
      refine (setIntegral_mono_on (hg.mono_set Ioc_subset_Icc_self)
        (integrableOn_const (C := K₁ * (1 + ‖v‖)⁻¹ * (1 + t) ^ 2)
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ioc fun τ hτ ↦ ?_).trans_eq ?_
      · refine (hv_gain τ hτ.1.le).2.trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
          (pow_le_pow_left₀ (by linarith [hτ.1.le]) (by linarith [hτ.2]) 2))
          (mul_nonneg hK₁.le (inv_nonneg.mpr (by linarith [norm_nonneg v]))))
      · rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht,
          smul_eq_mul]; ring
    have h_t3 : K₁ * (1 + ‖v‖)⁻¹ * (1 + t) ^ 2 * t ≤ K₁ * ((1 + t) ^ 3 / (1 + ‖v‖)) := by
      have ht_le : t ≤ 1 + t := by linarith
      calc K₁ * (1 + ‖v‖)⁻¹ * (1 + t) ^ 2 * t
          ≤ K₁ * (1 + ‖v‖)⁻¹ * (1 + t) ^ 2 * (1 + t) :=
            mul_le_mul_of_nonneg_left ht_le (by positivity)
        _ = K₁ * ((1 + t) ^ 3 / (1 + ‖v‖)) := by rw [div_eq_mul_inv]; ring
    have hf₀_t3 : f₀ v ≤ 2 * L_max * ((1 + t) ^ 3 / (1 + ‖v‖)) := by
      calc f₀ v ≤ 2 * L_max / (1 + ‖v‖) := hf₀_lin
        _ = 2 * L_max * (1 / (1 + ‖v‖)) := by ring
        _ ≤ 2 * L_max * ((1 + t) ^ 3 / (1 + ‖v‖)) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (one_le_pow₀ (by linarith)) (by positivity))
            (by positivity)
    have hC_ge : 2 * L_max + K₁ ≤ C₁ := by
      dsimp only [C₁]; linarith [show 0 ≤ K₁ / c₁ by positivity]
    calc f t v ≤ f₀ v + ∫ τ in (0 : ℝ)..t, gainOp α (f τ) (f τ) v := by linarith
      _ ≤ (2 * L_max + K₁) * ((1 + t) ^ 3 / (1 + ‖v‖)) := by linarith
      _ ≤ C₁ * ((1 + t) ^ 3 / (1 + ‖v‖)) := mul_le_mul_of_nonneg_right hC_ge (by positivity)
  have hexp : f t v ≤ C₁ * (Real.exp (C₂ * (1 / α ^ 2 - 1) * t) / (1 + ‖v‖) ^ 2) := by
    let y : ℝ → ℝ := fun τ ↦ f τ v
    let G : ℝ → ℝ := fun τ ↦ collOp α (f τ) (f τ) v
    let h₁ : ℝ → ℝ := fun τ ↦ c₁ * Real.exp (-c₂ * (1 / α ^ 2 - 1) * τ) * (1 + ‖v‖)
    let h₂ : ℝ → ℝ := fun τ ↦ gainOp α (f τ) (f τ) v
    have hG_int : IntegrableOn G (Icc 0 t) volume := by
      obtain ⟨hg, hl, _⟩ := h.mild_eq t ht v
      exact (hg.sub hl).congr_fun (fun τ _ ↦ by
        dsimp only [Pi.sub_apply, G]; rw [inelasticCollisionOp_def]; ring) measurableSet_Icc
    have hy_eq : ∀ τ ∈ Icc 0 t, y τ = y 0 + ∫ s in (0 : ℝ)..τ, G s := fun τ hτ ↦ by
      dsimp only [y, G]; rw [h.init]; exact (h.mild_eq τ hτ.1 v).2.2
    have hh₁_cont : ContinuousOn h₁ (Icc 0 t) :=
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).mul continuous_const).continuousOn
    have hh₁_nn : ∀ τ ∈ Icc 0 t, 0 ≤ h₁ τ := fun _ _ ↦ by dsimp only [h₁]; positivity
    have hineq : ∀ᵐ τ ∂volume.restrict (Icc 0 t), G τ + h₁ τ * y τ ≤ h₂ τ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      dsimp only [G, h₂, y]
      rw [inelasticCollisionOp_def]
      have hl_ge := (le_max_right _ _).trans (hloss τ hτ.1 v)
      nlinarith [mul_le_mul_of_nonneg_right hl_ge (h.nonneg τ hτ.1 v)]
    have hα_nn : 0 ≤ 1 / α ^ 2 - 1 :=
      sub_nonneg.mpr ((one_le_div (sq_pos_of_pos hα0)).mpr (by nlinarith))
    let E : ℝ := Real.exp (C₂ * (1 / α ^ 2 - 1) * t)
    have hE_ge : 1 ≤ E := Real.one_le_exp (mul_nonneg (mul_nonneg (by positivity) hα_nn) ht)
    let M : ℝ := (K₁ / c₁) * (E / (1 + ‖v‖) ^ 2)
    have hM_nn : 0 ≤ M := by positivity
    have hbd : ∀ᵐ τ ∂volume.restrict (Icc 0 t), h₂ τ ≤ M * h₁ τ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      have h1 := (hv_gain τ hτ.1).2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _)
        (by positivity))
      have hexp_le : Real.exp (K₂ * (1 / α ^ 2 - 1) * τ) ≤
          E * Real.exp (-c₂ * (1 / α ^ 2 - 1) * τ) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hk : K₂ * (1 / α ^ 2 - 1) * τ ≤ K₂ * (1 / α ^ 2 - 1) * t :=
          mul_le_mul_of_nonneg_left hτ.2 (mul_nonneg hK₂.le hα_nn)
        have hc : 0 ≤ c₂ * (1 / α ^ 2 - 1) * (t - τ) :=
          mul_nonneg (mul_nonneg hc₂.le hα_nn) (sub_nonneg.mpr hτ.2)
        dsimp only [C₂]; linarith
      have hprod : K₁ * (1 + ‖v‖)⁻¹ * Real.exp (K₂ * (1 / α ^ 2 - 1) * τ) ≤
          K₁ * (1 + ‖v‖)⁻¹ * (E * Real.exp (-c₂ * (1 / α ^ 2 - 1) * τ)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      have heq_M : K₁ * (1 + ‖v‖)⁻¹ * (E * Real.exp (-c₂ * (1 / α ^ 2 - 1) * τ)) = M * h₁ τ := by
        dsimp only [M, h₁]; field_simp [hc₁.ne', show (1 + ‖v‖) ≠ 0 by positivity]
      exact h1.trans (hprod.trans_eq heq_M)
    have hgron := gronwall_le_const_add_init_of_integral_ineq ht hM_nn (h.nonneg 0 le_rfl v)
      hG_int hy_eq hh₁_cont hh₁_nn hineq hbd
    change f t v ≤ M + f 0 v at hgron
    rw [h.init] at hgron
    have hf₀_exp : f₀ v ≤ 2 * L_max * (E / (1 + ‖v‖) ^ 2) := by
      calc f₀ v ≤ 2 * L_max * (1 / (1 + ‖v‖) ^ 2) := by rw [mul_one_div]; exact hf₀_sq
        _ ≤ 2 * L_max * (E / (1 + ‖v‖) ^ 2) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hE_ge (by positivity))
            (by positivity)
    have hC_ge : 2 * L_max + K₁ / c₁ ≤ C₁ := by dsimp only [C₁]; linarith [hK₁.le]
    calc f t v ≤ (2 * L_max + K₁ / c₁) * (E / (1 + ‖v‖) ^ 2) := by
          dsimp only [M] at hgron; linarith
      _ ≤ C₁ * (E / (1 + ‖v‖) ^ 2) := mul_le_mul_of_nonneg_right hC_ge (by positivity)
  exact (le_min hpoly hexp).trans_eq (mul_min_of_nonneg _ _ hC₁_pos.le).symm

/-- **Theorem 1.1-(i)** (`\label{L_infty_thm}` part (i), all `t ≥ 0`). -/
theorem theorem_1_1_i_ge_zero {α s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hs : 2 < s)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f) (hf₀_top : MemWeightedLp ⊤ s f₀) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ᵐ v ∂volume, ∀ t ≥ 0,
      f t v ≤ C₁ * min ((1 + t) ^ 3 / (1 + ‖v‖))
        (Real.exp (C₂ * (1 / α ^ 2 - 1) * t) / (1 + ‖v‖) ^ 2) :=
  let ⟨C₁, hC₁, C₂, hC₂, hmain⟩ := theorem_1_1_i_ge_zero_of_bounds
    (H_max := boltzmannEntropy f₀) (L_max := weightedLpNorm ⊤ s f₀) hs
    (weightedLpNorm_nonneg ⊤ s f₀)
  ⟨C₁, hC₁, C₂, hC₂, hmain hα0 hα1 h₀ h hf₀_top le_rfl le_rfl⟩

/-- **Theorem 1.1-(i)** (`\label{L_infty_thm}` part (i)). -/
theorem theorem_1_1_i {α s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hs : 2 < s)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f) (hf₀_top : MemWeightedLp ⊤ s f₀) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ᵐ v ∂volume, ∀ t > 0,
      f t v ≤ C₁ * min ((1 + t) ^ 3 / (1 + ‖v‖))
        (Real.exp (C₂ * (1 / α ^ 2 - 1) * t) / (1 + ‖v‖) ^ 2) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hmain⟩ := theorem_1_1_i_ge_zero hα0 hα1 hs h₀ h hf₀_top
  exact ⟨C₁, hC₁, C₂, hC₂, hmain.mono fun v hv t ht ↦ hv t ht.le⟩

/-- **Theorem 1.1-(ii)** (`\label{L_infty_thm}` part (ii)). -/
theorem theorem_1_1_ii {α s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hs : 2 < s)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f) (hf₀_top : MemWeightedLp ⊤ s f₀) :
    ∃ C₃ > 0, ∃ C₂ > 0, ∀ᵐ v ∂volume, v ≠ 0 → ∀ t > 0,
      f t v ≤ C₃ * min ((1 + t) / ‖v‖ ^ 2)
        (Real.exp (C₂ * (1 / α ^ 2 - 1) * t) / (1 + ‖v‖) ^ 2) := by
  obtain ⟨CE₁, hCE₁, CE₂, _, hE⟩ :=
    plane_integral_f_le_of_planeMeasure_null hα0 hα1 hs h₀ h hf₀_top
  obtain ⟨CR₁, hCR₁, h_away⟩ :=
    lemma_2_9_away_zero hα0 h₀ h (hf₀_top.mono_exponent (by linarith : (0 : ℝ) ≤ s))
  obtain ⟨C₁, hC₁, C₂, hC₂, h_i⟩ := theorem_1_1_i hα0 hα1 hs h₀ h hf₀_top
  let β := restitutionBeta α
  have hβ_half : 1 / 2 < β := half_lt_restitutionBeta hα0
  have hβ_pos : 0 < β := by linarith
  have hβ_le : 1 / β ^ 2 ≤ 4 := by rw [div_le_iff₀ (sq_pos_of_pos hβ_pos)]; nlinarith
  let L₀ : ℝ := weightedLpNorm ⊤ s f₀
  let K₃ : ℝ := 4 * CE₁ * CR₁
  let C₃ : ℝ := max (L₀ + K₃ / Real.pi) C₁
  have hC₃_pos : 0 < C₃ := lt_of_lt_of_le hC₁ (le_max_right _ _)
  refine ⟨C₃, hC₃_pos, C₂, hC₂, ?_⟩
  filter_upwards [ae_abs_le_weightedLpNorm_top_mul hf₀_top, ae_carlemanPlane_measure_eq_zero hα0
    (null_weightedLpNorm_top_exc hf₀_top), h_i] with v hv_init hv_plane hv_i hv0 t ht
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hae_ne : ∀ᵐ w : R3 ∂volume, w ≠ v := by
    rw [ae_iff, show {w : R3 | ¬w ≠ v} = {v} by ext; simp]; exact measure_singleton v
  have hpoly : f t v ≤ C₃ * ((1 + t) / ‖v‖ ^ 2) := by
    let y : ℝ → ℝ := fun τ ↦ f τ v
    let G : ℝ → ℝ := fun τ ↦ collOp α (f τ) (f τ) v
    let h₁ : ℝ → ℝ := fun _ ↦ Real.pi * ‖v‖
    let h₂ : ℝ → ℝ := fun τ ↦ gainOp α (f τ) (f τ) v
    have hG_int : IntegrableOn G (Icc 0 t) volume := by
      obtain ⟨hg, hl, _⟩ := h.mild_eq t ht.le v
      exact (hg.sub hl).congr_fun (fun τ _ ↦ by
        dsimp only [Pi.sub_apply, G]; rw [inelasticCollisionOp_def]; ring) measurableSet_Icc
    have hy_eq : ∀ τ ∈ Icc 0 t, y τ = y 0 + ∫ s in (0 : ℝ)..τ, G s := fun τ hτ ↦ by
      dsimp only [y, G]; rw [h.init]; exact (h.mild_eq τ hτ.1 v).2.2
    have hh₁_cont : ContinuousOn h₁ (Icc 0 t) := continuousOn_const
    have hh₁_nn : ∀ τ ∈ Icc 0 t, 0 ≤ h₁ τ := fun _ _ ↦ by dsimp only [h₁]; positivity
    have hineq : ∀ᵐ τ ∂volume.restrict (Icc 0 t), G τ + h₁ τ * y τ ≤ h₂ τ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      dsimp only [G, h₂, y]; rw [inelasticCollisionOp_def]
      have h_int1 : Integrable (fun w ↦ (1 + ‖w‖) * f τ w) volume :=
        ((h.integrable hτ.1).add (h.integrable_mul_norm hτ.1)).congr
          (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring)
      have hl_ge : h₁ τ ≤ lossF (f τ) v := pi_mul_norm_le_inelasticLossFreq
        (h.measurable_time_slice τ) (h.nonneg τ hτ.1) (h.integral_eq_one h₀ hτ.1)
        (h.integral_mul_coord_eq_zero h₀ hτ.1) h_int1 v
      nlinarith [mul_le_mul_of_nonneg_right hl_ge (h.nonneg τ hτ.1 v)]
    let M : ℝ := (K₃ / Real.pi) * ((1 + t) / ‖v‖ ^ 2)
    have hM_nn : 0 ≤ M := by positivity
    have hbd : ∀ᵐ τ ∂volume.restrict (Icc 0 t), h₂ τ ≤ M * h₁ τ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      have hriesz_τ := h_away hv0 τ hτ.1
      have hplane_τ : ∀ᵐ w ∂volume, (∫⁻ vStar, ofR (f τ vStar)
          ∂pMeas (cPt β w v) (w - v)) ≤ ofR (CE₁ * (1 + t)) := by
        filter_upwards [hv_plane, hae_ne] with w hwn hne
        obtain ⟨hint_w, hle_w⟩ := hE (sub_ne_zero.mpr hne) hwn τ hτ.1
        rw [← ofReal_integral_eq_lintegral_ofReal hint_w (ae_of_all _ (h.nonneg τ hτ.1))]
        exact ENNReal.ofReal_le_ofReal (hle_w.trans (mul_le_mul_of_nonneg_left
          ((min_le_left _ _).trans (by linarith [hτ.2])) hCE₁.le))
      have hcarl := (inelasticGainOp_le_carleman_ae hα0 (h.measurable_time_slice τ)
        (h.measurable_time_slice τ) (h.nonneg τ hτ.1) (h.nonneg τ hτ.1) v
        (mul_nonneg hCE₁.le (by linarith)) hplane_τ hriesz_τ.1).2
      have hm1 : (1 / β ^ 2) * (CE₁ * (1 + t)) * (∫ w, f τ w * ‖v - w‖⁻¹) ≤
          4 * (CE₁ * (1 + t)) * (CR₁ * ‖v‖⁻¹) := by
        have h1 : (1 / β ^ 2) * (CE₁ * (1 + t)) * (∫ w, f τ w * ‖v - w‖⁻¹) ≤
            (1 / β ^ 2) * (CE₁ * (1 + t)) * (CR₁ * ‖v‖⁻¹) :=
          mul_le_mul_of_nonneg_left hriesz_τ.2
            (mul_nonneg (by positivity) (mul_nonneg hCE₁.le (by linarith)))
        have h2 : (1 / β ^ 2) * (CE₁ * (1 + t)) * (CR₁ * ‖v‖⁻¹) ≤
            4 * (CE₁ * (1 + t)) * (CR₁ * ‖v‖⁻¹) := by
          rw [mul_assoc (1 / β ^ 2), mul_assoc 4]
          exact mul_le_mul_of_nonneg_right hβ_le
            (mul_nonneg (mul_nonneg hCE₁.le (by linarith))
              (mul_nonneg hCR₁.le (inv_nonneg.mpr hv_pos.le)))
        exact h1.trans h2
      have heq_M : 4 * (CE₁ * (1 + t)) * (CR₁ * ‖v‖⁻¹) = M * h₁ τ := by
        dsimp only [M, K₃, h₁]; field_simp [Real.pi_pos.ne', hv_pos.ne']
      exact hcarl.trans (hm1.trans_eq heq_M)
    have hgron := gronwall_le_const_add_init_of_integral_ineq ht.le hM_nn (h.nonneg 0 le_rfl v)
      hG_int hy_eq hh₁_cont hh₁_nn hineq hbd
    change f t v ≤ M + f 0 v at hgron; rw [h.init] at hgron
    have hf₀_le : f₀ v ≤ L₀ * ((1 + t) / ‖v‖ ^ 2) := by
      have hL0 : 0 ≤ L₀ := weightedLpNorm_nonneg ⊤ s f₀
      have hrpow : (1 + ‖v‖ ^ 2) ^ (-s / 2) ≤ (‖v‖ ^ 2)⁻¹ := by
        have h1 : (1 + ‖v‖ ^ 2) ^ (-s / 2) ≤ (1 + ‖v‖ ^ 2) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖v‖]) (by linarith)
        rw [Real.rpow_neg_one] at h1
        exact h1.trans (inv_anti₀ (sq_pos_of_pos hv_pos) (by linarith))
      have h_init := ((le_abs_self (f₀ v)).trans hv_init).trans
        (mul_le_mul_of_nonneg_left hrpow hL0)
      calc f₀ v ≤ L₀ * (‖v‖ ^ 2)⁻¹ := h_init
        _ = L₀ * (1 / ‖v‖ ^ 2) := by rw [one_div]
        _ ≤ L₀ * ((1 + t) / ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith) (sq_nonneg ‖v‖)) hL0
    have hC_ge : L₀ + K₃ / Real.pi ≤ C₃ := le_max_left _ _
    calc f t v ≤ (L₀ + K₃ / Real.pi) * ((1 + t) / ‖v‖ ^ 2) := by
          dsimp only [M] at hgron; linarith
      _ ≤ C₃ * ((1 + t) / ‖v‖ ^ 2) := mul_le_mul_of_nonneg_right hC_ge (by positivity)
  have hexp : f t v ≤ C₃ * (Real.exp (C₂ * (1 / α ^ 2 - 1) * t) / (1 + ‖v‖) ^ 2) :=
    (hv_i t ht).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁.le |>.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  exact (le_min hpoly hexp).trans_eq (mul_min_of_nonneg _ _ hC₃_pos.le).symm

/-- **Theorem 1.1** (`\label{L_infty_thm}`): combined global and away-from-origin pointwise upper
bounds for `IsInelasticBoltzmannSolution` with normalized initial datum `f₀ ∈ L^∞_s` (`s > 2`). -/
theorem theorem_1_1 {α s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hs : 2 < s)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f) (hf₀_top : MemWeightedLp ⊤ s f₀) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
      (∀ᵐ v ∂volume, ∀ t > 0, f t v ≤ C₁ * min ((1 + t) ^ 3 / (1 + ‖v‖))
        (Real.exp (C₂ * (1 / α ^ 2 - 1) * t) / (1 + ‖v‖) ^ 2)) ∧
      (∀ᵐ v ∂volume, v ≠ 0 → ∀ t > 0, f t v ≤ C₃ * min ((1 + t) / ‖v‖ ^ 2)
        (Real.exp (C₂ * (1 / α ^ 2 - 1) * t) / (1 + ‖v‖) ^ 2)) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, h_i⟩ := theorem_1_1_i hα0 hα1 hs h₀ h hf₀_top
  obtain ⟨C₃, hC₃, C₂', _, h_ii⟩ := theorem_1_1_ii hα0 hα1 hs h₀ h hf₀_top
  -- Note: `theorem_1_1_ii` uses the exact same `C₂` witness from `theorem_1_1_i`, or we combine
  -- via `max C₂ C₂'`.
  let C₂m := max C₂ C₂'
  have hα_sub : 0 ≤ 1 / α ^ 2 - 1 :=
    sub_nonneg.mpr ((one_le_div (sq_pos_of_pos hα0)).mpr (by nlinarith))
  refine ⟨C₁, hC₁, C₂m, lt_of_lt_of_le hC₂ (le_max_left _ _), C₃, hC₃,
    h_i.mono fun v hv t ht ↦ (hv t ht).trans (mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₂ C₂') hα_sub)
          ht.le)) (by positivity))) hC₁.le),
    h_ii.mono fun v hv hv0 t ht ↦ (hv hv0 t ht).trans (mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C₂ C₂') hα_sub)
          ht.le)) (by positivity))) hC₃.le)⟩

/-- Strict positivity of kinetic energy `0 < kineticEnergy f t` for all `t > 0` under
`f₀ ∈ L^∞_s` (`s > 2`). -/
theorem kineticEnergy_pos_of_memWeightedLp_top {α s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hs : 2 < s) {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f) (hf₀_top : MemWeightedLp ⊤ s f₀) :
    ∀ t > 0, 0 < kineticEnergy f t := by
  obtain ⟨C₁, hC₁, _, _, h_i⟩ := theorem_1_1_i hα0 hα1 hs h₀ h hf₀_top
  intro t ht
  by_contra hle; rw [not_lt] at hle
  let A : ℝ := C₁ * (1 + t) ^ 3 * (4 * Real.pi / 3) + 1
  have hA_ge : 1 ≤ A := by
    have := Real.pi_pos
    have h0 : 0 ≤ C₁ * (1 + t) ^ 3 * (4 * Real.pi / 3) := by positivity
    dsimp only [A]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt A
  have hn1 : (1 : ℝ) < n := hA_ge.trans_lt hn
  let r : ℝ := (n : ℝ)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by linarith)
  have hr_le : r ≤ 1 := inv_le_one_of_one_le₀ hn1.le
  have hAr_lt : A * r ^ 3 < 1 := by
    have hr3 : r ^ 3 ≤ r := by nlinarith [sq_nonneg r]
    calc A * r ^ 3 ≤ A * r := mul_le_mul_of_nonneg_left hr3 (by linarith)
      _ = A / n := by dsimp only [r]; rw [div_eq_mul_inv]
      _ < 1 := (div_lt_one (by linarith)).mpr hn
  have hcompl_zero : (∫ v in (ball (0 : R3) r)ᶜ, f t v) = 0 := by
    have h1 : r ^ 2 * ∫ v in (ball (0 : R3) r)ᶜ, f t v ≤
        ∫ v in (ball (0 : R3) r)ᶜ, f t v * ‖v‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((h.integrable ht.le).const_mul (r ^ 2)).integrableOn
        (h.integrable_mul_norm_sq ht.le).integrableOn measurableSet_ball.compl fun v hv ↦ ?_
      rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hv
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hv 2) (h.nonneg t ht.le v)
    have h2 : (∫ v in (ball (0 : R3) r)ᶜ, f t v * ‖v‖ ^ 2) ≤ kineticEnergy f t := by
      rw [kineticEnergy_def]
      exact setIntegral_le_integral (h.integrable_mul_norm_sq ht.le)
        (ae_of_all _ fun v ↦ mul_nonneg (h.nonneg t ht.le v) (sq_nonneg ‖v‖))
    have hnn : 0 ≤ ∫ v in (ball (0 : R3) r)ᶜ, f t v :=
      setIntegral_nonneg measurableSet_ball.compl fun v _ ↦ h.nonneg t ht.le v
    have hmul_le : r ^ 2 * ∫ v in (ball (0 : R3) r)ᶜ, f t v ≤ 0 := by linarith
    exact le_antisymm
      (le_of_mul_le_mul_left (by rw [mul_zero]; exact hmul_le) (sq_pos_of_pos hr_pos)) hnn
  have hball_lt : (∫ v in ball (0 : R3) r, f t v) < 1 := by
    have hfin : volume (ball (0 : R3) r) < ⊤ := measure_ball_lt_top
    have hae : ∀ᵐ v ∂volume.restrict (ball (0 : R3) r), f t v ≤ C₁ * (1 + t) ^ 3 := by
      filter_upwards [ae_restrict_of_ae h_i] with v hv
      refine (hv t ht).trans (mul_le_mul_of_nonneg_left ?_ hC₁.le)
      exact (min_le_left _ _).trans (div_le_self (by positivity) (by linarith [norm_nonneg v]))
    have hmono := setIntegral_mono_ae_restrict (h.integrable ht.le).integrableOn
      (integrableOn_const hfin.ne) hae
    rw [setIntegral_const, Measure.real, EuclideanSpace.volume_ball_fin_three,
      ← ENNReal.ofReal_pow hr_pos.le, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm] at hmono
    calc (∫ v in ball (0 : R3) r, f t v) ≤
          C₁ * (1 + t) ^ 3 * (r ^ 3 * (Real.pi * 4 / 3)) := hmono
      _ = C₁ * (1 + t) ^ 3 * (4 * Real.pi / 3 * r ^ 3) := by ring
      _ ≤ A * r ^ 3 := by dsimp only [A]; nlinarith [pow_pos hr_pos 3]
      _ < 1 := hAr_lt
  have htot := setIntegral_union (s := ball (0 : R3) r) (t := (ball (0 : R3) r)ᶜ)
    disjoint_compl_right measurableSet_ball.compl (h.integrable ht.le).integrableOn
    (h.integrable ht.le).integrableOn
  rw [union_compl_self, setIntegral_univ, h.integral_eq_one h₀ ht.le, hcompl_zero, add_zero] at htot
  linarith

/-- **Corollary 1.1** (`\label{Tc_Cor}`): for `0 < α ≤ 1`, normalized initial datum `f₀ ∈ L^∞_s`
(`s > 2`), the cooling time `coolingTime f` of any `IsInelasticBoltzmannSolution α f₀ f` is `⊤`. -/
theorem corollary_1_1 {α s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hs : 2 < s)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f) (hf₀_top : MemWeightedLp ⊤ s f₀) :
    coolingTime f = ⊤ :=
  coolingTime_eq_top_of_pos (kineticEnergy_pos_of_memWeightedLp_top hα0 hα1 hs h₀ h hf₀_top)

/-- **Remark 1.3** (`L^∞_2` bound on `(0, T_α)`): for `0 < α < 1` and
`T_α = α ^ 2 / (1 - α ^ 2)`, `f t ∈ L^∞_2` uniformly for all `0 < t < T_α`. -/
theorem remark_1_3_weighted_linfty {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 2 < s)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f) (hf₀_top : MemWeightedLp ⊤ s f₀) :
    ∃ Cbar > 0, ∀ t ∈ Ioo (0 : ℝ) (α ^ 2 / (1 - α ^ 2)),
      (∀ᵐ v ∂volume, f t v * (1 + ‖v‖) ^ 2 ≤ Cbar) ∧
        MemWeightedLp ⊤ 2 (f t) ∧ weightedLpNorm ⊤ 2 (f t) ≤ Cbar := by
  obtain ⟨C₁, hC₁, C₂, hC₂, h_i⟩ := theorem_1_1_i hα0 hα1.le hs h₀ h hf₀_top
  let Cbar : ℝ := C₁ * Real.exp C₂
  refine ⟨Cbar, by positivity, fun t ht ↦ ?_⟩
  have h1mα : 0 < 1 - α ^ 2 := sub_pos.mpr (by nlinarith)
  have hrate : (1 / α ^ 2 - 1) * t ≤ 1 := by
    have h1 : (1 / α ^ 2 - 1) * t = t * ((1 - α ^ 2) / α ^ 2) := by
      field_simp [hα0.ne']
    rw [h1]
    calc t * ((1 - α ^ 2) / α ^ 2) ≤ (α ^ 2 / (1 - α ^ 2)) * ((1 - α ^ 2) / α ^ 2) :=
          mul_le_mul_of_nonneg_right ht.2.le (by positivity)
      _ = 1 := by field_simp [hα0.ne', h1mα.ne']
  have hexp_le : Real.exp (C₂ * (1 / α ^ 2 - 1) * t) ≤ Real.exp C₂ :=
    Real.exp_le_exp.mpr (by
      rw [mul_assoc]; exact mul_le_of_le_one_right hC₂.le hrate)
  have hae_sq : ∀ᵐ v ∂volume, f t v * (1 + ‖v‖) ^ 2 ≤ Cbar := by
    filter_upwards [h_i] with v hv
    have h1 := (hv t ht.1).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁.le)
    have h2 : f t v * (1 + ‖v‖) ^ 2 ≤ C₁ * Real.exp (C₂ * (1 / α ^ 2 - 1) * t) := by
      rwa [mul_div_assoc', le_div_iff₀ (by positivity)] at h1
    exact h2.trans (mul_le_mul_of_nonneg_left hexp_le hC₁.le)
  have hmem : MemWeightedLp ⊤ 2 (f t) := by
    rw [memWeightedLp_iff]
    refine memLp_top_of_bound ((h.measurable_time_slice t).mul
      (continuous_japaneseWeight 2).measurable).aestronglyMeasurable Cbar ?_
    filter_upwards [hae_sq] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (h.nonneg t ht.1.le v) (japaneseWeight_pos 2 v).le),
      japaneseWeight_two]
    exact (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg v])
      (h.nonneg t ht.1.le v)).trans hv
  have hnorm : weightedLpNorm ⊤ 2 (f t) ≤ Cbar := by
    rw [weightedLpNorm_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ Cbar)]
    refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
    have hle := eLpNorm_le_of_ae_bound (p := ⊤) (f := fun v ↦ f t v * japaneseWeight 2 v)
      ((h.measurable_time_slice t).mul
        (continuous_japaneseWeight 2).measurable).aestronglyMeasurable
      (C := Cbar) (by
        filter_upwards [hae_sq] with v hv
        rw [Real.norm_of_nonneg (mul_nonneg (h.nonneg t ht.1.le v) (japaneseWeight_pos 2 v).le),
          japaneseWeight_two]
        exact (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg v])
          (h.nonneg t ht.1.le v)).trans hv)
    simpa [japaneseWeight_two] using hle
  exact ⟨hae_sq, hmem, hnorm⟩

end Papers.arxiv_2406_15077
end

