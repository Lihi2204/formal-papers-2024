module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Pedro Pérez-Aros,
   Emilio Vilches, "A Newton-Like Dynamical System for Nonsmooth and Nonconvex Optimization",
   arXiv:2412.05952, https://arxiv.org/abs/2412.05952. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05952.Asymptotics

import Papers.arxiv_2412_05952.WeakLimits
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Kurdyka–Łojasiewicz Convergence and Rates (`arXiv:2412.05952`, Section 4.2)

Convergence and convergence rates for energetic solutions of the Newton-like dynamical system
under the structured Kurdyka–Łojasiewicz inequality:
- global `L¹`-integrability of velocity, trajectory convergence, and objective convergence
  (`thm_KL_with`, `thm_KL`);
- finite-time convergence for `θ ∈ [0, 1/2)` (`coro_KL_a`);
- exponential convergence for `θ = 1/2` (`coro_KL_b`);
- sharp algebraic convergence rates for `θ ∈ (1/2, 1)` (`coro_KL_c`, with the repaired trajectory
  exponent `(1 - θ) / (1 - 2 * θ)`);
- combined rate theorem for `θ ∈ [0, 1)` (`coro_KL`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2412_05952

section PrivateHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma continuousOn_Ici_of_ac {x : ℝ → E}
    (hx_ac : ∀ b ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn x 0 b) :
    ContinuousOn x (Ici (0 : ℝ)) := by
  intro t ht
  have hb : 0 ≤ t + 1 := by linarith [mem_Ici.1 ht]
  have hcwa : ContinuousWithinAt x (Icc 0 (t + 1)) t :=
    (hx_ac (t + 1) hb).continuousOn hb t ⟨mem_Ici.1 ht, by linarith⟩
  have hmem : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds (lt_add_one t)))
      fun _ ⟨hs0, hs1⟩ ↦ ⟨hs0, hs1.le⟩
  exact hcwa.mono_left (nhdsWithin_le_iff.2 hmem)

private lemma objFun_toReal_ge_and_tendsto {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {ρ : ℝ} {x : ℝ → E} {xStar : E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h_en : IsEnergeticWith φ₁ φ₂ F x₀ ρ x)
    (hxStar : xStar ∈ omegaLimitSet x) :
    (∀ t ≥ (0 : ℝ), (objFun φ₁ φ₂ xStar).toReal ≤ (objFun φ₁ φ₂ (x t)).toReal) ∧
      Tendsto (fun t ↦ (objFun φ₁ φ₂ (x t)).toReal) atTop (𝓝 (objFun φ₁ φ₂ xStar).toReal) ∧
      Tendsto (fun t ↦ objFun φ₁ φ₂ (x t)) atTop (𝓝 (objFun φ₁ φ₂ xStar)) := by
  obtain ⟨⟨_, hxStar_bot, hxStar_top, _⟩, ⟨s, hs_nn, hs_top, _, _, _, hs_obj, _⟩, _⟩ :=
    asym_behavior_b hstand h_en hxStar
  have hV_anti : AntitoneOn (fun t ↦ (objFun φ₁ φ₂ (x t)).toReal) (Ici (0 : ℝ)) :=
    h_en.antitoneOn_toReal_objFun hstand.ne_bot hstand.dom_x₀
  have hge : ∀ t ≥ (0 : ℝ), (objFun φ₁ φ₂ xStar).toReal ≤ (objFun φ₁ φ₂ (x t)).toReal := by
    intro t ht
    refine le_of_tendsto hs_obj ?_
    filter_upwards [hs_top.eventually (eventually_ge_atTop t)] with n hn
    exact hV_anti ht (hs_nn n) hn
  have hlim_real : Tendsto (fun t ↦ (objFun φ₁ φ₂ (x t)).toReal) atTop
      (𝓝 (objFun φ₁ φ₂ xStar).toReal) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hs_obj ε hε)
    refine ⟨s N, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (hs_nn N).trans ht
    have h1 : (objFun φ₁ φ₂ xStar).toReal ≤ (objFun φ₁ φ₂ (x t)).toReal := hge t ht0
    have h2 : (objFun φ₁ φ₂ (x t)).toReal ≤ (objFun φ₁ φ₂ (x (s N))).toReal :=
      hV_anti (hs_nn N) ht0 ht
    have h3 : (objFun φ₁ φ₂ (x (s N))).toReal - (objFun φ₁ φ₂ xStar).toReal < ε := by
      have hdist := hN N le_rfl
      rw [Real.dist_eq] at hdist
      exact (le_abs_self _).trans_lt hdist
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h1)]
    linarith
  have hlim_ereal : Tendsto (fun t ↦ objFun φ₁ φ₂ (x t)) atTop (𝓝 (objFun φ₁ φ₂ xStar)) := by
    have hcoe : Tendsto (fun t ↦ ((objFun φ₁ φ₂ (x t)).toReal : EReal)) atTop
        (𝓝 ((objFun φ₁ φ₂ xStar).toReal : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp hlim_real
    rw [EReal.coe_toReal hxStar_top hxStar_bot] at hcoe
    refine hcoe.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact EReal.coe_toReal (h_en.objFun_ne_top hstand.dom_x₀ ht)
      (objFun_ne_bot (hstand.ne_bot (x t)))
  exact ⟨hge, hlim_real, hlim_ereal⟩

private lemma eventually_eq_const_of_toReal_eq {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {ρ t₀ : ℝ} {x : ℝ → E} {xStar : E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h_en : IsEnergeticWith φ₁ φ₂ F x₀ ρ x)
    (hxStar : xStar ∈ omegaLimitSet x)
    (ht₀ : 0 ≤ t₀) (hVt₀ : (objFun φ₁ φ₂ (x t₀)).toReal = (objFun φ₁ φ₂ xStar).toReal) :
    ∀ t ≥ t₀, x t = xStar ∧ objFun φ₁ φ₂ (x t) = objFun φ₁ φ₂ xStar := by
  obtain ⟨_, ⟨s, _, hs_top, hxs_lim, _, _, _, _⟩, _⟩ := asym_behavior_b hstand h_en hxStar
  obtain ⟨hge, _, _⟩ := objFun_toReal_ge_and_tendsto hstand h_en hxStar
  have hV_anti := h_en.antitoneOn_toReal_objFun hstand.ne_bot hstand.dom_x₀
  have hρ : 0 < ρ := (isEnergeticWith_iff.1 h_en).2.1
  have hx_ac := (isNewtonSolution_iff.1 (isEnergeticWith_iff.1 h_en).1).2.1
  have hconst : ∀ t ≥ t₀, x t = x t₀ := by
    intro t ht
    have ht0 : 0 ≤ t := ht₀.trans ht
    have hVt : (objFun φ₁ φ₂ (x t)).toReal = (objFun φ₁ φ₂ (x t₀)).toReal :=
      le_antisymm (hV_anti ht₀ ht0 ht) (hVt₀ ▸ hge t ht0)
    have hint_le : ρ * ∫ τ in t₀..t, ‖deriv x τ‖ ^ 2 ≤ 0 := by
      have h1 := h_en.integral_le_sub_toReal hstand.ne_bot hstand.dom_x₀ ht₀ ht
      linarith
    have hint_nn : 0 ≤ ∫ τ in t₀..t, ‖deriv x τ‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
    have hint_zero : ∫ τ in Ioc t₀ t, ‖deriv x τ‖ ^ 2 = 0 := by
      rw [← intervalIntegral.integral_of_le ht]
      exact le_antisymm (nonpos_of_mul_nonpos_right hint_le hρ) hint_nn
    have hae_sq : ∀ᵐ τ ∂(volume.restrict (Ioc t₀ t)), ‖deriv x τ‖ ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1
          (h_en.intervalIntegrable_norm_deriv_sq ht₀ ht))).1 hint_zero
    have hae_zero : ∀ᵐ τ ∂(volume.restrict (Ioc t₀ t)), deriv x τ = 0 :=
      hae_sq.mono fun τ hτ ↦ norm_eq_zero.1 (sq_eq_zero_iff.1 hτ)
    have hsub : x t - x t₀ = 0 := by
      rw [← ((hx_ac t ht0).mono ht₀ ht le_rfl).integral_deriv_eq_sub ht,
        intervalIntegral.integral_of_le ht, integral_congr_ae hae_zero, integral_zero]
    exact sub_eq_zero.1 hsub
  have hxt₀ : x t₀ = xStar := by
    have hev : (fun n ↦ x (s n)) =ᶠ[atTop] fun _ ↦ x t₀ := by
      filter_upwards [hs_top.eventually (eventually_ge_atTop t₀)] with n hn
      exact hconst (s n) hn
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hxs_lim
  intro t ht
  have hxt : x t = xStar := (hconst t ht).trans hxt₀
  exact ⟨hxt, congrArg (objFun φ₁ φ₂) hxt⟩

private lemma integral_norm_deriv_le_sub_psi {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {ρ η L a b : ℝ} {L_F : ℝ≥0} {x : ℝ → E} {xStar : E} {ψ : ℝ → ℝ}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h_en : IsEnergeticWith φ₁ φ₂ F x₀ ρ x)
    (hKLW : IsStructuredKLWith φ₁ φ₂ xStar η ψ)
    (hL_pos : 0 < L) (hLF_le : (L_F : ℝ) ≤ L)
    (hLipF : ∀ t ∈ Ioo a b, ∃ U ∈ 𝓝 (x t), LipschitzOnWith L_F F U)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hx_ball : ∀ t ∈ Ioo a b, x t ∈ ball xStar η)
    (hW_pos : ∀ t ∈ Icc a b, 0 < (objFun φ₁ φ₂ (x t)).toReal - (objFun φ₁ φ₂ xStar).toReal)
    (hW_lt : ∀ t ∈ Icc a b, (objFun φ₁ φ₂ (x t)).toReal - (objFun φ₁ φ₂ xStar).toReal < η) :
    ∫ τ in a..b, ‖deriv x τ‖ ≤
      (L / ρ) * (ψ ((objFun φ₁ φ₂ (x a)).toReal - (objFun φ₁ φ₂ xStar).toReal) -
        ψ ((objFun φ₁ φ₂ (x b)).toReal - (objFun φ₁ φ₂ xStar).toReal)) := by
  let V : ℝ → ℝ := fun t ↦ (objFun φ₁ φ₂ (x t)).toReal
  let VStar : ℝ := (objFun φ₁ φ₂ xStar).toReal
  let W : ℝ → ℝ := fun t ↦ V t - VStar
  let h : ℝ → ℝ := fun t ↦ ψ (W t)
  have hψ_des : TauCeti.IsDesingularizingOn η ψ := hKLW.isDesingularizingOn
  have hV_anti : AntitoneOn V (Ici (0 : ℝ)) :=
    h_en.antitoneOn_toReal_objFun hstand.ne_bot hstand.dom_x₀
  have hW_anti : AntitoneOn W (Icc a b) := fun s hs t ht hst ↦
    sub_le_sub_right (hV_anti (ha.trans hs.1) (ha.trans ht.1) hst) VStar
  have hh_anti : AntitoneOn h (Icc a b) := fun s hs t ht hst ↦
    hψ_des.strictMonoOn.monotoneOn ⟨(hW_pos t ht).le, hW_lt t ht⟩
      ⟨(hW_pos s hs).le, hW_lt s hs⟩ (hW_anti hs ht hst)
  obtain ⟨hsol, hρ, _, _⟩ := isEnergeticWith_iff.1 h_en
  obtain ⟨_, hx_ac, v₁, v₂, _, hv_ae⟩ := isNewtonSolution_iff.1 hsol
  have h_ae_en := ae_restrict_of_ae_restrict_of_subset
    (show Ioo a b ⊆ Ioi (0 : ℝ) from fun t ht ↦ ha.trans_lt ht.1)
    (h_en.ae_mul_norm_deriv_sq_le_neg_deriv_objFun hstand.ne_bot hstand.dom_x₀)
  have h_ae_v := ae_restrict_of_ae_restrict_of_subset
    (show Ioo a b ⊆ Ici (0 : ℝ) from fun t ht ↦ ha.trans ht.1.le) hv_ae
  have h_ae_dV := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
    (antitoneOn_ae_hasDerivAt hab (hV_anti.mono fun t ht ↦ ha.trans ht.1))
  have h_ae_ineq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), (ρ / L) * ‖deriv x t‖ ≤ -deriv h t := by
    filter_upwards [h_ae_en, h_ae_v, h_ae_dV, ae_restrict_mem measurableSet_Ioo] with
      t ht_en ht_v ht_dV ht_mem
    have ht_icc : t ∈ Icc a b := Ioo_subset_Icc_self ht_mem
    have ht_nn : 0 ≤ t := ha.trans ht_icc.1
    have hWt_mem : W t ∈ Ioo 0 η := ⟨hW_pos t ht_icc, hW_lt t ht_icc⟩
    have hWt_d : HasDerivAt W (deriv V t) t := ht_dV.1.sub_const VStar
    have hψ_d : HasDerivAt ψ (deriv ψ (W t)) (W t) :=
      (hψ_des.differentiableAt hWt_mem).hasDerivAt
    have hh_d : HasDerivAt h (deriv ψ (W t) * deriv V t) t := hψ_d.comp t hWt_d
    have hderiv_h : -deriv h t = deriv ψ (W t) * (-deriv V t) := by
      rw [hh_d.deriv]; ring
    have hψ_dpos : 0 < deriv ψ (W t) := hψ_des.deriv_pos hWt_mem
    have hkl := hKLW.one_le_deriv_mul_norm (hx_ball t ht_mem)
      (h_en.objFun_ne_top hstand.dom_x₀ ht_nn) (by linarith [hW_pos t ht_icc])
      (by linarith [hW_lt t ht_icc]) ht_v.1 ht_v.2.1
    have hlip_t : ‖v₁ t + v₂ t‖ ≤ L * ‖deriv x t‖ := by
      have h1 := graphicalDerivSingle_norm_le_of_lipschitzOn (hLipF t ht_mem) ht_v.2.2
      rw [norm_neg] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hLF_le (norm_nonneg _))
    have h1 : 1 ≤ deriv ψ (W t) * (L * ‖deriv x t‖) :=
      hkl.trans (mul_le_mul_of_nonneg_left hlip_t hψ_dpos.le)
    have h2 : (ρ / L) * ‖deriv x t‖ ≤ deriv ψ (W t) * (ρ * ‖deriv x t‖ ^ 2) := by
      have hnn : 0 ≤ (ρ / L) * ‖deriv x t‖ := by positivity
      calc (ρ / L) * ‖deriv x t‖
          = (ρ / L) * ‖deriv x t‖ * 1 := (mul_one _).symm
        _ ≤ (ρ / L) * ‖deriv x t‖ * (deriv ψ (W t) * (L * ‖deriv x t‖)) :=
            mul_le_mul_of_nonneg_left h1 hnn
        _ = deriv ψ (W t) * (ρ * ‖deriv x t‖ ^ 2) := by field_simp [hL_pos.ne']
    have h3 : deriv ψ (W t) * (ρ * ‖deriv x t‖ ^ 2) ≤ -deriv h t := by
      rw [hderiv_h]
      exact mul_le_mul_of_nonneg_left ht_en hψ_dpos.le
    exact h2.trans h3
  have h_ae_ioc : ∀ᵐ t ∂(volume.restrict (Ioc a b)), (ρ / L) * ‖deriv x t‖ ≤ -deriv h t := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hint_lhs : IntegrableOn (fun τ ↦ (ρ / L) * ‖deriv x τ‖) (Ioc a b) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      (((hx_ac b (ha.trans hab)).mono ha hab le_rfl).intervalIntegrable_deriv hab).norm).const_mul
        (ρ / L)
  have hint_rhs : IntegrableOn (fun τ ↦ -deriv h τ) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      (antitoneOn_intervalIntegrable_deriv hab hh_anti).neg
  have hmono := MeasureTheory.integral_mono_ae hint_lhs hint_rhs h_ae_ioc
  simp_rw [← intervalIntegral.integral_of_le hab] at hmono
  rw [intervalIntegral.integral_const_mul] at hmono
  have hsub := hmono.trans (antitoneOn_integral_neg_deriv_le_sub hab hh_anti)
  have hρL : 0 < ρ / L := div_pos hρ hL_pos
  calc ∫ τ in a..b, ‖deriv x τ‖
      = (L / ρ) * ((ρ / L) * ∫ τ in a..b, ‖deriv x τ‖) := by
        field_simp [hρ.ne', hL_pos.ne']
    _ ≤ (L / ρ) * (h a - h b) := mul_le_mul_of_nonneg_left hsub (div_pos hL_pos hρ).le

end PrivateHelpers

section MainKLTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Kurdyka–Łojasiewicz convergence theorem for a `ρ`-energetic solution of the Newton-like
dynamical system: if `xStar ∈ omegaLimitSet x` and `(φ₁, φ₂)` satisfies the structured KL property
at `xStar`, then `deriv x` is integrable on `[0, ∞)`, `x t → xStar`, and `φ(x t) → φ(xStar)`. -/
theorem thm_KL_with {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {ρ : ℝ} {x : ℝ → E} {xStar : E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h_en : IsEnergeticWith φ₁ φ₂ F x₀ ρ x)
    (hxStar : xStar ∈ omegaLimitSet x)
    (hKL : IsStructuredKL φ₁ φ₂ xStar) :
    IntegrableOn (deriv x) (Ici (0 : ℝ)) volume ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (∀ t ≥ (0 : ℝ), objFun φ₁ φ₂ (x t) ≠ ⊥ ∧ objFun φ₁ φ₂ (x t) ≠ ⊤) ∧
      Tendsto (fun t ↦ (objFun φ₁ φ₂ (x t)).toReal) atTop (𝓝 (objFun φ₁ φ₂ xStar).toReal) ∧
      Tendsto (fun t ↦ objFun φ₁ φ₂ (x t)) atTop (𝓝 (objFun φ₁ φ₂ xStar)) := by
  have hfin : ∀ t ≥ (0 : ℝ), objFun φ₁ φ₂ (x t) ≠ ⊥ ∧ objFun φ₁ φ₂ (x t) ≠ ⊤ := fun t ht ↦
    ⟨objFun_ne_bot (hstand.ne_bot (x t)), h_en.objFun_ne_top hstand.dom_x₀ ht⟩
  obtain ⟨hge, hV_lim, hE_lim⟩ := objFun_toReal_ge_and_tendsto hstand h_en hxStar
  obtain ⟨⟨hxStar_Ω, _, _, _⟩, ⟨s, hs_nn, hs_top, hxs_lim, _, _, _, _⟩, _⟩ :=
    asym_behavior_b hstand h_en hxStar
  obtain ⟨hsol, hρ, _, _⟩ := isEnergeticWith_iff.1 h_en
  obtain ⟨_, hx_ac, _, _, _, _⟩ := isNewtonSolution_iff.1 hsol
  by_cases hhit : ∃ t₀ ≥ (0 : ℝ), (objFun φ₁ φ₂ (x t₀)).toReal = (objFun φ₁ φ₂ xStar).toReal
  · obtain ⟨t₀, ht₀, hVt₀⟩ := hhit
    have hconst := eventually_eq_const_of_toReal_eq hstand h_en hxStar ht₀ hVt₀
    have hdx_zero : ∀ t ∈ Ioi t₀, deriv x t = 0 := fun t ht ↦ by
      have hev : x =ᶠ[𝓝 t] fun _ ↦ xStar :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun u hu ↦ (hconst u hu.le).1
      rw [hev.deriv_eq, deriv_const]
    have hint_oi : IntegrableOn (deriv x) (Ioi t₀) volume :=
      (integrableOn_zero (μ := volume) (s := Ioi t₀)).congr_fun
        (fun t ht ↦ (hdx_zero t ht).symm) measurableSet_Ioi
    have hint_ioc : IntegrableOn (deriv x) (Ioc 0 t₀) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀).1
        ((hx_ac t₀ ht₀).intervalIntegrable_deriv ht₀)
    have hint_ici : IntegrableOn (deriv x) (Ici (0 : ℝ)) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (hint_ioc.union hint_oi).mono_set fun t ht ↦ by
        rcases le_or_gt t t₀ with hle | hgt
        · exact Or.inl ⟨ht, hle⟩
        · exact Or.inr hgt
    have hx_lim : Tendsto x atTop (𝓝 xStar) :=
      tendsto_const_nhds.congr' <| Filter.eventually_of_mem (eventually_ge_atTop t₀)
        fun t ht ↦ (hconst t ht).1.symm
    exact ⟨hint_ici, hx_lim, hfin, hV_lim, hE_lim⟩
  push Not at hhit
  let V : ℝ → ℝ := fun t ↦ (objFun φ₁ φ₂ (x t)).toReal
  let VStar : ℝ := (objFun φ₁ φ₂ xStar).toReal
  let W : ℝ → ℝ := fun t ↦ V t - VStar
  have hW_pos : ∀ t ≥ (0 : ℝ), 0 < W t := fun t ht ↦
    sub_pos.2 (lt_of_le_of_ne (hge t ht) (Ne.symm (hhit t ht)))
  have hW_anti : AntitoneOn W (Ici (0 : ℝ)) := fun u hu v hv huv ↦
    sub_le_sub_right (h_en.antitoneOn_toReal_objFun hstand.ne_bot hstand.dom_x₀ hu hv huv) VStar
  have hW_lim : Tendsto W atTop (𝓝 0) := by
    simpa [W, V, VStar] using hV_lim.sub_const VStar
  obtain ⟨η, ψ, hKLW⟩ := isStructuredKL_iff.1 hKL
  have hψ_des : TauCeti.IsDesingularizingOn η ψ := hKLW.isDesingularizingOn
  have hη : 0 < η := hψ_des.eta_pos
  obtain ⟨L_F, U_F, hU_F, hLipF⟩ := isLocallyLipschitzOn_iff.1 hstand.lipF xStar hxStar_Ω
  obtain ⟨r_F, hr_F, hr_F_sub⟩ := Metric.mem_nhds_iff.1 hU_F
  set L : ℝ := (L_F : ℝ) + 1
  have hL_pos : 0 < L := by positivity
  have hLF_le : (L_F : ℝ) ≤ L := by dsimp [L]; linarith
  set ε : ℝ := min η r_F
  have hε : 0 < ε := lt_min hη hr_F
  have hψW_lim : Tendsto (fun t ↦ ψ (W t)) atTop (𝓝 0) := by
    have hW_nhds : Tendsto W atTop (𝓝[Ico 0 η] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hW_lim ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ),
        hW_lim.eventually (Iio_mem_nhds hη)] with t ht hlt
      exact ⟨(hW_pos t ht).le, hlt⟩
    simpa [hψ_des.map_zero, Function.comp_def] using
      (hψ_des.continuousOn 0 ⟨le_rfl, hη⟩).tendsto.comp hW_nhds
  have hev_s : ∀ᶠ n in atTop, ‖x (s n) - xStar‖ < ε / 3 ∧ W (s n) < η ∧
      (L / ρ) * ψ (W (s n)) < ε / 3 := by
    have h1 := ((tendsto_iff_norm_sub_tendsto_zero.1 hxs_lim).eventually
      (Iio_mem_nhds (by linarith : 0 < ε / 3)))
    have h2 := (hW_lim.comp hs_top).eventually (Iio_mem_nhds hη)
    have h3_lim : Tendsto (fun n ↦ (L / ρ) * ψ (W (s n))) atTop (𝓝 0) := by
      simpa [mul_zero, Function.comp_def] using (hψW_lim.comp hs_top).const_mul (L / ρ)
    have h3 := h3_lim.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3))
    filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
    exact ⟨hn1, hn2, hn3⟩
  obtain ⟨N, hN_ball, hN_W, hN_psi⟩ := hev_s.exists
  set tHat : ℝ := s N
  have htHat : 0 ≤ tHat := hs_nn N
  have hW_lt : ∀ t ≥ tHat, W t < η := fun t ht ↦
    (hW_anti htHat (htHat.trans ht) ht).trans_lt hN_W
  have hx_cont : ContinuousOn x (Ici (0 : ℝ)) := continuousOn_Ici_of_ac hx_ac
  have hstay : ∀ t ≥ tHat, ‖x t - xStar‖ < ε := by
    by_contra! hex
    let S : Set ℝ := {t : ℝ | tHat ≤ t ∧ ε ≤ ‖x t - xStar‖}
    have hS_closed : IsClosed S := by
      have hc : ContinuousOn (fun t ↦ ‖x t - xStar‖) (Ici tHat) :=
        ((hx_cont.mono (Ici_subset_Ici.2 htHat)).sub continuousOn_const).norm
      exact hc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    set T : ℝ := sInf S
    have hT_mem : T ∈ S := hS_closed.csInf_mem hex ⟨tHat, fun _ ht ↦ ht.1⟩
    have htHat_lt_T : tHat < T := lt_of_le_of_ne hT_mem.1 fun heq ↦
      (by linarith [hN_ball] : ‖x tHat - xStar‖ < ε).not_ge (heq ▸ hT_mem.2)
    have hbound_Ioo : ∀ b ∈ Ioo tHat T,
        ‖x b - xStar‖ ≤ (L / ρ) * ψ (W tHat) + ‖x tHat - xStar‖ := by
      intro b hb
      have hxb_lt : ∀ t ∈ Ioo tHat b, ‖x t - xStar‖ < ε := fun t ht ↦ by
        by_contra hge_ε
        push Not at hge_ε
        have hle : T ≤ t := csInf_le ⟨tHat, fun _ h ↦ h.1⟩ ⟨ht.1.le, hge_ε⟩
        linarith [ht.2, hb.2]
      have hLip_on : ∀ t ∈ Ioo tHat b, ∃ U ∈ 𝓝 (x t), LipschitzOnWith L_F F U := fun t ht ↦
        ⟨ball xStar r_F, Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 <| by
          rw [dist_eq_norm]; exact (hxb_lt t ht).trans_le (min_le_right _ _)),
          hLipF.mono hr_F_sub⟩
      have hx_ball_on : ∀ t ∈ Ioo tHat b, x t ∈ ball xStar η := fun t ht ↦
        Metric.mem_ball.2 (by rw [dist_eq_norm]; exact (hxb_lt t ht).trans_le (min_le_left _ _))
      have hint_le := integral_norm_deriv_le_sub_psi hstand h_en hKLW hL_pos hLF_le hLip_on
        htHat hb.1.le hx_ball_on (fun t ht ↦ hW_pos t (htHat.trans ht.1))
        (fun t ht ↦ hW_lt t ht.1)
      have hψb_nn : 0 ≤ ψ (W b) :=
        hψ_des.nonneg ⟨(hW_pos b (htHat.trans hb.1.le)).le, hW_lt b hb.1.le⟩
      have hdiff : ‖x b - x tHat‖ ≤ (L / ρ) * ψ (W tHat) := by
        have hftc : x b - x tHat = ∫ τ in tHat..b, deriv x τ :=
          (((hx_ac b (htHat.trans hb.1.le)).mono htHat hb.1.le le_rfl).integral_deriv_eq_sub
            hb.1.le).symm
        calc ‖x b - x tHat‖
            = ‖∫ τ in tHat..b, deriv x τ‖ := by rw [hftc]
          _ ≤ ∫ τ in tHat..b, ‖deriv x τ‖ :=
              intervalIntegral.norm_integral_le_integral_norm hb.1.le
          _ ≤ (L / ρ) * (ψ (W tHat) - ψ (W b)) := hint_le
          _ ≤ (L / ρ) * ψ (W tHat) :=
              mul_le_mul_of_nonneg_left (by linarith) (div_pos hL_pos hρ).le
      calc ‖x b - xStar‖
          = ‖(x b - x tHat) + (x tHat - xStar)‖ := by abel_nf
        _ ≤ ‖x b - x tHat‖ + ‖x tHat - xStar‖ := norm_add_le _ _
        _ ≤ (L / ρ) * ψ (W tHat) + ‖x tHat - xStar‖ := add_le_add hdiff le_rfl
    have hT_cont : ContinuousAt (fun b ↦ ‖x b - xStar‖) T :=
      ((hx_cont.continuousWithinAt (htHat.trans hT_mem.1)).continuousAt
        (Ici_mem_nhds (htHat.trans_lt htHat_lt_T)) |>.sub continuousAt_const).norm
    have hT_le : ‖x T - xStar‖ ≤ (L / ρ) * ψ (W tHat) + ‖x tHat - xStar‖ :=
      le_of_tendsto (hT_cont.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT htHat_lt_T) hbound_Ioo)
    linarith [hT_mem.2]
  have hint_oi : IntegrableOn (deriv x) (Ioi tHat) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded ((L / ρ) * ψ (W tHat)) tHat
      (l := atTop) (b := fun n : ℕ ↦ (n : ℝ) + tHat) ?_
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) ?_
    · intro n
      have hle : tHat ≤ (n : ℝ) + tHat := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hac_n := (hx_ac ((n : ℝ) + tHat) (htHat.trans hle)).mono htHat hle le_rfl
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1
        (hac_n.intervalIntegrable_deriv hle)
    · filter_upwards with n
      have hle : tHat ≤ (n : ℝ) + tHat := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hLip_on : ∀ t ∈ Ioo tHat ((n : ℝ) + tHat), ∃ U ∈ 𝓝 (x t), LipschitzOnWith L_F F U :=
        fun t ht ↦ ⟨ball xStar r_F, Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 <| by
          rw [dist_eq_norm]; exact (hstay t ht.1.le).trans_le (min_le_right _ _)),
          hLipF.mono hr_F_sub⟩
      have hx_ball_on : ∀ t ∈ Ioo tHat ((n : ℝ) + tHat), x t ∈ ball xStar η := fun t ht ↦
        Metric.mem_ball.2 <| by
          rw [dist_eq_norm]; exact (hstay t ht.1.le).trans_le (min_le_left _ _)
      have hint_le := integral_norm_deriv_le_sub_psi hstand h_en hKLW hL_pos hLF_le hLip_on
        htHat hle hx_ball_on (fun t ht ↦ hW_pos t (htHat.trans ht.1))
        (fun t ht ↦ hW_lt t ht.1)
      have hψn_nn : 0 ≤ ψ (W ((n : ℝ) + tHat)) :=
        hψ_des.nonneg ⟨(hW_pos _ (htHat.trans hle)).le, hW_lt _ hle⟩
      exact hint_le.trans (mul_le_mul_of_nonneg_left (by linarith) (div_pos hL_pos hρ).le)
  have hint_ici : IntegrableOn (deriv x) (Ici (0 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hint_ioc : IntegrableOn (deriv x) (Ioc 0 tHat) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le htHat).1
        ((hx_ac tHat htHat).intervalIntegrable_deriv htHat)
    exact (hint_ioc.union hint_oi).mono_set fun t ht ↦ by
      rcases le_or_gt t tHat with hle | hgt
      · exact Or.inl ⟨ht, hle⟩
      · exact Or.inr hgt
  have hx_lim : Tendsto x atTop (𝓝 xStar) := by
    have hint_lim : Tendsto (fun t ↦ ∫ τ in (0 : ℝ)..t, deriv x τ) atTop
        (𝓝 (∫ τ in Ioi (0 : ℝ), deriv x τ)) :=
      intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
        ((integrableOn_Ici_iff_integrableOn_Ioi).1 hint_ici) tendsto_id
    have hx_conv : Tendsto x atTop (𝓝 (x 0 + ∫ τ in Ioi (0 : ℝ), deriv x τ)) := by
      refine (tendsto_const_nhds.add hint_lim).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [(hx_ac t ht).integral_deriv_eq_sub ht, add_sub_cancel]
    have hlim_eq : x 0 + ∫ τ in Ioi (0 : ℝ), deriv x τ = xStar :=
      tendsto_nhds_unique (hx_conv.comp hs_top) hxs_lim
    rwa [hlim_eq] at hx_conv
  exact ⟨hint_ici, hx_lim, hfin, hV_lim, hE_lim⟩

/-- Kurdyka–Łojasiewicz convergence theorem for an energetic solution of the Newton-like dynamical
system. -/
theorem thm_KL {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {x : ℝ → E} {xStar : E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h_en : IsEnergetic φ₁ φ₂ F x₀ x)
    (hxStar : xStar ∈ omegaLimitSet x)
    (hKL : IsStructuredKL φ₁ φ₂ xStar) :
    IntegrableOn (deriv x) (Ici (0 : ℝ)) volume ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (∀ t ≥ (0 : ℝ), objFun φ₁ φ₂ (x t) ≠ ⊥ ∧ objFun φ₁ φ₂ (x t) ≠ ⊤) ∧
      Tendsto (fun t ↦ (objFun φ₁ φ₂ (x t)).toReal) atTop (𝓝 (objFun φ₁ φ₂ xStar).toReal) ∧
      Tendsto (fun t ↦ objFun φ₁ φ₂ (x t)) atTop (𝓝 (objFun φ₁ φ₂ xStar)) := by
  obtain ⟨ρ, hρ⟩ := isEnergetic_iff.1 h_en
  exact thm_KL_with hstand hρ hxStar hKL

end MainKLTheorem

section ConvergenceRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma deriv_power_desing {M θ r : ℝ} (hr : 0 < r) :
    deriv (fun t : ℝ ↦ M * t ^ (1 - θ)) r = M * (1 - θ) * r ^ (-θ) := by
  have hd : HasDerivAt (fun t : ℝ ↦ M * t ^ (1 - θ)) (M * ((1 - θ) * r ^ ((1 - θ) - 1))) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul M
  rw [hd.deriv]
  have hexp : (1 - θ) - 1 = -θ := by ring
  rw [hexp]
  ring

private lemma kl_power_tail_bounds {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {ρ η M θ : ℝ} {x : ℝ → E} {xStar : E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h_en : IsEnergeticWith φ₁ φ₂ F x₀ ρ x)
    (hxStar : xStar ∈ omegaLimitSet x)
    (hM : 0 < M) (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hKL : IsStructuredKLWith φ₁ φ₂ xStar η (fun t ↦ M * t ^ (1 - θ))) :
    ∃ T₀ ≥ (1 : ℝ), ∃ L > (0 : ℝ),
      (∀ t ≥ T₀, (objFun φ₁ φ₂ (x t)).toReal - (objFun φ₁ φ₂ xStar).toReal < η) ∧
      ((∀ t ≥ T₀, 0 < (objFun φ₁ φ₂ (x t)).toReal - (objFun φ₁ φ₂ xStar).toReal) →
        (∀ᵐ t ∂(volume.restrict (Ioi T₀)),
          (ρ / (L * M * (1 - θ)) ^ 2) *
            ((objFun φ₁ φ₂ (x t)).toReal - (objFun φ₁ φ₂ xStar).toReal) ^ (2 * θ) ≤
            -deriv (fun s ↦ (objFun φ₁ φ₂ (x s)).toReal - (objFun φ₁ φ₂ xStar).toReal) t) ∧
        (∀ s ≥ T₀,
          ‖x s - xStar‖ ≤ (L * M / ρ) *
            ((objFun φ₁ φ₂ (x s)).toReal - (objFun φ₁ φ₂ xStar).toReal) ^ (1 - θ))) := by
  obtain ⟨_, hx_lim, _, hV_lim, _⟩ :=
    thm_KL_with hstand h_en hxStar (isStructuredKL_iff.2 ⟨η, _, hKL⟩)
  obtain ⟨⟨hxStar_Ω, _, _, _⟩, _, _⟩ := asym_behavior_b hstand h_en hxStar
  obtain ⟨L_F, U_F, hU_F, hLipF⟩ := isLocallyLipschitzOn_iff.1 hstand.lipF xStar hxStar_Ω
  obtain ⟨r_F, hr_F, hr_F_sub⟩ := Metric.mem_nhds_iff.1 hU_F
  set L : ℝ := (L_F : ℝ) + 1
  have hL_pos : 0 < L := by positivity
  have hLF_le : (L_F : ℝ) ≤ L := by dsimp [L]; linarith
  have hη : 0 < η := hKL.isDesingularizingOn.eta_pos
  set ε : ℝ := min η r_F
  have hε : 0 < ε := lt_min hη hr_F
  let W : ℝ → ℝ := fun t ↦ (objFun φ₁ φ₂ (x t)).toReal - (objFun φ₁ φ₂ xStar).toReal
  have hW_lim : Tendsto W atTop (𝓝 0) := by
    simpa [W] using hV_lim.sub_const (objFun φ₁ φ₂ xStar).toReal
  have hev : ∀ᶠ t in atTop, 1 ≤ t ∧ x t ∈ ball xStar ε ∧ W t < η := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hx_lim.eventually (Metric.ball_mem_nhds xStar hε),
      hW_lim.eventually (Iio_mem_nhds hη)] with t ht1 ht2 ht3
    exact ⟨ht1, ht2, ht3⟩
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hev
  set T₀ : ℝ := max T₁ 1
  have hT₀_ge : 1 ≤ T₀ := le_max_right T₁ 1
  have hT₀_nn : 0 ≤ T₀ := by linarith
  have hball_ge : ∀ t ≥ T₀, x t ∈ ball xStar ε := fun t ht ↦
    (hT₁ t ((le_max_left T₁ 1).trans ht)).2.1
  have hW_lt_ge : ∀ t ≥ T₀, W t < η := fun t ht ↦
    (hT₁ t ((le_max_left T₁ 1).trans ht)).2.2
  refine ⟨T₀, hT₀_ge, L, hL_pos, hW_lt_ge, fun hW_pos ↦ ?_⟩
  obtain ⟨hsol, hρ, _, _⟩ := isEnergeticWith_iff.1 h_en
  obtain ⟨_, hx_ac, v₁, v₂, _, hv_ae⟩ := isNewtonSolution_iff.1 hsol
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have hLMθ : 0 < L * M * (1 - θ) := by positivity
  have h_ae_diff : ∀ᵐ t ∂(volume.restrict (Ioi T₀)),
      (ρ / (L * M * (1 - θ)) ^ 2) * (W t) ^ (2 * θ) ≤ -deriv W t := by
    have h_ae_en := ae_restrict_of_ae_restrict_of_subset
      (show Ioi T₀ ⊆ Ioi (0 : ℝ) from fun t ht ↦ hT₀_nn.trans_lt ht)
      (h_en.ae_mul_norm_deriv_sq_le_neg_deriv_objFun hstand.ne_bot hstand.dom_x₀)
    have h_ae_v := ae_restrict_of_ae_restrict_of_subset
      (show Ioi T₀ ⊆ Ici (0 : ℝ) from fun t ht ↦ hT₀_nn.trans ht.le) hv_ae
    filter_upwards [h_ae_en, h_ae_v, ae_restrict_mem measurableSet_Ioi] with t ht_en ht_v ht_mem
    have ht_ge : T₀ ≤ t := ht_mem.le
    have ht_nn : 0 ≤ t := hT₀_nn.trans ht_ge
    have hWt_pos : 0 < W t := hW_pos t ht_ge
    have hWt_lt : W t < η := hW_lt_ge t ht_ge
    have hx_ball_η : x t ∈ ball xStar η :=
      Metric.ball_subset_ball (min_le_left _ _) (hball_ge t ht_ge)
    have hx_ball_r : x t ∈ ball xStar r_F :=
      Metric.ball_subset_ball (min_le_right _ _) (hball_ge t ht_ge)
    have hkl := hKL.one_le_deriv_mul_norm hx_ball_η (h_en.objFun_ne_top hstand.dom_x₀ ht_nn)
      (by linarith [hWt_pos]) (by linarith [hWt_lt]) ht_v.1 ht_v.2.1
    rw [deriv_power_desing hWt_pos] at hkl
    have hlip_t : ‖v₁ t + v₂ t‖ ≤ L * ‖deriv x t‖ := by
      have h1 := graphicalDerivSingle_norm_le_of_lipschitzOn
        ⟨ball xStar r_F, Metric.isOpen_ball.mem_nhds hx_ball_r, hLipF.mono hr_F_sub⟩ ht_v.2.2
      rw [norm_neg] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hLF_le (norm_nonneg _))
    have h1 : 1 ≤ L * M * (1 - θ) * (W t) ^ (-θ) * ‖deriv x t‖ := by
      have hpos : 0 < M * (1 - θ) * (W t) ^ (-θ) := by positivity
      calc (1 : ℝ) ≤ M * (1 - θ) * (W t) ^ (-θ) * ‖v₁ t + v₂ t‖ := hkl
        _ ≤ M * (1 - θ) * (W t) ^ (-θ) * (L * ‖deriv x t‖) :=
            mul_le_mul_of_nonneg_left hlip_t hpos.le
        _ = L * M * (1 - θ) * (W t) ^ (-θ) * ‖deriv x t‖ := by ring
    have h2 : (W t) ^ θ ≤ L * M * (1 - θ) * ‖deriv x t‖ := by
      have hpow_pos : 0 < (W t) ^ θ := Real.rpow_pos_of_pos hWt_pos θ
      have hmul : (W t) ^ θ * (W t) ^ (-θ) = 1 := by
        rw [← Real.rpow_add hWt_pos, add_neg_cancel, Real.rpow_zero]
      calc (W t) ^ θ = (W t) ^ θ * 1 := (mul_one _).symm
        _ ≤ (W t) ^ θ * (L * M * (1 - θ) * (W t) ^ (-θ) * ‖deriv x t‖) :=
            mul_le_mul_of_nonneg_left h1 hpow_pos.le
        _ = L * M * (1 - θ) * ((W t) ^ θ * (W t) ^ (-θ)) * ‖deriv x t‖ := by ring
        _ = L * M * (1 - θ) * ‖deriv x t‖ := by rw [hmul, mul_one]
    have hsq : (W t) ^ (2 * θ) ≤ (L * M * (1 - θ)) ^ 2 * ‖deriv x t‖ ^ 2 := by
      have hpow_sq : ((W t) ^ θ) ^ 2 = (W t) ^ (2 * θ) := by
        rw [← Real.rpow_natCast ((W t) ^ θ) 2, ← Real.rpow_mul hWt_pos.le]
        norm_num [mul_comm]
      have hle := pow_le_pow_left₀ (Real.rpow_nonneg hWt_pos.le θ) h2 2
      rw [hpow_sq, mul_pow] at hle
      exact hle
    have hdW : deriv W t = deriv (fun s ↦ (objFun φ₁ φ₂ (x s)).toReal) t := by
      dsimp [W]; exact deriv_sub_const _
    rw [hdW]
    calc (ρ / (L * M * (1 - θ)) ^ 2) * (W t) ^ (2 * θ)
        ≤ (ρ / (L * M * (1 - θ)) ^ 2) * ((L * M * (1 - θ)) ^ 2 * ‖deriv x t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ρ * ‖deriv x t‖ ^ 2 := by field_simp [hLMθ.ne']
      _ ≤ -deriv (fun s ↦ (objFun φ₁ φ₂ (x s)).toReal) t := ht_en
  refine ⟨h_ae_diff, fun s hs ↦ ?_⟩
  have hnorm_le : ∀ b ≥ s, ‖x b - x s‖ ≤ (L * M / ρ) * (W s) ^ (1 - θ) := fun b hb ↦ by
    have hs0 : 0 ≤ s := hT₀_nn.trans hs
    have hLip_on : ∀ t ∈ Ioo s b, ∃ U ∈ 𝓝 (x t), LipschitzOnWith L_F F U := fun t ht ↦
      ⟨ball xStar r_F, Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (min_le_right _ _) (hball_ge t (hs.trans ht.1.le))),
        hLipF.mono hr_F_sub⟩
    have hx_ball_on : ∀ t ∈ Ioo s b, x t ∈ ball xStar η := fun t ht ↦
      Metric.ball_subset_ball (min_le_left _ _) (hball_ge t (hs.trans ht.1.le))
    have hint_le := integral_norm_deriv_le_sub_psi hstand h_en hKL hL_pos hLF_le hLip_on
      hs0 hb hx_ball_on (fun t ht ↦ hW_pos t (hs.trans ht.1))
      (fun t ht ↦ hW_lt_ge t (hs.trans ht.1))
    have hψb_nn : 0 ≤ M * (W b) ^ (1 - θ) := by
      have := hW_pos b (hs.trans hb); positivity
    have hftc : x b - x s = ∫ τ in s..b, deriv x τ :=
      (((hx_ac b (hs0.trans hb)).mono hs0 hb le_rfl).integral_deriv_eq_sub hb).symm
    calc ‖x b - x s‖
        = ‖∫ τ in s..b, deriv x τ‖ := by rw [hftc]
      _ ≤ ∫ τ in s..b, ‖deriv x τ‖ := intervalIntegral.norm_integral_le_integral_norm hb
      _ ≤ (L / ρ) * (M * (W s) ^ (1 - θ) - M * (W b) ^ (1 - θ)) := hint_le
      _ ≤ (L / ρ) * (M * (W s) ^ (1 - θ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_pos hL_pos hρ).le
      _ = (L * M / ρ) * (W s) ^ (1 - θ) := by ring
  have hlim_norm : Tendsto (fun b ↦ ‖x b - x s‖) atTop (𝓝 ‖xStar - x s‖) :=
    (hx_lim.sub tendsto_const_nhds).norm
  have hle := le_of_tendsto hlim_norm (Filter.eventually_of_mem (eventually_ge_atTop s) hnorm_le)
  rwa [norm_sub_rev] at hle

/-- Finite-time convergence under the structured Kurdyka–Łojasiewicz inequality with exponent
`θ ∈ [0, 1/2)`. -/
theorem coro_KL_a {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {x : ℝ → E} {xStar : E} {η M θ : ℝ}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h_en : IsEnergetic φ₁ φ₂ F x₀ x)
    (hxStar : xStar ∈ omegaLimitSet x)
    (hM : 0 < M) (hθ : θ ∈ Ico (0 : ℝ) (1 / 2))
    (hKL : IsStructuredKLWith φ₁ φ₂ xStar η (fun t ↦ M * t ^ (1 - θ))) :
    ∃ T > (0 : ℝ), ∀ t ≥ T,
      x t = xStar ∧ objFun φ₁ φ₂ (x t) = objFun φ₁ φ₂ xStar := by
  obtain ⟨ρ, hρ_en⟩ := isEnergetic_iff.1 h_en
  have hρ : 0 < ρ := (isEnergeticWith_iff.1 hρ_en).2.1
  obtain ⟨T₀, hT₀_ge, L, hL_pos, _, htail⟩ :=
    kl_power_tail_bounds hstand hρ_en hxStar hM ⟨hθ.1, by linarith [hθ.2]⟩ hKL
  let W : ℝ → ℝ := fun t ↦ (objFun φ₁ φ₂ (x t)).toReal - (objFun φ₁ φ₂ xStar).toReal
  have hge := (objFun_toReal_ge_and_tendsto hstand hρ_en hxStar).1
  by_cases hhit : ∃ t₀ ≥ T₀, W t₀ = 0
  · obtain ⟨t₀, ht₀, hWt₀⟩ := hhit
    have ht₀_pos : 0 < t₀ := by linarith
    refine ⟨t₀, ht₀_pos, eventually_eq_const_of_toReal_eq hstand hρ_en hxStar ht₀_pos.le
      (sub_eq_zero.1 hWt₀)⟩
  exfalso
  push Not at hhit
  have hW_pos : ∀ t ≥ T₀, 0 < W t := fun t ht ↦
    lt_of_le_of_ne (sub_nonneg.2 (hge t (by linarith))) (Ne.symm (hhit t ht))
  obtain ⟨h_ae_diff, _⟩ := htail hW_pos
  have hW_anti : AntitoneOn W (Ici T₀) := fun u hu v hv huv ↦
    sub_le_sub_right (hρ_en.antitoneOn_toReal_objFun hstand.ne_bot hstand.dom_x₀
      (show (0 : ℝ) ≤ u by linarith [mem_Ici.1 hu])
      (show (0 : ℝ) ≤ v by linarith [mem_Ici.1 hv]) huv) _
  set p : ℝ := 1 - 2 * θ
  have hp : 0 < p := by dsimp [p]; linarith [hθ.2]
  have h1θ : 0 < 1 - θ := by linarith [hθ.2]
  set α : ℝ := ρ / (L * M * (1 - θ)) ^ 2
  have hα : 0 < α := by dsimp [α]; positivity
  let g : ℝ → ℝ := fun t ↦ (W t) ^ p
  have hg_anti : AntitoneOn g (Ici T₀) := fun u hu v hv huv ↦
    Real.rpow_le_rpow (hW_pos v hv).le (hW_anti hu hv huv) hp.le
  have h_ae_g : ∀ᵐ t ∂(volume.restrict (Ioi T₀)), p * α ≤ -deriv g t := by
    filter_upwards [h_ae_diff, antitoneOn_Ici_ae_hasDerivAt hW_anti,
      ae_restrict_mem measurableSet_Ioi] with t ht_diff ht_dW ht_mem
    have hWt_pos : 0 < W t := hW_pos t ht_mem.le
    have hg_d : HasDerivAt g (p * (W t) ^ (p - 1) * deriv W t) t :=
      (Real.hasDerivAt_rpow_const (Or.inl hWt_pos.ne')).comp t ht_dW.1
    have hderiv_g : -deriv g t = p * (W t) ^ (-2 * θ) * (-deriv W t) := by
      rw [hg_d.deriv, show p - 1 = -2 * θ by dsimp [p]; ring]; ring
    have hcancel : (W t) ^ (-2 * θ) * (W t) ^ (2 * θ) = 1 := by
      rw [← Real.rpow_add hWt_pos, show -2 * θ + 2 * θ = 0 by ring, Real.rpow_zero]
    rw [hderiv_g]
    calc p * α
        = p * ((W t) ^ (-2 * θ) * (W t) ^ (2 * θ)) * α := by rw [hcancel, mul_one]
      _ = p * (W t) ^ (-2 * θ) * (α * (W t) ^ (2 * θ)) := by ring
      _ ≤ p * (W t) ^ (-2 * θ) * (-deriv W t) :=
          mul_le_mul_of_nonneg_left ht_diff (by positivity)
  set t₁ : ℝ := T₀ + (g T₀ + 1) / (p * α)
  have hg0_pos : 0 < g T₀ := Real.rpow_pos_of_pos (hW_pos T₀ le_rfl) p
  have ht₁_gt : T₀ < t₁ := by
    dsimp [t₁]
    linarith [div_pos (by linarith : 0 < g T₀ + 1) (mul_pos hp hα)]
  have h_ae_ioc : ∀ᵐ t ∂(volume.restrict (Ioc T₀ t₁)), p * α ≤ -deriv g t :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self h_ae_g
  have hmono := MeasureTheory.integral_mono_ae
    (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁_gt.le).1
      (antitoneOn_intervalIntegrable_deriv ht₁_gt.le (hg_anti.mono Icc_subset_Ici_self)).neg)
    h_ae_ioc
  simp_rw [← intervalIntegral.integral_of_le ht₁_gt.le] at hmono
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hsub := hmono.trans (antitoneOn_integral_neg_deriv_le_sub ht₁_gt.le
    (hg_anti.mono Icc_subset_Ici_self))
  have hg1_nn : 0 ≤ g t₁ := Real.rpow_nonneg (hW_pos t₁ ht₁_gt.le).le p
  have hlhs : (t₁ - T₀) * (p * α) = g T₀ + 1 := by
    dsimp [t₁]
    have hne : p * α ≠ 0 := (mul_pos hp hα).ne'
    field_simp [hne]
    ring
  linarith

/-- Exponential convergence rate under the structured Kurdyka–Łojasiewicz inequality with exponent
`θ = 1/2`. -/
theorem coro_KL_b {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {x : ℝ → E} {xStar : E} {η M : ℝ}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h_en : IsEnergetic φ₁ φ₂ F x₀ x)
    (hxStar : xStar ∈ omegaLimitSet x)
    (hM : 0 < M)
    (hKL : IsStructuredKLWith φ₁ φ₂ xStar η (fun t ↦ M * t ^ (1 - (1 / 2 : ℝ)))) :
    ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ T > (0 : ℝ), ∀ t ≥ T,
      (objFun φ₁ φ₂ (x t)).toReal - (objFun φ₁ φ₂ xStar).toReal ≤ β * Real.exp (-α * t) ∧
      ‖x t - xStar‖ ≤ β * Real.exp (-α * t / 2) := by
  obtain ⟨ρ, hρ_en⟩ := isEnergetic_iff.1 h_en
  have hρ : 0 < ρ := (isEnergeticWith_iff.1 hρ_en).2.1
  obtain ⟨T₀, hT₀_ge, L, hL_pos, _, htail⟩ :=
    kl_power_tail_bounds hstand hρ_en hxStar hM (by constructor <;> norm_num) hKL
  let W : ℝ → ℝ := fun t ↦ (objFun φ₁ φ₂ (x t)).toReal - (objFun φ₁ φ₂ xStar).toReal
  have hge := (objFun_toReal_ge_and_tendsto hstand hρ_en hxStar).1
  by_cases hhit : ∃ t₀ ≥ T₀, W t₀ = 0
  · obtain ⟨t₀, ht₀, hWt₀⟩ := hhit
    have ht₀_pos : 0 < t₀ := by linarith
    have hconst := eventually_eq_const_of_toReal_eq hstand hρ_en hxStar ht₀_pos.le
      (sub_eq_zero.1 hWt₀)
    refine ⟨1, one_pos, 1, one_pos, t₀, ht₀_pos, fun t ht ↦ ?_⟩
    obtain ⟨hxt, _⟩ := hconst t ht
    rw [hxt, sub_self, sub_self, norm_zero]
    exact ⟨by positivity, by positivity⟩
  push Not at hhit
  have hW_pos : ∀ t ≥ T₀, 0 < W t := fun t ht ↦
    lt_of_le_of_ne (sub_nonneg.2 (hge t (by linarith))) (Ne.symm (hhit t ht))
  obtain ⟨h_ae_diff, h_dist_le⟩ := htail hW_pos
  have hW_anti : AntitoneOn W (Ici T₀) := fun u hu v hv huv ↦
    sub_le_sub_right (hρ_en.antitoneOn_toReal_objFun hstand.ne_bot hstand.dom_x₀
      (show (0 : ℝ) ≤ u by linarith [mem_Ici.1 hu])
      (show (0 : ℝ) ≤ v by linarith [mem_Ici.1 hv]) huv) _
  set α : ℝ := ρ / (L * M * (1 - (1 / 2 : ℝ))) ^ 2
  have hα : 0 < α := by positivity
  let g : ℝ → ℝ := fun t ↦ Real.log (W t)
  have hg_anti : AntitoneOn g (Ici T₀) := fun u hu v hv huv ↦
    Real.log_le_log (hW_pos v hv) (hW_anti hu hv huv)
  have h_ae_g : ∀ᵐ t ∂(volume.restrict (Ioi T₀)), α ≤ -deriv g t := by
    filter_upwards [h_ae_diff, antitoneOn_Ici_ae_hasDerivAt hW_anti,
      ae_restrict_mem measurableSet_Ioi] with t ht_diff ht_dW ht_mem
    have hWt_pos : 0 < W t := hW_pos t ht_mem.le
    have hg_d : HasDerivAt g ((W t)⁻¹ * deriv W t) t :=
      (Real.hasDerivAt_log hWt_pos.ne').comp t ht_dW.1
    have hderiv_g : -deriv g t = (W t)⁻¹ * (-deriv W t) := by rw [hg_d.deriv]; ring
    have hdiff1 : α * W t ≤ -deriv W t := by
      simpa only [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] using ht_diff
    rw [hderiv_g]
    calc α = (W t)⁻¹ * (α * W t) := by field_simp [hWt_pos.ne']
      _ ≤ (W t)⁻¹ * (-deriv W t) := mul_le_mul_of_nonneg_left hdiff1 (inv_nonneg.2 hWt_pos.le)
  set C₁ : ℝ := W T₀ * Real.exp (α * T₀)
  have hC₁_pos : 0 < C₁ := mul_pos (hW_pos T₀ le_rfl) (Real.exp_pos _)
  set C₂ : ℝ := (L * M / ρ) * C₁ ^ (1 / 2 : ℝ)
  have hC₂_pos : 0 < C₂ := by positivity
  set β : ℝ := max C₁ C₂
  have hβ_pos : 0 < β := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  refine ⟨α, hα, β, hβ_pos, T₀, by linarith, fun t ht ↦ ?_⟩
  have h_ae_ioc : ∀ᵐ τ ∂(volume.restrict (Ioc T₀ t)), α ≤ -deriv g τ :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self h_ae_g
  have hmono := MeasureTheory.integral_mono_ae
    (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1
      (antitoneOn_intervalIntegrable_deriv ht (hg_anti.mono Icc_subset_Ici_self)).neg)
    h_ae_ioc
  simp_rw [← intervalIntegral.integral_of_le ht] at hmono
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hsub := hmono.trans (antitoneOn_integral_neg_deriv_le_sub ht
    (hg_anti.mono Icc_subset_Ici_self))
  have hlog_le : Real.log (W t) ≤ Real.log (W T₀) + α * T₀ + (-α * t) := by
    change (t - T₀) * α ≤ Real.log (W T₀) - Real.log (W t) at hsub
    linarith
  have hW_le : W t ≤ C₁ * Real.exp (-α * t) := by
    have hexp := Real.exp_le_exp.2 hlog_le
    rw [Real.exp_log (hW_pos t ht), Real.exp_add, Real.exp_add,
      Real.exp_log (hW_pos T₀ le_rfl)] at hexp
    exact hexp
  have hx_le : ‖x t - xStar‖ ≤ C₂ * Real.exp (-α * t / 2) := by
    have h1 := h_dist_le t ht
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
    have h2 : (W t) ^ (1 / 2 : ℝ) ≤ (C₁ * Real.exp (-α * t)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (hW_pos t ht).le hW_le (by norm_num)
    have h3 : (C₁ * Real.exp (-α * t)) ^ (1 / 2 : ℝ) =
        C₁ ^ (1 / 2 : ℝ) * Real.exp (-α * t / 2) := by
      rw [Real.mul_rpow hC₁_pos.le (Real.exp_pos _).le,
        Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      ring_nf
    calc ‖x t - xStar‖
        ≤ (L * M / ρ) * (W t) ^ (1 / 2 : ℝ) := h1
      _ ≤ (L * M / ρ) * (C₁ ^ (1 / 2 : ℝ) * Real.exp (-α * t / 2)) :=
          mul_le_mul_of_nonneg_left (h3 ▸ h2) (by positivity)
      _ = C₂ * Real.exp (-α * t / 2) := by dsimp [C₂]; ring
  exact ⟨hW_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
    hx_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩

/-- Sharp algebraic convergence rate under the structured Kurdyka–Łojasiewicz inequality with
exponent `θ ∈ (1/2, 1)`. -/
theorem coro_KL_c {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {x : ℝ → E} {xStar : E} {η M θ : ℝ}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h_en : IsEnergetic φ₁ φ₂ F x₀ x)
    (hxStar : xStar ∈ omegaLimitSet x)
    (hM : 0 < M) (hθ : θ ∈ Ioo (1 / 2 : ℝ) 1)
    (hKL : IsStructuredKLWith φ₁ φ₂ xStar η (fun t ↦ M * t ^ (1 - θ))) :
    ∃ G > (0 : ℝ), ∃ T > (0 : ℝ), ∀ t ≥ T,
      ‖x t - xStar‖ ≤ G * t ^ ((1 - θ) / (1 - 2 * θ)) ∧
      (objFun φ₁ φ₂ (x t)).toReal - (objFun φ₁ φ₂ xStar).toReal ≤ G * t ^ (1 / (1 - 2 * θ)) := by
  obtain ⟨ρ, hρ_en⟩ := isEnergetic_iff.1 h_en
  have hρ : 0 < ρ := (isEnergeticWith_iff.1 hρ_en).2.1
  obtain ⟨T₀, hT₀_ge, L, hL_pos, _, htail⟩ :=
    kl_power_tail_bounds hstand hρ_en hxStar hM ⟨by linarith [hθ.1], hθ.2⟩ hKL
  let W : ℝ → ℝ := fun t ↦ (objFun φ₁ φ₂ (x t)).toReal - (objFun φ₁ φ₂ xStar).toReal
  have hge := (objFun_toReal_ge_and_tendsto hstand hρ_en hxStar).1
  by_cases hhit : ∃ t₀ ≥ T₀, W t₀ = 0
  · obtain ⟨t₀, ht₀, hWt₀⟩ := hhit
    have ht₀_pos : 0 < t₀ := by linarith
    have hconst := eventually_eq_const_of_toReal_eq hstand hρ_en hxStar ht₀_pos.le
      (sub_eq_zero.1 hWt₀)
    refine ⟨1, one_pos, t₀, ht₀_pos, fun t ht ↦ ?_⟩
    obtain ⟨hxt, _⟩ := hconst t ht
    have ht_pos : 0 < t := ht₀_pos.trans_le ht
    rw [hxt, sub_self, sub_self, norm_zero]
    exact ⟨by positivity, by positivity⟩
  push Not at hhit
  have hW_pos : ∀ t ≥ T₀, 0 < W t := fun t ht ↦
    lt_of_le_of_ne (sub_nonneg.2 (hge t (by linarith))) (Ne.symm (hhit t ht))
  obtain ⟨h_ae_diff, h_dist_le⟩ := htail hW_pos
  have hW_anti : AntitoneOn W (Ici T₀) := fun u hu v hv huv ↦
    sub_le_sub_right (hρ_en.antitoneOn_toReal_objFun hstand.ne_bot hstand.dom_x₀
      (show (0 : ℝ) ≤ u by linarith [mem_Ici.1 hu])
      (show (0 : ℝ) ≤ v by linarith [mem_Ici.1 hv]) huv) _
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have h2θ1 : 0 < 2 * θ - 1 := by linarith [hθ.1]
  have h12θ_neg : 1 - 2 * θ < 0 := by linarith [hθ.1]
  set α : ℝ := ρ / (L * M * (1 - θ)) ^ 2
  have hα : 0 < α := by positivity
  let g : ℝ → ℝ := fun t ↦ (W t) ^ (1 - 2 * θ)
  have hg_mono : MonotoneOn g (Ici T₀) := fun u hu v hv huv ↦
    Real.rpow_le_rpow_of_nonpos (hW_pos v hv) (hW_anti hu hv huv) h12θ_neg.le
  have h_ae_g : ∀ᵐ t ∂(volume.restrict (Ioi T₀)), (2 * θ - 1) * α ≤ deriv g t := by
    filter_upwards [h_ae_diff, antitoneOn_Ici_ae_hasDerivAt hW_anti,
      ae_restrict_mem measurableSet_Ioi] with t ht_diff ht_dW ht_mem
    have hWt_pos : 0 < W t := hW_pos t ht_mem.le
    have hg_d : HasDerivAt g ((1 - 2 * θ) * (W t) ^ ((1 - 2 * θ) - 1) * deriv W t) t :=
      (Real.hasDerivAt_rpow_const (Or.inl hWt_pos.ne')).comp t ht_dW.1
    have hderiv_g : deriv g t = (2 * θ - 1) * (W t) ^ (-2 * θ) * (-deriv W t) := by
      rw [hg_d.deriv, show (1 - 2 * θ) - 1 = -2 * θ by ring]; ring
    have hcancel : (W t) ^ (-2 * θ) * (W t) ^ (2 * θ) = 1 := by
      rw [← Real.rpow_add hWt_pos, show -2 * θ + 2 * θ = 0 by ring, Real.rpow_zero]
    rw [hderiv_g]
    calc (2 * θ - 1) * α
        = (2 * θ - 1) * ((W t) ^ (-2 * θ) * (W t) ^ (2 * θ)) * α := by rw [hcancel, mul_one]
      _ = (2 * θ - 1) * (W t) ^ (-2 * θ) * (α * (W t) ^ (2 * θ)) := by ring
      _ ≤ (2 * θ - 1) * (W t) ^ (-2 * θ) * (-deriv W t) :=
          mul_le_mul_of_nonneg_left ht_diff (by positivity)
  set c : ℝ := (2 * θ - 1) * α / 2
  have hc : 0 < c := by positivity
  set C_W : ℝ := c ^ (1 / (1 - 2 * θ))
  have hCW_pos : 0 < C_W := Real.rpow_pos_of_pos hc _
  set C_x : ℝ := (L * M / ρ) * C_W ^ (1 - θ)
  have hCx_pos : 0 < C_x := by positivity
  set G : ℝ := max C_W C_x
  have hG_pos : 0 < G := lt_of_lt_of_le hCW_pos (le_max_left _ _)
  refine ⟨G, hG_pos, 2 * T₀, by linarith, fun t ht ↦ ?_⟩
  have ht_ge : T₀ ≤ t := by linarith
  have ht_pos : 0 < t := by linarith
  have h_ae_ioc : ∀ᵐ τ ∂(volume.restrict (Ioc T₀ t)), (2 * θ - 1) * α ≤ deriv g τ :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self h_ae_g
  have hmono := MeasureTheory.integral_mono_ae
    (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_ge).1
      (monotoneOn_intervalIntegrable_deriv ht_ge (hg_mono.mono Icc_subset_Ici_self)))
    h_ae_ioc
  simp_rw [← intervalIntegral.integral_of_le ht_ge] at hmono
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hsub := hmono.trans (monotoneOn_integral_deriv_le_sub ht_ge
    (hg_mono.mono Icc_subset_Ici_self))
  have hg0_pos : 0 < g T₀ := Real.rpow_pos_of_pos (hW_pos T₀ le_rfl) _
  have hct_le : c * t ≤ (W t) ^ (1 - 2 * θ) := by
    have hhalf : t / 2 ≤ t - T₀ := by linarith
    have h1 : c * t ≤ (t - T₀) * ((2 * θ - 1) * α) := by
      calc c * t = (t / 2) * ((2 * θ - 1) * α) := by dsimp [c]; ring
        _ ≤ (t - T₀) * ((2 * θ - 1) * α) := mul_le_mul_of_nonneg_right hhalf (by positivity)
    exact h1.trans (by linarith : (t - T₀) * ((2 * θ - 1) * α) ≤ g t)
  have hinv_neg : 1 / (1 - 2 * θ) < 0 := div_neg_of_pos_of_neg one_pos h12θ_neg
  have hW_le : W t ≤ C_W * t ^ (1 / (1 - 2 * θ)) := by
    have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hc ht_pos) hct_le hinv_neg.le
    rw [← Real.rpow_mul (hW_pos t ht_ge).le, mul_one_div_cancel h12θ_neg.ne, Real.rpow_one,
      Real.mul_rpow hc.le ht_pos.le] at hpow
    exact hpow
  have hx_le : ‖x t - xStar‖ ≤ C_x * t ^ ((1 - θ) / (1 - 2 * θ)) := by
    have h1 := h_dist_le t ht_ge
    have h2 : (W t) ^ (1 - θ) ≤ (C_W * t ^ (1 / (1 - 2 * θ))) ^ (1 - θ) :=
      Real.rpow_le_rpow (hW_pos t ht_ge).le hW_le h1θ.le
    have h3 : (C_W * t ^ (1 / (1 - 2 * θ))) ^ (1 - θ) =
        C_W ^ (1 - θ) * t ^ ((1 - θ) / (1 - 2 * θ)) := by
      rw [Real.mul_rpow hCW_pos.le (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_mul ht_pos.le, one_div_mul_eq_div]
    calc ‖x t - xStar‖
        ≤ (L * M / ρ) * (W t) ^ (1 - θ) := h1
      _ ≤ (L * M / ρ) * (C_W ^ (1 - θ) * t ^ ((1 - θ) / (1 - 2 * θ))) :=
          mul_le_mul_of_nonneg_left (h3 ▸ h2) (by positivity)
      _ = C_x * t ^ ((1 - θ) / (1 - 2 * θ)) := by dsimp [C_x]; ring
  exact ⟨hx_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg ht_pos.le _)),
    hW_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg ht_pos.le _))⟩

/-- Combined convergence rates under the power-type structured Kurdyka–Łojasiewicz inequality with
exponent `θ ∈ [0, 1)`. -/
theorem coro_KL {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {x : ℝ → E} {xStar : E} {η M θ : ℝ}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h_en : IsEnergetic φ₁ φ₂ F x₀ x)
    (hxStar : xStar ∈ omegaLimitSet x)
    (hM : 0 < M) (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hKL : IsStructuredKLWith φ₁ φ₂ xStar η (fun t ↦ M * t ^ (1 - θ))) :
    ∃ T > (0 : ℝ),
      (θ ∈ Ico (0 : ℝ) (1 / 2) →
        ∀ t ≥ T, x t = xStar ∧ objFun φ₁ φ₂ (x t) = objFun φ₁ φ₂ xStar) ∧
      (θ = 1 / 2 →
        ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∀ t ≥ T,
          (objFun φ₁ φ₂ (x t)).toReal - (objFun φ₁ φ₂ xStar).toReal ≤ β * Real.exp (-α * t) ∧
          ‖x t - xStar‖ ≤ β * Real.exp (-α * t / 2)) ∧
      (θ ∈ Ioo (1 / 2 : ℝ) 1 →
        ∃ G > (0 : ℝ), ∀ t ≥ T,
          ‖x t - xStar‖ ≤ G * t ^ ((1 - θ) / (1 - 2 * θ)) ∧
          (objFun φ₁ φ₂ (x t)).toReal - (objFun φ₁ φ₂ xStar).toReal ≤
            G * t ^ (1 / (1 - 2 * θ))) := by
  rcases lt_trichotomy θ (1 / 2 : ℝ) with hlt | rfl | hgt
  · obtain ⟨T, hT, hconv⟩ := coro_KL_a hstand h_en hxStar hM ⟨hθ.1, hlt⟩ hKL
    exact ⟨T, hT, fun _ ↦ hconv, fun heq ↦ absurd heq hlt.ne,
      fun hmem ↦ absurd hlt (not_lt.2 hmem.1.le)⟩
  · obtain ⟨α, hα, β, hβ, T, hT, hrate⟩ := coro_KL_b hstand h_en hxStar hM hKL
    exact ⟨T, hT, fun hmem ↦ absurd hmem.2 (lt_irrefl _),
      fun _ ↦ ⟨α, hα, β, hβ, hrate⟩, fun hmem ↦ absurd hmem.1 (lt_irrefl _)⟩
  · obtain ⟨G, hG, T, hT, hrate⟩ := coro_KL_c hstand h_en hxStar hM ⟨hgt, hθ.2⟩ hKL
    exact ⟨T, hT, fun hmem ↦ absurd hgt (not_lt.2 hmem.2.le),
      fun heq ↦ absurd heq.symm hgt.ne, fun _ ↦ ⟨G, hG, hrate⟩⟩

end ConvergenceRates

end Papers.arxiv_2412_05952
