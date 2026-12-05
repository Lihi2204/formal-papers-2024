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

public import Papers.arxiv_2412_05952.Preliminaries

import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Chain Rules and Numerical Bound (`arXiv:2412.05952`, Appendix A)

Appendix A chain rules and elementary quadratic inequality for
*A Newton-Like Dynamical System for Nonsmooth and Nonconvex Optimization* (`arXiv:2412.05952`):
the Fréchet subgradient chain rule (`lemma_chain_rule`), pointwise Clarke directional-derivative
sandwich (`deriv_comp_le_clarkeDirDeriv`), upper semicontinuity and interval integrability of the
Clarke directional derivative, the conservative Clarke chain rule equivalence
(`chain_rule_clarke_on`, `chain_rule_clarke`), and the quadratic numerical bound (`numbers_lemma`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2412_05952

section ChainRulesAndNumbers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **Lemma `lemma_chain_rule`**: If `x` and `φ ∘ x` are differentiable at `t` (with `φ ∘ x` finite
near `t`), then for every Fréchet subgradient `v ∈ ∂̂φ(x(t))`,
`d/dt (φ ∘ x)(t) = ⟨v, ẋ(t)⟩`. -/
theorem lemma_chain_rule {φ : E → EReal} {x : ℝ → E} {t : ℝ} {dx' : E} {dφ : ℝ}
    (hfin : ∀ᶠ s in 𝓝 t, φ (x s) ≠ ⊥ ∧ φ (x s) ≠ ⊤)
    (hx : HasDerivAt x dx' t)
    (hφx : HasDerivAt (fun s ↦ (φ (x s)).toReal) dφ t)
    {v : E} (hv : v ∈ VariationalAnalysis.innerFrechetSubdiff φ (x t)) :
    dφ = ⟪v, dx'⟫_ℝ := by
  have hxt_fin := hfin.self_of_nhds
  have hle_pos : ∀ eps > (0 : ℝ), ⟪v, dx'⟫_ℝ - eps * ‖dx'‖ ≤ dφ := by
    intro eps heps
    obtain ⟨delta, hdelta, hsub⟩ :=
      (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 hv).2.2 eps heps
    have hx_ev : ∀ᶠ s in 𝓝[>] t, ‖x s - x t‖ < delta ∧ φ (x s) ≠ ⊥ ∧ φ (x s) ≠ ⊤ :=
      Filter.Eventually.and
        (((hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (Metric.ball_mem_nhds (x t) hdelta)).mono fun _ h ↦ by rwa [dist_eq_norm] at h)
        (hfin.filter_mono nhdsWithin_le_nhds)
    have hslope_lb : ∀ᶠ s in 𝓝[>] t,
        ⟪v, (s - t)⁻¹ • (x s - x t)⟫_ℝ - eps * ‖(s - t)⁻¹ • (x s - x t)‖ ≤
          (s - t)⁻¹ * ((φ (x s)).toReal - (φ (x t)).toReal) := by
      filter_upwards [hx_ev, self_mem_nhdsWithin] with s ⟨hs_ball, hs_bot, hs_top⟩ hst
      have hst_pos : 0 < s - t := sub_pos.2 hst
      have hineq := hsub (x s) hs_ball
      have hxs_coe : φ (x s) = ((φ (x s)).toReal : EReal) :=
        (EReal.coe_toReal hs_top hs_bot).symm
      rw [hxs_coe, EReal.coe_le_coe_iff] at hineq
      have h1 : ⟪v, x s - x t⟫_ℝ - eps * ‖x s - x t‖ ≤
          (φ (x s)).toReal - (φ (x t)).toReal := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hst_pos.le)
      rwa [mul_sub, ← real_inner_smul_right,
        show (s - t)⁻¹ * (eps * ‖x s - x t‖) = eps * ‖(s - t)⁻¹ • (x s - x t)‖ by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hst_pos.le)]; ring] at h2
    have hlim_lhs : Tendsto
        (fun s ↦ ⟪v, (s - t)⁻¹ • (x s - x t)⟫_ℝ - eps * ‖(s - t)⁻¹ • (x s - x t)‖)
        (𝓝[>] t) (𝓝 (⟪v, dx'⟫_ℝ - eps * ‖dx'‖)) := by
      have hslope_x : Tendsto (fun s ↦ (s - t)⁻¹ • (x s - x t)) (𝓝[>] t) (𝓝 dx') := by
        refine (hasDerivAt_iff_tendsto_slope.1 hx).mono_left
          (nhdsWithin_mono t (fun _ h ↦ ne_of_gt h)) |>.congr fun s ↦ ?_
        simp [slope_def_module]
      exact ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hslope_x).sub
        (tendsto_const_nhds.mul hslope_x.norm)
    have hlim_rhs : Tendsto (fun s ↦ (s - t)⁻¹ * ((φ (x s)).toReal - (φ (x t)).toReal))
        (𝓝[>] t) (𝓝 dφ) := by
      refine (hasDerivAt_iff_tendsto_slope.1 hφx).mono_left
        (nhdsWithin_mono t (fun _ h ↦ ne_of_gt h)) |>.congr fun s ↦ ?_
      simp [slope_def_field, div_eq_inv_mul]
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hslope_lb
  have hle_neg : ∀ eps > (0 : ℝ), dφ ≤ ⟪v, dx'⟫_ℝ + eps * ‖dx'‖ := by
    intro eps heps
    obtain ⟨delta, hdelta, hsub⟩ :=
      (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 hv).2.2 eps heps
    have hx_ev : ∀ᶠ s in 𝓝[<] t, ‖x s - x t‖ < delta ∧ φ (x s) ≠ ⊥ ∧ φ (x s) ≠ ⊤ :=
      Filter.Eventually.and
        (((hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (Metric.ball_mem_nhds (x t) hdelta)).mono fun _ h ↦ by rwa [dist_eq_norm] at h)
        (hfin.filter_mono nhdsWithin_le_nhds)
    have hslope_ub : ∀ᶠ s in 𝓝[<] t,
        (s - t)⁻¹ * ((φ (x s)).toReal - (φ (x t)).toReal) ≤
          ⟪v, (s - t)⁻¹ • (x s - x t)⟫_ℝ + eps * ‖(s - t)⁻¹ • (x s - x t)‖ := by
      filter_upwards [hx_ev, self_mem_nhdsWithin] with s ⟨hs_ball, hs_bot, hs_top⟩ hst
      have hts_pos : 0 < t - s := sub_pos.2 hst
      have hineq := hsub (x s) hs_ball
      have hxs_coe : φ (x s) = ((φ (x s)).toReal : EReal) :=
        (EReal.coe_toReal hs_top hs_bot).symm
      rw [hxs_coe, EReal.coe_le_coe_iff] at hineq
      have h1 : ⟪v, x s - x t⟫_ℝ - eps * ‖x s - x t‖ ≤
          (φ (x s)).toReal - (φ (x t)).toReal := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hts_pos.le)
      have hinv_neg : (t - s)⁻¹ = -(s - t)⁻¹ := by
        rw [← inv_neg, neg_sub]
      rw [hinv_neg] at h2
      have h_inner : -(s - t)⁻¹ * ⟪v, x s - x t⟫_ℝ = -⟪v, (s - t)⁻¹ • (x s - x t)⟫_ℝ := by
        rw [real_inner_smul_right]; ring
      have h_norm : -(s - t)⁻¹ * (eps * ‖x s - x t‖) = eps * ‖(s - t)⁻¹ • (x s - x t)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_neg (inv_lt_zero.2 (sub_neg.2 hst))]
        ring
      have h_rhs : -(s - t)⁻¹ * ((φ (x s)).toReal - (φ (x t)).toReal) =
          -((s - t)⁻¹ * ((φ (x s)).toReal - (φ (x t)).toReal)) := by ring
      rw [mul_sub, h_inner, h_norm, h_rhs] at h2
      linarith
    have hlim_lhs : Tendsto (fun s ↦ (s - t)⁻¹ * ((φ (x s)).toReal - (φ (x t)).toReal))
        (𝓝[<] t) (𝓝 dφ) := by
      refine (hasDerivAt_iff_tendsto_slope.1 hφx).mono_left
        (nhdsWithin_mono t (fun _ h ↦ ne_of_lt h)) |>.congr fun s ↦ ?_
      simp [slope_def_field, div_eq_inv_mul]
    have hlim_rhs : Tendsto
        (fun s ↦ ⟪v, (s - t)⁻¹ • (x s - x t)⟫_ℝ + eps * ‖(s - t)⁻¹ • (x s - x t)‖)
        (𝓝[<] t) (𝓝 (⟪v, dx'⟫_ℝ + eps * ‖dx'‖)) := by
      have hslope_x : Tendsto (fun s ↦ (s - t)⁻¹ • (x s - x t)) (𝓝[<] t) (𝓝 dx') := by
        refine (hasDerivAt_iff_tendsto_slope.1 hx).mono_left
          (nhdsWithin_mono t (fun _ h ↦ ne_of_lt h)) |>.congr fun s ↦ ?_
        simp [slope_def_module]
      exact ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hslope_x).add
        (tendsto_const_nhds.mul hslope_x.norm)
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hslope_ub
  have h1 : ⟪v, dx'⟫_ℝ ≤ dφ := by
    by_contra hlt
    push Not at hlt
    set eps : ℝ := (⟪v, dx'⟫_ℝ - dφ) / (2 * (‖dx'‖ + 1))
    have heps : 0 < eps := by positivity
    have := hle_pos eps heps
    have hbound : eps * ‖dx'‖ < ⟪v, dx'⟫_ℝ - dφ := by
      have : eps * ‖dx'‖ ≤ (⟪v, dx'⟫_ℝ - dφ) / 2 := by
        calc eps * ‖dx'‖ = ((⟪v, dx'⟫_ℝ - dφ) / 2) * (‖dx'‖ / (‖dx'‖ + 1)) := by
              dsimp [eps]; field_simp
          _ ≤ ((⟪v, dx'⟫_ℝ - dφ) / 2) * 1 := by
              gcongr; exact (div_le_one (by positivity)).2 (by linarith)
          _ = (⟪v, dx'⟫_ℝ - dφ) / 2 := mul_one _
      linarith
    linarith
  have h2 : dφ ≤ ⟪v, dx'⟫_ℝ := by
    by_contra hlt
    push Not at hlt
    set eps : ℝ := (dφ - ⟪v, dx'⟫_ℝ) / (2 * (‖dx'‖ + 1))
    have heps : 0 < eps := by positivity
    have := hle_neg eps heps
    have hbound : eps * ‖dx'‖ < dφ - ⟪v, dx'⟫_ℝ := by
      have : eps * ‖dx'‖ ≤ (dφ - ⟪v, dx'⟫_ℝ) / 2 := by
        calc eps * ‖dx'‖ = ((dφ - ⟪v, dx'⟫_ℝ) / 2) * (‖dx'‖ / (‖dx'‖ + 1)) := by
              dsimp [eps]; field_simp
          _ ≤ ((dφ - ⟪v, dx'⟫_ℝ) / 2) * 1 := by
              gcongr; exact (div_le_one (by positivity)).2 (by linarith)
          _ = (dφ - ⟪v, dx'⟫_ℝ) / 2 := mul_one _
      linarith
    linarith
  exact le_antisymm h2 h1

omit [FiniteDimensional ℝ E] in
/-- Helper: pointwise Clarke sandwich for the derivative of `f ∘ x`. -/
lemma deriv_comp_le_clarkeDirDeriv {f : E → ℝ} {x : ℝ → E} {t : ℝ}
    {v_x : E} {v_f : ℝ}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f (x t))
    (hx : HasDerivAt x v_x t) (hfx : HasDerivAt (f ∘ x) v_f t) :
    -(VariationalAnalysis.clarkeDirDeriv f (x t) (-v_x)).toReal ≤ v_f ∧
      v_f ≤ (VariationalAnalysis.clarkeDirDeriv f (x t) v_x).toReal := by
  obtain ⟨K, hK⟩ := hf
  have h_ub : ∀ w : E, ∀ dfw : ℝ,
      Tendsto (fun h : ℝ ↦ h⁻¹ * (f (x t + h • w) - f (x t))) (𝓝[>] 0) (𝓝 dfw) →
      dfw ≤ (VariationalAnalysis.clarkeDirDeriv f (x t) w).toReal := by
    intro w dfw hw
    have hlimsup : (dfw : EReal) = Filter.limsup
        (fun h : ℝ ↦ (((f (x t + h • w) - f (x t)) / h : ℝ) : EReal)) (𝓝[>] 0) := by
      have ht :
          Tendsto (fun h : ℝ ↦ (((f (x t + h • w) - f (x t)) / h : ℝ) : EReal))
            (𝓝[>] 0) (𝓝 (dfw : EReal)) :=
        (continuous_coe_real_ereal.continuousAt.tendsto.comp hw).congr fun h ↦ by
          dsimp only [Function.comp_apply]; rw [div_eq_inv_mul]
      exact ht.limsup_eq.symm
    have hle_cd : (dfw : EReal) ≤ VariationalAnalysis.clarkeDirDeriv f (x t) w := by
      rw [hlimsup, VariationalAnalysis.clarkeDirDeriv_def]
      have hprod : Tendsto (fun h : ℝ ↦ (x t, h)) (𝓝[>] (0 : ℝ)) (𝓝 (x t) ×ˢ 𝓝[>] (0 : ℝ)) :=
        (tendsto_const_nhds (x := x t)).prodMk tendsto_id
      rw [Filter.limsup_eq, Filter.limsup_eq]
      exact sInf_le_sInf fun b hb ↦ hprod.eventually hb
    rw [← EReal.coe_toReal (hK.clarkeDirDeriv_ne_top w) (hK.clarkeDirDeriv_ne_bot w),
      EReal.coe_le_coe_iff] at hle_cd
    exact hle_cd
  have hid_gt : Tendsto (fun h : ℝ ↦ h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht_pos : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] (0 : ℝ)) (𝓝[≠] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (tendsto_const_nhds (x := t)).add hid_gt)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦ ne_of_gt (by linarith))
  have ht_neg : Tendsto (fun h : ℝ ↦ t - h) (𝓝[>] (0 : ℝ)) (𝓝[≠] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (tendsto_const_nhds (x := t)).sub hid_gt)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦ ne_of_lt (by linarith))
  have h_pos_tend : Tendsto (fun h : ℝ ↦ h⁻¹ * (f (x t + h • v_x) - f (x t)))
      (𝓝[>] 0) (𝓝 v_f) := by
    rcases hK with ⟨hK_nn, U, hU, hLip⟩
    have h1 : Tendsto (fun h : ℝ ↦ h⁻¹ * (f (x (t + h)) - f (x t))) (𝓝[>] 0) (𝓝 v_f) :=
      ((hasDerivAt_iff_tendsto_slope.1 hfx).comp ht_pos).congr fun h ↦ by
        simp [slope_def_field, div_eq_inv_mul, add_sub_cancel_left]
    have h_diff0 : Tendsto (fun h : ℝ ↦ h⁻¹ * (f (x (t + h)) - f (x t + h • v_x)))
        (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hslope_x : Tendsto (fun h : ℝ ↦ h⁻¹ • (x (t + h) - x t)) (𝓝[>] 0) (𝓝 v_x) :=
        ((hasDerivAt_iff_tendsto_slope.1 hx).comp ht_pos).congr fun h ↦ by
          simp [slope_def_module, add_sub_cancel_left]
      have hsub_tend : Tendsto (fun h : ℝ ↦ K * ‖h⁻¹ • (x (t + h) - x t) - v_x‖)
          (𝓝[>] 0) (𝓝 0) := by
        simpa [sub_self, norm_zero, mul_zero] using
          (hslope_x.sub (tendsto_const_nhds (x := v_x))).norm.const_mul K
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsub_tend
      have ht1 : Tendsto (fun h : ℝ ↦ x (t + h)) (𝓝[>] 0) (𝓝 (x t)) :=
        hx.continuousAt.tendsto.comp (by simpa using (tendsto_const_nhds (x := t)).add hid_gt)
      have ht2 : Tendsto (fun h : ℝ ↦ x t + h • v_x) (𝓝[>] 0) (𝓝 (x t)) := by
        simpa using (tendsto_const_nhds (x := x t)).add
          (hid_gt.smul (tendsto_const_nhds (x := v_x)))
      filter_upwards [ht1.eventually hU, ht2.eventually hU, self_mem_nhdsWithin] with h h1U h2U hh
      have hhh : 0 < h := hh
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hhh)]
      have hlip_h := hLip (x (t + h)) h1U (x t + h • v_x) h2U
      calc h⁻¹ * |f (x (t + h)) - f (x t + h • v_x)|
          ≤ h⁻¹ * (K * ‖x (t + h) - (x t + h • v_x)‖) :=
            mul_le_mul_of_nonneg_left hlip_h (inv_nonneg.2 hhh.le)
        _ = K * ‖h⁻¹ • (x (t + h) - x t) - v_x‖ := by
            rw [show x (t + h) - (x t + h • v_x) = h • (h⁻¹ • (x (t + h) - x t) - v_x) by
              rw [smul_sub, smul_smul, mul_inv_cancel₀ hhh.ne', one_smul]; abel,
              norm_smul, Real.norm_of_nonneg hhh.le,
              mul_left_comm h⁻¹ K, ← mul_assoc h⁻¹, inv_mul_cancel₀ hhh.ne', one_mul]
    have hsub := h1.sub h_diff0
    rw [sub_zero] at hsub
    exact hsub.congr fun h ↦ by ring
  have h_neg_tend : Tendsto (fun h : ℝ ↦ h⁻¹ * (f (x t + h • (-v_x)) - f (x t)))
      (𝓝[>] 0) (𝓝 (-v_f)) := by
    rcases hK with ⟨hK_nn, U, hU, hLip⟩
    have h1 : Tendsto (fun h : ℝ ↦ h⁻¹ * (f (x (t - h)) - f (x t))) (𝓝[>] 0) (𝓝 (-v_f)) := by
      refine ((hasDerivAt_iff_tendsto_slope.1 hfx).comp ht_neg).neg.congr fun h ↦ ?_
      simp only [Function.comp_apply, slope_def_field, sub_sub_cancel_left]
      rw [div_neg, neg_neg, div_eq_inv_mul]
    have h_diff0 : Tendsto (fun h : ℝ ↦ h⁻¹ * (f (x (t - h)) - f (x t + h • (-v_x))))
        (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hslope_x : Tendsto (fun h : ℝ ↦ h⁻¹ • (x (t - h) - x t)) (𝓝[>] 0) (𝓝 (-v_x)) := by
        refine ((hasDerivAt_iff_tendsto_slope.1 hx).comp ht_neg).neg.congr fun h ↦ ?_
        simp only [Function.comp_apply, slope_def_module, sub_sub_cancel_left]
        rw [← neg_smul, ← inv_neg, neg_neg]
      have hsub_tend : Tendsto (fun h : ℝ ↦ K * ‖h⁻¹ • (x (t - h) - x t) - (-v_x)‖)
          (𝓝[>] 0) (𝓝 0) := by
        simpa [sub_self, norm_zero, mul_zero] using
          (hslope_x.sub (tendsto_const_nhds (x := -v_x))).norm.const_mul K
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsub_tend
      have ht1 : Tendsto (fun h : ℝ ↦ x (t - h)) (𝓝[>] 0) (𝓝 (x t)) :=
        hx.continuousAt.tendsto.comp (by simpa using (tendsto_const_nhds (x := t)).sub hid_gt)
      have ht2 : Tendsto (fun h : ℝ ↦ x t + h • (-v_x)) (𝓝[>] 0) (𝓝 (x t)) := by
        simpa using (tendsto_const_nhds (x := x t)).add
          (hid_gt.smul (tendsto_const_nhds (x := -v_x)))
      filter_upwards [ht1.eventually hU, ht2.eventually hU, self_mem_nhdsWithin] with h h1U h2U hh
      have hhh : 0 < h := hh
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hhh)]
      have hlip_h := hLip (x (t - h)) h1U (x t + h • (-v_x)) h2U
      calc h⁻¹ * |f (x (t - h)) - f (x t + h • (-v_x))|
          ≤ h⁻¹ * (K * ‖x (t - h) - (x t + h • (-v_x))‖) :=
            mul_le_mul_of_nonneg_left hlip_h (inv_nonneg.2 hhh.le)
        _ = K * ‖h⁻¹ • (x (t - h) - x t) - (-v_x)‖ := by
            rw [show x (t - h) - (x t + h • (-v_x)) = h • (h⁻¹ • (x (t - h) - x t) - (-v_x)) by
              rw [smul_sub, smul_smul, mul_inv_cancel₀ hhh.ne', one_smul]; abel,
              norm_smul, Real.norm_of_nonneg hhh.le,
              mul_left_comm h⁻¹ K, ← mul_assoc h⁻¹, inv_mul_cancel₀ hhh.ne', one_mul]
    have hsub := h1.sub h_diff0
    rw [sub_zero] at hsub
    exact hsub.congr fun h ↦ by ring
  exact ⟨by linarith [h_ub (-v_x) (-v_f) h_neg_tend], h_ub v_x v_f h_pos_tend⟩

omit [FiniteDimensional ℝ E] in
/-- Upper semicontinuity of `(x, v) ↦ (clarkeDirDeriv f x v).toReal` on an open set `Ω` where `f`
is locally Lipschitz. -/
lemma upperSemicontinuousOn_toReal_clarkeDirDeriv {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : IsLocallyLipschitzOn f Ω) :
    UpperSemicontinuousOn
      (fun p : E × E ↦ (VariationalAnalysis.clarkeDirDeriv f p.1 p.2).toReal)
      (Ω ×ˢ univ) := by
  intro ⟨x, v⟩ hxΩ c hc
  obtain ⟨K, hK⟩ := isLocallyLipschitzOn_real_iff_forall.1 hf x hxΩ.1
  rcases hK with ⟨hK_nn, U, hU, hLip⟩
  have hK' : VariationalAnalysis.IsLocallyLipschitzWithAt K f x := ⟨hK_nn, U, hU, hLip⟩
  let d : ℝ := (VariationalAnalysis.clarkeDirDeriv f x v).toReal
  let eps : ℝ := (c - d) / 3
  have heps : 0 < eps := by dsimp [eps, d]; linarith
  have hsup_lt : VariationalAnalysis.clarkeDirDeriv f x v < ((d + eps : ℝ) : EReal) := by
    rw [← hK'.coe_toReal_clarkeDirDeriv v, EReal.coe_lt_coe_iff]
    dsimp [d]; linarith
  have hev : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
      (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal) < ((d + eps : ℝ) : EReal) :=
    eventually_lt_of_limsup_lt (by simpa [VariationalAnalysis.clarkeDirDeriv_def] using hsup_lt)
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 hev
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hP (Filter.inter_mem hU
    (hΩ.mem_nhds hxΩ.1)))
  obtain ⟨t₁, ht₁, ht₁_sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hQ
  let η : ℝ := eps / (K + 1)
  have hη : 0 < η := by positivity
  let δ : ℝ := δ₁ / 4
  have hδ : 0 < δ := by positivity
  let t₀ : ℝ := min t₁ (δ / (‖v‖ + η + 1))
  have ht₀ : 0 < t₀ := lt_min ht₁ (by positivity)
  have ht₀_sub : ∀ t ∈ Ioo (0 : ℝ) t₀, Q t := fun t ht ↦
    ht₁_sub ⟨ht.1, ht.2.le.trans (min_le_left _ _)⟩
  have hnhds : (Ω ×ˢ univ) ∩ (ball x δ ×ˢ ball v η) ∈ 𝓝[(Ω ×ˢ univ)] (x, v) := by
    refine inter_mem_nhdsWithin (Ω ×ˢ univ) ?_
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.ball_mem_nhds x hδ) (Metric.ball_mem_nhds v hη)
  filter_upwards [hnhds] with ⟨y', v'⟩ ⟨⟨hy'Ω, _⟩, hy', hv'⟩
  obtain ⟨Ky', hKy'⟩ := isLocallyLipschitzOn_real_iff_forall.1 hf y' hy'Ω
  have hy'_dist : ‖y' - x‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.1 hy'
  have hv'_dist : ‖v' - v‖ < η := by simpa [dist_eq_norm] using Metric.mem_ball.1 hv'
  have hdir_le : VariationalAnalysis.clarkeDirDeriv f y' v' ≤ ((d + 2 * eps : ℝ) : EReal) := by
    rw [VariationalAnalysis.clarkeDirDeriv_def, Filter.limsup_le_iff]
    intro b hb
    have hprod_ev : ∀ᶠ p : E × ℝ in 𝓝 y' ×ˢ 𝓝[>] (0 : ℝ),
        (((f (p.1 + p.2 • v') - f p.1) / p.2 : ℝ) : EReal) ≤ ((d + 2 * eps : ℝ) : EReal) := by
      have hQ' : Ioo (0 : ℝ) t₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT ht₀
      filter_upwards [Filter.prod_mem_prod (Metric.ball_mem_nhds y' hδ) hQ'] with p ⟨hp1, hp2⟩
      have hp1_x : ‖p.1 - x‖ < 2 * δ := by
        have h1 : ‖p.1 - y'‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.1 hp1
        calc ‖p.1 - x‖ ≤ ‖p.1 - y'‖ + ‖y' - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < δ + δ := add_lt_add h1 hy'_dist
          _ = 2 * δ := by ring
      have hp1_ball : p.1 ∈ ball x δ₁ := Metric.mem_ball.2 (by
        rw [dist_eq_norm]; exact hp1_x.trans (by dsimp [δ]; linarith))
      have hp1_P : P p.1 := (hδ₁_sub hp1_ball).1
      have hp2_t₀ : 0 < p.2 ∧ p.2 < t₀ := hp2
      have hp2_Q : Q p.2 := ht₀_sub p.2 hp2
      have hv'_norm : ‖v'‖ < ‖v‖ + η := by
        calc ‖v'‖ ≤ ‖v‖ + ‖v' - v‖ := by
              simpa [sub_eq_add_neg] using norm_add_le v (v' - v)
          _ < ‖v‖ + η := by linarith
      have ht_bound : p.2 * (‖v‖ + η + 1) < δ := by
        have h1 : p.2 < δ / (‖v‖ + η + 1) := hp2_t₀.2.trans_le (min_le_right _ _)
        exact (lt_div_iff₀ (by positivity : (0 : ℝ) < ‖v‖ + η + 1)).1 h1
      have hpv_U : p.1 + p.2 • v ∈ U := by
        refine (hδ₁_sub (Metric.mem_ball.2 ?_)).2.1
        rw [dist_eq_norm]
        calc ‖p.1 + p.2 • v - x‖ ≤ ‖p.1 - x‖ + ‖p.2 • v‖ := by
              rw [add_sub_right_comm]; exact norm_add_le _ _
          _ = ‖p.1 - x‖ + p.2 * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hp2_t₀.1.le]
          _ < 2 * δ + δ := add_lt_add hp1_x (by nlinarith [hp2_t₀.1, norm_nonneg v])
          _ < δ₁ := by dsimp [δ]; linarith
      have hpv'_U : p.1 + p.2 • v' ∈ U := by
        refine (hδ₁_sub (Metric.mem_ball.2 ?_)).2.1
        rw [dist_eq_norm]
        calc ‖p.1 + p.2 • v' - x‖ ≤ ‖p.1 - x‖ + ‖p.2 • v'‖ := by
              rw [add_sub_right_comm]; exact norm_add_le _ _
          _ = ‖p.1 - x‖ + p.2 * ‖v'‖ := by rw [norm_smul, Real.norm_of_nonneg hp2_t₀.1.le]
          _ < 2 * δ + δ := add_lt_add hp1_x (by nlinarith [hp2_t₀.1, norm_nonneg v'])
          _ < δ₁ := by dsimp [δ]; linarith
      have hlt_PQ : (f (p.1 + p.2 • v) - f p.1) / p.2 < d + eps :=
        EReal.coe_lt_coe_iff.1 (hPQ hp1_P hp2_Q)
      have hlip_diff : |f (p.1 + p.2 • v') - f (p.1 + p.2 • v)| ≤ K * (p.2 * ‖v' - v‖) := by
        have h1 := hLip (p.1 + p.2 • v') hpv'_U (p.1 + p.2 • v) hpv_U
        rw [show p.1 + p.2 • v' - (p.1 + p.2 • v) = p.2 • (v' - v) by simp [smul_sub],
          norm_smul, Real.norm_of_nonneg hp2_t₀.1.le] at h1
        exact h1
      have hdiv_diff : (f (p.1 + p.2 • v') - f (p.1 + p.2 • v)) / p.2 ≤ eps := by
        have h1 : f (p.1 + p.2 • v') - f (p.1 + p.2 • v) ≤ K * (p.2 * ‖v' - v‖) :=
          (le_abs_self _).trans hlip_diff
        have h2 : (f (p.1 + p.2 • v') - f (p.1 + p.2 • v)) / p.2 ≤ K * ‖v' - v‖ := by
          rw [div_le_iff₀ hp2_t₀.1]
          linarith
        have h3 : K * ‖v' - v‖ ≤ K * η := mul_le_mul_of_nonneg_left hv'_dist.le hK_nn
        have h4 : K * η ≤ eps := by
          dsimp [η]
          calc K * (eps / (K + 1)) = eps * (K / (K + 1)) := by ring
            _ ≤ eps * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith))
                heps.le
            _ = eps := mul_one _
        linarith
      rw [EReal.coe_le_coe_iff]
      have hsplit : (f (p.1 + p.2 • v') - f p.1) / p.2 =
          (f (p.1 + p.2 • v) - f p.1) / p.2 + (f (p.1 + p.2 • v') - f (p.1 + p.2 • v)) / p.2 := by
        ring
      linarith
    exact hprod_ev.mono fun a ha ↦ ha.trans_lt hb
  rw [← hKy'.coe_toReal_clarkeDirDeriv v', EReal.coe_le_coe_iff] at hdir_le
  exact hdir_le.trans_lt (by dsimp [eps, d]; linarith)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma exists_uniform_isLocallyLipschitzWithAt_of_isCompact {f : E → ℝ} {Ω K : Set E}
    (hf : IsLocallyLipschitzOn f Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ L₀ : ℝ≥0, ∀ z ∈ K, VariationalAnalysis.IsLocallyLipschitzWithAt (L₀ : ℝ) f z := by
  by_cases hKne : K.Nonempty
  · choose L U hU hLip using fun z : K ↦ (isLocallyLipschitzOn_iff.1 hf) z.1 (hKΩ z.2)
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z : K ↦ interior (U z))
      (fun _ ↦ isOpen_interior) fun z hz ↦
        mem_iUnion.2 ⟨⟨z, hz⟩, mem_interior_iff_mem_nhds.2 (hU ⟨z, hz⟩)⟩
    refine ⟨s.sup L, fun z hz ↦ ?_⟩
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hs hz)
    refine ⟨(s.sup L : ℝ≥0).coe_nonneg, U i, mem_interior_iff_mem_nhds.1 hzi, fun y hy w hw ↦ ?_⟩
    have h1 := (hLip i).dist_le_mul y hy w hw
    rw [Real.dist_eq, dist_eq_norm] at h1
    have hle : (L i : ℝ) ≤ (s.sup L : ℝ≥0) := by exact_mod_cast Finset.le_sup hi
    exact h1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  · rw [not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨0, fun z hz ↦ (notMem_empty z hz).elim⟩

/-- Helper: interval integrability of `t ↦ (clarkeDirDeriv f (y t) (deriv y t)).toReal`
for an AC curve `y : [a, b] → Ω`. -/
private lemma intervalIntegrable_toReal_clarkeDirDeriv {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : IsLocallyLipschitzOn f Ω) {y : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hy_ac : ODE.IsAbsolutelyContinuousOn y a b) (hy_mem : ∀ t ∈ Icc a b, y t ∈ Ω) :
    IntervalIntegrable (fun t ↦ (VariationalAnalysis.clarkeDirDeriv f (y t) (deriv y t)).toReal)
      volume a b := by
  let _ms : MeasurableSpace E := borel E
  have _bs : BorelSpace E := ⟨rfl⟩
  have husc := upperSemicontinuousOn_toReal_clarkeDirDeriv hΩ hf
  let g : E × E → ℝ := fun p ↦ (VariationalAnalysis.clarkeDirDeriv f p.1 p.2).toReal
  have hg_meas : Measurable (Set.indicator (Ω ×ˢ (univ : Set E)) g) := by
    refine measurable_of_Iio fun c ↦ ?_
    have hopen_sub : IsOpen (g ⁻¹' Iio c ∩ (Ω ×ˢ (univ : Set E))) := by
      rw [isOpen_iff_mem_nhds]
      rintro p ⟨hp_lt, hpΩ⟩
      have h1 : ∀ᶠ q in 𝓝[(Ω ×ˢ (univ : Set E))] p, g q < c := husc p hpΩ c hp_lt
      rw [nhdsWithin_eq_nhds.2 ((hΩ.prod isOpen_univ).mem_nhds hpΩ)] at h1
      exact Filter.inter_mem h1 ((hΩ.prod isOpen_univ).mem_nhds hpΩ)
    have hpre : (Set.indicator (Ω ×ˢ (univ : Set E)) g) ⁻¹' Iio c =
        if (0 : ℝ) < c then (g ⁻¹' Iio c ∩ (Ω ×ˢ (univ : Set E))) ∪ (Ω ×ˢ (univ : Set E))ᶜ
        else g ⁻¹' Iio c ∩ (Ω ×ˢ (univ : Set E)) := by
      ext p; by_cases hp : p ∈ Ω ×ˢ (univ : Set E) <;> split_ifs with hc <;>
        simp [Set.indicator, hp, hc]
    rw [hpre]
    split_ifs
    · exact hopen_sub.measurableSet.union (hΩ.prod isOpen_univ).isClosed_compl.measurableSet
    · exact hopen_sub.measurableSet
  have hy_cont : ContinuousOn y (Icc a b) := hy_ac.continuousOn hab
  obtain ⟨L₀, hL₀⟩ := exists_uniform_isLocallyLipschitzWithAt_of_isCompact hf
    (isCompact_Icc.image_of_continuousOn hy_cont) (image_subset_iff.2 hy_mem)
  have hdy : IntervalIntegrable (deriv y) volume a b := hy_ac.intervalIntegrable_deriv hab
  have hdom : ∀ᵐ t ∂(volume.restrict (uIoc a b)),
      ‖(VariationalAnalysis.clarkeDirDeriv f (y t) (deriv y t)).toReal‖ ≤
        (L₀ : ℝ) * ‖deriv y t‖ := by
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact (hL₀ (y t) ⟨t, Ioc_subset_Icc_self ht, rfl⟩).abs_toReal_clarkeDirDeriv_le (deriv y t)
  have hmeas_aem : AEStronglyMeasurable
      (fun t ↦ (VariationalAnalysis.clarkeDirDeriv f (y t) (deriv y t)).toReal)
      (volume.restrict (uIoc a b)) := by
    have hy_aem : AEMeasurable y (volume.restrict (uIoc a b)) :=
      (hy_cont.aemeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono (uIoc_of_le hab ▸ Ioc_subset_Icc_self) le_rfl)
    have hdy_aem : AEMeasurable (deriv y) (volume.restrict (uIoc a b)) := by
      rw [uIoc_of_le hab]; exact hdy.1.aestronglyMeasurable.aemeasurable
    have hcomp := (hg_meas.comp_aemeasurable (hy_aem.prodMk hdy_aem)).aestronglyMeasurable
    refine hcomp.congr ?_
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp [Set.indicator_of_mem (show (y t, deriv y t) ∈ Ω ×ˢ (univ : Set E) from
      ⟨hy_mem t (Ioc_subset_Icc_self ht), trivial⟩), g]
  exact (hdy.norm.const_mul (L₀ : ℝ)).mono_fun' hmeas_aem hdom

/-- **Proposition `chain_rule_clarke` ([MR4276581, Corollary 2])**:
For a locally Lipschitz function `f : E → ℝ` on an open set `Ω`, `∂f` is conservative on `Ω`
if and only if for every absolutely continuous curve `x : [0, 1] → Ω`, for a.e. `t ∈ [0, 1]`,
`d/dt (f ∘ x)(t) = ⟨v, ẋ(t)⟩` for all `v ∈ ∂f(x(t))`. -/
theorem chain_rule_clarke_on {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : IsLocallyLipschitzOn f Ω) :
    IsClarkeConservativeOn f Ω ↔
      ∀ x : ℝ → E, ODE.IsAbsolutelyContinuousOn x 0 1 → (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ Ω) →
        ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
          ∀ v ∈ VariationalAnalysis.clarkeGradSubdiff f (x t),
            deriv (f ∘ x) t = ⟪v, deriv x t⟫_ℝ := by
  rw [isClarkeConservativeOn_iff]
  constructor
  · intro hcons x hx_ac hx_mem
    have hfx_ac : ODE.IsAbsolutelyContinuousOn (f ∘ x) 0 1 :=
      isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn hf zero_le_one hx_ac hx_mem
    let γ : ℝ → E := fun t ↦ if t ≤ 1 / 2 then x (2 * t) else x (2 * (1 - t))
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦ by
      dsimp [γ]; split_ifs
      · exact hx_mem _ ⟨by linarith [ht.1], by linarith⟩
      · exact hx_mem _ ⟨by linarith [ht.2], by linarith⟩
    have hγ_closed : γ 0 = γ 1 := by
      dsimp [γ]
      rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
      simp
    have hdx : IntervalIntegrable (deriv x) volume 0 1 := hx_ac.intervalIntegrable_deriv zero_le_one
    have hv_int1 : IntervalIntegrable (fun t ↦ (2 : ℝ) • deriv x (2 * t)) volume 0 (1 / 2) := by
      have h1 : IntervalIntegrable (fun t ↦ deriv x (2 * t)) volume (0 / 2) (1 / 2) :=
        hdx.comp_mul_left (c := (2 : ℝ))
      rw [zero_div] at h1; exact h1.smul 2
    have hv_int2 : IntervalIntegrable (fun t ↦ (-2 : ℝ) • deriv x (2 * (1 - t))) volume (1 / 2) 1 :=
      by
      have h1 : IntervalIntegrable (fun t ↦ deriv x (2 * t)) volume (0 / 2) (1 / 2) :=
        hdx.comp_mul_left (c := (2 : ℝ))
      rw [zero_div] at h1
      have h2 : IntervalIntegrable (fun t ↦ deriv x (2 * (1 - t))) volume (1 - 0) (1 - 1 / 2) :=
        h1.comp_sub_left 1
      norm_num at h2
      exact h2.symm.smul (-2)
    let v : ℝ → E := fun t ↦
      if t ≤ 1 / 2 then (2 : ℝ) • deriv x (2 * t) else (-2 : ℝ) • deriv x (2 * (1 - t))
    have hv1 : IntervalIntegrable v volume 0 (1 / 2) := by
      refine hv_int1.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [uIoc_of_le (by norm_num)] at ht
      dsimp [v]; rw [ite_eq_left ht.2]
    have hv2 : IntervalIntegrable v volume (1 / 2) 1 := by
      refine hv_int2.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [uIoc_of_le (by norm_num)] at ht
      dsimp [v]; rw [ite_eq_right (not_le.2 ht.1)]
    have hv_int : IntervalIntegrable v volume 0 1 := hv1.trans hv2
    have hrep_first : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∫ s in (0 : ℝ)..t, v s = x (2 * t) - x 0 := by
      intro t ht
      have hcongr : ∫ s in (0 : ℝ)..t, v s = ∫ s in (0 : ℝ)..t, (2 : ℝ) • deriv x (2 * s) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with s hs
        rw [uIoc_of_le ht.1] at hs
        dsimp [v]; rw [ite_eq_left (hs.2.trans ht.2)]
      rw [hcongr, intervalIntegral.integral_smul,
        intervalIntegral.integral_comp_mul_left (deriv x) two_ne_zero, mul_zero,
        ← mul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
      exact (hx_ac.mono le_rfl (by linarith [ht.1]) (by linarith [ht.2])).integral_deriv_eq_sub
        (by linarith [ht.1])
    have hrep : ∀ t ∈ Icc (0 : ℝ) 1, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s := fun t ht ↦ by
      by_cases ht12 : t ≤ 1 / 2
      · rw [hrep_first t ⟨ht.1, ht12⟩]
        dsimp [γ]; rw [ite_eq_left ht12, ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero]
        abel
      · have htgt : 1 / 2 < t := lt_of_not_ge ht12
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hv1
          (hv_int.mono_set (by
            rw [uIcc_of_le htgt.le, uIcc_of_le zero_le_one]
            exact Icc_subset_Icc (by norm_num) ht.2))
        have hfirst := hrep_first (1 / 2) ⟨by norm_num, le_rfl⟩
        norm_num at hfirst
        have hcongr2 : ∫ s in (1 / 2 : ℝ)..t, v s =
            ∫ s in (1 / 2 : ℝ)..t, (-2 : ℝ) • deriv x (2 - 2 * s) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with s hs
          rw [uIoc_of_le htgt.le] at hs
          dsimp [v]; rw [ite_eq_right (not_le.2 hs.1), mul_sub, mul_one]
        have hsec : ∫ s in (1 / 2 : ℝ)..t, v s = x (2 * (1 - t)) - x 1 := by
          rw [hcongr2, intervalIntegral.integral_smul,
            intervalIntegral.integral_comp_sub_mul (deriv x) two_ne_zero 2]
          norm_num
          rw [← mul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
          have hsub : 2 - 2 * t ≤ 1 := by linarith
          rw [(hx_ac.mono (by linarith [ht.2]) hsub le_rfl).integral_deriv_eq_sub hsub,
            show 2 * (1 - t) = 2 - 2 * t by ring]
          abel
        rw [← hsplit, hfirst, hsec]
        dsimp [γ]; rw [ite_eq_right ht12, ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero]
        abel
    have hγ_ac : ODE.IsAbsolutelyContinuousOn γ 0 1 := ⟨v, hv_int, hrep⟩
    have hderiv_γ : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), deriv γ t = v t := by
      filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt zero_le_one hv_int hrep] with
        t ht
      exact ht.deriv
    have hcons_zero : ∫ t in (0 : ℝ)..1,
        (VariationalAnalysis.clarkeDirDeriv f (γ t) (deriv γ t)).toReal = 0 :=
      hcons γ hγ_ac hγ_mem hγ_closed
    let gx : ℝ → ℝ := fun s ↦ (VariationalAnalysis.clarkeDirDeriv f (x s) (deriv x s)).toReal
    let gneg : ℝ → ℝ := fun s ↦ (VariationalAnalysis.clarkeDirDeriv f (x s) (-deriv x s)).toReal
    have hgx_int : IntervalIntegrable gx volume 0 1 :=
      intervalIntegrable_toReal_clarkeDirDeriv hΩ hf zero_le_one hx_ac hx_mem
    have hgneg_int : IntervalIntegrable gneg volume 0 1 := by
      let xrev : ℝ → E := fun t ↦ x (1 - t)
      let vrev : ℝ → E := fun t ↦ -deriv x (1 - t)
      have hvrev_int : IntervalIntegrable vrev volume 0 1 := by
        have h1 := (hdx.comp_sub_left 1).neg
        norm_num at h1; exact h1.symm
      have hrev_rep : ∀ t ∈ Icc (0 : ℝ) 1, xrev t = xrev 0 + ∫ s in (0 : ℝ)..t, vrev s := by
        intro t ht
        rw [show ∫ s in (0 : ℝ)..t, vrev s = -∫ s in (0 : ℝ)..t, deriv x (1 - s) from
          intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left (deriv x) 1]
        have hsub : 1 - t ≤ 1 := by linarith [ht.1]
        rw [sub_zero, (hx_ac.mono (by linarith [ht.2]) hsub le_rfl).integral_deriv_eq_sub hsub]
        dsimp [xrev]; simp only [sub_zero]; abel
      have hxrev_ac : ODE.IsAbsolutelyContinuousOn xrev 0 1 := ⟨vrev, hvrev_int, hrev_rep⟩
      have hxrev_mem : ∀ t ∈ Icc (0 : ℝ) 1, xrev t ∈ Ω := fun t ht ↦
        hx_mem (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hint_rev :=
        intervalIntegrable_toReal_clarkeDirDeriv hΩ hf zero_le_one hxrev_ac hxrev_mem
      have hderiv_rev : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), deriv xrev t = vrev t := by
        filter_upwards
          [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt zero_le_one hvrev_int hrev_rep] with t ht
        exact ht.deriv
      have hint_sub : IntervalIntegrable (fun t ↦ gneg (1 - t)) volume 0 1 := by
        refine hint_rev.congr_ae ?_
        have h1 := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hderiv_rev
        rw [uIoc_of_le zero_le_one]
        filter_upwards [h1] with t ht
        rw [ht]
      have h2 := hint_sub.comp_sub_left 1
      norm_num at h2
      simpa [sub_sub_cancel] using h2.symm
    have hsum_zero : ∫ s in (0 : ℝ)..1, (gx s + gneg s) = 0 := by
      have hgγ_int : IntervalIntegrable
          (fun t ↦ (VariationalAnalysis.clarkeDirDeriv f (γ t) (deriv γ t)).toReal)
          volume 0 1 :=
        intervalIntegrable_toReal_clarkeDirDeriv hΩ hf zero_le_one hγ_ac hγ_mem
      have hgγ_1 : IntervalIntegrable
          (fun t ↦ (VariationalAnalysis.clarkeDirDeriv f (γ t) (deriv γ t)).toReal)
          volume 0 (1 / 2) :=
        hgγ_int.mono_set (uIcc_subset_uIcc_left ⟨by norm_num, by norm_num⟩)
      have hgγ_2 : IntervalIntegrable
          (fun t ↦ (VariationalAnalysis.clarkeDirDeriv f (γ t) (deriv γ t)).toReal)
          volume (1 / 2) 1 :=
        hgγ_int.mono_set (uIcc_subset_uIcc_right ⟨by norm_num, by norm_num⟩)
      have hsplit_int := intervalIntegral.integral_add_adjacent_intervals hgγ_1 hgγ_2
      have hpart1 : ∫ t in (0 : ℝ)..(1 / 2),
          (VariationalAnalysis.clarkeDirDeriv f (γ t) (deriv γ t)).toReal =
          ∫ s in (0 : ℝ)..1, gx s := by
        have hcongr : ∫ t in (0 : ℝ)..(1 / 2),
            (VariationalAnalysis.clarkeDirDeriv f (γ t) (deriv γ t)).toReal =
            ∫ t in (0 : ℝ)..(1 / 2), 2 * gx (2 * t) := by
          refine intervalIntegral.integral_congr_ae ?_
          have hd1_icc : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) (1 / 2))), deriv γ t = v t :=
            ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right (by norm_num)) hderiv_γ
          have hd1 : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) (1 / 2))), deriv γ t = v t :=
            ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hd1_icc
          have hd1' : ∀ᵐ t ∂volume, t ∈ Ioc (0 : ℝ) (1 / 2) → deriv γ t = v t :=
            (ae_restrict_iff' measurableSet_Ioc).1 hd1
          filter_upwards [hd1'] with t ht_d ht_mem
          rw [uIoc_of_le (by norm_num)] at ht_mem
          have ht_d' := ht_d ht_mem
          have ht12 : t ≤ 1 / 2 := ht_mem.2
          rw [ht_d']
          dsimp only [v, γ]
          rw [ite_eq_left ht12, ite_eq_left ht12,
            VariationalAnalysis.clarkeDirDeriv_smul_right_of_pos f _ _ (by norm_num),
            EReal.toReal_mul, EReal.toReal_coe]
        rw [hcongr, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_mul_left gx two_ne_zero, mul_zero, smul_eq_mul]
        norm_num; ring
      have hpart2 : ∫ t in (1 / 2 : ℝ)..1,
          (VariationalAnalysis.clarkeDirDeriv f (γ t) (deriv γ t)).toReal =
          ∫ s in (0 : ℝ)..1, gneg s := by
        have hcongr : ∫ t in (1 / 2 : ℝ)..1,
            (VariationalAnalysis.clarkeDirDeriv f (γ t) (deriv γ t)).toReal =
            ∫ t in (1 / 2 : ℝ)..1, 2 * gneg (2 - 2 * t) := by
          refine intervalIntegral.integral_congr_ae ?_
          have hd2_icc : ∀ᵐ t ∂(volume.restrict (Icc (1 / 2 : ℝ) 1)), deriv γ t = v t :=
            ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left (by norm_num)) hderiv_γ
          have hd2 : ∀ᵐ t ∂(volume.restrict (Ioc (1 / 2 : ℝ) 1)), deriv γ t = v t :=
            ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hd2_icc
          have hd2' : ∀ᵐ t ∂volume, t ∈ Ioc (1 / 2 : ℝ) 1 → deriv γ t = v t :=
            (ae_restrict_iff' measurableSet_Ioc).1 hd2
          filter_upwards [hd2'] with t ht_d ht_mem
          rw [uIoc_of_le (by norm_num)] at ht_mem
          have ht_d' := ht_d ht_mem
          have ht12 : ¬ t ≤ 1 / 2 := not_le.2 ht_mem.1
          rw [ht_d']
          dsimp only [v, γ]
          rw [ite_eq_right ht12, ite_eq_right ht12, show 2 * (1 - t) = 2 - 2 * t by ring,
            show (-2 : ℝ) • deriv x (2 - 2 * t) = (2 : ℝ) • (-deriv x (2 - 2 * t)) by
              rw [smul_neg, neg_smul],
            VariationalAnalysis.clarkeDirDeriv_smul_right_of_pos f _ _ (by norm_num),
            EReal.toReal_mul, EReal.toReal_coe]
        rw [hcongr, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_mul gneg two_ne_zero 2, smul_eq_mul]
        norm_num; ring
      rw [intervalIntegral.integral_add hgx_int hgneg_int, ← hpart1, ← hpart2, hsplit_int,
        hcons_zero]
    have hsum_nn : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)), 0 ≤ gx s + gneg s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      obtain ⟨K, hK⟩ := isLocallyLipschitzOn_real_iff_forall.1 hf (x s)
        (hx_mem s (Ioc_subset_Icc_self hs))
      have hadd := hK.toReal_clarkeDirDeriv_add_le (deriv x s) (-deriv x s)
      rw [add_neg_cancel, VariationalAnalysis.clarkeDirDeriv_zero_right, EReal.toReal_zero] at hadd
      exact hadd
    have hsum_ae : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)), gx s + gneg s = 0 := by
      have h1 := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
        (by rw [Ioc_eq_empty (by norm_num : ¬ (1 : ℝ) < 0), union_empty]; exact hsum_nn)
        (hgx_int.add hgneg_int)).1 hsum_zero
      rwa [Ioc_eq_empty (by norm_num : ¬ (1 : ℝ) < 0), union_empty] at h1
    have hsum_icc : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) 1)), gx s + gneg s = 0 := by
      rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hsum_ae
    filter_upwards [hsum_icc, hx_ac.ae_hasDerivAt_deriv zero_le_one,
      hfx_ac.ae_hasDerivAt_deriv zero_le_one, ae_restrict_mem measurableSet_Icc] with
      t hsum_t hxt hfxt ht_icc v hv
    obtain ⟨K, hK⟩ := isLocallyLipschitzOn_real_iff_forall.1 hf (x t) (hx_mem t ht_icc)
    have hsand := deriv_comp_le_clarkeDirDeriv hK.isLocallyLipschitzAt hxt hfxt
    have heq_pos : deriv (f ∘ x) t = gx t := by linarith
    have heq_neg : -deriv (f ∘ x) t = gneg t := by linarith
    have hpos_le : ⟪v, deriv x t⟫_ℝ ≤ gx t :=
      EReal.coe_le_coe_iff.1 ((hv (deriv x t)).trans_eq (hK.coe_toReal_clarkeDirDeriv _).symm)
    have hneg_le : ⟪v, -deriv x t⟫_ℝ ≤ gneg t :=
      EReal.coe_le_coe_iff.1 ((hv (-deriv x t)).trans_eq (hK.coe_toReal_clarkeDirDeriv _).symm)
    rw [inner_neg_right] at hneg_le
    linarith
  · intro hcr γ hγ_ac hγ_mem hγ_eq
    have hfγ_ac : ODE.IsAbsolutelyContinuousOn (f ∘ γ) 0 1 :=
      isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn hf zero_le_one hγ_ac hγ_mem
    have h_ae : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        (VariationalAnalysis.clarkeDirDeriv f (γ t) (deriv γ t)).toReal = deriv (f ∘ γ) t := by
      have hcr_ae := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
        (hcr γ hγ_ac hγ_mem)
      filter_upwards [hcr_ae, ae_restrict_mem measurableSet_Ioc] with t ht ht_mem
      obtain ⟨K, hK⟩ := isLocallyLipschitzOn_real_iff_forall.1 hf (γ t)
        (hγ_mem t (Ioc_subset_Icc_self ht_mem))
      rw [hK.clarkeDirDeriv_eq_sSup_inner (deriv γ t)]
      obtain ⟨g₀, hg₀, _⟩ := hK.exists_mem_clarkeGradSubdiff_inner_eq (deriv γ t)
      have h_eq : ((fun g : E ↦ ⟪g, deriv γ t⟫_ℝ) ''
          VariationalAnalysis.clarkeGradSubdiff f (γ t)) = {deriv (f ∘ γ) t} := by
        ext r
        simp only [mem_image, mem_singleton_iff]
        exact ⟨fun ⟨g, hg, hr⟩ ↦ hr ▸ (ht g hg).symm,
          fun hr ↦ ⟨g₀, hg₀, (ht g₀ hg₀).symm.trans hr.symm⟩⟩
      rw [h_eq, csSup_singleton]
    have hftc : ∫ t in (0 : ℝ)..1, deriv (f ∘ γ) t = 0 := by
      rw [hfγ_ac.integral_deriv_eq_sub zero_le_one, Function.comp_apply, Function.comp_apply,
        hγ_eq, sub_self]
    exact (intervalIntegral.integral_congr_ae_restrict
      ((uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ h_ae)).trans hftc

theorem chain_rule_clarke {f : E → ℝ} (hf : LocallyLipschitz f) :
    IsClarkeConservative f ↔
      ∀ x : ℝ → E, ODE.IsAbsolutelyContinuousOn x 0 1 →
        ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
          ∀ v ∈ VariationalAnalysis.clarkeGradSubdiff f (x t),
            deriv (f ∘ x) t = ⟪v, deriv x t⟫_ℝ := by
  have hf_on : IsLocallyLipschitzOn f Set.univ :=
    isLocallyLipschitzOn_iff.2 fun x _ ↦ hf x
  rw [isClarkeConservative_def]
  simpa only [mem_univ, implies_true, forall_true_left] using
    chain_rule_clarke_on isOpen_univ hf_on

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Lemma `numbers_lemma`**: For `0 < A`, `0 ≤ B`, `0 ≤ C`, if `A * x ^ 2 ≤ B * x + C`, then
`|x| ≤ B / A + Real.sqrt (C / A)`. -/
theorem numbers_lemma {A B C x : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hineq : A * x ^ 2 ≤ B * x + C) :
    |x| ≤ B / A + Real.sqrt (C / A) := by
  have h1 : x ^ 2 ≤ (B / A) * |x| + C / A := by
    have h2 : A * x ^ 2 ≤ B * |x| + C := hineq.trans (by nlinarith [le_abs_self x])
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hA).le
    rw [← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul] at h3
    linarith [show A⁻¹ * (B * |x| + C) = (B / A) * |x| + C / A by ring]
  by_contra hlt
  push Not at hlt
  have hpos : 0 < |x| := (add_nonneg (div_nonneg hB hA.le) (Real.sqrt_nonneg _)).trans_lt hlt
  have hmul : (B / A + Real.sqrt (C / A)) * |x| < |x| * |x| := mul_lt_mul_of_pos_right hlt hpos
  have hle_sqrt : C / A ≤ Real.sqrt (C / A) * |x| := by
    have hle1 : Real.sqrt (C / A) ≤ |x| := by linarith [div_nonneg hB hA.le]
    calc C / A = Real.sqrt (C / A) * Real.sqrt (C / A) :=
          (Real.mul_self_sqrt (div_nonneg hC hA.le)).symm
      _ ≤ Real.sqrt (C / A) * |x| := mul_le_mul_of_nonneg_left hle1 (Real.sqrt_nonneg _)
  have hsq_abs : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
  linarith

end ChainRulesAndNumbers

end Papers.arxiv_2412_05952
