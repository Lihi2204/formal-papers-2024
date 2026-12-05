module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolei Cui, Yuebao Wang, "A Breiman's
   theorem for conditional dependent random vector and its applications to risk theory",
   arXiv:2404.17404, https://arxiv.org/abs/2404.17404. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17404.RiskModelInfinite

/-!
# Uniformity in Horizon and Sarmanov Infinite-Time Ruin (Theorem 3.B)

This module proves uniformity of the finite-time ruin probability asymptotic (Equation 3.5) across
all horizons `n ≥ 1` as `x → +∞` (`thm3_2_uniform_in_horizon`) and specializes Theorem 3.2 to
i.i.d. bivariate Sarmanov risks (`thm3_B_infiniteTimeRuin_sarmanov`, Theorem 3.B of Cui–Wang /
Theorem 4.2 of Yang–Wang 2013).

## Main declarations

- `uniform_in_horizon_of_prod_asymp`, `thm3_2_uniform_in_horizon`: uniformity of (3.5) across all
  horizons `n ≥ 1` as `x → +∞`.
- `thm3_B_infiniteTimeRuin_sarmanov`: Theorem 3.B (infinite-time ruin and uniform finite-time
  ruin asymptotics for i.i.d. bivariate Sarmanov risks under exact Yang–Wang 2013 Theorem 4.2
  hypotheses, without continuity or uniform positive lower bound assumptions on `φ₂` / `s`).
- `thm3_B_unamended_rho_ge_one_counterexample`: i.i.d. bivariate Sarmanov counterexample with
  `E[Y^α] ≥ 1` refuting both Equation 3.7 and horizon-uniformity of Equation 3.5.

## Source correspondence

- `main.tex` (`arXiv:2404.17404`), lines 816–823 (Theorem 3.B)
  and lines 968–978 (Theorem 3.2).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal Asymptotics Interval

namespace Papers.arxiv_2404_17404

/-! ### Uniformity in Horizon and Theorem 3.B -/

section UniformAndSarmanovInfinite

/-- General uniformity across all horizons `n ≥ 1` from single-period product tail equivalence
`1 - cdf (P.map (X_0 * Y_0)) ~ B * (1 - cdf (P.map X_0))` (`B > 0`), `E[Y_0^{α + ε}] < ∞`, and
`E[Y_0^α] < 1`, without assuming `IsCondDepWith`. -/
theorem uniform_in_horizon_of_prod_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {α B : ℝ}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (h_ind : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_ident : ∀ k, P.map (fun ω ↦ (X k ω, Y k ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (hYpos : ∀ᵐ ω ∂P, 0 < Y 0 ω) (hα : 0 ≤ α) (hB : 0 < B)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (X 0)) x) (-α))
    (hXY_asymp : (fun x ↦ 1 - cdf (P.map (fun ω ↦ X 0 ω * Y 0 ω)) x) ~[atTop]
      (fun x ↦ B * (1 - cdf (P.map (X 0)) x)))
    (h_eps : ∃ ε > 0, Integrable (fun ω ↦ (Y 0 ω) ^ (α + ε)) P)
    (h_rho_lt : ∫ ω, (Y 0 ω) ^ α ∂P < 1) :
    ∀ η > 0, ∀ᶠ x in atTop, ∀ n : ℕ, 1 ≤ n →
      |finiteTimeRuinProb P X Y n x /
        (B * geomFactorSum (∫ ω, (Y 0 ω) ^ α ∂P) n * (1 - cdf (P.map (X 0)) x)) - 1| ≤ η := by
  have _ : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map (Y 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hY 0).aemeasurable).mpr inferInstance
  have hinfF := hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF
  obtain ⟨ε, hε, hY_eps⟩ := h_eps
  let ρ₀ : ℝ := ∫ ω, (Y 0 ω) ^ α ∂P
  have hρ₀_nn : 0 ≤ ρ₀ :=
    integral_nonneg_of_ae (hYpos.mono fun ω hy0 ↦ Real.rpow_nonneg hy0.le α)
  have hρ₀_lt : ρ₀ < 1 := h_rho_lt
  have h1mρ_pos : 0 < 1 - ρ₀ := sub_pos.mpr hρ₀_lt
  have hLighter : HasLighterTail (cdf (P.map (Y 0))) (cdf (P.map (X 0))) :=
    hasLighterTail_of_rpow_integrable (hX 0).aemeasurable (hY 0).aemeasurable hYpos hα hε hF
      hY_eps
  have hfin_thm := finiteTimeRuin_of_prod_asymp hX hY h_ind h_ident hYpos hα hB hF hLighter
    hXY_asymp (Or.inl ⟨ε, hε, hY_eps⟩)
  have hinf_thm := infiniteTimeRuin_of_prod_asymp hX hY h_ind h_ident hYpos hα hB hF hXY_asymp
    ⟨ε, hε, hY_eps⟩ h_rho_lt
  intro η hη
  let δ : ℝ := min (η / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  have hρ_pow0 : Tendsto (fun N : ℕ ↦ ρ₀ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀_nn hρ₀_lt
  obtain ⟨N₀, hN₀_ge1, hN₀_pow⟩ : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ρ₀ ^ N₀ < δ := by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℕ)).and
      (hρ_pow0.eventually (Iio_mem_nhds hδ_pos)))
    exact ⟨N₀, (hN₀ N₀ le_rfl).1, (hN₀ N₀ le_rfl).2⟩
  have h_fin_range : ∀ᶠ x in atTop, ∀ n ∈ Finset.Icc 1 N₀,
      |finiteTimeRuinProb P X Y n x /
        (B * geomFactorSum ρ₀ n * (1 - cdf (P.map (X 0)) x)) - 1| ≤ η := by
    rw [eventually_all_finset]
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hgn_pos : 0 < geomFactorSum ρ₀ n := by
      rw [geomFactorSum_def, ite_eq_right hρ₀_lt.ne]
      exact div_pos (sub_pos.mpr (pow_lt_one₀ hρ₀_nn hρ₀_lt (by omega))) h1mρ_pos
    have hq := (Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
        (mul_pos (mul_pos hB hgn_pos) (hinfF.one_sub_pos x)).ne')).mp (hfin_thm n hn1)
    filter_upwards [hq.eventually (Metric.closedBall_mem_nhds 1 hη)] with x hx
    simpa [Real.dist_eq] using hx
  let c_inf : ℝ := B / (1 - ρ₀)
  have hc_inf_pos : 0 < c_inf := div_pos hB h1mρ_pos
  have hinf_q := (Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
      (mul_pos hc_inf_pos (hinfF.one_sub_pos x)).ne')).mp hinf_thm
  have hN₀_g_pos : 0 < geomFactorSum ρ₀ N₀ := by
    rw [geomFactorSum_def, ite_eq_right hρ₀_lt.ne]
    exact div_pos (sub_pos.mpr (pow_lt_one₀ hρ₀_nn hρ₀_lt (by omega))) h1mρ_pos
  have hN₀_q := (Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
      (mul_pos (mul_pos hB hN₀_g_pos) (hinfF.one_sub_pos x)).ne')).mp (hfin_thm N₀ hN₀_ge1)
  filter_upwards [eventually_gt_atTop (0 : ℝ), h_fin_range,
    hinf_q.eventually (Metric.closedBall_mem_nhds 1 hδ_pos),
    hN₀_q.eventually (Metric.closedBall_mem_nhds 1 hδ_pos)] with x _ hfin_ev hinf_ev hN₀_ev n hn1
  by_cases hn_le : n ≤ N₀
  · exact hfin_ev n (Finset.mem_Icc.mpr ⟨hn1, hn_le⟩)
  · push Not at hn_le
    have hgn_eq : geomFactorSum ρ₀ n = (1 - ρ₀ ^ n) / (1 - ρ₀) := by
      rw [geomFactorSum_def, ite_eq_right hρ₀_lt.ne]
    have hgN₀_eq : geomFactorSum ρ₀ N₀ = (1 - ρ₀ ^ N₀) / (1 - ρ₀) := by
      rw [geomFactorSum_def, ite_eq_right hρ₀_lt.ne]
    have h1mρn_pos : 0 < 1 - ρ₀ ^ n := sub_pos.mpr (pow_lt_one₀ hρ₀_nn hρ₀_lt (by omega : n ≠ 0))
    have hgn_pos : 0 < geomFactorSum ρ₀ n := by
      rw [hgn_eq]; exact div_pos h1mρn_pos h1mρ_pos
    have hden_pos : 0 < B * geomFactorSum ρ₀ n * (1 - cdf (P.map (X 0)) x) :=
      mul_pos (mul_pos hB hgn_pos) (hinfF.one_sub_pos x)
    have hψ_ge : finiteTimeRuinProb P X Y N₀ x ≤ finiteTimeRuinProb P X Y n x := by
      rw [finiteTimeRuinProb_def, finiteTimeRuinProb_def]
      exact measureReal_mono (fun ω ⟨k, hk, hxk⟩ ↦ ⟨k, Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hn_le.le⟩, hxk⟩)
        (measure_ne_top P _)
    have hψ_le : finiteTimeRuinProb P X Y n x ≤ infiniteTimeRuinProb P X Y x := by
      rw [finiteTimeRuinProb_def, infiniteTimeRuinProb_def]
      exact measureReal_mono (fun ω ⟨k, hk, hxk⟩ ↦ ⟨k, (Finset.mem_Icc.mp hk).1, hxk⟩)
        (measure_ne_top P _)
    rw [Real.dist_eq, abs_le] at hinf_ev hN₀_ev
    dsimp only [Pi.div_apply] at hinf_ev hN₀_ev
    have h1_minus_δ : 1 - δ ≤ 1 - ρ₀ ^ N₀ := by linarith
    have h_ub : finiteTimeRuinProb P X Y n x /
        (B * geomFactorSum ρ₀ n * (1 - cdf (P.map (X 0)) x)) ≤ 1 + η := by
      have hinf_ub : infiniteTimeRuinProb P X Y x ≤
          (1 + δ) * (c_inf * (1 - cdf (P.map (X 0)) x)) :=
        (div_le_iff₀ (mul_pos hc_inf_pos (hinfF.one_sub_pos x))).mp (by linarith [hinf_ev.2])
      have h_scale : c_inf * (1 - cdf (P.map (X 0)) x) =
          (B * geomFactorSum ρ₀ n * (1 - cdf (P.map (X 0)) x)) / (1 - ρ₀ ^ n) := by
        dsimp [c_inf]; rw [hgn_eq]
        field_simp [h1mρ_pos.ne', h1mρn_pos.ne']
      rw [div_le_iff₀ hden_pos]
      have h1mρn_ge : 1 - δ ≤ 1 - ρ₀ ^ n := by
        have : ρ₀ ^ n ≤ ρ₀ ^ N₀ := pow_le_pow_of_le_one hρ₀_nn hρ₀_lt.le hn_le.le
        linarith
      have hratio_ub : (1 + δ) / (1 - ρ₀ ^ n) ≤ 1 + η := by
        rw [div_le_iff₀ (by linarith)]
        have : δ ≤ η / 4 := min_le_left _ _
        nlinarith [hδ_le_quarter, hη]
      calc finiteTimeRuinProb P X Y n x
          ≤ infiniteTimeRuinProb P X Y x := hψ_le
        _ ≤ (1 + δ) * (c_inf * (1 - cdf (P.map (X 0)) x)) := hinf_ub
        _ = ((1 + δ) / (1 - ρ₀ ^ n)) *
              (B * geomFactorSum ρ₀ n * (1 - cdf (P.map (X 0)) x)) := by
            rw [h_scale]; ring
        _ ≤ (1 + η) * (B * geomFactorSum ρ₀ n * (1 - cdf (P.map (X 0)) x)) :=
            mul_le_mul_of_nonneg_right hratio_ub hden_pos.le
    have h_lb : 1 - η ≤ finiteTimeRuinProb P X Y n x /
        (B * geomFactorSum ρ₀ n * (1 - cdf (P.map (X 0)) x)) := by
      have hN₀_lb : (1 - δ) * (B * geomFactorSum ρ₀ N₀ * (1 - cdf (P.map (X 0)) x)) ≤
          finiteTimeRuinProb P X Y N₀ x :=
        (le_div_iff₀ (mul_pos (mul_pos hB hN₀_g_pos) (hinfF.one_sub_pos x))).mp
          (by linarith [hN₀_ev.1])
      have h_scale : geomFactorSum ρ₀ N₀ =
          ((1 - ρ₀ ^ N₀) / (1 - ρ₀ ^ n)) * geomFactorSum ρ₀ n := by
        rw [hgN₀_eq, hgn_eq]
        field_simp [h1mρ_pos.ne', h1mρn_pos.ne']
      rw [le_div_iff₀ hden_pos]
      have hratio_lb : 1 - η ≤ (1 - δ) * ((1 - ρ₀ ^ N₀) / (1 - ρ₀ ^ n)) := by
        have h1 : 1 - δ ≤ (1 - ρ₀ ^ N₀) / (1 - ρ₀ ^ n) := by
          rw [le_div_iff₀ (sub_pos.mpr (pow_lt_one₀ hρ₀_nn hρ₀_lt (by omega)))]
          nlinarith [pow_nonneg hρ₀_nn n]
        have : δ ≤ η / 4 := min_le_left _ _
        nlinarith [hδ_pos, hδ_le_quarter, hη]
      calc (1 - η) * (B * geomFactorSum ρ₀ n * (1 - cdf (P.map (X 0)) x))
          ≤ ((1 - δ) * ((1 - ρ₀ ^ N₀) / (1 - ρ₀ ^ n))) *
              (B * geomFactorSum ρ₀ n * (1 - cdf (P.map (X 0)) x)) :=
            mul_le_mul_of_nonneg_right hratio_lb hden_pos.le
        _ = (1 - δ) * (B * geomFactorSum ρ₀ N₀ * (1 - cdf (P.map (X 0)) x)) := by
            rw [h_scale]; ring
        _ ≤ finiteTimeRuinProb P X Y N₀ x := hN₀_lb
        _ ≤ finiteTimeRuinProb P X Y n x := hψ_ge
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Uniformity in horizon `n ≥ 1` (repaired Theorem 3.2)**: under unweighted moment integrability
`E[Y^{α + ε}] < ∞` and `E[Y^α] < 1`, the asymptotic equivalence
`ψ_n(x) ~ E[Y^α s(Y)] ((1 - (E Y^α)^n) / (1 - E Y^α)) (1 - F(x))` holds uniformly over all `n ≥ 1`
as `x → +∞`. -/
theorem thm3_2_uniform_in_horizon {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {s : ℝ → ℝ} {α : ℝ}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (h_ind : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_ident : ∀ k, P.map (fun ω ↦ (X k ω, Y k ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (hYpos : ∀ᵐ ω ∂P, 0 < Y 0 ω) (hα : 0 ≤ α)
    (hCD : IsCondDepWith P (X 0) (Y 0) s)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (X 0)) x) (-α))
    (hLighter : HasLighterTail (cdf (P.map (Y 0))) (cdf (P.map (X 0))))
    (h_eps : ∃ ε > 0, Integrable (fun ω ↦ (Y 0 ω) ^ (α + ε)) P)
    (h_rho_lt : ∫ ω, (Y 0 ω) ^ α ∂P < 1) :
    ∀ η > 0, ∀ᶠ x in atTop, ∀ n : ℕ, 1 ≤ n →
      |finiteTimeRuinProb P X Y n x /
        ((∫ ω, (Y 0 ω) ^ α * s (Y 0 ω) ∂P) *
          geomFactorSum (∫ ω, (Y 0 ω) ^ α ∂P) n * (1 - cdf (P.map (X 0)) x)) - 1| ≤ η := by
  obtain ⟨ε, hε, hY_eps⟩ := h_eps
  obtain ⟨Cs, _, hCs⟩ := rem2_1_moment_bound_of_isCondDepWith (hY 0) hYpos hCD
  obtain ⟨hEs_pos, _, hXY_asymp⟩ := thm2_1_breiman_cd (hX 0) (hY 0) hYpos hα hCD hF hLighter
    (Or.inl ⟨ε, hε, (hCs (α + ε) hY_eps).1⟩)
  exact uniform_in_horizon_of_prod_asymp hX hY h_ind h_ident hYpos hα hEs_pos hF hXY_asymp
    ⟨ε, hε, hY_eps⟩ h_rho_lt

/-- **Theorem 3.B (Yang–Wang 2013, Theorem 4.2)**: infinite-time ruin probability asymptotics and
uniformity across all horizons `n ≥ 1` in the discrete-time risk model for i.i.d. bivariate
Sarmanov vectors `(X_k, Y_k)` under `E[Y^{α + ε}] < ∞` and `E[Y^α] < 1` (`main.tex`, lines 816–823;
no continuity or uniform positive lower bound on `φ₂` / `s` is required). -/
theorem thm3_B_infiniteTimeRuin_sarmanov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {θ α d₁ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (h_ind : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_ident : ∀ k, P.map (fun ω ↦ (X k ω, Y k ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (hS : IsBivariateSarmanov P (X 0) (Y 0) θ φ₁ φ₂)
    (hYpos : ∀ᵐ ω ∂P, 0 < Y 0 ω) (hα : 0 ≤ α)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (X 0)) x) (-α))
    (hφ₁ : Tendsto φ₁ atTop (𝓝 d₁))
    (h_eps : ∃ ε > 0, Integrable (fun ω ↦ (Y 0 ω) ^ (α + ε)) P)
    (h_rho_lt : ∫ ω, (Y 0 ω) ^ α ∂P < 1) :
    ((fun x ↦ infiniteTimeRuinProb P X Y x) ~[atTop]
      (fun x ↦ ((∫ ω, (Y 0 ω) ^ α * (1 + θ * d₁ * φ₂ (Y 0 ω)) ∂P) /
        (1 - ∫ ω, (Y 0 ω) ^ α ∂P)) * (1 - cdf (P.map (X 0)) x))) ∧
    (∀ η > 0, ∀ᶠ x in atTop, ∀ n : ℕ, 1 ≤ n →
      |finiteTimeRuinProb P X Y n x /
        ((∫ ω, (Y 0 ω) ^ α * (1 + θ * d₁ * φ₂ (Y 0 ω)) ∂P) *
          geomFactorSum (∫ ω, (Y 0 ω) ^ α ∂P) n * (1 - cdf (P.map (X 0)) x)) - 1| ≤ η) := by
  obtain ⟨hB_pos, hXY_asymp⟩ := thm1_C_sarmanov hS hYpos hα hF hφ₁ (Or.inl h_eps)
  have hint_comm : ∫ ω, (1 + θ * d₁ * φ₂ (Y 0 ω)) * (Y 0 ω) ^ α ∂P =
      ∫ ω, (Y 0 ω) ^ α * (1 + θ * d₁ * φ₂ (Y 0 ω)) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
  rw [hint_comm] at hB_pos hXY_asymp
  exact ⟨infiniteTimeRuin_of_prod_asymp hX hY h_ind h_ident hYpos hα hB_pos hF hXY_asymp
      h_eps h_rho_lt,
    uniform_in_horizon_of_prod_asymp hX hY h_ind h_ident hYpos hα hB_pos hF hXY_asymp
      h_eps h_rho_lt⟩

/-- **Counterexample to horizon-uniformity and Equation 3.7 when `E[Y^α] ≥ 1`**: for i.i.d.
bivariate Sarmanov `(X_k, Y_k)` (`X_k ~ paretoMeasure 1 1` independent of `Y_k = 2`), every
hypothesis of Theorem 3.B (and Theorem 3.2) holds except `E[Y^α] < 1` (`E[Y_0^1] = 2 ≥ 1`), and
both Equation 3.7 and horizon-uniformity of Equation 3.5 fail. -/
theorem thm3_B_unamended_rho_ge_one_counterexample :
    ∃ (P : Measure (ℕ → ℝ × ℝ)) (X Y : ℕ → (ℕ → ℝ × ℝ) → ℝ),
      IsProbabilityMeasure P ∧
      (∀ k, Measurable (X k)) ∧
      (∀ k, Measurable (Y k)) ∧
      iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P ∧
      (∀ k, P.map (fun ω ↦ (X k ω, Y k ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω))) ∧
      (∀ᵐ ω ∂P, 0 < Y 0 ω) ∧
      IsBivariateSarmanov P (X 0) (Y 0) 0 (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsCondDepWith P (X 0) (Y 0) (fun _ ↦ 1) ∧
      Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map (X 0)) x) (-1) ∧
      HasLighterTail (cdf (P.map (Y 0))) (cdf (P.map (X 0))) ∧
      Integrable (fun ω ↦ (Y 0 ω) ^ ((1 : ℝ) + 1)) P ∧
      ∫ ω, (Y 0 ω) ^ (1 : ℝ) ∂P = 2 ∧
      (∀ C : ℝ, ¬ ((fun x ↦ infiniteTimeRuinProb P X Y x) ~[atTop]
        (fun x ↦ C * (1 - cdf (P.map (X 0)) x)))) ∧
      ¬ (∀ η > 0, ∀ᶠ x in atTop, ∀ n : ℕ, 1 ≤ n →
        |finiteTimeRuinProb P X Y n x /
          ((∫ ω, (Y 0 ω) ^ (1 : ℝ) * (1 : ℝ) ∂P) *
            geomFactorSum (∫ ω, (Y 0 ω) ^ (1 : ℝ) ∂P) n * (1 - cdf (P.map (X 0)) x)) - 1| ≤ η) := by
  obtain ⟨P, X, Y, hP, hX, hY, hind, hident, hYpos, hS, hCD, hF, hLgt, hint, hmean2, _, hfin1,
    hnot_inf⟩ := thm3_2_unamended_rho_ge_one_counterexample
  have _ : IsProbabilityMeasure P := hP
  have _ : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr inferInstance
  have hinfF := hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF
  refine ⟨P, X, Y, hP, hX, hY, hind, hident, hYpos, hS, hCD, hF, hLgt, hint, hmean2, hnot_inf,
    fun hunif ↦ ?_⟩
  obtain ⟨x, hx1, hx_unif⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hunif (1 / 2) (by norm_num))).exists
  have hsurv_pos : 0 < 1 - cdf (P.map (X 0)) x := hinfF.one_sub_pos x
  have hpow_top : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  obtain ⟨n, hn_ceil, hn_pow⟩ :=
    ((eventually_ge_atTop (⌈x⌉₊ + 1)).and
      (hpow_top.eventually_gt_atTop (3 / (1 - cdf (P.map (X 0)) x) + 1))).exists
  have hn1 : 1 ≤ n := by omega
  have hbd := hx_unif n hn1
  have hmean_mul1 : ∫ ω, (Y 0 ω) ^ (1 : ℝ) * (1 : ℝ) ∂P = 2 := by simpa using hmean2
  have hgeom2 : geomFactorSum 2 n = (2 : ℝ) ^ n - 1 := by
    rw [geomFactorSum_def, ite_eq_right (by norm_num : (2 : ℝ) ≠ 1)]
    ring
  rw [hfin1 x hx1 n hn_ceil, hmean_mul1, hmean2, hgeom2] at hbd
  have hden_gt6 : 6 < 2 * ((2 : ℝ) ^ n - 1) * (1 - cdf (P.map (X 0)) x) := by
    have hgt : 3 / (1 - cdf (P.map (X 0)) x) < (2 : ℝ) ^ n - 1 := by linarith
    have hm := (div_lt_iff₀ hsurv_pos).mp hgt
    linarith
  have hquot_lt : 1 / (2 * ((2 : ℝ) ^ n - 1) * (1 - cdf (P.map (X 0)) x)) < 1 / 6 :=
    one_div_lt_one_div_of_lt (by norm_num) hden_gt6
  have habs := (abs_le.mp hbd).1
  linarith

end UniformAndSarmanovInfinite

end Papers.arxiv_2404_17404

end

end
