module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Roberts, Emir Sezik, Eloise Lardet,
   "Ratchet-mediated resetting: Current, efficiency, and exact solution", arXiv:2405.10698 (v1),
   https://arxiv.org/abs/2405.10698, DOI: https://doi.org/10.1088/1751-8121/ad62c9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10698.Efficiency

/-!
# Energy Input Rate and Efficiency Limits, Coupled Optimization, and Figure 10 Refutations

This module completes Section V (`sec:Efficiency`, `main.tex` lines `482`–`536`) of
`arXiv:2405.10698v1`:
1. Physical energy-input limits `h → 0+`, `r → 0+`, and `h → ∞` (`main.tex:482`).
2. Ideal-ratchet limits `δ → 0+` and `δ → 1-` for `dimlessEnergyInputRate` (Eq. `(30)`) and
   `efficiency` (Eq. `(33)`), strict unit-interval bound `idealRatchetEfficiency ℓ κ ∈ (0, 1)`,
   and non-monotonicity of `dimlessEnergyInputRate` in `δ` (`main.tex:490`).
3. Naive (`κ → ∞`, `ℓ → ∞` giving `η → 0`) vs. coupled `D₀ → 0+` (`κ = c ℓ^2, ℓ → ∞` giving
   `1 / (1 + 2 c)`, and `c → 0+` giving `1`) efficiency asymptotics (`main.tex:529`).
4. Explicit standard-axioms refutations of the Figure 10 caption optimality claims
   (`main.tex:525`).

## Source correspondence

* Section V (`sec:Efficiency`), Eqs. `eq:energeticcostdefn`–`eq:efficiency_limit`, Figure 10
  caption, and text lines `482`–`536` of `main.tex`.
-/

namespace Papers.arxiv_2405_10698

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Physical energy input rate limits (`main.tex:482`) -/

private lemma ratchetPotential_le_of_Icc {h a L x : ℝ}
    (hh : 0 ≤ h) (ha0 : 0 < a) (haL : a < L) (hx : x ∈ Set.Icc 0 L) :
    ratchetPotential h a L x ≤ h := by
  rcases eq_or_lt_of_le hx.2 with rfl | hxL
  · rwa [ratchetPotential_period ha0 haL]
  · rw [ratchetPotential_eq_base ⟨hx.1, hxL⟩, ratchetPotentialBase_apply]
    split_ifs with hxa
    · calc (h / a) * x ≤ (h / a) * a := mul_le_mul_of_nonneg_left hxa.le (by positivity)
        _ = h := div_mul_cancel₀ h ha0.ne'
    · have hLa : 0 < L - a := sub_pos.mpr haL
      have hxa' : a ≤ x := not_lt.mp hxa
      calc (h / (L - a)) * (L - x)
          ≤ (h / (L - a)) * (L - a) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = h := div_mul_cancel₀ h hLa.ne'

private lemma energy_sinh_factor_pos {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < Real.sinh (δ * ℓ / 2) * Real.sinh ((1 - δ) * ℓ / 2) /
      (δ * ℓ * (1 - δ) * Real.sinh (ℓ / 2)) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hS : 0 < Real.sinh (ℓ / 2) := Real.sinh_pos_iff.mpr (half_pos hℓ)
  have hS1 : 0 < Real.sinh (δ * ℓ / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hS2 : 0 < Real.sinh ((1 - δ) * ℓ / 2) := Real.sinh_pos_iff.mpr (by positivity)
  positivity

/-- Vanishing of the dimensionful energy input rate as potential height $h \to 0^+$
(`main.tex:482`). -/
theorem tendsto_dimfulEnergyInputRate_h_zero {L a D₀ r : ℝ}
    (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) :
    Tendsto (fun h ↦ dimfulEnergyInputRate L a h D₀ r) (𝓝[>] 0) (𝓝 0) := by
  have hL : 0 < L := ha0.trans haL
  have hℓ := rescaledLength_pos hL hD hr
  have hδ := asymmetryParam_mem_Ioo ha0 haL
  set ℓ := rescaledLength L D₀ r
  set δ := asymmetryParam a L
  set C : ℝ := Real.sinh (δ * ℓ / 2) * Real.sinh ((1 - δ) * ℓ / 2) /
    (δ * ℓ * (1 - δ) * Real.sinh (ℓ / 2))
  have hC : 0 ≤ C := (energy_sinh_factor_pos hℓ hδ.1 hδ.2).le
  have hlin : Tendsto (fun h : ℝ ↦ r * C * h) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun h : ℝ ↦ r * C * h := by continuity
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    rw [dimfulEnergyInputRate_scaling ha0 haL hD hr]
    exact mul_nonneg (mul_pos hr hD).le
      (dimlessEnergyInputRate_pos hℓ (couplingStrength_pos hh hD) hδ.1 hδ.2).le
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hκ := couplingStrength_pos hh hD
    have hpD := (normDiffProb_mem_Ioo hℓ hκ hδ.1 hδ.2).2.le
    rw [couplingStrength_def] at hκ hpD
    rw [dimfulEnergyInputRate_scaling ha0 haL hD hr, couplingStrength_def,
      dimlessEnergyInputRate_eq hℓ hδ.1 hδ.2]
    have hle : normDiffProb ℓ (h / D₀) δ *
        ((h / D₀) * Real.sinh (δ * ℓ / 2) * Real.sinh ((1 - δ) * ℓ / 2) /
          (δ * ℓ * (1 - δ) * Real.sinh (ℓ / 2))) ≤ 1 * ((h / D₀) * C) := by
      rw [show (h / D₀) * Real.sinh (δ * ℓ / 2) * Real.sinh ((1 - δ) * ℓ / 2) /
          (δ * ℓ * (1 - δ) * Real.sinh (ℓ / 2)) = (h / D₀) * C by dsimp [C]; ring]
      exact mul_le_mul_of_nonneg_right hpD (mul_nonneg hκ.le hC)
    calc r * D₀ * (normDiffProb ℓ (h / D₀) δ *
          ((h / D₀) * Real.sinh (δ * ℓ / 2) * Real.sinh ((1 - δ) * ℓ / 2) /
            (δ * ℓ * (1 - δ) * Real.sinh (ℓ / 2))))
        ≤ r * D₀ * (1 * ((h / D₀) * C)) := mul_le_mul_of_nonneg_left hle (mul_pos hr hD).le
      _ = r * C * h := by field_simp [hD.ne']

/-- Vanishing of the dimensionful energy input rate as resetting rate $r \to 0^+$
(`main.tex:482`). -/
theorem tendsto_dimfulEnergyInputRate_r_zero {L a h D₀ : ℝ}
    (ha0 : 0 < a) (haL : a < L) (hh : 0 < h) (hD : 0 < D₀) :
    Tendsto (fun r ↦ dimfulEnergyInputRate L a h D₀ r) (𝓝[>] 0) (𝓝 0) := by
  have hL : 0 < L := ha0.trans haL
  have hδ := asymmetryParam_mem_Ioo ha0 haL
  have hκ := couplingStrength_pos hh hD
  have hlin : Tendsto (fun r : ℝ ↦ r * h) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun r : ℝ ↦ r * h := by continuity
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [dimfulEnergyInputRate_scaling ha0 haL hD hr]
    exact mul_nonneg (mul_pos hr hD).le
      (dimlessEnergyInputRate_pos (rescaledLength_pos hL hD hr) hκ hδ.1 hδ.2).le
  · filter_upwards [self_mem_nhdsWithin] with r hr
    set ℓ := rescaledLength L D₀ r
    set p_D := normDiffProb ℓ (couplingStrength h D₀) (asymmetryParam a L)
    have hℓ := rescaledLength_pos hL hD hr
    have hpD := normDiffProb_mem_Ioo hℓ hκ hδ.1 hδ.2
    have hσ := diffLengthScale_pos hD hr
    have hV_cont : Continuous (ratchetPotential h a L) := continuous_ratchetPotential ha0 haL
    have hP_cont : Continuous (dimfulDiffDensity p_D L D₀ r) := by
      rw [funext (dimfulDiffDensity_def p_D L D₀ r)]
      exact ((continuous_diffDensity p_D ℓ).comp (continuous_id.div_const _)).div_const _
    have hint1 : IntervalIntegrable (fun x₀ ↦ ratchetPotential h a L x₀ *
        dimfulDiffDensity p_D L D₀ r x₀) volume 0 L :=
      (hV_cont.mul hP_cont).intervalIntegrable 0 L
    have hint2 : IntervalIntegrable (fun x₀ ↦ h * dimfulDiffDensity p_D L D₀ r x₀) volume 0 L :=
      (continuous_const.mul hP_cont).intervalIntegrable 0 L
    have hmono := intervalIntegral.integral_mono_on hL.le hint1 hint2 fun x₀ hx₀ ↦ by
      have hP_nonneg : 0 ≤ dimfulDiffDensity p_D L D₀ r x₀ := by
        rw [dimfulDiffDensity_def]
        exact div_nonneg (diffDensity_pos hpD.1 hℓ _).le hσ.le
      exact mul_le_mul_of_nonneg_right (ratchetPotential_le_of_Icc hh.le ha0 haL hx₀) hP_nonneg
    rw [intervalIntegral.integral_const_mul, integral_dimfulDiffDensity hL hD hr] at hmono
    rw [dimfulEnergyInputRate_def]
    calc r * ∫ x₀ in (0 : ℝ)..L, ratchetPotential h a L x₀ * dimfulDiffDensity p_D L D₀ r x₀
        ≤ r * (h * p_D) := mul_le_mul_of_nonneg_left hmono hr.le
      _ ≤ r * (h * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpD.2.le hh.le) hr.le
      _ = r * h := by ring

/-- Divergence of the dimensionful energy input rate in the instantaneous resetting limit
$h \to \infty$ (`main.tex:482`). -/
theorem tendsto_dimfulEnergyInputRate_h_atTop {L a D₀ r : ℝ}
    (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) :
    Tendsto (fun h ↦ dimfulEnergyInputRate L a h D₀ r) atTop atTop := by
  have hL : 0 < L := ha0.trans haL
  have hℓ := rescaledLength_pos hL hD hr
  have hδ := asymmetryParam_mem_Ioo ha0 haL
  set ℓ := rescaledLength L D₀ r
  set δ := asymmetryParam a L
  set C : ℝ := Real.sinh (δ * ℓ / 2) * Real.sinh ((1 - δ) * ℓ / 2) /
    (δ * ℓ * (1 - δ) * Real.sinh (ℓ / 2))
  have hC : 0 < C := energy_sinh_factor_pos hℓ hδ.1 hδ.2
  have hκ_top : Tendsto (fun h : ℝ ↦ h / D₀) atTop atTop :=
    tendsto_id.atTop_div_const hD
  have hpD_lim : Tendsto (fun h : ℝ ↦ normDiffProb ℓ (h / D₀) δ) atTop (𝓝 1) :=
    (tendsto_normDiffProb_kappa_atTop hℓ hδ.1 hδ.2).comp hκ_top
  have hrCh : Tendsto (fun h : ℝ ↦ (r * C) * h) atTop atTop :=
    tendsto_id.const_mul_atTop (mul_pos hr hC)
  have hlim : Tendsto (fun h : ℝ ↦ ((r * C) * h) * normDiffProb ℓ (h / D₀) δ) atTop atTop :=
    hrCh.atTop_mul_pos one_pos hpD_lim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h _
  rw [dimfulEnergyInputRate_scaling ha0 haL hD hr, dimlessEnergyInputRate_eq hℓ hδ.1 hδ.2,
    couplingStrength_def]
  dsimp only [C]
  field_simp [hD.ne']

/-! ### Ideal-ratchet limits `δ → 0+` and `δ → 1-` (`Eqs. (30), (33)`) -/

private lemma tendsto_sinh_div_self :
    Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
  simp only [zero_add, Real.sinh_zero, sub_zero, Real.cosh_zero, smul_eq_mul] at h
  refine h.congr fun u ↦ by rw [inv_mul_eq_div]

theorem tendsto_dimlessEnergyInputRate_delta_zero {ℓ κ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) :
    Tendsto (fun δ ↦ dimlessEnergyInputRate ℓ κ δ) (𝓝[>] 0)
      (𝓝 (idealRatchetEnergyInputRate ℓ κ)) := by
  have hS : Real.sinh (ℓ / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hℓ)).ne'
  have hmap : Tendsto (fun δ : ℝ ↦ δ * ℓ / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous fun δ : ℝ ↦ δ * ℓ / 2 := by continuity
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact (div_pos (mul_pos hδ hℓ) two_pos).ne'
  have hs1 : Tendsto (fun δ : ℝ ↦ Real.sinh (δ * ℓ / 2) / (δ * ℓ / 2)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_sinh_div_self.comp hmap
  have hs2 : Tendsto (fun δ : ℝ ↦ Real.sinh ((1 - δ) * ℓ / 2) / Real.sinh (ℓ / 2))
      (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun δ : ℝ ↦ Real.sinh ((1 - δ) * ℓ / 2) / Real.sinh (ℓ / 2) := by
      continuity
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa [div_self hS] using h0
  have hinv : Tendsto (fun δ : ℝ ↦ (1 : ℝ) / (1 - δ)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun δ : ℝ ↦ (1 : ℝ) / (1 - δ)) 0 :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hp := tendsto_normDiffProb_delta_zero hℓ hκ
  have hprod := hp.mul
    ((((tendsto_const_nhds (x := κ / 2)).mul hs1).mul hs2).mul hinv)
  rw [mul_one, mul_one, mul_one, ← idealRatchetEnergyInputRate_def] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  rw [dimlessEnergyInputRate_eq hℓ hδ.1 hδ.2]
  field_simp [hℓ.ne', hδ.1.ne', (sub_pos.mpr hδ.2).ne', hS]

private lemma tendsto_one_sub_nhdsLT_one :
    Tendsto (fun δ : ℝ ↦ 1 - δ) (𝓝[<] 1) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h : Continuous fun δ : ℝ ↦ 1 - δ := by continuity
    simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact sub_pos.mpr hδ

theorem tendsto_dimlessEnergyInputRate_delta_one {ℓ κ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) :
    Tendsto (fun δ ↦ dimlessEnergyInputRate ℓ κ δ) (𝓝[<] 1)
      (𝓝 (idealRatchetEnergyInputRate ℓ κ)) := by
  have hlim := (tendsto_dimlessEnergyInputRate_delta_zero hℓ hκ).comp tendsto_one_sub_nhdsLT_one
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with δ hδ0 hδ1
  exact dimlessEnergyInputRate_reflect hℓ hδ0 hδ1

theorem tendsto_efficiency_delta_zero {ℓ κ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) :
    Tendsto (fun δ ↦ efficiency ℓ κ δ) (𝓝[>] 0) (𝓝 (idealRatchetEfficiency ℓ κ)) := by
  have hJ := tendsto_normNetCurrent_delta_zero hℓ hκ
  have hE := tendsto_dimlessEnergyInputRate_delta_zero hℓ hκ
  have hE_pos := idealRatchetEnergyInputRate_pos hℓ hκ
  have hlim := ((hJ.mul_const ℓ).pow 2).div hE hE_pos.ne'
  rw [← idealRatchetEfficiency_eq hℓ hκ] at hlim
  exact hlim.congr fun δ ↦ by rw [efficiency_def, dimlessMeanSpeed_def]; rfl

theorem tendsto_efficiency_delta_one {ℓ κ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) :
    Tendsto (fun δ ↦ efficiency ℓ κ δ) (𝓝[<] 1) (𝓝 (idealRatchetEfficiency ℓ κ)) := by
  have hlim := (tendsto_efficiency_delta_zero hℓ hκ).comp tendsto_one_sub_nhdsLT_one
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with δ hδ0 hδ1
  exact efficiency_reflect hℓ hδ0 hδ1

/-- Strict unit-interval bound $0 < \eta_{\mathrm{ideal}}(\ell, \kappa) < 1$ for
$0 < \ell, 0 < \kappa$, sharpened via
$\eta_{\mathrm{ideal}} \le 1 - p_D^{\mathrm{ideal}} < 1$. -/
theorem idealRatchetEfficiency_mem_Ioo {ℓ κ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) :
    idealRatchetEfficiency ℓ κ ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨idealRatchetEfficiency_pos hℓ hκ, ?_⟩
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), efficiency ℓ κ δ ≤ 1 - normDiffProb ℓ κ δ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    exact (efficiency_lt_one_sub_normDiffProb hℓ hκ hδ.1 hδ.2).le
  have hle : idealRatchetEfficiency ℓ κ ≤ 1 - idealRatchetNormDiffProb ℓ κ :=
    le_of_tendsto_of_tendsto (tendsto_efficiency_delta_zero hℓ hκ)
      (tendsto_const_nhds.sub (tendsto_normDiffProb_delta_zero hℓ hκ)) h1
  have hpD := idealRatchetNormDiffProb_pos hℓ hκ
  linarith

/-! ### Naive vs. coupled efficiency asymptotics (`main.tex:529`) -/

theorem tendsto_efficiency_kappa_atTop {ℓ δ : ℝ}
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun κ ↦ efficiency ℓ κ δ) atTop (𝓝 0) := by
  set C : ℝ := Real.sinh (δ * ℓ / 2) * Real.sinh ((1 - δ) * ℓ / 2) /
    (δ * ℓ * (1 - δ) * Real.sinh (ℓ / 2))
  have hC : 0 < C := energy_sinh_factor_pos hℓ hδ0 hδ1
  have hnum : Tendsto (fun κ ↦ (normNetCurrent ℓ κ δ * ℓ) ^ 2) atTop
      (𝓝 ((instResetCurrentLimit ℓ δ * ℓ) ^ 2)) :=
    ((tendsto_normNetCurrent_kappa_atTop hℓ hδ0 hδ1).mul_const ℓ).pow 2
  have hpD := tendsto_normDiffProb_kappa_atTop hℓ hδ0 hδ1
  have hκC : Tendsto (fun κ : ℝ ↦ κ * C) atTop atTop := tendsto_id.atTop_mul_const hC
  have hden : Tendsto (fun κ ↦ normDiffProb ℓ κ δ * (κ * C)) atTop atTop :=
    hpD.pos_mul_atTop one_pos hκC
  have hlim := hnum.div_atTop hden
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ _
  rw [efficiency_def, dimlessMeanSpeed_def, dimlessEnergyInputRate_eq hℓ hδ0 hδ1]
  dsimp only [C]
  ring

private lemma sinh_ratio_eq_exp (ℓ δ : ℝ) :
    Real.sinh (δ * ℓ / 2) * Real.sinh ((1 - δ) * ℓ / 2) / Real.sinh (ℓ / 2) =
      (Real.exp (δ * ℓ) - 1) * (Real.exp ((1 - δ) * ℓ) - 1) / (2 * (Real.exp ℓ - 1)) := by
  have hsinh_half : ∀ u : ℝ, Real.sinh (u / 2) = (Real.exp u - 1) / (2 * Real.exp (u / 2)) := by
    intro u
    have hsq : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
      rw [← Real.exp_add]; congr 1; ring
    have hinv : Real.exp (-(u / 2)) * Real.exp (u / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [Real.sinh_eq, eq_div_iff (mul_ne_zero two_ne_zero (Real.exp_ne_zero _))]
    linear_combination hsq - hinv
  have hexp : Real.exp (δ * ℓ / 2) * Real.exp ((1 - δ) * ℓ / 2) = Real.exp (ℓ / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hB : 2 * Real.exp (ℓ / 2) ≠ 0 := mul_ne_zero two_ne_zero (Real.exp_ne_zero _)
  have he_den : 2 * Real.exp (δ * ℓ / 2) * (2 * Real.exp ((1 - δ) * ℓ / 2)) =
      2 * (2 * Real.exp (ℓ / 2)) := by
    linear_combination 4 * hexp
  rw [hsinh_half (δ * ℓ), hsinh_half ((1 - δ) * ℓ), hsinh_half ℓ, div_mul_div_comm, he_den,
    show (Real.exp (δ * ℓ) - 1) * (Real.exp ((1 - δ) * ℓ) - 1) /
        (2 * (2 * Real.exp (ℓ / 2))) =
      ((Real.exp (δ * ℓ) - 1) * (Real.exp ((1 - δ) * ℓ) - 1) / 2) /
        (2 * Real.exp (ℓ / 2)) by rw [div_div],
    div_div_div_cancel_right₀ hB, div_div]

private lemma dimlessEnergyInputRate_eq_exp {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    dimlessEnergyInputRate ℓ κ δ =
      (κ * normDiffProb ℓ κ δ) *
        ((Real.exp (δ * ℓ) - 1) * (Real.exp ((1 - δ) * ℓ) - 1) /
          (2 * δ * (1 - δ) * ℓ * (Real.exp ℓ - 1))) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have heℓ : Real.exp ℓ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hℓ)).ne'
  have hS : Real.sinh (ℓ / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hℓ)).ne'
  rw [dimlessEnergyInputRate_eq hℓ hδ0 hδ1]
  have hq :
      κ * Real.sinh (δ * ℓ / 2) * Real.sinh ((1 - δ) * ℓ / 2) /
          (δ * ℓ * (1 - δ) * Real.sinh (ℓ / 2)) =
        κ * (Real.sinh (δ * ℓ / 2) * Real.sinh ((1 - δ) * ℓ / 2) / Real.sinh (ℓ / 2)) /
          (δ * (1 - δ) * ℓ) := by
    field_simp [hδ0.ne', h1δ.ne', hℓ.ne', hS]
  rw [hq, sinh_ratio_eq_exp ℓ δ]
  field_simp [hδ0.ne', h1δ.ne', hℓ.ne', heℓ]

private lemma efficiency_eq_exp {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    efficiency ℓ κ δ =
      κ * normDiffProb ℓ κ δ * resetDeltaB 1 ℓ κ δ ^ 2 *
        (2 * δ * (1 - δ) * ℓ * (Real.exp ℓ - 1) /
          ((Real.exp (δ * ℓ) - 1) * (Real.exp ((1 - δ) * ℓ) - 1))) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have heℓ : Real.exp ℓ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hℓ)).ne'
  have hedℓ : Real.exp (δ * ℓ) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hδ0 hℓ))).ne'
  have he1dℓ : Real.exp ((1 - δ) * ℓ) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos h1δ hℓ))).ne'
  have hpD := (normDiffProb_mem_Ioo hℓ hκ hδ0 hδ1).1.ne'
  have hmul := resetDeltaB_mul_left (normDiffProb ℓ κ δ) 1 ℓ κ δ
  rw [mul_one] at hmul
  rw [efficiency_def, dimlessMeanSpeed_def, normNetCurrent_def, hmul,
    dimlessEnergyInputRate_eq_exp hℓ hδ0 hδ1]
  field_simp [hpD, hκ.ne', hℓ.ne', hδ0.ne', h1δ.ne', heℓ, hedℓ, he1dℓ]

private lemma apex_term_abs_le {ℓ u v lp lm : ℝ}
    (hℓ : 0 < ℓ) (hu : 0 < u) (hv : 0 < v)
    (he_split : Real.exp u * Real.exp v = Real.exp ℓ)
    (heℓ_ratio : Real.exp ℓ / (Real.exp ℓ - 1) ≤ 2)
    (hlm_neg : lm ≤ -(u / 2)) (hlp_pos : u ≤ lp) :
    |(1 / 2 : ℝ) * (u / (Real.exp ℓ - 1)) * (Real.exp v / lm - Real.exp u / lp)| ≤
      2 / u + 1 / v := by
  have heℓ1 : 0 < Real.exp ℓ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hℓ)
  have hexp_inv : ∀ w : ℝ, 0 < w → 1 / Real.exp w ≤ 1 / w := fun w hw ↦
    div_le_div_of_nonneg_left zero_le_one hw (by linarith [Real.add_one_le_exp w])
  have hid : (1 / 2 : ℝ) * (u / (Real.exp ℓ - 1)) * (Real.exp v / lm - Real.exp u / lp) =
      (1 / 2) * (Real.exp ℓ / (Real.exp ℓ - 1)) *
        ((1 / Real.exp u) * (u / lm) - (1 / Real.exp v) * (u / lp)) := by
    rw [← he_split]
    field_simp [heℓ1.ne', (Real.exp_pos u).ne', (Real.exp_pos v).ne']
  rw [hid, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
    abs_of_pos (div_pos (Real.exp_pos ℓ) heℓ1)]
  have ht1 : |(1 / Real.exp u) * (u / lm)| ≤ 2 / u := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr (Real.exp_pos u)), abs_div,
      abs_of_pos hu, abs_of_neg (by linarith)]
    have hr1 : u / (-lm) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    calc (1 / Real.exp u) * (u / -lm)
        ≤ (1 / u) * 2 := mul_le_mul (hexp_inv u hu) hr1 (div_nonneg hu.le (by linarith))
          (by positivity)
      _ = 2 / u := by ring
  have ht2 : |(1 / Real.exp v) * (u / lp)| ≤ 1 / v := by
    have hpos : 0 < lp := hu.trans_le hlp_pos
    rw [abs_mul, abs_of_pos (one_div_pos.mpr (Real.exp_pos v)),
      abs_of_pos (div_pos hu hpos)]
    have hr2 : u / lp ≤ 1 := (div_le_one hpos).mpr hlp_pos
    calc (1 / Real.exp v) * (u / lp)
        ≤ (1 / v) * 1 := mul_le_mul (hexp_inv v hv) hr2 (by positivity) (by positivity)
      _ = 1 / v := by ring
  calc (1 / 2) * (Real.exp ℓ / (Real.exp ℓ - 1)) *
        |(1 / Real.exp u) * (u / lm) - (1 / Real.exp v) * (u / lp)|
      ≤ (1 / 2) * 2 * (2 / u + 1 / v) :=
        mul_le_mul (mul_le_mul_of_nonneg_left heℓ_ratio (by norm_num))
          ((abs_sub _ _).trans (add_le_add ht1 ht2)) (abs_nonneg _) (by norm_num)
    _ = 2 / u + 1 / v := by ring

theorem tendsto_efficiency_length_atTop {κ δ : ℝ}
    (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun ℓ ↦ efficiency ℓ κ δ) atTop (𝓝 0) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1mek_pos : 0 < 1 - Real.exp (-κ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let C₁ : ℝ := 2 * κ / δ + 2 * κ / (1 - δ) + 2 + 3 / δ + 3 / (1 - δ)
  let C_B : ℝ := C₁ / (1 - Real.exp (-κ))
  let C_tot : ℝ := 8 * κ * δ * (1 - δ) * C_B ^ 2
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC_B : 0 ≤ C_B := by dsimp [C_B]; positivity
  have hC_tot : 0 ≤ C_tot := by dsimp [C_tot]; positivity
  have hinv : Tendsto (fun ℓ : ℝ ↦ C_tot / ℓ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
    exact efficiency_nonneg hℓ hκ hδ0 hδ1
  · let L₀ : ℝ := max (max (2 * κ / δ) (2 * κ / (1 - δ))) (max (2 / δ) (2 / (1 - δ)))
    filter_upwards [eventually_ge_atTop (max L₀ 2)] with ℓ hℓ_ge
    have hL₀ : L₀ ≤ ℓ := (le_max_left _ _).trans hℓ_ge
    have hℓ2 : 2 ≤ ℓ := (le_max_right _ _).trans hℓ_ge
    have hℓ : 0 < ℓ := by linarith
    have h_dl_2 : 2 ≤ δ * ℓ :=
      (div_le_iff₀' hδ0).mp (((le_max_left _ _).trans (le_max_right _ _)).trans hL₀)
    have h_d1l_2 : 2 ≤ (1 - δ) * ℓ :=
      (div_le_iff₀' h1δ).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hL₀)
    have h_k_dl : 2 * κ ≤ δ * ℓ :=
      (div_le_iff₀' hδ0).mp (((le_max_left _ _).trans (le_max_left _ _)).trans hL₀)
    have h_k_d1l : 2 * κ ≤ (1 - δ) * ℓ :=
      (div_le_iff₀' h1δ).mp (((le_max_right _ _).trans (le_max_left _ _)).trans hL₀)
    have h1m_neg : lambda1Minus ℓ κ δ ≤ -(δ * ℓ / 2) := by
      rw [lambda1Minus_def]; linarith
    have h2m_neg : lambda2Minus ℓ κ δ ≤ -((1 - δ) * ℓ / 2) := by
      rw [lambda2Minus_def]; linarith
    have h1m_ne : lambda1Minus ℓ κ δ ≠ 0 := by linarith
    have h2m_ne : lambda2Minus ℓ κ δ ≠ 0 := by linarith
    have heℓ_ge : 2 ≤ Real.exp ℓ := by linarith [Real.add_one_le_exp ℓ]
    have heℓ1 : 0 < Real.exp ℓ - 1 := by linarith
    have heℓ_ratio : Real.exp ℓ / (Real.exp ℓ - 1) ≤ 2 := by
      rw [div_le_iff₀ heℓ1]; linarith
    have heℓ_inv : 1 / (Real.exp ℓ - 1) ≤ 2 / Real.exp ℓ := by
      rw [div_le_div_iff₀ heℓ1 (Real.exp_pos ℓ)]; linarith
    have he_dl_ge : 2 ≤ Real.exp (δ * ℓ) := by linarith [Real.add_one_le_exp (δ * ℓ)]
    have he_d1l_ge : 2 ≤ Real.exp ((1 - δ) * ℓ) := by linarith [Real.add_one_le_exp ((1 - δ) * ℓ)]
    have he_dl_sub : Real.exp (δ * ℓ) / 2 ≤ Real.exp (δ * ℓ) - 1 := by linarith
    have he_d1l_sub : Real.exp ((1 - δ) * ℓ) / 2 ≤ Real.exp ((1 - δ) * ℓ) - 1 := by linarith
    have he_split : Real.exp (δ * ℓ) * Real.exp ((1 - δ) * ℓ) = Real.exp ℓ := by
      rw [← Real.exp_add]; congr 1; ring
    have hsinh_bound : 2 * δ * (1 - δ) * ℓ * (Real.exp ℓ - 1) /
        ((Real.exp (δ * ℓ) - 1) * (Real.exp ((1 - δ) * ℓ) - 1)) ≤ 8 * δ * (1 - δ) * ℓ := by
      have hden_ge : Real.exp ℓ / 4 ≤ (Real.exp (δ * ℓ) - 1) * (Real.exp ((1 - δ) * ℓ) - 1) := by
        calc Real.exp ℓ / 4 = (Real.exp (δ * ℓ) / 2) * (Real.exp ((1 - δ) * ℓ) / 2) := by
              rw [← he_split]; ring
          _ ≤ (Real.exp (δ * ℓ) - 1) * (Real.exp ((1 - δ) * ℓ) - 1) :=
              mul_le_mul he_dl_sub he_d1l_sub (by positivity) (by linarith)
      calc 2 * δ * (1 - δ) * ℓ * (Real.exp ℓ - 1) /
            ((Real.exp (δ * ℓ) - 1) * (Real.exp ((1 - δ) * ℓ) - 1))
          ≤ 2 * δ * (1 - δ) * ℓ * Real.exp ℓ / (Real.exp ℓ / 4) := by
            gcongr; linarith
        _ = 8 * δ * (1 - δ) * ℓ := by field_simp [(Real.exp_pos ℓ).ne']; ring
    have hexp_inv_le : ∀ u : ℝ, 0 < u → 1 / Real.exp u ≤ 1 / u := fun u hu ↦ by
      have : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      exact div_le_div_of_nonneg_left zero_le_one hu this
    have hrp10_sub_rp2L : |resetParticular1 1 ℓ κ δ 0 - resetParticular2 1 ℓ κ δ ℓ| ≤
        (2 * κ / δ + 2 * κ / (1 - δ) + 2) / ℓ := by
      have h1_id : (δ * ℓ) / lambda1Minus ℓ κ δ = -1 + κ / lambda1Minus ℓ κ δ := by
        rw [lambda1Minus_def]; field_simp [show κ - δ * ℓ ≠ 0 by rwa [← lambda1Minus_def]]
        ring
      have h2_id : ((1 - δ) * ℓ) / lambda2Minus ℓ κ δ = -1 + κ / lambda2Minus ℓ κ δ := by
        rw [lambda2Minus_def]; field_simp [show κ - (1 - δ) * ℓ ≠ 0 by rwa [← lambda2Minus_def]]
        ring
      have hdiff_id : resetParticular1Gen 1 ℓ κ δ 0 - resetParticular2Gen 1 ℓ κ δ ℓ =
          (1 / 2 : ℝ) * (Real.exp ℓ / (Real.exp ℓ - 1)) *
            (κ / lambda1Minus ℓ κ δ - κ / lambda2Minus ℓ κ δ) +
          (1 / 2 : ℝ) * (1 / (Real.exp ℓ - 1)) *
            (((1 - δ) * ℓ) / lambda2Plus ℓ κ δ - (δ * ℓ) / lambda1Plus ℓ κ δ) := by
        rw [resetParticular1Gen_def, resetParticular2Gen_def, sub_zero, sub_self, Real.exp_zero]
        linear_combination (1 / 2 : ℝ) * (Real.exp ℓ / (Real.exp ℓ - 1)) * (h1_id - h2_id)
      rw [resetParticular1_eq_gen h1m_ne, resetParticular2_eq_gen h2m_ne, hdiff_id]
      have ha1 : |κ / lambda1Minus ℓ κ δ| ≤ 2 * κ / (δ * ℓ) := by
        rw [abs_div, abs_of_pos hκ, abs_of_neg (by linarith),
          show 2 * κ / (δ * ℓ) = κ / (δ * ℓ / 2) by ring]
        exact div_le_div_of_nonneg_left hκ.le (by positivity) (by linarith)
      have ha2 : |κ / lambda2Minus ℓ κ δ| ≤ 2 * κ / ((1 - δ) * ℓ) := by
        rw [abs_div, abs_of_pos hκ, abs_of_neg (by linarith),
          show 2 * κ / ((1 - δ) * ℓ) = κ / ((1 - δ) * ℓ / 2) by field_simp [h1δ.ne', hℓ.ne']]
        exact div_le_div_of_nonneg_left hκ.le (by positivity) (by linarith)
      have ha3 : |(1 - δ) * ℓ / lambda2Plus ℓ κ δ| ≤ 1 := by
        have hpos : 0 < lambda2Plus ℓ κ δ := lambda2Plus_pos hℓ hκ hδ1
        rw [abs_of_pos (div_pos (mul_pos h1δ hℓ) hpos), div_le_one hpos, lambda2Plus_def]
        linarith
      have ha4 : |δ * ℓ / lambda1Plus ℓ κ δ| ≤ 1 := by
        have hpos : 0 < lambda1Plus ℓ κ δ := lambda1Plus_pos hℓ hκ hδ0
        rw [abs_of_pos (div_pos (mul_pos hδ0 hℓ) hpos), div_le_one hpos, lambda1Plus_def]
        linarith
      have hb1 : |(1 / 2 : ℝ) * (Real.exp ℓ / (Real.exp ℓ - 1)) *
          (κ / lambda1Minus ℓ κ δ - κ / lambda2Minus ℓ κ δ)| ≤
          (2 * κ / δ + 2 * κ / (1 - δ)) / ℓ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num),
          abs_of_pos (div_pos (Real.exp_pos ℓ) heℓ1)]
        calc (1 / 2) * (Real.exp ℓ / (Real.exp ℓ - 1)) *
              |κ / lambda1Minus ℓ κ δ - κ / lambda2Minus ℓ κ δ|
            ≤ (1 / 2) * 2 * (2 * κ / (δ * ℓ) + 2 * κ / ((1 - δ) * ℓ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left heℓ_ratio (by norm_num))
                ((abs_sub _ _).trans (add_le_add ha1 ha2)) (abs_nonneg _) (by norm_num)
          _ = (2 * κ / δ + 2 * κ / (1 - δ)) / ℓ := by
              field_simp [hδ0.ne', h1δ.ne', hℓ.ne']
      have hb2 : |(1 / 2 : ℝ) * (1 / (Real.exp ℓ - 1)) *
          ((1 - δ) * ℓ / lambda2Plus ℓ κ δ - δ * ℓ / lambda1Plus ℓ κ δ)| ≤ 2 / ℓ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_pos (one_div_pos.mpr heℓ1)]
        have h_inv_ℓ : 1 / (Real.exp ℓ - 1) ≤ 2 / ℓ :=
          heℓ_inv.trans (by
            rw [show 2 / Real.exp ℓ = 2 * (1 / Real.exp ℓ) by ring,
              show 2 / ℓ = 2 * (1 / ℓ) by ring]
            exact mul_le_mul_of_nonneg_left (hexp_inv_le ℓ hℓ) zero_le_two)
        calc (1 / 2) * (1 / (Real.exp ℓ - 1)) *
              |(1 - δ) * ℓ / lambda2Plus ℓ κ δ - δ * ℓ / lambda1Plus ℓ κ δ|
            ≤ (1 / 2) * (2 / ℓ) * (1 + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h_inv_ℓ (by norm_num))
                ((abs_sub _ _).trans (add_le_add ha3 ha4)) (abs_nonneg _) (by positivity)
          _ = 2 / ℓ := by ring
      exact (abs_add_le _ _).trans (by
        calc _ ≤ (2 * κ / δ + 2 * κ / (1 - δ)) / ℓ + 2 / ℓ := add_le_add hb1 hb2
          _ = (2 * κ / δ + 2 * κ / (1 - δ) + 2) / ℓ := by ring)
    have hrp1a_abs : |resetParticular1 1 ℓ κ δ (δ * ℓ)| ≤
        2 / (δ * ℓ) + 1 / ((1 - δ) * ℓ) := by
      rw [resetParticular1_eq_gen h1m_ne, resetParticular1Gen_def,
        show ℓ - δ * ℓ = (1 - δ) * ℓ by ring]
      exact apex_term_abs_le hℓ (mul_pos hδ0 hℓ) (mul_pos h1δ hℓ) he_split heℓ_ratio
        h1m_neg (by rw [lambda1Plus_def]; linarith)
    have hrp2a_abs : |resetParticular2 1 ℓ κ δ (δ * ℓ)| ≤
        2 / ((1 - δ) * ℓ) + 1 / (δ * ℓ) := by
      rw [resetParticular2_eq_gen h2m_ne, resetParticular2Gen_def,
        show ℓ - δ * ℓ = (1 - δ) * ℓ by ring]
      exact apex_term_abs_le hℓ (mul_pos h1δ hℓ) (mul_pos hδ0 hℓ)
        (by rw [mul_comm, he_split]) heℓ_ratio h2m_neg (by rw [lambda2Plus_def]; linarith)
    have hdB_abs : |resetDeltaB 1 ℓ κ δ| ≤ C_B / ℓ := by
      rw [resetDeltaB_def, abs_div, abs_of_pos h1mek_pos]
      have hek_le : Real.exp (-κ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hnum : |Real.exp (-κ) * (resetParticular1 1 ℓ κ δ 0 - resetParticular2 1 ℓ κ δ ℓ) -
          (resetParticular1 1 ℓ κ δ (δ * ℓ) - resetParticular2 1 ℓ κ δ (δ * ℓ))| ≤ C₁ / ℓ := by
        calc _ ≤ Real.exp (-κ) * |resetParticular1 1 ℓ κ δ 0 - resetParticular2 1 ℓ κ δ ℓ| +
              (|resetParticular1 1 ℓ κ δ (δ * ℓ)| + |resetParticular2 1 ℓ κ δ (δ * ℓ)|) := by
                have h1 := abs_sub
                  (Real.exp (-κ) * (resetParticular1 1 ℓ κ δ 0 - resetParticular2 1 ℓ κ δ ℓ))
                  (resetParticular1 1 ℓ κ δ (δ * ℓ) - resetParticular2 1 ℓ κ δ (δ * ℓ))
                rw [abs_mul, abs_of_pos (Real.exp_pos (-κ))] at h1
                exact h1.trans (add_le_add le_rfl (abs_sub _ _))
          _ ≤ 1 * ((2 * κ / δ + 2 * κ / (1 - δ) + 2) / ℓ) +
              ((2 / (δ * ℓ) + 1 / ((1 - δ) * ℓ)) + (2 / ((1 - δ) * ℓ) + 1 / (δ * ℓ))) :=
              add_le_add (mul_le_mul hek_le hrp10_sub_rp2L (abs_nonneg _) zero_le_one)
                (add_le_add hrp1a_abs hrp2a_abs)
          _ = C₁ / ℓ := by dsimp [C₁]; field_simp [hδ0.ne', h1δ.ne', hℓ.ne']; ring
      calc _ ≤ (C₁ / ℓ) / (1 - Real.exp (-κ)) := div_le_div_of_nonneg_right hnum h1mek_pos.le
        _ = C_B / ℓ := by dsimp [C_B]; ring
    have hpD_le : normDiffProb ℓ κ δ ≤ 1 := (normDiffProb_mem_Ioo hℓ hκ hδ0 hδ1).2.le
    have hpD_pos : 0 ≤ normDiffProb ℓ κ δ := (normDiffProb_mem_Ioo hℓ hκ hδ0 hδ1).1.le
    have hdB_sq : resetDeltaB 1 ℓ κ δ ^ 2 ≤ (C_B / ℓ) ^ 2 := by
      rw [← sq_abs (resetDeltaB 1 ℓ κ δ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdB_abs 2
    rw [efficiency_eq_exp hℓ hκ hδ0 hδ1]
    have hsinh_nn : 0 ≤ 2 * δ * (1 - δ) * ℓ * (Real.exp ℓ - 1) /
        ((Real.exp (δ * ℓ) - 1) * (Real.exp ((1 - δ) * ℓ) - 1)) :=
      div_nonneg (mul_nonneg (by positivity) heℓ1.le) (mul_nonneg (by linarith) (by linarith))
    calc κ * normDiffProb ℓ κ δ * resetDeltaB 1 ℓ κ δ ^ 2 *
          (2 * δ * (1 - δ) * ℓ * (Real.exp ℓ - 1) /
            ((Real.exp (δ * ℓ) - 1) * (Real.exp ((1 - δ) * ℓ) - 1)))
        ≤ (κ * 1 * (C_B / ℓ) ^ 2) * (8 * δ * (1 - δ) * ℓ) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hpD_le hκ.le) hdB_sq (sq_nonneg _)
              (by positivity))
            hsinh_bound hsinh_nn (by positivity)
      _ = C_tot / ℓ := by dsimp [C_tot]; field_simp [hℓ.ne']

private lemma tendsto_coth_half_atTop :
    Tendsto (fun u : ℝ ↦ Real.coth (u / 2)) atTop (𝓝 1) :=
  Real.tendsto_coth_atTop.comp (tendsto_id.atTop_div_const two_pos)

theorem tendsto_idealRatchetEfficiency_kappa_atTop {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (fun κ ↦ idealRatchetEfficiency ℓ κ) atTop (𝓝 0) := by
  have hcoth := tendsto_coth_half_atTop
  have h1 : Tendsto (fun κ : ℝ ↦ ℓ * Real.coth (ℓ / 2) / κ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hnum : Tendsto (fun κ : ℝ ↦
      (ℓ ^ 2 / κ) * (ℓ * Real.coth (ℓ / 2) / κ - Real.coth (κ / 2)) ^ 2) atTop (𝓝 0) := by
    have hz := (tendsto_const_nhds (x := ℓ ^ 2)).div_atTop tendsto_id
    simpa using hz.mul ((h1.sub hcoth).pow 2)
  have hinv2 : Tendsto (fun κ : ℝ ↦ ℓ ^ 2 / κ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hf1 : Tendsto (fun κ : ℝ ↦ ℓ ^ 2 / κ ^ 2 - 1) atTop (𝓝 (-1)) := by
    simpa using hinv2.sub tendsto_const_nhds
  have hf2 : Tendsto (fun κ : ℝ ↦ 2 * (ℓ ^ 2 / κ ^ 2 - 1) +
      ℓ ^ 3 * Real.coth (ℓ / 2) / κ ^ 2 - ℓ ^ 2 * Real.coth (κ / 2) / κ) atTop (𝓝 (-2)) := by
    have h2 : Tendsto (fun κ : ℝ ↦ ℓ ^ 3 * Real.coth (ℓ / 2) / κ ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have h3 : Tendsto (fun κ : ℝ ↦ ℓ ^ 2 * Real.coth (κ / 2) / κ) atTop (𝓝 0) := by
      have hz : Tendsto (fun κ : ℝ ↦ ℓ ^ 2 / κ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa [mul_div_assoc] using (hz.mul hcoth).congr (fun κ ↦ by ring)
    simpa using ((hf1.const_mul 2).add h2).sub h3
  have hden : Tendsto (fun κ : ℝ ↦ (ℓ ^ 2 / κ ^ 2 - 1) * (2 * (ℓ ^ 2 / κ ^ 2 - 1) +
      ℓ ^ 3 * Real.coth (ℓ / 2) / κ ^ 2 - ℓ ^ 2 * Real.coth (κ / 2) / κ)) atTop (𝓝 2) := by
    simpa using hf1.mul hf2
  have hlim : Tendsto (fun κ : ℝ ↦
      ((ℓ ^ 2 / κ) * (ℓ * Real.coth (ℓ / 2) / κ - Real.coth (κ / 2)) ^ 2) /
        ((ℓ ^ 2 / κ ^ 2 - 1) * (2 * (ℓ ^ 2 / κ ^ 2 - 1) +
          ℓ ^ 3 * Real.coth (ℓ / 2) / κ ^ 2 - ℓ ^ 2 * Real.coth (κ / 2) / κ)))
      atTop (𝓝 0) := by
    have h := hnum.div hden two_ne_zero
    rw [zero_div] at h
    exact h.congr (fun _ ↦ rfl)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop ℓ] with κ hκ_gt
  have hκ : 0 < κ := hℓ.trans hκ_gt
  rw [idealRatchetEfficiency_of_ne hκ_gt.ne']
  field_simp [hκ.ne']

theorem tendsto_idealRatchetEfficiency_length_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun ℓ ↦ idealRatchetEfficiency ℓ κ) atTop (𝓝 0) := by
  have hcoth := tendsto_coth_half_atTop
  have h1 : Tendsto (fun ℓ : ℝ ↦ κ * Real.coth (κ / 2) / ℓ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hnum : Tendsto (fun ℓ : ℝ ↦
      (κ / ℓ) * (Real.coth (ℓ / 2) - κ * Real.coth (κ / 2) / ℓ) ^ 2) atTop (𝓝 0) := by
    have hz := (tendsto_const_nhds (x := κ)).div_atTop tendsto_id
    simpa using hz.mul ((hcoth.sub h1).pow 2)
  have hinv2 : Tendsto (fun ℓ : ℝ ↦ κ ^ 2 / ℓ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hf1 : Tendsto (fun ℓ : ℝ ↦ 1 - κ ^ 2 / ℓ ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv2
  have hf2 : Tendsto (fun ℓ : ℝ ↦
      2 * (1 - κ ^ 2 / ℓ ^ 2) / ℓ + Real.coth (ℓ / 2) - κ * Real.coth (κ / 2) / ℓ)
      atTop (𝓝 1) := by
    have hz1 : Tendsto (fun ℓ : ℝ ↦ 2 * (1 - κ ^ 2 / ℓ ^ 2) / ℓ) atTop (𝓝 0) := by
      have hi : Tendsto (fun ℓ : ℝ ↦ (1 : ℝ) / ℓ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa [mul_div_assoc] using ((hf1.const_mul 2).mul hi).congr (fun ℓ ↦ by ring)
    simpa using (hz1.add hcoth).sub h1
  have hden : Tendsto (fun ℓ : ℝ ↦ (1 - κ ^ 2 / ℓ ^ 2) *
      (2 * (1 - κ ^ 2 / ℓ ^ 2) / ℓ + Real.coth (ℓ / 2) - κ * Real.coth (κ / 2) / ℓ))
      atTop (𝓝 1) := by
    simpa using hf1.mul hf2
  have hlim : Tendsto (fun ℓ : ℝ ↦
      ((κ / ℓ) * (Real.coth (ℓ / 2) - κ * Real.coth (κ / 2) / ℓ) ^ 2) /
        ((1 - κ ^ 2 / ℓ ^ 2) *
          (2 * (1 - κ ^ 2 / ℓ ^ 2) / ℓ + Real.coth (ℓ / 2) - κ * Real.coth (κ / 2) / ℓ)))
      atTop (𝓝 0) := by
    have h := hnum.div hden one_ne_zero
    rw [zero_div] at h
    exact h.congr (fun _ ↦ rfl)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop κ] with ℓ hℓ_gt
  have hℓ : 0 < ℓ := hκ.trans hℓ_gt
  rw [idealRatchetEfficiency_of_ne hℓ_gt.ne]
  field_simp [hℓ.ne']

/-- Coupled zero-diffusion / strong-potential limit (`main.tex:529`): taking $\ell \to \infty$
with $\kappa = c \ell^2$ ($c > 0$ fixed) yields $\eta_{\mathrm{ideal}} \to 1 / (1 + 2 c)$. -/
theorem tendsto_idealRatchetEfficiency_coupled {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ℓ ↦ idealRatchetEfficiency ℓ (c * ℓ ^ 2)) atTop (𝓝 (1 / (1 + 2 * c))) := by
  have hcoth_ℓ := tendsto_coth_half_atTop
  have hcoth_c : Tendsto (fun ℓ : ℝ ↦ Real.coth (c * ℓ ^ 2 / 2)) atTop (𝓝 1) := by
    have harg : Tendsto (fun ℓ : ℝ ↦ c * ℓ ^ 2 / 2) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hc).atTop_div_const two_pos
    exact Real.tendsto_coth_atTop.comp harg
  have hqℓ : Tendsto (fun ℓ : ℝ ↦ Real.coth (ℓ / 2) / ℓ) atTop (𝓝 0) := by
    have hi : Tendsto (fun ℓ : ℝ ↦ (1 : ℝ) / ℓ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [div_eq_mul_inv] using hcoth_ℓ.mul hi
  have hnum : Tendsto (fun ℓ : ℝ ↦
      c * (Real.coth (ℓ / 2) / ℓ - c * Real.coth (c * ℓ ^ 2 / 2)) ^ 2)
      atTop (𝓝 (c ^ 3)) := by
    have h := (tendsto_const_nhds (x := c)).mul ((hqℓ.sub (hcoth_c.const_mul c)).pow 2)
    rw [show c * (0 - c * 1) ^ 2 = c ^ 3 by ring] at h
    exact h
  have hinv2 : Tendsto (fun ℓ : ℝ ↦ (1 : ℝ) / ℓ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hf1 : Tendsto (fun ℓ : ℝ ↦ 1 / ℓ ^ 2 - c ^ 2) atTop (𝓝 (-c ^ 2)) := by
    simpa using hinv2.sub tendsto_const_nhds
  have hf2 : Tendsto (fun ℓ : ℝ ↦
      2 / ℓ ^ 2 - 2 * c ^ 2 + Real.coth (ℓ / 2) / ℓ - c * Real.coth (c * ℓ ^ 2 / 2))
      atTop (𝓝 (-(c * (1 + 2 * c)))) := by
    have h2 : Tendsto (fun ℓ : ℝ ↦ (2 : ℝ) / ℓ ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have h := ((h2.sub (tendsto_const_nhds (x := 2 * c ^ 2))).add hqℓ).sub (hcoth_c.const_mul c)
    rw [show 0 - 2 * c ^ 2 + 0 - c * 1 = -(c * (1 + 2 * c)) by ring] at h
    exact h
  have hden_ne : c ^ 3 * (1 + 2 * c) ≠ 0 := by positivity
  have hden : Tendsto (fun ℓ : ℝ ↦ (1 / ℓ ^ 2 - c ^ 2) *
      (2 / ℓ ^ 2 - 2 * c ^ 2 + Real.coth (ℓ / 2) / ℓ - c * Real.coth (c * ℓ ^ 2 / 2)))
      atTop (𝓝 (c ^ 3 * (1 + 2 * c))) := by
    have h := hf1.mul hf2
    rw [show -c ^ 2 * -(c * (1 + 2 * c)) = c ^ 3 * (1 + 2 * c) by ring] at h
    exact h
  have hlim := hnum.div hden hden_ne
  rw [show c ^ 3 / (c ^ 3 * (1 + 2 * c)) = 1 / (1 + 2 * c) by field_simp [hc.ne']] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (1 / c))] with ℓ hℓ_gt
  have hℓ : 0 < ℓ := (le_max_left _ _).trans_lt hℓ_gt
  have h1c : 1 / c < ℓ := (le_max_right _ _).trans_lt hℓ_gt
  have hne : c * ℓ ^ 2 ≠ ℓ := by
    intro heq
    have hcl : 1 < c * ℓ := (div_lt_iff₀' hc).mp h1c
    nlinarith
  dsimp only [Pi.div_apply]
  rw [idealRatchetEfficiency_of_ne hne]
  field_simp [hℓ.ne']

/-- Physical zero-diffusion limit $D_0 \to 0^+$ in the ideal ratchet (`main.tex:529`):
$\eta_{\mathrm{ideal}}(\ell(D_0), \kappa(D_0)) \to 1 / (1 + 2 c)$ with $c = h / (L^2 r)$. -/
theorem tendsto_idealRatchetEfficiency_diff_zero {L h r : ℝ}
    (hL : 0 < L) (hh : 0 < h) (hr : 0 < r) :
    Tendsto (fun D₀ ↦ idealRatchetEfficiency (rescaledLength L D₀ r) (couplingStrength h D₀))
      (𝓝[>] 0) (𝓝 (1 / (1 + 2 * (h / (L ^ 2 * r))))) := by
  set c : ℝ := h / (L ^ 2 * r)
  have hc : 0 < c := by dsimp [c]; positivity
  have hℓ_top : Tendsto (fun D₀ : ℝ ↦ rescaledLength L D₀ r) (𝓝[>] 0) atTop := by
    have hσ_tend : Tendsto (fun D₀ : ℝ ↦ diffLengthScale D₀ r) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hs : Continuous fun D₀ : ℝ ↦ Real.sqrt (D₀ / r) := by continuity
        simpa [diffLengthScale_def] using (hs.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with D₀ hD₀
        exact diffLengthScale_pos hD₀ hr
    have hinv := Tendsto.inv_tendsto_nhdsGT_zero hσ_tend
    simpa [rescaledLength_def, div_eq_mul_inv] using hinv.const_mul_atTop hL
  have hlim := (tendsto_idealRatchetEfficiency_coupled hc).comp hℓ_top
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with D₀ hD₀
  dsimp only [Function.comp_apply]
  have hκ_eq : couplingStrength h D₀ = c * rescaledLength L D₀ r ^ 2 := by
    rw [couplingStrength_def, rescaledLength_def, div_pow, diffLengthScale_sq hD₀.le hr]
    dsimp [c]
    field_simp [hL.ne', hD₀.ne', hr.ne']
  rw [hκ_eq]

/-- Secondary limit $c = h / (L^2 r) \to 0^+$ in the coupled zero-diffusion limit (`main.tex:529`),
approaching unit efficiency $1$. -/
theorem tendsto_coupled_efficiency_limit_zero :
    Tendsto (fun c : ℝ ↦ 1 / (1 + 2 * c)) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun c : ℝ ↦ 1 / (1 + 2 * c)) 0 :=
    continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (by norm_num)
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

/-! ### Rational interval arithmetic, non-monotonicity (`main.tex:490`),
  and Figure 10 refutations -/

private def qIn (x : ℝ) (p : ℚ × ℚ) : Prop := x ∈ Set.Icc (p.1 : ℝ) (p.2 : ℝ)

private def qMul (p q : ℚ × ℚ) : ℚ × ℚ :=
  (min (min (p.1 * q.1) (p.1 * q.2)) (min (p.2 * q.1) (p.2 * q.2)),
   max (max (p.1 * q.1) (p.1 * q.2)) (max (p.2 * q.1) (p.2 * q.2)))

private def qDivPos (p q : ℚ × ℚ) : ℚ × ℚ :=
  (min (p.1 / q.1) (p.1 / q.2), max (p.2 / q.1) (p.2 / q.2))

private def qDivNeg (p q : ℚ × ℚ) : ℚ × ℚ :=
  (min (p.2 / q.1) (p.2 / q.2), max (p.1 / q.1) (p.1 / q.2))

private def qSq (p : ℚ × ℚ) : ℚ × ℚ :=
  (if 0 ≤ p.1 then p.1 ^ 2 else if p.2 ≤ 0 then p.2 ^ 2 else 0, max (p.1 ^ 2) (p.2 ^ 2))

private def qComb (f u v : ℚ × ℚ) (d₁ d₂ : ℚ) : ℚ × ℚ :=
  qMul f (min (u.1 / d₁) (u.2 / d₁) - v.2 / d₂, max (u.1 / d₁) (u.2 / d₁) - v.1 / d₂)

private def qCothHalf (e : ℚ × ℚ) : ℚ × ℚ := (1 + 2 / (e.2 - 1), 1 + 2 / (e.1 - 1))

private def qExpDecomp (m n : ℕ) (ea eb : ℚ × ℚ) : ℚ × ℚ :=
  (ea.1 ^ m * eb.1 ^ n, ea.2 ^ m * eb.2 ^ n)

private lemma qIn_one : qIn (1 : ℝ) (1, 1) := by simp [qIn]

private lemma qIn_const (c : ℚ) : qIn (c : ℝ) (c, c) := ⟨le_rfl, le_rfl⟩

private lemma qIn_add {x y : ℝ} {p q : ℚ × ℚ} (hx : qIn x p) (hy : qIn y q) :
    qIn (x + y) (p.1 + q.1, p.2 + q.2) :=
  ⟨by simpa [qIn] using add_le_add hx.1 hy.1, by simpa [qIn] using add_le_add hx.2 hy.2⟩

private lemma qIn_sub {x y : ℝ} {p q : ℚ × ℚ} (hx : qIn x p) (hy : qIn y q) :
    qIn (x - y) (p.1 - q.2, p.2 - q.1) :=
  ⟨by simpa [qIn] using sub_le_sub hx.1 hy.2, by simpa [qIn] using sub_le_sub hx.2 hy.1⟩

private lemma qIn_scale {c : ℚ} (hc : 0 ≤ c) {x : ℝ} {p : ℚ × ℚ} (hx : qIn x p) :
    qIn ((c : ℝ) * x) (c * p.1, c * p.2) := by
  have hc' : (0 : ℝ) ≤ c := Rat.cast_nonneg.mpr hc
  exact ⟨by simpa [qIn] using mul_le_mul_of_nonneg_left hx.1 hc',
    by simpa [qIn] using mul_le_mul_of_nonneg_left hx.2 hc'⟩

private lemma qIn_invPos {x : ℝ} {p : ℚ × ℚ} (hp : 0 < p.1) (hx : qIn x p) :
    qIn x⁻¹ (p.2⁻¹, p.1⁻¹) := by
  have hp' : (0 : ℝ) < p.1 := Rat.cast_pos.mpr hp
  exact ⟨by simpa [qIn] using inv_anti₀ (hp'.trans_le hx.1) hx.2,
    by simpa [qIn] using inv_anti₀ hp' hx.1⟩

private lemma qIn_div_const_pos {c : ℚ} (hc : 0 < c) {x : ℝ} {p : ℚ × ℚ} (hx : qIn x p) :
    qIn (x / (c : ℝ)) (p.1 / c, p.2 / c) := by
  have hc' : (0 : ℝ) < c := Rat.cast_pos.mpr hc
  exact ⟨by simpa [qIn] using div_le_div_of_nonneg_right hx.1 hc'.le,
    by simpa [qIn] using div_le_div_of_nonneg_right hx.2 hc'.le⟩

private lemma mul_mem_min_max_left {x a b y : ℝ} (hx : x ∈ Set.Icc a b) :
    x * y ∈ Set.Icc (min (a * y) (b * y)) (max (a * y) (b * y)) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hx.1 hy),
      le_max_of_le_right (mul_le_mul_of_nonneg_right hx.2 hy)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hx.2 hy),
      le_max_of_le_left (mul_le_mul_of_nonpos_right hx.1 hy)⟩

private lemma mul_mem_min_max_right {y c d z : ℝ} (hy : y ∈ Set.Icc c d) :
    z * y ∈ Set.Icc (min (z * c) (z * d)) (max (z * c) (z * d)) := by
  simpa [mul_comm] using mul_mem_min_max_left (y := z) hy

private lemma qIn_mul {x y : ℝ} {p q : ℚ × ℚ} (hx : qIn x p) (hy : qIn y q) :
    qIn (x * y) (qMul p q) := by
  have h1 := mul_mem_min_max_left (y := y) hx
  have ha := mul_mem_min_max_right (z := (p.1 : ℝ)) hy
  have hb := mul_mem_min_max_right (z := (p.2 : ℝ)) hy
  exact ⟨by simpa only [qIn, qMul, Rat.cast_min, Rat.cast_mul] using
      (min_le_min ha.1 hb.1).trans h1.1,
    by simpa only [qIn, qMul, Rat.cast_max, Rat.cast_mul] using
      h1.2.trans (max_le_max ha.2 hb.2)⟩

private lemma iv_div_pos_r {x y a₁ b₁ a₂ b₂ : ℝ}
    (hx : x ∈ Set.Icc a₁ b₁) (hy : y ∈ Set.Icc a₂ b₂) (ha₂ : 0 < a₂) :
    x / y ∈ Set.Icc (min (a₁ / a₂) (a₁ / b₂)) (max (b₁ / a₂) (b₁ / b₂)) := by
  have hy0 : 0 < y := ha₂.trans_le hy.1
  have hyi : y⁻¹ ∈ Set.Icc b₂⁻¹ a₂⁻¹ := ⟨inv_anti₀ hy0 hy.2, inv_anti₀ ha₂ hy.1⟩
  have hx1 : a₁ / y ≤ x / y := div_le_div_of_nonneg_right hx.1 hy0.le
  have hx2 : x / y ≤ b₁ / y := div_le_div_of_nonneg_right hx.2 hy0.le
  have h1 := mul_mem_min_max_right (z := a₁) hyi
  have h2 := mul_mem_min_max_right (z := b₁) hyi
  simp only [← div_eq_mul_inv, min_comm (a₁ / b₂) (a₁ / a₂), max_comm (b₁ / b₂) (b₁ / a₂)] at h1 h2
  exact ⟨h1.1.trans hx1, hx2.trans h2.2⟩

private lemma qIn_divPos {x y : ℝ} {p q : ℚ × ℚ}
    (hq : 0 < q.1) (hx : qIn x p) (hy : qIn y q) :
    qIn (x / y) (qDivPos p q) := by
  have h := iv_div_pos_r hx hy (Rat.cast_pos.mpr hq)
  simpa only [qIn, qDivPos, Rat.cast_min, Rat.cast_max, Rat.cast_div] using h

private lemma qIn_divNeg {x y : ℝ} {p q : ℚ × ℚ}
    (hq : q.2 < 0) (hx : qIn x p) (hy : qIn y q) :
    qIn (x / y) (qDivNeg p q) := by
  have hnx : -x ∈ Set.Icc (-(p.2 : ℝ)) (-(p.1 : ℝ)) := ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  have hny : -y ∈ Set.Icc (-(q.2 : ℝ)) (-(q.1 : ℝ)) := ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩
  have h := iv_div_pos_r hnx hny (neg_pos.mpr (by exact_mod_cast hq : (q.2 : ℝ) < 0))
  simp only [neg_div_neg_eq, min_comm, max_comm] at h
  simpa only [qIn, qDivNeg, Rat.cast_min, Rat.cast_max, Rat.cast_div,
    min_comm (p.2 / q.2 : ℝ) (p.2 / q.1), max_comm (p.1 / q.2 : ℝ) (p.1 / q.1)] using h

private lemma qIn_sq {x : ℝ} {p : ℚ × ℚ} (hx : qIn x p) :
    qIn (x ^ 2) (qSq p) := by
  have hlo : ((qSq p).1 : ℝ) ≤ x ^ 2 := by
    dsimp only [qSq]
    by_cases h1 : 0 ≤ p.1
    · have h1' : (0 : ℝ) ≤ p.1 := Rat.cast_nonneg.mpr h1
      simpa [h1] using pow_le_pow_left₀ h1' hx.1 2
    · by_cases h2 : p.2 ≤ 0
      · have h2' : (p.2 : ℝ) ≤ 0 := Rat.cast_nonpos.mpr h2
        have hsq : (-(p.2 : ℝ)) ^ 2 ≤ (-x) ^ 2 :=
          pow_le_pow_left₀ (neg_nonneg.mpr h2') (neg_le_neg hx.2) 2
        simpa [h1, h2] using hsq
      · simp [h1, h2, sq_nonneg x]
  have hhi : x ^ 2 ≤ ((qSq p).2 : ℝ) := by
    have hlow : -max |(p.1 : ℝ)| |(p.2 : ℝ)| ≤ x :=
      (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hx.1)
    have hhigh : x ≤ max |(p.1 : ℝ)| |(p.2 : ℝ)| :=
      hx.2.trans ((le_abs_self _).trans (le_max_right _ _))
    have hsq : |x| ^ 2 ≤ (max |(p.1 : ℝ)| |(p.2 : ℝ)|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨hlow, hhigh⟩) 2
    simp only [qSq, Rat.cast_max, Rat.cast_pow]
    rcases le_total |(p.1 : ℝ)| |(p.2 : ℝ)| with h | h
    · rw [max_eq_right h, sq_abs, sq_abs] at hsq; exact hsq.trans (le_max_right _ _)
    · rw [max_eq_left h, sq_abs, sq_abs] at hsq; exact hsq.trans (le_max_left _ _)
  exact ⟨hlo, hhi⟩

private lemma qIn_comb (d₁ d₂ : ℚ) (hd₂ : 0 ≤ d₂) {f u v : ℝ} {pf pu pv : ℚ × ℚ}
    (hf : qIn f pf) (hu : qIn u pu) (hv : qIn v pv) :
    qIn (f * (u / (d₁ : ℝ) - v / (d₂ : ℝ))) (qComb pf pu pv d₁ d₂) := by
  have hu' : qIn (u / (d₁ : ℝ))
      (min (pu.1 / d₁) (pu.2 / d₁), max (pu.1 / d₁) (pu.2 / d₁)) := by
    have h := mul_mem_min_max_left (y := (d₁ : ℝ)⁻¹) hu
    simp only [← div_eq_mul_inv] at h
    simpa only [qIn, Rat.cast_min, Rat.cast_max, Rat.cast_div] using h
  have hd₂' : (0 : ℝ) ≤ d₂ := Rat.cast_nonneg.mpr hd₂
  have hv' : qIn (v / (d₂ : ℝ)) (pv.1 / d₂, pv.2 / d₂) := by
    refine ⟨?_, ?_⟩ <;> simp only [Rat.cast_div]
    · exact div_le_div_of_nonneg_right hv.1 hd₂'
    · exact div_le_div_of_nonneg_right hv.2 hd₂'
  exact qIn_mul hf (qIn_sub hu' hv')

private lemma qIn_lt {x y : ℝ} {p q : ℚ × ℚ} (hx : qIn x p) (hy : qIn y q) (h : p.2 < q.1) :
    x < y :=
  lt_of_le_of_lt hx.2 ((Rat.cast_lt.mpr h).trans_le hy.1)

private def qExp1 : ℚ × ℚ := (271828182 / 10 ^ 8, 271828183 / 10 ^ 8)
private def qExpHalf : ℚ × ℚ := (164872127 / 10 ^ 8, 164872128 / 10 ^ 8)
private def qExpTenth : ℚ × ℚ := (110517091 / 10 ^ 8, 110517092 / 10 ^ 8)
private def qExpThird : ℚ × ℚ := (139561242 / 10 ^ 8, 139561243 / 10 ^ 8)

private lemma exp_one_qIn : qIn (Real.exp ((1 : ℚ) : ℝ)) qExp1 := by
  rw [Rat.cast_one]
  exact ⟨by norm_num [qExp1]; linarith [Real.exp_one_gt_d9],
    by norm_num [qExp1]; linarith [Real.exp_one_lt_d9]⟩

private lemma exp_half_qIn : qIn (Real.exp ((1 / 2 : ℚ) : ℝ)) qExpHalf := by
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  refine ⟨?_, ?_⟩ <;> by_contra h <;> push Not at h <;> norm_num [qExpHalf] at h
  · have : Real.exp (1 / 2) ^ 2 < (164872127 / 10 ^ 8 : ℝ) ^ 2 := by nlinarith
    linarith [Real.exp_one_gt_d9]
  · have : (164872128 / 10 ^ 8 : ℝ) ^ 2 < Real.exp (1 / 2) ^ 2 := by nlinarith
    linarith [Real.exp_one_lt_d9]

private lemma exp_qIn_of_taylor {q a b : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (hn : 0 < n)
    (ha : (a : ℝ) ≤ ∑ m ∈ Finset.range n, (q : ℝ) ^ m / (m.factorial : ℝ))
    (hb : ∑ m ∈ Finset.range n, (q : ℝ) ^ m / (m.factorial : ℝ) +
      (q : ℝ) ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ)) ≤ b) :
    qIn (Real.exp (q : ℝ)) (a, b) :=
  ⟨ha.trans (Real.sum_le_exp_of_nonneg (Rat.cast_nonneg.mpr hq0) n),
   (Real.exp_bound' (Rat.cast_nonneg.mpr hq0) ((Rat.cast_le.mpr hq1).trans_eq Rat.cast_one)
     hn).trans hb⟩

private lemma exp_one_tenth_qIn : qIn (Real.exp ((1 / 10 : ℚ) : ℝ)) qExpTenth :=
  exp_qIn_of_taylor (by norm_num) (by norm_num) (n := 6) (by norm_num)
    (by push_cast; norm_num [qExpTenth, Finset.sum_range_succ, Nat.factorial])
    (by push_cast; norm_num [qExpTenth, Finset.sum_range_succ, Nat.factorial])

private lemma exp_one_third_qIn : qIn (Real.exp ((1 / 3 : ℚ) : ℝ)) qExpThird :=
  exp_qIn_of_taylor (by norm_num) (by norm_num) (n := 8) (by norm_num)
    (by push_cast; norm_num [qExpThird, Finset.sum_range_succ, Nat.factorial])
    (by push_cast; norm_num [qExpThird, Finset.sum_range_succ, Nat.factorial])

private lemma qIn_expDecomp (m n : ℕ) {x a b : ℝ} {ea eb : ℚ × ℚ}
    (hx : x = (m : ℝ) * a + (n : ℝ) * b) (hla : 0 ≤ ea.1) (hlb : 0 ≤ eb.1)
    (ha : qIn (Real.exp a) ea) (hb : qIn (Real.exp b) eb) :
    qIn (Real.exp x) (qExpDecomp m n ea eb) := by
  have hla' : (0 : ℝ) ≤ ea.1 := Rat.cast_nonneg.mpr hla
  have hlb' : (0 : ℝ) ≤ eb.1 := Rat.cast_nonneg.mpr hlb
  rw [hx, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  refine ⟨?_, ?_⟩ <;> simp only [qExpDecomp, Rat.cast_mul, Rat.cast_pow]
  · exact mul_le_mul (pow_le_pow_left₀ hla' ha.1 m) (pow_le_pow_left₀ hlb' hb.1 n)
      (pow_nonneg hlb' n) (pow_nonneg (hla'.trans ha.1) m)
  · exact mul_le_mul (pow_le_pow_left₀ (hla'.trans ha.1) ha.2 m)
      (pow_le_pow_left₀ (hlb'.trans hb.1) hb.2 n)
      (pow_nonneg (hlb'.trans hb.1) n) (pow_nonneg (hla'.trans (ha.1.trans ha.2)) m)

private lemma qIn_expRat (x : ℚ) (m n : ℕ) (b : ℚ) {eb : ℚ × ℚ}
    (hx : x = (m : ℚ) + (n : ℚ) * b) (hlb : 0 ≤ eb.1)
    (hb : qIn (Real.exp (b : ℝ)) eb) :
    qIn (Real.exp (x : ℝ)) (qExpDecomp m n qExp1 eb) :=
  qIn_expDecomp m n (a := 1) (by push_cast [hx]; ring) (by norm_num [qExp1]) hlb
    (by simpa using exp_one_qIn) hb

private lemma coth_half_eq_one_add {u : ℝ} (hu : 0 < u) :
    Real.coth (u / 2) = 1 + 2 / (Real.exp u - 1) := by
  have heu : Real.exp u - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)).ne'
  have hsu : Real.sinh (u / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hu)).ne'
  have hsq : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
    rw [← Real.exp_add]; congr 1; ring
  have hinv : Real.exp (-(u / 2)) * Real.exp (u / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Real.coth_def, div_eq_iff hsu]
  apply mul_right_cancel₀ (Real.exp_ne_zero (u / 2))
  rw [Real.cosh_eq, Real.sinh_eq]
  have h1 : (Real.exp (u / 2) + Real.exp (-(u / 2))) / 2 * Real.exp (u / 2) =
      (Real.exp u + 1) / 2 := by linear_combination (1 / 2 : ℝ) * (hsq + hinv)
  have h2 : (Real.exp (u / 2) - Real.exp (-(u / 2))) / 2 * Real.exp (u / 2) =
      (Real.exp u - 1) / 2 := by linear_combination (1 / 2 : ℝ) * (hsq - hinv)
  calc (Real.exp (u / 2) + Real.exp (-(u / 2))) / 2 * Real.exp (u / 2)
      = (Real.exp u + 1) / 2 := h1
    _ = (1 + 2 / (Real.exp u - 1)) * ((Real.exp u - 1) / 2) := by field_simp [heu]; ring
    _ = (1 + 2 / (Real.exp u - 1)) *
          ((Real.exp (u / 2) - Real.exp (-(u / 2))) / 2) * Real.exp (u / 2) := by
        rw [← h2]; ring

private lemma qIn_cothHalf {u : ℝ} {e : ℚ × ℚ} (he1 : 1 < e.1) (he : qIn (Real.exp u) e) :
    qIn (Real.coth (u / 2)) (qCothHalf e) := by
  have he1' : (1 : ℝ) < e.1 := by exact_mod_cast he1
  have hu_pos : 0 < u := Real.one_lt_exp_iff.mp (he1'.trans_le he.1)
  rw [coth_half_eq_one_add hu_pos]
  have hsub : Real.exp u - 1 ∈ Set.Icc ((e.1 : ℝ) - 1) ((e.2 : ℝ) - 1) := by
    simpa [qIn] using qIn_sub he qIn_one
  have hdiv : qIn (2 / (Real.exp u - 1)) (2 / (e.2 - 1), 2 / (e.1 - 1)) := by
    refine ⟨?_, ?_⟩ <;> simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat]
    · exact div_le_div_of_nonneg_left zero_le_two (sub_pos.mpr (he1'.trans_le he.1)) hsub.2
    · exact div_le_div_of_nonneg_left zero_le_two (sub_pos.mpr he1') hsub.1
  simpa only [qIn, qCothHalf, Rat.cast_add, Rat.cast_one] using qIn_add qIn_one hdiv

private lemma idealRatchetEnergyInputRate_eq_coth {ℓ κ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hne : κ ≠ ℓ) :
    idealRatchetEnergyInputRate ℓ κ =
      κ * (κ ^ 2 - ℓ ^ 2) /
        (2 * (κ ^ 2 - ℓ ^ 2) + ℓ ^ 2 * (κ * Real.coth (κ / 2) - ℓ * Real.coth (ℓ / 2))) := by
  have heκ : Real.exp κ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hκ)).ne'
  have heℓ : Real.exp ℓ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hℓ)).ne'
  have hden := idealRatchetDenom_ne_zero hℓ hκ hne
  rw [idealRatchetDenom_eq_coth hℓ hκ] at hden
  have hden2 : 2 * (κ ^ 2 - ℓ ^ 2) + ℓ ^ 2 * (κ * Real.coth (κ / 2) - ℓ * Real.coth (ℓ / 2)) ≠ 0 :=
    right_ne_zero_of_mul hden
  rw [idealRatchetEnergyInputRate_eq hℓ hκ hne, idealRatchetDenom_eq_coth hℓ hκ]
  field_simp [heκ, heℓ, hden2]

private def qIdealEnergy (ℓ κ : ℚ) (eℓ eκ : ℚ × ℚ) : ℚ × ℚ :=
  let cℓ := qCothHalf eℓ
  let cκ := qCothHalf eκ
  let num := κ * (κ ^ 2 - ℓ ^ 2)
  let den := (2 * (κ ^ 2 - ℓ ^ 2) + ℓ ^ 2 * (κ * cκ.1 - ℓ * cℓ.2),
              2 * (κ ^ 2 - ℓ ^ 2) + ℓ ^ 2 * (κ * cκ.2 - ℓ * cℓ.1))
  qDivNeg (num, num) den

private lemma qIdealEnergy_qIn (ℓ κ : ℚ) (eℓ eκ : ℚ × ℚ)
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hne : κ ≠ ℓ) (heℓ1 : 1 < eℓ.1) (heκ1 : 1 < eκ.1)
    (heℓ : qIn (Real.exp (ℓ : ℝ)) eℓ) (heκ : qIn (Real.exp (κ : ℝ)) eκ)
    (hden_neg : 2 * (κ ^ 2 - ℓ ^ 2) + ℓ ^ 2 * (κ * (qCothHalf eκ).2 - ℓ * (qCothHalf eℓ).1) < 0) :
    qIn (idealRatchetEnergyInputRate (ℓ : ℝ) (κ : ℝ)) (qIdealEnergy ℓ κ eℓ eκ) := by
  have hcℓ := qIn_cothHalf heℓ1 heℓ
  have hcκ := qIn_cothHalf heκ1 heκ
  have hkℓ := qIn_sub (qIn_scale hκ.le hcκ) (qIn_scale hℓ.le hcℓ)
  have hden := qIn_add (qIn_const (2 * (κ ^ 2 - ℓ ^ 2))) (qIn_scale (sq_nonneg ℓ) hkℓ)
  rw [idealRatchetEnergyInputRate_eq_coth (Rat.cast_pos.mpr hℓ) (Rat.cast_pos.mpr hκ)
    (by exact_mod_cast hne)]
  have hdiv := qIn_divNeg hden_neg (qIn_const (κ * (κ ^ 2 - ℓ ^ 2))) hden
  simpa only [qIn, qIdealEnergy, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_ofNat] using hdiv

private def qIdealEffDen (ℓ κ : ℚ) (eℓ eκ : ℚ × ℚ) : ℚ × ℚ :=
  let cℓ := qCothHalf eℓ
  let cκ := qCothHalf eκ
  let lin := (2 * (ℓ ^ 2 - κ ^ 2) + ℓ ^ 3 * cℓ.1 - ℓ ^ 2 * κ * cκ.2,
              2 * (ℓ ^ 2 - κ ^ 2) + ℓ ^ 3 * cℓ.2 - ℓ ^ 2 * κ * cκ.1)
  let d1 := (ℓ ^ 2 - κ ^ 2) * lin.1
  let d2 := (ℓ ^ 2 - κ ^ 2) * lin.2
  (min d1 d2, max d1 d2)

private def qIdealEff (ℓ κ : ℚ) (eℓ eκ : ℚ × ℚ) : ℚ × ℚ :=
  let cℓ := qCothHalf eℓ
  let cκ := qCothHalf eκ
  let nsq := qSq (ℓ * cℓ.1 - κ * cκ.2, ℓ * cℓ.2 - κ * cκ.1)
  qDivPos (κ * ℓ ^ 2 * nsq.1, κ * ℓ ^ 2 * nsq.2) (qIdealEffDen ℓ κ eℓ eκ)

private lemma qIdealEff_qIn (ℓ κ : ℚ) (eℓ eκ : ℚ × ℚ)
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hne : κ ≠ ℓ) (heℓ1 : 1 < eℓ.1) (heκ1 : 1 < eκ.1)
    (heℓ : qIn (Real.exp (ℓ : ℝ)) eℓ) (heκ : qIn (Real.exp (κ : ℝ)) eκ)
    (hden_pos : 0 < (qIdealEffDen ℓ κ eℓ eκ).1) :
    qIn (idealRatchetEfficiency (ℓ : ℝ) (κ : ℝ)) (qIdealEff ℓ κ eℓ eκ) := by
  have hcℓ := qIn_cothHalf heℓ1 heℓ
  have hcκ := qIn_cothHalf heκ1 heκ
  have hn := qIn_sub (qIn_scale hℓ.le hcℓ) (qIn_scale hκ.le hcκ)
  have hnum := qIn_scale (by positivity : 0 ≤ κ * ℓ ^ 2) (qIn_sq hn)
  have hlin : qIn (2 * ((ℓ : ℝ) ^ 2 - κ ^ 2) + ℓ ^ 3 * Real.coth (ℓ / 2) -
      ℓ ^ 2 * κ * Real.coth (κ / 2))
      (2 * (ℓ ^ 2 - κ ^ 2) + ℓ ^ 3 * (qCothHalf eℓ).1 - ℓ ^ 2 * κ * (qCothHalf eκ).2,
       2 * (ℓ ^ 2 - κ ^ 2) + ℓ ^ 3 * (qCothHalf eℓ).2 - ℓ ^ 2 * κ * (qCothHalf eκ).1) := by
    have h1 := qIn_add (qIn_const (2 * (ℓ ^ 2 - κ ^ 2)))
      (qIn_scale (by positivity : 0 ≤ ℓ ^ 3) hcℓ)
    have h2 := qIn_sub h1 (qIn_scale (by positivity : 0 ≤ ℓ ^ 2 * κ) hcκ)
    simpa only [qIn, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_ofNat, add_sub_assoc, mul_assoc] using h2
  have hden : qIn (((ℓ : ℝ) ^ 2 - κ ^ 2) * (2 * (ℓ ^ 2 - κ ^ 2) +
      ℓ ^ 3 * Real.coth (ℓ / 2) - ℓ ^ 2 * κ * Real.coth (κ / 2)))
      (qIdealEffDen ℓ κ eℓ eκ) := by
    simpa only [qIn, qIdealEffDen, Rat.cast_min, Rat.cast_max, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_add, Rat.cast_pow, Rat.cast_ofNat] using
      mul_mem_min_max_right (z := (ℓ : ℝ) ^ 2 - κ ^ 2) hlin
  rw [idealRatchetEfficiency_of_ne (by exact_mod_cast hne)]
  have hdiv := qIn_divPos hden_pos hnum hden
  simpa only [qIn, qIdealEff, Rat.cast_mul, Rat.cast_pow, mul_assoc] using hdiv

private lemma resetParticular1_zero_eq {ℓ κ δ : ℝ} (h1m : κ - δ * ℓ ≠ 0) :
    resetParticular1 1 ℓ κ δ 0 =
      ((1 / 2) * (δ * ℓ) * (Real.exp ℓ - 1)⁻¹) *
        (Real.exp ℓ / (κ - δ * ℓ) - 1 / (κ + δ * ℓ)) := by
  rw [resetParticular1_eq_gen (by rwa [lambda1Minus_def]), resetParticular1Gen_def,
    lambda1Minus_def, lambda1Plus_def, sub_zero, Real.exp_zero, div_eq_mul_inv]
  ring

private lemma resetParticular1_apex_eq {ℓ κ δ : ℝ} (h1m : κ - δ * ℓ ≠ 0) :
    resetParticular1 1 ℓ κ δ (δ * ℓ) =
      ((1 / 2) * (δ * ℓ) * (Real.exp ℓ - 1)⁻¹) *
        (Real.exp ((1 - δ) * ℓ) / (κ - δ * ℓ) - Real.exp (δ * ℓ) / (κ + δ * ℓ)) := by
  rw [resetParticular1_eq_gen (by rwa [lambda1Minus_def]), resetParticular1Gen_def,
    lambda1Minus_def, lambda1Plus_def, show ℓ - δ * ℓ = (1 - δ) * ℓ by ring, div_eq_mul_inv]
  ring

private lemma resetParticular2_length_eq {ℓ κ δ : ℝ} (h2m : κ - (1 - δ) * ℓ ≠ 0) :
    resetParticular2 1 ℓ κ δ ℓ =
      ((1 / 2) * ((1 - δ) * ℓ) * (Real.exp ℓ - 1)⁻¹) *
        (Real.exp ℓ / (κ - (1 - δ) * ℓ) - 1 / (κ + (1 - δ) * ℓ)) := by
  rw [resetParticular2_eq_gen (by rwa [lambda2Minus_def]), resetParticular2Gen_def,
    lambda2Minus_def, lambda2Plus_def, sub_self, Real.exp_zero, div_eq_mul_inv]
  ring

private lemma resetParticular2_apex_eq {ℓ κ δ : ℝ} (h2m : κ - (1 - δ) * ℓ ≠ 0) :
    resetParticular2 1 ℓ κ δ (δ * ℓ) =
      ((1 / 2) * ((1 - δ) * ℓ) * (Real.exp ℓ - 1)⁻¹) *
        (Real.exp (δ * ℓ) / (κ - (1 - δ) * ℓ) - Real.exp ((1 - δ) * ℓ) / (κ + (1 - δ) * ℓ)) := by
  rw [resetParticular2_eq_gen (by rwa [lambda2Minus_def]), resetParticular2Gen_def,
    lambda2Minus_def, lambda2Plus_def, show ℓ - δ * ℓ = (1 - δ) * ℓ by ring, div_eq_mul_inv]
  ring

private lemma resetDeltaB_one_eq_exp {ℓ κ δ : ℝ} :
    resetDeltaB 1 ℓ κ δ =
      ((Real.exp κ)⁻¹ * (resetParticular1 1 ℓ κ δ 0 - resetParticular2 1 ℓ κ δ ℓ) -
        (resetParticular1 1 ℓ κ δ (δ * ℓ) - resetParticular2 1 ℓ κ δ (δ * ℓ))) /
        (1 - (Real.exp κ)⁻¹) := by
  rw [resetDeltaB_def, Real.exp_neg]

private lemma resetParticular1Integral_one_eq {ℓ κ δ : ℝ} (h1m : κ - δ * ℓ ≠ 0) :
    resetParticular1Integral 1 ℓ κ δ =
      ((1 / 2) * (δ * ℓ) * (Real.exp ℓ - 1)⁻¹) *
        ((Real.exp ℓ - Real.exp ((1 - δ) * ℓ)) / (κ - δ * ℓ) -
          (Real.exp (δ * ℓ) - 1) / (κ + δ * ℓ)) := by
  have hm : lambda1Minus ℓ κ δ ≠ 0 := by rwa [lambda1Minus_def]
  rw [resetParticular1Integral_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h)),
    lambda1Minus_def, lambda1Plus_def, div_eq_mul_inv]
  ring

private lemma resetParticular2Integral_one_eq {ℓ κ δ : ℝ} (h2m : κ - (1 - δ) * ℓ ≠ 0) :
    resetParticular2Integral 1 ℓ κ δ =
      ((1 / 2) * ((1 - δ) * ℓ) * (Real.exp ℓ - 1)⁻¹) *
        ((Real.exp ℓ - Real.exp (δ * ℓ)) / (κ - (1 - δ) * ℓ) -
          (Real.exp ((1 - δ) * ℓ) - 1) / (κ + (1 - δ) * ℓ)) := by
  have hm : lambda2Minus ℓ κ δ ≠ 0 := by rwa [lambda2Minus_def]
  rw [resetParticular2Integral_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h)),
    lambda2Minus_def, lambda2Plus_def, div_eq_mul_inv]
  ring

private lemma resetProb_one_eq_exp {ℓ κ δ : ℝ}
    (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0) (hδ0 : δ ≠ 0) (h1δ : 1 - δ ≠ 0) :
    resetProb 1 ℓ κ δ =
      resetParticular1Integral 1 ℓ κ δ + resetParticular2Integral 1 ℓ κ δ -
        (δ * resetParticular1 1 ℓ κ δ 0 + (1 - δ) * resetParticular2 1 ℓ κ δ ℓ) *
          ((ℓ / κ) * (1 - (Real.exp κ)⁻¹)) +
        (1 - 2 * δ) * ℓ * ((1 - (Real.exp κ)⁻¹) / κ - 1) * resetDeltaB 1 ℓ κ δ := by
  have hexp : Real.exp (-κ / (1 - δ)) *
      (Real.exp (κ / (1 - δ)) - Real.exp (δ * κ / (1 - δ))) = 1 - Real.exp (-κ) := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
    rw [show -κ / (1 - δ) + κ / (1 - δ) = 0 by ring,
      show -κ / (1 - δ) + δ * κ / (1 - δ) = -κ by field_simp [h1δ]; ring, Real.exp_zero]
  rw [resetProb_def, resetProb1_eq hℓ hκ hδ0, resetProb2_eq hℓ hκ h1δ,
    resetConstA1_def, resetConstB1_def, resetConstA2_def, resetConstB2_def]
  have hre : Real.exp (-κ / (1 - δ)) * (-resetParticular2 1 ℓ κ δ ℓ -
      (-(1 - δ) * resetDeltaB 1 ℓ κ δ)) * ((1 - δ) * ℓ / κ) *
      (Real.exp (κ / (1 - δ)) - Real.exp (δ * κ / (1 - δ))) =
      (-resetParticular2 1 ℓ κ δ ℓ + (1 - δ) * resetDeltaB 1 ℓ κ δ) *
        ((1 - δ) * ℓ / κ) * (1 - Real.exp (-κ)) := by
    calc _ = (-resetParticular2 1 ℓ κ δ ℓ - (-(1 - δ) * resetDeltaB 1 ℓ κ δ)) *
          ((1 - δ) * ℓ / κ) *
          (Real.exp (-κ / (1 - δ)) * (Real.exp (κ / (1 - δ)) - Real.exp (δ * κ / (1 - δ)))) := by
          ring
      _ = _ := by rw [hexp]; ring
  rw [hre, Real.exp_neg]
  field_simp [hκ]
  ring

private def qResetDB (ℓ κ δ : ℚ) (eℓ edℓ e1dℓ eκ : ℚ × ℚ) : ℚ × ℚ :=
  let iel : ℚ × ℚ := ((eℓ.2 - 1)⁻¹, (eℓ.1 - 1)⁻¹)
  let iek : ℚ × ℚ := (eκ.2⁻¹, eκ.1⁻¹)
  let oek : ℚ × ℚ := (1 - iek.2, 1 - iek.1)
  let f1 : ℚ × ℚ := ((1 / 2) * (δ * ℓ) * iel.1, (1 / 2) * (δ * ℓ) * iel.2)
  let f2 : ℚ × ℚ := ((1 / 2) * ((1 - δ) * ℓ) * iel.1, (1 / 2) * ((1 - δ) * ℓ) * iel.2)
  let r10 := qComb f1 eℓ (1, 1) (κ - δ * ℓ) (κ + δ * ℓ)
  let r1a := qComb f1 e1dℓ edℓ (κ - δ * ℓ) (κ + δ * ℓ)
  let r2l := qComb f2 eℓ (1, 1) (κ - (1 - δ) * ℓ) (κ + (1 - δ) * ℓ)
  let r2a := qComb f2 edℓ e1dℓ (κ - (1 - δ) * ℓ) (κ + (1 - δ) * ℓ)
  let num1 := qMul iek (r10.1 - r2l.2, r10.2 - r2l.1)
  qDivPos (num1.1 - (r1a.2 - r2a.1), num1.2 - (r1a.1 - r2a.2)) oek

private def qResetProb (ℓ κ δ : ℚ) (eℓ edℓ e1dℓ eκ dB : ℚ × ℚ) : ℚ × ℚ :=
  let iel : ℚ × ℚ := ((eℓ.2 - 1)⁻¹, (eℓ.1 - 1)⁻¹)
  let iek : ℚ × ℚ := (eκ.2⁻¹, eκ.1⁻¹)
  let oek : ℚ × ℚ := (1 - iek.2, 1 - iek.1)
  let f1 : ℚ × ℚ := ((1 / 2) * (δ * ℓ) * iel.1, (1 / 2) * (δ * ℓ) * iel.2)
  let f2 : ℚ × ℚ := ((1 / 2) * ((1 - δ) * ℓ) * iel.1, (1 / 2) * ((1 - δ) * ℓ) * iel.2)
  let r10 := qComb f1 eℓ (1, 1) (κ - δ * ℓ) (κ + δ * ℓ)
  let r2l := qComb f2 eℓ (1, 1) (κ - (1 - δ) * ℓ) (κ + (1 - δ) * ℓ)
  let i1 := qComb f1 (eℓ.1 - e1dℓ.2, eℓ.2 - e1dℓ.1) (edℓ.1 - 1, edℓ.2 - 1) (κ - δ * ℓ) (κ + δ * ℓ)
  let i2 := qComb f2 (eℓ.1 - edℓ.2, eℓ.2 - edℓ.1) (e1dℓ.1 - 1, e1dℓ.2 - 1)
    (κ - (1 - δ) * ℓ) (κ + (1 - δ) * ℓ)
  let hw : ℚ × ℚ := (δ * r10.1 + (1 - δ) * r2l.1, δ * r10.2 + (1 - δ) * r2l.2)
  let hlk : ℚ × ℚ := ((ℓ / κ) * oek.1, (ℓ / κ) * oek.2)
  let trp := qMul hw hlk
  let hcf : ℚ × ℚ := (oek.1 / κ - 1, oek.2 / κ - 1)
  let tdB := qMul (qMul ((1 - 2 * δ) * ℓ, (1 - 2 * δ) * ℓ) hcf) dB
  ((i1.1 + i2.1 - trp.2) + tdB.1, (i1.2 + i2.2 - trp.1) + tdB.2)

private def qResetPD (ℓ κ δ : ℚ) (eℓ edℓ e1dℓ eκ : ℚ × ℚ) : ℚ × ℚ :=
  let pR := qResetProb ℓ κ δ eℓ edℓ e1dℓ eκ (qResetDB ℓ κ δ eℓ edℓ e1dℓ eκ)
  qDivPos (1, 1) (1 + pR.1, 1 + pR.2)

private def qExpSinhRatio (ℓ δ : ℚ) (eℓ edℓ e1dℓ : ℚ × ℚ) : ℚ × ℚ :=
  let num := qMul (edℓ.1 - 1, edℓ.2 - 1) (e1dℓ.1 - 1, e1dℓ.2 - 1)
  let c := 2 * δ * (1 - δ) * ℓ
  qDivPos num (c * (eℓ.1 - 1), c * (eℓ.2 - 1))

private def qDimlessEnergy (ℓ κ δ : ℚ) (eℓ edℓ e1dℓ eκ : ℚ × ℚ) : ℚ × ℚ :=
  let pD := qResetPD ℓ κ δ eℓ edℓ e1dℓ eκ
  qMul (κ * pD.1, κ * pD.2) (qExpSinhRatio ℓ δ eℓ edℓ e1dℓ)

private lemma qReset_qIn {ℓ κ δ : ℚ} {eℓ edℓ e1dℓ eκ : ℚ × ℚ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h1m : κ - δ * ℓ ≠ 0) (h2m : κ - (1 - δ) * ℓ ≠ 0)
    (heℓ1 : 1 < eℓ.1) (heκ1 : 1 < eκ.1)
    (heℓ : qIn (Real.exp (ℓ : ℝ)) eℓ)
    (hedℓ : qIn (Real.exp ((δ * ℓ : ℚ) : ℝ)) edℓ)
    (he1dℓ : qIn (Real.exp (((1 - δ) * ℓ : ℚ) : ℝ)) e1dℓ)
    (heκ : qIn (Real.exp (κ : ℝ)) eκ)
    (hpR_pos : 0 < 1 + (qResetProb ℓ κ δ eℓ edℓ e1dℓ eκ (qResetDB ℓ κ δ eℓ edℓ e1dℓ eκ)).1) :
    qIn (resetDeltaB 1 (ℓ : ℝ) (κ : ℝ) (δ : ℝ)) (qResetDB ℓ κ δ eℓ edℓ e1dℓ eκ) ∧
      qIn (normDiffProb (ℓ : ℝ) (κ : ℝ) (δ : ℝ)) (qResetPD ℓ κ δ eℓ edℓ e1dℓ eκ) := by
  push_cast at hedℓ he1dℓ
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hiel := qIn_invPos (sub_pos.mpr heℓ1) (qIn_sub heℓ qIn_one)
  have hiek := qIn_invPos (zero_lt_one.trans heκ1) heκ
  have hoek := qIn_sub qIn_one hiek
  have hoek_pos : 0 < 1 - eκ.1⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ heκ1)
  have hf1 := qIn_scale (by positivity : 0 ≤ (1 / 2) * (δ * ℓ)) hiel
  have hf2 := qIn_scale (by positivity : 0 ≤ (1 / 2) * ((1 - δ) * ℓ)) hiel
  have hr10 := qIn_comb (κ - δ * ℓ) (κ + δ * ℓ) (by positivity) hf1 heℓ qIn_one
  have hr1a := qIn_comb (κ - δ * ℓ) (κ + δ * ℓ) (by positivity) hf1 he1dℓ hedℓ
  have hr2l := qIn_comb (κ - (1 - δ) * ℓ) (κ + (1 - δ) * ℓ) (by positivity) hf2 heℓ qIn_one
  have hr2a := qIn_comb (κ - (1 - δ) * ℓ) (κ + (1 - δ) * ℓ) (by positivity) hf2 hedℓ he1dℓ
  have hi1 := qIn_comb (κ - δ * ℓ) (κ + δ * ℓ) (by positivity) hf1
    (qIn_sub heℓ he1dℓ) (qIn_sub hedℓ qIn_one)
  have hi2 := qIn_comb (κ - (1 - δ) * ℓ) (κ + (1 - δ) * ℓ) (by positivity) hf2
    (qIn_sub heℓ hedℓ) (qIn_sub he1dℓ qIn_one)
  have h1mr : (κ : ℝ) - (δ : ℝ) * (ℓ : ℝ) ≠ 0 := by exact_mod_cast h1m
  have h2mr : (κ : ℝ) - (1 - (δ : ℝ)) * (ℓ : ℝ) ≠ 0 := by exact_mod_cast h2m
  push_cast at hr10 hr1a hr2l hr2a hi1 hi2
  rw [← resetParticular1_zero_eq h1mr] at hr10
  rw [← resetParticular1_apex_eq h1mr] at hr1a
  rw [← resetParticular2_length_eq h2mr] at hr2l
  rw [← resetParticular2_apex_eq h2mr] at hr2a
  rw [← resetParticular1Integral_one_eq h1mr] at hi1
  rw [← resetParticular2Integral_one_eq h2mr] at hi2
  have hdB : qIn (resetDeltaB 1 (ℓ : ℝ) (κ : ℝ) (δ : ℝ)) (qResetDB ℓ κ δ eℓ edℓ e1dℓ eκ) := by
    rw [resetDeltaB_one_eq_exp]
    exact qIn_divPos hoek_pos (qIn_sub (qIn_mul hiek (qIn_sub hr10 hr2l)) (qIn_sub hr1a hr2a)) hoek
  have hw := qIn_add (qIn_scale hδ0.le hr10) (qIn_scale h1δ.le hr2l)
  have htrp := qIn_mul hw (qIn_scale (div_pos hℓ hκ).le hoek)
  have hcf := qIn_sub (qIn_div_const_pos hκ hoek) qIn_one
  have htdB := qIn_mul (qIn_mul (qIn_const ((1 - 2 * δ) * ℓ)) hcf) hdB
  have hpR := qIn_add (qIn_sub (qIn_add hi1 hi2) htrp) htdB
  push_cast at hpR
  rw [← resetProb_one_eq_exp (by exact_mod_cast hℓ.ne') (by exact_mod_cast hκ.ne')
    (by exact_mod_cast hδ0.ne') (by exact_mod_cast h1δ.ne')] at hpR
  have hpD := qIn_divPos hpR_pos qIn_one (qIn_add qIn_one hpR)
  rw [← normDiffProb_def] at hpD
  exact ⟨hdB, hpD⟩

private lemma qExpSinhRatio_qIn {ℓ δ : ℚ} {eℓ edℓ e1dℓ : ℚ × ℚ}
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (heℓ1 : 1 < eℓ.1)
    (heℓ : qIn (Real.exp (ℓ : ℝ)) eℓ)
    (hedℓ : qIn (Real.exp ((δ * ℓ : ℚ) : ℝ)) edℓ)
    (he1dℓ : qIn (Real.exp (((1 - δ) * ℓ : ℚ) : ℝ)) e1dℓ) :
    qIn ((Real.exp ((δ : ℝ) * ℓ) - 1) * (Real.exp ((1 - (δ : ℝ)) * ℓ) - 1) /
        (2 * (δ : ℝ) * (1 - δ) * ℓ * (Real.exp (ℓ : ℝ) - 1)))
      (qExpSinhRatio ℓ δ eℓ edℓ e1dℓ) := by
  push_cast at hedℓ he1dℓ
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hnum := qIn_mul (qIn_sub hedℓ qIn_one) (qIn_sub he1dℓ qIn_one)
  have hden := qIn_scale (by positivity : 0 ≤ 2 * δ * (1 - δ) * ℓ) (qIn_sub heℓ qIn_one)
  have hden_pos : 0 < 2 * δ * (1 - δ) * ℓ * (eℓ.1 - 1) :=
    mul_pos (by positivity) (sub_pos.mpr heℓ1)
  have hdiv := qIn_divPos hden_pos hnum hden
  simpa only [qIn, qExpSinhRatio, Rat.cast_mul, Rat.cast_sub, Rat.cast_one,
    Rat.cast_ofNat, mul_assoc] using hdiv

private lemma qDimlessEnergy_qIn {ℓ κ δ : ℚ} {eℓ edℓ e1dℓ eκ : ℚ × ℚ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h1m : κ - δ * ℓ ≠ 0) (h2m : κ - (1 - δ) * ℓ ≠ 0)
    (heℓ1 : 1 < eℓ.1) (heκ1 : 1 < eκ.1)
    (heℓ : qIn (Real.exp (ℓ : ℝ)) eℓ)
    (hedℓ : qIn (Real.exp ((δ * ℓ : ℚ) : ℝ)) edℓ)
    (he1dℓ : qIn (Real.exp (((1 - δ) * ℓ : ℚ) : ℝ)) e1dℓ)
    (heκ : qIn (Real.exp (κ : ℝ)) eκ)
    (hpR_pos : 0 < 1 + (qResetProb ℓ κ δ eℓ edℓ e1dℓ eκ (qResetDB ℓ κ δ eℓ edℓ e1dℓ eκ)).1) :
    qIn (dimlessEnergyInputRate (ℓ : ℝ) (κ : ℝ) (δ : ℝ))
      (qDimlessEnergy ℓ κ δ eℓ edℓ e1dℓ eκ) := by
  have ⟨_, hpD⟩ := qReset_qIn hℓ hκ hδ0 hδ1 h1m h2m heℓ1 heκ1 heℓ hedℓ he1dℓ heκ hpR_pos
  have hsr := qExpSinhRatio_qIn hℓ hδ0 hδ1 heℓ1 heℓ hedℓ he1dℓ
  rw [dimlessEnergyInputRate_eq_exp (Rat.cast_pos.mpr hℓ)
    (Rat.cast_pos.mpr hδ0) (by exact_mod_cast hδ1)]
  exact qIn_mul (qIn_scale hκ.le hpD) hsr

private lemma exp_4_qIn : qIn (Real.exp ((4 : ℚ) : ℝ)) (qExpDecomp 4 0 qExp1 qExp1) :=
  qIn_expRat 4 4 0 1 (by norm_num) (by norm_num [qExp1]) exp_one_qIn

private lemma exp_2_qIn : qIn (Real.exp ((2 : ℚ) : ℝ)) (qExpDecomp 2 0 qExp1 qExp1) :=
  qIn_expRat 2 2 0 1 (by norm_num) (by norm_num [qExp1]) exp_one_qIn

/-- Non-monotonicity of the dimensionless energy input rate $\dot{\tilde{E}}_i$ in $\delta$
(`main.tex:490`): at $\ell = 4, \kappa = 2$, $\dot{\tilde{E}}_i$ rises from its $\delta \to 0^+$
limit ($\approx 0.49616$) to $\dot{\tilde{E}}_i(4, 2, 1/8) \approx 0.49778$ and then falls to
$\dot{\tilde{E}}_i(4, 2, 1/3) \approx 0.49265$ already within $(0, 1/2)$. -/
theorem dimlessEnergyInputRate_nonmonotone_delta :
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) (1 / 8),
      dimlessEnergyInputRate 4 2 δ₀ < dimlessEnergyInputRate 4 2 (1 / 8) ∧
      dimlessEnergyInputRate 4 2 (1 / 3) < dimlessEnergyInputRate 4 2 (1 / 8) := by
  let e4 := qExpDecomp 4 0 qExp1 qExp1
  let e2 := qExpDecomp 2 0 qExp1 qExp1
  let e18a := qExpDecomp 0 1 qExp1 qExpHalf
  let e18b := qExpDecomp 3 1 qExp1 qExpHalf
  let e13a := qExpDecomp 1 1 qExp1 qExpThird
  let e13b := qExpDecomp 2 2 qExp1 qExpThird
  have he18_1 := qIn_expRat (1 / 8 * 4) 0 1 (1 / 2) (by norm_num)
    (by norm_num [qExpHalf]) exp_half_qIn
  have he18_2 := qIn_expRat ((1 - 1 / 8) * 4) 3 1 (1 / 2) (by norm_num)
    (by norm_num [qExpHalf]) exp_half_qIn
  have he13_1 := qIn_expRat (1 / 3 * 4) 1 1 (1 / 3) (by norm_num)
    (by norm_num [qExpThird]) exp_one_third_qIn
  have he13_2 := qIn_expRat ((1 - 1 / 3) * 4) 2 2 (1 / 3) (by norm_num)
    (by norm_num [qExpThird]) exp_one_third_qIn
  have hid := qIdealEnergy_qIn 4 2 e4 e2 (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [e4, qExpDecomp, qExp1]; norm_num)
    (by dsimp only [e2, qExpDecomp, qExp1]; norm_num)
    exp_4_qIn exp_2_qIn (by dsimp only [e4, e2, qCothHalf, qExpDecomp, qExp1]; norm_num)
  have h18 := qDimlessEnergy_qIn (ℓ := 4) (κ := 2) (δ := 1 / 8) (eℓ := e4) (edℓ := e18a)
    (e1dℓ := e18b) (eκ := e2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by dsimp only [e4, qExpDecomp, qExp1]; norm_num)
    (by dsimp only [e2, qExpDecomp, qExp1]; norm_num) exp_4_qIn he18_1 he18_2 exp_2_qIn
    (by dsimp only [e4, e2, e18a, e18b, qResetProb, qResetDB, qComb, qMul, qDivPos,
      qExpDecomp, qExp1, qExpHalf]; norm_num)
  have h13 := qDimlessEnergy_qIn (ℓ := 4) (κ := 2) (δ := 1 / 3) (eℓ := e4) (edℓ := e13a)
    (e1dℓ := e13b) (eκ := e2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by dsimp only [e4, qExpDecomp, qExp1]; norm_num)
    (by dsimp only [e2, qExpDecomp, qExp1]; norm_num) exp_4_qIn he13_1 he13_2 exp_2_qIn
    (by dsimp only [e4, e2, e13a, e13b, qResetProb, qResetDB, qComb, qMul, qDivPos,
      qExpDecomp, qExp1, qExpThird]; norm_num)
  push_cast at hid h18 h13
  have hid_lt : idealRatchetEnergyInputRate 4 2 < dimlessEnergyInputRate 4 2 (1 / 8) :=
    qIn_lt hid h18
      (by dsimp only [e4, e2, e18a, e18b, qIdealEnergy, qCothHalf, qDivNeg, qDimlessEnergy,
        qResetPD, qResetProb, qResetDB, qExpSinhRatio, qComb, qMul, qDivPos, qExpDecomp,
        qExp1, qExpHalf]; norm_num)
  have h13_lt : dimlessEnergyInputRate 4 2 (1 / 3) < dimlessEnergyInputRate 4 2 (1 / 8) :=
    qIn_lt h13 h18
      (by dsimp only [e4, e2, e18a, e18b, e13a, e13b, qDimlessEnergy, qResetPD, qResetProb,
        qResetDB, qExpSinhRatio, qComb, qMul, qDivPos, qExpDecomp, qExp1, qExpHalf,
        qExpThird]; norm_num)
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      dimlessEnergyInputRate 4 2 δ < dimlessEnergyInputRate 4 2 (1 / 8) :=
    (tendsto_dimlessEnergyInputRate_delta_zero (by norm_num) (by norm_num)).eventually
      (Iio_mem_nhds hid_lt)
  obtain ⟨δ₀, hlt, hmem⟩ := (hev.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8))).exists
  exact ⟨δ₀, hmem, hlt, h13_lt⟩

/-- Refutation of Figure 10 caption claim (a) (`main.tex:525`): at $\ell = 4$, the claimed
maximizer $(\delta = 0, \kappa = 5.9)$ gives $\eta_{\mathrm{ideal}}(4, 59/10) \approx 0.24123$,
which is strictly less than $\eta_{\mathrm{ideal}}(4, 7) \approx 0.24889$ (and strictly less
than $\eta(4, 7, \delta)$ for all sufficiently small $\delta > 0$). -/
theorem fig10_caption_a_not_max :
    idealRatchetEfficiency 4 (59 / 10) < idealRatchetEfficiency 4 7 ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), idealRatchetEfficiency 4 (59 / 10) < efficiency 4 7 δ := by
  let e4 := qExpDecomp 4 0 qExp1 qExp1
  let e59 := qExpDecomp 5 9 qExp1 qExpTenth
  let e7 := qExpDecomp 7 0 qExp1 qExp1
  have he59 := qIn_expRat (59 / 10) 5 9 (1 / 10) (by norm_num)
    (by norm_num [qExpTenth]) exp_one_tenth_qIn
  have he7 := qIn_expRat 7 7 0 1 (by norm_num) (by norm_num [qExp1]) exp_one_qIn
  have h1 := qIdealEff_qIn 4 (59 / 10) e4 e59 (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [e4, qExpDecomp, qExp1]; norm_num)
    (by dsimp only [e59, qExpDecomp, qExp1, qExpTenth]; norm_num) exp_4_qIn he59
    (by dsimp only [e4, e59, qIdealEffDen, qCothHalf, qExpDecomp, qExp1, qExpTenth]; norm_num)
  have h2 := qIdealEff_qIn 4 7 e4 e7 (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [e4, qExpDecomp, qExp1]; norm_num)
    (by dsimp only [e7, qExpDecomp, qExp1]; norm_num)
    exp_4_qIn he7 (by dsimp only [e4, e7, qIdealEffDen, qCothHalf, qExpDecomp, qExp1]; norm_num)
  push_cast at h1 h2
  have hlt : idealRatchetEfficiency 4 (59 / 10) < idealRatchetEfficiency 4 7 :=
    qIn_lt h1 h2
      (by dsimp only [e4, e59, e7, qIdealEff, qIdealEffDen, qCothHalf, qSq, qDivPos,
        qExpDecomp, qExp1, qExpTenth]; norm_num)
  exact ⟨hlt, (tendsto_efficiency_delta_zero (by norm_num) (by norm_num)).eventually
    (Ioi_mem_nhds hlt)⟩

/-- Refutation of Figure 10 caption claim (b) (`main.tex:525`): at $\kappa = 4$, the claimed
maximizer $(\delta = 0, \ell = 5.7)$ gives $\eta_{\mathrm{ideal}}(57/10, 4) \approx 0.23520$,
which is strictly less than $\eta_{\mathrm{ideal}}(6, 4) \approx 0.23642$ (and strictly less
than $\eta(6, 4, \delta)$ for all sufficiently small $\delta > 0$). -/
theorem fig10_caption_b_not_max :
    idealRatchetEfficiency (57 / 10) 4 < idealRatchetEfficiency 6 4 ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), idealRatchetEfficiency (57 / 10) 4 < efficiency 6 4 δ := by
  let e4 := qExpDecomp 4 0 qExp1 qExp1
  let e57 := qExpDecomp 5 7 qExp1 qExpTenth
  let e6 := qExpDecomp 6 0 qExp1 qExp1
  have he57 := qIn_expRat (57 / 10) 5 7 (1 / 10) (by norm_num)
    (by norm_num [qExpTenth]) exp_one_tenth_qIn
  have he6 := qIn_expRat 6 6 0 1 (by norm_num) (by norm_num [qExp1]) exp_one_qIn
  have h1 := qIdealEff_qIn (57 / 10) 4 e57 e4 (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [e57, qExpDecomp, qExp1, qExpTenth]; norm_num)
    (by dsimp only [e4, qExpDecomp, qExp1]; norm_num) he57 exp_4_qIn
    (by dsimp only [e4, e57, qIdealEffDen, qCothHalf, qExpDecomp, qExp1, qExpTenth]; norm_num)
  have h2 := qIdealEff_qIn 6 4 e6 e4 (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [e6, qExpDecomp, qExp1]; norm_num)
    (by dsimp only [e4, qExpDecomp, qExp1]; norm_num)
    he6 exp_4_qIn (by dsimp only [e4, e6, qIdealEffDen, qCothHalf, qExpDecomp, qExp1]; norm_num)
  push_cast at h1 h2
  have hlt : idealRatchetEfficiency (57 / 10) 4 < idealRatchetEfficiency 6 4 :=
    qIn_lt h1 h2
      (by dsimp only [e4, e57, e6, qIdealEff, qIdealEffDen, qCothHalf, qSq, qDivPos,
        qExpDecomp, qExp1, qExpTenth]; norm_num)
  exact ⟨hlt, (tendsto_efficiency_delta_zero (by norm_num) (by norm_num)).eventually
    (Ioi_mem_nhds hlt)⟩

end

end Papers.arxiv_2405_10698
