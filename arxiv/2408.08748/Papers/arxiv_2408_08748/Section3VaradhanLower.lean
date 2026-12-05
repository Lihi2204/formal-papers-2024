module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section3DiscreteActions

/-!
# Section 3 (Part III-B3b): One-Step Laplace Lower Bound

This module establishes the one-step Laplace lower propagation estimate `laplace_step_lower`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory

private lemma constCombinedAction_lip_Icc {β Δt R R'' : ℝ} (hΔt : 0 < Δt) :
    ∀ x ∈ Icc 0 R, ∀ y₁ ∈ Icc 0 R'', ∀ y₂ ∈ Icc 0 R'',
      |constCombinedAction β x y₁ Δt - constCombinedAction β x y₂ Δt| ≤
        (posPart β + (R + R'') / Δt) * |y₁ - y₂| := by
  intro x ⟨hx0, hxR⟩ y₁ ⟨hy₁0, hy₁R⟩ y₂ ⟨hy₂0, hy₂R⟩
  have hA_lip : |interiorAction x y₁ Δt - interiorAction x y₂ Δt| ≤
      ((R + R'') / Δt) * |y₁ - y₂| := by
    simp_rw [interiorAction_def]
    rw [show (x - y₁) ^ 2 / (2 * Δt) - (x - y₂) ^ 2 / (2 * Δt) =
      ((y₁ + y₂ - 2 * x) / (2 * Δt)) * (y₁ - y₂) by ring, abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < 2 * Δt)]
    have hq : |y₁ + y₂ - 2 * x| / (2 * Δt) ≤ (R + R'') / Δt := by
      rw [div_le_iff₀ (by positivity)]
      have hnum : |y₁ + y₂ - 2 * x| ≤ 2 * (R + R'') := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [show (R + R'') / Δt * (2 * Δt) = 2 * (R + R'') by field_simp [hΔt.ne']]
    exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  have hB_lip : |constBoundaryMinAction β x y₁ Δt - constBoundaryMinAction β x y₂ Δt| ≤
      (posPart β + (R + R'') / Δt) * |y₁ - y₂| := by
    rw [constBoundaryMinAction_eq_posPart hx0 hy₁0 hΔt,
      constBoundaryMinAction_eq_posPart hx0 hy₂0 hΔt]
    set b := posPart β; set p₁ := posPart (x + y₁ - b * Δt); set p₂ := posPart (x + y₂ - b * Δt)
    have hp_le : ∀ z, z ≤ R'' → posPart (x + z - b * Δt) ≤ R + R'' := fun z hz ↦ by
      by_cases h : 0 ≤ x + z - b * Δt
      · rw [posPart_of_nonneg h]; linarith [mul_nonneg (posPart_nonneg β) hΔt.le]
      · rw [posPart_of_nonpos (not_le.mp h).le]; linarith
    have hp_diff : |p₁ - p₂| ≤ |y₁ - y₂| := by
      have h := posPart_lipschitz.dist_le_mul (x + y₁ - b * Δt) (x + y₂ - b * Δt)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
      simpa [p₁, p₂, show x + y₁ - b * Δt - (x + y₂ - b * Δt) = y₁ - y₂ by ring] using h
    have hsq_diff : |p₁ ^ 2 / (2 * Δt) - p₂ ^ 2 / (2 * Δt)| ≤ ((R + R'') / Δt) * |y₁ - y₂| := by
      rw [show p₁ ^ 2 / (2 * Δt) - p₂ ^ 2 / (2 * Δt) = ((p₁ + p₂) / (2 * Δt)) * (p₁ - p₂) by ring,
        abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Δt),
        abs_of_nonneg (add_nonneg (posPart_nonneg _) (posPart_nonneg _))]
      have hsum : (p₁ + p₂) / (2 * Δt) ≤ (R + R'') / Δt := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hp_le y₁ hy₁R, hp_le y₂ hy₂R,
          show (R + R'') / Δt * (2 * Δt) = 2 * (R + R'') by field_simp [hΔt.ne']]
      exact le_trans (mul_le_mul_of_nonneg_right hsum (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hp_diff
          (div_nonneg (add_nonneg (hx0.trans hxR) (hy₁0.trans hy₁R)) hΔt.le))
    rw [show (b * (x + y₁) - b ^ 2 * Δt / 2 + p₁ ^ 2 / (2 * Δt)) -
      (b * (x + y₂) - b ^ 2 * Δt / 2 + p₂ ^ 2 / (2 * Δt)) =
      b * (y₁ - y₂) + (p₁ ^ 2 / (2 * Δt) - p₂ ^ 2 / (2 * Δt)) by ring, add_mul]
    have htri := abs_add_le (b * (y₁ - y₂)) (p₁ ^ 2 / (2 * Δt) - p₂ ^ 2 / (2 * Δt))
    rw [abs_mul, abs_of_nonneg (posPart_nonneg β)] at htri; linarith
  simp_rw [constCombinedAction_def]
  exact le_trans (abs_min_sub_min_le_max _ _ _ _) (max_le
    (le_trans hA_lip (mul_le_mul_of_nonneg_right (by linarith [posPart_nonneg β])
      (abs_nonneg _))) hB_lip)

/-- One-step Laplace lower bound propagating `exp(-(U_prev + δ) / (2 ε))` on `[0, R]`. -/
theorem laplace_step_lower {β Δt L₀ C₀ : ℝ} (hΔt : 0 < Δt) (hL₀ : 0 ≤ L₀)
    {U_prev : ℝ → ℝ}
    (hLip : ∀ y₁ ≥ 0, ∀ y₂ ≥ 0, |U_prev y₁ - U_prev y₂| ≤ L₀ * |y₁ - y₂|)
    (hLow : ∀ y ≥ 0, -C₀ - L₀ * y ≤ U_prev y)
    (K : ℝ → ℝ → ℝ → ℝ) (w_prev : ℝ → ℝ → ℝ)
    (hK_nn : ∀ ε ∈ Ioo 0 1, ∀ x ≥ 0, ∀ y ≥ 0, 0 ≤ K ε x y)
    (hw_nn : ∀ ε ∈ Ioo 0 1, ∀ y ≥ 0, 0 ≤ w_prev ε y)
    (hK_int : ∀ ε ∈ Ioo 0 1, ∀ x ≥ 0,
      IntegrableOn (fun y ↦ K ε x y * w_prev ε y) (Ioi 0) volume)
    (hK_lo : ∀ R' > 0, ∃ c > 0, ∀ ε ∈ Ioo 0 1, ∀ x ∈ Icc 0 R', ∀ y ∈ Icc 0 R',
      c * ε * Real.exp (-constCombinedAction β x y Δt / (2 * ε)) ≤ K ε x y)
    (hw_lo : ∀ R' > 0, ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ y ∈ Icc 0 R',
      Real.exp (-(U_prev y + δ) / (2 * ε)) ≤ w_prev ε y) :
    ∀ R > 0, ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ Icc 0 R,
      Real.exp (-(discreteActionStep β Δt U_prev x + δ) / (2 * ε)) ≤
        ∫ y in Ioi (0 : ℝ), K ε x y * w_prev ε y := by
  intro R hR δ hδ
  obtain ⟨R', hR'_ge, hR'_att⟩ :=
    exists_minimizer_discreteActionStep_in_Icc β hΔt hL₀ hLip hLow hR.le
  set R'' := R' + 1; have hR''_pos : 0 < R'' := by linarith
  set L_obj := L₀ + posPart β + (R + R'') / Δt + 1
  have hL_obj_pos : 0 < L_obj := by
    dsimp [L_obj]; linarith [posPart_nonneg β, show 0 ≤ (R + R'') / Δt by positivity]
  have hobj_lip : ∀ x ∈ Icc 0 R, ∀ y₁ ∈ Icc 0 R'', ∀ y₂ ∈ Icc 0 R'',
      |(constCombinedAction β x y₁ Δt + U_prev y₁) -
        (constCombinedAction β x y₂ Δt + U_prev y₂)| ≤ L_obj * |y₁ - y₂| := by
    intro x hx y₁ hy₁ y₂ hy₂
    have hQ := constCombinedAction_lip_Icc (β := β) hΔt x hx y₁ hy₁ y₂ hy₂
    have htri := abs_add_le (constCombinedAction β x y₁ Δt - constCombinedAction β x y₂ Δt)
      (U_prev y₁ - U_prev y₂)
    rw [show (constCombinedAction β x y₁ Δt + U_prev y₁) -
      (constCombinedAction β x y₂ Δt + U_prev y₂) =
      (constCombinedAction β x y₁ Δt - constCombinedAction β x y₂ Δt) +
        (U_prev y₁ - U_prev y₂) by ring]
    dsimp [L_obj]; linarith [hLip y₁ hy₁.1 y₂ hy₂.1, abs_nonneg (y₁ - y₂)]
  set δ₁ := δ / 3; have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
  set η := min (1 / 2 : ℝ) (δ₁ / L_obj)
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδ₁_pos hL_obj_pos)
  obtain ⟨c, hc_pos, hc_lo⟩ := hK_lo R'' hR''_pos
  obtain ⟨ε₁, hε₁_pos, hε₁_lo⟩ := hw_lo R'' hR''_pos δ₁ hδ₁_pos
  set ε₀ := min 1 (min ε₁ (c * η * δ₁ ^ 2 / 16))
  refine ⟨ε₀, lt_min zero_lt_one (lt_min hε₁_pos (by positivity)),
    fun ε ⟨hε_pos, hε_lt⟩ x ⟨hx0, hxR⟩ ↦ ?_⟩
  have hε_in1 : ε ∈ Ioo 0 1 := ⟨hε_pos, lt_of_lt_of_le hε_lt (min_le_left _ _)⟩
  have hε_in1' : ε ∈ Ioo 0 ε₁ :=
    ⟨hε_pos, lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (min_le_left _ _))⟩
  have hcεη : Real.exp (-δ₁ / (2 * ε)) ≤ c * ε * η := by
    set u := δ₁ / (2 * ε)
    have hsq : u ^ 2 / 4 ≤ Real.exp u := by
      have h2 := (sq_le_sq₀ (by dsimp [u]; positivity) (Real.exp_pos _).le).mpr
        (Real.add_one_le_exp (u / 2))
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (u / 2) = u by norm_num; ring] at h2
      have hu_nn : 0 ≤ u := by dsimp [u]; positivity
      linarith [show (u / 2) ^ 2 ≤ (u / 2 + 1) ^ 2 by nlinarith,
        show (u / 2) ^ 2 = u ^ 2 / 4 by ring]
    have h1 : c * ε * η * (u ^ 2 / 4) ≤ c * ε * η * Real.exp u :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h2 : c * ε * η * (u ^ 2 / 4) = (c * η * δ₁ ^ 2 / 16) / ε := by
      dsimp [u]; field_simp [hε_pos.ne']; ring
    have h3 : 1 < (c * η * δ₁ ^ 2 / 16) / ε := by
      rw [one_lt_div hε_pos]
      exact lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [show -δ₁ / (2 * ε) = -u by dsimp [u]; ring, Real.exp_neg,
      inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith
  obtain ⟨y_x, hy_x_mem, hy_x_eq⟩ := hR'_att x ⟨hx0, hxR⟩
  have hsub_set : Ioc y_x (y_x + η) ⊆ Ioi (0 : ℝ) :=
    fun y ⟨hy1, _⟩ ↦ lt_of_le_of_lt hy_x_mem.1 hy1
  have hsub_R'' : Ioc y_x (y_x + η) ⊆ Icc 0 R'' := fun y ⟨hy1, hy2⟩ ↦
    ⟨by linarith [hy_x_mem.1],
      by dsimp [R'']; linarith [hy_x_mem.2, min_le_left (1 / 2 : ℝ) (δ₁ / L_obj)]⟩
  have hx_R'' : x ∈ Icc 0 R'' := ⟨hx0, by dsimp [R'']; linarith⟩
  have hyx_R'' : y_x ∈ Icc 0 R'' := ⟨hy_x_mem.1, by dsimp [R'']; linarith [hy_x_mem.2]⟩
  have hpt_low : ∀ y ∈ Ioc y_x (y_x + η),
      c * ε * Real.exp (-(discreteActionStep β Δt U_prev x + 2 * δ₁) / (2 * ε)) ≤
        K ε x y * w_prev ε y := fun y hy_mem ↦ by
    have hy_R'' := hsub_R'' hy_mem
    have hK_y := hc_lo ε hε_in1 x hx_R'' y hy_R''; have hw_y := hε₁_lo ε hε_in1' y hy_R''
    have hlip_y := (abs_le.mp (hobj_lip x ⟨hx0, hxR⟩ y hy_R'' y_x hyx_R'')).2
    have hdist_y : |y - y_x| ≤ δ₁ / L_obj := by
      rw [abs_of_pos (sub_pos.mpr hy_mem.1)]
      exact le_trans (sub_le_iff_le_add'.mpr hy_mem.2) (min_le_right _ _)
    have hLdist : L_obj * |y - y_x| ≤ δ₁ := by
      simpa [mul_div_cancel₀ δ₁ hL_obj_pos.ne'] using
        mul_le_mul_of_nonneg_left hdist_y hL_obj_pos.le
    have hce_nn : 0 ≤ c * ε := mul_nonneg hc_pos.le hε_pos.le
    have hmul := mul_le_mul hK_y hw_y (Real.exp_pos _).le (hK_nn ε hε_in1 x hx0 y hy_R''.1)
    have hexp_comb : (c * ε * Real.exp (-constCombinedAction β x y Δt / (2 * ε))) *
        Real.exp (-(U_prev y + δ₁) / (2 * ε)) =
        c * ε * Real.exp (-(constCombinedAction β x y Δt + U_prev y + δ₁) / (2 * ε)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hexp_mono : Real.exp (-(discreteActionStep β Δt U_prev x + 2 * δ₁) / (2 * ε)) ≤
        Real.exp (-(constCombinedAction β x y Δt + U_prev y + δ₁) / (2 * ε)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hy_x_eq]) (by positivity))
    linarith [mul_le_mul_of_nonneg_left hexp_mono hce_nn, hexp_comb]
  have hint_all := hK_int ε hε_in1 x hx0
  have hnn_all : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun y ↦ K ε x y * w_prev ε y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (hK_nn ε hε_in1 x hx0 y hy.le) (hw_nn ε hε_in1 y hy.le)
  have hmono_set := setIntegral_mono_set hint_all hnn_all (Eventually.of_forall hsub_set)
  have hconst_int : (∫ _ in Ioc y_x (y_x + η),
      c * ε * Real.exp (-(discreteActionStep β Δt U_prev x + 2 * δ₁) / (2 * ε))) ≤
      ∫ y in Ioc y_x (y_x + η), K ε x y * w_prev ε y := by
    refine integral_mono_ae
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top))
      (hint_all.mono_set hsub_set) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy; exact hpt_low y hy
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left,
    smul_eq_mul] at hconst_int
  have hprod_le : Real.exp (-(discreteActionStep β Δt U_prev x + δ) / (2 * ε)) ≤
      η * (c * ε * Real.exp (-(discreteActionStep β Δt U_prev x + 2 * δ₁) / (2 * ε))) := by
    rw [show -(discreteActionStep β Δt U_prev x + δ) / (2 * ε) =
      -δ₁ / (2 * ε) + -(discreteActionStep β Δt U_prev x + 2 * δ₁) / (2 * ε) by
      dsimp [δ₁]; ring, Real.exp_add]
    have hexp_nn := (Real.exp_pos (-(discreteActionStep β Δt U_prev x + 2 * δ₁) / (2 * ε))).le
    linarith [mul_le_mul_of_nonneg_right hcεη hexp_nn,
      show η * (c * ε * Real.exp (-(discreteActionStep β Δt U_prev x + 2 * δ₁) / (2 * ε))) =
        c * ε * η * Real.exp (-(discreteActionStep β Δt U_prev x + 2 * δ₁) / (2 * ε)) by ring]
  linarith

end Papers.arxiv_2408_08748
