module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.arxiv_2408_14446.MaximizerSmallR
public import Papers.arxiv_2408_14446.ProjectiveLine

/-!
# Cell Integral Equations, Gronwall Uniqueness, and Explicit Cell Density Formula

This module formalizes in Lean with standard axioms the analytical proof core of Proposition 4.1
(`6v_perm4.tex:704-746`, `eq_rectangle_condition_3`, `eq_x21`, `eq_x22`) of Gorin–Kenyon
(`arXiv:2408.14446`):

1. **Boundary-limit extension of the rectangle condition (`IsSmoothELSolution.cell_integral_eq`)**:
   extending `eq_rectangle_condition` from interior points up to the closed cell boundary.
2. **Factorial Gronwall uniqueness (`eq_of_cell_integral_eq`)**: proving that boundary profiles
   along two edges of a closed active cell uniquely determine any continuous positive solution.
3. **Explicit closed-cell solution (`cell_explicit_formula_of_neg` / `..._of_pos`)**:
   closed-form representation of `gCell u v` on `[x_{u-1}, x_u] × [y_{v-1}, y_v]`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2408_14446

/-! ### 3. Proposition 4.1 (`Proposition_two_functions`, `6v_perm4.tex:678-746`) -/

/-- Set integral of `gCell u v` over any subrectangle `[a₁, a₂] × [b₁, b₂] ⊆ cellIcc x y u v`
equals the integral of `g` under `Permuton.indep.toMeasure`. -/
theorem IsCellContinuousDensity.integral_rect_eq_gCell {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {c C : ℝ} {h : HeightFun} {g : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ} (hg : IsCellContinuousDensity x y I c C h g gCell)
    (u : Fin k) (v : Fin l) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : x u.castSucc ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ x u.succ)
    (hb₁ : y v.castSucc ≤ b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ ≤ y v.succ) :
    (∫ t in b₁..b₂, ∫ s in a₁..a₂, g (s, t)) =
      ∫ t in b₁..b₂, ∫ s in a₁..a₂, gCell u v s t := by
  have ha0 : 0 ≤ a₁ := (x.mem_Icc_zero_one u.castSucc).1.trans ha₁
  have ha1 : a₂ ≤ 1 := ha₂.trans (x.mem_Icc_zero_one u.succ).2
  have hb0 : 0 ≤ b₁ := (y.mem_Icc_zero_one v.castSucc).1.trans hb₁
  have hb1 : b₂ ≤ 1 := hb₂.trans (y.mem_Icc_zero_one v.succ).2
  rw [← setIntegral_rect_indep hg.integrable ha0 ha₁₂ ha1 hb0 hb₁₂ hb1]
  have hcont_cell : ContinuousOn (Function.uncurry (gCell u v))
      (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂) :=
    (hg.2.2.2.1 u v).mono (Set.prod_mono (Set.Icc_subset_Icc ha₁ ha₂)
      (Set.Icc_subset_Icc hb₁ hb₂))
  -- Global bounded measurable extension of `gCell u v` supported on `[a₁, a₂] × [b₁, b₂]`.
  let G_ind : ℝ × ℝ → ℝ :=
    (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂).indicator (Function.uncurry (gCell u v))
  have hG_int_vol : IntegrableOn (Function.uncurry (gCell u v))
      (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂) volume :=
    hcont_cell.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hG_int_lam : Integrable G_ind Permuton.indep.toMeasure := by
    have heq_m : Permuton.indep.toMeasure = volume.restrict (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
      rw [Permuton.indep_def, unitUniformMeasure_def, Measure.prod_restrict, Measure.volume_eq_prod]
    rw [heq_m]
    exact (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
      hG_int_vol |>.integrableOn
  have hrect_G := setIntegral_rect_indep hG_int_lam ha0 ha₁₂ ha1 hb0 hb₁₂ hb1
  have hG_rhs : (∫ t in b₁..b₂, ∫ s in a₁..a₂, G_ind (s, t)) =
      ∫ t in b₁..b₂, ∫ s in a₁..a₂, gCell u v s t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hb₁₂] at ht
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ha₁₂] at hs
    dsimp only [G_ind]
    exact Set.indicator_of_mem (⟨hs, ht⟩ : (s, t) ∈ Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂) _
  rw [hG_rhs] at hrect_G
  rw [← hrect_G]
  -- Show `g = G_ind` a.e. on `Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂` under `Permuton.indep.toMeasure`.
  refine setIntegral_congr_ae (measurableSet_Icc.prod measurableSet_Icc) ?_
  have hbd_null : Permuton.indep.toMeasure
      ((Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂) \ (Set.Ioo a₁ a₂ ×ˢ Set.Ioo b₁ b₂)) = 0 := by
    have hm : MeasurableSet
        ((Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂) \ (Set.Ioo a₁ a₂ ×ˢ Set.Ioo b₁ b₂)) :=
      (measurableSet_Icc.prod measurableSet_Icc).diff (measurableSet_Ioo.prod measurableSet_Ioo)
    rw [Permuton.indep_def, unitUniformMeasure_def, Measure.prod_restrict, ← Measure.volume_eq_prod,
      Measure.restrict_apply hm]
    refine measure_mono_null Set.inter_subset_left ?_
    have hfin : volume (Set.Ioo a₁ a₂ ×ˢ Set.Ioo b₁ b₂) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    rw [measure_sdiff (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
      (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet hfin,
      Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc, Real.volume_Ioo, Real.volume_Ioo, tsub_self]
  filter_upwards [compl_mem_ae_iff.mpr hbd_null] with p hp hmem
  have hp_oo : p ∈ Set.Ioo a₁ a₂ ×ˢ Set.Ioo b₁ b₂ := by
    by_contra hno; exact hp ⟨hmem, hno⟩
  have hp_cell : p ∈ cellIoo x y u v :=
    ⟨⟨lt_of_le_of_lt ha₁ hp_oo.1.1, lt_of_lt_of_le hp_oo.1.2 ha₂⟩,
     ⟨lt_of_le_of_lt hb₁ hp_oo.2.1, lt_of_lt_of_le hp_oo.2.2 hb₂⟩⟩
  dsimp only [G_ind]
  rw [hg.2.2.2.2.1 u v p hp_cell, Set.indicator_of_mem hmem]
  rfl

/-- **Boundary-anchored cell integral equation (`eq_rectangle_condition_3`, `6v_perm4.tex:708`)**:
for any smooth EL solution (`0 < c`) and any active cell `I u v = true`, extending
`eq_rectangle_condition_2` from `cellIoo x y u v` to `cellIcc x y u v` by continuity gives
`gCell u v s t * gCell u v x_{u-1} y_{v-1} =`
`gCell u v x_{u-1} t * gCell u v s y_{v-1} * exp(2 r ∫∫ gCell)`. -/
theorem IsSmoothELSolution.cell_integral_eq {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {r c C : ℝ} (hc : 0 < c) {h : HeightFun} {g : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell)
    (hel : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 < x₁ → x₁ ≤ x₂ → x₂ < 1 → 0 < y₁ → y₁ ≤ y₂ → y₂ < 1 →
      0 < quadLimLL g x₁ y₁ → 0 < quadLimRR g x₂ y₂ →
      0 < quadLimLR g x₁ y₂ → 0 < quadLimRL g x₂ y₁ →
      Real.log ((quadLimLL g x₁ y₁ * quadLimRR g x₂ y₂) /
        (quadLimLR g x₁ y₂ * quadLimRL g x₂ y₁)) -
          2 * r * ∫ t in y₁..y₂, ∫ s in x₁..x₂, g (s, t) = 0)
    {u : Fin k} {v : Fin l} (hIuv : I u v = true) :
    ∀ s ∈ Set.Icc (x u.castSucc) (x u.succ), ∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
      gCell u v s t * gCell u v (x u.castSucc) (y v.castSucc) =
        gCell u v (x u.castSucc) t * gCell u v s (y v.castSucc) *
          Real.exp (2 * r * ∫ b in y v.castSucc..t, ∫ a in x u.castSucc..s, gCell u v a b) := by
  -- First prove the multiplicative relation on interior rectangles `[a₁, a₂] × [b₁, b₂] ⊆ cellIoo`.
  have hint_cell : ∀ {a₁ a₂ b₁ b₂ : ℝ},
      x u.castSucc < a₁ → a₁ ≤ a₂ → a₂ < x u.succ →
      y v.castSucc < b₁ → b₁ ≤ b₂ → b₂ < y v.succ →
      gCell u v a₂ b₂ * gCell u v a₁ b₁ =
        gCell u v a₁ b₂ * gCell u v a₂ b₁ *
          Real.exp (2 * r * ∫ b in b₁..b₂, ∫ a in a₁..a₂, gCell u v a b) := by
    intro a₁ a₂ b₁ b₂ ha₁ ha₁₂ ha₂ hb₁ hb₁₂ hb₂
    have hcell_quad : ∀ {s₀ t₀ : ℝ},
        s₀ ∈ Set.Ioo (x u.castSucc) (x u.succ) → t₀ ∈ Set.Ioo (y v.castSucc) (y v.succ) →
        s₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ t₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ c ≤ gCell u v s₀ t₀ ∧
        quadLimLL g s₀ t₀ = gCell u v s₀ t₀ ∧ quadLimRR g s₀ t₀ = gCell u v s₀ t₀ ∧
        quadLimLR g s₀ t₀ = gCell u v s₀ t₀ ∧ quadLimRL g s₀ t₀ = gCell u v s₀ t₀ := by
      intro s₀ t₀ hs₀ ht₀
      have hs_oo : s₀ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt (x.mem_Icc_zero_one u.castSucc).1 hs₀.1,
         lt_of_lt_of_le hs₀.2 (x.mem_Icc_zero_one u.succ).2⟩
      have ht_oo : t₀ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt (y.mem_Icc_zero_one v.castSucc).1 ht₀.1,
         lt_of_lt_of_le ht₀.2 (y.mem_Icc_zero_one v.succ).2⟩
      have hlx : x.leftCellIdx s₀ hs_oo.1 hs_oo.2.le = u := by
        obtain ⟨h1, h2⟩ := x.mem_leftCellIdx hs_oo.1 hs_oo.2.le
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
        · linarith [h2, hs₀.1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
        · linarith [hs₀.2, h1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
      have hrx : x.rightCellIdx s₀ hs_oo.1.le hs_oo.2 = u := by
        obtain ⟨h1, h2⟩ := x.mem_rightCellIdx hs_oo.1.le hs_oo.2
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
        · linarith [h2, hs₀.1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
        · linarith [hs₀.2, h1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
      have hly : y.leftCellIdx t₀ ht_oo.1 ht_oo.2.le = v := by
        obtain ⟨h1, h2⟩ := y.mem_leftCellIdx ht_oo.1 ht_oo.2.le
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
        · linarith [h2, ht₀.1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
        · linarith [ht₀.2, h1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
      have hry : y.rightCellIdx t₀ ht_oo.1.le ht_oo.2 = v := by
        obtain ⟨h1, h2⟩ := y.mem_rightCellIdx ht_oo.1.le ht_oo.2
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
        · linarith [h2, ht₀.1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
        · linarith [ht₀.2, h1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
      exact ⟨hs_oo, ht_oo, (hg.2.2.2.2.2.2 u v hIuv (s₀, t₀)
          (cellIoo_subset_cellIcc x y u v ⟨hs₀, ht₀⟩)).1,
        by rw [hg.quadLimLL_eq hs_oo ht_oo, hlx, hly],
        by rw [hg.quadLimRR_eq hs_oo ht_oo, hrx, hry],
        by rw [hg.quadLimLR_eq hs_oo ht_oo, hlx, hry],
        by rw [hg.quadLimRL_eq hs_oo ht_oo, hrx, hly]⟩
    obtain ⟨ha₁_oo, hb₁_oo, hc11, hLL11, _, _, _⟩ :=
      hcell_quad ⟨ha₁, ha₁₂.trans_lt ha₂⟩ ⟨hb₁, hb₁₂.trans_lt hb₂⟩
    obtain ⟨ha₂_oo, hb₂_oo, hc22, _, hRR22, _, _⟩ :=
      hcell_quad ⟨ha₁.trans_le ha₁₂, ha₂⟩ ⟨hb₁.trans_le hb₁₂, hb₂⟩
    obtain ⟨_, _, hc12, _, _, hLR12, _⟩ :=
      hcell_quad ⟨ha₁, ha₁₂.trans_lt ha₂⟩ ⟨hb₁.trans_le hb₁₂, hb₂⟩
    obtain ⟨_, _, hc21, _, _, _, hRL21⟩ :=
      hcell_quad ⟨ha₁.trans_le ha₁₂, ha₂⟩ ⟨hb₁, hb₁₂.trans_lt hb₂⟩
    have hp11 := hc.trans_le hc11; have hp22 := hc.trans_le hc22
    have hp12 := hc.trans_le hc12; have hp21 := hc.trans_le hc21
    have heq := hel ha₁_oo.1 ha₁₂ ha₂_oo.2 hb₁_oo.1 hb₁₂ hb₂_oo.2
      (hLL11 ▸ hp11) (hRR22 ▸ hp22) (hLR12 ▸ hp12) (hRL21 ▸ hp21)
    rw [hLL11, hRR22, hLR12, hRL21,
      hg.integral_rect_eq_gCell u v ha₁.le ha₁₂ ha₂.le hb₁.le hb₁₂ hb₂.le] at heq
    have hexp := congrArg Real.exp (sub_eq_zero.mp heq)
    rw [Real.exp_log (div_pos (mul_pos hp11 hp22) (mul_pos hp12 hp21)),
      div_eq_iff (mul_pos hp12 hp21).ne'] at hexp
    linarith
  -- Pass to the boundary via interior sequences converging to `(x_{u-1}, s, y_{v-1}, t)`.
  intro s hs t ht
  set a₀ := x u.castSucc; set a₁ := x u.succ
  set b₀ := y v.castSucc; set b₁ := y v.succ
  have ha_lt : a₀ < a₁ := x.strictMono u.castSucc_lt_succ
  have hb_lt : b₀ < b₁ := y.strictMono v.castSucc_lt_succ
  -- Approximate `a₀, s` inside `(a₀, a₁)` with `p_n ≤ q_n`:
  -- shrink toward the cell midpoint `(a₀ + a₁) / 2` by factor `1 - 1 / (n + 2)`!
  let mid_x := (a₀ + a₁) / 2
  let mid_y := (b₀ + b₁) / 2
  let shrink_x : ℕ → ℝ → ℝ := fun n z ↦ (1 - 1 / ((n : ℝ) + 2)) * z + (1 / ((n : ℝ) + 2)) * mid_x
  let shrink_y : ℕ → ℝ → ℝ := fun n w ↦ (1 - 1 / ((n : ℝ) + 2)) * w + (1 / ((n : ℝ) + 2)) * mid_y
  have hθ_bounds : ∀ n : ℕ, 0 < (1 / ((n : ℝ) + 2)) ∧ (1 / ((n : ℝ) + 2)) < 1 := fun n ↦
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hsx_oo : ∀ (n : ℕ) {z : ℝ}, z ∈ Set.Icc a₀ a₁ → shrink_x n z ∈ Set.Ioo a₀ a₁ := by
    intro n z hz
    obtain ⟨h0, h1⟩ := hθ_bounds n
    set θ := 1 / ((n : ℝ) + 2)
    have h1m : 0 < 1 - θ := sub_pos.mpr h1
    dsimp only [shrink_x, mid_x]
    constructor
    · calc a₀ = (1 - θ) * a₀ + θ * a₀ := by ring
        _ ≤ (1 - θ) * z + θ * a₀ := by nlinarith [hz.1]
        _ < (1 - θ) * z + θ * ((a₀ + a₁) / 2) := by nlinarith [ha_lt]
    · calc (1 - θ) * z + θ * ((a₀ + a₁) / 2)
          < (1 - θ) * z + θ * a₁ := by nlinarith [ha_lt]
        _ ≤ (1 - θ) * a₁ + θ * a₁ := by nlinarith [hz.2]
        _ = a₁ := by ring
  have hsy_oo : ∀ (n : ℕ) {w : ℝ}, w ∈ Set.Icc b₀ b₁ → shrink_y n w ∈ Set.Ioo b₀ b₁ := by
    intro n w hw
    obtain ⟨h0, h1⟩ := hθ_bounds n
    set θ := 1 / ((n : ℝ) + 2)
    have h1m : 0 < 1 - θ := sub_pos.mpr h1
    dsimp only [shrink_y, mid_y]
    constructor
    · calc b₀ = (1 - θ) * b₀ + θ * b₀ := by ring
        _ ≤ (1 - θ) * w + θ * b₀ := by nlinarith [hw.1]
        _ < (1 - θ) * w + θ * ((b₀ + b₁) / 2) := by nlinarith [hb_lt]
    · calc (1 - θ) * w + θ * ((b₀ + b₁) / 2)
          < (1 - θ) * w + θ * b₁ := by nlinarith [hb_lt]
        _ ≤ (1 - θ) * b₁ + θ * b₁ := by nlinarith [hw.2]
        _ = b₁ := by ring
  have hsx_mono : ∀ (n : ℕ) {z₁ z₂ : ℝ}, z₁ ≤ z₂ → shrink_x n z₁ ≤ shrink_x n z₂ := by
    intro n z₁ z₂ hz
    obtain ⟨_, h1⟩ := hθ_bounds n
    dsimp only [shrink_x]; nlinarith
  have hsy_mono : ∀ (n : ℕ) {w₁ w₂ : ℝ}, w₁ ≤ w₂ → shrink_y n w₁ ≤ shrink_y n w₂ := by
    intro n w₁ w₂ hw
    obtain ⟨_, h1⟩ := hθ_bounds n
    dsimp only [shrink_y]; nlinarith
  have hθ_zero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      dsimp only [Function.comp_apply]; push_cast; ring
  have hsx_tend : ∀ z : ℝ, Tendsto (fun n : ℕ ↦ shrink_x n z) atTop (𝓝 z) := fun z ↦ by
    have h : Tendsto (fun n : ℕ ↦ shrink_x n z) atTop (𝓝 ((1 - 0) * z + 0 * mid_x)) :=
      ((tendsto_const_nhds.sub hθ_zero).mul tendsto_const_nhds).add
        (hθ_zero.mul tendsto_const_nhds)
    have hlim : (1 - (0 : ℝ)) * z + 0 * mid_x = z := by ring
    rwa [hlim] at h
  have hsy_tend : ∀ w : ℝ, Tendsto (fun n : ℕ ↦ shrink_y n w) atTop (𝓝 w) := fun w ↦ by
    have h : Tendsto (fun n : ℕ ↦ shrink_y n w) atTop (𝓝 ((1 - 0) * w + 0 * mid_y)) :=
      ((tendsto_const_nhds.sub hθ_zero).mul tendsto_const_nhds).add
        (hθ_zero.mul tendsto_const_nhds)
    have hlim : (1 - (0 : ℝ)) * w + 0 * mid_y = w := by ring
    rwa [hlim] at h
  have hpt_tend : ∀ {z w : ℝ}, z ∈ Set.Icc a₀ a₁ → w ∈ Set.Icc b₀ b₁ →
      Tendsto (fun n : ℕ ↦ gCell u v (shrink_x n z) (shrink_y n w)) atTop (𝓝 (gCell u v z w)) := by
    intro z w hz hw
    have hcont := (hg.2.2.2.1 u v (z, w) ⟨hz, hw⟩).tendsto
    refine hcont.comp (tendsto_nhdsWithin_iff.mpr ⟨(hsx_tend z).prodMk_nhds (hsy_tend w),
      Eventually.of_forall fun n ↦ ?_⟩)
    exact ⟨⟨(hsx_oo n hz).1.le, (hsx_oo n hz).2.le⟩, ⟨(hsy_oo n hw).1.le, (hsy_oo n hw).2.le⟩⟩
  -- Continuity of the rectangle integral via the boundedness `|gCell u v| ≤ C` on `cellIcc`.
  have hint_tend : Tendsto
      (fun n : ℕ ↦ ∫ b in shrink_y n b₀..shrink_y n t, ∫ a in shrink_x n a₀..shrink_x n s,
        gCell u v a b)
      atTop (𝓝 (∫ b in b₀..t, ∫ a in a₀..s, gCell u v a b)) := by
    -- Bound the endpoint difference directly using uniform boundedness on `cellIcc`.
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hC_pos : 0 < max C 1 := lt_max_of_lt_right zero_lt_one
    let M_b := max C 1
    have hg_le : ∀ {z w : ℝ}, z ∈ Set.Icc a₀ a₁ → w ∈ Set.Icc b₀ b₁ → |gCell u v z w| ≤ M_b := by
      intro z w hz hw
      obtain ⟨hlo, hhi⟩ := hg.2.2.2.2.2.2 u v hIuv (z, w) ⟨hz, hw⟩
      rw [abs_of_pos (hc.trans_le hlo)]
      exact hhi.trans (le_max_left C 1)
    have hcont_cell := hg.2.2.2.1 u v
    have hF_int : ∀ {p₁ p₂ : ℝ}, p₁ ∈ Set.Icc a₀ a₁ → p₂ ∈ Set.Icc a₀ a₁ →
        ContinuousOn (fun b ↦ ∫ a in p₁..p₂, gCell u v a b) (Set.Icc b₀ b₁) := by
      intro p₁ p₂ hp₁ hp₂
      -- Uniform continuity of `gCell u v` on compact `cellIcc x y u v`.
      have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont_cell
      rw [Metric.continuousOn_iff]
      intro b hb η hη
      by_cases hp_eq : p₁ = p₂
      · refine ⟨1, zero_lt_one, fun b' _ _ ↦ ?_⟩
        simp [hp_eq, hη]
      · have hlen_pos : 0 < |p₂ - p₁| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hp_eq))
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨δ, hδ_pos, hδ⟩ := huc (η / (2 * |p₂ - p₁|)) (div_pos hη (by positivity))
        refine ⟨δ, hδ_pos, fun b' hb' hbb' ↦ ?_⟩
        rw [Real.dist_eq]
        have hi1 : IntervalIntegrable (fun a ↦ gCell u v a b') volume p₁ p₂ :=
          (hcont_cell.comp (continuousOn_id.prodMk continuousOn_const)
            fun a ha ↦ ⟨Set.uIcc_subset_Icc hp₁ hp₂ ha, hb'⟩).intervalIntegrable
        have hi2 : IntervalIntegrable (fun a ↦ gCell u v a b) volume p₁ p₂ :=
          (hcont_cell.comp (continuousOn_id.prodMk continuousOn_const)
            fun a ha ↦ ⟨Set.uIcc_subset_Icc hp₁ hp₂ ha, hb⟩).intervalIntegrable
        rw [← intervalIntegral.integral_sub hi1 hi2]
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := η / (2 * |p₂ - p₁|))
          fun a ha ↦ by
            rw [Real.norm_eq_abs]
            have ha_cc : a ∈ Set.Icc a₀ a₁ :=
              Set.uIcc_subset_Icc hp₁ hp₂ (Set.uIoc_subset_uIcc ha)
            have hd_pair : dist (a, b') (a, b) < δ := by simpa [Prod.dist_eq] using hbb'
            have hd := (hδ (a, b') ⟨ha_cc, hb'⟩ (a, b) ⟨ha_cc, hb⟩ hd_pair).le
            rwa [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq] at hd
        rw [Real.norm_eq_abs] at hnorm
        have hmul : η / (2 * |p₂ - p₁|) * |p₂ - p₁| = η / 2 := by field_simp [hlen_pos.ne']
        linarith
    have hδ_pos : 0 < ε / (8 * M_b) := div_pos hε (by positivity)
    filter_upwards [(hsx_tend a₀).eventually (Metric.ball_mem_nhds a₀ hδ_pos),
      (hsx_tend s).eventually (Metric.ball_mem_nhds s hδ_pos),
      (hsy_tend b₀).eventually (Metric.ball_mem_nhds b₀ hδ_pos),
      (hsy_tend t).eventually (Metric.ball_mem_nhds t hδ_pos)] with n ha₀_n hs_n hb₀_n ht_n
    set a₀' := shrink_x n a₀; set s' := shrink_x n s
    set b₀' := shrink_y n b₀; set t' := shrink_y n t
    have ha₀'_cc : a₀' ∈ Set.Icc a₀ a₁ := ⟨(hsx_oo n ⟨le_rfl, ha_lt.le⟩).1.le,
      (hsx_oo n ⟨le_rfl, ha_lt.le⟩).2.le⟩
    have hs'_cc : s' ∈ Set.Icc a₀ a₁ := ⟨(hsx_oo n hs).1.le, (hsx_oo n hs).2.le⟩
    have hb₀'_cc : b₀' ∈ Set.Icc b₀ b₁ := ⟨(hsy_oo n ⟨le_rfl, hb_lt.le⟩).1.le,
      (hsy_oo n ⟨le_rfl, hb_lt.le⟩).2.le⟩
    have ht'_cc : t' ∈ Set.Icc b₀ b₁ := ⟨(hsy_oo n ht).1.le, (hsy_oo n ht).2.le⟩
    -- Bound the inner integral difference on `b ∈ [b₀', t']` by `M_b * (|a₀' - a₀| + |s' - s|)`.
    have hinner_diff : ∀ b ∈ Set.Icc b₀ b₁,
        |(∫ a in a₀'..s', gCell u v a b) - (∫ a in a₀..s, gCell u v a b)| ≤
          M_b * |a₀' - a₀| + M_b * |s' - s| := by
      intro b hb
      have hint_sub : ∀ p q : ℝ, p ∈ Set.Icc a₀ a₁ → q ∈ Set.Icc a₀ a₁ →
          IntervalIntegrable (fun a ↦ gCell u v a b) volume p q := fun p q hp hq ↦
        (hcont_cell.comp (continuousOn_id.prodMk continuousOn_const)
          fun a ha ↦ ⟨Set.uIcc_subset_Icc hp hq ha, hb⟩).intervalIntegrable
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub a₀ a₀' ⟨le_rfl, ha_lt.le⟩ ha₀'_cc) (hint_sub a₀' s' ha₀'_cc hs'_cc)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub a₀ s' ⟨le_rfl, ha_lt.le⟩ hs'_cc) (hint_sub s' s hs'_cc hs)
      have hbd1 : |∫ a in a₀..a₀', gCell u v a b| ≤ M_b * |a₀' - a₀| := by
        have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_b) fun a ha ↦ by
          rw [Real.norm_eq_abs]
          exact hg_le (Set.uIcc_subset_Icc ⟨le_rfl, ha_lt.le⟩ ha₀'_cc
            (Set.uIoc_subset_uIcc ha)) hb
        rwa [Real.norm_eq_abs] at hn
      have hbd2 : |∫ a in s'..s, gCell u v a b| ≤ M_b * |s - s'| := by
        have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_b) fun a ha ↦ by
          rw [Real.norm_eq_abs]
          exact hg_le (Set.uIcc_subset_Icc hs'_cc hs (Set.uIoc_subset_uIcc ha)) hb
        rwa [Real.norm_eq_abs] at hn
      rw [abs_sub_comm s s'] at hbd2
      have hdiff_eq : (∫ a in a₀'..s', gCell u v a b) - (∫ a in a₀..s, gCell u v a b) =
          -(∫ a in a₀..a₀', gCell u v a b) - (∫ a in s'..s, gCell u v a b) := by linarith
      rw [hdiff_eq]
      exact (abs_sub _ _).trans (by rw [abs_neg]; exact add_le_add hbd1 hbd2)
    have hinner_bd : ∀ b ∈ Set.Icc b₀ b₁, |∫ a in a₀..s, gCell u v a b| ≤ M_b := by
      intro b hb
      have h1 : |∫ a in a₀..s, gCell u v a b| ≤ M_b * |s - a₀| := by
        have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_b) fun a ha ↦ by
          rw [Real.norm_eq_abs]
          exact hg_le (Set.uIcc_subset_Icc ⟨le_rfl, ha_lt.le⟩ hs (Set.uIoc_subset_uIcc ha)) hb
        rwa [Real.norm_eq_abs] at hn
      have hs01 : |s - a₀| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [(x.mem_Icc_zero_one u.castSucc).1, hs.2, (x.mem_Icc_zero_one u.succ).2]
      nlinarith
    let F := fun b ↦ ∫ a in a₀..s, gCell u v a b
    let F' := fun b ↦ ∫ a in a₀'..s', gCell u v a b
    have hF_ii : ∀ p q : ℝ, p ∈ Set.Icc b₀ b₁ → q ∈ Set.Icc b₀ b₁ →
        IntervalIntegrable F volume p q := fun p q hp hq ↦
      ((hF_int ⟨le_rfl, ha_lt.le⟩ hs).mono (Set.uIcc_subset_Icc hp hq)).intervalIntegrable
    have hF'_ii : IntervalIntegrable F' volume b₀' t' :=
      ((hF_int ha₀'_cc hs'_cc).mono (Set.uIcc_subset_Icc hb₀'_cc ht'_cc)).intervalIntegrable
    have h1 : |(∫ b in b₀'..t', F' b) - (∫ b in b₀'..t', F b)| ≤
        (M_b * |a₀' - a₀| + M_b * |s' - s|) * |t' - b₀'| := by
      rw [← intervalIntegral.integral_sub hF'_ii (hF_ii b₀' t' hb₀'_cc ht'_cc)]
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := M_b * |a₀' - a₀| + M_b * |s' - s|) fun b hb ↦ by
          rw [Real.norm_eq_abs]
          exact hinner_diff b (Set.uIcc_subset_Icc hb₀'_cc ht'_cc (Set.uIoc_subset_uIcc hb))
      rwa [Real.norm_eq_abs] at hn
    have ht01 : |t' - b₀'| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hsy_mono n ht.1))]
      linarith [(y.mem_Icc_zero_one v.castSucc).1, ht'_cc.2, (y.mem_Icc_zero_one v.succ).2,
        hb₀'_cc.1]
    have h2 : |(∫ b in b₀'..t', F b) - (∫ b in b₀..t, F b)| ≤
        M_b * |b₀' - b₀| + M_b * |t' - t| := by
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        (hF_ii b₀ b₀' ⟨le_rfl, hb_lt.le⟩ hb₀'_cc) (hF_ii b₀' t' hb₀'_cc ht'_cc)
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        (hF_ii b₀ t' ⟨le_rfl, hb_lt.le⟩ ht'_cc) (hF_ii t' t ht'_cc ht)
      have hb1_bd : |∫ b in b₀..b₀', F b| ≤ M_b * |b₀' - b₀| := by
        have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_b) fun b hb ↦ by
          rw [Real.norm_eq_abs]
          exact hinner_bd b (Set.uIcc_subset_Icc ⟨le_rfl, hb_lt.le⟩ hb₀'_cc
            (Set.uIoc_subset_uIcc hb))
        rwa [Real.norm_eq_abs] at hn
      have hb2_bd : |∫ b in t'..t, F b| ≤ M_b * |t - t'| := by
        have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_b) fun b hb ↦ by
          rw [Real.norm_eq_abs]
          exact hinner_bd b (Set.uIcc_subset_Icc ht'_cc ht (Set.uIoc_subset_uIcc hb))
        rwa [Real.norm_eq_abs] at hn
      rw [abs_sub_comm t t'] at hb2_bd
      have hd_eq : (∫ b in b₀'..t', F b) - (∫ b in b₀..t, F b) =
          -(∫ b in b₀..b₀', F b) - (∫ b in t'..t, F b) := by linarith
      rw [hd_eq]
      exact (abs_sub _ _).trans (by rw [abs_neg]; exact add_le_add hb1_bd hb2_bd)
    rw [Real.dist_eq]
    have hda₀ : |a₀' - a₀| < ε / (8 * M_b) := by simpa [Real.dist_eq] using Metric.mem_ball.mp ha₀_n
    have hds : |s' - s| < ε / (8 * M_b) := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs_n
    have hdb₀ : |b₀' - b₀| < ε / (8 * M_b) := by simpa [Real.dist_eq] using Metric.mem_ball.mp hb₀_n
    have hdt : |t' - t| < ε / (8 * M_b) := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht_n
    have htri := abs_sub_le (∫ b in b₀'..t', F' b) (∫ b in b₀'..t', F b) (∫ b in b₀..t, F b)
    have h1' : (M_b * |a₀' - a₀| + M_b * |s' - s|) * |t' - b₀'| ≤
        M_b * |a₀' - a₀| + M_b * |s' - s| :=
      mul_le_of_le_one_right (by positivity) ht01
    have hsum_lt : M_b * |a₀' - a₀| + M_b * |s' - s| + (M_b * |b₀' - b₀| + M_b * |t' - t|) <
        4 * (M_b * (ε / (8 * M_b))) := by nlinarith
    have hsimp : 4 * (M_b * (ε / (8 * M_b))) = ε / 2 := by
      have hM : M_b ≠ 0 := hC_pos.ne'
      field_simp [hM]; ring
    linarith
  have hlhs := (hpt_tend hs ht).mul (hpt_tend ⟨le_rfl, ha_lt.le⟩ ⟨le_rfl, hb_lt.le⟩)
  have hrhs : Tendsto (fun n : ℕ ↦
      gCell u v (shrink_x n a₀) (shrink_y n t) * gCell u v (shrink_x n s) (shrink_y n b₀) *
        Real.exp (2 * r * ∫ b in shrink_y n b₀..shrink_y n t,
          ∫ a in shrink_x n a₀..shrink_x n s, gCell u v a b)) atTop
      (𝓝 (gCell u v a₀ t * gCell u v s b₀ *
        Real.exp (2 * r * ∫ b in b₀..t, ∫ a in a₀..s, gCell u v a b))) :=
    ((hpt_tend ⟨le_rfl, ha_lt.le⟩ ht).mul (hpt_tend hs ⟨le_rfl, hb_lt.le⟩)).mul
      ((Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds (x := 2 * r)).mul hint_tend))
  have heq_n : ∀ n : ℕ,
      gCell u v (shrink_x n s) (shrink_y n t) * gCell u v (shrink_x n a₀) (shrink_y n b₀) =
        gCell u v (shrink_x n a₀) (shrink_y n t) * gCell u v (shrink_x n s) (shrink_y n b₀) *
          Real.exp (2 * r * ∫ b in shrink_y n b₀..shrink_y n t,
            ∫ a in shrink_x n a₀..shrink_x n s, gCell u v a b) := fun n ↦
    hint_cell (hsx_oo n ⟨le_rfl, ha_lt.le⟩).1 (hsx_mono n hs.1) (hsx_oo n hs).2
      (hsy_oo n ⟨le_rfl, hb_lt.le⟩).1 (hsy_mono n ht.1) (hsy_oo n ht).2
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (heq_n n).symm)

/-- **Step 2 of Proposition 4.1 (`eq_x22`, Gronwall factorial uniqueness, `6v_perm4.tex:732-746`)**:
any two positive continuous functions `g₁, g₂` on `[a₀, a₁] × [b₀, b₁]` satisfying
`eq_rectangle_condition_3` with identical bottom and left boundary traces coincide everywhere on
`[a₀, a₁] × [b₀, b₁]`. -/
theorem eq_of_cell_integral_eq {a₀ a₁ b₀ b₁ r c C : ℝ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hc : 0 < c) {g₁ g₂ : ℝ → ℝ → ℝ}
    (hg₁_cont : ContinuousOn (Function.uncurry g₁) (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁))
    (hg₂_cont : ContinuousOn (Function.uncurry g₂) (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁))
    (hg₁_bd : ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁, c ≤ g₁ s t ∧ g₁ s t ≤ C)
    (hg₂_bd : ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁, c ≤ g₂ s t ∧ g₂ s t ≤ C)
    (hbot : ∀ s ∈ Set.Icc a₀ a₁, g₁ s b₀ = g₂ s b₀)
    (hleft : ∀ t ∈ Set.Icc b₀ b₁, g₁ a₀ t = g₂ a₀ t)
    (heq₁ : ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁,
      g₁ s t * g₁ a₀ b₀ = g₁ a₀ t * g₁ s b₀ *
        Real.exp (2 * r * ∫ b in b₀..t, ∫ a in a₀..s, g₁ a b))
    (heq₂ : ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁,
      g₂ s t * g₂ a₀ b₀ = g₂ a₀ t * g₂ s b₀ *
        Real.exp (2 * r * ∫ b in b₀..t, ∫ a in a₀..s, g₂ a b)) :
    ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁, g₁ s t = g₂ s t := by
  have hC_pos : 0 < C := hc.trans_le ((hg₁_bd a₀ ⟨le_rfl, ha⟩ b₀ ⟨le_rfl, hb⟩).1.trans
    (hg₁_bd a₀ ⟨le_rfl, ha⟩ b₀ ⟨le_rfl, hb⟩).2)
  let R_exp := 2 * |r| * C * (a₁ - a₀) * (b₁ - b₀)
  let C₁ := (C ^ 2 / c) * Real.exp R_exp * (2 * |r|)
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
  -- Single-step Lipschitz integral inequality `eq_x22` (`6v_perm4.tex:739`).
  have hstep : ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁,
      |g₁ s t - g₂ s t| ≤ C₁ * ∫ b in b₀..t, ∫ a in a₀..s, |g₁ a b - g₂ a b| := by
    intro s hs t ht
    have hg0_pos : 0 < g₁ a₀ b₀ := hc.trans_le (hg₁_bd a₀ ⟨le_rfl, ha⟩ b₀ ⟨le_rfl, hb⟩).1
    have hg0_eq : g₂ a₀ b₀ = g₁ a₀ b₀ := (hbot a₀ ⟨le_rfl, ha⟩).symm
    have he1 := (eq_div_iff hg0_pos.ne').mpr (heq₁ s hs t ht)
    have he2 := (eq_div_iff hg0_pos.ne').mpr (hg0_eq ▸ heq₂ s hs t ht)
    rw [← hleft t ht, ← hbot s hs] at he2
    let pref := g₁ a₀ t * g₁ s b₀ / g₁ a₀ b₀
    have hpref_nn : 0 ≤ pref := div_nonneg
      (mul_nonneg (hc.trans_le (hg₁_bd a₀ ⟨le_rfl, ha⟩ t ht).1).le
        (hc.trans_le (hg₁_bd s hs b₀ ⟨le_rfl, hb⟩).1).le) hg0_pos.le
    have hpref_ub : pref ≤ C ^ 2 / c := by
      dsimp only [pref]
      calc g₁ a₀ t * g₁ s b₀ / g₁ a₀ b₀
          ≤ (C * C) / g₁ a₀ b₀ := div_le_div_of_nonneg_right
            (mul_le_mul (hg₁_bd a₀ ⟨le_rfl, ha⟩ t ht).2 (hg₁_bd s hs b₀ ⟨le_rfl, hb⟩).2
              (hc.trans_le (hg₁_bd s hs b₀ ⟨le_rfl, hb⟩).1).le hC_pos.le) hg0_pos.le
        _ ≤ C ^ 2 / c := by
            rw [sq]
            exact div_le_div_of_nonneg_left (mul_nonneg hC_pos.le hC_pos.le) hc
              (hg₁_bd a₀ ⟨le_rfl, ha⟩ b₀ ⟨le_rfl, hb⟩).1
    let E₁ := 2 * r * ∫ b in b₀..t, ∫ a in a₀..s, g₁ a b
    let E₂ := 2 * r * ∫ b in b₀..t, ∫ a in a₀..s, g₂ a b
    have hE_bd : ∀ (g : ℝ → ℝ → ℝ),
        ContinuousOn (Function.uncurry g) (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁) →
        (∀ x ∈ Set.Icc a₀ a₁, ∀ y ∈ Set.Icc b₀ b₁, c ≤ g x y ∧ g x y ≤ C) →
        |2 * r * ∫ b in b₀..t, ∫ a in a₀..s, g a b| ≤ R_exp := by
      intro g hg_c hgb
      rw [abs_mul, abs_mul, Nat.abs_ofNat]
      have h_in : ∀ b ∈ Set.Icc b₀ t, |∫ a in a₀..s, g a b| ≤ C * (a₁ - a₀) := by
        intro b hb_m
        have h1 : |∫ a in a₀..s, g a b| ≤ C * |s - a₀| := by
          have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun a ha_m ↦ by
            rw [Real.norm_eq_abs]
            rw [Set.uIoc_of_le hs.1] at ha_m
            have hxy := hgb a ⟨ha_m.1.le, ha_m.2.trans hs.2⟩ b ⟨hb_m.1, hb_m.2.trans ht.2⟩
            rw [abs_of_pos (hc.trans_le hxy.1)]; exact hxy.2
          rwa [Real.norm_eq_abs] at hn
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a₀) hC_pos.le)
      have h_out : |∫ b in b₀..t, ∫ a in a₀..s, g a b| ≤ (C * (a₁ - a₀)) * (b₁ - b₀) := by
        have h1 : |∫ b in b₀..t, ∫ a in a₀..s, g a b| ≤ (C * (a₁ - a₀)) * |t - b₀| := by
          have hn := intervalIntegral.norm_integral_le_of_norm_le_const
            (C := C * (a₁ - a₀)) fun b hb_m ↦ by
              rw [Real.norm_eq_abs]
              rw [Set.uIoc_of_le ht.1] at hb_m
              exact h_in b ⟨hb_m.1.le, hb_m.2⟩
          rwa [Real.norm_eq_abs] at hn
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 b₀)
          (mul_nonneg hC_pos.le (sub_nonneg.mpr ha)))
      calc 2 * |r| * |∫ b in b₀..t, ∫ a in a₀..s, g a b|
          ≤ 2 * |r| * ((C * (a₁ - a₀)) * (b₁ - b₀)) :=
            mul_le_mul_of_nonneg_left h_out (by positivity)
        _ = R_exp := by dsimp [R_exp]; ring
    have hE₁_le : E₁ ≤ R_exp := (le_abs_self E₁).trans (hE_bd g₁ hg₁_cont hg₁_bd)
    have hE₂_le : E₂ ≤ R_exp := (le_abs_self E₂).trans (hE_bd g₂ hg₂_cont hg₂_bd)
    -- Elementary mean-value bound `|exp u - exp v| ≤ exp R_exp * |u - v|` for `u, v ≤ R_exp`.
    have hexp_lip : |Real.exp E₁ - Real.exp E₂| ≤ Real.exp R_exp * |E₁ - E₂| := by
      have hmvt : ∀ {u v : ℝ}, u ≤ v → v ≤ R_exp →
          Real.exp v - Real.exp u ≤ Real.exp R_exp * (v - u) := by
        intro u v huv hvR
        have h1 := Real.add_one_le_exp (u - v)
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos v).le
        rw [mul_add, mul_one, ← Real.exp_add, show v + (u - v) = u by ring] at h2
        have h3 : Real.exp v - Real.exp u ≤ Real.exp v * (v - u) := by linarith
        exact h3.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hvR) (sub_nonneg.mpr huv))
      rcases le_total E₁ E₂ with hle | hle
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)),
          abs_sub_comm (E₁ : ℝ), abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hmvt hle hE₂_le
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)),
          abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hmvt hle hE₁_le
    -- Bound `|E₁ - E₂| ≤ 2 * |r| * ∫_{b₀}^t ∫_{a₀}^s |g₁ - g₂|`.
    have hcont_diff : ContinuousOn (Function.uncurry fun a b ↦ g₁ a b - g₂ a b)
        (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁) := hg₁_cont.sub hg₂_cont
    have hcont_abs : ContinuousOn (Function.uncurry fun a b ↦ |g₁ a b - g₂ a b|)
        (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁) := continuous_abs.comp_continuousOn hcont_diff
    have hF_cont : ∀ (G : ℝ → ℝ → ℝ),
        ContinuousOn (Function.uncurry G) (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁) →
        ContinuousOn (fun b ↦ ∫ a in a₀..s, G a b) (Set.Icc b₀ t) := by
      intro G hG
      have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG
      rw [Metric.continuousOn_iff]
      intro b hb_m η hη
      by_cases hsa : a₀ = s
      · refine ⟨1, zero_lt_one, fun b' _ _ ↦ ?_⟩; simp [hsa, hη]
      · have hlen : 0 < |s - a₀| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hsa))
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨δ, hδ_pos, hδ⟩ := huc (η / (2 * |s - a₀|)) (div_pos hη (by positivity))
        refine ⟨δ, hδ_pos, fun b' hb' hbb' ↦ ?_⟩
        rw [Real.dist_eq]
        have hi1 : IntervalIntegrable (fun a ↦ G a b') volume a₀ s :=
          (hG.comp (continuousOn_id.prodMk continuousOn_const)
            fun a ha_m ↦ ⟨by rw [Set.uIcc_of_le hs.1] at ha_m; exact ⟨ha_m.1, ha_m.2.trans hs.2⟩,
              ⟨hb'.1, hb'.2.trans ht.2⟩⟩).intervalIntegrable
        have hi2 : IntervalIntegrable (fun a ↦ G a b) volume a₀ s :=
          (hG.comp (continuousOn_id.prodMk continuousOn_const)
            fun a ha_m ↦ ⟨by rw [Set.uIcc_of_le hs.1] at ha_m; exact ⟨ha_m.1, ha_m.2.trans hs.2⟩,
              ⟨hb_m.1, hb_m.2.trans ht.2⟩⟩).intervalIntegrable
        rw [← intervalIntegral.integral_sub hi1 hi2]
        have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := η / (2 * |s - a₀|))
          fun a ha_m ↦ by
            rw [Real.norm_eq_abs]
            rw [Set.uIoc_of_le hs.1] at ha_m
            have hd := (hδ (a, b') ⟨⟨ha_m.1.le, ha_m.2.trans hs.2⟩, ⟨hb'.1, hb'.2.trans ht.2⟩⟩
              (a, b) ⟨⟨ha_m.1.le, ha_m.2.trans hs.2⟩, ⟨hb_m.1, hb_m.2.trans ht.2⟩⟩
              (by simpa [Prod.dist_eq] using hbb')).le
            rwa [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq] at hd
        rw [Real.norm_eq_abs] at hn
        have hm : η / (2 * |s - a₀|) * |s - a₀| = η / 2 := by field_simp [hlen.ne']
        linarith
    have hint_diff : |E₁ - E₂| ≤ 2 * |r| * ∫ b in b₀..t, ∫ a in a₀..s, |g₁ a b - g₂ a b| := by
      dsimp only [E₁, E₂]
      rw [← mul_sub, abs_mul, abs_mul, Nat.abs_ofNat,
        ← intervalIntegral.integral_sub
          (ContinuousOn.intervalIntegrable_of_Icc ht.1 (hF_cont g₁ hg₁_cont))
          (ContinuousOn.intervalIntegrable_of_Icc ht.1 (hF_cont g₂ hg₂_cont))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
      refine intervalIntegral.integral_mono_on ht.1
        (ContinuousOn.intervalIntegrable_of_Icc ht.1
          (continuous_abs.comp_continuousOn ((hF_cont g₁ hg₁_cont).sub (hF_cont g₂ hg₂_cont))))
        (ContinuousOn.intervalIntegrable_of_Icc ht.1 (hF_cont _ hcont_abs)) fun b hb_m ↦ ?_
      have hi1 : IntervalIntegrable (fun a ↦ g₁ a b) volume a₀ s :=
        ContinuousOn.intervalIntegrable_of_Icc hs.1
          (hg₁_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun a ha_m ↦ ⟨⟨ha_m.1, ha_m.2.trans hs.2⟩, ⟨hb_m.1, hb_m.2.trans ht.2⟩⟩)
      have hi2 : IntervalIntegrable (fun a ↦ g₂ a b) volume a₀ s :=
        ContinuousOn.intervalIntegrable_of_Icc hs.1
          (hg₂_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun a ha_m ↦ ⟨⟨ha_m.1, ha_m.2.trans hs.2⟩, ⟨hb_m.1, hb_m.2.trans ht.2⟩⟩)
      rw [← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.abs_integral_le_integral_abs hs.1
    have hdiff_g : g₁ s t - g₂ s t = pref * (Real.exp E₁ - Real.exp E₂) := by
      rw [he1, he2]; dsimp [pref, E₁, E₂]; ring
    have hint_abs_nn : 0 ≤ ∫ b in b₀..t, ∫ a in a₀..s, |g₁ a b - g₂ a b| :=
      intervalIntegral.integral_nonneg ht.1 fun b _ ↦
        intervalIntegral.integral_nonneg hs.1 fun a _ ↦ abs_nonneg _
    rw [hdiff_g, abs_mul, abs_of_nonneg hpref_nn]
    calc pref * |Real.exp E₁ - Real.exp E₂|
        ≤ (C ^ 2 / c) * (Real.exp R_exp * |E₁ - E₂|) :=
          mul_le_mul hpref_ub hexp_lip (abs_nonneg _) (by positivity)
      _ ≤ (C ^ 2 / c) * (Real.exp R_exp *
            (2 * |r| * ∫ b in b₀..t, ∫ a in a₀..s, |g₁ a b - g₂ a b|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_diff (Real.exp_pos _).le)
            (by positivity)
      _ = C₁ * ∫ b in b₀..t, ∫ a in a₀..s, |g₁ a b - g₂ a b| := by dsimp [C₁]; ring
  -- Iterate `n` times to obtain `|g₁ s t - g₂ s t| ≤ (2 * C) * (L * (s - a₀)) ^ n / n!`.
  let L := C₁ * (b₁ - b₀)
  have hL_nn : 0 ≤ L := mul_nonneg hC₁_nn (sub_nonneg.mpr hb)
  have hcont_abs : ContinuousOn (Function.uncurry fun a b ↦ |g₁ a b - g₂ a b|)
      (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁) := continuous_abs.comp_continuousOn (hg₁_cont.sub hg₂_cont)
  have hiter : ∀ (n : ℕ), ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁,
      |g₁ s t - g₂ s t| ≤ (2 * C) * (L * (s - a₀)) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro s hs t ht
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
      have h1 := hg₁_bd s hs t ht; have h2 := hg₂_bd s hs t ht
      rw [abs_le]
      exact ⟨by linarith [hc.trans_le h1.1, h2.2], by linarith [h1.2, hc.trans_le h2.1]⟩
    | succ n ih =>
      intro s hs t ht
      -- Continuous inner integral of `|g₁ - g₂|`.
      have hF_abs_cont : ContinuousOn (fun b ↦ ∫ a in a₀..s, |g₁ a b - g₂ a b|) (Set.Icc b₀ t) := by
        have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont_abs
        rw [Metric.continuousOn_iff]
        intro b hb_m η hη
        by_cases hsa : a₀ = s
        · refine ⟨1, zero_lt_one, fun b' _ _ ↦ ?_⟩; simp [hsa, hη]
        · have hlen : 0 < |s - a₀| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hsa))
          rw [Metric.uniformContinuousOn_iff] at huc
          obtain ⟨δ, hδ_pos, hδ⟩ := huc (η / (2 * |s - a₀|)) (div_pos hη (by positivity))
          refine ⟨δ, hδ_pos, fun b' hb' hbb' ↦ ?_⟩
          rw [Real.dist_eq]
          have hi1 : IntervalIntegrable (fun a ↦ |g₁ a b' - g₂ a b'|) volume a₀ s :=
            ContinuousOn.intervalIntegrable_of_Icc hs.1
              (hcont_abs.comp (continuousOn_id.prodMk continuousOn_const)
                fun a ha_m ↦ ⟨⟨ha_m.1, ha_m.2.trans hs.2⟩, ⟨hb'.1, hb'.2.trans ht.2⟩⟩)
          have hi2 : IntervalIntegrable (fun a ↦ |g₁ a b - g₂ a b|) volume a₀ s :=
            ContinuousOn.intervalIntegrable_of_Icc hs.1
              (hcont_abs.comp (continuousOn_id.prodMk continuousOn_const)
                fun a ha_m ↦ ⟨⟨ha_m.1, ha_m.2.trans hs.2⟩, ⟨hb_m.1, hb_m.2.trans ht.2⟩⟩)
          rw [← intervalIntegral.integral_sub hi1 hi2]
          have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := η / (2 * |s - a₀|))
            fun a ha_m ↦ by
              rw [Real.norm_eq_abs]
              rw [Set.uIoc_of_le hs.1] at ha_m
              have hd := (hδ (a, b') ⟨⟨ha_m.1.le, ha_m.2.trans hs.2⟩, ⟨hb'.1, hb'.2.trans ht.2⟩⟩
                (a, b) ⟨⟨ha_m.1.le, ha_m.2.trans hs.2⟩, ⟨hb_m.1, hb_m.2.trans ht.2⟩⟩
                (by simpa [Prod.dist_eq] using hbb')).le
              rwa [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq] at hd
          rw [Real.norm_eq_abs] at hn
          have hm : η / (2 * |s - a₀|) * |s - a₀| = η / 2 := by field_simp [hlen.ne']
          linarith
      have h_in_ub : ∀ b ∈ Set.Icc b₀ t,
          (∫ a in a₀..s, |g₁ a b - g₂ a b|) ≤
            ((2 * C) * L ^ n / (n.factorial : ℝ)) * ((s - a₀) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
        intro b hb_m
        have hi_lhs : IntervalIntegrable (fun a ↦ |g₁ a b - g₂ a b|) volume a₀ s :=
          ContinuousOn.intervalIntegrable_of_Icc hs.1
            (hcont_abs.comp (continuousOn_id.prodMk continuousOn_const)
              fun a ha_m ↦ ⟨⟨ha_m.1, ha_m.2.trans hs.2⟩, ⟨hb_m.1, hb_m.2.trans ht.2⟩⟩)
        have hi_rhs : IntervalIntegrable
            (fun a ↦ ((2 * C) * L ^ n / (n.factorial : ℝ)) * (a - a₀) ^ n) volume a₀ s :=
          (((continuous_id.sub continuous_const).pow n).const_mul _).intervalIntegrable _ _
        have hmono := intervalIntegral.integral_mono_on hs.1 hi_lhs hi_rhs fun a ha_m ↦ by
          have h := ih a ⟨ha_m.1, ha_m.2.trans hs.2⟩ b ⟨hb_m.1, hb_m.2.trans ht.2⟩
          rw [mul_pow] at h
          exact h.trans_eq (by ring)
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ n) a₀, sub_self, integral_pow,
          zero_pow (Nat.succ_ne_zero n), sub_zero] at hmono
        exact_mod_cast hmono
      let K_in := ((2 * C) * L ^ n / (n.factorial : ℝ)) * ((s - a₀) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
      have hK_nn : 0 ≤ K_in := by
        dsimp only [K_in]
        have hs_nn : 0 ≤ s - a₀ := sub_nonneg.mpr hs.1
        positivity
      have h_out_ub : (∫ b in b₀..t, ∫ a in a₀..s, |g₁ a b - g₂ a b|) ≤ K_in * (b₁ - b₀) := by
        have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.1
          (ContinuousOn.intervalIntegrable_of_Icc ht.1 hF_abs_cont) intervalIntegrable_const h_in_ub
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
        exact hmono.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 b₀) hK_nn)
      calc |g₁ s t - g₂ s t|
          ≤ C₁ * ∫ b in b₀..t, ∫ a in a₀..s, |g₁ a b - g₂ a b| := hstep s hs t ht
        _ ≤ C₁ * (K_in * (b₁ - b₀)) := mul_le_mul_of_nonneg_left h_out_ub hC₁_nn
        _ = (2 * C) * (L * (s - a₀)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
            dsimp only [K_in, L]
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
            have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
            repeat rw [pow_succ]
            repeat rw [mul_pow]
            field_simp [hn_ne, hn1_ne]
  -- Send `n → ∞` using `(Real.summable_pow_div_factorial _).tendsto_atTop_zero`.
  intro s hs t ht
  have htend : Tendsto (fun n : ℕ ↦ (2 * C) * ((L * (s - a₀)) ^ n / (n.factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using (Real.summable_pow_div_factorial (L * (s - a₀))).tendsto_atTop_zero.const_mul
      (2 * C)
  have hle0 : |g₁ s t - g₂ s t| ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall fun n ↦ by
      simpa only [mul_div_assoc] using hiter n s hs t ht)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- **Step 1 & Explicit Cell Formula (`eq_x21`, `6v_perm4.tex:728`) for `r < 0`**:
when `r < 0`, `g` on `[a₀, a₁] × [b₀, b₁]` equals
`(g(s, b₀) * g(a₀, t) / g(a₀, b₀)) *`
`(1 - (r / g(a₀, b₀)) * (∫_{a₀}^s g(ξ, b₀)) * (∫_{b₀}^t g(a₀, η))) ^ (-2)`,
where the denominator `1 - (r / g₀) A(s) B(t)` is `≥ 1` everywhere on `[a₀, a₁] × [b₀, b₁]`. -/
theorem cell_explicit_formula_of_neg {a₀ a₁ b₀ b₁ r c C : ℝ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hr : r < 0) (hc : 0 < c) {g : ℝ → ℝ → ℝ}
    (hg_cont : ContinuousOn (Function.uncurry g) (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁))
    (hg_bd : ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁, c ≤ g s t ∧ g s t ≤ C)
    (heq : ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁,
      g s t * g a₀ b₀ = g a₀ t * g s b₀ *
        Real.exp (2 * r * ∫ b in b₀..t, ∫ a in a₀..s, g a b)) :
    let g₀ := g a₀ b₀
    let A := fun s ↦ ∫ ξ in a₀..s, g ξ b₀
    let B := fun t ↦ ∫ η in b₀..t, g a₀ η
    ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁,
      1 ≤ 1 - (r / g₀) * A s * B t ∧
        g s t = (g s b₀ * g a₀ t / g₀) / (1 - (r / g₀) * A s * B t) ^ 2 := by
  intro g₀ A B
  have hg₀_pos : 0 < g₀ := hc.trans_le (hg_bd a₀ ⟨le_rfl, ha⟩ b₀ ⟨le_rfl, hb⟩).1
  have hbot_cont : ContinuousOn (fun ξ ↦ g ξ b₀) (Set.Icc a₀ a₁) :=
    hg_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun ξ hξ ↦ ⟨hξ, ⟨le_rfl, hb⟩⟩
  have hleft_cont : ContinuousOn (fun η ↦ g a₀ η) (Set.Icc b₀ b₁) :=
    hg_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun η hη ↦ ⟨⟨le_rfl, ha⟩, hη⟩
  have hA_nn : ∀ s ∈ Set.Icc a₀ a₁, 0 ≤ A s := fun s hs ↦
    intervalIntegral.integral_nonneg hs.1 fun ξ hξ ↦
      (hc.trans_le (hg_bd ξ ⟨hξ.1, hξ.2.trans hs.2⟩ b₀ ⟨le_rfl, hb⟩).1).le
  have hB_nn : ∀ t ∈ Set.Icc b₀ b₁, 0 ≤ B t := fun t ht ↦
    intervalIntegral.integral_nonneg ht.1 fun η hη ↦
      (hc.trans_le (hg_bd a₀ ⟨le_rfl, ha⟩ η ⟨hη.1, hη.2.trans ht.2⟩).1).le
  have hden_ge1 : ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁,
      1 ≤ 1 - (r / g₀) * A s * B t := by
    intro s hs t ht
    have hneg_prod : (r / g₀) * A s * B t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hr.le hg₀_pos.le)
          (hA_nn s hs)) (hB_nn t ht)
    linarith
  -- Continuous extension of `g(ξ, b₀)` and `g(a₀, η)` via clamping to `[a₀, a₁]` and `[b₀, b₁]`,
  -- so `A_cl` and `B_cl` are globally `C¹` and agree with `A, B` on `[a₀, a₁]`, `[b₀, b₁]`!
  let clamp_x : ℝ → ℝ := fun s ↦ max a₀ (min a₁ s)
  let clamp_y : ℝ → ℝ := fun t ↦ max b₀ (min b₁ t)
  have hcx_mem : ∀ s : ℝ, clamp_x s ∈ Set.Icc a₀ a₁ := fun s ↦
    ⟨le_max_left _ _, max_le ha (min_le_left _ _)⟩
  have hcy_mem : ∀ t : ℝ, clamp_y t ∈ Set.Icc b₀ b₁ := fun t ↦
    ⟨le_max_left _ _, max_le hb (min_le_left _ _)⟩
  have hcx_id : ∀ {s : ℝ}, s ∈ Set.Icc a₀ a₁ → clamp_x s = s := fun hs ↦
    (max_eq_right (le_min ha hs.1)).trans (min_eq_right hs.2)
  have hcy_id : ∀ {t : ℝ}, t ∈ Set.Icc b₀ b₁ → clamp_y t = t := fun ht ↦
    (max_eq_right (le_min hb ht.1)).trans (min_eq_right ht.2)
  let g_bot : ℝ → ℝ := fun s ↦ g (clamp_x s) b₀
  let g_left : ℝ → ℝ := fun t ↦ g a₀ (clamp_y t)
  have hg_bot_cont : Continuous g_bot :=
    hbot_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hcx_mem
  have hg_left_cont : Continuous g_left :=
    hleft_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hcy_mem
  let A_cl : ℝ → ℝ := fun s ↦ ∫ ξ in a₀..s, g_bot ξ
  let B_cl : ℝ → ℝ := fun t ↦ ∫ η in b₀..t, g_left η
  have hA_eq : ∀ {s : ℝ}, s ∈ Set.Icc a₀ a₁ → A_cl s = A s := fun {s} hs ↦ by
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hξ
    dsimp [g_bot]; rw [hcx_id ⟨hξ.1, hξ.2.trans hs.2⟩]
  have hB_eq : ∀ {t : ℝ}, t ∈ Set.Icc b₀ b₁ → B_cl t = B t := fun {t} ht ↦ by
    refine intervalIntegral.integral_congr fun η hη ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hη
    dsimp [g_left]; rw [hcy_id ⟨hη.1, hη.2.trans ht.2⟩]
  have hA_deriv : ∀ s : ℝ, HasDerivAt A_cl (g_bot s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hg_bot_cont.intervalIntegrable _ _)
      (hg_bot_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hg_bot_cont.continuousAt
  have hB_deriv : ∀ t : ℝ, HasDerivAt B_cl (g_left t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_left_cont.intervalIntegrable _ _)
      (hg_left_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_left_cont.continuousAt
  -- Candidate `G(s, t)` on `[a₀, a₁] × [b₀, b₁]`: verify `G` satisfies `eq_rectangle_condition_3`
  -- and apply `eq_of_cell_integral_eq`!
  let G : ℝ → ℝ → ℝ := fun s t ↦
    (g_bot s * g_left t / g₀) / (1 - (r / g₀) * A_cl s * B_cl t) ^ 2
  have hden_cl_ge1 : ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁,
      1 ≤ 1 - (r / g₀) * A_cl s * B_cl t := by
    intro s hs t ht; rw [hA_eq hs, hB_eq ht]; exact hden_ge1 s hs t ht
  have hA_c : Continuous A_cl := continuous_iff_continuousAt.mpr fun s ↦ (hA_deriv s).continuousAt
  have hB_c : Continuous B_cl := continuous_iff_continuousAt.mpr fun t ↦ (hB_deriv t).continuousAt
  have hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁) := by
    have hnum_c : Continuous (fun p : ℝ × ℝ ↦ g_bot p.1 * g_left p.2 / g₀) :=
      ((hg_bot_cont.comp continuous_fst).mul (hg_left_cont.comp continuous_snd)).div_const g₀
    have hden_c : Continuous (fun p : ℝ × ℝ ↦ (1 - (r / g₀) * A_cl p.1 * B_cl p.2) ^ 2) :=
      (continuous_const.sub ((continuous_const.mul (hA_c.comp continuous_fst)).mul
        (hB_c.comp continuous_snd))).pow 2
    exact hnum_c.continuousOn.div hden_c.continuousOn fun p hp ↦
      pow_ne_zero 2 (zero_lt_one.trans_le (hden_cl_ge1 p.1 hp.1 p.2 hp.2)).ne'
  -- Compute `∫_{b₀}^t ∫_{a₀}^s G a b da db = -(1 / r) * log (1 - (r / g₀) * A s * B t)` via FTC!
  have hG_int_val : ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁,
      (∫ b in b₀..t, ∫ a in a₀..s, G a b) =
        -(1 / r) * Real.log (1 - (r / g₀) * A s * B t) := by
    intro s hs t ht
    have hinner : ∀ b ∈ Set.Icc b₀ t,
        (∫ a in a₀..s, G a b) =
          (g_left b * A s / g₀) / (1 - (r / g₀) * A s * B_cl b) := by
      intro b hb_m
      have hb_cc : b ∈ Set.Icc b₀ b₁ := ⟨hb_m.1, hb_m.2.trans ht.2⟩
      by_cases hB0 : B_cl b = 0
      · have hG_simp : ∀ a ∈ Set.uIcc a₀ s, G a b = (g_left b / g₀) * g_bot a := by
          intro a _; dsimp [G]; rw [hB0]; ring
        rw [intervalIntegral.integral_congr hG_simp, intervalIntegral.integral_const_mul,
          show ∫ a in a₀..s, g_bot a = A_cl s from rfl, hA_eq hs, hB0]
        ring
      · -- Antiderivative `a ↦ (g_left b / (r * B_cl b)) / (1 - (r / g₀) * A_cl a * B_cl b)`.
        let P : ℝ → ℝ := fun a ↦
          (g_left b / (r * B_cl b)) / (1 - (r / g₀) * A_cl a * B_cl b)
        have hP_cont : ContinuousOn P (Set.Icc a₀ s) :=
          continuousOn_const.div
            (continuousOn_const.sub ((continuousOn_const.mul
              (fun a _ ↦ (hA_deriv a).continuousAt.continuousWithinAt)).mul continuousOn_const))
            fun a ha_m ↦ (zero_lt_one.trans_le
              (hden_cl_ge1 a ⟨ha_m.1, ha_m.2.trans hs.2⟩ b hb_cc)).ne'
        have hP_deriv : ∀ a ∈ Set.Ioo a₀ s, HasDerivAt P (G a b) a := by
          intro a ha_m
          have hden_ne : 1 - (r / g₀) * A_cl a * B_cl b ≠ 0 :=
            (zero_lt_one.trans_le
              (hden_cl_ge1 a ⟨ha_m.1.le, ha_m.2.le.trans hs.2⟩ b hb_cc)).ne'
          have hd_den : HasDerivAt (fun x ↦ 1 - (r / g₀) * A_cl x * B_cl b)
              (-((r / g₀) * g_bot a * B_cl b)) a := by
            have h1 := ((hA_deriv a).const_mul (r / g₀)).mul_const (B_cl b)
            exact h1.const_sub 1
          have hd_P := (hasDerivAt_const a (g_left b / (r * B_cl b))).div hd_den hden_ne
          convert hd_P using 1
          dsimp only [G]
          field_simp [hr.ne, hB0, hg₀_pos.ne', hden_ne]; ring
        have hG_ii : IntervalIntegrable (fun a ↦ G a b) volume a₀ s :=
          ContinuousOn.intervalIntegrable_of_Icc hs.1
            (hG_cont.comp (continuousOn_id.prodMk continuousOn_const)
              fun a ha_m ↦ ⟨⟨ha_m.1, ha_m.2.trans hs.2⟩, hb_cc⟩)
        rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1 hP_cont
          (fun a ha_m ↦ (hP_deriv a ha_m).hasDerivWithinAt) hG_ii]
        have hA0 : A_cl a₀ = 0 := intervalIntegral.integral_same
        dsimp only [P]
        rw [hA0, hA_eq hs, mul_zero, zero_mul, sub_zero, div_one]
        have hden_s : 1 - (r / g₀) * A s * B_cl b ≠ 0 :=
          (zero_lt_one.trans_le (hA_eq hs ▸ hden_cl_ge1 s hs b hb_cc)).ne'
        have halg : ∀ (q d : ℝ), d ≠ 0 → q / d - q = q * (1 - d) / d := fun q d hd ↦ by
          field_simp [hd]
        rw [halg _ _ hden_s]
        congr 1
        field_simp [hr.ne, hB0, hg₀_pos.ne']; ring
    have hcongr_out : (∫ b in b₀..t, ∫ a in a₀..s, G a b) =
        ∫ b in b₀..t, (g_left b * A s / g₀) / (1 - (r / g₀) * A s * B_cl b) :=
      intervalIntegral.integral_congr fun b hb_m ↦ by
        rw [Set.uIcc_of_le ht.1] at hb_m
        exact hinner b hb_m
    rw [hcongr_out]
    -- Outer integral via FTC on `Q(b) := -(1 / r) * Real.log (1 - (r / g₀) * A s * B_cl b)`.
    let Q : ℝ → ℝ := fun b ↦ -(1 / r) * Real.log (1 - (r / g₀) * A s * B_cl b)
    have hQ_cont : ContinuousOn Q (Set.Icc b₀ t) :=
      continuousOn_const.mul ((ContinuousOn.log
        (continuousOn_const.sub (continuousOn_const.mul hB_c.continuousOn))
        fun b hb_m ↦ (zero_lt_one.trans_le
          (hA_eq hs ▸ hden_cl_ge1 s hs b ⟨hb_m.1, hb_m.2.trans ht.2⟩)).ne'))
    have hQ_deriv : ∀ b ∈ Set.Ioo b₀ t,
        HasDerivAt Q ((g_left b * A s / g₀) / (1 - (r / g₀) * A s * B_cl b)) b := by
      intro b hb_m
      have hden_pos : 0 < 1 - (r / g₀) * A s * B_cl b :=
        zero_lt_one.trans_le (hA_eq hs ▸ hden_cl_ge1 s hs b ⟨hb_m.1.le, hb_m.2.le.trans ht.2⟩)
      have hd_in : HasDerivAt (fun y ↦ 1 - (r / g₀) * A s * B_cl y)
          (-((r / g₀) * A s * g_left b)) b :=
        ((hB_deriv b).const_mul ((r / g₀) * A s)).const_sub 1
      have hd_Q := (hd_in.log hden_pos.ne').const_mul (-(1 / r))
      convert hd_Q using 1
      field_simp [hr.ne, hg₀_pos.ne', hden_pos.ne']
    have hout_ii : IntervalIntegrable
        (fun b ↦ (g_left b * A s / g₀) / (1 - (r / g₀) * A s * B_cl b)) volume b₀ t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.1
        (((hg_left_cont.continuousOn.mul continuousOn_const).div_const g₀).div
          (continuousOn_const.sub (continuousOn_const.mul hB_c.continuousOn))
          fun b hb_m ↦ (zero_lt_one.trans_le
            (hA_eq hs ▸ hden_cl_ge1 s hs b ⟨hb_m.1, hb_m.2.trans ht.2⟩)).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hQ_cont
      (fun b hb_m ↦ (hQ_deriv b hb_m).hasDerivWithinAt) hout_ii]
    have hB0 : B_cl b₀ = 0 := intervalIntegral.integral_same
    dsimp only [Q]
    rw [hB0, hB_eq ht, mul_zero, sub_zero, Real.log_one, mul_zero, sub_zero]
  -- Verify positive bounds and `eq_rectangle_condition_3` for `G`, then invoke uniqueness.
  have hC_pos : 0 < C := hc.trans_le ((hg_bd a₀ ⟨le_rfl, ha⟩ b₀ ⟨le_rfl, hb⟩).1.trans
    (hg_bd a₀ ⟨le_rfl, ha⟩ b₀ ⟨le_rfl, hb⟩).2)
  let M_den := 1 - (r / g₀) * (C * (a₁ - a₀)) * (C * (b₁ - b₀))
  have hM_den_pos : 1 ≤ M_den := by
    dsimp only [M_den]
    have hp : (r / g₀) * (C * (a₁ - a₀)) * (C * (b₁ - b₀)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hr.le hg₀_pos.le)
          (mul_nonneg hC_pos.le (sub_nonneg.mpr ha)))
        (mul_nonneg hC_pos.le (sub_nonneg.mpr hb))
    linarith
  let c_min := min c (c ^ 2 / (C * M_den ^ 2))
  let C_max := max C (C ^ 2 / c)
  have hc_min_pos : 0 < c_min := lt_min hc (div_pos (pow_pos hc 2)
    (mul_pos hC_pos (pow_pos (zero_lt_one.trans_le hM_den_pos) 2)))
  have hG_bd : ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁,
      c_min ≤ G s t ∧ G s t ≤ C_max := by
    intro s hs t ht
    dsimp only [G, g_bot, g_left]
    rw [hcx_id hs, hcy_id ht, hA_eq hs, hB_eq ht]
    have h1 := hg_bd s hs b₀ ⟨le_rfl, hb⟩
    have h2 := hg_bd a₀ ⟨le_rfl, ha⟩ t ht
    have h3 := hg_bd a₀ ⟨le_rfl, ha⟩ b₀ ⟨le_rfl, hb⟩
    have hd_lo := hden_ge1 s hs t ht
    have hA_ub : A s ≤ C * (a₁ - a₀) := by
      have h_int : |A s| ≤ C * |s - a₀| := by
        have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun ξ hξ ↦ by
          rw [Real.norm_eq_abs]
          rw [Set.uIoc_of_le hs.1] at hξ
          have hb_ξ := hg_bd ξ ⟨hξ.1.le, hξ.2.trans hs.2⟩ b₀ ⟨le_rfl, hb⟩
          rw [abs_of_pos (hc.trans_le hb_ξ.1)]; exact hb_ξ.2
        rwa [Real.norm_eq_abs] at hn
      rw [abs_of_nonneg (hA_nn s hs), abs_of_nonneg (sub_nonneg.mpr hs.1)] at h_int
      exact h_int.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a₀) hC_pos.le)
    have hB_ub : B t ≤ C * (b₁ - b₀) := by
      have h_int : |B t| ≤ C * |t - b₀| := by
        have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun η hη ↦ by
          rw [Real.norm_eq_abs]
          rw [Set.uIoc_of_le ht.1] at hη
          have hb_η := hg_bd a₀ ⟨le_rfl, ha⟩ η ⟨hη.1.le, hη.2.trans ht.2⟩
          rw [abs_of_pos (hc.trans_le hb_η.1)]; exact hb_η.2
        rwa [Real.norm_eq_abs] at hn
      rw [abs_of_nonneg (hB_nn t ht), abs_of_nonneg (sub_nonneg.mpr ht.1)] at h_int
      exact h_int.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 b₀) hC_pos.le)
    have hd_hi : 1 - (r / g₀) * A s * B t ≤ M_den := by
      dsimp only [M_den]
      have hprod_le : A s * B t ≤ (C * (a₁ - a₀)) * (C * (b₁ - b₀)) :=
        mul_le_mul hA_ub hB_ub (hB_nn t ht) (mul_nonneg hC_pos.le (sub_nonneg.mpr ha))
      have hnr : 0 ≤ -(r / g₀) := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hr.le hg₀_pos.le)
      have hm := mul_le_mul_of_nonneg_left hprod_le hnr
      linarith
    have hnum_lo : c ^ 2 / C ≤ g s b₀ * g a₀ t / g₀ := by
      rw [sq]
      exact (div_le_div_of_nonneg_left (mul_nonneg hc.le hc.le) hg₀_pos h3.2).trans
        (div_le_div_of_nonneg_right (mul_le_mul h1.1 h2.1 hc.le (hc.trans_le h1.1).le) hg₀_pos.le)
    have hnum_hi : g s b₀ * g a₀ t / g₀ ≤ C ^ 2 / c := by
      rw [sq]
      exact (div_le_div_of_nonneg_right (mul_le_mul h1.2 h2.2 (hc.trans_le h2.1).le
        hC_pos.le) hg₀_pos.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg hC_pos.le hC_pos.le) hc h3.1)
    constructor
    · calc c_min
          ≤ c ^ 2 / (C * M_den ^ 2) := min_le_right c _
        _ ≤ c ^ 2 / (C * (1 - (r / g₀) * A s * B t) ^ 2) :=
            div_le_div_of_nonneg_left (pow_nonneg hc.le 2)
              (mul_pos hC_pos (pow_pos (zero_lt_one.trans_le hd_lo) 2))
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hd_lo) hd_hi 2)
                hC_pos.le)
        _ = (c ^ 2 / C) / (1 - (r / g₀) * A s * B t) ^ 2 := (div_div _ _ _).symm
        _ ≤ (g s b₀ * g a₀ t / g₀) / (1 - (r / g₀) * A s * B t) ^ 2 :=
            div_le_div_of_nonneg_right hnum_lo (sq_nonneg _)
    · refine (div_le_self (div_nonneg (mul_nonneg (hc.trans_le h1.1).le (hc.trans_le h2.1).le)
        hg₀_pos.le) (one_le_pow₀ hd_lo)).trans (hnum_hi.trans (le_max_right C _))
  have hg_bd' : ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁,
      c_min ≤ g s t ∧ g s t ≤ C_max := fun s hs t ht ↦
    ⟨(min_le_left _ _).trans (hg_bd s hs t ht).1, (hg_bd s hs t ht).2.trans (le_max_left _ _)⟩
  have hG_bot : ∀ s ∈ Set.Icc a₀ a₁, g s b₀ = G s b₀ := by
    intro s hs
    dsimp only [G, g_bot, g_left]
    rw [hcx_id hs, hcy_id ⟨le_rfl, hb⟩, show B_cl b₀ = 0 from intervalIntegral.integral_same]
    field_simp [hg₀_pos.ne']
    dsimp only [g₀]; ring
  have hG_left : ∀ t ∈ Set.Icc b₀ b₁, g a₀ t = G a₀ t := by
    intro t ht
    dsimp only [G, g_bot, g_left]
    rw [hcx_id ⟨le_rfl, ha⟩, hcy_id ht, show A_cl a₀ = 0 from intervalIntegral.integral_same]
    field_simp [hg₀_pos.ne']
    dsimp only [g₀]; ring
  have hG_eq : ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁,
      G s t * G a₀ b₀ = G a₀ t * G s b₀ *
        Real.exp (2 * r * ∫ b in b₀..t, ∫ a in a₀..s, G a b) := by
    intro s hs t ht
    rw [← hG_bot a₀ ⟨le_rfl, ha⟩, ← hG_left t ht, ← hG_bot s hs, hG_int_val s hs t ht]
    have hpos : 0 < 1 - (r / g₀) * A s * B t := zero_lt_one.trans_le (hden_ge1 s hs t ht)
    have hexp_sq : Real.exp (2 * r * (-(1 / r) * Real.log (1 - (r / g₀) * A s * B t))) =
        1 / (1 - (r / g₀) * A s * B t) ^ 2 := by
      have h1 : 2 * r * (-(1 / r) * Real.log (1 - (r / g₀) * A s * B t)) =
          -(2 * Real.log (1 - (r / g₀) * A s * B t)) := by field_simp [hr.ne]
      rw [h1, Real.exp_neg, show (2 : ℝ) * Real.log (1 - (r / g₀) * A s * B t) =
        ((2 : ℕ) : ℝ) * Real.log (1 - (r / g₀) * A s * B t) by norm_num,
        Real.exp_nat_mul, Real.exp_log hpos, one_div]
    rw [hexp_sq]
    dsimp only [G, g_bot, g_left]
    rw [hcx_id hs, hcy_id ht, hA_eq hs, hB_eq ht]
    field_simp [hg₀_pos.ne', hpos.ne']
    dsimp only [g₀]
  have hsame := eq_of_cell_integral_eq ha hb hc_min_pos hg_cont hG_cont hg_bd' hG_bd hG_bot hG_left
    heq hG_eq
  intro s hs t ht
  refine ⟨hden_ge1 s hs t ht, ?_⟩
  rw [hsame s hs t ht]
  dsimp only [G, g_bot, g_left]
  rw [hcx_id hs, hcy_id ht, hA_eq hs, hB_eq ht]

/-- **Explicit Cell Formula (`eq_x21` reflected, `6v_perm4.tex:705, 728`) for `r > 0`**:
when `r > 0`, reflecting horizontally `s ↦ a₀ + a₁ - s` flips `r ↦ -r` and anchors at `(a₁, b₀)`,
giving `1 + (r / g(a₁, b₀)) * (∫_s^{a₁} g(ξ, b₀)) * (∫_{b₀}^t g(a₁, η)) ≥ 1` everywhere on
`[a₀, a₁] × [b₀, b₁]`. -/
theorem cell_explicit_formula_of_pos {a₀ a₁ b₀ b₁ r c C : ℝ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hr : 0 < r) (hc : 0 < c) {g : ℝ → ℝ → ℝ}
    (hg_cont : ContinuousOn (Function.uncurry g) (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁))
    (hg_bd : ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁, c ≤ g s t ∧ g s t ≤ C)
    (heq : ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁,
      g s t * g a₀ b₀ = g a₀ t * g s b₀ *
        Real.exp (2 * r * ∫ b in b₀..t, ∫ a in a₀..s, g a b)) :
    let g₁ := g a₁ b₀
    let A_R := fun s ↦ ∫ ξ in s..a₁, g ξ b₀
    let B_R := fun t ↦ ∫ η in b₀..t, g a₁ η
    ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁,
      1 ≤ 1 + (r / g₁) * A_R s * B_R t ∧
        g s t = (g s b₀ * g a₁ t / g₁) / (1 + (r / g₁) * A_R s * B_R t) ^ 2 := by
  intro g₁ A_R B_R
  -- Define `g_ref s t := g (a₀ + a₁ - s) t` on `[a₀, a₁] × [b₀, b₁]` with parameter `-r < 0`.
  let g_ref : ℝ → ℝ → ℝ := fun s t ↦ g (a₀ + a₁ - s) t
  have href_mem : ∀ {s : ℝ}, s ∈ Set.Icc a₀ a₁ → a₀ + a₁ - s ∈ Set.Icc a₀ a₁ :=
    fun hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hg_ref_cont : ContinuousOn (Function.uncurry g_ref) (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁) :=
    hg_cont.comp ((continuousOn_const.sub continuousOn_fst).prodMk continuousOn_snd)
      fun p hp ↦ ⟨href_mem hp.1, hp.2⟩
  have hg_ref_bd : ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁, c ≤ g_ref s t ∧ g_ref s t ≤ C :=
    fun s hs t ht ↦ hg_bd _ (href_mem hs) t ht
  have hg_ref_eq : ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁,
      g_ref s t * g_ref a₀ b₀ = g_ref a₀ t * g_ref s b₀ *
        Real.exp (2 * (-r) * ∫ b in b₀..t, ∫ a in a₀..s, g_ref a b) := by
    intro s hs t ht
    set s' := a₀ + a₁ - s
    have hs' : s' ∈ Set.Icc a₀ a₁ := href_mem hs
    have h1 := heq s' hs' t ht
    have h2 := heq a₁ ⟨ha, le_rfl⟩ t ht
    have hg00_pos : 0 < g a₀ b₀ := hc.trans_le (hg_bd a₀ ⟨le_rfl, ha⟩ b₀ ⟨le_rfl, hb⟩).1
    have hg0t_pos : 0 < g a₀ t := hc.trans_le (hg_bd a₀ ⟨le_rfl, ha⟩ t ht).1
    -- Split `∫_{a₀}^{a₁} g a b = ∫_{a₀}^{s'} g a b + ∫_{s'}^{a₁} g a b` for each `b ∈ [b₀, t]`.
    have hsplit_int : (∫ b in b₀..t, ∫ a in a₀..a₁, g a b) -
        (∫ b in b₀..t, ∫ a in a₀..s', g a b) =
        ∫ b in b₀..t, ∫ a in a₀..s, g_ref a b := by
      have hF_c : ∀ p q : ℝ, p ∈ Set.Icc a₀ a₁ → q ∈ Set.Icc a₀ a₁ →
          ContinuousOn (fun b ↦ ∫ a in p..q, g a b) (Set.Icc b₀ t) := by
        intro p q hp hq
        have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg_cont
        rw [Metric.continuousOn_iff]
        intro b hb_m η hη
        by_cases hpq : p = q
        · refine ⟨1, zero_lt_one, fun b' _ _ ↦ ?_⟩; simp [hpq, hη]
        · have hlen : 0 < |q - p| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hpq))
          rw [Metric.uniformContinuousOn_iff] at huc
          obtain ⟨δ, hδ_pos, hδ⟩ := huc (η / (2 * |q - p|)) (div_pos hη (by positivity))
          refine ⟨δ, hδ_pos, fun b' hb' hbb' ↦ ?_⟩
          rw [Real.dist_eq]
          have hi1 : IntervalIntegrable (fun a ↦ g a b') volume p q :=
            ContinuousOn.intervalIntegrable
              (hg_cont.comp (continuousOn_id.prodMk continuousOn_const)
                fun a ha_m ↦ ⟨Set.uIcc_subset_Icc hp hq ha_m, ⟨hb'.1, hb'.2.trans ht.2⟩⟩)
          have hi2 : IntervalIntegrable (fun a ↦ g a b) volume p q :=
            ContinuousOn.intervalIntegrable
              (hg_cont.comp (continuousOn_id.prodMk continuousOn_const)
                fun a ha_m ↦ ⟨Set.uIcc_subset_Icc hp hq ha_m, ⟨hb_m.1, hb_m.2.trans ht.2⟩⟩)
          rw [← intervalIntegral.integral_sub hi1 hi2]
          have hn := intervalIntegral.norm_integral_le_of_norm_le_const (C := η / (2 * |q - p|))
            fun a ha_m ↦ by
              rw [Real.norm_eq_abs]
              have hd := (hδ (a, b') ⟨Set.uIcc_subset_Icc hp hq (Set.uIoc_subset_uIcc ha_m),
                  ⟨hb'.1, hb'.2.trans ht.2⟩⟩
                (a, b) ⟨Set.uIcc_subset_Icc hp hq (Set.uIoc_subset_uIcc ha_m),
                  ⟨hb_m.1, hb_m.2.trans ht.2⟩⟩ (by simpa [Prod.dist_eq] using hbb')).le
              rwa [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq] at hd
          rw [Real.norm_eq_abs] at hn
          have hm : η / (2 * |q - p|) * |q - p| = η / 2 := by field_simp [hlen.ne']
          linarith
      rw [← intervalIntegral.integral_sub
        (ContinuousOn.intervalIntegrable_of_Icc ht.1 (hF_c a₀ a₁ ⟨le_rfl, ha⟩ ⟨ha, le_rfl⟩))
        (ContinuousOn.intervalIntegrable_of_Icc ht.1 (hF_c a₀ s' ⟨le_rfl, ha⟩ hs'))]
      refine intervalIntegral.integral_congr fun b hb_m ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hb_m
      have hb_cc : b ∈ Set.Icc b₀ b₁ := ⟨hb_m.1, hb_m.2.trans ht.2⟩
      have hi1 : IntervalIntegrable (fun a ↦ g a b) volume a₀ s' :=
        (hg_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun a ha_m ↦ ⟨Set.uIcc_subset_Icc ⟨le_rfl, ha⟩ hs' ha_m, hb_cc⟩).intervalIntegrable
      have hi2 : IntervalIntegrable (fun a ↦ g a b) volume s' a₁ :=
        (hg_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun a ha_m ↦ ⟨Set.uIcc_subset_Icc hs' ⟨ha, le_rfl⟩ ha_m, hb_cc⟩).intervalIntegrable
      have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hsub_s : (∫ a in a₀..s, g_ref a b) = ∫ a in s'..a₁, g a b := by
        have hc := intervalIntegral.integral_comp_sub_left (fun u ↦ g u b) (a₀ + a₁) (a := a₀)
          (b := s)
        dsimp only [g_ref, s']
        rw [hc]
        congr 1; ring
      linarith
    have hexp_diff : Real.exp (2 * (-r) * ∫ b in b₀..t, ∫ a in a₀..s, g_ref a b) =
        Real.exp (2 * r * ∫ b in b₀..t, ∫ a in a₀..s', g a b) /
          Real.exp (2 * r * ∫ b in b₀..t, ∫ a in a₀..a₁, g a b) := by
      rw [← Real.exp_sub, ← hsplit_int]; congr 1; ring
    have ha₀_simp : a₀ + a₁ - a₀ = a₁ := by ring
    dsimp only [g_ref]
    rw [ha₀_simp, hexp_diff]
    have hexp2_ne : Real.exp (2 * r * ∫ b in b₀..t, ∫ a in a₀..a₁, g a b) ≠ 0 :=
      (Real.exp_pos _).ne'
    have hg1_pos : 0 < g a₁ b₀ := hc.trans_le (hg_bd a₁ ⟨ha, le_rfl⟩ b₀ ⟨le_rfl, hb⟩).1
    -- Multiply by `g a₀ b₀ * g a₀ t * exp(...)` and substitute `h1, h2`!
    have hmul : (g s' t * g a₁ b₀) * (g a₀ b₀ * g a₀ t *
          Real.exp (2 * r * ∫ b in b₀..t, ∫ a in a₀..a₁, g a b)) =
        (g a₁ t * g s' b₀ *
          (Real.exp (2 * r * ∫ b in b₀..t, ∫ a in a₀..s', g a b) /
            Real.exp (2 * r * ∫ b in b₀..t, ∫ a in a₀..a₁, g a b))) *
        (g a₀ b₀ * g a₀ t *
          Real.exp (2 * r * ∫ b in b₀..t, ∫ a in a₀..a₁, g a b)) := by
      have lhs_eq : (g s' t * g a₁ b₀) * (g a₀ b₀ * g a₀ t *
            Real.exp (2 * r * ∫ b in b₀..t, ∫ a in a₀..a₁, g a b)) =
          (g s' t * g a₀ b₀) * (g a₀ t * g a₁ b₀ *
            Real.exp (2 * r * ∫ b in b₀..t, ∫ a in a₀..a₁, g a b)) := by ring
      rw [lhs_eq, h1, ← h2]
      field_simp [hexp2_ne]
    exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hg00_pos.ne' hg0t_pos.ne') hexp2_ne) hmul
  have href_form := cell_explicit_formula_of_neg ha hb (neg_lt_zero.mpr hr) hc
    hg_ref_cont hg_ref_bd hg_ref_eq
  intro s hs t ht
  set s' := a₀ + a₁ - s
  have hs' : s' ∈ Set.Icc a₀ a₁ := href_mem hs
  obtain ⟨hlo, hval⟩ := href_form s' hs' t ht
  dsimp only at hlo hval
  have hs'_inv : a₀ + a₁ - s' = s := by dsimp [s']; ring
  have ha₀_inv : a₀ + a₁ - a₀ = a₁ := by ring
  have hA_eq : (∫ ξ in a₀..s', g_ref ξ b₀) = A_R s := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ g u b₀) (a₀ + a₁)
      (a := a₀) (b := s')
    simpa [g_ref, A_R, hs'_inv, ha₀_inv] using hcomp
  have hB_eq : (∫ η in b₀..t, g_ref a₀ η) = B_R t := by
    dsimp [g_ref, B_R]; rw [ha₀_inv]
  rw [hA_eq, hB_eq] at hlo hval
  dsimp only [g_ref] at hlo hval
  rw [ha₀_inv] at hlo
  rw [hs'_inv, ha₀_inv] at hval
  have hsign : 1 - -r / g a₁ b₀ * A_R s * B_R t = 1 + r / g₁ * A_R s * B_R t := by
    dsimp only [g₁]; ring
  rw [hsign] at hlo hval
  exact ⟨hlo, hval⟩

end Papers.arxiv_2408_14446
end
