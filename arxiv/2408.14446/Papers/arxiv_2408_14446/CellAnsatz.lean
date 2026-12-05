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

public import Papers.arxiv_2408_14446.CellIntegralEq

/-!
# Proposition 4.1: One-Variable Rational Ansatz on Grid Cells

This module completes Proposition 4.1 (`Proposition_two_functions`, `eq_Ansatz`,
`6v_perm4.tex:678-689`) of Gorin–Kenyon (`arXiv:2408.14446`) in Lean with standard axioms, proving
both the pole-free globally `C¹` real cell representation (`proposition_two_functions`) and the
`OnePoint ℝ` formulation with at-most-subsingleton poles (`proposition_two_functions_onePoint`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped OnePoint

namespace Papers.arxiv_2408_14446

/-- **Proposition 4.1 (`Proposition_two_functions`, `eq_Ansatz`, `6v_perm4.tex:678-684`, pole-free
real `C¹` form)**: for any `r ≠ 0`, `0 < c`, and any smooth EL solution `(h, g, gCell)`, there exist
globally `C¹` real functions `φCell u v, ψCell u v : ℝ → ℝ` with `φCell u v s ≠ ψCell u v t` on
every closed cell `cellIcc x y u v` (and nonzero derivatives on active cells `I u v = true`) such
that `gCell u v s t = -(1 / r) * (deriv (φCell u v) s * deriv (ψCell u v) t) /`
`(φCell u v s - ψCell u v t) ^ 2`
for all `(s, t) ∈ cellIcc x y u v`. -/
theorem proposition_two_functions {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {r c C : ℝ} (hr : r ≠ 0) (hc : 0 < c)
    {h : HeightFun} {g : ℝ × ℝ → ℝ} {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell)
    (hel : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 < x₁ → x₁ ≤ x₂ → x₂ < 1 → 0 < y₁ → y₁ ≤ y₂ → y₂ < 1 →
      0 < quadLimLL g x₁ y₁ → 0 < quadLimRR g x₂ y₂ →
      0 < quadLimLR g x₁ y₂ → 0 < quadLimRL g x₂ y₁ →
      Real.log ((quadLimLL g x₁ y₁ * quadLimRR g x₂ y₂) /
        (quadLimLR g x₁ y₂ * quadLimRL g x₂ y₁)) -
          2 * r * ∫ t in y₁..y₂, ∫ s in x₁..x₂, g (s, t) = 0) :
    ∃ (φCell : Fin k → Fin l → ℝ → ℝ) (ψCell : Fin k → Fin l → ℝ → ℝ),
      (∀ u v, Differentiable ℝ (φCell u v) ∧ Continuous (deriv (φCell u v)) ∧
        Differentiable ℝ (ψCell u v) ∧ Continuous (deriv (ψCell u v))) ∧
      (∀ u v, I u v = true →
        (∀ s ∈ Set.Icc (x u.castSucc) (x u.succ), deriv (φCell u v) s ≠ 0) ∧
        (∀ t ∈ Set.Icc (y v.castSucc) (y v.succ), deriv (ψCell u v) t ≠ 0)) ∧
      (∀ u v, ∀ s ∈ Set.Icc (x u.castSucc) (x u.succ), ∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
        φCell u v s ≠ ψCell u v t ∧
          gCell u v s t = -(1 / r) * (deriv (φCell u v) s * deriv (ψCell u v) t) /
            (φCell u v s - ψCell u v t) ^ 2) := by
  classical
  -- Construct `(φ_uv, ψ_uv)` independently on each `(u, v) : Fin k × Fin l`.
  have hcell_ex : ∀ (u : Fin k) (v : Fin l),
      ∃ (φ ψ : ℝ → ℝ),
        (Differentiable ℝ φ ∧ Continuous (deriv φ) ∧
          Differentiable ℝ ψ ∧ Continuous (deriv ψ)) ∧
        (I u v = true →
          (∀ s ∈ Set.Icc (x u.castSucc) (x u.succ), deriv φ s ≠ 0) ∧
          (∀ t ∈ Set.Icc (y v.castSucc) (y v.succ), deriv ψ t ≠ 0)) ∧
        (∀ s ∈ Set.Icc (x u.castSucc) (x u.succ), ∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
          φ s ≠ ψ t ∧
            gCell u v s t = -(1 / r) * (deriv φ s * deriv ψ t) / (φ s - ψ t) ^ 2) := by
    intro u v
    by_cases hIuv : I u v = true
    · set a₀ := x u.castSucc; set a₁ := x u.succ
      set b₀ := y v.castSucc; set b₁ := y v.succ
      have ha : a₀ ≤ a₁ := (x.strictMono u.castSucc_lt_succ).le
      have hb : b₀ ≤ b₁ := (y.strictMono v.castSucc_lt_succ).le
      have hcell_eq := IsSmoothELSolution.cell_integral_eq hc hg hel hIuv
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
      rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
      · -- Case `r < 0`: `u_fn(s) = (-r / g₀) ∫_{a₀}^s g_bot` and `v_fn(t) = ∫_{b₀}^t g_left`.
        -- Shift pole to `-U - 1` where `U = (-r / g₀) * C * (a₁ - a₀) + 1`:
        -- `φ(s) := 1 / (U - u_fn_cl(s))`, `ψ(t) := v_fn_cl(t) / (1 + U * v_fn_cl(t))`!
        have hexp := cell_explicit_formula_of_neg ha hb hr_neg hc (hg.2.2.2.1 u v)
          (fun s hs t ht ↦ hg.2.2.2.2.2.2 u v hIuv (s, t) ⟨hs, ht⟩) hcell_eq
        let g₀ := gCell u v a₀ b₀
        have hg₀_pos : 0 < g₀ := hc.trans_le
          (hg.2.2.2.2.2.2 u v hIuv (a₀, b₀) ⟨⟨le_rfl, ha⟩, ⟨le_rfl, hb⟩⟩).1
        let g_bot : ℝ → ℝ := fun s ↦ gCell u v (clamp_x s) b₀
        let g_left : ℝ → ℝ := fun t ↦ gCell u v a₀ (clamp_y t)
        have hg_bot_cont : Continuous g_bot :=
          (hg.2.2.2.1 u v).comp_continuous
            ((continuous_const.max (continuous_const.min continuous_id)).prodMk continuous_const)
            fun s ↦ ⟨hcx_mem s, ⟨le_rfl, hb⟩⟩
        have hg_left_cont : Continuous g_left :=
          (hg.2.2.2.1 u v).comp_continuous
            (continuous_const.prodMk (continuous_const.max (continuous_const.min continuous_id)))
            fun t ↦ ⟨⟨le_rfl, ha⟩, hcy_mem t⟩
        -- Multiply `g_bot` by a continuous tent cutoff equal to `1` on `[a₀, a₁]` and `0` outside
        -- `[a₀ - 1, a₁ + 1]` so its antiderivative stays globally bounded on `ℝ`.
        let cut_x : ℝ → ℝ := fun s ↦ max 0 (1 - |s - clamp_x s|)
        let cut_y : ℝ → ℝ := fun t ↦ max 0 (1 - |t - clamp_y t|)
        have hcut_x_cont : Continuous cut_x :=
          continuous_const.max (continuous_const.sub (continuous_abs.comp
            (continuous_id.sub (continuous_const.max (continuous_const.min continuous_id)))))
        have hcut_y_cont : Continuous cut_y :=
          continuous_const.max (continuous_const.sub (continuous_abs.comp
            (continuous_id.sub (continuous_const.max (continuous_const.min continuous_id)))))
        have hcut_x_one : ∀ {s : ℝ}, s ∈ Set.Icc a₀ a₁ → cut_x s = 1 := fun hs ↦ by
          dsimp [cut_x]; rw [hcx_id hs, sub_self, abs_zero, sub_zero, max_eq_right zero_le_one]
        have hcut_y_one : ∀ {t : ℝ}, t ∈ Set.Icc b₀ b₁ → cut_y t = 1 := fun ht ↦ by
          dsimp [cut_y]; rw [hcy_id ht, sub_self, abs_zero, sub_zero, max_eq_right zero_le_one]
        have hcut_x_supp : ∀ {s : ℝ}, s ∉ Set.Icc (a₀ - 1) (a₁ + 1) → cut_x s = 0 := by
          intro s hs
          dsimp only [cut_x]
          refine max_eq_left ?_
          by_cases hlo : s < a₀ - 1
          · have hcx : clamp_x s = a₀ := max_eq_left ((min_le_right a₁ s).trans (by linarith))
            rw [hcx, abs_of_neg (by linarith)]; linarith
          · have hhi : a₁ + 1 < s := lt_of_not_ge fun hle ↦ hs ⟨le_of_not_gt hlo, hle⟩
            have hcx : clamp_x s = a₁ := by
              dsimp [clamp_x]; rw [min_eq_left (by linarith), max_eq_right ha]
            rw [hcx, abs_of_pos (by linarith)]; linarith
        have hcut_y_supp : ∀ {t : ℝ}, t ∉ Set.Icc (b₀ - 1) (b₁ + 1) → cut_y t = 0 := by
          intro t ht
          dsimp only [cut_y]
          refine max_eq_left ?_
          by_cases hlo : t < b₀ - 1
          · have hcy : clamp_y t = b₀ := max_eq_left ((min_le_right b₁ t).trans (by linarith))
            rw [hcy, abs_of_neg (by linarith)]; linarith
          · have hhi : b₁ + 1 < t := lt_of_not_ge fun hle ↦ ht ⟨le_of_not_gt hlo, hle⟩
            have hcy : clamp_y t = b₁ := by
              dsimp [clamp_y]; rw [min_eq_left (by linarith), max_eq_right hb]
            rw [hcy, abs_of_pos (by linarith)]; linarith
        let gb : ℝ → ℝ := fun s ↦ g_bot s * cut_x s
        let gl : ℝ → ℝ := fun t ↦ g_left t * cut_y t
        have hgb_cont : Continuous gb := hg_bot_cont.mul hcut_x_cont
        have hgl_cont : Continuous gl := hg_left_cont.mul hcut_y_cont
        have hgb_bd : ∀ s : ℝ, 0 ≤ gb s ∧ gb s ≤ C := fun s ↦ by
          have h1 := hg.2.2.2.2.2.2 u v hIuv (clamp_x s, b₀) ⟨hcx_mem s, ⟨le_rfl, hb⟩⟩
          have hc0 : 0 ≤ cut_x s := le_max_left _ _
          have hc1 : cut_x s ≤ 1 := max_le zero_le_one (sub_le_self 1 (abs_nonneg _))
          exact ⟨mul_nonneg (hc.trans_le h1.1).le hc0,
            (mul_le_of_le_one_right (hc.trans_le h1.1).le hc1).trans h1.2⟩
        have hgl_bd : ∀ t : ℝ, 0 ≤ gl t ∧ gl t ≤ C := fun t ↦ by
          have h1 := hg.2.2.2.2.2.2 u v hIuv (a₀, clamp_y t) ⟨⟨le_rfl, ha⟩, hcy_mem t⟩
          have hc0 : 0 ≤ cut_y t := le_max_left _ _
          have hc1 : cut_y t ≤ 1 := max_le zero_le_one (sub_le_self 1 (abs_nonneg _))
          exact ⟨mul_nonneg (hc.trans_le h1.1).le hc0,
            (mul_le_of_le_one_right (hc.trans_le h1.1).le hc1).trans h1.2⟩
        let u_fn : ℝ → ℝ := fun s ↦ (-r / g₀) * ∫ ξ in a₀..s, gb ξ
        let v_fn : ℝ → ℝ := fun t ↦ ∫ η in b₀..t, gl η
        have hu_deriv : ∀ s : ℝ, HasDerivAt u_fn ((-r / g₀) * gb s) s := fun s ↦
          (intervalIntegral.integral_hasDerivAt_right (hgb_cont.intervalIntegrable _ _)
            (hgb_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hgb_cont.continuousAt).const_mul
            (-r / g₀)
        have hv_deriv : ∀ t : ℝ, HasDerivAt v_fn (gl t) t := fun t ↦
          intervalIntegral.integral_hasDerivAt_right (hgl_cont.intervalIntegrable _ _)
            (hgl_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hgl_cont.continuousAt
        -- Bound `u_fn s ≤ U₀` and `v_fn t ≥ -V₀` globally on `ℝ` using compact support!
        let U : ℝ := (-r / g₀) * (C * (a₁ - a₀ + 1)) + 1
        let V : ℝ := C * (b₁ - b₀ + 1) + 1
        have hC_pos : 0 < C := hc.trans_le
          ((hg.2.2.2.2.2.2 u v hIuv (a₀, b₀) ⟨⟨le_rfl, ha⟩, ⟨le_rfl, hb⟩⟩).1.trans
            (hg.2.2.2.2.2.2 u v hIuv (a₀, b₀) ⟨⟨le_rfl, ha⟩, ⟨le_rfl, hb⟩⟩).2)
        have hnr_pos : 0 < -r / g₀ := div_pos (neg_pos.mpr hr_neg) hg₀_pos
        have hu_ub : ∀ s : ℝ, u_fn s ≤ U - 1 := by
          intro s
          dsimp only [u_fn, U]
          rw [add_sub_cancel_right]
          refine mul_le_mul_of_nonneg_left ?_ hnr_pos.le
          rcases le_or_gt s a₀ with hsa | hsa
          · have hle0 : (∫ ξ in a₀..s, gb ξ) ≤ 0 := by
              rw [intervalIntegral.integral_symm]
              exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hsa fun ξ _ ↦ (hgb_bd ξ).1)
            exact hle0.trans (mul_nonneg hC_pos.le (by linarith))
          · by_cases hs_hi : s ≤ a₁ + 1
            · have h1 : |∫ ξ in a₀..s, gb ξ| ≤ C * |s - a₀| := by
                have hn := intervalIntegral.norm_integral_le_of_norm_le_const
                  (a := a₀) (b := s) (C := C) fun ξ _ ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hgb_bd ξ).1]; exact (hgb_bd ξ).2
                rwa [Real.norm_eq_abs] at hn
              rw [abs_of_nonneg (sub_nonneg.mpr hsa.le)] at h1
              exact (le_abs_self _).trans (h1.trans
                (mul_le_mul_of_nonneg_left (by linarith) hC_pos.le))
            · push Not at hs_hi
              have hadj := intervalIntegral.integral_add_adjacent_intervals
                (hgb_cont.intervalIntegrable (μ := volume) a₀ (a₁ + 1))
                (hgb_cont.intervalIntegrable (μ := volume) (a₁ + 1) s)
              have hzero_tail : (∫ ξ in (a₁ + 1)..s, gb ξ) = 0 := by
                refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun ξ hξ ↦ ?_).trans
                  intervalIntegral.integral_zero
                rw [Set.uIcc_of_le hs_hi.le] at hξ
                by_cases h_eq : ξ = a₁ + 1
                · subst h_eq
                  dsimp [gb, cut_x]
                  have hcx1 : clamp_x (a₁ + 1) = a₁ := by
                    dsimp [clamp_x]; rw [min_eq_left (by linarith), max_eq_right ha]
                  rw [hcx1]
                  norm_num
                · have hgt : a₁ + 1 < ξ := lt_of_le_of_ne hξ.1 (Ne.symm h_eq)
                  dsimp [gb]; rw [hcut_x_supp fun hm ↦ not_lt_of_ge hm.2 hgt, mul_zero]
              rw [← hadj, hzero_tail, add_zero]
              have h1 : |∫ ξ in a₀..(a₁ + 1), gb ξ| ≤ C * |(a₁ + 1) - a₀| := by
                have hn := intervalIntegral.norm_integral_le_of_norm_le_const
                  (a := a₀) (b := a₁ + 1) (C := C) fun ξ _ ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hgb_bd ξ).1]; exact (hgb_bd ξ).2
                rwa [Real.norm_eq_abs] at hn
              rw [abs_of_nonneg (a := (a₁ + 1) - a₀) (by linarith)] at h1
              exact (le_abs_self _).trans (h1.trans (le_of_eq (by ring)))
        have hv_lb : ∀ t : ℝ, -(V - 1) ≤ v_fn t := by
          intro t
          dsimp only [v_fn, V]
          rw [add_sub_cancel_right]
          rcases le_or_gt b₀ t with hbt | hbt
          · exact (neg_nonpos.mpr (mul_nonneg hC_pos.le (by linarith))).trans
              (intervalIntegral.integral_nonneg hbt fun η _ ↦ (hgl_bd η).1)
          · by_cases ht_lo : b₀ - 1 ≤ t
            · have h1 : |∫ η in b₀..t, gl η| ≤ C * |t - b₀| := by
                have hn := intervalIntegral.norm_integral_le_of_norm_le_const
                  (a := b₀) (b := t) (C := C) fun η _ ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hgl_bd η).1]; exact (hgl_bd η).2
                rwa [Real.norm_eq_abs] at hn
              rw [abs_of_neg (sub_neg.mpr hbt)] at h1
              have h2 := neg_abs_le (∫ η in b₀..t, gl η)
              nlinarith
            · push Not at ht_lo
              have hadj := intervalIntegral.integral_add_adjacent_intervals
                (hgl_cont.intervalIntegrable (μ := volume) b₀ (b₀ - 1))
                (hgl_cont.intervalIntegrable (μ := volume) (b₀ - 1) t)
              have hzero_tail : (∫ η in (b₀ - 1)..t, gl η) = 0 := by
                refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun η hη ↦ ?_).trans
                  intervalIntegral.integral_zero
                rw [Set.uIcc_of_ge ht_lo.le] at hη
                by_cases h_eq : η = b₀ - 1
                · subst h_eq
                  dsimp [gl, cut_y]
                  rw [show clamp_y (b₀ - 1) = b₀ from
                    max_eq_left ((min_le_right b₁ _).trans (by linarith))]
                  have habs1 : |(b₀ - 1) - b₀| = 1 := by
                    rw [show (b₀ - 1) - b₀ = -1 by ring, abs_neg, abs_one]
                  rw [habs1, sub_self, max_self, mul_zero]
                · have hlt' : η < b₀ - 1 := lt_of_le_of_ne hη.2 h_eq
                  dsimp [gl]; rw [hcut_y_supp fun hm ↦ not_lt_of_ge hm.1 hlt', mul_zero]
              rw [← hadj, hzero_tail, add_zero]
              have h1 : |∫ η in b₀..(b₀ - 1), gl η| ≤ C * |(b₀ - 1) - b₀| := by
                have hn := intervalIntegral.norm_integral_le_of_norm_le_const
                  (a := b₀) (b := b₀ - 1) (C := C) fun η _ ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hgl_bd η).1]; exact (hgl_bd η).2
                rwa [Real.norm_eq_abs] at hn
              have habs1 : |(b₀ - 1) - b₀| = 1 := by
                rw [show (b₀ - 1) - b₀ = -1 by ring, abs_neg, abs_one]
              rw [habs1, mul_one] at h1
              have h2 := neg_abs_le (∫ η in b₀..(b₀ - 1), gl η)
              nlinarith
        -- Choose `K_shift := max U 1`? Note `v_fn t` could be negative for `t < b₀`, so to keep
        -- Apply the Möbius shift `z ↦ 1 / (z + U)` with a sharp tent cutoff `cut_yp` outside
        -- `[b₀, b₁]` so that `1 + U * v_p t ≥ 1 / 2` for all `t ∈ ℝ`.
        let L_y := 2 * U * C + 1
        have hU_pos : 1 ≤ U := by
          have ha_nn : 0 ≤ a₁ - a₀ + 1 := by linarith
          dsimp [U]; linarith [mul_nonneg hnr_pos.le (mul_nonneg hC_pos.le ha_nn)]
        have hLy_pos : 0 < L_y := by dsimp [L_y]; positivity
        let cut_yp : ℝ → ℝ := fun t ↦ max 0 (1 - L_y * |t - clamp_y t|)
        have hcut_yp_cont : Continuous cut_yp :=
          continuous_const.max (continuous_const.sub (continuous_const.mul
            (continuous_abs.comp (continuous_id.sub
              (continuous_const.max (continuous_const.min continuous_id))))))
        have hcut_yp_one : ∀ {t : ℝ}, t ∈ Set.Icc b₀ b₁ → cut_yp t = 1 := fun ht ↦ by
          dsimp [cut_yp]; rw [hcy_id ht, sub_self, abs_zero, mul_zero, sub_zero,
            max_eq_right zero_le_one]
        let gl_p : ℝ → ℝ := fun t ↦ g_left t * cut_yp t
        have hgl_p_cont : Continuous gl_p := hg_left_cont.mul hcut_yp_cont
        have hgl_p_bd : ∀ t : ℝ, 0 ≤ gl_p t ∧ gl_p t ≤ C := fun t ↦ by
          have h1 := hg.2.2.2.2.2.2 u v hIuv (a₀, clamp_y t) ⟨⟨le_rfl, ha⟩, hcy_mem t⟩
          have hc0 : 0 ≤ cut_yp t := le_max_left _ _
          have hc1 : cut_yp t ≤ 1 := max_le zero_le_one
            (sub_le_self 1 (mul_nonneg hLy_pos.le (abs_nonneg _)))
          exact ⟨mul_nonneg (hc.trans_le h1.1).le hc0,
            (mul_le_of_le_one_right (hc.trans_le h1.1).le hc1).trans h1.2⟩
        let v_p : ℝ → ℝ := fun t ↦ ∫ η in b₀..t, gl_p η
        have hvp_deriv : ∀ t : ℝ, HasDerivAt v_p (gl_p t) t := fun t ↦
          intervalIntegral.integral_hasDerivAt_right (hgl_p_cont.intervalIntegrable _ _)
            (hgl_p_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hgl_p_cont.continuousAt
        have hvp_den_pos : ∀ t : ℝ, 1 / 2 ≤ 1 + U * v_p t := by
          intro t
          rcases le_or_gt b₀ t with hbt | hbt
          · have hv0 : 0 ≤ v_p t := intervalIntegral.integral_nonneg hbt fun η _ ↦ (hgl_p_bd η).1
            linarith [mul_nonneg (zero_le_one.trans hU_pos) hv0]
          · -- For `t < b₀`, `gl_p η = 0` for `η ≤ b₀ - 1 / L_y`, so `v_p t ≥ -C / L_y`.
            let δ_y := 1 / L_y
            have hδ_pos : 0 < δ_y := one_div_pos.mpr hLy_pos
            have hv_ge : -(C * δ_y) ≤ v_p t := by
              by_cases ht_lo : b₀ - δ_y ≤ t
              · have h1 : |v_p t| ≤ C * |t - b₀| := by
                  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
                    (a := b₀) (b := t) (C := C) fun η _ ↦ by
                      rw [Real.norm_eq_abs, abs_of_nonneg (hgl_p_bd η).1]; exact (hgl_p_bd η).2
                  rwa [Real.norm_eq_abs] at hn
                rw [abs_of_neg (sub_neg.mpr hbt)] at h1
                have h2 := neg_abs_le (v_p t)
                nlinarith
              · push Not at ht_lo
                have hadj := intervalIntegral.integral_add_adjacent_intervals
                  (hgl_p_cont.intervalIntegrable (μ := volume) b₀ (b₀ - δ_y))
                  (hgl_p_cont.intervalIntegrable (μ := volume) (b₀ - δ_y) t)
                have hzero_t : (∫ η in (b₀ - δ_y)..t, gl_p η) = 0 := by
                  refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun η hη ↦ ?_).trans
                    intervalIntegral.integral_zero
                  rw [Set.uIcc_of_ge ht_lo.le] at hη
                  have hcy : clamp_y η = b₀ :=
                    max_eq_left ((min_le_right b₁ η).trans (by linarith [hη.2]))
                  have hge1 : 1 ≤ L_y * |η - clamp_y η| := by
                    rw [hcy, abs_of_neg (by linarith [hη.2])]
                    have hm : L_y * δ_y = 1 := mul_one_div_cancel hLy_pos.ne'
                    nlinarith [hη.2]
                  dsimp [gl_p, cut_yp]
                  rw [max_eq_left (by linarith), mul_zero]
                have hv_eq : v_p t = ∫ η in b₀..(b₀ - δ_y), gl_p η := by
                  dsimp [v_p]; linarith
                rw [hv_eq]
                have h1 : |∫ η in b₀..(b₀ - δ_y), gl_p η| ≤ C * |(b₀ - δ_y) - b₀| := by
                  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
                    (a := b₀) (b := b₀ - δ_y) (C := C) fun η _ ↦ by
                      rw [Real.norm_eq_abs, abs_of_nonneg (hgl_p_bd η).1]; exact (hgl_p_bd η).2
                  rwa [Real.norm_eq_abs] at hn
                rw [show (b₀ - δ_y) - b₀ = -δ_y by ring, abs_neg, abs_of_pos hδ_pos] at h1
                linarith [neg_abs_le (∫ η in b₀..(b₀ - δ_y), gl_p η)]
            have hUC : U * (C * δ_y) ≤ 1 / 2 := by
              dsimp only [δ_y, L_y]
              rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ hLy_pos]
              linarith [mul_nonneg (zero_le_one.trans hU_pos) hC_pos.le]
            have hm := mul_le_mul_of_nonneg_left hv_ge (zero_le_one.trans hU_pos)
            linarith
        let φ : ℝ → ℝ := fun s ↦ 1 / (U - u_fn s)
        let ψ : ℝ → ℝ := fun t ↦ v_p t / (1 + U * v_p t)
        have hφ_hd : ∀ s : ℝ, HasDerivAt φ (((-r / g₀) * gb s) / (U - u_fn s) ^ 2) s := by
          intro s
          have hden_ne : U - u_fn s ≠ 0 := by linarith [hu_ub s]
          have hd_sub : HasDerivAt (fun x ↦ U - u_fn x) (-((-r / g₀) * gb s)) s :=
            (hu_deriv s).const_sub U
          convert (hasDerivAt_const s (1 : ℝ)).div hd_sub hden_ne using 1
          ring
        have hψ_hd : ∀ t : ℝ, HasDerivAt ψ (gl_p t / (1 + U * v_p t) ^ 2) t := by
          intro t
          have hden_ne : 1 + U * v_p t ≠ 0 := by linarith [hvp_den_pos t]
          have hd_den : HasDerivAt (fun y ↦ 1 + U * v_p y) (U * gl_p t) t :=
            ((hvp_deriv t).const_mul U).const_add 1
          convert (hvp_deriv t).div hd_den hden_ne using 1
          ring
        refine ⟨φ, ψ, ⟨fun s ↦ (hφ_hd s).differentiableAt, ?_, fun t ↦ (hψ_hd t).differentiableAt,
          ?_⟩, fun _ ↦ ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩, fun s hs t ht ↦ ?_⟩
        · have hd_eq : deriv φ = fun s ↦ ((-r / g₀) * gb s) / (U - u_fn s) ^ 2 :=
            funext fun s ↦ (hφ_hd s).deriv
          rw [hd_eq]
          exact (continuous_const.mul hgb_cont).div
            ((continuous_const.sub
              (continuous_iff_continuousAt.mpr fun s ↦ (hu_deriv s).continuousAt)).pow 2)
            fun s ↦ pow_ne_zero 2 (by linarith [hu_ub s])
        · have hd_eq : deriv ψ = fun t ↦ gl_p t / (1 + U * v_p t) ^ 2 :=
            funext fun t ↦ (hψ_hd t).deriv
          rw [hd_eq]
          exact hgl_p_cont.div
            ((continuous_const.add (continuous_const.mul
              (continuous_iff_continuousAt.mpr fun t ↦ (hvp_deriv t).continuousAt))).pow 2)
            fun t ↦ pow_ne_zero 2 (by linarith [hvp_den_pos t])
        · rw [(hφ_hd s).deriv]
          have hgb_s : gb s = gCell u v s b₀ := by
            dsimp [gb, g_bot]; rw [hcx_id hs, hcut_x_one hs, mul_one]
          rw [hgb_s]
          exact div_ne_zero (mul_ne_zero hnr_pos.ne'
            (hc.trans_le (hg.2.2.2.2.2.2 u v hIuv (s, b₀) ⟨hs, ⟨le_rfl, hb⟩⟩).1).ne')
            (pow_ne_zero 2 (by linarith [hu_ub s]))
        · rw [(hψ_hd t).deriv]
          have hgl_t : gl_p t = gCell u v a₀ t := by
            dsimp [gl_p, g_left]; rw [hcy_id ht, hcut_yp_one ht, mul_one]
          rw [hgl_t]
          exact div_ne_zero
            (hc.trans_le (hg.2.2.2.2.2.2 u v hIuv (a₀, t) ⟨⟨le_rfl, ha⟩, ht⟩).1).ne'
            (pow_ne_zero 2 (by linarith [hvp_den_pos t]))
        · obtain ⟨hden_cell, hg_val⟩ := hexp s hs t ht
          dsimp only at hden_cell hg_val
          change 1 ≤ 1 - (r / g₀) * (∫ ξ in a₀..s, gCell u v ξ b₀) *
            (∫ η in b₀..t, gCell u v a₀ η) at hden_cell
          change gCell u v s t = (gCell u v s b₀ * gCell u v a₀ t / g₀) /
            (1 - (r / g₀) * (∫ ξ in a₀..s, gCell u v ξ b₀) *
              (∫ η in b₀..t, gCell u v a₀ η)) ^ 2 at hg_val
          have hu_eq : u_fn s = (-r / g₀) * ∫ ξ in a₀..s, gCell u v ξ b₀ := by
            dsimp only [u_fn]; congr 1
            refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
            rw [Set.uIcc_of_le hs.1] at hξ
            have hξ_cc : ξ ∈ Set.Icc a₀ a₁ := ⟨hξ.1, hξ.2.trans hs.2⟩
            dsimp [gb, g_bot]; rw [hcx_id hξ_cc, hcut_x_one hξ_cc, mul_one]
          have hv_eq : v_p t = ∫ η in b₀..t, gCell u v a₀ η := by
            dsimp only [v_p]
            refine intervalIntegral.integral_congr fun η hη ↦ ?_
            rw [Set.uIcc_of_le ht.1] at hη
            have hη_cc : η ∈ Set.Icc b₀ b₁ := ⟨hη.1, hη.2.trans ht.2⟩
            dsimp [gl_p, g_left]; rw [hcy_id hη_cc, hcut_yp_one hη_cc, mul_one]
          have hd_u : U - u_fn s ≠ 0 := by linarith [hu_ub s]
          have hd_v : 1 + U * v_p t ≠ 0 := by linarith [hvp_den_pos t]
          have hdiff : φ s - ψ t = (1 + u_fn s * v_p t) / ((U - u_fn s) * (1 + U * v_p t)) := by
            dsimp only [φ, ψ]
            have hsub : 1 / (U - u_fn s) - v_p t / (1 + U * v_p t) =
                (1 + u_fn s * v_p t) / ((U - u_fn s) * (1 + U * v_p t)) := by
              rw [div_sub_div _ _ hd_u hd_v,
                div_eq_div_iff (mul_ne_zero hd_u hd_v) (mul_ne_zero hd_u hd_v)]
              ring
            exact hsub
          have h1uv : 1 + u_fn s * v_p t =
              1 - (r / g₀) * (∫ ξ in a₀..s, gCell u v ξ b₀) * (∫ η in b₀..t, gCell u v a₀ η) := by
            rw [hu_eq, hv_eq]; ring
          have h1uv_ne : 1 + u_fn s * v_p t ≠ 0 := by linarith
          have hφψ_ne : φ s - ψ t ≠ 0 := by
            rw [hdiff]; exact div_ne_zero h1uv_ne (mul_ne_zero hd_u hd_v)
          refine ⟨sub_ne_zero.mp hφψ_ne, ?_⟩
          rw [(hφ_hd s).deriv, (hψ_hd t).deriv, hdiff, hg_val, ← h1uv]
          have hgb_s : gb s = gCell u v s b₀ := by
            dsimp [gb, g_bot]; rw [hcx_id hs, hcut_x_one hs, mul_one]
          have hgl_t : gl_p t = gCell u v a₀ t := by
            dsimp [gl_p, g_left]; rw [hcy_id ht, hcut_yp_one ht, mul_one]
          rw [hgb_s, hgl_t]
          generalize U - u_fn s = Du at hd_u ⊢
          generalize 1 + U * v_p t = Dv at hd_v ⊢
          generalize 1 + u_fn s * v_p t = D1 at h1uv_ne ⊢
          field_simp [hr_neg.ne, hg₀_pos.ne', hd_u, hd_v, h1uv_ne]
      · -- Case `r > 0`: symmetric construction at `(a₁, b₀)` via `cell_explicit_formula_of_pos`.
        have hexp := cell_explicit_formula_of_pos ha hb hr_pos hc (hg.2.2.2.1 u v)
          (fun s hs t ht ↦ hg.2.2.2.2.2.2 u v hIuv (s, t) ⟨hs, ht⟩) hcell_eq
        let g₁ := gCell u v a₁ b₀
        have hg₁_pos : 0 < g₁ := hc.trans_le
          (hg.2.2.2.2.2.2 u v hIuv (a₁, b₀) ⟨⟨ha, le_rfl⟩, ⟨le_rfl, hb⟩⟩).1
        have hC_pos : 0 < C := hc.trans_le
          ((hg.2.2.2.2.2.2 u v hIuv (a₁, b₀) ⟨⟨ha, le_rfl⟩, ⟨le_rfl, hb⟩⟩).1.trans
            (hg.2.2.2.2.2.2 u v hIuv (a₁, b₀) ⟨⟨ha, le_rfl⟩, ⟨le_rfl, hb⟩⟩).2)
        have hrg_pos : 0 < r / g₁ := div_pos hr_pos hg₁_pos
        let g_bot : ℝ → ℝ := fun s ↦ gCell u v (clamp_x s) b₀
        let g_right : ℝ → ℝ := fun t ↦ gCell u v a₁ (clamp_y t)
        have hg_bot_cont : Continuous g_bot :=
          (hg.2.2.2.1 u v).comp_continuous
            ((continuous_const.max (continuous_const.min continuous_id)).prodMk continuous_const)
            fun s ↦ ⟨hcx_mem s, ⟨le_rfl, hb⟩⟩
        have hg_right_cont : Continuous g_right :=
          (hg.2.2.2.1 u v).comp_continuous
            (continuous_const.prodMk (continuous_const.max (continuous_const.min continuous_id)))
            fun t ↦ ⟨⟨ha, le_rfl⟩, hcy_mem t⟩
        let cut_x : ℝ → ℝ := fun s ↦ max 0 (1 - |s - clamp_x s|)
        have hcut_x_cont : Continuous cut_x :=
          continuous_const.max (continuous_const.sub (continuous_abs.comp
            (continuous_id.sub (continuous_const.max (continuous_const.min continuous_id)))))
        have hcut_x_one : ∀ {s : ℝ}, s ∈ Set.Icc a₀ a₁ → cut_x s = 1 := fun hs ↦ by
          dsimp [cut_x]; rw [hcx_id hs, sub_self, abs_zero, sub_zero, max_eq_right zero_le_one]
        have hcut_x_supp : ∀ {s : ℝ}, s ∉ Set.Icc (a₀ - 1) (a₁ + 1) → cut_x s = 0 := by
          intro s hs
          dsimp only [cut_x]; refine max_eq_left ?_
          by_cases hlo : s < a₀ - 1
          · have hcx : clamp_x s = a₀ := max_eq_left ((min_le_right a₁ s).trans (by linarith))
            rw [hcx, abs_of_neg (by linarith)]; linarith
          · have hhi : a₁ + 1 < s := lt_of_not_ge fun hle ↦ hs ⟨le_of_not_gt hlo, hle⟩
            have hcx : clamp_x s = a₁ := by
              dsimp [clamp_x]; rw [min_eq_left (by linarith), max_eq_right ha]
            rw [hcx, abs_of_pos (by linarith)]; linarith
        let gb : ℝ → ℝ := fun s ↦ g_bot s * cut_x s
        have hgb_cont : Continuous gb := hg_bot_cont.mul hcut_x_cont
        have hgb_bd : ∀ s : ℝ, 0 ≤ gb s ∧ gb s ≤ C := fun s ↦ by
          have h1 := hg.2.2.2.2.2.2 u v hIuv (clamp_x s, b₀) ⟨hcx_mem s, ⟨le_rfl, hb⟩⟩
          have hc0 : 0 ≤ cut_x s := le_max_left _ _
          have hc1 : cut_x s ≤ 1 := max_le zero_le_one (sub_le_self 1 (abs_nonneg _))
          exact ⟨mul_nonneg (hc.trans_le h1.1).le hc0,
            (mul_le_of_le_one_right (hc.trans_le h1.1).le hc1).trans h1.2⟩
        let u_fn : ℝ → ℝ := fun s ↦ (r / g₁) * ∫ ξ in s..a₁, gb ξ
        have hu_deriv : ∀ s : ℝ, HasDerivAt u_fn (-(r / g₁) * gb s) s := by
          intro s
          have hd : HasDerivAt (fun x ↦ (r / g₁) * ∫ ξ in x..a₁, gb ξ)
              ((r / g₁) * (-gb s)) s :=
            (intervalIntegral.integral_hasDerivAt_left
              (hgb_cont.intervalIntegrable (μ := volume) s a₁)
              (hgb_cont.stronglyMeasurableAtFilter volume (𝓝 s))
              hgb_cont.continuousAt).const_mul (r / g₁)
          convert hd using 1; ring
        let U : ℝ := (r / g₁) * (C * (a₁ - a₀ + 1)) + 1
        have hU_pos : 1 ≤ U := by
          have ha_nn : 0 ≤ a₁ - a₀ + 1 := by linarith
          dsimp [U]; linarith [mul_nonneg hrg_pos.le (mul_nonneg hC_pos.le ha_nn)]
        have hu_ub : ∀ s : ℝ, u_fn s ≤ U - 1 := by
          intro s
          dsimp only [u_fn, U]; rw [add_sub_cancel_right]
          refine mul_le_mul_of_nonneg_left ?_ hrg_pos.le
          rcases le_or_gt a₁ s with has | has
          · have hle0 : (∫ ξ in s..a₁, gb ξ) ≤ 0 := by
              rw [intervalIntegral.integral_symm]
              exact neg_nonpos.mpr (intervalIntegral.integral_nonneg has fun ξ _ ↦ (hgb_bd ξ).1)
            exact hle0.trans (mul_nonneg hC_pos.le (by linarith))
          · by_cases hs_lo : a₀ - 1 ≤ s
            · have h1 : |∫ ξ in s..a₁, gb ξ| ≤ C * |a₁ - s| := by
                have hn := intervalIntegral.norm_integral_le_of_norm_le_const
                  (a := s) (b := a₁) (C := C) fun ξ _ ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hgb_bd ξ).1]; exact (hgb_bd ξ).2
                rwa [Real.norm_eq_abs] at hn
              rw [abs_of_pos (sub_pos.mpr has)] at h1
              exact (le_abs_self _).trans (h1.trans
                (mul_le_mul_of_nonneg_left (by linarith) hC_pos.le))
            · push Not at hs_lo
              have hadj := intervalIntegral.integral_add_adjacent_intervals
                (hgb_cont.intervalIntegrable (μ := volume) s (a₀ - 1))
                (hgb_cont.intervalIntegrable (μ := volume) (a₀ - 1) a₁)
              have hzero_head : (∫ ξ in s..(a₀ - 1), gb ξ) = 0 := by
                refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun ξ hξ ↦ ?_).trans
                  intervalIntegral.integral_zero
                rw [Set.uIcc_of_le hs_lo.le] at hξ
                by_cases h_eq : ξ = a₀ - 1
                · subst h_eq
                  dsimp [gb, cut_x]
                  rw [show clamp_x (a₀ - 1) = a₀ from
                    max_eq_left ((min_le_right a₁ _).trans (by linarith))]
                  have habs1 : |(a₀ - 1) - a₀| = 1 := by
                    rw [show (a₀ - 1) - a₀ = -1 by ring, abs_neg, abs_one]
                  rw [habs1, sub_self, max_self, mul_zero]
                · have hlt' : ξ < a₀ - 1 := lt_of_le_of_ne hξ.2 h_eq
                  dsimp [gb]; rw [hcut_x_supp fun hm ↦ not_lt_of_ge hm.1 hlt', mul_zero]
              rw [← hadj, hzero_head, zero_add]
              have h1 : |∫ ξ in (a₀ - 1)..a₁, gb ξ| ≤ C * |a₁ - (a₀ - 1)| := by
                have hn := intervalIntegral.norm_integral_le_of_norm_le_const
                  (a := a₀ - 1) (b := a₁) (C := C) fun ξ _ ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hgb_bd ξ).1]; exact (hgb_bd ξ).2
                rwa [Real.norm_eq_abs] at hn
              rw [abs_of_nonneg (a := a₁ - (a₀ - 1)) (by linarith)] at h1
              exact (le_abs_self _).trans (h1.trans (le_of_eq (by ring)))
        let L_y := 2 * U * C + 1
        have hLy_pos : 0 < L_y := by dsimp [L_y]; positivity
        let cut_yp : ℝ → ℝ := fun t ↦ max 0 (1 - L_y * |t - clamp_y t|)
        have hcut_yp_cont : Continuous cut_yp :=
          continuous_const.max (continuous_const.sub (continuous_const.mul
            (continuous_abs.comp (continuous_id.sub
              (continuous_const.max (continuous_const.min continuous_id))))))
        have hcut_yp_one : ∀ {t : ℝ}, t ∈ Set.Icc b₀ b₁ → cut_yp t = 1 := fun ht ↦ by
          dsimp [cut_yp]; rw [hcy_id ht, sub_self, abs_zero, mul_zero, sub_zero,
            max_eq_right zero_le_one]
        let gr_p : ℝ → ℝ := fun t ↦ g_right t * cut_yp t
        have hgr_p_cont : Continuous gr_p := hg_right_cont.mul hcut_yp_cont
        have hgr_p_bd : ∀ t : ℝ, 0 ≤ gr_p t ∧ gr_p t ≤ C := fun t ↦ by
          have h1 := hg.2.2.2.2.2.2 u v hIuv (a₁, clamp_y t) ⟨⟨ha, le_rfl⟩, hcy_mem t⟩
          have hc0 : 0 ≤ cut_yp t := le_max_left _ _
          have hc1 : cut_yp t ≤ 1 := max_le zero_le_one
            (sub_le_self 1 (mul_nonneg hLy_pos.le (abs_nonneg _)))
          exact ⟨mul_nonneg (hc.trans_le h1.1).le hc0,
            (mul_le_of_le_one_right (hc.trans_le h1.1).le hc1).trans h1.2⟩
        let v_p : ℝ → ℝ := fun t ↦ ∫ η in b₀..t, gr_p η
        have hvp_deriv : ∀ t : ℝ, HasDerivAt v_p (gr_p t) t := fun t ↦
          intervalIntegral.integral_hasDerivAt_right (hgr_p_cont.intervalIntegrable _ _)
            (hgr_p_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hgr_p_cont.continuousAt
        have hvp_den_pos : ∀ t : ℝ, 1 / 2 ≤ 1 + U * v_p t := by
          intro t
          rcases le_or_gt b₀ t with hbt | hbt
          · have hv0 : 0 ≤ v_p t := intervalIntegral.integral_nonneg hbt fun η _ ↦ (hgr_p_bd η).1
            linarith [mul_nonneg (zero_le_one.trans hU_pos) hv0]
          · let δ_y := 1 / L_y
            have hδ_pos : 0 < δ_y := one_div_pos.mpr hLy_pos
            have hv_ge : -(C * δ_y) ≤ v_p t := by
              by_cases ht_lo : b₀ - δ_y ≤ t
              · have h1 : |v_p t| ≤ C * |t - b₀| := by
                  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
                    (a := b₀) (b := t) (C := C) fun η _ ↦ by
                      rw [Real.norm_eq_abs, abs_of_nonneg (hgr_p_bd η).1]; exact (hgr_p_bd η).2
                  rwa [Real.norm_eq_abs] at hn
                rw [abs_of_neg (sub_neg.mpr hbt)] at h1
                nlinarith [neg_abs_le (v_p t)]
              · push Not at ht_lo
                have hadj := intervalIntegral.integral_add_adjacent_intervals
                  (hgr_p_cont.intervalIntegrable (μ := volume) b₀ (b₀ - δ_y))
                  (hgr_p_cont.intervalIntegrable (μ := volume) (b₀ - δ_y) t)
                have hzero_t : (∫ η in (b₀ - δ_y)..t, gr_p η) = 0 := by
                  refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun η hη ↦ ?_).trans
                    intervalIntegral.integral_zero
                  rw [Set.uIcc_of_ge ht_lo.le] at hη
                  have hcy : clamp_y η = b₀ :=
                    max_eq_left ((min_le_right b₁ η).trans (by linarith [hη.2]))
                  have hge1 : 1 ≤ L_y * |η - clamp_y η| := by
                    rw [hcy, abs_of_neg (by linarith [hη.2])]
                    have hm : L_y * δ_y = 1 := mul_one_div_cancel hLy_pos.ne'
                    nlinarith [hη.2]
                  dsimp [gr_p, cut_yp]
                  rw [max_eq_left (by linarith), mul_zero]
                have hv_eq : v_p t = ∫ η in b₀..(b₀ - δ_y), gr_p η := by
                  dsimp [v_p]; linarith
                rw [hv_eq]
                have h1 : |∫ η in b₀..(b₀ - δ_y), gr_p η| ≤ C * |(b₀ - δ_y) - b₀| := by
                  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
                    (a := b₀) (b := b₀ - δ_y) (C := C) fun η _ ↦ by
                      rw [Real.norm_eq_abs, abs_of_nonneg (hgr_p_bd η).1]; exact (hgr_p_bd η).2
                  rwa [Real.norm_eq_abs] at hn
                rw [show (b₀ - δ_y) - b₀ = -δ_y by ring, abs_neg, abs_of_pos hδ_pos] at h1
                linarith [neg_abs_le (∫ η in b₀..(b₀ - δ_y), gr_p η)]
            have hUC : U * (C * δ_y) ≤ 1 / 2 := by
              dsimp only [δ_y, L_y]
              rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ hLy_pos]
              linarith [mul_nonneg (zero_le_one.trans hU_pos) hC_pos.le]
            linarith [mul_le_mul_of_nonneg_left hv_ge (zero_le_one.trans hU_pos)]
        let φ : ℝ → ℝ := fun s ↦ 1 / (U - u_fn s)
        let ψ : ℝ → ℝ := fun t ↦ v_p t / (1 + U * v_p t)
        have hφ_hd : ∀ s : ℝ, HasDerivAt φ ((-(r / g₁) * gb s) / (U - u_fn s) ^ 2) s := by
          intro s
          have hden_ne : U - u_fn s ≠ 0 := by linarith [hu_ub s]
          have hd_sub : HasDerivAt (fun x ↦ U - u_fn x) (-(-(r / g₁) * gb s)) s :=
            (hu_deriv s).const_sub U
          convert (hasDerivAt_const s (1 : ℝ)).div hd_sub hden_ne using 1
          ring
        have hψ_hd : ∀ t : ℝ, HasDerivAt ψ (gr_p t / (1 + U * v_p t) ^ 2) t := by
          intro t
          have hden_ne : 1 + U * v_p t ≠ 0 := by linarith [hvp_den_pos t]
          have hd_den : HasDerivAt (fun y ↦ 1 + U * v_p y) (U * gr_p t) t :=
            ((hvp_deriv t).const_mul U).const_add 1
          convert (hvp_deriv t).div hd_den hden_ne using 1
          ring
        refine ⟨φ, ψ, ⟨fun s ↦ (hφ_hd s).differentiableAt, ?_, fun t ↦ (hψ_hd t).differentiableAt,
          ?_⟩, fun _ ↦ ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩, fun s hs t ht ↦ ?_⟩
        · have hd_eq : deriv φ = fun s ↦ (-(r / g₁) * gb s) / (U - u_fn s) ^ 2 :=
            funext fun s ↦ (hφ_hd s).deriv
          rw [hd_eq]
          exact (continuous_const.mul hgb_cont).div
            ((continuous_const.sub
              (continuous_iff_continuousAt.mpr fun s ↦ (hu_deriv s).continuousAt)).pow 2)
            fun s ↦ pow_ne_zero 2 (by linarith [hu_ub s])
        · have hd_eq : deriv ψ = fun t ↦ gr_p t / (1 + U * v_p t) ^ 2 :=
            funext fun t ↦ (hψ_hd t).deriv
          rw [hd_eq]
          exact hgr_p_cont.div
            ((continuous_const.add (continuous_const.mul
              (continuous_iff_continuousAt.mpr fun t ↦ (hvp_deriv t).continuousAt))).pow 2)
            fun t ↦ pow_ne_zero 2 (by linarith [hvp_den_pos t])
        · rw [(hφ_hd s).deriv]
          have hgb_s : gb s = gCell u v s b₀ := by
            dsimp [gb, g_bot]; rw [hcx_id hs, hcut_x_one hs, mul_one]
          rw [hgb_s]
          exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hrg_pos.ne')
            (hc.trans_le (hg.2.2.2.2.2.2 u v hIuv (s, b₀) ⟨hs, ⟨le_rfl, hb⟩⟩).1).ne')
            (pow_ne_zero 2 (by linarith [hu_ub s]))
        · rw [(hψ_hd t).deriv]
          have hgr_t : gr_p t = gCell u v a₁ t := by
            dsimp [gr_p, g_right]; rw [hcy_id ht, hcut_yp_one ht, mul_one]
          rw [hgr_t]
          exact div_ne_zero
            (hc.trans_le (hg.2.2.2.2.2.2 u v hIuv (a₁, t) ⟨⟨ha, le_rfl⟩, ht⟩).1).ne'
            (pow_ne_zero 2 (by linarith [hvp_den_pos t]))
        · obtain ⟨hden_cell, hg_val⟩ := hexp s hs t ht
          dsimp only at hden_cell hg_val
          change 1 ≤ 1 + (r / g₁) * (∫ ξ in s..a₁, gCell u v ξ b₀) *
            (∫ η in b₀..t, gCell u v a₁ η) at hden_cell
          change gCell u v s t = (gCell u v s b₀ * gCell u v a₁ t / g₁) /
            (1 + (r / g₁) * (∫ ξ in s..a₁, gCell u v ξ b₀) *
              (∫ η in b₀..t, gCell u v a₁ η)) ^ 2 at hg_val
          have hu_eq : u_fn s = (r / g₁) * ∫ ξ in s..a₁, gCell u v ξ b₀ := by
            dsimp only [u_fn]; congr 1
            refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
            rw [Set.uIcc_of_le hs.2] at hξ
            have hξ_cc : ξ ∈ Set.Icc a₀ a₁ := ⟨hs.1.trans hξ.1, hξ.2⟩
            dsimp [gb, g_bot]; rw [hcx_id hξ_cc, hcut_x_one hξ_cc, mul_one]
          have hv_eq : v_p t = ∫ η in b₀..t, gCell u v a₁ η := by
            dsimp only [v_p]
            refine intervalIntegral.integral_congr fun η hη ↦ ?_
            rw [Set.uIcc_of_le ht.1] at hη
            have hη_cc : η ∈ Set.Icc b₀ b₁ := ⟨hη.1, hη.2.trans ht.2⟩
            dsimp [gr_p, g_right]; rw [hcy_id hη_cc, hcut_yp_one hη_cc, mul_one]
          have hd_u : U - u_fn s ≠ 0 := by linarith [hu_ub s]
          have hd_v : 1 + U * v_p t ≠ 0 := by linarith [hvp_den_pos t]
          have hdiff : φ s - ψ t = (1 + u_fn s * v_p t) / ((U - u_fn s) * (1 + U * v_p t)) := by
            dsimp only [φ, ψ]
            rw [div_sub_div _ _ hd_u hd_v,
              div_eq_div_iff (mul_ne_zero hd_u hd_v) (mul_ne_zero hd_u hd_v)]
            ring
          have h1uv : 1 + u_fn s * v_p t =
              1 + (r / g₁) * (∫ ξ in s..a₁, gCell u v ξ b₀) * (∫ η in b₀..t, gCell u v a₁ η) := by
            rw [hu_eq, hv_eq]
          have h1uv_ne : 1 + u_fn s * v_p t ≠ 0 := by linarith
          have hφψ_ne : φ s - ψ t ≠ 0 := by
            rw [hdiff]; exact div_ne_zero h1uv_ne (mul_ne_zero hd_u hd_v)
          refine ⟨sub_ne_zero.mp hφψ_ne, ?_⟩
          rw [(hφ_hd s).deriv, (hψ_hd t).deriv, hdiff, hg_val, ← h1uv]
          have hgb_s : gb s = gCell u v s b₀ := by
            dsimp [gb, g_bot]; rw [hcx_id hs, hcut_x_one hs, mul_one]
          have hgr_t : gr_p t = gCell u v a₁ t := by
            dsimp [gr_p, g_right]; rw [hcy_id ht, hcut_yp_one ht, mul_one]
          rw [hgb_s, hgr_t]
          generalize U - u_fn s = Du at hd_u ⊢
          generalize 1 + U * v_p t = Dv at hd_v ⊢
          generalize 1 + u_fn s * v_p t = D1 at h1uv_ne ⊢
          field_simp [hr_pos.ne', hg₁_pos.ne', hd_u, hd_v, h1uv_ne]
    · -- Inactive cell `I u v = false`: `gCell u v = 0`, choose constant `φ = 0`, `ψ = 1`.
      have hIf : I u v = false := Bool.eq_false_iff.mpr hIuv
      refine ⟨fun _ ↦ 0, fun _ ↦ 1, ⟨differentiable_const 0, ?_, differentiable_const 1, ?_⟩,
        fun ht ↦ absurd ht hIuv, fun s hs t ht ↦ ⟨by norm_num, ?_⟩⟩
      · simp [continuous_const]
      · simp [continuous_const]
      · rw [hg.2.2.2.2.2.1 u v hIf (s, t) ⟨hs, ht⟩]; simp
  choose φCell ψCell hspec using hcell_ex
  exact ⟨φCell, ψCell, fun u v ↦ (hspec u v).1, fun u v ↦ (hspec u v).2.1,
    fun u v ↦ (hspec u v).2.2⟩

/-- **Proposition 4.1 (`Proposition_two_functions`, `6v_perm4.tex:678-684`, `OnePoint ℝ` statement
carrier)**: lifts `proposition_two_functions` to continuous maps into `ℝ ∪ {∞} = OnePoint ℝ` taking
`∞` at most once on each cell interval (`Subsingleton`). -/
theorem proposition_two_functions_onePoint {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {r c C : ℝ} (hr : r ≠ 0) (hc : 0 < c)
    {h : HeightFun} {g : ℝ × ℝ → ℝ} {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell)
    (hel : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 < x₁ → x₁ ≤ x₂ → x₂ < 1 → 0 < y₁ → y₁ ≤ y₂ → y₂ < 1 →
      0 < quadLimLL g x₁ y₁ → 0 < quadLimRR g x₂ y₂ →
      0 < quadLimLR g x₁ y₂ → 0 < quadLimRL g x₂ y₁ →
      Real.log ((quadLimLL g x₁ y₁ * quadLimRR g x₂ y₂) /
        (quadLimLR g x₁ y₂ * quadLimRL g x₂ y₁)) -
          2 * r * ∫ t in y₁..y₂, ∫ s in x₁..x₂, g (s, t) = 0) :
    ∃ (φExt ψExt : Fin k → Fin l → ℝ → OnePoint ℝ) (φCell ψCell : Fin k → Fin l → ℝ → ℝ),
      (∀ u v, ContinuousOn (φExt u v) (Set.Icc (x u.castSucc) (x u.succ)) ∧
        {s ∈ Set.Icc (x u.castSucc) (x u.succ) | φExt u v s = ∞}.Subsingleton ∧
        (∀ s, φExt u v s = (φCell u v s : OnePoint ℝ))) ∧
      (∀ u v, ContinuousOn (ψExt u v) (Set.Icc (y v.castSucc) (y v.succ)) ∧
        {t ∈ Set.Icc (y v.castSucc) (y v.succ) | ψExt u v t = ∞}.Subsingleton ∧
        (∀ t, ψExt u v t = (ψCell u v t : OnePoint ℝ))) ∧
      (∀ u v, ∀ s ∈ Set.Icc (x u.castSucc) (x u.succ), ∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
        φCell u v s ≠ ψCell u v t ∧
          gCell u v s t = -(1 / r) * (deriv (φCell u v) s * deriv (ψCell u v) t) /
            (φCell u v s - ψCell u v t) ^ 2) := by
  obtain ⟨φCell, ψCell, hdiff, _, hans⟩ := proposition_two_functions hr hc hg hel
  refine ⟨fun u v s ↦ φCell u v s, fun u v t ↦ ψCell u v t, φCell, ψCell,
    fun u v ↦ ⟨(OnePoint.continuous_coe.comp (hdiff u v).1.continuous).continuousOn, ?_,
      fun _ ↦ rfl⟩,
    fun u v ↦ ⟨(OnePoint.continuous_coe.comp (hdiff u v).2.2.1.continuous).continuousOn, ?_,
      fun _ ↦ rfl⟩, hans⟩
  · intro s hs; exact absurd hs.2 (OnePoint.coe_ne_infty _)
  · intro t ht; exact absurd ht.2 (OnePoint.coe_ne_infty _)

end Papers.arxiv_2408_14446
end
