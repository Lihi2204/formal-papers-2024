module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15053.AngleWinding

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Guard Maximization and Existence of Maximal-Angle Optimal Guardings

This module establishes monotonicity of `guardAngle` under subarc extension at any fixed
non-vertex guard position (both interior and edge-interior), defines single-guard maximal
extension `maximizeGuard`, and proves the existence of an optimal maximal guarding `Γ*`
maximizing `(∑ guardAngle, ∑ span)` over reflex-bounded optimal guardings when no optimal
guarding places a guard in `candidateSetQ poly`.

## Main definitions

* `Papers.arxiv_2412_15053.maximizeGuard`: maximal extension of a guard's arc at fixed position.
* `Papers.arxiv_2412_15053.IsMaxAngleSpanGuarding`: optimal maximal guarding maximizing each
  guard's `(guardAngle, span)` under single-guard replacements preserving coverage.

## Main results

* `Papers.arxiv_2412_15053.cross_nonneg_of_sees_from_edgeInterior`: every visible point from an
  open edge interior lies in the closed left halfplane of the edge.
* `Papers.arxiv_2412_15053.guardAngle_mono_of_subarc`: monotonicity of `guardAngle` under
  arc containment at a fixed non-vertex guard position.
* `Papers.arxiv_2412_15053.exists_max_angle_span_guarding`: existence of an optimal maximal
  guarding `Γ*` satisfying `IsMaxAngleSpanGuarding` under the no-`Q` hypothesis.
-/

public section

namespace Papers.arxiv_2412_15053

open Set Filter Topology

/-! ### Edge-interior guards and monotonicity of `guardAngle` -/

/-- Every visible point `x` from a point `p` in the open interior of edge `e` lies in the closed
left halfplane `0 ≤ cross (poly (nextVertex e) - poly e) (x - p)`. -/
theorem cross_nonneg_of_sees_from_edgeInterior {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (e : Fin n) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {x : ℂ}
    (hsees : Sees poly (poly.edgePath ℝ e s₀) x) :
    0 ≤ cross (poly (nextVertex e) - poly e) (x - poly.edgePath ℝ e s₀) := by
  by_contra hneg; push Not at hneg
  have htIoo : (e.val : ℝ) + s₀ ∈ Ioo (e.val : ℝ) ((e.val : ℝ) + 1) :=
    ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
  obtain ⟨ρ, hρ, _, hright⟩ := exists_ball_edge_halfdisks hs hccw e htIoo
  have hbp : poly.boundaryParam ((e.val : ℝ) + s₀) = poly.edgePath ℝ e s₀ :=
    poly.boundaryParam_natCast_add e (Ioo_subset_Icc_self hs₀)
  rw [hbp] at hright
  set p := poly.edgePath ℝ e s₀
  set ue := poly (nextVertex e) - poly e
  have hxp_ne : x - p ≠ 0 := fun h0 => by rw [h0, cross_zero_right] at hneg; linarith
  have hxn : 0 < ‖x - p‖ := norm_pos_iff.mpr hxp_ne
  set τ := min (1 / 2 : ℝ) (ρ / (2 * ‖x - p‖))
  have hτ : 0 < τ := lt_min (by norm_num) (div_pos hρ (mul_pos two_pos hxn))
  set z := p + τ • (x - p)
  have hz_mem : z ∈ polyRegion poly :=
    hsees.segment_subset (by
      rw [segment_eq_image']
      exact ⟨τ, ⟨hτ.le, le_trans (min_le_left _ _) (by norm_num)⟩, rfl⟩)
  have hz_ball : z ∈ Metric.ball p ρ := by
    rw [Metric.mem_ball, dist_eq_norm, show z - p = τ • (x - p) by dsimp only [z]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
    have h1 : τ ≤ ρ / (2 * ‖x - p‖) := min_le_right _ _
    have h2 : ρ / (2 * ‖x - p‖) * ‖x - p‖ = ρ / 2 := by field_simp [hxn.ne']
    have h3 := (mul_le_mul_of_nonneg_right h1 hxn.le).trans h2.le
    linarith
  have hz_right : cross ue (z - poly e) < 0 := by
    have hp_eq : p = poly e + s₀ • ue := by
      dsimp only [p, ue]
      have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s₀
      change poly.edgePath ℝ e s₀ = _ at hl; rw [hl]; module
    have hsub : z - poly e = s₀ • ue + τ • (x - p) := by dsimp only [z]; rw [hp_eq]; module
    rw [hsub, cross_add_right, cross_smul_right, cross_self, mul_zero, zero_add, cross_smul_right]
    exact mul_neg_of_pos_of_neg hτ hneg
  exact hright ⟨hz_ball, hz_right⟩ hz_mem

/-- Exact formula for `arcWindAngle` in terms of `arg ((bp t - p) / de)` whenever every point on
`[s₁, s₂]` lies in the closed left halfplane of `de` and avoids `p`. -/
private theorem arcWindAngle_eq_arg_sub_of_halfplane {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) {p de : ℂ} (hde : de ≠ 0) {s₁ s₂ : ℝ}
    (hs₁₂ : s₁ ≤ s₂)
    (hcov : ∀ t ∈ Icc s₁ s₂, Sees poly p (poly.boundaryParam t))
    (hp_out : ∀ t ∈ Icc s₁ s₂, poly.boundaryParam t ≠ p)
    (him : ∀ t ∈ Icc s₁ s₂, 0 ≤ ((poly.boundaryParam t - p) / de).im) :
    arcWindAngle poly p s₁ s₂ =
      ((poly.boundaryParam s₂ - p) / de).arg - ((poly.boundaryParam s₁ - p) / de).arg := by
  set w : ℝ → ℂ := fun t => (poly.boundaryParam t - p) / de
  have hedge_sub : ∀ {j : ℤ} {u₁ u₂ : ℝ}, s₁ ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ s₂ →
      (j : ℝ) ≤ u₁ → u₂ ≤ (j : ℝ) + 1 →
      edgeAngleInc poly p u₁ u₂ = (w u₂).arg - (w u₁).arg := by
    intro j u₁ u₂ hu₁ hu₁₂ hu₂ hj₁ hj₂
    have hcov' : ∀ t ∈ Icc u₁ u₂, Sees poly p (poly.boundaryParam t) := fun t ht =>
      hcov t ⟨le_trans hu₁ ht.1, le_trans ht.2 hu₂⟩
    have hp' : ∀ t ∈ Icc u₁ u₂, poly.boundaryParam t ≠ p := fun t ht =>
      hp_out t ⟨le_trans hu₁ ht.1, le_trans ht.2 hu₂⟩
    have hb := edgeAngleInc_bounds hs hccw hj₁ hu₁₂ hj₂ hcov' hp'
    have h1 := Complex.arg_nonneg_iff.mpr (him u₁ ⟨hu₁, le_trans hu₁₂ hu₂⟩)
    have h2 := Complex.arg_nonneg_iff.mpr (him u₂ ⟨le_trans hu₁ hu₁₂, hu₂⟩)
    have hcoe : ((edgeAngleInc poly p u₁ u₂ : ℝ) : Real.Angle) =
        (((w u₂).arg - (w u₁).arg : ℝ) : Real.Angle) := by
      rw [hb.2.2, Real.Angle.coe_sub]
      have hdiv_eq : (poly.boundaryParam u₂ - p) / (poly.boundaryParam u₁ - p) = w u₂ / w u₁ := by
        dsimp only [w]; rw [div_div_div_cancel_right₀ hde]
      rw [hdiv_eq]
      exact Complex.arg_div_coe_angle
        (div_ne_zero (sub_ne_zero.mpr (hp' u₂ ⟨hu₁₂, le_rfl⟩)) hde)
        (div_ne_zero (sub_ne_zero.mpr (hp' u₁ ⟨le_rfl, hu₁₂⟩)) hde)
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe
    have hm0 : m = 0 := by
      have hlo : (-1 : ℝ) < (m : ℝ) := by
        nlinarith [Real.pi_pos, hb.1, Complex.arg_le_pi (w u₂)]
      have hhi : (m : ℝ) < (1 : ℝ) := by
        nlinarith [Real.pi_pos, hb.2.1, Complex.arg_le_pi (w u₁)]
      have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
      have hhi' : m < (1 : ℤ) := by exact_mod_cast hhi
      omega
    rw [hm0, Int.cast_zero, mul_zero] at hm; linarith
  suffices h : ∀ (N : ℕ) (u₁ u₂ : ℝ), s₁ ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ s₂ → ⌈u₂⌉ - ⌊u₁⌋ ≤ (N : ℤ) →
      arcWindAngle poly p u₁ u₂ = (w u₂).arg - (w u₁).arg by
    exact h (⌈s₂⌉ - ⌊s₁⌋).toNat s₁ s₂ le_rfl hs₁₂ le_rfl (Int.self_le_toNat _)
  intro N
  induction N with
  | zero =>
    intro u₁ u₂ hu₁ hu₁₂ hu₂ hle
    have hfl : (⌊u₁⌋ : ℝ) ≤ u₁ := Int.floor_le u₁
    have hce : u₂ ≤ (⌈u₂⌉ : ℝ) := Int.le_ceil u₂
    have hle' : (⌈u₂⌉ : ℝ) ≤ (⌊u₁⌋ : ℝ) := by exact_mod_cast (by omega : ⌈u₂⌉ ≤ ⌊u₁⌋)
    have heq : u₁ = u₂ := le_antisymm hu₁₂ (by linarith)
    subst heq
    have h0 : arcWindAngle poly p u₁ u₁ = 0 := by
      have hadd := arcWindAngle_add hs hccw (a := u₁) (c := u₁) (b := u₁) le_rfl le_rfl
        (fun t ht => hcov t ⟨le_trans hu₁ ht.1, le_trans ht.2 hu₂⟩)
        (fun t ht => hp_out t ⟨le_trans hu₁ ht.1, le_trans ht.2 hu₂⟩)
      linarith
    rw [h0, sub_self]
  | succ N ih =>
    intro u₁ u₂ hu₁ hu₁₂ hu₂ hle
    set j : ℤ := ⌊u₁⌋
    by_cases hsame : u₂ ≤ (j : ℝ) + 1
    · rw [arcWindAngle_eq_sum_of_bounds poly p (L := j) (R := j + 1)
        (Int.floor_le u₁) (by push_cast; exact hsame)]
      have hIco : Finset.Ico j (j + 1) = {j} := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hIco, Finset.sum_singleton, max_eq_left (Int.floor_le u₁), min_eq_left hsame]
      exact hedge_sub hu₁ hu₁₂ hu₂ (Int.floor_le u₁) hsame
    · push Not at hsame
      have hu₁_lt : u₁ < (j : ℝ) + 1 := Int.lt_floor_add_one u₁
      have hadd := arcWindAngle_add hs hccw hu₁_lt.le hsame.le
        (fun t ht => hcov t ⟨le_trans hu₁ ht.1, le_trans ht.2 hu₂⟩)
        (fun t ht => hp_out t ⟨le_trans hu₁ ht.1, le_trans ht.2 hu₂⟩)
      rw [← hadd]
      have h1 : arcWindAngle poly p u₁ ((j : ℝ) + 1) = (w ((j : ℝ) + 1)).arg - (w u₁).arg := by
        rw [arcWindAngle_eq_sum_of_bounds poly p (L := j) (R := j + 1)
          (Int.floor_le u₁) (by push_cast; exact le_rfl)]
        have hIco : Finset.Ico j (j + 1) = {j} := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hIco, Finset.sum_singleton, max_eq_left (Int.floor_le u₁), min_eq_left le_rfl]
        exact hedge_sub hu₁ hu₁_lt.le (le_trans hsame.le hu₂) (Int.floor_le u₁) le_rfl
      have hfl_j1 : ⌊(j : ℝ) + 1⌋ = j + 1 := by
        rw [show (j : ℝ) + 1 = ((j + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
      have h2 := ih ((j : ℝ) + 1) u₂ (le_trans hu₁ hu₁_lt.le) hsame.le hu₂ (by rw [hfl_j1]; omega)
      linarith

/-- Exact formula for `guardAngle` when `g.pos` is a non-vertex point lying in the interior of
`g.arc` (`poly.boundaryParam t_g = g.pos` for some `t_g ∈ Ioo g.startParam g.endParam`). -/
theorem guardAngle_of_pos_mem_arc {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (g : ContiguousGuard poly)
    (hnv : ∀ i : Fin n, g.pos ≠ poly i)
    (hspan : g.endParam - g.startParam < (n : ℝ))
    {t_g : ℝ} (htg_in : t_g ∈ Ioo g.startParam g.endParam)
    (htg_eq : poly.boundaryParam t_g = g.pos) :
    let k : ℤ := ⌊t_g⌋
    let e : Fin n := (ZMod.finEquiv n).symm k
    let de := poly (nextVertex e) - poly e
    let wa := (g.firstEndpoint - g.pos) / de
    let wb := (g.lastEndpoint - g.pos) / de
    0 ≤ wb.arg ∧ wb.arg ≤ wa.arg ∧ wa.arg ≤ Real.pi ∧
      guardAngle g = 2 * Real.pi - (wa.arg - wb.arg) := by
  intro k e de wa wb
  set s₀ : ℝ := t_g - (k : ℝ)
  have hs₀_Icc : s₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t_g), by linarith [Int.lt_floor_add_one t_g]⟩
  have hbp_g : g.pos = poly.edgePath ℝ e s₀ :=
    htg_eq.symm.trans (poly.boundaryParam_eq_edgePath k
      ⟨Int.floor_le t_g, (Int.lt_floor_add_one t_g).le⟩)
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_Icc.1 fun h0 =>
    hnv e (by rw [hbp_g, ← h0]; simp [Polygon.edgePath])
  have hs₀_lt1 : s₀ < 1 := lt_of_le_of_ne hs₀_Icc.2 fun h1 =>
    hnv (nextVertex e) (by rw [hbp_g, h1]; simp [Polygon.edgePath, nextVertex_eq_finRotate])
  have hde_ne : de ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
  have hne_g : ∀ t ∈ Icc g.startParam g.endParam, t ≠ t_g → poly.boundaryParam t ≠ g.pos := by
    intro t ht hne heq
    obtain ⟨c, hc⟩ := (boundaryParam_eq_iff_exists_int_period hs).mp (heq.trans htg_eq.symm)
    have hc0 : c = 0 := by
      have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
      have h1 : -(n : ℝ) < (c : ℝ) * (n : ℝ) := by linarith [ht.1, ht.2, htg_in.1, htg_in.2]
      have h2 : (c : ℝ) * (n : ℝ) < (n : ℝ) := by linarith [ht.1, ht.2, htg_in.1, htg_in.2]
      have hlo : (-1 : ℝ) < (c : ℝ) := by nlinarith
      have hhi : (c : ℝ) < (1 : ℝ) := by nlinarith
      have hlo' : (-1 : ℤ) < c := by exact_mod_cast hlo
      have hhi' : c < (1 : ℤ) := by exact_mod_cast hhi
      omega
    rw [hc0, Int.cast_zero, zero_mul, add_zero] at hc; exact hne hc.symm
  set w : ℝ → ℂ := fun t => (poly.boundaryParam t - g.pos) / de
  have hwa_eq : wa = w g.startParam := by dsimp only [wa, w]; rw [ContiguousGuard.firstEndpoint_eq]
  have hwb_eq : wb = w g.endParam := by dsimp only [wb, w]; rw [ContiguousGuard.lastEndpoint_eq]
  have hw_im : ∀ t ∈ Icc g.startParam g.endParam, 0 ≤ (w t).im := fun t ht => by
    dsimp only [w]; rw [div_im_eq_cross_div_normSq]
    have hcr := cross_nonneg_of_sees_from_edgeInterior hs hccw e ⟨hs₀_pos, hs₀_lt1⟩
      (hbp_g ▸ g.covers t ht)
    rw [← hbp_g] at hcr; exact div_nonneg hcr (Complex.normSq_nonneg _)
  have hw_arg_bounds : ∀ t ∈ Icc g.startParam g.endParam, 0 ≤ (w t).arg ∧ (w t).arg ≤ Real.pi :=
    fun t ht => ⟨Complex.arg_nonneg_iff.mpr (hw_im t ht), Complex.arg_le_pi _⟩
  have hedge : ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
      poly.boundaryParam t - g.pos = (t - t_g) • de := fun t ht => by
    rw [poly.boundaryParam_eq_edgePath k ht, hbp_g]
    have hl1 := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) (t - (k : ℝ))
    have hl2 := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s₀
    change poly.edgePath ℝ e _ = _ at hl1 hl2
    rw [hl1, hl2]; dsimp only [s₀, de]; module
  set δ := min (min (t_g - g.startParam) (g.endParam - t_g)) (min s₀ (1 - s₀)) / 2
  have hδ : 0 < δ := by
    have : 0 < min (min (t_g - g.startParam) (g.endParam - t_g)) (min s₀ (1 - s₀)) :=
      lt_min (lt_min (by linarith [htg_in.1]) (by linarith [htg_in.2]))
        (lt_min hs₀_pos (by linarith))
    dsimp only [δ]; linarith
  have htL_in : t_g - δ ∈ Icc (k : ℝ) ((k : ℝ) + 1) := by
    have h1 : δ ≤ s₀ / 2 := div_le_div_of_nonneg_right
      (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
    dsimp only [s₀] at h1; exact ⟨by linarith, by linarith [Int.lt_floor_add_one t_g]⟩
  have htR_in : t_g + δ ∈ Icc (k : ℝ) ((k : ℝ) + 1) := by
    have h1 : δ ≤ (1 - s₀) / 2 := div_le_div_of_nonneg_right
      (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)
    dsimp only [s₀] at h1; exact ⟨by linarith [Int.floor_le t_g], by linarith⟩
  have htL_arc : g.startParam ≤ t_g - δ := by
    have h1 : δ ≤ (t_g - g.startParam) / 2 := div_le_div_of_nonneg_right
      (le_trans (min_le_left _ _) (min_le_left _ _)) (by norm_num)
    linarith [htg_in.1]
  have htR_arc : t_g + δ ≤ g.endParam := by
    have h1 : δ ≤ (g.endParam - t_g) / 2 := div_le_div_of_nonneg_right
      (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
    linarith [htg_in.2]
  have hwL : w (t_g - δ) = ((-δ : ℝ) : ℂ) := by
    dsimp only [w]; rw [hedge _ htL_in]
    have : (t_g - δ - t_g) • de = ((-δ : ℝ) : ℂ) * de := by
      rw [show t_g - δ - t_g = -δ by ring, Complex.real_smul]
    rw [this, mul_div_cancel_right₀ _ hde_ne]
  have hwR : w (t_g + δ) = ((δ : ℝ) : ℂ) := by
    dsimp only [w]; rw [hedge _ htR_in]
    have : (t_g + δ - t_g) • de = ((δ : ℝ) : ℂ) * de := by
      rw [show t_g + δ - t_g = δ by ring, Complex.real_smul]
    rw [this, mul_div_cancel_right₀ _ hde_ne]
  have hwL_arg : (w (t_g - δ)).arg = Real.pi := by
    rw [hwL]; exact Complex.arg_ofReal_of_neg (by linarith)
  have hwR_arg : (w (t_g + δ)).arg = 0 := by
    rw [hwR]; exact Complex.arg_ofReal_of_nonneg hδ.le
  have hwind_eq_sub : ∀ {s₁ s₂ : ℝ}, g.startParam ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ g.endParam →
      t_g ∉ Icc s₁ s₂ → arcWindAngle poly g.pos s₁ s₂ = (w s₂).arg - (w s₁).arg := by
    intro s₁ s₂ hs₁ hs₁₂ hs₂ hnot
    exact arcWindAngle_eq_arg_sub_of_halfplane hs hccw hde_ne hs₁₂
      (fun t ht => g.covers t ⟨le_trans hs₁ ht.1, le_trans ht.2 hs₂⟩)
      (fun t ht => hne_g t ⟨le_trans hs₁ ht.1, le_trans ht.2 hs₂⟩ fun h => hnot (h ▸ ht))
      (fun t ht => hw_im t ⟨le_trans hs₁ ht.1, le_trans ht.2 hs₂⟩)
  have hwb_le_wa : wb.arg ≤ wa.arg := by
    by_contra hlt; push Not at hlt
    let bad : Finset ℝ :=
      (Finset.univ.image fun i : Fin n => (poly i - g.pos).arg - de.arg) ∪
      (Finset.univ.image fun i : Fin n => (poly (nextVertex i) - poly i).arg - de.arg)
    obtain ⟨φ, hφ_in, hφ_ok⟩ := exists_angle_avoiding_finset hlt bad
    have hnotL : t_g ∉ Icc g.startParam (t_g - δ) := fun h => by linarith [h.2]
    have hnotR : t_g ∉ Icc (t_g + δ) g.endParam := fun h => by linarith [h.1]
    have hcontL : ContinuousOn
        (fun t => (w g.startParam).arg + arcWindAngle poly g.pos g.startParam t)
        (Icc g.startParam (t_g - δ)) :=
      continuousOn_const.add (continuousOn_arcWindAngle hs hccw
        (fun t ht => g.covers t ⟨ht.1, le_trans ht.2 (by linarith [htg_in.2])⟩)
        (fun t ht => hne_g t ⟨ht.1, le_trans ht.2 (by linarith [htg_in.2])⟩
          fun h => by linarith [ht.2]))
    have hcontR : ContinuousOn
        (fun t => (w (t_g + δ)).arg + arcWindAngle poly g.pos (t_g + δ) t)
        (Icc (t_g + δ) g.endParam) :=
      continuousOn_const.add (continuousOn_arcWindAngle hs hccw
        (fun t ht => g.covers t ⟨le_trans (by linarith [htg_in.1]) ht.1, ht.2⟩)
        (fun t ht => hne_g t ⟨le_trans (by linarith [htg_in.1]) ht.1, ht.2⟩
          fun h => by linarith [ht.1]))
    have hvalL_a : (w g.startParam).arg + arcWindAngle poly g.pos g.startParam g.startParam =
        wa.arg := by
      rw [hwind_eq_sub le_rfl le_rfl (by linarith [htg_in.2]) (fun h => by linarith [h.2,
        htg_in.1]),
        hwa_eq]; ring
    have hvalL_end : (w g.startParam).arg + arcWindAngle poly g.pos g.startParam (t_g - δ) =
        Real.pi := by
      rw [hwind_eq_sub le_rfl htL_arc (by linarith [htg_in.2]) hnotL, hwL_arg]; ring
    have hvalR_start : (w (t_g + δ)).arg + arcWindAngle poly g.pos (t_g + δ) (t_g + δ) = 0 := by
      rw [hwind_eq_sub (by linarith [htg_in.1]) le_rfl htR_arc (fun h => by linarith [h.1]),
        hwR_arg]; ring
    have hvalR_b : (w (t_g + δ)).arg + arcWindAngle poly g.pos (t_g + δ) g.endParam = wb.arg := by
      rw [hwind_eq_sub (by linarith [htg_in.1]) htR_arc le_rfl hnotR, hwb_eq]; ring
    have hφ_in_L : φ ∈ Icc
        ((w g.startParam).arg + arcWindAngle poly g.pos g.startParam g.startParam)
        ((w g.startParam).arg + arcWindAngle poly g.pos g.startParam (t_g - δ)) := by
      rw [hvalL_a, hvalL_end]
      exact ⟨hφ_in.1.le, le_trans hφ_in.2.le
        (hwb_eq ▸ (hw_arg_bounds g.endParam ⟨g.param_le, le_rfl⟩).2)⟩
    have hφ_in_R : φ ∈ Icc
        ((w (t_g + δ)).arg + arcWindAngle poly g.pos (t_g + δ) (t_g + δ))
        ((w (t_g + δ)).arg + arcWindAngle poly g.pos (t_g + δ) g.endParam) := by
      rw [hvalR_start, hvalR_b]
      exact ⟨le_trans (hwa_eq ▸ (hw_arg_bounds g.startParam ⟨le_rfl, g.param_le⟩).1) hφ_in.1.le,
        hφ_in.2.le⟩
    obtain ⟨t₁, ht₁, ht₁_eq⟩ := intermediate_value_Icc htL_arc hcontL hφ_in_L
    obtain ⟨t₂, ht₂, ht₂_eq⟩ := intermediate_value_Icc htR_arc hcontR hφ_in_R
    dsimp only at ht₁_eq ht₂_eq
    have hwt₁_arg : (w t₁).arg = φ := by
      rw [hwind_eq_sub le_rfl ht₁.1 (le_trans ht₁.2 (by linarith [htg_in.2]))
        (fun h => by linarith [h.2, ht₁.2])] at ht₁_eq
      linarith
    have hwt₂_arg : (w t₂).arg = φ := by
      rw [hwind_eq_sub (by linarith [htg_in.1]) ht₂.1 ht₂.2
        (fun h => by linarith [h.1, ht₂.1])] at ht₂_eq
      linarith
    set d : ℂ := Complex.exp (Complex.I * ((de.arg + φ : ℝ) : ℂ))
    have hd_ne : d ≠ 0 := Complex.exp_ne_zero _
    have hray_of_w : ∀ {t : ℝ} (ht : t ∈ Icc g.startParam g.endParam) (hne : t ≠ t_g),
        (w t).arg = φ → ∃ r : ℝ, 0 < r ∧ poly.boundaryParam t = g.pos + r • d := by
      intro t ht hne hwt
      have hut : poly.boundaryParam t - g.pos ≠ 0 := sub_ne_zero.mpr (hne_g t ht hne)
      have hdiv := Complex.arg_div_coe_angle hut hde_ne
      change ((w t).arg : Real.Angle) = _ at hdiv
      rw [hwt] at hdiv
      have harg_eq : ((poly.boundaryParam t - g.pos).arg : Real.Angle) =
          ((de.arg + φ : ℝ) : Real.Angle) := by
        rw [Real.Angle.coe_add]; exact eq_add_of_sub_eq' hdiv.symm
      have hexp_eq : Complex.exp (Complex.I * ((poly.boundaryParam t - g.pos).arg : ℂ)) = d := by
        obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp harg_eq
        dsimp only [d]
        have hsub : (poly.boundaryParam t - g.pos).arg = de.arg + φ + 2 * Real.pi * (m : ℝ) := by
          linarith
        rw [hsub, Complex.ofReal_add, mul_add, Complex.exp_add]
        have h1 : Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) = 1 := by
          rw [show Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) =
              (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
          exact Complex.exp_int_mul_two_pi_mul_I m
        rw [h1, mul_one]
      refine ⟨‖poly.boundaryParam t - g.pos‖, norm_pos_iff.mpr hut, ?_⟩
      have hpolar := Complex.norm_mul_exp_arg_mul_I (poly.boundaryParam t - g.pos)
      rw [mul_comm (Complex.arg _ : ℂ) Complex.I, hexp_eq] at hpolar
      rw [Complex.real_smul, hpolar]; abel
    have ht₁_in : t₁ ∈ Icc g.startParam g.endParam :=
      ⟨ht₁.1, le_trans ht₁.2 (by linarith [htg_in.2])⟩
    have ht₂_in : t₂ ∈ Icc g.startParam g.endParam :=
      ⟨le_trans (by linarith [htg_in.1]) ht₂.1, ht₂.2⟩
    obtain ⟨r₁, hr₁, hx₁⟩ := hray_of_w ht₁_in (by linarith [ht₁.2]) hwt₁_arg
    obtain ⟨r₂, hr₂, hx₂⟩ := hray_of_w ht₂_in (by linarith [ht₂.1]) hwt₂_arg
    have hr_ne : r₁ ≠ r₂ := by
      intro heq
      have hbp_eq : poly.boundaryParam t₁ = poly.boundaryParam t₂ := by rw [hx₁, hx₂, heq]
      obtain ⟨c, hc⟩ := (boundaryParam_eq_iff_exists_int_period hs).mp hbp_eq
      have hc0 : c = 0 := by
        have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
        have h1 : -(n : ℝ) < (c : ℝ) * (n : ℝ) := by
          linarith [ht₁_in.1, ht₁_in.2, ht₂_in.1, ht₂_in.2]
        have h2 : (c : ℝ) * (n : ℝ) < (n : ℝ) := by
          linarith [ht₁_in.1, ht₁_in.2, ht₂_in.1, ht₂_in.2]
        have hlo : (-1 : ℝ) < (c : ℝ) := by nlinarith
        have hhi : (c : ℝ) < (1 : ℝ) := by nlinarith
        have hlo' : (-1 : ℤ) < c := by exact_mod_cast hlo
        have hhi' : c < (1 : ℤ) := by exact_mod_cast hhi
        omega
      rw [hc0, Int.cast_zero, zero_mul, add_zero] at hc; linarith [ht₁.2, ht₂.1]
    have hnot_col_d : ∀ {z : ℂ}, z ≠ 0 → (z.arg - de.arg ∈ bad) → cross d z ≠ 0 := by
      intro z hz hmem hcr0
      have him0 : (z / d).im = 0 := by rw [div_im_eq_cross_div_normSq, hcr0, zero_div]
      have harg_div : (z / d).arg = 0 ∨ (z / d).arg = Real.pi := by
        rcases lt_or_gt_of_ne (show (z / d).re ≠ 0 from fun h0 =>
            div_ne_zero hz hd_ne (Complex.ext h0 him0)) with hneg | hpos
        · exact Or.inr (Complex.arg_eq_pi_iff.mpr ⟨hneg, him0⟩)
        · exact Or.inl (Complex.arg_eq_zero_iff.mpr ⟨hpos.le, him0⟩)
      have hd_arg : (d.arg : Real.Angle) = ((de.arg + φ : ℝ) : Real.Angle) := by
        dsimp only [d]; rw [mul_comm Complex.I _, Complex.arg_exp_mul_I]
        exact Real.Angle.coe_toIocMod _ _
      have hdiv_coe : (((z / d).arg : ℝ) : Real.Angle) =
          (z.arg : Real.Angle) - (d.arg : Real.Angle) :=
        Complex.arg_div_coe_angle hz hd_ne
      rw [hd_arg] at hdiv_coe
      rcases harg_div with h0 | hpi
      · rw [h0] at hdiv_coe
        have heqA : ((φ : ℝ) : Real.Angle) = ((z.arg - de.arg : ℝ) : Real.Angle) := by
          rw [Real.Angle.coe_add] at hdiv_coe
          rw [Real.Angle.coe_sub]
          have : (z.arg : Real.Angle) = (de.arg : Real.Angle) + (φ : Real.Angle) :=
            eq_of_sub_eq_zero hdiv_coe.symm
          rw [this]; abel
        obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp heqA
        exact hφ_ok _ hmem (2 * m) (by push_cast; linarith)
      · rw [hpi] at hdiv_coe
        have heqA : ((φ : ℝ) : Real.Angle) = ((z.arg - de.arg - Real.pi : ℝ) : Real.Angle) := by
          rw [Real.Angle.coe_add] at hdiv_coe
          rw [Real.Angle.coe_sub, Real.Angle.coe_sub]
          have : (z.arg : Real.Angle) - ((de.arg : Real.Angle) + (φ : Real.Angle)) =
              (Real.pi : Real.Angle) := hdiv_coe.symm
          rw [← this]; abel
        obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp heqA
        exact hφ_ok _ hmem (2 * m - 1) (by push_cast; linarith)
    exact no_two_visible_on_generic_ray hs hccw hd_ne
      (fun i hi => hnot_col_d (sub_ne_zero.mpr hi)
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
      (fun i => hnot_col_d (sub_ne_zero.mpr (hs.hasNondegenerateEdges i).symm)
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
      hr₁ hr₂ hr_ne hx₁ hx₂ (g.covers t₁ ht₁_in) (g.covers t₂ ht₂_in)
  have hwb_nn : 0 ≤ wb.arg := hwb_eq ▸ (hw_arg_bounds g.endParam ⟨g.param_le, le_rfl⟩).1
  have hwa_pi : wa.arg ≤ Real.pi := hwa_eq ▸ (hw_arg_bounds g.startParam ⟨le_rfl, g.param_le⟩).2
  refine ⟨hwb_nn, hwb_le_wa, hwa_pi, ?_⟩
  set u := g.firstEndpoint - g.pos
  set v := g.lastEndpoint - g.pos
  have hu : u ≠ 0 := by
    dsimp only [u]; rw [ContiguousGuard.firstEndpoint_eq]
    exact sub_ne_zero.mpr (hne_g g.startParam ⟨le_rfl, g.param_le⟩ (ne_of_lt htg_in.1))
  have hv : v ≠ 0 := by
    dsimp only [v]; rw [ContiguousGuard.lastEndpoint_eq]
    exact sub_ne_zero.mpr (hne_g g.endParam ⟨g.param_le, le_rfl⟩ (ne_of_gt htg_in.2))
  have hcoe : ((ccwAngle0 u v : ℝ) : Real.Angle) =
      ((2 * Real.pi - (wa.arg - wb.arg) : ℝ) : Real.Angle) := by
    rw [ccwAngle0_coe_angle]
    have hdiv : v / u = wb / wa := by
      dsimp only [wa, wb, u, v]; rw [div_div_div_cancel_right₀ hde_ne]
    rw [hdiv, Complex.arg_div_coe_angle (div_ne_zero hv hde_ne) (div_ne_zero hu hde_ne),
      Real.Angle.coe_sub, Real.Angle.coe_two_pi, zero_sub, Real.Angle.coe_sub]
    abel
  rcases eq_or_lt_of_le hwb_le_wa with heq | hlt
  · have hccw0 : ccwAngle0 u v = 0 := by
      rw [heq, sub_self, sub_zero, Real.Angle.coe_two_pi] at hcoe
      obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe
      have hm0 : m = 0 := by
        have h1 := ccwAngle0_nonneg u v; have h2 := ccwAngle0_lt_two_pi u v
        have hlo : (-1 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
        have hhi : (m : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
        have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
        have hhi' : m < (1 : ℤ) := by exact_mod_cast hhi
        omega
      rw [hm0, Int.cast_zero, mul_zero] at hm; linarith
    have hex : ∃ x ∈ g.arc, (x - g.pos).re * u.re + (x - g.pos).im * u.im ≤ 0 :=
      ⟨g.pos, by rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff]; exact ⟨t_g,
        Ioo_subset_Icc_self htg_in, htg_eq⟩,
        by simp⟩
    rw [heq, sub_self, sub_zero]
    exact guardAngle_eq_two_pi_of_dot_nonpos (sub_ne_zero.mp hu) (sub_ne_zero.mp hv) hccw0 hex
  · obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe
    have hm0 : m = 0 := by
      have h1 := ccwAngle0_nonneg u v; have h2 := ccwAngle0_lt_two_pi u v
      have hlo : (-1 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
      have hhi : (m : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
      have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
      have hhi' : m < (1 : ℤ) := by exact_mod_cast hhi
      omega
    rw [hm0, Int.cast_zero, mul_zero] at hm
    have heq : ccwAngle0 u v = 2 * Real.pi - (wa.arg - wb.arg) := by linarith
    have hne0 : ccwAngle0 u v ≠ 0 := by linarith [Real.pi_pos]
    rw [guardAngle_eq_coveringAngle_of_ne_zero (sub_ne_zero.mp hu) (sub_ne_zero.mp hv)
      (by rwa [ContiguousGuard.coveringAngle_eq]), ContiguousGuard.coveringAngle_eq, heq]

/-- **Monotonicity of `guardAngle` under subarc extension**: at a fixed non-vertex guard position,
extending a guard's covered arc (while keeping span `< n`) never decreases `guardAngle`. -/
theorem guardAngle_mono_of_subarc {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {g₁ g₂ : ContiguousGuard poly}
    (hpos : g₁.pos = g₂.pos)
    (hnv : ∀ i : Fin n, g₁.pos ≠ poly i)
    (ha : g₂.startParam ≤ g₁.startParam) (hb : g₁.endParam ≤ g₂.endParam)
    (hspan : g₂.endParam - g₂.startParam < (n : ℝ))
    (hf₂ : g₂.firstEndpoint ≠ g₂.pos) (hl₂ : g₂.lastEndpoint ≠ g₂.pos) :
    guardAngle g₁ ≤ guardAngle g₂ := by
  by_cases hzero₁ : g₁.firstEndpoint = g₁.pos ∨ g₁.lastEndpoint = g₁.pos
  · rw [guardAngle_of_eq_pos hzero₁]; exact guardAngle_nonneg g₂
  push Not at hzero₁
  have hf₁ : g₁.firstEndpoint ≠ g₁.pos := hzero₁.1
  have hl₁ : g₁.lastEndpoint ≠ g₁.pos := hzero₁.2
  by_cases hp_in₂ : ∃ t ∈ Icc g₂.startParam g₂.endParam, poly.boundaryParam t = g₂.pos
  · obtain ⟨t_g, htg_Icc, htg_eq⟩ := hp_in₂
    have htg_in₂ : t_g ∈ Ioo g₂.startParam g₂.endParam :=
      ⟨lt_of_le_of_ne htg_Icc.1 fun h => hf₂ (by rw [ContiguousGuard.firstEndpoint_eq, h, htg_eq]),
       lt_of_le_of_ne htg_Icc.2 fun h => hl₂ (by rw [ContiguousGuard.lastEndpoint_eq, ← h, htg_eq])⟩
    have h₂ := guardAngle_of_pos_mem_arc hs hccw g₂ (hpos ▸ hnv) hspan htg_in₂ htg_eq
    dsimp only at h₂
    set k : ℤ := ⌊t_g⌋
    set e : Fin n := (ZMod.finEquiv n).symm k
    set de := poly (nextVertex e) - poly e
    have hde_ne : de ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
    set s₀ : ℝ := t_g - (k : ℝ)
    have hs₀_Icc : s₀ ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t_g), by linarith [Int.lt_floor_add_one t_g]⟩
    have hbp_g : g₂.pos = poly.edgePath ℝ e s₀ :=
      htg_eq.symm.trans (poly.boundaryParam_eq_edgePath k
        ⟨Int.floor_le t_g, (Int.lt_floor_add_one t_g).le⟩)
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_Icc.1 fun h0 =>
      (hpos ▸ hnv) e (by rw [hbp_g, ← h0]; simp [Polygon.edgePath])
    have hs₀_lt1 : s₀ < 1 := lt_of_le_of_ne hs₀_Icc.2 fun h1 =>
      (hpos ▸ hnv) (nextVertex e) (by rw [hbp_g, h1]; simp [Polygon.edgePath,
        nextVertex_eq_finRotate])
    set w : ℝ → ℂ := fun t => (poly.boundaryParam t - g₂.pos) / de
    have hw_im : ∀ t ∈ Icc g₂.startParam g₂.endParam, 0 ≤ (w t).im := fun t ht => by
      dsimp only [w]; rw [div_im_eq_cross_div_normSq]
      have hcr := cross_nonneg_of_sees_from_edgeInterior hs hccw e ⟨hs₀_pos, hs₀_lt1⟩
        (hbp_g ▸ g₂.covers t ht)
      rw [← hbp_g] at hcr; exact div_nonneg hcr (Complex.normSq_nonneg _)
    have hne_g₂ : ∀ t ∈ Icc g₂.startParam g₂.endParam, t ≠ t_g → poly.boundaryParam t ≠ g₂.pos := by
      intro t ht hne heq
      obtain ⟨c, hc⟩ := (boundaryParam_eq_iff_exists_int_period hs).mp (heq.trans htg_eq.symm)
      have hc0 : c = 0 := by
        have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
        have h1 : -(n : ℝ) < (c : ℝ) * (n : ℝ) := by linarith [ht.1, ht.2, htg_Icc.1, htg_Icc.2]
        have h2 : (c : ℝ) * (n : ℝ) < (n : ℝ) := by linarith [ht.1, ht.2, htg_Icc.1, htg_Icc.2]
        have hlo : (-1 : ℝ) < (c : ℝ) := by nlinarith
        have hhi : (c : ℝ) < (1 : ℝ) := by nlinarith
        have hlo' : (-1 : ℤ) < c := by exact_mod_cast hlo
        have hhi' : c < (1 : ℤ) := by exact_mod_cast hhi
        omega
      rw [hc0, Int.cast_zero, zero_mul, add_zero] at hc; exact hne hc.symm
    by_cases htg_in₁ : t_g ∈ Icc g₁.startParam g₁.endParam
    · have htg_Ioo₁ : t_g ∈ Ioo g₁.startParam g₁.endParam :=
        ⟨lt_of_le_of_ne htg_in₁.1 fun h =>
            hf₁ (by rw [ContiguousGuard.firstEndpoint_eq, h, htg_eq, hpos]),
         lt_of_le_of_ne htg_in₁.2 fun h =>
            hl₁ (by rw [ContiguousGuard.lastEndpoint_eq, ← h, htg_eq, hpos])⟩
      have h₁ := guardAngle_of_pos_mem_arc hs hccw g₁ hnv (by linarith) htg_Ioo₁
        (htg_eq.trans hpos.symm)
      dsimp only at h₁
      have ha_mono : (w g₂.startParam).arg ≤ (w g₁.startParam).arg := by
        have hsub := arcWindAngle_eq_arg_sub_of_halfplane hs hccw hde_ne ha
          (fun t ht => g₂.covers t ⟨ht.1, le_trans ht.2 (le_trans g₁.param_le hb)⟩)
          (fun t ht => hne_g₂ t ⟨ht.1, le_trans ht.2 (le_trans g₁.param_le hb)⟩
            fun h => by linarith [ht.2, htg_Ioo₁.1])
          (fun t ht => hw_im t ⟨ht.1, le_trans ht.2 (le_trans g₁.param_le hb)⟩)
        have hnn := arcWindAngle_nonneg hs hccw
          (fun t ht => g₂.covers t ⟨ht.1, le_trans ht.2 (le_trans g₁.param_le hb)⟩)
          (fun t ht => hne_g₂ t ⟨ht.1, le_trans ht.2 (le_trans g₁.param_le hb)⟩
            fun h => by linarith [ht.2, htg_Ioo₁.1])
        dsimp only [w] at hsub ⊢; linarith
      have hb_mono : (w g₁.endParam).arg ≤ (w g₂.endParam).arg := by
        have hsub := arcWindAngle_eq_arg_sub_of_halfplane hs hccw hde_ne hb
          (fun t ht => g₂.covers t ⟨le_trans (le_trans ha g₁.param_le) ht.1, ht.2⟩)
          (fun t ht => hne_g₂ t ⟨le_trans (le_trans ha g₁.param_le) ht.1, ht.2⟩
            fun h => by linarith [ht.1, htg_Ioo₁.2])
          (fun t ht => hw_im t ⟨le_trans (le_trans ha g₁.param_le) ht.1, ht.2⟩)
        have hnn := arcWindAngle_nonneg hs hccw
          (fun t ht => g₂.covers t ⟨le_trans (le_trans ha g₁.param_le) ht.1, ht.2⟩)
          (fun t ht => hne_g₂ t ⟨le_trans (le_trans ha g₁.param_le) ht.1, ht.2⟩
            fun h => by linarith [ht.1, htg_Ioo₁.2])
        dsimp only [w] at hsub ⊢; linarith
      rw [h₁.2.2.2, h₂.2.2.2, hpos, ContiguousGuard.firstEndpoint_eq,
        ContiguousGuard.lastEndpoint_eq, ContiguousGuard.firstEndpoint_eq,
        ContiguousGuard.lastEndpoint_eq]
      dsimp only [w] at ha_mono hb_mono; linarith
    · have hne_g₁ : ∀ t ∈ Icc g₁.startParam g₁.endParam, poly.boundaryParam t ≠ g₁.pos :=
      fun t ht =>
        hpos.symm ▸ hne_g₂ t ⟨le_trans ha ht.1, le_trans ht.2 hb⟩ fun h => htg_in₁ (h ▸ ht)
      have hg₁_eq := guardAngle_eq_arcWindAngle hs hccw g₁ (by linarith) hne_g₁
      have hwind_eq := arcWindAngle_eq_arg_sub_of_halfplane hs hccw hde_ne g₁.param_le
        g₁.covers hne_g₁ (fun t ht => hpos.symm ▸ hw_im t ⟨le_trans ha ht.1, le_trans ht.2 hb⟩)
      have hnn_a := Complex.arg_nonneg_iff.mpr
        (hw_im g₁.startParam ⟨ha, le_trans g₁.param_le hb⟩)
      have hpi_b := Complex.arg_le_pi (w g₁.endParam)
      rw [hg₁_eq, hwind_eq, hpos, h₂.2.2.2]
      dsimp only [w] at hnn_a hpi_b
      linarith [h₂.1, h₂.2.2.1]
  · push Not at hp_in₂
    have hp_out₁ : ∀ t ∈ Icc g₁.startParam g₁.endParam, poly.boundaryParam t ≠ g₁.pos := fun t ht =>
      hpos.symm ▸ hp_in₂ t ⟨le_trans ha ht.1, le_trans ht.2 hb⟩
    rw [guardAngle_eq_arcWindAngle hs hccw g₁ (by linarith) hp_out₁,
        guardAngle_eq_arcWindAngle hs hccw g₂ hspan hp_in₂, hpos]
    have hadd1 := arcWindAngle_add hs hccw ha (le_trans g₁.param_le hb) g₂.covers hp_in₂
    have hadd2 := arcWindAngle_add hs hccw g₁.param_le hb
      (fun t ht => g₂.covers t ⟨le_trans ha ht.1, ht.2⟩)
      (fun t ht => hp_in₂ t ⟨le_trans ha ht.1, ht.2⟩)
    have hnn1 := arcWindAngle_nonneg hs hccw
      (fun t ht => g₂.covers t ⟨ht.1, le_trans ht.2 (le_trans g₁.param_le hb)⟩)
      (fun t ht => hp_in₂ t ⟨ht.1, le_trans ht.2 (le_trans g₁.param_le hb)⟩)
    have hnn2 := arcWindAngle_nonneg hs hccw
      (fun t ht => g₂.covers t ⟨le_trans (le_trans ha g₁.param_le) ht.1, ht.2⟩)
      (fun t ht => hp_in₂ t ⟨le_trans (le_trans ha g₁.param_le) ht.1, ht.2⟩)
    linarith

/-! ### Single-guard maximization `maximizeGuard` -/

private theorem isClosed_rightExtSet {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (g : ContiguousGuard poly) :
    IsClosed {b : ℝ | g.endParam ≤ b ∧ b ≤ g.startParam + (n : ℝ) ∧
      ∀ t ∈ Icc g.startParam b, Sees poly g.pos (poly.boundaryParam t)} := by
  have hcl_vis : IsClosed (visibilityRegion poly g.pos) := by
    have heq : visibilityRegion poly g.pos = coveringRegion poly {g.pos} := by
      ext z
      simp only [mem_visibilityRegion_iff, mem_coveringRegion_iff, mem_singleton_iff, forall_eq]
      exact ⟨fun h => ⟨h.right_mem, h.symm⟩, fun h => h.2.symm⟩
    rw [heq]; exact isClosed_coveringRegion hs {g.pos}
  refine isClosed_iff_forall_filter.mpr fun b l _ hle hlt => ?_
  have hmem : {b : ℝ | g.endParam ≤ b ∧ b ≤ g.startParam + (n : ℝ) ∧
      ∀ t ∈ Icc g.startParam b, Sees poly g.pos (poly.boundaryParam t)} ∈ l :=
    Filter.le_principal_iff.mp hle
  have h1 : g.endParam ≤ b :=
    ge_of_tendsto hlt (Filter.mem_of_superset hmem fun _ hx => hx.1)
  have h2 : b ≤ g.startParam + (n : ℝ) :=
    le_of_tendsto hlt (Filter.mem_of_superset hmem fun _ hx => hx.2.1)
  refine ⟨h1, h2, fun t ht => ?_⟩
  rcases lt_or_eq_of_le ht.2 with htb | hteq
  · have hev : ∀ᶠ y in l, (g.endParam ≤ y ∧ y ≤ g.startParam + (n : ℝ) ∧
        ∀ s ∈ Icc g.startParam y, Sees poly g.pos (poly.boundaryParam s)) ∧ t < y :=
      Filter.Eventually.and hmem (hlt (lt_mem_nhds htb))
    obtain ⟨y, hySR, hty⟩ := hev.exists
    exact hySR.2.2 t ⟨ht.1, hty.le⟩
  · rw [hteq]
    have hvis : ∀ᶠ y in l, poly.boundaryParam y ∈ visibilityRegion poly g.pos :=
      Filter.mem_of_superset hmem fun y hy =>
        mem_visibilityRegion_iff.mpr (hy.2.2 y ⟨le_trans g.param_le hy.1, le_rfl⟩)
    exact mem_visibilityRegion_iff.mp
      (hcl_vis.mem_of_tendsto ((poly.continuous_boundaryParam.tendsto b).comp hlt) hvis)

private theorem isClosed_leftExtSet {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (g : ContiguousGuard poly) {b' : ℝ} (hb' : g.endParam ≤ b') :
    IsClosed {a : ℝ | b' - (n : ℝ) ≤ a ∧ a ≤ g.startParam ∧
      ∀ t ∈ Icc a b', Sees poly g.pos (poly.boundaryParam t)} := by
  have hcl_vis : IsClosed (visibilityRegion poly g.pos) := by
    have heq : visibilityRegion poly g.pos = coveringRegion poly {g.pos} := by
      ext z
      simp only [mem_visibilityRegion_iff, mem_coveringRegion_iff, mem_singleton_iff, forall_eq]
      exact ⟨fun h => ⟨h.right_mem, h.symm⟩, fun h => h.2.symm⟩
    rw [heq]; exact isClosed_coveringRegion hs {g.pos}
  refine isClosed_iff_forall_filter.mpr fun a l _ hle hlt => ?_
  have hmem : {a : ℝ | b' - (n : ℝ) ≤ a ∧ a ≤ g.startParam ∧
      ∀ t ∈ Icc a b', Sees poly g.pos (poly.boundaryParam t)} ∈ l :=
    Filter.le_principal_iff.mp hle
  have h1 : b' - (n : ℝ) ≤ a :=
    ge_of_tendsto hlt (Filter.mem_of_superset hmem fun _ hx => hx.1)
  have h2 : a ≤ g.startParam :=
    le_of_tendsto hlt (Filter.mem_of_superset hmem fun _ hx => hx.2.1)
  refine ⟨h1, h2, fun t ht => ?_⟩
  rcases lt_or_eq_of_le ht.1 with hat | hteq
  · have hev : ∀ᶠ y in l, (b' - (n : ℝ) ≤ y ∧ y ≤ g.startParam ∧
        ∀ s ∈ Icc y b', Sees poly g.pos (poly.boundaryParam s)) ∧ y < t :=
      Filter.Eventually.and hmem (hlt (gt_mem_nhds hat))
    obtain ⟨y, hySL, hyt⟩ := hev.exists
    exact hySL.2.2 t ⟨hyt.le, ht.2⟩
  · rw [← hteq]
    have hvis : ∀ᶠ y in l, poly.boundaryParam y ∈ visibilityRegion poly g.pos :=
      Filter.mem_of_superset hmem fun y hy =>
        mem_visibilityRegion_iff.mpr
          (hy.2.2 y ⟨le_rfl, le_trans hy.2.1 (le_trans g.param_le hb')⟩)
    exact mem_visibilityRegion_iff.mp
      (hcl_vis.mem_of_tendsto ((poly.continuous_boundaryParam.tendsto a).comp hlt) hvis)

/-- Extend a contiguous guard `g` maximally CCW and then maximally CW at the same guard position
`g.pos`. -/
noncomputable def maximizeGuard {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (g : ContiguousGuard poly) : ContiguousGuard poly :=
  let SR : Set ℝ := {b | g.endParam ≤ b ∧ b ≤ g.startParam + (n : ℝ) ∧
      ∀ t ∈ Icc g.startParam b, Sees poly g.pos (poly.boundaryParam t)}
  let b' := sSup SR
  let hb'_in : b' ∈ SR :=
    (isClosed_rightExtSet hs g).csSup_mem
      ⟨g.endParam, le_rfl, by linarith [g.span_le], g.covers⟩
      ⟨g.startParam + (n : ℝ), fun _ hb => hb.2.1⟩
  let SL : Set ℝ := {a | b' - (n : ℝ) ≤ a ∧ a ≤ g.startParam ∧
      ∀ t ∈ Icc a b', Sees poly g.pos (poly.boundaryParam t)}
  let a' := sInf SL
  let ha'_in : a' ∈ SL :=
    (isClosed_leftExtSet hs g hb'_in.1).csInf_mem
      ⟨g.startParam, by linarith [hb'_in.2.1], le_rfl, hb'_in.2.2⟩
      ⟨b' - (n : ℝ), fun _ ha => ha.1⟩
  { pos := g.pos
    startParam := a'
    endParam := b'
    param_le := le_trans ha'_in.2.1 (le_trans g.param_le hb'_in.1)
    span_le := by linarith [ha'_in.1]
    pos_mem := g.pos_mem
    covers := ha'_in.2.2 }

theorem maximizeGuard_pos {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (g : ContiguousGuard poly) :
    (maximizeGuard hs g).pos = g.pos := by unfold maximizeGuard; rfl

theorem maximizeGuard_startParam_le {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (g : ContiguousGuard poly) :
    (maximizeGuard hs g).startParam ≤ g.startParam := by
  unfold maximizeGuard; dsimp only
  set SR : Set ℝ := {b | g.endParam ≤ b ∧ b ≤ g.startParam + (n : ℝ) ∧
      ∀ t ∈ Icc g.startParam b, Sees poly g.pos (poly.boundaryParam t)}
  have hb'_in : sSup SR ∈ SR :=
    (isClosed_rightExtSet hs g).csSup_mem
      ⟨g.endParam, le_rfl, by linarith [g.span_le], g.covers⟩
      ⟨g.startParam + (n : ℝ), fun _ hb => hb.2.1⟩
  exact csInf_le ⟨sSup SR - (n : ℝ), fun _ ha => ha.1⟩
    ⟨by linarith [hb'_in.2.1], le_rfl, hb'_in.2.2⟩

theorem maximizeGuard_le_endParam {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (g : ContiguousGuard poly) :
    g.endParam ≤ (maximizeGuard hs g).endParam := by
  unfold maximizeGuard; dsimp only
  exact le_csSup ⟨g.startParam + (n : ℝ), fun _ hb => hb.2.1⟩
    ⟨le_rfl, by linarith [g.span_le], g.covers⟩

theorem maximizeGuard_arc_subset {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (g : ContiguousGuard poly) :
    g.arc ⊆ (maximizeGuard hs g).arc := by
  rintro _ hx
  rw [ContiguousGuard.arc_eq, mem_boundaryArc_iff] at hx ⊢
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨t, ⟨le_trans (maximizeGuard_startParam_le hs g) ht.1,
     le_trans ht.2 (maximizeGuard_le_endParam hs g)⟩, rfl⟩

theorem maximizeGuard_isMaximal {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (g : ContiguousGuard poly) :
    (maximizeGuard hs g).IsMaximal := by
  rw [ContiguousGuard.isMaximal_iff]
  have ha_le := maximizeGuard_startParam_le hs g
  have hb_ge := maximizeGuard_le_endParam hs g
  constructor
  · intro a' ha' hspan hcov
    have hmem : a' ∈ {a | (maximizeGuard hs g).endParam - (n : ℝ) ≤ a ∧ a ≤ g.startParam ∧
        ∀ t ∈ Icc a (maximizeGuard hs g).endParam, Sees poly g.pos (poly.boundaryParam t)} :=
      ⟨by linarith, le_trans ha'.le ha_le, hcov⟩
    have hle : (maximizeGuard hs g).startParam ≤ a' :=
      csInf_le ⟨(maximizeGuard hs g).endParam - (n : ℝ), fun _ ha => ha.1⟩ hmem
    linarith
  · intro b' hb' hspan hcov
    have hspan' : b' ≤ g.startParam + (n : ℝ) := by linarith
    have hmem : b' ∈ {b | g.endParam ≤ b ∧ b ≤ g.startParam + (n : ℝ) ∧
        ∀ t ∈ Icc g.startParam b, Sees poly g.pos (poly.boundaryParam t)} :=
      ⟨le_trans hb_ge hb'.le, hspan', fun t ht => hcov t ⟨le_trans ha_le ht.1, ht.2⟩⟩
    have hle : b' ≤ (maximizeGuard hs g).endParam :=
      le_csSup ⟨g.startParam + (n : ℝ), fun _ hb => hb.2.1⟩ hmem
    linarith

/-! ### Compact reflex-bounded optimal guardings and existence of `Γ*` -/

/-- A contiguous guarding `Γ` is `(guardAngle, span)`-maximal if it is optimal, every guard is
maximal, and no single guard can be replaced by another guard covering its arc with strictly larger
`guardAngle`, or equal `guardAngle` and strictly larger parameter span. -/
def IsMaxAngleSpanGuarding {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {m : ℕ}
    (Γ : ContiguousGuarding poly m) : Prop :=
  Γ.IsOptimal ∧
  (∀ i : Fin m, (Γ.guards i).IsMaximal) ∧
  (∀ (i : Fin m) (g' : ContiguousGuard poly),
    (Γ.guards i).arc ⊆ g'.arc →
    guardAngle g' ≤ guardAngle (Γ.guards i) ∧
    (guardAngle g' = guardAngle (Γ.guards i) →
      g'.endParam - g'.startParam ≤ (Γ.guards i).endParam - (Γ.guards i).startParam))

theorem IsMaxAngleSpanGuarding.isOptimal {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {m : ℕ}
    {Γ : ContiguousGuarding poly m} (h : IsMaxAngleSpanGuarding Γ) : Γ.IsOptimal := h.1

theorem IsMaxAngleSpanGuarding.isMaximal {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {m : ℕ}
    {Γ : ContiguousGuarding poly m} (h : IsMaxAngleSpanGuarding Γ) (i : Fin m) :
    (Γ.guards i).IsMaximal := h.2.1 i

theorem IsMaxAngleSpanGuarding.le_of_arc_subset {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {m : ℕ}
    {Γ : ContiguousGuarding poly m} (h : IsMaxAngleSpanGuarding Γ) (i : Fin m)
    (g' : ContiguousGuard poly) (hsub : (Γ.guards i).arc ⊆ g'.arc) :
    guardAngle g' ≤ guardAngle (Γ.guards i) ∧
    (guardAngle g' = guardAngle (Γ.guards i) →
      g'.endParam - g'.startParam ≤ (Γ.guards i).endParam - (Γ.guards i).startParam) :=
  h.2.2 i g' hsub

private noncomputable def normalizeGuard {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) : ContiguousGuard poly :=
  let c : ℤ := -⌊g.startParam / (n : ℝ)⌋
  { pos := g.pos
    startParam := g.startParam + (c : ℝ) * (n : ℝ)
    endParam := g.endParam + (c : ℝ) * (n : ℝ)
    param_le := by linarith [g.param_le]
    span_le := by linarith [g.span_le]
    pos_mem := g.pos_mem
    covers := fun t ht => by
      have h1 : t - (c : ℝ) * (n : ℝ) ∈ Icc g.startParam g.endParam :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hbp : poly.boundaryParam t = poly.boundaryParam (t - (c : ℝ) * (n : ℝ)) := by
        conv_lhs => rw [show t = (t - (c : ℝ) * (n : ℝ)) + (c : ℝ) * (n : ℝ) by ring]
        exact boundaryParam_add_int_period poly _ c
      rw [hbp]; exact g.covers _ h1 }

private theorem normalizeGuard_startParam_mem {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) :
    (normalizeGuard g).startParam ∈ Ico (0 : ℝ) (n : ℝ) := by
  unfold normalizeGuard; dsimp only
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : (⌊g.startParam / (n : ℝ)⌋ : ℝ) ≤ g.startParam / (n : ℝ) := Int.floor_le _
  have h2 : g.startParam / (n : ℝ) < (⌊g.startParam / (n : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hn] at h1; rw [div_lt_iff₀ hn] at h2; push_cast
  exact ⟨by linarith, by linarith⟩

private theorem normalizeGuard_arc {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) : (normalizeGuard g).arc = g.arc := by
  ext x; simp only [ContiguousGuard.arc_eq, mem_boundaryArc_iff]
  unfold normalizeGuard; dsimp only
  set c : ℤ := -⌊g.startParam / (n : ℝ)⌋
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t - (c : ℝ) * (n : ℝ), ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    conv_rhs => rw [show t = (t - (c : ℝ) * (n : ℝ)) + (c : ℝ) * (n : ℝ) by ring]
    exact (boundaryParam_add_int_period poly _ c).symm
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t + (c : ℝ) * (n : ℝ), ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    exact boundaryParam_add_int_period poly t c

private theorem normalizeGuard_guardAngle {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) : guardAngle (normalizeGuard g) = guardAngle g := by
  have hf : (normalizeGuard g).firstEndpoint = g.firstEndpoint := by
    rw [ContiguousGuard.firstEndpoint_eq, ContiguousGuard.firstEndpoint_eq]
    unfold normalizeGuard; dsimp only
    exact boundaryParam_add_int_period poly _ _
  have hl : (normalizeGuard g).lastEndpoint = g.lastEndpoint := by
    rw [ContiguousGuard.lastEndpoint_eq, ContiguousGuard.lastEndpoint_eq]
    unfold normalizeGuard; dsimp only
    exact boundaryParam_add_int_period poly _ _
  have harc := normalizeGuard_arc g
  exact guardAngle_congr rfl hf hl harc

private theorem normalizeGuard_span {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (g : ContiguousGuard poly) :
    (normalizeGuard g).endParam - (normalizeGuard g).startParam = g.endParam - g.startParam := by
  unfold normalizeGuard; dsimp only; ring

private def K_good {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (m : ℕ) :
    Set (Fin m → ℂ × ℝ × ℝ) :=
  {f | (∀ i, (f i).1 ∈ polyRegion poly) ∧
       (∀ i, (f i).2.1 ∈ Icc (0 : ℝ) (n : ℝ) ∧ (f i).2.1 ≤ (f i).2.2 ∧
          (f i).2.2 - (f i).2.1 ≤ (n : ℝ)) ∧
       (∀ i, ∀ t ∈ Icc (f i).2.1 (f i).2.2, Sees poly (f i).1 (poly.boundaryParam t)) ∧
       (∀ x ∈ poly.boundary ℝ, ∃ i : Fin m, x ∈ boundaryArc poly (f i).2.1 (f i).2.2) ∧
       (∀ i, ∃ r₁ r₂ : Fin n, IsReflexVertex poly r₁ ∧ IsReflexVertex poly r₂ ∧
          poly r₁ ∈ segment ℝ (f i).1 (poly.boundaryParam (f i).2.1) ∧
          poly r₂ ∈ segment ℝ (f i).1 (poly.boundaryParam (f i).2.2))}

private noncomputable def toGuardOfK {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {m : ℕ}
    {f : Fin m → ℂ × ℝ × ℝ} (hf : f ∈ K_good poly m) (i : Fin m) : ContiguousGuard poly :=
  { pos := (f i).1
    startParam := (f i).2.1
    endParam := (f i).2.2
    param_le := (hf.2.1 i).2.1
    span_le := (hf.2.1 i).2.2
    pos_mem := hf.1 i
    covers := hf.2.2.1 i }

private noncomputable def toGuardingOfK {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {m : ℕ}
    {f : Fin m → ℂ × ℝ × ℝ} (hf : f ∈ K_good poly m) : ContiguousGuarding poly m :=
  { guards := toGuardOfK hf
    covers_boundary := fun x hx => by
      obtain ⟨i, hi⟩ := hf.2.2.2.1 x hx
      exact ⟨i, by rw [ContiguousGuard.arc_eq]; exact hi⟩ }

private theorem isClosed_sees_prod {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) :
    IsClosed {pq : ℂ × ℂ | Sees poly pq.1 pq.2} := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq pq hmem htend
  refine sees_iff.mpr fun z hz => ?_
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have ht : Tendsto (fun k => a • (seq k).1 + b • (seq k).2) atTop (𝓝 (a • pq.1 + b • pq.2)) :=
    (tendsto_const_nhds.smul (continuous_fst.tendsto pq |>.comp htend)).add
      (tendsto_const_nhds.smul (continuous_snd.tendsto pq |>.comp htend))
  exact (isCompact_polyRegion hs).isClosed.mem_of_tendsto ht
    (Filter.Eventually.of_forall fun k => (hmem k).segment_subset ⟨a, b, ha, hb, hab, rfl⟩)

private theorem isClosed_mem_segment_prod (c : ℂ) :
    IsClosed {pq : ℂ × ℂ | c ∈ segment ℝ pq.1 pq.2} := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq pq hmem htend
  have hex : ∀ k, ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • (seq k).1 + t • (seq k).2 = c := fun k => by
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hmem k
    exact ⟨b, ⟨hb, by linarith⟩, by rw [show 1 - b = a by linarith]; exact hcomb⟩
  choose t ht_in ht_eq using hex
  obtain ⟨t₀, ht₀_in, φ, hφ, ht₀⟩ := isCompact_Icc.isSeqCompact ht_in
  have hlim : Tendsto (fun k => (1 - t (φ k)) • (seq (φ k)).1 + t (φ k) • (seq (φ k)).2)
      atTop (𝓝 ((1 - t₀) • pq.1 + t₀ • pq.2)) :=
    ((tendsto_const_nhds.sub ht₀).smul
      (continuous_fst.tendsto pq |>.comp (htend.comp hφ.tendsto_atTop))).add
      (ht₀.smul (continuous_snd.tendsto pq |>.comp (htend.comp hφ.tendsto_atTop)))
  have hconst : Tendsto (fun k => (1 - t (φ k)) • (seq (φ k)).1 + t (φ k) • (seq (φ k)).2)
      atTop (𝓝 c) := by
    simp_rw [ht_eq]; exact tendsto_const_nhds
  exact ⟨1 - t₀, t₀, sub_nonneg.mpr ht₀_in.2, ht₀_in.1, by ring, tendsto_nhds_unique hlim hconst⟩

private theorem isCompact_K_good {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (m : ℕ) :
    IsCompact (K_good poly m) := by
  let box : Set (Fin m → ℂ × ℝ × ℝ) :=
    Set.univ.pi fun _ => polyRegion poly ×ˢ (Icc (0 : ℝ) (n : ℝ) ×ˢ Icc (0 : ℝ) (2 * (n : ℝ)))
  have hbox_comp : IsCompact box :=
    isCompact_univ_pi fun _ => (isCompact_polyRegion hs).prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : K_good poly m ⊆ box := fun f hf i _ => by
    refine ⟨hf.1 i, (hf.2.1 i).1, ?_, ?_⟩
    · linarith [(hf.2.1 i).1.1, (hf.2.1 i).2.1]
    · linarith [(hf.2.1 i).1.2, (hf.2.1 i).2.2]
  refine hbox_comp.of_isClosed_subset ?_ hsub
  rw [← isSeqClosed_iff_isClosed]
  intro seq f hmem htend
  have htend_i : ∀ i : Fin m, Tendsto (fun k => seq k i) atTop (𝓝 (f i)) := fun i =>
    (continuous_apply i).tendsto f |>.comp htend
  have htend_p : ∀ i, Tendsto (fun k => (seq k i).1) atTop (𝓝 (f i).1) := fun i =>
    continuous_fst.tendsto _ |>.comp (htend_i i)
  have htend_a : ∀ i, Tendsto (fun k => (seq k i).2.1) atTop (𝓝 (f i).2.1) := fun i =>
    (continuous_fst.comp continuous_snd).tendsto _ |>.comp (htend_i i)
  have htend_b : ∀ i, Tendsto (fun k => (seq k i).2.2) atTop (𝓝 (f i).2.2) := fun i =>
    (continuous_snd.comp continuous_snd).tendsto _ |>.comp (htend_i i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (isCompact_polyRegion hs).isClosed.mem_of_tendsto (htend_p i)
      (Filter.Eventually.of_forall fun k => (hmem k).1 i)
  · intro i
    refine ⟨⟨ge_of_tendsto (htend_a i) (Filter.Eventually.of_forall fun k => ((hmem k).2.1 i).1.1),
      le_of_tendsto (htend_a i) (Filter.Eventually.of_forall fun k => ((hmem k).2.1 i).1.2)⟩,
      le_of_tendsto_of_tendsto (htend_a i) (htend_b i)
        (Filter.Eventually.of_forall fun k => ((hmem k).2.1 i).2.1),
      le_of_tendsto ((htend_b i).sub (htend_a i))
        (Filter.Eventually.of_forall fun k => ((hmem k).2.1 i).2.2)⟩
  · intro i t ht
    let tk : ℕ → ℝ := fun k => max (seq k i).2.1 (min t (seq k i).2.2)
    have htk_in : ∀ k, tk k ∈ Icc (seq k i).2.1 (seq k i).2.2 := fun k =>
      ⟨le_max_left _ _, max_le ((hmem k).2.1 i).2.1 (min_le_right _ _)⟩
    have htk_lim : Tendsto tk atTop (𝓝 t) := by
      have h1 : Tendsto (fun k => max (seq k i).2.1 (min t (seq k i).2.2)) atTop
          (𝓝 (max (f i).2.1 (min t (f i).2.2))) :=
        (htend_a i).max ((tendsto_const_nhds (x := t)).min (htend_b i))
      rwa [min_eq_left ht.2, max_eq_right ht.1] at h1
    have hpq : Tendsto (fun k => ((seq k i).1, poly.boundaryParam (tk k))) atTop
        (𝓝 ((f i).1, poly.boundaryParam t)) :=
      (htend_p i).prodMk_nhds ((poly.continuous_boundaryParam.tendsto t).comp htk_lim)
    exact (isClosed_sees_prod hs).mem_of_tendsto hpq
      (Filter.Eventually.of_forall fun k => (hmem k).2.2.1 i (tk k) (htk_in k))
  · intro x hx
    have hex_i : ∀ k, ∃ i : Fin m, x ∈ boundaryArc poly (seq k i).2.1 (seq k i).2.2 := fun k =>
      (hmem k).2.2.2.1 x hx
    choose idx hidx using hex_i
    obtain ⟨i, hinf⟩ := Finite.exists_infinite_fiber idx
    have hfreq : ∀ N, ∃ k ≥ N, idx k = i := fun N => by
      by_contra hnot; push Not at hnot
      have hsub : idx ⁻¹' {i} ⊆ Set.Iio N := fun k hk => by
        by_contra hge; rw [Set.mem_Iio, not_lt] at hge; exact hnot k hge hk
      exact (Set.infinite_coe_iff.mp hinf) ((Set.finite_Iio N).subset hsub)
    choose nextK hnextK_ge hnextK_eq using hfreq
    let φ : ℕ → ℕ := Nat.rec (nextK 0) (fun _ prev => nextK (prev + 1))
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
      Nat.lt_of_succ_le (hnextK_ge (φ k + 1))
    have hφ_eq : ∀ k, idx (φ k) = i := fun k => by
      cases k with
      | zero => exact hnextK_eq 0
      | succ k' => exact hnextK_eq (φ k' + 1)
    have hmem_t : ∀ k, ∃ t ∈ Icc (seq (φ k) i).2.1 (seq (φ k) i).2.2,
        poly.boundaryParam t = x := fun k => mem_boundaryArc_iff.mp (hφ_eq k ▸ hidx (φ k))
    choose t ht_in ht_eq using hmem_t
    have ht_box : ∀ k, t k ∈ Icc (0 : ℝ) (2 * (n : ℝ)) := fun k =>
      ⟨le_trans ((hmem (φ k)).2.1 i).1.1 (ht_in k).1,
       le_trans (ht_in k).2 (by linarith [((hmem (φ k)).2.1 i).1.2, ((hmem (φ k)).2.1 i).2.2])⟩
    obtain ⟨t₀, _, ψ, hψ_strict, ht₀⟩ := isCompact_Icc.isSeqCompact ht_box
    have hcomp := hφ_strict.comp hψ_strict
    have ht₀_lo : (f i).2.1 ≤ t₀ :=
      le_of_tendsto_of_tendsto ((htend_a i).comp hcomp.tendsto_atTop) ht₀
        (Filter.Eventually.of_forall fun k => (ht_in (ψ k)).1)
    have ht₀_hi : t₀ ≤ (f i).2.2 :=
      le_of_tendsto_of_tendsto ht₀ ((htend_b i).comp hcomp.tendsto_atTop)
        (Filter.Eventually.of_forall fun k => (ht_in (ψ k)).2)
    have hbp_eq : poly.boundaryParam t₀ = x := by
      have h1 := (poly.continuous_boundaryParam.tendsto t₀).comp ht₀
      have h2 : Tendsto (fun k => poly.boundaryParam (t (ψ k))) atTop (𝓝 x) := by
        simp_rw [ht_eq]; exact tendsto_const_nhds
      exact tendsto_nhds_unique h1 h2
    exact ⟨i, mem_boundaryArc_iff.mpr ⟨t₀, ⟨ht₀_lo, ht₀_hi⟩, hbp_eq⟩⟩
  · intro i
    have hex_r : ∀ k, ∃ p : Fin n × Fin n, IsReflexVertex poly p.1 ∧ IsReflexVertex poly p.2 ∧
        poly p.1 ∈ segment ℝ (seq k i).1 (poly.boundaryParam (seq k i).2.1) ∧
        poly p.2 ∈ segment ℝ (seq k i).1 (poly.boundaryParam (seq k i).2.2) := fun k => by
      obtain ⟨r₁, r₂, h1, h2, h3, h4⟩ := (hmem k).2.2.2.2 i
      exact ⟨(r₁, r₂), h1, h2, h3, h4⟩
    choose r hr using hex_r
    obtain ⟨⟨r₁, r₂⟩, hinf⟩ := Finite.exists_infinite_fiber r
    have hfreq : ∀ N, ∃ k ≥ N, r k = (r₁, r₂) := fun N => by
      by_contra hnot; push Not at hnot
      have hsub : r ⁻¹' {(r₁, r₂)} ⊆ Set.Iio N := fun k hk => by
        by_contra hge; rw [Set.mem_Iio, not_lt] at hge; exact hnot k hge hk
      exact (Set.infinite_coe_iff.mp hinf) ((Set.finite_Iio N).subset hsub)
    choose nextK hnextK_ge hnextK_eq using hfreq
    let φ : ℕ → ℕ := Nat.rec (nextK 0) (fun _ prev => nextK (prev + 1))
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
      Nat.lt_of_succ_le (hnextK_ge (φ k + 1))
    have hφ_eq : ∀ k, r (φ k) = (r₁, r₂) := fun k => by
      cases k with
      | zero => exact hnextK_eq 0
      | succ k' => exact hnextK_eq (φ k' + 1)
    have h0 := hr (φ 0); rw [hφ_eq 0] at h0
    refine ⟨r₁, r₂, h0.1, h0.2.1, ?_, ?_⟩
    · have hpq : Tendsto (fun k => ((seq (φ k) i).1, poly.boundaryParam (seq (φ k) i).2.1))
          atTop (𝓝 ((f i).1, poly.boundaryParam (f i).2.1)) :=
        ((htend_p i).comp hφ_strict.tendsto_atTop).prodMk_nhds
          ((poly.continuous_boundaryParam.tendsto (f i).2.1).comp
            ((htend_a i).comp hφ_strict.tendsto_atTop))
      exact (isClosed_mem_segment_prod (poly r₁)).mem_of_tendsto hpq
        (Filter.Eventually.of_forall fun k => by
          have hk := hr (φ k); rw [hφ_eq k] at hk; exact hk.2.2.1)
    · have hpq : Tendsto (fun k => ((seq (φ k) i).1, poly.boundaryParam (seq (φ k) i).2.2))
          atTop (𝓝 ((f i).1, poly.boundaryParam (f i).2.2)) :=
        ((htend_p i).comp hφ_strict.tendsto_atTop).prodMk_nhds
          ((poly.continuous_boundaryParam.tendsto (f i).2.2).comp
            ((htend_b i).comp hφ_strict.tendsto_atTop))
      exact (isClosed_mem_segment_prod (poly r₂)).mem_of_tendsto hpq
        (Filter.Eventually.of_forall fun k => by
          have hk := hr (φ k); rw [hφ_eq k] at hk; exact hk.2.2.2)

/-- **Existence of `(guardAngle, span)`-maximal optimal guarding `Γ*`**: if `poly` is a
non-star-shaped simple CCW polygon and no optimal contiguous guarding places a guard in
`candidateSetQ poly`, then there exists an optimal maximal guarding `Γ*` satisfying
`IsMaxAngleSpanGuarding Γ*`. -/
theorem exists_max_angle_span_guarding {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    (hnoQ : ∀ (m : ℕ) (Γ : ContiguousGuarding poly m),
      Γ.IsOptimal → ∀ i : Fin m, (Γ.guards i).pos ∉ candidateSetQ poly) :
    ∃ Γ : ContiguousGuarding poly (optGuardNumber poly), IsMaxAngleSpanGuarding Γ := by
  classical
  set m := optGuardNumber poly
  have hK_good_props : ∀ {f : Fin m → ℂ × ℝ × ℝ} (hf : f ∈ K_good poly m) (i : Fin m),
      (∀ v : Fin n, (toGuardOfK hf i).pos ≠ poly v) ∧
      (toGuardOfK hf i).firstEndpoint ≠ (toGuardOfK hf i).pos ∧
      (toGuardOfK hf i).lastEndpoint ≠ (toGuardOfK hf i).pos := by
    intro f hf i
    have hnotQ : (toGuardOfK hf i).pos ∉ candidateSetQ poly :=
      hnoQ m (toGuardingOfK hf) (ContiguousGuarding.isOptimal_iff.mpr rfl) i
    have hnv : ∀ v : Fin n, (toGuardOfK hf i).pos ≠ poly v := fun v hv =>
      hnotQ (mem_candidateSetQ_iff.mpr (Or.inl ⟨v, hv⟩))
    obtain ⟨r₁, r₂, _, _, hr₁, hr₂⟩ := hf.2.2.2.2 i
    refine ⟨hnv, ?_, ?_⟩
    · intro h
      rw [ContiguousGuard.firstEndpoint_eq] at h
      change poly.boundaryParam (f i).2.1 = (f i).1 at h
      rw [h, segment_same] at hr₁
      exact hnv r₁ hr₁.symm
    · intro h
      rw [ContiguousGuard.lastEndpoint_eq] at h
      change poly.boundaryParam (f i).2.2 = (f i).1 at h
      rw [h, segment_same] at hr₂
      exact hnv r₂ hr₂.symm
  have hnorm_mem : ∀ {Γ : ContiguousGuarding poly m},
      (∀ i, (Γ.guards i).IsMaximal) →
      (fun i => ((normalizeGuard (Γ.guards i)).pos,
        (normalizeGuard (Γ.guards i)).startParam,
        (normalizeGuard (Γ.guards i)).endParam)) ∈ K_good poly m := by
    intro Γ hmax
    refine ⟨fun i => (normalizeGuard (Γ.guards i)).pos_mem,
      fun i => ⟨Ico_subset_Icc_self (normalizeGuard_startParam_mem (Γ.guards i)),
        (normalizeGuard (Γ.guards i)).param_le, (normalizeGuard (Γ.guards i)).span_le⟩,
      fun i => (normalizeGuard (Γ.guards i)).covers,
      fun x hx => ?_, fun i => ?_⟩
    · obtain ⟨i, hi⟩ := Γ.covers_boundary x hx
      exact ⟨i, by rw [← ContiguousGuard.arc_eq, normalizeGuard_arc]; exact hi⟩
    · obtain ⟨⟨_, r₁, hr₁_ref, _, hr₁_seg, _⟩, ⟨_, r₂, hr₂_ref, _, hr₂_seg, _⟩⟩ :=
        on_ray_lemma hs hccw hnotStar (Γ.guards i) (hmax i)
      refine ⟨r₁, r₂, hr₁_ref, hr₂_ref, ?_, ?_⟩
      · have hf : poly.boundaryParam (normalizeGuard (Γ.guards i)).startParam =
            (Γ.guards i).firstEndpoint := by
          rw [ContiguousGuard.firstEndpoint_eq]; unfold normalizeGuard; dsimp only
          exact boundaryParam_add_int_period poly _ _
        rw [hf]; exact hr₁_seg
      · have hl : poly.boundaryParam (normalizeGuard (Γ.guards i)).endParam =
            (Γ.guards i).lastEndpoint := by
          rw [ContiguousGuard.lastEndpoint_eq]; unfold normalizeGuard; dsimp only
          exact boundaryParam_add_int_period poly _ _
        rw [hl]; exact hr₂_seg
  have hK_ne : (K_good poly m).Nonempty := by
    obtain ⟨Γ₀, _⟩ := exists_optimal_guarding hs
    let Γ₁ : ContiguousGuarding poly m :=
      { guards := fun i => maximizeGuard hs (Γ₀.guards i)
        covers_boundary := fun x hx => by
          obtain ⟨i, hi⟩ := Γ₀.covers_boundary x hx
          exact ⟨i, maximizeGuard_arc_subset hs (Γ₀.guards i) hi⟩ }
    exact ⟨_, hnorm_mem (Γ := Γ₁) fun i => maximizeGuard_isMaximal hs (Γ₀.guards i)⟩
  let F₁ : (Fin m → ℂ × ℝ × ℝ) → ℝ := fun f =>
    if hf : f ∈ K_good poly m then ∑ i : Fin m, guardAngle (toGuardOfK hf i) else 0
  have hF₁_bdd : BddAbove (F₁ '' K_good poly m) := by
    refine ⟨(m : ℝ) * (2 * Real.pi), ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    simp only [F₁, hf, ↓reduceDIte]
    calc ∑ i : Fin m, guardAngle (toGuardOfK hf i)
        ≤ ∑ _i : Fin m, (2 * Real.pi) := Finset.sum_le_sum fun i _ => guardAngle_le_two_pi _
      _ = (m : ℝ) * (2 * Real.pi) := by simp
  have hF₁_usc : ∀ {seq : ℕ → Fin m → ℂ × ℝ × ℝ} {f : Fin m → ℂ × ℝ × ℝ},
      (∀ k, seq k ∈ K_good poly m) → f ∈ K_good poly m →
      Tendsto seq atTop (𝓝 f) →
      ∀ ε > 0, ∀ᶠ k in atTop, F₁ (seq k) ≤ F₁ f + ε := by
    intro seq f hseq hf htend ε hε
    have hm_pos : 0 < m := pos_of_contiguousGuarding (toGuardingOfK hf)
    have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hev_i : ∀ i : Fin m, ∀ᶠ k in atTop,
        guardAngle (toGuardOfK (hseq k) i) ≤ guardAngle (toGuardOfK hf i) + ε / (m : ℝ) := by
      intro i
      have ht_i := (continuous_apply i).tendsto f |>.comp htend
      exact eventually_guardAngle_le hs hccw
        (fun k => toGuardOfK (hseq k) i) (toGuardOfK hf i)
        (continuous_fst.tendsto _ |>.comp ht_i)
        ((continuous_fst.comp continuous_snd).tendsto _ |>.comp ht_i)
        ((continuous_snd.comp continuous_snd).tendsto _ |>.comp ht_i)
        (hK_good_props hf i).2.1 (hK_good_props hf i).2.2 (ε / (m : ℝ)) (div_pos hε hm_r)
    have hev_all : ∀ᶠ k in atTop, ∀ i : Fin m,
        guardAngle (toGuardOfK (hseq k) i) ≤ guardAngle (toGuardOfK hf i) + ε / (m : ℝ) :=
      Filter.eventually_all.mpr fun i => hev_i i
    filter_upwards [hev_all] with k hk
    simp only [F₁, hseq k, hf, ↓reduceDIte]
    calc ∑ i : Fin m, guardAngle (toGuardOfK (hseq k) i)
        ≤ ∑ i : Fin m, (guardAngle (toGuardOfK hf i) + ε / (m : ℝ)) :=
          Finset.sum_le_sum fun i _ => hk i
      _ = (∑ i : Fin m, guardAngle (toGuardOfK hf i)) + (m : ℝ) * (ε / (m : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = (∑ i : Fin m, guardAngle (toGuardOfK hf i)) + ε := by
          rw [mul_div_cancel₀ _ hm_r.ne']
  set M₁ := sSup (F₁ '' K_good poly m)
  have hM₁_attained : ∃ f₁ ∈ K_good poly m, F₁ f₁ = M₁ := by
    have hex_seq : ∀ k : ℕ, ∃ f ∈ K_good poly m, M₁ - 1 / ((k : ℝ) + 1) < F₁ f := fun k => by
      have hlt : M₁ - 1 / ((k : ℝ) + 1) < sSup (F₁ '' K_good poly m) := by
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      obtain ⟨_, ⟨f, hf, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup (hK_ne.image F₁) hlt
      exact ⟨f, hf, hgt⟩
    choose seq hseq_in hseq_gt using hex_seq
    obtain ⟨f₁, hf₁, φ, hφ, hlim⟩ := (isCompact_K_good hs m).isSeqCompact hseq_in
    refine ⟨f₁, hf₁, le_antisymm (le_csSup hF₁_bdd ⟨f₁, hf₁, rfl⟩) ?_⟩
    by_contra hlt; push Not at hlt
    set ε := (M₁ - F₁ f₁) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hev1 := hF₁_usc (fun k => hseq_in (φ k)) hf₁ hlim ε hε
    have hev2 : ∀ᶠ k in atTop, 1 / (((φ k : ℕ) : ℝ) + 1) < ε := by
      have ht : Tendsto (fun k : ℕ => 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      exact ht.eventually (gt_mem_nhds hε)
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    have hstep := hseq_gt (φ k)
    dsimp only [ε] at hk1 hk2; linarith
  let K_max : Set (Fin m → ℂ × ℝ × ℝ) := {f ∈ K_good poly m | F₁ f = M₁}
  have hKmax_ne : K_max.Nonempty := by
    obtain ⟨f₁, hf₁, hM⟩ := hM₁_attained; exact ⟨f₁, hf₁, hM⟩
  have hKmax_comp : IsCompact K_max := by
    refine (isCompact_K_good hs m).of_isClosed_subset ?_ (fun _ hf => hf.1)
    rw [← isSeqClosed_iff_isClosed]
    intro seq f hmem htend
    have hf_in : f ∈ K_good poly m :=
      (isCompact_K_good hs m).isClosed.mem_of_tendsto htend
        (Filter.Eventually.of_forall fun k => (hmem k).1)
    refine ⟨hf_in, le_antisymm (le_csSup hF₁_bdd ⟨f, hf_in, rfl⟩) ?_⟩
    by_contra hlt; push Not at hlt
    obtain ⟨k, hk⟩ :=
      (hF₁_usc (fun k => (hmem k).1) hf_in htend ((M₁ - F₁ f) / 2) (by linarith)).exists
    rw [(hmem k).2] at hk; linarith
  let F₂ : (Fin m → ℂ × ℝ × ℝ) → ℝ := fun f => ∑ i : Fin m, ((f i).2.2 - (f i).2.1)
  have hF₂_cont : Continuous F₂ := by fun_prop
  obtain ⟨f_star, hf_star_max, hf_star_opt⟩ :=
    hKmax_comp.exists_isMaxOn hKmax_ne hF₂_cont.continuousOn
  have hf_star : f_star ∈ K_good poly m := hf_star_max.1
  let Γ_star : ContiguousGuarding poly m := toGuardingOfK hf_star
  have hreplace : ∀ (i : Fin m) (g' : ContiguousGuard poly),
      (Γ_star.guards i).arc ⊆ g'.arc →
      guardAngle g' ≤ guardAngle (Γ_star.guards i) ∧
      (guardAngle g' = guardAngle (Γ_star.guards i) →
        g'.endParam - g'.startParam ≤
          (Γ_star.guards i).endParam - (Γ_star.guards i).startParam) := by
    intro i g' hsub
    let g_max := maximizeGuard hs g'
    let g_norm := normalizeGuard g_max
    let Γ_new : ContiguousGuarding poly m :=
      { guards := Function.update Γ_star.guards i g_norm
        covers_boundary := fun x hx => by
          obtain ⟨j, hj⟩ := Γ_star.covers_boundary x hx
          by_cases hji : j = i
          · subst hji
            refine ⟨j, ?_⟩
            rw [Function.update_self, normalizeGuard_arc]
            exact maximizeGuard_arc_subset hs g' (hsub hj)
          · exact ⟨j, by rw [Function.update_of_ne hji]; exact hj⟩ }
    have hnotQ_g' : g'.pos ∉ candidateSetQ poly := by
      have h := hnoQ m Γ_new (ContiguousGuarding.isOptimal_iff.mpr rfl) i
      dsimp only [Γ_new] at h
      rw [Function.update_self] at h
      exact h
    have hnv_g' : ∀ v : Fin n, g'.pos ≠ poly v := fun v hv =>
      hnotQ_g' (mem_candidateSetQ_iff.mpr (Or.inl ⟨v, hv⟩))
    have hspan_gmax : g_max.endParam - g_max.startParam < (n : ℝ) := by
      refine lt_of_le_of_ne g_max.span_le fun heq => hnotStar ?_
      rw [isStarShaped_iff_sees_boundary hs]
      refine ⟨g_max.pos, g_max.pos_mem, fun x hx => ?_⟩
      rw [← boundaryArc_full_eq_boundary poly g_max.startParam, ← heq, add_sub_cancel] at hx
      exact g_max.sees_of_mem_arc (by rw [ContiguousGuard.arc_eq]; exact hx)
    obtain ⟨⟨hf_ne, r₁, hr₁_ref, _, hr₁_seg, _⟩, ⟨hl_ne, r₂, hr₂_ref, _, hr₂_seg, _⟩⟩ :=
      on_ray_lemma hs hccw hnotStar g_max (maximizeGuard_isMaximal hs g')
    have hang_le_max : guardAngle g' ≤ guardAngle g_max :=
      guardAngle_mono_of_subarc hs hccw (maximizeGuard_pos hs g').symm hnv_g'
        (maximizeGuard_startParam_le hs g') (maximizeGuard_le_endParam hs g')
        hspan_gmax hf_ne hl_ne
    let f_new : Fin m → ℂ × ℝ × ℝ :=
      Function.update f_star i (g_norm.pos, g_norm.startParam, g_norm.endParam)
    have hf_new_in : f_new ∈ K_good poly m := by
      refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun x hx => ?_, fun j => ?_⟩
      · by_cases hji : j = i
        · subst hji; simp [f_new, g_norm.pos_mem]
        · simp [f_new, hji, hf_star.1 j]
      · by_cases hji : j = i
        · subst hji; simp only [f_new, Function.update_self]
          exact ⟨Ico_subset_Icc_self (normalizeGuard_startParam_mem g_max),
            g_norm.param_le, g_norm.span_le⟩
        · simp [f_new, hji, hf_star.2.1 j]
      · by_cases hji : j = i
        · subst hji; simp only [f_new, Function.update_self]; exact g_norm.covers
        · simp only [f_new, Function.update_of_ne hji]; exact hf_star.2.2.1 j
      · obtain ⟨j, hj⟩ := Γ_new.covers_boundary x hx
        refine ⟨j, ?_⟩
        by_cases hji : j = i
        · subst hji; simp only [Γ_new, Function.update_self] at hj
          simp only [f_new, Function.update_self]
          rwa [← ContiguousGuard.arc_eq]
        · simp only [Γ_new, Function.update_of_ne hji] at hj
          simp only [f_new, Function.update_of_ne hji]
          rw [ContiguousGuard.arc_eq] at hj; exact hj
      · by_cases hji : j = i
        · subst hji; simp only [f_new, Function.update_self]
          refine ⟨r₁, r₂, hr₁_ref, hr₂_ref, ?_, ?_⟩
          · have hf : poly.boundaryParam g_norm.startParam = g_max.firstEndpoint := by
              rw [ContiguousGuard.firstEndpoint_eq]; unfold g_norm normalizeGuard; dsimp only
              exact boundaryParam_add_int_period poly _ _
            rw [hf]; exact hr₁_seg
          · have hl : poly.boundaryParam g_norm.endParam = g_max.lastEndpoint := by
              rw [ContiguousGuard.lastEndpoint_eq]; unfold g_norm normalizeGuard; dsimp only
              exact boundaryParam_add_int_period poly _ _
            rw [hl]; exact hr₂_seg
        · simp only [f_new, Function.update_of_ne hji]; exact hf_star.2.2.2.2 j
    have hF₁_le : F₁ f_new ≤ F₁ f_star := by
      rw [hf_star_max.2]; exact le_csSup hF₁_bdd ⟨f_new, hf_new_in, rfl⟩
    have hguard_eq : ∀ j : Fin m, j ≠ i →
        guardAngle (toGuardOfK hf_new_in j) = guardAngle (toGuardOfK hf_star j) := fun j hji => by
      have hteq : toGuardOfK hf_new_in j = toGuardOfK hf_star j := by
        ext <;> simp [toGuardOfK, f_new, hji]
      rw [hteq]
    have hguard_i : guardAngle (toGuardOfK hf_new_in i) = guardAngle g_max := by
      have hteq : toGuardOfK hf_new_in i = g_norm := by ext <;> simp [toGuardOfK, f_new]
      rw [hteq, normalizeGuard_guardAngle]
    have hsum_diff : F₁ f_new - F₁ f_star =
        guardAngle g_max - guardAngle (Γ_star.guards i) := by
      simp only [F₁, hf_new_in, hf_star, ↓reduceDIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, guardAngle (toGuardOfK hf_new_in j) =
          ∑ j ∈ Finset.univ.erase i, guardAngle (toGuardOfK hf_star j) :=
        Finset.sum_congr rfl fun j hj => hguard_eq j (Finset.ne_of_mem_erase hj)
      rw [hrest, hguard_i]
      change (guardAngle g_max + _) - (guardAngle (Γ_star.guards i) + _) = _
      ring
    have hgmax_le : guardAngle g_max ≤ guardAngle (Γ_star.guards i) := by linarith
    refine ⟨le_trans hang_le_max hgmax_le, fun heq => ?_⟩
    have hgmax_eq : guardAngle g_max = guardAngle (Γ_star.guards i) :=
      le_antisymm hgmax_le (heq ▸ hang_le_max)
    have hf_new_Kmax : f_new ∈ K_max := ⟨hf_new_in, by linarith [hf_star_max.2]⟩
    have hF₂_le : F₂ f_new ≤ F₂ f_star := hf_star_opt hf_new_Kmax
    have hF₂_diff : F₂ f_new - F₂ f_star =
        (g_max.endParam - g_max.startParam) -
          ((Γ_star.guards i).endParam - (Γ_star.guards i).startParam) := by
      dsimp only [F₂]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, ((f_new j).2.2 - (f_new j).2.1) =
          ∑ j ∈ Finset.univ.erase i, ((f_star j).2.2 - (f_star j).2.1) :=
        Finset.sum_congr rfl fun j hj => by simp [f_new, Finset.ne_of_mem_erase hj]
      rw [hrest]; simp only [f_new, Function.update_self]
      have hspan_eq : g_norm.endParam - g_norm.startParam = g_max.endParam - g_max.startParam :=
        normalizeGuard_span g_max
      rw [hspan_eq]
      change (g_max.endParam - g_max.startParam + _) -
        ((Γ_star.guards i).endParam - (Γ_star.guards i).startParam + _) = _
      ring
    have hspan_le_max : g'.endParam - g'.startParam ≤ g_max.endParam - g_max.startParam := by
      linarith [maximizeGuard_startParam_le hs g', maximizeGuard_le_endParam hs g']
    linarith
  have hmax_star : ∀ i : Fin m, (Γ_star.guards i).IsMaximal := by
    intro i
    let g_max := maximizeGuard hs (Γ_star.guards i)
    have hsub : (Γ_star.guards i).arc ⊆ g_max.arc := maximizeGuard_arc_subset hs _
    have hrep := hreplace i g_max hsub
    have hnotQ := hnoQ m Γ_star (ContiguousGuarding.isOptimal_iff.mpr rfl) i
    have hnv : ∀ v : Fin n, (Γ_star.guards i).pos ≠ poly v := fun v hv =>
      hnotQ (mem_candidateSetQ_iff.mpr (Or.inl ⟨v, hv⟩))
    have hspan_gmax : g_max.endParam - g_max.startParam < (n : ℝ) := by
      refine lt_of_le_of_ne g_max.span_le fun heq => hnotStar ?_
      rw [isStarShaped_iff_sees_boundary hs]
      refine ⟨g_max.pos, g_max.pos_mem, fun x hx => ?_⟩
      rw [← boundaryArc_full_eq_boundary poly g_max.startParam, ← heq, add_sub_cancel] at hx
      exact g_max.sees_of_mem_arc (by rw [ContiguousGuard.arc_eq]; exact hx)
    obtain ⟨⟨hf_ne, _⟩, ⟨hl_ne, _⟩⟩ :=
      on_ray_lemma hs hccw hnotStar g_max (maximizeGuard_isMaximal hs _)
    have hang_ge : guardAngle (Γ_star.guards i) ≤ guardAngle g_max :=
      guardAngle_mono_of_subarc hs hccw (maximizeGuard_pos hs _).symm hnv
        (maximizeGuard_startParam_le hs _) (maximizeGuard_le_endParam hs _) hspan_gmax hf_ne hl_ne
    have hspan_le := hrep.2 (le_antisymm hrep.1 hang_ge)
    have ha_eq : g_max.startParam = (Γ_star.guards i).startParam :=
      le_antisymm (maximizeGuard_startParam_le hs _)
        (by linarith [maximizeGuard_le_endParam hs (Γ_star.guards i)])
    have hb_eq : g_max.endParam = (Γ_star.guards i).endParam :=
      le_antisymm (by linarith [maximizeGuard_startParam_le hs (Γ_star.guards i)])
        (maximizeGuard_le_endParam hs _)
    have hgeq : Γ_star.guards i = g_max := by
      ext
      · exact (maximizeGuard_pos hs _).symm
      · exact ha_eq.symm
      · exact hb_eq.symm
    rw [hgeq]; exact maximizeGuard_isMaximal hs _
  exact ⟨Γ_star, ContiguousGuarding.isOptimal_iff.mpr rfl, hmax_star, hreplace⟩

end Papers.arxiv_2412_15053
