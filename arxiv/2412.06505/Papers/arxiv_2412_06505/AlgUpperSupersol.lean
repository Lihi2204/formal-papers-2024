module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emeric Bouin, Jérôme Coville, Xi Zhang,
"Acceleration or finite speed propagation in integro-differential equations with logarithmic Allee
effect", arXiv:2412.06505 (v1), https://arxiv.org/abs/2412.06505.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2412.06505/README.md.
-/

public import PaperLib.Analysis.PDE.NonlocalPropagation.Kernel
public import Papers.arxiv_2412_06505.Preliminaries
public import Papers.arxiv_2412_06505.AlgUpperODE
public import Papers.arxiv_2412_06505.AlgUpperEstimates
public import Papers.arxiv_2412_06505.AlgUpperDispersal

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Algebraic-Acceleration Super-Solution Tail Bound and PDE Inequality (`arXiv:2412.06505v1`)

This module formalizes the tail dispersal estimate (Lemma `\ref{apld}`), the super-solution PDE
inequality (Proposition `\ref{apubp}`), and a counterexample demonstrating the sign typo in
`\tilde p` at line 854 from Sections 3.1.2–3.1.3 of Emeric Bouin, Jérôme Coville, and Xi Zhang,
*Acceleration or finite speed propagation in integro-differential equations with logarithmic Allee
effect* (`arXiv:2412.06505v1`).

## Main declarations

- `Papers.«arxiv-2412.06505».AlgUpper.exists_nonlocalPVOp_superM_tail_bound_uniform`,
  `Papers.«arxiv-2412.06505».AlgUpper.exists_nonlocalPVOp_superM_tail_bound`: tail dispersal
  estimate (Lemma `\ref{apld}`) on `x ≥ x_ϱ(t)` with constants `C₂, C₃, C₄ > 0` and threshold
  `t‡ ≥ t^⋆` uniform across all `ρ ≥ r`.
- `Papers.«arxiv-2412.06505».AlgUpper.exists_rhoBar_tBar_superM_supersol`,
  `Papers.«arxiv-2412.06505».AlgUpper.exists_rhoBar_superM_supersol`: super-solution PDE
  inequality `∂_t m - D[m] - f(m) ≥ 0` on `x > x₁(t)` for `p ≥ p̃ + α β` and large `ρ, t`
  (Proposition `\ref{apubp}`).
- `Papers.«arxiv-2412.06505».AlgUpper.exists_superM_supersol_fail_of_p_lt_one_sub_beta`,
  `Papers.«arxiv-2412.06505».AlgUpper.not_superM_supersol_of_p_lt_one_sub_beta`: counterexample
  showing that when `0 < p < 1 - β` (which is permitted by the sign typo
  `\tilde p = 2 / (β(α + 1) - 1)` at line 854), `superM` fails the super-solution inequality for
  `canonicalSubexpKernel β` and `canonicalLogAllee α r` regardless of `ρ ≥ r` and `t ≥ t^⋆`.

## Source correspondence

- Lemma `\ref{apld}` (lines 853–1094): `exists_nonlocalPVOp_superM_tail_bound_uniform`,
  `exists_nonlocalPVOp_superM_tail_bound`.
- Proposition `\ref{apubp}` (lines 1097–1143): `exists_rhoBar_tBar_superM_supersol`,
  `exists_rhoBar_superM_supersol`.

## Formalization notes

- **Sign typo in `\tilde p` in Lemma `\ref{apld}` (`arXiv:2412.06505v1`, line 854 vs. lines 1053
  and 1135)**: Line 854 prints `\tilde p := 2 / (β(α + 1) - 1) < 0`, under which
  `\tilde p + α β < 0` allows all `p > 0` in Proposition `\ref{apubp}`. Lines 1053 and 1135 use
  the positive value `pTilde α β = 2 / (1 - β (α + 1)) > 2`. Under `0 < p < 1 - β`,
  `not_superM_supersol_of_p_lt_one_sub_beta` shows Proposition `\ref{apubp}` fails for
  `canonicalSubexpKernel β` and `canonicalLogAllee α r` for every `ρ ≥ r` and `t ≥ t^⋆`.
-/

public section

noncomputable section

open Filter MeasureTheory NonlocalPropagation Set
open scoped Topology

namespace Papers.arxiv_2412_06505.AlgUpper

/-! ### Section 1: Elementary Convexity, Scaling, and Asymptotic Threshold Helpers -/

private lemma one_mem_Ioc_two : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 2 := ⟨zero_lt_one, by norm_num⟩

private lemma isAlgUpperAdmissible_base {α β r ρ p L : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) : IsAlgUpperAdmissible α β r r p L :=
  (isAlgUpperAdmissible_iff _ _ _ _ _ _).mpr ⟨hP.alpha_pos, hP.beta_pos, hP.beta_lt, hP.r_pos,
    le_rfl, hP.p_pos, hP.one_le_L, hP.p_le_beta_one_sub_beta_L⟩

private lemma isAlgUpperAdmissible_of_ge {α β r ρ p L : ℝ}
    (hPr : IsAlgUpperAdmissible α β r r p L) (hρ : r ≤ ρ) : IsAlgUpperAdmissible α β r ρ p L :=
  (isAlgUpperAdmissible_iff _ _ _ _ _ _).mpr ⟨hPr.alpha_pos, hPr.beta_pos, hPr.beta_lt, hPr.r_pos,
    hρ, hPr.p_pos, hPr.one_le_L, hPr.p_le_beta_one_sub_beta_L⟩

private lemma superM_bdd {α β r ρ p L t : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (ht : tStar α r ≤ t) : ∃ M, ∀ y, |superM α β ρ p L t y| ≤ M :=
  ⟨1, fun y ↦ by rw [abs_of_pos (superM_pos _ _ _ _ _ _ _)]; exact superM_le_one hP ht y⟩

private lemma convexOn_le_max_endpoints {g : ℝ → ℝ} {a b y : ℝ}
    (hg : ConvexOn ℝ (Set.Icc a b) g) (hy : y ∈ Set.Icc a b) : g y ≤ max (g a) (g b) := by
  rcases eq_or_lt_of_le (hy.1.trans hy.2) with rfl | hab
  · exact (le_antisymm hy.2 hy.1) ▸ le_max_left _ _
  · set θ := (y - a) / (b - a)
    have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hy.1) (sub_pos.mpr hab).le
    have hθ₁ : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one (sub_pos.mpr hab)).mpr (by linarith [hy.2]))
    have hpt : (1 - θ) • a + θ • b = y := by
      simp only [smul_eq_mul, θ]; field_simp [(sub_pos.mpr hab).ne']; ring
    have hconv := hg.2 (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
      hθ₁ hθ₀ (by ring)
    rw [hpt] at hconv; simp only [smul_eq_mul] at hconv
    calc g y ≤ (1 - θ) * g a + θ * g b := hconv
      _ ≤ (1 - θ) * max (g a) (g b) + θ * max (g a) (g b) := add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ₁)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ₀)
      _ = max (g a) (g b) := by ring

private lemma convexOn_neg_rpow_Ici {β a : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (ha : 0 < a) :
    ConvexOn ℝ (Set.Ici a) (fun y : ℝ ↦ -y ^ β) := by
  have hd1 : ∀ y ∈ Set.Ici a, HasDerivAt (fun z : ℝ ↦ -z ^ β) (-(β * y ^ (β - 1))) y :=
    fun y hy ↦ (Real.hasDerivAt_rpow_const (p := β) (Or.inl (lt_of_lt_of_le ha hy).ne')).neg
  have hdiff1 : DifferentiableOn ℝ (fun y : ℝ ↦ -y ^ β) (Set.Ici a) :=
    fun y hy ↦ (hd1 y hy).differentiableAt.differentiableWithinAt
  have hd2 : ∀ y ∈ Set.Ioi a, HasDerivAt (deriv (fun z : ℝ ↦ -z ^ β))
      (β * (1 - β) * y ^ (β - 2)) y := fun y hy ↦ by
    have hev : deriv (fun z : ℝ ↦ -z ^ β) =ᶠ[nhds y] fun z ↦ -(β * z ^ (β - 1)) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using (hd1 z hz.le).deriv
    refine (((Real.hasDerivAt_rpow_const (p := β - 1)
      (Or.inl (lt_trans ha hy).ne')).const_mul β).neg.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [show β - 1 - 1 = β - 2 by ring]; ring
  have hdiff2 : DifferentiableOn ℝ (deriv (fun y : ℝ ↦ -y ^ β)) (interior (Set.Ici a)) := by
    rw [interior_Ici]; exact fun y hy ↦ (hd2 y hy).differentiableAt.differentiableWithinAt
  refine convexOn_of_deriv2_nonneg (convex_Ici a) hdiff1.continuousOn
    (hdiff1.mono interior_subset) hdiff2 fun y hy ↦ ?_
  rw [interior_Ici] at hy
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    (hd2 y hy).deriv]
  exact mul_nonneg (mul_nonneg hβ₀.le (sub_pos.mpr hβ₁).le) (Real.rpow_nonneg (lt_trans ha hy).le _)

private lemma convexOn_neg_rpow_add_log_w {α β r ρ p L t x a : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) (ht : tStar α r ≤ t) (ha : 0 < a) :
    ConvexOn ℝ (Set.Icc a (x - xLevel α β ρ p L 1 t))
      (fun y : ℝ ↦ -y ^ β + Real.log (w α β ρ p L t (x - y))) := by
  have hc1 : ConvexOn ℝ (Set.Icc a (x - xLevel α β ρ p L 1 t)) (fun y : ℝ ↦ -y ^ β) :=
    (convexOn_neg_rpow_Ici hP.beta_pos hP.beta_lt_one ha).subset (fun _ hy ↦ hy.1) (convex_Icc _ _)
  refine hc1.add ⟨convex_Icc _ _, fun y₁ hy₁ y₂ hy₂ u v hu hv huv ↦ ?_⟩
  have hcomb := (logConvexOn_w hP one_mem_Ioc_two ht).2
    (show xLevel α β ρ p L 1 t ≤ x - y₁ by linarith [hy₁.2])
    (show xLevel α β ρ p L 1 t ≤ x - y₂ by linarith [hy₂.2]) hu hv huv
  simp only [smul_eq_mul] at hcomb ⊢
  have harg : u * (x - y₁) + v * (x - y₂) = x - (u * y₁ + v * y₂) := by
    calc u * (x - y₁) + v * (x - y₂) = (u + v) * x - (u * y₁ + v * y₂) := by ring
      _ = x - (u * y₁ + v * y₂) := by rw [huv, one_mul]
  rwa [harg] at hcomb

/-- Asymptotic threshold lemma supplying all large-`t` geometric and ratio-smallness bounds
simultaneously on `x ≥ x_ϱ(t)`. -/
private lemma exists_tail_threshold {α β r ρ p L ϱ : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ tTh ≥ tStar α r, ∀ t ≥ tTh, ∀ x ≥ xLevel α β ρ p L ϱ t,
      let Y := ((α * β + 1) * Real.log x) ^ (1 / β)
      3 ≤ x - xLevel α β ρ p L 1 t ∧ 2 ≤ Y ∧ Y < x - xLevel α β ρ p L 1 t ∧
      β * x ^ (β * (α + 1) - 1) * Y +
        cAlphaBeta α β * x ^ (2 * (β * (α + 1) - 1)) * Y ^ 2 ≤ 1 / 2 ∧
      x ≤ (x - xLevel α β ρ p L 1 t) ^ pTilde α β := by
  have ha1 : 0 < α + 1 := by linarith [hP.alpha_pos]
  have hba1_pos : 0 < β * (α + 1) := mul_pos hP.beta_pos ha1
  have h1_sub_ba1 : 0 < 1 - β * (α + 1) := sub_pos.mpr hP.beta_mul_add_one_lt_one
  have hϱ_mem : ϱ ∈ Set.Ioc (0 : ℝ) 2 := ⟨hϱ.1, hϱ.2.le.trans (by norm_num)⟩
  set q := α * β + 1
  have hq_pos : 0 < q := by dsimp [q]; nlinarith [hP.alpha_pos, hP.beta_pos]
  have hinvβ : 0 < 1 / β := one_div_pos.mpr hP.beta_pos
  have ht_Ydivx : Tendsto (fun x : ℝ ↦ (q * Real.log x) ^ (1 / β) / x) atTop (nhds 0) := by
    have h0 := (tendsto_log_rpow_div_rpow_atTop (1 / β) zero_lt_one).const_mul (q ^ (1 / β))
    rw [mul_zero] at h0; refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [Real.mul_rpow hq_pos.le (Real.log_nonneg hx.le), Real.rpow_one, mul_div_assoc]
  have ht_u : Tendsto (fun x : ℝ ↦ x ^ (β * (α + 1) - 1) * (q * Real.log x) ^ (1 / β))
      atTop (nhds 0) := by
    have h0 := (tendsto_log_rpow_div_rpow_atTop (1 / β) h1_sub_ba1).const_mul (q ^ (1 / β))
    rw [mul_zero] at h0; refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [Real.mul_rpow hq_pos.le (Real.log_nonneg hx.le),
      show β * (α + 1) - 1 = -(1 - β * (α + 1)) by ring,
      Real.rpow_neg (lt_trans zero_lt_one hx).le, inv_eq_one_div]; ring
  have ht_δ : Tendsto (fun x : ℝ ↦
      β * (x ^ (β * (α + 1) - 1) * (q * Real.log x) ^ (1 / β)) +
      cAlphaBeta α β * (x ^ (β * (α + 1) - 1) * (q * Real.log x) ^ (1 / β)) ^ 2)
      atTop (nhds 0) := by
    simpa using (ht_u.const_mul β).add ((ht_u.pow 2).const_mul (cAlphaBeta α β))
  have hev_x : ∀ᶠ x : ℝ in atTop,
      1 < x ∧ 2 ≤ (q * Real.log x) ^ (1 / β) ∧ (q * Real.log x) ^ (1 / β) ≤ x / 2 ∧
      β * x ^ (β * (α + 1) - 1) * (q * Real.log x) ^ (1 / β) +
        cAlphaBeta α β * x ^ (2 * (β * (α + 1) - 1)) * ((q * Real.log x) ^ (1 / β)) ^ 2 ≤
          1 / 2 := by
    have h2 : ∀ᶠ x : ℝ in atTop, 2 ≤ (q * Real.log x) ^ (1 / β) := by
      filter_upwards [eventually_ge_atTop (Real.exp (2 ^ β / q))] with x hx
      have hlog : 2 ^ β / q ≤ Real.log x := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
      have hmul : (2 : ℝ) ^ β ≤ q * Real.log x := by
        have := (div_le_iff₀ hq_pos).mp hlog; linarith
      calc (2 : ℝ) = ((2 : ℝ) ^ β) ^ (1 / β) := by
            rw [← Real.rpow_mul zero_le_two, mul_one_div_cancel hP.beta_pos.ne', Real.rpow_one]
        _ ≤ (q * Real.log x) ^ (1 / β) :=
            Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two β) hmul hinvβ.le
    filter_upwards [eventually_gt_atTop (1 : ℝ), h2,
      ht_Ydivx.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      ht_δ.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with x hx1 hY2 hYx hδ
    have hxpos : 0 < x := lt_trans zero_lt_one hx1
    have hsq_eq : (x ^ (β * (α + 1) - 1) * (q * Real.log x) ^ (1 / β)) ^ 2 =
        x ^ (2 * (β * (α + 1) - 1)) * ((q * Real.log x) ^ (1 / β)) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxpos.le]; push_cast; congr 2; ring
    rw [hsq_eq] at hδ
    exact ⟨hx1, hY2, by linarith [(div_lt_iff₀ hxpos).mp hYx], by linarith⟩
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hev_x
  obtain ⟨_, _, c₂, hc₂, hAsym⟩ := xLevel_asymptotic hP hϱ_mem
  obtain ⟨c, hc, hSub⟩ := xLevel_sub_lower hP hϱ.1 hϱ.2 (by norm_num)
  set a := 1 / (β * (α + 1))
  have ha_gt1 : 1 < a := (one_lt_div hba1_pos).mpr hP.beta_mul_add_one_lt_one
  have ha_pos : 0 < a := lt_trans zero_lt_one ha_gt1
  have ht_polylog : ∀ᶠ t : ℝ in atTop,
      (q * Real.log (2 * c₂ * t ^ a)) ^ (1 / β) < c * t ^ (a - 1) := by
    have ht0 := (tendsto_log_rpow_div_rpow_atTop (1 / β) (sub_pos.mpr ha_gt1)).const_mul
      ((q * (a + 1)) ^ (1 / β))
    rw [mul_zero] at ht0
    filter_upwards [eventually_ge_atTop (max 2 (max (2 * c₂) (1 / (2 * c₂)))),
      ht0.eventually (gt_mem_nhds hc)] with t ht hlt
    have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
    have ht1 : 1 < t := by linarith
    have ht0' : 0 < t := by linarith
    have hc2_le : 2 * c₂ ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)
    have hc2_inv : 1 / (2 * c₂) ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht)
    have hprod_ge1 : 1 ≤ 2 * c₂ * t ^ a := by
      have ht_le_ta : t ≤ t ^ a := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1.le ha_gt1.le
      have h1 : 1 ≤ 2 * c₂ * t := by
        have := (div_le_iff₀ (mul_pos zero_lt_two hc₂)).mp hc2_inv; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left ht_le_ta (mul_pos zero_lt_two hc₂).le)
    have hprod_le : 2 * c₂ * t ^ a ≤ t ^ (a + 1) :=
      (mul_le_mul_of_nonneg_right hc2_le (Real.rpow_nonneg ht0'.le _)).trans_eq
        (by rw [Real.rpow_add_one ht0'.ne', mul_comm])
    have hlog_le : Real.log (2 * c₂ * t ^ a) ≤ (a + 1) * Real.log t := by
      have h1 := Real.log_le_log (mul_pos (mul_pos zero_lt_two hc₂) (Real.rpow_pos_of_pos ht0' a))
        hprod_le
      rwa [Real.log_rpow ht0'] at h1
    have hY_le : (q * Real.log (2 * c₂ * t ^ a)) ^ (1 / β) ≤
        (q * (a + 1)) ^ (1 / β) * Real.log t ^ (1 / β) := by
      rw [← Real.mul_rpow (mul_nonneg hq_pos.le (by linarith)) (Real.log_nonneg ht1.le)]
      exact Real.rpow_le_rpow (mul_nonneg hq_pos.le (Real.log_nonneg hprod_ge1))
        (by nlinarith) hinvβ.le
    rw [← mul_div_assoc, div_lt_iff₀ (Real.rpow_pos_of_pos ht0' (a - 1))] at hlt
    exact lt_of_le_of_lt hY_le hlt
  have ht_xR₁ := (tendsto_xLevel_atTop hP hϱ_mem).eventually (eventually_ge_atTop R₁)
  have ht_gap := (tendsto_xLevel_sub_atTop hP hϱ.1 hϱ.2 (by norm_num)).eventually
    (eventually_ge_atTop (3 : ℝ))
  have hpt_pos := pTilde_pos hP.alpha_pos hP.beta_pos hP.beta_lt
  have hpt_gt2 := two_lt_pTilde hP.alpha_pos hP.beta_pos hP.beta_lt
  have ht_pTilde : ∀ᶠ t : ℝ in atTop, c₂ ≤ c ^ pTilde α β * t ^ a :=
    ((tendsto_rpow_atTop ha_pos).const_mul_atTop (Real.rpow_pos_of_pos hc _)).eventually
      (eventually_ge_atTop c₂)
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp
    (ht_xR₁.and (ht_gap.and (ht_polylog.and (ht_pTilde.and (eventually_ge_atTop (tStar α r))))))
  refine ⟨max t₁ (tStar α r), le_max_right _ _, fun t ht x hx ↦ ?_⟩
  obtain ⟨hxR₁, hgap, hplog, hpt_t, ht_star⟩ := ht₁ t (le_trans (le_max_left _ _) ht)
  have hR1x := hR₁ x (hxR₁.trans hx)
  have hY_lt : ((α * β + 1) * Real.log x) ^ (1 / β) < x - xLevel α β ρ p L 1 t := by
    rcases le_or_gt x (2 * xLevel α β ρ p L ϱ t) with hle | hgt
    · have hlog_le := Real.log_le_log (lt_trans zero_lt_one hR1x.1)
        (hle.trans (by linarith [(hAsym t ht_star).2]) : x ≤ 2 * c₂ * t ^ a)
      have hY_le : (q * Real.log x) ^ (1 / β) ≤ (q * Real.log (2 * c₂ * t ^ a)) ^ (1 / β) :=
        Real.rpow_le_rpow (mul_nonneg hq_pos.le (Real.log_nonneg hR1x.1.le))
          (mul_le_mul_of_nonneg_left hlog_le hq_pos.le) hinvβ.le
      exact lt_of_le_of_lt hY_le (hplog.trans_le ((hSub t ht_star).trans (by linarith)))
    · exact lt_of_le_of_lt hR1x.2.2.1
        (by linarith [strictAntiOn_xLevel hP ht_star hϱ_mem one_mem_Ioc_two hϱ.2])
  have hx_le_pt : x ≤ (x - xLevel α β ρ p L 1 t) ^ pTilde α β := by
    set x₁ := xLevel α β ρ p L 1 t
    set xϱ := xLevel α β ρ p L ϱ t
    have ht_pos : 0 < t := lt_of_lt_of_le (tStar_pos hP.alpha_pos hP.r_pos) ht_star
    have hbase : xϱ ≤ (xϱ - x₁) ^ pTilde α β := by
      have hexp : (a - 1) * pTilde α β = 2 * a := by
        dsimp [a]; rw [pTilde_def]; field_simp [hP.beta_pos.ne', ha1.ne', h1_sub_ba1.ne']
      have hlow : c ^ pTilde α β * t ^ (2 * a) ≤ (xϱ - x₁) ^ pTilde α β := by
        rw [show c ^ pTilde α β * t ^ (2 * a) = (c * t ^ (a - 1)) ^ pTilde α β by
          rw [Real.mul_rpow hc.le (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le, hexp]]
        exact Real.rpow_le_rpow (mul_nonneg hc.le (Real.rpow_nonneg ht_pos.le _))
          (hSub t ht_star) hpt_pos.le
      have hmul : c₂ * t ^ a ≤ c ^ pTilde α β * t ^ (2 * a) := by
        rw [show t ^ (2 * a) = t ^ a * t ^ a by rw [← Real.rpow_add ht_pos]; congr 1; ring,
          ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hpt_t (Real.rpow_nonneg ht_pos.le a)
      exact (hAsym t ht_star).2.trans (hmul.trans hlow)
    let g : ℝ → ℝ := fun u ↦ (u - x₁) ^ pTilde α β - u
    have hgd : ∀ u ∈ Set.Ici xϱ,
        HasDerivAt g (pTilde α β * (u - x₁) ^ (pTilde α β - 1) - 1) u := fun u hu ↦ by
      have hu_pos : 0 < u - x₁ := by linarith [hgap, hu.out]
      simpa [g] using (((hasDerivAt_id u).sub_const x₁).rpow_const (p := pTilde α β)
        (Or.inl hu_pos.ne')).fun_sub (hasDerivAt_id u)
    have hdiff : DifferentiableOn ℝ g (Set.Ici xϱ) :=
      fun u hu ↦ (hgd u hu).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn g (Set.Ici xϱ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici xϱ) hdiff.continuousOn
        (hdiff.mono interior_subset) fun u hu ↦ ?_
      have hu_mem : u ∈ Set.Ici xϱ := interior_subset hu
      rw [(hgd u hu_mem).deriv]
      have hpow_ge1 : 1 ≤ (u - x₁) ^ (pTilde α β - 1) :=
        Real.one_le_rpow (by linarith [hgap, hu_mem.out]) (by linarith)
      nlinarith
    have hg_le := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    dsimp [g] at hg_le; linarith
  exact ⟨hgap.trans (by linarith), hR1x.2.1, hY_lt, hR1x.2.2.2, hx_le_pt⟩

/-! ### Section 2: Estimates of `I₁`, `I₃`, `I₄`, `I₅` and Lemma `\ref{apld}` -/

private lemma w_div_rpow_ratio_of_shift {α β r ρ p L t x y : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) (ht : tStar α r ≤ t)
    (hx : xLevel α β ρ p L 1 t + 1 ≤ x)
    (hy1 : 1 < y) (hy2 : y < x - xLevel α β ρ p L 1 t)
    (hδ : β * x ^ (β * (α + 1) - 1) * y +
      cAlphaBeta α β * x ^ (2 * (β * (α + 1) - 1)) * y ^ 2 ≤ 1 / 2) :
    w α β ρ p L t (x - y) / (1 - Real.log (w α β ρ p L t (x - y))) ^ α ≤
      Real.exp (1 / 2) * (2 : ℝ) ^ α *
        (w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α) := by
  have hx1_le : xLevel α β ρ p L 1 t ≤ x := by linarith
  have hxpos : 0 < x :=
    lt_trans hP.L_pos (lt_of_lt_of_le (L_lt_xLevel hP one_mem_Ioc_two ht) hx1_le)
  set z := y / x
  have hxz : x * (1 - z) = x - y := by dsimp [z]; field_simp [hxpos.ne']
  have hz_mem : z ∈ Set.Ioo (1 / x) (1 - xLevel α β ρ p L 1 t / x) := by
    refine ⟨div_lt_div_of_pos_right hy1 hxpos, ?_⟩
    rw [show 1 - xLevel α β ρ p L 1 t / x = (x - xLevel α β ρ p L 1 t) / x by
      field_simp [hxpos.ne']]
    exact div_lt_div_of_pos_right hy2 hxpos
  have hterm1 : x ^ (α * β + β) * z = x ^ (β * (α + 1) - 1) * y := by
    rw [show x ^ (α * β + β) * z = (x ^ (α * β + β) / x) * y by dsimp [z]; ring,
      ← Real.rpow_sub_one hxpos.ne']
    congr 2; ring
  have hterm2 : x ^ (2 * α * β + 2 * β) * z ^ 2 = x ^ (2 * (β * (α + 1) - 1)) * y ^ 2 := by
    rw [show x ^ (2 * α * β + 2 * β) * z ^ 2 = (x ^ (2 * α * β + 2 * β) / x ^ 2) * y ^ 2 by
      dsimp [z]; ring, ← Real.rpow_natCast x 2, ← Real.rpow_sub hxpos]
    push_cast; congr 2; ring
  have hδ' :
      β * x ^ (α * β + β) * z + cAlphaBeta α β * x ^ (2 * α * β + 2 * β) * z ^ 2 ≤ 1 / 2 := by
    rw [mul_assoc β, hterm1, mul_assoc (cAlphaBeta α β), hterm2]; linarith
  have hw_rat := w_ratio_le_exp hP ht hx hz_mem
  have hs_rat := one_sub_log_w_ratio_ge hP ht hx hz_mem
  rw [hxz] at hw_rat hs_rat
  have hw_le : w α β ρ p L t (x - y) ≤ Real.exp (1 / 2) * w α β ρ p L t x :=
    (div_le_iff₀ (w_pos _ _ _ _ _ _ _)).mp (hw_rat.trans (Real.exp_le_exp.mpr hδ'))
  have hS_x := one_sub_log_w_pos hP one_mem_Ioc_two ht hx1_le
  have hS_ge : (1 / 2) * (1 - Real.log (w α β ρ p L t x)) ≤
      1 - Real.log (w α β ρ p L t (x - y)) :=
    (le_div_iff₀ hS_x).mp (by linarith)
  have hS_pow : (1 - Real.log (w α β ρ p L t x)) ^ α / (2 : ℝ) ^ α ≤
      (1 - Real.log (w α β ρ p L t (x - y))) ^ α := by
    rw [show (1 - Real.log (w α β ρ p L t x)) ^ α / (2 : ℝ) ^ α =
      ((1 / 2) * (1 - Real.log (w α β ρ p L t x))) ^ α by
      rw [Real.mul_rpow (by norm_num) hS_x.le, one_div, Real.inv_rpow zero_le_two, inv_mul_eq_div]]
    exact Real.rpow_le_rpow (mul_nonneg (by norm_num) hS_x.le) hS_ge hP.alpha_pos.le
  refine (div_le_div₀ (mul_nonneg (Real.exp_nonneg _) (w_pos _ _ _ _ _ _ _).le) hw_le
    (div_pos (Real.rpow_pos_of_pos hS_x α) (Real.rpow_pos_of_pos zero_lt_two α)) hS_pow).trans_eq ?_
  field_simp [(Real.rpow_pos_of_pos hS_x α).ne', (Real.rpow_pos_of_pos zero_lt_two α).ne']

private lemma superM_I3_tail_bound {α β r p L t x Y : ℝ} {J : ℝ → ℝ} {J₀ J₁ R₀ : ℝ}
    (hPr : IsAlgUpperAdmissible α β r r p L)
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀) (ht_star : tStar α r ≤ t)
    (hgap3 : 3 ≤ x - xLevel α β r p L 1 t) (hY2 : 2 ≤ Y)
    (hδY : β * x ^ (β * (α + 1) - 1) * Y +
      cAlphaBeta α β * x ^ (2 * (β * (α + 1) - 1)) * Y ^ 2 ≤ 1 / 2) :
    nonlocalInnerOp J 1 (superM α β r p L t) x ≤
      J₁ * c0Const α β * (Real.exp (1 / 2) * (2 : ℝ) ^ α) *
        (w α β r p L t x / (1 - Real.log (w α β r p L t x)) ^ α) := by
  have hJ := isSymmetricLevyKernel_of_isDecayKernelHyp hK
  set x₁ := xLevel α β r p L 1 t
  set E := Real.exp (1 / 2) * (2 : ℝ) ^ α
  have hE_pos : 0 < E := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos zero_lt_two α)
  have hx_gt1 : x₁ < x := by linarith
  have hxpos : 0 < x :=
    lt_trans hPr.L_pos (lt_trans (L_lt_xLevel hPr one_mem_Ioc_two ht_star) hx_gt1)
  have h1logw := one_sub_log_w_pos hPr one_mem_Ioc_two ht_star hx_gt1.le
  have hsub_Icc : Set.Icc (x - 1) (x + 1) ⊆ Set.Ioi x₁ :=
    fun z hz ↦ show x₁ < z by linarith [hz.1]
  have hw_c2 : ContDiffOn ℝ 2 (w α β r p L t) (Set.Icc (x - 1) (x + 1)) :=
    (contDiffOn_w_x hPr one_mem_Ioc_two ht_star).mono hsub_Icc
  have hm_eq_w : ∀ z ∈ Set.Icc (x - 1) (x + 1), superM α β r p L t z = w α β r p L t z :=
    fun z hz ↦ superM_of_gt (hsub_Icc hz)
  have hinner_eq : nonlocalInnerOp J 1 (superM α β r p L t) x =
      nonlocalInnerOp J 1 (w α β r p L t) x := by
    rw [nonlocalInnerOp_def, nonlocalInnerOp_def]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    rw [hm_eq_w (x + y) ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      hm_eq_w (x - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩,
      hm_eq_w x ⟨by linarith, by linarith⟩]
  have hδ2 : β * x ^ (β * (α + 1) - 1) * 2 +
      cAlphaBeta α β * x ^ (2 * (β * (α + 1) - 1)) * 2 ^ 2 ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hY2
      (mul_nonneg hPr.beta_pos.le (Real.rpow_nonneg hxpos.le (β * (α + 1) - 1)))
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hY2 2)
      (mul_nonneg (cAlphaBeta_pos hPr.alpha_pos hPr.beta_lt_one).le
        (Real.rpow_nonneg hxpos.le (2 * (β * (α + 1) - 1))))
    linarith
  have hrat2 := w_div_rpow_ratio_of_shift hPr ht_star (by linarith) one_lt_two (by linarith) hδ2
  set M := c0Const α β * E * (w α β r p L t x / (1 - Real.log (w α β r p L t x)) ^ α)
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg
    (c0Const_pos hPr.alpha_pos hPr.beta_pos hPr.beta_lt_one).le hE_pos.le)
    (div_nonneg (w_pos _ _ _ _ _ _ _).le (Real.rpow_nonneg h1logw.le α))
  have hdiff : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
      w α β r p L t (x + y) + w α β r p L t (x - y) - 2 * w α β r p L t x ≤ M * y ^ 2 := by
    intro y hy
    have habs : |y| ≤ 1 := (abs_lt.mpr hy).le
    have hsub_y : Set.Icc (x - |y|) (x + |y|) ⊆ Set.Ioi x₁ :=
      fun z hz ↦ hsub_Icc ⟨by linarith [hz.1], by linarith [hz.2]⟩
    refine secondDiff_le_of_deriv_deriv_le
      ((contDiffOn_w_x hPr one_mem_Ioc_two ht_star).continuousOn.mono hsub_y)
      (fun z hz ↦ (hasDerivAt_w_x hPr one_mem_Ioc_two ht_star
        (hsub_y (Set.Ioo_subset_Icc_self hz)).le).differentiableAt)
      (fun z hz ↦ (hasDerivAt_w_xx hPr one_mem_Ioc_two ht_star
        (hsub_y (Set.Ioo_subset_Icc_self hz)).le).differentiableAt)
      fun z hz ↦ ?_
    have hz_gt : x₁ < z := hsub_y (Set.Ioo_subset_Icc_self hz)
    have hbd := (w_xx_bounds hPr one_mem_Ioc_two ht_star hz_gt.le).2
    have hx2_ge : x₁ ≤ x - 2 := by linarith
    have hw_mono := antitoneOn_w hPr one_mem_Ioc_two ht_star hx2_ge hz_gt.le
      (by linarith [hz.1, habs])
    have hfrac_le := (strictMonoOn_div_one_sub_log_rpow hPr.alpha_pos).monotoneOn
      ⟨w_pos _ _ _ _ _ _ _, w_le_level hPr one_mem_Ioc_two ht_star hz_gt.le⟩
      ⟨w_pos _ _ _ _ _ _ _, w_le_level hPr one_mem_Ioc_two ht_star hx2_ge⟩ hw_mono
    have hc0_nn := (c0Const_pos hPr.alpha_pos hPr.beta_pos hPr.beta_lt_one).le
    calc deriv (deriv (fun u ↦ w α β r p L t u)) z
        ≤ c0Const α β * (w α β r p L t z / (1 - Real.log (w α β r p L t z)) ^ α) := by
          simpa [mul_div_assoc] using hbd
      _ ≤ c0Const α β * (w α β r p L t (x - 2) / (1 - Real.log (w α β r p L t (x - 2))) ^ α) :=
          mul_le_mul_of_nonneg_left hfrac_le hc0_nn
      _ ≤ M := by dsimp [M]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrat2 hc0_nn
  have hin := nonlocalInnerOp_le_of_secondDiff_le hJ zero_lt_one
    (hJ.integrableOn_inner_of_contDiffOn_Icc zero_lt_one hw_c2) hdiff
  rw [← MeasureTheory.integral_Icc_eq_integral_Ioo] at hin
  calc nonlocalInnerOp J 1 (superM α β r p L t) x
      = nonlocalInnerOp J 1 (w α β r p L t) x := hinner_eq
    _ ≤ M / 2 * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ 2 * J y := hin
    _ ≤ M / 2 * (2 * J₁) := mul_le_mul_of_nonneg_left hK.integral_sq_Icc_le
        (div_nonneg hM_nn zero_le_two)
    _ = J₁ * c0Const α β * E *
          (w α β r p L t x / (1 - Real.log (w α β r p L t x)) ^ α) := by dsimp [M]; ring

private lemma superM_I4_tail_bound {α β r p L t x Y : ℝ} {J : ℝ → ℝ} {J₀ J₁ R₀ : ℝ}
    (hPr : IsAlgUpperAdmissible α β r r p L)
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀) (ht_star : tStar α r ≤ t)
    (hint_A : IntegrableOn (fun y ↦ (superM α β r p L t (x - y) - superM α β r p L t x) * J y)
      (Set.Ioo 1 Y) volume)
    (hgap3 : 3 ≤ x - xLevel α β r p L 1 t) (hY_lt : Y < x - xLevel α β r p L 1 t)
    (hδY : β * x ^ (β * (α + 1) - 1) * Y +
      cAlphaBeta α β * x ^ (2 * (β * (α + 1) - 1)) * Y ^ 2 ≤ 1 / 2) :
    ∫ y in Set.Ioo 1 Y, (superM α β r p L t (x - y) - superM α β r p L t x) * J y ≤
      J₀ * β * (Real.exp (1 / 2) * (2 : ℝ) ^ α) *
        (∫ y in Set.Ici (1 : ℝ), y * Real.exp (-y ^ β)) *
        (w α β r p L t x / (1 - Real.log (w α β r p L t x)) ^ α) := by
  have hJ := isSymmetricLevyKernel_of_isDecayKernelHyp hK
  set x₁ := xLevel α β r p L 1 t
  set E := Real.exp (1 / 2) * (2 : ℝ) ^ α
  have hE_pos : 0 < E := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos zero_lt_two α)
  have hx_gt1 : x₁ < x := by linarith
  have hxpos : 0 < x :=
    lt_trans hPr.L_pos (lt_trans (L_lt_xLevel hPr one_mem_Ioc_two ht_star) hx_gt1)
  have h1logw := one_sub_log_w_pos hPr one_mem_Ioc_two ht_star hx_gt1.le
  have hM1_int : IntegrableOn (fun y : ℝ ↦ y * Real.exp (-y ^ β)) (Set.Ici 1) volume := by
    simpa using integrableOn_rpow_mul_exp_neg_rpow hPr.beta_pos 1
  set K4 := J₀ * β * E * (w α β r p L t x / (1 - Real.log (w α β r p L t x)) ^ α)
  have hK4_nn : 0 ≤ K4 := mul_nonneg (mul_nonneg (mul_nonneg hK.J₀_pos.le hPr.beta_pos.le)
    hE_pos.le) (div_nonneg (w_pos _ _ _ _ _ _ _).le (Real.rpow_nonneg h1logw.le α))
  have hint_dom : IntegrableOn (fun y : ℝ ↦ K4 * (y * Real.exp (-y ^ β))) (Set.Ioo 1 Y) volume :=
    (hM1_int.mono_set (fun _ hy ↦ hy.1.le : Set.Ioo 1 Y ⊆ Set.Ici 1)).const_mul K4
  have hpt : ∀ y ∈ Set.Ioo 1 Y,
      (superM α β r p L t (x - y) - superM α β r p L t x) * J y ≤
        K4 * (y * Real.exp (-y ^ β)) := fun y hy ↦ by
    have hxy_gt : x₁ < x - y := by linarith [hy.2, hY_lt]
    have hxyL : L < x - y := lt_trans (L_lt_xLevel hPr one_mem_Ioc_two ht_star) hxy_gt
    have hxy1 : 1 ≤ x - y := le_trans hPr.one_le_L hxyL.le
    have hxy_pos : 0 < x - y := lt_of_lt_of_le zero_lt_one hxy1
    rw [superM_of_gt hxy_gt, superM_of_gt hx_gt1]
    have hconv := convexOn_sub_shift_le_neg_mul_deriv (convexOn_w hPr one_mem_Ioc_two ht_star)
      (Set.mem_Ici.mpr hx_gt1.le) (Set.mem_Ici.mpr hxy_gt.le)
      (hasDerivAt_w_x hPr one_mem_Ioc_two ht_star hxy_gt.le).differentiableAt
    rw [deriv_w_x_eq hPr one_mem_Ioc_two ht_star hxy_gt.le] at hconv
    have hphi'_le : deriv (phi0 β p L) (x - y) ≤ β * (x - y) ^ (β - 1) := by
      rw [deriv_phi0_eq hPr.L_pos hxyL]
      linarith [mul_pos hPr.p_pos (Real.rpow_pos_of_pos hxy_pos (-1 : ℝ))]
    have h1phi_le : (1 + phi0 β p L (x - y)) ^ α ≤ (x - y) ^ (α * β) := by
      have h1 := one_sub_log_v0_le_rpow hPr.beta_pos hPr.p_pos hPr.one_le_L hxyL.le
      rw [← one_add_phi0_eq] at h1
      refine (Real.rpow_le_rpow
        (one_add_phi0_pos hPr.beta_pos hPr.L_pos hPr.p_le_beta_L _).le h1 hPr.alpha_pos.le).trans_eq
        (by rw [← Real.rpow_mul hxy_pos.le]; congr 1; ring)
    have hprod_le : deriv (phi0 β p L) (x - y) * (1 + phi0 β p L (x - y)) ^ α ≤ β := by
      have hm := mul_le_mul hphi'_le h1phi_le
        (Real.rpow_nonneg (one_add_phi0_pos hPr.beta_pos hPr.L_pos hPr.p_le_beta_L _).le α)
        (mul_nonneg hPr.beta_pos.le (Real.rpow_nonneg hxy_pos.le _))
      have hpow_le1 : (x - y) ^ (β - 1) * (x - y) ^ (α * β) ≤ 1 := by
        rw [← Real.rpow_add hxy_pos]
        simpa using Real.rpow_le_rpow_of_exponent_le hxy1
          (by linarith [hPr.beta_mul_add_one_lt_one] : β - 1 + α * β ≤ 0)
      nlinarith [mul_le_mul_of_nonneg_left hpow_le1 hPr.beta_pos.le]
    have hδy : β * x ^ (β * (α + 1) - 1) * y +
        cAlphaBeta α β * x ^ (2 * (β * (α + 1) - 1)) * y ^ 2 ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hy.2.le
        (mul_nonneg hPr.beta_pos.le (Real.rpow_nonneg hxpos.le (β * (α + 1) - 1)))
      have h2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (lt_trans zero_lt_one hy.1).le hy.2.le 2)
        (mul_nonneg (cAlphaBeta_pos hPr.alpha_pos hPr.beta_lt_one).le
          (Real.rpow_nonneg hxpos.le (2 * (β * (α + 1) - 1))))
      linarith
    have hrat := w_div_rpow_ratio_of_shift hPr ht_star (by linarith) hy.1 (hy.2.trans hY_lt) hδy
    have hw_diff : w α β r p L t (x - y) - w α β r p L t x ≤
        y * (β * E * (w α β r p L t x / (1 - Real.log (w α β r p L t x)) ^ α)) := by
      have hpos_r := div_nonneg (w_pos α β r p L t (x - y)).le
        (Real.rpow_nonneg (one_sub_log_w_pos hPr one_mem_Ioc_two ht_star hxy_gt.le).le α)
      have hstep1 := (mul_le_mul_of_nonneg_left hprod_le hpos_r).trans
        (mul_le_mul_of_nonneg_right hrat hPr.beta_pos.le)
      have hmul := mul_le_mul_of_nonneg_left hstep1 (lt_trans zero_lt_one hy.1).le
      linarith
    calc (w α β r p L t (x - y) - w α β r p L t x) * J y
        ≤ (y * (β * E * (w α β r p L t x / (1 - Real.log (w α β r p L t x)) ^ α))) *
            (J₀ * Real.exp (-y ^ β)) := mul_le_mul hw_diff (hK.le_mul_Z hy.1.le) (hJ.nonneg y)
          (mul_nonneg (lt_trans zero_lt_one hy.1).le (mul_nonneg (mul_nonneg hPr.beta_pos.le
            hE_pos.le) (div_nonneg (w_pos _ _ _ _ _ _ _).le (Real.rpow_nonneg h1logw.le α))))
      _ = K4 * (y * Real.exp (-y ^ β)) := by dsimp [K4]; ring
  have hmono_int : ∫ y in Set.Ioo 1 Y, y * Real.exp (-y ^ β) ≤
      ∫ y in Set.Ici (1 : ℝ), y * Real.exp (-y ^ β) := by
    refine setIntegral_mono_set hM1_int ?_ (Eventually.of_forall fun _ hy ↦ hy.1.le)
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ici]
    exact Eventually.of_forall fun y hy ↦ mul_nonneg (zero_le_one.trans hy) (Real.exp_nonneg _)
  calc ∫ y in Set.Ioo 1 Y, (superM α β r p L t (x - y) - superM α β r p L t x) * J y
      ≤ ∫ y in Set.Ioo 1 Y, K4 * (y * Real.exp (-y ^ β)) :=
        setIntegral_mono_on hint_A hint_dom measurableSet_Ioo hpt
    _ = K4 * ∫ y in Set.Ioo 1 Y, y * Real.exp (-y ^ β) := integral_const_mul _ _
    _ ≤ K4 * ∫ y in Set.Ici (1 : ℝ), y * Real.exp (-y ^ β) :=
        mul_le_mul_of_nonneg_left hmono_int hK4_nn
    _ = J₀ * β * E * (∫ y in Set.Ici (1 : ℝ), y * Real.exp (-y ^ β)) *
          (w α β r p L t x / (1 - Real.log (w α β r p L t x)) ^ α) := by dsimp [K4]; ring

private lemma superM_I5_tail_bound {α β r p L t x CI5 : ℝ} {J : ℝ → ℝ} {J₀ J₁ R₀ : ℝ}
    (hPr : IsAlgUpperAdmissible α β r r p L)
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀) (ht_star : tStar α r ≤ t)
    (hint_B : IntegrableOn (fun y ↦ (superM α β r p L t (x - y) - superM α β r p L t x) * J y)
      (Set.Ioo (((α * β + 1) * Real.log x) ^ (1 / β)) (x - xLevel α β r p L 1 t)) volume)
    (hgap3 : 3 ≤ x - xLevel α β r p L 1 t) (hY2 : 2 ≤ ((α * β + 1) * Real.log x) ^ (1 / β))
    (hY_lt : ((α * β + 1) * Real.log x) ^ (1 / β) < x - xLevel α β r p L 1 t)
    (hδY : β * x ^ (β * (α + 1) - 1) * ((α * β + 1) * Real.log x) ^ (1 / β) +
      cAlphaBeta α β * x ^ (2 * (β * (α + 1) - 1)) *
        (((α * β + 1) * Real.log x) ^ (1 / β)) ^ 2 ≤ 1 / 2)
    (hx_pt : x ≤ (x - xLevel α β r p L 1 t) ^ pTilde α β)
    (hI5_cmp : (x - xLevel α β r p L 1 t) ^ pTilde α β *
        Real.exp (-(x - xLevel α β r p L 1 t) ^ β) ≤
      CI5 * w α β r p L t x / (1 - Real.log (w α β r p L t x)) ^ ((p - pTilde α β) / β)) :
    ∫ y in Set.Ioo (((α * β + 1) * Real.log x) ^ (1 / β)) (x - xLevel α β r p L 1 t),
        (superM α β r p L t (x - y) - superM α β r p L t x) * J y ≤
      J₀ * Real.exp (1 / 2) * (w α β r p L t x / (1 - Real.log (w α β r p L t x)) ^ α) +
      J₀ * CI5 * (w α β r p L t x / (1 - Real.log (w α β r p L t x)) ^ ((p - pTilde α β) / β)) := by
  have hJ := isSymmetricLevyKernel_of_isDecayKernelHyp hK
  set x₁ := xLevel α β r p L 1 t
  set q := α * β + 1
  set Y := (q * Real.log x) ^ (1 / β)
  have hq_pos : 0 < q := by dsimp [q]; nlinarith [hPr.alpha_pos, hPr.beta_pos]
  have hY1 : 1 < Y := by linarith
  have hx_gt1 : x₁ < x := by linarith
  have hxL : L < x := lt_trans (L_lt_xLevel hPr one_mem_Ioc_two ht_star) hx_gt1
  have hx1_gt1 : 1 < x := lt_of_le_of_lt hPr.one_le_L hxL
  have hxpos : 0 < x := lt_trans hPr.L_pos hxL
  have h1logw := one_sub_log_w_pos hPr one_mem_Ioc_two ht_star hx_gt1.le
  have hconv := convexOn_neg_rpow_add_log_w (x := x) hPr ht_star (lt_trans zero_lt_one hY1)
  have hY_pow : Y ^ β = q * Real.log x := by
    dsimp [Y]; rw [← Real.rpow_mul (mul_nonneg hq_pos.le (Real.log_nonneg hx1_gt1.le)),
      one_div_mul_cancel hPr.beta_pos.ne', Real.rpow_one]
  have hψY : Real.exp (-Y ^ β + Real.log (w α β r p L t (x - Y))) ≤
      Real.exp (1 / 2) * x ^ (-q) * w α β r p L t x := by
    set zY := Y / x
    have hxzY : x * (1 - zY) = x - Y := by dsimp [zY]; field_simp [hxpos.ne']
    have hzY_mem : zY ∈ Set.Ioo (1 / x) (1 - x₁ / x) := by
      refine ⟨div_lt_div_of_pos_right hY1 hxpos, ?_⟩
      rw [show 1 - x₁ / x = (x - x₁) / x by field_simp [hxpos.ne']]
      exact div_lt_div_of_pos_right hY_lt hxpos
    have hterm1 : x ^ (α * β + β) * zY = x ^ (β * (α + 1) - 1) * Y := by
      rw [show x ^ (α * β + β) * zY = (x ^ (α * β + β) / x) * Y by dsimp [zY]; ring,
        ← Real.rpow_sub_one hxpos.ne']
      congr 2; ring
    have hterm2 : x ^ (2 * α * β + 2 * β) * zY ^ 2 = x ^ (2 * (β * (α + 1) - 1)) * Y ^ 2 := by
      rw [show x ^ (2 * α * β + 2 * β) * zY ^ 2 = (x ^ (2 * α * β + 2 * β) / x ^ 2) * Y ^ 2 by
        dsimp [zY]; ring, ← Real.rpow_natCast x 2, ← Real.rpow_sub hxpos]
      push_cast; congr 2; ring
    have hratY := w_ratio_le_exp hPr ht_star (by linarith) hzY_mem
    rw [hxzY] at hratY
    have hδY' : β * x ^ (α * β + β) * zY +
        cAlphaBeta α β * x ^ (2 * α * β + 2 * β) * zY ^ 2 ≤ 1 / 2 := by
      rw [mul_assoc β, hterm1, mul_assoc (cAlphaBeta α β), hterm2]; linarith
    have hwY : w α β r p L t (x - Y) ≤ Real.exp (1 / 2) * w α β r p L t x :=
      (div_le_iff₀ (w_pos _ _ _ _ _ _ _)).mp (hratY.trans (Real.exp_le_exp.mpr hδY'))
    rw [Real.exp_add, Real.exp_log (w_pos _ _ _ _ _ _ _), hY_pow,
      show -(q * Real.log x) = Real.log x * (-q) by ring, ← Real.rpow_def_of_pos hxpos]
    exact (mul_le_mul_of_nonneg_left hwY (Real.rpow_nonneg hxpos.le _)).trans_eq (by ring)
  have hψR : Real.exp (-(x - x₁) ^ β + Real.log (w α β r p L t (x - (x - x₁)))) =
      Real.exp (-(x - x₁) ^ β) := by
    rw [sub_sub_cancel, w_xLevel_eq hPr one_mem_Ioc_two ht_star, Real.log_one, add_zero]
  set K5 := J₀ * (Real.exp (1 / 2) * x ^ (-q) * w α β r p L t x + Real.exp (-(x - x₁) ^ β))
  have hK5_nn : 0 ≤ K5 := mul_nonneg hK.J₀_pos.le (add_nonneg (mul_nonneg
    (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hxpos.le _)) (w_pos _ _ _ _ _ _ _).le)
    (Real.exp_nonneg _))
  have hpt5 : ∀ y ∈ Set.Ioo Y (x - x₁),
      (superM α β r p L t (x - y) - superM α β r p L t x) * J y ≤ K5 := fun y hy ↦ by
    rw [superM_of_gt (by linarith [hy.2]), superM_of_gt hx_gt1]
    have hsub_le : w α β r p L t (x - y) - w α β r p L t x ≤ w α β r p L t (x - y) := by
      linarith [w_pos α β r p L t x]
    have hmax := convexOn_le_max_endpoints hconv ⟨hy.1.le, hy.2.le⟩
    have hexp_le : Real.exp (-y ^ β + Real.log (w α β r p L t (x - y))) ≤
        Real.exp (1 / 2) * x ^ (-q) * w α β r p L t x + Real.exp (-(x - x₁) ^ β) := by
      have h1 : Real.exp (-y ^ β + Real.log (w α β r p L t (x - y))) ≤
          max (Real.exp (-Y ^ β + Real.log (w α β r p L t (x - Y))))
            (Real.exp (-(x - x₁) ^ β + Real.log (w α β r p L t (x - (x - x₁))))) := by
        rcases max_cases (-Y ^ β + Real.log (w α β r p L t (x - Y)))
            (-(x - x₁) ^ β + Real.log (w α β r p L t (x - (x - x₁)))) with ⟨hM, _⟩ | ⟨hM, _⟩
        · rw [hM] at hmax; exact (Real.exp_le_exp.mpr hmax).trans (le_max_left _ _)
        · rw [hM] at hmax; exact (Real.exp_le_exp.mpr hmax).trans (le_max_right _ _)
      rw [hψR] at h1
      exact h1.trans (max_le (hψY.trans (le_add_of_nonneg_right (Real.exp_nonneg _)))
        (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (Real.exp_nonneg _)
          (Real.rpow_nonneg hxpos.le _)) (w_pos _ _ _ _ _ _ _).le)))
    calc (w α β r p L t (x - y) - w α β r p L t x) * J y
        ≤ w α β r p L t (x - y) * (J₀ * Real.exp (-y ^ β)) :=
          mul_le_mul hsub_le (hK.le_mul_Z (lt_trans hY1 hy.1).le) (hJ.nonneg y)
            (w_pos _ _ _ _ _ _ _).le
      _ = J₀ * Real.exp (-y ^ β + Real.log (w α β r p L t (x - y))) := by
          rw [Real.exp_add, Real.exp_log (w_pos _ _ _ _ _ _ _)]; ring
      _ ≤ K5 := mul_le_mul_of_nonneg_left hexp_le hK.J₀_pos.le
  have hint5 : ∫ y in Set.Ioo Y (x - x₁),
      (superM α β r p L t (x - y) - superM α β r p L t x) * J y ≤ K5 * x := by
    have hlen : ((x - x₁) - Y) ≤ x := by
      linarith [L_lt_xLevel hPr one_mem_Ioc_two ht_star, hPr.L_pos, hY1]
    calc ∫ y in Set.Ioo Y (x - x₁),
          (superM α β r p L t (x - y) - superM α β r p L t x) * J y
        ≤ ∫ _ in Set.Ioo Y (x - x₁), K5 :=
          setIntegral_mono_on hint_B (integrableOn_const (hs := by simp)) measurableSet_Ioo hpt5
      _ = ((x - x₁) - Y) * K5 := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le hY_lt.le, smul_eq_mul]
      _ ≤ K5 * x := (mul_le_mul_of_nonneg_right hlen hK5_nn).trans_eq (mul_comm _ _)
  have hterm_a : x * x ^ (-q) ≤ 1 / (1 - Real.log (w α β r p L t x)) ^ α := by
    have h1 : x * x ^ (-q) = (x ^ β) ^ (-α) := by
      rw [← Real.rpow_one_add' hxpos.le (by dsimp [q]; nlinarith [hPr.alpha_pos, hPr.beta_pos]),
        ← Real.rpow_mul hxpos.le]
      dsimp [q]; congr 1; ring
    have hS_le : 1 - Real.log (w α β r p L t x) ≤ x ^ β :=
      (sub_le_sub_left (Real.log_le_log (v0_pos hPr.L_pos x)
        (w_ge_v0 hPr one_mem_Ioc_two ht_star hx_gt1.le)) 1).trans
        (one_sub_log_v0_le_rpow hPr.beta_pos hPr.p_pos hPr.one_le_L hxL.le)
    rw [h1, one_div, ← Real.rpow_neg h1logw.le]
    exact Real.rpow_le_rpow_of_nonpos h1logw hS_le (neg_nonpos.mpr hPr.alpha_pos.le)
  have hterm_b : x * Real.exp (-(x - x₁) ^ β) ≤
      CI5 * w α β r p L t x / (1 - Real.log (w α β r p L t x)) ^ ((p - pTilde α β) / β) :=
    (mul_le_mul_of_nonneg_right hx_pt (Real.exp_nonneg _)).trans hI5_cmp
  have ha_le := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hterm_a
    (mul_nonneg hK.J₀_pos.le (Real.exp_nonneg _))) (w_pos α β r p L t x).le).trans_eq
    (show J₀ * Real.exp (1 / 2) * (1 / (1 - Real.log (w α β r p L t x)) ^ α) *
      w α β r p L t x = J₀ * Real.exp (1 / 2) *
        (w α β r p L t x / (1 - Real.log (w α β r p L t x)) ^ α) by ring)
  have hb_le := (mul_le_mul_of_nonneg_left hterm_b hK.J₀_pos.le).trans_eq
    (show J₀ * (CI5 * w α β r p L t x /
      (1 - Real.log (w α β r p L t x)) ^ ((p - pTilde α β) / β)) =
      J₀ * CI5 * (w α β r p L t x /
        (1 - Real.log (w α β r p L t x)) ^ ((p - pTilde α β) / β)) by ring)
  have hrew : K5 * x = J₀ * Real.exp (1 / 2) * (x * x ^ (-q)) * w α β r p L t x +
      J₀ * (x * Real.exp (-(x - x₁) ^ β)) := by dsimp [K5]; ring
  linarith

/-- Uniform tail dispersal estimate on `x ≥ x_ϱ(t)` (`ϱ ∈ (0, 1)`), with constants `C₂, C₃, C₄ > 0`
and time threshold `t‡ ≥ t^⋆` completely independent of `ρ ≥ r`. -/
theorem exists_nonlocalPVOp_superM_tail_bound_uniform {α β r p L ϱ : ℝ} {J : ℝ → ℝ}
    {J₀ J₁ R₀ : ℝ} (hPr : IsAlgUpperAdmissible α β r r p L)
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀)
    (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ tDdag ≥ tStar α r, ∃ C₂ > 0, ∃ C₃ > 0, ∃ C₄ > 0,
      ∀ ρ ≥ r, ∀ t ≥ tDdag, ∀ x ≥ xLevel α β ρ p L ϱ t,
        nonlocalPVOp J (superM α β ρ p L t) x ≤
          C₂ * (w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ ((p + β - 1) / β)) +
          C₃ * (w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α) +
          C₄ * (w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ ((p - pTilde α β) / β)) := by
  have hJ := isSymmetricLevyKernel_of_isDecayKernelHyp hK
  obtain ⟨tTh, htTh, hTh⟩ := exists_tail_threshold hPr hϱ
  obtain ⟨_, _, Ctail, hCtail, hSubexp⟩ := exists_subexp_tail_bounds hPr.beta_pos hPr.beta_lt_one
  obtain ⟨tI1, htI1, CI1, hCI1, hI1_cmp⟩ :=
    exists_x_sub_xLevel_rpow_exp_neg_le_w hPr hϱ hPr.one_sub_beta_pos
  obtain ⟨tI5, htI5, CI5, hCI5, hI5_cmp⟩ :=
    exists_x_sub_xLevel_rpow_exp_neg_le_w hPr hϱ
      (pTilde_pos hPr.alpha_pos hPr.beta_pos hPr.beta_lt)
  let M1 : ℝ := ∫ y in Set.Ici (1 : ℝ), y * Real.exp (-y ^ β)
  have hM1_nn : 0 ≤ M1 := setIntegral_nonneg measurableSet_Ici fun y hy ↦
    mul_nonneg (zero_le_one.trans hy) (Real.exp_nonneg _)
  let E := Real.exp (1 / 2) * (2 : ℝ) ^ α
  have hE_pos : 0 < E := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos zero_lt_two α)
  let C₂ : ℝ := J₀ * Ctail * CI1
  let C₃ : ℝ := J₁ * c0Const α β * E + J₀ * β * E * M1 + J₀ * Real.exp (1 / 2)
  let C₄ : ℝ := J₀ * CI5
  have hC₂_pos : 0 < C₂ := mul_pos (mul_pos hK.J₀_pos hCtail) hCI1
  have hC₃_pos : 0 < C₃ := by
    have h1 := mul_pos (mul_pos hK.J₁_pos
      (c0Const_pos hPr.alpha_pos hPr.beta_pos hPr.beta_lt_one)) hE_pos
    have h2 := mul_nonneg (mul_nonneg (mul_nonneg hK.J₀_pos.le hPr.beta_pos.le) hE_pos.le) hM1_nn
    linarith [mul_pos hK.J₀_pos (Real.exp_pos (1 / 2))]
  have hC₄_pos : 0 < C₄ := mul_pos hK.J₀_pos hCI5
  let tDdag : ℝ := max tTh (max tI1 tI5)
  have htDdag : tStar α r ≤ tDdag := le_trans htTh (le_max_left _ _)
  have hbase : ∀ t ≥ tDdag, ∀ x ≥ xLevel α β r p L ϱ t,
      nonlocalPVOp J (superM α β r p L t) x ≤
        C₂ * (w α β r p L t x / (1 - Real.log (w α β r p L t x)) ^ ((p + β - 1) / β)) +
        C₃ * (w α β r p L t x / (1 - Real.log (w α β r p L t x)) ^ α) +
        C₄ * (w α β r p L t x / (1 - Real.log (w α β r p L t x)) ^ ((p - pTilde α β) / β)) := by
    intro t ht x hx
    have ht_th : tTh ≤ t := le_trans (le_max_left _ _) ht
    have ht_I1 : tI1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
    have ht_I5 : tI5 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
    have ht_star : tStar α r ≤ t := le_trans htDdag ht
    obtain ⟨hgap3, hY2, hY_lt, hδY, hx_pt⟩ := hTh t ht_th x hx
    set x₁ := xLevel α β r p L 1 t
    set Y := ((α * β + 1) * Real.log x) ^ (1 / β)
    have hY1 : 1 < Y := by linarith
    have hI3 := superM_I3_tail_bound hPr hK ht_star hgap3 hY2 hδY
    have hout_int := hJ.integrableOn_outer_diff x zero_lt_one
      (continuous_superM_x hPr ht_star).aestronglyMeasurable (superM_bdd hPr ht_star)
    have hleft : ∫ y in Set.Iic (-1 : ℝ),
        (superM α β r p L t (x - y) - superM α β r p L t x) * J y ≤ 0 :=
      setIntegral_nonpos measurableSet_Iic fun y (hy : y ≤ -1) ↦
        mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (antitone_superM_x hPr ht_star (show x ≤ x - y by linarith)))
          (hJ.nonneg y)
    have hint_Ici := hout_int.mono_set (fun _ hy ↦ le_trans hy (le_abs_self _) :
      Set.Ici (1 : ℝ) ⊆ {y | 1 ≤ |y|})
    have hsplit_Ici : Set.Ici (1 : ℝ) =
        (Set.Ico 1 Y ∪ Set.Ico Y (x - x₁)) ∪ Set.Ici (x - x₁) := by
      ext y; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ico]
      refine ⟨fun hy ↦ ?_, fun h ↦ ?_⟩
      · rcases lt_or_ge y Y with h1 | h1
        · exact Or.inl (Or.inl ⟨hy, h1⟩)
        · exact (lt_or_ge y (x - x₁)).elim (fun h2 ↦ Or.inl (Or.inr ⟨h1, h2⟩)) Or.inr
      · rcases h with ((⟨h1, _⟩ | ⟨h1, _⟩) | h1) <;> linarith
    have hdisj1 : Disjoint (Set.Ico 1 Y) (Set.Ico Y (x - x₁)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2.1
    have hdisj2 : Disjoint (Set.Ico 1 Y ∪ Set.Ico Y (x - x₁)) (Set.Ici (x - x₁)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.elim (fun h ↦ by linarith [h.2, h2.out])
        (fun h ↦ h.2.not_ge h2)
    have hint_A := hint_Ici.mono_set (fun _ hy ↦ hy.1 : Set.Ico 1 Y ⊆ Set.Ici 1)
    have hint_B := hint_Ici.mono_set (fun _ hy ↦ hY1.le.trans hy.1 : Set.Ico Y (x - x₁) ⊆ Set.Ici 1)
    have hint_C := hint_Ici.mono_set (s := Set.Ici (x - x₁)) fun y hy ↦ by
      change (1 : ℝ) ≤ y; linarith [hy.out]
    have hIci_split : ∫ y in Set.Ici (1 : ℝ),
        (superM α β r p L t (x - y) - superM α β r p L t x) * J y =
        (∫ y in Set.Ioo 1 Y, (superM α β r p L t (x - y) - superM α β r p L t x) * J y) +
        (∫ y in Set.Ioo Y (x - x₁), (superM α β r p L t (x - y) - superM α β r p L t x) * J y) +
        (∫ y in Set.Ioi (x - x₁), (superM α β r p L t (x - y) - superM α β r p L t x) * J y) := by
      rw [hsplit_Ici, setIntegral_union hdisj2 measurableSet_Ici (hint_A.union hint_B) hint_C,
        setIntegral_union hdisj1 measurableSet_Ico hint_A hint_B,
        setIntegral_congr_set Ioo_ae_eq_Ico.symm, setIntegral_congr_set Ioo_ae_eq_Ico.symm,
        setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    have hI1 : ∫ y in Set.Ioi (x - x₁),
        (superM α β r p L t (x - y) - superM α β r p L t x) * J y ≤
        C₂ * (w α β r p L t x / (1 - Real.log (w α β r p L t x)) ^ ((p + β - 1) / β)) := by
      have hsub_Ioi : Set.Ioi (x - x₁) ⊆ Set.Ici (1 : ℝ) :=
        fun y (hy : x - x₁ < y) ↦ show (1 : ℝ) ≤ y by linarith
      have hint_exp : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ β)) (Set.Ioi (x - x₁)) volume := by
        simpa using (integrableOn_rpow_mul_exp_neg_rpow hPr.beta_pos 0).mono_set hsub_Ioi
      have h1 : ∫ y in Set.Ioi (x - x₁),
          (superM α β r p L t (x - y) - superM α β r p L t x) * J y ≤
          J₀ * ∫ y in Set.Ioi (x - x₁), Real.exp (-y ^ β) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hint_C.mono_set Set.Ioi_subset_Ici_self)
          (hint_exp.const_mul J₀) measurableSet_Ioi fun y hy ↦ ?_
        have hdiff_le1 : superM α β r p L t (x - y) - superM α β r p L t x ≤ 1 := by
          linarith [superM_le_one hPr ht_star (x - y), superM_pos α β r p L t x]
        exact (mul_le_mul_of_nonneg_right hdiff_le1 (hJ.nonneg y)).trans
          (by rw [one_mul]; exact hK.le_mul_Z (hsub_Ioi hy))
      have h2 := (hSubexp (x - x₁) (by linarith)).2
      have h3 := hI1_cmp t ht_I1 x hx
      rw [show (p - (1 - β)) / β = (p + β - 1) / β by ring] at h3
      calc ∫ y in Set.Ioi (x - x₁),
            (superM α β r p L t (x - y) - superM α β r p L t x) * J y
          ≤ J₀ * Ctail * ((x - x₁) ^ (1 - β) * Real.exp (-(x - x₁) ^ β)) := by
            linarith [h1.trans (mul_le_mul_of_nonneg_left h2 hK.J₀_pos.le)]
        _ ≤ J₀ * Ctail * (CI1 * w α β r p L t x /
              (1 - Real.log (w α β r p L t x)) ^ ((p + β - 1) / β)) :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg hK.J₀_pos.le hCtail.le)
        _ = C₂ * (w α β r p L t x /
              (1 - Real.log (w α β r p L t x)) ^ ((p + β - 1) / β)) := by dsimp [C₂]; ring
    have hI4 := superM_I4_tail_bound hPr hK ht_star (hint_A.mono_set Set.Ioo_subset_Ico_self)
      hgap3 hY_lt hδY
    have hI5 := superM_I5_tail_bound hPr hK ht_star (hint_B.mono_set Set.Ioo_subset_Ico_self)
      hgap3 hY2 hY_lt hδY hx_pt (hI5_cmp t ht_I5 x hx)
    rw [nonlocalPVOp_def, nonlocalOuterOp_eq_Iic_add_Ici zero_lt_one hout_int, hIci_split]
    dsimp [C₃, C₄, E, M1] at hI3 hI4 hI5 ⊢
    linarith
  refine ⟨tDdag, htDdag, C₂, hC₂_pos, C₃, hC₃_pos, C₄, hC₄_pos, fun ρ hρ t ht x hx ↦ ?_⟩
  have hr_ne : r ≠ 0 := hPr.r_pos.ne'
  have hτ_ge : tDdag ≤ ρ / r * t := by
    have ht_pos : 0 < t :=
      lt_of_lt_of_le (lt_of_lt_of_le (tStar_pos hPr.alpha_pos hPr.r_pos) htDdag) ht
    exact ht.trans ((le_mul_iff_one_le_left ht_pos).mpr ((one_le_div hPr.r_pos).mpr hρ))
  have hx' : xLevel α β r p L ϱ (ρ / r * t) ≤ x := by rwa [← xLevel_scale hr_ne]
  rw [show superM α β ρ p L t = superM α β r p L (ρ / r * t) from funext fun _ ↦ superM_scale hr_ne,
    w_scale hr_ne]
  exact hbase (ρ / r * t) hτ_ge x hx'

/-- Tail dispersal estimate on `x ≥ x_ϱ(t)` for `ϱ ∈ (0, 1)`. -/
theorem exists_nonlocalPVOp_superM_tail_bound {α β r ρ p L ϱ : ℝ} {J : ℝ → ℝ}
    {J₀ J₁ R₀ : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀)
    (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ tDdag ≥ tStar α r, ∃ C₂ > 0, ∃ C₃ > 0, ∃ C₄ > 0,
      ∀ t ≥ tDdag, ∀ x ≥ xLevel α β ρ p L ϱ t,
        nonlocalPVOp J (superM α β ρ p L t) x ≤
          C₂ * (w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ ((p + β - 1) / β)) +
          C₃ * (w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α) +
          C₄ * (w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ ((p - pTilde α β) / β)) := by
  obtain ⟨tDdag, htDdag, C₂, hC₂, C₃, hC₃, C₄, hC₄, hunif⟩ :=
    exists_nonlocalPVOp_superM_tail_bound_uniform (isAlgUpperAdmissible_base hP) hK hϱ
  exact ⟨tDdag, htDdag, C₂, hC₂, C₃, hC₃, C₄, hC₄, hunif ρ hP.r_le_rho⟩

/-! ### Section 3: Super-Solution PDE Inequality (Proposition `\ref{apubp}`) -/

/-- Super-solution PDE inequality with uniform time threshold: when `p ≥ p̃ + α β`, there exist
`ρ̄ ≥ r` and `t̄ ≥ t^⋆` such that `∂_t m(t, x) - D[m](t, x) - f(m(t, x)) ≥ 0` for all `ρ ≥ ρ̄`,
`t ≥ t̄`, and `x > x₁(t)`. -/
theorem exists_rhoBar_tBar_superM_supersol {α β r p L K ξ₀ : ℝ} {f J : ℝ → ℝ}
    {J₀ J₁ R₀ : ℝ} (hPr : IsAlgUpperAdmissible α β r r p L)
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀)
    (hf : IsLogAlleeReaction f α r K ξ₀) (hp : pTilde α β + α * β ≤ p) :
    ∃ ρBar ≥ r, ∃ tBar ≥ tStar α r, ∀ ρ ≥ ρBar, ∀ t ≥ tBar, ∀ x > xLevel α β ρ p L 1 t,
      deriv (fun s ↦ superM α β ρ p L s x) t - nonlocalPVOp J (superM α β ρ p L t) x -
        f (superM α β ρ p L t x) ≥ 0 := by
  obtain ⟨t₀, ht₀, hfdm⟩ := exists_nonlocalPVOp_superM_le_c1Const_uniform hPr hK
  obtain ⟨tDdag, _, C₂, hC₂, C₃, hC₃, C₄, hC₄, htail⟩ :=
    exists_nonlocalPVOp_superM_tail_bound_uniform hPr hK
      (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
  have h1log2_pos : 0 < 1 + Real.log 2 := add_pos zero_lt_one (Real.log_pos one_lt_two)
  let ρ₀ : ℝ := r + 2 * (1 + Real.log 2) ^ α * c1Const α β J₁ J
  let ρBar : ℝ := max ρ₀ (r + C₂ + C₃ + C₄)
  have hρBar_ge : r ≤ ρBar := (by linarith : r ≤ r + C₂ + C₃ + C₄).trans (le_max_right _ _)
  refine ⟨ρBar, hρBar_ge, max t₀ tDdag, le_trans ht₀ (le_max_left _ _), fun ρ hρ t ht x hx ↦ ?_⟩
  have hPρ := isAlgUpperAdmissible_of_ge hPr (hρBar_ge.trans hρ)
  have ht_star : tStar α r ≤ t := le_trans (le_trans ht₀ (le_max_left _ _)) ht
  have hw_Ioc : w α β ρ p L t x ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨w_pos _ _ _ _ _ _ _, w_le_level hPρ one_mem_Ioc_two ht_star hx.le⟩
  have hf_le : f (superM α β ρ p L t x) ≤
      r * w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α := by
    rw [superM_of_gt hx]; exact hf.upper_bound_one_sub_log hw_Ioc
  set W := w α β ρ p L t x
  set S := 1 - Real.log W
  have hS_ge1 : 1 ≤ S := one_le_one_sub_log hw_Ioc.1 hw_Ioc.2
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge1
  have hsub_ge : (ρ - r) * (W / S ^ α) ≤
      deriv (fun s ↦ superM α β ρ p L s x) t - f (superM α β ρ p L t x) := by
    rw [deriv_superM_t_eq hPρ ht_star hx]; dsimp [W, S]
    linarith [show ρ * W / S ^ α - r * W / S ^ α = (ρ - r) * (W / S ^ α) by ring]
  rcases le_or_gt x (xLevel α β ρ p L (1 / 2) t) with hx_le | hx_gt
  · have hD_le := hfdm ρ (hρBar_ge.trans hρ) t ((le_max_left _ _).trans ht) x hx
    have hw_ge_half : (1 / 2 : ℝ) ≤ W := by
      have h1 := antitoneOn_w hPρ one_mem_Ioc_two ht_star hx.le (hx.le.trans hx_le) hx_le
      dsimp only at h1
      rwa [w_xLevel_eq hPρ (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioc 0 2) ht_star] at h1
    have hfrac_ge : (1 / 2 : ℝ) / (1 + Real.log 2) ^ α ≤ W / S ^ α := by
      simpa [one_div, Real.log_inv, sub_neg_eq_add] using
        (strictMonoOn_div_one_sub_log_rpow hPr.alpha_pos).monotoneOn
          ⟨by norm_num, by norm_num⟩ hw_Ioc hw_ge_half
    have hlow : c1Const α β J₁ J ≤ (ρ - r) * (W / S ^ α) := by
      calc c1Const α β J₁ J
          = (ρ₀ - r) * ((1 / 2 : ℝ) / (1 + Real.log 2) ^ α) := by
            dsimp [ρ₀]; field_simp [(Real.rpow_pos_of_pos h1log2_pos α).ne']; ring
        _ ≤ (ρ - r) * ((1 / 2 : ℝ) / (1 + Real.log 2) ^ α) :=
            mul_le_mul_of_nonneg_right (by linarith [(le_max_left _ _).trans hρ])
              (div_nonneg (by norm_num) (Real.rpow_nonneg h1log2_pos.le α))
        _ ≤ (ρ - r) * (W / S ^ α) :=
            mul_le_mul_of_nonneg_left hfrac_ge (by linarith [hρBar_ge.trans hρ])
    linarith
  · have hD_le := htail ρ (hρBar_ge.trans hρ) t ((le_max_right _ _).trans ht) x hx_gt.le
    have hpt_gt2 := two_lt_pTilde hPr.alpha_pos hPr.beta_pos hPr.beta_lt
    have hd1 : W / S ^ ((p + β - 1) / β) ≤ W / S ^ α :=
      div_le_div_of_nonneg_left hw_Ioc.1.le (Real.rpow_pos_of_pos hS_pos α)
        (Real.rpow_le_rpow_of_exponent_le hS_ge1
          ((le_div_iff₀ hPr.beta_pos).mpr (by linarith [hPr.beta_pos])))
    have hd2 : W / S ^ ((p - pTilde α β) / β) ≤ W / S ^ α :=
      div_le_div_of_nonneg_left hw_Ioc.1.le (Real.rpow_pos_of_pos hS_pos α)
        (Real.rpow_le_rpow_of_exponent_le hS_ge1 ((le_div_iff₀ hPr.beta_pos).mpr (by linarith)))
    have hD_comb : nonlocalPVOp J (superM α β ρ p L t) x ≤ (C₂ + C₃ + C₄) * (W / S ^ α) := by
      have h1 := mul_le_mul_of_nonneg_left hd1 hC₂.le
      have h2 := mul_le_mul_of_nonneg_left hd2 hC₄.le
      dsimp [W, S] at h1 h2 ⊢; linarith
    have hmul : (C₂ + C₃ + C₄) * (W / S ^ α) ≤ (ρ - r) * (W / S ^ α) :=
      mul_le_mul_of_nonneg_right (by linarith [(le_max_right _ _).trans hρ])
        (div_nonneg hw_Ioc.1.le (Real.rpow_nonneg hS_pos.le α))
    linarith

/-- Super-solution PDE inequality: when `p ≥ p̃ + α β`, there exists `ρ̄ ≥ r` such that for every
`ρ ≥ ρ̄`, there exists `t̄ ≥ t^⋆` such that `∂_t m(t, x) - D[m](t, x) - f(m(t, x)) ≥ 0` for all
`t ≥ t̄` and `x > x₁(t)`. -/
theorem exists_rhoBar_superM_supersol {α β r p L K ξ₀ : ℝ} {f J : ℝ → ℝ}
    {J₀ J₁ R₀ : ℝ} (hPr : IsAlgUpperAdmissible α β r r p L)
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀)
    (hf : IsLogAlleeReaction f α r K ξ₀) (hp : pTilde α β + α * β ≤ p) :
    ∃ ρBar ≥ r, ∀ ρ ≥ ρBar, ∃ tBar ≥ tStar α r, ∀ t ≥ tBar, ∀ x > xLevel α β ρ p L 1 t,
      deriv (fun s ↦ superM α β ρ p L s x) t - nonlocalPVOp J (superM α β ρ p L t) x -
        f (superM α β ρ p L t x) ≥ 0 := by
  obtain ⟨ρBar, hρBar, tBar, htBar, h⟩ := exists_rhoBar_tBar_superM_supersol hPr hK hf hp
  exact ⟨ρBar, hρBar, fun ρ hρ ↦ ⟨tBar, htBar, h ρ hρ⟩⟩

/-! ### Section 4: Counterexample for the `\tilde p` Sign Typo (`0 < p < 1 - β`) -/

private lemma w_le_exp_mul_v0 {α β r ρ p L t x : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (ht : tStar α r ≤ t) (hx : xLevel α β ρ p L 1 t ≤ x) :
    w α β ρ p L t x ≤ Real.exp (ρ * (α + 1) * t) * v0 β p L x := by
  have ha1 : 0 < α + 1 := by linarith [hP.alpha_pos]
  have ht_pos : 0 < t := lt_of_lt_of_le (tStar_pos hP.alpha_pos hP.r_pos) ht
  set A := 1 - Real.log (v0 β p L x)
  set c := ρ * (α + 1) * t
  have hA_ge1 : 1 ≤ A := one_le_one_sub_log_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L x
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge1
  have hc_pos : 0 < c := mul_pos (mul_pos hP.rho_pos ha1) ht_pos
  have hinner : 0 < A ^ (α + 1) - c := w_inner_pos hP one_mem_Ioc_two ht hx
  set u := c / A ^ (α + 1)
  have hu0 : 0 ≤ u := div_nonneg hc_pos.le (Real.rpow_nonneg hA_pos.le _)
  have hu1 : u ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hA_pos _)).mpr (by linarith)
  have hbern := one_sub_rpow_ge_one_sub (one_div_pos.mpr ha1).le
    ((div_le_one ha1).mpr (by linarith [hP.alpha_pos])) hu0 hu1
  have hrad : (A ^ (α + 1) - c) ^ (1 / (α + 1)) = A * (1 - u) ^ (1 / (α + 1)) := by
    rw [show A ^ (α + 1) - c = A ^ (α + 1) * (1 - u) by
      dsimp [u]; field_simp [(Real.rpow_pos_of_pos hA_pos _).ne'],
      Real.mul_rpow (Real.rpow_nonneg hA_pos.le _) (sub_nonneg.mpr hu1),
      ← Real.rpow_mul hA_pos.le, mul_one_div_cancel ha1.ne', Real.rpow_one]
  have hdiff_le : A - (A ^ (α + 1) - c) ^ (1 / (α + 1)) ≤ c := by
    rw [hrad]
    have h2 : A * u = c / A ^ α := by
      dsimp [u]; rw [Real.rpow_add_one hA_pos.ne']
      field_simp [hA_pos.ne', (Real.rpow_pos_of_pos hA_pos α).ne']
    have h3 : c / A ^ α ≤ c := div_le_self hc_pos.le (Real.one_le_rpow hA_ge1 hP.alpha_pos.le)
    nlinarith
  rw [w_def, show Real.exp (ρ * (α + 1) * t) * v0 β p L x =
    Real.exp (ρ * (α + 1) * t + Real.log (v0 β p L x)) by
    rw [Real.exp_add, Real.exp_log (v0_pos hP.L_pos x)]]
  refine Real.exp_le_exp.mpr ?_
  dsimp [A, c] at hdiff_le; linarith

/-- Pointwise failure of the super-solution inequality for `0 < p < 1 - β` on the canonical
sub-exponential kernel and canonical logarithmic Allee reaction: for every `ρ ≥ r` and `t ≥ t^⋆`,
there exists `x > x₁(t)` where `∂_t m - D[m] - f(m) < 0`. -/
theorem exists_superM_supersol_fail_of_p_lt_one_sub_beta {α β r ρ p L t : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) (hp_lt : p < 1 - β) (ht : tStar α r ≤ t) :
    ∃ x > xLevel α β ρ p L 1 t,
      deriv (fun s ↦ superM α β ρ p L s x) t -
        nonlocalPVOp (canonicalSubexpKernel β) (superM α β ρ p L t) x -
        canonicalLogAllee α r (superM α β ρ p L t x) < 0 := by
  have hK := isDecayKernelHyp_canonicalSubexpKernel hP.beta_pos
  have hJ := isSymmetricLevyKernel_of_isDecayKernelHyp hK
  have hf := isLogAlleeReaction_canonicalLogAllee hP.alpha_pos hP.r_pos
  obtain ⟨Clow, hClow, _, _, hSubexp⟩ := exists_subexp_tail_bounds hP.beta_pos hP.beta_lt_one
  set x₁ := xLevel α β ρ p L 1 t
  set xh := xLevel α β ρ p L (1 / 2) t
  have hx₁L : L < x₁ := L_lt_xLevel hP one_mem_Ioc_two ht
  set CJ := ∫ y in Set.Ici (1 : ℝ), canonicalSubexpKernel β y
  have hCJ_nn : 0 ≤ CJ := setIntegral_nonneg measurableSet_Ici fun y _ ↦ hJ.nonneg y
  set Klo := (1 / 2) * Clow * (2 : ℝ) ^ (β - 1)
  have hKlo_pos : 0 < Klo := mul_pos (mul_pos (by norm_num) hClow)
    (Real.rpow_pos_of_pos zero_lt_two _)
  set Khi := (ρ + CJ) * Real.exp (ρ * (α + 1) * t) * cL β p L
  have ht_zero : Tendsto (fun x : ℝ ↦ Khi * x ^ (p - (1 - β))) atTop (nhds 0) := by
    have h0 := (tendsto_rpow_neg_atTop (sub_pos.mpr hp_lt)).const_mul Khi
    rw [mul_zero] at h0; exact h0.congr fun x ↦ by congr 2; ring
  obtain ⟨Rx, hRx⟩ := eventually_atTop.mp (ht_zero.eventually (gt_mem_nhds hKlo_pos))
  set x := max (max Rx (2 * x₁)) (max xh (x₁ + 2))
  have hx_Rx : Rx ≤ x := le_trans (le_max_left _ _) (le_max_left _ _)
  have hx_2x1 : 2 * x₁ ≤ x := le_trans (le_max_right _ _) (le_max_left _ _)
  have hx_xh : xh ≤ x := le_trans (le_max_left _ _) (le_max_right _ _)
  have hx_x12 : x₁ + 2 ≤ x := le_trans (le_max_right _ _) (le_max_right _ _)
  have hx_gt1 : x₁ < x := by linarith
  have hxpos : 0 < x := lt_trans hP.L_pos (lt_trans hx₁L hx_gt1)
  refine ⟨x, hx_gt1, ?_⟩
  have hm_eq := superM_of_gt hx_gt1
  have hw_Ioc : w α β ρ p L t x ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨w_pos _ _ _ _ _ _ _, w_le_level hP one_mem_Ioc_two ht hx_gt1.le⟩
  have hf_nn : 0 ≤ canonicalLogAllee α r (superM α β ρ p L t x) := by
    rw [hm_eq]; exact hf.nonneg ⟨hw_Ioc.1.le, hw_Ioc.2⟩
  have hdt_le : deriv (fun s ↦ superM α β ρ p L s x) t ≤ ρ * w α β ρ p L t x := by
    rw [deriv_superM_t_eq hP ht hx_gt1]
    exact div_le_self (mul_nonneg hP.rho_pos.le hw_Ioc.1.le)
      (Real.one_le_rpow (one_le_one_sub_log hw_Ioc.1 hw_Ioc.2) hP.alpha_pos.le)
  have hin_nn : 0 ≤ nonlocalInnerOp (canonicalSubexpKernel β) 1 (superM α β ρ p L t) x := by
    have hw_conv := (convexOn_w hP one_mem_Ioc_two ht).subset
      (fun z hz ↦ show x₁ ≤ z by linarith [hz.1] : Set.Ioo (x - 1) (x + 1) ⊆ Set.Ici x₁)
      (convex_Ioo _ _)
    refine nonlocalInnerOp_nonneg_of_convexOn hJ.nonneg
      ⟨convex_Ioo _ _, fun y₁ hy₁ y₂ hy₂ u v hu hv huv ↦ ?_⟩
    have hcomb_mem := (convex_Ioo (x - 1) (x + 1)) hy₁ hy₂ hu hv huv
    rw [superM_of_gt (by linarith [hcomb_mem.1]), superM_of_gt (by linarith [hy₁.1]),
      superM_of_gt (by linarith [hy₂.1])]
    exact hw_conv.2 hy₁ hy₂ hu hv huv
  have hout_int := hJ.integrableOn_outer_diff x zero_lt_one
    (continuous_superM_x hP ht).aestronglyMeasurable (superM_bdd hP ht)
  have hleft_ge : -(CJ * w α β ρ p L t x) ≤
      ∫ y in Set.Iic (-1 : ℝ),
        (superM α β ρ p L t (x - y) - superM α β ρ p L t x) * canonicalSubexpKernel β y := by
    have heq_CJ : ∫ y in Set.Iic (-1 : ℝ), canonicalSubexpKernel β y = CJ := by
      have hpre : Neg.neg ⁻¹' Set.Ici (1 : ℝ) = Set.Iic (-1 : ℝ) := by
        ext y; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      calc ∫ y in Set.Iic (-1 : ℝ), canonicalSubexpKernel β y
          = ∫ y in Neg.neg ⁻¹' Set.Ici (1 : ℝ), canonicalSubexpKernel β (-y) := by
            rw [hpre]; exact setIntegral_congr_fun measurableSet_Iic fun y _ ↦ (hJ.symm y).symm
        _ = CJ := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
            (MeasurableEquiv.neg ℝ).measurableEmbedding (canonicalSubexpKernel β) (Set.Ici 1)
    have hint_l := hout_int.mono_set (s := Set.Iic (-1 : ℝ)) fun y hy ↦ by
      change 1 ≤ |y|; rw [abs_of_neg (by linarith [hy.out])]; linarith [hy.out]
    have hmono := setIntegral_mono_on
      ((hJ.integrableOn_Iic_neg_of_pos zero_lt_one).const_mul (-w α β ρ p L t x)) hint_l
      measurableSet_Iic fun y _ ↦ mul_le_mul_of_nonneg_right
        (by rw [hm_eq]; linarith [superM_pos α β ρ p L t (x - y)]) (hJ.nonneg y)
    rw [integral_const_mul, heq_CJ] at hmono; linarith
  have hright_ge : Klo * x ^ (1 - β) * Real.exp (-x ^ β) ≤
      ∫ y in Set.Ici (1 : ℝ),
        (superM α β ρ p L t (x - y) - superM α β ρ p L t x) * canonicalSubexpKernel β y := by
    have hint_r := hout_int.mono_set (fun _ hy ↦ le_trans hy (le_abs_self _) :
      Set.Ici (1 : ℝ) ⊆ {y | 1 ≤ |y|})
    have hsub_tail : Set.Ioi (x - x₁) ⊆ Set.Ici (1 : ℝ) :=
      fun y (hy : x - x₁ < y) ↦ show (1 : ℝ) ≤ y by linarith
    have hstep1 : ∫ y in Set.Ioi (x - x₁),
          (superM α β ρ p L t (x - y) - superM α β ρ p L t x) * canonicalSubexpKernel β y ≤
        ∫ y in Set.Ici (1 : ℝ),
          (superM α β ρ p L t (x - y) - superM α β ρ p L t x) * canonicalSubexpKernel β y := by
      refine setIntegral_mono_set hint_r ?_ (Eventually.of_forall hsub_tail)
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ici]
      exact Eventually.of_forall fun y (hy : 1 ≤ y) ↦
        mul_nonneg (sub_nonneg.mpr (antitone_superM_x hP ht (by linarith))) (hJ.nonneg y)
    have hint_exp : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ β)) (Set.Ioi (x - x₁)) volume := by
      simpa using (integrableOn_rpow_mul_exp_neg_rpow hP.beta_pos 0).mono_set hsub_tail
    have hw_le_half := w_le_level hP (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioc 0 2) ht hx_xh
    have hstep2 : (1 / 2 : ℝ) * ∫ y in Set.Ioi (x - x₁), Real.exp (-y ^ β) ≤
        ∫ y in Set.Ioi (x - x₁),
          (superM α β ρ p L t (x - y) - superM α β ρ p L t x) * canonicalSubexpKernel β y := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_exp.const_mul (1 / 2)) (hint_r.mono_set hsub_tail)
        measurableSet_Ioi fun y hy ↦ ?_
      have hy1 : 1 ≤ y := hsub_tail hy
      rw [superM_of_le (by linarith [hy.out]), hm_eq,
        canonicalSubexpKernel_of_one_le_abs (le_trans hy1 (le_abs_self y)),
        abs_of_nonneg (zero_le_one.trans hy1)]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    have htail_low := (hSubexp (x - x₁) (by linarith)).1
    have hexp_ge : Real.exp (-x ^ β) ≤ Real.exp (-(x - x₁) ^ β) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      exact Real.rpow_le_rpow (by linarith) (by linarith [lt_trans hP.L_pos hx₁L]) hP.beta_pos.le
    have hpow_ge : (2 : ℝ) ^ (β - 1) * x ^ (1 - β) ≤ (x - x₁) ^ (1 - β) := by
      rw [show (2 : ℝ) ^ (β - 1) * x ^ (1 - β) = (x / 2) ^ (1 - β) by
        rw [Real.div_rpow hxpos.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
          show -(1 - β) = β - 1 by ring, mul_comm]]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hP.one_sub_beta_pos.le
    have hm := mul_le_mul hpow_ge hexp_ge (Real.exp_nonneg _) (Real.rpow_nonneg (by linarith) _)
    have hprod_ge : Klo * x ^ (1 - β) * Real.exp (-x ^ β) ≤
        (1 / 2) * (Clow * (x - x₁) ^ (1 - β) * Real.exp (-(x - x₁) ^ β)) := by
      have hscaled := mul_le_mul_of_nonneg_left hm
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hClow.le)
      dsimp [Klo]; linarith
    exact hprod_ge.trans ((mul_le_mul_of_nonneg_left htail_low (by norm_num)).trans
      (hstep2.trans hstep1))
  have hD_ge : Klo * x ^ (1 - β) * Real.exp (-x ^ β) - CJ * w α β ρ p L t x ≤
      nonlocalPVOp (canonicalSubexpKernel β) (superM α β ρ p L t) x := by
    rw [nonlocalPVOp_def, nonlocalOuterOp_eq_Iic_add_Ici zero_lt_one hout_int]; linarith
  have hw_ub : w α β ρ p L t x ≤
      Real.exp (ρ * (α + 1) * t) * cL β p L * x ^ p * Real.exp (-x ^ β) := by
    have h1 := w_le_exp_mul_v0 hP ht hx_gt1.le
    rw [v0_of_ge (lt_trans hx₁L hx_gt1).le] at h1; linarith
  have hcomb : (ρ + CJ) * w α β ρ p L t x ≤ Khi * x ^ p * Real.exp (-x ^ β) := by
    have h1 := mul_le_mul_of_nonneg_left hw_ub (by linarith [hP.rho_pos] : 0 ≤ ρ + CJ)
    dsimp [Khi]; linarith
  have hfinal : Khi * x ^ p * Real.exp (-x ^ β) < Klo * x ^ (1 - β) * Real.exp (-x ^ β) := by
    rw [show x ^ p = x ^ (p - (1 - β)) * x ^ (1 - β) by rw [← Real.rpow_add hxpos]; congr 1; ring]
    linarith [mul_lt_mul_of_pos_right (hRx x hx_Rx)
      (mul_pos (Real.rpow_pos_of_pos hxpos (1 - β)) (Real.exp_pos (-x ^ β)))]
  linarith

/-- Whenever `0 < p < 1 - β`, the negative exponent expression `2 / (β * (α + 1) - 1) + α * β ≤ p`
holds, yet for the canonical sub-exponential kernel and canonical logarithmic Allee reaction no
choice of `ρBar ≥ r` and `tBar ≥ t^⋆` makes `superM` a super-solution on `{x > x₁(t)}`. -/
theorem not_superM_supersol_of_p_lt_one_sub_beta {α β r p L : ℝ}
    (hPr : IsAlgUpperAdmissible α β r r p L) (hp_lt : p < 1 - β) :
    2 / (β * (α + 1) - 1) + α * β ≤ p ∧
      ¬ ∃ ρBar ≥ r, ∀ ρ ≥ ρBar, ∃ tBar ≥ tStar α r, ∀ t ≥ tBar, ∀ x > xLevel α β ρ p L 1 t,
        0 ≤ deriv (fun s ↦ superM α β ρ p L s x) t -
          nonlocalPVOp (canonicalSubexpKernel β) (superM α β ρ p L t) x -
          canonicalLogAllee α r (superM α β ρ p L t x) := by
  refine ⟨?_, fun ⟨ρBar, hρBar, h⟩ ↦ ?_⟩
  · have hden_neg : β * (α + 1) - 1 < 0 := sub_neg.mpr hPr.beta_mul_add_one_lt_one
    have hquot_lt : 2 / (β * (α + 1) - 1) < -2 := (div_lt_iff_of_neg hden_neg).mpr
      (by linarith [mul_pos hPr.beta_pos (show 0 < α + 1 by linarith [hPr.alpha_pos])])
    linarith [hPr.p_pos, hPr.beta_mul_add_one_lt_one, hPr.beta_pos]
  · obtain ⟨tBar, htBar, ht⟩ := h ρBar le_rfl
    obtain ⟨x, hx, hfail⟩ := exists_superM_supersol_fail_of_p_lt_one_sub_beta
      (isAlgUpperAdmissible_of_ge hPr hρBar) hp_lt htBar
    linarith [ht tBar le_rfl x hx]

end Papers.arxiv_2412_06505.AlgUpper
