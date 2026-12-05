module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Kleer, Johan S. H. van Leeuwaarden,
   Bas Verseveldt, "Distribution-free expectation operators for robust pricing and stocking with
   heavy-tailed demand", arXiv:2409.17962, https://arxiv.org/abs/2409.17962. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17962.MadReduction

import TauCeti.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Distribution-Free Max-Operator Bounds (Section 3.3)

Formalizes Section 3.3 of Kleer, van Leeuwaarden, and Verseveldt (`arXiv:2409.17962`), solving
`sup_{P ∈ P(μ, s, φ)} E_P[max(X - t, 0)]` for general convex dispersion functions (`thm:max`),
`p`-th power deviations (`col:max`) including Scarf's `p = 2` mean-variance formula, and
mean-absolute-deviation ambiguity (`thm:maxoperatormad`).

## Main declarations

- `Papers.arxiv_2409_17962.continuousOn_deriv_Iio`, `continuousOn_deriv_Ioi`, `tangentIntercept`,
  `tangentIntercept_def`, `tangentIntercept_apply`, `neg_tangentIntercept`,
  `maxOperator_params_bracket`, `existsUnique_maxOperator_params`, `integral_max_sub_twoPointLaw`,
  `maxOperator_le_of_system`, `sSup_maxOperator_eq`,
  `existsUnique_maxOperator_power`, `sSup_maxOperator_power_eq`,
  `varianceAmbiguity_eq_meanDispersionAmbiguity_sq`, `scarf_maxOperator_le`,
  `sSup_maxOperator_variance_eq`, `maxOperator_mad_eq_formula`, `integral_max_sub_le_mad_of_lt`,
  `tendsto_integral_max_sub_mad_atBot`, `sSup_maxOperator_mad_of_lt`,
  `integral_max_sub_le_mad_of_gt`, `tendsto_integral_max_sub_mad_nhdsLT`,
  `sSup_maxOperator_mad_of_gt`, `integral_max_sub_mad_of_eq`, `sSup_maxOperator_mad_of_eq`

## Source correspondence

- `FundamentalQuantities.tex`: Theorem `\ref{thm:max}` (`L202-267`), Corollary `\ref{col:max}`
  (`L270-281`), Scarf `p = 2` (`L288-309`), Theorem `\ref{thm:maxoperatormad}` (`L312-338`),
  and Eq. `\eqref{eq:tomaximize}` (`L335`).

## Formalization Notes

None (formalization notes on `FundamentalQuantities.tex`: line 239 prints `q` for `t`; lines
248-249 differentiate `φ'` though `ass:phi` only assumes first differentiability on `ℝ \ {μ}` —
proved here without `φ''`; lines 307-309 omit `-` before `\sigma^2` and write `(t - \mu^2)` in
`v_2`; line 320 prints `v_1 \rightarrow \infty` for `v_2 \rightarrow \infty`; and `col:max`
tacitly requires `0 < s`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2409_17962

/-! ### Convex derivative regularity and tangent-intercept lemmas -/

private lemma isAssPhi_deriv_strictMonoOn {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) :
    StrictMonoOn (deriv φ) ({μ}ᶜ : Set ℝ) := by
  rw [IsAssPhi_def] at hφ
  exact fun x hx y hy hxy ↦ (hφ.1.deriv_lt_slope (mem_univ x) (mem_univ y) hxy (hφ.2.1 x hx)).trans
    (hφ.1.slope_lt_deriv (mem_univ x) (mem_univ y) hxy (hφ.2.1 y hy))

private lemma isAssPhi_tangent_le {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ)
    {v : ℝ} (hv : v ≠ μ) (x : ℝ) : φ v + deriv φ v * (x - v) ≤ φ x := by
  rw [IsAssPhi_def] at hφ
  rcases lt_trichotomy v x with hlt | rfl | hgt
  · have hsl := hφ.1.convexOn.deriv_le_slope (mem_univ v) (mem_univ x) hlt (hφ.2.1 v hv)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hsl; linarith
  · simp
  · have hsl := hφ.1.convexOn.slope_le_deriv (mem_univ x) (mem_univ v) hgt (hφ.2.1 v hv)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hsl; linarith

private lemma isAssPhi_tangent_lt {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ)
    {v x : ℝ} (hv : v ≠ μ) (hvx : x ≠ v) : φ v + deriv φ v * (x - v) < φ x := by
  rw [IsAssPhi_def] at hφ
  rcases lt_or_gt_of_ne hvx with hlt | hgt
  · have hsl := hφ.1.slope_lt_deriv (mem_univ x) (mem_univ v) hlt (hφ.2.1 v hv)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at hsl; linarith
  · have hsl := hφ.1.deriv_lt_slope (mem_univ v) (mem_univ x) hgt (hφ.2.1 v hv)
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt)] at hsl; linarith

private lemma slope_double_step_eq (φ : ℝ → ℝ) (x₀ y : ℝ) (hy : y ≠ x₀) :
    (φ (2 * y - x₀) - φ y) / ((2 * y - x₀) - y) =
      2 * slope φ x₀ (2 * y - x₀) - slope φ x₀ y := by
  have h1 : y - x₀ ≠ 0 := sub_ne_zero.mpr hy
  have h2 : (2 * y - x₀) - x₀ ≠ 0 := by
    rw [show (2 * y - x₀) - x₀ = 2 * (y - x₀) by ring]; exact mul_ne_zero two_ne_zero h1
  have h3 : (2 * y - x₀) - y ≠ 0 := by rw [show (2 * y - x₀) - y = y - x₀ by ring]; exact h1
  simp only [slope_def_field]; field_simp [h1, h2, h3]; ring

private lemma continuousAt_deriv_of_ne {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ)
    {x₀ : ℝ} (hx₀ : x₀ ≠ μ) : ContinuousAt (deriv φ) x₀ := by
  have hφ' := hφ; rw [IsAssPhi_def] at hφ'
  have hmono := isAssPhi_deriv_strictMonoOn hφ
  have hslope := hasDerivAt_iff_tendsto_slope.mp (hφ'.2.1 x₀ hx₀).hasDerivAt
  have h2 : Tendsto (fun y : ℝ ↦ 2 * y - x₀) (𝓝[≠] x₀) (𝓝[≠] x₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun y : ℝ ↦ 2 * y - x₀) x₀ :=
        (continuousAt_const.mul continuousAt_id).sub continuousAt_const
      simpa [show 2 * x₀ - x₀ = x₀ by ring] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy heq
      rw [mem_compl_iff, mem_singleton_iff] at hy; rw [mem_singleton_iff] at heq
      exact hy (by linarith)
  have hcomb : Tendsto (fun y : ℝ ↦ 2 * slope φ x₀ (2 * y - x₀) - slope φ x₀ y)
      (𝓝[≠] x₀) (𝓝 (deriv φ x₀)) := by
    simpa only [Function.comp_apply, show 2 * deriv φ x₀ - deriv φ x₀ = deriv φ x₀ by ring] using
      ((hslope.comp h2).const_mul 2).sub hslope
  set r : ℝ := |x₀ - μ| / 2; have hr : 0 < r := by positivity
  have hne : ∀ z : ℝ, x₀ - 2 * r < z → z < x₀ + 2 * r → z ≠ μ := fun z h1 h2 hzw ↦ by
    rw [hzw] at h1 h2
    exact lt_irrefl _ (abs_sub_comm μ x₀ ▸
      (abs_lt.mpr (by dsimp [r] at h1 h2; constructor <;> linarith) : |μ - x₀| < |x₀ - μ|))
  have hmvt : ∀ a b : ℝ, a < b → x₀ - 2 * r < a → b < x₀ + 2 * r →
      ∃ c ∈ Ioo a b, deriv φ c = (φ b - φ a) / (b - a) := fun a b hab ha hb ↦
    exists_deriv_eq_slope φ hab hφ.continuous.continuousOn fun z hz ↦
      (hφ'.2.1 z (hne z (ha.trans hz.1) (hz.2.trans hb))).differentiableWithinAt
  have h_left : ContinuousWithinAt (deriv φ) (Set.Iio x₀) x₀ := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hcomb.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h)) tendsto_const_nhds ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (show x₀ - r < x₀ by linarith)] with y hy
      obtain ⟨c, hc, hceq⟩ := hmvt (2 * y - x₀) y (by linarith [hy.2])
        (by linarith [hy.1]) (by linarith [hy.2])
      rw [show 2 * slope φ x₀ (2 * y - x₀) - slope φ x₀ y = deriv φ c by
        rw [← slope_double_step_eq φ x₀ y hy.2.ne, ← neg_div_neg_eq, neg_sub, neg_sub, hceq]]
      exact (hmono (hne c (by linarith [hy.1, hc.1]) (by linarith [hy.2, hc.2]))
        (hne y (by linarith [hy.1]) (by linarith [hy.2])) hc.2).le
    · filter_upwards [Ioo_mem_nhdsLT (show x₀ - r < x₀ by linarith)] with y hy
      exact (hmono (hne y (by linarith [hy.1]) (by linarith [hy.2])) hx₀ hy.2).le
  have h_right : ContinuousWithinAt (deriv φ) (Set.Ioi x₀) x₀ := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hcomb.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (show x₀ < x₀ + r by linarith)] with y hy
      exact (hmono hx₀ (hne y (by linarith [hy.1]) (by linarith [hy.2])) hy.1).le
    · filter_upwards [Ioo_mem_nhdsGT (show x₀ < x₀ + r by linarith)] with y hy
      obtain ⟨c, hc, hceq⟩ := hmvt y (2 * y - x₀) (by linarith [hy.1])
        (by linarith [hy.1]) (by linarith [hy.2])
      rw [show 2 * slope φ x₀ (2 * y - x₀) - slope φ x₀ y = deriv φ c by
        rw [← slope_double_step_eq φ x₀ y hy.1.ne', hceq]]
      exact (hmono (hne y (by linarith [hy.1]) (by linarith [hy.2]))
        (hne c (by linarith [hy.1, hc.1]) (by linarith [hy.2, hc.2])) hc.1).le
  exact continuousAt_iff_continuous_left'_right'.mpr ⟨h_left, h_right⟩

/-- Continuity of `deriv φ` on `(-∞, μ)` for any dispersion function satisfying `IsAssPhi`. -/
theorem continuousOn_deriv_Iio {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) :
    ContinuousOn (deriv φ) (Set.Iio μ) := fun _ hx ↦
  (continuousAt_deriv_of_ne hφ (ne_of_lt hx)).continuousWithinAt

/-- Continuity of `deriv φ` on `(μ, ∞)` for any dispersion function satisfying `IsAssPhi`. -/
theorem continuousOn_deriv_Ioi {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) :
    ContinuousOn (deriv φ) (Set.Ioi μ) := fun _ hx ↦
  (continuousAt_deriv_of_ne hφ (ne_of_gt hx)).continuousWithinAt

private lemma tendsto_deriv_atTop {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) :
    Tendsto (deriv φ) atTop atTop := by
  have hφ' := hφ; rw [IsAssPhi_def] at hφ'
  refine tendsto_atTop_mono' atTop ?_ (by
    simpa only [neg_zero, sub_eq_add_neg, id_eq] using
      hφ.tendsto_div_atTop.atTop_add (((tendsto_const_nhds (x := φ 0)).div_atTop tendsto_id).neg))
  filter_upwards [eventually_gt_atTop (max 0 μ)] with v hv
  simpa [slope_def_field, sub_zero, sub_div] using hφ'.1.convexOn.slope_le_deriv (mem_univ 0)
    (mem_univ v) (lt_of_le_of_lt (le_max_left 0 μ) hv)
    (hφ'.2.1 v (lt_of_le_of_lt (le_max_right 0 μ) hv).ne')

private lemma tendsto_deriv_atBot {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) :
    Tendsto (deriv φ) atBot atBot := by
  have hφ' := hφ; rw [IsAssPhi_def] at hφ'
  refine tendsto_atBot_mono' atBot ?_ (by
    simpa only [neg_zero, sub_eq_add_neg, id_eq] using
      hφ.tendsto_div_atBot.atBot_add (((tendsto_const_nhds (x := φ 0)).div_atBot tendsto_id).neg))
  filter_upwards [eventually_lt_atBot (min 0 μ)] with v hv
  have hsl := hφ'.1.convexOn.deriv_le_slope (mem_univ v) (mem_univ 0)
    (lt_of_lt_of_le hv (min_le_left 0 μ)) (hφ'.2.1 v (lt_of_lt_of_le hv (min_le_right 0 μ)).ne)
  rwa [slope_def_field, zero_sub, ← neg_div_neg_eq, neg_sub, neg_neg, sub_div] at hsl

/-- Tangent intercept `L_x(t) = φ x + deriv φ x * (t - x)` of `φ` at `x` evaluated at `t`. -/
def tangentIntercept (φ : ℝ → ℝ) (t x : ℝ) : ℝ := φ x + deriv φ x * (t - x)

theorem tangentIntercept_def (φ : ℝ → ℝ) (t x : ℝ) :
    tangentIntercept φ t x = φ x + deriv φ x * (t - x) := by rfl

@[simp]
theorem tangentIntercept_apply (φ : ℝ → ℝ) (t x : ℝ) :
    tangentIntercept φ t x = φ x + deriv φ x * (t - x) := by rfl

/-- Negated tangent intercept identity `-tangentIntercept φ t x = (x - t) * deriv φ x - φ x`. -/
theorem neg_tangentIntercept (φ : ℝ → ℝ) (t x : ℝ) :
    -tangentIntercept φ t x = (x - t) * deriv φ x - φ x := by rw [tangentIntercept_apply]; ring

private lemma tangentIntercept_lt_of_le {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ)
    {t x y : ℝ} (hx : x ≠ μ) (hy : y ≠ μ) (hxy : x < y) (hyt : y ≤ t) :
    tangentIntercept φ t x < tangentIntercept φ t y := by
  have htan := isAssPhi_tangent_lt hφ hx hxy.ne'
  simp only [tangentIntercept_apply]; linarith [mul_nonneg
    (sub_nonneg.mpr (isAssPhi_deriv_strictMonoOn hφ hx hy hxy).le) (sub_nonneg.mpr hyt)]

private lemma tangentIntercept_gt_of_le {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ)
    {t x y : ℝ} (hx : x ≠ μ) (hy : y ≠ μ) (htx : t ≤ x) (hxy : x < y) :
    tangentIntercept φ t y < tangentIntercept φ t x := by
  have htan := isAssPhi_tangent_lt hφ hy hxy.ne
  simp only [tangentIntercept_apply]; linarith [mul_nonneg
    (sub_nonneg.mpr (isAssPhi_deriv_strictMonoOn hφ hx hy hxy).le) (sub_nonneg.mpr htx)]

/-- Any solution `(v₁, v₂)` with `v₁ < μ < v₂` to the tangent equation satisfies `v₁ < t < v₂`. -/
theorem maxOperator_params_bracket {t μ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ)
    {v₁ v₂ : ℝ} (hv₁ : v₁ < μ) (hv₂ : μ < v₂)
    (htan : (v₁ - t) * deriv φ v₁ - φ v₁ = (v₂ - t) * deriv φ v₂ - φ v₂) :
    v₁ < t ∧ t < v₂ := by
  have hL : tangentIntercept φ t v₁ = tangentIntercept φ t v₂ := by
    simpa only [← neg_tangentIntercept, neg_neg] using congrArg Neg.neg htan
  constructor <;> by_contra hle <;> push Not at hle
  · linarith [tangentIntercept_gt_of_le hφ hv₁.ne hv₂.ne' hle (hv₁.trans hv₂)]
  · linarith [tangentIntercept_lt_of_le hφ hv₁.ne hv₂.ne' (hv₁.trans hv₂) hle]

private lemma tendsto_tangentIntercept_atTop {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) (t : ℝ) :
    Tendsto (tangentIntercept φ t) atTop atBot := by
  have h_upper : ∀ᶠ v in atTop, tangentIntercept φ t v ≤ φ (t + 1) - deriv φ v := by
    filter_upwards [eventually_gt_atTop μ] with v hv
    rw [tangentIntercept_apply]; linarith [isAssPhi_tangent_le hφ hv.ne' (t + 1)]
  exact tendsto_atBot_mono' atTop h_upper (by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (tendsto_const_nhds (x := φ (t + 1))).add_atBot
        (tendsto_neg_atTop_atBot.comp (tendsto_deriv_atTop hφ)))

private lemma tendsto_tangentIntercept_atBot {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) (t : ℝ) :
    Tendsto (tangentIntercept φ t) atBot atBot := by
  have h_upper : ∀ᶠ v in atBot, tangentIntercept φ t v ≤ φ (t - 1) + deriv φ v := by
    filter_upwards [eventually_lt_atBot μ] with v hv
    rw [tangentIntercept_apply]; linarith [isAssPhi_tangent_le hφ hv.ne (t - 1)]
  exact tendsto_atBot_mono' atBot h_upper
    ((tendsto_const_nhds (x := φ (t - 1))).add_atBot (tendsto_deriv_atBot hφ))

private lemma tangentIntercept_bddBelow_unit {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ) (t : ℝ) :
    ∃ C : ℝ, ∀ v : ℝ, |v - μ| ≤ 1 → v ≠ μ → C ≤ tangentIntercept φ t v := by
  let a := deriv φ (μ - 1); let b := deriv φ (μ + 1)
  refine ⟨φ (μ - 1) - 2 * |a| - max |a| |b| * (|t - μ| + 1), fun v hv hvμ ↦ ?_⟩
  have htan := isAssPhi_tangent_le hφ (sub_one_lt μ).ne v
  have hv_le : |v - (μ - 1)| ≤ 2 := by
    rw [show v - (μ - 1) = (v - μ) + 1 by ring]
    linarith [abs_add_le (v - μ) 1, show |(1 : ℝ)| = 1 from abs_one]
  have hprod₁ : |a * (v - (μ - 1))| ≤ 2 * |a| := by
    rw [abs_mul, mul_comm 2]; exact mul_le_mul_of_nonneg_left hv_le (abs_nonneg _)
  have hda : a ≤ deriv φ v := by
    rcases eq_or_lt_of_le (abs_le.mp hv).1 with h | h
    · rw [show v = μ - 1 by linarith]
    · exact (isAssPhi_deriv_strictMonoOn hφ (sub_one_lt μ).ne hvμ (by linarith)).le
  have hdb : deriv φ v ≤ b := by
    rcases eq_or_lt_of_le (abs_le.mp hv).2 with h | h
    · rw [show v = μ + 1 by linarith]
    · exact (isAssPhi_deriv_strictMonoOn hφ hvμ (lt_add_one μ).ne' (by linarith)).le
  have hd_abs : |deriv φ v| ≤ max |a| |b| := abs_le.mpr
    ⟨le_trans (neg_le_neg (le_max_left _ _)) ((neg_abs_le a).trans hda),
     le_trans (hdb.trans (le_abs_self b)) (le_max_right _ _)⟩
  have hdist : |t - v| ≤ |t - μ| + 1 := by
    rw [show t - v = (t - μ) + (μ - v) by ring]
    linarith [abs_add_le (t - μ) (μ - v), abs_sub_comm μ v]
  have hprod₂ : |deriv φ v * (t - v)| ≤ max |a| |b| * (|t - μ| + 1) := by
    rw [abs_mul]; exact mul_le_mul hd_abs hdist (abs_nonneg _) (by positivity)
  rw [tangentIntercept_apply]
  linarith [neg_abs_le (a * (v - (μ - 1))), neg_abs_le (deriv φ v * (t - v))]

/-! ### Theorem 3.4 (`thm:max`): General max-operator solution -/

/-- **Theorem 3.4 (`thm:max`, existence & uniqueness)**: for `IsAssPhi μ φ` and `φ μ < s`, a
unique `(v₁, v₂)` with `v₁ < μ < v₂` solves the tangent-intercept and dispersion system. -/
theorem existsUnique_maxOperator_params {t μ s : ℝ} {φ : ℝ → ℝ}
    (hφ : IsAssPhi μ φ) (hs : φ μ < s) :
    ∃! p : ℝ × ℝ, p.1 < μ ∧ μ < p.2 ∧
      (p.1 - t) * deriv φ p.1 - φ p.1 = (p.2 - t) * deriv φ p.2 - φ p.2 ∧
      twoPointDispersion μ φ p.1 p.2 = s := by
  let v₂ := twoPointRight μ s φ
  let g : ℝ → ℝ := fun v₁ ↦ tangentIntercept φ t v₁ - tangentIntercept φ t (v₂ v₁)
  have hg_cont : ContinuousOn g (Set.Iio μ) :=
    (hφ.continuous.continuousOn.add
      ((continuousOn_deriv_Iio hφ).mul (continuousOn_const.sub continuousOn_id))).sub
      ((hφ.continuous.continuousOn.add ((continuousOn_deriv_Ioi hφ).mul
        (continuousOn_const.sub continuousOn_id))).comp (twoPointRight_continuousOn hφ hs)
        fun _ hv₁ ↦ twoPointRight_gt_mu hφ hs hv₁)
  obtain ⟨C, hC⟩ := tangentIntercept_bddBelow_unit hφ t
  have hg_bot : Tendsto g atBot atBot := by
    have h_ev : ∀ᶠ v₁ in atBot, g v₁ ≤ tangentIntercept φ t v₁ - C := by
      have hle := (tendsto_twoPointRight_atBot hφ hs) (gt_mem_nhds (by linarith : μ < μ + 1))
      filter_upwards [eventually_lt_atBot μ, hle] with v₁ hv₁_lt hv₂_le
      change v₂ v₁ < μ + 1 at hv₂_le
      have := hC (v₂ v₁) (abs_le.mpr ⟨by linarith [twoPointRight_gt_mu hφ hs hv₁_lt], by linarith⟩)
        (twoPointRight_gt_mu hφ hs hv₁_lt).ne'
      dsimp only [g]; linarith
    exact tendsto_atBot_mono' atBot h_ev
      ((tendsto_tangentIntercept_atBot hφ t).atBot_add tendsto_const_nhds)
  obtain ⟨a, ha_lt, ha_neg⟩ : ∃ a < min t μ, g a < 0 := by
    obtain ⟨N, hN⟩ := eventually_atBot.mp ((tendsto_atBot.mp hg_bot) (-1))
    exact ⟨min N (min t μ - 1), by linarith [min_le_right N (min t μ - 1)],
      by linarith [hN (min N (min t μ - 1)) (min_le_left _ _)]⟩
  have hex : ∃ v₁ < μ, g v₁ = 0 := by
    rcases lt_or_ge t μ with htμ | hμt
    · have hgt : 0 < g t := by
        have hlt := isAssPhi_tangent_lt hφ (twoPointRight_gt_mu hφ hs htμ).ne'
          (htμ.trans (twoPointRight_gt_mu hφ hs htμ)).ne
        simp only [g, v₂, tangentIntercept_apply, sub_self, mul_zero, add_zero] at hlt ⊢; linarith
      obtain ⟨v₁, hv₁_mem, hv₁_eq⟩ := intermediate_value_Icc
        (lt_of_lt_of_le ha_lt (min_le_left t μ)).le
        (hg_cont.mono fun _ hx ↦ hx.2.trans_lt htμ) ⟨ha_neg.le, hgt.le⟩
      exact ⟨v₁, hv₁_mem.2.trans_lt htμ, hv₁_eq⟩
    · have h_nhds : Tendsto g (𝓝[<] μ) atTop := by
        have h_ev : ∀ᶠ v₁ in 𝓝[<] μ, C - tangentIntercept φ t (v₂ v₁) ≤ g v₁ := by
          filter_upwards [Ioo_mem_nhdsLT (show μ - 1 < μ by linarith)] with v₁ hv₁
          have := hC v₁ (abs_le.mpr ⟨by linarith [hv₁.1], by linarith [hv₁.2]⟩) hv₁.2.ne
          dsimp only [g]; linarith
        exact tendsto_atTop_mono' (𝓝[<] μ) h_ev ((tendsto_const_nhds (x := C)).add_atTop
          (tendsto_neg_atBot_atTop.comp
            ((tendsto_tangentIntercept_atTop hφ t).comp (tendsto_twoPointRight_nhdsLT hφ hs))))
      have hmem : ∀ᶠ v₁ in 𝓝[<] μ, v₁ ∈ Ioo a μ ∧ 1 ≤ g v₁ := Filter.inter_mem
        (Ioo_mem_nhdsLT (lt_of_lt_of_le ha_lt (min_le_right t μ))) ((tendsto_atTop.mp h_nhds) 1)
      obtain ⟨b, hab, hb_ge⟩ := hmem.exists
      obtain ⟨v₁, hv₁_mem, hv₁_eq⟩ := intermediate_value_Icc hab.1.le
        (hg_cont.mono fun _ hx ↦ hx.2.trans_lt hab.2) ⟨ha_neg.le, by linarith⟩
      exact ⟨v₁, hv₁_mem.2.trans_lt hab.2, hv₁_eq⟩
  obtain ⟨v₁, hv₁_lt, hv₁_eq⟩ := hex
  have htan : (v₁ - t) * deriv φ v₁ - φ v₁ = (v₂ v₁ - t) * deriv φ (v₂ v₁) - φ (v₂ v₁) := by
    simpa only [← neg_tangentIntercept, neg_zero, sub_eq_zero] using
      congrArg Neg.neg (sub_eq_zero.mp hv₁_eq)
  refine ⟨(v₁, v₂ v₁), ⟨hv₁_lt, twoPointRight_gt_mu hφ hs hv₁_lt, htan,
    twoPointDispersion_twoPointRight hφ hs hv₁_lt⟩, ?_⟩
  rintro ⟨v₁', v₂'⟩ ⟨hv₁', hv₂', htan', hdisp'⟩
  dsimp only at hv₁' hv₂' htan' hdisp'
  obtain rfl := twoPointRight_eq_of_eq hφ hs hv₁' hv₂' hdisp'
  obtain ⟨hv₁t, htv₂⟩ :=
    maxOperator_params_bracket hφ hv₁_lt (twoPointRight_gt_mu hφ hs hv₁_lt) htan
  obtain ⟨hv₁'t, htv₂'⟩ := maxOperator_params_bracket hφ hv₁' (twoPointRight_gt_mu hφ hs hv₁') htan'
  have hL : tangentIntercept φ t v₁ = tangentIntercept φ t (v₂ v₁) := sub_eq_zero.mp hv₁_eq
  have hL' : tangentIntercept φ t v₁' = tangentIntercept φ t (v₂ v₁') := by
    simpa only [← neg_tangentIntercept, neg_neg] using congrArg Neg.neg htan'
  have hcontr : ∀ {u₁ u₂ : ℝ}, u₁ < u₂ → u₂ < μ → u₂ < t → t < v₂ u₁ →
      tangentIntercept φ t u₁ = tangentIntercept φ t (v₂ u₁) →
      tangentIntercept φ t u₂ = tangentIntercept φ t (v₂ u₂) → False :=
    fun {u₁ u₂} hu huμ hut1 htu2 e1 e2 ↦ by
      have h1 := tangentIntercept_lt_of_le hφ (hu.trans huμ).ne huμ.ne hu hut1.le
      have h2 := tangentIntercept_gt_of_le hφ (twoPointRight_gt_mu hφ hs (hu.trans huμ)).ne'
        (twoPointRight_gt_mu hφ hs huμ).ne' htu2.le
        (twoPointRight_strictMonoOn hφ hs (hu.trans huμ) huμ hu)
      linarith
  have hv1_eq : v₁' = v₁ := by
    rcases lt_trichotomy v₁' v₁ with hlt | rfl | hgt
    · exact False.elim (hcontr hlt hv₁_lt hv₁t htv₂' hL' hL)
    · rfl
    · exact False.elim (hcontr hgt hv₁' hv₁'t htv₂ hL hL')
  ext <;> simp [v₂, hv1_eq]

private lemma integral_sub_const_eq {μ : ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]
    (hid : Integrable id P) (hmean : (∫ x, x ∂P) = μ) (c : ℝ) :
    ∫ x, (x - c) ∂P = μ - c := by
  have hid' : Integrable (fun x : ℝ ↦ x) P := hid
  simpa only [Pi.sub_apply] using (integral_sub hid' (integrable_const c)).trans
    (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul, hmean])

private lemma integrable_max_sub {t : ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]
    (hid : Integrable id P) : Integrable (fun x : ℝ ↦ max (x - t) 0) P := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ max (x - t) 0) P :=
    ((continuous_id.sub continuous_const).max continuous_const).measurable.aestronglyMeasurable
  have hid' : Integrable (fun x : ℝ ↦ x) P := hid
  refine (hid'.sub (integrable_const t)).abs.mono' hm (ae_of_all P fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

/-- Value of `E[max(X - t, 0)]` under `twoPointLaw μ v₁ v₂` when `v₁ ≤ t ≤ v₂`, `v₁ ≤ μ ≤ v₂`. -/
theorem integral_max_sub_twoPointLaw {t μ v₁ v₂ : ℝ} (hv₁ : v₁ ≤ μ) (hv₂ : μ ≤ v₂)
    (h₁₂ : v₁ < v₂) (hv₁t : v₁ ≤ t) (htv₂ : t ≤ v₂) :
    ∫ x, max (x - t) 0 ∂twoPointLaw μ v₁ v₂ = twoPointWeight₂ μ v₁ v₂ * (v₂ - t) := by
  rw [integral_twoPointLaw_real hv₁ hv₂ h₁₂ (fun x ↦ max (x - t) 0),
    max_eq_right (sub_nonpos.mpr hv₁t), max_eq_left (sub_nonneg.mpr htv₂), mul_zero, zero_add]

/-- **Global V-minorant upper bound (`thm:max`)**: under `IsAssPhi μ φ`, any system solution
`(v₁, v₂)` gives `E_P[max(X - t, 0)] ≤ w₂(v₁, v₂) * (v₂ - t)` on `meanDispersionAmbiguity`. -/
theorem maxOperator_le_of_system {t μ s v₁ v₂ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ)
    (hv₁ : v₁ < μ) (hv₂ : μ < v₂)
    (htan : (v₁ - t) * deriv φ v₁ - φ v₁ = (v₂ - t) * deriv φ v₂ - φ v₂)
    (hdisp : twoPointDispersion μ φ v₁ v₂ = s)
    {P : Measure ℝ} (hP : P ∈ meanDispersionAmbiguity μ s φ) :
    ∫ x, max (x - t) 0 ∂P ≤ twoPointWeight₂ μ v₁ v₂ * (v₂ - t) := by
  obtain ⟨hv₁t, htv₂⟩ := maxOperator_params_bracket hφ hv₁ hv₂ htan
  have hL : tangentIntercept φ t v₁ = tangentIntercept φ t v₂ := by
    simpa only [← neg_tangentIntercept, neg_neg] using congrArg Neg.neg htan
  let a := tangentIntercept φ t v₁; let b₁ := deriv φ v₁; let b₂ := deriv φ v₂
  let M : ℝ → ℝ := fun x ↦ a + b₁ * (x - t) + (b₂ - b₁) * max (x - t) 0
  have hM_le : ∀ x : ℝ, M x ≤ φ x := fun x ↦ by
    rcases le_total x t with hxt | htx
    · exact (show M x = φ v₁ + deriv φ v₁ * (x - v₁) by
        simp only [M, a, b₁, tangentIntercept_apply, max_eq_right (sub_nonpos.mpr hxt)]; ring) ▸
        isAssPhi_tangent_le hφ hv₁.ne x
    · exact (show M x = φ v₂ + deriv φ v₂ * (x - v₂) by
        simp only [M, a, b₁, b₂, hL, tangentIntercept_apply, max_eq_left (sub_nonneg.mpr htx)]
        ring) ▸ isAssPhi_tangent_le hφ hv₂.ne' x
  have hM_v₁ : M v₁ = φ v₁ := by
    simp only [M, a, b₁, tangentIntercept_apply, max_eq_right (sub_nonpos.mpr hv₁t.le)]; ring
  have hM_v₂ : M v₂ = φ v₂ := by
    simp only [M, a, b₁, b₂, hL, tangentIntercept_apply, max_eq_left (sub_nonneg.mpr htv₂.le)]; ring
  have hM_eval : ∀ (R : Measure ℝ) [IsProbabilityMeasure R], Integrable id R → (∫ x, x ∂R) = μ →
      ∫ x, M x ∂R = a + b₁ * (μ - t) + (b₂ - b₁) * ∫ x, max (x - t) 0 ∂R := by
    intro R _ hidR hmeanR
    have hsub : Integrable (fun x : ℝ ↦ x - t) R := hidR.sub (integrable_const t)
    have h2 : ∫ x, (a + b₁ * (x - t)) ∂R = a + b₁ * (μ - t) := by
      simpa only [Pi.add_apply] using (integral_add (integrable_const a) (hsub.const_mul b₁)).trans
        (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
          integral_sub_const_eq hidR hmeanR t])
    rw [show ∫ x, M x ∂R = ∫ x, (a + b₁ * (x - t)) ∂R + ∫ x, (b₂ - b₁) * max (x - t) 0 ∂R by
      simpa only [M, Pi.add_apply] using integral_add
        ((integrable_const a).add (hsub.const_mul b₁)) ((integrable_max_sub hidR).const_mul _),
      h2, integral_const_mul]
  rcases mem_meanDispersionAmbiguity_iff.mp hP with ⟨_, hidP, hmeanP, hφ_intP, hφ_sP⟩
  have hM_intP : Integrable M P :=
    ((integrable_const a).add ((hidP.sub (integrable_const t)).const_mul b₁)).add
      ((integrable_max_sub hidP).const_mul (b₂ - b₁))
  have hle_s : a + b₁ * (μ - t) + (b₂ - b₁) * ∫ x, max (x - t) 0 ∂P ≤ s := by
    rw [← hM_eval P hidP hmeanP, ← hφ_sP]; exact integral_mono hM_intP hφ_intP hM_le
  have heq_s : a + b₁ * (μ - t) + (b₂ - b₁) * (twoPointWeight₂ μ v₁ v₂ * (v₂ - t)) = s := by
    rw [← integral_max_sub_twoPointLaw hv₁.le hv₂.le (hv₁.trans hv₂) hv₁t.le htv₂.le,
      ← hM_eval (twoPointLaw μ v₁ v₂) (integrable_twoPointLaw μ v₁ v₂ id)
        (integral_id_twoPointLaw hv₁.le hv₂.le (hv₁.trans hv₂)),
      integral_twoPointLaw_real hv₁.le hv₂.le (hv₁.trans hv₂) M, hM_v₁, hM_v₂,
      ← twoPointDispersion_apply, hdisp]
  have hb_pos := sub_pos.mpr (isAssPhi_deriv_strictMonoOn hφ hv₁.ne hv₂.ne' (hv₁.trans hv₂))
  nlinarith

/-- **Theorem 3.4 (`thm:max`, supremum)**: `sSup {E_P[max(X - t, 0)] | P ∈ P(μ, s, φ)}` equals
`twoPointWeight₂ μ v₁ v₂ * (v₂ - t)` at the system solution `(v₁, v₂)`. -/
theorem sSup_maxOperator_eq {t μ s v₁ v₂ : ℝ} {φ : ℝ → ℝ} (hφ : IsAssPhi μ φ)
    (hv₁ : v₁ < μ) (hv₂ : μ < v₂)
    (htan : (v₁ - t) * deriv φ v₁ - φ v₁ = (v₂ - t) * deriv φ v₂ - φ v₂)
    (hdisp : twoPointDispersion μ φ v₁ v₂ = s) :
    sSup {∫ x, max (x - t) 0 ∂P | P ∈ meanDispersionAmbiguity μ s φ} =
      twoPointWeight₂ μ v₁ v₂ * (v₂ - t) := by
  let S := {∫ x, max (x - t) 0 ∂P | P ∈ meanDispersionAmbiguity μ s φ}
  obtain ⟨hv₁t, htv₂⟩ := maxOperator_params_bracket hφ hv₁ hv₂ htan
  have hQ_mem := (twoPointLaw_mem_meanDispersionAmbiguity_iff (s := s) (φ := φ)
    hv₁.le hv₂.le (hv₁.trans hv₂)).mpr hdisp
  have hQ_val := integral_max_sub_twoPointLaw (t := t) hv₁.le hv₂.le (hv₁.trans hv₂)
    hv₁t.le htv₂.le
  have hle : ∀ y ∈ S, y ≤ twoPointWeight₂ μ v₁ v₂ * (v₂ - t) := fun _ ⟨_, hP, hPe⟩ ↦
    hPe ▸ maxOperator_le_of_system hφ hv₁ hv₂ htan hdisp hP
  exact le_antisymm (csSup_le ⟨_, ⟨_, hQ_mem, rfl⟩⟩ hle)
    (le_csSup ⟨_, hle⟩ ⟨twoPointLaw μ v₁ v₂, hQ_mem, hQ_val⟩)

/-! ### `p`-th power deviation and Scarf's `p = 2` formula -/

private lemma hasDerivAt_rpow_sub_of_gt {μ p x : ℝ} (hx : μ < x) :
    HasDerivAt (fun y : ℝ ↦ |y - μ| ^ p) (p * (x - μ) ^ (p - 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (y - μ) ^ p) (p * (x - μ) ^ (p - 1)) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl (sub_pos.mpr hx).ne')).comp x
        ((hasDerivAt_id x).sub_const μ)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact congrArg (· ^ p) (abs_of_pos (sub_pos.mpr hy))

private lemma hasDerivAt_rpow_sub_of_lt {μ p x : ℝ} (hx : x < μ) :
    HasDerivAt (fun y : ℝ ↦ |y - μ| ^ p) (-p * (μ - x) ^ (p - 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (μ - y) ^ p) (-p * (μ - x) ^ (p - 1)) x := by
    simpa [Function.comp_def, mul_neg_one, neg_mul] using
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl (sub_pos.mpr hx).ne')).comp x
        ((hasDerivAt_id x).const_sub μ)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds hx] with y hy
  rw [abs_of_neg (sub_neg.mpr hy), neg_sub]

private lemma isAssPhi_rpow_sub (μ : ℝ) {p : ℝ} (hp : 1 < p) :
    IsAssPhi μ (fun x : ℝ ↦ |x - μ| ^ p) := by
  rw [IsAssPhi_def]; refine ⟨?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hlt := (TauCeti.strictConvexOn_norm_rpow (E := ℝ) hp).2
      (mem_univ (x - μ)) (mem_univ (y - μ)) (fun h ↦ hxy (by linarith)) ha hb hab
    simp only [Real.norm_eq_abs, smul_eq_mul] at hlt ⊢
    rwa [show a * (x - μ) + b * (y - μ) = a * x + b * y - μ by
      rw [show a * x + b * y - μ = a * x + b * y - (a + b) * μ by rw [hab, one_mul]]; ring] at hlt
  · intro x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact (hasDerivAt_rpow_sub_of_lt hlt).differentiableAt
    · exact (hasDerivAt_rpow_sub_of_gt hgt).differentiableAt
  · have h_norm : Tendsto (fun x : ℝ ↦ |x|) (cocompact ℝ) atTop :=
      tendsto_norm_cocompact_atTop (E := ℝ)
    have h_rpow : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) ^ p * |x| ^ (p - 1)) (cocompact ℝ) atTop :=
      ((tendsto_rpow_atTop (sub_pos.mpr hp)).comp h_norm).const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' (cocompact ℝ) ?_ h_rpow
    filter_upwards [h_norm (Ici_mem_atTop (2 * |μ| + 1))] with x hx
    change 2 * |μ| + 1 ≤ |x| at hx
    have hx_pos : 0 < |x| := by linarith [abs_nonneg μ]
    have hx_half : |x| / 2 ≤ |x - μ| := by linarith [abs_sub_abs_le_abs_sub x μ]
    rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.rpow_sub hx_pos,
      Real.rpow_one, show (1 / 2 : ℝ) ^ p * (|x| ^ p / |x|) = (|x| / 2) ^ p / |x| by
        rw [show |x| / 2 = (1 / 2 : ℝ) * |x| by ring, Real.mul_rpow (by positivity) hx_pos.le]
        ring]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hx_half (by linarith))
      hx_pos.le

private lemma rpow_sub_tangent_eq_iff {t μ p v₁ v₂ : ℝ} (hv₁ : v₁ < μ) (hv₂ : μ < v₂) :
    ((v₁ - t) * deriv (fun x : ℝ ↦ |x - μ| ^ p) v₁ - |v₁ - μ| ^ p =
      (v₂ - t) * deriv (fun x : ℝ ↦ |x - μ| ^ p) v₂ - |v₂ - μ| ^ p) ↔
    p * (t - v₁) * (μ - v₁) ^ (p - 1) - (μ - v₁) ^ p =
      p * (v₂ - t) * (v₂ - μ) ^ (p - 1) - (v₂ - μ) ^ p := by
  rw [(hasDerivAt_rpow_sub_of_lt hv₁).deriv, (hasDerivAt_rpow_sub_of_gt hv₂).deriv,
    abs_of_neg (sub_neg.mpr hv₁), neg_sub, abs_of_pos (sub_pos.mpr hv₂)]
  constructor <;> intro h <;> linarith

private lemma twoPointDispersion_rpow_eq_iff {μ p s v₁ v₂ : ℝ} (hv₁ : v₁ < μ) (hv₂ : μ < v₂) :
    twoPointDispersion μ (fun x : ℝ ↦ |x - μ| ^ p) v₁ v₂ = s ^ p ↔
      (v₂ - μ) * (μ - v₁) / (v₂ - v₁) * ((μ - v₁) ^ (p - 1) + (v₂ - μ) ^ (p - 1)) = s ^ p := by
  have hpow : ∀ z : ℝ, 0 < z → z ^ p = z * z ^ (p - 1) := fun z hz ↦ by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]; rw [Real.rpow_add hz, Real.rpow_one]
  rw [show twoPointDispersion μ (fun x : ℝ ↦ |x - μ| ^ p) v₁ v₂ =
      (v₂ - μ) * (μ - v₁) / (v₂ - v₁) * ((μ - v₁) ^ (p - 1) + (v₂ - μ) ^ (p - 1)) by
    rw [twoPointDispersion_apply, twoPointWeight₁_apply, twoPointWeight₂_apply,
      abs_of_neg (sub_neg.mpr hv₁), neg_sub, abs_of_pos (sub_pos.mpr hv₂),
      hpow _ (sub_pos.mpr hv₁), hpow _ (sub_pos.mpr hv₂)]; ring]

/-- **Corollary 3.5 (`col:max`)**: for `1 < p`, `0 < s`, a unique power-system `(v₁, v₂)` exists. -/
theorem existsUnique_maxOperator_power {t μ s p : ℝ} (hp : 1 < p) (hs : 0 < s) :
    ∃! q : ℝ × ℝ, q.1 < μ ∧ μ < q.2 ∧
      p * (t - q.1) * (μ - q.1) ^ (p - 1) - (μ - q.1) ^ p =
        p * (q.2 - t) * (q.2 - μ) ^ (p - 1) - (q.2 - μ) ^ p ∧
      (q.2 - μ) * (μ - q.1) / (q.2 - q.1) *
        ((μ - q.1) ^ (p - 1) + (q.2 - μ) ^ (p - 1)) = s ^ p := by
  have hs' : |μ - μ| ^ p < s ^ p := by
    rw [sub_self, abs_zero, Real.zero_rpow (by linarith)]; exact Real.rpow_pos_of_pos hs p
  obtain ⟨q, hq, huniq⟩ := existsUnique_maxOperator_params (t := t) (isAssPhi_rpow_sub μ hp) hs'
  refine ⟨q, ⟨hq.1, hq.2.1, (rpow_sub_tangent_eq_iff hq.1 hq.2.1).mp hq.2.2.1,
    (twoPointDispersion_rpow_eq_iff hq.1 hq.2.1).mp hq.2.2.2⟩, fun q' hq' ↦
    huniq q' ⟨hq'.1, hq'.2.1, (rpow_sub_tangent_eq_iff hq'.1 hq'.2.1).mpr hq'.2.2.1,
      (twoPointDispersion_rpow_eq_iff hq'.1 hq'.2.1).mpr hq'.2.2.2⟩⟩

/-- **Corollary 3.5 (`col:max`, supremum)**: `sSup` over `powerAmbiguity μ s p` for `1 < p`. -/
theorem sSup_maxOperator_power_eq {t μ s p v₁ v₂ : ℝ} (hp : 1 < p)
    (hv₁ : v₁ < μ) (hv₂ : μ < v₂)
    (htan : p * (t - v₁) * (μ - v₁) ^ (p - 1) - (μ - v₁) ^ p =
      p * (v₂ - t) * (v₂ - μ) ^ (p - 1) - (v₂ - μ) ^ p)
    (hdisp : (v₂ - μ) * (μ - v₁) / (v₂ - v₁) *
      ((μ - v₁) ^ (p - 1) + (v₂ - μ) ^ (p - 1)) = s ^ p) :
    sSup {∫ x, max (x - t) 0 ∂P | P ∈ powerAmbiguity μ s p} =
      twoPointWeight₂ μ v₁ v₂ * (v₂ - t) := by
  rw [powerAmbiguity_def]
  exact sSup_maxOperator_eq (isAssPhi_rpow_sub μ hp) hv₁ hv₂
    ((rpow_sub_tangent_eq_iff hv₁ hv₂).mpr htan)
    ((twoPointDispersion_rpow_eq_iff hv₁ hv₂).mpr hdisp)

/-- Equivalence `varianceAmbiguity μ σ = meanDispersionAmbiguity μ (μ^2 + σ^2) (fun x ↦ x^2)`. -/
theorem varianceAmbiguity_eq_meanDispersionAmbiguity_sq (μ σ : ℝ) :
    varianceAmbiguity μ σ = meanDispersionAmbiguity μ (μ ^ 2 + σ ^ 2) (fun x ↦ x ^ 2) := by
  ext P; simp only [mem_varianceAmbiguity_iff, mem_meanDispersionAmbiguity_iff]
  have hshift : ∀ [IsProbabilityMeasure P] (hid : Integrable id P) (hmean : (∫ x, x ∂P) = μ)
      (a b : ℝ) (f g : ℝ → ℝ), (∀ x, g x = f x + (a * x + b)) → Integrable f P →
      Integrable g P ∧ (∫ x, g x ∂P) = (∫ x, f x ∂P) + (a * μ + b) := by
    intro _ hid hmean a b f g hfg hf
    have hid' : Integrable (fun x : ℝ ↦ x) P := hid
    have hlin : Integrable (fun x : ℝ ↦ a * x + b) P := (hid'.const_mul a).add (integrable_const b)
    have hint : ∫ x, (a * x + b) ∂P = a * μ + b := by
      simpa only [Pi.add_apply] using (integral_add (hid'.const_mul a)
        (integrable_const b)).trans (by
        rw [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, hmean])
    have heq : g = fun x ↦ f x + (a * x + b) := funext hfg
    exact ⟨heq ▸ hf.add hlin, by
      rw [heq]; simpa only [Pi.add_apply] using (integral_add hf hlin).trans (by rw [hint])⟩
  refine ⟨fun ⟨hprob, hid, hmean, hsq_int, hsq_eq⟩ ↦ ?_,
    fun ⟨hprob, hid, hmean, hsq_int, hsq_eq⟩ ↦ ?_⟩
  · obtain ⟨hi, he⟩ := hshift hid hmean (2 * μ) (-(μ ^ 2)) (fun x ↦ (x - μ) ^ 2)
      (fun x ↦ x ^ 2) (fun x ↦ by ring) hsq_int
    exact ⟨hprob, hid, hmean, hi, by linarith⟩
  · obtain ⟨hi, he⟩ := hshift hid hmean (-2 * μ) (μ ^ 2) (fun x ↦ x ^ 2)
      (fun x ↦ (x - μ) ^ 2) (fun x ↦ by ring) hsq_int
    exact ⟨hprob, hid, hmean, hi, by linarith⟩

private lemma scarf_params_solve {t μ σ : ℝ} (hσ : 0 < σ) :
    let R := √((t - μ) ^ 2 + σ ^ 2); let v₁ := t - R; let v₂ := t + R
    v₁ < μ ∧ μ < v₂ ∧ twoPointDispersion μ (fun x : ℝ ↦ (x - μ) ^ 2) v₁ v₂ = σ ^ 2 ∧
      ((v₁ - t) * deriv (fun x : ℝ ↦ (x - μ) ^ 2) v₁ - (v₁ - μ) ^ 2 =
        (v₂ - t) * deriv (fun x : ℝ ↦ (x - μ) ^ 2) v₂ - (v₂ - μ) ^ 2) ∧
      twoPointWeight₂ μ v₁ v₂ * (v₂ - t) = (μ - t + R) / 2 := by
  intro R v₁ v₂
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = (t - μ) ^ 2 + σ ^ 2 := Real.sq_sqrt (by positivity)
  have habs_lt : |t - μ| < R := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hσ])
  have h12 : v₂ - v₁ = 2 * R := by dsimp [v₁, v₂]; ring
  have hderiv : ∀ x : ℝ, deriv (fun y : ℝ ↦ (y - μ) ^ 2) x = 2 * (x - μ) := fun x ↦ by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - μ) 1 x := (hasDerivAt_id x).sub_const μ
    have hmul : HasDerivAt (fun y : ℝ ↦ (y - μ) * (y - μ)) (1 * (x - μ) + (x - μ) * 1) x :=
      hsub.mul hsub
    rw [show (fun y : ℝ ↦ (y - μ) ^ 2) = fun y ↦ (y - μ) * (y - μ) by ext y; ring, hmul.deriv]; ring
  refine ⟨by linarith [(abs_lt.mp habs_lt).2], by linarith [(abs_lt.mp habs_lt).1], ?_, ?_, ?_⟩
  · rw [twoPointDispersion_apply, twoPointWeight₁_apply, twoPointWeight₂_apply, h12]
    dsimp [v₁, v₂]; field_simp [hR_pos.ne']; nlinarith [hR_sq]
  · rw [hderiv v₁, hderiv v₂]; dsimp [v₁, v₂]; ring
  · rw [twoPointWeight₂_apply, h12]; dsimp [v₁, v₂]; field_simp [hR_pos.ne']; ring

private lemma isAssPhi_sq_sub (μ : ℝ) : IsAssPhi μ (fun x : ℝ ↦ (x - μ) ^ 2) := by
  have heq : (fun x : ℝ ↦ (x - μ) ^ 2) = fun x : ℝ ↦ |x - μ| ^ (2 : ℝ) := by
    ext x; rw [← sq_abs (x - μ), ← Real.rpow_natCast]; norm_num
  exact heq ▸ isAssPhi_rpow_sub μ one_lt_two

/-- **Scarf's bound (`p = 2`)**: if `0 < σ`, `E_P[max(X - t, 0)] ≤ (μ - t + √((t-μ)^2 + σ^2))/2`. -/
theorem scarf_maxOperator_le {t μ σ : ℝ} (hσ : 0 < σ)
    {P : Measure ℝ} (hP : P ∈ varianceAmbiguity μ σ) :
    ∫ x, max (x - t) 0 ∂P ≤ (μ - t + √((t - μ) ^ 2 + σ ^ 2)) / 2 := by
  obtain ⟨hv₁, hv₂, hdisp, htan, hval⟩ := scarf_params_solve (t := t) (μ := μ) hσ
  rw [varianceAmbiguity_def] at hP
  exact (maxOperator_le_of_system (isAssPhi_sq_sub μ) hv₁ hv₂ htan hdisp hP).trans_eq hval

/-- **Scarf's supremum (`p = 2`)**: `sSup` over `varianceAmbiguity μ σ` for `0 < σ`. -/
theorem sSup_maxOperator_variance_eq {t μ σ : ℝ} (hσ : 0 < σ) :
    sSup {∫ x, max (x - t) 0 ∂P | P ∈ varianceAmbiguity μ σ} =
      (μ - t + √((t - μ) ^ 2 + σ ^ 2)) / 2 := by
  obtain ⟨hv₁, hv₂, hdisp, htan, hval⟩ := scarf_params_solve (t := t) (μ := μ) hσ
  rw [varianceAmbiguity_def, sSup_maxOperator_eq (isAssPhi_sq_sub μ) hv₁ hv₂ htan hdisp, hval]

/-! ### Mean-absolute-deviation (`p = 1`) max-operator -/

/-- Closed-form MAD max-operator value (`eq:tomaximize`): `(d/2) * (1 + (μ - t) / (v₂ - μ))`. -/
theorem maxOperator_mad_eq_formula {t μ d v₁ : ℝ} (hd : 0 < d) (hv₁ : v₁ < μ - d / 2) :
    twoPointWeight₂ μ v₁ (madTwoPointRight μ d v₁) * (madTwoPointRight μ d v₁ - t) =
      (d / 2) * (1 + (μ - t) / (madTwoPointRight μ d v₁ - μ)) := by
  set v₂ := madTwoPointRight μ d v₁
  have hv₂_gt : μ < v₂ := madTwoPointRight_gt_mu hd hv₁
  have hdisp := twoPointDispersion_mad_madTwoPointRight hd hv₁
  have hw_eq : twoPointWeight₁ μ v₁ v₂ * (μ - v₁) = twoPointWeight₂ μ v₁ v₂ * (v₂ - μ) := by
    rw [twoPointWeight₁_apply, twoPointWeight₂_apply]; ring
  rw [twoPointDispersion_apply, abs_of_neg (sub_neg.mpr (by linarith)), neg_sub,
    abs_of_pos (sub_pos.mpr hv₂_gt), hw_eq] at hdisp
  have hv₂μ_ne : v₂ - μ ≠ 0 := (sub_pos.mpr hv₂_gt).ne'
  rw [(eq_div_iff (mul_ne_zero two_ne_zero hv₂μ_ne)).mpr
    (by linarith : twoPointWeight₂ μ v₁ v₂ * (2 * (v₂ - μ)) = d)]
  field_simp [hv₂μ_ne]; ring

private lemma mad_dirac_mem {μ : ℝ} : Measure.dirac μ ∈ madAmbiguity μ 0 := by
  rw [mem_madAmbiguity_iff]
  refine ⟨Measure.dirac.isProbabilityMeasure, integrable_dirac (by simp),
    integral_dirac (fun x : ℝ ↦ x) μ, integrable_dirac (by simp), ?_⟩
  rw [integral_dirac (fun x : ℝ ↦ |x - μ|) μ, sub_self, abs_zero]

private lemma integrable_half_sub_add_abs {μ d : ℝ} {P : Measure ℝ}
    (hP : P ∈ madAmbiguity μ d) : Integrable (fun x : ℝ ↦ ((x - μ) + |x - μ|) / 2) P := by
  rcases mem_madAmbiguity_iff.mp hP with ⟨_, hid, _, habs_int, _⟩
  exact ((hid.sub (integrable_const μ)).add habs_int).div_const 2

private lemma integral_half_sub_add_abs {μ d : ℝ} {P : Measure ℝ} (hP : P ∈ madAmbiguity μ d) :
    ∫ x, ((x - μ) + |x - μ|) / 2 ∂P = d / 2 := by
  rcases mem_madAmbiguity_iff.mp hP with ⟨_, hid, hmean, habs_int, habs_eq⟩
  have hsub : Integrable (fun x : ℝ ↦ x - μ) P := hid.sub (integrable_const μ)
  have hlin : ∫ x, (x - μ) ∂P = 0 := by rw [integral_sub_const_eq hid hmean μ, sub_self]
  have hadd : ∫ x, (x - μ + |x - μ|) ∂P = d := by
    simpa only [Pi.add_apply] using
      (integral_add hsub habs_int).trans (by rw [hlin, habs_eq, zero_add])
  rw [integral_div, hadd]

private lemma sSup_mad_zero_eq {t μ : ℝ}
    (hle : ∀ P ∈ madAmbiguity μ 0, ∫ x, max (x - t) 0 ∂P ≤ max (μ - t) 0) :
    sSup {∫ x, max (x - t) 0 ∂P | P ∈ madAmbiguity μ 0} = max (μ - t) 0 := by
  have hmem : ∀ y ∈ {∫ x, max (x - t) 0 ∂P | P ∈ madAmbiguity μ 0}, y ≤ max (μ - t) 0 :=
    fun _ ⟨_, hP, hPe⟩ ↦ hPe ▸ hle _ hP
  exact le_antisymm (csSup_le ⟨_, ⟨Measure.dirac μ, mad_dirac_mem, rfl⟩⟩ hmem)
    (le_csSup ⟨_, hmem⟩ ⟨_, mad_dirac_mem, integral_dirac (fun x : ℝ ↦ max (x - t) 0) μ⟩)

private lemma sSup_mad_eq_of_tendsto {t μ d L : ℝ} {l : Filter ℝ} [l.NeBot] (hd : 0 < d)
    (hle : ∀ P ∈ madAmbiguity μ d, ∫ x, max (x - t) 0 ∂P ≤ L)
    (hl : ∀ᶠ v₁ in l, v₁ < μ - d / 2)
    (htend : Tendsto (fun v₁ : ℝ ↦ ∫ x, max (x - t) 0 ∂twoPointLaw μ v₁ (madTwoPointRight μ d v₁))
      l (𝓝 L)) :
    sSup {∫ x, max (x - t) 0 ∂P | P ∈ madAmbiguity μ d} = L := by
  have hmem : ∀ y ∈ {∫ x, max (x - t) 0 ∂P | P ∈ madAmbiguity μ d}, y ≤ L :=
    fun _ ⟨_, hP, hPe⟩ ↦ hPe ▸ hle _ hP
  refine le_antisymm (csSup_le ⟨_, ⟨_, twoPointLaw_madTwoPointRight_mem hd
    (by linarith : μ - d < μ - d / 2), rfl⟩⟩ hmem) (le_of_tendsto htend ?_)
  filter_upwards [hl] with v₁ hv₁
  exact le_csSup ⟨L, hmem⟩ ⟨_, twoPointLaw_madTwoPointRight_mem hd hv₁, rfl⟩

/-- **Mean-MAD max-operator upper bound (`t < μ`)**: `E_P[max(X - t, 0)] ≤ μ - t + d / 2`. -/
theorem integral_max_sub_le_mad_of_lt {t μ d : ℝ} (htμ : t < μ) {P : Measure ℝ}
    (hP : P ∈ madAmbiguity μ d) : ∫ x, max (x - t) 0 ∂P ≤ μ - t + d / 2 := by
  rcases mem_madAmbiguity_iff.mp hP with ⟨_, hid, _⟩
  have hpt : ∀ x : ℝ, max (x - t) 0 ≤ (μ - t) + ((x - μ) + |x - μ|) / 2 := fun x ↦ by
    rcases le_total x μ with hx | hx
    · rw [abs_of_nonpos (sub_nonpos.mpr hx), neg_sub]
      linarith [max_le (by linarith : x - t ≤ μ - t) (by linarith : (0 : ℝ) ≤ μ - t)]
    · rw [abs_of_nonneg (sub_nonneg.mpr hx), max_eq_left (by linarith)]; linarith
  have hpart := integrable_half_sub_add_abs hP
  refine (integral_mono (integrable_max_sub hid) ((integrable_const (μ - t)).add hpart)
    hpt).trans_eq ?_
  simpa only [Pi.add_apply] using (integral_add (integrable_const (μ - t)) hpart).trans (by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_half_sub_add_abs hP])

/-- **Theorem 3.6 (`thm:maxoperatormad`, limit `t < μ`)**: limit `μ - t + d / 2` as `v₁ → -∞`. -/
theorem tendsto_integral_max_sub_mad_atBot {t μ d : ℝ} (htμ : t < μ) (hd : 0 < d) :
    Tendsto (fun v₁ : ℝ ↦ ∫ x, max (x - t) 0 ∂twoPointLaw μ v₁ (madTwoPointRight μ d v₁))
      atBot (𝓝 (μ - t + d / 2)) := by
  have hformula_lim : Tendsto (fun v₁ : ℝ ↦
      (d / 2) * (1 + (μ - t) / (madTwoPointRight μ d v₁ - μ))) atBot (𝓝 (μ - t + d / 2)) := by
    have hv₂_lim : Tendsto (fun v₁ : ℝ ↦ madTwoPointRight μ d v₁ - μ) atBot (𝓝 (d / 2)) := by
      simpa only [add_sub_cancel_left] using
        (tendsto_madTwoPointRight_atBot (μ := μ) (d := d)).sub (tendsto_const_nhds (x := μ))
    have hmul := (tendsto_const_nhds (x := (1 : ℝ)).add
      ((tendsto_const_nhds (x := μ - t)).div hv₂_lim (by positivity))).const_mul (d / 2)
    rwa [show (d / 2) * (1 + (μ - t) / (d / 2)) = μ - t + d / 2 by field_simp [hd.ne']; ring]
      at hmul
  refine hformula_lim.congr' ?_
  filter_upwards [eventually_lt_atBot (min t (μ - d / 2))] with v₁ hv₁
  have hv₁t := hv₁.trans_le (min_le_left _ _); have hv₁m := hv₁.trans_le (min_le_right _ _)
  have hv₂_gt := madTwoPointRight_gt hd hv₁m
  rw [integral_max_sub_twoPointLaw (by linarith) (by linarith) (by linarith) hv₁t.le (by linarith),
    maxOperator_mad_eq_formula hd hv₁m]

/-- **Theorem 3.6 (`thm:maxoperatormad`, `t < μ`)**: `sSup` over `madAmbiguity μ d` (`0 ≤ d`). -/
theorem sSup_maxOperator_mad_of_lt {t μ d : ℝ} (htμ : t < μ) (hd : 0 ≤ d) :
    sSup {∫ x, max (x - t) 0 ∂P | P ∈ madAmbiguity μ d} = μ - t + d / 2 := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simpa only [max_eq_left (sub_pos.mpr htμ).le, zero_div, add_zero] using
      sSup_mad_zero_eq (t := t) (μ := μ) fun P hP ↦ by
        simpa only [zero_div, add_zero, max_eq_left (sub_pos.mpr htμ).le] using
          integral_max_sub_le_mad_of_lt htμ hP
  · exact sSup_mad_eq_of_tendsto hd_pos (fun _ hP ↦ integral_max_sub_le_mad_of_lt htμ hP)
      (eventually_lt_atBot (μ - d / 2)) (tendsto_integral_max_sub_mad_atBot htμ hd_pos)

/-- **Mean-MAD max-operator upper bound (`μ < t`)**: `E_P[max(X - t, 0)] ≤ d / 2`. -/
theorem integral_max_sub_le_mad_of_gt {t μ d : ℝ} (hμt : μ < t) {P : Measure ℝ}
    (hP : P ∈ madAmbiguity μ d) : ∫ x, max (x - t) 0 ∂P ≤ d / 2 := by
  rcases mem_madAmbiguity_iff.mp hP with ⟨_, hid, _⟩
  have hpt : ∀ x : ℝ, max (x - t) 0 ≤ ((x - μ) + |x - μ|) / 2 := fun x ↦ by
    rcases le_total x μ with hx | hx
    · rw [abs_of_nonpos (sub_nonpos.mpr hx), neg_sub, max_eq_right (by linarith)]; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hx)]; exact max_le (by linarith) (by linarith)
  exact (integral_mono (integrable_max_sub hid) (integrable_half_sub_add_abs hP) hpt).trans_eq
    (integral_half_sub_add_abs hP)

/-- **Theorem 3.6 (`thm:maxoperatormad`, limit `μ < t`)**: limit `d / 2` as `v₁ → (μ - d / 2)⁻`. -/
theorem tendsto_integral_max_sub_mad_nhdsLT {t μ d : ℝ} (hμt : μ < t) (hd : 0 < d) :
    Tendsto (fun v₁ : ℝ ↦ ∫ x, max (x - t) 0 ∂twoPointLaw μ v₁ (madTwoPointRight μ d v₁))
      (𝓝[<] (μ - d / 2)) (𝓝 (d / 2)) := by
  have hv₂_lim : Tendsto (fun v₁ : ℝ ↦ madTwoPointRight μ d v₁ - μ) (𝓝[<] (μ - d / 2)) atTop :=
    (tendsto_madTwoPointRight_nhdsLT hd).atTop_add tendsto_const_nhds
  have hformula_lim : Tendsto (fun v₁ : ℝ ↦
      (d / 2) * (1 + (μ - t) / (madTwoPointRight μ d v₁ - μ))) (𝓝[<] (μ - d / 2)) (𝓝 (d / 2)) := by
    simpa only [add_zero, mul_one] using (tendsto_const_nhds (x := (1 : ℝ)).add
      ((tendsto_const_nhds (x := μ - t)).div_atTop hv₂_lim)).const_mul (d / 2)
  refine hformula_lim.congr' ?_
  filter_upwards [(tendsto_madTwoPointRight_nhdsLT hd) (Ici_mem_atTop t), self_mem_nhdsWithin]
    with v₁ htv₂ (hv₁' : v₁ < μ - d / 2)
  have hv₂μ : μ ≤ madTwoPointRight μ d v₁ := (madTwoPointRight_gt_mu hd hv₁').le
  rw [integral_max_sub_twoPointLaw (by linarith) hv₂μ (by linarith) (by linarith) htv₂,
    maxOperator_mad_eq_formula hd hv₁']

/-- **Theorem 3.6 (`thm:maxoperatormad`, `μ < t`)**: `sSup` over `madAmbiguity μ d` (`0 ≤ d`). -/
theorem sSup_maxOperator_mad_of_gt {t μ d : ℝ} (hμt : μ < t) (hd : 0 ≤ d) :
    sSup {∫ x, max (x - t) 0 ∂P | P ∈ madAmbiguity μ d} = d / 2 := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simpa only [max_eq_right (sub_nonpos.mpr hμt.le), zero_div] using
      sSup_mad_zero_eq (t := t) (μ := μ) fun P hP ↦ by
        simpa only [zero_div, max_eq_right (sub_nonpos.mpr hμt.le)] using
          integral_max_sub_le_mad_of_gt hμt hP
  · exact sSup_mad_eq_of_tendsto (l := 𝓝[<] (μ - d / 2)) hd_pos
      (fun _ hP ↦ integral_max_sub_le_mad_of_gt hμt hP)
      (self_mem_nhdsWithin : ∀ᶠ v₁ in 𝓝[<] (μ - d / 2), v₁ < μ - d / 2)
      (tendsto_integral_max_sub_mad_nhdsLT hμt hd_pos)

/-- **Mean-MAD max-operator constancy (`μ = t`)**: every `P ∈ madAmbiguity μ d` achieves `d / 2`. -/
theorem integral_max_sub_mad_of_eq {t μ d : ℝ} (hμt : μ = t) {P : Measure ℝ}
    (hP : P ∈ madAmbiguity μ d) : ∫ x, max (x - t) 0 ∂P = d / 2 := by
  subst hμt
  exact (show (fun x : ℝ ↦ max (x - μ) 0) = fun x : ℝ ↦ ((x - μ) + |x - μ|) / 2 by
    ext x; rcases le_total x μ with hx | hx
    · rw [max_eq_right (sub_nonpos.mpr hx), abs_of_nonpos (sub_nonpos.mpr hx)]; ring
    · rw [max_eq_left (sub_nonneg.mpr hx), abs_of_nonneg (sub_nonneg.mpr hx)]; ring) ▸
    integral_half_sub_add_abs hP

/-- **Theorem 3.6 (`thm:maxoperatormad`, `μ = t`)**: `sSup` over `madAmbiguity μ d` (`0 ≤ d`). -/
theorem sSup_maxOperator_mad_of_eq {t μ d : ℝ} (hμt : μ = t) (hd : 0 ≤ d) :
    sSup {∫ x, max (x - t) 0 ∂P | P ∈ madAmbiguity μ d} = d / 2 := by
  obtain ⟨P₀, hP₀⟩ : ∃ P, P ∈ madAmbiguity μ d := by
    rcases eq_or_lt_of_le hd with rfl | hd_pos
    · exact ⟨Measure.dirac μ, mad_dirac_mem⟩
    · exact ⟨_, twoPointLaw_madTwoPointRight_mem hd_pos (by linarith : μ - d < μ - d / 2)⟩
  have hS_eq : ∀ y ∈ {∫ x, max (x - t) 0 ∂P | P ∈ madAmbiguity μ d}, y = d / 2 :=
    fun _ ⟨_, hP, hPe⟩ ↦ hPe ▸ integral_max_sub_mad_of_eq hμt hP
  exact le_antisymm (csSup_le ⟨_, ⟨P₀, hP₀, rfl⟩⟩ fun y hy ↦ (hS_eq y hy).le)
    (le_csSup ⟨_, fun y hy ↦ (hS_eq y hy).le⟩ ⟨P₀, hP₀, integral_max_sub_mad_of_eq hμt hP₀⟩)

end Papers.arxiv_2409_17962
