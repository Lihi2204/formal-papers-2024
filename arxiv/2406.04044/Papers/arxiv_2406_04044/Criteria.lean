module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Obradović, N. Tuneski, "Some
   differential inequalities and criteria for univalency in the unit disk", arXiv:2406.04044,
   https://arxiv.org/abs/2406.04044. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04044.Inequalities

import PaperLib.Analysis.Complex.PositiveRealPart
import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
import PaperLib.Analysis.UnivalentFunctions.Starlike
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Univalency and Starlikeness Criteria from Differential Inequalities

Formalizes the univalence, starlikeness, convexity, bounded-turning, and `Re(f(z)/z) > 0`
criteria of M. Obradović and N. Tuneski, *Some differential inequalities and criteria for
univalency in the unit disk* (`arXiv:2406.04044`, Section 2):

- **Corollary 1**:
  - `isStarlikeOfOrder_zero_of_cor1_i` and `isStarlikeUnivalent_of_cor1_i`:
    `‖(z * f'(z) / f(z)) * (2 + z * f''(z) / f'(z)) - 2‖ < 5 / 2` implies
    `f ∈ Complex.IsStarlikeOfOrder 0` and `f ∈ Complex.IsStarlikeUnivalent` ($\mathcal{S}^*$).
  - `isConvexAnalytic_of_cor1_ii`:
    `‖z^2 * f'''(z) / f'(z) + 4 * z * f''(z) / f'(z)‖ < 5 / 2` implies
    `f ∈ Complex.IsConvexAnalytic` ($\mathcal{K}$).
  - `isNoshiroWarschawski_of_cor1_iii`:
    `‖z * f''(z) + f'(z) + f'(z)^2 - 2‖ < 5 / 2` implies `0 < (deriv f z).re`
    (`f ∈ Complex.IsNoshiroWarschawski`).
  - `re_dslope_pos_of_cor1_iv`:
    `‖f'(z) + (f(z) / z)^2 - 2‖ < 5 / 2` implies `0 < (f(z) / z).re`
    (`0 < (dslope f 0 z).re` for all `z ∈ Metric.ball 0 1`).
- **Corollary 2**:
  - `isStarlikeOfOrder_zero_of_cor2_i` and `isStarlikeUnivalent_of_cor2_i`:
    `‖(z * f'(z) / f(z)) * (2 - 2 * (z * f'(z) / f(z)) + z * f''(z) / f'(z))‖ < 1 / 2`
    implies `f ∈ Complex.IsStarlikeOfOrder 0` and
    `f ∈ Complex.IsStarlikeUnivalent` ($\mathcal{S}^*$).
  - `isConvexAnalytic_of_cor2_ii`:
    `‖z^2 * f'''(z) / f'(z) - 2 * (z * f''(z) / f'(z))^2‖ < 1 / 2` implies
    `f ∈ Complex.IsConvexAnalytic` ($\mathcal{K}$).
  - `isNoshiroWarschawski_of_cor2_iii`:
    `‖z * f''(z) + f'(z) - f'(z)^2‖ < 1 / 2` implies `0 < (deriv f z).re`.
  - `re_dslope_pos_of_cor2_iv`:
    `‖f'(z) - (f(z) / z)^2‖ < 1 / 2` implies `0 < (f(z) / z).re`.
- **Identity (line 232) and Theorem 3 (lines 237–241)**:
  - `mul_deriv_div_add_sub_sq_eq_neg_mul_second_deriv_div`: algebraic identity
    `z * p'(z) + p(z) - p(z)^2 = - z * f(z) * (z / f(z))''` for `p(z) = z * f'(z) / f(z)`.
  - `isStarlikeOfOrder_zero_of_norm_mul_second_deriv_div_le_half` and
    `isStarlikeUnivalent_of_norm_mul_second_deriv_div_le_half`:
    `‖f z * (z / f z)''‖ ≤ 1 / 2` away from zeros implies `f ∈ Complex.IsStarlikeOfOrder 0`
    and `f ∈ Complex.IsStarlikeUnivalent` ($\mathcal{S}^*$).

## Main declarations

- `Papers.arxiv_2406_04044.isStarlikeOfOrder_zero_of_cor1_i`
- `Papers.arxiv_2406_04044.isStarlikeUnivalent_of_cor1_i`
- `Papers.arxiv_2406_04044.isConvexAnalytic_of_cor1_ii`
- `Papers.arxiv_2406_04044.isNoshiroWarschawski_of_cor1_iii`
- `Papers.arxiv_2406_04044.re_dslope_pos_of_cor1_iv`
- `Papers.arxiv_2406_04044.isStarlikeOfOrder_zero_of_cor2_i`
- `Papers.arxiv_2406_04044.isStarlikeUnivalent_of_cor2_i`
- `Papers.arxiv_2406_04044.isConvexAnalytic_of_cor2_ii`
- `Papers.arxiv_2406_04044.isNoshiroWarschawski_of_cor2_iii`
- `Papers.arxiv_2406_04044.re_dslope_pos_of_cor2_iv`
- `Papers.arxiv_2406_04044.mul_deriv_div_add_sub_sq_eq_neg_mul_second_deriv_div`
- `Papers.arxiv_2406_04044.isStarlikeOfOrder_zero_of_norm_mul_second_deriv_div_le_half`
- `Papers.arxiv_2406_04044.isStarlikeUnivalent_of_norm_mul_second_deriv_div_le_half`

## Source correspondence

In `main.tex` (`arXiv:2406.04044`, Section 2):

- Corollary 1: `isStarlikeOfOrder_zero_of_cor1_i`,
  `isStarlikeUnivalent_of_cor1_i`, `isConvexAnalytic_of_cor1_ii`,
  `isNoshiroWarschawski_of_cor1_iii`, `re_dslope_pos_of_cor1_iv`.
- Corollary 2: `isStarlikeOfOrder_zero_of_cor2_i`,
  `isStarlikeUnivalent_of_cor2_i`, `isConvexAnalytic_of_cor2_ii`,
  `isNoshiroWarschawski_of_cor2_iii`, `re_dslope_pos_of_cor2_iv`.
- Equation at line 232: `mul_deriv_div_add_sub_sq_eq_neg_mul_second_deriv_div`.
- Theorem 3 (lines 237–241):
  `isStarlikeOfOrder_zero_of_norm_mul_second_deriv_div_le_half`,
  `isStarlikeUnivalent_of_norm_mul_second_deriv_div_le_half`.

## Formalization notes

Nonvanishing of `f(z) / z` and `f'(z)` throughout `Metric.ball (0 : ℂ) 1` in Corollary 1,
Corollary 2, and Theorem 3 follows automatically from the boundedness of the differential
expressions away from zeros together with Theorems 1–2 and pole exclusion, while the `z ≠ 0`,
`f z ≠ 0`, and `deriv f z ≠ 0` guards avoid Lean's totalized `x / 0 = 0` convention at removable
singularities and zeros.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2406_04044

/-! ### Algebraic derivative identities on subdiscs -/

private lemma mapsTo_ball_mul_left {r : ℝ} (hr0 : 0 < r) :
    Set.MapsTo (fun u : ℂ ↦ (r : ℂ) * u) (Metric.ball 0 1) (Metric.ball 0 r) :=
  fun _ hu ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    simpa using mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.mp hu)

private lemma scaled_logDerivNormalized_eq {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hne : ∀ w ∈ Metric.ball (0 : ℂ) r, dslope f 0 w ≠ 0) :
    let p : ℂ → ℂ := fun u ↦ Complex.logDerivNormalized f ((r : ℂ) * u)
    DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
      ∀ u ∈ Metric.ball (0 : ℂ) 1, u ≠ 0 → deriv f ((r : ℂ) * u) ≠ 0 →
        let w : ℂ := (r : ℂ) * u
        f w ≠ 0 ∧
        u * deriv p u + p u + p u ^ 2 - 2 =
          (w * deriv f w / f w) * (2 + w * deriv (deriv f) w / deriv f w) - 2 ∧
        u * deriv p u + p u - p u ^ 2 =
          (w * deriv f w / f w) *
            (2 - 2 * (w * deriv f w / f w) + w * deriv (deriv f) w / deriv f w) := by
  intro p
  have hsub : Set.MapsTo (fun u : ℂ ↦ (r : ℂ) * u) (Metric.ball 0 1) (Metric.ball 0 r) :=
    mapsTo_ball_mul_left hr0
  have hsub1 : Metric.ball (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr1
  have hlog_diff : DifferentiableOn ℂ (Complex.logDerivNormalized f) (Metric.ball 0 r) :=
    Complex.differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self hr0)
      (hf.differentiableOn.mono hsub1) hne
  have hmul_diff : DifferentiableOn ℂ (fun u : ℂ ↦ (r : ℂ) * u) (Metric.ball 0 1) :=
    (differentiableOn_const (r : ℂ)).mul differentiableOn_id
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) := hlog_diff.comp hmul_diff hsub
  have hp0 : p 0 = 1 := by simp [p]
  refine ⟨hp_diff, hp0, fun u hu hu0 hdu ↦ ?_⟩
  dsimp only
  set w : ℂ := (r : ℂ) * u
  have hw_r : w ∈ Metric.ball (0 : ℂ) r := hsub hu
  have hw_1 : w ∈ Metric.ball (0 : ℂ) 1 := hsub1 hw_r
  have hw0 : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hu0
  have hfw : f w ≠ 0 := fun hf0 ↦ by
    have hds := hne w hw_r
    rw [hf.dslope_eq_div hw0, hf0, zero_div] at hds
    exact hds rfl
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have hf_at : HasDerivAt f (deriv f w) w :=
    (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw_1)).hasDerivAt
  have hdf_at : HasDerivAt (deriv f) (deriv (deriv f) w) w :=
    (hf1.differentiableAt (isOpen_ball.mem_nhds hw_1)).hasDerivAt
  have hfw_ev : ∀ᶠ ζ in 𝓝 w, f ζ ≠ 0 := hf_at.continuousAt.eventually_ne hfw
  have hζ_ev : ∀ᶠ ζ in 𝓝 w, ζ ∈ Metric.ball (0 : ℂ) 1 := isOpen_ball.mem_nhds hw_1
  have hζ0_ev : ∀ᶠ ζ in 𝓝 w, ζ ≠ 0 := isOpen_ne.mem_nhds hw0
  have hlog_ev : Complex.logDerivNormalized f =ᶠ[𝓝 w] fun ζ ↦ ζ * deriv f ζ / f ζ := by
    filter_upwards [hζ_ev, hζ0_ev, hfw_ev] with ζ hζ hζ0 hfζ
    exact Complex.logDerivNormalized_eq_mul_deriv_div
      (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hζ)) hf.map_zero hζ0 hfζ
  have hnum : HasDerivAt (fun ζ ↦ ζ * deriv f ζ) (1 * deriv f w + w * deriv (deriv f) w) w :=
    (hasDerivAt_id' w).fun_mul hdf_at
  have hquot : HasDerivAt (fun ζ ↦ ζ * deriv f ζ / f ζ)
      (((deriv f w + w * deriv (deriv f) w) * f w - w * deriv f w * deriv f w) / f w ^ 2) w := by
    simpa [one_mul] using hnum.fun_div hf_at hfw
  have hdlog : HasDerivAt (Complex.logDerivNormalized f)
      (((deriv f w + w * deriv (deriv f) w) * f w - w * deriv f w * deriv f w) / f w ^ 2) w :=
    hquot.congr_of_eventuallyEq hlog_ev
  have hlin : HasDerivAt (fun x : ℂ ↦ (r : ℂ) * x) (r : ℂ) u := by
    simpa using (hasDerivAt_id' u).const_mul (r : ℂ)
  have hpu_at : HasDerivAt p
      ((((deriv f w + w * deriv (deriv f) w) * f w - w * deriv f w * deriv f w) / f w ^ 2) *
        (r : ℂ)) u :=
    hdlog.comp u hlin
  have hpw : p u = w * deriv f w / f w :=
    Complex.logDerivNormalized_eq_mul_deriv_div hf_at.differentiableAt hf.map_zero hw0 hfw
  refine ⟨hfw, ?_, ?_⟩
  · rw [hpw, hpu_at.deriv]
    set a := f w
    set b := deriv f w
    set c := deriv (deriv f) w
    have ha : a ≠ 0 := hfw
    have hb : b ≠ 0 := hdu
    dsimp only [w]
    field_simp [ha, hb]
    ring
  · rw [hpw, hpu_at.deriv]
    set a := f w
    set b := deriv f w
    set c := deriv (deriv f) w
    have ha : a ≠ 0 := hfw
    have hb : b ≠ 0 := hdu
    dsimp only [w]
    field_simp [ha, hb]
    ring

private lemma scaled_convex_expr_eq {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hdne : ∀ w ∈ Metric.ball (0 : ℂ) r, deriv f w ≠ 0) :
    let q : ℂ → ℂ := fun u ↦ 1 + ((r : ℂ) * u) * deriv (deriv f) ((r : ℂ) * u) /
      deriv f ((r : ℂ) * u)
    DifferentiableOn ℂ q (Metric.ball 0 1) ∧ q 0 = 1 ∧
      ∀ u ∈ Metric.ball (0 : ℂ) 1,
        let w : ℂ := (r : ℂ) * u
        u * deriv q u + q u + q u ^ 2 - 2 =
          w ^ 2 * iteratedDeriv 3 f w / deriv f w + 4 * w * deriv (deriv f) w / deriv f w ∧
        u * deriv q u + q u - q u ^ 2 =
          w ^ 2 * iteratedDeriv 3 f w / deriv f w -
            2 * (w * deriv (deriv f) w / deriv f w) ^ 2 := by
  intro q
  have hsub : Set.MapsTo (fun u : ℂ ↦ (r : ℂ) * u) (Metric.ball 0 1) (Metric.ball 0 r) :=
    mapsTo_ball_mul_left hr0
  have hsub1 : Metric.ball (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr1
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have hf2 : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) := hf1.deriv isOpen_ball
  let q₀ : ℂ → ℂ := fun w ↦ 1 + w * deriv (deriv f) w / deriv f w
  have hq₀_diff : DifferentiableOn ℂ q₀ (Metric.ball 0 r) :=
    (differentiableOn_const 1).add
      ((differentiableOn_id.mul (hf2.mono hsub1)).div (hf1.mono hsub1) hdne)
  have hmul_diff : DifferentiableOn ℂ (fun u : ℂ ↦ (r : ℂ) * u) (Metric.ball 0 1) :=
    (differentiableOn_const (r : ℂ)).mul differentiableOn_id
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) := hq₀_diff.comp hmul_diff hsub
  have hq0 : q 0 = 1 := by simp [q]
  refine ⟨hq_diff, hq0, fun u hu ↦ ?_⟩
  dsimp only
  set w : ℂ := (r : ℂ) * u
  have hw_r : w ∈ Metric.ball (0 : ℂ) r := hsub hu
  have hw_1 : w ∈ Metric.ball (0 : ℂ) 1 := hsub1 hw_r
  have hdw : deriv f w ≠ 0 := hdne w hw_r
  have hf1_at : HasDerivAt (deriv f) (deriv (deriv f) w) w :=
    (hf1.differentiableAt (isOpen_ball.mem_nhds hw_1)).hasDerivAt
  have hf2_at : HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) w) w :=
    (hf2.differentiableAt (isOpen_ball.mem_nhds hw_1)).hasDerivAt
  have hnum : HasDerivAt (fun ζ ↦ ζ * deriv (deriv f) ζ)
      (1 * deriv (deriv f) w + w * deriv (deriv (deriv f)) w) w :=
    (hasDerivAt_id' w).fun_mul hf2_at
  have hq₀_at : HasDerivAt q₀
      (((deriv (deriv f) w + w * deriv (deriv (deriv f)) w) * deriv f w -
        w * deriv (deriv f) w * deriv (deriv f) w) / deriv f w ^ 2) w := by
    simpa [q₀, one_mul] using (hnum.fun_div hf1_at hdw).const_add 1
  have hlin : HasDerivAt (fun x : ℂ ↦ (r : ℂ) * x) (r : ℂ) u := by
    simpa using (hasDerivAt_id' u).const_mul (r : ℂ)
  have hq_at : HasDerivAt q
      ((((deriv (deriv f) w + w * deriv (deriv (deriv f)) w) * deriv f w -
        w * deriv (deriv f) w * deriv (deriv f) w) / deriv f w ^ 2) * (r : ℂ)) u :=
    hq₀_at.comp u hlin
  have h3 : iteratedDeriv 3 f w = deriv (deriv (deriv f)) w := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hq_at.deriv, h3]
  change _ = _ ∧ _ = _
  dsimp only [q]
  set b := deriv f w
  set c := deriv (deriv f) w
  set d := deriv (deriv (deriv f)) w
  have hb : b ≠ 0 := hdw
  dsimp only [w]
  constructor <;>
  · field_simp [hb]
    ring

private lemma dslope_expr_identities {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    let q : ℂ → ℂ := dslope f 0
    DifferentiableOn ℂ q (Metric.ball 0 1) ∧ q 0 = 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        z * deriv q z + q z + q z ^ 2 - 2 = deriv f z + (f z / z) ^ 2 - 2 ∧
        z * deriv q z + q z - q z ^ 2 = deriv f z - (f z / z) ^ 2) ∧
      (0 * deriv q 0 + q 0 + q 0 ^ 2 - 2 = 0 ∧
        0 * deriv q 0 + q 0 - q 0 ^ 2 = 0) := by
  intro q
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) := hf.differentiableOn_dslope
  have hq0 : q 0 = 1 := hf.dslope_zero
  refine ⟨hq_diff, hq0, fun z hz hz0 ↦ ?_, by simp [hq0]; norm_num⟩
  have hf_at : HasDerivAt f (deriv f z) z :=
    (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hq_ev : q =ᶠ[𝓝 z] fun w ↦ f w / w := by
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    exact hf.dslope_eq_div hw
  have hquot : HasDerivAt (fun w ↦ f w / w) ((deriv f z * z - f z * 1) / z ^ 2) z :=
    hf_at.fun_div (hasDerivAt_id' z) hz0
  have hdq : deriv q z = (deriv f z * z - f z) / z ^ 2 := by
    simpa [mul_one] using hq_ev.deriv_eq.trans hquot.deriv
  have hqz : q z = f z / z := hf.dslope_eq_div hz0
  rw [hqz, hdq]
  constructor <;> field_simp [hz0] <;> ring

private lemma logDerivNormalized_re_add_one_eq_dslope_log {f : ℂ → ℂ} (w : ℂ) :
    (Complex.logDerivNormalized f w).re =
      1 + (w * deriv (dslope f 0) w / dslope f 0 w).re := by
  rw [Complex.logDerivNormalized_def, Complex.add_re, Complex.one_re]

/-! ### Corollary 1 -/

private lemma false_of_re_logDerivNormalized_scaled_pos {f : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r)
    (hre_pos : ∀ u ∈ Metric.ball (0 : ℂ) 1, 0 < (Complex.logDerivNormalized f ((r : ℂ) * u)).re)
    (hneg : ∀ C : ℝ, ∃ w ∈ Metric.ball (0 : ℂ) r,
      w ≠ 0 ∧ (w * deriv (dslope f 0) w / dslope f 0 w).re ≤ C) : False := by
  obtain ⟨w, hw_mem, _, hle⟩ := hneg (-2)
  have hu_mem : w / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_lt_one hr0]
    exact mem_ball_zero_iff.mp hw_mem
  have hpos := hre_pos (w / (r : ℂ)) hu_mem
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr0.ne'),
    logDerivNormalized_re_add_one_eq_dslope_log w] at hpos
  linarith

private lemma dslope_ne_zero_of_cor1_i {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → deriv f z ≠ 0 →
      ‖(z * deriv f z / f z) * (2 + z * deriv (deriv f) z / deriv f z) - 2‖ < 5 / 2) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := by
  by_contra hvan
  push Not at hvan
  obtain ⟨r, hr0, hr1, hne, hneg⟩ :=
    exists_min_zero_and_re_mul_deriv_div_le hf.differentiableOn_dslope
      (by rw [hf.dslope_zero]; exact one_ne_zero) hvan
  obtain ⟨p_diff, p0, hid⟩ := scaled_logDerivNormalized_eq hf hr0 hr1.le hne
  let p : ℂ → ℂ := fun u ↦ Complex.logDerivNormalized f ((r : ℂ) * u)
  let E : ℂ → ℂ := fun u ↦ u * deriv p u + p u + p u ^ 2 - 2
  let h : ℂ → ℂ := fun u ↦ deriv f ((r : ℂ) * u)
  have hE_diff : DifferentiableOn ℂ E (Metric.ball 0 1) :=
    ((differentiableOn_id.mul (p_diff.deriv isOpen_ball)).add p_diff).add
      (p_diff.pow 2) |>.sub (differentiableOn_const 2)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (hf.differentiableOn.deriv isOpen_ball).comp
      ((differentiableOn_const (r : ℂ)).mul differentiableOn_id) fun u hu ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.mp hu)).trans hr1
  have hh0 : h 0 = 1 := by simp [h, hf.deriv_zero]
  have hE0 : ‖E 0‖ < 5 / 2 := by
    have hp0 : p 0 = 1 := p0
    have hval : E 0 = 0 := by dsimp [E]; rw [hp0]; norm_num
    rw [hval, norm_zero]
    norm_num
  have hE_lt : ∀ u ∈ Metric.ball (0 : ℂ) 1, ‖E u‖ < 5 / 2 :=
    norm_lt_of_dense_ball_zero_lt hE_diff hh_diff (by rw [hh0]; exact one_ne_zero) hE0
      fun u hu hu0 hdu ↦ by
        obtain ⟨hfw, h1, _⟩ := hid u hu hu0 hdu
        change ‖u * deriv p u + p u + p u ^ 2 - 2‖ < 5 / 2
        rw [h1]
        have hw_mem : (r : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          exact (mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.mp hu)).trans hr1
        exact hlt _ hw_mem (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hu0) hfw hdu
  exact false_of_re_logDerivNormalized_scaled_pos hr0
    (re_pos_of_norm_mul_deriv_add_add_sq_sub_two_lt p_diff p0 hE_lt) hneg

/-- **Starlikeness criterion of order `0` from
`‖(z f'(z) / f(z))(2 + z f''(z) / f'(z)) - 2‖ < 5 / 2`.**
Let `f ∈ Complex.IsNormalizedAnalytic`. If
`‖(z * deriv f z / f z) * (2 + z * deriv (deriv f) z / deriv f z) - 2‖ < 5 / 2` for all
nonzero `z ∈ Metric.ball (0 : ℂ) 1` where `f z ≠ 0` and `deriv f z ≠ 0`, then
`f ∈ Complex.IsStarlikeOfOrder 0`. -/
theorem isStarlikeOfOrder_zero_of_cor1_i {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → deriv f z ≠ 0 →
      ‖(z * deriv f z / f z) * (2 + z * deriv (deriv f) z / deriv f z) - 2‖ < 5 / 2) :
    Complex.IsStarlikeOfOrder 0 f := by
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 :=
    dslope_ne_zero_of_cor1_i hf hlt
  obtain ⟨hp_diff, hp0, hid⟩ := scaled_logDerivNormalized_eq hf one_pos le_rfl hne
  let p : ℂ → ℂ := Complex.logDerivNormalized f
  have hp_diff' : DifferentiableOn ℂ p (Metric.ball 0 1) := by
    simpa [p] using hp_diff
  have hp0' : p 0 = 1 := Complex.logDerivNormalized_zero f
  let E : ℂ → ℂ := fun u ↦ u * deriv p u + p u + p u ^ 2 - 2
  have hE_diff : DifferentiableOn ℂ E (Metric.ball 0 1) :=
    ((differentiableOn_id.mul (hp_diff'.deriv isOpen_ball)).add hp_diff').add
      (hp_diff'.pow 2) |>.sub (differentiableOn_const 2)
  have hE0 : ‖E 0‖ < 5 / 2 := by
    have hval : E 0 = 0 := by dsimp [E]; rw [hp0']; norm_num
    rw [hval, norm_zero]
    norm_num
  have hE_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖E z‖ < 5 / 2 :=
    norm_lt_of_dense_ball_zero_lt hE_diff (hf.differentiableOn.deriv isOpen_ball)
      (by rw [hf.deriv_zero]; exact one_ne_zero) hE0 fun z hz hz0 hdz ↦ by
        have hdz' : deriv f ((1 : ℝ) * z) ≠ 0 := by simpa using hdz
        obtain ⟨hfw, h1, _⟩ := hid z hz hz0 hdz'
        change ‖z * deriv p z + p z + p z ^ 2 - 2‖ < 5 / 2
        have h1' : z * deriv p z + p z + p z ^ 2 - 2 =
            (z * deriv f z / f z) * (2 + z * deriv (deriv f) z / deriv f z) - 2 := by
          simpa [p] using h1
        rw [h1']
        exact hlt z hz hz0 (by simpa using hfw) hdz
  have hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (Complex.logDerivNormalized f z).re :=
    re_pos_of_norm_mul_deriv_add_add_sq_sub_two_lt hp_diff' hp0' hE_lt
  exact Complex.isStarlikeOfOrder_zero_iff.mpr ⟨hf, hne, hre⟩

/-- **Geometric starlikeness ($\mathcal{S}^*$) criterion from
`‖(z f'(z) / f(z))(2 + z f''(z) / f'(z)) - 2‖ < 5 / 2`.**
Under the hypotheses of `isStarlikeOfOrder_zero_of_cor1_i`, `f ∈ Complex.IsStarlikeUnivalent`
($\mathcal{S}^*$). -/
theorem isStarlikeUnivalent_of_cor1_i {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → deriv f z ≠ 0 →
      ‖(z * deriv f z / f z) * (2 + z * deriv (deriv f) z / deriv f z) - 2‖ < 5 / 2) :
    Complex.IsStarlikeUnivalent f :=
  PaperLib.Complex.IsStarlikeOfOrder.isStarlikeUnivalent le_rfl
    (isStarlikeOfOrder_zero_of_cor1_i hf hlt)

/-- **Convexity ($\mathcal{K}$) criterion from
`‖z^2 f'''(z) / f'(z) + 4 z f''(z) / f'(z)‖ < 5 / 2`.**
Let `f ∈ Complex.IsNormalizedAnalytic`. If
`‖z ^ 2 * iteratedDeriv 3 f z / deriv f z + 4 * z * deriv (deriv f) z / deriv f z‖ < 5 / 2`
for all `z ∈ Metric.ball (0 : ℂ) 1` where `deriv f z ≠ 0`, then `f ∈ Complex.IsConvexAnalytic`
($\mathcal{K}$). -/
theorem isConvexAnalytic_of_cor1_ii {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 →
      ‖z ^ 2 * iteratedDeriv 3 f z / deriv f z + 4 * z * deriv (deriv f) z / deriv f z‖ < 5 / 2) :
    Complex.IsConvexAnalytic f := by
  have hdne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 := by
    by_contra hvan
    push Not at hvan
    obtain ⟨r, hr0, hr1, hdne_r, hneg⟩ :=
      exists_min_zero_and_re_mul_deriv_div_le (hf.differentiableOn.deriv isOpen_ball)
        (by rw [hf.deriv_zero]; exact one_ne_zero) hvan
    obtain ⟨hq_diff, hq0, hid⟩ := scaled_convex_expr_eq hf hr0 hr1.le hdne_r
    have hre := re_pos_of_norm_mul_deriv_add_add_sq_sub_two_lt hq_diff hq0 fun u hu ↦ by
      rw [(hid u hu).1]
      have hw_mem : (r : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.mp hu)).trans hr1
      refine hlt _ hw_mem (hdne_r _ ?_)
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.mp hu)
    obtain ⟨w, hw_mem, _, hle⟩ := hneg (-2)
    have hu_mem : w / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        div_lt_one hr0]
      exact mem_ball_zero_iff.mp hw_mem
    have hpos := hre (w / (r : ℂ)) hu_mem
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr0.ne'), Complex.add_re,
      Complex.one_re] at hpos
    linarith
  obtain ⟨hq_diff, hq0, hid⟩ := scaled_convex_expr_eq hf one_pos le_rfl hdne
  have hre := re_pos_of_norm_mul_deriv_add_add_sq_sub_two_lt hq_diff hq0 fun z hz ↦ by
    rw [(hid z hz).1]
    simpa using hlt z hz (hdne z hz)
  exact Complex.isConvexAnalytic_iff.mpr ⟨hf, hdne, fun z hz ↦ by simpa using hre z hz⟩

/-- **Bounded-turning ($\mathcal{R}$) criterion from
`‖z f''(z) + f'(z) + f'(z)^2 - 2‖ < 5 / 2`.**
Let `f ∈ Complex.IsNormalizedAnalytic`. If
`‖z * deriv (deriv f) z + deriv f z + deriv f z ^ 2 - 2‖ < 5 / 2` for all
`z ∈ Metric.ball (0 : ℂ) 1`, then `0 < (deriv f z).re` for all `z ∈ Metric.ball (0 : ℂ) 1`
(and hence `f ∈ Complex.IsNoshiroWarschawski`). -/
theorem isNoshiroWarschawski_of_cor1_iii {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖z * deriv (deriv f) z + deriv f z + deriv f z ^ 2 - 2‖ < 5 / 2) :
    Complex.IsNoshiroWarschawski f :=
  Complex.isNoshiroWarschawski_iff_deriv_re_pos.mpr
    ⟨hf, re_pos_of_norm_mul_deriv_add_add_sq_sub_two_lt
      (hf.differentiableOn.deriv isOpen_ball) hf.deriv_zero hlt⟩

/-- **Positive real part of `f(z) / z` from `‖f'(z) + (f(z) / z)^2 - 2‖ < 5 / 2`.**
Let `f ∈ Complex.IsNormalizedAnalytic`. If `‖deriv f z + (f z / z) ^ 2 - 2‖ < 5 / 2` for all
nonzero `z ∈ Metric.ball (0 : ℂ) 1`, then `0 < (dslope f 0 z).re` for all
`z ∈ Metric.ball (0 : ℂ) 1` (in particular, `0 < (f z / z).re` for all nonzero `z` in the disc).
-/
theorem re_dslope_pos_of_cor1_iv {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → ‖deriv f z + (f z / z) ^ 2 - 2‖ < 5 / 2) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (dslope f 0 z).re := by
  obtain ⟨hq_diff, hq0, hid, hid0, _⟩ := dslope_expr_identities hf
  exact re_pos_of_norm_mul_deriv_add_add_sq_sub_two_lt hq_diff hq0 fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hid0]; norm_num
    · rw [(hid z hz hz0).1]; exact hlt z hz hz0

/-! ### Corollary 2 -/

private lemma dslope_ne_zero_of_cor2_i {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → deriv f z ≠ 0 →
      ‖(z * deriv f z / f z) *
        (2 - 2 * (z * deriv f z / f z) + z * deriv (deriv f) z / deriv f z)‖ < 1 / 2) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := by
  by_contra hvan
  push Not at hvan
  obtain ⟨r, hr0, hr1, hne, hneg⟩ :=
    exists_min_zero_and_re_mul_deriv_div_le hf.differentiableOn_dslope
      (by rw [hf.dslope_zero]; exact one_ne_zero) hvan
  obtain ⟨p_diff, p0, hid⟩ := scaled_logDerivNormalized_eq hf hr0 hr1.le hne
  let p : ℂ → ℂ := fun u ↦ Complex.logDerivNormalized f ((r : ℂ) * u)
  let E : ℂ → ℂ := fun u ↦ u * deriv p u + p u - p u ^ 2
  let h : ℂ → ℂ := fun u ↦ deriv f ((r : ℂ) * u)
  have hE_diff : DifferentiableOn ℂ E (Metric.ball 0 1) :=
    ((differentiableOn_id.mul (p_diff.deriv isOpen_ball)).add p_diff).sub (p_diff.pow 2)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (hf.differentiableOn.deriv isOpen_ball).comp
      ((differentiableOn_const (r : ℂ)).mul differentiableOn_id) fun u hu ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.mp hu)).trans hr1
  have hh0 : h 0 = 1 := by simp [h, hf.deriv_zero]
  have hE0 : ‖E 0‖ < 1 / 2 := by
    have hp0 : p 0 = 1 := p0
    have hval : E 0 = 0 := by dsimp [E]; rw [hp0]; norm_num
    rw [hval, norm_zero]
    norm_num
  have hE_lt : ∀ u ∈ Metric.ball (0 : ℂ) 1, ‖E u‖ < 1 / 2 :=
    norm_lt_of_dense_ball_zero_lt hE_diff hh_diff (by rw [hh0]; exact one_ne_zero) hE0
      fun u hu hu0 hdu ↦ by
        obtain ⟨hfw, _, h2⟩ := hid u hu hu0 hdu
        change ‖u * deriv p u + p u - p u ^ 2‖ < 1 / 2
        rw [h2]
        have hw_mem : (r : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          exact (mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.mp hu)).trans hr1
        exact hlt _ hw_mem (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hu0) hfw hdu
  exact false_of_re_logDerivNormalized_scaled_pos hr0
    (re_pos_of_norm_mul_deriv_add_sub_sq_lt p_diff p0 hE_lt) hneg

/-- **Starlikeness criterion of order `0` from
`‖(z f'(z) / f(z))(2 - 2 z f'(z) / f(z) + z f''(z) / f'(z))‖ < 1 / 2`.**
Let `f ∈ Complex.IsNormalizedAnalytic`. If
`‖(z * f'(z) / f(z)) * (2 - 2 * (z * f'(z) / f(z)) + z * f''(z) / f'(z))‖ < 1 / 2`
for all nonzero `z ∈ Metric.ball (0 : ℂ) 1` where `f z ≠ 0` and `deriv f z ≠ 0`, then
`f ∈ Complex.IsStarlikeOfOrder 0`. -/
theorem isStarlikeOfOrder_zero_of_cor2_i {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → deriv f z ≠ 0 →
      ‖(z * deriv f z / f z) *
        (2 - 2 * (z * deriv f z / f z) + z * deriv (deriv f) z / deriv f z)‖ < 1 / 2) :
    Complex.IsStarlikeOfOrder 0 f := by
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 :=
    dslope_ne_zero_of_cor2_i hf hlt
  obtain ⟨hp_diff, hp0, hid⟩ := scaled_logDerivNormalized_eq hf one_pos le_rfl hne
  let p : ℂ → ℂ := Complex.logDerivNormalized f
  have hp_diff' : DifferentiableOn ℂ p (Metric.ball 0 1) := by
    simpa [p] using hp_diff
  have hp0' : p 0 = 1 := Complex.logDerivNormalized_zero f
  let E : ℂ → ℂ := fun u ↦ u * deriv p u + p u - p u ^ 2
  have hE_diff : DifferentiableOn ℂ E (Metric.ball 0 1) :=
    ((differentiableOn_id.mul (hp_diff'.deriv isOpen_ball)).add hp_diff').sub (hp_diff'.pow 2)
  have hE0 : ‖E 0‖ < 1 / 2 := by
    have hval : E 0 = 0 := by dsimp [E]; rw [hp0']; norm_num
    rw [hval, norm_zero]
    norm_num
  have hE_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖E z‖ < 1 / 2 :=
    norm_lt_of_dense_ball_zero_lt hE_diff (hf.differentiableOn.deriv isOpen_ball)
      (by rw [hf.deriv_zero]; exact one_ne_zero) hE0 fun z hz hz0 hdz ↦ by
        have hdz' : deriv f ((1 : ℝ) * z) ≠ 0 := by simpa using hdz
        obtain ⟨hfw, _, h2⟩ := hid z hz hz0 hdz'
        change ‖z * deriv p z + p z - p z ^ 2‖ < 1 / 2
        have h2' : z * deriv p z + p z - p z ^ 2 =
            (z * deriv f z / f z) *
              (2 - 2 * (z * deriv f z / f z) + z * deriv (deriv f) z / deriv f z) := by
          simpa [p] using h2
        rw [h2']
        exact hlt z hz hz0 (by simpa using hfw) hdz
  have hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (Complex.logDerivNormalized f z).re :=
    re_pos_of_norm_mul_deriv_add_sub_sq_lt hp_diff' hp0' hE_lt
  exact Complex.isStarlikeOfOrder_zero_iff.mpr ⟨hf, hne, hre⟩

/-- **Geometric starlikeness ($\mathcal{S}^*$) criterion from
`‖(z f'(z) / f(z))(2 - 2 z f'(z) / f(z) + z f''(z) / f'(z))‖ < 1 / 2`.**
Under the hypotheses of `isStarlikeOfOrder_zero_of_cor2_i`, `f ∈ Complex.IsStarlikeUnivalent`
($\mathcal{S}^*$). -/
theorem isStarlikeUnivalent_of_cor2_i {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → deriv f z ≠ 0 →
      ‖(z * deriv f z / f z) *
        (2 - 2 * (z * deriv f z / f z) + z * deriv (deriv f) z / deriv f z)‖ < 1 / 2) :
    Complex.IsStarlikeUnivalent f :=
  PaperLib.Complex.IsStarlikeOfOrder.isStarlikeUnivalent le_rfl
    (isStarlikeOfOrder_zero_of_cor2_i hf hlt)

/-- **Convexity ($\mathcal{K}$) criterion from
`‖z^2 f'''(z) / f'(z) - 2 (z f''(z) / f'(z))^2‖ < 1 / 2`.**
Let `f ∈ Complex.IsNormalizedAnalytic`. If
`‖z ^ 2 * iteratedDeriv 3 f z / deriv f z - 2 * (z * deriv (deriv f) z / deriv f z) ^ 2‖ < 1 / 2`
for all `z ∈ Metric.ball (0 : ℂ) 1` where `deriv f z ≠ 0`, then `f ∈ Complex.IsConvexAnalytic`
($\mathcal{K}$). -/
theorem isConvexAnalytic_of_cor2_ii {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 →
      ‖z ^ 2 * iteratedDeriv 3 f z / deriv f z -
        2 * (z * deriv (deriv f) z / deriv f z) ^ 2‖ < 1 / 2) :
    Complex.IsConvexAnalytic f := by
  have hdne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 := by
    by_contra hvan
    push Not at hvan
    obtain ⟨r, hr0, hr1, hdne_r, hneg⟩ :=
      exists_min_zero_and_re_mul_deriv_div_le (hf.differentiableOn.deriv isOpen_ball)
        (by rw [hf.deriv_zero]; exact one_ne_zero) hvan
    obtain ⟨hq_diff, hq0, hid⟩ := scaled_convex_expr_eq hf hr0 hr1.le hdne_r
    have hre := re_pos_of_norm_mul_deriv_add_sub_sq_lt hq_diff hq0 fun u hu ↦ by
      rw [(hid u hu).2]
      have hw_mem : (r : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.mp hu)).trans hr1
      refine hlt _ hw_mem (hdne_r _ ?_)
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.mp hu)
    obtain ⟨w, hw_mem, _, hle⟩ := hneg (-2)
    have hu_mem : w / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        div_lt_one hr0]
      exact mem_ball_zero_iff.mp hw_mem
    have hpos := hre (w / (r : ℂ)) hu_mem
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr0.ne'), Complex.add_re,
      Complex.one_re] at hpos
    linarith
  obtain ⟨hq_diff, hq0, hid⟩ := scaled_convex_expr_eq hf one_pos le_rfl hdne
  have hre := re_pos_of_norm_mul_deriv_add_sub_sq_lt hq_diff hq0 fun z hz ↦ by
    rw [(hid z hz).2]
    simpa using hlt z hz (hdne z hz)
  exact Complex.isConvexAnalytic_iff.mpr ⟨hf, hdne, fun z hz ↦ by simpa using hre z hz⟩

/-- **Bounded-turning ($\mathcal{R}$) criterion from
`‖z f''(z) + f'(z) - f'(z)^2‖ < 1 / 2`.**
Let `f ∈ Complex.IsNormalizedAnalytic`. If
`‖z * deriv (deriv f) z + deriv f z - deriv f z ^ 2‖ < 1 / 2` for all
`z ∈ Metric.ball (0 : ℂ) 1`, then `0 < (deriv f z).re` for all `z ∈ Metric.ball (0 : ℂ) 1`
(and hence `f ∈ Complex.IsNoshiroWarschawski`). -/
theorem isNoshiroWarschawski_of_cor2_iii {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖z * deriv (deriv f) z + deriv f z - deriv f z ^ 2‖ < 1 / 2) :
    Complex.IsNoshiroWarschawski f :=
  Complex.isNoshiroWarschawski_iff_deriv_re_pos.mpr
    ⟨hf, re_pos_of_norm_mul_deriv_add_sub_sq_lt
      (hf.differentiableOn.deriv isOpen_ball) hf.deriv_zero hlt⟩

/-- **Positive real part of `f(z) / z` from `‖f'(z) - (f(z) / z)^2‖ < 1 / 2`.**
Let `f ∈ Complex.IsNormalizedAnalytic`. If `‖deriv f z - (f z / z) ^ 2‖ < 1 / 2` for all
nonzero `z ∈ Metric.ball (0 : ℂ) 1`, then `0 < (dslope f 0 z).re` for all
`z ∈ Metric.ball (0 : ℂ) 1` (in particular, `0 < (f z / z).re` for all nonzero `z` in the disc).
-/
theorem re_dslope_pos_of_cor2_iv {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → ‖deriv f z - (f z / z) ^ 2‖ < 1 / 2) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (dslope f 0 z).re := by
  obtain ⟨hq_diff, hq0, hid, _, hid0⟩ := dslope_expr_identities hf
  exact re_pos_of_norm_mul_deriv_add_sub_sq_lt hq_diff hq0 fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hid0]; norm_num
    · rw [(hid z hz hz0).2]; exact hlt z hz hz0

/-! ### Identity at line 232 and the `z / f(z)` second-derivative starlikeness criterion -/

private lemma scaled_mul_deriv_div_add_sub_sq_eq {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hne : ∀ w ∈ Metric.ball (0 : ℂ) r, dslope f 0 w ≠ 0) :
    let p : ℂ → ℂ := fun u ↦ Complex.logDerivNormalized f ((r : ℂ) * u)
    DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
      ∀ u ∈ Metric.ball (0 : ℂ) 1, u ≠ 0 →
        let w : ℂ := (r : ℂ) * u
        f w ≠ 0 ∧
        u * deriv p u + p u - p u ^ 2 =
          -(w * f w) * deriv (deriv (fun ζ ↦ ζ / f ζ)) w := by
  intro p
  have hsub : Set.MapsTo (fun u : ℂ ↦ (r : ℂ) * u) (Metric.ball 0 1) (Metric.ball 0 r) :=
    mapsTo_ball_mul_left hr0
  have hsub1 : Metric.ball (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr1
  have hlog_diff : DifferentiableOn ℂ (Complex.logDerivNormalized f) (Metric.ball 0 r) :=
    Complex.differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self hr0)
      (hf.differentiableOn.mono hsub1) hne
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    hlog_diff.comp ((differentiableOn_const (r : ℂ)).mul differentiableOn_id) hsub
  have hp0 : p 0 = 1 := by simp [p]
  refine ⟨hp_diff, hp0, fun u hu hu0 ↦ ?_⟩
  dsimp only
  set w : ℂ := (r : ℂ) * u
  have hw_r : w ∈ Metric.ball (0 : ℂ) r := hsub hu
  have hw_1 : w ∈ Metric.ball (0 : ℂ) 1 := hsub1 hw_r
  have hw0 : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hu0
  have hfw : f w ≠ 0 := fun hf0 ↦ by
    have hds := hne w hw_r
    rw [hf.dslope_eq_div hw0, hf0, zero_div] at hds
    exact hds rfl
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have hf_at : HasDerivAt f (deriv f w) w :=
    (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw_1)).hasDerivAt
  have hdf_at : HasDerivAt (deriv f) (deriv (deriv f) w) w :=
    (hf1.differentiableAt (isOpen_ball.mem_nhds hw_1)).hasDerivAt
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {ζ : ℂ | ζ ≠ 0 ∧ f ζ ≠ 0}
  have hU_mem : U ∈ 𝓝 w := Filter.inter_mem (isOpen_ball.mem_nhds hw_1)
    (Filter.inter_mem (isOpen_ne.mem_nhds hw0) (hf_at.continuousAt.eventually_ne hfw))
  have hlog_ev : Complex.logDerivNormalized f =ᶠ[𝓝 w] fun ζ ↦ ζ * deriv f ζ / f ζ :=
    Filter.eventually_of_mem hU_mem fun ζ hζ ↦
      Complex.logDerivNormalized_eq_mul_deriv_div
        (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hζ.1)) hf.map_zero
        hζ.2.1 hζ.2.2
  have hnum_p : HasDerivAt (fun ζ ↦ ζ * deriv f ζ) (1 * deriv f w + w * deriv (deriv f) w) w :=
    (hasDerivAt_id' w).fun_mul hdf_at
  have hdlog : HasDerivAt (Complex.logDerivNormalized f)
      (((deriv f w + w * deriv (deriv f) w) * f w - w * deriv f w * deriv f w) / f w ^ 2) w :=
    (HasDerivAt.congr_of_eventuallyEq
      (by simpa [one_mul] using hnum_p.fun_div hf_at hfw) hlog_ev)
  have hlin : HasDerivAt (fun x : ℂ ↦ (r : ℂ) * x) (r : ℂ) u := by
    simpa using (hasDerivAt_id' u).const_mul (r : ℂ)
  have hpu_at : HasDerivAt p
      ((((deriv f w + w * deriv (deriv f) w) * f w - w * deriv f w * deriv f w) / f w ^ 2) *
        (r : ℂ)) u :=
    hdlog.comp u hlin
  have hpw : p u = w * deriv f w / f w :=
    Complex.logDerivNormalized_eq_mul_deriv_div hf_at.differentiableAt hf.map_zero hw0 hfw
  let g : ℂ → ℂ := fun ζ ↦ (f ζ - ζ * deriv f ζ) / f ζ ^ 2
  have hg_ev : deriv (fun ζ ↦ ζ / f ζ) =ᶠ[𝓝 w] g := by
    refine Filter.eventually_of_mem hU_mem fun ζ hζ ↦ ?_
    have hζf : HasDerivAt f (deriv f ζ) ζ :=
      (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hζ.1)).hasDerivAt
    have hq := (hasDerivAt_id' ζ).fun_div hζf hζ.2.2
    simpa [g, one_mul] using hq.deriv
  have hnum_g : HasDerivAt (fun ζ ↦ f ζ - ζ * deriv f ζ)
      (deriv f w - (1 * deriv f w + w * deriv (deriv f) w)) w :=
    hf_at.sub ((hasDerivAt_id' w).fun_mul hdf_at)
  have hden_g : HasDerivAt (fun ζ ↦ f ζ ^ 2) (2 * f w ^ 1 * deriv f w) w := by
    simpa using hf_at.fun_pow 2
  have hg_deriv : deriv g w =
      ((-(w * deriv (deriv f) w)) * f w ^ 2 -
        (f w - w * deriv f w) * (2 * f w * deriv f w)) / (f w ^ 2) ^ 2 := by
    have hq := hnum_g.fun_div hden_g (pow_ne_zero 2 hfw)
    simpa [pow_one, sub_sub_cancel_left] using hq.deriv
  have hdd : deriv (deriv (fun ζ ↦ ζ / f ζ)) w =
      ((-(w * deriv (deriv f) w)) * f w ^ 2 -
        (f w - w * deriv f w) * (2 * f w * deriv f w)) / (f w ^ 2) ^ 2 :=
    hg_ev.deriv_eq.trans hg_deriv
  refine ⟨hfw, ?_⟩
  rw [hpw, hpu_at.deriv, hdd]
  dsimp only [w]
  have hfw' : f ((r : ℂ) * u) ≠ 0 := hfw
  field_simp [hfw']
  ring

/-- **Differential identity linking `logDerivNormalized f` to `(z / f(z))''`.**
For `f ∈ Complex.IsNormalizedAnalytic` with nonvanishing `dslope f 0` on `Metric.ball (0 : ℂ) 1`,
setting `p = Complex.logDerivNormalized f`, we have at every nonzero `z ∈ Metric.ball (0 : ℂ) 1`:
`z * deriv p z + p z - p z ^ 2 = - (z * f z) * deriv (deriv (fun w ↦ w / f w)) z`. -/
theorem mul_deriv_div_add_sub_sq_eq_neg_mul_second_deriv_div {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    let p : ℂ → ℂ := Complex.logDerivNormalized f
    z * deriv p z + p z - p z ^ 2 =
      -(z * f z) * deriv (deriv (fun w ↦ w / f w)) z := by
  obtain ⟨_, _, hid⟩ := scaled_mul_deriv_div_add_sub_sq_eq hf one_pos le_rfl hne
  simpa using (hid z hz hz0).2

/-- **Starlikeness criterion of order `0` from `‖f(z) (z / f(z))''‖ ≤ 1 / 2`.**
Let `f ∈ Complex.IsNormalizedAnalytic`. If
`‖f z * deriv (deriv (fun w ↦ w / f w)) z‖ ≤ 1 / 2` for all nonzero
`z ∈ Metric.ball (0 : ℂ) 1` where `f z ≠ 0`, then `f ∈ Complex.IsStarlikeOfOrder 0`. -/
theorem isStarlikeOfOrder_zero_of_norm_mul_second_deriv_div_le_half {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f)
    (hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 →
      ‖f z * deriv (deriv (fun w ↦ w / f w)) z‖ ≤ 1 / 2) :
    Complex.IsStarlikeOfOrder 0 f := by
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := by
    by_contra hvan
    push Not at hvan
    obtain ⟨r, hr0, hr1, hne_r, hneg⟩ :=
      exists_min_zero_and_re_mul_deriv_div_le hf.differentiableOn_dslope
        (by rw [hf.dslope_zero]; exact one_ne_zero) hvan
    obtain ⟨p_diff, p0, hid⟩ := scaled_mul_deriv_div_add_sub_sq_eq hf hr0 hr1.le hne_r
    let p : ℂ → ℂ := fun u ↦ Complex.logDerivNormalized f ((r : ℂ) * u)
    have hlt : ∀ u ∈ Metric.ball (0 : ℂ) 1, ‖u * deriv p u + p u - p u ^ 2‖ < 1 / 2 :=
      fun u hu ↦ by
        by_cases hu0 : u = 0
        · subst hu0
          have hp0 : p 0 = 1 := p0
          dsimp [p]
          rw [show (r : ℂ) * 0 = 0 by ring, Complex.logDerivNormalized_zero]
          norm_num
        · obtain ⟨hfw, heq⟩ := hid u hu hu0
          rw [heq, show -((r : ℂ) * u * f ((r : ℂ) * u)) *
              deriv (deriv (fun ζ ↦ ζ / f ζ)) ((r : ℂ) * u) =
              -(((r : ℂ) * u) *
                (f ((r : ℂ) * u) * deriv (deriv (fun ζ ↦ ζ / f ζ)) ((r : ℂ) * u))) by ring,
            norm_neg, norm_mul]
          have hw_mem : (r : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
            exact (mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.mp hu)).trans hr1
          have hw_lt : ‖(r : ℂ) * u‖ < 1 := mem_ball_zero_iff.mp hw_mem
          have hbound := hle _ hw_mem (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hu0) hfw
          exact (mul_le_mul_of_nonneg_left hbound (norm_nonneg _)).trans_lt
            (mul_lt_of_lt_one_left (by norm_num) hw_lt)
    exact false_of_re_logDerivNormalized_scaled_pos hr0
      (re_pos_of_norm_mul_deriv_add_sub_sq_lt p_diff p0 hlt) hneg
  obtain ⟨hp_diff, hp0, hid⟩ := scaled_mul_deriv_div_add_sub_sq_eq hf one_pos le_rfl hne
  let p : ℂ → ℂ := Complex.logDerivNormalized f
  have hp_diff' : DifferentiableOn ℂ p (Metric.ball 0 1) := by
    simpa [p] using hp_diff
  have hp0' : p 0 = 1 := Complex.logDerivNormalized_zero f
  have hp_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z * deriv p z + p z - p z ^ 2‖ < 1 / 2 :=
    fun z hz ↦ by
      by_cases hz0 : z = 0
      · subst hz0
        rw [zero_mul, zero_add, hp0']
        norm_num
      · obtain ⟨hfz, heq⟩ := hid z hz hz0
        have heq' : z * deriv p z + p z - p z ^ 2 =
            -(z * f z) * deriv (deriv (fun w ↦ w / f w)) z := by
          simpa [p] using heq
        rw [heq', show -(z * f z) * deriv (deriv (fun w ↦ w / f w)) z =
            -(z * (f z * deriv (deriv (fun w ↦ w / f w)) z)) by ring, norm_neg, norm_mul]
        have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        have hbound := hle z hz hz0 (by simpa using hfz)
        exact (mul_le_mul_of_nonneg_left hbound (norm_nonneg _)).trans_lt
          (mul_lt_of_lt_one_left (by norm_num) hz_lt)
  have hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (Complex.logDerivNormalized f z).re :=
    re_pos_of_norm_mul_deriv_add_sub_sq_lt hp_diff' hp0' hp_lt
  exact Complex.isStarlikeOfOrder_zero_iff.mpr ⟨hf, hne, hre⟩

/-- **Geometric starlikeness ($\mathcal{S}^*$) criterion from `‖f(z) (z / f(z))''‖ ≤ 1 / 2`.**
Under the hypotheses of `isStarlikeOfOrder_zero_of_norm_mul_second_deriv_div_le_half`,
`f ∈ Complex.IsStarlikeUnivalent` ($\mathcal{S}^*$). -/
theorem isStarlikeUnivalent_of_norm_mul_second_deriv_div_le_half {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f)
    (hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 →
      ‖f z * deriv (deriv (fun w ↦ w / f w)) z‖ ≤ 1 / 2) :
    Complex.IsStarlikeUnivalent f :=
  PaperLib.Complex.IsStarlikeOfOrder.isStarlikeUnivalent le_rfl
    (isStarlikeOfOrder_zero_of_norm_mul_second_deriv_div_le_half hf hle)

end Papers.arxiv_2406_04044
