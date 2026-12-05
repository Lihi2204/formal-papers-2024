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

public import Papers.arxiv_2409_17962.TwoPointReduction

/-!
# Mean-Absolute-Deviation Two-Point Reduction (Section 2.3)

This module formalizes Section 2.3 of Kleer, van Leeuwaarden, and Verseveldt
(`arXiv:2409.17962`), covering the mean-MAD ambiguity set `madAmbiguity μ d` (`φ(x) = |x - μ|`),
where superlinearity in Assumption 2.2 (`IsAssPhi`) fails:

- Closed-form two-point parameterization (`prop:two_point_mad`): for `d > 0` and
  `v₁ < μ - d / 2`, `madTwoPointRight μ d v₁ > μ + d / 2` with weights `madTwoPointWeight₁` and
  `madTwoPointWeight₂` yields the unique two-point law supported at `{v₁, v₂}` in
  `madAmbiguity μ d`, strictly increasing on `(-∞, μ - d / 2)` and diverging to `+∞` as
  `v₁ → (μ - d / 2)⁻`.
- Conditional-mean MAD dichotomy (`mad_cond_means_dichotomy`): for any measure
  `P ∈ madAmbiguity μ d` with positive mass on both `(-∞, t)` and `[t, ∞)`, the conditional
  means `v₁ = E[X | X < t]` and `v₂ = E[X | X ≥ t]` satisfy `v₁ < μ - d / 2` (when `t ≤ μ`) or
  `μ + d / 2 < v₂` (when `μ < t`).
- Mean-MAD two-point reduction (`thm:reduction_2pt_mad`): under `IsAssPsi t ψ_u ψ_l` and
  `IsCondMadObjective μ d ψ_u ψ_l`, solving `fractionalObjective ψ_u ψ_l` over `madAmbiguity μ d`
  reduces to optimizing `twoPointRatio μ ψ_u ψ_l` over two-point laws with `v₁ < μ - d / 2` and
  `μ + d / 2 < v₂`.

## Main declarations

- `Papers.arxiv_2409_17962.madTwoPointRight_gt`,
  `Papers.arxiv_2409_17962.twoPointDispersion_mad_madTwoPointRight`,
  `Papers.arxiv_2409_17962.twoPointLaw_madTwoPointRight_mem`,
  `Papers.arxiv_2409_17962.madTwoPointRight_eq_of_eq`,
  `Papers.arxiv_2409_17962.madTwoPointRight_strictMonoOn`,
  `Papers.arxiv_2409_17962.tendsto_madTwoPointRight_nhdsLT`,
  `Papers.arxiv_2409_17962.tendsto_madTwoPointRight_atBot`
- `Papers.arxiv_2409_17962.mad_cond_means_dichotomy`
- `Papers.arxiv_2409_17962.exists_twoPoint_mad_ge_fractionalObjective`,
  `Papers.arxiv_2409_17962.sSup_fractionalObjective_mad_eq_sSup_twoPointRatio`,
  `Papers.arxiv_2409_17962.thm_reduction_2pt_mad_erratum_counterexample`

## Source correspondence

- `TwoPointReduction.tex`:
  - Proposition `\ref{prop:two_point_mad}` (`L201`): `madTwoPointRight_gt`,
    `twoPointLaw_madTwoPointRight_mem`, `madTwoPointRight_strictMonoOn`,
    `tendsto_madTwoPointRight_nhdsLT`
  - Theorem `\ref{thm:reduction_2pt_mad}` (`L152-155, L224-234`):
    `exists_twoPoint_mad_ge_fractionalObjective`,
    `sSup_fractionalObjective_mad_eq_sSup_twoPointRatio`,
    `thm_reduction_2pt_mad_erratum_counterexample`

## Formalization Notes

1. `TwoPointReduction.tex:152-155, 224-234` (`\ref{thm:reduction_2pt_mad}`): the reduction step
   in lines 152-155 requires `ψ_u ≥ 0` (with `ψ_l > 0`) or `ψ_l` affine on each of `(-∞, t)`
   and `[t, ∞)` (along with `0 < d`, positive denominators, and `BddAbove` for `sSup`). Without
   `h_sign`, Theorem `\ref{thm:reduction_2pt_mad}` fails under all standing and explicit
   hypotheses, as refuted in `thm_reduction_2pt_mad_erratum_counterexample` and repaired via
   `h_sign` in `exists_twoPoint_mad_ge_fractionalObjective` and
   `sSup_fractionalObjective_mad_eq_sSup_twoPointRatio`.
2. Typographical notes: `TwoPointReduction.tex:214` prints `1 - s / (d(μ - v₁))` where
   `1 - d / (2(μ - v₁))` from `\eqref{eq:madsolution}` is used, and `TwoPointReduction.tex:223`
   prints `w₁v₁ + w₂v₂ = d` where `w₁(μ - v₁) + w₂(v₂ - μ) = d` is meant.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2409_17962

/-! ### Proposition 2.5 (`prop:two_point_mad`): Explicit MAD two-point curve -/

private lemma convexOn_abs_sub (μ : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x - μ|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hlin : a * x + b * y - μ = a * (x - μ) + b * (y - μ) := by
    calc a * x + b * y - μ
        = a * x + b * y - (a + b) * μ := by rw [hab, one_mul]
      _ = a * (x - μ) + b * (y - μ) := by ring
  rw [hlin]
  exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

/-- Closed-form two-point MAD dispersion formula for `v₁ ≤ μ ≤ v₂` with `v₁ < v₂`. -/
theorem twoPointDispersion_mad_eq {μ v₁ v₂ : ℝ} (hv₁ : v₁ ≤ μ) (hv₂ : μ ≤ v₂) (h₁₂ : v₁ < v₂) :
    twoPointDispersion μ (fun x ↦ |x - μ|) v₁ v₂ =
      2 * (v₂ - μ) * (μ - v₁) / (v₂ - v₁) := by
  have hne : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr h₁₂.ne'
  rw [twoPointDispersion_apply, twoPointWeight₁_apply, twoPointWeight₂_apply,
    abs_of_nonpos (sub_nonpos.mpr hv₁), neg_sub, abs_of_nonneg (sub_nonneg.mpr hv₂)]
  field_simp [hne]
  ring

/-- Strict monotonicity in `v₂` of two-point MAD dispersion on `(μ, ∞)` for `v₁ < μ`. -/
theorem twoPointDispersion_mad_strictMonoOn_right {μ v₁ : ℝ} (hv₁ : v₁ < μ) :
    StrictMonoOn (fun v₂ ↦ twoPointDispersion μ (fun x ↦ |x - μ|) v₁ v₂) (Set.Ioi μ) := by
  intro u hu w hw huw
  have hu' : μ < u := hu
  have hw' : μ < w := hw
  dsimp only
  rw [twoPointDispersion_mad_eq hv₁.le hu'.le (hv₁.trans hu'),
    twoPointDispersion_mad_eq hv₁.le hw'.le (hv₁.trans hw')]
  have huv₁ : 0 < u - v₁ := sub_pos.mpr (hv₁.trans hu')
  have hwv₁ : 0 < w - v₁ := sub_pos.mpr (hv₁.trans hw')
  rw [div_lt_div_iff₀ huv₁ hwv₁]
  have hsub : 0 < (μ - v₁) ^ 2 * (w - u) :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hv₁)) (sub_pos.mpr huw)
  linarith

/-- Strict antitonicity in `v₁` of two-point MAD dispersion on `(-∞, μ)` for `μ < v₂`. -/
theorem twoPointDispersion_mad_strictAntiOn_left {μ v₂ : ℝ} (hv₂ : μ < v₂) :
    StrictAntiOn (fun v₁ ↦ twoPointDispersion μ (fun x ↦ |x - μ|) v₁ v₂) (Set.Iio μ) := by
  intro u hu w hw huw
  have hu' : u < μ := hu
  have hw' : w < μ := hw
  dsimp only
  rw [twoPointDispersion_mad_eq hu'.le hv₂.le (hu'.trans hv₂),
    twoPointDispersion_mad_eq hw'.le hv₂.le (hw'.trans hv₂)]
  have hvu : 0 < v₂ - u := sub_pos.mpr (hu'.trans hv₂)
  have hvw : 0 < v₂ - w := sub_pos.mpr (hw'.trans hv₂)
  rw [div_lt_div_iff₀ hvw hvu]
  have hsub : 0 < (v₂ - μ) ^ 2 * (w - u) :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hv₂)) (sub_pos.mpr huw)
  linarith

/-- Strict lower bound `μ + d / 2 < madTwoPointRight μ d v₁` for `0 < d` and `v₁ < μ - d / 2`.
-/
theorem madTwoPointRight_gt {μ d v₁ : ℝ} (hd : 0 < d) (hv₁ : v₁ < μ - d / 2) :
    μ + d / 2 < madTwoPointRight μ d v₁ := by
  have hden : 0 < 4 * μ - 4 * v₁ - 2 * d := by linarith
  rw [madTwoPointRight_apply]
  exact lt_add_of_pos_right _ (div_pos (sq_pos_of_pos hd) hden)

/-- Ordering `v₁ < μ < madTwoPointRight μ d v₁` for `0 < d` and `v₁ < μ - d / 2`. -/
theorem madTwoPointRight_gt_mu {μ d v₁ : ℝ} (hd : 0 < d) (hv₁ : v₁ < μ - d / 2) :
    μ < madTwoPointRight μ d v₁ := by
  linarith [madTwoPointRight_gt hd hv₁]

/-- Positivity and upper bound of `madTwoPointWeight₁` and `madTwoPointWeight₂` for `0 < d`
and `v₁ < μ - d / 2`. -/
theorem madTwoPointWeight_pos {μ d v₁ : ℝ} (hd : 0 < d) (hv₁ : v₁ < μ - d / 2) :
    0 < madTwoPointWeight₁ μ d v₁ ∧ madTwoPointWeight₁ μ d v₁ < 1 ∧
      0 < madTwoPointWeight₂ μ d v₁ ∧
      madTwoPointWeight₁ μ d v₁ + madTwoPointWeight₂ μ d v₁ = 1 := by
  have hμ : 0 < μ - v₁ := by linarith
  have hw₁_pos : 0 < madTwoPointWeight₁ μ d v₁ := by
    rw [madTwoPointWeight₁_apply]
    exact div_pos hd (by linarith)
  have hw₁_lt : madTwoPointWeight₁ μ d v₁ < 1 := by
    rw [madTwoPointWeight₁_apply, div_lt_one (by linarith)]
    linarith
  have hw₂_pos : 0 < madTwoPointWeight₂ μ d v₁ := by
    rw [madTwoPointWeight₂_apply]
    rw [madTwoPointWeight₁_apply] at hw₁_lt
    linarith
  have hsum : madTwoPointWeight₁ μ d v₁ + madTwoPointWeight₂ μ d v₁ = 1 := by
    rw [madTwoPointWeight₁_apply, madTwoPointWeight₂_apply]
    ring
  exact ⟨hw₁_pos, hw₁_lt, hw₂_pos, hsum⟩

/-- Identification `twoPointWeight₁ μ v₁ (madTwoPointRight μ d v₁) = madTwoPointWeight₁ μ d v₁`. -/
theorem twoPointWeight₁_madTwoPointRight {μ d v₁ : ℝ} (hd : 0 < d) (hv₁ : v₁ < μ - d / 2) :
    twoPointWeight₁ μ v₁ (madTwoPointRight μ d v₁) = madTwoPointWeight₁ μ d v₁ := by
  have h2 : 2 * (μ - v₁) - d ≠ 0 := by linarith
  have hμv : μ - v₁ ≠ 0 := by linarith
  have hv₂_sub_μ : madTwoPointRight μ d v₁ - μ = d * (μ - v₁) / (2 * (μ - v₁) - d) := by
    rw [madTwoPointRight_apply, show 4 * μ - 4 * v₁ - 2 * d = 2 * (2 * (μ - v₁) - d) by ring]
    field_simp [h2]
    ring
  have hv₂_sub_v₁ : madTwoPointRight μ d v₁ - v₁ = 2 * (μ - v₁) ^ 2 / (2 * (μ - v₁) - d) := by
    rw [madTwoPointRight_apply, show 4 * μ - 4 * v₁ - 2 * d = 2 * (2 * (μ - v₁) - d) by ring]
    field_simp [h2]
    ring
  rw [twoPointWeight₁_apply, hv₂_sub_μ, hv₂_sub_v₁, div_div_div_cancel_right₀ h2,
    madTwoPointWeight₁_apply]
  field_simp [hμv]

/-- Identification `twoPointWeight₂ μ v₁ (madTwoPointRight μ d v₁) = madTwoPointWeight₂ μ d v₁`. -/
theorem twoPointWeight₂_madTwoPointRight {μ d v₁ : ℝ} (hd : 0 < d) (hv₁ : v₁ < μ - d / 2) :
    twoPointWeight₂ μ v₁ (madTwoPointRight μ d v₁) = madTwoPointWeight₂ μ d v₁ := by
  have h12 : v₁ < madTwoPointRight μ d v₁ := by linarith [madTwoPointRight_gt_mu hd hv₁]
  rw [← one_sub_twoPointWeight₁ h12.ne, twoPointWeight₁_madTwoPointRight hd hv₁,
    madTwoPointWeight₁_apply, madTwoPointWeight₂_apply]

/-- Closed-form verification that `(v₁, madTwoPointRight μ d v₁)` achieves MAD equal to `d`. -/
theorem twoPointDispersion_mad_madTwoPointRight {μ d v₁ : ℝ} (hd : 0 < d)
    (hv₁ : v₁ < μ - d / 2) :
    twoPointDispersion μ (fun x ↦ |x - μ|) v₁ (madTwoPointRight μ d v₁) = d := by
  have hv₁_lt : v₁ < μ := by linarith
  have hv₂_gt : μ < madTwoPointRight μ d v₁ := madTwoPointRight_gt_mu hd hv₁
  have h2 : 2 * (μ - v₁) - d ≠ 0 := by linarith
  rw [twoPointDispersion_apply, twoPointWeight₁_madTwoPointRight hd hv₁,
    twoPointWeight₂_madTwoPointRight hd hv₁, madTwoPointWeight₁_apply, madTwoPointWeight₂_apply,
    abs_of_nonpos (sub_nonpos.mpr hv₁_lt.le), neg_sub, abs_of_nonneg (sub_nonneg.mpr hv₂_gt.le),
    madTwoPointRight_apply, show 4 * μ - 4 * v₁ - 2 * d = 2 * (2 * (μ - v₁) - d) by ring]
  field_simp [h2, (sub_pos.mpr hv₁_lt).ne']
  ring

/-- **Proposition 2.5 (`prop:two_point_mad`, feasibility)**: for `0 < d` and `v₁ < μ - d / 2`,
`twoPointLaw μ v₁ (madTwoPointRight μ d v₁)` belongs to `madAmbiguity μ d`. -/
theorem twoPointLaw_madTwoPointRight_mem {μ d v₁ : ℝ} (hd : 0 < d) (hv₁ : v₁ < μ - d / 2) :
    twoPointLaw μ v₁ (madTwoPointRight μ d v₁) ∈ madAmbiguity μ d := by
  have hv₁_lt : v₁ < μ := by linarith
  have hv₂_gt : μ < madTwoPointRight μ d v₁ := madTwoPointRight_gt_mu hd hv₁
  rw [madAmbiguity_def,
    twoPointLaw_mem_meanDispersionAmbiguity_iff hv₁_lt.le hv₂_gt.le (hv₁_lt.trans hv₂_gt)]
  exact twoPointDispersion_mad_madTwoPointRight hd hv₁

/-- Uniqueness of the MAD two-point curve: any two-point solution `(v₁, v₂)` with `v₁ < μ < v₂`
and dispersion `d > 0` automatically satisfies `v₁ < μ - d / 2`, `μ + d / 2 < v₂`, and
`v₂ = madTwoPointRight μ d v₁`. -/
theorem madTwoPointRight_eq_of_eq {μ d v₁ v₂ : ℝ} (hd : 0 < d) (hv₁ : v₁ < μ) (hv₂ : μ < v₂)
    (hdisp : twoPointDispersion μ (fun x ↦ |x - μ|) v₁ v₂ = d) :
    v₁ < μ - d / 2 ∧ μ + d / 2 < v₂ ∧ v₂ = madTwoPointRight μ d v₁ := by
  rw [twoPointDispersion_mad_eq hv₁.le hv₂.le (hv₁.trans hv₂)] at hdisp
  have h12 : 0 < v₂ - v₁ := sub_pos.mpr (hv₁.trans hv₂)
  have hcross : 2 * (v₂ - μ) * (μ - v₁) = d * (v₂ - v₁) := (div_eq_iff h12.ne').mp hdisp
  have hfac₁ : (2 * (μ - v₁) - d) * (v₂ - μ) = d * (μ - v₁) := by linarith
  have hfac₂ : (2 * (v₂ - μ) - d) * (μ - v₁) = d * (v₂ - μ) := by linarith
  have hpos₁ : 0 < 2 * (μ - v₁) - d := by
    have hrhs : 0 < d * (μ - v₁) := mul_pos hd (sub_pos.mpr hv₁)
    by_contra hle
    push Not at hle
    have := mul_nonpos_of_nonpos_of_nonneg hle (sub_pos.mpr hv₂).le
    linarith
  have hpos₂ : 0 < 2 * (v₂ - μ) - d := by
    have hrhs : 0 < d * (v₂ - μ) := mul_pos hd (sub_pos.mpr hv₂)
    by_contra hle
    push Not at hle
    have := mul_nonpos_of_nonpos_of_nonneg hle (sub_pos.mpr hv₁).le
    linarith
  refine ⟨by linarith, by linarith, ?_⟩
  rw [madTwoPointRight_apply, show 4 * μ - 4 * v₁ - 2 * d = 2 * (2 * (μ - v₁) - d) by ring,
    eq_comm]
  calc μ + d / 2 + d ^ 2 / (2 * (2 * (μ - v₁) - d))
      = μ + d * (μ - v₁) / (2 * (μ - v₁) - d) := by
          field_simp [hpos₁.ne']
          ring
    _ = v₂ := by
          rw [← hfac₁, mul_div_cancel_left₀ _ hpos₁.ne']
          ring

/-- **Proposition 2.5 (`prop:two_point_mad`, strict monotonicity)**: for `0 < d`,
`v₁ ↦ madTwoPointRight μ d v₁` is strictly increasing on `(-∞, μ - d / 2)`. -/
theorem madTwoPointRight_strictMonoOn {μ d : ℝ} (hd : 0 < d) :
    StrictMonoOn (madTwoPointRight μ d) (Set.Iio (μ - d / 2)) := by
  intro a ha b hb hab
  have ha' : a < μ - d / 2 := ha
  have hb' : b < μ - d / 2 := hb
  simp only [madTwoPointRight_apply]
  have hden_a : 0 < 4 * μ - 4 * a - 2 * d := by linarith
  have hden_b : 0 < 4 * μ - 4 * b - 2 * d := by linarith
  have hlt_den : 4 * μ - 4 * b - 2 * d < 4 * μ - 4 * a - 2 * d := by linarith
  linarith [div_lt_div_of_pos_left (sq_pos_of_pos hd) hden_b hlt_den]

/-- **Proposition 2.5 (`prop:two_point_mad`, divergence at boundary)**: for `0 < d`,
`madTwoPointRight μ d v₁ → ∞` as `v₁ → (μ - d / 2)⁻`. -/
theorem tendsto_madTwoPointRight_nhdsLT {μ d : ℝ} (hd : 0 < d) :
    Tendsto (madTwoPointRight μ d) (𝓝[<] (μ - d / 2)) atTop := by
  rw [tendsto_atTop]
  intro R
  let R' := max 1 (R - (μ + d / 2))
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let ε := d ^ 2 / (4 * R')
  have hε : 0 < ε := div_pos (sq_pos_of_pos hd) (mul_pos (by norm_num) hR')
  have h_ev : ∀ᶠ v₁ in 𝓝[<] (μ - d / 2), μ - d / 2 - ε < v₁ :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
  filter_upwards [h_ev, self_mem_nhdsWithin] with v₁ hv₁_lo hv₁_hi
  have hv₁' : v₁ < μ - d / 2 := hv₁_hi
  have hden : 0 < 4 * μ - 4 * v₁ - 2 * d := by linarith
  have hden_lt : 4 * μ - 4 * v₁ - 2 * d < d ^ 2 / R' := by
    have heq : 4 * ε = d ^ 2 / R' := by dsimp [ε]; ring
    linarith
  have hdiv_gt : R' < d ^ 2 / (4 * μ - 4 * v₁ - 2 * d) :=
    (lt_div_iff₀ hden).mpr (by
      have hmul := mul_lt_mul_of_pos_left hden_lt hR'
      rw [mul_div_cancel₀ _ hR'.ne'] at hmul
      linarith)
  rw [madTwoPointRight_apply]
  linarith [le_max_right (1 : ℝ) (R - (μ + d / 2))]

/-- Asymptotic boundary limit as `v₁ → -∞`: `madTwoPointRight μ d v₁ → μ + d / 2`. -/
theorem tendsto_madTwoPointRight_atBot {μ d : ℝ} :
    Tendsto (madTwoPointRight μ d) atBot (𝓝 (μ + d / 2)) := by
  have hden : Tendsto (fun v₁ : ℝ ↦ 4 * μ - 4 * v₁ - 2 * d) atBot atTop := by
    rw [tendsto_atTop]
    intro B
    rw [eventually_atBot]
    refine ⟨(4 * μ - 2 * d - B) / 4, fun v₁ hv₁ ↦ ?_⟩
    linarith
  have h0 : Tendsto (fun v₁ : ℝ ↦ d ^ 2 / (4 * μ - 4 * v₁ - 2 * d)) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have heq : madTwoPointRight μ d = fun v₁ ↦ (μ + d / 2) + d ^ 2 / (4 * μ - 4 * v₁ - 2 * d) := by
    ext v₁
    exact madTwoPointRight_apply μ d v₁
  rw [heq]
  simpa only [add_zero] using (tendsto_const_nhds (x := μ + d / 2)).add h0

/-! ### Conditional-mean dichotomy and Theorem 2.6 (`thm:reduction_2pt_mad`) -/

private lemma cond_integral_mad_eq {P : Measure ℝ} {s : Set ℝ} {f : ℝ → ℝ} :
    ∫ x, f x ∂P[|s] = (P.real s)⁻¹ * ∫ x in s, f x ∂P := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
  congr 1
  rw [ENNReal.toReal_inv, measureReal_def]

private lemma integrable_cond_mad {P : Measure ℝ} {s : Set ℝ} (hs_pos : P s ≠ 0) {f : ℝ → ℝ}
    (hf : Integrable f P) : Integrable f P[|s] := by
  rw [ProbabilityTheory.cond]
  exact hf.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hs_pos)

private lemma integral_mem_real_mad {s : Set ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]
    (hs : Convex ℝ s) (h_ae : ∀ᵐ x ∂P, x ∈ s) (hid : Integrable id P) : (∫ x, x ∂P) ∈ s := by
  have hid' : Integrable (fun x : ℝ ↦ x) P := hid
  set μ := ∫ x, x ∂P; by_contra hμ
  have hsplit : (∀ x ∈ s, x < μ) ∨ (∀ x ∈ s, μ < x) := by
    by_contra h; push Not at h; obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := h
    exact hμ (hs.ordConnected.out hb ha ⟨hb', ha'⟩)
  have hpos : ∀ {f : ℝ → ℝ}, Integrable f P → (∀ᵐ x ∂P, 0 < f x) → 0 < ∫ x, f x ∂P := fun hf h0 ↦
    lt_of_le_of_ne (integral_nonneg_of_ae (h0.mono fun _ h ↦ h.le)) fun h ↦ by
      have h0' := (integral_eq_zero_iff_of_nonneg_ae (h0.mono fun _ h ↦ h.le) hf).mp h.symm
      obtain ⟨x, hx1, hx2⟩ := (h0.and h0').exists; exact hx1.ne' hx2
  rcases hsplit with hlt | hgt
  · linarith [hpos (f := fun x ↦ μ - x) ((integrable_const μ).sub hid')
        (h_ae.mono fun x hx ↦ sub_pos.mpr (hlt x hx)),
      show ∫ x, (μ - x) ∂P = 0 by rw [integral_sub (integrable_const μ) hid', integral_const,
        probReal_univ, smul_eq_mul, one_mul, sub_self]]
  · linarith [hpos (f := fun x ↦ x - μ) (hid'.sub (integrable_const μ))
        (h_ae.mono fun x hx ↦ sub_pos.mpr (hgt x hx)),
      show ∫ x, (x - μ) ∂P = 0 by rw [integral_sub hid' (integrable_const μ), integral_const,
        probReal_univ, smul_eq_mul, one_mul, sub_self]]

/-- Conditional-mean dichotomy for `madAmbiguity μ d`: whenever `P ∈ madAmbiguity μ d` puts
positive probability mass on both `(-∞, t)` and `[t, ∞)`, either `E[X | X < t] < μ - d / 2`
(always true when `t ≤ μ`) or `μ + d / 2 < E[X | X ≥ t]` (always true when `μ < t`). -/
theorem mad_cond_means_dichotomy {t μ d : ℝ} {P : Measure ℝ} (hP : P ∈ madAmbiguity μ d)
    (hw₁ : 0 < P.real (Set.Iio t)) (hw₂ : 0 < P.real (Set.Ici t)) :
    (∫ x, x ∂P[|Set.Iio t]) < μ - d / 2 ∨ μ + d / 2 < ∫ x, x ∂P[|Set.Ici t] := by
  rw [mem_madAmbiguity_iff] at hP
  rcases hP with ⟨hprob, hid, hmean, habs_int, habs_eq⟩
  have hid' : Integrable (fun x : ℝ ↦ x) P := hid
  have hP₁_ne : P (Set.Iio t) ≠ 0 := fun h ↦ by simp [measureReal_def, h] at hw₁
  have hP₂_ne : P (Set.Ici t) ≠ 0 := fun h ↦ by simp [measureReal_def, h] at hw₂
  have _ : IsProbabilityMeasure P[|Set.Iio t] := cond_isProbabilityMeasure hP₁_ne
  have _ : IsProbabilityMeasure P[|Set.Ici t] := cond_isProbabilityMeasure hP₂_ne
  set w₁ := P.real (Set.Iio t)
  set w₂ := P.real (Set.Ici t)
  set v₁ := ∫ x, x ∂P[|Set.Iio t]
  set v₂ := ∫ x, x ∂P[|Set.Ici t]
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
    ring
  have h_decomp : ∀ f : ℝ → ℝ, Integrable f P →
      ∫ x, f x ∂P = w₁ * (∫ x, f x ∂P[|Set.Iio t]) + w₂ * (∫ x, f x ∂P[|Set.Ici t]) := by
    intro f hf
    rw [cond_integral_mad_eq, cond_integral_mad_eq, mul_inv_cancel_left₀ hw₁.ne',
      mul_inv_cancel_left₀ hw₂.ne', ← compl_Iio, integral_add_compl measurableSet_Iio hf]
  have h_mem₁ : ∀ᵐ x ∂P[|Set.Iio t], x ∈ Set.Iio t := ae_cond_mem measurableSet_Iio
  have h_mem₂ : ∀ᵐ x ∂P[|Set.Ici t], x ∈ Set.Ici t := ae_cond_mem measurableSet_Ici
  have hv₁_lt : v₁ < t :=
    integral_mem_real_mad (convex_Iio t) h_mem₁ (integrable_cond_mad hP₁_ne hid)
  have hv₂_ge : t ≤ v₂ :=
    integral_mem_real_mad (convex_Ici t) h_mem₂ (integrable_cond_mad hP₂_ne hid)
  have hlin_int : Integrable (fun x ↦ x - μ) P := hid'.sub (integrable_const μ)
  have hlin_eq : ∫ x, (x - μ) ∂P = 0 := by
    rw [integral_sub hid' (integrable_const μ), integral_const, probReal_univ, smul_eq_mul,
      one_mul, hmean, sub_self]
  rcases le_or_gt t μ with htμ | hμt
  · left
    let g : ℝ → ℝ := fun x ↦ max (μ - x) 0
    have hg_eq : g = fun x ↦ (|x - μ| - (x - μ)) / 2 := by
      ext x
      rcases le_total x μ with hx | hx
      · simp only [g, abs_of_nonpos (sub_nonpos.mpr hx), neg_sub,
          max_eq_left (sub_nonneg.mpr hx)]
        ring
      · simp only [g, abs_of_nonneg (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx)]
        ring
    have hg_int : Integrable g P := by
      rw [hg_eq]
      exact (habs_int.sub hlin_int).div_const 2
    have hg_tot : ∫ x, g x ∂P = d / 2 := by
      rw [hg_eq, integral_div, integral_sub habs_int hlin_int, habs_eq, hlin_eq, sub_zero]
    have hg_left : ∫ x, g x ∂P[|Set.Iio t] = μ - v₁ := by
      have hae : g =ᵐ[P[|Set.Iio t]] fun x ↦ μ - x :=
        h_mem₁.mono fun x (hx : x < t) ↦ max_eq_left (by linarith)
      have hid₁ : Integrable (fun x : ℝ ↦ x) P[|Set.Iio t] := integrable_cond_mad hP₁_ne hid
      rw [integral_congr_ae hae, integral_sub (integrable_const μ) hid₁, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    have hg_right : ∫ x, g x ∂P[|Set.Ici t] ≤ μ - t := by
      have hae : g ≤ᵐ[P[|Set.Ici t]] fun _ ↦ μ - t :=
        h_mem₂.mono fun x (hx : t ≤ x) ↦ max_le (by linarith) (by linarith)
      exact (integral_mono_ae (integrable_cond_mad hP₂_ne hg_int)
        (integrable_const _) hae).trans_eq
        (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
    have hlt_right : w₂ * (μ - t) < w₂ * (μ - v₁) :=
      mul_lt_mul_of_pos_left (by linarith) hw₂
    have hineq : d / 2 ≤ w₁ * (μ - v₁) + w₂ * (μ - t) := by
      rw [← hg_tot, h_decomp g hg_int, hg_left]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hg_right hw₂.le)
    have hsum_eq : w₁ * (μ - v₁) + w₂ * (μ - v₁) = μ - v₁ := by
      calc w₁ * (μ - v₁) + w₂ * (μ - v₁) = (w₁ + w₂) * (μ - v₁) := by ring
        _ = μ - v₁ := by rw [hw_sum, one_mul]
    linarith
  · right
    let g : ℝ → ℝ := fun x ↦ max (x - μ) 0
    have hg_eq : g = fun x ↦ (|x - μ| + (x - μ)) / 2 := by
      ext x
      rcases le_total x μ with hx | hx
      · simp only [g, abs_of_nonpos (sub_nonpos.mpr hx), neg_sub,
          max_eq_right (sub_nonpos.mpr hx)]
        ring
      · simp only [g, abs_of_nonneg (sub_nonneg.mpr hx), max_eq_left (sub_nonneg.mpr hx)]
        ring
    have hg_int : Integrable g P := by
      rw [hg_eq]
      exact (habs_int.add hlin_int).div_const 2
    have hg_tot : ∫ x, g x ∂P = d / 2 := by
      rw [hg_eq, integral_div, integral_add habs_int hlin_int, habs_eq, hlin_eq, add_zero]
    have hg_right : ∫ x, g x ∂P[|Set.Ici t] = v₂ - μ := by
      have hae : g =ᵐ[P[|Set.Ici t]] fun x ↦ x - μ :=
        h_mem₂.mono fun x (hx : t ≤ x) ↦ max_eq_left (by linarith)
      have hid₂ : Integrable (fun x : ℝ ↦ x) P[|Set.Ici t] := integrable_cond_mad hP₂_ne hid
      rw [integral_congr_ae hae, integral_sub hid₂ (integrable_const μ), integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    have hg_left : ∫ x, g x ∂P[|Set.Iio t] < t - μ := by
      have hg₁_int : Integrable g P[|Set.Iio t] := integrable_cond_mad hP₁_ne hg_int
      have hdiff_int : Integrable (fun x ↦ (t - μ) - g x) P[|Set.Iio t] :=
        (integrable_const _).sub hg₁_int
      have hnn : 0 ≤ᵐ[P[|Set.Iio t]] fun x ↦ (t - μ) - g x :=
        h_mem₁.mono fun x (hx : x < t) ↦ sub_nonneg.mpr (max_le (by linarith) (by linarith))
      have hint_nn : 0 ≤ ∫ x, ((t - μ) - g x) ∂P[|Set.Iio t] := integral_nonneg_of_ae hnn
      have hint_pos : 0 < ∫ x, ((t - μ) - g x) ∂P[|Set.Iio t] := by
        rcases eq_or_lt_of_le hint_nn with hzero | hpos
        · exfalso
          have h_ae_zero := (integral_eq_zero_iff_of_nonneg_ae hnn hdiff_int).mp hzero.symm
          obtain ⟨x, hx_mem, hx_eq⟩ := (h_mem₁.and h_ae_zero).exists
          have hx_lt : x < t := hx_mem
          have hmax_lt : g x < t - μ := max_lt (by linarith) (by linarith)
          change (t - μ) - g x = 0 at hx_eq
          linarith
        · exact hpos
      rw [integral_sub (integrable_const _) hg₁_int, integral_const, probReal_univ, smul_eq_mul,
        one_mul] at hint_pos
      linarith
    have hlt_left : w₁ * (∫ x, g x ∂P[|Set.Iio t]) < w₁ * (v₂ - μ) :=
      mul_lt_mul_of_pos_left (hg_left.trans_le (by linarith)) hw₁
    have hsum_eq : w₁ * (v₂ - μ) + w₂ * (v₂ - μ) = v₂ - μ := by
      calc w₁ * (v₂ - μ) + w₂ * (v₂ - μ) = (w₁ + w₂) * (v₂ - μ) := by ring
        _ = v₂ - μ := by rw [hw_sum, one_mul]
    rw [← hg_tot, h_decomp g hg_int, hg_right]
    linarith

private def madTwoPointLeft (μ d v₂ : ℝ) : ℝ :=
  μ - d / 2 - d ^ 2 / (4 * v₂ - 4 * μ - 2 * d)

private lemma madTwoPointLeft_lt {μ d v₂ : ℝ} (hd : 0 < d) (hv₂ : μ + d / 2 < v₂) :
    madTwoPointLeft μ d v₂ < μ - d / 2 := by
  have hden : 0 < 4 * v₂ - 4 * μ - 2 * d := by linarith
  rw [madTwoPointLeft]
  exact sub_lt_self _ (div_pos (sq_pos_of_pos hd) hden)

private lemma twoPointDispersion_mad_madTwoPointLeft {μ d v₂ : ℝ} (hd : 0 < d)
    (hv₂ : μ + d / 2 < v₂) :
    twoPointDispersion μ (fun x ↦ |x - μ|) (madTwoPointLeft μ d v₂) v₂ = d := by
  have hv₁_lt : madTwoPointLeft μ d v₂ < μ := by linarith [madTwoPointLeft_lt hd hv₂]
  have hv₂_gt : μ < v₂ := by linarith
  have h2 : 2 * (v₂ - μ) - d ≠ 0 := by linarith
  have hv₂0 : v₂ - μ ≠ 0 := by linarith
  have h12 : madTwoPointLeft μ d v₂ < v₂ := hv₁_lt.trans hv₂_gt
  have hv_diff : v₂ - madTwoPointLeft μ d v₂ = 2 * (v₂ - μ) ^ 2 / (2 * (v₂ - μ) - d) := by
    rw [madTwoPointLeft, show 4 * v₂ - 4 * μ - 2 * d = 2 * (2 * (v₂ - μ) - d) by ring]
    field_simp [h2]
    ring
  have hμ_sub : μ - madTwoPointLeft μ d v₂ = d * (v₂ - μ) / (2 * (v₂ - μ) - d) := by
    rw [madTwoPointLeft, show 4 * v₂ - 4 * μ - 2 * d = 2 * (2 * (v₂ - μ) - d) by ring]
    field_simp [h2]
    ring
  rw [twoPointDispersion_mad_eq hv₁_lt.le hv₂_gt.le h12, hμ_sub, hv_diff]
  field_simp [h2, hv₂0]

/-- **Theorem 2.6 (`thm:reduction_2pt_mad`, reduction bound)**: under `IsAssPsi t ψ_u ψ_l`,
`0 < d`, `IsCondMadObjective μ d ψ_u ψ_l`, and the sign/denominator regularity on `(ψ_u, ψ_l)`,
every feasible distribution `P ∈ madAmbiguity μ d` has objective dominated by an explicit
two-point distribution in `madAmbiguity μ d` with `v₁ < μ - d / 2` and `μ + d / 2 < v₂`. -/
theorem exists_twoPoint_mad_ge_fractionalObjective {t μ d : ℝ} {ψ_u ψ_l : ℝ → ℝ}
    (hψ : IsAssPsi t ψ_u ψ_l) (hd : 0 < d) (hcond : IsCondMadObjective μ d ψ_u ψ_l)
    (h_sign : (∀ x, 0 ≤ ψ_u x ∧ 0 < ψ_l x) ∨
      (∃ a₁ b₁ a₂ b₂, (∀ x < t, ψ_l x = a₁ * x + b₁) ∧ (∀ x ≥ t, ψ_l x = a₂ * x + b₂)))
    {P : Measure ℝ} (hP : P ∈ madAmbiguity μ d)
    (hu_int : Integrable ψ_u P) (hl_int : Integrable ψ_l P) (hl_pos : 0 < ∫ x, ψ_l x ∂P) :
    ∃ v₁ < μ - d / 2, ∃ v₂ > μ + d / 2,
      twoPointDispersion μ (fun x ↦ |x - μ|) v₁ v₂ = d ∧
      fractionalObjective ψ_u ψ_l P ≤ twoPointRatio μ ψ_u ψ_l v₁ v₂ := by
  have hP' := hP
  rw [mem_madAmbiguity_iff] at hP'
  rcases hP' with ⟨hprob, hid, hmean, habs_int, hmad_d⟩
  rw [IsCondMadObjective_def] at hcond
  by_cases hzero : P.real (Set.Iio t) = 0 ∨ P.real (Set.Ici t) = 0
  · obtain ⟨hfrac_le, hcu, hcl, hlμ⟩ := jensen_boundary_zero_weight hψ h_sign hprob hid hmean
      hu_int hl_int hl_pos (φ := fun x ↦ |x - μ|) (s := d) (by simpa using hd) hmad_d hzero
    refine ⟨μ - d, by linarith, madTwoPointRight μ d (μ - d),
      madTwoPointRight_gt hd (by linarith),
      twoPointDispersion_mad_madTwoPointRight hd (by linarith), ?_⟩
    exact hfrac_le.trans (ratio_mu_le_twoPointRatio_of_monotone (by linarith)
      (madTwoPointRight_gt_mu hd (by linarith)) (hcond.1 (μ - d) (by linarith)) hcu hcl hlμ.ne')
  · push Not at hzero
    have hw₁_pos : 0 < P.real (Set.Iio t) := lt_of_le_of_ne measureReal_nonneg hzero.1.symm
    have hw₂_pos : 0 < P.real (Set.Ici t) := lt_of_le_of_ne measureReal_nonneg hzero.2.symm
    obtain ⟨_, _, hv₁_mu, hv₂_mu, hdisp_le, hratio_le⟩ := jensen_positive_weights_reduction
      hψ (convexOn_abs_sub μ) h_sign hprob hid hmean hu_int hl_int hl_pos
      habs_int hmad_d hw₁_pos hw₂_pos
    set v₁ := ∫ x, x ∂P[|Set.Iio t]
    set v₂ := ∫ x, x ∂P[|Set.Ici t]
    rcases mad_cond_means_dichotomy hP hw₁_pos hw₂_pos with hv₁_mad | hv₂_mad
    · set v₂' := madTwoPointRight μ d v₁
      have hv₂'_mad : μ + d / 2 < v₂' := madTwoPointRight_gt hd hv₁_mad
      have hv₂'_mu : μ < v₂' := by linarith
      have hdisp_eq : twoPointDispersion μ (fun x ↦ |x - μ|) v₁ v₂' = d :=
        twoPointDispersion_mad_madTwoPointRight hd hv₁_mad
      have hv₂_le_v₂' : v₂ ≤ v₂' := by
        by_contra hlt
        push Not at hlt
        have := twoPointDispersion_mad_strictMonoOn_right hv₁_mu hv₂'_mu hv₂_mu hlt
        linarith
      exact ⟨v₁, hv₁_mad, v₂', hv₂'_mad, hdisp_eq,
        hratio_le.trans (hcond.1 v₁ hv₁_mad hv₂_mu hv₂'_mu hv₂_le_v₂')⟩
    · set v₁' := madTwoPointLeft μ d v₂
      have hv₁'_mad : v₁' < μ - d / 2 := madTwoPointLeft_lt hd hv₂_mad
      have hv₁'_mu : v₁' < μ := by linarith
      have hdisp_eq : twoPointDispersion μ (fun x ↦ |x - μ|) v₁' v₂ = d :=
        twoPointDispersion_mad_madTwoPointLeft hd hv₂_mad
      have hv₁'_le_v₁ : v₁' ≤ v₁ := by
        by_contra hlt
        push Not at hlt
        have := twoPointDispersion_mad_strictAntiOn_left hv₂_mu hv₁_mu hv₁'_mu hlt
        linarith
      exact ⟨v₁', hv₁'_mad, v₂, hv₂_mad, hdisp_eq,
        hratio_le.trans (hcond.2 v₂ hv₂_mad hv₁'_mu hv₁_mu hv₁'_le_v₁)⟩

/-- **Theorem 2.6 (`thm:reduction_2pt_mad`, supremum equality)**: when two-point MAD ratios are
bounded above, the supremum of `fractionalObjective ψ_u ψ_l` over admissible measures in
`madAmbiguity μ d` equals the supremum of `twoPointRatio μ ψ_u ψ_l v₁ v₂` over feasible two-point
parameters with `v₁ < μ - d / 2`, `μ + d / 2 < v₂`, and `v₂ = madTwoPointRight μ d v₁`. -/
theorem sSup_fractionalObjective_mad_eq_sSup_twoPointRatio {t μ d : ℝ} {ψ_u ψ_l : ℝ → ℝ}
    (hψ : IsAssPsi t ψ_u ψ_l) (hd : 0 < d) (hcond : IsCondMadObjective μ d ψ_u ψ_l)
    (h_sign : (∀ x, 0 ≤ ψ_u x ∧ 0 < ψ_l x) ∨
      (∃ a₁ b₁ a₂ b₂, (∀ x < t, ψ_l x = a₁ * x + b₁) ∧ (∀ x ≥ t, ψ_l x = a₂ * x + b₂)))
    (h_den : ∀ v₁ < μ - d / 2, ∀ v₂ > μ + d / 2, 0 < twoPointDispersion μ ψ_l v₁ v₂)
    (hbdd : BddAbove {twoPointRatio μ ψ_u ψ_l v₁ v₂ |
      (v₁ : ℝ) (v₂ : ℝ) (_ : v₁ < μ - d / 2) (_ : μ + d / 2 < v₂)
      (_ : twoPointDispersion μ (fun x ↦ |x - μ|) v₁ v₂ = d)}) :
    sSup {fractionalObjective ψ_u ψ_l P |
      (P : Measure ℝ) (_ : P ∈ madAmbiguity μ d)
      (_ : Integrable ψ_u P) (_ : Integrable ψ_l P) (_ : 0 < ∫ x, ψ_l x ∂P)} =
    sSup {twoPointRatio μ ψ_u ψ_l v₁ v₂ |
      (v₁ : ℝ) (v₂ : ℝ) (_ : v₁ < μ - d / 2) (_ : μ + d / 2 < v₂)
      (_ : twoPointDispersion μ (fun x ↦ |x - μ|) v₁ v₂ = d)} := by
  let S₁ := {fractionalObjective ψ_u ψ_l P |
    (P : Measure ℝ) (_ : P ∈ madAmbiguity μ d)
    (_ : Integrable ψ_u P) (_ : Integrable ψ_l P) (_ : 0 < ∫ x, ψ_l x ∂P)}
  let S₂ := {twoPointRatio μ ψ_u ψ_l v₁ v₂ |
    (v₁ : ℝ) (v₂ : ℝ) (_ : v₁ < μ - d / 2) (_ : μ + d / 2 < v₂)
    (_ : twoPointDispersion μ (fun x ↦ |x - μ|) v₁ v₂ = d)}
  have hS₂_ne : S₂.Nonempty := ⟨twoPointRatio μ ψ_u ψ_l (μ - d) (madTwoPointRight μ d (μ - d)),
    μ - d, madTwoPointRight μ d (μ - d), by linarith, madTwoPointRight_gt hd (by linarith),
    twoPointDispersion_mad_madTwoPointRight hd (by linarith), rfl⟩
  have h_le : ∀ x ∈ S₁, ∃ y ∈ S₂, x ≤ y := by
    rintro _ ⟨P, hP, hu, hl, hl_pos, rfl⟩
    obtain ⟨v₁, hv₁, v₂, hv₂, hdisp, hratio⟩ :=
      exists_twoPoint_mad_ge_fractionalObjective hψ hd hcond h_sign hP hu hl hl_pos
    exact ⟨twoPointRatio μ ψ_u ψ_l v₁ v₂, ⟨v₁, v₂, hv₁, hv₂, hdisp, rfl⟩, hratio⟩
  have hS₁_ne : S₁.Nonempty := by
    set v₁ := μ - d
    set v₂ := madTwoPointRight μ d v₁
    have hv₁_mad : v₁ < μ - d / 2 := by linarith
    have hv₂_mad : μ + d / 2 < v₂ := madTwoPointRight_gt hd hv₁_mad
    have hv₁_mu : v₁ < μ := by linarith
    have hv₂_mu : μ < v₂ := by linarith
    have hmem : twoPointLaw μ v₁ v₂ ∈ madAmbiguity μ d :=
      twoPointLaw_madTwoPointRight_mem hd hv₁_mad
    have hu := integrable_twoPointLaw μ v₁ v₂ ψ_u
    have hl := integrable_twoPointLaw μ v₁ v₂ ψ_l
    have hl_pos : 0 < ∫ x, ψ_l x ∂twoPointLaw μ v₁ v₂ := by
      rw [integral_twoPointLaw_real hv₁_mu.le hv₂_mu.le (hv₁_mu.trans hv₂_mu)]
      simpa only [twoPointDispersion_apply] using h_den v₁ hv₁_mad v₂ hv₂_mad
    exact ⟨fractionalObjective ψ_u ψ_l (twoPointLaw μ v₁ v₂),
      twoPointLaw μ v₁ v₂, hmem, hu, hl, hl_pos, rfl⟩
  have hS₁_le : sSup S₁ ≤ sSup S₂ := by
    refine csSup_le hS₁_ne fun x hx ↦ ?_
    obtain ⟨y, hy, hxy⟩ := h_le x hx
    exact hxy.trans (le_csSup hbdd hy)
  have hS₁_bdd : BddAbove S₁ := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := h_le x hx
    exact hxy.trans (hM hy)
  have hS₂_le : sSup S₂ ≤ sSup S₁ := by
    refine csSup_le hS₂_ne ?_
    rintro _ ⟨v₁, v₂, hv₁, hv₂, hdisp, rfl⟩
    have hv₁_mu : v₁ < μ := by linarith
    have hv₂_mu : μ < v₂ := by linarith
    have hmem : twoPointLaw μ v₁ v₂ ∈ madAmbiguity μ d := by
      rw [madAmbiguity_def,
        twoPointLaw_mem_meanDispersionAmbiguity_iff hv₁_mu.le hv₂_mu.le (hv₁_mu.trans hv₂_mu)]
      exact hdisp
    have hu := integrable_twoPointLaw μ v₁ v₂ ψ_u
    have hl := integrable_twoPointLaw μ v₁ v₂ ψ_l
    have hl_pos : 0 < ∫ x, ψ_l x ∂twoPointLaw μ v₁ v₂ := by
      rw [integral_twoPointLaw_real hv₁_mu.le hv₂_mu.le (hv₁_mu.trans hv₂_mu)]
      simpa only [twoPointDispersion_apply] using h_den v₁ hv₁ v₂ hv₂
    rw [← fractionalObjective_twoPointLaw hv₁_mu.le hv₂_mu.le (hv₁_mu.trans hv₂_mu) ψ_u ψ_l]
    exact le_csSup hS₁_bdd ⟨twoPointLaw μ v₁ v₂, hmem, hu, hl, hl_pos, rfl⟩
  exact le_antisymm hS₁_le hS₂_le

/-! ### Case 1 Erratum counterexample for Theorem 2.6 (`thm:reduction_2pt_mad`) without `h_sign` -/

private def cexMadPsiU : ℝ → ℝ := fun _ ↦ -1

private def cexMadPsiL : ℝ → ℝ :=
  fun x ↦ 1 + max (3 / 2 - x) 0 + max (5 / 2 - x) 0

private noncomputable def threePointMadLaw (a b c : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 4) • Measure.dirac a + ENNReal.ofReal (1 / 2) • Measure.dirac b +
    ENNReal.ofReal (1 / 4) • Measure.dirac c

private lemma isProbabilityMeasure_threePointMadLaw (a b c : ℝ) :
    IsProbabilityMeasure (threePointMadLaw a b c) := by
  refine ⟨?_⟩
  dsimp [threePointMadLaw]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma integrable_threePointMadLaw (a b c : ℝ) (f : ℝ → ℝ) :
    Integrable f (threePointMadLaw a b c) := by
  dsimp [threePointMadLaw]
  have h1 : Integrable f (ENNReal.ofReal (1 / 4) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h3 : Integrable f (ENNReal.ofReal (1 / 4) • Measure.dirac c) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  exact (h1.add_measure h2).add_measure h3

private lemma integral_threePointMadLaw (a b c : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂threePointMadLaw a b c = (1 / 4) * f a + (1 / 2) * f b + (1 / 4) * f c := by
  dsimp [threePointMadLaw]
  have h1 : Integrable f (ENNReal.ofReal (1 / 4) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h3 : Integrable f (ENNReal.ofReal (1 / 4) • Measure.dirac c) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]

private lemma convexOn_sub_linear (a : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ ↦ a - x) := by
  refine ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ ?_⟩
  simp only [smul_eq_mul]
  exact le_of_eq (by linear_combination -a * huv)

private lemma cexMadPsiL_convexOn : ConvexOn ℝ Set.univ cexMadPsiL :=
  ((convexOn_const 1 convex_univ).add
    ((convexOn_sub_linear (3 / 2)).sup (convexOn_const 0 convex_univ))).add
    ((convexOn_sub_linear (5 / 2)).sup (convexOn_const 0 convex_univ))

private lemma cexMadPsiL_isAssPsi : IsAssPsi 2 cexMadPsiU cexMadPsiL := by
  rw [IsAssPsi_def]
  have hanti : Antitone cexMadPsiL := fun x y hxy ↦
    add_le_add (add_le_add le_rfl (max_le_max (by linarith) le_rfl))
      (max_le_max (by linarith) le_rfl)
  refine ⟨concaveOn_const (-1) (convex_Iio 2), monotoneOn_const,
    concaveOn_const (-1) (convex_Ici 2), monotoneOn_const,
    cexMadPsiL_convexOn.subset (subset_univ _) (convex_Iio 2), hanti.antitoneOn _,
    cexMadPsiL_convexOn.subset (subset_univ _) (convex_Ici 2), hanti.antitoneOn _⟩

private lemma cexMad_isCondMadObjective (hpos : ∀ x, 0 < cexMadPsiL x) :
    IsCondMadObjective 2 1 cexMadPsiU cexMadPsiL := by
  rw [IsCondMadObjective_def]
  have hratio : ∀ v₁ v₂, v₁ < v₂ →
      twoPointRatio 2 cexMadPsiU cexMadPsiL v₁ v₂ =
        -1 / twoPointDispersion 2 cexMadPsiL v₁ v₂ := by
    intro v₁ v₂ h12
    rw [twoPointRatio_apply, twoPointDispersion_apply]
    dsimp [cexMadPsiU]
    rw [mul_neg_one, mul_neg_one, ← neg_add, twoPointWeight₁_add_twoPointWeight₂ h12.ne]
  have hdisp_pos : ∀ v₁ v₂, v₁ < 2 → 2 < v₂ → 0 < twoPointDispersion 2 cexMadPsiL v₁ v₂ := by
    intro v₁ v₂ hv₁ hv₂
    have h12 : v₁ < v₂ := hv₁.trans hv₂
    rw [twoPointDispersion_apply]
    exact add_pos (mul_pos (twoPointWeight₁_pos hv₂ h12) (hpos v₁))
      (mul_pos (twoPointWeight₂_pos hv₁ h12) (hpos v₂))
  refine ⟨fun v₁ hv₁ a ha b hb hab ↦ ?_, fun v₂ hv₂ u hu w hw huw ↦ ?_⟩
  · have hv₁' : v₁ < 2 := by linarith
    have ha' : 2 < a := ha
    have hb' : 2 < b := hb
    have h1a : v₁ < a := hv₁'.trans ha'
    have h1b : v₁ < b := hv₁'.trans hb'
    have hda := hdisp_pos v₁ a hv₁' ha'
    have hdb := hdisp_pos v₁ b hv₁' hb'
    have hdle : twoPointDispersion 2 cexMadPsiL v₁ a ≤ twoPointDispersion 2 cexMadPsiL v₁ b := by
      rw [twoPointDispersion_eq_add_slope h1a.ne, twoPointDispersion_eq_add_slope h1b.ne]
      have hsl := cexMadPsiL_convexOn.secant_mono (mem_univ v₁) (mem_univ a) (mem_univ b)
        h1a.ne' h1b.ne' hab
      linarith [mul_le_mul_of_nonneg_left hsl (sub_pos.mpr hv₁').le]
    rw [hratio v₁ a h1a, hratio v₁ b h1b, div_le_div_iff₀ hda hdb]
    linarith
  · have hv₂' : 2 < v₂ := by linarith
    have hu' : u < 2 := hu
    have hw' : w < 2 := hw
    have hu2 : u < v₂ := hu'.trans hv₂'
    have hw2 : w < v₂ := hw'.trans hv₂'
    have hdu := hdisp_pos u v₂ hu' hv₂'
    have hdw := hdisp_pos w v₂ hw' hv₂'
    have hdle : twoPointDispersion 2 cexMadPsiL w v₂ ≤ twoPointDispersion 2 cexMadPsiL u v₂ := by
      rw [twoPointDispersion_eq_sub_slope hu2.ne, twoPointDispersion_eq_sub_slope hw2.ne]
      have hsl : (cexMadPsiL v₂ - cexMadPsiL u) / (v₂ - u) ≤
          (cexMadPsiL v₂ - cexMadPsiL w) / (v₂ - w) := by
        have hs := cexMadPsiL_convexOn.secant_mono (mem_univ v₂) (mem_univ u) (mem_univ w)
          hu2.ne hw2.ne huw
        have heq1 : (cexMadPsiL u - cexMadPsiL v₂) / (u - v₂) =
            (cexMadPsiL v₂ - cexMadPsiL u) / (v₂ - u) := by
          rw [← neg_div_neg_eq, neg_sub, neg_sub]
        have heq2 : (cexMadPsiL w - cexMadPsiL v₂) / (w - v₂) =
            (cexMadPsiL v₂ - cexMadPsiL w) / (v₂ - w) := by
          rw [← neg_div_neg_eq, neg_sub, neg_sub]
        rwa [heq1, heq2] at hs
      linarith [mul_le_mul_of_nonneg_left hsl (sub_pos.mpr hv₂').le]
    dsimp only
    rw [hratio u v₂ hu2, hratio w v₂ hw2, div_le_div_iff₀ hdw hdu]
    linarith

private lemma cexMad_twoPointRatio_eq {v₁ v₂ : ℝ} (hv₁ : v₁ < 2 - 1 / 2) (hv₂ : 2 + 1 / 2 < v₂)
    (hdisp : twoPointDispersion 2 (fun x ↦ |x - 2|) v₁ v₂ = 1) :
    twoPointRatio 2 cexMadPsiU cexMadPsiL v₁ v₂ = -1 / 2 := by
  have hv₁_mu : v₁ < 2 := by linarith
  have hv₂_mu : 2 < v₂ := by linarith
  have h12 : v₁ < v₂ := hv₁_mu.trans hv₂_mu
  obtain ⟨_, _, rfl⟩ := madTwoPointRight_eq_of_eq one_pos hv₁_mu hv₂_mu hdisp
  have hw₁ : twoPointWeight₁ 2 v₁ (madTwoPointRight 2 1 v₁) = 1 / (2 * (2 - v₁)) := by
    rw [twoPointWeight₁_madTwoPointRight one_pos hv₁, madTwoPointWeight₁_apply]
  have hw₂ : twoPointWeight₂ 2 v₁ (madTwoPointRight 2 1 v₁) = 1 - 1 / (2 * (2 - v₁)) := by
    rw [twoPointWeight₂_madTwoPointRight one_pos hv₁, madTwoPointWeight₂_apply]
  have hψ₁ : cexMadPsiL v₁ = 5 - 2 * v₁ := by
    dsimp [cexMadPsiL]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  have hψ₂ : cexMadPsiL (madTwoPointRight 2 1 v₁) = 1 := by
    dsimp [cexMadPsiL]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  have hD : twoPointDispersion 2 cexMadPsiL v₁ (madTwoPointRight 2 1 v₁) = 2 := by
    rw [twoPointDispersion_apply, hw₁, hw₂, hψ₁, hψ₂]
    have hne : 2 - v₁ ≠ 0 := by linarith
    field_simp [hne]
    ring
  rw [twoPointRatio_apply]
  dsimp [cexMadPsiU]
  rw [mul_neg_one, mul_neg_one, ← neg_add, twoPointWeight₁_add_twoPointWeight₂ h12.ne]
  have hD' : twoPointWeight₁ 2 v₁ (madTwoPointRight 2 1 v₁) * cexMadPsiL v₁ +
      twoPointWeight₂ 2 v₁ (madTwoPointRight 2 1 v₁) *
        cexMadPsiL (madTwoPointRight 2 1 v₁) = 2 := by
    simpa only [twoPointDispersion_apply] using hD
  rw [hD']

/-- **Case 1 Erratum counterexample for Theorem 2.6 (`thm:reduction_2pt_mad`) without `h_sign`**:
under all standing and explicit hypotheses (`0 < μ`, `0 < d`, `IsAssPsi`, `IsCondMadObjective`,
positive dispersion denominators, `BddAbove`, and nonnegative-supported `P`), omitting the sign /
piecewise-affine denominator condition `h_sign` makes both the two-point domination bound and the
`sSup` equality false (`sSup S₂ = -1/2 < -4/9 ≤ sSup S₁`). -/
theorem thm_reduction_2pt_mad_erratum_counterexample :
    ∃ (t μ d : ℝ) (ψ_u ψ_l : ℝ → ℝ) (P : Measure ℝ),
      0 < μ ∧ 0 < d ∧ (∀ x, 0 < ψ_l x) ∧
      IsAssPsi t ψ_u ψ_l ∧ IsCondMadObjective μ d ψ_u ψ_l ∧
      (∀ v₁ < μ - d / 2, ∀ v₂ > μ + d / 2, 0 < twoPointDispersion μ ψ_l v₁ v₂) ∧
      BddAbove {twoPointRatio μ ψ_u ψ_l v₁ v₂ |
        (v₁ : ℝ) (v₂ : ℝ) (_ : v₁ < μ - d / 2) (_ : μ + d / 2 < v₂)
        (_ : twoPointDispersion μ (fun x ↦ |x - μ|) v₁ v₂ = d)} ∧
      BddAbove {fractionalObjective ψ_u ψ_l Q |
        (Q : Measure ℝ) (_ : Q ∈ madAmbiguity μ d)
        (_ : Integrable ψ_u Q) (_ : Integrable ψ_l Q) (_ : 0 < ∫ x, ψ_l x ∂Q)} ∧
      P ∈ madAmbiguity μ d ∧ P (Set.Iio 0) = 0 ∧
      Integrable ψ_u P ∧ Integrable ψ_l P ∧ 0 < ∫ x, ψ_l x ∂P ∧
      (¬ ∃ v₁ < μ - d / 2, ∃ v₂ > μ + d / 2,
        twoPointDispersion μ (fun x ↦ |x - μ|) v₁ v₂ = d ∧
        fractionalObjective ψ_u ψ_l P ≤ twoPointRatio μ ψ_u ψ_l v₁ v₂) ∧
      sSup {twoPointRatio μ ψ_u ψ_l v₁ v₂ |
        (v₁ : ℝ) (v₂ : ℝ) (_ : v₁ < μ - d / 2) (_ : μ + d / 2 < v₂)
        (_ : twoPointDispersion μ (fun x ↦ |x - μ|) v₁ v₂ = d)} <
      sSup {fractionalObjective ψ_u ψ_l Q |
        (Q : Measure ℝ) (_ : Q ∈ madAmbiguity μ d)
        (_ : Integrable ψ_u Q) (_ : Integrable ψ_l Q) (_ : 0 < ∫ x, ψ_l x ∂Q)} := by
  let P := threePointMadLaw 0 2 4
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_threePointMadLaw 0 2 4
  have hge1 : ∀ x, 1 ≤ cexMadPsiL x := fun x ↦ by
    dsimp [cexMadPsiL]
    linarith [le_max_right (3 / 2 - x) 0, le_max_right (5 / 2 - x) 0]
  have hpos_l : ∀ x, 0 < cexMadPsiL x := fun x ↦ by linarith [hge1 x]
  have hcond : IsCondMadObjective 2 1 cexMadPsiU cexMadPsiL := cexMad_isCondMadObjective hpos_l
  have hden : ∀ v₁ < (2 : ℝ) - 1 / 2, ∀ v₂ > (2 : ℝ) + 1 / 2,
      0 < twoPointDispersion 2 cexMadPsiL v₁ v₂ := by
    intro v₁ hv₁ v₂ hv₂
    have hv₁' : v₁ < 2 := by linarith
    have hv₂' : 2 < v₂ := by linarith
    have h12 : v₁ < v₂ := hv₁'.trans hv₂'
    rw [twoPointDispersion_apply]
    exact add_pos (mul_pos (twoPointWeight₁_pos hv₂' h12) (hpos_l v₁))
      (mul_pos (twoPointWeight₂_pos hv₁' h12) (hpos_l v₂))
  have hbdd₂ : BddAbove {twoPointRatio 2 cexMadPsiU cexMadPsiL v₁ v₂ |
      (v₁ : ℝ) (v₂ : ℝ) (_ : v₁ < 2 - 1 / 2) (_ : 2 + 1 / 2 < v₂)
      (_ : twoPointDispersion 2 (fun x ↦ |x - 2|) v₁ v₂ = 1)} := by
    refine ⟨-1 / 2, ?_⟩
    rintro _ ⟨v₁, v₂, hv₁, hv₂, hdisp, rfl⟩
    exact (cexMad_twoPointRatio_eq hv₁ hv₂ hdisp).le
  have hbdd₁ : BddAbove {fractionalObjective cexMadPsiU cexMadPsiL Q |
      (Q : Measure ℝ) (_ : Q ∈ madAmbiguity 2 1)
      (_ : Integrable cexMadPsiU Q) (_ : Integrable cexMadPsiL Q)
      (_ : 0 < ∫ x, cexMadPsiL x ∂Q)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Q, hQ, huQ, _, hlQ_pos, rfl⟩
    have hprobQ : IsProbabilityMeasure Q := (mem_madAmbiguity_iff.mp hQ).1
    have hu_eq : ∫ x, cexMadPsiU x ∂Q = -1 := by
      simp only [cexMadPsiU, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [fractionalObjective_apply, hu_eq]
    exact (div_neg_of_neg_of_pos (by norm_num) hlQ_pos).le
  have hmeanP : ∫ x, x ∂P = 2 := by
    rw [integral_threePointMadLaw]
    norm_num
  have hmadP : ∫ x, |x - 2| ∂P = 1 := by
    rw [integral_threePointMadLaw]
    norm_num
  have hP_mem : P ∈ madAmbiguity 2 1 :=
    mem_madAmbiguity_iff.mpr ⟨‹_›, integrable_threePointMadLaw 0 2 4 id, hmeanP,
      integrable_threePointMadLaw 0 2 4 (fun x ↦ |x - 2|), hmadP⟩
  have hP_nonneg : P (Set.Iio 0) = 0 := by
    dsimp [P, threePointMadLaw]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' 0 measurableSet_Iio, Measure.dirac_apply' 2 measurableSet_Iio,
      Measure.dirac_apply' 4 measurableSet_Iio,
      Set.indicator_of_notMem (Set.notMem_Iio.mpr le_rfl),
      Set.indicator_of_notMem (Set.notMem_Iio.mpr (by norm_num)),
      Set.indicator_of_notMem (Set.notMem_Iio.mpr (by norm_num))]
    norm_num
  have hu_int : Integrable cexMadPsiU P := integrable_threePointMadLaw 0 2 4 cexMadPsiU
  have hl_int : Integrable cexMadPsiL P := integrable_threePointMadLaw 0 2 4 cexMadPsiL
  have hl_val : ∫ x, cexMadPsiL x ∂P = 9 / 4 := by
    rw [integral_threePointMadLaw]
    dsimp [cexMadPsiL]
    norm_num
  have hl_pos : 0 < ∫ x, cexMadPsiL x ∂P := by rw [hl_val]; norm_num
  have hobjP : fractionalObjective cexMadPsiU cexMadPsiL P = -4 / 9 := by
    have hu_val : ∫ x, cexMadPsiU x ∂P = -1 := by
      rw [integral_threePointMadLaw]
      dsimp [cexMadPsiU]
      norm_num
    rw [fractionalObjective_apply, hu_val, hl_val]
    norm_num
  have hno_dom : ¬ ∃ v₁ < (2 : ℝ) - 1 / 2, ∃ v₂ > (2 : ℝ) + 1 / 2,
      twoPointDispersion 2 (fun x ↦ |x - 2|) v₁ v₂ = 1 ∧
      fractionalObjective cexMadPsiU cexMadPsiL P ≤
        twoPointRatio 2 cexMadPsiU cexMadPsiL v₁ v₂ := by
    rintro ⟨v₁, hv₁, v₂, hv₂, hdisp, hle⟩
    have heq := cexMad_twoPointRatio_eq hv₁ hv₂ hdisp
    linarith
  have hS₂_ne : {twoPointRatio 2 cexMadPsiU cexMadPsiL v₁ v₂ |
      (v₁ : ℝ) (v₂ : ℝ) (_ : v₁ < 2 - 1 / 2) (_ : 2 + 1 / 2 < v₂)
      (_ : twoPointDispersion 2 (fun x ↦ |x - 2|) v₁ v₂ = 1)}.Nonempty :=
    ⟨twoPointRatio 2 cexMadPsiU cexMadPsiL 1 (madTwoPointRight 2 1 1),
      1, madTwoPointRight 2 1 1, by norm_num, madTwoPointRight_gt one_pos (by norm_num),
      twoPointDispersion_mad_madTwoPointRight one_pos (by norm_num), rfl⟩
  have hS₂_le : sSup {twoPointRatio 2 cexMadPsiU cexMadPsiL v₁ v₂ |
      (v₁ : ℝ) (v₂ : ℝ) (_ : v₁ < 2 - 1 / 2) (_ : 2 + 1 / 2 < v₂)
      (_ : twoPointDispersion 2 (fun x ↦ |x - 2|) v₁ v₂ = 1)} ≤ -1 / 2 := by
    refine csSup_le hS₂_ne ?_
    rintro _ ⟨v₁, v₂, hv₁, hv₂, hdisp, rfl⟩
    exact (cexMad_twoPointRatio_eq hv₁ hv₂ hdisp).le
  have hS₁_ge : -4 / 9 ≤ sSup {fractionalObjective cexMadPsiU cexMadPsiL Q |
      (Q : Measure ℝ) (_ : Q ∈ madAmbiguity 2 1)
      (_ : Integrable cexMadPsiU Q) (_ : Integrable cexMadPsiL Q)
      (_ : 0 < ∫ x, cexMadPsiL x ∂Q)} := by
    rw [← hobjP]
    exact le_csSup hbdd₁ ⟨P, hP_mem, hu_int, hl_int, hl_pos, rfl⟩
  refine ⟨2, 2, 1, cexMadPsiU, cexMadPsiL, P, by norm_num, by norm_num, hpos_l,
    cexMadPsiL_isAssPsi, hcond, hden, hbdd₂, hbdd₁, hP_mem, hP_nonneg, hu_int, hl_int, hl_pos,
    hno_dom, by linarith⟩

end Papers.arxiv_2409_17962
