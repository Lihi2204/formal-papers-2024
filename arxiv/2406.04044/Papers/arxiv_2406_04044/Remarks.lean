module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Obradovic, N. Tuneski, "Some
   differential inequalities and criteria for univalency in the unit disk", arXiv:2406.04044,
   https://arxiv.org/abs/2406.04044. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04044.Criteria

import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
import PaperLib.Analysis.UnivalentFunctions.Starlike
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Remarks, Starlikeness of Order 1/2, Witnesses, and Counterexamples

Formalizes Remarks 1 and 2 of M. Obradovic and N. Tuneski, *Some differential inequalities and
criteria for univalency in the unit disk* (`arXiv:2406.04044`, Section 2), together with
intended-domain non-vacuity witnesses and a formal counterexample to the converse direction stated
in Remark 2:

- **Remark 1 (lines 245–249)**:
  - `mul_deriv_id_div_eq_one_sub_mul_deriv_div`:
    `f z * deriv (fun w ↦ w / f w) z = 1 - z * deriv f z / f z` for nonzero `z ∈ Metric.ball 0 1`
    with `f z ≠ 0`.
  - `norm_mul_deriv_id_div_lt_one_iff`: pointwise equivalence
    `‖f z * deriv (fun w ↦ w / f w) z‖ < 1 ↔ ‖z * deriv f z / f z - 1‖ < 1`.
  - `isStarlikeOfOrder_zero_of_norm_mul_deriv_id_div_lt_one` and
    `isStarlikeUnivalent_of_norm_mul_deriv_id_div_lt_one`:
    `‖f z * deriv (fun w ↦ w / f w) z‖ < 1` implies `f ∈ Complex.IsStarlikeOfOrder 0` and
    `f ∈ Complex.IsStarlikeUnivalent` ($\mathcal{S}^*$).
  - `isStarlikeOfOrder_zero_of_norm_mul_deriv_div_sub_one_lt_one` and
    `isStarlikeUnivalent_of_norm_mul_deriv_div_sub_one_lt_one`: equivalent form with
    `‖z * deriv f z / f z - 1‖ < 1`.
- **Remark 2 (lines 267–273)**:
  - `re_gt_half_of_norm_mul_deriv_add_three_mul_sub_two_sq_sub_one_lt`:
    `‖z * deriv p z + 3 * p z - 2 * p z ^ 2 - 1‖ < 1 / 4` implies `1 / 2 < (p z).re` (`⇒`
    direction of Remark 2, from Theorem 3 at `α = 1 / 2`).
  - `isStarlikeOfOrder_half_of_remark2` and `isStarlikeUnivalent_of_remark2`:
    `‖(z * f'(z) / f(z)) * (4 - 3 * (z * f'(z) / f(z)) + z * f''(z) / f'(z)) - 1‖ < 1 / 4`
    implies `f ∈ Complex.IsStarlikeOfOrder (1 / 2)` ($\mathcal{S}^*(1/2)$) and
    `f ∈ Complex.IsStarlikeUnivalent`.
  - `not_remark2_converse`: formal counterexample showing that the converse direction (`⇐`)
    written in Remark 2 fails even for the linear normalized holomorphic function
    `p z = 1 + z / 2` (which satisfies `DifferentiableOn ℂ p (Metric.ball 0 1)`, `p 0 = 1`,
    and `1 / 2 < (p z).re` throughout `Metric.ball 0 1`, yet violates the `1 / 4` bound at
    `z = 4 / 5`).
- **Intended-domain non-vacuity witnesses**:
  Concrete non-identity witness `f z = z + (1 / 20 : ℂ) * z ^ 2` satisfying the hypotheses of
  Corollaries 1(i)–(iv), Corollaries 2(i)–(iv), the unnumbered `≤ 1 / 2` criterion, Remark 1, and
  Remark 2 simultaneously, alongside `id` for all criteria.

## Main declarations

- `Papers.arxiv_2406_04044.mul_deriv_id_div_eq_one_sub_mul_deriv_div`
- `Papers.arxiv_2406_04044.norm_mul_deriv_id_div_lt_one_iff`
- `Papers.arxiv_2406_04044.isStarlikeOfOrder_zero_of_norm_mul_deriv_id_div_lt_one`
- `Papers.arxiv_2406_04044.isStarlikeUnivalent_of_norm_mul_deriv_id_div_lt_one`
- `Papers.arxiv_2406_04044.isStarlikeOfOrder_zero_of_norm_mul_deriv_div_sub_one_lt_one`
- `Papers.arxiv_2406_04044.isStarlikeUnivalent_of_norm_mul_deriv_div_sub_one_lt_one`
- `Papers.arxiv_2406_04044.re_gt_half_of_norm_mul_deriv_add_three_mul_sub_two_sq_sub_one_lt`
- `Papers.arxiv_2406_04044.isStarlikeOfOrder_half_of_remark2`
- `Papers.arxiv_2406_04044.isStarlikeUnivalent_of_remark2`
- `Papers.arxiv_2406_04044.not_remark2_converse`
- `Papers.arxiv_2406_04044.witness_poly_satisfies_criteria`

## Source correspondence

In `main.tex` (`arXiv:2406.04044`, Section 2):

- Remark 1 (lines 245–249):
  `mul_deriv_id_div_eq_one_sub_mul_deriv_div`, `norm_mul_deriv_id_div_lt_one_iff`,
  `isStarlikeOfOrder_zero_of_norm_mul_deriv_id_div_lt_one`,
  `isStarlikeUnivalent_of_norm_mul_deriv_id_div_lt_one`,
  `isStarlikeOfOrder_zero_of_norm_mul_deriv_div_sub_one_lt_one`,
  `isStarlikeUnivalent_of_norm_mul_deriv_div_sub_one_lt_one`.
- Remark 2 (lines 267–273):
  `re_gt_half_of_norm_mul_deriv_add_three_mul_sub_two_sq_sub_one_lt`,
  `isStarlikeOfOrder_half_of_remark2`, `isStarlikeUnivalent_of_remark2`,
  `not_remark2_converse`.

## Formalization Notes

See `README.md#formalization-notes` regarding Remark 2 (line 269): the source writes a
biconditional `⇔` between `‖z * p'(z) + 3 * p(z) - 2 * p(z)^2 - 1‖ < 1 / 4` and
`(p z).re > 1 / 2`, whereas only the forward implication `⇒` holds in general
(`not_remark2_converse`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2406_04044

/-! ### Remark 1 (lines 245–249) -/

/-- **Algebraic identity relating `f(z) (z / f(z))'` and `z f'(z) / f(z)`.**
For `f ∈ Complex.IsNormalizedAnalytic`, at any `z ∈ Metric.ball (0 : ℂ) 1` with
`f z ≠ 0`, `f z * deriv (fun w ↦ w / f w) z = 1 - z * deriv f z / f z`. -/
theorem mul_deriv_id_div_eq_one_sub_mul_deriv_div {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hfz : f z ≠ 0) :
    f z * deriv (fun w ↦ w / f w) z = 1 - z * deriv f z / f z := by
  have hf_at : HasDerivAt f (deriv f z) z :=
    (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hq : HasDerivAt (fun w ↦ w / f w) ((1 * f z - z * deriv f z) / f z ^ 2) z :=
    (hasDerivAt_id' z).fun_div hf_at hfz
  rw [hq.deriv]
  field_simp [hfz]

/-- **Pointwise norm equivalence for `‖f(z) (z / f(z))'‖ < 1` and `‖z f'(z) / f(z) - 1‖ < 1`.**
For `f ∈ Complex.IsNormalizedAnalytic`, at any `z ∈ Metric.ball (0 : ℂ) 1` with
`f z ≠ 0`, `‖f z * deriv (fun w ↦ w / f w) z‖ < 1 ↔ ‖z * deriv f z / f z - 1‖ < 1`. -/
theorem norm_mul_deriv_id_div_lt_one_iff {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hfz : f z ≠ 0) :
    ‖f z * deriv (fun w ↦ w / f w) z‖ < 1 ↔ ‖z * deriv f z / f z - 1‖ < 1 := by
  rw [mul_deriv_id_div_eq_one_sub_mul_deriv_div hf hz hfz, norm_sub_rev]

/-- **Starlikeness criterion of order `0` from `‖z f'(z) / f(z) - 1‖ < 1`.**
Let `f ∈ Complex.IsNormalizedAnalytic`. If `‖z * deriv f z / f z - 1‖ < 1` for all nonzero
`z ∈ Metric.ball (0 : ℂ) 1` where `f z ≠ 0`, then `f ∈ Complex.IsStarlikeOfOrder 0`. -/
theorem isStarlikeOfOrder_zero_of_norm_mul_deriv_div_sub_one_lt_one {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → ‖z * deriv f z / f z - 1‖ < 1) :
    Complex.IsStarlikeOfOrder 0 f :=
  hf.isStarlikeOfOrder_of_re_mul_deriv_div_gt zero_lt_one fun z hz hz0 hfz ↦
    Complex.re_pos_of_norm_sub_one_lt_one (hlt z hz hz0 hfz)

/-- **Geometric starlikeness ($\mathcal{S}^*$) criterion from `‖z f'(z) / f(z) - 1‖ < 1`.**
Under the hypotheses of `isStarlikeOfOrder_zero_of_norm_mul_deriv_div_sub_one_lt_one`,
`f ∈ Complex.IsStarlikeUnivalent` ($\mathcal{S}^*$). -/
theorem isStarlikeUnivalent_of_norm_mul_deriv_div_sub_one_lt_one {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → ‖z * deriv f z / f z - 1‖ < 1) :
    Complex.IsStarlikeUnivalent f :=
  PaperLib.Complex.IsStarlikeOfOrder.isStarlikeUnivalent le_rfl
    (isStarlikeOfOrder_zero_of_norm_mul_deriv_div_sub_one_lt_one hf hlt)

/-- **Starlikeness criterion of order `0` from `‖f(z) (z / f(z))'‖ < 1`.**
Let `f ∈ Complex.IsNormalizedAnalytic`. If `‖f z * deriv (fun w ↦ w / f w) z‖ < 1` for all
nonzero `z ∈ Metric.ball (0 : ℂ) 1` where `f z ≠ 0`, then `f ∈ Complex.IsStarlikeOfOrder 0`. -/
theorem isStarlikeOfOrder_zero_of_norm_mul_deriv_id_div_lt_one {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 →
      ‖f z * deriv (fun w ↦ w / f w) z‖ < 1) :
    Complex.IsStarlikeOfOrder 0 f :=
  isStarlikeOfOrder_zero_of_norm_mul_deriv_div_sub_one_lt_one hf fun z hz hz0 hfz ↦
    (norm_mul_deriv_id_div_lt_one_iff hf hz hfz).mp (hlt z hz hz0 hfz)

/-- **Geometric starlikeness ($\mathcal{S}^*$) criterion from `‖f(z) (z / f(z))'‖ < 1`.**
Under the hypotheses of `isStarlikeOfOrder_zero_of_norm_mul_deriv_id_div_lt_one`,
`f ∈ Complex.IsStarlikeUnivalent` ($\mathcal{S}^*$). -/
theorem isStarlikeUnivalent_of_norm_mul_deriv_id_div_lt_one {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 →
      ‖f z * deriv (fun w ↦ w / f w) z‖ < 1) :
    Complex.IsStarlikeUnivalent f :=
  PaperLib.Complex.IsStarlikeOfOrder.isStarlikeUnivalent le_rfl
    (isStarlikeOfOrder_zero_of_norm_mul_deriv_id_div_lt_one hf hlt)

/-! ### Remark 2 (lines 267–273) -/

/-- **Quadratic differential inequality for `Re p(z) > 1 / 2`.**
Let `p : ℂ → ℂ` be holomorphic on `Metric.ball (0 : ℂ) 1` with `p 0 = 1`. If
`‖z * deriv p z + 3 * p z - 2 * p z ^ 2 - 1‖ < 1 / 4` for all `z ∈ Metric.ball (0 : ℂ) 1`,
then `1 / 2 < (p z).re` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem re_gt_half_of_norm_mul_deriv_add_three_mul_sub_two_sq_sub_one_lt {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖z * deriv p z + 3 * p z - 2 * p z ^ 2 - 1‖ < 1 / 4) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 / 2 : ℝ) < (p z).re := by
  refine re_gt_of_norm_mul_deriv_add_sub_sq_lt (α := 1 / 2) (by norm_num) hp hp0 fun z hz ↦ ?_
  have h1 : (((1 + 1 / 2 : ℝ) / (1 - 1 / 2) : ℝ) : ℂ) = 3 := by norm_num
  have h2 : ((1 / (1 - 1 / 2 : ℝ) : ℝ) : ℂ) = 2 := by norm_num
  have h3 : (((1 / 2 : ℝ) / (1 - 1 / 2) : ℝ) : ℂ) = 1 := by norm_num
  have h4 : (1 - (1 / 2 : ℝ)) / 2 = 1 / 4 := by norm_num
  rw [h1, h2, h3, h4]
  exact hlt z hz

private lemma scaled_remark2_identity {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hne : ∀ w ∈ Metric.ball (0 : ℂ) r, dslope f 0 w ≠ 0) :
    let p : ℂ → ℂ := fun u ↦ Complex.logDerivNormalized f ((r : ℂ) * u)
    DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
      ∀ u ∈ Metric.ball (0 : ℂ) 1, u ≠ 0 → deriv f ((r : ℂ) * u) ≠ 0 →
        let w : ℂ := (r : ℂ) * u
        f w ≠ 0 ∧
        u * deriv p u + 3 * p u - 2 * p u ^ 2 - 1 =
          (w * deriv f w / f w) *
            (4 - 3 * (w * deriv f w / f w) + w * deriv (deriv f) w / deriv f w) - 1 := by
  intro p
  have hsub : Set.MapsTo (fun u : ℂ ↦ (r : ℂ) * u) (Metric.ball 0 1) (Metric.ball 0 r) :=
    fun u hu ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      simpa using mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.mp hu)
  have hsub1 : Metric.ball (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr1
  have hlog_diff : DifferentiableOn ℂ (Complex.logDerivNormalized f) (Metric.ball 0 r) :=
    Complex.differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self hr0)
      (hf.differentiableOn.mono hsub1) hne
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    hlog_diff.comp ((differentiableOn_const (r : ℂ)).mul differentiableOn_id) hsub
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
  have hdlog : HasDerivAt (Complex.logDerivNormalized f)
      (((deriv f w + w * deriv (deriv f) w) * f w - w * deriv f w * deriv f w) / f w ^ 2) w :=
    (HasDerivAt.congr_of_eventuallyEq
      (by simpa [one_mul] using hnum.fun_div hf_at hfw) hlog_ev)
  have hlin : HasDerivAt (fun x : ℂ ↦ (r : ℂ) * x) (r : ℂ) u := by
    simpa using (hasDerivAt_id' u).const_mul (r : ℂ)
  have hpu_at : HasDerivAt p
      ((((deriv f w + w * deriv (deriv f) w) * f w - w * deriv f w * deriv f w) / f w ^ 2) *
        (r : ℂ)) u :=
    hdlog.comp u hlin
  have hpw : p u = w * deriv f w / f w :=
    Complex.logDerivNormalized_eq_mul_deriv_div hf_at.differentiableAt hf.map_zero hw0 hfw
  refine ⟨hfw, ?_⟩
  rw [hpw, hpu_at.deriv]
  set a := f w
  set b := deriv f w
  set c := deriv (deriv f) w
  have ha : a ≠ 0 := hfw
  have hb : b ≠ 0 := hdu
  dsimp only [w]
  field_simp [ha, hb]
  ring

private lemma dslope_ne_zero_of_remark2 {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → deriv f z ≠ 0 →
      ‖(z * deriv f z / f z) *
        (4 - 3 * (z * deriv f z / f z) + z * deriv (deriv f) z / deriv f z) - 1‖ < 1 / 4) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := by
  by_contra hvan
  push Not at hvan
  obtain ⟨r, hr0, hr1, hne, hneg⟩ :=
    exists_min_zero_and_re_mul_deriv_div_le hf.differentiableOn_dslope
      (by rw [hf.dslope_zero]; exact one_ne_zero) hvan
  obtain ⟨p_diff, p0, hid⟩ := scaled_remark2_identity hf hr0 hr1.le hne
  let p : ℂ → ℂ := fun u ↦ Complex.logDerivNormalized f ((r : ℂ) * u)
  let E : ℂ → ℂ := fun u ↦ u * deriv p u + 3 * p u - 2 * p u ^ 2 - 1
  let h : ℂ → ℂ := fun u ↦ deriv f ((r : ℂ) * u)
  have hE_diff : DifferentiableOn ℂ E (Metric.ball 0 1) :=
    (((differentiableOn_id.mul (p_diff.deriv isOpen_ball)).add
      ((differentiableOn_const 3).mul p_diff)).sub
      ((differentiableOn_const 2).mul (p_diff.pow 2))).sub (differentiableOn_const 1)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (hf.differentiableOn.deriv isOpen_ball).comp
      ((differentiableOn_const (r : ℂ)).mul differentiableOn_id) fun u hu ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.mp hu)).trans hr1
  have hh0 : h 0 = 1 := by simp [h, hf.deriv_zero]
  have hE0 : ‖E 0‖ < 1 / 4 := by
    have hp0 : p 0 = 1 := p0
    have hval : E 0 = 0 := by dsimp [E]; rw [hp0]; norm_num
    rw [hval, norm_zero]
    norm_num
  have hE_lt : ∀ u ∈ Metric.ball (0 : ℂ) 1, ‖E u‖ < 1 / 4 :=
    norm_lt_of_dense_ball_zero_lt hE_diff hh_diff (by rw [hh0]; exact one_ne_zero) hE0
      fun u hu hu0 hdu ↦ by
        obtain ⟨hfw, heq⟩ := hid u hu hu0 hdu
        change ‖u * deriv p u + 3 * p u - 2 * p u ^ 2 - 1‖ < 1 / 4
        rw [heq]
        have hw_mem : (r : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          exact (mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.mp hu)).trans hr1
        exact hlt _ hw_mem (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hu0) hfw hdu
  have hre_gt := re_gt_half_of_norm_mul_deriv_add_three_mul_sub_two_sq_sub_one_lt p_diff p0 hE_lt
  obtain ⟨w, hw_mem, _, hle⟩ := hneg (-2)
  have hu_mem : w / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_lt_one hr0]
    exact mem_ball_zero_iff.mp hw_mem
  have hpos := hre_gt (w / (r : ℂ)) hu_mem
  change (1 / 2 : ℝ) < (Complex.logDerivNormalized f ((r : ℂ) * (w / (r : ℂ)))).re at hpos
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr0.ne'), Complex.logDerivNormalized_def,
    Complex.add_re, Complex.one_re] at hpos
  linarith

/-- **Starlikeness criterion of order `1 / 2` ($\mathcal{S}^*(1/2)$).**
Let `f ∈ Complex.IsNormalizedAnalytic`. If
`‖(z * f'(z) / f(z)) * (4 - 3 * (z * f'(z) / f(z)) + z * f''(z) / f'(z)) - 1‖ < 1 / 4`
for all nonzero `z ∈ Metric.ball (0 : ℂ) 1` where `f z ≠ 0` and `deriv f z ≠ 0`, then
`f ∈ Complex.IsStarlikeOfOrder (1 / 2)` ($\mathcal{S}^*(1/2)$). -/
theorem isStarlikeOfOrder_half_of_remark2 {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → deriv f z ≠ 0 →
      ‖(z * deriv f z / f z) *
        (4 - 3 * (z * deriv f z / f z) + z * deriv (deriv f) z / deriv f z) - 1‖ < 1 / 4) :
    Complex.IsStarlikeOfOrder (1 / 2) f := by
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 :=
    dslope_ne_zero_of_remark2 hf hlt
  obtain ⟨hp_diff, _, hid⟩ := scaled_remark2_identity hf one_pos le_rfl hne
  let p : ℂ → ℂ := Complex.logDerivNormalized f
  have hp_diff' : DifferentiableOn ℂ p (Metric.ball 0 1) := by simpa [p] using hp_diff
  have hp0' : p 0 = 1 := Complex.logDerivNormalized_zero f
  let E : ℂ → ℂ := fun u ↦ u * deriv p u + 3 * p u - 2 * p u ^ 2 - 1
  have hE_diff : DifferentiableOn ℂ E (Metric.ball 0 1) :=
    (((differentiableOn_id.mul (hp_diff'.deriv isOpen_ball)).add
      ((differentiableOn_const 3).mul hp_diff')).sub
      ((differentiableOn_const 2).mul (hp_diff'.pow 2))).sub (differentiableOn_const 1)
  have hE0 : ‖E 0‖ < 1 / 4 := by
    have hval : E 0 = 0 := by dsimp [E]; rw [hp0']; norm_num
    rw [hval, norm_zero]
    norm_num
  have hE_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖E z‖ < 1 / 4 :=
    norm_lt_of_dense_ball_zero_lt hE_diff (hf.differentiableOn.deriv isOpen_ball)
      (by rw [hf.deriv_zero]; exact one_ne_zero) hE0 fun z hz hz0 hdz ↦ by
        have hdz' : deriv f ((1 : ℝ) * z) ≠ 0 := by simpa using hdz
        obtain ⟨hfw, heq⟩ := hid z hz hz0 hdz'
        change ‖z * deriv p z + 3 * p z - 2 * p z ^ 2 - 1‖ < 1 / 4
        have heq' : z * deriv p z + 3 * p z - 2 * p z ^ 2 - 1 =
            (z * deriv f z / f z) *
              (4 - 3 * (z * deriv f z / f z) + z * deriv (deriv f) z / deriv f z) - 1 := by
          simpa [p] using heq
        rw [heq']
        exact hlt z hz hz0 (by simpa using hfw) hdz
  have hre := re_gt_half_of_norm_mul_deriv_add_three_mul_sub_two_sq_sub_one_lt hp_diff' hp0' hE_lt
  exact Complex.isStarlikeOfOrder_iff.mpr
    ⟨Complex.isNormalizedHolomorphicOn_ball_iff.mpr hf, hne, hre⟩

/-- **Geometric starlikeness ($\mathcal{S}^*$) consequence of the order `1 / 2` differential
inequality.**
Under the hypotheses of `isStarlikeOfOrder_half_of_remark2`, `f ∈ Complex.IsStarlikeUnivalent`
($\mathcal{S}^*$). -/
theorem isStarlikeUnivalent_of_remark2 {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → deriv f z ≠ 0 →
      ‖(z * deriv f z / f z) *
        (4 - 3 * (z * deriv f z / f z) + z * deriv (deriv f) z / deriv f z) - 1‖ < 1 / 4) :
    Complex.IsStarlikeUnivalent f :=
  PaperLib.Complex.IsStarlikeOfOrder.isStarlikeUnivalent (by norm_num)
    (isStarlikeOfOrder_half_of_remark2 hf hlt)

/-- **Counterexample refuting the converse of the `Re p(z) > 1 / 2` differential inequality.**
The normalized holomorphic function `p z = 1 + z / 2` satisfies
`DifferentiableOn ℂ p (Metric.ball 0 1)`, `p 0 = 1`, and `(1 / 2 : ℝ) < (p z).re` for every
`z ∈ Metric.ball (0 : ℂ) 1`, yet fails `‖z * deriv p z + 3 * p z - 2 * p z ^ 2 - 1‖ < 1 / 4`
at `z = 4 / 5 ∈ Metric.ball (0 : ℂ) 1`. -/
theorem not_remark2_converse :
    ∃ p : ℂ → ℂ, DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, (1 / 2 : ℝ) < (p z).re) ∧
      ∃ z ∈ Metric.ball (0 : ℂ) 1, ¬ ‖z * deriv p z + 3 * p z - 2 * p z ^ 2 - 1‖ < 1 / 4 := by
  let p : ℂ → ℂ := fun z ↦ 1 + z / 2
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (differentiableOn_const 1).add (differentiableOn_id.div_const 2)
  have hp0 : p 0 = 1 := by simp [p]
  have hp_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 / 2 : ℝ) < (p z).re := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hre : -1 < z.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
    dsimp only [p]
    rw [Complex.add_re, Complex.one_re, show z / 2 = ((1 / 2 : ℝ) : ℂ) * z by push_cast; ring,
      Complex.re_ofReal_mul]
    linarith
  have hz45 : ((4 / 5 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hderiv : deriv p ((4 / 5 : ℝ) : ℂ) = 1 / 2 := by
    have hd : HasDerivAt p (1 / 2 : ℂ) ((4 / 5 : ℝ) : ℂ) := by
      have hd1 := ((hasDerivAt_id' ((4 / 5 : ℝ) : ℂ)).div_const (2 : ℂ)).const_add (1 : ℂ)
      simpa [p, one_div] using hd1
    exact hd.deriv
  have hval : ((4 / 5 : ℝ) : ℂ) * deriv p ((4 / 5 : ℝ) : ℂ) + 3 * p ((4 / 5 : ℝ) : ℂ) -
      2 * p ((4 / 5 : ℝ) : ℂ) ^ 2 - 1 = (-8 / 25 : ℂ) := by
    rw [hderiv]
    simp only [p]
    norm_num
  refine ⟨p, hp_diff, hp0, hp_re, ((4 / 5 : ℝ) : ℂ), hz45, ?_⟩
  rw [hval, show (-8 / 25 : ℂ) = ((-8 / 25 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
  norm_num

/-! ### Intended-domain non-vacuity witnesses -/

/-- **Non-identity intended-domain witness (`z ↦ z + (1 / 20) * z ^ 2`).**
Verifies that the univalent, starlike, convex, bounded-turning, `Re(f(z)/z) > 0`, first- and
second-order `z / f(z)`, and starlike-of-order-`1/2` differential inequality criteria are jointly
inhabited on a non-identity function in `Complex.IsNormalizedAnalytic`. -/
theorem witness_poly_satisfies_criteria :
    let f : ℂ → ℂ := fun z ↦ z + (1 / 20 : ℂ) * z ^ 2
    Complex.IsNormalizedAnalytic f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → deriv f z ≠ 0 →
      ‖(z * deriv f z / f z) * (2 + z * deriv (deriv f) z / deriv f z) - 2‖ < 5 / 2) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 →
      ‖z ^ 2 * iteratedDeriv 3 f z / deriv f z +
        4 * z * deriv (deriv f) z / deriv f z‖ < 5 / 2) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖z * deriv (deriv f) z + deriv f z + deriv f z ^ 2 - 2‖ < 5 / 2) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → ‖deriv f z + (f z / z) ^ 2 - 2‖ < 5 / 2) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → deriv f z ≠ 0 →
      ‖(z * deriv f z / f z) *
        (2 - 2 * (z * deriv f z / f z) + z * deriv (deriv f) z / deriv f z)‖ < 1 / 2) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 →
      ‖z ^ 2 * iteratedDeriv 3 f z / deriv f z -
        2 * (z * deriv (deriv f) z / deriv f z) ^ 2‖ < 1 / 2) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖z * deriv (deriv f) z + deriv f z - deriv f z ^ 2‖ < 1 / 2) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → ‖deriv f z - (f z / z) ^ 2‖ < 1 / 2) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 →
      ‖f z * deriv (deriv (fun w ↦ w / f w)) z‖ ≤ 1 / 2) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 →
      ‖f z * deriv (fun w ↦ w / f w) z‖ < 1) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → deriv f z ≠ 0 →
      ‖(z * deriv f z / f z) *
        (4 - 3 * (z * deriv f z / f z) + z * deriv (deriv f) z / deriv f z) - 1‖ < 1 / 4) := by
  let f : ℂ → ℂ := fun z ↦ z + (1 / 20 : ℂ) * z ^ 2
  have hf_at : ∀ z : ℂ, HasDerivAt f (1 + (1 / 10 : ℂ) * z) z := fun z ↦ by
    have hpow : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z ^ 1) z := by simpa using hasDerivAt_pow 2 z
    have hmul := hpow.const_mul (1 / 20 : ℂ)
    exact ((hasDerivAt_id' z).add hmul).congr_deriv (by ring)
  have hf1 : ∀ z : ℂ, deriv f z = 1 + (1 / 10 : ℂ) * z := fun z ↦ (hf_at z).deriv
  have hf1_eq : deriv f = fun z : ℂ ↦ 1 + (1 / 10 : ℂ) * z := funext hf1
  have hf2_at : ∀ z : ℂ, HasDerivAt (deriv f) (1 / 10 : ℂ) z := fun z ↦ by
    rw [hf1_eq]
    simpa using ((hasDerivAt_id' z).const_mul (1 / 10 : ℂ)).const_add 1
  have hf2 : ∀ z : ℂ, deriv (deriv f) z = 1 / 10 := fun z ↦ (hf2_at z).deriv
  have hf2_eq : deriv (deriv f) = fun _ : ℂ ↦ (1 / 10 : ℂ) := funext hf2
  have hf3 : ∀ z : ℂ, iteratedDeriv 3 f z = 0 := fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hf2_eq, deriv_const]
  have hfA : Complex.IsNormalizedAnalytic f := Complex.isNormalizedAnalytic_iff.mpr
    ⟨differentiableOn_id.add ((differentiableOn_const _).mul (differentiableOn_id.pow 2)),
      by simp [f], by rw [hf1 0]; simp⟩
  have hden_f : ∀ z ∈ Metric.ball (0 : ℂ) 1, 19 / 20 ≤ ‖1 + (1 / 20 : ℂ) * z‖ := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hn : ‖(1 / 20 : ℂ) * z‖ < 1 / 20 := by
      rw [norm_mul, show ‖(1 / 20 : ℂ)‖ = 1 / 20 by
        rw [show (1 / 20 : ℂ) = ((1 / 20 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num)]]
      linarith
    have hrev := norm_sub_norm_le (1 : ℂ) (-((1 / 20 : ℂ) * z))
    rw [norm_one, sub_neg_eq_add, norm_neg] at hrev
    linarith
  have hden_df : ∀ z ∈ Metric.ball (0 : ℂ) 1, 9 / 10 ≤ ‖1 + (1 / 10 : ℂ) * z‖ := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hn : ‖(1 / 10 : ℂ) * z‖ < 1 / 10 := by
      rw [norm_mul, show ‖(1 / 10 : ℂ)‖ = 1 / 10 by
        rw [show (1 / 10 : ℂ) = ((1 / 10 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num)]]
      linarith
    have hrev := norm_sub_norm_le (1 : ℂ) (-((1 / 10 : ℂ) * z))
    rw [norm_one, sub_neg_eq_add, norm_neg] at hrev
    linarith
  have hf_ne_poly : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + (1 / 20 : ℂ) * z ≠ 0 := fun z hz h0 ↦ by
    have hle := hden_f z hz
    rw [h0, norm_zero] at hle
    norm_num at hle
  have hdf_ne_poly : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + (1 / 10 : ℂ) * z ≠ 0 := fun z hz h0 ↦ by
    have hle := hden_df z hz
    rw [h0, norm_zero] at hle
    norm_num at hle
  have hz_bound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z‖ < 1 := fun _ hz ↦ mem_ball_zero_iff.mp hz
  have hlog_bound : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖((1 / 20 : ℂ) * z) / (1 + (1 / 20 : ℂ) * z)‖ < 1 / 19 := fun z hz ↦ by
    rw [norm_div, norm_mul, show ‖(1 / 20 : ℂ)‖ = 1 / 20 by
      rw [show (1 / 20 : ℂ) = ((1 / 20 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)], div_lt_iff₀ (by linarith [hden_f z hz])]
    nlinarith [hz_bound z hz, hden_f z hz]
  have hdd_eval : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      deriv (deriv (fun w ↦ w / f w)) z =
        (1 / 200 : ℂ) / (1 + (1 / 20 : ℂ) * z) ^ 3 := fun z hz hz0 ↦ by
    have h1p : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 →
        w / f w = (1 + (1 / 20 : ℂ) * w)⁻¹ := fun w _ hw0 ↦ by
      dsimp only [f]
      field_simp [hw0]
    have hq_diff : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        HasDerivAt (fun ζ ↦ (1 + (1 / 20 : ℂ) * ζ)⁻¹)
          (-(1 / 20 : ℂ) / (1 + (1 / 20 : ℂ) * w) ^ 2) w := fun w hw ↦ by
      have hl : HasDerivAt (fun ζ ↦ 1 + (1 / 20 : ℂ) * ζ) (1 / 20 : ℂ) w := by
        simpa using ((hasDerivAt_id' w).const_mul (1 / 20 : ℂ)).const_add 1
      refine (hl.inv (hf_ne_poly w hw)).congr_deriv ?_
      ring
    have hev2 : deriv (fun w ↦ w / f w) =ᶠ[𝓝 z]
        fun w ↦ -(1 / 20 : ℂ) / (1 + (1 / 20 : ℂ) * w) ^ 2 := by
      have hU : Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | w ≠ 0} ∈ 𝓝 z :=
        Filter.inter_mem (isOpen_ball.mem_nhds hz) (isOpen_ne.mem_nhds hz0)
      filter_upwards [hU] with w hw
      have hev_w : (fun ζ ↦ ζ / f ζ) =ᶠ[𝓝 w] fun ζ ↦ (1 + (1 / 20 : ℂ) * ζ)⁻¹ := by
        filter_upwards [isOpen_ball.mem_nhds hw.1, isOpen_ne.mem_nhds hw.2] with ζ hζ hζ0
        exact h1p ζ hζ hζ0
      exact hev_w.deriv_eq.trans (hq_diff w hw.1).deriv
    have hlin : HasDerivAt (fun w ↦ (1 + (1 / 20 : ℂ) * w) ^ 2)
        (2 * (1 + (1 / 20 : ℂ) * z) ^ 1 * (1 / 20 : ℂ)) z := by
      have hl : HasDerivAt (fun ζ ↦ 1 + (1 / 20 : ℂ) * ζ) (1 / 20 : ℂ) z := by
        simpa using ((hasDerivAt_id' z).const_mul (1 / 20 : ℂ)).const_add 1
      exact hl.pow 2
    have hd2 := (hasDerivAt_const z (-(1 / 20 : ℂ))).fun_div hlin (pow_ne_zero 2 (hf_ne_poly z hz))
    rw [hev2.deriv_eq, hd2.deriv]
    have hne_z : (20 : ℂ) + z ≠ 0 := fun h ↦
      hf_ne_poly z hz (by linear_combination h / 20)
    field_simp [hne_z]
    ring
  have h20_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, (20 : ℂ) + z ≠ 0 := fun z hz h ↦
    hf_ne_poly z hz (by linear_combination h / 20)
  have h10_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, (10 : ℂ) + z ≠ 0 := fun z hz h ↦
    hdf_ne_poly z hz (by linear_combination h / 10)
  refine ⟨hfA, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz hz0 _ _
    have hid : (z * deriv f z / f z) * (2 + z * deriv (deriv f) z / deriv f z) - 2 =
        ((1 / 5 : ℂ) * z) / (1 + (1 / 20 : ℂ) * z) := by
      rw [hf1 z, hf2 z]
      change (z * (1 + 1 / 10 * z) / (z + 1 / 20 * z ^ 2)) *
          (2 + z * (1 / 10) / (1 + 1 / 10 * z)) - 2 = _
      have hne1 : z + 1 / 20 * z ^ 2 ≠ 0 := by
        rw [show z + 1 / 20 * z ^ 2 = z * (1 + 1 / 20 * z) by ring]
        exact mul_ne_zero hz0 (hf_ne_poly z hz)
      have hne10 := h10_ne z hz
      have hne20 := h20_ne z hz
      field_simp [hz0, hne1, hne10, hne20]
      ring
    rw [hid]
    have h15 : ‖(1 / 5 : ℂ)‖ = 1 / 5 := by
      rw [show (1 / 5 : ℂ) = ((1 / 5 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    rw [norm_div, norm_mul, h15, div_lt_iff₀ (by linarith [hden_f z hz])]
    nlinarith [hz_bound z hz, hden_f z hz]
  · intro z hz _
    have hid : z ^ 2 * iteratedDeriv 3 f z / deriv f z +
          4 * z * deriv (deriv f) z / deriv f z =
        ((2 / 5 : ℂ) * z) / (1 + (1 / 10 : ℂ) * z) := by
      rw [hf1 z, hf2 z, hf3 z]
      have hne10 := h10_ne z hz
      field_simp [hne10]
      ring
    rw [hid]
    have h25 : ‖(2 / 5 : ℂ)‖ = 2 / 5 := by
      rw [show (2 / 5 : ℂ) = ((2 / 5 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    rw [norm_div, norm_mul, h25, div_lt_iff₀ (by linarith [hden_df z hz])]
    nlinarith [hz_bound z hz, hden_df z hz]
  · intro z hz
    have hid : z * deriv (deriv f) z + deriv f z + deriv f z ^ 2 - 2 =
        (2 / 5 : ℂ) * z + (1 / 100 : ℂ) * z ^ 2 := by
      rw [hf1 z, hf2 z]
      ring
    rw [hid]
    have htri := norm_add_le ((2 / 5 : ℂ) * z) ((1 / 100 : ℂ) * z ^ 2)
    have h25 : ‖(2 / 5 : ℂ)‖ = 2 / 5 := by
      rw [show (2 / 5 : ℂ) = ((2 / 5 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    have h100 : ‖(1 / 100 : ℂ)‖ = 1 / 100 := by
      rw [show (1 / 100 : ℂ) = ((1 / 100 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    rw [norm_mul, norm_mul, norm_pow, h25, h100] at htri
    nlinarith [hz_bound z hz, norm_nonneg z]
  · intro z hz hz0
    have hid : deriv f z + (f z / z) ^ 2 - 2 = (1 / 5 : ℂ) * z + (1 / 400 : ℂ) * z ^ 2 := by
      rw [hf1 z]
      change 1 + 1 / 10 * z + ((z + 1 / 20 * z ^ 2) / z) ^ 2 - 2 = _
      field_simp [hz0]
      ring
    rw [hid]
    have htri := norm_add_le ((1 / 5 : ℂ) * z) ((1 / 400 : ℂ) * z ^ 2)
    have h15 : ‖(1 / 5 : ℂ)‖ = 1 / 5 := by
      rw [show (1 / 5 : ℂ) = ((1 / 5 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    have h400 : ‖(1 / 400 : ℂ)‖ = 1 / 400 := by
      rw [show (1 / 400 : ℂ) = ((1 / 400 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    rw [norm_mul, norm_mul, norm_pow, h15, h400] at htri
    nlinarith [hz_bound z hz, norm_nonneg z]
  · intro z hz hz0 _ _
    have hid : (z * deriv f z / f z) *
          (2 - 2 * (z * deriv f z / f z) + z * deriv (deriv f) z / deriv f z) =
        (-(1 / 200 : ℂ) * z ^ 2) / (1 + (1 / 20 : ℂ) * z) ^ 2 := by
      rw [hf1 z, hf2 z]
      change (z * (1 + 1 / 10 * z) / (z + 1 / 20 * z ^ 2)) *
          (2 - 2 * (z * (1 + 1 / 10 * z) / (z + 1 / 20 * z ^ 2)) +
            z * (1 / 10) / (1 + 1 / 10 * z)) = _
      have hne1 : z + 1 / 20 * z ^ 2 ≠ 0 := by
        rw [show z + 1 / 20 * z ^ 2 = z * (1 + 1 / 20 * z) by ring]
        exact mul_ne_zero hz0 (hf_ne_poly z hz)
      have hne10 := h10_ne z hz
      have hne20 := h20_ne z hz
      field_simp [hz0, hne1, hne10, hne20]
      ring
    rw [hid]
    have h200 : ‖-(1 / 200 : ℂ)‖ = 1 / 200 := by
      rw [norm_neg, show (1 / 200 : ℂ) = ((1 / 200 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    rw [norm_div, norm_mul, norm_pow, norm_pow, h200,
      div_lt_iff₀ (sq_pos_of_pos (by linarith [hden_f z hz]))]
    nlinarith [hz_bound z hz, norm_nonneg z, hden_f z hz]
  · intro z hz _
    have hid : z ^ 2 * iteratedDeriv 3 f z / deriv f z -
          2 * (z * deriv (deriv f) z / deriv f z) ^ 2 =
        (-(1 / 50 : ℂ) * z ^ 2) / (1 + (1 / 10 : ℂ) * z) ^ 2 := by
      rw [hf1 z, hf2 z, hf3 z]
      have hne10 := h10_ne z hz
      field_simp [hne10]
      ring
    rw [hid]
    have h50 : ‖-(1 / 50 : ℂ)‖ = 1 / 50 := by
      rw [norm_neg, show (1 / 50 : ℂ) = ((1 / 50 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    rw [norm_div, norm_mul, norm_pow, norm_pow, h50,
      div_lt_iff₀ (sq_pos_of_pos (by linarith [hden_df z hz]))]
    nlinarith [hz_bound z hz, norm_nonneg z, hden_df z hz]
  · intro z hz
    have hid : z * deriv (deriv f) z + deriv f z - deriv f z ^ 2 = -(1 / 100 : ℂ) * z ^ 2 := by
      rw [hf1 z, hf2 z]
      ring
    rw [hid]
    have h100 : ‖-(1 / 100 : ℂ)‖ = 1 / 100 := by
      rw [norm_neg, show (1 / 100 : ℂ) = ((1 / 100 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    rw [norm_mul, norm_pow, h100]
    nlinarith [hz_bound z hz, norm_nonneg z]
  · intro z hz hz0
    have hid : deriv f z - (f z / z) ^ 2 = -(1 / 400 : ℂ) * z ^ 2 := by
      rw [hf1 z]
      change 1 + 1 / 10 * z - ((z + 1 / 20 * z ^ 2) / z) ^ 2 = _
      field_simp [hz0]
      ring
    rw [hid]
    have h400 : ‖-(1 / 400 : ℂ)‖ = 1 / 400 := by
      rw [norm_neg, show (1 / 400 : ℂ) = ((1 / 400 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    rw [norm_mul, norm_pow, h400]
    nlinarith [hz_bound z hz, norm_nonneg z]
  · intro z hz hz0 _
    have hid : f z * deriv (deriv (fun w ↦ w / f w)) z =
        ((1 / 200 : ℂ) * z) / (1 + (1 / 20 : ℂ) * z) ^ 2 := by
      rw [hdd_eval z hz hz0]
      change (z + 1 / 20 * z ^ 2) * (1 / 200 / (1 + 1 / 20 * z) ^ 3) = _
      have hne20 := h20_ne z hz
      field_simp [hne20]
    rw [hid]
    have h200 : ‖(1 / 200 : ℂ)‖ = 1 / 200 := by
      rw [show (1 / 200 : ℂ) = ((1 / 200 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    rw [norm_div, norm_mul, norm_pow, h200, div_le_iff₀ (sq_pos_of_pos (by linarith [hden_f z hz]))]
    nlinarith [hz_bound z hz, hden_f z hz]
  · intro z hz hz0 hfz
    rw [norm_mul_deriv_id_div_lt_one_iff hfA hz hfz]
    have hid : z * deriv f z / f z - 1 = ((1 / 20 : ℂ) * z) / (1 + (1 / 20 : ℂ) * z) := by
      rw [hf1 z]
      change z * (1 + 1 / 10 * z) / (z + 1 / 20 * z ^ 2) - 1 = _
      have hne1 : z + 1 / 20 * z ^ 2 ≠ 0 := by
        rw [show z + 1 / 20 * z ^ 2 = z * (1 + 1 / 20 * z) by ring]
        exact mul_ne_zero hz0 (hf_ne_poly z hz)
      have hne20 := h20_ne z hz
      field_simp [hz0, hne1, hne20]
      ring
    rw [hid]
    exact (hlog_bound z hz).trans (by norm_num)
  · intro z hz hz0 _ _
    have hid : (z * deriv f z / f z) *
          (4 - 3 * (z * deriv f z / f z) + z * deriv (deriv f) z / deriv f z) - 1 =
        (-(3 / 400 : ℂ) * z ^ 2) / (1 + (1 / 20 : ℂ) * z) ^ 2 := by
      rw [hf1 z, hf2 z]
      change (z * (1 + 1 / 10 * z) / (z + 1 / 20 * z ^ 2)) *
          (4 - 3 * (z * (1 + 1 / 10 * z) / (z + 1 / 20 * z ^ 2)) +
            z * (1 / 10) / (1 + 1 / 10 * z)) - 1 = _
      have hne1 : z + 1 / 20 * z ^ 2 ≠ 0 := by
        rw [show z + 1 / 20 * z ^ 2 = z * (1 + 1 / 20 * z) by ring]
        exact mul_ne_zero hz0 (hf_ne_poly z hz)
      have hne10 := h10_ne z hz
      have hne20 := h20_ne z hz
      field_simp [hz0, hne1, hne10, hne20]
      ring
    rw [hid, norm_div, norm_mul, norm_pow, norm_pow,
      div_lt_iff₀ (sq_pos_of_pos (by linarith [hden_f z hz]))]
    have h3400 : ‖-(3 / 400 : ℂ)‖ = 3 / 400 := by
      rw [norm_neg, show (3 / 400 : ℂ) = ((3 / 400 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    rw [h3400]
    nlinarith [hz_bound z hz, norm_nonneg z, hden_f z hz]

end Papers.arxiv_2406_04044
