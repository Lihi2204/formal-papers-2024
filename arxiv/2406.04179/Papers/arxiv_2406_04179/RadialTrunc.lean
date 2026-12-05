module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the zeros of
   partition functions with multi-spin interactions", arXiv:2406.04179,
   https://arxiv.org/abs/2406.04179, DOI: https://doi.org/10.4171/aihpd/228. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Complex Radial Ball Projection

Formalization of the complex ball truncation operator `radialProjBall L z` projecting `z : ℂ`
radially onto the closed disc of radius `L`, together with its norm bounds, `1`-Lipschitz
contraction property, continuity, Borel measurability, and pointwise convergence as `L → ∞`.

## Main declarations

* `Papers.arxiv_2406_04179.radialProjBall`, `Papers.arxiv_2406_04179.radialProjBall_def`,
  `Papers.arxiv_2406_04179.radialProjBall_eq_self`,
  `Papers.arxiv_2406_04179.radialProjBall_of_lt`,
  `Papers.arxiv_2406_04179.radialProjBall_zero`,
  `Papers.arxiv_2406_04179.norm_radialProjBall_le`,
  `Papers.arxiv_2406_04179.norm_radialProjBall_le_norm`,
  `Papers.arxiv_2406_04179.radialProjBall_lip`,
  `Papers.arxiv_2406_04179.lipschitzWith_radialProjBall`,
  `Papers.arxiv_2406_04179.continuous_radialProjBall`,
  `Papers.arxiv_2406_04179.measurable_radialProjBall`,
  `Papers.arxiv_2406_04179.radialProjBall_eventuallyEq`,
  `Papers.arxiv_2406_04179.radialProjBall_tendsto`.

## Source correspondence

In `main.tex` (`arXiv:2406.04179`):
* Section (3.1) complex radial truncation (lines 353–356) and Section (4.1) `(4.1.2)`
  (lines 392–396).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04179

open Filter
open scoped Topology

/-- Radial projection of a complex number onto the closed disc of radius `L` centered at `0`.
Returns `z` when `‖z‖ ≤ L` and `((L : ℂ) / (‖z‖ : ℂ)) * z` otherwise. -/
noncomputable def radialProjBall (L : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ L then z else ((L : ℂ) / (‖z‖ : ℂ)) * z

/-- Unconditional defining equation for `radialProjBall`. -/
theorem radialProjBall_def (L : ℝ) (z : ℂ) :
    radialProjBall L z = if ‖z‖ ≤ L then z else ((L : ℂ) / (‖z‖ : ℂ)) * z := by rfl

/-- When `‖z‖ ≤ L`, `radialProjBall L z` equals `z`. -/
@[simp, grind =]
theorem radialProjBall_eq_self {L : ℝ} {z : ℂ} (hz : ‖z‖ ≤ L) : radialProjBall L z = z := by
  simp [radialProjBall_def, hz]

/-- When `L < ‖z‖`, `radialProjBall L z` equals `((L : ℂ) / (‖z‖ : ℂ)) * z`. -/
theorem radialProjBall_of_lt {L : ℝ} {z : ℂ} (hz : L < ‖z‖) :
    radialProjBall L z = ((L : ℂ) / (‖z‖ : ℂ)) * z := by
  simp [radialProjBall_def, not_le_of_gt hz]

/-- At `0`, `radialProjBall L 0` equals `0` whenever `0 ≤ L`. -/
theorem radialProjBall_zero {L : ℝ} (hL : 0 ≤ L) : radialProjBall L 0 = 0 :=
  radialProjBall_eq_self (by simpa using hL)

/-- For `0 ≤ L`, the norm of `radialProjBall L z` is bounded by `L`. -/
theorem norm_radialProjBall_le {L : ℝ} (hL : 0 ≤ L) (z : ℂ) : ‖radialProjBall L z‖ ≤ L := by
  by_cases hz : ‖z‖ ≤ L
  · rwa [radialProjBall_eq_self hz]
  · have hlt : L < ‖z‖ := lt_of_not_ge hz
    have hpos : 0 < ‖z‖ := hL.trans_lt hlt
    rw [radialProjBall_of_lt hlt, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hL, Real.norm_of_nonneg hpos.le, div_mul_cancel₀ _ hpos.ne']

/-- For `0 ≤ L`, `radialProjBall L` does not increase norms. -/
theorem norm_radialProjBall_le_norm {L : ℝ} (hL : 0 ≤ L) (z : ℂ) :
    ‖radialProjBall L z‖ ≤ ‖z‖ := by
  by_cases hz : ‖z‖ ≤ L
  · rw [radialProjBall_eq_self hz]
  · exact (norm_radialProjBall_le hL z).trans (le_of_not_ge hz)

private lemma re_conj_sub_radialProjBall_mul_le_zero {L : ℝ} (hL : 0 ≤ L) (z y : ℂ)
    (hy : ‖y‖ ≤ L) : ((star (z - radialProjBall L z)) * (y - radialProjBall L z)).re ≤ 0 := by
  by_cases hz : ‖z‖ ≤ L
  · simp [radialProjBall_eq_self hz]
  · have hlt : L < ‖z‖ := lt_of_not_ge hz
    have hpos : 0 < ‖z‖ := hL.trans_lt hlt
    have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    let α : ℝ := (‖z‖ - L) / ‖z‖
    have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hlt.le) hpos.le
    have hsub : z - radialProjBall L z = (α : ℂ) * z := by
      rw [radialProjBall_of_lt hlt]
      dsimp [α]
      push_cast
      field_simp [hne]
    have hp : radialProjBall L z = ((L / ‖z‖ : ℝ) : ℂ) * z := by
      rw [radialProjBall_of_lt hlt]
      push_cast
      rfl
    have hst : star (z - radialProjBall L z) = (α : ℂ) * star z := by
      rw [hsub, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
    have hzz : (star z * z).re = ‖z‖ ^ 2 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hre1 : (star z * y).re ≤ ‖z‖ * L :=
      (Complex.re_le_norm _).trans (by
        rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    have hre2 : (star z * radialProjBall L z).re = L * ‖z‖ := by
      rw [hp, show star z * (((L / ‖z‖ : ℝ) : ℂ) * z) = ((L / ‖z‖ : ℝ) : ℂ) * (star z * z) by
        ring, Complex.re_ofReal_mul, hzz]
      field_simp [hpos.ne']
    have hdiff : (star z * (y - radialProjBall L z)).re ≤ 0 := by
      rw [mul_sub, Complex.sub_re, hre2]
      linarith [hre1]
    rw [hst, mul_assoc, Complex.re_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hα hdiff

/-- For `0 ≤ L`, `radialProjBall L` is `1`-Lipschitz on `ℂ`. -/
theorem radialProjBall_lip {L : ℝ} (hL : 0 ≤ L) (z w : ℂ) :
    ‖radialProjBall L z - radialProjBall L w‖ ≤ ‖z - w‖ := by
  let pz := radialProjBall L z
  let pw := radialProjBall L w
  have h1 := re_conj_sub_radialProjBall_mul_le_zero hL z pw (norm_radialProjBall_le hL w)
  have h2 := re_conj_sub_radialProjBall_mul_le_zero hL w pz (norm_radialProjBall_le hL z)
  have hid : star (z - pz) * (pw - pz) + star (w - pw) * (pz - pw) =
      star (pz - pw) * (pz - pw) - star (z - w) * (pz - pw) := by
    simp only [star_sub]
    ring
  have hsq : ‖pz - pw‖ ^ 2 ≤ (star (z - w) * (pz - pw)).re := by
    have hadd : (star (pz - pw) * (pz - pw) - star (z - w) * (pz - pw)).re ≤ 0 := by
      rw [← hid, Complex.add_re]
      linarith
    have hnorm : (star (pz - pw) * (pz - pw)).re = ‖pz - pw‖ ^ 2 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [Complex.sub_re, hnorm] at hadd
    linarith
  have hcs : (star (z - w) * (pz - pw)).re ≤ ‖z - w‖ * ‖pz - pw‖ :=
    (Complex.re_le_norm _).trans (by rw [norm_mul, norm_star])
  have hle : ‖pz - pw‖ ^ 2 ≤ ‖z - w‖ * ‖pz - pw‖ := hsq.trans hcs
  by_cases h0 : ‖pz - pw‖ = 0
  · exact h0 ▸ norm_nonneg _
  · have hpos : 0 < ‖pz - pw‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- For `0 ≤ L`, `radialProjBall L` is `1`-Lipschitz (`LipschitzWith 1`). -/
theorem lipschitzWith_radialProjBall {L : ℝ} (hL : 0 ≤ L) :
    LipschitzWith 1 (radialProjBall L) :=
  LipschitzWith.of_dist_le_mul fun z w ↦ by simpa [dist_eq_norm] using radialProjBall_lip hL z w

/-- For `0 ≤ L`, `radialProjBall L` is continuous. -/
theorem continuous_radialProjBall {L : ℝ} (hL : 0 ≤ L) : Continuous (radialProjBall L) :=
  (lipschitzWith_radialProjBall hL).continuous

/-- For every `L : ℝ`, `radialProjBall L` is Borel measurable. -/
theorem measurable_radialProjBall (L : ℝ) : Measurable (radialProjBall L) := by
  by_cases hL : 0 ≤ L
  · exact (continuous_radialProjBall hL).measurable
  · have hlt : L < 0 := lt_of_not_ge hL
    have hfun : radialProjBall L = fun z : ℂ ↦ ((L : ℂ) / (‖z‖ : ℂ)) * z := by
      ext z
      exact radialProjBall_of_lt (hlt.trans_le (norm_nonneg z))
    rw [hfun]
    exact (measurable_const.div
      (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable)).mul
      measurable_id

/-- Pointwise, `radialProjBall L z` eventually equals `z` as `L → ∞`. -/
theorem radialProjBall_eventuallyEq (z : ℂ) : ∀ᶠ L in atTop, radialProjBall L z = z :=
  eventually_atTop.2 ⟨‖z‖, fun _ hL ↦ radialProjBall_eq_self hL⟩

/-- Pointwise, `radialProjBall L z` converges to `z` as `L → ∞`. -/
theorem radialProjBall_tendsto (z : ℂ) :
    Tendsto (fun L : ℝ ↦ radialProjBall L z) atTop (𝓝 z) :=
  tendsto_const_nhds.congr' ((radialProjBall_eventuallyEq z).mono fun _ h ↦ h.symm)

end Papers.arxiv_2406_04179
