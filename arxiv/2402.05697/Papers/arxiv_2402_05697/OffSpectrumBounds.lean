module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.WeylAsymptotics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Off-Spectrum Lower Bounds and Global Exponential Growth Estimates (Eq. (2.7))

This module establishes the off-spectrum region `offSpectrumGDelta L δ` (`G_δ`), the quantitative
lower bound on `‖L.charDelta (ρ ^ 2)‖` on `G_δ` via Rouché perturbation around the asymptotic
eigenvalue chains, and the global exponential growth estimates for `φ`, `φ'`, `ψ`, and `ψ'` on
`[0, b]` and `[b, T]`, following V. A. Yurko, *"Global Solution of the Inverse Spectral Problem for
Differential Operators on a Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `offSpectrumGDelta`, `offSpectrumGDelta_def`, `mem_offSpectrumGDelta`,
  `charDelta_ne_zero_of_mem_offSpectrumGDelta`: the off-spectrum domain
  `G_δ = {ρ ∈ ℂ | ∀ z : ℂ, L.charDelta (z ^ 2) = 0 → δ ≤ ‖ρ - z‖}`.
* `charDelta_lower_bound_on_offSpectrumGDelta`: Eq. `(2.7)` lower bound
  `c * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ ≤ ‖L.charDelta (ρ ^ 2)‖` on
  `G_δ`.
* `phi_expGrowth_bound_left`, `phiDeriv_expGrowth_bound_left`, `phi_expGrowth_bound_right`,
  `phi_expGrowth_bound_right_weaker`, `phiDeriv_expGrowth_bound_right`,
  `psi_expGrowth_bound_right`, `psiDeriv_expGrowth_bound_right`,
  `psi_expGrowth_bound_left`, `psiDeriv_expGrowth_bound_left`: global exponential growth bounds
  for `φ^{(ν)}` and `ψ^{(ν)}` on `[0, b]` and `[b, T]`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 215–237 (Eq. (2.7)):
  off-spectrum domain `G_δ`, lower bound on `|Δ(ρ²)|`, and global growth bounds for `φ, ψ`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Off-Spectrum Region `G_δ` and Lower Bound on `Δ(ρ²)` (Eq. (2.7)) -/

/-- Off-spectrum region `G_δ = {ρ ∈ ℂ | ∀ z : ℂ, L.charDelta (z ^ 2) = 0 → δ ≤ ‖ρ - z‖}`
in the `ρ`-plane, separated by at least `δ` from all roots of `Δ(z²) = 0` (Eq. (2.7)). -/
@[expose]
def offSpectrumGDelta (L : JumpSturmLiouville) (δ : ℝ) : Set ℂ :=
  {ρ : ℂ | ∀ z : ℂ, L.charDelta (z ^ 2) = 0 → δ ≤ ‖ρ - z‖}

theorem offSpectrumGDelta_def (L : JumpSturmLiouville) (δ : ℝ) :
    offSpectrumGDelta L δ = {ρ : ℂ | ∀ z : ℂ, L.charDelta (z ^ 2) = 0 → δ ≤ ‖ρ - z‖} := rfl

@[simp, grind =]
theorem mem_offSpectrumGDelta (L : JumpSturmLiouville) (δ : ℝ) (ρ : ℂ) :
    ρ ∈ offSpectrumGDelta L δ ↔ ∀ z : ℂ, L.charDelta (z ^ 2) = 0 → δ ≤ ‖ρ - z‖ :=
  Iff.rfl

/-- Every `ρ ∈ offSpectrumGDelta L δ` with `0 < δ` satisfies `L.charDelta (ρ ^ 2) ≠ 0`. -/
theorem charDelta_ne_zero_of_mem_offSpectrumGDelta {L : JumpSturmLiouville} {δ : ℝ} (hδ : 0 < δ)
    {ρ : ℂ} (hρ : ρ ∈ offSpectrumGDelta L δ) : L.charDelta (ρ ^ 2) ≠ 0 := by
  intro h0
  have hle := hρ ρ h0
  rw [sub_self, norm_zero] at hle
  linarith

private lemma exp_sub_const_add_perturbation_lower_bound
    {α A : ℂ} (hα : α ≠ 0) (hA : A ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c_low > (0 : ℝ), ∃ c_pert > (0 : ℝ),
      ∀ {ρ : ℂ} {g : ℂ → ℂ},
        AnalyticOnNhd ℂ g (Metric.ball ρ δ) →
        (∀ z ∈ Metric.ball ρ δ, ‖g z‖ ≤ c_pert) →
        (∀ z ∈ Metric.ball ρ δ, (Complex.exp (α * z) - A) + g z ≠ 0) →
        c_low ≤ ‖(Complex.exp (α * ρ) - A) + g ρ‖ := by
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  set r : ℝ := min (δ / 3) (Real.pi / (2 * ‖α‖))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_le_d3 : r ≤ δ / 3 := min_le_left _ _
  have hr_le_pi : r ≤ Real.pi / (2 * ‖α‖) := min_le_right _ _
  set c_exp : ℝ := expZeroLowerConst α * r * ‖A‖
  have hc_exp : 0 < c_exp := mul_pos (mul_pos (expZeroLowerConst_pos hα) hr_pos) hA_pos
  set η : ℝ := min (‖A‖ / 4) (‖α‖ * ‖A‖ * δ / 9)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  set c_pert : ℝ := min (c_exp / 2) (η / 2)
  have hc_pert : 0 < c_pert := lt_min (by positivity) (by positivity)
  refine ⟨η / 2, by positivity, c_pert, hc_pert, fun {ρ} {g} hg_an hg_bnd h_no_zero ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hexp_lt : ‖Complex.exp (α * ρ) - A‖ < η := by
    calc
      ‖Complex.exp (α * ρ) - A‖
          = ‖((Complex.exp (α * ρ) - A) + g ρ) - g ρ‖ := by congr 1; ring
      _ ≤ ‖(Complex.exp (α * ρ) - A) + g ρ‖ + ‖g ρ‖ := norm_sub_le _ _
      _ < η / 2 + c_pert := add_lt_add_of_lt_of_le hlt (hg_bnd ρ (Metric.mem_ball_self hδ))
      _ ≤ η := by linarith [min_le_right (c_exp / 2) (η / 2)]
  set u : ℂ := (Complex.exp (α * ρ) - A) / A
  have hu_le_quarter : ‖u‖ ≤ 1 / 4 := by
    rw [norm_div, div_le_iff₀ hA_pos]
    have h1 : η ≤ ‖A‖ / 4 := min_le_left _ _
    linarith
  have hu_le_half : ‖u‖ ≤ 1 / 2 := by linarith
  have h1u_ne : 1 + u ≠ 0 := by
    intro h0
    have hnorm : ‖u‖ = 1 := by
      rw [show u = -1 from eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    linarith
  set L₀ : ℂ := Complex.log (1 + u)
  have hexp_eq : Complex.exp (α * ρ - Complex.log A) = Complex.exp L₀ := by
    rw [Complex.exp_log h1u_ne, Complex.exp_sub, Complex.exp_log hA]
    dsimp only [u]
    field_simp [hA]
    ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  set w₀ : ℂ := (Complex.log A + (k : ℂ) * (2 * Real.pi * Complex.I)) / α
  have hw₀_root : Complex.exp (α * w₀) - A = 0 := by
    have haw : α * w₀ = Complex.log A + (k : ℂ) * (2 * Real.pi * Complex.I) :=
      mul_div_cancel₀ _ hα
    rw [haw, Complex.exp_add, Complex.exp_log hA, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      sub_self]
  have hdiff_eq : α * (ρ - w₀) = L₀ := by
    have haw : α * w₀ = Complex.log A + (k : ℂ) * (2 * Real.pi * Complex.I) :=
      mul_div_cancel₀ _ hα
    linear_combination hk - haw
  have hL₀_le : ‖L₀‖ ≤ (3 / 2) * ‖u‖ := Complex.norm_log_one_add_half_le_self hu_le_half
  have hdist_w₀ : ‖ρ - w₀‖ ≤ δ / 6 := by
    have hnorm_prod : ‖α‖ * ‖ρ - w₀‖ = ‖L₀‖ := by rw [← norm_mul, hdiff_eq]
    have hη_le : η ≤ ‖α‖ * ‖A‖ * δ / 9 := min_le_right _ _
    have hu_bound : ‖u‖ ≤ ‖α‖ * δ / 9 := by
      rw [norm_div, div_le_iff₀ hA_pos]
      calc
        ‖Complex.exp (α * ρ) - A‖ ≤ η := hexp_lt.le
        _ ≤ ‖α‖ * ‖A‖ * δ / 9 := hη_le
        _ = (‖α‖ * δ / 9) * ‖A‖ := by ring
    have hmul_le : ‖α‖ * ‖ρ - w₀‖ ≤ ‖α‖ * (δ / 6) := by
      calc
        ‖α‖ * ‖ρ - w₀‖ = ‖L₀‖ := hnorm_prod
        _ ≤ (3 / 2) * ‖u‖ := hL₀_le
        _ ≤ (3 / 2) * (‖α‖ * δ / 9) := by gcongr
        _ = ‖α‖ * (δ / 6) := by ring
    exact le_of_mul_le_mul_left hmul_le hα_pos
  have hcball_sub : Metric.closedBall w₀ r ⊆ Metric.ball ρ δ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖z - ρ‖ = ‖(z - w₀) - (ρ - w₀)‖ := by congr 1; ring
      _ ≤ ‖z - w₀‖ + ‖ρ - w₀‖ := norm_sub_le _ _
      _ < δ := by linarith
  let f : ℂ → ℂ := fun z ↦ Complex.exp (α * z) - A
  have hf_diff : DifferentiableOn ℂ f (Metric.ball w₀ (r + 1)) := by
    intro z _
    dsimp only [f]
    fun_prop
  have hf_an : AnalyticOnNhd ℂ f (Metric.closedBall w₀ r) :=
    (hf_diff.analyticOnNhd isOpen_ball).mono (Metric.closedBall_subset_ball (by linarith))
  have hf'w₀ : deriv f w₀ ≠ 0 := by
    have hd : HasDerivAt f (α * Complex.exp (α * w₀)) w₀ := by
      have h1 : HasDerivAt (fun z : ℂ ↦ α * z) α w₀ := by
        simpa using (hasDerivAt_id w₀).const_mul α
      simpa [f, mul_comm] using (Complex.hasDerivAt_exp (α * w₀)).comp w₀ h1 |>.sub_const A
    rw [hd.deriv, sub_eq_zero.mp hw₀_root]
    exact mul_ne_zero hα hA
  have hf_uniq : ∀ z ∈ Metric.closedBall w₀ r, f z = 0 → z = w₀ := by
    intro z hz hfz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hexp_one : Complex.exp (α * (z - w₀)) = 1 := by
      rw [mul_sub, Complex.exp_sub, sub_eq_zero.mp hfz, sub_eq_zero.mp hw₀_root, div_self hA]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_one
    have hm0 : m = 0 := by
      by_contra hm_ne
      have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
      have hnorm_m : 2 * Real.pi ≤ ‖(m : ℂ) * (2 * Real.pi * Complex.I)‖ := by
        rw [norm_mul, Complex.norm_intCast, show (2 * (Real.pi : ℂ) * Complex.I) =
          (((2 * Real.pi : ℝ) : ℂ) * Complex.I) by push_cast; rfl, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Complex.norm_I, mul_one]
        nlinarith [Real.pi_pos]
      have hnorm_le : ‖α * (z - w₀)‖ ≤ Real.pi / 2 := by
        rw [norm_mul]
        calc
          ‖α‖ * ‖z - w₀‖ ≤ ‖α‖ * r := mul_le_mul_of_nonneg_left hz hα_pos.le
          _ ≤ ‖α‖ * (Real.pi / (2 * ‖α‖)) := mul_le_mul_of_nonneg_left hr_le_pi hα_pos.le
          _ = Real.pi / 2 := by field_simp [hα_pos.ne']
      rw [← hm] at hnorm_m
      linarith [Real.pi_pos]
    rw [hm0, Int.cast_zero, zero_mul] at hm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hα)
  have hs : ∀ z ∈ Metric.sphere w₀ r, ‖g z‖ < ‖f z‖ := by
    intro z hz
    have hz_ball : z ∈ Metric.ball ρ δ := hcball_sub (Metric.sphere_subset_closedBall hz)
    have hlow := exp_sub_const_simple_zero_lower_bound hA hα hw₀_root hr_pos hr_le_pi hz
    calc
      ‖g z‖ ≤ c_pert := hg_bnd z hz_ball
      _ ≤ c_exp / 2 := min_le_left _ _
      _ < c_exp := by linarith
      _ ≤ ‖f z‖ := hlow
  obtain ⟨_, z₀, hz₀_ball, ⟨hz₀_root, _⟩, _⟩ :=
    existsUnique_simple_zero_of_rouche_ball hr_pos hf_an
      (hg_an.mono hcball_sub) hw₀_root hf'w₀ hf_uniq hs
  exact h_no_zero z₀ (hcball_sub (Metric.ball_subset_closedBall hz₀_ball)) hz₀_root

private lemma norm_exp_sub_const_mul_exp_ge {A : ℂ} (hA : A ≠ 0) (a ρ : ℂ) (u : ℝ)
    {M : ℝ} (hM : Real.exp (2 * M) ≥ 2 * (1 + ‖A‖) / min 1 ‖A‖)
    (hAu : M ≤ |(ρ * a).im| * u) :
    (min 1 ‖A‖ / 2) * ‖expGrowthE a ρ u‖ ≤
      ‖Complex.exp (-Complex.I * ρ * a * u) - A * Complex.exp (Complex.I * ρ * a * u)‖ := by
  have hmin_pos : 0 < min 1 ‖A‖ := lt_min zero_lt_one (norm_pos_iff.mpr hA)
  have hE_eq : ‖expGrowthE a ρ u‖ = Real.exp (|(ρ * a).im| * u) := norm_expGrowthE a ρ u
  have hEp : ‖Complex.exp (Complex.I * ρ * a * (u : ℂ))‖ = Real.exp (-(ρ * a).im * u) := by
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hEn : ‖Complex.exp (-Complex.I * ρ * a * (u : ℂ))‖ = Real.exp ((ρ * a).im * u) := by
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hinv_le : Real.exp (-|(ρ * a).im| * u) ≤
      (min 1 ‖A‖ / (2 * (1 + ‖A‖))) * Real.exp (|(ρ * a).im| * u) := by
    have h2M : 2 * M ≤ 2 * (|(ρ * a).im| * u) := by linarith
    have hexp2 : 2 * (1 + ‖A‖) / min 1 ‖A‖ ≤ Real.exp (2 * (|(ρ * a).im| * u)) :=
      hM.trans (Real.exp_le_exp.mpr h2M)
    rw [div_le_iff₀ hmin_pos] at hexp2
    have hid : Real.exp (2 * (|(ρ * a).im| * u)) =
        Real.exp (|(ρ * a).im| * u) * Real.exp (|(ρ * a).im| * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hneg : Real.exp (-|(ρ * a).im| * u) = (Real.exp (|(ρ * a).im| * u))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hpos : 0 < Real.exp (|(ρ * a).im| * u) := Real.exp_pos _
    have hdiv : 1 ≤ (min 1 ‖A‖ / (2 * (1 + ‖A‖))) * Real.exp (2 * (|(ρ * a).im| * u)) := by
      rw [div_mul_eq_mul_div, one_le_div (by positivity)]
      linarith
    rw [hneg]
    calc
      (Real.exp (|(ρ * a).im| * u))⁻¹
          = 1 * (Real.exp (|(ρ * a).im| * u))⁻¹ := (one_mul _).symm
      _ ≤ ((min 1 ‖A‖ / (2 * (1 + ‖A‖))) * Real.exp (2 * (|(ρ * a).im| * u))) *
            (Real.exp (|(ρ * a).im| * u))⁻¹ := by gcongr
      _ = (min 1 ‖A‖ / (2 * (1 + ‖A‖))) * Real.exp (|(ρ * a).im| * u) := by
            rw [hid, mul_assoc, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
  rcases le_or_gt 0 (ρ * a).im with him | him
  · have habs : |(ρ * a).im| = (ρ * a).im := abs_of_nonneg him
    have hEn_eq : ‖Complex.exp (-Complex.I * ρ * a * (u : ℂ))‖ =
        Real.exp (|(ρ * a).im| * u) := by rw [hEn, habs]
    rw [hE_eq, ← hEn_eq]
    have hrev : ‖Complex.exp (-Complex.I * ρ * a * u)‖ -
        ‖A * Complex.exp (Complex.I * ρ * a * u)‖ ≤
        ‖Complex.exp (-Complex.I * ρ * a * u) - A * Complex.exp (Complex.I * ρ * a * u)‖ :=
      norm_sub_norm_le _ _
    have hA_term : ‖A * Complex.exp (Complex.I * ρ * a * u)‖ ≤
        (1 / 2) * ‖Complex.exp (-Complex.I * ρ * a * u)‖ := by
      rw [norm_mul, hEp, show -(ρ * a).im * u = -|(ρ * a).im| * u by rw [habs], hEn_eq]
      calc
        ‖A‖ * Real.exp (-|(ρ * a).im| * u)
            ≤ ‖A‖ * ((min 1 ‖A‖ / (2 * (1 + ‖A‖))) * Real.exp (|(ρ * a).im| * u)) :=
              mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _)
        _ ≤ (1 + ‖A‖) * ((1 / (2 * (1 + ‖A‖))) * Real.exp (|(ρ * a).im| * u)) := by
          gcongr
          · linarith [norm_nonneg A]
          · exact min_le_left _ _
        _ = (1 / 2) * Real.exp (|(ρ * a).im| * u) := by
          field_simp [(by positivity : (1 + ‖A‖) ≠ 0)]
    calc
      (min 1 ‖A‖ / 2) * ‖Complex.exp (-Complex.I * ρ * a * u)‖
          ≤ (1 / 2) * ‖Complex.exp (-Complex.I * ρ * a * u)‖ := by
        gcongr; exact min_le_left _ _
      _ ≤ ‖Complex.exp (-Complex.I * ρ * a * u)‖ - ‖A * Complex.exp (Complex.I * ρ * a * u)‖ := by
        linarith
      _ ≤ ‖Complex.exp (-Complex.I * ρ * a * u) - A * Complex.exp (Complex.I * ρ * a * u)‖ := hrev
  · have habs : |(ρ * a).im| = -(ρ * a).im := abs_of_neg him
    have hEp_eq : ‖Complex.exp (Complex.I * ρ * a * (u : ℂ))‖ =
        Real.exp (|(ρ * a).im| * u) := by rw [hEp, habs]
    rw [hE_eq, ← hEp_eq]
    have hrev : ‖A * Complex.exp (Complex.I * ρ * a * u)‖ -
        ‖Complex.exp (-Complex.I * ρ * a * u)‖ ≤
        ‖Complex.exp (-Complex.I * ρ * a * u) - A * Complex.exp (Complex.I * ρ * a * u)‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have hn_term : ‖Complex.exp (-Complex.I * ρ * a * u)‖ ≤
        (‖A‖ / 2) * ‖Complex.exp (Complex.I * ρ * a * u)‖ := by
      rw [hEn, show (ρ * a).im * u = -|(ρ * a).im| * u by rw [habs]; ring, hEp_eq]
      have hcoef : min 1 ‖A‖ / (2 * (1 + ‖A‖)) ≤ ‖A‖ / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        calc
          min 1 ‖A‖ * 2 ≤ ‖A‖ * 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) zero_le_two
          _ ≤ ‖A‖ * (2 * (1 + ‖A‖)) := by nlinarith [norm_nonneg A]
      calc
        Real.exp (-|(ρ * a).im| * u)
            ≤ (min 1 ‖A‖ / (2 * (1 + ‖A‖))) * Real.exp (|(ρ * a).im| * u) := hinv_le
        _ ≤ (‖A‖ / 2) * Real.exp (|(ρ * a).im| * u) := by gcongr
    rw [norm_mul] at hrev
    calc
      (min 1 ‖A‖ / 2) * ‖Complex.exp (Complex.I * ρ * a * u)‖
          ≤ (‖A‖ / 2) * ‖Complex.exp (Complex.I * ρ * a * u)‖ := by
        gcongr; exact min_le_right _ _
      _ ≤ ‖A‖ * ‖Complex.exp (Complex.I * ρ * a * u)‖ -
            ‖Complex.exp (-Complex.I * ρ * a * u)‖ := by linarith
      _ ≤ ‖Complex.exp (-Complex.I * ρ * a * u) - A * Complex.exp (Complex.I * ρ * a * u)‖ := hrev

private lemma charDelta_lower_of_axis_margin (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) {δ : ℝ} (hδ : 0 < δ)
    (a_dom a_sub : ℂ) (l_dom l_sub s_real : ℝ)
    (ha_dom : a_dom ≠ 0) (ha_sub : a_sub ≠ 0) (hl_dom : 0 < l_dom) (hl_sub : 0 < l_sub)
    (hs_real : s_real = 1 ∨ s_real = -1)
    (ω_lead A : ℂ) (hω : ω_lead ≠ 0) (hA : A ≠ 0)
    (hLead : ∀ z : ℂ, charDeltaLead L z =
      (-Complex.I * z / 4) * ω_lead *
        Complex.exp (-(s_real : ℂ) * Complex.I * z * a_dom * l_dom) *
        Complex.exp (Complex.I * z * a_sub * l_sub) *
        ((Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - A) +
         (Complex.exp ((s_real : ℂ) * Complex.I * z * a_dom * l_dom) /
          Complex.exp (-(s_real : ℂ) * Complex.I * z * a_dom * l_dom)) *
           (A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - 1)))
    (hExpNorm : ∀ z : ℂ, ‖expGrowthE L.a₁ z L.l₁‖ * ‖expGrowthE L.a₂ z L.l₂‖ =
      ‖expGrowthE a_dom z l_dom‖ * ‖expGrowthE a_sub z l_sub‖)
    {c_axis : ℝ} (hc_axis : 0 < c_axis) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ ρ ∈ offSpectrumGDelta L δ, ρ₀ ≤ ‖ρ‖ →
      c_axis * ‖ρ‖ ≤ s_real * (ρ * a_dom).im →
      c * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ ≤
        ‖L.charDelta (ρ ^ 2)‖ := by
  obtain ⟨ρ_as, hρ_as, C_as, hC_as, hΔ_as⟩ := charDelta_asymptotics L F
  set α : ℂ := -2 * Complex.I * a_sub * l_sub
  have hα : α ≠ 0 := by
    simp only [α]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
      Complex.I_ne_zero) ha_sub) (Complex.ofReal_ne_zero.mpr hl_sub.ne')
  obtain ⟨c_low, hc_low, c_pert, hc_pert, hrouche⟩ :=
    exp_sub_const_add_perturbation_lower_bound hα hA hδ
  have hω_pos : 0 < ‖ω_lead‖ := norm_pos_iff.mpr hω
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hmin_pos : 0 < min 1 ‖A‖ := lt_min zero_lt_one hA_pos
  set M_cut : ℝ := Real.log (2 * (1 + ‖A‖) / min 1 ‖A‖ + 1) + 1
  have hM_cut_pos : 0 < M_cut := by
    have h1 : (1 : ℝ) < 2 * (1 + ‖A‖) / min 1 ‖A‖ + 1 := lt_add_of_pos_left 1 (by positivity)
    linarith [Real.log_pos h1]
  have hM_exp : Real.exp (2 * M_cut) ≥ 2 * (1 + ‖A‖) / min 1 ‖A‖ := by
    have h1 : Real.log (2 * (1 + ‖A‖) / min 1 ‖A‖ + 1) ≤ 2 * M_cut := by
      dsimp only [M_cut]; linarith
    have h2 : 2 * (1 + ‖A‖) / min 1 ‖A‖ + 1 ≤ Real.exp (2 * M_cut) := by
      rw [← Real.exp_log (by positivity : 0 < 2 * (1 + ‖A‖) / min 1 ‖A‖ + 1)]
      exact Real.exp_le_exp.mpr h1
    linarith
  set M_ball : ℝ := Real.exp (M_cut + δ * ‖a_sub‖ * l_sub)
  have hM_ball_ge1 : 1 ≤ M_ball := Real.one_le_exp (by positivity)
  set C_g : ℝ := (c_axis * l_dom)⁻¹ * (‖A‖ * M_ball ^ 2 + 1) +
    8 * C_as * M_ball ^ 2 / ‖ω_lead‖
  have hC_g : 0 ≤ C_g := by positivity
  set c_far : ℝ := ‖ω_lead‖ * min 1 ‖A‖ / 32
  have hc_far : 0 < c_far := by positivity
  set c_near : ℝ := ‖ω_lead‖ * c_low / (4 * M_ball ^ 2)
  have hc_near : 0 < c_near := by positivity
  set c : ℝ := min c_far c_near
  have hc : 0 < c := lt_min hc_far hc_near
  set K_far : ℝ := (1 + ‖A‖) / (c_axis * l_dom * (min 1 ‖A‖ / 4))
  set ρ₀ : ℝ := max (max (max (2 * ρ_as + 2 * δ + 1) (2 * δ * ‖a_dom‖ / c_axis + 1))
    (max K_far (32 * C_as / (‖ω_lead‖ * min 1 ‖A‖)))) (C_g / c_pert + 1)
  have hρ₀ : 1 ≤ ρ₀ := by
    have h1 : 1 ≤ 2 * ρ_as + 2 * δ + 1 := by linarith
    exact h1.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨ρ₀, hρ₀, c, hc, fun ρ hρ_off hρ_norm hρ_dom ↦ ?_⟩
  have hρ_1 : 1 ≤ ‖ρ‖ := le_trans hρ₀ hρ_norm
  have hρ_pos : 0 < ‖ρ‖ := by linarith
  have hρ_as : ρ_as ≤ ‖ρ‖ := by
    have h1 : ρ_as ≤ 2 * ρ_as + 2 * δ + 1 := by linarith
    exact h1.trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_left _ _).trans hρ_norm)))
  have hratio_bnd : ∀ z : ℂ, (c_axis / 2) * ‖ρ‖ ≤ s_real * (z * a_dom).im →
      ‖Complex.exp ((s_real : ℂ) * Complex.I * z * a_dom * l_dom) /
        Complex.exp (-(s_real : ℂ) * Complex.I * z * a_dom * l_dom)‖ ≤
        (c_axis * l_dom * ‖ρ‖)⁻¹ := by
    intro z hz
    have heq : Complex.exp ((s_real : ℂ) * Complex.I * z * a_dom * l_dom) /
        Complex.exp (-(s_real : ℂ) * Complex.I * z * a_dom * l_dom) =
        Complex.exp (2 * (s_real : ℂ) * Complex.I * z * a_dom * l_dom) := by
      rw [← Complex.exp_sub]; congr 1; ring
    have hre : (2 * (s_real : ℂ) * Complex.I * z * a_dom * (l_dom : ℂ)).re =
        -(2 * (s_real * (z * a_dom).im) * l_dom) := by
      simp [Complex.mul_re]; ring
    rw [heq, Complex.norm_exp, hre, Real.exp_neg]
    have h1 : c_axis * l_dom * ‖ρ‖ ≤ 2 * (s_real * (z * a_dom).im) * l_dom := by nlinarith
    have h2 : 2 * (s_real * (z * a_dom).im) * l_dom ≤
        Real.exp (2 * (s_real * (z * a_dom).im) * l_dom) := by
      linarith [Real.add_one_le_exp (2 * (s_real * (z * a_dom).im) * l_dom)]
    exact inv_anti₀ (by positivity) (h1.trans h2)
  have hEdom_eq : ∀ z : ℂ, c_axis / 2 * ‖ρ‖ ≤ s_real * (z * a_dom).im →
      ‖Complex.exp (-(s_real : ℂ) * Complex.I * z * a_dom * l_dom)‖ =
        ‖expGrowthE a_dom z l_dom‖ := by
    intro z hz
    have him_pos : 0 < s_real * (z * a_dom).im := lt_of_lt_of_le (by positivity) hz
    rw [norm_expGrowthE, Complex.norm_exp]
    have hre : (-(s_real : ℂ) * Complex.I * z * a_dom * (l_dom : ℂ)).re =
        s_real * (z * a_dom).im * l_dom := by
      simp [Complex.mul_re]; ring
    rw [hre]
    rcases hs_real with rfl | rfl
    · simp only [one_mul] at him_pos ⊢; rw [abs_of_pos him_pos]
    · simp only [neg_mul, one_mul, Left.neg_pos_iff] at him_pos ⊢
      rw [abs_of_neg him_pos, neg_mul]
  rcases le_or_gt M_cut (|(ρ * a_sub).im| * l_sub) with hfar | hnear
  · have hρ_dom' : (c_axis / 2) * ‖ρ‖ ≤ s_real * (ρ * a_dom).im := by nlinarith
    have hrat_ρ := hratio_bnd ρ hρ_dom'
    have hEdom_ρ := hEdom_eq ρ hρ_dom'
    set Ep_sub := Complex.exp (Complex.I * ρ * a_sub * l_sub)
    set En_sub := Complex.exp (-Complex.I * ρ * a_sub * l_sub)
    have hEp_ne : Ep_sub ≠ 0 := Complex.exp_ne_zero _
    have hmain_ge : (min 1 ‖A‖ / 2) * ‖expGrowthE a_sub ρ l_sub‖ ≤
        ‖Ep_sub * (Complex.exp (-2 * Complex.I * a_sub * l_sub * ρ) - A)‖ := by
      have hid : Ep_sub * (Complex.exp (-2 * Complex.I * a_sub * l_sub * ρ) - A) =
          En_sub - A * Ep_sub := by
        dsimp only [Ep_sub, En_sub]
        have h1 : Complex.exp (Complex.I * ρ * a_sub * l_sub) *
            Complex.exp (-2 * Complex.I * a_sub * l_sub * ρ) =
            Complex.exp (-Complex.I * ρ * a_sub * l_sub) := by
          rw [← Complex.exp_add]; congr 1; ring
        linear_combination h1
      rw [hid]
      exact norm_exp_sub_const_mul_exp_ge hA a_sub ρ l_sub hM_exp hfar
    have hsub_le : ‖Ep_sub * ((Complex.exp ((s_real : ℂ) * Complex.I * ρ * a_dom * l_dom) /
          Complex.exp (-(s_real : ℂ) * Complex.I * ρ * a_dom * l_dom)) *
          (A * Complex.exp (-2 * Complex.I * a_sub * l_sub * ρ) - 1))‖ ≤
        (min 1 ‖A‖ / 4) * ‖expGrowthE a_sub ρ l_sub‖ := by
      have hid : Ep_sub * ((Complex.exp ((s_real : ℂ) * Complex.I * ρ * a_dom * l_dom) /
            Complex.exp (-(s_real : ℂ) * Complex.I * ρ * a_dom * l_dom)) *
            (A * Complex.exp (-2 * Complex.I * a_sub * l_sub * ρ) - 1)) =
          (Complex.exp ((s_real : ℂ) * Complex.I * ρ * a_dom * l_dom) /
            Complex.exp (-(s_real : ℂ) * Complex.I * ρ * a_dom * l_dom)) *
            (A * En_sub - Ep_sub) := by
        dsimp only [Ep_sub, En_sub]
        have h1 : Complex.exp (Complex.I * ρ * a_sub * l_sub) *
            Complex.exp (-2 * Complex.I * a_sub * l_sub * ρ) =
            Complex.exp (-Complex.I * ρ * a_sub * l_sub) := by
          rw [← Complex.exp_add]; congr 1; ring
        linear_combination (Complex.exp ((s_real : ℂ) * Complex.I * ρ * a_dom * l_dom) /
          Complex.exp (-(s_real : ℂ) * Complex.I * ρ * a_dom * l_dom)) * A * h1
      obtain ⟨hp, hn⟩ := norm_cexp_I_mul_le_norm_expGrowthE a_sub ρ hl_sub.le
      have hAnp : ‖A * En_sub - Ep_sub‖ ≤ (1 + ‖A‖) * ‖expGrowthE a_sub ρ l_sub‖ := by
        calc
          ‖A * En_sub - Ep_sub‖ ≤ ‖A * En_sub‖ + ‖Ep_sub‖ := norm_sub_le _ _
          _ = ‖A‖ * ‖En_sub‖ + ‖Ep_sub‖ := by rw [norm_mul]
          _ ≤ ‖A‖ * ‖expGrowthE a_sub ρ l_sub‖ + ‖expGrowthE a_sub ρ l_sub‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hn (norm_nonneg _)) hp
          _ = (1 + ‖A‖) * ‖expGrowthE a_sub ρ l_sub‖ := by ring
      have hK_le : K_far ≤ ‖ρ‖ :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hρ_norm))
      have hrat_small : (c_axis * l_dom * ‖ρ‖)⁻¹ * (1 + ‖A‖) ≤ min 1 ‖A‖ / 4 := by
        dsimp only [K_far] at hK_le
        rw [div_le_iff₀ (by positivity)] at hK_le
        calc
          (c_axis * l_dom * ‖ρ‖)⁻¹ * (1 + ‖A‖)
              = (1 + ‖A‖) / (c_axis * l_dom * ‖ρ‖) := by ring
          _ ≤ min 1 ‖A‖ / 4 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
      rw [hid, norm_mul]
      calc
        ‖Complex.exp ((s_real : ℂ) * Complex.I * ρ * a_dom * l_dom) /
              Complex.exp (-(s_real : ℂ) * Complex.I * ρ * a_dom * l_dom)‖ *
            ‖A * En_sub - Ep_sub‖
            ≤ (c_axis * l_dom * ‖ρ‖)⁻¹ * ((1 + ‖A‖) * ‖expGrowthE a_sub ρ l_sub‖) :=
          mul_le_mul hrat_ρ hAnp (norm_nonneg _) (by positivity)
        _ = ((c_axis * l_dom * ‖ρ‖)⁻¹ * (1 + ‖A‖)) * ‖expGrowthE a_sub ρ l_sub‖ := by ring
        _ ≤ (min 1 ‖A‖ / 4) * ‖expGrowthE a_sub ρ l_sub‖ := by gcongr
    have hLead_ge : 2 * c_far * ‖ρ‖ * ‖expGrowthE a_dom ρ l_dom‖ *
        ‖expGrowthE a_sub ρ l_sub‖ ≤ ‖charDeltaLead L ρ‖ := by
      have hid : charDeltaLead L ρ = (-Complex.I * ρ / 4) * ω_lead *
          Complex.exp (-(s_real : ℂ) * Complex.I * ρ * a_dom * l_dom) *
          (Ep_sub * (Complex.exp (-2 * Complex.I * a_sub * l_sub * ρ) - A) +
           Ep_sub * ((Complex.exp ((s_real : ℂ) * Complex.I * ρ * a_dom * l_dom) /
             Complex.exp (-(s_real : ℂ) * Complex.I * ρ * a_dom * l_dom)) *
             (A * Complex.exp (-2 * Complex.I * a_sub * l_sub * ρ) - 1))) := by
        rw [hLead ρ]; dsimp only [Ep_sub]; ring
      have hbr_ge : (min 1 ‖A‖ / 4) * ‖expGrowthE a_sub ρ l_sub‖ ≤
          ‖Ep_sub * (Complex.exp (-2 * Complex.I * a_sub * l_sub * ρ) - A) +
           Ep_sub * ((Complex.exp ((s_real : ℂ) * Complex.I * ρ * a_dom * l_dom) /
             Complex.exp (-(s_real : ℂ) * Complex.I * ρ * a_dom * l_dom)) *
             (A * Complex.exp (-2 * Complex.I * a_sub * l_sub * ρ) - 1))‖ := by
        set T₁ := Ep_sub * (Complex.exp (-2 * Complex.I * a_sub * l_sub * ρ) - A)
        set T₂ := Ep_sub * ((Complex.exp ((s_real : ℂ) * Complex.I * ρ * a_dom * l_dom) /
          Complex.exp (-(s_real : ℂ) * Complex.I * ρ * a_dom * l_dom)) *
          (A * Complex.exp (-2 * Complex.I * a_sub * l_sub * ρ) - 1))
        calc
          (min 1 ‖A‖ / 4) * ‖expGrowthE a_sub ρ l_sub‖
              = (min 1 ‖A‖ / 2) * ‖expGrowthE a_sub ρ l_sub‖ -
                  (min 1 ‖A‖ / 4) * ‖expGrowthE a_sub ρ l_sub‖ := by ring
          _ ≤ ‖T₁‖ - ‖T₂‖ := sub_le_sub hmain_ge hsub_le
          _ = ‖T₁‖ - ‖-T₂‖ := by rw [norm_neg]
          _ ≤ ‖T₁ - (-T₂)‖ := norm_sub_norm_le T₁ (-T₂)
          _ = ‖T₁ + T₂‖ := by rw [sub_neg_eq_add]
      have hpre : ‖-Complex.I * ρ / 4‖ = ‖ρ‖ / 4 := by
        rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_ofNat]
      rw [hid, norm_mul, norm_mul, norm_mul, hpre, hEdom_ρ]
      calc
        2 * c_far * ‖ρ‖ * ‖expGrowthE a_dom ρ l_dom‖ * ‖expGrowthE a_sub ρ l_sub‖
            = (‖ρ‖ / 4) * ‖ω_lead‖ * ‖expGrowthE a_dom ρ l_dom‖ *
                ((min 1 ‖A‖ / 4) * ‖expGrowthE a_sub ρ l_sub‖) := by
          dsimp only [c_far]; ring
        _ ≤ _ := by gcongr
    have hAs_le : C_as * ‖expGrowthE a_dom ρ l_dom‖ * ‖expGrowthE a_sub ρ l_sub‖ ≤
        c_far * ‖ρ‖ * ‖expGrowthE a_dom ρ l_dom‖ * ‖expGrowthE a_sub ρ l_sub‖ := by
      have hρ_C : 32 * C_as / (‖ω_lead‖ * min 1 ‖A‖) ≤ ‖ρ‖ :=
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hρ_norm))
      have hC_le_c : C_as ≤ c_far * ‖ρ‖ := by
        rw [div_le_iff₀ (by positivity)] at hρ_C
        calc
          C_as = (32 * C_as) / 32 := by ring
          _ ≤ (‖ρ‖ * (‖ω_lead‖ * min 1 ‖A‖)) / 32 := by gcongr
          _ = c_far * ‖ρ‖ := by dsimp only [c_far]; ring
      calc
        C_as * ‖expGrowthE a_dom ρ l_dom‖ * ‖expGrowthE a_sub ρ l_sub‖
            ≤ (c_far * ‖ρ‖) * ‖expGrowthE a_dom ρ l_dom‖ * ‖expGrowthE a_sub ρ l_sub‖ := by
          gcongr
        _ = c_far * ‖ρ‖ * ‖expGrowthE a_dom ρ l_dom‖ * ‖expGrowthE a_sub ρ l_sub‖ := by ring
    have hΔ_err := hΔ_as ρ hρ_as
    have hΔ_err' : ‖L.charDelta (ρ ^ 2) - charDeltaLead L ρ‖ ≤
        C_as * ‖expGrowthE a_dom ρ l_dom‖ * ‖expGrowthE a_sub ρ l_sub‖ := by
      have h1 : (C_as / ‖ρ‖) * (‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖) =
          C_as * ‖expGrowthE a_dom ρ l_dom‖ * ‖expGrowthE a_sub ρ l_sub‖ := by
        rw [mul_assoc (‖ρ‖), hExpNorm ρ]
        field_simp [hρ_pos.ne']
      exact h1 ▸ hΔ_err
    calc
      c * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖
          = c * ‖ρ‖ * (‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖) := by ring
      _ = c * (‖ρ‖ * ‖expGrowthE a_dom ρ l_dom‖ * ‖expGrowthE a_sub ρ l_sub‖) := by
        rw [hExpNorm ρ]; ring
      _ ≤ c_far * (‖ρ‖ * ‖expGrowthE a_dom ρ l_dom‖ * ‖expGrowthE a_sub ρ l_sub‖) := by
        gcongr; exact min_le_left _ _
      _ = 2 * c_far * ‖ρ‖ * ‖expGrowthE a_dom ρ l_dom‖ * ‖expGrowthE a_sub ρ l_sub‖ -
            c_far * ‖ρ‖ * ‖expGrowthE a_dom ρ l_dom‖ * ‖expGrowthE a_sub ρ l_sub‖ := by ring
      _ ≤ ‖charDeltaLead L ρ‖ - ‖L.charDelta (ρ ^ 2) - charDeltaLead L ρ‖ :=
        sub_le_sub hLead_ge (hΔ_err'.trans hAs_le)
      _ ≤ ‖L.charDelta (ρ ^ 2)‖ := by
        rw [← norm_neg (L.charDelta (ρ ^ 2) - charDeltaLead L ρ), neg_sub]
        simpa using norm_sub_norm_le (charDeltaLead L ρ) (charDeltaLead L ρ - L.charDelta (ρ ^ 2))
  · have hρ_2as : 2 * ρ_as + 2 * δ + 1 ≤ ‖ρ‖ :=
      (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hρ_norm))
    have hρ_dom_margin : 2 * δ * ‖a_dom‖ / c_axis + 1 ≤ ‖ρ‖ :=
      (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hρ_norm))
    have hball_norm : ∀ z ∈ Metric.ball ρ δ, ‖ρ‖ / 2 ≤ ‖z‖ ∧ ρ_as ≤ ‖z‖ ∧ z ≠ 0 := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h1 : ‖ρ‖ / 2 ≤ ‖z‖ := by
        have hsub : ‖ρ‖ - ‖z - ρ‖ ≤ ‖z‖ := by
          rw [← norm_neg (z - ρ), neg_sub]
          simpa using norm_sub_norm_le ρ (ρ - z)
        linarith
      have h2 : ρ_as ≤ ‖z‖ := by linarith
      exact ⟨h1, h2, norm_pos_iff.mp (by linarith)⟩
    have hball_dom : ∀ z ∈ Metric.ball ρ δ, (c_axis / 2) * ‖ρ‖ ≤ s_real * (z * a_dom).im := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have him_diff : |(z * a_dom).im - (ρ * a_dom).im| ≤ δ * ‖a_dom‖ := by
        calc
          |(z * a_dom).im - (ρ * a_dom).im| = |((z - ρ) * a_dom).im| := by
            congr 1; simp [sub_mul]
          _ ≤ ‖(z - ρ) * a_dom‖ := Complex.abs_im_le_norm _
          _ = ‖z - ρ‖ * ‖a_dom‖ := norm_mul _ _
          _ ≤ δ * ‖a_dom‖ := mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)
      have hs_abs : |s_real| = 1 := by rcases hs_real with rfl | rfl <;> simp
      have hs_diff : |s_real * (z * a_dom).im - s_real * (ρ * a_dom).im| ≤ δ * ‖a_dom‖ := by
        rw [← mul_sub, abs_mul, hs_abs, one_mul]; exact him_diff
      have hδ_le : δ * ‖a_dom‖ ≤ (c_axis / 2) * ‖ρ‖ := by
        have h1 : 2 * δ * ‖a_dom‖ + c_axis ≤ ‖ρ‖ * c_axis := by
          calc
            2 * δ * ‖a_dom‖ + c_axis = (2 * δ * ‖a_dom‖ / c_axis + 1) * c_axis := by
              field_simp [hc_axis.ne']
            _ ≤ ‖ρ‖ * c_axis := mul_le_mul_of_nonneg_right hρ_dom_margin hc_axis.le
        linarith
      linarith [(abs_le.mp hs_diff).1]
    have hball_sub : ∀ z ∈ Metric.ball ρ δ,
        ‖expGrowthE a_sub z l_sub‖ ≤ M_ball ∧
        ‖Complex.exp (Complex.I * z * a_sub * l_sub)‖ ≤ M_ball ∧
        ‖Complex.exp (-Complex.I * z * a_sub * l_sub)‖ ≤ M_ball ∧
        ‖Complex.exp (-2 * Complex.I * a_sub * l_sub * z)‖ ≤ M_ball ^ 2 := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have him_z : |(z * a_sub).im| * l_sub ≤ M_cut + δ * ‖a_sub‖ * l_sub := by
        have him_diff : |(z * a_sub).im - (ρ * a_sub).im| ≤ δ * ‖a_sub‖ := by
          calc
            |(z * a_sub).im - (ρ * a_sub).im| = |((z - ρ) * a_sub).im| := by
              congr 1; simp [sub_mul]
            _ ≤ ‖(z - ρ) * a_sub‖ := Complex.abs_im_le_norm _
            _ = ‖z - ρ‖ * ‖a_sub‖ := norm_mul _ _
            _ ≤ δ * ‖a_sub‖ := mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)
        have him_abs : |(z * a_sub).im| ≤ |(ρ * a_sub).im| + δ * ‖a_sub‖ := by
          have htri := abs_add_le (ρ * a_sub).im ((z * a_sub).im - (ρ * a_sub).im)
          have heq : (ρ * a_sub).im + ((z * a_sub).im - (ρ * a_sub).im) = (z * a_sub).im := by
            ring
          rw [heq] at htri
          linarith
        nlinarith [hl_sub]
      have hE_le : ‖expGrowthE a_sub z l_sub‖ ≤ M_ball := by
        rw [norm_expGrowthE]; exact Real.exp_le_exp.mpr him_z
      obtain ⟨hp, hn⟩ := norm_cexp_I_mul_le_norm_expGrowthE a_sub z hl_sub.le
      have h2n : ‖Complex.exp (-2 * Complex.I * a_sub * l_sub * z)‖ ≤ M_ball ^ 2 := by
        have heq : Complex.exp (-2 * Complex.I * a_sub * l_sub * z) =
            Complex.exp (-Complex.I * z * a_sub * l_sub) *
              Complex.exp (-Complex.I * z * a_sub * l_sub) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [heq, norm_mul, sq]
        exact mul_le_mul (hn.trans hE_le) (hn.trans hE_le) (norm_nonneg _) (by positivity)
      exact ⟨hE_le, hp.trans hE_le, hn.trans hE_le, h2n⟩
    let denom : ℂ → ℂ := fun z ↦
      (-Complex.I * z / 4) * ω_lead *
        Complex.exp (-(s_real : ℂ) * Complex.I * z * a_dom * l_dom) *
        Complex.exp (Complex.I * z * a_sub * l_sub)
    let H : ℂ → ℂ := fun z ↦ L.charDelta (z ^ 2) / denom z
    let g : ℂ → ℂ := fun z ↦ H z - (Complex.exp (α * z) - A)
    have hdenom_ne : ∀ z ∈ Metric.ball ρ δ, denom z ≠ 0 := by
      intro z hz
      obtain ⟨_, _, hz_ne⟩ := hball_norm z hz
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero
        (neg_ne_zero.mpr Complex.I_ne_zero) hz_ne) (by norm_num)) hω)
        (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
    have hdenom_diff : Differentiable ℂ denom := by
      dsimp only [denom]
      fun_prop
    have hH_diff : DifferentiableOn ℂ H (Metric.ball ρ δ) := by
      intro z hz
      exact ((L.differentiable_charDelta.comp (differentiable_pow 2)).differentiableAt.div
        (hdenom_diff.differentiableAt) (hdenom_ne z hz)).differentiableWithinAt
    have hf_diff : DifferentiableOn ℂ (fun z ↦ Complex.exp (α * z) - A) (Metric.ball ρ δ) := by
      intro z _
      fun_prop
    have hg_an : AnalyticOnNhd ℂ g (Metric.ball ρ δ) :=
      (hH_diff.analyticOnNhd isOpen_ball).sub (hf_diff.analyticOnNhd isOpen_ball)
    have hg_bnd : ∀ z ∈ Metric.ball ρ δ, ‖g z‖ ≤ c_pert := by
      intro z hz
      obtain ⟨hz_half, hz_as, hz_ne⟩ := hball_norm z hz
      have hz_dom := hball_dom z hz
      obtain ⟨hEsub_le, _, hEnsub_le, hE2n_le⟩ := hball_sub z hz
      have hrat_z := hratio_bnd z hz_dom
      have hEdom_z := hEdom_eq z hz_dom
      have hid_g : g z =
          (Complex.exp ((s_real : ℂ) * Complex.I * z * a_dom * l_dom) /
            Complex.exp (-(s_real : ℂ) * Complex.I * z * a_dom * l_dom)) *
            (A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - 1) +
          (L.charDelta (z ^ 2) - charDeltaLead L z) / denom z := by
        have hd_ne := hdenom_ne z hz
        have hα_eq : Complex.exp (α * z) =
            Complex.exp (-(2 * Complex.I * a_sub * (l_sub : ℂ) * z)) := by
          dsimp only [α]; congr 1; ring
        dsimp only [g, H, denom] at hd_ne ⊢
        rw [hLead z, hα_eq]
        field_simp [hd_ne]
        ring
      have ht1 : ‖(Complex.exp ((s_real : ℂ) * Complex.I * z * a_dom * l_dom) /
            Complex.exp (-(s_real : ℂ) * Complex.I * z * a_dom * l_dom)) *
            (A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - 1)‖ ≤
          ((c_axis * l_dom)⁻¹ * (‖A‖ * M_ball ^ 2 + 1)) / ‖ρ‖ := by
        have hbr : ‖A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - 1‖ ≤
            ‖A‖ * M_ball ^ 2 + 1 := by
          calc
            ‖A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - 1‖
                ≤ ‖A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z)‖ + ‖(1 : ℂ)‖ :=
              norm_sub_le _ _
            _ = ‖A‖ * ‖Complex.exp (-2 * Complex.I * a_sub * l_sub * z)‖ + 1 := by
              rw [norm_mul, norm_one]
            _ ≤ ‖A‖ * M_ball ^ 2 + 1 := by gcongr
        rw [norm_mul]
        calc
          _ ≤ (c_axis * l_dom * ‖ρ‖)⁻¹ * (‖A‖ * M_ball ^ 2 + 1) :=
            mul_le_mul hrat_z hbr (norm_nonneg _) (by positivity)
          _ = ((c_axis * l_dom)⁻¹ * (‖A‖ * M_ball ^ 2 + 1)) / ‖ρ‖ := by ring
      have ht2 : ‖(L.charDelta (z ^ 2) - charDeltaLead L z) / denom z‖ ≤
          (8 * C_as * M_ball ^ 2 / ‖ω_lead‖) / ‖ρ‖ := by
        have hΔ_z := hΔ_as z hz_as
        have hnum_z : ‖L.charDelta (z ^ 2) - charDeltaLead L z‖ ≤
            C_as * ‖expGrowthE a_dom z l_dom‖ * M_ball := by
          have h1 : (C_as / ‖z‖) * (‖z‖ * ‖expGrowthE L.a₁ z L.l₁‖ * ‖expGrowthE L.a₂ z L.l₂‖) =
              C_as * ‖expGrowthE a_dom z l_dom‖ * ‖expGrowthE a_sub z l_sub‖ := by
            rw [mul_assoc (‖z‖), hExpNorm z]; field_simp [hz_ne]
          calc
            ‖L.charDelta (z ^ 2) - charDeltaLead L z‖
                ≤ C_as * ‖expGrowthE a_dom z l_dom‖ * ‖expGrowthE a_sub z l_sub‖ := h1 ▸ hΔ_z
            _ ≤ C_as * ‖expGrowthE a_dom z l_dom‖ * M_ball := by gcongr
        have hEpsub_ge : M_ball⁻¹ ≤ ‖Complex.exp (Complex.I * z * a_sub * l_sub)‖ := by
          have hid : Complex.exp (Complex.I * z * a_sub * l_sub) =
              (Complex.exp (-Complex.I * z * a_sub * l_sub))⁻¹ := by
            rw [← Complex.exp_neg]; congr 1; ring
          rw [hid, norm_inv]
          exact inv_anti₀ (norm_pos_iff.mpr (Complex.exp_ne_zero _)) hEnsub_le
        have hpre : ‖-Complex.I * z / 4‖ = ‖z‖ / 4 := by
          rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_ofNat]
        have hden_ge : (‖ρ‖ / 8) * ‖ω_lead‖ * ‖expGrowthE a_dom z l_dom‖ * M_ball⁻¹ ≤
            ‖denom z‖ := by
          dsimp only [denom]
          rw [norm_mul, norm_mul, norm_mul, hpre, hEdom_z]
          have h1 : ‖ρ‖ / 8 ≤ ‖z‖ / 4 := by linarith
          exact mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 hω_pos.le) (norm_nonneg _))
            hEpsub_ge (by positivity) (by positivity)
        have hden_pos : 0 < (‖ρ‖ / 8) * ‖ω_lead‖ * ‖expGrowthE a_dom z l_dom‖ * M_ball⁻¹ :=
          mul_pos (mul_pos (mul_pos (by positivity) hω_pos)
            (norm_pos_iff.mpr (expGrowthE_ne_zero _ _ _))) (by positivity)
        rw [norm_div]
        calc
          ‖L.charDelta (z ^ 2) - charDeltaLead L z‖ / ‖denom z‖
              ≤ (C_as * ‖expGrowthE a_dom z l_dom‖ * M_ball) /
                  ((‖ρ‖ / 8) * ‖ω_lead‖ * ‖expGrowthE a_dom z l_dom‖ * M_ball⁻¹) :=
            div_le_div₀ (by positivity) hnum_z hden_pos hden_ge
          _ = (8 * C_as * M_ball ^ 2 / ‖ω_lead‖) / ‖ρ‖ := by
            have hEd_ne : ‖expGrowthE a_dom z l_dom‖ ≠ 0 :=
              norm_ne_zero_iff.mpr (expGrowthE_ne_zero _ _ _)
            have hMb_ne : M_ball ≠ 0 := (by positivity : 0 < M_ball).ne'
            field_simp [hρ_pos.ne', hω_pos.ne', hEd_ne, hMb_ne]
      have hCg_le : C_g / ‖ρ‖ ≤ c_pert := by
        have hρ_g : C_g / c_pert + 1 ≤ ‖ρ‖ := (le_max_right _ _).trans hρ_norm
        have h1 : C_g + c_pert ≤ ‖ρ‖ * c_pert := by
          calc
            C_g + c_pert = (C_g / c_pert + 1) * c_pert := by field_simp [hc_pert.ne']
            _ ≤ ‖ρ‖ * c_pert := mul_le_mul_of_nonneg_right hρ_g hc_pert.le
        rw [div_le_iff₀ hρ_pos]
        linarith
      rw [hid_g]
      calc
        ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ ((c_axis * l_dom)⁻¹ * (‖A‖ * M_ball ^ 2 + 1)) / ‖ρ‖ +
              (8 * C_as * M_ball ^ 2 / ‖ω_lead‖) / ‖ρ‖ := add_le_add ht1 ht2
        _ = C_g / ‖ρ‖ := by dsimp only [C_g]; ring
        _ ≤ c_pert := hCg_le
    have hno_zero : ∀ z ∈ Metric.ball ρ δ, (Complex.exp (α * z) - A) + g z ≠ 0 := by
      intro z hz h0
      have heq : H z = (Complex.exp (α * z) - A) + g z := by dsimp only [g]; ring
      rw [← heq] at h0
      have hΔ_z : L.charDelta (z ^ 2) = 0 := (div_eq_zero_iff.mp h0).resolve_right (hdenom_ne z hz)
      rw [Metric.mem_ball, dist_eq_norm, ← norm_neg (z - ρ), neg_sub] at hz
      linarith [hρ_off z hΔ_z]
    have hH_ge : c_low ≤ ‖H ρ‖ := by
      have heq : (Complex.exp (α * ρ) - A) + g ρ = H ρ := by dsimp only [g]; ring
      rw [← heq]
      exact hrouche hg_an hg_bnd hno_zero
    have hρ_ball : ρ ∈ Metric.ball ρ δ := Metric.mem_ball_self hδ
    obtain ⟨hEsub_ρ, _, hEnsub_ρ, _⟩ := hball_sub ρ hρ_ball
    have hEdom_ρ := hEdom_eq ρ (hball_dom ρ hρ_ball)
    have hEpsub_ge : M_ball⁻¹ ≤ ‖Complex.exp (Complex.I * ρ * a_sub * l_sub)‖ := by
      have hid : Complex.exp (Complex.I * ρ * a_sub * l_sub) =
          (Complex.exp (-Complex.I * ρ * a_sub * l_sub))⁻¹ := by
        rw [← Complex.exp_neg]; congr 1; ring
      rw [hid, norm_inv]
      exact inv_anti₀ (norm_pos_iff.mpr (Complex.exp_ne_zero _)) hEnsub_ρ
    have hΔ_eq : L.charDelta (ρ ^ 2) = denom ρ * H ρ :=
      (mul_div_cancel₀ _ (hdenom_ne ρ hρ_ball)).symm
    have hpre : ‖-Complex.I * ρ / 4‖ = ‖ρ‖ / 4 := by
      rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_ofNat]
    rw [hΔ_eq, norm_mul]
    dsimp only [denom]
    rw [norm_mul, norm_mul, norm_mul, hpre, hEdom_ρ]
    calc
      c * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖
          = c * (‖ρ‖ * (‖expGrowthE a_dom ρ l_dom‖ * ‖expGrowthE a_sub ρ l_sub‖)) := by
        rw [← hExpNorm ρ]; ring
      _ ≤ c_near * (‖ρ‖ * (‖expGrowthE a_dom ρ l_dom‖ * M_ball)) := by
        gcongr; exact min_le_right _ _
      _ = (‖ρ‖ / 4) * ‖ω_lead‖ * ‖expGrowthE a_dom ρ l_dom‖ * M_ball⁻¹ * c_low := by
        dsimp only [c_near]
        have hMb_ne : M_ball ≠ 0 := (by positivity : 0 < M_ball).ne'
        field_simp [hMb_ne]
      _ ≤ _ := by gcongr

/-- **Eq. (2.7) lower bound on `Δ(ρ²)`**: for every `δ > 0`, there exist `ρ₀ ≥ 1` and `c > 0`
such that `c * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ ≤ ‖L.charDelta (ρ ^ 2)‖`
for all `ρ ∈ offSpectrumGDelta L δ` with `ρ₀ ≤ ‖ρ‖`. -/
theorem charDelta_lower_bound_on_offSpectrumGDelta (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ ρ ∈ offSpectrumGDelta L δ, ρ₀ ≤ ‖ρ‖ →
      c * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ ≤
        ‖L.charDelta (ρ ^ 2)‖ := by
  obtain ⟨c_add, hc_add, him_add⟩ := exists_im_margin_add L
  have hwp : L.omegaPlusL ≠ 0 := IsRegularJumpSL.omegaPlus_ne
  have hwm : L.omegaMinusL ≠ 0 := IsRegularJumpSL.omegaMinus_ne
  have h1p : ∃ ρ₁ ≥ (1 : ℝ), ∃ c₁ > (0 : ℝ), ∀ ρ ∈ offSpectrumGDelta L δ, ρ₁ ≤ ‖ρ‖ →
      (c_add / 2) * ‖ρ‖ ≤ 1 * (ρ * L.a₁).im →
      c₁ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ ≤
        ‖L.charDelta (ρ ^ 2)‖ := by
    refine charDelta_lower_of_axis_margin L F hδ L.a₁ L.a₂ L.l₁ L.l₂ 1
      L.ha₁_ne L.ha₂_ne L.hl₁_pos L.hl₂_pos (Or.inl rfl)
      (-L.omegaPlusL) (L.omegaMinusL / L.omegaPlusL) (neg_ne_zero.mpr hwp)
      (div_ne_zero hwm hwp) (fun z ↦ ?_) (fun _ ↦ rfl) (half_pos hc_add)
    rw [charDeltaLead_def]
    have hE2 : Complex.exp (-2 * Complex.I * L.a₂ * (L.l₂ : ℂ) * z) =
        Complex.exp (-Complex.I * z * L.a₂ * (L.l₂ : ℂ)) /
          Complex.exp (Complex.I * z * L.a₂ * (L.l₂ : ℂ)) := by
      rw [← Complex.exp_sub]; congr 1; ring
    rw [hE2]
    simp only [Complex.ofReal_one, one_mul, neg_mul]
    field_simp [hwp, Complex.exp_ne_zero]
    ring
  have h1n : ∃ ρ₂ ≥ (1 : ℝ), ∃ c₂ > (0 : ℝ), ∀ ρ ∈ offSpectrumGDelta L δ, ρ₂ ≤ ‖ρ‖ →
      (c_add / 2) * ‖ρ‖ ≤ (-1) * (ρ * L.a₁).im →
      c₂ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ ≤
        ‖L.charDelta (ρ ^ 2)‖ := by
    refine charDelta_lower_of_axis_margin L F hδ L.a₁ L.a₂ L.l₁ L.l₂ (-1)
      L.ha₁_ne L.ha₂_ne L.hl₁_pos L.hl₂_pos (Or.inr rfl)
      (-L.omegaMinusL) (L.omegaPlusL / L.omegaMinusL) (neg_ne_zero.mpr hwm)
      (div_ne_zero hwp hwm) (fun z ↦ ?_) (fun _ ↦ rfl) (half_pos hc_add)
    rw [charDeltaLead_def]
    have hE2 : Complex.exp (-2 * Complex.I * L.a₂ * (L.l₂ : ℂ) * z) =
        Complex.exp (-Complex.I * z * L.a₂ * (L.l₂ : ℂ)) /
          Complex.exp (Complex.I * z * L.a₂ * (L.l₂ : ℂ)) := by
      rw [← Complex.exp_sub]; congr 1; ring
    rw [hE2]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, neg_neg]
    field_simp [hwm, Complex.exp_ne_zero]
    ring
  have h2p : ∃ ρ₃ ≥ (1 : ℝ), ∃ c₃ > (0 : ℝ), ∀ ρ ∈ offSpectrumGDelta L δ, ρ₃ ≤ ‖ρ‖ →
      (c_add / 2) * ‖ρ‖ ≤ 1 * (ρ * L.a₂).im →
      c₃ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ ≤
        ‖L.charDelta (ρ ^ 2)‖ := by
    refine charDelta_lower_of_axis_margin L F hδ L.a₂ L.a₁ L.l₂ L.l₁ 1
      L.ha₂_ne L.ha₁_ne L.hl₂_pos L.hl₁_pos (Or.inl rfl)
      (-L.omegaPlusL) (-L.omegaMinusL / L.omegaPlusL) (neg_ne_zero.mpr hwp)
      (div_ne_zero (neg_ne_zero.mpr hwm) hwp) (fun z ↦ ?_) (fun z ↦ mul_comm _ _)
      (half_pos hc_add)
    rw [charDeltaLead_def]
    have hE1 : Complex.exp (-2 * Complex.I * L.a₁ * (L.l₁ : ℂ) * z) =
        Complex.exp (-Complex.I * z * L.a₁ * (L.l₁ : ℂ)) /
          Complex.exp (Complex.I * z * L.a₁ * (L.l₁ : ℂ)) := by
      rw [← Complex.exp_sub]; congr 1; ring
    rw [hE1]
    simp only [Complex.ofReal_one, one_mul, neg_mul]
    field_simp [hwp, Complex.exp_ne_zero]
    ring
  have h2n : ∃ ρ₄ ≥ (1 : ℝ), ∃ c₄ > (0 : ℝ), ∀ ρ ∈ offSpectrumGDelta L δ, ρ₄ ≤ ‖ρ‖ →
      (c_add / 2) * ‖ρ‖ ≤ (-1) * (ρ * L.a₂).im →
      c₄ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ ≤
        ‖L.charDelta (ρ ^ 2)‖ := by
    refine charDelta_lower_of_axis_margin L F hδ L.a₂ L.a₁ L.l₂ L.l₁ (-1)
      L.ha₂_ne L.ha₁_ne L.hl₂_pos L.hl₁_pos (Or.inr rfl)
      L.omegaMinusL (-L.omegaPlusL / L.omegaMinusL) hwm
      (div_ne_zero (neg_ne_zero.mpr hwp) hwm) (fun z ↦ ?_) (fun z ↦ mul_comm _ _)
      (half_pos hc_add)
    rw [charDeltaLead_def]
    have hE1 : Complex.exp (-2 * Complex.I * L.a₁ * (L.l₁ : ℂ) * z) =
        Complex.exp (-Complex.I * z * L.a₁ * (L.l₁ : ℂ)) /
          Complex.exp (Complex.I * z * L.a₁ * (L.l₁ : ℂ)) := by
      rw [← Complex.exp_sub]; congr 1; ring
    rw [hE1]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, neg_neg]
    field_simp [hwm, Complex.exp_ne_zero]
    ring
  obtain ⟨ρ₁, hρ₁, c₁, hc₁, hp₁⟩ := h1p
  obtain ⟨ρ₂, hρ₂, c₂, hc₂, hp₂⟩ := h1n
  obtain ⟨ρ₃, hρ₃, c₃, hc₃, hp₃⟩ := h2p
  obtain ⟨ρ₄, hρ₄, c₄, hc₄, hp₄⟩ := h2n
  refine ⟨max (max ρ₁ ρ₂) (max ρ₃ ρ₄),
    le_trans hρ₁ (le_trans (le_max_left _ _) (le_max_left _ _)),
    min (min c₁ c₂) (min c₃ c₄), lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄),
    fun ρ hρ_off hρ_norm ↦ ?_⟩
  have h1 : ρ₁ ≤ ‖ρ‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hρ_norm
  have h2 : ρ₂ ≤ ‖ρ‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hρ_norm
  have h3 : ρ₃ ≤ ‖ρ‖ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hρ_norm
  have h4 : ρ₄ ≤ ‖ρ‖ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hρ_norm
  have hmin1 : min (min c₁ c₂) (min c₃ c₄) ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hmin2 : min (min c₁ c₂) (min c₃ c₄) ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hmin3 : min (min c₁ c₂) (min c₃ c₄) ≤ c₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hmin4 : min (min c₁ c₂) (min c₃ c₄) ≤ c₄ := (min_le_right _ _).trans (min_le_right _ _)
  have him := him_add ρ
  rcases le_total ((c_add / 2) * ‖ρ‖) |(ρ * L.a₁).im| with ha₁_ge | ha₁_lt
  · rcases le_or_gt 0 (ρ * L.a₁).im with him₁ | him₁
    · rw [abs_of_nonneg him₁] at ha₁_ge
      calc
        _ ≤ c₁ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ := by gcongr
        _ ≤ ‖L.charDelta (ρ ^ 2)‖ := hp₁ ρ hρ_off h1 (by linarith)
    · rw [abs_of_neg him₁] at ha₁_ge
      calc
        _ ≤ c₂ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ := by gcongr
        _ ≤ ‖L.charDelta (ρ ^ 2)‖ := hp₂ ρ hρ_off h2 (by linarith)
  · have ha₂_ge : (c_add / 2) * ‖ρ‖ ≤ |(ρ * L.a₂).im| := by linarith
    rcases le_or_gt 0 (ρ * L.a₂).im with him₂ | him₂
    · rw [abs_of_nonneg him₂] at ha₂_ge
      calc
        _ ≤ c₃ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ := by gcongr
        _ ≤ ‖L.charDelta (ρ ^ 2)‖ := hp₃ ρ hρ_off h3 (by linarith)
    · rw [abs_of_neg him₂] at ha₂_ge
      calc
        _ ≤ c₄ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ := by gcongr
        _ ≤ ‖L.charDelta (ρ ^ 2)‖ := hp₄ ρ hρ_off h4 (by linarith)

end Papers.arxiv_2402_05697
