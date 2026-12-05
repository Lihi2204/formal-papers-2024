module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section3ActionSandwich
public import Papers.arxiv_2408_08748.Section3VaradhanUpper
public import Papers.arxiv_2408_08748.Section3VaradhanLower

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Section 3 (Part III-B3): Semiconcave Derivative Convergence and Varadhan Imports

This module proves the 3-point semiconcave derivative convergence lemma
`tendsto_deriv_of_semiconcave_tendsto` and re-exports `Section3ActionSandwich`,
`Section3VaradhanUpper`, and `Section3VaradhanLower`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology

/-- If `fε(ε, ·) → f` pointwise on `[x₀ - r, x₀ + r]`, `f` is differentiable at `x₀`, and
`∂_x^2 fε(ε, x) ≤ K` uniformly on `(x₀ - r, x₀ + r)` for `0 < ε < ε₁`, then
`∂_x fε(ε, x₀) → deriv f x₀` as `ε → 0^+`. -/
theorem tendsto_deriv_of_semiconcave_tendsto {x₀ r K : ℝ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f x₀) {fε dfε d2fε : ℝ → ℝ → ℝ}
    (hconv : ∀ x ∈ Icc (x₀ - r) (x₀ + r),
      Tendsto (fun ε ↦ fε ε x) (𝓝[>] 0) (𝓝 (f x)))
    (hreg : ∃ ε₁ > 0, ∀ ε ∈ Ioo 0 ε₁, ∀ x ∈ Ioo (x₀ - r) (x₀ + r),
      HasDerivAt (fε ε) (dfε ε x) x ∧ HasDerivAt (dfε ε) (d2fε ε x) x ∧ d2fε ε x ≤ K) :
    Tendsto (fun ε ↦ dfε ε x₀) (𝓝[>] 0) (𝓝 (deriv f x₀)) := by
  obtain ⟨ε₁, hε₁_pos, hreg'⟩ := hreg
  have h3pt : ∀ ε ∈ Ioo 0 ε₁, ∀ h ∈ Ioo 0 r,
      (fε ε (x₀ + h) - fε ε x₀) / h - (K / 2) * h ≤ dfε ε x₀ ∧
      dfε ε x₀ ≤ (fε ε x₀ - fε ε (x₀ - h)) / h + (K / 2) * h := by
    intro ε hε h ⟨hh0, _⟩
    set g : ℝ → ℝ := fun t ↦ fε ε t - (K / 2) * t ^ 2
    set dg : ℝ → ℝ := fun t ↦ dfε ε t - K * t
    have hdg : ∀ t ∈ Ioo (x₀ - r) (x₀ + r), HasDerivAt g (dg t) t := fun t ht ↦ by
      have hpow : HasDerivAt (fun s : ℝ ↦ (K / 2) * s ^ 2) (K * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (K / 2) using 1; ring
      exact (hreg' ε hε t ht).1.fun_sub hpow
    have hanti : AntitoneOn dg (Ioo (x₀ - r) (x₀ + r)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ d2fε ε t - K)
        (convex_Ioo _ _) ?_ ?_ ?_
      · intro t ht; exact ((hreg' ε hε t ht).2.1.continuousAt.sub
          (continuousAt_const.mul continuousAt_id)).continuousWithinAt
      · intro t ht; rw [interior_Ioo] at ht
        exact ((hreg' ε hε t ht).2.1.fun_sub
          (by simpa using (hasDerivAt_id' t).const_mul K :
            HasDerivAt (fun s ↦ K * s) K t)).hasDerivWithinAt
      · intro t ht; rw [interior_Ioo] at ht; linarith [(hreg' ε hε t ht).2.2]
    have hright : (fε ε (x₀ + h) - fε ε x₀) / h - (K / 2) * h ≤ dfε ε x₀ := by
      have hsub1 : Icc x₀ (x₀ + h) ⊆ Ioo (x₀ - r) (x₀ + r) :=
        fun t ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g dg (by linarith : x₀ < x₀ + h)
        (fun t ht ↦ (hdg t (hsub1 ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ hdg t (hsub1 ⟨ht.1.le, ht.2.le⟩))
      have hanti_c := hanti (hsub1 ⟨le_refl x₀, by linarith⟩)
        (hsub1 ⟨hc_mem.1.le, hc_mem.2.le⟩) hc_mem.1.le
      rw [hc_eq, show (g (x₀ + h) - g x₀) / (x₀ + h - x₀) =
        (fε ε (x₀ + h) - fε ε x₀) / h - K * x₀ - (K / 2) * h by
        dsimp [g]; field_simp [hh0.ne']; ring] at hanti_c
      dsimp [dg] at hanti_c; linarith
    have hleft : dfε ε x₀ ≤ (fε ε x₀ - fε ε (x₀ - h)) / h + (K / 2) * h := by
      have hsub2 : Icc (x₀ - h) x₀ ⊆ Ioo (x₀ - r) (x₀ + r) :=
        fun t ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g dg (by linarith : x₀ - h < x₀)
        (fun t ht ↦ (hdg t (hsub2 ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ hdg t (hsub2 ⟨ht.1.le, ht.2.le⟩))
      have hanti_c := hanti (hsub2 ⟨hc_mem.1.le, hc_mem.2.le⟩)
        (hsub2 ⟨by linarith, le_refl x₀⟩) hc_mem.2.le
      rw [hc_eq, show (g x₀ - g (x₀ - h)) / (x₀ - (x₀ - h)) =
        (fε ε x₀ - fε ε (x₀ - h)) / h - K * x₀ + (K / 2) * h by
        dsimp [g]; field_simp [hh0.ne']; ring] at hanti_c
      dsimp [dg] at hanti_c; linarith
    exact ⟨hright, hleft⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hslope := hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
  rw [Metric.tendsto_nhdsWithin_nhds] at hslope
  obtain ⟨δ_s, hδ_s, hslope_lt⟩ := hslope (η / 3) (by positivity)
  set h := min (r / 2) (min (δ_s / 2) (η / (3 * (|K| + 1))))
  have hh_pos : 0 < h := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hh_r : h < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hh_δ : h < δ_s := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _))
    (by linarith)
  have hh_K : |(K / 2) * h| < η / 3 := by
    have h1 : h ≤ η / (3 * (|K| + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 : h * (3 * (|K| + 1)) ≤ η := (le_div_iff₀ (by positivity)).mp h1
    have h3 : |K| * h < η / 3 := by nlinarith [abs_nonneg K]
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hh_pos]
    linarith [h3, show |K| / 2 * h ≤ |K| * h by nlinarith [abs_nonneg K]]
  have hfr_close : |(f (x₀ + h) - f x₀) / h - deriv f x₀| < η / 3 := by
    have hsl := hslope_lt (by linarith : x₀ + h ≠ x₀) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos]; exact hh_δ)
    rwa [slope_def_field, add_sub_cancel_left, Real.dist_eq] at hsl
  have hfl_close : |(f x₀ - f (x₀ - h)) / h - deriv f x₀| < η / 3 := by
    have hsl := hslope_lt (by linarith : x₀ - h ≠ x₀) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hh_pos]; exact hh_δ)
    rwa [slope_def_field, sub_sub_cancel_left, Real.dist_eq,
      show (f (x₀ - h) - f x₀) / -h = (f x₀ - f (x₀ - h)) / h by ring] at hsl
  have hconv_r := ((hconv (x₀ + h) ⟨by linarith, by linarith⟩).sub
    (hconv x₀ ⟨by linarith, by linarith⟩)).div_const h
  have hconv_l := ((hconv x₀ ⟨by linarith, by linarith⟩).sub
    (hconv (x₀ - h) ⟨by linarith, by linarith⟩)).div_const h
  rw [Metric.tendsto_nhdsWithin_nhds] at hconv_r hconv_l
  obtain ⟨δ_r, hδ_r, hr_lt⟩ := hconv_r (η / 3) (by positivity)
  obtain ⟨δ_l, hδ_l, hl_lt⟩ := hconv_l (η / 3) (by positivity)
  refine ⟨min ε₁ (min δ_r δ_l), lt_min hε₁_pos (lt_min hδ_r hδ_l), fun {ε} hε_mem hdist ↦ ?_⟩
  have hε_abs : ε < min ε₁ (min δ_r δ_l) := by
    rwa [Real.dist_eq, sub_zero, abs_of_pos hε_mem] at hdist
  have h1 := hr_lt hε_mem (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_mem]
    exact lt_of_lt_of_le hε_abs (le_trans (min_le_right _ _) (min_le_left _ _)))
  have h2 := hl_lt hε_mem (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_mem]
    exact lt_of_lt_of_le hε_abs (le_trans (min_le_right _ _) (min_le_right _ _)))
  rw [Real.dist_eq] at h1 h2
  obtain ⟨hlow, hup⟩ := h3pt ε ⟨hε_mem, lt_of_lt_of_le hε_abs (min_le_left _ _)⟩ h ⟨hh_pos, hh_r⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp h1).1, (abs_lt.mp hfr_close).1, (abs_lt.mp hh_K).2],
    by linarith [(abs_lt.mp h2).2, (abs_lt.mp hfl_close).2, (abs_lt.mp hh_K).2]⟩

end Papers.arxiv_2408_08748
