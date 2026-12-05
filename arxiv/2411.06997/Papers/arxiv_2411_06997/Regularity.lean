module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurizio Ceseri, Roberto Natalini, Mario
   Pezzella, "An Integro-Differential Model of Cadmium Yellow Photodegradation",
   arXiv:2411.06997v2, https://arxiv.org/abs/2411.06997v2, DOI: https://doi.org/10.1137/24m1709704.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06997.ContinuousModel
public import Papers.arxiv_2411_06997.PredictorCorrector

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# $C^2$ Regularity and Uniform Quadrature Consistency for Cadmium Yellow Photodegradation

Higher-order derivatives of the Eilers–Peeters light response function, global $C^1$ and $C^2$
extension helpers on compact intervals, smoothness of `wavelengthRate`, uniform wavelength
quadrature and discrete Lipschitz bounds, and the $C^2$ space-time regularity bootstrap for
`IsVIESolution` yielding uniform spatial and temporal quadrature consistency bounds on $[0, 1]^2$.

## Main declarations

- **Higher derivatives of `eilersPeeters`**: `eilersPeetersDeriv1`,
  `eilersPeetersDeriv1_def`, `eilersPeetersDeriv2`,
  `eilersPeetersDeriv2_def`, `hasDerivAt_eilersPeeters_eq`,
  `deriv_eilersPeeters_eq`, `hasDerivAt_eilersPeetersDeriv1`,
  `abs_eilersPeetersDeriv1_le_two`, `abs_eilersPeetersDeriv2_le`,
  `lipschitzWith_eilersPeetersDeriv1`,
  `abs_eilersPeetersDeriv1_sub_le`.
- **Global $C^1$ and $C^2$ extension helpers and subinterval quadrature bounds**:
  `exists_hasDerivAt_extension_of_contDiffOn_one`,
  `exists_hasDerivAt_extension_of_hasDerivWithinAt_two`,
  `exists_hasDerivAt_extension_of_contDiffOn_two`,
  `abs_integral_sub_compositeTrapezoidal_le_of_contDiffOn`,
  `abs_integral_sub_trapezoidalRule_le_of_contDiffOn`,
  `abs_integral_sub_compositeLeftEndpointSum_le_of_contDiffOn`.
- **Smoothness of `wavelengthRate` and uniform wavelength quadrature bounds**:
  `contDiff_wavelengthRate`,
  `exists_abs_wavelengthRate_sub_compositeTrapezoidal_le`,
  `exists_abs_wavelengthRate_sub_compositeLeftEndpointSum_le`,
  `exists_compositeTrapezoidal_eilersPeeters_lipschitz_m`,
  `exists_compositeLeftEndpointSum_eilersPeeters_lipschitz_m`.
- **$C^2$ space-time regularity of `IsVIESolution` and uniform spatial/temporal bounds**:
  `IsVIESolution.exists_abs_le_on_Icc`,
  `IsVIESolution.contDiffOn_time`,
  `IsVIESolution.contDiffOn_rate_time`,
  `IsVIESolution.contDiffOn_one_space`,
  `IsVIESolution.contDiffOn_space`,
  `IsVIESolution.exists_abs_spatial_integral_sub_spatialTrapSum_le`,
  `IsVIESolution.exists_abs_spatial_integral_sub_spatialLeftSum_le`,
  `IsVIESolution.exists_abs_temporal_integral_sub_trapezoidal_le`,
  `IsVIESolution.exists_abs_temporal_integral_sub_leftEndpoint_le`.

## Source correspondence

- Section 3 (`\label{sec:Num_Method}`, `lines 219–262`), Theorem `\ref{thm:convergence}`
  (`lines 254–260`), and solo predictor `\eqref{eq:solo_predictor}` (`lines 275–277`) of
  Maurizio Ceseri, Roberto Natalini, and Mario Pezzella, *An Integro-differential Model of
  Cadmium Yellow Photodegradation*
  (`Ceseri_Natalini_Pezzella_Preprint.tex`).

## Formalization notes

- **$C^2$ regularity hypotheses on $I, w, \varepsilon_\nu, \varepsilon_g$ for Theorem 3.2 (lines
  254–260)**: second-order consistency in $\Delta\lambda$, $\Delta z$, and $\Delta t$ requires $C^2$
  regularity of $I, \varepsilon_\nu, \varepsilon_g, w$ on $[0, 1]$ (while $C^1$ suffices for
  first-order consistency and $C^0$ suffices for discrete Lipschitz stability and smoothness of
  `wavelengthRate` in $(z, m)$).
-/

@[expose] public section

open Set MeasureTheory Filter intervalIntegral
open scoped Topology ContDiff

namespace Papers.arxiv_2411_06997

noncomputable section

/-! ### 1. Higher Derivatives and Uniform Bounds of `eilersPeeters` -/

/-- First derivative $F'(x) = 2 (1 - x^2) / (x^2 + 1)^2$ of `eilersPeeters`. -/
def eilersPeetersDeriv1 (x : ℝ) : ℝ := 2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2
theorem eilersPeetersDeriv1_def (x : ℝ) :
    eilersPeetersDeriv1 x = 2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2 := rfl
@[simp, grind =] theorem eilersPeetersDeriv1_zero : eilersPeetersDeriv1 0 = 2 := by
  norm_num [eilersPeetersDeriv1_def]
@[simp, grind =] theorem eilersPeetersDeriv1_one : eilersPeetersDeriv1 1 = 0 := by
  norm_num [eilersPeetersDeriv1_def]

/-- Second derivative $F''(x) = 4 x (x^2 - 3) / (x^2 + 1)^3$ of `eilersPeeters`. -/
def eilersPeetersDeriv2 (x : ℝ) : ℝ := 4 * x * (x ^ 2 - 3) / (x ^ 2 + 1) ^ 3
theorem eilersPeetersDeriv2_def (x : ℝ) :
    eilersPeetersDeriv2 x = 4 * x * (x ^ 2 - 3) / (x ^ 2 + 1) ^ 3 := rfl
@[simp, grind =] theorem eilersPeetersDeriv2_zero : eilersPeetersDeriv2 0 = 0 := by
  norm_num [eilersPeetersDeriv2_def]
@[simp, grind =] theorem eilersPeetersDeriv2_one : eilersPeetersDeriv2 1 = -1 := by
  norm_num [eilersPeetersDeriv2_def]

/-- `eilersPeeters` has pointwise derivative `eilersPeetersDeriv1 x` everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_eilersPeeters_eq (x : ℝ) :
    HasDerivAt eilersPeeters (eilersPeetersDeriv1 x) x := by
  simpa [eilersPeetersDeriv1_def] using hasDerivAt_eilersPeeters x

/-- `deriv eilersPeeters` equals `eilersPeetersDeriv1` everywhere on $\mathbb{R}$. -/
theorem deriv_eilersPeeters_eq (x : ℝ) : deriv eilersPeeters x = eilersPeetersDeriv1 x :=
  (hasDerivAt_eilersPeeters_eq x).deriv

/-- `eilersPeetersDeriv1` has pointwise derivative `eilersPeetersDeriv2 x` everywhere on
$\mathbb{R}$. -/
theorem hasDerivAt_eilersPeetersDeriv1 (x : ℝ) :
    HasDerivAt eilersPeetersDeriv1 (eilersPeetersDeriv2 x) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t ^ 2)) (2 * -(2 * x ^ (2 - 1))) x :=
    ((hasDerivAt_pow 2 x).const_sub 1).const_mul 2
  have hden : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 1) ^ 2)
      (2 * (x ^ 2 + 1) ^ (2 - 1) * (2 * x ^ (2 - 1))) x :=
    ((hasDerivAt_pow 2 x).add_const 1).pow 2
  have hdiv := hnum.fun_div hden (by positivity)
  rw [show (fun t : ℝ ↦ 2 * (1 - t ^ 2) / (t ^ 2 + 1) ^ 2) = eilersPeetersDeriv1 from
    funext fun t ↦ (eilersPeetersDeriv1_def t).symm] at hdiv
  refine hdiv.congr_deriv ?_
  rw [eilersPeetersDeriv2_def]
  have hpos : (x ^ 2 + 1) ^ 3 ≠ 0 := by positivity
  have hpos2 : ((x ^ 2 + 1) ^ 2) ^ 2 ≠ 0 := by positivity
  field_simp [hpos, hpos2]; ring

/-- `eilersPeetersDeriv1` is differentiable everywhere on $\mathbb{R}$. -/
theorem differentiable_eilersPeetersDeriv1 : Differentiable ℝ eilersPeetersDeriv1 :=
  fun x ↦ (hasDerivAt_eilersPeetersDeriv1 x).differentiableAt

/-- `eilersPeetersDeriv1` is continuous on $\mathbb{R}$. -/
theorem continuous_eilersPeetersDeriv1 : Continuous eilersPeetersDeriv1 :=
  differentiable_eilersPeetersDeriv1.continuous

/-- `eilersPeetersDeriv2` is continuous on $\mathbb{R}$. -/
theorem continuous_eilersPeetersDeriv2 : Continuous eilersPeetersDeriv2 := by
  rw [show eilersPeetersDeriv2 = fun x : ℝ ↦ 4 * x * (x ^ 2 - 3) / (x ^ 2 + 1) ^ 3 from
    funext eilersPeetersDeriv2_def]
  exact ((continuous_const.mul continuous_id).mul ((continuous_pow 2).sub continuous_const)).div
    (((continuous_pow 2).add continuous_const).pow 3) (fun _ ↦ by positivity)

/-- Uniform first-derivative bound $|F'(x)| \le 2$ everywhere on $\mathbb{R}$. -/
theorem abs_eilersPeetersDeriv1_le_two (x : ℝ) : |eilersPeetersDeriv1 x| ≤ 2 := by
  rw [← deriv_eilersPeeters_eq]; exact abs_deriv_eilersPeeters_le_two x

/-- Uniform second-derivative bound $|F''(x)| \le 6$ everywhere on $\mathbb{R}$. -/
theorem abs_eilersPeetersDeriv2_le (x : ℝ) : |eilersPeetersDeriv2 x| ≤ 6 := by
  rw [eilersPeetersDeriv2_def, abs_div, abs_of_pos (by positivity : 0 < (x ^ 2 + 1) ^ 3),
    div_le_iff₀ (by positivity)]
  have h2x : |2 * x| ≤ x ^ 2 + 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x + 1)],
    by nlinarith [sq_nonneg (x - 1)]⟩
  have h3 : |x ^ 2 - 3| ≤ 3 * (x ^ 2 + 1) :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩
  have hsq : (x ^ 2 + 1) ^ 2 ≤ (x ^ 2 + 1) ^ 3 := by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2 + 1)]
  calc |4 * x * (x ^ 2 - 3)| = 2 * |2 * x| * |x ^ 2 - 3| := by
        rw [show 4 * x * (x ^ 2 - 3) = 2 * (2 * x) * (x ^ 2 - 3) by ring, abs_mul, abs_mul,
          abs_of_pos zero_lt_two]
    _ ≤ 2 * (x ^ 2 + 1) * (3 * (x ^ 2 + 1)) := by gcongr
    _ = 6 * (x ^ 2 + 1) ^ 2 := by ring
    _ ≤ 6 * (x ^ 2 + 1) ^ 3 := by linarith

/-- `eilersPeetersDeriv1` is globally $6$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_eilersPeetersDeriv1 : LipschitzWith 6 eilersPeetersDeriv1 := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_eilersPeetersDeriv1 fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hasDerivAt_eilersPeetersDeriv1 x).deriv]
  exact mod_cast abs_eilersPeetersDeriv2_le x

/-- Global Lipschitz bound $|F'(x) - F'(y)| \le 6 |x - y|$ for `eilersPeetersDeriv1`. -/
theorem abs_eilersPeetersDeriv1_sub_le (x y : ℝ) :
    |eilersPeetersDeriv1 x - eilersPeetersDeriv1 y| ≤ 6 * |x - y| := by
  simpa [Real.dist_eq] using lipschitzWith_eilersPeetersDeriv1.dist_le_mul x y

/-! ### 2. Global $C^1$ and $C^2$ Extension Helpers on Compact Intervals -/

private def clampIcc (a b x : ℝ) : ℝ := max a (min b x)
private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_const.min continuous_id)
private lemma clampIcc_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clampIcc a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
private lemma clampIcc_eq_self {a b x : ℝ} (hx : x ∈ Icc a b) : clampIcc a b x = x := by
  simp only [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

/-- Global $C^1$ extension of a `ContDiffOn ℝ 1` function on $[a, b]$ ($a < b$) via FTC-1. -/
theorem exists_hasDerivAt_extension_of_contDiffOn_one {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ∃ g g' : ℝ → ℝ, EqOn g f (Icc a b) ∧ EqOn g' (derivWithin f (Icc a b)) (Icc a b) ∧
      Continuous g' ∧ (∀ x : ℝ, HasDerivAt g (g' x) x) ∧
      ∀ x : ℝ, ∃ y ∈ Icc a b, g' x = derivWithin f (Icc a b) y := by
  let f₁ := derivWithin f (Icc a b)
  let g' : ℝ → ℝ := fun x ↦ f₁ (clampIcc a b x)
  let g : ℝ → ℝ := fun x ↦ f a + ∫ s in a..x, g' s
  have hg'_cont : Continuous g' :=
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).comp_continuous
      (continuous_clampIcc a b) (clampIcc_mem_Icc hab.le)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    simpa [g] using (intervalIntegral.integral_hasDerivAt_right (hg'_cont.intervalIntegrable a x)
      (hg'_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hg'_cont.continuousAt).const_add (f a)
  have hg_eq : EqOn g f (Icc a b) := fun x hx ↦ by
    dsimp only [g]
    have hcongr : (∫ s in a..x, g' s) = ∫ s in a..x, deriv f s := by
      rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
      refine MeasureTheory.integral_congr_ae ?_
      rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioo] with s hs
      dsimp only [g', f₁]; rw [clampIcc_eq_self ⟨hs.1.le, hs.2.le.trans hx.2⟩,
        derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 (hs.2.trans_le hx.2))]
    rw [hcongr, intervalIntegral.integral_deriv_of_contDiffOn_Icc
      (hf.mono (Icc_subset_Icc_right hx.2)) hx.1]; ring
  exact ⟨g, g', hg_eq, fun _ hx ↦ by dsimp only [g', f₁]; rw [clampIcc_eq_self hx],
    hg'_cont, hg_deriv, fun x ↦ ⟨clampIcc a b x, clampIcc_mem_Icc hab.le x, rfl⟩⟩

private lemma integral_hasDerivAt_eq_of_hasDerivWithinAt {f f' g' : ℝ → ℝ} {a b x : ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_d : ∀ s ∈ Icc a b, HasDerivWithinAt f (f' s) (Icc a b) s)
    (hf'_cont : ContinuousOn f' (Icc a b)) (hg' : ∀ s ∈ Icc a b, g' s = f' s)
    (hx : x ∈ Icc a b) : f a + ∫ s in a..x, g' s = f x := by
  have hcongr : (∫ s in a..x, g' s) = ∫ s in a..x, f' s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hx.1] at hs; exact hg' s ⟨hs.1, hs.2.trans hx.2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hf_cont.mono (Icc_subset_Icc_right hx.2))
    (fun s hs ↦ (hf_d s ⟨hs.1.le, hs.2.le.trans hx.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le hx.2)))
    ((hf'_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
  rw [hcongr, hftc]; ring

/-- Global $C^2$ extension from explicit continuous `HasDerivWithinAt` data on $[a, b]$ ($a < b$).
-/
theorem exists_hasDerivAt_extension_of_hasDerivWithinAt_two {f f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf_cont : ContinuousOn f (Icc a b))
    (hf₁ : ∀ x ∈ Icc a b, HasDerivWithinAt f (f₁ x) (Icc a b) x)
    (hf₂ : ∀ x ∈ Icc a b, HasDerivWithinAt f₁ (f₂ x) (Icc a b) x)
    (hf₂_cont : ContinuousOn f₂ (Icc a b)) :
    ∃ g g' g'' : ℝ → ℝ, EqOn g f (Icc a b) ∧ EqOn g' f₁ (Icc a b) ∧ EqOn g'' f₂ (Icc a b) ∧
      Continuous g'' ∧ (∀ x : ℝ, HasDerivAt g (g' x) x) ∧ (∀ x : ℝ, HasDerivAt g' (g'' x) x) ∧
      ∀ x : ℝ, ∃ y ∈ Icc a b, g'' x = f₂ y := by
  have hf₁_cont : ContinuousOn f₁ (Icc a b) := fun x hx ↦ (hf₂ x hx).continuousWithinAt
  let g'' : ℝ → ℝ := fun x ↦ f₂ (clampIcc a b x)
  let g' : ℝ → ℝ := fun x ↦ f₁ a + ∫ s in a..x, g'' s
  let g : ℝ → ℝ := fun x ↦ f a + ∫ s in a..x, g' s
  have hg''_cont : Continuous g'' :=
    hf₂_cont.comp_continuous (continuous_clampIcc a b) (clampIcc_mem_Icc hab.le)
  have hg'_deriv : ∀ x : ℝ, HasDerivAt g' (g'' x) x := fun x ↦ by
    simpa [g'] using (intervalIntegral.integral_hasDerivAt_right (hg''_cont.intervalIntegrable a x)
      (hg''_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hg''_cont.continuousAt).const_add (f₁ a)
  have hg'_cont : Continuous g' :=
    continuous_iff_continuousAt.mpr fun x ↦ (hg'_deriv x).continuousAt
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    simpa [g] using (intervalIntegral.integral_hasDerivAt_right (hg'_cont.intervalIntegrable a x)
      (hg'_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hg'_cont.continuousAt).const_add (f a)
  have hg'_eq : EqOn g' f₁ (Icc a b) := fun x hx ↦
    integral_hasDerivAt_eq_of_hasDerivWithinAt hf₁_cont hf₂ hf₂_cont
      (fun s hs ↦ by dsimp only [g'']; rw [clampIcc_eq_self hs]) hx
  have hg_eq : EqOn g f (Icc a b) := fun x hx ↦
    integral_hasDerivAt_eq_of_hasDerivWithinAt hf_cont hf₁ hf₁_cont hg'_eq hx
  exact ⟨g, g', g'', hg_eq, hg'_eq, fun _ hx ↦ by dsimp only [g'']; rw [clampIcc_eq_self hx],
    hg''_cont, hg_deriv, hg'_deriv, fun x ↦ ⟨clampIcc a b x, clampIcc_mem_Icc hab.le x, rfl⟩⟩

/-- Global $C^2$ extension of a `ContDiffOn ℝ 2` function on $[a, b]$ ($a < b$) via iterated
FTC-1. -/
theorem exists_hasDerivAt_extension_of_contDiffOn_two {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ∃ g g' g'' : ℝ → ℝ, EqOn g f (Icc a b) ∧ EqOn g' (derivWithin f (Icc a b)) (Icc a b) ∧
      EqOn g'' (derivWithin (derivWithin f (Icc a b)) (Icc a b)) (Icc a b) ∧
      Continuous g'' ∧ (∀ x : ℝ, HasDerivAt g (g' x) x) ∧ (∀ x : ℝ, HasDerivAt g' (g'' x) x) ∧
      ∀ x : ℝ, ∃ y ∈ Icc a b, g'' x = derivWithin (derivWithin f (Icc a b)) (Icc a b) y := by
  have hf₁_cd : ContDiffOn ℝ 1 (derivWithin f (Icc a b)) (Icc a b) :=
    hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  exact exists_hasDerivAt_extension_of_hasDerivWithinAt_two hab hf.continuousOn
    (fun x hx ↦ (hf.differentiableOn (by norm_num) x hx).hasDerivWithinAt)
    (fun x hx ↦ (hf₁_cd.differentiableOn one_ne_zero x hx).hasDerivWithinAt)
    (hf₁_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)

/-- Subinterval $C^2$ composite trapezoidal error bound via global $C^2$ extension on $[a, b]$
($a < b$). -/
theorem abs_integral_sub_compositeTrapezoidal_le_of_contDiffOn {f : ℝ → ℝ} {a b u v M : ℝ}
    {n : ℕ} (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hn : 0 < n)
    (hM : ∀ x ∈ Icc a b, |derivWithin (derivWithin f (Icc a b)) (Icc a b) x| ≤ M) :
    |(∫ x in u..v, f x) - intervalIntegral.compositeTrapezoidal f u v n| ≤
      M * (v - u) ^ 3 / (12 * (n : ℝ) ^ 2) := by
  obtain ⟨g, _, _, hgf, _, _, hg''_cont, hg_d, hg'_d, hg''_range⟩ :=
    exists_hasDerivAt_extension_of_contDiffOn_two hab hf
  have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hau hvb
  have hint_eq : (∫ x in u..v, f x) = ∫ x in u..v, g x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le huv] at hx; exact (hgf (hsub hx)).symm
  have htrap_eq : intervalIntegral.compositeTrapezoidal f u v n =
      intervalIntegral.compositeTrapezoidal g u v n := by
    rw [intervalIntegral.compositeTrapezoidal_def, intervalIntegral.compositeTrapezoidal_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    rw [intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalRule_def,
      hgf (hsub (intervalIntegral.trapezoidalNode_mem_Icc huv hn.ne' hk_lt.le)),
      hgf (hsub (intervalIntegral.trapezoidalNode_mem_Icc huv hn.ne' hk_lt))]
  rw [hint_eq, htrap_eq]
  exact intervalIntegral.abs_integral_sub_compositeTrapezoidal_le huv hn (fun x _ ↦ hg_d x)
    (fun x _ ↦ hg'_d x) (hg''_cont.intervalIntegrable u v)
    fun x _ ↦ by obtain ⟨y, hy, hy_eq⟩ := hg''_range x; rw [hy_eq]; exact hM y hy

/-- Subinterval $C^2$ single-panel trapezoidal error bound via global $C^2$ extension on $[a, b]$
($a < b$). -/
theorem abs_integral_sub_trapezoidalRule_le_of_contDiffOn {f : ℝ → ℝ} {a b u v M : ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b)) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hM : ∀ x ∈ Icc a b, |derivWithin (derivWithin f (Icc a b)) (Icc a b) x| ≤ M) :
    |(∫ x in u..v, f x) - intervalIntegral.trapezoidalRule f u v| ≤ M * (v - u) ^ 3 / 12 := by
  simpa using abs_integral_sub_compositeTrapezoidal_le_of_contDiffOn (n := 1) hab hf hau huv hvb
    Nat.one_pos hM

/-- Subinterval $C^1$ composite left-endpoint error bound via global $C^1$ extension on $[a, b]$
($a < b$). -/
theorem abs_integral_sub_compositeLeftEndpointSum_le_of_contDiffOn {f : ℝ → ℝ} {a b u v M : ℝ}
    {n : ℕ} (hab : a < b) (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hn : 0 < n)
    (hM : ∀ x ∈ Icc a b, |derivWithin f (Icc a b) x| ≤ M) :
    |(∫ x in u..v, f x) - Quadrature.compositeLeftEndpointSum f u v n| ≤
      M * (v - u) ^ 2 / (2 * (n : ℝ)) := by
  obtain ⟨g, _, hgf, _, _, hg_d, hg'_range⟩ := exists_hasDerivAt_extension_of_contDiffOn_one hab hf
  have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hau hvb
  have hint_eq : (∫ x in u..v, f x) = ∫ x in u..v, g x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le huv] at hx; exact (hgf (hsub hx)).symm
  rw [hint_eq, Quadrature.compositeLeftEndpointSum_congr huv fun x hx ↦ (hgf (hsub hx)).symm,
    ← Quadrature.compositeLeftEndpointResidual_eq_intervalIntegral_sub huv]
  exact Quadrature.abs_compositeLeftEndpointResidual_le_of_hasDerivAt huv hn
    (fun x _ ↦ (hg_d x).continuousAt.continuousWithinAt) (fun x _ ↦ hg_d x)
    fun x _ ↦ by obtain ⟨y, hy, hy_eq⟩ := hg'_range x; rw [hy_eq]; exact hM y hy

/-! ### 3. Smoothness of `wavelengthRate` and Uniform Wavelength Quadrature Bounds -/

private def clampUnit' (x : ℝ) : ℝ := clampIcc 0 1 x
private lemma continuous_clampUnit' : Continuous clampUnit' := continuous_clampIcc 0 1
private lemma clampUnit'_mem_Icc (x : ℝ) : clampUnit' x ∈ Icc 0 1 := clampIcc_mem_Icc zero_le_one x
private lemma clampUnit'_eq_self {x : ℝ} (hx : x ∈ Icc 0 1) : clampUnit' x = x :=
  clampIcc_eq_self hx

/-- For continuous `I`, `ε_ν`, `ε_g` on $[0, 1]$, `Function.uncurry (wavelengthRate μ I ε_ν ε_g)`
is $C^n$ on $\mathbb{R} \times \mathbb{R}$ for every $n \in \mathbb{N}^\infty$. -/
theorem contDiff_wavelengthRate {n : ℕ∞} (μ : ℝ) {I ε_ν ε_g : ℝ → ℝ}
    (hI : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    ContDiff ℝ n (Function.uncurry (wavelengthRate μ I ε_ν ε_g)) := by
  let Φ : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ := fun p ↦
    eilersPeeters (p.2.1 * Real.exp (-μ * (p.2.2.1 * p.1.2 + p.1.1 * p.2.2.2)))
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_eilersPeeters.comp ((contDiff_fst.comp contDiff_snd).mul (Real.contDiff_exp.comp
      (contDiff_const.mul
        (((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).mul
            (contDiff_snd.comp contDiff_fst)).add
          ((contDiff_fst.comp contDiff_fst).mul
            (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))))
  let γ : ℝ → ℝ × ℝ × ℝ := fun l ↦ (I (clampUnit' l), ε_ν (clampUnit' l), ε_g (clampUnit' l))
  have hγ_cont : Continuous γ :=
    (hI.comp_continuous continuous_clampUnit' clampUnit'_mem_Icc).prodMk
      ((hε_ν.comp_continuous continuous_clampUnit' clampUnit'_mem_Icc).prodMk
        (hε_g.comp_continuous continuous_clampUnit' clampUnit'_mem_Icc))
  let inlCLM := ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ × ℝ)
  let p : (ℝ × ℝ) → ℝ → FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ := fun q l i ↦
    (ftaylorSeries ℝ Φ (q, γ l) i).compContinuousLinearMap fun _ ↦ inlCLM
  have hΦ_ser := hΦ.ftaylorSeries
  have hp_cont : ∀ i : ℕ, Continuous (fun p' : (ℝ × ℝ) × ℝ ↦ p p'.1 p'.2 i) := fun i ↦
    (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ inlCLM)).continuous.comp
      ((hΦ_ser.cont i (by simp)).comp (continuous_fst.prodMk (hγ_cont.comp continuous_snd)))
  have hball : ∀ q₀ : ℝ × ℝ,
      ContDiffOn ℝ n (Function.uncurry (wavelengthRate μ I ε_ν ε_g)) (Metric.ball q₀ 1) := by
    intro q₀
    let K : Set ((ℝ × ℝ) × ℝ) := Metric.closedBall q₀ 1 ×ˢ Icc (0 : ℝ) 1
    have hC_ex : ∀ i : ℕ, ∃ C : ℝ, ∀ x ∈ K, ‖p x.1 x.2 i‖ ≤ C := fun i ↦ by
      obtain ⟨x₀, _, hx₀⟩ := ((isCompact_closedBall q₀ 1).prod isCompact_Icc).exists_isMaxOn
        ⟨(q₀, 0), Metric.mem_closedBall_self zero_le_one, ⟨le_rfl, zero_le_one⟩⟩
        (hp_cont i).norm.continuousOn
      exact ⟨‖p x₀.1 x₀.2 i‖, fun x hx ↦ hx₀ hx⟩
    choose C hC using hC_ex
    have hser_int : HasFTaylorSeriesUpToOn (n : ℕ∞ω)
        (fun q ↦ ∫ l in Ioc (0 : ℝ) 1, Φ (q, γ l))
        (fun q i ↦ ∫ l in Ioc (0 : ℝ) 1, p q l i) (Metric.ball q₀ 1) := by
      refine hasFTaylorSeriesUpToOn_integral_of_le_bound Metric.isOpen_ball (bound := fun i _ ↦ C i)
        (fun q _ i _ ↦
          ((hp_cont i).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun l hl q hq i _ ↦
          hC i (q, l) ⟨Metric.ball_subset_closedBall hq, Ioc_subset_Icc_self hl⟩)
        (fun i _ ↦ integrableOn_const measure_Ioc_lt_top.ne) (ae_of_all _ fun l ↦ ?_)
      let g : (ℝ × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
        { toFun := fun q ↦ (q, γ l), linear := LinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ × ℝ),
          map_vadd' := fun _ _ ↦ by simp, cont := continuous_id.prodMk continuous_const }
      exact ((hΦ_ser.hasFTaylorSeriesUpToOn univ).comp_continuousAffineMap g).mono
        (subset_univ _) |>.of_le (by simp)
    refine hser_int.contDiffOn.congr fun q _ ↦ ?_
    dsimp only [Function.uncurry]
    rw [wavelengthRate_def, intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun l hl ↦ by
      dsimp only [Φ, γ]; rw [adimIntensity_def, clampUnit'_eq_self (Ioc_subset_Icc_self hl)]
  rw [contDiff_iff_contDiffAt]
  exact fun q₀ ↦ (hball q₀).contDiffAt (Metric.ball_mem_nhds q₀ zero_lt_one)

private lemma exists_abs_le_on_Icc' {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc a b, |f x| ≤ M := by
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf.abs
  exact ⟨|f x₀|, abs_nonneg _, fun x hx ↦ hmax hx⟩

private lemma exists_abs_le_on_square {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 1 ×ˢ Icc 0 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1, |f z t| ≤ M := by
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨((0 : ℝ), (0 : ℝ)), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩ hf.abs
  have hp₀_bdd : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |Function.uncurry f p| ≤ |f p₀.1 p₀.2| :=
    hp₀
  exact ⟨|f p₀.1 p₀.2|, abs_nonneg _, fun z hz t ht ↦ hp₀_bdd (z, t) ⟨hz, ht⟩⟩

private lemma exists_ext1_bounds {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1)) :
    ∃ fe f₁ : ℝ → ℝ, ∃ M0 M1 : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧ EqOn fe f (Icc 0 1) ∧ Continuous fe ∧
      Continuous f₁ ∧ (∀ l, HasDerivAt fe (f₁ l) l) ∧
      (∀ l ∈ Icc 0 1, |fe l| ≤ M0) ∧ (∀ l ∈ Icc 0 1, |f₁ l| ≤ M1) := by
  obtain ⟨fe, f₁, hfe_eq, _, hf₁_c, hfe_d, _⟩ :=
    exists_hasDerivAt_extension_of_contDiffOn_one zero_lt_one hf
  have hfe_c : Continuous fe := continuous_iff_continuousAt.mpr fun l ↦ (hfe_d l).continuousAt
  obtain ⟨M0, hM0_nn, hM0⟩ := exists_abs_le_on_Icc' zero_le_one hfe_c.continuousOn
  obtain ⟨M1, hM1_nn, hM1⟩ := exists_abs_le_on_Icc' zero_le_one hf₁_c.continuousOn
  exact ⟨fe, f₁, M0, M1, hM0_nn, hM1_nn, hfe_eq, hfe_c, hf₁_c, hfe_d, hM0, hM1⟩

private lemma exists_ext2_bounds {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    ∃ fe f₁ f₂ : ℝ → ℝ, ∃ M0 M1 M2 : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧ 0 ≤ M2 ∧ EqOn fe f (Icc 0 1) ∧
      Continuous fe ∧ Continuous f₁ ∧ Continuous f₂ ∧ (∀ l, HasDerivAt fe (f₁ l) l) ∧
      (∀ l, HasDerivAt f₁ (f₂ l) l) ∧ (∀ l ∈ Icc 0 1, |fe l| ≤ M0) ∧
      (∀ l ∈ Icc 0 1, |f₁ l| ≤ M1) ∧ (∀ l ∈ Icc 0 1, |f₂ l| ≤ M2) := by
  obtain ⟨fe, f₁, f₂, hfe_eq, _, _, hf₂_c, hfe_d, hf₁_d, _⟩ :=
    exists_hasDerivAt_extension_of_contDiffOn_two zero_lt_one hf
  have hfe_c : Continuous fe := continuous_iff_continuousAt.mpr fun l ↦ (hfe_d l).continuousAt
  have hf₁_c : Continuous f₁ := continuous_iff_continuousAt.mpr fun l ↦ (hf₁_d l).continuousAt
  obtain ⟨M0, hM0_nn, hM0⟩ := exists_abs_le_on_Icc' zero_le_one hfe_c.continuousOn
  obtain ⟨M1, hM1_nn, hM1⟩ := exists_abs_le_on_Icc' zero_le_one hf₁_c.continuousOn
  obtain ⟨M2, hM2_nn, hM2⟩ := exists_abs_le_on_Icc' zero_le_one hf₂_c.continuousOn
  exact ⟨fe, f₁, f₂, M0, M1, M2, hM0_nn, hM1_nn, hM2_nn, hfe_eq, hfe_c, hf₁_c, hf₂_c,
    hfe_d, hf₁_d, hM0, hM1, hM2⟩

private lemma abs_linear_phase_bound (μ : ℝ) {a b A B R : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B)
    {z m : ℝ} (hz : |z| ≤ 1) (hm : |m| ≤ |R|) (hA : 0 ≤ A) :
    |-μ * (a * m + z * b)| ≤ |μ| * (A * |R| + B) := by
  rw [abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg μ)
  · rw [abs_mul]; exact mul_le_mul ha hm (abs_nonneg m) hA
  · rw [abs_mul]; exact (mul_le_mul hz hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Uniform $O(\mathrm{meshStep}\, N_\lambda^2)$ wavelength trapezoidal error bound over
`z ∈ [0, 1]` and `m ∈ [-R, R]` when `I`, `ε_ν`, `ε_g` are $C^2$ on $[0, 1]$. -/
theorem exists_abs_wavelengthRate_sub_compositeTrapezoidal_le (μ R : ℝ) {I ε_ν ε_g : ℝ → ℝ}
    (hI : ContDiffOn ℝ 2 I (Icc 0 1)) (hε_ν : ContDiffOn ℝ 2 ε_ν (Icc 0 1))
    (hε_g : ContDiffOn ℝ 2 ε_g (Icc 0 1)) :
    ∃ C_lam ≥ 0, ∀ N_lam > 0, ∀ z ∈ Icc 0 1, ∀ m ∈ Icc (-R) R,
      |wavelengthRate μ I ε_ν ε_g z m -
        intervalIntegral.compositeTrapezoidal
          (fun lam ↦ eilersPeeters (adimIntensity μ I ε_ν ε_g lam z m)) 0 1 N_lam| ≤
        C_lam * meshStep N_lam ^ 2 := by
  obtain ⟨Ie, I₁, I₂, MI0, MI1, MI2, hMI0_nn, _, _, hIe_eq, hIe_c, hI₁_c, hI₂_c, hIe_d, hI₁_d,
    hMI0, hMI1, hMI2⟩ := exists_ext2_bounds hI
  obtain ⟨νe, ν₁, ν₂, Mν0, Mν1, Mν2, hMν0_nn, hMν1_nn, hMν2_nn, hνe_eq, hνe_c, hν₁_c, hν₂_c,
    hνe_d, hν₁_d, hMν0, hMν1, hMν2⟩ := exists_ext2_bounds hε_ν
  obtain ⟨ge, g₁, g₂, Mg0, Mg1, Mg2, _, _, _, hge_eq, hge_c, hg₁_c, hg₂_c, hge_d, hg₁_d,
    hMg0, hMg1, hMg2⟩ := exists_ext2_bounds hε_g
  let E_bnd := Real.exp (|μ| * (Mν0 * |R| + Mg0))
  let B₁ := (MI1 + MI0 * (|μ| * (Mν1 * |R| + Mg1))) * E_bnd
  let B₂ := (MI2 + 2 * MI1 * (|μ| * (Mν1 * |R| + Mg1)) +
    MI0 * (|μ| * (Mν2 * |R| + Mg2) + (|μ| * (Mν1 * |R| + Mg1)) ^ 2)) * E_bnd
  let M₂ := 6 * B₁ ^ 2 + 2 * B₂
  refine ⟨M₂ / 12, by positivity, fun N_lam hN_lam z hz m hm ↦ ?_⟩
  let φ : ℝ → ℝ := fun l ↦ -μ * (νe l * m + z * ge l)
  let φ' : ℝ → ℝ := fun l ↦ -μ * (ν₁ l * m + z * g₁ l)
  let φ'' : ℝ → ℝ := fun l ↦ -μ * (ν₂ l * m + z * g₂ l)
  let A : ℝ → ℝ := fun l ↦ Ie l * Real.exp (φ l)
  let A' : ℝ → ℝ := fun l ↦ (I₁ l + Ie l * φ' l) * Real.exp (φ l)
  let A'' : ℝ → ℝ := fun l ↦
    (I₂ l + 2 * I₁ l * φ' l + Ie l * (φ'' l + (φ' l) ^ 2)) * Real.exp (φ l)
  let h : ℝ → ℝ := fun l ↦ eilersPeeters (A l)
  let h' : ℝ → ℝ := fun l ↦ eilersPeetersDeriv1 (A l) * A' l
  let h'' : ℝ → ℝ := fun l ↦
    eilersPeetersDeriv2 (A l) * (A' l) ^ 2 + eilersPeetersDeriv1 (A l) * A'' l
  have hφ_d : ∀ l, HasDerivAt φ (φ' l) l := fun l ↦
    (((hνe_d l).mul_const m).add ((hge_d l).const_mul z)).const_mul (-μ)
  have hφ'_d : ∀ l, HasDerivAt φ' (φ'' l) l := fun l ↦
    (((hν₁_d l).mul_const m).add ((hg₁_d l).const_mul z)).const_mul (-μ)
  have hA_d : ∀ l, HasDerivAt A (A' l) l := fun l ↦
    ((hIe_d l).mul ((hφ_d l).exp)).congr_deriv (by dsimp only [A']; ring)
  have hA'_d : ∀ l, HasDerivAt A' (A'' l) l := fun l ↦
    (((hI₁_d l).add ((hIe_d l).mul (hφ'_d l))).mul ((hφ_d l).exp)).congr_deriv
      (by dsimp only [Pi.add_apply, Pi.mul_apply, A'']; ring)
  have hh_d : ∀ l, HasDerivAt h (h' l) l := fun l ↦
    (hasDerivAt_eilersPeeters_eq (A l)).comp l (hA_d l)
  have hh'_d : ∀ l, HasDerivAt h' (h'' l) l := fun l ↦
    (((hasDerivAt_eilersPeetersDeriv1 (A l)).comp l (hA_d l)).mul (hA'_d l)).congr_deriv
      (by dsimp only [Function.comp_apply, h'']; ring)
  have hh''_cont : Continuous h'' := by
    have hA_c : Continuous A := continuous_iff_continuousAt.mpr fun l ↦ (hA_d l).continuousAt
    have hA'_c : Continuous A' := continuous_iff_continuousAt.mpr fun l ↦ (hA'_d l).continuousAt
    have hφ'_c : Continuous φ' :=
      continuous_const.mul ((hν₁_c.mul continuous_const).add (continuous_const.mul hg₁_c))
    have hφ''_c : Continuous φ'' :=
      continuous_const.mul ((hν₂_c.mul continuous_const).add (continuous_const.mul hg₂_c))
    have hA''_c : Continuous A'' :=
      (((hI₂_c.add ((continuous_const.mul hI₁_c).mul hφ'_c)).add
        (hIe_c.mul (hφ''_c.add (hφ'_c.pow 2)))).mul (Real.continuous_exp.comp
          (continuous_const.mul ((hνe_c.mul continuous_const).add (continuous_const.mul hge_c)))))
    exact ((continuous_eilersPeetersDeriv2.comp hA_c).mul (hA'_c.pow 2)).add
      ((continuous_eilersPeetersDeriv1.comp hA_c).mul hA''_c)
  have hz_abs : |z| ≤ 1 := (abs_of_nonneg hz.1).trans_le hz.2
  have hm_abs : |m| ≤ |R| :=
    abs_le.mpr ⟨(neg_le_neg (le_abs_self R)).trans hm.1, hm.2.trans (le_abs_self R)⟩
  have hM₂ : ∀ l ∈ Icc (0 : ℝ) 1, |h'' l| ≤ M₂ := fun l hl ↦ by
    have hφ_b := abs_linear_phase_bound μ (hMν0 l hl) (hMg0 l hl) hz_abs hm_abs hMν0_nn
    have hφ'_b := abs_linear_phase_bound μ (hMν1 l hl) (hMg1 l hl) hz_abs hm_abs hMν1_nn
    have hφ''_b := abs_linear_phase_bound μ (hMν2 l hl) (hMg2 l hl) hz_abs hm_abs hMν2_nn
    have hexp_b : Real.exp (φ l) ≤ E_bnd := Real.exp_le_exp.mpr ((le_abs_self _).trans hφ_b)
    have hA'_b : |A' l| ≤ B₁ := by
      dsimp only [A', B₁]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul ((abs_add_le _ _).trans (add_le_add (hMI1 l hl) ?_)) hexp_b
        (Real.exp_pos _).le (by positivity)
      rw [abs_mul]; exact mul_le_mul (hMI0 l hl) hφ'_b (abs_nonneg _) hMI0_nn
    have hA''_b : |A'' l| ≤ B₂ := by
      dsimp only [A'', B₂]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul ?_ hexp_b (Real.exp_pos _).le (by positivity)
      refine (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (hMI2 l hl) ?_)) ?_)
      · rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hMI1 l hl) zero_le_two) hφ'_b
          (abs_nonneg _) (by positivity)
      · rw [abs_mul]
        refine mul_le_mul (hMI0 l hl) ((abs_add_le _ _).trans (add_le_add hφ''_b ?_))
          (abs_nonneg _) hMI0_nn
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hφ'_b 2
    dsimp only [h'', M₂]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_pow]
      exact mul_le_mul (abs_eilersPeetersDeriv2_le _) (pow_le_pow_left₀ (abs_nonneg _) hA'_b 2)
        (sq_nonneg _) (by norm_num)
    · rw [abs_mul]
      exact mul_le_mul (abs_eilersPeetersDeriv1_le_two _) hA''_b (abs_nonneg _) zero_le_two
  have hh_eq : ∀ l ∈ Icc (0 : ℝ) 1,
      eilersPeeters (adimIntensity μ I ε_ν ε_g l z m) = h l := fun l hl ↦ by
    dsimp only [h, A, φ]; rw [adimIntensity_def, hIe_eq hl, hνe_eq hl, hge_eq hl]
  have hint_eq : wavelengthRate μ I ε_ν ε_g z m = ∫ l in (0 : ℝ)..1, h l := by
    rw [wavelengthRate_def]
    exact intervalIntegral.integral_congr fun l hl ↦ by
      rw [uIcc_of_le zero_le_one] at hl; exact hh_eq l hl
  have htrap_eq : intervalIntegral.compositeTrapezoidal
      (fun lam ↦ eilersPeeters (adimIntensity μ I ε_ν ε_g lam z m)) 0 1 N_lam =
      intervalIntegral.compositeTrapezoidal h 0 1 N_lam := by
    rw [intervalIntegral.compositeTrapezoidal_def, intervalIntegral.compositeTrapezoidal_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < N_lam := Finset.mem_range.mp hk
    rw [intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalRule_def,
      hh_eq _ (intervalIntegral.trapezoidalNode_mem_Icc zero_le_one hN_lam.ne' hk_lt.le),
      hh_eq _ (intervalIntegral.trapezoidalNode_mem_Icc zero_le_one hN_lam.ne' hk_lt)]
  rw [hint_eq, htrap_eq]
  refine (intervalIntegral.abs_integral_sub_compositeTrapezoidal_le zero_le_one hN_lam
    (fun l _ ↦ hh_d l) (fun l _ ↦ hh'_d l) (hh''_cont.intervalIntegrable 0 1) hM₂).trans_eq ?_
  rw [meshStep_def]; ring

/-- Uniform $O(\mathrm{meshStep}\, N_\lambda)$ wavelength left-endpoint error bound over
`z ∈ [0, 1]` and `m ∈ [-R, R]` when `I`, `ε_ν`, `ε_g` are $C^1$ on $[0, 1]$. -/
theorem exists_abs_wavelengthRate_sub_compositeLeftEndpointSum_le (μ R : ℝ) {I ε_ν ε_g : ℝ → ℝ}
    (hI : ContDiffOn ℝ 1 I (Icc 0 1)) (hε_ν : ContDiffOn ℝ 1 ε_ν (Icc 0 1))
    (hε_g : ContDiffOn ℝ 1 ε_g (Icc 0 1)) :
    ∃ C_lam1 ≥ 0, ∀ N_lam > 0, ∀ z ∈ Icc 0 1, ∀ m ∈ Icc (-R) R,
      |wavelengthRate μ I ε_ν ε_g z m -
        Quadrature.compositeLeftEndpointSum
          (fun lam ↦ eilersPeeters (adimIntensity μ I ε_ν ε_g lam z m)) 0 1 N_lam| ≤
        C_lam1 * meshStep N_lam := by
  obtain ⟨Ie, I₁, MI0, MI1, hMI0_nn, _, hIe_eq, _, _, hIe_d, hMI0, hMI1⟩ := exists_ext1_bounds hI
  obtain ⟨νe, ν₁, Mν0, Mν1, hMν0_nn, hMν1_nn, hνe_eq, _, _, hνe_d, hMν0, hMν1⟩ :=
    exists_ext1_bounds hε_ν
  obtain ⟨ge, g₁, Mg0, Mg1, _, _, hge_eq, _, _, hge_d, hMg0, hMg1⟩ := exists_ext1_bounds hε_g
  let B₁ := (MI1 + MI0 * (|μ| * (Mν1 * |R| + Mg1))) * Real.exp (|μ| * (Mν0 * |R| + Mg0))
  refine ⟨B₁, by positivity, fun N_lam hN_lam z hz m hm ↦ ?_⟩
  let φ : ℝ → ℝ := fun l ↦ -μ * (νe l * m + z * ge l)
  let φ' : ℝ → ℝ := fun l ↦ -μ * (ν₁ l * m + z * g₁ l)
  let A : ℝ → ℝ := fun l ↦ Ie l * Real.exp (φ l)
  let A' : ℝ → ℝ := fun l ↦ (I₁ l + Ie l * φ' l) * Real.exp (φ l)
  let h : ℝ → ℝ := fun l ↦ eilersPeeters (A l)
  let h' : ℝ → ℝ := fun l ↦ eilersPeetersDeriv1 (A l) * A' l
  have hφ_d : ∀ l, HasDerivAt φ (φ' l) l := fun l ↦
    (((hνe_d l).mul_const m).add ((hge_d l).const_mul z)).const_mul (-μ)
  have hA_d : ∀ l, HasDerivAt A (A' l) l := fun l ↦
    ((hIe_d l).mul ((hφ_d l).exp)).congr_deriv (by dsimp only [A']; ring)
  have hh_d : ∀ l, HasDerivAt h (h' l) l := fun l ↦
    (hasDerivAt_eilersPeeters_eq (A l)).comp l (hA_d l)
  have hz_abs : |z| ≤ 1 := (abs_of_nonneg hz.1).trans_le hz.2
  have hm_abs : |m| ≤ |R| :=
    abs_le.mpr ⟨(neg_le_neg (le_abs_self R)).trans hm.1, hm.2.trans (le_abs_self R)⟩
  have hM₁ : ∀ l ∈ Ioo (0 : ℝ) 1, |h' l| ≤ 2 * B₁ := fun l hl_oo ↦ by
    have hl : l ∈ Icc 0 1 := Ioo_subset_Icc_self hl_oo
    have hφ_b := abs_linear_phase_bound μ (hMν0 l hl) (hMg0 l hl) hz_abs hm_abs hMν0_nn
    have hφ'_b := abs_linear_phase_bound μ (hMν1 l hl) (hMg1 l hl) hz_abs hm_abs hMν1_nn
    have hA'_b : |A' l| ≤ B₁ := by
      dsimp only [A', B₁]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul ((abs_add_le _ _).trans (add_le_add (hMI1 l hl) ?_))
        (Real.exp_le_exp.mpr ((le_abs_self _).trans hφ_b)) (Real.exp_pos _).le (by positivity)
      rw [abs_mul]; exact mul_le_mul (hMI0 l hl) hφ'_b (abs_nonneg _) hMI0_nn
    dsimp only [h']; rw [abs_mul]
    exact mul_le_mul (abs_eilersPeetersDeriv1_le_two _) hA'_b (abs_nonneg _) zero_le_two
  have hh_eq : ∀ l ∈ Icc (0 : ℝ) 1,
      eilersPeeters (adimIntensity μ I ε_ν ε_g l z m) = h l := fun l hl ↦ by
    dsimp only [h, A, φ]; rw [adimIntensity_def, hIe_eq hl, hνe_eq hl, hge_eq hl]
  have hint_eq : wavelengthRate μ I ε_ν ε_g z m = ∫ l in (0 : ℝ)..1, h l := by
    rw [wavelengthRate_def]
    exact intervalIntegral.integral_congr fun l hl ↦ by
      rw [uIcc_of_le zero_le_one] at hl; exact hh_eq l hl
  rw [hint_eq, Quadrature.compositeLeftEndpointSum_congr zero_le_one hh_eq,
    ← Quadrature.compositeLeftEndpointResidual_eq_intervalIntegral_sub zero_le_one]
  refine (Quadrature.abs_compositeLeftEndpointResidual_le_of_hasDerivAt zero_le_one hN_lam
    (fun l _ ↦ (hh_d l).continuousAt.continuousWithinAt) (fun l _ ↦ hh_d l) hM₁).trans_eq ?_
  rw [meshStep_def]; ring

private lemma exists_eilersPeeters_adimIntensity_lipschitz_m (μ R : ℝ) {I ε_ν ε_g : ℝ → ℝ}
    (hI : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    ∃ L_m ≥ 0, ∀ l ∈ Icc 0 1, ∀ z ∈ Icc 0 1, ∀ m₁ ∈ Icc (-R) R, ∀ m₂ ∈ Icc (-R) R,
      |eilersPeeters (adimIntensity μ I ε_ν ε_g l z m₁) -
        eilersPeeters (adimIntensity μ I ε_ν ε_g l z m₂)| ≤ L_m * |m₁ - m₂| := by
  obtain ⟨MI, _, hMI⟩ := exists_abs_le_on_Icc' zero_le_one hI
  obtain ⟨Mν, _, hMν⟩ := exists_abs_le_on_Icc' zero_le_one hε_ν
  obtain ⟨Mg, _, hMg⟩ := exists_abs_le_on_Icc' zero_le_one hε_g
  refine ⟨2 * MI * Real.exp (|μ| * (Mν * |R| + 1 * Mg)) * |μ| * Mν, by positivity, ?_⟩
  intro l hl z hz m₁ hm₁ m₂ hm₂
  have hz_abs : |z| ≤ 1 := (abs_of_nonneg hz.1).trans_le hz.2
  have hm₁_abs : |m₁| ≤ |R| :=
    abs_le.mpr ⟨(neg_le_neg (le_abs_self R)).trans hm₁.1, hm₁.2.trans (le_abs_self R)⟩
  have hm₂_abs : |m₂| ≤ |R| :=
    abs_le.mpr ⟨(neg_le_neg (le_abs_self R)).trans hm₂.1, hm₂.2.trans (le_abs_self R)⟩
  calc |eilersPeeters (adimIntensity μ I ε_ν ε_g l z m₁) -
        eilersPeeters (adimIntensity μ I ε_ν ε_g l z m₂)|
      ≤ 2 * |adimIntensity μ I ε_ν ε_g l z m₁ - adimIntensity μ I ε_ν ε_g l z m₂| :=
        abs_eilersPeeters_sub_le _ _
    _ ≤ 2 * (MI * Real.exp (|μ| * (Mν * |R| + 1 * Mg)) * |μ| * Mν * |m₁ - m₂|) :=
        mul_le_mul_of_nonneg_left (abs_adimIntensity_sub_le_of_bounds (hMI l hl) (hMν l hl)
          (hMg l hl) hz_abs hm₁_abs hm₂_abs) zero_le_two
    _ = 2 * MI * Real.exp (|μ| * (Mν * |R| + 1 * Mg)) * |μ| * Mν * |m₁ - m₂| := by ring

/-- Uniform discrete Lipschitz continuity in `m ∈ [-R, R]` (uniformly over `N_lam : ℕ` and
`z ∈ [0, 1]`) for the composite trapezoidal wavelength quadrature. -/
theorem exists_compositeTrapezoidal_eilersPeeters_lipschitz_m (μ R : ℝ) {I ε_ν ε_g : ℝ → ℝ}
    (hI : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    ∃ L_m ≥ 0, ∀ N_lam : ℕ, ∀ z ∈ Icc 0 1, ∀ m₁ ∈ Icc (-R) R, ∀ m₂ ∈ Icc (-R) R,
      |intervalIntegral.compositeTrapezoidal
          (fun lam ↦ eilersPeeters (adimIntensity μ I ε_ν ε_g lam z m₁)) 0 1 N_lam -
        intervalIntegral.compositeTrapezoidal
          (fun lam ↦ eilersPeeters (adimIntensity μ I ε_ν ε_g lam z m₂)) 0 1 N_lam| ≤
        L_m * |m₁ - m₂| := by
  obtain ⟨L_m, hLm_nn, hLm⟩ := exists_eilersPeeters_adimIntensity_lipschitz_m μ R hI hε_ν hε_g
  refine ⟨L_m, hLm_nn, fun N_lam z hz m₁ hm₁ m₂ hm₂ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N_lam with rfl | hN
  · simp [mul_nonneg hLm_nn (abs_nonneg _)]
  · rw [← intervalIntegral.compositeTrapezoidal_sub, abs_le]
    have hpos : intervalIntegral.compositeTrapezoidal (fun _ ↦ L_m * |m₁ - m₂|) 0 1 N_lam =
        L_m * |m₁ - m₂| := by
      rw [intervalIntegral.compositeTrapezoidal_const _ 0 1 hN.ne', sub_zero, one_mul]
    have hneg : intervalIntegral.compositeTrapezoidal (fun _ ↦ -(L_m * |m₁ - m₂|)) 0 1 N_lam =
        -(L_m * |m₁ - m₂|) := by
      rw [intervalIntegral.compositeTrapezoidal_const _ 0 1 hN.ne', sub_zero, one_mul]
    exact ⟨hneg ▸ intervalIntegral.compositeTrapezoidal_mono zero_le_one hN.ne' fun l hl ↦
        (abs_le.mp (hLm l hl z hz m₁ hm₁ m₂ hm₂)).1,
      hpos ▸ intervalIntegral.compositeTrapezoidal_mono zero_le_one hN.ne' fun l hl ↦
        (abs_le.mp (hLm l hl z hz m₁ hm₁ m₂ hm₂)).2⟩

/-- Uniform discrete Lipschitz continuity in `m ∈ [-R, R]` (uniformly over `N_lam : ℕ` and
`z ∈ [0, 1]`) for the composite left-endpoint wavelength quadrature. -/
theorem exists_compositeLeftEndpointSum_eilersPeeters_lipschitz_m (μ R : ℝ) {I ε_ν ε_g : ℝ → ℝ}
    (hI : ContinuousOn I (Icc 0 1)) (hε_ν : ContinuousOn ε_ν (Icc 0 1))
    (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    ∃ L_m ≥ 0, ∀ N_lam : ℕ, ∀ z ∈ Icc 0 1, ∀ m₁ ∈ Icc (-R) R, ∀ m₂ ∈ Icc (-R) R,
      |Quadrature.compositeLeftEndpointSum
          (fun lam ↦ eilersPeeters (adimIntensity μ I ε_ν ε_g lam z m₁)) 0 1 N_lam -
        Quadrature.compositeLeftEndpointSum
          (fun lam ↦ eilersPeeters (adimIntensity μ I ε_ν ε_g lam z m₂)) 0 1 N_lam| ≤
        L_m * |m₁ - m₂| := by
  obtain ⟨L_m, hLm_nn, hLm⟩ := exists_eilersPeeters_adimIntensity_lipschitz_m μ R hI hε_ν hε_g
  refine ⟨L_m, hLm_nn, fun N_lam z hz m₁ hm₁ m₂ hm₂ ↦ ?_⟩
  simpa using Quadrature.abs_compositeLeftEndpointSum_sub_le (J := N_lam) zero_le_one
    fun l hl ↦ hLm l hl z hz m₁ hm₁ m₂ hm₂

/-! ### 4. $C^2$ Space-Time Regularity of `IsVIESolution` and Uniform Quadrature Consistency -/

private lemma continuous_upper_integral_global {H : ℝ × ℝ → ℝ} (hH : Continuous H) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, H (s, p.2)) := by
  have hsub : ∀ p : ℝ × ℝ,
      (∫ s in (0 : ℝ)..p.1, H (s, p.2)) = p.1 * ∫ u in (0 : ℝ)..1, H (p.1 * u, p.2) := fun p ↦ by
    have hcomp := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
      (f := fun s ↦ H (s, p.2)) p.1 0
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero, mul_one] at hcomp; exact hcomp.symm
  simp_rw [hsub]
  have hinner : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ H (q.1.1 * q.2, q.1.2)) :=
    hH.comp (((continuous_fst.comp continuous_fst).mul continuous_snd).prodMk
      (continuous_snd.comp continuous_fst))
  exact continuous_fst.mul
    (contDiff_zero.mp ((contDiff_zero.mpr hinner).parametric_intervalIntegral))

private lemma continuousOn_upper_integral {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ Icc 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, F p.1 s) (Icc 0 1 ×ˢ Icc 0 1) := by
  let F_ext : ℝ × ℝ → ℝ := fun q ↦ F (clampUnit' q.2) (clampUnit' q.1)
  have hF_ext : Continuous F_ext :=
    hF.comp_continuous ((continuous_clampUnit'.comp continuous_snd).prodMk
      (continuous_clampUnit'.comp continuous_fst))
      fun q ↦ ⟨clampUnit'_mem_Icc q.2, clampUnit'_mem_Icc q.1⟩
  refine ((continuous_upper_integral_global hF_ext).comp
    (continuous_snd.prodMk continuous_fst)).continuousOn.congr fun p hp ↦ ?_
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hp.2.1] at hs; dsimp only [F_ext]
  rw [clampUnit'_eq_self hp.1, clampUnit'_eq_self ⟨hs.1, hs.2.trans hp.2.2⟩]

private lemma continuousOn_fixed_upper_integral {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ Icc 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, F s p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  have hswap : ContinuousOn (Function.uncurry fun a b ↦ F b a) (Icc 0 1 ×ˢ Icc 0 1) :=
    hF.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩
  exact (continuousOn_upper_integral hswap).comp (continuousOn_snd.prodMk continuousOn_fst)
    fun _ hp ↦ ⟨hp.2, hp.1⟩

private lemma hasDerivWithinAt_param_integral_Icc {F F' : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ Icc 0 1))
    (hF' : ContinuousOn (Function.uncurry F') (Icc 0 1 ×ˢ Icc 0 1))
    (hd : ∀ τ ∈ Icc 0 1, ∀ z ∈ Icc 0 1,
      HasDerivWithinAt (fun z' ↦ F z' τ) (F' z τ) (Icc 0 1) z)
    {t z : ℝ} (ht : t ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    HasDerivWithinAt (fun z' ↦ ∫ τ in (0 : ℝ)..t, F z' τ)
      (∫ τ in (0 : ℝ)..t, F' z τ) (Icc 0 1) z := by
  let F'_ext : ℝ × ℝ → ℝ := fun q ↦ F' (clampUnit' q.1) (clampUnit' q.2)
  have hF'_ext : Continuous F'_ext :=
    hF'.comp_continuous ((continuous_clampUnit'.comp continuous_fst).prodMk
      (continuous_clampUnit'.comp continuous_snd))
      fun q ↦ ⟨clampUnit'_mem_Icc q.1, clampUnit'_mem_Icc q.2⟩
  have hF0_cont : Continuous (fun τ ↦ F 0 (clampUnit' τ)) :=
    (hF.comp (continuousOn_const.prodMk continuousOn_id)
      fun τ hτ ↦ ⟨⟨le_rfl, zero_le_one⟩, hτ⟩).comp_continuous
      continuous_clampUnit' clampUnit'_mem_Icc
  let F_ext : ℝ × ℝ → ℝ := fun q ↦ F 0 (clampUnit' q.2) + ∫ s in (0 : ℝ)..q.1, F'_ext (s, q.2)
  have hF_ext : Continuous F_ext :=
    (hF0_cont.comp continuous_snd).add (continuous_upper_integral_global hF'_ext)
  have hF_ext_d : ∀ x τ : ℝ, HasDerivAt (fun x' ↦ F_ext (x', τ)) (F'_ext (x, τ)) x := fun x τ ↦ by
    have hc : Continuous (fun s ↦ F'_ext (s, τ)) :=
      hF'_ext.comp (continuous_id.prodMk continuous_const)
    simpa [F_ext] using (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt).const_add (F 0 (clampUnit' τ))
  let K : Set (ℝ × ℝ) := Icc (z - 1) (z + 1) ×ˢ Icc 0 t
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn (s := K)
    ⟨(z, 0), ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, ht.1⟩⟩⟩ hF'_ext.abs.continuousOn
  have hp₀_bdd : ∀ p ∈ K, |F'_ext p| ≤ |F'_ext p₀| := hp₀
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x τ ↦ F_ext (x, τ)) (F' := fun x τ ↦ F'_ext (x, τ)) (bound := fun _ ↦ |F'_ext p₀|)
    (s := Icc (z - 1) (z + 1)) (x₀ := z) (a := 0) (b := t)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun x ↦
      (hF_ext.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF_ext.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t)
    ((hF'_ext.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun τ hτ x hx ↦ by
      rw [Real.norm_eq_abs]
      exact hp₀_bdd (x, τ) ⟨hx, by have h1 := uIoc_subset_uIcc hτ; rwa [uIcc_of_le ht.1] at h1⟩)
    intervalIntegrable_const (ae_of_all _ fun τ _ x _ ↦ hF_ext_d x τ)
  have hF_ext_eq : ∀ x ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc 0 t, F_ext (x, τ) = F x τ := fun x hx τ hτ ↦ by
    have hτ_cc : τ ∈ Icc 0 1 := ⟨hτ.1, hτ.2.trans ht.2⟩
    have hFs_c : ContinuousOn (fun s ↦ F s τ) (Icc 0 x) :=
      hF.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨⟨hs.1, hs.2.trans hx.2⟩, hτ_cc⟩
    have hFs'_c : ContinuousOn (fun s ↦ F' s τ) (Icc 0 x) :=
      hF'.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨⟨hs.1, hs.2.trans hx.2⟩, hτ_cc⟩
    have hftc := integral_hasDerivAt_eq_of_hasDerivWithinAt (g' := fun s ↦ F'_ext (s, τ)) hFs_c
      (fun s hs ↦ (hd τ hτ_cc s ⟨hs.1, hs.2.trans hx.2⟩).mono (Icc_subset_Icc_right hx.2))
      hFs'_c (fun s hs ↦ by
        dsimp only [F'_ext]
        rw [clampUnit'_eq_self ⟨hs.1, hs.2.trans hx.2⟩, clampUnit'_eq_self hτ_cc])
      (right_mem_Icc.mpr hx.1)
    dsimp only [F_ext]; rw [clampUnit'_eq_self hτ_cc]; exact hftc
  have hderiv_eq : (∫ τ in (0 : ℝ)..t, F'_ext (z, τ)) = ∫ τ in (0 : ℝ)..t, F' z τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le ht.1] at hτ
      dsimp only [F'_ext]; rw [clampUnit'_eq_self hz, clampUnit'_eq_self ⟨hτ.1, hτ.2.trans ht.2⟩]
  rw [hderiv_eq] at hdom
  refine hdom.2.hasDerivWithinAt.congr (fun x hx ↦ ?_) ?_
  · refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ; exact (hF_ext_eq x hx τ hτ).symm
  · refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ; exact (hF_ext_eq z hz τ hτ).symm

private lemma hasDerivWithinAt_comp_prod {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {u v : ℝ → ℝ} {u' v' : ℝ} {s : Set ℝ} {x : ℝ}
    (hu : HasDerivWithinAt u u' s x) (hv : HasDerivWithinAt v v' s x) :
    HasDerivWithinAt (fun t ↦ Φ (u t, v t))
      (fderiv ℝ Φ (u x, v x) (1, 0) * u' + fderiv ℝ Φ (u x, v x) (0, 1) * v') s x := by
  have hF : HasFDerivAt Φ (fderiv ℝ Φ (u x, v x)) (u x, v x) :=
    (hΦ.differentiable one_ne_zero (u x, v x)).hasFDerivAt
  refine (hF.comp_hasFDerivWithinAt x
    (hu.hasFDerivWithinAt.prodMk hv.hasFDerivWithinAt)).hasDerivWithinAt.congr_deriv ?_
  have hlin : (u', v') = u' • ((1 : ℝ), (0 : ℝ)) + v' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm u', mul_comm v']

private lemma contDiff_fderiv_apply {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (v : ℝ × ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ Φ p v) :=
  (hΦ.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiffOn_two_of_hasDerivWithinAt {f f₁ f₂ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivWithinAt f (f₁ x) (Icc a b) x)
    (hf₂ : ∀ x ∈ Icc a b, HasDerivWithinAt f₁ (f₂ x) (Icc a b) x)
    (hf₂_cont : ContinuousOn f₂ (Icc a b)) : ContDiffOn ℝ 2 f (Icc a b) := by
  have hf₁_cd : ContDiffOn ℝ 1 f₁ (Icc a b) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mpr
      ⟨fun x hx ↦ (hf₂ x hx).differentiableWithinAt,
        hf₂_cont.congr fun x hx ↦ (hf₂ x hx).derivWithin (uniqueDiffOn_Icc hab x hx)⟩
  exact (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab) (n := 1)).mpr
    ⟨fun x hx ↦ (hf₁ x hx).differentiableWithinAt, fun h ↦ absurd h (by simp),
      hf₁_cd.congr fun x hx ↦ (hf₁ x hx).derivWithin (uniqueDiffOn_Icc hab x hx)⟩

private def rateDz (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ (Function.uncurry (wavelengthRate μ I ε_ν ε_g)) p (1, 0)

private def rateDm (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ (Function.uncurry (wavelengthRate μ I ε_ν ε_g)) p (0, 1)

private lemma temporal_regularity_data {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    ∃ c_t c_tt G_t G_tt : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry c_t) (Icc 0 1 ×ˢ Icc 0 1) ∧
      ContinuousOn (Function.uncurry c_tt) (Icc 0 1 ×ˢ Icc 0 1) ∧
      ContinuousOn (Function.uncurry G_t) (Icc 0 1 ×ˢ Icc 0 1) ∧
      ContinuousOn (Function.uncurry G_tt) (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1, HasDerivWithinAt (c z) (c_t z t) (Icc 0 1) t) ∧
      (∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1, HasDerivWithinAt (c_t z) (c_tt z t) (Icc 0 1) t) ∧
      (∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
        HasDerivWithinAt (fun τ ↦ wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ))
          (G_t z t) (Icc 0 1) t) ∧
      (∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1, HasDerivWithinAt (G_t z) (G_tt z t) (Icc 0 1) t) := by
  let R := Function.uncurry (wavelengthRate μ I ε_ν ε_g)
  have hR : ContDiff ℝ ∞ R := contDiff_wavelengthRate (n := (⊤ : ℕ∞)) μ hI hε_ν hε_g
  let R_m := rateDm μ I ε_ν ε_g
  let R_mm : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ R_m p (0, 1)
  have hRm_cd : ContDiff ℝ ∞ R_m := contDiff_fderiv_apply hR (0, 1)
  have hRmm_cd : ContDiff ℝ ∞ R_mm := contDiff_fderiv_apply hRm_cd (0, 1)
  let M : ℝ → ℝ → ℝ := fun z t ↦ ∫ ζ in (0 : ℝ)..z, c ζ t
  have hM_cont := continuousOn_fixed_upper_integral hc.continuousOn
  let G : ℝ → ℝ → ℝ := fun z t ↦ R (z, M z t)
  have hG_cont : ContinuousOn (Function.uncurry G) (Icc 0 1 ×ˢ Icc 0 1) :=
    hR.continuous.comp_continuousOn (continuousOn_fst.prodMk hM_cont)
  have hw_fst : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1) (Icc 0 1 ×ˢ Icc 0 1) :=
    hw.comp continuousOn_fst fun _ hp ↦ hp.1
  let c_t : ℝ → ℝ → ℝ := fun z t ↦ -ξ * w z * c z t * G z t
  have hct_cont : ContinuousOn (Function.uncurry c_t) (Icc 0 1 ×ˢ Icc 0 1) :=
    ((continuousOn_const.mul hw_fst).mul hc.continuousOn).mul hG_cont
  have hc_pde : ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
      HasDerivWithinAt (c z) (c_t z t) (Icc 0 1) t := fun z hz t ht ↦ by
    have hpde :=
      ((isContinuousSolution_iff_isVIESolution hI hε_ν hε_g).mpr hc).hasDerivWithinAt hz ht
    simpa only [c_t, G, R, M, Function.uncurry, ← wavelengthRate_def] using hpde
  have hswap : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry f) (Icc 0 1 ×ˢ Icc 0 1) →
      ContinuousOn (Function.uncurry fun a b ↦ f b a) (Icc 0 1 ×ˢ Icc 0 1) := fun hf ↦
    hf.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩
  let M_t : ℝ → ℝ → ℝ := fun z t ↦ ∫ ζ in (0 : ℝ)..z, c_t ζ t
  have hMt_cont := continuousOn_fixed_upper_integral hct_cont
  have hM_d : ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1, HasDerivWithinAt (M z) (M_t z t) (Icc 0 1) t :=
    fun z hz t ht ↦ hasDerivWithinAt_param_integral_Icc (hswap hc.continuousOn) (hswap hct_cont)
      (fun ζ hζ t' ht' ↦ hc_pde ζ hζ t' ht') hz ht
  let G_t : ℝ → ℝ → ℝ := fun z t ↦ R_m (z, M z t) * M_t z t
  have hRm_comp : ContinuousOn (fun p : ℝ × ℝ ↦ R_m (p.1, M p.1 p.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
    hRm_cd.continuous.comp_continuousOn (continuousOn_fst.prodMk hM_cont)
  have hGt_cont : ContinuousOn (Function.uncurry G_t) (Icc 0 1 ×ˢ Icc 0 1) := hRm_comp.mul hMt_cont
  have hG_d : ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1, HasDerivWithinAt (G z) (G_t z t) (Icc 0 1) t :=
    fun z hz t ht ↦ (hasDerivWithinAt_comp_prod (hR.of_le (by simp))
      (hasDerivWithinAt_const t (Icc 0 1) z) (hM_d z hz t ht)).congr_deriv
      (by dsimp only [G_t, R_m, rateDm]; ring)
  let c_tt : ℝ → ℝ → ℝ := fun z t ↦ -ξ * w z * (c_t z t * G z t + c z t * G_t z t)
  have hctt_cont : ContinuousOn (Function.uncurry c_tt) (Icc 0 1 ×ˢ Icc 0 1) :=
    (continuousOn_const.mul hw_fst).mul ((hct_cont.mul hG_cont).add (hc.continuousOn.mul hGt_cont))
  have hct_d : ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
      HasDerivWithinAt (c_t z) (c_tt z t) (Icc 0 1) t := fun z hz t ht ↦
    ((((hc_pde z hz t ht).mul (hG_d z hz t ht)).const_mul (-ξ * w z)).congr
      (fun _ _ ↦ by dsimp only [c_t, Pi.mul_apply]; ring)
      (by dsimp only [c_t, Pi.mul_apply]; ring)).congr_deriv (by dsimp only [c_tt])
  let M_tt : ℝ → ℝ → ℝ := fun z t ↦ ∫ ζ in (0 : ℝ)..z, c_tt ζ t
  have hMtt_cont := continuousOn_fixed_upper_integral hctt_cont
  have hMt_d : ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1, HasDerivWithinAt (M_t z) (M_tt z t) (Icc 0 1) t :=
    fun z hz t ht ↦ hasDerivWithinAt_param_integral_Icc (hswap hct_cont) (hswap hctt_cont)
      (fun ζ hζ t' ht' ↦ hct_d ζ hζ t' ht') hz ht
  let G_tt : ℝ → ℝ → ℝ := fun z t ↦ R_mm (z, M z t) * M_t z t ^ 2 + R_m (z, M z t) * M_tt z t
  have hRmm_comp : ContinuousOn (fun p : ℝ × ℝ ↦ R_mm (p.1, M p.1 p.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
    hRmm_cd.continuous.comp_continuousOn (continuousOn_fst.prodMk hM_cont)
  have hGtt_cont : ContinuousOn (Function.uncurry G_tt) (Icc 0 1 ×ˢ Icc 0 1) :=
    (hRmm_comp.mul (hMt_cont.pow 2)).add (hRm_comp.mul hMtt_cont)
  have hGt_d : ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1, HasDerivWithinAt (G_t z) (G_tt z t) (Icc 0 1) t :=
    fun z hz t ht ↦ by
      have hRm_d : HasDerivWithinAt (fun τ ↦ R_m (z, M z τ))
          (R_mm (z, M z t) * M_t z t) (Icc 0 1) t :=
        (hasDerivWithinAt_comp_prod (hRm_cd.of_le (by simp))
          (hasDerivWithinAt_const t (Icc 0 1) z) (hM_d z hz t ht)).congr_deriv
          (by dsimp only [R_mm]; ring)
      exact (hRm_d.mul (hMt_d z hz t ht)).congr_deriv (by dsimp only [G_tt]; ring)
  exact ⟨c_t, c_tt, G_t, G_tt, hct_cont, hctt_cont, hGt_cont, hGtt_cont, hc_pde, hct_d, hG_d, hGt_d⟩

private lemma hasDerivWithinAt_spatial_mass {c : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry c) (Icc 0 1 ×ˢ Icc 0 1))
    {τ z : ℝ} (hτ : τ ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    HasDerivWithinAt (fun z' ↦ ∫ ζ in (0 : ℝ)..z', c ζ τ) (c z τ) (Icc 0 1) z := by
  let c_ext : ℝ → ℝ := fun ζ ↦ c (clampUnit' ζ) τ
  have hc_ext : Continuous c_ext :=
    (hc.comp (continuousOn_id.prodMk continuousOn_const) fun ζ hζ ↦ ⟨hζ, hτ⟩).comp_continuous
      continuous_clampUnit' clampUnit'_mem_Icc
  have hd := intervalIntegral.integral_hasDerivAt_right (hc_ext.intervalIntegrable 0 z)
    (hc_ext.stronglyMeasurableAtFilter volume (𝓝 z)) hc_ext.continuousAt
  rw [show c_ext z = c z τ by dsimp only [c_ext]; rw [clampUnit'_eq_self hz]] at hd
  refine hd.hasDerivWithinAt.congr (fun z' hz' ↦ ?_) ?_
  · refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
    rw [uIcc_of_le hz'.1] at hζ; dsimp only [c_ext]
    rw [clampUnit'_eq_self ⟨hζ.1, hζ.2.trans hz'.2⟩]
  · refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
    rw [uIcc_of_le hz.1] at hζ; dsimp only [c_ext]
    rw [clampUnit'_eq_self ⟨hζ.1, hζ.2.trans hz.2⟩]

private structure SpatialStage1 (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (c : ℝ → ℝ → ℝ) where
  G_z : ℝ → ℝ → ℝ
  J : ℝ → ℝ → ℝ
  J_z : ℝ → ℝ → ℝ
  c_z : ℝ → ℝ → ℝ
  G_z_eq : ∀ z τ, G_z z τ =
    rateDz μ I ε_ν ε_g (z, ∫ ζ in (0 : ℝ)..z, c ζ τ) +
      rateDm μ I ε_ν ε_g (z, ∫ ζ in (0 : ℝ)..z, c ζ τ) * c z τ
  J_eq : ∀ z t, J z t =
    ∫ τ in (0 : ℝ)..t, wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ)
  J_z_eq : ∀ z t, J_z z t = ∫ τ in (0 : ℝ)..t, G_z z τ
  c_z_eq : ∀ z t, c_z z t = c z t * (-ξ * (derivWithin w (Icc 0 1) z * J z t + w z * J_z z t))
  G_z_cont : ContinuousOn (Function.uncurry G_z) (Icc 0 1 ×ˢ Icc 0 1)
  J_cont : ContinuousOn (Function.uncurry J) (Icc 0 1 ×ˢ Icc 0 1)
  J_z_cont : ContinuousOn (Function.uncurry J_z) (Icc 0 1 ×ˢ Icc 0 1)
  c_z_cont : ContinuousOn (Function.uncurry c_z) (Icc 0 1 ×ˢ Icc 0 1)
  J_dz : ∀ t ∈ Icc 0 1, ∀ z ∈ Icc 0 1, HasDerivWithinAt (fun z' ↦ J z' t) (J_z z t) (Icc 0 1) z
  c_dz : ∀ t ∈ Icc 0 1, ∀ z ∈ Icc 0 1, HasDerivWithinAt (fun z' ↦ c z' t) (c_z z t) (Icc 0 1) z

private lemma mkSpatialStage1 {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hw : ContDiffOn ℝ 1 w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    Nonempty (SpatialStage1 ξ μ w I ε_ν ε_g c) := by
  let R := Function.uncurry (wavelengthRate μ I ε_ν ε_g)
  have hR : ContDiff ℝ ∞ R := contDiff_wavelengthRate (n := (⊤ : ℕ∞)) μ hI hε_ν hε_g
  let R_z := rateDz μ I ε_ν ε_g
  let R_m := rateDm μ I ε_ν ε_g
  have hRz_cd : ContDiff ℝ ∞ R_z := contDiff_fderiv_apply hR (1, 0)
  have hRm_cd : ContDiff ℝ ∞ R_m := contDiff_fderiv_apply hR (0, 1)
  let M : ℝ → ℝ → ℝ := fun z t ↦ ∫ ζ in (0 : ℝ)..z, c ζ t
  have hM_cont := continuousOn_fixed_upper_integral hc.continuousOn
  let G : ℝ → ℝ → ℝ := fun z τ ↦ R (z, M z τ)
  have hG_cont : ContinuousOn (Function.uncurry G) (Icc 0 1 ×ˢ Icc 0 1) :=
    hR.continuous.comp_continuousOn (continuousOn_fst.prodMk hM_cont)
  let G_z : ℝ → ℝ → ℝ := fun z τ ↦ R_z (z, M z τ) + R_m (z, M z τ) * c z τ
  have hGz_cont : ContinuousOn (Function.uncurry G_z) (Icc 0 1 ×ˢ Icc 0 1) :=
    (hRz_cd.continuous.comp_continuousOn (continuousOn_fst.prodMk hM_cont)).add
      ((hRm_cd.continuous.comp_continuousOn (continuousOn_fst.prodMk hM_cont)).mul hc.continuousOn)
  have hG_dz : ∀ τ ∈ Icc 0 1, ∀ z ∈ Icc 0 1,
      HasDerivWithinAt (fun z' ↦ G z' τ) (G_z z τ) (Icc 0 1) z := fun τ hτ z hz ↦
    (hasDerivWithinAt_comp_prod (hR.of_le (by simp)) (hasDerivWithinAt_id z (Icc 0 1))
      (hasDerivWithinAt_spatial_mass hc.continuousOn hτ hz)).congr_deriv
      (by dsimp only [G_z, R_z, R_m, rateDz, rateDm, id_eq]; ring)
  let J : ℝ → ℝ → ℝ := fun z t ↦ ∫ τ in (0 : ℝ)..t, G z τ
  let J_z : ℝ → ℝ → ℝ := fun z t ↦ ∫ τ in (0 : ℝ)..t, G_z z τ
  have hJ_cont := continuousOn_upper_integral hG_cont
  have hJz_cont := continuousOn_upper_integral hGz_cont
  have hJ_dz : ∀ t ∈ Icc 0 1, ∀ z ∈ Icc 0 1,
      HasDerivWithinAt (fun z' ↦ J z' t) (J_z z t) (Icc 0 1) z :=
    fun t ht z hz ↦ hasDerivWithinAt_param_integral_Icc hG_cont hGz_cont hG_dz ht hz
  let w₁ := derivWithin w (Icc 0 1)
  let c_z : ℝ → ℝ → ℝ := fun z t ↦ c z t * (-ξ * (w₁ z * J z t + w z * J_z z t))
  have hw_f : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1) (Icc 0 1 ×ˢ Icc 0 1) :=
    hw.continuousOn.comp continuousOn_fst fun _ hp ↦ hp.1
  have hw₁_f : ContinuousOn (fun p : ℝ × ℝ ↦ w₁ p.1) (Icc 0 1 ×ˢ Icc 0 1) :=
    (hw.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).comp continuousOn_fst
      fun _ hp ↦ hp.1
  have hcz_cont : ContinuousOn (Function.uncurry c_z) (Icc 0 1 ×ˢ Icc 0 1) :=
    hc.continuousOn.mul (continuousOn_const.mul ((hw₁_f.mul hJ_cont).add (hw_f.mul hJz_cont)))
  have hc_dz : ∀ t ∈ Icc 0 1, ∀ z ∈ Icc 0 1,
      HasDerivWithinAt (fun z' ↦ c z' t) (c_z z t) (Icc 0 1) z := fun t ht z hz ↦ by
    have hexp := (((hw.differentiableOn one_ne_zero z hz).hasDerivWithinAt.mul
      (hJ_dz t ht z hz)).const_mul (-ξ)).exp
    refine (hexp.congr
      (fun z' hz' ↦ by
        dsimp only [Function.uncurry, Pi.mul_apply, J, G, R, M]
        rw [← mul_assoc, ← hc.eq_exp hz' ht])
      (by
        dsimp only [Function.uncurry, Pi.mul_apply, J, G, R, M]
        rw [← mul_assoc, ← hc.eq_exp hz ht])).congr_deriv ?_
    have hcz_eq : Real.exp (-ξ * (w z * J z t)) = c z t := by
      dsimp only [Function.uncurry, J, G, R, M]; rw [← mul_assoc, ← hc.eq_exp hz ht]
    dsimp only [Pi.mul_apply, c_z]; rw [hcz_eq]
  exact ⟨⟨G_z, J, J_z, c_z, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    hGz_cont, hJ_cont, hJz_cont, hcz_cont, hJ_dz, hc_dz⟩⟩

private lemma spatial_regularity_data_one {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hw : ContDiffOn ℝ 1 w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    ∃ c_z : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry c_z) (Icc 0 1 ×ˢ Icc 0 1) ∧
      ∀ t ∈ Icc 0 1, ∀ z ∈ Icc 0 1, HasDerivWithinAt (fun z' ↦ c z' t) (c_z z t) (Icc 0 1) z := by
  obtain ⟨s⟩ := mkSpatialStage1 hc hw hI hε_ν hε_g
  exact ⟨s.c_z, s.c_z_cont, s.c_dz⟩

private lemma spatial_regularity_data_two {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hw : ContDiffOn ℝ 2 w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    ∃ c_z c_zz : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry c_z) (Icc 0 1 ×ˢ Icc 0 1) ∧
      ContinuousOn (Function.uncurry c_zz) (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc 0 1, ∀ z ∈ Icc 0 1,
        HasDerivWithinAt (fun z' ↦ c z' t) (c_z z t) (Icc 0 1) z) ∧
      (∀ t ∈ Icc 0 1, ∀ z ∈ Icc 0 1,
        HasDerivWithinAt (fun z' ↦ c_z z' t) (c_zz z t) (Icc 0 1) z) := by
  obtain ⟨s⟩ := mkSpatialStage1 hc (hw.of_le (by norm_num)) hI hε_ν hε_g
  have hR : ContDiff ℝ ∞ (Function.uncurry (wavelengthRate μ I ε_ν ε_g)) :=
    contDiff_wavelengthRate (n := (⊤ : ℕ∞)) μ hI hε_ν hε_g
  let R_z := rateDz μ I ε_ν ε_g
  let R_m := rateDm μ I ε_ν ε_g
  let R_zz : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ R_z p (1, 0)
  let R_zm : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ R_z p (0, 1)
  let R_mz : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ R_m p (1, 0)
  let R_mm : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ R_m p (0, 1)
  have hRz_cd : ContDiff ℝ ∞ R_z := contDiff_fderiv_apply hR (1, 0)
  have hRm_cd : ContDiff ℝ ∞ R_m := contDiff_fderiv_apply hR (0, 1)
  let M : ℝ → ℝ → ℝ := fun z t ↦ ∫ ζ in (0 : ℝ)..z, c ζ t
  have hM_cont := continuousOn_fixed_upper_integral hc.continuousOn
  let G_zz : ℝ → ℝ → ℝ := fun z τ ↦
    (R_zz (z, M z τ) + R_zm (z, M z τ) * c z τ) +
      ((R_mz (z, M z τ) + R_mm (z, M z τ) * c z τ) * c z τ + R_m (z, M z τ) * s.c_z z τ)
  have hGzz_cont : ContinuousOn (Function.uncurry G_zz) (Icc 0 1 ×ˢ Icc 0 1) :=
    (((contDiff_fderiv_apply hRz_cd (1, 0)).continuous.comp_continuousOn
      (continuousOn_fst.prodMk hM_cont)).add
      (((contDiff_fderiv_apply hRz_cd (0, 1)).continuous.comp_continuousOn
        (continuousOn_fst.prodMk hM_cont)).mul hc.continuousOn)).add
      (((((contDiff_fderiv_apply hRm_cd (1, 0)).continuous.comp_continuousOn
          (continuousOn_fst.prodMk hM_cont)).add
        (((contDiff_fderiv_apply hRm_cd (0, 1)).continuous.comp_continuousOn
          (continuousOn_fst.prodMk hM_cont)).mul hc.continuousOn)).mul hc.continuousOn).add
        ((hRm_cd.continuous.comp_continuousOn (continuousOn_fst.prodMk hM_cont)).mul s.c_z_cont))
  have hGz_dz : ∀ τ ∈ Icc 0 1, ∀ z ∈ Icc 0 1,
      HasDerivWithinAt (fun z' ↦ s.G_z z' τ) (G_zz z τ) (Icc 0 1) z := fun τ hτ z hz ↦ by
    have hd1 := hasDerivWithinAt_comp_prod (hRz_cd.of_le (by simp))
      (hasDerivWithinAt_id z (Icc 0 1)) (hasDerivWithinAt_spatial_mass hc.continuousOn hτ hz)
    have hd2 := hasDerivWithinAt_comp_prod (hRm_cd.of_le (by simp))
      (hasDerivWithinAt_id z (Icc 0 1)) (hasDerivWithinAt_spatial_mass hc.continuousOn hτ hz)
    refine ((hd1.add (hd2.mul (s.c_dz τ hτ z hz))).congr (fun z' _ ↦ s.G_z_eq z' τ)
      (s.G_z_eq z τ)).congr_deriv ?_
    dsimp only [G_zz, R_zz, R_zm, R_mz, R_mm, id_eq]; ring
  let J_zz : ℝ → ℝ → ℝ := fun z t ↦ ∫ τ in (0 : ℝ)..t, G_zz z τ
  have hJzz_cont := continuousOn_upper_integral hGzz_cont
  have hJz_dz : ∀ t ∈ Icc 0 1, ∀ z ∈ Icc 0 1,
      HasDerivWithinAt (fun z' ↦ s.J_z z' t) (J_zz z t) (Icc 0 1) z := fun t ht z hz ↦
    (hasDerivWithinAt_param_integral_Icc s.G_z_cont hGzz_cont hGz_dz ht hz).congr
      (fun z' _ ↦ s.J_z_eq z' t) (s.J_z_eq z t)
  let w₁ := derivWithin w (Icc 0 1)
  let w₂ := derivWithin w₁ (Icc 0 1)
  have hw₁_cd : ContDiffOn ℝ 1 w₁ (Icc 0 1) :=
    hw.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  let c_zz : ℝ → ℝ → ℝ := fun z t ↦
    s.c_z z t * (-ξ * (w₁ z * s.J z t + w z * s.J_z z t)) +
      c z t * (-ξ * (w₂ z * s.J z t + 2 * w₁ z * s.J_z z t + w z * J_zz z t))
  have hw_f : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1) (Icc 0 1 ×ˢ Icc 0 1) :=
    hw.continuousOn.comp continuousOn_fst fun _ hp ↦ hp.1
  have hw₁_f : ContinuousOn (fun p : ℝ × ℝ ↦ w₁ p.1) (Icc 0 1 ×ˢ Icc 0 1) :=
    hw₁_cd.continuousOn.comp continuousOn_fst fun _ hp ↦ hp.1
  have hw₂_f : ContinuousOn (fun p : ℝ × ℝ ↦ w₂ p.1) (Icc 0 1 ×ˢ Icc 0 1) :=
    (hw₁_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).comp continuousOn_fst
      fun _ hp ↦ hp.1
  have hczz_cont : ContinuousOn (Function.uncurry c_zz) (Icc 0 1 ×ˢ Icc 0 1) :=
    (s.c_z_cont.mul (continuousOn_const.mul ((hw₁_f.mul s.J_cont).add (hw_f.mul s.J_z_cont)))).add
      (hc.continuousOn.mul (continuousOn_const.mul
        (((hw₂_f.mul s.J_cont).add ((continuousOn_const.mul hw₁_f).mul s.J_z_cont)).add
          (hw_f.mul hJzz_cont))))
  have hcz_dz : ∀ t ∈ Icc 0 1, ∀ z ∈ Icc 0 1,
      HasDerivWithinAt (fun z' ↦ s.c_z z' t) (c_zz z t) (Icc 0 1) z := fun t ht z hz ↦ by
    have hE_d : HasDerivWithinAt (fun z' ↦ -ξ * (w₁ z' * s.J z' t + w z' * s.J_z z' t))
        (-ξ * ((w₂ z * s.J z t + w₁ z * s.J_z z t) + (w₁ z * s.J_z z t + w z * J_zz z t)))
        (Icc 0 1) z :=
      ((((hw₁_cd.differentiableOn one_ne_zero z hz).hasDerivWithinAt).mul (s.J_dz t ht z hz)).add
        (((hw.differentiableOn (by norm_num) z hz).hasDerivWithinAt).mul
          (hJz_dz t ht z hz))).const_mul (-ξ)
    refine (((s.c_dz t ht z hz).mul hE_d).congr (fun z' _ ↦ s.c_z_eq z' t)
      (s.c_z_eq z t)).congr_deriv ?_
    dsimp only [c_zz]; ring
  exact ⟨s.c_z, c_zz, s.c_z_cont, hczz_cont, s.c_dz, hcz_dz⟩

/-- Uniform $L^\infty$ bound on an `IsVIESolution` over $[0, 1]^2$ (without sign restrictions). -/
theorem IsVIESolution.exists_abs_le_on_Icc {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c) :
    ∃ R_c ≥ 0, ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1, |c z t| ≤ R_c :=
  exists_abs_le_on_square hc.continuousOn

/-- Every `IsVIESolution` is $C^2$ in time on $[0, 1]$ uniformly across $z \in [0, 1]$. -/
theorem IsVIESolution.contDiffOn_time {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    ∀ z ∈ Icc 0 1, ContDiffOn ℝ 2 (c z) (Icc 0 1) := by
  obtain ⟨_, _, _, _, _, hctt_cont, _, _, hc_dt, hct_dt, _, _⟩ :=
    temporal_regularity_data hc hw hI hε_ν hε_g
  exact fun z hz ↦ contDiffOn_two_of_hasDerivWithinAt zero_lt_one (hc_dt z hz) (hct_dt z hz)
    (hctt_cont.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨hz, hτ⟩)

/-- For every `IsVIESolution`, `t ↦ wavelengthRate μ I ε_ν ε_g z (∫ ζ in 0..z, c ζ t)` is $C^2$
on $[0, 1]$ for all $z \in [0, 1]$. -/
theorem IsVIESolution.contDiffOn_rate_time {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    ∀ z ∈ Icc 0 1,
      ContDiffOn ℝ 2 (fun τ ↦ wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ))
        (Icc 0 1) := by
  obtain ⟨_, _, _, _, _, _, _, hGtt_cont, _, _, hG_dt, hGt_dt⟩ :=
    temporal_regularity_data hc hw hI hε_ν hε_g
  exact fun z hz ↦ contDiffOn_two_of_hasDerivWithinAt zero_lt_one (hG_dt z hz) (hGt_dt z hz)
    (hGtt_cont.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨hz, hτ⟩)

/-- Every `IsVIESolution` is $C^1$ in space on $[0, 1]$ when `w` is $C^1$ on $[0, 1]$. -/
theorem IsVIESolution.contDiffOn_one_space {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hw : ContDiffOn ℝ 1 w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    ∀ t ∈ Icc 0 1, ContDiffOn ℝ 1 (fun z ↦ c z t) (Icc 0 1) := by
  obtain ⟨c_z, hcz_cont, hc_dz⟩ := spatial_regularity_data_one hc hw hI hε_ν hε_g
  intro t ht
  exact (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mpr
    ⟨fun z hz ↦ (hc_dz t ht z hz).differentiableWithinAt,
      (hcz_cont.comp (continuousOn_id.prodMk continuousOn_const) fun z hz ↦ ⟨hz, ht⟩).congr
        fun z hz ↦ (hc_dz t ht z hz).derivWithin (uniqueDiffOn_Icc zero_lt_one z hz)⟩

/-- Every `IsVIESolution` is $C^2$ in space on $[0, 1]$ when `w` is $C^2$ on $[0, 1]$. -/
theorem IsVIESolution.contDiffOn_space {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hw : ContDiffOn ℝ 2 w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    ∀ t ∈ Icc 0 1, ContDiffOn ℝ 2 (fun z ↦ c z t) (Icc 0 1) := by
  obtain ⟨_, c_zz, _, hczz_cont, hc_dz, hcz_dz⟩ :=
    spatial_regularity_data_two hc hw hI hε_ν hε_g
  exact fun t ht ↦ contDiffOn_two_of_hasDerivWithinAt zero_lt_one (hc_dz t ht) (hcz_dz t ht)
    (hczz_cont.comp (continuousOn_id.prodMk continuousOn_const) fun z hz ↦ ⟨hz, ht⟩)

/-- **Uniform spatial trapezoidal $O(\mathrm{meshStep}\, N_z^2)$ consistency**: uniformly over all
`N_z > 0`, `j ≤ N_z`, and `t ∈ [0, 1]`, the repaired spatial trapezoidal sum approximates
$\int_0^{z_j} c(\zeta, t)\,d\zeta$ to order $\Delta z^2$. -/
theorem IsVIESolution.exists_abs_spatial_integral_sub_spatialTrapSum_le
    {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hw : ContDiffOn ℝ 2 w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    ∃ C_z ≥ 0, ∀ N_z > 0, ∀ j ≤ N_z, ∀ t ∈ Icc 0 1,
      |(∫ ζ in (0 : ℝ)..(meshNode N_z j), c ζ t) -
        spatialTrapSum N_z (fun r ↦ c (meshNode N_z r) t) j| ≤ C_z * meshStep N_z ^ 2 := by
  obtain ⟨_, c_zz, _, hczz_cont, hc_dz, hcz_dz⟩ :=
    spatial_regularity_data_two hc hw hI hε_ν hε_g
  obtain ⟨M_zz, hMzz_nn, hMzz⟩ := exists_abs_le_on_square hczz_cont
  refine ⟨M_zz / 12, by positivity, fun N_z _ j hj t ht ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp only [meshNode_zero, intervalIntegral.integral_same, spatialTrapSum_zero, sub_self,
      abs_zero]
    exact mul_nonneg (by positivity) (sq_nonneg _)
  · have hc_cont_t : ContinuousOn (fun ζ ↦ c ζ t) (Icc 0 1) :=
      hc.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun ζ hζ ↦ ⟨hζ, ht⟩
    have hczz_cont_t : ContinuousOn (fun ζ ↦ c_zz ζ t) (Icc 0 1) :=
      hczz_cont.comp (continuousOn_id.prodMk continuousOn_const) fun ζ hζ ↦ ⟨hζ, ht⟩
    obtain ⟨g, _, _, hgc, _, _, hg''_cont, hg_d, hg'_d, hg''_range⟩ :=
      exists_hasDerivAt_extension_of_hasDerivWithinAt_two zero_lt_one hc_cont_t
        (hc_dz t ht) (hcz_dz t ht) hczz_cont_t
    have hz_mem : meshNode N_z j ∈ Icc 0 1 := meshNode_mem_Icc hj
    have hint_eq : (∫ ζ in (0 : ℝ)..(meshNode N_z j), c ζ t) =
        ∫ ζ in (0 : ℝ)..(meshNode N_z j), g ζ :=
      intervalIntegral.integral_congr fun ζ hζ ↦ by
        rw [uIcc_of_le hz_mem.1] at hζ; exact (hgc ⟨hζ.1, hζ.2.trans hz_mem.2⟩).symm
    rw [hint_eq, spatialTrapSum_eq_compositeTrapezoidal (f := g) fun r hr ↦
      (hgc (meshNode_mem_Icc (hr.trans hj))).symm]
    have hbound := intervalIntegral.abs_integral_sub_compositeTrapezoidal_le (n := j)
      hz_mem.1 hj_pos (fun ζ _ ↦ hg_d ζ) (fun ζ _ ↦ hg'_d ζ)
      (hg''_cont.intervalIntegrable 0 (meshNode N_z j))
      fun ζ _ ↦ by obtain ⟨y, hy, hy_eq⟩ := hg''_range ζ; rw [hy_eq]; exact hMzz y hy t ht
    refine hbound.trans ?_
    have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj_pos.ne'
    rw [show M_zz * (meshNode N_z j - 0) ^ 3 / (12 * (j : ℝ) ^ 2) =
        (M_zz * meshNode N_z j / 12) * meshStep N_z ^ 2 by
      rw [sub_zero, meshNode_def]; field_simp [hj_ne]]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right hMzz_nn hz_mem.2) (by norm_num))
      (sq_nonneg _)

/-- **Uniform spatial left-endpoint $O(\mathrm{meshStep}\, N_z)$ consistency**: uniformly over all
`N_z > 0`, `j ≤ N_z`, and `t ∈ [0, 1]`, `spatialLeftSum` approximates
$\int_0^{z_j} c(\zeta, t)\,d\zeta$ to order $\Delta z$. -/
theorem IsVIESolution.exists_abs_spatial_integral_sub_spatialLeftSum_le
    {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hw : ContDiffOn ℝ 1 w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    ∃ C_z1 ≥ 0, ∀ N_z > 0, ∀ j ≤ N_z, ∀ t ∈ Icc 0 1,
      |(∫ ζ in (0 : ℝ)..(meshNode N_z j), c ζ t) -
        spatialLeftSum N_z (fun r ↦ c (meshNode N_z r) t) j| ≤ C_z1 * meshStep N_z := by
  obtain ⟨c_z, hcz_cont, hc_dz⟩ := spatial_regularity_data_one hc hw hI hε_ν hε_g
  obtain ⟨M_z, hMz_nn, hMz⟩ := exists_abs_le_on_square hcz_cont
  refine ⟨M_z / 2, by positivity, fun N_z _ j hj t ht ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp only [meshNode_zero, intervalIntegral.integral_same, spatialLeftSum_zero, sub_self,
      abs_zero]
    exact mul_nonneg (div_nonneg hMz_nn zero_le_two) (meshStep_nonneg N_z)
  · have hz_mem : meshNode N_z j ∈ Icc 0 1 := meshNode_mem_Icc hj
    rw [spatialLeftSum_eq_compositeLeftEndpointSum (f := fun ζ ↦ c ζ t) fun _ _ ↦ rfl,
      ← Quadrature.compositeLeftEndpointResidual_eq_intervalIntegral_sub hz_mem.1]
    have hbound := Quadrature.abs_compositeLeftEndpointResidual_le_of_hasDerivAt
      (f := fun ζ ↦ c ζ t) hz_mem.1 hj_pos
      (hc.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun ζ hζ ↦ ⟨⟨hζ.1, hζ.2.trans hz_mem.2⟩, ht⟩)
      (fun ζ hζ ↦ (hc_dz t ht ζ ⟨hζ.1.le, hζ.2.le.trans hz_mem.2⟩).hasDerivAt
        (Icc_mem_nhds hζ.1 (hζ.2.trans_le hz_mem.2)))
      fun ζ hζ ↦ hMz ζ ⟨hζ.1.le, hζ.2.le.trans hz_mem.2⟩ t ht
    refine hbound.trans ?_
    have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj_pos.ne'
    rw [show M_z * (meshNode N_z j - 0) ^ 2 / (2 * (j : ℝ)) =
        (M_z * meshNode N_z j / 2) * meshStep N_z by
      rw [sub_zero, meshNode_def]; field_simp [hj_ne]]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right hMz_nn hz_mem.2) zero_le_two)
      (meshStep_nonneg N_z)

/-- **Single-panel temporal trapezoidal $O(\mathrm{meshStep}\, N_t^3)$ consistency**: uniformly over
all `N_t > 0`, `n < N_t`, and `z ∈ [0, 1]`, the single-panel temporal trapezoidal rule approximates
$\int_{t_n}^{t_{n+1}} \mathrm{wavelengthRate}(\dots)\,d\tau$ to order $\Delta t^3$. -/
theorem IsVIESolution.exists_abs_temporal_integral_sub_trapezoidal_le
    {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    ∃ C_t ≥ 0, ∀ N_t > 0, ∀ n < N_t, ∀ z ∈ Icc 0 1,
      |(∫ τ in (meshNode N_t n)..(meshNode N_t (n + 1)),
          wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ)) -
        (meshStep N_t / 2) *
          (wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ (meshNode N_t n)) +
           wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ (meshNode N_t (n + 1))))| ≤
        C_t * meshStep N_t ^ 3 := by
  obtain ⟨_, _, _, G_tt, _, _, _, hGtt_cont, _, _, hG_dt, hGt_dt⟩ :=
    temporal_regularity_data hc hw hI hε_ν hε_g
  obtain ⟨M_tt, _, hMtt⟩ := exists_abs_le_on_square hGtt_cont
  refine ⟨M_tt / 12, by positivity, fun N_t _ n hn z hz ↦ ?_⟩
  let Gz : ℝ → ℝ := fun τ ↦ wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ)
  obtain ⟨g, _, _, hgg, _, _, hg''_cont, hg_d, hg'_d, hg''_range⟩ :=
    exists_hasDerivAt_extension_of_hasDerivWithinAt_two zero_lt_one
      (fun τ hτ ↦ (hG_dt z hz τ hτ).continuousWithinAt) (hG_dt z hz) (hGt_dt z hz)
      (hGtt_cont.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨hz, hτ⟩)
  have hn_mem : meshNode N_t n ∈ Icc 0 1 := meshNode_mem_Icc hn.le
  have hn1_mem : meshNode N_t (n + 1) ∈ Icc 0 1 := meshNode_mem_Icc (Nat.succ_le_of_lt hn)
  have hle : meshNode N_t n ≤ meshNode N_t (n + 1) := meshNode_mono N_t (Nat.le_succ n)
  have hint_eq : (∫ τ in (meshNode N_t n)..(meshNode N_t (n + 1)), Gz τ) =
      ∫ τ in (meshNode N_t n)..(meshNode N_t (n + 1)), g τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hle] at hτ
      exact (hgg (Icc_subset_Icc hn_mem.1 hn1_mem.2 hτ)).symm
  have htrap_eq : (meshStep N_t / 2) * (Gz (meshNode N_t n) + Gz (meshNode N_t (n + 1))) =
      intervalIntegral.trapezoidalRule g (meshNode N_t n) (meshNode N_t (n + 1)) := by
    rw [intervalIntegral.trapezoidalRule_def, hgg hn_mem, hgg hn1_mem, meshNode_succ,
      add_sub_cancel_left]
  change |(∫ τ in (meshNode N_t n)..(meshNode N_t (n + 1)), Gz τ) -
      (meshStep N_t / 2) * (Gz (meshNode N_t n) + Gz (meshNode N_t (n + 1)))| ≤
    (M_tt / 12) * meshStep N_t ^ 3
  rw [hint_eq, htrap_eq]
  refine (intervalIntegral.abs_integral_sub_trapezoidalRule_le hle (fun τ _ ↦ hg_d τ)
    (fun τ _ ↦ hg'_d τ) (hg''_cont.intervalIntegrable (meshNode N_t n) (meshNode N_t (n + 1)))
    fun τ _ ↦ by
      obtain ⟨y, hy, hy_eq⟩ := hg''_range τ; rw [hy_eq]; exact hMtt z hz y hy).trans_eq ?_
  rw [meshNode_succ, add_sub_cancel_left]; ring

/-- **Single-panel temporal left-endpoint $O(\mathrm{meshStep}\, N_t^2)$ consistency**: uniformly
over all `N_t > 0`, `n < N_t`, and `z ∈ [0, 1]`, the single-panel left-endpoint rule approximates
$\int_{t_n}^{t_{n+1}} \mathrm{wavelengthRate}(\dots)\,d\tau$ to order $\Delta t^2$. -/
theorem IsVIESolution.exists_abs_temporal_integral_sub_leftEndpoint_le
    {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1)) :
    ∃ C_t1 ≥ 0, ∀ N_t > 0, ∀ n < N_t, ∀ z ∈ Icc 0 1,
      |(∫ τ in (meshNode N_t n)..(meshNode N_t (n + 1)),
          wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ)) -
        meshStep N_t *
          wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ (meshNode N_t n))| ≤
        C_t1 * meshStep N_t ^ 2 := by
  obtain ⟨_, _, G_t, _, _, _, hGt_cont, _, _, _, hG_dt, _⟩ :=
    temporal_regularity_data hc hw hI hε_ν hε_g
  obtain ⟨M_t, _, hMt⟩ := exists_abs_le_on_square hGt_cont
  refine ⟨M_t / 2, by positivity, fun N_t _ n hn z hz ↦ ?_⟩
  let Gz : ℝ → ℝ := fun τ ↦ wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ)
  have hGz_cont : ContinuousOn Gz (Icc 0 1) := fun τ hτ ↦ (hG_dt z hz τ hτ).continuousWithinAt
  have hn_mem : meshNode N_t n ∈ Icc 0 1 := meshNode_mem_Icc hn.le
  have hn1_mem : meshNode N_t (n + 1) ∈ Icc 0 1 := meshNode_mem_Icc (Nat.succ_le_of_lt hn)
  have hle : meshNode N_t n ≤ meshNode N_t (n + 1) := meshNode_mono N_t (Nat.le_succ n)
  have hsub : Icc (meshNode N_t n) (meshNode N_t (n + 1)) ⊆ Icc 0 1 :=
    Icc_subset_Icc hn_mem.1 hn1_mem.2
  change |(∫ τ in (meshNode N_t n)..(meshNode N_t (n + 1)), Gz τ) -
      meshStep N_t * Gz (meshNode N_t n)| ≤ (M_t / 2) * meshStep N_t ^ 2
  rw [show meshStep N_t = meshNode N_t (n + 1) - meshNode N_t n by
    rw [meshNode_succ, add_sub_cancel_left]]
  refine (Quadrature.abs_single_panel_leftEndpoint_le_of_hasDerivAt hle (hGz_cont.mono hsub)
    (fun τ hτ ↦ (hG_dt z hz τ (hsub (Ioo_subset_Icc_self hτ))).hasDerivAt
      (Icc_mem_nhds (hn_mem.1.trans_lt hτ.1) (hτ.2.trans_le hn1_mem.2)))
    fun τ hτ ↦ hMt z hz τ (hsub (Ioo_subset_Icc_self hτ))).trans_eq ?_
  ring

end

end Papers.arxiv_2411_06997
