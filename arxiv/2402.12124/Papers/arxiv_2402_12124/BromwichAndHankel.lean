module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex V. Plyukhin, "Brownian oscillator with
   time-dependent strength: a delta function protocol", arXiv:2402.12124 (v1),
   https://arxiv.org/abs/2402.12124v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12124.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Bromwich Inversion, Strip of Convergence, and Hankel $K_0$ Representation (`arXiv:2402.12124v1`)

Formalization of the Appendix (Eqs. A3–A13, Fig. 4) of Alex V. Plyukhin,
*Brownian oscillator with time-dependent strength: A delta function protocol*
(`arXiv:2402.12124v1`):

## Main declarations

- `deltaParam_pos`, `one_lt_deltaParam`, `sq_deltaParam`, `bromwichUpperRoot_sub_lowerRoot`,
  `bromwichLowerRoot_add_half_deltaParam`, `bromwichUpperRoot_sub_half_deltaParam`,
  `bromwichLowerRoot_add_upperRoot`, `bromwichLowerRoot_mul_upperRoot`, `bromwichLowerRoot_neg`,
  `bromwichUpperRoot_pos`, `one_add_sq_mul_sub_sq_eq`, `one_add_sq_mul_sub_sq_pos_iff`,
  `workMGF_neg_eq_inv_sqrt`: convergence strip $(t_1, t_2)$ and factorization
  $1 + \alpha^2(t - t^2) = \alpha^2(t - t_1)(t_2 - t)$ (Eqs. A3–A6).
- `integrableOn_hankelCut_Ioi`, `integral_hankelCut_eq_exp_mul_besselK`,
  `dimensionlessWorkPDF_eq_hankel_pos`, `dimensionlessWorkPDF_eq_hankel_neg`,
  `dimensionlessWorkPDF_eq_hankel_of_ne_zero`: Hankel branch-cut integral representation of $K_0$
  via the substitution $\rho = \frac{\Delta}{2}(\cosh u - 1)$ (Eqs. A10–A13).
- `branchPoly_mem_slitPlane`, `differentiableAt_bromwichIntegrand`,
  `tendsto_branchPoly_cpow_upper_cut`, `tendsto_branchPoly_cpow_lower_cut`,
  `tendsto_branchPoly_cpow_tilted_upper`, `tendsto_branchPoly_cpow_tilted_lower`,
  `bromwich_branchCut_jump_eq_dimensionlessWorkPDF`, `norm_bromwich_keyhole_arc_le`,
  `tendsto_bromwich_keyhole_arc_zero`, `norm_bromwich_left_semicircle_le`,
  `tendsto_bromwich_left_semicircle_zero`, `bromwich_keyhole_contour_integral_eq_zero`:
  left-half-plane Bromwich contour analysis in $\mathbb{C} \setminus (-\infty, t_1]$ for $w > 0$
  (Eqs. A7–A9, Fig. 4).
- `bromwichIntegrand_one_sub`, `tendsto_branchPoly_cpow_right_upper_cut`,
  `tendsto_branchPoly_cpow_right_lower_cut`,
  `bromwich_rightBranchCut_jump_eq_dimensionlessWorkPDF`, `norm_bromwich_right_keyhole_arc_le`,
  `tendsto_bromwich_right_keyhole_arc_zero`, `norm_bromwich_right_semicircle_le`,
  `tendsto_bromwich_right_semicircle_zero`, `bromwich_right_keyhole_contour_integral_eq_zero`:
  symmetric right-half-plane contour analysis in $\mathbb{C} \setminus [t_2, \infty)$ for $w < 0$
  via $s \mapsto 1 - s$ (Eq. A12).

## Source correspondence

- Appendix (`main.tex` lines 967–1073, `figure4.eps`): Eqs. (`w3`)–(`w6`) [Eqs. A3–A6],
  (`w7`)–(`w9`) [Eqs. A7–A9], (`Delta`) [Eq. A10], (`w_positive`) [Eq. A11],
  (`w_negative`) [Eq. A12], and combined Eq. (A13).

## Formalization Notes

- Eqs. (A7)–(A9) (`main.tex:1012, 1029, 1035`) print $s^{s w}$ instead of $e^{s w}$ in the
  Bromwich integrand numerator; the corrected integrand $e^{s w}$ is formalized here, while
  `Papers.arxiv_2402_12124.Counterexamples.printedBromwichIntegrand_unbounded` refutes the
  literal printed expression.
-/

namespace Papers.arxiv_2402_12124

open Filter MeasureTheory Set
open scoped Topology

public section

/-! ### 1. Strip of Convergence & Branch Points (Eqs. A3–A6) -/

/-- Positivity $\Delta = \sqrt{4/\alpha^2 + 1} > 0$ for all $\alpha \in \mathbb{R}$. -/
theorem deltaParam_pos (α : ℝ) : 0 < deltaParam α := Real.sqrt_pos.mpr (by positivity)

/-- For $\alpha \ne 0$, $\Delta = \sqrt{4/\alpha^2 + 1} > 1$. -/
theorem one_lt_deltaParam {α : ℝ} (hα : α ≠ 0) : 1 < deltaParam α := by
  rw [deltaParam_def, Real.lt_sqrt (by positivity)]; have : 0 < 4 / α ^ 2 := by positivity
  linarith

/-- Square identity $\Delta^2 = 4/\alpha^2 + 1$. -/
theorem sq_deltaParam (α : ℝ) : deltaParam α ^ 2 = 4 / α ^ 2 + 1 := Real.sq_sqrt (by positivity)

/-- Root spacing $t_2 - t_1 = \Delta$ (Eq. A10). -/
theorem bromwichUpperRoot_sub_lowerRoot (α : ℝ) :
    bromwichUpperRoot α - bromwichLowerRoot α = deltaParam α := by
  rw [bromwichUpperRoot_def, bromwichLowerRoot_def]; ring

/-- Midpoint relation $t_1 + \Delta / 2 = 1 / 2$. -/
theorem bromwichLowerRoot_add_half_deltaParam (α : ℝ) :
    bromwichLowerRoot α + deltaParam α / 2 = 1 / 2 := by
  rw [bromwichLowerRoot_def]; ring

/-- Midpoint relation $t_2 - \Delta / 2 = 1 / 2$. -/
theorem bromwichUpperRoot_sub_half_deltaParam (α : ℝ) :
    bromwichUpperRoot α - deltaParam α / 2 = 1 / 2 := by
  rw [bromwichUpperRoot_def]; ring

/-- Sum of roots $t_1 + t_2 = 1$. -/
theorem bromwichLowerRoot_add_upperRoot (α : ℝ) :
    bromwichLowerRoot α + bromwichUpperRoot α = 1 := by
  rw [bromwichUpperRoot_def, bromwichLowerRoot_def]; ring

/-- Product of roots $t_1 t_2 = -1/\alpha^2$ for $\alpha \ne 0$. -/
theorem bromwichLowerRoot_mul_upperRoot {α : ℝ} (hα : α ≠ 0) :
    bromwichLowerRoot α * bromwichUpperRoot α = -(1 / α ^ 2) := by
  have hsq := sq_deltaParam α
  rw [bromwichUpperRoot_def, bromwichLowerRoot_def]
  calc ((1 - deltaParam α) / 2) * ((1 + deltaParam α) / 2)
    _ = (1 - deltaParam α ^ 2) / 4 := by ring
    _ = (1 - (4 / α ^ 2 + 1)) / 4 := by rw [hsq]
    _ = -(1 / α ^ 2) := by field_simp [hα]; ring

/-- Lower convergence boundary $t_1 < 0$ for $\alpha \ne 0$ (Eq. A5). -/
theorem bromwichLowerRoot_neg {α : ℝ} (hα : α ≠ 0) : bromwichLowerRoot α < 0 := by
  have h1 := one_lt_deltaParam hα
  rw [bromwichLowerRoot_def]; linarith

/-- Upper convergence boundary $t_2 > 0$ (Eq. A5). -/
theorem bromwichUpperRoot_pos (α : ℝ) : 0 < bromwichUpperRoot α := by
  have h0 := deltaParam_pos α
  rw [bromwichUpperRoot_def]; linarith

/-- Quadratic factorization $1 + \alpha^2(t - t^2) = \alpha^2(t - t_1)(t_2 - t)$ for $\alpha \ne 0$
(Eq. A6). -/
theorem one_add_sq_mul_sub_sq_eq {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    1 + α ^ 2 * (t - t ^ 2) = α ^ 2 * (t - bromwichLowerRoot α) * (bromwichUpperRoot α - t) := by
  have hsum := bromwichLowerRoot_add_upperRoot α
  have hprod := bromwichLowerRoot_mul_upperRoot hα
  have hmul : α ^ 2 * (bromwichLowerRoot α * bromwichUpperRoot α) = -1 := by
    rw [hprod]; field_simp [hα]
  linear_combination -α ^ 2 * t * hsum + hmul

/-- Strip of convergence $1 + \alpha^2(t - t^2) > 0 \iff t_1 < t < t_2$ for $\alpha \ne 0$
(Eqs. A3–A4). -/
theorem one_add_sq_mul_sub_sq_pos_iff {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    0 < 1 + α ^ 2 * (t - t ^ 2) ↔ bromwichLowerRoot α < t ∧ t < bromwichUpperRoot α := by
  rw [one_add_sq_mul_sub_sq_eq hα t]; have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hlt : bromwichLowerRoot α < bromwichUpperRoot α := by
    linarith [bromwichUpperRoot_sub_lowerRoot α, deltaParam_pos α]
  constructor
  · intro h
    have hprod : 0 < (t - bromwichLowerRoot α) * (bromwichUpperRoot α - t) := by nlinarith
    rcases mul_pos_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨h1, h2⟩; exact mul_pos (mul_pos hα2 (by linarith)) (by linarith)

/-- Relation $M_w(-t) = (1 + \alpha^2(t - t^2))^{-1/2}$ (Eqs. 21, A3). -/
theorem workMGF_neg_eq_inv_sqrt (α t : ℝ) :
    workMGF α (-t) = 1 / Real.sqrt (1 + α ^ 2 * (t - t ^ 2)) := by
  rw [workMGF_def]; congr 2; ring

/-! ### 2. Hankel Branch-Cut Integral Representation of $K_0$ (Eqs. A10–A13) -/

private noncomputable def hankelSub (Δ u : ℝ) : ℝ := (Δ / 2) * (Real.cosh u - 1)

private lemma sinh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := by
  rw [Real.sinh_eq]; have : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith

private lemma one_lt_cosh_of_pos {u : ℝ} (hu : 0 < u) : 1 < Real.cosh u := by
  have hsq := Real.cosh_sq_sub_sinh_sq u; have hs := sinh_pos_of_pos hu
  have hc := Real.cosh_pos u; nlinarith

private lemma hankelSub_image_Ioi {Δ : ℝ} (hΔ : 0 < Δ) :
    hankelSub Δ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext ρ; simp only [mem_image, mem_Ioi, hankelSub]; constructor
  · rintro ⟨u, hu, rfl⟩; exact mul_pos (half_pos hΔ) (sub_pos.mpr (one_lt_cosh_of_pos hu))
  · intro hρ; set y : ℝ := 1 + 2 * ρ / Δ
    have hy1 : 1 < y := by dsimp [y]; linarith [div_pos (mul_pos zero_lt_two hρ) hΔ]
    have hsq : 0 < y ^ 2 - 1 := by nlinarith
    set z : ℝ := y + Real.sqrt (y ^ 2 - 1)
    have hz1 : 1 < z := by dsimp [z]; linarith [Real.sqrt_pos.mpr hsq]
    refine ⟨Real.log z, Real.log_pos hz1, ?_⟩; have hz_pos : 0 < z := zero_lt_one.trans hz1
    have hinv : z⁻¹ = y - Real.sqrt (y ^ 2 - 1) := by
      refine inv_eq_of_mul_eq_one_right ?_; dsimp [z]
      calc (y + Real.sqrt (y ^ 2 - 1)) * (y - Real.sqrt (y ^ 2 - 1))
        _ = y ^ 2 - Real.sqrt (y ^ 2 - 1) ^ 2 := by ring
        _ = y ^ 2 - (y ^ 2 - 1) := by rw [Real.sq_sqrt hsq.le]
        _ = 1 := by ring
    have hcosh : Real.cosh (Real.log z) = y := by
      rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hz_pos, hinv]; dsimp [z]; ring
    rw [hcosh]; dsimp [y]; field_simp [hΔ.ne']; ring

private lemma hankelSub_injOn {Δ : ℝ} (hΔ : 0 < Δ) : InjOn (hankelSub Δ) (Ioi (0 : ℝ)) := by
  intro u₁ hu₁ u₂ hu₂ h; unfold hankelSub at h
  have hcosh : Real.cosh u₁ = Real.cosh u₂ := by linarith [mul_left_cancel₀ (half_pos hΔ).ne' h]
  have hs₁ := sinh_pos_of_pos hu₁; have hs₂ := sinh_pos_of_pos hu₂
  have hprod : (Real.sinh u₁ - Real.sinh u₂) * (Real.sinh u₁ + Real.sinh u₂) = 0 := by
    have h1 := Real.cosh_sq_sub_sinh_sq u₁; have h2 := Real.cosh_sq_sub_sinh_sq u₂
    rw [hcosh] at h1; linear_combination h2 - h1
  have hsinh : Real.sinh u₁ = Real.sinh u₂ := by
    rcases mul_eq_zero.mp hprod with hsub | hadd <;> linarith
  have := Real.sinh_add_cosh u₁; have := Real.sinh_add_cosh u₂
  exact Real.exp_injective (by linarith)

private lemma hasDerivAt_hankelSub (Δ u : ℝ) :
    HasDerivAt (hankelSub Δ) ((Δ / 2) * Real.sinh u) u := by
  unfold hankelSub
  exact (((Real.hasDerivAt_cosh u).sub_const 1).const_mul (Δ / 2)).congr_deriv (by ring)

private lemma sqrt_hankelSub_mul_add {Δ u : ℝ} (hΔ : 0 < Δ) (hu : 0 < u) :
    Real.sqrt (hankelSub Δ u * (Δ + hankelSub Δ u)) = (Δ / 2) * Real.sinh u := by
  have hsq : hankelSub Δ u * (Δ + hankelSub Δ u) = ((Δ / 2) * Real.sinh u) ^ 2 := by
    unfold hankelSub; linear_combination (Δ / 2) ^ 2 * Real.cosh_sq_sub_sinh_sq u
  rw [hsq, Real.sqrt_sq (mul_nonneg (half_pos hΔ).le (sinh_pos_of_pos hu).le)]

private lemma hankelSub_integrand_eq {Δ w u : ℝ} (hΔ : 0 < Δ) (hu : 0 < u) :
    |(Δ / 2) * Real.sinh u| •
        (Real.exp (-hankelSub Δ u * w) / Real.sqrt (hankelSub Δ u * (Δ + hankelSub Δ u))) =
      Real.exp (Δ / 2 * w) * (Real.exp (-(Δ / 2 * w) * Real.cosh u) * Real.cosh (0 * u)) := by
  have hd_pos : 0 < (Δ / 2) * Real.sinh u := mul_pos (half_pos hΔ) (sinh_pos_of_pos hu)
  rw [smul_eq_mul, abs_of_pos hd_pos, sqrt_hankelSub_mul_add hΔ hu, mul_div_assoc',
    mul_div_cancel_left₀ _ hd_pos.ne']
  unfold hankelSub; rw [zero_mul, Real.cosh_zero, mul_one, ← Real.exp_add]; congr 1; ring

private lemma integrableOn_and_integral_hankelCut_Ioi {Δ w : ℝ} (hΔ : 0 < Δ) (hw : 0 < w) :
    IntegrableOn (fun ρ : ℝ ↦ Real.exp (-ρ * w) / Real.sqrt (ρ * (Δ + ρ))) (Ioi 0) ∧
      ∫ ρ in Ioi (0 : ℝ), Real.exp (-ρ * w) / Real.sqrt (ρ * (Δ + ρ)) =
        Real.exp (Δ / 2 * w) * Real.besselK 0 (Δ / 2 * w) := by
  refine ⟨?_, ?_⟩
  · rw [← hankelSub_image_Ioi hΔ, integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi (fun u _ ↦ (hasDerivAt_hankelSub Δ u).hasDerivWithinAt)
      (hankelSub_injOn hΔ)]
    have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp (Δ / 2 * w) *
        (Real.exp (-(Δ / 2 * w) * Real.cosh u) * Real.cosh (0 * u))) (Ioi 0) :=
      (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 (mul_pos (half_pos hΔ) hw)).const_mul _
    exact hdom.congr_fun (fun u (hu : 0 < u) ↦ (hankelSub_integrand_eq hΔ hu).symm)
      measurableSet_Ioi
  · rw [← hankelSub_image_Ioi hΔ, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ (hasDerivAt_hankelSub Δ u).hasDerivWithinAt) (hankelSub_injOn hΔ)]
    rw [setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ hankelSub_integrand_eq hΔ hu,
      integral_const_mul, ← Real.besselK_def]

/-- Integrability of the Hankel branch-cut integrand $\rho \mapsto e^{-\rho w} /
\sqrt{\rho(\Delta + \rho)}$ on $(0, \infty)$ for $\Delta > 0$ and $w > 0$. -/
theorem integrableOn_hankelCut_Ioi {Δ w : ℝ} (hΔ : 0 < Δ) (hw : 0 < w) :
    IntegrableOn (fun ρ : ℝ ↦ Real.exp (-ρ * w) / Real.sqrt (ρ * (Δ + ρ))) (Ioi 0) :=
  (integrableOn_and_integral_hankelCut_Ioi hΔ hw).1

/-- **Hankel branch-cut integral representation of $K_0$** (Eq. A11): for $\Delta > 0$ and $w > 0$,
$\int_0^\infty \frac{e^{-\rho w}}{\sqrt{\rho(\Delta + \rho)}}\,d\rho =
e^{\Delta w / 2} K_0(\Delta w / 2)$. -/
theorem integral_hankelCut_eq_exp_mul_besselK {Δ w : ℝ} (hΔ : 0 < Δ) (hw : 0 < w) :
    ∫ ρ in Ioi (0 : ℝ), Real.exp (-ρ * w) / Real.sqrt (ρ * (Δ + ρ)) =
      Real.exp (Δ / 2 * w) * Real.besselK 0 (Δ / 2 * w) :=
  (integrableOn_and_integral_hankelCut_Ioi hΔ hw).2

/-- Positive-$w$ branch-cut representation of $f(w)$ for $\alpha \ne 0$ (Eq. A11). -/
theorem dimensionlessWorkPDF_eq_hankel_pos {α w : ℝ} (hα : α ≠ 0) (hw : 0 < w) :
    (1 / (Real.pi * |α|)) * Real.exp (bromwichLowerRoot α * w) *
        ∫ ρ in Ioi (0 : ℝ), Real.exp (-ρ * w) / Real.sqrt (ρ * (deltaParam α + ρ)) =
      dimensionlessWorkPDF α w := by
  rw [integral_hankelCut_eq_exp_mul_besselK (deltaParam_pos α) hw, dimensionlessWorkPDF_def,
    abs_of_pos hw]
  have hsum : bromwichLowerRoot α * w + deltaParam α / 2 * w = w / 2 := by
    linear_combination w * bromwichLowerRoot_add_half_deltaParam α
  have hexp : Real.exp (bromwichLowerRoot α * w) * Real.exp (deltaParam α / 2 * w) =
      Real.exp (w / 2) := by rw [← Real.exp_add, hsum]
  have hpi : Real.pi * |α| ≠ 0 := mul_ne_zero Real.pi_pos.ne' (abs_ne_zero.mpr hα)
  calc 1 / (Real.pi * |α|) * Real.exp (bromwichLowerRoot α * w) *
        (Real.exp (deltaParam α / 2 * w) * Real.besselK 0 (deltaParam α / 2 * w))
    _ = (Real.pi * |α|) / (Real.pi * |α|) *
          (1 / (Real.pi * |α|) * Real.exp (w / 2) * Real.besselK 0 (deltaParam α / 2 * w)) := by
          rw [div_self hpi, one_mul, ← hexp]; ring
    _ = _ := by rw [div_self hpi, one_mul]

/-- Negative-$w$ branch-cut representation of $f(w)$ for $\alpha \ne 0$ (Eq. A12). -/
theorem dimensionlessWorkPDF_eq_hankel_neg {α w : ℝ} (hα : α ≠ 0) (hw : w < 0) :
    (1 / (Real.pi * |α|)) * Real.exp (bromwichUpperRoot α * w) *
        ∫ ρ in Ioi (0 : ℝ), Real.exp (ρ * w) / Real.sqrt (ρ * (deltaParam α + ρ)) =
      dimensionlessWorkPDF α w := by
  have hint : ∫ ρ in Ioi (0 : ℝ), Real.exp (ρ * w) / Real.sqrt (ρ * (deltaParam α + ρ)) =
      ∫ ρ in Ioi (0 : ℝ), Real.exp (-ρ * (-w)) / Real.sqrt (ρ * (deltaParam α + ρ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ by congr 2; ring
  rw [hint, integral_hankelCut_eq_exp_mul_besselK (deltaParam_pos α) (neg_pos.mpr hw),
    dimensionlessWorkPDF_def, abs_of_neg hw]
  have hsum : bromwichUpperRoot α * w + deltaParam α / 2 * (-w) = w / 2 := by
    linear_combination w * bromwichUpperRoot_sub_half_deltaParam α
  have hexp : Real.exp (bromwichUpperRoot α * w) * Real.exp (deltaParam α / 2 * (-w)) =
      Real.exp (w / 2) := by rw [← Real.exp_add, hsum]
  have hpi : Real.pi * |α| ≠ 0 := mul_ne_zero Real.pi_pos.ne' (abs_ne_zero.mpr hα)
  calc 1 / (Real.pi * |α|) * Real.exp (bromwichUpperRoot α * w) *
        (Real.exp (deltaParam α / 2 * (-w)) * Real.besselK 0 (deltaParam α / 2 * (-w)))
    _ = (Real.pi * |α|) / (Real.pi * |α|) *
          (1 / (Real.pi * |α|) * Real.exp (w / 2) * Real.besselK 0 (deltaParam α / 2 * (-w))) := by
          rw [div_self hpi, one_mul, ← hexp]; ring
    _ = _ := by rw [div_self hpi, one_mul]

/-- Combined branch-cut formula for $f(w)$ for all $\alpha \ne 0$ and $w \ne 0$ (Eq. A13 / Eq. 22).
-/
theorem dimensionlessWorkPDF_eq_hankel_of_ne_zero {α w : ℝ} (hα : α ≠ 0) (hw : w ≠ 0) :
    (if 0 < w then
      (1 / (Real.pi * |α|)) * Real.exp (bromwichLowerRoot α * w) *
        ∫ ρ in Ioi (0 : ℝ), Real.exp (-ρ * w) / Real.sqrt (ρ * (deltaParam α + ρ))
    else
      (1 / (Real.pi * |α|)) * Real.exp (bromwichUpperRoot α * w) *
        ∫ ρ in Ioi (0 : ℝ), Real.exp (ρ * w) / Real.sqrt (ρ * (deltaParam α + ρ))) =
      dimensionlessWorkPDF α w := by
  split_ifs with hpos
  · exact dimensionlessWorkPDF_eq_hankel_pos hα hpos
  · exact dimensionlessWorkPDF_eq_hankel_neg hα (lt_of_le_of_ne (le_of_not_gt hpos) hw)

/-! ### 3. Bromwich Contour Analysis in the Slit Plane (Eqs. A7–A9, Fig. 4) -/

private lemma branchPoly_re_im (α : ℝ) (s : ℂ) :
    ((s - bromwichLowerRoot α) * (bromwichUpperRoot α - s)).re =
      (s.re - bromwichLowerRoot α) * (bromwichUpperRoot α - s.re) + s.im ^ 2 ∧
    ((s - bromwichLowerRoot α) * (bromwichUpperRoot α - s)).im = s.im * (1 - 2 * s.re) := by
  refine ⟨?_, ?_⟩ <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
  · ring
  · linear_combination s.im * bromwichLowerRoot_add_upperRoot α

/-- Slit-plane membership: away from the branch cuts $(-\infty, t_1] \cup [t_2, \infty)$ on the
real axis, $(s - t_1)(t_2 - s)$ lies in `Complex.slitPlane`. -/
theorem branchPoly_mem_slitPlane {α : ℝ} {s : ℂ}
    (hs : ¬(s.im = 0 ∧ (s.re ≤ bromwichLowerRoot α ∨ bromwichUpperRoot α ≤ s.re))) :
    (s - bromwichLowerRoot α) * (bromwichUpperRoot α - s) ∈ Complex.slitPlane := by
  obtain ⟨hre, him⟩ := branchPoly_re_im α s
  rw [Complex.slitPlane_eq_union, mem_union, mem_ofPred_eq, mem_ofPred_eq]
  by_cases him0 : s.im = 0
  · left
    have hnot : ¬(s.re ≤ bromwichLowerRoot α ∨ bromwichUpperRoot α ≤ s.re) := fun h ↦ hs ⟨him0, h⟩
    push Not at hnot; rw [hre, him0]; nlinarith [hnot.1, hnot.2]
  · by_cases hhalf : s.re = 1 / 2
    · left; rw [hre, hhalf]
      have h1 : 1 / 2 - bromwichLowerRoot α = deltaParam α / 2 := by
        linear_combination -bromwichLowerRoot_add_half_deltaParam α
      have h2 : bromwichUpperRoot α - 1 / 2 = deltaParam α / 2 := by
        linear_combination bromwichUpperRoot_sub_half_deltaParam α
      rw [h1, h2]; have hΔ := deltaParam_pos α; nlinarith [sq_nonneg s.im]
    · right; rw [him]; exact mul_ne_zero him0 (sub_ne_zero.mpr (fun h ↦ hhalf (by linarith)))

/-- Holomorphicity of `bromwichIntegrand α w` away from the real-axis branch cuts
$(-\infty, t_1] \cup [t_2, \infty)$ for $\alpha \ne 0$. -/
theorem differentiableAt_bromwichIntegrand {α w : ℝ} (hα : α ≠ 0) {s : ℂ}
    (hs : ¬(s.im = 0 ∧ (s.re ≤ bromwichLowerRoot α ∨ bromwichUpperRoot α ≤ s.re))) :
    DifferentiableAt ℂ (bromwichIntegrand α w) s := by
  rw [funext (bromwichIntegrand_def α w)]
  have hslit := branchPoly_mem_slitPlane hs
  have hpoly : DifferentiableAt ℂ
      (fun z : ℂ ↦ (z - bromwichLowerRoot α) * (bromwichUpperRoot α - z)) s :=
    (differentiableAt_id.sub_const _).mul ((differentiableAt_const _).sub differentiableAt_id)
  have hcpow : DifferentiableAt ℂ
      (fun z : ℂ ↦ Complex.cpow ((z - bromwichLowerRoot α) * (bromwichUpperRoot α - z))
        (1 / 2 : ℂ)) s := hpoly.cpow (differentiableAt_const _) hslit
  have hden_ne : (((|α| : ℝ) : ℂ) *
      Complex.cpow ((s - bromwichLowerRoot α) * (bromwichUpperRoot α - s)) (1 / 2 : ℂ)) ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hα)) ?_
    rw [Complex.cpow_eq_pow, Complex.cpow_ne_zero_iff]
    exact Or.inl (Complex.slitPlane_ne_zero hslit)
  exact ((differentiableAt_id.mul_const _).cexp).div (hcpow.const_mul _) hden_ne

private lemma cpow_half_eq_sqrt_norm_mul {w : ℂ} (hw : w ≠ 0) :
    Complex.cpow w (1 / 2 : ℂ) =
      (Real.sqrt ‖w‖ : ℂ) * (Real.cos (w.arg / 2) + Real.sin (w.arg / 2) * Complex.I) := by
  rw [Complex.cpow_eq_pow, Complex.cpow_def_of_ne_zero hw, Complex.log, add_mul, Complex.exp_add]
  have hre : Complex.exp ((Real.log ‖w‖ : ℂ) * (1 / 2 : ℂ)) = (Real.sqrt ‖w‖ : ℂ) := by
    have h1 : (Real.log ‖w‖ : ℂ) * (1 / 2 : ℂ) = ((Real.log ‖w‖ / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]
    congr 1; ring_nf
  have him : Complex.exp ((w.arg : ℂ) * Complex.I * (1 / 2 : ℂ)) =
      (Real.cos (w.arg / 2) : ℂ) + (Real.sin (w.arg / 2) : ℂ) * Complex.I := by
    have h1 : (w.arg : ℂ) * Complex.I * (1 / 2 : ℂ) = ((w.arg / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hre, him]

private lemma norm_cpow_half (w : ℂ) : ‖Complex.cpow w (1 / 2 : ℂ)‖ = Real.sqrt ‖w‖ := by
  by_cases hw : w = 0; · subst hw; simp
  rw [cpow_half_eq_sqrt_norm_mul hw, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hexp : (Real.cos (w.arg / 2) : ℂ) + (Real.sin (w.arg / 2) : ℂ) * Complex.I =
      Complex.exp ((w.arg / 2 : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma tendsto_cpow_half_of_im_pos {z : ℝ → ℂ} {L : ℝ} (hL : 0 < L)
    (hz : Tendsto z (nhdsWithin 0 (Ioi 0)) (nhds ((-L : ℝ) : ℂ)))
    (him : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), 0 < (z ε).im) :
    Tendsto (fun ε ↦ Complex.cpow (z ε) (1 / 2 : ℂ)) (nhdsWithin 0 (Ioi 0))
      (nhds (Complex.I * Real.sqrt L)) := by
  have hnorm_lim : Tendsto (fun ε : ℝ ↦ ‖z ε‖) (nhdsWithin 0 (Ioi 0)) (nhds L) := by
    have h1 := hz.norm
    have hnorm0 : ‖((-L : ℝ) : ℂ)‖ = L := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (neg_neg_iff_pos.mpr hL), neg_neg]
    rwa [hnorm0] at h1
  have hre_lim : Tendsto (fun ε : ℝ ↦ (z ε).re) (nhdsWithin 0 (Ioi 0)) (nhds (-L)) :=
    Complex.continuous_re.continuousAt.tendsto.comp hz
  have hquot_lim : Tendsto (fun ε : ℝ ↦ (z ε).re / ‖z ε‖) (nhdsWithin 0 (Ioi 0)) (nhds (-1)) := by
    have hdiv := hre_lim.div hnorm_lim hL.ne'
    have hval : (-L) / L = -1 := by field_simp [hL.ne']
    rwa [hval] at hdiv
  have harg_lim : Tendsto (fun ε : ℝ ↦ (z ε).arg) (nhdsWithin 0 (Ioi 0)) (nhds Real.pi) := by
    have harccos := (Real.continuous_arccos.continuousAt (x := -1)).tendsto.comp hquot_lim
    rw [Real.arccos_neg_one] at harccos
    refine harccos.congr' ?_
    filter_upwards [him] with ε hε
    exact (Complex.arg_of_im_nonneg_of_ne_zero hε.le (fun h ↦ by simp [h] at hε)).symm
  have hsqrt_lim : Tendsto (fun ε : ℝ ↦ ((Real.sqrt ‖z ε‖ : ℝ) : ℂ)) (nhdsWithin 0 (Ioi 0))
      (nhds ((Real.sqrt L : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hnorm_lim.sqrt
  have hphase_lim : Tendsto (fun ε : ℝ ↦
        (Real.cos ((z ε).arg / 2) : ℂ) + (Real.sin ((z ε).arg / 2) : ℂ) * Complex.I)
      (nhdsWithin 0 (Ioi 0)) (nhds Complex.I) := by
    have hcos := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_cos.continuousAt.tendsto.comp (harg_lim.div_const 2))
    have hsin := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_sin.continuousAt.tendsto.comp (harg_lim.div_const 2))
    simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using hcos.add (hsin.mul_const Complex.I)
  have hprod := hsqrt_lim.mul hphase_lim; rw [mul_comm] at hprod
  refine hprod.congr' ?_
  filter_upwards [him] with ε hε
  exact (cpow_half_eq_sqrt_norm_mul (fun h ↦ by simp [h] at hε)).symm

private lemma tendsto_cpow_half_of_im_neg {z : ℝ → ℂ} {L : ℝ} (hL : 0 < L)
    (hz : Tendsto z (nhdsWithin 0 (Ioi 0)) (nhds ((-L : ℝ) : ℂ)))
    (him : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), (z ε).im < 0) :
    Tendsto (fun ε ↦ Complex.cpow (z ε) (1 / 2 : ℂ)) (nhdsWithin 0 (Ioi 0))
      (nhds (-Complex.I * Real.sqrt L)) := by
  have hz' : Tendsto (fun ε ↦ starRingEnd ℂ (z ε)) (nhdsWithin 0 (Ioi 0))
      (nhds ((-L : ℝ) : ℂ)) := by
    simpa [Function.comp_def, Complex.conj_ofReal] using
      Complex.continuous_conj.continuousAt.tendsto.comp hz
  have him' : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), 0 < (starRingEnd ℂ (z ε)).im := by
    filter_upwards [him] with ε hε; simp [hε]
  have hconj := Complex.continuous_conj.continuousAt.tendsto.comp
    (tendsto_cpow_half_of_im_pos hL hz' him')
  have htarget : starRingEnd ℂ (Complex.I * Real.sqrt L) = -Complex.I * Real.sqrt L := by
    simp [Complex.conj_ofReal]
  rw [htarget] at hconj; refine hconj.congr' ?_
  filter_upwards [him] with ε hε
  have hz_slit : z ε ∈ Complex.slitPlane := by
    rw [Complex.slitPlane_eq_union, mem_union, mem_ofPred_eq]; exact Or.inr hε.ne
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by rw [one_div, map_inv₀, map_ofNat]
  have hc := Complex.cpow_conj (z ε) (1 / 2 : ℂ) (Complex.slitPlane_arg_ne_pi hz_slit)
  rw [hhalf] at hc
  simp only [Function.comp_apply, Complex.cpow_eq_pow] at hc ⊢
  rw [hc]

/-- Upper branch-cut limit: for $\rho > 0$, as $\varepsilon \to 0^+$,
$\sqrt{(s - t_1)(t_2 - s)}$ at $s = t_1 - \rho + i\varepsilon$ converges to
$+i\sqrt{\rho(\Delta + \rho)}$ (Eq. A10–A11). -/
theorem tendsto_branchPoly_cpow_upper_cut {α ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun ε : ℝ ↦ Complex.cpow
        (((bromwichLowerRoot α - ρ : ℝ) + ε * Complex.I - bromwichLowerRoot α) *
          (bromwichUpperRoot α - ((bromwichLowerRoot α - ρ : ℝ) + ε * Complex.I)))
        (1 / 2 : ℂ))
      (nhdsWithin 0 (Ioi 0))
      (nhds (Complex.I * Real.sqrt (ρ * (deltaParam α + ρ)))) := by
  set t₁ := bromwichLowerRoot α; set t₂ := bromwichUpperRoot α; set Δ := deltaParam α
  have hΔ : 0 < Δ := deltaParam_pos α
  have ht₂₁_c : (t₂ : ℂ) - t₁ = Δ := by exact_mod_cast bromwichUpperRoot_sub_lowerRoot α
  let z : ℝ → ℂ := fun ε ↦
    ((t₁ - ρ : ℝ) + ε * Complex.I - t₁) * (t₂ - ((t₁ - ρ : ℝ) + ε * Complex.I))
  have hz0 : z 0 = ((-(ρ * (Δ + ρ)) : ℝ) : ℂ) := by
    dsimp [z]; push_cast; linear_combination -(ρ : ℂ) * ht₂₁_c
  have hz_tend : Tendsto z (nhdsWithin 0 (Ioi 0)) (nhds ((-(ρ * (Δ + ρ)) : ℝ) : ℂ)) := by
    simpa [hz0] using ((by dsimp [z]; fun_prop : Continuous z).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have him : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), 0 < (z ε).im := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have ht₂₁ := bromwichUpperRoot_sub_lowerRoot α
    simp only [z, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    nlinarith
  exact tendsto_cpow_half_of_im_pos (mul_pos hρ (by linarith)) hz_tend him

/-- Lower branch-cut limit: for $\rho > 0$, as $\varepsilon \to 0^+$,
$\sqrt{(s - t_1)(t_2 - s)}$ at $s = t_1 - \rho - i\varepsilon$ converges to
$-i\sqrt{\rho(\Delta + \rho)}$ (Eq. A10–A11). -/
theorem tendsto_branchPoly_cpow_lower_cut {α ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun ε : ℝ ↦ Complex.cpow
        (((bromwichLowerRoot α - ρ : ℝ) - ε * Complex.I - bromwichLowerRoot α) *
          (bromwichUpperRoot α - ((bromwichLowerRoot α - ρ : ℝ) - ε * Complex.I)))
        (1 / 2 : ℂ))
      (nhdsWithin 0 (Ioi 0))
      (nhds (-Complex.I * Real.sqrt (ρ * (deltaParam α + ρ)))) := by
  set t₁ := bromwichLowerRoot α; set t₂ := bromwichUpperRoot α; set Δ := deltaParam α
  have hΔ : 0 < Δ := deltaParam_pos α
  have ht₂₁_c : (t₂ : ℂ) - t₁ = Δ := by exact_mod_cast bromwichUpperRoot_sub_lowerRoot α
  let z : ℝ → ℂ := fun ε ↦
    ((t₁ - ρ : ℝ) - ε * Complex.I - t₁) * (t₂ - ((t₁ - ρ : ℝ) - ε * Complex.I))
  have hz0 : z 0 = ((-(ρ * (Δ + ρ)) : ℝ) : ℂ) := by
    dsimp [z]; push_cast; linear_combination -(ρ : ℂ) * ht₂₁_c
  have hz_tend : Tendsto z (nhdsWithin 0 (Ioi 0)) (nhds ((-(ρ * (Δ + ρ)) : ℝ) : ℂ)) := by
    simpa [hz0] using ((by dsimp [z]; fun_prop : Continuous z).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have him : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), (z ε).im < 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have ht₂₁ := bromwichUpperRoot_sub_lowerRoot α
    simp only [z, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    nlinarith
  exact tendsto_cpow_half_of_im_neg (mul_pos hρ (by linarith)) hz_tend him

/-- Tilted upper ray branch-cut limit: for $\rho > 0$, as $\delta \to 0^+$,
$\sqrt{(s - t_1)(t_2 - s)}$ at $s = t_1 + \rho e^{i(\pi - \delta)}$ converges to
$+i\sqrt{\rho(\Delta + \rho)}$ (Eq. A10). -/
theorem tendsto_branchPoly_cpow_tilted_upper {α ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun δ : ℝ ↦ Complex.cpow
        ((bromwichLowerRoot α + ρ * Complex.exp ((Real.pi - δ) * Complex.I) -
            bromwichLowerRoot α) *
          (bromwichUpperRoot α -
            (bromwichLowerRoot α + ρ * Complex.exp ((Real.pi - δ) * Complex.I))))
        (1 / 2 : ℂ))
      (nhdsWithin 0 (Ioi 0))
      (nhds (Complex.I * Real.sqrt (ρ * (deltaParam α + ρ)))) := by
  set t₁ := bromwichLowerRoot α; set t₂ := bromwichUpperRoot α; set Δ := deltaParam α
  have hΔ : 0 < Δ := deltaParam_pos α
  have ht₂₁_c : (t₂ : ℂ) - t₁ = Δ := by exact_mod_cast bromwichUpperRoot_sub_lowerRoot α
  let z : ℝ → ℂ := fun δ ↦
    (t₁ + ρ * Complex.exp ((Real.pi - δ) * Complex.I) - t₁) *
      (t₂ - (t₁ + ρ * Complex.exp ((Real.pi - δ) * Complex.I)))
  have hexp : ∀ δ : ℝ,
      Complex.exp (((Real.pi : ℂ) - δ) * Complex.I) =
        ((-Real.cos δ : ℝ) : ℂ) + (Real.sin δ : ℂ) * Complex.I := fun δ ↦ by
    rw [show ((Real.pi : ℂ) - δ) * Complex.I = ((Real.pi - δ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_sub, Real.sin_pi_sub]
  have hz0 : z 0 = ((-(ρ * (Δ + ρ)) : ℝ) : ℂ) := by
    have h0 := hexp 0; simp only [Complex.ofReal_zero, sub_zero, Real.cos_zero, Real.sin_zero] at h0
    dsimp [z]; simp only [sub_zero]; rw [h0]
    push_cast; linear_combination -(ρ : ℂ) * ht₂₁_c
  have hz_tend : Tendsto z (nhdsWithin 0 (Ioi 0)) (nhds ((-(ρ * (Δ + ρ)) : ℝ) : ℂ)) := by
    simpa [hz0] using ((by dsimp [z]; fun_prop : Continuous z).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have him : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), 0 < (z δ).im := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with δ hδ
    have hsin : 0 < Real.sin δ :=
      Real.sin_pos_of_pos_of_lt_pi hδ.1 (hδ.2.trans (half_lt_self Real.pi_pos))
    have hcos : 0 < Real.cos δ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hδ.1], hδ.2⟩
    have hzδ : z δ =
        ((ρ : ℂ) * (((-Real.cos δ : ℝ) : ℂ) + (Real.sin δ : ℂ) * Complex.I)) *
          ((Δ : ℂ) - (ρ : ℂ) * (((-Real.cos δ : ℝ) : ℂ) + (Real.sin δ : ℂ) * Complex.I)) := by
      dsimp [z]; rw [hexp δ]; linear_combination
        ((ρ : ℂ) * (((-Real.cos δ : ℝ) : ℂ) + (Real.sin δ : ℂ) * Complex.I)) * ht₂₁_c
    have him_eq : (z δ).im = ρ * Real.sin δ * (Δ + 2 * ρ * Real.cos δ) := by
      rw [hzδ]; simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    rw [him_eq]; positivity
  exact tendsto_cpow_half_of_im_pos (mul_pos hρ (by linarith)) hz_tend him

/-- Tilted lower ray branch-cut limit: for $\rho > 0$, as $\delta \to 0^+$,
$\sqrt{(s - t_1)(t_2 - s)}$ at $s = t_1 + \rho e^{i(-\pi + \delta)}$ converges to
$-i\sqrt{\rho(\Delta + \rho)}$ (Eq. A10). -/
theorem tendsto_branchPoly_cpow_tilted_lower {α ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun δ : ℝ ↦ Complex.cpow
        ((bromwichLowerRoot α + ρ * Complex.exp ((-Real.pi + δ) * Complex.I) -
            bromwichLowerRoot α) *
          (bromwichUpperRoot α -
            (bromwichLowerRoot α + ρ * Complex.exp ((-Real.pi + δ) * Complex.I))))
        (1 / 2 : ℂ))
      (nhdsWithin 0 (Ioi 0))
      (nhds (-Complex.I * Real.sqrt (ρ * (deltaParam α + ρ)))) := by
  set t₁ := bromwichLowerRoot α; set t₂ := bromwichUpperRoot α; set Δ := deltaParam α
  have hΔ : 0 < Δ := deltaParam_pos α
  have ht₂₁_c : (t₂ : ℂ) - t₁ = Δ := by exact_mod_cast bromwichUpperRoot_sub_lowerRoot α
  let z : ℝ → ℂ := fun δ ↦
    (t₁ + ρ * Complex.exp ((-Real.pi + δ) * Complex.I) - t₁) *
      (t₂ - (t₁ + ρ * Complex.exp ((-Real.pi + δ) * Complex.I)))
  have hexp : ∀ δ : ℝ,
      Complex.exp ((-Real.pi + (δ : ℂ)) * Complex.I) =
        ((-Real.cos δ : ℝ) : ℂ) - (Real.sin δ : ℂ) * Complex.I := fun δ ↦ by
    rw [show ((-Real.pi + (δ : ℂ)) * Complex.I) = ((-(Real.pi - δ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub]; push_cast; ring
  have hz0 : z 0 = ((-(ρ * (Δ + ρ)) : ℝ) : ℂ) := by
    have h0 := hexp 0; simp only [Complex.ofReal_zero, add_zero, Real.cos_zero, Real.sin_zero] at h0
    dsimp [z]; simp only [add_zero]; rw [h0]
    push_cast; linear_combination -(ρ : ℂ) * ht₂₁_c
  have hz_tend : Tendsto z (nhdsWithin 0 (Ioi 0)) (nhds ((-(ρ * (Δ + ρ)) : ℝ) : ℂ)) := by
    simpa [hz0] using ((by dsimp [z]; fun_prop : Continuous z).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have him : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), (z δ).im < 0 := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with δ hδ
    have hsin : 0 < Real.sin δ :=
      Real.sin_pos_of_pos_of_lt_pi hδ.1 (hδ.2.trans (half_lt_self Real.pi_pos))
    have hcos : 0 < Real.cos δ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hδ.1], hδ.2⟩
    have hzδ : z δ =
        ((ρ : ℂ) * (((-Real.cos δ : ℝ) : ℂ) - (Real.sin δ : ℂ) * Complex.I)) *
          ((Δ : ℂ) - (ρ : ℂ) * (((-Real.cos δ : ℝ) : ℂ) - (Real.sin δ : ℂ) * Complex.I)) := by
      dsimp [z]; rw [hexp δ]; linear_combination
        ((ρ : ℂ) * (((-Real.cos δ : ℝ) : ℂ) - (Real.sin δ : ℂ) * Complex.I)) * ht₂₁_c
    have him_eq : (z δ).im = -(ρ * Real.sin δ * (Δ + 2 * ρ * Real.cos δ)) := by
      rw [hzδ]; simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [him_eq]; exact neg_neg_of_pos (by positivity)
  exact tendsto_cpow_half_of_im_neg (mul_pos hρ (by linarith)) hz_tend him

/-- Branch-cut jump across $(-\infty, t_1)$ produces the Hankel integral representation of $f(w)$
for $w > 0$ (Eqs. A9–A11). -/
theorem bromwich_branchCut_jump_eq_dimensionlessWorkPDF {α w : ℝ} (hα : α ≠ 0) (hw : 0 < w) :
    -(1 / (2 * Real.pi * Complex.I)) *
        ∫ ρ in Ioi (0 : ℝ),
          (Complex.exp (((bromwichLowerRoot α - ρ : ℝ) : ℂ) * w) /
              (((|α| : ℝ) : ℂ) * (Complex.I * Real.sqrt (ρ * (deltaParam α + ρ)))) -
            Complex.exp (((bromwichLowerRoot α - ρ : ℝ) : ℂ) * w) /
              (((|α| : ℝ) : ℂ) * (-Complex.I * Real.sqrt (ρ * (deltaParam α + ρ))))) =
      (dimensionlessWorkPDF α w : ℂ) := by
  set t₁ := bromwichLowerRoot α; set Δ := deltaParam α
  have hΔ : 0 < Δ := deltaParam_pos α; have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hpt : ∀ ρ ∈ Ioi (0 : ℝ),
      -(1 / (2 * Real.pi * Complex.I)) *
        (Complex.exp (((t₁ - ρ : ℝ) : ℂ) * w) /
            (((|α| : ℝ) : ℂ) * (Complex.I * Real.sqrt (ρ * (Δ + ρ)))) -
          Complex.exp (((t₁ - ρ : ℝ) : ℂ) * w) /
            (((|α| : ℝ) : ℂ) * (-Complex.I * Real.sqrt (ρ * (Δ + ρ))))) =
      ((((1 / (Real.pi * |α|)) * Real.exp (t₁ * w)) *
        (Real.exp (-ρ * w) / Real.sqrt (ρ * (Δ + ρ))) : ℝ) : ℂ) := by
    intro ρ (hρ : 0 < ρ)
    let E : ℂ := Complex.exp (((t₁ - ρ : ℝ) : ℂ) * w)
    let S : ℂ := ((|α| : ℝ) : ℂ) * Real.sqrt (ρ * (Δ + ρ))
    have hexp : E = ((Real.exp (t₁ * w) * Real.exp (-ρ * w) : ℝ) : ℂ) := by
      dsimp [E]; rw [← Real.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring
    have hi1 : (1 : ℂ) / Complex.I = -Complex.I := by
      rw [div_eq_iff Complex.I_ne_zero]; linear_combination Complex.I_sq
    have hi2 : (1 : ℂ) / (-Complex.I) = Complex.I := by
      rw [div_eq_iff (neg_ne_zero.mpr Complex.I_ne_zero)]; linear_combination Complex.I_sq
    have hdiff : E / (((|α| : ℝ) : ℂ) * (Complex.I * Real.sqrt (ρ * (Δ + ρ)))) -
        E / (((|α| : ℝ) : ℂ) * (-Complex.I * Real.sqrt (ρ * (Δ + ρ)))) =
        (-2 * Complex.I) * (E / S) := by
      calc E / (((|α| : ℝ) : ℂ) * (Complex.I * Real.sqrt (ρ * (Δ + ρ)))) -
            E / (((|α| : ℝ) : ℂ) * (-Complex.I * Real.sqrt (ρ * (Δ + ρ))))
        _ = (E / S) * ((1 : ℂ) / Complex.I - (1 : ℂ) / (-Complex.I)) := by dsimp [S]; ring
        _ = (-2 * Complex.I) * (E / S) := by rw [hi1, hi2]; ring
    have hpi : -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (-2 * Complex.I) = 1 / (Real.pi : ℂ) := by
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne', Complex.I_ne_zero]
    calc -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (E / (((|α| : ℝ) : ℂ) * (Complex.I * Real.sqrt (ρ * (Δ + ρ)))) -
            E / (((|α| : ℝ) : ℂ) * (-Complex.I * Real.sqrt (ρ * (Δ + ρ)))))
      _ = (-(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (-2 * Complex.I)) * (E / S) := by
            rw [hdiff]; ring
      _ = (1 / (Real.pi : ℂ)) * (((Real.exp (t₁ * w) * Real.exp (-ρ * w) : ℝ) : ℂ) / S) := by
            rw [hpi, hexp]
      _ = ((((1 / (Real.pi * |α|)) * Real.exp (t₁ * w)) *
            (Real.exp (-ρ * w) / Real.sqrt (ρ * (Δ + ρ))) : ℝ) : ℂ) := by
            dsimp [S]; push_cast; ring
  rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi hpt]
  have hreal : (∫ ρ in Ioi (0 : ℝ),
        ((((1 / (Real.pi * |α|)) * Real.exp (t₁ * w)) *
          (Real.exp (-ρ * w) / Real.sqrt (ρ * (Δ + ρ))) : ℝ) : ℂ)) =
      ((∫ ρ in Ioi (0 : ℝ), ((1 / (Real.pi * |α|)) * Real.exp (t₁ * w)) *
          (Real.exp (-ρ * w) / Real.sqrt (ρ * (Δ + ρ))) : ℝ) : ℂ) :=
    integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun ρ : ℝ ↦ ((1 / (Real.pi * |α|)) * Real.exp (t₁ * w)) *
        (Real.exp (-ρ * w) / Real.sqrt (ρ * (Δ + ρ))))
  rw [hreal, integral_const_mul]
  exact congrArg Complex.ofReal (dimensionlessWorkPDF_eq_hankel_pos hα hw)

/-- Small keyhole circle bound around $s = t_1$ of radius $0 < r \le \Delta / 2$: the arc integral
norm is $O(r^{1/2})$ (Section Appendix). -/
theorem norm_bromwich_keyhole_arc_le {α w r a b : ℝ} (hα : α ≠ 0) (hr0 : 0 < r)
    (hr : r ≤ deltaParam α / 2) (hab : a ≤ b) :
    ‖∫ θ in a..b, bromwichIntegrand α w (bromwichLowerRoot α + r * Complex.exp (Complex.I * θ)) *
        (r * Complex.I * Complex.exp (Complex.I * θ))‖ ≤
      ((b - a) * Real.exp (bromwichLowerRoot α * w + deltaParam α / 2 * |w|) /
        (|α| * Real.sqrt (deltaParam α / 2))) * r ^ (1 / 2 : ℝ) := by
  set t₁ := bromwichLowerRoot α; set t₂ := bromwichUpperRoot α; set Δ := deltaParam α
  have hΔ : 0 < Δ := deltaParam_pos α; have hα_pos : 0 < |α| := abs_pos.mpr hα
  have ht₂₁ : t₂ - t₁ = Δ := bromwichUpperRoot_sub_lowerRoot α
  let B : ℝ := Real.exp (t₁ * w + Δ / 2 * |w|) / (|α| * Real.sqrt (Δ / 2))
  have hbound : ∀ θ ∈ uIoc a b,
      ‖bromwichIntegrand α w (t₁ + r * Complex.exp (Complex.I * θ)) *
          (r * Complex.I * Complex.exp (Complex.I * θ))‖ ≤ B * r ^ (1 / 2 : ℝ) := by
    intro θ _; set s : ℂ := t₁ + r * Complex.exp (Complex.I * θ)
    have hunit : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hnorm_s1 : ‖s - t₁‖ = r := by
      have : s - t₁ = (r : ℂ) * Complex.exp (Complex.I * θ) := by dsimp [s]; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hunit, mul_one]
    have hnorm_t2s : Δ / 2 ≤ ‖t₂ - s‖ := by
      have hdiff : t₂ - s = (Δ : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ) := by
        dsimp [s]; rw [← ht₂₁]; push_cast; ring
      have hrev := norm_sub_norm_le (Δ : ℂ) ((r : ℂ) * Complex.exp (Complex.I * θ))
      rw [← hdiff, Complex.norm_real, Real.norm_of_nonneg hΔ.le, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, hunit, mul_one] at hrev; linarith
    have hpoly_norm : Real.sqrt (r * (Δ / 2)) ≤
        ‖Complex.cpow ((s - t₁) * (t₂ - s)) (1 / 2 : ℂ)‖ := by
      rw [norm_cpow_half, norm_mul, hnorm_s1]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hnorm_t2s hr0.le)
    have hexp_norm : ‖Complex.exp (s * w)‖ ≤ Real.exp (t₁ * w + Δ / 2 * |w|) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have hsre : (s * (w : ℂ)).re = (t₁ + r * Real.cos θ) * w := by
        dsimp [s]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          zero_mul, sub_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]; ring
      rw [hsre]
      have hcos : |r * Real.cos θ * w| ≤ Δ / 2 * |w| := by
        rw [abs_mul, abs_mul, abs_of_pos hr0]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_right hr0.le (Real.abs_cos_le_one θ)).trans hr) (abs_nonneg w)
      linarith [le_abs_self (r * Real.cos θ * w)]
    have hderiv_norm : ‖(r : ℂ) * Complex.I * Complex.exp (Complex.I * θ)‖ = r := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_I,
        hunit, mul_one, mul_one]
    rw [bromwichIntegrand_def]
    rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs, hderiv_norm]
    have hden_pos : 0 < |α| * Real.sqrt (r * (Δ / 2)) :=
      mul_pos hα_pos (Real.sqrt_pos.mpr (mul_pos hr0 (half_pos hΔ)))
    have hquot : ‖Complex.exp (s * w)‖ /
          (|α| * ‖Complex.cpow ((s - t₁) * (t₂ - s)) (1 / 2 : ℂ)‖) ≤
        Real.exp (t₁ * w + Δ / 2 * |w|) / (|α| * Real.sqrt (r * (Δ / 2))) :=
      div_le_div₀ (Real.exp_nonneg _) hexp_norm hden_pos
        (mul_le_mul_of_nonneg_left hpoly_norm hα_pos.le)
    calc ‖Complex.exp (s * w)‖ /
          (|α| * ‖Complex.cpow ((s - t₁) * (t₂ - s)) (1 / 2 : ℂ)‖) * r
      _ ≤ (Real.exp (t₁ * w + Δ / 2 * |w|) / (|α| * Real.sqrt (r * (Δ / 2)))) * r :=
            mul_le_mul_of_nonneg_right hquot hr0.le
      _ = B * r ^ (1 / 2 : ℝ) := by
            dsimp [B]; rw [Real.sqrt_mul hr0.le, ← Real.sqrt_eq_rpow]
            have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
            have h1 : r = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr0.le).symm
            nth_rw 2 [h1]; field_simp [hα_pos.ne', hsr, (Real.sqrt_pos.mpr (half_pos hΔ)).ne']
  calc ‖∫ θ in a..b, bromwichIntegrand α w (t₁ + r * Complex.exp (Complex.I * θ)) *
          (r * Complex.I * Complex.exp (Complex.I * θ))‖
    _ ≤ (B * r ^ (1 / 2 : ℝ)) * |b - a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = ((b - a) * Real.exp (t₁ * w + Δ / 2 * |w|) / (|α| * Real.sqrt (Δ / 2))) *
          r ^ (1 / 2 : ℝ) := by dsimp [B]; rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring

/-- Vanishing of the small keyhole circle integral around $s = t_1$ as $r \to 0^+$. -/
theorem tendsto_bromwich_keyhole_arc_zero {α w a b : ℝ} (hα : α ≠ 0) (hab : a ≤ b) :
    Tendsto (fun r : ℝ ↦
        ∫ θ in a..b, bromwichIntegrand α w (bromwichLowerRoot α + r * Complex.exp (Complex.I * θ)) *
          (r * Complex.I * Complex.exp (Complex.I * θ)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set C : ℝ := (b - a) * Real.exp (bromwichLowerRoot α * w + deltaParam α / 2 * |w|) /
    (|α| * Real.sqrt (deltaParam α / 2))
  have hrpow : Tendsto (fun r : ℝ ↦ C * r ^ (1 / 2 : ℝ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hcont := Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simpa using ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrpow
  filter_upwards [Ioo_mem_nhdsGT (half_pos (deltaParam_pos α))] with r hr
  exact norm_bromwich_keyhole_arc_le hα hr.1 hr.2.le hab

private lemma jordan_sin_lower_bound {φ : ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ ≤ Real.pi / 2) :
    (2 / Real.pi) * φ ≤ Real.sin φ := by
  by_cases h0 : φ = 0; · subst h0; simp
  by_cases htop : φ = Real.pi / 2
  · subst htop; rw [Real.sin_pi_div_two]
    have : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp [Real.pi_pos.ne']
    linarith
  have hφ_pos : 0 < φ := lt_of_le_of_ne hφ0 (Ne.symm h0)
  have hφ_lt : φ < Real.pi / 2 := lt_of_le_of_ne hφπ htop
  by_contra hlt; push Not at hlt
  let g : ℝ → ℝ := fun x ↦ Real.sin x - (2 / Real.pi) * x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (Real.cos x - 2 / Real.pi) x := fun x ↦
    (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).const_mul (2 / Real.pi) |>.congr_deriv (by ring))
  have hg0 : g 0 = 0 := by simp [g]
  have hgπ : g (Real.pi / 2) = 0 := by
    dsimp [g]; rw [Real.sin_pi_div_two]; field_simp [Real.pi_pos.ne']; ring
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ Real.cos x - 2 / Real.pi)
    hφ_pos (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hg_deriv x)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ Real.cos x - 2 / Real.pi)
    hφ_lt (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hg_deriv x)
  have hc₁_lt : Real.cos c₁ - 2 / Real.pi < 0 := by
    rw [hslope₁, hg0, sub_zero]; exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hφ_pos)
  have hc₂_gt : 0 < Real.cos c₂ - 2 / Real.pi := by
    rw [hslope₂, hgπ, zero_sub]; exact div_pos (neg_pos.mpr (sub_neg.mpr hlt)) (sub_pos.mpr hφ_lt)
  have hcos_anti : Real.cos c₂ < Real.cos c₁ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hc₁.1.le (by linarith [hc₂.2, Real.pi_pos])
      (hc₁.2.trans hc₂.1)
  linarith

private lemma integral_exp_mul_cos_left_semicircle_le {A : ℝ} (hA : 0 < A) :
    ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), Real.exp (A * Real.cos θ) ≤ Real.pi / A := by
  have hcont_sin : Continuous (fun φ : ℝ ↦ Real.exp (-A * Real.sin φ)) := by fun_prop
  have hshift : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), Real.exp (A * Real.cos θ) =
      ∫ φ in (0 : ℝ)..Real.pi, Real.exp (-A * Real.sin φ) := by
    have h1 := intervalIntegral.integral_comp_add_right
      (fun θ ↦ Real.exp (A * Real.cos θ)) (Real.pi / 2) (a := 0) (b := Real.pi)
    rw [zero_add, show Real.pi + Real.pi / 2 = 3 * Real.pi / 2 by ring] at h1; rw [← h1]
    exact intervalIntegral.integral_congr fun φ _ ↦ by rw [Real.cos_add_pi_div_two]; ring_nf
  have hsplit : ∫ φ in (0 : ℝ)..Real.pi, Real.exp (-A * Real.sin φ) =
      2 * ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.exp (-A * Real.sin φ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_sin.intervalIntegrable 0 (Real.pi / 2))
      (hcont_sin.intervalIntegrable (Real.pi / 2) Real.pi)]
    have hsym : ∫ φ in (Real.pi / 2)..Real.pi, Real.exp (-A * Real.sin φ) =
        ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.exp (-A * Real.sin φ) := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun φ ↦ Real.exp (-A * Real.sin φ)) Real.pi (a := 0) (b := Real.pi / 2)
      rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h1; rw [← h1]
      exact intervalIntegral.integral_congr fun φ _ ↦ by rw [Real.sin_pi_sub]
    rw [hsym]; ring
  have hmono : ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.exp (-A * Real.sin φ) ≤
      ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(A * (2 / Real.pi)) * φ) := by
    have hcont_lin : Continuous (fun φ : ℝ ↦ Real.exp (-(A * (2 / Real.pi)) * φ)) := by fun_prop
    refine intervalIntegral.integral_mono_on (by positivity) (hcont_sin.intervalIntegrable _ _)
      (hcont_lin.intervalIntegrable _ _) fun φ hφ ↦ Real.exp_le_exp.mpr ?_
    have hj := jordan_sin_lower_bound hφ.1 hφ.2; nlinarith
  have heval : ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(A * (2 / Real.pi)) * φ) ≤
      Real.pi / (2 * A) := by
    set c : ℝ := A * (2 / Real.pi)
    have hc : 0 < c := mul_pos hA (div_pos zero_lt_two Real.pi_pos)
    have hcont_c : Continuous (fun φ : ℝ ↦ Real.exp (-c * φ)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun φ ↦ -(1 / c) * Real.exp (-c * φ))
      (fun φ _ ↦ (((hasDerivAt_id φ).const_mul (-c)).exp.const_mul (-(1 / c))).congr_deriv
        (by dsimp; field_simp [hc.ne'])) (hcont_c.intervalIntegrable 0 (Real.pi / 2))]
    have hnonneg : 0 ≤ (1 / c) * Real.exp (-c * (Real.pi / 2)) := by positivity
    have hval : -(1 / c) * Real.exp (-c * (Real.pi / 2)) - -(1 / c) * Real.exp (-c * 0) =
        Real.pi / (2 * A) - (1 / c) * Real.exp (-c * (Real.pi / 2)) := by
      simp only [mul_zero, Real.exp_zero, mul_one]; dsimp [c]
      field_simp [hA.ne', Real.pi_pos.ne']; ring
    linarith
  have hpiA : 2 * (Real.pi / (2 * A)) = Real.pi / A := by field_simp [hA.ne']
  linarith [hshift, hsplit, hmono, heval, hpiA]

/-- Large left semicircle bound for $w > 0$ and large radius $R$: exponential decay gives an
$O(1/R)$ bound uniformly in the branch-cut cutout $\delta \in (0, \pi / 2]$ (Eq. A8). -/
theorem norm_bromwich_left_semicircle_le {α w γ R δ : ℝ} (hα : α ≠ 0) (hw : 0 < w)
    (hR : 2 * max |γ - bromwichLowerRoot α| |bromwichUpperRoot α - γ| < R)
    (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi / 2) :
    ‖(∫ θ in (Real.pi / 2)..(Real.pi - δ),
          bromwichIntegrand α w (γ + R * Complex.exp (Complex.I * θ)) *
            (R * Complex.I * Complex.exp (Complex.I * θ))) +
        (∫ θ in (Real.pi + δ)..(3 * Real.pi / 2),
          bromwichIntegrand α w (γ + R * Complex.exp (Complex.I * θ)) *
            (R * Complex.I * Complex.exp (Complex.I * θ)))‖ ≤
      (2 * Real.exp (γ * w) / |α|) * (Real.pi / (R * w)) := by
  set t₁ := bromwichLowerRoot α; set t₂ := bromwichUpperRoot α
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hR_pos : 0 < R := lt_of_le_of_lt
    (mul_nonneg zero_le_two (le_max_of_le_left (abs_nonneg _))) hR
  have hR1 : |γ - t₁| ≤ R / 2 := by have := le_max_left |γ - t₁| |t₂ - γ|; linarith
  have hR2 : |t₂ - γ| ≤ R / 2 := by have := le_max_right |γ - t₁| |t₂ - γ|; linarith
  let I_arc : ℝ → ℂ := fun θ ↦
    bromwichIntegrand α w (γ + R * Complex.exp (Complex.I * θ)) *
      (R * Complex.I * Complex.exp (Complex.I * θ))
  have hpt_bound : ∀ θ : ℝ,
      ‖I_arc θ‖ ≤ (2 * Real.exp (γ * w) / |α|) * Real.exp (R * w * Real.cos θ) := by
    intro θ; dsimp [I_arc]; set s : ℂ := γ + R * Complex.exp (Complex.I * θ)
    have hunit : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hnorm_s1 : R / 2 ≤ ‖s - t₁‖ := by
      have hdiff : s - t₁ = (R : ℂ) * Complex.exp (Complex.I * θ) - ((t₁ - γ : ℝ) : ℂ) := by
        dsimp [s]; push_cast; ring
      have hrev := norm_sub_norm_le ((R : ℂ) * Complex.exp (Complex.I * θ)) ((t₁ - γ : ℝ) : ℂ)
      rw [← hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, hunit, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at hrev; linarith
    have hnorm_t2s : R / 2 ≤ ‖t₂ - s‖ := by
      have hdiff : t₂ - s = ((t₂ - γ : ℝ) : ℂ) - (R : ℂ) * Complex.exp (Complex.I * θ) := by
        dsimp [s]; push_cast; ring
      have hrev := norm_sub_norm_le ((R : ℂ) * Complex.exp (Complex.I * θ)) ((t₂ - γ : ℝ) : ℂ)
      rw [norm_sub_rev, ← hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
        hunit, mul_one, Complex.norm_real, Real.norm_eq_abs] at hrev; linarith
    have hpoly_norm : R / 2 ≤ ‖Complex.cpow ((s - t₁) * (t₂ - s)) (1 / 2 : ℂ)‖ := by
      rw [norm_cpow_half, norm_mul]
      calc R / 2 = Real.sqrt ((R / 2) ^ 2) := (Real.sqrt_sq (half_pos hR_pos).le).symm
        _ ≤ Real.sqrt (‖s - t₁‖ * ‖t₂ - s‖) := Real.sqrt_le_sqrt (by nlinarith)
    have hexp_norm : ‖Complex.exp (s * w)‖ = Real.exp (γ * w) * Real.exp (R * w * Real.cos θ) := by
      rw [Complex.norm_exp, ← Real.exp_add]; congr 1; dsimp [s]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
        sub_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]; ring
    have hderiv_norm : ‖(R : ℂ) * Complex.I * Complex.exp (Complex.I * θ)‖ = R := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, Complex.norm_I,
        hunit, mul_one, mul_one]
    rw [bromwichIntegrand_def]
    rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs, hexp_norm,
      hderiv_norm]
    have hden_pos : 0 < |α| * (R / 2) := mul_pos hα_pos (half_pos hR_pos)
    calc Real.exp (γ * w) * Real.exp (R * w * Real.cos θ) /
          (|α| * ‖Complex.cpow ((s - t₁) * (t₂ - s)) (1 / 2 : ℂ)‖) * R
      _ ≤ (Real.exp (γ * w) * Real.exp (R * w * Real.cos θ) / (|α| * (R / 2))) * R :=
            mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) le_rfl hden_pos
              (mul_le_mul_of_nonneg_left hpoly_norm hα_pos.le)) hR_pos.le
      _ = (2 * Real.exp (γ * w) / |α|) * Real.exp (R * w * Real.cos θ) := by
            field_simp [hα_pos.ne', hR_pos.ne']
  let g : ℝ → ℝ := fun θ ↦ (2 * Real.exp (γ * w) / |α|) * Real.exp (R * w * Real.cos θ)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have h1 : ‖∫ θ in (Real.pi / 2)..(Real.pi - δ), I_arc θ‖ ≤
      ∫ θ in (Real.pi / 2)..(Real.pi - δ), g θ :=
    intervalIntegral.norm_integral_le_of_norm_le (by linarith) (ae_of_all _ fun θ _ ↦ hpt_bound θ)
      (hg_cont.intervalIntegrable _ _)
  have h2 : ‖∫ θ in (Real.pi + δ)..(3 * Real.pi / 2), I_arc θ‖ ≤
      ∫ θ in (Real.pi + δ)..(3 * Real.pi / 2), g θ :=
    intervalIntegral.norm_integral_le_of_norm_le (by linarith) (ae_of_all _ fun θ _ ↦ hpt_bound θ)
      (hg_cont.intervalIntegrable _ _)
  have hmid_nonneg : (0 : ℝ) ≤ ∫ θ in (Real.pi - δ)..(Real.pi + δ), g θ :=
    intervalIntegral.integral_nonneg (by linarith) (fun θ _ ↦ by dsimp [g]; positivity)
  have hsum_le : (∫ θ in (Real.pi / 2)..(Real.pi - δ), g θ) +
      (∫ θ in (Real.pi + δ)..(3 * Real.pi / 2), g θ) ≤
      ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), g θ := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (Real.pi / 2) (Real.pi - δ))
      (hg_cont.intervalIntegrable (μ := volume) (Real.pi - δ) (Real.pi + δ))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (Real.pi / 2) (Real.pi + δ))
      (hg_cont.intervalIntegrable (μ := volume) (Real.pi + δ) (3 * Real.pi / 2))
    linarith
  have hjordan : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), g θ ≤
      (2 * Real.exp (γ * w) / |α|) * (Real.pi / (R * w)) := by
    dsimp [g]; rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_exp_mul_cos_left_semicircle_le (mul_pos hR_pos hw)) (by positivity)
  linarith [norm_add_le (∫ θ in (Real.pi / 2)..(Real.pi - δ), I_arc θ)
    (∫ θ in (Real.pi + δ)..(3 * Real.pi / 2), I_arc θ)]

/-- Vanishing of the large left semicircle integral as $R \to \infty$ for $w > 0$. -/
theorem tendsto_bromwich_left_semicircle_zero {α w γ δ : ℝ} (hα : α ≠ 0) (hw : 0 < w)
    (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi / 2) :
    Tendsto (fun R : ℝ ↦
        (∫ θ in (Real.pi / 2)..(Real.pi - δ),
            bromwichIntegrand α w (γ + R * Complex.exp (Complex.I * θ)) *
              (R * Complex.I * Complex.exp (Complex.I * θ))) +
          (∫ θ in (Real.pi + δ)..(3 * Real.pi / 2),
            bromwichIntegrand α w (γ + R * Complex.exp (Complex.I * θ)) *
              (R * Complex.I * Complex.exp (Complex.I * θ))))
      atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]; set C : ℝ := 2 * Real.exp (γ * w) / |α|
  have hlim : Tendsto (fun R : ℝ ↦ C * (Real.pi / (R * w))) atTop (nhds 0) := by
    have hdiv : Tendsto (fun R : ℝ ↦ Real.pi / (R * w)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hw)
    simpa using hdiv.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  set R₀ : ℝ := 2 * max |γ - bromwichLowerRoot α| |bromwichUpperRoot α - γ|
  filter_upwards [eventually_gt_atTop R₀] with R hR
  exact norm_bromwich_left_semicircle_le hα hw hR hδ0 hδ

/-- **Cauchy–Goursat contour theorem in the slit plane** (Eq. A8, Fig. 4): on both the upper-left
keyhole sector $[r, R] \times [\pi/2, \pi - \delta]$ and lower-left keyhole sector
$[r, R] \times [-\pi + \delta, -\pi/2]$ around $t_1$ inside $\mathbb{C} \setminus (-\infty, t_1]$,
the closed boundary integral of `bromwichIntegrand α w` vanishes identically. -/
theorem bromwich_keyhole_contour_integral_eq_zero {α w r R δ : ℝ} (hα : α ≠ 0)
    (hr : 0 < r) (hrR : r ≤ R) (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) :
    let t₁ : ℂ := bromwichLowerRoot α
    ((∫ ρ : ℝ in r..R,
          bromwichIntegrand α w (t₁ + ρ * Complex.exp ((Real.pi / 2 : ℝ) * Complex.I)) *
            Complex.exp ((Real.pi / 2 : ℝ) * Complex.I)) -
      (∫ ρ : ℝ in r..R,
          bromwichIntegrand α w (t₁ + ρ * Complex.exp ((Real.pi - δ) * Complex.I)) *
            Complex.exp ((Real.pi - δ) * Complex.I)) +
      Complex.I • (∫ θ : ℝ in (Real.pi / 2)..(Real.pi - δ),
          bromwichIntegrand α w (t₁ + R * Complex.exp (θ * Complex.I)) *
            (R * Complex.exp (θ * Complex.I))) -
      Complex.I • (∫ θ : ℝ in (Real.pi / 2)..(Real.pi - δ),
          bromwichIntegrand α w (t₁ + r * Complex.exp (θ * Complex.I)) *
            (r * Complex.exp (θ * Complex.I)))) +
    ((∫ ρ : ℝ in r..R,
          bromwichIntegrand α w (t₁ + ρ * Complex.exp ((-Real.pi + δ) * Complex.I)) *
            Complex.exp ((-Real.pi + δ) * Complex.I)) -
      (∫ ρ : ℝ in r..R,
          bromwichIntegrand α w (t₁ + ρ * Complex.exp ((-Real.pi / 2 : ℝ) * Complex.I)) *
            Complex.exp ((-Real.pi / 2 : ℝ) * Complex.I)) +
      Complex.I • (∫ θ : ℝ in (-Real.pi + δ)..(-Real.pi / 2),
          bromwichIntegrand α w (t₁ + R * Complex.exp (θ * Complex.I)) *
            (R * Complex.exp (θ * Complex.I))) -
      Complex.I • (∫ θ : ℝ in (-Real.pi + δ)..(-Real.pi / 2),
          bromwichIntegrand α w (t₁ + r * Complex.exp (θ * Complex.I)) *
            (r * Complex.exp (θ * Complex.I)))) = 0 := by
  intro t₁
  have hR : 0 < R := hr.trans_le hrR
  let F : ℂ → ℂ := fun z ↦ bromwichIntegrand α w (t₁ + Complex.exp z) * Complex.exp z
  have hrad : ∀ (θ : ℝ), Real.sin θ ≠ 0 →
      (∫ u : ℝ in Real.log r..Real.log R, F (u + θ * Complex.I)) =
        ∫ ρ : ℝ in r..R,
          bromwichIntegrand α w (t₁ + ρ * Complex.exp (θ * Complex.I)) *
            Complex.exp (θ * Complex.I) := by
    intro θ hsin
    have hcont : ContinuousOn
        (fun ρ : ℝ ↦
          bromwichIntegrand α w (t₁ + ρ * Complex.exp (θ * Complex.I)) *
            Complex.exp (θ * Complex.I))
        (uIcc r R) := by
      have hsub_cont : ContinuousOn
          (fun x : ℝ ↦
            bromwichIntegrand α w (t₁ + (x : ℂ) * Complex.exp (θ * Complex.I)) *
              Complex.exp (θ * Complex.I))
          (Icc r R) := fun ρ hρ ↦ by
        have hρ_pos : 0 < ρ := hr.trans_le hρ.1
        have hs_im : (t₁ + (ρ : ℂ) * Complex.exp (θ * Complex.I)).im ≠ 0 := by
          simp only [t₁, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, zero_add]
          exact mul_ne_zero hρ_pos.ne' hsin
        have hd1 := differentiableAt_bromwichIntegrand (w := w) hα (fun h ↦ hs_im h.1)
        have hd2 : DifferentiableAt ℂ (fun ζ : ℂ ↦ t₁ + ζ * Complex.exp (θ * Complex.I)) ρ :=
          (differentiableAt_const _).add (differentiableAt_id.mul_const _)
        have hcd : ContinuousAt
            (fun ζ : ℂ ↦
              bromwichIntegrand α w (t₁ + ζ * Complex.exp (θ * Complex.I)) *
                Complex.exp (θ * Complex.I)) (ρ : ℂ) :=
          ((hd1.comp (ρ : ℂ) hd2).mul_const _).continuousAt
        exact (hcd.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
      rwa [uIcc_of_le hrR]
    have himg : Real.exp '' uIcc (Real.log r) (Real.log R) ⊆ uIcc r R := by
      intro ρ hρ
      rcases hρ with ⟨u, hu, rfl⟩
      rw [uIcc_of_le (Real.log_le_log hr hrR)] at hu
      rw [uIcc_of_le hrR]
      exact ⟨by simpa [Real.exp_log hr] using Real.exp_le_exp.mpr hu.1,
        by simpa [Real.exp_log hR] using Real.exp_le_exp.mpr hu.2⟩
    let g : ℝ → ℂ := fun ρ ↦
      bromwichIntegrand α w (t₁ + (ρ : ℂ) * Complex.exp (θ * Complex.I)) *
        Complex.exp (θ * Complex.I)
    have hsub := intervalIntegral.integral_deriv_smul_comp'
      (f := Real.exp) (f' := Real.exp) (g := g)
      (a := Real.log r) (b := Real.log R)
      (fun u _ ↦ Real.hasDerivAt_exp u)
      Real.continuous_exp.continuousOn
      (hcont.mono himg)
    rw [Real.exp_log hr, Real.exp_log hR] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [F, g, Function.comp_def]
    rw [Complex.exp_add, Complex.ofReal_exp]
    ring
  have harc : ∀ (ρ : ℝ), 0 < ρ → ∀ (a b : ℝ),
      (∫ θ : ℝ in a..b, F (Real.log ρ + θ * Complex.I)) =
        ∫ θ : ℝ in a..b,
          bromwichIntegrand α w (t₁ + ρ * Complex.exp (θ * Complex.I)) *
            (ρ * Complex.exp (θ * Complex.I)) := by
    intro ρ hρ a b
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [F]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
  have h_sector : ∀ {a b : ℝ}, a ≤ b → (∀ θ ∈ Icc a b, Real.sin θ ≠ 0) →
      (∫ ρ : ℝ in r..R,
          bromwichIntegrand α w (t₁ + ρ * Complex.exp ((a : ℂ) * Complex.I)) *
            Complex.exp ((a : ℂ) * Complex.I)) -
      (∫ ρ : ℝ in r..R,
          bromwichIntegrand α w (t₁ + ρ * Complex.exp ((b : ℂ) * Complex.I)) *
            Complex.exp ((b : ℂ) * Complex.I)) +
      Complex.I • (∫ θ : ℝ in a..b,
          bromwichIntegrand α w (t₁ + R * Complex.exp (θ * Complex.I)) *
            (R * Complex.exp (θ * Complex.I))) -
      Complex.I • (∫ θ : ℝ in a..b,
          bromwichIntegrand α w (t₁ + r * Complex.exp (θ * Complex.I)) *
            (r * Complex.exp (θ * Complex.I))) = 0 := by
    intro a b hab hsin
    rw [← hrad a (hsin a (left_mem_Icc.mpr hab)), ← hrad b (hsin b (right_mem_Icc.mpr hab)),
      ← harc R hR a b, ← harc r hr a b]
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      ⟨Real.log r, a⟩ ⟨Real.log R, b⟩ fun z hz ↦ ?_
    · simpa using hrect
    · have him_mem : z.im ∈ Icc a b := by simpa [uIcc_of_le hab] using hz.2
      have hs_im : (t₁ + Complex.exp z).im ≠ 0 := by
        simp only [t₁, Complex.add_im, Complex.ofReal_im, Complex.exp_im, zero_add]
        exact mul_ne_zero (Real.exp_pos z.re).ne' (hsin z.im him_mem)
      have hd1 := differentiableAt_bromwichIntegrand (w := w) hα (fun h ↦ hs_im h.1)
      have hd2 : DifferentiableAt ℂ (fun ζ : ℂ ↦ t₁ + Complex.exp ζ) z :=
        (differentiableAt_const _).add Complex.differentiableAt_exp
      exact ((hd1.comp z hd2).mul Complex.differentiableAt_exp).differentiableWithinAt
  have h_upper := h_sector (a := Real.pi / 2) (b := Real.pi - δ) (by linarith) fun θ hθ ↦
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2])).ne'
  have h_lower := h_sector (a := -Real.pi + δ) (b := -Real.pi / 2) (by linarith) fun θ hθ ↦
    (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hθ.2, Real.pi_pos]) (by linarith [hθ.1])).ne
  rw [Complex.ofReal_sub] at h_upper
  rw [Complex.ofReal_add, Complex.ofReal_neg] at h_lower
  rw [h_upper, h_lower, add_zero]

/-! ### 4. Symmetry $s \mapsto 1 - s$ and Right-Half-Plane Contour for $w < 0$ (Eq. A12) -/

/-- Reflection symmetry of the Bromwich integrand under $s \mapsto 1 - s$:
$f_{\mathrm{Br}}(w; 1 - s) = e^w f_{\mathrm{Br}}(-w; s)$, mapping the $w < 0$ right branch cut
$[t_2, \infty)$ onto the $w > 0$ left branch cut $(-\infty, t_1]$. -/
theorem bromwichIntegrand_one_sub (α w : ℝ) (s : ℂ) :
    bromwichIntegrand α w (1 - s) = (Real.exp w : ℂ) * bromwichIntegrand α (-w) s := by
  have hsum : (bromwichLowerRoot α : ℂ) + bromwichUpperRoot α = 1 := by
    exact_mod_cast bromwichLowerRoot_add_upperRoot α
  have ht₁ : (1 : ℂ) - bromwichLowerRoot α = bromwichUpperRoot α := by linear_combination -hsum
  have ht₂ : (1 : ℂ) - bromwichUpperRoot α = bromwichLowerRoot α := by linear_combination -hsum
  have hpoly : ((1 - s) - bromwichLowerRoot α) * (bromwichUpperRoot α - (1 - s)) =
      (s - bromwichLowerRoot α) * (bromwichUpperRoot α - s) := by
    calc ((1 - s) - bromwichLowerRoot α) * (bromwichUpperRoot α - (1 - s))
      _ = (bromwichUpperRoot α - s) * (s - bromwichLowerRoot α) := by rw [← ht₁, ← ht₂]; ring
      _ = (s - bromwichLowerRoot α) * (bromwichUpperRoot α - s) := mul_comm _ _
  have hexp : Complex.exp ((1 - s) * (w : ℂ)) =
      (Real.exp w : ℂ) * Complex.exp (s * ((-w : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [bromwichIntegrand_def, bromwichIntegrand_def, hpoly, hexp, mul_div_assoc']

/-- Right upper branch-cut limit: for $\rho > 0$, as $\varepsilon \to 0^+$,
$\sqrt{(s - t_1)(t_2 - s)}$ at $s = t_2 + \rho + i\varepsilon$ converges to
$-i\sqrt{\rho(\Delta + \rho)}$ (Eq. A12). -/
theorem tendsto_branchPoly_cpow_right_upper_cut {α ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun ε : ℝ ↦ Complex.cpow
        (((bromwichUpperRoot α + ρ : ℝ) + ε * Complex.I - bromwichLowerRoot α) *
          (bromwichUpperRoot α - ((bromwichUpperRoot α + ρ : ℝ) + ε * Complex.I)))
        (1 / 2 : ℂ))
      (nhdsWithin 0 (Ioi 0))
      (nhds (-Complex.I * Real.sqrt (ρ * (deltaParam α + ρ)))) := by
  refine (tendsto_branchPoly_cpow_lower_cut (α := α) hρ).congr fun ε ↦ ?_
  congr 1; push_cast; ring

/-- Right lower branch-cut limit: for $\rho > 0$, as $\varepsilon \to 0^+$,
$\sqrt{(s - t_1)(t_2 - s)}$ at $s = t_2 + \rho - i\varepsilon$ converges to
$+i\sqrt{\rho(\Delta + \rho)}$ (Eq. A12). -/
theorem tendsto_branchPoly_cpow_right_lower_cut {α ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun ε : ℝ ↦ Complex.cpow
        (((bromwichUpperRoot α + ρ : ℝ) - ε * Complex.I - bromwichLowerRoot α) *
          (bromwichUpperRoot α - ((bromwichUpperRoot α + ρ : ℝ) - ε * Complex.I)))
        (1 / 2 : ℂ))
      (nhdsWithin 0 (Ioi 0))
      (nhds (Complex.I * Real.sqrt (ρ * (deltaParam α + ρ)))) := by
  refine (tendsto_branchPoly_cpow_upper_cut (α := α) hρ).congr fun ε ↦ ?_
  congr 1; push_cast; ring

/-- Branch-cut jump across $[t_2, \infty)$ produces the Hankel integral representation of $f(w)$
for $w < 0$ (Eq. A12). -/
theorem bromwich_rightBranchCut_jump_eq_dimensionlessWorkPDF {α w : ℝ} (hα : α ≠ 0) (hw : w < 0) :
    (1 / (2 * Real.pi * Complex.I)) *
        ∫ ρ in Ioi (0 : ℝ),
          (Complex.exp (((bromwichUpperRoot α + ρ : ℝ) : ℂ) * w) /
              (((|α| : ℝ) : ℂ) * (-Complex.I * Real.sqrt (ρ * (deltaParam α + ρ)))) -
            Complex.exp (((bromwichUpperRoot α + ρ : ℝ) : ℂ) * w) /
              (((|α| : ℝ) : ℂ) * (Complex.I * Real.sqrt (ρ * (deltaParam α + ρ))))) =
      (dimensionlessWorkPDF α w : ℂ) := by
  set t₂ := bromwichUpperRoot α; set Δ := deltaParam α
  have hpt : ∀ ρ ∈ Ioi (0 : ℝ),
      (1 / (2 * Real.pi * Complex.I)) *
        (Complex.exp (((t₂ + ρ : ℝ) : ℂ) * w) /
            (((|α| : ℝ) : ℂ) * (-Complex.I * Real.sqrt (ρ * (Δ + ρ)))) -
          Complex.exp (((t₂ + ρ : ℝ) : ℂ) * w) /
            (((|α| : ℝ) : ℂ) * (Complex.I * Real.sqrt (ρ * (Δ + ρ))))) =
      ((((1 / (Real.pi * |α|)) * Real.exp (t₂ * w)) *
        (Real.exp (ρ * w) / Real.sqrt (ρ * (Δ + ρ))) : ℝ) : ℂ) := by
    intro ρ (hρ : 0 < ρ)
    let E : ℂ := Complex.exp (((t₂ + ρ : ℝ) : ℂ) * w)
    let S : ℂ := ((|α| : ℝ) : ℂ) * Real.sqrt (ρ * (Δ + ρ))
    have hexp : E = ((Real.exp (t₂ * w) * Real.exp (ρ * w) : ℝ) : ℂ) := by
      dsimp [E]; rw [← Real.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring
    have hi1 : (1 : ℂ) / Complex.I = -Complex.I := by
      rw [div_eq_iff Complex.I_ne_zero]; linear_combination Complex.I_sq
    have hi2 : (1 : ℂ) / (-Complex.I) = Complex.I := by
      rw [div_eq_iff (neg_ne_zero.mpr Complex.I_ne_zero)]; linear_combination Complex.I_sq
    have hdiff : E / (((|α| : ℝ) : ℂ) * (-Complex.I * Real.sqrt (ρ * (Δ + ρ)))) -
        E / (((|α| : ℝ) : ℂ) * (Complex.I * Real.sqrt (ρ * (Δ + ρ)))) =
        (2 * Complex.I) * (E / S) := by
      calc E / (((|α| : ℝ) : ℂ) * (-Complex.I * Real.sqrt (ρ * (Δ + ρ)))) -
            E / (((|α| : ℝ) : ℂ) * (Complex.I * Real.sqrt (ρ * (Δ + ρ))))
        _ = (E / S) * ((1 : ℂ) / (-Complex.I) - (1 : ℂ) / Complex.I) := by dsimp [S]; ring
        _ = (2 * Complex.I) * (E / S) := by rw [hi1, hi2]; ring
    have hpi : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (2 * Complex.I) = 1 / (Real.pi : ℂ) := by
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne', Complex.I_ne_zero]
    calc (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (E / (((|α| : ℝ) : ℂ) * (-Complex.I * Real.sqrt (ρ * (Δ + ρ)))) -
            E / (((|α| : ℝ) : ℂ) * (Complex.I * Real.sqrt (ρ * (Δ + ρ)))))
      _ = ((1 / (2 * (Real.pi : ℂ) * Complex.I)) * (2 * Complex.I)) * (E / S) := by
            rw [hdiff]; ring
      _ = (1 / (Real.pi : ℂ)) * (((Real.exp (t₂ * w) * Real.exp (ρ * w) : ℝ) : ℂ) / S) := by
            rw [hpi, hexp]
      _ = ((((1 / (Real.pi * |α|)) * Real.exp (t₂ * w)) *
            (Real.exp (ρ * w) / Real.sqrt (ρ * (Δ + ρ))) : ℝ) : ℂ) := by
            dsimp [S]; push_cast; ring
  rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi hpt]
  have hreal : (∫ ρ in Ioi (0 : ℝ),
        ((((1 / (Real.pi * |α|)) * Real.exp (t₂ * w)) *
          (Real.exp (ρ * w) / Real.sqrt (ρ * (Δ + ρ))) : ℝ) : ℂ)) =
      ((∫ ρ in Ioi (0 : ℝ), ((1 / (Real.pi * |α|)) * Real.exp (t₂ * w)) *
          (Real.exp (ρ * w) / Real.sqrt (ρ * (Δ + ρ))) : ℝ) : ℂ) :=
    integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun ρ : ℝ ↦ ((1 / (Real.pi * |α|)) * Real.exp (t₂ * w)) *
        (Real.exp (ρ * w) / Real.sqrt (ρ * (Δ + ρ))))
  rw [hreal, integral_const_mul]
  exact congrArg Complex.ofReal (dimensionlessWorkPDF_eq_hankel_neg hα hw)

private lemma exp_I_mul_add_pi (θ : ℝ) :
    Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) = -Complex.exp (Complex.I * θ) := by
  push_cast; rw [mul_add, Complex.exp_add, show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I
    from mul_comm _ _, Complex.exp_pi_mul_I]; ring

private lemma exp_add_pi_mul_I (θ : ℝ) :
    Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) = -Complex.exp (θ * Complex.I) := by
  simpa [mul_comm Complex.I] using exp_I_mul_add_pi θ

/-- Small keyhole circle bound around $s = t_2$ of radius $0 < r \le \Delta / 2$: the arc integral
norm is $O(r^{1/2})$ (Eq. A12). -/
theorem norm_bromwich_right_keyhole_arc_le {α w r a b : ℝ} (hα : α ≠ 0) (hr0 : 0 < r)
    (hr : r ≤ deltaParam α / 2) (hab : a ≤ b) :
    ‖∫ θ in a..b, bromwichIntegrand α w (bromwichUpperRoot α + r * Complex.exp (Complex.I * θ)) *
        (r * Complex.I * Complex.exp (Complex.I * θ))‖ ≤
      ((b - a) * Real.exp (bromwichUpperRoot α * w + deltaParam α / 2 * |w|) /
        (|α| * Real.sqrt (deltaParam α / 2))) * r ^ (1 / 2 : ℝ) := by
  have hsum : (bromwichLowerRoot α : ℂ) + bromwichUpperRoot α = 1 := by
    exact_mod_cast bromwichLowerRoot_add_upperRoot α
  have hshift :
      (∫ θ in a..b,
          bromwichIntegrand α w (bromwichUpperRoot α + r * Complex.exp (Complex.I * θ)) *
            (r * Complex.I * Complex.exp (Complex.I * θ))) =
        -(Real.exp w : ℂ) *
          ∫ θ in (a + Real.pi)..(b + Real.pi),
            bromwichIntegrand α (-w) (bromwichLowerRoot α + r * Complex.exp (Complex.I * θ)) *
              (r * Complex.I * Complex.exp (Complex.I * θ)) := by
    rw [← intervalIntegral.integral_comp_add_right _ Real.pi, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have harg : (bromwichUpperRoot α : ℂ) + r * Complex.exp (Complex.I * θ) =
        1 - (bromwichLowerRoot α + r * Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ))) := by
      rw [exp_I_mul_add_pi]; linear_combination hsum
    rw [harg, bromwichIntegrand_one_sub, exp_I_mul_add_pi]; ring
  rw [hshift, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hle := norm_bromwich_keyhole_arc_le (w := -w) (a := a + Real.pi) (b := b + Real.pi)
    hα hr0 hr (by linarith)
  calc Real.exp w * ‖∫ θ in (a + Real.pi)..(b + Real.pi),
          bromwichIntegrand α (-w) (bromwichLowerRoot α + r * Complex.exp (Complex.I * θ)) *
            (r * Complex.I * Complex.exp (Complex.I * θ))‖
    _ ≤ Real.exp w * (((b + Real.pi - (a + Real.pi)) *
          Real.exp (bromwichLowerRoot α * (-w) + deltaParam α / 2 * |-w|) /
          (|α| * Real.sqrt (deltaParam α / 2))) * r ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = ((b - a) * Real.exp (bromwichUpperRoot α * w + deltaParam α / 2 * |w|) /
          (|α| * Real.sqrt (deltaParam α / 2))) * r ^ (1 / 2 : ℝ) := by
          have hexp : Real.exp w * Real.exp (bromwichLowerRoot α * (-w) + deltaParam α / 2 * |-w|) =
              Real.exp (bromwichUpperRoot α * w + deltaParam α / 2 * |w|) := by
            rw [← Real.exp_add, abs_neg]; congr 1
            linear_combination -w * bromwichLowerRoot_add_upperRoot α
          rw [show b + Real.pi - (a + Real.pi) = b - a by ring]
          calc Real.exp w * (((b - a) *
                Real.exp (bromwichLowerRoot α * (-w) + deltaParam α / 2 * |-w|) /
                (|α| * Real.sqrt (deltaParam α / 2))) * r ^ (1 / 2 : ℝ))
            _ = ((b - a) * (Real.exp w *
                  Real.exp (bromwichLowerRoot α * (-w) + deltaParam α / 2 * |-w|)) /
                  (|α| * Real.sqrt (deltaParam α / 2))) * r ^ (1 / 2 : ℝ) := by ring
            _ = _ := by rw [hexp]

/-- Vanishing of the small keyhole circle integral around $s = t_2$ as $r \to 0^+$. -/
theorem tendsto_bromwich_right_keyhole_arc_zero {α w a b : ℝ} (hα : α ≠ 0) (hab : a ≤ b) :
    Tendsto (fun r : ℝ ↦
        ∫ θ in a..b, bromwichIntegrand α w (bromwichUpperRoot α + r * Complex.exp (Complex.I * θ)) *
          (r * Complex.I * Complex.exp (Complex.I * θ)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set C : ℝ := (b - a) * Real.exp (bromwichUpperRoot α * w + deltaParam α / 2 * |w|) /
    (|α| * Real.sqrt (deltaParam α / 2))
  have hrpow : Tendsto (fun r : ℝ ↦ C * r ^ (1 / 2 : ℝ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hcont := Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simpa using ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrpow
  filter_upwards [Ioo_mem_nhdsGT (half_pos (deltaParam_pos α))] with r hr
  exact norm_bromwich_right_keyhole_arc_le hα hr.1 hr.2.le hab

/-- Large right semicircle bound for $w < 0$ and large radius $R$: exponential decay gives an
$O(1/R)$ bound uniformly in the branch-cut cutout $\delta \in (0, \pi / 2]$ (Eq. A12). -/
theorem norm_bromwich_right_semicircle_le {α w γ R δ : ℝ} (hα : α ≠ 0) (hw : w < 0)
    (hR : 2 * max |γ - bromwichLowerRoot α| |bromwichUpperRoot α - γ| < R)
    (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi / 2) :
    ‖(∫ θ in (-Real.pi / 2)..(-δ),
          bromwichIntegrand α w (γ + R * Complex.exp (Complex.I * θ)) *
            (R * Complex.I * Complex.exp (Complex.I * θ))) +
        (∫ θ in δ..(Real.pi / 2),
          bromwichIntegrand α w (γ + R * Complex.exp (Complex.I * θ)) *
            (R * Complex.I * Complex.exp (Complex.I * θ)))‖ ≤
      (2 * Real.exp (γ * w) / |α|) * (Real.pi / (R * (-w))) := by
  let f : ℝ → ℂ := fun θ ↦
    bromwichIntegrand α w (γ + R * Complex.exp (Complex.I * θ)) *
      (R * Complex.I * Complex.exp (Complex.I * θ))
  let g : ℝ → ℂ := fun θ ↦
    bromwichIntegrand α (-w) (((1 - γ : ℝ) : ℂ) + R * Complex.exp (Complex.I * θ)) *
      (R * Complex.I * Complex.exp (Complex.I * θ))
  have hpt : ∀ θ : ℝ, f θ = -(Real.exp w : ℂ) * g (θ + Real.pi) := fun θ ↦ by
    dsimp [f, g]
    have harg : (γ : ℂ) + R * Complex.exp (Complex.I * θ) =
        1 - (((1 - γ : ℝ) : ℂ) + R * Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ))) := by
      rw [exp_I_mul_add_pi]; push_cast; ring
    rw [harg, bromwichIntegrand_one_sub, exp_I_mul_add_pi]; ring
  have hshift1 : ∫ θ in (-Real.pi / 2)..(-δ), f θ =
      -(Real.exp w : ℂ) * ∫ θ in (Real.pi / 2)..(Real.pi - δ), g θ := by
    have hc := intervalIntegral.integral_comp_add_right g Real.pi (a := -Real.pi / 2) (b := -δ)
    rw [show -Real.pi / 2 + Real.pi = Real.pi / 2 by ring,
      show -δ + Real.pi = Real.pi - δ by ring] at hc
    calc ∫ θ in (-Real.pi / 2)..(-δ), f θ
      _ = ∫ θ in (-Real.pi / 2)..(-δ), -(Real.exp w : ℂ) * g (θ + Real.pi) :=
            intervalIntegral.integral_congr fun θ _ ↦ hpt θ
      _ = -(Real.exp w : ℂ) * ∫ θ in (-Real.pi / 2)..(-δ), g (θ + Real.pi) :=
            intervalIntegral.integral_const_mul _ _
      _ = -(Real.exp w : ℂ) * ∫ θ in (Real.pi / 2)..(Real.pi - δ), g θ := by rw [hc]
  have hshift2 : ∫ θ in δ..(Real.pi / 2), f θ =
      -(Real.exp w : ℂ) * ∫ θ in (Real.pi + δ)..(3 * Real.pi / 2), g θ := by
    have hc := intervalIntegral.integral_comp_add_right g Real.pi (a := δ) (b := Real.pi / 2)
    rw [show δ + Real.pi = Real.pi + δ by ring,
      show Real.pi / 2 + Real.pi = 3 * Real.pi / 2 by ring] at hc
    calc ∫ θ in δ..(Real.pi / 2), f θ
      _ = ∫ θ in δ..(Real.pi / 2), -(Real.exp w : ℂ) * g (θ + Real.pi) :=
            intervalIntegral.integral_congr fun θ _ ↦ hpt θ
      _ = -(Real.exp w : ℂ) * ∫ θ in δ..(Real.pi / 2), g (θ + Real.pi) :=
            intervalIntegral.integral_const_mul _ _
      _ = -(Real.exp w : ℂ) * ∫ θ in (Real.pi + δ)..(3 * Real.pi / 2), g θ := by rw [hc]
  have hmax : 2 * max |(1 - γ) - bromwichLowerRoot α| |bromwichUpperRoot α - (1 - γ)| < R := by
    have hsum := bromwichLowerRoot_add_upperRoot α
    have heq1 : |(1 - γ) - bromwichLowerRoot α| = |bromwichUpperRoot α - γ| := by
      congr 1; linear_combination -hsum
    have heq2 : |bromwichUpperRoot α - (1 - γ)| = |γ - bromwichLowerRoot α| := by
      congr 1; linear_combination hsum
    rw [heq1, heq2, max_comm]; exact hR
  have hleft := norm_bromwich_left_semicircle_le (γ := 1 - γ) hα (neg_pos.mpr hw) hmax hδ0 hδ
  change ‖(∫ θ in (-Real.pi / 2)..(-δ), f θ) + ∫ θ in δ..(Real.pi / 2), f θ‖ ≤ _
  rw [hshift1, hshift2, ← mul_add, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp w * ‖(∫ θ in (Real.pi / 2)..(Real.pi - δ), g θ) +
          ∫ θ in (Real.pi + δ)..(3 * Real.pi / 2), g θ‖
    _ ≤ Real.exp w * ((2 * Real.exp ((1 - γ) * (-w)) / |α|) * (Real.pi / (R * (-w)))) :=
          mul_le_mul_of_nonneg_left hleft (Real.exp_pos _).le
    _ = (2 * Real.exp (γ * w) / |α|) * (Real.pi / (R * (-w))) := by
          have hexp : Real.exp w * Real.exp ((1 - γ) * (-w)) = Real.exp (γ * w) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp w * ((2 * Real.exp ((1 - γ) * (-w)) / |α|) * (Real.pi / (R * (-w))))
            _ = (2 * (Real.exp w * Real.exp ((1 - γ) * (-w))) / |α|) *
                  (Real.pi / (R * (-w))) := by ring
            _ = _ := by rw [hexp]

/-- Vanishing of the large right semicircle integral as $R \to \infty$ for $w < 0$ (Eq. A12). -/
theorem tendsto_bromwich_right_semicircle_zero {α w γ δ : ℝ} (hα : α ≠ 0) (hw : w < 0)
    (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi / 2) :
    Tendsto (fun R : ℝ ↦
        (∫ θ in (-Real.pi / 2)..(-δ),
            bromwichIntegrand α w (γ + R * Complex.exp (Complex.I * θ)) *
              (R * Complex.I * Complex.exp (Complex.I * θ))) +
          (∫ θ in δ..(Real.pi / 2),
            bromwichIntegrand α w (γ + R * Complex.exp (Complex.I * θ)) *
              (R * Complex.I * Complex.exp (Complex.I * θ))))
      atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]; set C : ℝ := 2 * Real.exp (γ * w) / |α|
  have hlim : Tendsto (fun R : ℝ ↦ C * (Real.pi / (R * (-w)))) atTop (nhds 0) := by
    have hdiv : Tendsto (fun R : ℝ ↦ Real.pi / (R * (-w))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const (neg_pos.mpr hw))
    simpa using hdiv.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  set R₀ : ℝ := 2 * max |γ - bromwichLowerRoot α| |bromwichUpperRoot α - γ|
  filter_upwards [eventually_gt_atTop R₀] with R hR
  exact norm_bromwich_right_semicircle_le hα hw hR hδ0 hδ

/-- **Right-half-plane Cauchy–Goursat contour theorem** in $\mathbb{C} \setminus [t_2, \infty)$:
on both the upper-right sector $[r, R] \times [\delta, \pi/2]$ and lower-right sector
$[r, R] \times [-\pi/2, -\delta]$ around $t_2$, the closed boundary integral vanishes identically
(Eq. A12). -/
theorem bromwich_right_keyhole_contour_integral_eq_zero {α w r R δ : ℝ} (hα : α ≠ 0)
    (hr : 0 < r) (hrR : r ≤ R) (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) :
    let t₂ : ℂ := bromwichUpperRoot α
    ((∫ ρ : ℝ in r..R,
          bromwichIntegrand α w (t₂ + ρ * Complex.exp ((δ : ℂ) * Complex.I)) *
            Complex.exp ((δ : ℂ) * Complex.I)) -
      (∫ ρ : ℝ in r..R,
          bromwichIntegrand α w (t₂ + ρ * Complex.exp ((Real.pi / 2 : ℝ) * Complex.I)) *
            Complex.exp ((Real.pi / 2 : ℝ) * Complex.I)) +
      Complex.I • (∫ θ : ℝ in δ..(Real.pi / 2),
          bromwichIntegrand α w (t₂ + R * Complex.exp (θ * Complex.I)) *
            (R * Complex.exp (θ * Complex.I))) -
      Complex.I • (∫ θ : ℝ in δ..(Real.pi / 2),
          bromwichIntegrand α w (t₂ + r * Complex.exp (θ * Complex.I)) *
            (r * Complex.exp (θ * Complex.I)))) +
    ((∫ ρ : ℝ in r..R,
          bromwichIntegrand α w (t₂ + ρ * Complex.exp ((-Real.pi / 2 : ℝ) * Complex.I)) *
            Complex.exp ((-Real.pi / 2 : ℝ) * Complex.I)) -
      (∫ ρ : ℝ in r..R,
          bromwichIntegrand α w (t₂ + ρ * Complex.exp ((-δ : ℂ) * Complex.I)) *
            Complex.exp ((-δ : ℂ) * Complex.I)) +
      Complex.I • (∫ θ : ℝ in (-Real.pi / 2)..(-δ),
          bromwichIntegrand α w (t₂ + R * Complex.exp (θ * Complex.I)) *
            (R * Complex.exp (θ * Complex.I))) -
      Complex.I • (∫ θ : ℝ in (-Real.pi / 2)..(-δ),
          bromwichIntegrand α w (t₂ + r * Complex.exp (θ * Complex.I)) *
            (r * Complex.exp (θ * Complex.I)))) = 0 := by
  intro t₂
  set t₁ : ℂ := (bromwichLowerRoot α : ℂ)
  have hsum : t₁ + t₂ = 1 := by dsimp [t₁, t₂]; exact_mod_cast bromwichLowerRoot_add_upperRoot α
  have hpt_sub : ∀ (ρ φ : ℝ),
      bromwichIntegrand α w (t₂ + ρ * Complex.exp (((φ - Real.pi : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((φ - Real.pi : ℝ) : ℂ) * Complex.I) =
        -(Real.exp w : ℂ) *
          (bromwichIntegrand α (-w) (t₁ + ρ * Complex.exp ((φ : ℂ) * Complex.I)) *
            Complex.exp ((φ : ℂ) * Complex.I)) := fun ρ φ ↦ by
    have hexp : Complex.exp (((φ - Real.pi : ℝ) : ℂ) * Complex.I) =
        -Complex.exp ((φ : ℂ) * Complex.I) := by
      have h := exp_add_pi_mul_I (φ - Real.pi)
      rw [show φ - Real.pi + Real.pi = φ by ring] at h
      linear_combination h
    rw [hexp]
    have harg : t₂ + ρ * -Complex.exp ((φ : ℂ) * Complex.I) =
        1 - (t₁ + ρ * Complex.exp ((φ : ℂ) * Complex.I)) := by linear_combination hsum
    rw [harg, bromwichIntegrand_one_sub]; ring
  have hpt_add : ∀ (ρ φ : ℝ),
      bromwichIntegrand α w (t₂ + ρ * Complex.exp (((φ + Real.pi : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((φ + Real.pi : ℝ) : ℂ) * Complex.I) =
        -(Real.exp w : ℂ) *
          (bromwichIntegrand α (-w) (t₁ + ρ * Complex.exp ((φ : ℂ) * Complex.I)) *
            Complex.exp ((φ : ℂ) * Complex.I)) := fun ρ φ ↦ by
    rw [exp_add_pi_mul_I]
    have harg : t₂ + ρ * -Complex.exp ((φ : ℂ) * Complex.I) =
        1 - (t₁ + ρ * Complex.exp ((φ : ℂ) * Complex.I)) := by linear_combination hsum
    rw [harg, bromwichIntegrand_one_sub]; ring
  have hrad_add : ∀ {θ φ : ℝ}, φ + Real.pi = θ →
      (∫ ρ : ℝ in r..R,
          bromwichIntegrand α w (t₂ + ρ * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp ((θ : ℂ) * Complex.I)) =
        -(Real.exp w : ℂ) * ∫ ρ : ℝ in r..R,
          bromwichIntegrand α (-w) (t₁ + ρ * Complex.exp ((φ : ℂ) * Complex.I)) *
            Complex.exp ((φ : ℂ) * Complex.I) := by
    intro θ φ hθ; subst hθ; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
    simpa [Complex.ofReal_add] using hpt_add ρ φ
  have hrad_sub : ∀ {θ φ : ℝ}, φ - Real.pi = θ →
      (∫ ρ : ℝ in r..R,
          bromwichIntegrand α w (t₂ + ρ * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp ((θ : ℂ) * Complex.I)) =
        -(Real.exp w : ℂ) * ∫ ρ : ℝ in r..R,
          bromwichIntegrand α (-w) (t₁ + ρ * Complex.exp ((φ : ℂ) * Complex.I)) *
            Complex.exp ((φ : ℂ) * Complex.I) := by
    intro θ φ hθ; subst hθ; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
    simpa [Complex.ofReal_sub] using hpt_sub ρ φ
  have harc_add : ∀ (ρ : ℝ),
      (∫ θ : ℝ in δ..(Real.pi / 2),
          bromwichIntegrand α w (t₂ + ρ * Complex.exp (θ * Complex.I)) *
            (ρ * Complex.exp (θ * Complex.I))) =
        -(Real.exp w : ℂ) * ∫ φ : ℝ in (-Real.pi + δ)..(-Real.pi / 2),
          bromwichIntegrand α (-w) (t₁ + ρ * Complex.exp (φ * Complex.I)) *
            (ρ * Complex.exp (φ * Complex.I)) := fun ρ ↦ by
    have hc := intervalIntegral.integral_comp_add_right
      (fun θ : ℝ ↦ bromwichIntegrand α w (t₂ + ρ * Complex.exp (θ * Complex.I)) *
        (ρ * Complex.exp (θ * Complex.I))) Real.pi (a := -Real.pi + δ) (b := -Real.pi / 2)
    rw [show -Real.pi + δ + Real.pi = δ by ring,
      show -Real.pi / 2 + Real.pi = Real.pi / 2 by ring] at hc
    rw [← hc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    calc bromwichIntegrand α w (t₂ + ρ * Complex.exp (((φ + Real.pi : ℝ) : ℂ) * Complex.I)) *
            (ρ * Complex.exp (((φ + Real.pi : ℝ) : ℂ) * Complex.I))
      _ = (ρ : ℂ) * (bromwichIntegrand α w
            (t₂ + ρ * Complex.exp (((φ + Real.pi : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((φ + Real.pi : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
      _ = -(Real.exp w : ℂ) * (bromwichIntegrand α (-w)
            (t₁ + ρ * Complex.exp ((φ : ℂ) * Complex.I)) *
              (ρ * Complex.exp ((φ : ℂ) * Complex.I))) := by rw [hpt_add ρ φ]; ring
  have harc_sub : ∀ (ρ : ℝ),
      (∫ θ : ℝ in (-Real.pi / 2)..(-δ),
          bromwichIntegrand α w (t₂ + ρ * Complex.exp (θ * Complex.I)) *
            (ρ * Complex.exp (θ * Complex.I))) =
        -(Real.exp w : ℂ) * ∫ φ : ℝ in (Real.pi / 2)..(Real.pi - δ),
          bromwichIntegrand α (-w) (t₁ + ρ * Complex.exp (φ * Complex.I)) *
            (ρ * Complex.exp (φ * Complex.I)) := fun ρ ↦ by
    have hc := intervalIntegral.integral_comp_sub_right
      (fun θ : ℝ ↦ bromwichIntegrand α w (t₂ + ρ * Complex.exp (θ * Complex.I)) *
        (ρ * Complex.exp (θ * Complex.I))) Real.pi (a := Real.pi / 2) (b := Real.pi - δ)
    rw [show Real.pi / 2 - Real.pi = -Real.pi / 2 by ring,
      show Real.pi - δ - Real.pi = -δ by ring] at hc
    rw [← hc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    calc bromwichIntegrand α w (t₂ + ρ * Complex.exp (((φ - Real.pi : ℝ) : ℂ) * Complex.I)) *
            (ρ * Complex.exp (((φ - Real.pi : ℝ) : ℂ) * Complex.I))
      _ = (ρ : ℂ) * (bromwichIntegrand α w
            (t₂ + ρ * Complex.exp (((φ - Real.pi : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((φ - Real.pi : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
      _ = -(Real.exp w : ℂ) * (bromwichIntegrand α (-w)
            (t₁ + ρ * Complex.exp ((φ : ℂ) * Complex.I)) *
              (ρ * Complex.exp ((φ : ℂ) * Complex.I))) := by rw [hpt_sub ρ φ]; ring
  have hr1 := hrad_add (θ := δ) (φ := -Real.pi + δ) (by ring)
  have hr2 := hrad_add (θ := Real.pi / 2) (φ := -Real.pi / 2) (by ring)
  have hr3 := hrad_sub (θ := -Real.pi / 2) (φ := Real.pi / 2) (by ring)
  have hr4 := hrad_sub (θ := -δ) (φ := Real.pi - δ) (by ring)
  simp only [Complex.ofReal_add, Complex.ofReal_neg] at hr1
  simp only [Complex.ofReal_sub, Complex.ofReal_neg] at hr4
  rw [hr1, hr2, hr3, hr4, harc_add R, harc_add r, harc_sub R, harc_sub r]
  have h_left := bromwich_keyhole_contour_integral_eq_zero (w := -w) hα hr hrR hδ0 hδ
  dsimp only at h_left
  linear_combination -(Real.exp w : ℂ) * h_left

end

end Papers.arxiv_2402_12124
