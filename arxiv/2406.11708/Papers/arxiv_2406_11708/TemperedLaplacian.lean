module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Hu, Kenji Kawaguchi, Zhongqiang
   Zhang, George Em Karniadakis, "Tackling the Curse of Dimensionality in Fractional and
   Tempered Fractional PDEs with Physics-Informed Neural Networks", arXiv:2406.11708,
   https://arxiv.org/abs/2406.11708, DOI: https://doi.org/10.1016/j.cma.2024.117448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Tempered and Standard Fractional Laplacians: Definitions, Principal Value, and Constants

This module formalizes the pointwise spatial fractional and tempered fractional Laplacian
operators, normalizing-constant comparison, local `C²` integrability, Cauchy principal value
convergence, and the ball/exterior decomposition from Zheyuan Hu, Kenji Kawaguchi, Zhongqiang
Zhang, and George Em Karniadakis, *Tackling the Curse of Dimensionality in Fractional and Tempered
Fractional PDEs with Physics-Informed Neural Networks* (`arXiv:2406.11708v1`).

The spherical Beta/Gamma Monte Carlo expectation representations, support-diameter exterior
collapse, and Appendix B.2 rescaling theorems live in `Papers.arxiv-2406.11708.PolarExpectations`
(which imports this module).

## Main declarations

* `Papers.arxiv_2406_11708.fracLaplacianConst`,
  `Papers.arxiv_2406_11708.temperedFracLaplacianConst`,
  `Papers.arxiv_2406_11708.fracLaplacianConst_eq_fractionalKernelConst`,
  `Papers.arxiv_2406_11708.fracLaplacianConst_pos`,
  `Papers.arxiv_2406_11708.temperedFracLaplacianConst_pos`,
  `Papers.arxiv_2406_11708.temperedFracLaplacianConst_div_fracLaplacianConst`,
  `Papers.arxiv_2406_11708.temperedFracLaplacianConst_lt_fracLaplacianConst`,
  `Papers.arxiv_2406_11708.temperedFracLaplacianConst_ne_fracLaplacianConst`.
* `Papers.arxiv_2406_11708.secondDiff`, `Papers.arxiv_2406_11708.temperedSingularIntegral`,
  `Papers.arxiv_2406_11708.temperedFracLaplacian`, `Papers.arxiv_2406_11708.fracLaplacian`,
  `Papers.arxiv_2406_11708.fracLaplacian_eq_fracLaplacianPointwise`,
  `Papers.arxiv_2406_11708.temperedFracLaplacian_zero_ne_fracLaplacian`.
* `Papers.arxiv_2406_11708.exists_secondDiff_bound_of_contDiffAt`,
  `Papers.arxiv_2406_11708.integrable_secondDiff_tempered`,
  `Papers.arxiv_2406_11708.tendsto_principalValue_tempered`.
* `Papers.arxiv_2406_11708.ballSingularIntegral`,
  `Papers.arxiv_2406_11708.extSingularIntegral`,
  `Papers.arxiv_2406_11708.extSingularIntegral_eq_half_integral_secondDiff`,
  `Papers.arxiv_2406_11708.temperedSingularIntegral_zero_eq_ball_add_ext`,
  `Papers.arxiv_2406_11708.fracLaplacian_eq_const_mul_ball_add_ext`,
  `Papers.arxiv_2406_11708.truncatedTemperedSingularIntegral`.

## Source correspondence

`0_main_tfPINN.tex` (`arXiv:2406.11708v1`):
* `\label{eq:fractional-laplacian-tempered}` (lines 180–185): `temperedFracLaplacianConst`,
  `temperedSingularIntegral`, `temperedFracLaplacian`, `tendsto_principalValue_tempered`.
* `\label{eq:fractional-laplacian}` and Eq. (12) (lines 275–285): `fracLaplacianConst`,
  `fracLaplacian`, `ballSingularIntegral`, `extSingularIntegral`,
  `fracLaplacian_eq_const_mul_ball_add_ext`.
* Line 339: `truncatedTemperedSingularIntegral`.

## Formalization Notes

* Line 185 of `0_main_tfPINN.tex` (`arXiv:2406.11708v1`) remarks that at `λ = 0` the tempered
  fractional Laplacian defined with `C_{d, α, λ} = Γ(d / 2) / (2 π^{d / 2} |Γ(-α)|)` reduces to
  the fractional Laplacian defined with `C_{d, α} = 2^α Γ((d + α) / 2) / (π^{d / 2} |Γ(-α / 2)|)`.
  While the singular integral kernel at `λ = 0` coincides with the standard hypersingular integral,
  the two normalizing constants adopt different conventions (cancelling `|S^{d - 1}| = 2 π^{d / 2} /
  Γ(d / 2)` along rays versus the isotropic Fourier symbol `|ξ|^α`), satisfying `C_{d, α, λ} <
  C_{d, α}` for all `d ≥ 1` and `0 < α < 2` (with `C_{d, 1, λ} = 0` at `α = 1`). This discrepancy
  is quantified in `temperedFracLaplacianConst_div_fracLaplacianConst`,
  `temperedFracLaplacianConst_lt_fracLaplacianConst`, and
  `temperedFracLaplacian_zero_ne_fracLaplacian`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_11708

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### 1. Normalizing Constants and Ratio Identity -/

section Constants

/-- Normalizing constant `2^α Γ((d + α) / 2) / (π^{d / 2} |Γ(-α / 2)|)` of `(-Δ)^{α / 2}`. -/
def fracLaplacianConst (d : ℕ) (α : ℝ) : ℝ :=
  (2 : ℝ) ^ α * Real.Gamma (((d : ℝ) + α) / 2) /
    (Real.pi ^ ((d : ℝ) / 2) * |Real.Gamma (-α / 2)|)

lemma fracLaplacianConst_def (d : ℕ) (α : ℝ) :
    fracLaplacianConst d α = (2 : ℝ) ^ α * Real.Gamma (((d : ℝ) + α) / 2) /
      (Real.pi ^ ((d : ℝ) / 2) * |Real.Gamma (-α / 2)|) := by rfl

@[simp, grind =]
lemma fracLaplacianConst_zero_right (d : ℕ) : fracLaplacianConst d 0 = 0 := by
  simp [fracLaplacianConst_def]

/-- Normalizing constant `Γ(d / 2) / (2 π^{d / 2} |Γ(-α)|)` of `(-Δ_λ)^{α / 2}`. -/
def temperedFracLaplacianConst (d : ℕ) (α : ℝ) : ℝ :=
  Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2) * |Real.Gamma (-α)|)

lemma temperedFracLaplacianConst_def (d : ℕ) (α : ℝ) :
    temperedFracLaplacianConst d α =
      Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2) * |Real.Gamma (-α)|) := by rfl

@[simp, grind =]
lemma temperedFracLaplacianConst_zero_left (α : ℝ) : temperedFracLaplacianConst 0 α = 0 := by
  simp [temperedFracLaplacianConst_def]

@[simp, grind =]
lemma temperedFracLaplacianConst_zero_right (d : ℕ) : temperedFracLaplacianConst d 0 = 0 := by
  simp [temperedFracLaplacianConst_def]

@[simp, grind =]
lemma temperedFracLaplacianConst_one_right (d : ℕ) : temperedFracLaplacianConst d 1 = 0 := by
  rw [temperedFracLaplacianConst_def, show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num,
    Real.Gamma_neg_nat_eq_zero]
  simp

/-- On `0 < α < 2`, `fracLaplacianConst d α` equals `MeasureTheory.fractionalKernelConst d α`. -/
theorem fracLaplacianConst_eq_fractionalKernelConst {α : ℝ} (d : ℕ)
    (hα0 : 0 < α) (hα2 : α < 2) :
    fracLaplacianConst d α = MeasureTheory.fractionalKernelConst d α := by
  rw [fracLaplacianConst_def, MeasureTheory.fractionalKernelConst_def]
  have hstep : Real.Gamma (1 - α / 2) = (-α / 2) * Real.Gamma (-α / 2) := by
    rw [show (1 : ℝ) - α / 2 = -α / 2 + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hpos1 : 0 < Real.Gamma (1 - α / 2) := Real.Gamma_pos_of_pos (by linarith)
  have habs : |Real.Gamma (-α / 2)| = 2 * Real.Gamma (1 - α / 2) / α := by
    rw [abs_of_neg (by nlinarith), hstep]; field_simp
  have hpow : (2 : ℝ) ^ α = 2 * (2 : ℝ) ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring]
    rw [Real.rpow_add two_pos, Real.rpow_one]
  have hpi : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  rw [habs, hpow]; field_simp

/-- For every `d : ℕ` and `0 < α < 2`, `fracLaplacianConst d α` is strictly positive. -/
theorem fracLaplacianConst_pos (d : ℕ) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < fracLaplacianConst d α :=
  fracLaplacianConst_eq_fractionalKernelConst d hα0 hα2 ▸
    MeasureTheory.fractionalKernelConst_pos d hα0 hα2

private lemma gamma_neg_ne_zero_of_Ioo {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) :
    Real.Gamma (-α) ≠ 0 := by
  refine Real.Gamma_ne_zero fun m hm ↦ ?_
  rcases m with _ | _ | m
  · push_cast at hm; linarith
  · exact hα1 (by push_cast at hm; linarith)
  · have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
    linarith

/-- For `1 ≤ d`, `0 < α < 2`, and `α ≠ 1`, `temperedFracLaplacianConst d α` is strictly positive. -/
theorem temperedFracLaplacianConst_pos {d : ℕ} {α : ℝ} (hd : 1 ≤ d)
    (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) :
    0 < temperedFracLaplacianConst d α := by
  rw [temperedFracLaplacianConst_def]
  have hΓd : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpi : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hΓα : 0 < |Real.Gamma (-α)| := abs_pos.mpr (gamma_neg_ne_zero_of_Ioo hα0 hα2 hα1)
  positivity

/-- Exact ratio between `temperedFracLaplacianConst d α` and `fracLaplacianConst d α` for `1 ≤ d`,
`0 < α < 2`, and `α ≠ 1`. -/
theorem temperedFracLaplacianConst_div_fracLaplacianConst {d : ℕ} {α : ℝ} (hd : 1 ≤ d)
    (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) :
    temperedFracLaplacianConst d α / fracLaplacianConst d α =
      Real.Gamma ((d : ℝ) / 2) * |Real.cos (Real.pi * α / 2)| * Real.Gamma ((α + 1) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + α) / 2)) := by
  have hΓd_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hdup := Real.Gamma_mul_Gamma_add_half (-α / 2)
  rw [show 2 * (-α / 2) = -α by ring, sub_neg_eq_add, show -α / 2 + 1 / 2 = (1 - α) / 2 by ring]
    at hdup
  have hdup_abs : |Real.Gamma (-α / 2)| * |Real.Gamma ((1 - α) / 2)| =
      2 * (2 : ℝ) ^ α * Real.sqrt Real.pi * |Real.Gamma (-α)| := by
    have h := congrArg abs hdup
    rw [abs_mul, abs_mul, abs_mul, Real.rpow_add two_pos 1 α, Real.rpow_one, abs_mul,
      abs_of_pos (by positivity : 0 < (2 : ℝ)), abs_of_pos (Real.rpow_pos_of_pos two_pos α),
      abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)] at h
    linarith
  have hrefl := Real.Gamma_mul_Gamma_one_sub ((1 - α) / 2)
  rw [show 1 - (1 - α) / 2 = (α + 1) / 2 by ring,
    show Real.pi * ((1 - α) / 2) = Real.pi / 2 - Real.pi * α / 2 by ring,
    Real.sin_pi_div_two_sub] at hrefl
  have hΓ_pos : 0 < Real.Gamma ((α + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ_neg_ne : |Real.Gamma (-α)| ≠ 0 := abs_ne_zero.mpr (gamma_neg_ne_zero_of_Ioo hα0 hα2 hα1)
  have hΓ1_ne : |Real.Gamma ((1 - α) / 2)| ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hdup_abs
    exact hΓ_neg_ne ((mul_eq_zero.mp hdup_abs.symm).resolve_left (by positivity))
  have hcos_ne : |Real.cos (Real.pi * α / 2)| ≠ 0 := fun hc0 ↦ by
    rw [abs_eq_zero.mp hc0, div_zero] at hrefl
    exact hΓ1_ne (abs_eq_zero.mpr ((mul_eq_zero.mp hrefl).resolve_right hΓ_pos.ne'))
  have hrefl_abs : |Real.Gamma ((1 - α) / 2)| * Real.Gamma ((α + 1) / 2) =
      Real.pi / |Real.cos (Real.pi * α / 2)| := by
    have h := congrArg abs hrefl
    rwa [abs_mul, abs_of_pos hΓ_pos, abs_div, abs_of_pos Real.pi_pos] at h
  have hpi_ne : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hΓda_pos : 0 < Real.Gamma (((d : ℝ) + α) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hkey : |Real.Gamma (-α / 2)| / (2 * (2 : ℝ) ^ α * |Real.Gamma (-α)|) =
      |Real.cos (Real.pi * α / 2)| * Real.Gamma ((α + 1) / 2) / Real.sqrt Real.pi := by
    rw [div_eq_div_iff (mul_ne_zero (by positivity) hΓ_neg_ne) hsqrt_pi_pos.ne']
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    have hrefl' : |Real.Gamma ((1 - α) / 2)| *
        (|Real.cos (Real.pi * α / 2)| * Real.Gamma ((α + 1) / 2)) = Real.pi := by
      have h := congrArg (· * |Real.cos (Real.pi * α / 2)|) hrefl_abs
      rw [div_mul_cancel₀ _ hcos_ne] at h; linarith
    apply mul_left_cancel₀ hΓ1_ne
    calc |Real.Gamma ((1 - α) / 2)| * (|Real.Gamma (-α / 2)| * Real.sqrt Real.pi)
        = (|Real.Gamma (-α / 2)| * |Real.Gamma ((1 - α) / 2)|) * Real.sqrt Real.pi := by ring
      _ = 2 * (2 : ℝ) ^ α * |Real.Gamma (-α)| * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by
          rw [hdup_abs]; ring
      _ = 2 * (2 : ℝ) ^ α * |Real.Gamma (-α)| * Real.pi := by rw [hsq]
      _ = |Real.Gamma ((1 - α) / 2)| *
          (|Real.cos (Real.pi * α / 2)| * Real.Gamma ((α + 1) / 2) *
            (2 * (2 : ℝ) ^ α * |Real.Gamma (-α)|)) := by
          linear_combination -2 * (2 : ℝ) ^ α * |Real.Gamma (-α)| * hrefl'
  apply mul_left_cancel₀ hΓd_ne
  rw [temperedFracLaplacianConst_def, fracLaplacianConst_def]
  have hfrac :
      Real.Gamma ((d : ℝ) / 2) *
        (Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2) * |Real.Gamma (-α)|) /
          ((2 : ℝ) ^ α * Real.Gamma (((d : ℝ) + α) / 2) /
            (Real.pi ^ ((d : ℝ) / 2) * |Real.Gamma (-α / 2)|))) =
      (Real.Gamma ((d : ℝ) / 2) ^ 2 / Real.Gamma (((d : ℝ) + α) / 2)) *
        (|Real.Gamma (-α / 2)| / (2 * (2 : ℝ) ^ α * |Real.Gamma (-α)|)) := by field_simp
  rw [hfrac, hkey]; ring

private lemma gamma_ratio_le_one {d : ℕ} {α : ℝ} (hd : 1 ≤ d) (hα0 : 0 < α) :
    Real.Gamma ((d : ℝ) / 2) * Real.Gamma ((α + 1) / 2) /
      (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + α) / 2)) ≤ 1 := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · rw [Nat.cast_one, Real.Gamma_one_half_eq, show (1 + α) / 2 = (α + 1) / 2 by ring,
      div_self (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by linarith))).ne']
  · have hb : 0 < ((d : ℝ) - 1) / 2 := by
      have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    have ha1 : 0 < (α + 1) / 2 := by linarith
    have ha2 : 0 < (1 : ℝ) / 2 := by norm_num
    have hbeta_le : ProbabilityTheory.beta ((α + 1) / 2) (((d : ℝ) - 1) / 2) ≤
        ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2) := by
      rw [← TauCeti.integral_rpow_mul_one_sub_rpow ha1 hb,
        ← TauCeti.integral_rpow_mul_one_sub_rpow ha2 hb,
        intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_on
        (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha1, hb⟩)
        (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha2, hb⟩)
        measurableSet_Ioo fun t ht ↦ mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith))
          (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
    rw [ProbabilityTheory.beta, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
      show (α + 1) / 2 + ((d : ℝ) - 1) / 2 = ((d : ℝ) + α) / 2 by ring,
      show (1 : ℝ) / 2 + ((d : ℝ) - 1) / 2 = (d : ℝ) / 2 by ring] at hbeta_le
    have hΓb_pos : 0 < Real.Gamma (((d : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos hb
    have hΓd_pos : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hΓda_pos : 0 < Real.Gamma (((d : ℝ) + α) / 2) := Real.Gamma_pos_of_pos (by positivity)
    rw [div_le_one (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hΓda_pos)]
    rw [div_le_div_iff₀ hΓda_pos hΓd_pos] at hbeta_le
    nlinarith

/-- For every `1 ≤ d` and `0 < α < 2`, `temperedFracLaplacianConst d α` is strictly smaller than
`fracLaplacianConst d α`. -/
theorem temperedFracLaplacianConst_lt_fracLaplacianConst {d : ℕ} {α : ℝ} (hd : 1 ≤ d)
    (hα0 : 0 < α) (hα2 : α < 2) :
    temperedFracLaplacianConst d α < fracLaplacianConst d α := by
  have hpos : 0 < fracLaplacianConst d α := fracLaplacianConst_pos d hα0 hα2
  by_cases hα1 : α = 1
  · subst hα1; simpa using hpos
  · rw [← div_lt_one hpos, temperedFracLaplacianConst_div_fracLaplacianConst hd hα0 hα2 hα1]
    have hθ0 : 0 < Real.pi * α / 2 := by positivity
    have hθpi : Real.pi * α / 2 < Real.pi := by
      calc Real.pi * α / 2 < Real.pi * 2 / 2 := by gcongr
        _ = Real.pi := by ring
    have habs_cos : |Real.cos (Real.pi * α / 2)| < 1 := abs_lt.mpr
      ⟨by simpa only [Real.cos_pi] using Real.strictAntiOn_cos ⟨hθ0.le, hθpi.le⟩
            (right_mem_Icc.mpr Real.pi_pos.le) hθpi,
       by simpa only [Real.cos_zero] using Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
            ⟨hθ0.le, hθpi.le⟩ hθ0⟩
    have hratio_le := gamma_ratio_le_one hd hα0
    have hratio_pos : 0 < Real.Gamma ((d : ℝ) / 2) * Real.Gamma ((α + 1) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + α) / 2)) :=
      div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity))
          (Real.Gamma_pos_of_pos (by linarith)))
        (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by positivity)))
    calc Real.Gamma ((d : ℝ) / 2) * |Real.cos (Real.pi * α / 2)| * Real.Gamma ((α + 1) / 2) /
          (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + α) / 2))
        = |Real.cos (Real.pi * α / 2)| *
            (Real.Gamma ((d : ℝ) / 2) * Real.Gamma ((α + 1) / 2) /
              (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + α) / 2))) := by ring
      _ < 1 * (Real.Gamma ((d : ℝ) / 2) * Real.Gamma ((α + 1) / 2) /
            (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + α) / 2))) :=
          mul_lt_mul_of_pos_right habs_cos hratio_pos
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1

/-- For every `1 ≤ d` and `0 < α < 2`, `temperedFracLaplacianConst d α` is distinct from
`fracLaplacianConst d α`. -/
theorem temperedFracLaplacianConst_ne_fracLaplacianConst {d : ℕ} {α : ℝ} (hd : 1 ≤ d)
    (hα0 : 0 < α) (hα2 : α < 2) :
    temperedFracLaplacianConst d α ≠ fracLaplacianConst d α :=
  (temperedFracLaplacianConst_lt_fracLaplacianConst hd hα0 hα2).ne

end Constants

/-! ### 2. Second Differences, Local `C²` Bounds, and Pointwise Operators -/

section SecondDiff

variable {E : Type*} [AddCommGroup E]

/-- Symmetric second difference `2 u(x) - u(x - h) - u(x + h)` centered at `x` with step `h`. -/
def secondDiff (u : E → ℝ) (x h : E) : ℝ := 2 * u x - u (x - h) - u (x + h)

lemma secondDiff_def (u : E → ℝ) (x h : E) :
    secondDiff u x h = 2 * u x - u (x - h) - u (x + h) := by rfl

@[simp, grind =]
lemma secondDiff_zero_left (x h : E) : secondDiff (0 : E → ℝ) x h = 0 := by simp [secondDiff_def]

@[simp, grind =]
lemma secondDiff_zero_right (u : E → ℝ) (x : E) : secondDiff u x 0 = 0 := by
  simp [secondDiff_def]; ring

@[simp]
lemma secondDiff_const (c : ℝ) (x h : E) : secondDiff (fun _ : E ↦ c) x h = 0 := by
  simp only [secondDiff_def]; ring

@[simp, grind =]
lemma secondDiff_neg (u : E → ℝ) (x h : E) : secondDiff u x (-h) = secondDiff u x h := by
  simp only [secondDiff_def, sub_neg_eq_add, ← sub_eq_add_neg]; ring

lemma secondDiff_smul (c : ℝ) (u : E → ℝ) (x h : E) :
    secondDiff (c • u) x h = c * secondDiff u x h := by
  simp only [secondDiff_def, Pi.smul_apply, smul_eq_mul]; ring

lemma secondDiff_add (u v : E → ℝ) (x h : E) :
    secondDiff (u + v) x h = secondDiff u x h + secondDiff v x h := by
  simp only [secondDiff_def, Pi.add_apply]; ring

lemma secondDiff_sub (u v : E → ℝ) (x h : E) :
    secondDiff (u - v) x h = secondDiff u x h - secondDiff v x h := by
  simp only [secondDiff_def, Pi.sub_apply]; ring

end SecondDiff

section LocalC2Bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `u : E → ℝ` is `C²` at `x`, then `|secondDiff u x h| ≤ M * ‖h‖²` on a closed ball of
positive radius `δ` around `0`. -/
theorem exists_secondDiff_bound_of_contDiffAt {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ h : E, ‖h‖ ≤ δ → |secondDiff u x h| ≤ M * ‖h‖ ^ 2 := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y := hu.eventually (by simp)
  have hcont : ContinuousAt (fderiv ℝ (fderiv ℝ u)) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
  set K : ℝ := ‖fderiv ℝ (fderiv ℝ u) x‖ + 1
  have hbound_nhds : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ K :=
    (hcont.norm.tendsto.eventually (gt_mem_nhds (by simp [K]))).mono fun _ hy ↦ hy.le
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp (hev.and hbound_nhds)
  refine ⟨r / 2, half_pos hr_pos, 2 * K, by positivity, fun h hh ↦ ?_⟩
  have hball_sub : closedBall x ‖h‖ ⊆ ball x r := fun y hy ↦ by
    rw [mem_closedBall] at hy; rw [mem_ball]; linarith
  let g : ℝ → ℝ := fun t ↦ u (x - t • h) + u (x + t • h) - 2 * u x
  let g' : ℝ → ℝ := fun t ↦ (fderiv ℝ u (x + t • h) - fderiv ℝ u (x - t • h)) h
  have hseg1 : ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ closedBall x ‖h‖ := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg h) ht.2
  have hseg2 : ∀ t ∈ Icc (0 : ℝ) 1, x - t • h ∈ closedBall x ‖h‖ := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg h) ht.2
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hy1 : DifferentiableAt ℝ u (x + t • h) :=
      (hr _ (hball_sub (hseg1 t ht))).1.differentiableAt (by simp)
    have hy2 : DifferentiableAt ℝ u (x - t • h) :=
      (hr _ (hball_sub (hseg2 t ht))).1.differentiableAt (by simp)
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h2 : HasDerivAt (fun s : ℝ ↦ x - s • h) (-h) t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_sub x
    have hf1 : HasDerivAt (fun s : ℝ ↦ u (x + s • h)) (fderiv ℝ u (x + t • h) h) t :=
      hy1.hasFDerivAt.comp_hasDerivAt t h1
    have hf2 : HasDerivAt (fun s : ℝ ↦ u (x - s • h)) (-(fderiv ℝ u (x - t • h) h)) t := by
      simpa [Function.comp_def] using hy2.hasFDerivAt.comp_hasDerivAt t h2
    convert (hf2.add hf1).sub_const (2 * u x) using 1
    simp only [g', sub_apply]; ring
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ (2 * K) * ‖h‖ ^ 2 := fun t ht ↦ by
    have hmv := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦
        ((hr y (hball_sub hy)).1.fderiv_right (m := 1) (by norm_num)).differentiableAt_one)
      (fun y hy ↦ (hr y (hball_sub hy)).2) (hseg2 t ht) (hseg1 t ht)
    have hdist : ‖(x + t • h) - (x - t • h)‖ ≤ 2 * ‖h‖ := by
      have heq : (x + t • h) - (x - t • h) = (2 * t) • h := by
        calc (x + t • h) - (x - t • h) = t • h + t • h := by abel
          _ = (2 * t) • h := by rw [← add_smul]; ring_nf
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
      nlinarith [ht.2, norm_nonneg h]
    calc ‖g' t‖ ≤ ‖fderiv ℝ u (x + t • h) - fderiv ℝ u (x - t • h)‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ h
      _ ≤ (K * ‖(x + t • h) - (x - t • h)‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hmv (norm_nonneg h)
      _ ≤ (K * (2 * ‖h‖)) * ‖h‖ := by gcongr
      _ = (2 * K) * ‖h‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hdiff t ht).hasDerivWithinAt) hbd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp only [g, zero_smul, sub_zero, add_zero]; ring
  have hg1 : g 1 = -secondDiff u x h := by simp only [g, one_smul, secondDiff_def]; ring
  rw [hg1, hg0, sub_zero, norm_neg, Real.norm_eq_abs] at hmvt
  simpa using hmvt

end LocalC2Bound

section OperatorsAndPV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Unnormalized tempered hypersingular integral
`(1 / 2) ∫ (2 u(x) - u(x - h) - u(x + h)) / (exp(λ ‖h‖) ‖h‖^{d + α}) dh`. -/
def temperedSingularIntegral (lam α : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ∫ h : E,
    secondDiff u x h / (Real.exp (lam * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α))

lemma temperedSingularIntegral_def (lam α : ℝ) (u : E → ℝ) (x : E) :
    temperedSingularIntegral lam α u x = (1 / 2 : ℝ) * ∫ h : E,
      secondDiff u x h / (Real.exp (lam * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α)) := by rfl

@[simp, grind =]
lemma temperedSingularIntegral_zero (lam α : ℝ) (x : E) :
    temperedSingularIntegral lam α (0 : E → ℝ) x = 0 := by simp [temperedSingularIntegral_def]

@[simp]
lemma temperedSingularIntegral_const (lam α c : ℝ) (x : E) :
    temperedSingularIntegral lam α (fun _ : E ↦ c) x = 0 := by simp [temperedSingularIntegral_def]

/-- Pointwise tempered fractional Laplacian `(-Δ_λ)^{α / 2} u(x)`. -/
def temperedFracLaplacian (lam α : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  temperedFracLaplacianConst (Module.finrank ℝ E) α * temperedSingularIntegral lam α u x

lemma temperedFracLaplacian_def (lam α : ℝ) (u : E → ℝ) (x : E) :
    temperedFracLaplacian lam α u x =
      temperedFracLaplacianConst (Module.finrank ℝ E) α *
        temperedSingularIntegral lam α u x := by rfl

@[simp, grind =]
lemma temperedFracLaplacian_zero (lam α : ℝ) (x : E) :
    temperedFracLaplacian lam α (0 : E → ℝ) x = 0 := by simp [temperedFracLaplacian_def]

@[simp]
lemma temperedFracLaplacian_const (lam α c : ℝ) (x : E) :
    temperedFracLaplacian lam α (fun _ : E ↦ c) x = 0 := by simp [temperedFracLaplacian_def]

/-- Pointwise standard fractional Laplacian `(-Δ)^{α / 2} u(x)`. -/
def fracLaplacian (α : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  fracLaplacianConst (Module.finrank ℝ E) α * temperedSingularIntegral 0 α u x

lemma fracLaplacian_def (α : ℝ) (u : E → ℝ) (x : E) :
    fracLaplacian α u x =
      fracLaplacianConst (Module.finrank ℝ E) α * temperedSingularIntegral 0 α u x := by rfl

@[simp, grind =]
lemma fracLaplacian_zero (α : ℝ) (x : E) :
    fracLaplacian α (0 : E → ℝ) x = 0 := by simp [fracLaplacian_def]

@[simp]
lemma fracLaplacian_const (α c : ℝ) (x : E) :
    fracLaplacian α (fun _ : E ↦ c) x = 0 := by simp [fracLaplacian_def]

/-- Ball singular integral `(1 / 2) ∫_{‖h‖ ≤ r₀} secondDiff u x h / ‖h‖^{d + α} dh` in the
MC-fPINN decomposition. -/
def ballSingularIntegral (r₀ α : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ∫ h in closedBall (0 : E) r₀,
    secondDiff u x h / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α)

lemma ballSingularIntegral_def (r₀ α : ℝ) (u : E → ℝ) (x : E) :
    ballSingularIntegral r₀ α u x = (1 / 2 : ℝ) * ∫ h in closedBall (0 : E) r₀,
      secondDiff u x h / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α) := by rfl

@[simp, grind =]
lemma ballSingularIntegral_zero (r₀ α : ℝ) (x : E) :
    ballSingularIntegral r₀ α (0 : E → ℝ) x = 0 := by simp [ballSingularIntegral_def]

@[simp]
lemma ballSingularIntegral_const (r₀ α c : ℝ) (x : E) :
    ballSingularIntegral r₀ α (fun _ : E ↦ c) x = 0 := by simp [ballSingularIntegral_def]

/-- Exterior singular integral `∫_{y ∉ closedBall x r₀} (u(x) - u(y)) / ‖x - y‖^{d + α} dy` in
the MC-fPINN decomposition. -/
def extSingularIntegral (r₀ α : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  ∫ y in (closedBall x r₀)ᶜ, (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + α)

lemma extSingularIntegral_def (r₀ α : ℝ) (u : E → ℝ) (x : E) :
    extSingularIntegral r₀ α u x =
      ∫ y in (closedBall x r₀)ᶜ, (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + α) := by rfl

@[simp, grind =]
lemma extSingularIntegral_zero (r₀ α : ℝ) (x : E) :
    extSingularIntegral r₀ α (0 : E → ℝ) x = 0 := by simp [extSingularIntegral_def]

@[simp]
lemma extSingularIntegral_const (r₀ α c : ℝ) (x : E) :
    extSingularIntegral r₀ α (fun _ : E ↦ c) x = 0 := by simp [extSingularIntegral_def]

/-- Radially `ε`-truncated tempered singular integral (line 339), excluding `Metric.ball 0 ε`. -/
def truncatedTemperedSingularIntegral (ε lam α : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ∫ h in (ball (0 : E) ε)ᶜ,
    secondDiff u x h / (Real.exp (lam * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α))

lemma truncatedTemperedSingularIntegral_def (ε lam α : ℝ) (u : E → ℝ) (x : E) :
    truncatedTemperedSingularIntegral ε lam α u x = (1 / 2 : ℝ) * ∫ h in (ball (0 : E) ε)ᶜ,
      secondDiff u x h /
        (Real.exp (lam * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α)) := by rfl

@[simp, grind =]
lemma truncatedTemperedSingularIntegral_zero (ε lam α : ℝ) (x : E) :
    truncatedTemperedSingularIntegral ε lam α (0 : E → ℝ) x = 0 := by
  simp [truncatedTemperedSingularIntegral_def]

/-- On `0 < α < 2`, `fracLaplacian α u x` agrees with
`TauCeti.RealFracSobolev.fracLaplacianPointwise (α / 2) u x` (both adopt the positive
hypersingular convention `C_{d, α} P.V. ∫ (u(x) - u(y)) / ‖x - y‖^{d + α} dy`). -/
theorem fracLaplacian_eq_fracLaplacianPointwise {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (u : E → ℝ) (x : E) :
    fracLaplacian α u x = TauCeti.RealFracSobolev.fracLaplacianPointwise (α / 2) u x := by
  rw [fracLaplacian_def, temperedSingularIntegral_def,
    TauCeti.RealFracSobolev.fracLaplacianPointwise_def, show 2 * (α / 2) = α by ring,
    fracLaplacianConst_eq_fractionalKernelConst _ hα0 hα2]
  have hfun : (fun h : E ↦
      secondDiff u x h / (Real.exp (0 * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α))) =
      fun h : E ↦ -((u (x + h) + u (x - h) - 2 * u x) /
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α)) := by
    ext h; simp only [secondDiff_def, zero_mul, Real.exp_zero, one_mul]; ring
  rw [hfun, integral_neg]; ring

lemma aestronglyMeasurable_secondDiff {u : E → ℝ} (hu : AEStronglyMeasurable u volume)
    (x : E) : AEStronglyMeasurable (secondDiff u x) volume :=
  (aestronglyMeasurable_const.sub (hu.comp_quasiMeasurePreserving
    (Measure.measurePreserving_sub_left (volume : Measure E) x).quasiMeasurePreserving)).sub
    (hu.comp_quasiMeasurePreserving
      (measurePreserving_add_left (volume : Measure E) x).quasiMeasurePreserving)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma norm_secondDiff_div_le_on_ball {u : E → ℝ} {x : E} {lam α M : ℝ}
    (hlam : 0 ≤ lam) (hM : 0 ≤ M) {s : Set E}
    (hbound : ∀ h ∈ s, |secondDiff u x h| ≤ M * ‖h‖ ^ 2) {h : E} (hh : h ∈ s) (d : ℕ) :
    ‖secondDiff u x h / (Real.exp (lam * ‖h‖) * ‖h‖ ^ ((d : ℝ) + α))‖ ≤
      M * ‖h‖ ^ (2 - ((d : ℝ) + α)) := by
  by_cases h0 : h = 0
  · subst h0; simp only [secondDiff_zero_right, zero_div, norm_zero]
    exact mul_nonneg hM (Real.rpow_nonneg le_rfl _)
  · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr h0
    have hexp : 1 ≤ Real.exp (lam * ‖h‖) := Real.one_le_exp (mul_nonneg hlam hh_pos.le)
    rw [Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hh_pos _))]
    calc |secondDiff u x h| / (Real.exp (lam * ‖h‖) * ‖h‖ ^ ((d : ℝ) + α))
        ≤ (M * ‖h‖ ^ 2) / (1 * ‖h‖ ^ ((d : ℝ) + α)) :=
          div_le_div₀ (by positivity) (hbound h hh) (by positivity)
            (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hh_pos.le _))
      _ = M * ‖h‖ ^ (2 - ((d : ℝ) + α)) := by
          rw [one_mul, mul_div_assoc, ← Real.rpow_two, ← Real.rpow_sub hh_pos]

private lemma integrable_secondDiff_tempered_of_ball_bound {u : E → ℝ} {x : E} {lam α δ M : ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : Bornology.IsBounded (Set.range u))
    (hα0 : 0 < α) (hα2 : α < 2) (hlam : 0 ≤ lam) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hbound : ∀ h ∈ ball (0 : E) δ, |secondDiff u x h| ≤ M * ‖h‖ ^ 2) :
    Integrable (fun h : E ↦
      secondDiff u x h / (Real.exp (lam * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α))) volume := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : (fun h : E ↦ secondDiff u x h /
        (Real.exp (lam * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α))) = 0 := by
      ext h; rw [Subsingleton.elim h 0, secondDiff_zero_right, zero_div, Pi.zero_apply]
    exact hzero ▸ integrable_zero _ _ _
  set d := Module.finrank ℝ E
  set r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hmeas : AEStronglyMeasurable (fun h : E ↦
      secondDiff u x h / (Real.exp (lam * ‖h‖) * ‖h‖ ^ ((d : ℝ) + α))) volume :=
    ((aestronglyMeasurable_secondDiff hu_meas x).aemeasurable.div
      (((measurable_norm.const_mul lam).exp.mul
        (measurable_norm.pow_const _)).aemeasurable)).aestronglyMeasurable
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : E) r)]
  refine IntegrableOn.union ?_ ?_
  · have hsub : closedBall (0 : E) r ⊆ ball (0 : E) δ := closedBall_subset_ball (half_lt_self hδ)
    have hdom_ball : IntegrableOn (fun h : E ↦ M * ‖h‖ ^ (2 - ((d : ℝ) + α)))
        (ball (0 : E) δ) volume :=
      (TauCeti.integrableOn_norm_rpow_ball (mu := volume) (R := δ) (by linarith)).const_mul M
    refine (hdom_ball.mono_set hsub).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with h hh
    exact norm_secondDiff_div_le_on_ball hlam hM hbound (hsub hh) d
  · obtain ⟨B, hB_pos, hB⟩ := hu_bdd.exists_pos_norm_le
    have hdom : IntegrableOn (fun h : E ↦ (4 * B) * ‖h‖ ^ (-((d : ℝ) + α)))
        (closedBall (0 : E) r)ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) hr |>.mpr
        (by linarith)).const_mul (4 * B)
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with h hh
    have hh_pos : 0 < ‖h‖ := lt_trans hr (by simpa [mem_closedBall] using hh)
    have hexp : 1 ≤ Real.exp (lam * ‖h‖) := Real.one_le_exp (mul_nonneg hlam hh_pos.le)
    have hsd_le : |secondDiff u x h| ≤ 4 * B := by
      have h1 : |u x| ≤ B := by simpa [Real.norm_eq_abs] using hB (u x) (mem_range_self x)
      have h2 : |u (x - h)| ≤ B := by
        simpa [Real.norm_eq_abs] using hB (u (x - h)) (mem_range_self _)
      have h3 : |u (x + h)| ≤ B := by
        simpa [Real.norm_eq_abs] using hB (u (x + h)) (mem_range_self _)
      calc |secondDiff u x h| ≤ |2 * u x - u (x - h)| + |u (x + h)| := abs_sub _ _
        _ ≤ (|2 * u x| + |u (x - h)|) + |u (x + h)| := by linarith [abs_sub (2 * u x) (u (x - h))]
        _ = 2 * |u x| + |u (x - h)| + |u (x + h)| := by rw [abs_mul, abs_of_pos zero_lt_two]
        _ ≤ 4 * B := by linarith
    rw [Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hh_pos _))]
    calc |secondDiff u x h| / (Real.exp (lam * ‖h‖) * ‖h‖ ^ ((d : ℝ) + α))
        ≤ (4 * B) / (1 * ‖h‖ ^ ((d : ℝ) + α)) :=
          div_le_div₀ (by positivity) hsd_le (by positivity)
            (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (norm_nonneg h) _))
      _ = (4 * B) * ‖h‖ ^ (-((d : ℝ) + α)) := by
          rw [one_mul, div_eq_mul_inv, Real.rpow_neg hh_pos.le]

/-- Under local `C²` regularity at `x`, Lebesgue measurability, and boundedness of `u`, the
tempered second-difference kernel is integrable on `E` for `0 < α < 2` and `0 ≤ lam`. -/
theorem integrable_secondDiff_tempered {u : E → ℝ} {x : E} {lam α : ℝ}
    (hu_diff : ContDiffAt ℝ 2 u x) (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hα0 : 0 < α) (hα2 : α < 2) (hlam : 0 ≤ lam) :
    Integrable (fun h : E ↦
      secondDiff u x h / (Real.exp (lam * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α))) volume := by
  obtain ⟨δ, hδ, M, hM, hbound⟩ := exists_secondDiff_bound_of_contDiffAt hu_diff
  exact integrable_secondDiff_tempered_of_ball_bound hu_meas hu_bdd hα0 hα2 hlam hδ hM
    fun h hh ↦ hbound h (mem_ball_zero_iff.mp hh).le

private lemma setIntegral_compl_closedBall_tempered_eq_half_secondDiff
    {u : E → ℝ} (x : E) {lam α ε : ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : Bornology.IsBounded (Set.range u))
    (hα0 : 0 < α) (hlam : 0 ≤ lam) (hε : 0 < ε) :
    (∫ y in (closedBall x ε)ᶜ,
      (u x - u y) / (Real.exp (lam * ‖x - y‖) * ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + α))) =
      (1 / 2 : ℝ) * ∫ h in (closedBall (0 : E) ε)ᶜ,
        secondDiff u x h / (Real.exp (lam * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hemp1 : (closedBall x ε)ᶜ = (∅ : Set E) := by ext y; simp [Subsingleton.elim y x, hε.le]
    have hemp2 : (closedBall (0 : E) ε)ᶜ = (∅ : Set E) := by
      ext h; simp [Subsingleton.elim h 0, hε.le]
    simp [hemp1, hemp2]
  set d := Module.finrank ℝ E
  set K : E → ℝ := fun h ↦ Real.exp (lam * ‖h‖) * ‖h‖ ^ ((d : ℝ) + α)
  have hK_meas : Measurable K :=
    (measurable_norm.const_mul lam).exp.mul (measurable_norm.pow_const _)
  have hpres_sub := Measure.measurePreserving_sub_left (volume : Measure E) x
  have hemb_sub := (Homeomorph.subLeft x).toMeasurableEquiv.measurableEmbedding
  have hpre_sub : (fun h : E ↦ x - h) ⁻¹' (closedBall x ε)ᶜ = (closedBall (0 : E) ε)ᶜ := by
    ext h; simp [mem_closedBall, dist_eq_norm]
  have hshift : (∫ y in (closedBall x ε)ᶜ, (u x - u y) / K (x - y)) =
      ∫ h in (closedBall (0 : E) ε)ᶜ, (u x - u (x - h)) / K h := by
    rw [← hpres_sub.setIntegral_preimage_emb hemb_sub, hpre_sub]
    exact setIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun h _ ↦ by
      simp [sub_sub_cancel]
  have hpres_neg := Measure.measurePreserving_neg (volume : Measure E)
  have hemb_neg := (Homeomorph.neg E).toMeasurableEquiv.measurableEmbedding
  have hpre_neg : (fun h : E ↦ -h) ⁻¹' (closedBall (0 : E) ε)ᶜ = (closedBall (0 : E) ε)ᶜ := by
    ext h; simp [mem_closedBall]
  have hrefl : (∫ h in (closedBall (0 : E) ε)ᶜ, (u x - u (x - h)) / K h) =
      ∫ h in (closedBall (0 : E) ε)ᶜ, (u x - u (x + h)) / K h := by
    rw [← hpres_neg.setIntegral_preimage_emb hemb_neg, hpre_neg]
    exact setIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun h _ ↦ by
      simp [K, sub_neg_eq_add]
  obtain ⟨B, hB_pos, hB⟩ := hu_bdd.exists_pos_norm_le
  have hdom : IntegrableOn (fun h : E ↦ (2 * B) * ‖h‖ ^ (-((d : ℝ) + α)))
      (closedBall (0 : E) ε)ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) hε |>.mpr
      (by linarith)).const_mul (2 * B)
  have hint_minus : IntegrableOn (fun h : E ↦ (u x - u (x - h)) / K h)
      (closedBall (0 : E) ε)ᶜ volume := by
    have hm : AEStronglyMeasurable (fun h : E ↦ (u x - u (x - h)) / K h) volume :=
      ((aestronglyMeasurable_const.sub
        (hu_meas.comp_quasiMeasurePreserving hpres_sub.quasiMeasurePreserving)).aemeasurable.div
        hK_meas.aemeasurable).aestronglyMeasurable
    refine hdom.mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with h hh
    have hh_pos : 0 < ‖h‖ := lt_trans hε (by simpa [mem_closedBall] using hh)
    have hexp : 1 ≤ Real.exp (lam * ‖h‖) := Real.one_le_exp (mul_nonneg hlam hh_pos.le)
    have hnum : |u x - u (x - h)| ≤ 2 * B := by
      have h1 : |u x| ≤ B := by simpa [Real.norm_eq_abs] using hB (u x) (mem_range_self x)
      have h2 : |u (x - h)| ≤ B := by
        simpa [Real.norm_eq_abs] using hB (u (x - h)) (mem_range_self _)
      calc |u x - u (x - h)| ≤ |u x| + |u (x - h)| := abs_sub _ _
        _ ≤ 2 * B := by linarith
    have hK_ge : 1 * ‖h‖ ^ ((d : ℝ) + α) ≤ K h :=
      mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (norm_nonneg h) _)
    rw [Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hh_pos _))]
    calc |u x - u (x - h)| / K h ≤ (2 * B) / (1 * ‖h‖ ^ ((d : ℝ) + α)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hK_ge
      _ = (2 * B) * ‖h‖ ^ (-((d : ℝ) + α)) := by
          rw [one_mul, div_eq_mul_inv, Real.rpow_neg hh_pos.le]
  have hint_plus : IntegrableOn (fun h : E ↦ (u x - u (x + h)) / K h)
      (closedBall (0 : E) ε)ᶜ volume := by
    have hcongr : (fun h : E ↦ (u x - u (x - (-h))) / K (-h)) =
        fun h : E ↦ (u x - u (x + h)) / K h := by ext h; simp [K, sub_neg_eq_add]
    rw [← hcongr, ← hpre_neg]
    exact hpres_neg.integrableOn_comp_preimage hemb_neg |>.mpr hint_minus
  rw [hshift]
  have hsum : (∫ h in (closedBall (0 : E) ε)ᶜ, secondDiff u x h / K h) =
      (∫ h in (closedBall (0 : E) ε)ᶜ, (u x - u (x - h)) / K h) +
        (∫ h in (closedBall (0 : E) ε)ᶜ, (u x - u (x + h)) / K h) := by
    rw [← integral_add hint_minus hint_plus]
    exact setIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun h _ ↦ by
      simp only [secondDiff_def]; ring
  rw [hsum, ← hrefl]; ring

/-- Cauchy principal value convergence: for `0 < α < 2` and `0 ≤ lam`, the punctured integral over
`{y : E | ε < ‖x - y‖}` converges as `ε → 0⁺` to `temperedSingularIntegral lam α u x`. -/
theorem tendsto_principalValue_tempered {u : E → ℝ} {x : E} {lam α : ℝ}
    (hu_diff : ContDiffAt ℝ 2 u x) (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hα0 : 0 < α) (hα2 : α < 2) (hlam : 0 ≤ lam) :
    Tendsto
      (fun ε : ℝ ↦ ∫ y in {y : E | ε < ‖x - y‖},
        (u x - u y) / (Real.exp (lam * ‖x - y‖) * ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + α)))
      (𝓝[>] 0)
      (𝓝 (temperedSingularIntegral lam α u x)) := by
  set F : E → ℝ := fun h ↦
    secondDiff u x h / (Real.exp (lam * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α))
  have hF_int : Integrable F volume :=
    integrable_secondDiff_tempered hu_diff hu_meas hu_bdd hα0 hα2 hlam
  have hset_eq : ∀ ε : ℝ, {y : E | ε < ‖x - y‖} = (closedBall x ε)ᶜ := fun ε ↦ by
    ext y; simp [mem_closedBall, dist_eq_norm, norm_sub_rev]
  have hev_eq : (fun ε : ℝ ↦ ∫ y in {y : E | ε < ‖x - y‖}, (u x - u y) /
        (Real.exp (lam * ‖x - y‖) * ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + α))) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ (1 / 2 : ℝ) * ∫ h : E, ((closedBall (0 : E) ε)ᶜ).indicator F h := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [hset_eq ε, setIntegral_compl_closedBall_tempered_eq_half_secondDiff x hu_meas hu_bdd
      hα0 hlam hε, integral_indicator isClosed_closedBall.measurableSet.compl]
  rw [tendsto_congr' hev_eq, temperedSingularIntegral_def]
  refine Tendsto.const_mul (1 / 2 : ℝ) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun h ↦ ‖F h‖) ?_ ?_ hF_int.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with ε _
    exact hF_int.aestronglyMeasurable.indicator isClosed_closedBall.measurableSet.compl
  · filter_upwards [self_mem_nhdsWithin] with ε _
    exact ae_of_all _ fun h ↦ norm_indicator_le_norm_self _ _
  · refine ae_of_all _ fun h ↦ ?_
    by_cases h0 : h = 0
    · subst h0
      have hzero :
          (fun ε : ℝ ↦ ((closedBall (0 : E) ε)ᶜ).indicator F 0) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact indicator_of_notMem (by simp [hε.le]) F
      rw [tendsto_congr' hzero]; simp
    · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr h0
      have hev_h : (fun ε : ℝ ↦ ((closedBall (0 : E) ε)ᶜ).indicator F h) =ᶠ[𝓝[>] 0]
          fun _ ↦ F h := by
        filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hh_pos)] with ε hε
        exact indicator_of_mem (by simpa [mem_closedBall] using hε) F
      exact (tendsto_congr' hev_h).mpr tendsto_const_nhds

/-- Symmetrized second-difference representation of `extSingularIntegral` for `0 < r₀` and
`0 < α`. -/
theorem extSingularIntegral_eq_half_integral_secondDiff {r₀ α : ℝ} {u : E → ℝ} {x : E}
    (hr₀ : 0 < r₀) (hα0 : 0 < α) (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : Bornology.IsBounded (Set.range u)) :
    extSingularIntegral r₀ α u x =
      (1 / 2 : ℝ) * ∫ h in (closedBall (0 : E) r₀)ᶜ,
        secondDiff u x h / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α) := by
  simpa [extSingularIntegral_def] using
    setIntegral_compl_closedBall_tempered_eq_half_secondDiff x (lam := 0) hu_meas hu_bdd hα0
      le_rfl hr₀

/-- Splitting of the unnormalized fractional Laplacian singular integral into ball and exterior
parts at radius `r₀ > 0`. -/
theorem temperedSingularIntegral_zero_eq_ball_add_ext {r₀ α : ℝ} {u : E → ℝ} {x : E}
    (hr₀ : 0 < r₀) (hα0 : 0 < α) (hα2 : α < 2)
    (hu_diff : ContDiffAt ℝ 2 u x) (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : Bornology.IsBounded (Set.range u)) :
    temperedSingularIntegral 0 α u x =
      ballSingularIntegral r₀ α u x + extSingularIntegral r₀ α u x := by
  have hint := integrable_secondDiff_tempered (lam := 0) hu_diff hu_meas hu_bdd hα0 hα2 le_rfl
  simp only [zero_mul, Real.exp_zero, one_mul] at hint
  rw [temperedSingularIntegral_def, ballSingularIntegral_def,
    extSingularIntegral_eq_half_integral_secondDiff hr₀ hα0 hu_meas hu_bdd]
  simp only [zero_mul, Real.exp_zero, one_mul, ← mul_add,
    integral_add_compl isClosed_closedBall.measurableSet hint]

/-- Ball/exterior decomposition of `fracLaplacian α u x` at radius `r₀ > 0`. -/
theorem fracLaplacian_eq_const_mul_ball_add_ext {r₀ α : ℝ} {u : E → ℝ} {x : E}
    (hr₀ : 0 < r₀) (hα0 : 0 < α) (hα2 : α < 2)
    (hu_diff : ContDiffAt ℝ 2 u x) (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : Bornology.IsBounded (Set.range u)) :
    fracLaplacian α u x =
      fracLaplacianConst (Module.finrank ℝ E) α *
        (ballSingularIntegral r₀ α u x + extSingularIntegral r₀ α u x) := by
  rw [fracLaplacian_def,
    temperedSingularIntegral_zero_eq_ball_add_ext hr₀ hα0 hα2 hu_diff hu_meas hu_bdd]

end OperatorsAndPV

section Counterexample

/-- Concrete function witness on `EuclideanSpace ℝ (Fin 1)` at `α = 1 / 2`: for the compactly
supported bump `u(x) = (max 0 (1 - ‖x‖²))²` (smooth on the unit ball and vanishing outside it),
`temperedFracLaplacian 0 (1 / 2) u 0 ≠ fracLaplacian (1 / 2) u 0`. -/
theorem temperedFracLaplacian_zero_ne_fracLaplacian :
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (max 0 (1 - ‖x‖ ^ 2)) ^ 2
    temperedFracLaplacian 0 (1 / 2) u 0 ≠ fracLaplacian (1 / 2) u 0 := by
  intro u
  have hu_cont : Continuous u := by fun_prop
  have hu_diff : ContDiffAt ℝ 2 u 0 := by
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 - ‖x‖ ^ 2) ^ 2
    have hv : ContDiff ℝ 2 v :=
      (contDiff_const.sub (contDiff_norm_sq ℝ : ContDiff ℝ 2 fun x : EuclideanSpace ℝ (Fin 1) ↦
        ‖x‖ ^ 2)).pow 2
    refine hv.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1)) one_pos] with x hx
    rw [mem_ball_zero_iff] at hx
    have hle : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    simp [u, v, max_eq_right (sub_nonneg.mpr hle)]
  have hu_bdd : Bornology.IsBounded (Set.range u) := by
    refine Metric.isBounded_of_bddAbove_of_bddBelow ⟨1, ?_⟩ ⟨0, ?_⟩
    · rintro _ ⟨x, rfl⟩
      have hmax0 : 0 ≤ max (0 : ℝ) (1 - ‖x‖ ^ 2) := le_max_left _ _
      have hmax1 : max (0 : ℝ) (1 - ‖x‖ ^ 2) ≤ 1 :=
        max_le zero_le_one (by nlinarith [sq_nonneg ‖x‖])
      nlinarith
    · rintro _ ⟨x, rfl⟩; exact sq_nonneg _
  have hint := integrable_secondDiff_tempered (x := (0 : EuclideanSpace ℝ (Fin 1)))
    (lam := 0) (α := 1 / 2) hu_diff hu_cont.aestronglyMeasurable hu_bdd
    (by norm_num) (by norm_num) le_rfl
  set F : EuclideanSpace ℝ (Fin 1) → ℝ := fun h ↦
    secondDiff u 0 h /
      (Real.exp (0 * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) + 1 / 2))
  have hF_nonneg : ∀ h, 0 ≤ F h := fun h ↦ by
    have hmax1 : max (0 : ℝ) (1 - ‖h‖ ^ 2) ≤ 1 :=
      max_le zero_le_one (by nlinarith [sq_nonneg ‖h‖])
    have huh : u h ≤ 1 := by
      have hmax0 : 0 ≤ max (0 : ℝ) (1 - ‖h‖ ^ 2) := le_max_left _ _
      dsimp only [u]; nlinarith
    have hsd : 0 ≤ secondDiff u 0 h := by
      rw [secondDiff_def, zero_sub, zero_add, show u (-h) = u h by simp [u],
        show u 0 = 1 by simp [u]]
      linarith
    exact div_nonneg hsd (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (norm_nonneg h) _))
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  have he₀_norm : ‖e₀‖ = 2 := by simp [e₀, PiLp.norm_single]
  have hpos_int : 0 < ∫ h, F h := by
    have hsub_pos : 0 < ∫ h in ball e₀ (1 / 2), F h := by
      have hball_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 1))) (ball e₀ (1 / 2)) :=
        measure_ball_pos volume e₀ (by norm_num)
      have hball_meas : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 1))).real (ball e₀ (1 / 2)) :=
        ENNReal.toReal_pos hball_pos.ne' measure_ball_lt_top.ne
      have hlow : ∀ h ∈ ball e₀ (1 / 2), (2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ) ≤ F h := fun h hh ↦ by
        have hdist : ‖h - e₀‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm] using hh
        have hgt1 : 1 < ‖h‖ := by
          have htri := norm_sub_norm_le e₀ h
          rw [norm_sub_rev, he₀_norm] at htri; linarith
        have hlt3 : ‖h‖ ≤ 3 := by
          have htri := norm_sub_norm_le h e₀
          rw [he₀_norm] at htri; linarith
        have huh : u h = 0 := by simp [u, max_eq_left (show 1 - ‖h‖ ^ 2 ≤ 0 by nlinarith)]
        have huneg : u (-h) = 0 := by simp only [u, norm_neg]; exact huh
        have hsd : secondDiff u 0 h = 2 := by
          rw [secondDiff_def, zero_sub, zero_add, show u 0 = 1 by simp [u], huh, huneg]; ring
        have hd1 : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) + 1 / 2 = 3 / 2 := by
          rw [finrank_euclideanSpace_fin]; norm_num
        dsimp only [F]; rw [hsd, zero_mul, Real.exp_zero, one_mul, hd1]
        exact div_le_div_of_nonneg_left zero_le_two (by positivity)
          (Real.rpow_le_rpow (by positivity) hlt3 (by norm_num))
      calc (0 : ℝ) < (volume : Measure (EuclideanSpace ℝ (Fin 1))).real (ball e₀ (1 / 2)) *
            ((2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ)) := by positivity
        _ = ∫ _ in ball e₀ (1 / 2), (2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ h in ball e₀ (1 / 2), F h :=
            setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
              hint.integrableOn measurableSet_ball hlow
    exact lt_of_lt_of_le hsub_pos (setIntegral_le_integral hint (ae_of_all _ hF_nonneg))
  have hsing_ne : temperedSingularIntegral 0 (1 / 2) u 0 ≠ 0 := by
    rw [temperedSingularIntegral_def]; exact mul_ne_zero (by norm_num) hpos_int.ne'
  rw [temperedFracLaplacian_def, fracLaplacian_def]
  intro heq
  exact temperedFracLaplacianConst_ne_fracLaplacianConst
    (d := Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))
    (by rw [finrank_euclideanSpace_fin]) (by norm_num) (by norm_num)
    (mul_right_cancel₀ hsing_ne heq)

end Counterexample

end Papers.arxiv_2406_11708
