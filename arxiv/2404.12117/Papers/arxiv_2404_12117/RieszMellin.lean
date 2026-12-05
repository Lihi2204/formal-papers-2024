module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Mangerel, "On a Goldbach-Type
   Problem for the Liouville Function", arXiv:2404.12117, https://arxiv.org/abs/2404.12117, DOI:
   https://doi.org/10.1093/imrn/rnae149. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Riesz-Mean Mellin Inversion and Contour Shift for Smoothed Convolution Sums

Establishes the Riesz-mean Mellin inversion formula, its `riemannZeta` expansion, the vertical
integral for `smoothedConvSum p f = ∑_{1 ≤ n < p} (1 - n / p) ∑_{d ∣ n} f(d)`, and the contour
shift to `Re(s) = 1 / 2` with residue `(p / 2) * dirichletPoly p f 1` at `s = 1` and error
`O((1 + log p)^2)`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_12117.dirichletPoly`: truncated Dirichlet polynomial
  $\sum_{1 \le d < p} f(d) d^{-s}$.
- `Papers.arxiv_2404_12117.smoothedConvSum`: Riesz-smoothed divisor convolution sum
  $\sum_{1 \le n < p} (1 - n / p) \sum_{d \mid n} f(d)$.
- `Papers.arxiv_2404_12117.exists_norm_smoothedConvSum_sub_residue_sub_critical_le`: truncation
  and contour shift of `smoothedConvSum p f` to $\mathrm{Re}(s) = 1 / 2$ with pole residue
  $(p / 2) \sum_{1 \le d < p} f(d) d^{-1}$ and error $O((1 + \log p)^2)$.

## Source correspondence

- `LGConjV5.tex` (`arXiv:2404.12117`):
  - Lemma (`\label{lem:LiVigen}`, Mellin inversion and contour-shift step): `dirichletPoly`,
    `smoothedConvSum`, `exists_norm_smoothedConvSum_sub_residue_sub_critical_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_12117

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

/-! ### Public definitions -/

/-- The truncated Dirichlet polynomial `∑_{1 ≤ d < p} f(d) * d ^ (-s)`. -/
noncomputable def dirichletPoly (p : ℕ) (f : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ d ∈ Finset.Ico 1 p, f d * (d : ℂ) ^ (-s)

/-- Definitional expansion of `dirichletPoly`. -/
theorem dirichletPoly_def (p : ℕ) (f : ℕ → ℂ) (s : ℂ) :
    dirichletPoly p f s = ∑ d ∈ Finset.Ico 1 p, f d * (d : ℂ) ^ (-s) := rfl

/-- The Riesz-smoothed divisor convolution sum
`∑_{1 ≤ n < p} (1 - n / p) ∑_{d ∣ n} f(d)`. -/
noncomputable def smoothedConvSum (p : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 p, ((1 - (n : ℝ) / p : ℝ) : ℂ) * ∑ d ∈ n.divisors, f d

/-- Definitional expansion of `smoothedConvSum`. -/
theorem smoothedConvSum_def (p : ℕ) (f : ℕ → ℂ) :
    smoothedConvSum p f =
      ∑ n ∈ Finset.Ico 1 p, ((1 - (n : ℝ) / p : ℝ) : ℂ) * ∑ d ∈ n.divisors, f d := rfl

/-! ### Private analytic helpers -/

private noncomputable def rieszKernel (x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ s / (s * (s + 1))

private lemma ofReal_div_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    ((a / b : ℝ) : ℂ) ^ s = (a : ℂ) ^ s / (b : ℂ) ^ s := by
  have hab : 0 < a / b := div_pos ha hb
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hab.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'),
    ← Complex.exp_sub, ← Complex.ofReal_log hab.le, ← Complex.ofReal_log ha.le,
    ← Complex.ofReal_log hb.le, Real.log_div ha.ne' hb.ne', Complex.ofReal_sub, sub_mul]

private lemma integrable_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ ↦ (a ^ 2 + y ^ 2)⁻¹) volume :=
  ((integrable_inv_one_add_sq.comp_div ha.ne').const_mul (a ^ 2)⁻¹).congr
    (Filter.Eventually.of_forall fun y ↦ by have := ha.ne'; field_simp)

private lemma integral_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    ∫ y : ℝ, (a ^ 2 + y ^ 2)⁻¹ = a⁻¹ * Real.pi := by
  have ha0 : a ≠ 0 := ha.ne'
  rw [show (fun y : ℝ ↦ (a ^ 2 + y ^ 2)⁻¹) = fun y ↦ (a ^ 2)⁻¹ * (1 + (y / a) ^ 2)⁻¹ from
      funext fun y ↦ by field_simp,
    integral_const_mul, Measure.integral_comp_div (fun v : ℝ ↦ (1 + v ^ 2)⁻¹) a,
    smul_eq_mul, abs_of_pos ha, integral_univ_inv_one_add_sq]
  field_simp

private lemma norm_rieszKernel_le {x a u t : ℝ} (hx : 0 < x) (ha : 0 < a)
    (hu : a ≤ |u|) (hu1 : a ≤ |u + 1|) :
    ‖rieszKernel x ((u : ℂ) + (t : ℂ) * I)‖ ≤ x ^ u * (a ^ 2 + t ^ 2)⁻¹ := by
  have h1 : a ^ 2 + t ^ 2 ≤ ‖(u : ℂ) + (t : ℂ) * I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]; nlinarith [sq_abs u]
  have h2 : a ^ 2 + t ^ 2 ≤ ‖(u : ℂ) + (t : ℂ) * I + 1‖ ^ 2 := by
    rw [show (u : ℂ) + (t : ℂ) * I + 1 = ((u + 1 : ℝ) : ℂ) + (t : ℂ) * I by push_cast; ring,
      Complex.sq_norm, Complex.normSq_add_mul_I]; nlinarith [sq_abs (u + 1)]
  have hden : a ^ 2 + t ^ 2 ≤ ‖((u : ℂ) + (t : ℂ) * I) * ((u : ℂ) + (t : ℂ) * I + 1)‖ := by
    rw [norm_mul]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      (by rw [sq, mul_pow]; exact mul_le_mul h1 h2 (by positivity) (by positivity))
  rw [rieszKernel, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, div_eq_mul_inv]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) (Real.rpow_nonneg hx.le u)

private lemma differentiable_ofReal_cpow {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) := by
  rw [show (fun s : ℂ ↦ (x : ℂ) ^ s) = fun s ↦ Complex.exp (Complex.log (x : ℂ) * s) from
    funext fun s ↦ Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') s]
  exact Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)

private lemma differentiable_dirichletPoly (p : ℕ) (f : ℕ → ℂ) :
    Differentiable ℂ (dirichletPoly p f) := fun u ↦ by
  rw [show dirichletPoly p f = fun s ↦ ∑ d ∈ Finset.Ico 1 p, f d * (d : ℂ) ^ (-s) from
    funext (dirichletPoly_def p f)]
  refine DifferentiableAt.fun_sum fun d hd ↦ (differentiableAt_const _).mul ?_
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ico.mp hd).1; omega)
  rw [show (fun s : ℂ ↦ (d : ℂ) ^ (-s)) = fun s ↦ Complex.exp (Complex.log (d : ℂ) * (-s)) from
    funext fun s ↦ Complex.cpow_def_of_ne_zero hd_ne (-s)]
  exact Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id.neg) u

private lemma continuous_rieszKernel_vert {x u : ℝ} (hx : 0 < x) (hu0 : u ≠ 0) (hu1 : u ≠ -1) :
    Continuous (fun t : ℝ ↦ rieszKernel x ((u : ℂ) + (t : ℂ) * I)) := by
  have hline : Continuous (fun t : ℝ ↦ (u : ℂ) + (t : ℂ) * I) := by fun_prop
  refine ((differentiable_ofReal_cpow hx).continuous.comp hline).div
    (hline.mul (hline.add continuous_const)) fun t ↦ mul_ne_zero
      (fun h ↦ hu0 (by have hre : ((u : ℂ) + (t : ℂ) * I).re = u := by simp
                       rw [h, zero_re] at hre; exact hre.symm))
      (fun h ↦ hu1 (by have hre : ((u : ℂ) + (t : ℂ) * I + 1).re = u + 1 := by simp
                       rw [h, zero_re] at hre; linarith))

private lemma integrable_rieszKernel_vert {x u : ℝ} (hx : 0 < x) (hu0 : u ≠ 0) (hu1 : u ≠ -1) :
    Integrable (fun t : ℝ ↦ rieszKernel x ((u : ℂ) + (t : ℂ) * I)) volume := by
  have ha : 0 < min |u| |u + 1| :=
    lt_min (abs_pos.mpr hu0) (abs_pos.mpr fun h ↦ hu1 (by linarith))
  exact ((integrable_inv_sq_add_sq ha).const_mul (x ^ u)).mono'
    (continuous_rieszKernel_vert hx hu0 hu1).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦
      norm_rieszKernel_le hx ha (min_le_left _ _) (min_le_right _ _))

private lemma norm_integral_rieszKernel_le {x a u : ℝ} (hx : 0 < x) (ha : 0 < a)
    (hu : a ≤ |u|) (hu1 : a ≤ |u + 1|) :
    ‖∫ t : ℝ, rieszKernel x ((u : ℂ) + (t : ℂ) * I)‖ ≤ x ^ u * (a⁻¹ * Real.pi) := by
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, abs_zero] at hu; linarith
  have hu1' : u ≠ -1 := fun h ↦ by rw [h] at hu1; simp at hu1; linarith
  exact (norm_integral_le_integral_norm _).trans ((integral_mono
    (integrable_rieszKernel_vert hx hu0 hu1').norm ((integrable_inv_sq_add_sq ha).const_mul (x ^ u))
    fun _ ↦ norm_rieszKernel_le hx ha hu hu1).trans_eq
    (by rw [integral_const_mul, integral_inv_sq_add_sq ha]))

private lemma continuous_zeta_vert {σ₀ : ℝ} (hσ₀ : 1 < σ₀) :
    Continuous (fun t : ℝ ↦ riemannZeta ((σ₀ : ℂ) + (t : ℂ) * I)) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (differentiableAt_riemannZeta fun h ↦ by
      have hre : ((σ₀ : ℂ) + (t : ℂ) * I).re = σ₀ := by simp
      rw [h, one_re] at hre; linarith).continuousAt.comp (by fun_prop)

private lemma integrable_rieszKernel_mul_zeta_mul {x σ₀ C : ℝ} (hx : 0 < x) (hσ₀ : 1 < σ₀)
    {h : ℝ → ℂ} (hh_cont : Continuous h) (hC : ∀ t : ℝ, ‖h t‖ ≤ C) :
    Integrable (fun t : ℝ ↦ rieszKernel x ((σ₀ : ℂ) + (t : ℂ) * I) *
      riemannZeta ((σ₀ : ℂ) + (t : ℂ) * I) * h t) volume := by
  have hσ₀pos : 0 < σ₀ := zero_lt_one.trans hσ₀
  refine ((integrable_inv_sq_add_sq hσ₀pos).const_mul
    (x ^ σ₀ * (1 + 1 / (σ₀ - 1)) * C)).mono'
    (((continuous_rieszKernel_vert hx hσ₀pos.ne' (by linarith)).mul
      (continuous_zeta_vert hσ₀)).mul hh_cont).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have hK := norm_rieszKernel_le hx hσ₀pos (u := σ₀) (t := t)
    (by rw [abs_of_pos hσ₀pos]) (by rw [abs_of_pos (by linarith)]; linarith)
  have hZ : ‖riemannZeta ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ 1 + 1 / (σ₀ - 1) := by
    simpa using RiemannZeta.norm_riemannZeta_le_one_add_inv
      (s := (σ₀ : ℂ) + (t : ℂ) * I) (by simp [hσ₀])
  have hZnn : 0 ≤ 1 + 1 / (σ₀ - 1) := by linarith [div_pos one_pos (sub_pos.mpr hσ₀)]
  have hht := hC t
  rw [norm_mul, norm_mul]
  calc _ ≤ (x ^ σ₀ * (σ₀ ^ 2 + t ^ 2)⁻¹) * (1 + 1 / (σ₀ - 1)) * C := by gcongr
    _ = _ := by ring

private lemma differentiable_diffQuot {F : ℂ → ℂ} (hF : Differentiable ℂ F) (p : ℂ) :
    Differentiable ℂ (fun s : ℂ ↦ if s = p then deriv F p else (F s - F p) / (s - p)) := by
  rw [← differentiableOn_univ, ← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (Filter.univ_mem : (Set.univ : Set ℂ) ∈ 𝓝 p), continuousAt_iff_punctured_nhds,
    ← Set.compl_eq_univ_sdiff]
  refine ⟨DifferentiableOn.congr (f := fun s ↦ (F s - F p) / (s - p))
      (((hF.differentiableOn.sub (differentiableOn_const _)).div
        (differentiableOn_id.sub (differentiableOn_const _)))
        fun s hs ↦ sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hs))
      (fun s hs ↦ by simp [Set.mem_compl_singleton_iff.mp hs]), ?_⟩
  simp only [↓reduceIte]
  refine (hF p).hasDerivAt.tendsto_slope.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul, Set.mem_compl_singleton_iff.mp hs]

private lemma tendsto_integral_rieszKernel_horiz {x a b : ℝ} (hx : 0 < x) (hab : a ≤ b)
    (sgn : ℝ) (hsgn : sgn ≠ 0) :
    Tendsto (fun T : ℝ ↦ ∫ u : ℝ in a..b, rieszKernel x ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun T : ℝ ↦
      max (x ^ a) (x ^ b) * ((sgn * T) ^ 2)⁻¹ * (b - a)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hab)])
    rw [Set.uIoc_of_le hab] at hu
    set s : ℂ := (u : ℂ) + ((sgn * T : ℝ) : ℂ) * I
    have hden : (sgn * T) ^ 2 ≤ ‖s * (s + 1)‖ := by
      rw [norm_mul, ← sq_abs, sq]
      exact mul_le_mul (by simpa [s] using Complex.abs_im_le_norm s)
        (by simpa [s] using Complex.abs_im_le_norm (s + 1)) (abs_nonneg _) (norm_nonneg _)
    have hpow : x ^ u ≤ max (x ^ a) (x ^ b) := by
      rcases le_or_gt 1 x with hx1 | hx1
      · exact (Real.rpow_le_rpow_of_exponent_le hx1 hu.2).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le hu.1.le).trans (le_max_left _ _)
    rw [rieszKernel, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, div_eq_mul_inv]
    simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    exact mul_le_mul hpow (inv_anti₀ (sq_pos_of_ne_zero (mul_ne_zero hsgn hT.ne')) hden)
      (inv_nonneg.mpr (norm_nonneg _)) (le_trans (Real.rpow_nonneg hx.le a) (le_max_left _ _))
  · have hmul : Tendsto (fun T : ℝ ↦ |sgn * T|) atTop atTop := by
      simp_rw [abs_mul]
      exact Tendsto.const_mul_atTop (abs_pos.mpr hsgn) (tendsto_abs_atTop_atTop.comp tendsto_id)
    have hsq : Tendsto (fun T : ℝ ↦ (sgn * T) ^ 2) atTop atTop := by
      rw [show (fun T : ℝ ↦ (sgn * T) ^ 2) = fun T ↦ |sgn * T| * |sgn * T| from
        funext fun T ↦ by rw [← sq, sq_abs]]
      exact hmul.atTop_mul_atTop₀ hmul
    simpa using ((tendsto_inv_atTop_zero.comp hsq).const_mul (max (x ^ a) (x ^ b))).mul_const
      (b - a)

private lemma vertical_shift_eq_of_rectInt {x a b : ℝ} (hx : 0 < x) (hab : a ≤ b)
    (ha0 : a ≠ 0) (ha1 : a ≠ -1) (hb0 : b ≠ 0) (hb1 : b ≠ -1) {val : ℂ}
    (hrect : ∀ T : ℝ, 1 ≤ T → RiemannZeta.rectInt (rieszKernel x) a b (-T) T = I * val) :
    (∫ t : ℝ, rieszKernel x ((b : ℂ) + (t : ℂ) * I)) -
      (∫ t : ℝ, rieszKernel x ((a : ℂ) + (t : ℂ) * I)) = val := by
  have hbot : Tendsto (fun T : ℝ ↦ ∫ u : ℝ in a..b, rieszKernel x ((u : ℂ) + ((-T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by simpa using tendsto_integral_rieszKernel_horiz hx hab (-1) (by norm_num)
  have htop : Tendsto (fun T : ℝ ↦ ∫ u : ℝ in a..b, rieszKernel x ((u : ℂ) + (T : ℂ) * I))
      atTop (𝓝 0) := by simpa using tendsto_integral_rieszKernel_horiz hx hab 1 one_ne_zero
  have hlim1 : Tendsto (fun T : ℝ ↦ RiemannZeta.rectInt (rieszKernel x) a b (-T) T) atTop
      (𝓝 (I * (∫ t : ℝ, rieszKernel x ((b : ℂ) + (t : ℂ) * I)) -
        I * (∫ t : ℝ, rieszKernel x ((a : ℂ) + (t : ℂ) * I)))) := by
    simpa [RiemannZeta.rectInt_def] using ((hbot.sub htop).add
      ((intervalIntegral_tendsto_integral (integrable_rieszKernel_vert hx hb0 hb1)
        tendsto_neg_atTop_atBot tendsto_id).const_mul I)).sub
      ((intervalIntegral_tendsto_integral (integrable_rieszKernel_vert hx ha0 ha1)
        tendsto_neg_atTop_atBot tendsto_id).const_mul I)
  have heq := tendsto_nhds_unique hlim1 (tendsto_const_nhds.congr'
    (eventually_ge_atTop (1 : ℝ) |>.mono fun T hT ↦ (hrect T hT).symm))
  rw [← mul_sub] at heq; exact mul_left_cancel₀ I_ne_zero heq

/-! ### Riesz-mean Mellin inversion -/

/-- Single-term Riesz-mean Mellin inversion identity for `x > 0` and `σ₀ > 0`. -/
theorem mellin_riesz_single {x σ₀ : ℝ} (hx : 0 < x) (hσ₀ : 0 < σ₀) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, (x : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I) /
        (((σ₀ : ℂ) + (t : ℂ) * Complex.I) * ((σ₀ : ℂ) + 1 + (t : ℂ) * Complex.I)) =
      if 1 ≤ x then ((1 - x⁻¹ : ℝ) : ℂ) else 0 := by
  rw [show (fun t : ℝ ↦ (x : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) /
        (((σ₀ : ℂ) + (t : ℂ) * I) * ((σ₀ : ℂ) + 1 + (t : ℂ) * I))) =
      fun t : ℝ ↦ rieszKernel x ((σ₀ : ℂ) + (t : ℂ) * I) from
    funext fun t ↦ by simp only [rieszKernel]; congr 2; ring]
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rcases lt_or_ge 1 x with hx1 | hx1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1.le h]
    set F : ℂ → ℂ := fun s ↦ (x : ℂ) ^ s
    have hF : Differentiable ℂ F := differentiable_ofReal_cpow hx
    set hrem : ℂ → ℂ := fun s ↦
      (if s = 0 then deriv F 0 else (F s - F 0) / (s - 0)) -
        (if s = -1 then deriv F (-1) else (F s - F (-1)) / (s - (-1)))
    have hrem_diff : Differentiable ℂ hrem :=
      (differentiable_diffQuot hF 0).sub (differentiable_diffQuot hF (-1))
    have hdecomp : ∀ s : ℂ, (s.im ≠ 0 ∨ (s.re ≠ 0 ∧ s.re ≠ -1)) →
        rieszKernel x s = (hrem s + (s - 0)⁻¹) + (-(x : ℂ)⁻¹) * (s - (-1))⁻¹ := fun s hs ↦ by
      have hs0 : s ≠ 0 := fun h ↦ by rcases hs with h1 | ⟨h1, _⟩ <;> simp [h] at h1
      have hsm1 : s ≠ -1 := fun h ↦ by rcases hs with h1 | ⟨_, h1⟩ <;> simp [h] at h1
      have hs1 : s + 1 ≠ 0 := fun h ↦ hsm1 (by linear_combination h)
      have hF0 : F 0 = 1 := Complex.cpow_zero _
      have hFm1 : F (-1) = (x : ℂ)⁻¹ := by simp [F, Complex.cpow_neg_one]
      simp only [rieszKernel, hrem, hs0, hsm1, ↓reduceIte, hF0, hFm1, sub_zero,
        show s - (-1) = s + 1 by ring]
      field_simp [hs0, hs1]; ring
    have hshift : ∀ R : ℝ, 2 ≤ R →
        (∫ t : ℝ, rieszKernel x ((σ₀ : ℂ) + (t : ℂ) * I)) -
          (∫ t : ℝ, rieszKernel x (((-R : ℝ) : ℂ) + (t : ℂ) * I)) =
          ((2 * Real.pi : ℝ) : ℂ) * ((1 - x⁻¹ : ℝ) : ℂ) := fun R hR ↦
      vertical_shift_eq_of_rectInt hx (by linarith) (by linarith) (by linarith) hσ₀.ne'
        (by linarith) fun T hT ↦ by
        rw [RiemannZeta.rectInt_congr
          (g := fun s ↦ (hrem s + (s - 0)⁻¹) + (-(x : ℂ)⁻¹) * (s - (-1))⁻¹)
          (fun _ _ ↦ hdecomp _ (Or.inl (by simp; linarith)))
          (fun _ _ ↦ hdecomp _ (Or.inl (by simp; linarith)))
          (fun _ _ ↦ hdecomp _ (Or.inr ⟨by simp [hσ₀.ne'], by simp; linarith⟩))
          (fun _ _ ↦ hdecomp _ (Or.inr ⟨by simp; linarith, by simp; linarith⟩))]
        have hc0 := RiemannZeta.continuousOn_rectEdges_inv_sub (p := 0) (a := -R) (b := σ₀)
          (c := -T) (d := T) (by simp; linarith) (by simp; linarith) (by simp; linarith)
          (by simp; linarith)
        have hcm1 := RiemannZeta.continuousOn_rectEdges_inv_sub (p := -1) (a := -R) (b := σ₀)
          (c := -T) (d := T) (by simp; linarith) (by simp; linarith) (by simp; linarith)
          (by simp; linarith)
        rw [RiemannZeta.rectInt_add_continuous (f := fun s ↦ hrem s + (s - 0)⁻¹)
            (g := fun s ↦ (-(x : ℂ)⁻¹) * (s - (-1))⁻¹)
            (hrem_diff.continuous.continuousOn.fun_add hc0) (continuousOn_const.fun_mul hcm1),
          RiemannZeta.rectInt_add_continuous (f := hrem) (g := fun s ↦ (s - 0)⁻¹)
            hrem_diff.continuous.continuousOn hc0,
          RiemannZeta.rectInt_eq_zero_of_diff (by linarith) (by linarith)
            hrem_diff.differentiableOn,
          RiemannZeta.rectInt_inv_sub (by simp; linarith) (by simp [hσ₀]) (by simp; linarith)
            (by simp; linarith),
          RiemannZeta.rectInt_const_mul,
          RiemannZeta.rectInt_inv_sub (by simp; linarith) (by simp; linarith) (by simp; linarith)
            (by simp; linarith)]
        push_cast; ring
    have hlim : Tendsto (fun R : ℝ ↦ (R - 1)⁻¹ * Real.pi) atTop (𝓝 0) := by
      simpa [sub_eq_add_neg] using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (-1) tendsto_id)).mul_const Real.pi
    have hle0 : ‖(∫ t : ℝ, rieszKernel x ((σ₀ : ℂ) + (t : ℂ) * I)) -
        ((2 * Real.pi : ℝ) : ℂ) * ((1 - x⁻¹ : ℝ) : ℂ)‖ ≤ 0 :=
      ge_of_tendsto hlim (eventually_ge_atTop (2 : ℝ) |>.mono fun R hR ↦ by
        rw [show (∫ t : ℝ, rieszKernel x ((σ₀ : ℂ) + (t : ℂ) * I)) -
            ((2 * Real.pi : ℝ) : ℂ) * ((1 - x⁻¹ : ℝ) : ℂ) =
            ∫ t : ℝ, rieszKernel x (((-R : ℝ) : ℂ) + (t : ℂ) * I) by linear_combination hshift R hR]
        refine (norm_integral_rieszKernel_le hx (by linarith : 0 < R - 1)
          (by rw [abs_of_neg (by linarith)]; linarith)
          (by rw [abs_of_neg (by linarith)]; linarith)).trans
          (mul_le_of_le_one_left (mul_nonneg (inv_nonneg.mpr (by linarith)) Real.pi_pos.le) ?_)
        rw [Real.rpow_neg hx.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hx1.le (by linarith)))
    rw [sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))),
      inv_mul_cancel_left₀ h2pi]
  · have hlim : Tendsto (fun R : ℝ ↦ R⁻¹ * Real.pi) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.mul_const Real.pi
    have hle0 : ‖∫ t : ℝ, rieszKernel x ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ 0 :=
      ge_of_tendsto hlim (eventually_gt_atTop σ₀ |>.mono fun R hR ↦ by
        have hRpos : 0 < R := hσ₀.trans hR
        have hsh := vertical_shift_eq_of_rectInt hx hR.le hσ₀.ne' (by linarith) hRpos.ne'
          (by linarith) (val := 0) fun T hT ↦ by
            rw [mul_zero]
            refine RiemannZeta.rectInt_eq_zero_of_diff hR.le (by linarith)
              (((differentiable_ofReal_cpow hx).differentiableOn.div
                (differentiableOn_id.mul (differentiableOn_id.add (differentiableOn_const 1))))
                fun s hs ↦ mul_ne_zero (fun h ↦ by linarith [hs.1.1, show s.re = 0 by simp [h]])
                  (fun h ↦ by
                    dsimp only [Pi.add_apply, id_eq] at h
                    have hre : (s + 1).re = 0 := by rw [h]; rfl
                    simp only [add_re, one_re] at hre; linarith [hs.1.1]))
        rw [(sub_eq_zero.mp hsh).symm]
        exact (norm_integral_rieszKernel_le hx hRpos (by rw [abs_of_pos hRpos])
          (by rw [abs_of_pos (by linarith)]; linarith)).trans
          (mul_le_of_le_one_left (by positivity) (Real.rpow_le_one hx.le hx1 hRpos.le)))
    rw [norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)), mul_zero]
    split_ifs with h
    · simp [le_antisymm hx1 h]
    · rfl

/-- Riesz-mean Mellin representation of `∑_{1 ≤ n < ⌈y⌉₊} (1 - n / y)` via `riemannZeta`. -/
theorem mellin_riesz_zeta {y σ₀ : ℝ} (hy : 0 < y) (hσ₀ : 1 < σ₀) :
    (∑ n ∈ Finset.Ico 1 ⌈y⌉₊, ((1 - (n : ℝ) / y : ℝ) : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I) /
          (((σ₀ : ℂ) + (t : ℂ) * Complex.I) * ((σ₀ : ℂ) + 1 + (t : ℂ) * Complex.I)) *
          riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) := by
  have hσ₀pos : 0 < σ₀ := zero_lt_one.trans hσ₀
  set F : ℕ → ℝ → ℂ := fun m t ↦ rieszKernel (y / (m + 1 : ℝ)) ((σ₀ : ℂ) + (t : ℂ) * I)
  have hpoint : ∀ t : ℝ, (y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) /
      (((σ₀ : ℂ) + (t : ℂ) * I) * ((σ₀ : ℂ) + 1 + (t : ℂ) * I)) *
      riemannZeta ((σ₀ : ℂ) + (t : ℂ) * I) = ∑' m : ℕ, F m t := fun t ↦ by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp [hσ₀]), ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    simp only [F, rieszKernel, ofReal_div_cpow hy (by positivity : (0 : ℝ) < m + 1),
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
      show (σ₀ : ℂ) + (t : ℂ) * I + 1 = (σ₀ : ℂ) + 1 + (t : ℂ) * I by ring]
    ring
  have hF_int : ∀ m : ℕ, Integrable (F m) volume := fun m ↦
    integrable_rieszKernel_vert (div_pos hy (by positivity)) hσ₀pos.ne' (by linarith)
  have hF_sum : Summable (fun m : ℕ ↦ ∫ t : ℝ, ‖F m t‖) := by
    have hbase : Summable (fun m : ℕ ↦ ((m + 1 : ℝ) ^ σ₀)⁻¹) :=
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hσ₀)).congr fun m ↦ by
        push_cast; rfl
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) (hbase.mul_left (y ^ σ₀ * (σ₀⁻¹ * Real.pi)))
    have hmpos : (0 : ℝ) < m + 1 := by positivity
    refine (integral_mono (hF_int m).norm ((integrable_inv_sq_add_sq hσ₀pos).const_mul _) fun t ↦
      norm_rieszKernel_le (div_pos hy hmpos) hσ₀pos (u := σ₀) (t := t)
        (by rw [abs_of_pos hσ₀pos]) (by rw [abs_of_pos (by linarith)]; linarith)).trans_eq ?_
    rw [integral_const_mul, integral_inv_sq_add_sq hσ₀pos, Real.div_rpow hy.le hmpos.le,
      div_eq_mul_inv]; ring
  simp_rw [hpoint]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
  have hterm : ∀ m : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F m t =
      if 1 ≤ y / (m + 1 : ℝ) then ((1 - (m + 1 : ℝ) / y : ℝ) : ℂ) else 0 := fun m ↦ by
    rw [show (fun t : ℝ ↦ F m t) = fun t : ℝ ↦ ((y / (m + 1 : ℝ) : ℝ) : ℂ) ^ ((σ₀ : ℂ) +
          (t : ℂ) * I) / (((σ₀ : ℂ) + (t : ℂ) * I) * ((σ₀ : ℂ) + 1 + (t : ℂ) * I)) from
        funext fun t ↦ by simp only [F, rieszKernel]; congr 2; ring,
      mellin_riesz_single (div_pos hy (by positivity)) hσ₀pos, inv_div]
  simp_rw [hterm]
  have hceil_pos : 1 ≤ ⌈y⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hy).ne'
  rw [tsum_eq_sum (s := Finset.range (⌈y⌉₊ - 1)), Finset.sum_Ico_eq_sum_range]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : (1 + m : ℝ) < y := by
      exact_mod_cast Nat.lt_ceil.mp (by have := Finset.mem_range.mp hm; omega)
    have hge : 1 ≤ y / ((m : ℝ) + 1) := (one_le_div (by positivity)).mpr (by linarith)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hge h]; push_cast; ring
  · intro m hm
    have hle : y ≤ (m + 1 : ℝ) := (Nat.le_ceil y).trans
      (by exact_mod_cast (by have := Finset.mem_range.not.mp hm; omega : ⌈y⌉₊ ≤ m + 1))
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact ite_eq_right_iff.mpr fun h ↦ absurd ((one_le_div (by positivity)).mp h) hlt.not_ge
    · rw [← heq, div_self hy.ne', ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, sub_self,
        Complex.ofReal_zero]

/-- Vertical-line integral representation of `smoothedConvSum p f` on `Re(s) = σ₀ > 1`. -/
theorem smoothedConvSum_eq_vertical_integral {p : ℕ} (hp : 3 ≤ p) (f : ℕ → ℂ)
    {σ₀ : ℝ} (hσ₀ : 1 < σ₀) :
    smoothedConvSum p f =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (p : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I) /
          (((σ₀ : ℂ) + (t : ℂ) * Complex.I) * ((σ₀ : ℂ) + 1 + (t : ℂ) * Complex.I)) *
          riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) *
          dirichletPoly p f ((σ₀ : ℂ) + (t : ℂ) * Complex.I) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hswap : smoothedConvSum p f = ∑ d ∈ Finset.Ico 1 p,
      f d * ∑ m ∈ Finset.Ico 1 ⌈(p : ℝ) / d⌉₊, ((1 - (m : ℝ) / ((p : ℝ) / d) : ℝ) : ℂ) := by
    rw [smoothedConvSum_def]; simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x ↦ ⟨x.2, x.1 / x.2⟩) (fun y ↦ ⟨y.1 * y.2, y.1⟩)
      (fun ⟨n, d⟩ h ↦ by
        simp only [Finset.mem_sigma, Finset.mem_Ico, Nat.mem_divisors] at h ⊢
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos h.2.1 (by omega)
        have hlt : ((n / d : ℕ) : ℝ) < (p : ℝ) / d := by
          rw [lt_div_iff₀ (Nat.cast_pos.mpr hd_pos), ← Nat.cast_mul, mul_comm,
            Nat.mul_div_cancel' h.2.1]; exact_mod_cast h.1.2
        exact ⟨⟨hd_pos, lt_of_le_of_lt (Nat.le_of_dvd (by omega) h.2.1) h.1.2⟩,
          ⟨Nat.div_pos (Nat.le_of_dvd (by omega) h.2.1) hd_pos, Nat.lt_ceil.mpr hlt⟩⟩)
      (fun ⟨d, m⟩ h ↦ by
        simp only [Finset.mem_sigma, Finset.mem_Ico, Nat.mem_divisors] at h ⊢
        have hdm_lt : d * m < p := by
          have : (d : ℝ) * m < p := by
            rw [mul_comm, ← lt_div_iff₀ (Nat.cast_pos.mpr h.1.1)]; exact Nat.lt_ceil.mp h.2.2
          exact_mod_cast this
        exact ⟨⟨Nat.mul_pos h.1.1 h.2.1, hdm_lt⟩,
          ⟨dvd_mul_right d m, (Nat.mul_pos h.1.1 h.2.1).ne'⟩⟩)
      (fun ⟨n, d⟩ h ↦ by
        simp only [Finset.mem_sigma, Nat.mem_divisors] at h
        exact Sigma.ext (Nat.mul_div_cancel' h.2.1) (by simp))
      (fun ⟨d, m⟩ h ↦ by
        simp only [Finset.mem_sigma, Finset.mem_Ico] at h
        exact Sigma.ext rfl (by simp [Nat.mul_div_cancel_left m h.1.1]))
      (fun ⟨n, d⟩ h ↦ by
        simp only [Finset.mem_sigma, Finset.mem_Ico, Nat.mem_divisors] at h
        have hdmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' h.2.1
        rw [div_div_eq_mul_div, mul_comm ((n / d : ℕ) : ℝ), hdmul, mul_comm])
  rw [hswap]
  have hterm : ∀ d ∈ Finset.Ico 1 p,
      f d * ∑ m ∈ Finset.Ico 1 ⌈(p : ℝ) / d⌉₊, ((1 - (m : ℝ) / ((p : ℝ) / d) : ℝ) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, rieszKernel p ((σ₀ : ℂ) + (t : ℂ) * I) *
          riemannZeta ((σ₀ : ℂ) + (t : ℂ) * I) * (f d * (d : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I))) :=
    fun d hd ↦ by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Ico.mp hd).1
      rw [mellin_riesz_zeta (div_pos hp_pos hd_pos) hσ₀, ← mul_assoc, mul_comm (f d), mul_assoc,
        ← integral_const_mul]
      refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_))
      dsimp only
      rw [ofReal_div_cpow hp_pos hd_pos ((σ₀ : ℂ) + (t : ℂ) * I), Complex.cpow_neg]
      simp only [rieszKernel, Complex.ofReal_natCast,
        show (σ₀ : ℂ) + (t : ℂ) * I + 1 = (σ₀ : ℂ) + 1 + (t : ℂ) * I by ring]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hint : ∀ d ∈ Finset.Ico 1 p,
      Integrable (fun t : ℝ ↦ rieszKernel p ((σ₀ : ℂ) + (t : ℂ) * I) *
        riemannZeta ((σ₀ : ℂ) + (t : ℂ) * I) *
        (f d * (d : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)))) volume := fun d hd ↦ by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Ico.mp hd).1
    refine integrable_rieszKernel_mul_zeta_mul hp_pos hσ₀ (C := ‖f d‖ * (d : ℝ) ^ (-σ₀))
      (continuous_const.mul (((differentiable_ofReal_cpow hd_pos).continuous.comp
        (by fun_prop : Continuous fun t : ℝ ↦ -((σ₀ : ℂ) + (t : ℂ) * I))).congr fun _ ↦ by simp))
      fun t ↦ ?_
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hd_pos]; simp
  rw [← integral_finsetSum (Finset.Ico 1 p) hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [← Finset.mul_sum, ← dirichletPoly_def]
  simp only [rieszKernel, Complex.ofReal_natCast,
    show (σ₀ : ℂ) + (t : ℂ) * I + 1 = (σ₀ : ℂ) + 1 + (t : ℂ) * I by ring]

/-! ### Quantitative contour shift to `Re(s) = 1 / 2` -/

private lemma sum_Icc_inv_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹ ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hstep : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      push_cast; have : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(((k : ℝ) + 1)⁻¹) := by
        field_simp [hk1_pos.ne']; ring
      linarith
    linarith

private lemma sum_Icc_rpow_neg_le {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-u) ≤
      (if u ≤ 1 then (N : ℝ) ^ (1 - u) else 1) * (1 + Real.log N) := by
  split_ifs with hu1
  · calc _ ≤ ∑ d ∈ Finset.Icc 1 N, (N : ℝ) ^ (1 - u) * (d : ℝ)⁻¹ := Finset.sum_le_sum fun d hd ↦ by
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
          rw [show (d : ℝ) ^ (-u) = (d : ℝ) ^ (1 - u) * (d : ℝ)⁻¹ by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hd_pos]; congr 1; ring]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hd_pos.le (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2) (by linarith))
            (inv_nonneg.mpr hd_pos.le)
      _ = (N : ℝ) ^ (1 - u) * ∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_Icc_inv_le N hN)
          (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  · rw [one_mul]
    exact (Finset.sum_le_sum fun d hd ↦ by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Finset.mem_Icc.mp hd).1)
        (by linarith)).trans (sum_Icc_inv_le N hN)

private lemma norm_dirichletPoly_le {p : ℕ} (hp : 1 ≤ p) {f : ℕ → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1)
    (u y : ℝ) :
    ‖dirichletPoly p f ((u : ℂ) + (y : ℂ) * I)‖ ≤
      (if u ≤ 1 then (p : ℝ) ^ (1 - u) else 1) * (1 + Real.log p) := by
  rw [dirichletPoly_def]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun d hd ↦ by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Ico.mp hd).1
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hd_pos]
    simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hd_pos.le _) (hf d)).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self fun d _ _ ↦
      Real.rpow_nonneg (Nat.cast_nonneg d) _).trans (sum_Icc_rpow_neg_le hp u)))

private lemma setIntegral_compl_Ioc_inv_one_add_sq_le {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ in (Set.Ioc (-a) a)ᶜ, (1 + t ^ 2)⁻¹ ≤ 2 * a⁻¹ := by
  have hcompl : (Set.Ioc (-a) a)ᶜ = Set.Iic (-a) ∪ Set.Ioi a := by
    ext t; simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    push Not
    exact ⟨fun h ↦ (le_or_gt t (-a)).imp id h, fun h h1 ↦ by rcases h with h2 | h2 <;> linarith⟩
  have hdisj : Disjoint (Set.Iic (-a)) (Set.Ioi a) :=
    Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [Set.mem_Iic.mp h1, Set.mem_Ioi.mp h2]
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi integrable_inv_one_add_sq.integrableOn
      integrable_inv_one_add_sq.integrableOn, integral_Iic_inv_one_add_sq,
    integral_Ioi_inv_one_add_sq, Real.arctan_neg]
  have hoi : ∫ t : ℝ in Set.Ioi a, (1 + t ^ 2)⁻¹ ≤ a⁻¹ :=
    (setIntegral_mono_on integrable_inv_one_add_sq.integrableOn
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha) measurableSet_Ioi
      fun t ht ↦ by
        have ht0 : 0 < t := ha.trans ht
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
        exact inv_anti₀ (sq_pos_of_pos ht0) (by linarith)).trans_eq (by
          rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha,
            show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring)
  rw [integral_Ioi_inv_one_add_sq] at hoi; linarith

private lemma norm_contour_integrand_horiz_le {p : ℕ} (hp : 3 ≤ p) {f : ℕ → ℂ}
    (hf : ∀ d, ‖f d‖ ≤ 1) {u y : ℝ} (hu_lo : (1 / 2 : ℝ) ≤ u)
    (hu_hi : u ≤ 1 + 1 / Real.log p) (hy : |y| = p) :
    ‖(p : ℂ) ^ ((u : ℂ) + (y : ℂ) * I) /
        (((u : ℂ) + (y : ℂ) * I) * (((u : ℂ) + (y : ℂ) * I) + 1)) *
        riemannZeta ((u : ℂ) + (y : ℂ) * I) *
        dirichletPoly p f ((u : ℂ) + (y : ℂ) * I)‖ ≤
      6 * (1 + Real.log p) ^ 2 := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hlog_gt : 1 < Real.log p := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_three hp3)
  have hu_pos : 0 < u := by linarith
  have hu_lt2 : u < 2 := by linarith [(div_lt_one (by linarith)).mpr hlog_gt]
  set s : ℂ := (u : ℂ) + (y : ℂ) * I
  have hs_re : s.re = u := by simp [s]
  have hs_im : s.im = y := by simp [s]
  have hden : (p : ℝ) ^ 2 ≤ ‖s * (s + 1)‖ := by
    rw [norm_mul, ← hy, sq]
    exact mul_le_mul (by simpa [hs_im] using Complex.abs_im_le_norm s)
      (by simpa [hs_im] using Complex.abs_im_le_norm (s + 1)) (abs_nonneg y) (norm_nonneg s)
  have hnorm_s : ‖s‖ ≤ 2 * p :=
    (norm_add_le _ _).trans (by simp [abs_of_pos hu_pos, hy]; linarith)
  have hzeta_rem := RiemannZeta.norm_riemannZeta_sub_sum_le (N := p) (by omega)
    (s := s) (by rwa [hs_re]) (by rw [hs_im]; intro h; rw [h, abs_zero] at hy; linarith)
  rw [hs_re, hs_im, hy] at hzeta_rem
  set A : ℝ := if u ≤ 1 then (p : ℝ) ^ (1 - u) else 1
  have hA_nn : 0 ≤ A := by dsimp only [A]; split_ifs <;> positivity
  have hpu_A : (p : ℝ) ^ (-u) ≤ A := by
    dsimp only [A]; split_ifs with h
    · exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    · rw [Real.rpow_neg hp_pos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hp1 hu_pos.le)
  have hp1u_A : (p : ℝ) ^ (1 - u) ≤ A := by
    dsimp only [A]; split_ifs with h
    · exact le_rfl
    · exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
  have hZ : ‖riemannZeta s‖ ≤ 6 * A * (1 + Real.log p) := by
    have hsum_le : ‖∑ n ∈ Finset.Icc 1 p, (n : ℂ) ^ (-s)‖ ≤ A * (1 + Real.log p) :=
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ by
        rw [← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1)]
        simp [hs_re])).trans (sum_Icc_rpow_neg_le (N := p) (by omega) u)
    have h1 : (p : ℝ) ^ (1 - u) / p = (p : ℝ) ^ (-u) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]; congr 1; ring
    have hsu : ‖s‖ / u ≤ 4 * p := (div_le_iff₀ hu_pos).mpr (by nlinarith)
    have h2 : ‖s‖ / u * (p : ℝ) ^ (-u) ≤ 4 * (p : ℝ) ^ (1 - u) :=
      (mul_le_mul_of_nonneg_right hsu (Real.rpow_nonneg hp_pos.le _)).trans_eq (by
        rw [show (4 * (p : ℝ)) * (p : ℝ) ^ (-u) = 4 * ((p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-u)) by
          rw [Real.rpow_one]; ring, ← Real.rpow_add hp_pos, sub_eq_add_neg])
    have htri := norm_add_le (riemannZeta s - ∑ n ∈ Finset.Icc 1 p, (n : ℂ) ^ (-s))
      (∑ n ∈ Finset.Icc 1 p, (n : ℂ) ^ (-s))
    rw [sub_add_cancel] at htri; nlinarith
  have hD : ‖dirichletPoly p f s‖ ≤ A * (1 + Real.log p) :=
    norm_dirichletPoly_le (p := p) (by omega) hf u y
  have hpA2 : (p : ℝ) ^ u * A * A ≤ (p : ℝ) ^ 2 := by
    dsimp only [A]; split_ifs with h
    · rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos,
        ← (by norm_cast : (p : ℝ) ^ (2 : ℝ) = (p : ℝ) ^ 2)]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    · rw [mul_one, mul_one, ← (by norm_cast : (p : ℝ) ^ (2 : ℝ) = (p : ℝ) ^ 2)]
      exact Real.rpow_le_rpow_of_exponent_le hp1 hu_lt2.le
  rw [norm_mul, norm_mul, norm_div, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, hs_re,
    show (p : ℝ) ^ u / ‖s * (s + 1)‖ * ‖riemannZeta s‖ * ‖dirichletPoly p f s‖ =
      ((p : ℝ) ^ u * ‖riemannZeta s‖ * ‖dirichletPoly p f s‖) / ‖s * (s + 1)‖ by ring,
    div_le_iff₀ (lt_of_lt_of_le (sq_pos_of_pos hp_pos) hden)]
  calc _ ≤ (p : ℝ) ^ u * (6 * A * (1 + Real.log p)) * (A * (1 + Real.log p)) := by gcongr
    _ = 6 * ((p : ℝ) ^ u * A * A) * (1 + Real.log p) ^ 2 := by ring
    _ ≤ 6 * (p : ℝ) ^ 2 * (1 + Real.log p) ^ 2 := by gcongr
    _ = 6 * (1 + Real.log p) ^ 2 * (p : ℝ) ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- Truncation and contour shift of `smoothedConvSum p f` to the critical line `Re(s) = 1 / 2`,
picking up the residue `(p / 2) * dirichletPoly p f 1` at `s = 1` with error `O((1 + log p)^2)`. -/
theorem exists_norm_smoothedConvSum_sub_residue_sub_critical_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) (f : ℕ → ℂ), 3 ≤ p → (∀ d, ‖f d‖ ≤ 1) →
      ‖smoothedConvSum p f - ((p : ℂ) / 2) * dirichletPoly p f 1 -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-(p : ℝ))..(p : ℝ),
            (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
              (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
              riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
              dirichletPoly p f ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (1 + Real.log p) ^ 2 := by
  refine ⟨30, by norm_num, fun p f hp hf ↦ ?_⟩
  have hp_pos : (0 : ℝ) < p := by positivity
  have hlog_gt : 1 < Real.log p := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      (lt_of_lt_of_le Real.exp_one_lt_three (by exact_mod_cast hp))
  have hlog_pos : 0 < Real.log p := zero_lt_one.trans hlog_gt
  set σ₀ : ℝ := 1 + 1 / Real.log p
  have hσ₀ : 1 < σ₀ := by simp only [σ₀]; linarith [div_pos one_pos hlog_pos]
  have hσ₀_lt2 : σ₀ < 2 := by simp only [σ₀]; linarith [(div_lt_one hlog_pos).mpr hlog_gt]
  have hp_pow_σ₀ : (p : ℝ) ^ σ₀ ≤ 3 * p := by
    rw [show (p : ℝ) ^ σ₀ = (p : ℝ) * Real.exp 1 by
      simp only [σ₀]; rw [Real.rpow_add hp_pos, Real.rpow_one, Real.rpow_def_of_pos hp_pos,
        mul_one_div_cancel hlog_pos.ne']]
    nlinarith [Real.exp_one_lt_three]
  set F : ℂ → ℂ := fun s ↦ (p : ℂ) ^ s / (s * (s + 1)) * riemannZeta s * dirichletPoly p f s
  set V_full : ℂ := ∫ t : ℝ, F ((σ₀ : ℂ) + (t : ℂ) * I)
  set V_R : ℂ := ∫ t in (-(p : ℝ))..(p : ℝ), F ((σ₀ : ℂ) + (t : ℂ) * I)
  set V_L : ℂ := ∫ t in (-(p : ℝ))..(p : ℝ), F ((1 / 2 : ℂ) + (t : ℂ) * I)
  set H_top : ℂ := ∫ u : ℝ in (1 / 2 : ℝ)..σ₀, F ((u : ℂ) + (p : ℂ) * I)
  set H_bot : ℂ := ∫ u : ℝ in (1 / 2 : ℝ)..σ₀, F ((u : ℂ) + (-(p : ℝ) : ℂ) * I)
  set R_res : ℂ := ((p : ℂ) / 2) * dirichletPoly p f 1
  have hvert : smoothedConvSum p f = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * V_full :=
    (smoothedConvSum_eq_vertical_integral hp f hσ₀).trans
      (congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
        simp only [F]; congr 3; ring)))
  have hD_bd : ∀ t : ℝ, ‖dirichletPoly p f ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ 1 + Real.log p := fun t ↦ by
    have hd := norm_dirichletPoly_le (p := p) (by omega) hf σ₀ t
    rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hσ₀.not_ge, one_mul] at hd
  have hF_bd : ∀ t : ℝ, ‖F ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤
      (3 * (p : ℝ) * (1 + Real.log p) ^ 2) * (1 + t ^ 2)⁻¹ := fun t ↦ by
    have hZ : ‖riemannZeta ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ 1 + Real.log p := by
      have hz := RiemannZeta.norm_riemannZeta_le_one_add_inv (s := (σ₀ : ℂ) + (t : ℂ) * I)
        (by simp [hσ₀])
      have hre : ((σ₀ : ℂ) + (t : ℂ) * I).re = σ₀ := by simp
      rw [hre] at hz; simpa only [σ₀, add_sub_cancel_left, one_div_one_div] using hz
    have hK := (norm_rieszKernel_le hp_pos (by linarith : 0 < σ₀) (u := σ₀) (t := t)
        (by rw [abs_of_pos (by linarith)]) (by rw [abs_of_pos (by linarith)]; linarith)).trans
      (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity : (0 : ℝ) < 1 + t ^ 2) (by nlinarith))
        (Real.rpow_nonneg hp_pos.le _))
    have hDt := hD_bd t
    rw [show F ((σ₀ : ℂ) + (t : ℂ) * I) = rieszKernel p ((σ₀ : ℂ) + (t : ℂ) * I) *
        riemannZeta ((σ₀ : ℂ) + (t : ℂ) * I) * dirichletPoly p f ((σ₀ : ℂ) + (t : ℂ) * I) by
      simp [F, rieszKernel], norm_mul, norm_mul]
    calc _ ≤ ((p : ℝ) ^ σ₀ * (1 + t ^ 2)⁻¹) * (1 + Real.log p) * (1 + Real.log p) := by gcongr
      _ ≤ (3 * (p : ℝ) * (1 + t ^ 2)⁻¹) * (1 + Real.log p) * (1 + Real.log p) := by gcongr
      _ = _ := by ring
  have hF_vert_int : Integrable (fun t : ℝ ↦ F ((σ₀ : ℂ) + (t : ℂ) * I)) volume :=
    (integrable_rieszKernel_mul_zeta_mul hp_pos hσ₀
      ((differentiable_dirichletPoly p f).continuous.comp (by fun_prop)) hD_bd).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [F, rieszKernel])
  have htrunc : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * V_full - ((2 * Real.pi : ℝ) : ℂ)⁻¹ * V_R‖ ≤
      6 * (1 + Real.log p) ^ 2 := by
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity),
      show V_full - V_R = ∫ t in (Set.Ioc (-(p : ℝ)) (p : ℝ))ᶜ, F ((σ₀ : ℂ) + (t : ℂ) * I) by
        simp only [V_full, V_R, intervalIntegral.integral_of_le (by linarith : -(p : ℝ) ≤ p)]
        linear_combination -(integral_add_compl measurableSet_Ioc hF_vert_int)]
    have htail : ‖∫ t in (Set.Ioc (-(p : ℝ)) (p : ℝ))ᶜ, F ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤
        6 * (1 + Real.log p) ^ 2 :=
      calc _ ≤ ∫ t in (Set.Ioc (-(p : ℝ)) (p : ℝ))ᶜ,
              (3 * (p : ℝ) * (1 + Real.log p) ^ 2) * (1 + t ^ 2)⁻¹ :=
            (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
              hF_vert_int.integrableOn.norm (integrable_inv_one_add_sq.integrableOn.const_mul _)
              measurableSet_Ioc.compl fun t _ ↦ hF_bd t)
        _ ≤ (3 * (p : ℝ) * (1 + Real.log p) ^ 2) * (2 * (p : ℝ)⁻¹) := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left
              (setIntegral_compl_Ioc_inv_one_add_sq_le hp_pos) (by positivity)
        _ = 6 * (1 + Real.log p) ^ 2 := by have := hp_pos.ne'; field_simp; ring
    exact (mul_le_mul (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])) htail
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  set z : ℂ := (1 / 2 : ℂ) + (-(p : ℝ) : ℂ) * I
  set w : ℂ := (σ₀ : ℂ) + (p : ℂ) * I
  have hz_re : z.re = 1 / 2 := by simp [z]
  have hz_im : z.im = -(p : ℝ) := by simp [z]
  have hw_re : w.re = σ₀ := by simp [w]
  have hw_im : w.im = p := by simp [w]
  set g : ℂ → ℂ := fun u ↦ (p : ℂ) ^ u / (u * (u + 1)) * dirichletPoly p f u
  have hg_diff : ∀ u : ℂ, 0 < u.re → DifferentiableAt ℂ g u := fun u hu ↦ by
    have hp_diff : DifferentiableAt ℂ (fun s : ℂ ↦ (p : ℂ) ^ s) u := by
      simpa [Complex.ofReal_natCast] using (differentiable_ofReal_cpow hp_pos).differentiableAt
    exact (hp_diff.div
      (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1)))
      (mul_ne_zero (fun h ↦ by simp [h] at hu) fun h ↦ by
        have := congrArg Complex.re h
        simp only [Pi.add_apply, id_eq, add_re, one_re, zero_re] at this; linarith)).mul
      (differentiable_dirichletPoly p f u)
  have hg1_val : g 1 = R_res := by simp only [g, R_res, Complex.cpow_one]; ring
  have hrect := ExplicitPrimeAbundancy.integral_boundary_rect_eq_of_simple_pole
    (f := F) (z := z) (w := w) (p := 1) (r := R_res) (L := deriv g 1 + g 1 * riemannZeta₀ 1)
    (by
      rw [hz_re, hz_im, hw_re, hw_im]
      exact ⟨⟨by simp; norm_num, by simp [hσ₀]⟩, ⟨by simp [hp_pos], by simp [hp_pos]⟩⟩)
    (fun u hu hu1 ↦ by
      have hre : u.re ∈ Set.uIcc (1 / 2 : ℝ) σ₀ := by
        have h1 := hu.1; rw [hz_re, hw_re] at h1; exact h1
      rw [Set.uIcc_of_le (by linarith)] at hre
      rw [show F = fun s ↦ g s * riemannZeta s from funext fun s ↦ by simp only [F, g]; ring]
      exact (hg_diff u (by linarith [hre.1])).mul (differentiableAt_riemannZeta hu1))
    (by
      have hg1 : DifferentiableAt ℂ g 1 := hg_diff 1 (by simp)
      refine (hg1.hasDerivAt.tendsto_slope.add
        ((hg1.continuousAt.mul
          differentiable_riemannZeta₀.continuous.continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds)).congr' (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
      have hu1 : u ≠ 1 := Set.mem_compl_singleton_iff.mp hu
      dsimp only [Pi.mul_apply]
      rw [show F u = g u * riemannZeta u by simp only [F, g]; ring,
        riemannZeta_eq_inv_sub_add hu1, ← hg1_val, slope_def_field]
      field_simp [sub_ne_zero.mpr hu1]; ring)
  rw [hz_re, hz_im, hw_re, hw_im] at hrect
  have hrect' : H_bot - H_top + I * V_R - I * V_L = 2 * (Real.pi : ℂ) * I * R_res := by
    simpa only [H_bot, H_top, V_R, V_L, Complex.ofReal_natCast, Complex.ofReal_neg,
      show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] using hrect
  have hshift_eq : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * V_R - R_res - ((2 * Real.pi : ℝ) : ℂ)⁻¹ * V_L =
      (2 * (Real.pi : ℂ) * I)⁻¹ * (H_top - H_bot) := by
    have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hdiv : 2 * (Real.pi : ℂ) * I * (2 * (Real.pi : ℂ))⁻¹ = I := by
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    apply mul_left_cancel₀ h2piI; rw [mul_inv_cancel_left₀ h2piI]; push_cast
    linear_combination hrect' + V_R * hdiv - V_L * hdiv
  have hhoriz_le : ∀ y : ℝ, |y| = p →
      ‖∫ u : ℝ in (1 / 2 : ℝ)..σ₀, F ((u : ℂ) + (y : ℂ) * I)‖ ≤ 12 * (1 + Real.log p) ^ 2 :=
    fun y hy ↦ by
      have hlen : |σ₀ - (1 / 2 : ℝ)| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
      calc _ ≤ 6 * (1 + Real.log p) ^ 2 * |σ₀ - (1 / 2 : ℝ)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
              rw [Set.uIoc_of_le (by linarith)] at hu
              exact norm_contour_integrand_horiz_le hp hf hu.1.le hu.2 hy
        _ ≤ 6 * (1 + Real.log p) ^ 2 * 2 := by gcongr
        _ = 12 * (1 + Real.log p) ^ 2 := by ring
  have hshift_le : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * V_R - R_res - ((2 * Real.pi : ℝ) : ℂ)⁻¹ * V_L‖ ≤
      24 * (1 + Real.log p) ^ 2 := by
    rw [hshift_eq, norm_mul, norm_inv]
    have h2piI_norm : ‖(2 * (Real.pi : ℂ) * I)‖⁻¹ ≤ 1 := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    have htop : ‖H_top‖ ≤ 12 * (1 + Real.log p) ^ 2 := by
      simpa only [H_top, Complex.ofReal_natCast] using hhoriz_le p (abs_of_pos hp_pos)
    have hbot : ‖H_bot‖ ≤ 12 * (1 + Real.log p) ^ 2 := by
      simpa only [H_bot, Complex.ofReal_neg] using hhoriz_le (-(p : ℝ))
        (by rw [abs_neg, abs_of_pos hp_pos])
    calc _ ≤ 1 * (‖H_top‖ + ‖H_bot‖) :=
          mul_le_mul h2piI_norm (norm_sub_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 24 * (1 + Real.log p) ^ 2 := by linarith
  have hcrit_eq : (∫ t in (-(p : ℝ))..(p : ℝ), (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) /
      (((1 / 2 : ℂ) + (t : ℂ) * I) * ((3 / 2 : ℂ) + (t : ℂ) * I)) *
      riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) *
      dirichletPoly p f ((1 / 2 : ℂ) + (t : ℂ) * I)) = V_L :=
    intervalIntegral.integral_congr fun t _ ↦ by simp only [F]; congr 3; ring
  rw [hcrit_eq, hvert,
    show ((2 * Real.pi : ℝ) : ℂ)⁻¹ * V_full - R_res - ((2 * Real.pi : ℝ) : ℂ)⁻¹ * V_L =
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * V_full - ((2 * Real.pi : ℝ) : ℂ)⁻¹ * V_R) +
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * V_R - R_res - ((2 * Real.pi : ℝ) : ℂ)⁻¹ * V_L) by ring]
  exact (norm_add_le _ _).trans ((add_le_add htrunc hshift_le).trans_eq (by ring))

end Papers.arxiv_2404_12117
