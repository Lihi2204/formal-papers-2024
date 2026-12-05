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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2406_04179.RadialTrunc

import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Half-Line Gaussian Zeros and Radial-Truncation Hurwitz Transfer

Constructive existence of a zero-integral piecewise-linear phase for the standard Gaussian
measure (`(4.1.1)`), locally uniform convergence of radially truncated Gaussian partition
functions (`(4.1.3)`), and Hurwitz zero existence in open discs (`(4.1.4)`).

## Main declarations

* `Papers.arxiv_2406_04179.halfLineGaussIntegral`,
  `Papers.arxiv_2406_04179.piecewiseLinearPhase`,
  `Papers.arxiv_2406_04179.exists_halfLineZero_parameters`,
  `Papers.arxiv_2406_04179.exists_halfLineZero_parameters_gaussianReal`: half-line Gaussian
  transform and constructive zero-integral piecewise-linear phase.
* `Papers.arxiv_2406_04179.integral_gaussianReal_std_eq`,
  `Papers.arxiv_2406_04179.differentiable_integral_exp_mul_radialProjBall`,
  `Papers.arxiv_2406_04179.differentiable_integral_exp_mul_piecewiseLinearPhase`,
  `Papers.arxiv_2406_04179.tendstoLocallyUniformly_gauss_trunc`,
  `Papers.arxiv_2406_04179.tendstoLocallyUniformly_lebesgue_gauss_trunc`,
  `Papers.arxiv_2406_04179.exists_trunc_gauss_zero_in_ball`,
  `Papers.arxiv_2406_04179.exists_trunc_lebesgue_gauss_zero_in_ball`: holomorphy, locally
  uniform convergence as `L → ∞`, and Hurwitz zero transfer.

## Source correspondence

In `main.tex` (`arXiv:2406.04179`):
* Equation `(4.1.1)` (lines 381–391): `halfLineGaussIntegral`, `piecewiseLinearPhase`,
  `norm_piecewiseLinearPhase_sub_le`, `exists_halfLineZero_parameters`,
  `exists_halfLineZero_parameters_gaussianReal`.
* Equations `(4.1.2)–(4.1.4)` (lines 392–404): `tendstoLocallyUniformly_gauss_trunc`,
  `tendstoLocallyUniformly_lebesgue_gauss_trunc`, `exists_trunc_gauss_zero_in_ball`,
  `exists_trunc_lebesgue_gauss_zero_in_ball`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04179

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Real Topology

section HalfLineZero

/-- Half-line Gaussian integral `∫ x in Ioi 0, exp (z * x - x ^ 2 / 2)`. -/
noncomputable def halfLineGaussIntegral (z : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), Complex.exp (z * (x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ))

/-- Unconditional defining equation for `halfLineGaussIntegral`. -/
theorem halfLineGaussIntegral_def (z : ℂ) :
    halfLineGaussIntegral z =
      ∫ x in Ioi (0 : ℝ), Complex.exp (z * (x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ)) := by rfl

/-- Piecewise-linear complex phase `ψ(x) = v * x` for `0 ≤ x` and `u * x` for `x < 0`. -/
noncomputable def piecewiseLinearPhase (u v : ℂ) (x : ℝ) : ℂ :=
  if 0 ≤ x then v * (x : ℂ) else u * (x : ℂ)

/-- Unconditional defining equation for `piecewiseLinearPhase`. -/
theorem piecewiseLinearPhase_def (u v : ℂ) (x : ℝ) :
    piecewiseLinearPhase u v x = if 0 ≤ x then v * (x : ℂ) else u * (x : ℂ) := by rfl

/-- Evaluation of `piecewiseLinearPhase` for nonnegative inputs. -/
@[simp, grind =]
theorem piecewiseLinearPhase_of_nonneg {u v : ℂ} {x : ℝ} (hx : 0 ≤ x) :
    piecewiseLinearPhase u v x = v * (x : ℂ) := by
  simp [piecewiseLinearPhase_def, hx]

/-- Evaluation of `piecewiseLinearPhase` for negative inputs. -/
@[simp, grind =]
theorem piecewiseLinearPhase_of_neg {u v : ℂ} {x : ℝ} (hx : x < 0) :
    piecewiseLinearPhase u v x = u * (x : ℂ) := by
  simp [piecewiseLinearPhase_def, not_le_of_gt hx]

/-- `piecewiseLinearPhase u v` is Lipschitz with constant `max ‖u‖ ‖v‖`. -/
theorem norm_piecewiseLinearPhase_sub_le (u v : ℂ) (x y : ℝ) :
    ‖piecewiseLinearPhase u v x - piecewiseLinearPhase u v y‖ ≤ max ‖u‖ ‖v‖ * |x - y| := by
  let τ : ℝ := max ‖u‖ ‖v‖
  have hu : ‖u‖ ≤ τ := le_max_left _ _
  have hv : ‖v‖ ≤ τ := le_max_right _ _
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · rw [piecewiseLinearPhase_of_nonneg hx, piecewiseLinearPhase_of_nonneg hy, ← mul_sub,
      norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  · rw [piecewiseLinearPhase_of_nonneg hx, piecewiseLinearPhase_of_neg hy,
      abs_of_nonneg (sub_nonneg.mpr (hy.le.trans hx))]
    calc
      ‖v * (x : ℂ) - u * (y : ℂ)‖ ≤ ‖v * (x : ℂ)‖ + ‖u * (y : ℂ)‖ := norm_sub_le _ _
      _ = ‖v‖ * x + ‖u‖ * (-y) := by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, abs_of_neg hy]
      _ ≤ τ * x + τ * (-y) := by gcongr; exact neg_nonneg.mpr hy.le
      _ = τ * (x - y) := by ring
  · rw [piecewiseLinearPhase_of_neg hx, piecewiseLinearPhase_of_nonneg hy,
      abs_of_nonpos (sub_nonpos.mpr (hx.le.trans hy)), neg_sub]
    calc
      ‖u * (x : ℂ) - v * (y : ℂ)‖ ≤ ‖u * (x : ℂ)‖ + ‖v * (y : ℂ)‖ := norm_sub_le _ _
      _ = ‖u‖ * (-x) + ‖v‖ * y := by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx, abs_of_nonneg hy]
      _ ≤ τ * (-x) + τ * y := by gcongr; exact neg_nonneg.mpr hx.le
      _ = τ * (y - x) := by ring
  · rw [piecewiseLinearPhase_of_neg hx, piecewiseLinearPhase_of_neg hy, ← mul_sub,
      norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)

/-- Norm bound `‖piecewiseLinearPhase u v x‖ ≤ max ‖u‖ ‖v‖ * |x|`. -/
theorem norm_piecewiseLinearPhase_le (u v : ℂ) (x : ℝ) :
    ‖piecewiseLinearPhase u v x‖ ≤ max ‖u‖ ‖v‖ * |x| := by
  simpa [piecewiseLinearPhase_of_nonneg le_rfl] using norm_piecewiseLinearPhase_sub_le u v x 0

/-- `piecewiseLinearPhase u v` is continuous on `ℝ`. -/
theorem continuous_piecewiseLinearPhase (u v : ℂ) : Continuous (piecewiseLinearPhase u v) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨max ‖u‖ ‖v‖, le_max_of_le_left (norm_nonneg _)⟩)
    fun x y ↦ by
      change dist (piecewiseLinearPhase u v x) (piecewiseLinearPhase u v y) ≤
        max ‖u‖ ‖v‖ * dist x y
      simpa [dist_eq_norm] using norm_piecewiseLinearPhase_sub_le u v x y).continuous

private lemma integrable_exp_mul_sub_sq (z : ℂ) :
    Integrable (fun x : ℝ ↦ Complex.exp (z * (x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ))) := by
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp (z * (x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ))) := by
    fun_prop
  have hdom : Integrable (fun x : ℝ ↦ Real.exp (z.re ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Complex.norm_exp, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.ofReal_re, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [sq_nonneg (x / 2 - z.re)]

/-- Conjugation symmetry of the half-line Gaussian integral:
`halfLineGaussIntegral (star z) = star (halfLineGaussIntegral z)`. -/
theorem halfLineGaussIntegral_star (z : ℂ) :
    halfLineGaussIntegral (star z) = star (halfLineGaussIntegral z) := by
  rw [halfLineGaussIntegral_def, halfLineGaussIntegral_def]
  have hcongr : ∫ x in Ioi (0 : ℝ), Complex.exp (star z * (x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ)) =
      ∫ x in Ioi (0 : ℝ), starRingEnd ℂ (Complex.exp (z * (x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Complex.star_def, ← Complex.exp_conj, map_sub, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal]
  rw [hcongr, integral_conj]
  rfl

/-- Splits the full-line Gaussian integral of `exp (piecewiseLinearPhase u v x)` into the sum of
two half-line Gaussian integrals. -/
theorem integral_piecewiseLinearPhase_eq_halfLineGaussIntegral (u v : ℂ) :
    (∫ x : ℝ, Complex.exp (piecewiseLinearPhase u v x) * (Real.exp (-x ^ 2 / 2) : ℂ)) =
      halfLineGaussIntegral (-u) + halfLineGaussIntegral v := by
  let F : ℝ → ℂ := fun x ↦ Complex.exp (piecewiseLinearPhase u v x) * (Real.exp (-x ^ 2 / 2) : ℂ)
  have hmul_exp (w : ℂ) (x : ℝ) :
      Complex.exp (w * (x : ℂ)) * (Real.exp (-x ^ 2 / 2) : ℂ) =
        Complex.exp (w * (x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hFint : Integrable F := by
    refine ((integrable_exp_mul_sub_sq u).norm.add (integrable_exp_mul_sub_sq v).norm).mono'
      ((Complex.continuous_exp.comp (continuous_piecewiseLinearPhase u v)).mul
        (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    by_cases hx : 0 ≤ x
    · have hFx : F x = Complex.exp (v * (x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ)) := by
        dsimp [F]; rw [piecewiseLinearPhase_of_nonneg hx, hmul_exp]
      rw [hFx]
      exact le_add_of_nonneg_left (norm_nonneg _)
    · have hFx : F x = Complex.exp (u * (x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ)) := by
        dsimp [F]; rw [piecewiseLinearPhase_of_neg (lt_of_not_ge hx), hmul_exp]
      rw [hFx]
      exact le_add_of_nonneg_right (norm_nonneg _)
  have hsplit : ∫ x : ℝ, F x = (∫ x in Ioi (0 : ℝ), F x) + ∫ x in Iic (0 : ℝ), F x := by
    rw [← compl_Ioi, ← integral_add_compl measurableSet_Ioi hFint]
  have hpos : ∫ x in Ioi (0 : ℝ), F x = halfLineGaussIntegral v := by
    rw [halfLineGaussIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    dsimp [F]
    rw [piecewiseLinearPhase_of_nonneg hx.le, hmul_exp]
  have hneg : ∫ x in Iic (0 : ℝ), F x = halfLineGaussIntegral (-u) := by
    have hcomp : ∫ x in Iic (0 : ℝ), F x = ∫ x in Ioi (0 : ℝ), F (-x) := by
      simp
    rw [hcomp, halfLineGaussIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    dsimp [F]
    rw [piecewiseLinearPhase_of_neg (neg_lt_zero.mpr hx), hmul_exp]
    congr 1
    push_cast
    ring
  rw [hsplit, hpos, hneg, add_comm]

private lemma norm_le_add_one_of_mem_ball {z z₀ : ℂ} (hz : z ∈ Metric.ball z₀ 1) :
    ‖z‖ ≤ ‖z₀‖ + 1 := by
  have h1 : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  calc
    ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
    _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
    _ ≤ ‖z₀‖ + 1 := by linarith

private lemma continuous_halfLineGaussIntegral : Continuous halfLineGaussIntegral := by
  refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_
  let R : ℝ := |z₀.re| + 1
  let bound : ℝ → ℝ := fun x ↦ Real.exp (R ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _).integrableOn
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable
      (fun x : ℝ ↦ Complex.exp (z * (x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ)))
      (volume.restrict (Ioi (0 : ℝ))) := fun z ↦
    (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (z * (x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ))).aestronglyMeasurable
  refine continuousAt_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
    (bound := bound) (Eventually.of_forall hF_meas)
    ?_ hbound_int (ae_of_all _ fun x ↦ by fun_prop)
  refine eventually_of_mem (Metric.ball_mem_nhds z₀ one_pos) fun z hz ↦ ae_of_all _ fun x ↦ ?_
  have hzre : |z.re| ≤ R := by
    have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_re, Real.norm_eq_abs] using Complex.abs_re_le_norm (z - z₀)
    have h2 : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h3 : |z.re| ≤ |z₀.re| + |z.re - z₀.re| := by
      calc
        |z.re| = |z₀.re + (z.re - z₀.re)| := by ring_nf
        _ ≤ |z₀.re| + |z.re - z₀.re| := abs_add_le _ _
    linarith
  rw [Complex.norm_exp, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.ofReal_re]
  dsimp [bound]
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : z.re ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg (by positivity : 0 ≤ R)])
  nlinarith [sq_nonneg (x / 2 - z.re)]

private lemma re_halfLineGaussIntegral_zero_pos : 0 < (halfLineGaussIntegral 0).re := by
  have heq : halfLineGaussIntegral 0 =
      ((∫ x in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * x ^ 2) : ℝ) : ℂ) := by
    rw [halfLineGaussIntegral_def]
    have hcongr : ∫ x in Ioi (0 : ℝ), Complex.exp (0 * (x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ)) =
        ∫ x in Ioi (0 : ℝ), Complex.ofRealCLM (Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [zero_mul, zero_sub, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
      change ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) = ((Real.exp (-(1 / 2) * x ^ 2) : ℝ) : ℂ)
      congr 2
      ring
    rw [hcongr, Complex.ofRealCLM.integral_comp_comm
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn)]
    rfl
  rw [heq, Complex.ofReal_re, integral_gaussian_Ioi]
  positivity

private lemma setIntegral_Ioi_split {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ioi a)) :
    ∫ x in Ioi a, f x = (∫ x in Ioc a b, f x) + ∫ x in Ioi b, f x := by
  have h1 : IntegrableOn f (Ioc a b) := hf.mono_set Set.Ioc_subset_Ioi_self
  have h2 : IntegrableOn f (Ioi b) := hf.mono_set (Set.Ioi_subset_Ioi hab)
  have hdisj : Disjoint (Ioc a b) (Ioi b) :=
    Set.disjoint_left.2 fun _ hx hy ↦ not_lt_of_ge hx.2 hy
  rw [← Set.Ioc_union_Ioi_eq_Ioi hab, setIntegral_union hdisj measurableSet_Ioi h1 h2]

private lemma integral_exp_neg_two_sub_six :
    ∫ x in Ioi (6 : ℝ), Real.exp (6 - 2 * (x - 6)) = (1 / 2 : ℝ) * Real.exp 6 := by
  have heq : (fun x : ℝ ↦ Real.exp (6 - 2 * (x - 6))) =
      fun x : ℝ ↦ Real.exp 18 * Real.exp ((-2 : ℝ) * x) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq, integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 6]
  have h1 : Real.exp 18 * (-Real.exp ((-2 : ℝ) * 6) / (-2 : ℝ)) =
      (1 / 2 : ℝ) * (Real.exp 18 * Real.exp (-12)) := by
    rw [show (-2 : ℝ) * 6 = -12 by norm_num]
    ring
  rw [h1, ← Real.exp_add]
  norm_num

private lemma re_halfLineGaussIntegral_witness_neg :
    (halfLineGaussIntegral (4 + (Real.pi / 4) * Complex.I)).re < 0 := by
  let w₀ : ℂ := ((4 : ℝ) : ℂ) + ((Real.pi / 4 : ℝ) : ℂ) * Complex.I
  let F : ℝ → ℂ := fun x ↦ Complex.exp (w₀ * (x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ))
  let f : ℝ → ℝ := fun x ↦ (F x).re
  have hw₀_eq : (4 : ℂ) + (Real.pi / 4) * Complex.I = w₀ := by
    dsimp [w₀]; push_cast; rfl
  have hF_int : IntegrableOn F (Ioi 0) := (integrable_exp_mul_sub_sq w₀).integrableOn
  have hf_int : IntegrableOn f (Ioi 0) := Complex.reCLM.integrable_comp hF_int
  have hre : (halfLineGaussIntegral (4 + (Real.pi / 4) * Complex.I)).re =
      ∫ x in Ioi (0 : ℝ), f x := by
    rw [hw₀_eq, halfLineGaussIntegral_def]
    exact (Complex.reCLM.integral_comp_comm hF_int).symm
  have hf_formula (x : ℝ) :
      f x = Real.exp (4 * x - x ^ 2 / 2) * Real.cos (Real.pi * x / 4) := by
    have hre_arg : (w₀ * (x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ)).re = 4 * x - x ^ 2 / 2 := by
      simp only [w₀, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him_arg : (w₀ * (x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ)).im = Real.pi * x / 4 := by
      simp only [w₀, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    change (Complex.exp (w₀ * (x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ))).re = _
    rw [Complex.exp_re, hre_arg, him_arg]
  have hsplit1 := setIntegral_Ioi_split (by norm_num : (0 : ℝ) ≤ 2) hf_int
  have hsplit2 := setIntegral_Ioi_split (by norm_num : (2 : ℝ) ≤ 3)
    (hf_int.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2)))
  have hsplit3 := setIntegral_Ioi_split (by norm_num : (3 : ℝ) ≤ 5)
    (hf_int.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 3)))
  have hsplit4 := setIntegral_Ioi_split (by norm_num : (5 : ℝ) ≤ 6)
    (hf_int.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 5)))
  have hcos_nonpos {x : ℝ} (hx2 : 2 ≤ x) (hx6 : x ≤ 6) :
      Real.cos (Real.pi * x / 4) ≤ 0 := by
    rw [show Real.cos (Real.pi * x / 4) = -Real.cos (Real.pi * x / 4 - Real.pi) by
      rw [Real.cos_sub_pi, neg_neg], neg_nonpos]
    exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hb1 : ∫ x in Ioc (0 : ℝ) 2, f x ≤ 2 * Real.exp 6 := by
    have hle : ∀ x ∈ Ioc (0 : ℝ) 2, f x ≤ Real.exp 6 := fun x hx ↦ by
      rw [hf_formula]
      have hexp : Real.exp (4 * x - x ^ 2 / 2) ≤ Real.exp 6 := Real.exp_le_exp.mpr (by
        nlinarith [hx.2, show (0 : ℝ) ≤ (2 - x) * (6 - x) by nlinarith [hx.2]])
      calc
        Real.exp (4 * x - x ^ 2 / 2) * Real.cos (Real.pi * x / 4)
            ≤ Real.exp (4 * x - x ^ 2 / 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one _) (Real.exp_pos _).le
        _ ≤ Real.exp 6 := by simpa using hexp
    calc
      ∫ x in Ioc (0 : ℝ) 2, f x ≤ ∫ _ in Ioc (0 : ℝ) 2, Real.exp 6 :=
        setIntegral_mono_on (hf_int.mono_set Set.Ioc_subset_Ioi_self)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hle
      _ = 2 * Real.exp 6 := by
        simp [Real.volume_real_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  have hb2 : ∫ x in Ioc (2 : ℝ) 3, f x ≤ 0 :=
    setIntegral_nonpos measurableSet_Ioc fun x hx ↦ by
      rw [hf_formula]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (hcos_nonpos hx.1.le (hx.2.trans (by norm_num)))
  have hb4 : ∫ x in Ioc (5 : ℝ) 6, f x ≤ 0 :=
    setIntegral_nonpos measurableSet_Ioc fun x hx ↦ by
      rw [hf_formula]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (hcos_nonpos ((by norm_num : (2 : ℝ) ≤ 5).trans hx.1.le) hx.2)
  have hb3 : ∫ x in Ioc (3 : ℝ) 5, f x ≤ -Real.exp (7.5 : ℝ) := by
    have hle : ∀ x ∈ Ioc (3 : ℝ) 5, f x ≤ -(1 / 2 : ℝ) * Real.exp (7.5 : ℝ) := fun x hx ↦ by
      rw [hf_formula]
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (Real.pi * x / 4 - Real.pi) := by
        have hsqrt : (1 : ℝ) ≤ √2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        have hhalf : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / 4) := by
          rw [Real.cos_pi_div_four]; linarith
        have h_abs : |Real.pi * x / 4 - Real.pi| ≤ Real.pi / 4 :=
          abs_le.mpr ⟨by nlinarith [hx.1, Real.pi_pos], by nlinarith [hx.2, Real.pi_pos]⟩
        have hle_abs : Real.cos (Real.pi / 4) ≤ Real.cos |Real.pi * x / 4 - Real.pi| :=
          Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
            (by linarith [Real.pi_pos]) h_abs
        rw [Real.cos_abs] at hle_abs
        exact hhalf.trans hle_abs
      have hcos_le : Real.cos (Real.pi * x / 4) ≤ -(1 / 2 : ℝ) := by
        have : Real.cos (Real.pi * x / 4) = -Real.cos (Real.pi * x / 4 - Real.pi) := by
          rw [Real.cos_sub_pi, neg_neg]
        linarith
      have hexp_ge : Real.exp (7.5 : ℝ) ≤ Real.exp (4 * x - x ^ 2 / 2) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [hx.1, hx.2, show (x - 4) ^ 2 ≤ 1 by nlinarith [hx.1, hx.2]]
      calc
        Real.exp (4 * x - x ^ 2 / 2) * Real.cos (Real.pi * x / 4)
            ≤ Real.exp (4 * x - x ^ 2 / 2) * (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hcos_le (Real.exp_pos _).le
        _ ≤ Real.exp (7.5 : ℝ) * (-(1 / 2 : ℝ)) := by linarith
        _ = -(1 / 2 : ℝ) * Real.exp (7.5 : ℝ) := by ring
    calc
      ∫ x in Ioc (3 : ℝ) 5, f x ≤ ∫ _ in Ioc (3 : ℝ) 5, -(1 / 2 : ℝ) * Real.exp (7.5 : ℝ) :=
        setIntegral_mono_on
          (hf_int.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by norm_num))))
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hle
      _ = -Real.exp (7.5 : ℝ) := by
        simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
          Real.volume_real_Ioc_of_le (by norm_num : (3 : ℝ) ≤ 5), smul_eq_mul]
        ring
  have hb5 : ∫ x in Ioi (6 : ℝ), f x ≤ (1 / 2 : ℝ) * Real.exp 6 := by
    have hg_int : IntegrableOn (fun x : ℝ ↦ Real.exp (6 - 2 * (x - 6))) (Ioi 6) := by
      have heq : (fun x : ℝ ↦ Real.exp (6 - 2 * (x - 6))) =
          fun x : ℝ ↦ Real.exp 18 * Real.exp ((-2 : ℝ) * x) := by
        ext x; rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      exact (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 6).const_mul _
    have hle : ∀ x ∈ Ioi (6 : ℝ), f x ≤ Real.exp (6 - 2 * (x - 6)) := fun x _ ↦ by
      rw [hf_formula]
      have hexp : Real.exp (4 * x - x ^ 2 / 2) ≤ Real.exp (6 - 2 * (x - 6)) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x - 6)])
      calc
        Real.exp (4 * x - x ^ 2 / 2) * Real.cos (Real.pi * x / 4)
            ≤ Real.exp (4 * x - x ^ 2 / 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one _) (Real.exp_pos _).le
        _ ≤ Real.exp (6 - 2 * (x - 6)) := by simpa using hexp
    calc
      ∫ x in Ioi (6 : ℝ), f x ≤ ∫ x in Ioi (6 : ℝ), Real.exp (6 - 2 * (x - 6)) :=
        setIntegral_mono_on (hf_int.mono_set (Set.Ioi_subset_Ioi (by norm_num))) hg_int
          measurableSet_Ioi hle
      _ = (1 / 2 : ℝ) * Real.exp 6 := integral_exp_neg_two_sub_six
  have hcmp : (5 / 2 : ℝ) * Real.exp 6 < Real.exp (7.5 : ℝ) := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have h3 : (25 / 4 : ℝ) < Real.exp 3 := by
      have hexp3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      rw [hexp3]
      have hpow : (2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr
      linarith
    have h15 : (5 / 2 : ℝ) < Real.exp (1.5 : ℝ) := by
      have hsq : (5 / 2 : ℝ) ^ 2 < (Real.exp (1.5 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; exact h3
      nlinarith [Real.exp_pos (1.5 : ℝ)]
    have hadd : Real.exp (7.5 : ℝ) = Real.exp (1.5 : ℝ) * Real.exp 6 := by
      rw [← Real.exp_add]; norm_num
    rw [hadd]
    exact mul_lt_mul_of_pos_right h15 (Real.exp_pos 6)
  rw [hre, hsplit1, hsplit2, hsplit3, hsplit4]
  linarith

/-- Existence of non-degenerate parameters `u, v : ℂ` (`0 < max ‖u‖ ‖v‖`) such that
`∫ x : ℝ, exp (piecewiseLinearPhase u v x) * exp (-x ^ 2 / 2) = 0`. -/
theorem exists_halfLineZero_parameters :
    ∃ u v : ℂ, 0 < max ‖u‖ ‖v‖ ∧
      ∫ x : ℝ, Complex.exp (piecewiseLinearPhase u v x) * (Real.exp (-x ^ 2 / 2) : ℂ) = 0 := by
  let w₀ : ℂ := 4 + (Real.pi / 4) * Complex.I
  let g : ℝ → ℝ := fun t ↦ (halfLineGaussIntegral ((t : ℂ) * w₀)).re
  have hg_cont : Continuous g :=
    Complex.continuous_re.comp (continuous_halfLineGaussIntegral.comp
      (Complex.continuous_ofReal.mul continuous_const))
  have hg0 : 0 < g 0 := by simpa [g] using re_halfLineGaussIntegral_zero_pos
  have hg1 : g 1 < 0 := by simpa [g, w₀] using re_halfLineGaussIntegral_witness_neg
  obtain ⟨t₀, ht₀, hgt₀⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg_cont.continuousOn ⟨hg1.le, hg0.le⟩
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀.1 ?_
    intro heq
    rw [← heq] at hgt₀
    linarith
  let v : ℂ := (t₀ : ℂ) * w₀
  let u : ℂ := -star v
  have hv_re : 0 < v.re := by
    have : v.re = 4 * t₀ := by simp [v, w₀, Complex.mul_re]; ring
    linarith
  refine ⟨u, v, lt_max_of_lt_right (hv_re.trans_le (Complex.re_le_norm v)), ?_⟩
  rw [integral_piecewiseLinearPhase_eq_halfLineGaussIntegral]
  have hstar : halfLineGaussIntegral (-u) = star (halfLineGaussIntegral v) := by
    rw [show -u = star v by simp [u], halfLineGaussIntegral_star]
  have hsum : star (halfLineGaussIntegral v) + halfLineGaussIntegral v =
      ((2 * (halfLineGaussIntegral v).re : ℝ) : ℂ) := by
    rw [add_comm, Complex.star_def, Complex.add_conj]
  rw [hstar, hsum, show (halfLineGaussIntegral v).re = 0 from hgt₀]
  simp

/-- Rewrites integration against the standard Gaussian probability measure `gaussianReal 0 1` in
terms of the Lebesgue integral with density `(√(2 * π))⁻¹ * exp (-x ^ 2 / 2)`. -/
theorem integral_gaussianReal_std_eq (f : ℝ → ℂ) :
    (∫ x : ℝ, f x ∂(gaussianReal 0 1)) =
      (√(2 * Real.pi) : ℂ)⁻¹ * ∫ x : ℝ, f x * (Real.exp (-x ^ 2 / 2) : ℂ) := by
  rw [integral_gaussianReal_eq_integral_smul (by simp : (1 : ℝ≥0) ≠ 0)]
  have hrew : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • f x) =
      fun x : ℝ ↦ (√(2 * Real.pi) : ℂ)⁻¹ * (f x * (Real.exp (-x ^ 2 / 2) : ℂ)) := by
    ext x
    simp [gaussianPDFReal, Complex.real_smul]
    ring
  rw [hrew, integral_const_mul]

/-- Existence of non-degenerate parameters `u, v : ℂ` (`0 < max ‖u‖ ‖v‖`) such that
`∫ x : ℝ, exp (piecewiseLinearPhase u v x) ∂(gaussianReal 0 1) = 0`. -/
theorem exists_halfLineZero_parameters_gaussianReal :
    ∃ u v : ℂ, 0 < max ‖u‖ ‖v‖ ∧
      ∫ x : ℝ, Complex.exp (piecewiseLinearPhase u v x) ∂(gaussianReal 0 1) = 0 := by
  obtain ⟨u, v, hτ, hint⟩ := exists_halfLineZero_parameters
  refine ⟨u, v, hτ, ?_⟩
  rw [integral_gaussianReal_std_eq, hint, mul_zero]

end HalfLineZero

section TruncationZero

private lemma integrable_exp_mul_abs_gaussianReal' (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (c * |x|)) (gaussianReal 0 1) := by
  have hdom : Integrable (fun x : ℝ ↦ Real.exp (max c 0 * x) + Real.exp (-(max c 0) * x))
      (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal _).add (integrable_exp_mul_gaussianReal _)
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : c * |x| ≤ max c 0 * |x| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h1 ⊢
    exact (Real.exp_le_exp.mpr h1).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · rw [abs_of_neg hx] at h1 ⊢
    have h2 : c * (-x) ≤ -(max c 0) * x := by linarith
    exact (Real.exp_le_exp.mpr h2).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

private lemma integrable_abs_mul_exp_mul_abs_gaussianReal (c : ℝ) :
    Integrable (fun x : ℝ ↦ |x| * Real.exp (c * |x|)) (gaussianReal 0 1) := by
  refine (integrable_exp_mul_abs_gaussianReal' (c + 1)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
  have hx : |x| ≤ Real.exp |x| := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc
    |x| * Real.exp (c * |x|) ≤ Real.exp |x| * Real.exp (c * |x|) :=
      mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ = Real.exp ((c + 1) * |x|) := by rw [← Real.exp_add]; ring_nf

private lemma integrable_exp_mul_piecewiseLinearPhase (u v z : ℂ) :
    Integrable (fun x : ℝ ↦ Complex.exp (z * piecewiseLinearPhase u v x)) (gaussianReal 0 1) := by
  let τ : ℝ := max ‖u‖ ‖v‖
  refine (integrable_exp_mul_abs_gaussianReal' (‖z‖ * τ)).mono'
    (Complex.continuous_exp.comp_aestronglyMeasurable
      ((continuous_piecewiseLinearPhase u v).aestronglyMeasurable.const_mul z))
    (ae_of_all _ fun x ↦ ?_)
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  calc
    (z * piecewiseLinearPhase u v x).re ≤ ‖z * piecewiseLinearPhase u v x‖ := Complex.re_le_norm _
    _ = ‖z‖ * ‖piecewiseLinearPhase u v x‖ := norm_mul _ _
    _ ≤ ‖z‖ * (τ * |x|) :=
      mul_le_mul_of_nonneg_left (norm_piecewiseLinearPhase_le u v x) (norm_nonneg _)
    _ = ‖z‖ * τ * |x| := by ring

/-- Parameterized holomorphy for bounded measurable potentials on finite measure spaces. -/
theorem differentiable_integral_exp_mul_bounded {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (g : α → ℂ) (hg : AEStronglyMeasurable g μ)
    {C : ℝ} (hC : 0 ≤ C) (hgb : ∀ a, ‖g a‖ ≤ C) :
    Differentiable ℂ (fun z : ℂ ↦ ∫ a : α, Complex.exp (z * g a) ∂μ) := by
  intro z₀
  let F : ℂ → α → ℂ := fun z a ↦ Complex.exp (z * g a)
  let F' : ℂ → α → ℂ := fun z a ↦ g a * Complex.exp (z * g a)
  let bound : α → ℝ := fun _ ↦ C * Real.exp ((‖z₀‖ + 1) * C)
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ :=
    Eventually.of_forall fun z ↦
      Complex.continuous_exp.comp_aestronglyMeasurable (hg.const_mul z)
  have hF_int : Integrable (F z₀) μ := by
    refine (integrable_const (Real.exp (‖z₀‖ * C))).mono'
      (Complex.continuous_exp.comp_aestronglyMeasurable (hg.const_mul z₀))
      (ae_of_all _ fun a ↦ ?_)
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    calc
      (z₀ * g a).re ≤ ‖z₀ * g a‖ := Complex.re_le_norm _
      _ = ‖z₀‖ * ‖g a‖ := norm_mul _ _
      _ ≤ ‖z₀‖ * C := mul_le_mul_of_nonneg_left (hgb a) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ :=
    hg.mul (Complex.continuous_exp.comp_aestronglyMeasurable (hg.const_mul z₀))
  have h_bound : ∀ᵐ a ∂μ, ∀ z ∈ Metric.ball z₀ 1, ‖F' z a‖ ≤ bound a := by
    refine ae_of_all _ fun a z hz ↦ ?_
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := norm_le_add_one_of_mem_ball hz
    dsimp [F', bound]
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul (hgb a) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hC
    calc
      (z * g a).re ≤ ‖z * g a‖ := Complex.re_le_norm _
      _ = ‖z‖ * ‖g a‖ := norm_mul _ _
      _ ≤ (‖z₀‖ + 1) * C := mul_le_mul hz_norm (hgb a) (norm_nonneg _) (by positivity)
  have h_diff : ∀ᵐ a ∂μ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (fun w ↦ F w a) (F' z a) z := by
    refine ae_of_all _ fun a z _ ↦ ?_
    simpa [F, F', mul_comm] using ((hasDerivAt_id z).mul_const (g a)).cexp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ one_pos)
    hF_meas hF_int hF'_meas h_bound (integrable_const _) h_diff).2.differentiableAt

/-- For `0 ≤ L`, the truncated Gaussian partition function
`z ↦ ∫ x, exp (z * radialProjBall L (piecewiseLinearPhase u v x)) ∂(gaussianReal 0 1)` is entire. -/
theorem differentiable_integral_exp_mul_radialProjBall (u v : ℂ) {L : ℝ} (hL : 0 ≤ L) :
    Differentiable ℂ (fun z : ℂ ↦
      ∫ x : ℝ, Complex.exp (z * radialProjBall L (piecewiseLinearPhase u v x))
        ∂(gaussianReal 0 1)) :=
  differentiable_integral_exp_mul_bounded
    (fun x ↦ radialProjBall L (piecewiseLinearPhase u v x))
    ((continuous_radialProjBall hL).comp (continuous_piecewiseLinearPhase u v)).aestronglyMeasurable
    hL (fun _ ↦ norm_radialProjBall_le hL _)

/-- The untruncated Gaussian partition function
`z ↦ ∫ x, exp (z * piecewiseLinearPhase u v x) ∂(gaussianReal 0 1)` is entire. -/
theorem differentiable_integral_exp_mul_piecewiseLinearPhase (u v : ℂ) :
    Differentiable ℂ (fun z : ℂ ↦
      ∫ x : ℝ, Complex.exp (z * piecewiseLinearPhase u v x) ∂(gaussianReal 0 1)) := by
  intro z₀
  let ψ : ℝ → ℂ := piecewiseLinearPhase u v
  let τ : ℝ := max ‖u‖ ‖v‖
  let F : ℂ → ℝ → ℂ := fun z x ↦ Complex.exp (z * ψ x)
  let F' : ℂ → ℝ → ℂ := fun z x ↦ ψ x * Complex.exp (z * ψ x)
  let bound : ℝ → ℝ := fun x ↦ τ * (|x| * Real.exp (((‖z₀‖ + 1) * τ) * |x|))
  have hψ_meas : AEStronglyMeasurable ψ (gaussianReal 0 1) :=
    (continuous_piecewiseLinearPhase u v).aestronglyMeasurable
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (gaussianReal 0 1) :=
    Eventually.of_forall fun z ↦
      Complex.continuous_exp.comp_aestronglyMeasurable (hψ_meas.const_mul z)
  have hF'_meas : AEStronglyMeasurable (F' z₀) (gaussianReal 0 1) :=
    hψ_meas.mul (Complex.continuous_exp.comp_aestronglyMeasurable (hψ_meas.const_mul z₀))
  have hbound_int : Integrable bound (gaussianReal 0 1) :=
    (integrable_abs_mul_exp_mul_abs_gaussianReal ((‖z₀‖ + 1) * τ)).const_mul τ
  have h_bound : ∀ᵐ x ∂(gaussianReal 0 1), ∀ z ∈ Metric.ball z₀ 1, ‖F' z x‖ ≤ bound x := by
    refine ae_of_all _ fun x z hz ↦ ?_
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := norm_le_add_one_of_mem_ball hz
    have hτ : 0 ≤ τ := le_max_of_le_left (norm_nonneg _)
    dsimp [F', bound]
    rw [norm_mul, Complex.norm_exp, ← mul_assoc]
    refine mul_le_mul (norm_piecewiseLinearPhase_le u v x) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (mul_nonneg hτ (abs_nonneg _))
    calc
      (z * ψ x).re ≤ ‖z * ψ x‖ := Complex.re_le_norm _
      _ = ‖z‖ * ‖ψ x‖ := norm_mul _ _
      _ ≤ (‖z₀‖ + 1) * (τ * |x|) :=
        mul_le_mul hz_norm (norm_piecewiseLinearPhase_le u v x) (norm_nonneg _) (by positivity)
      _ = (‖z₀‖ + 1) * τ * |x| := by ring
  have h_diff : ∀ᵐ x ∂(gaussianReal 0 1), ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    refine ae_of_all _ fun x z _ ↦ ?_
    simpa [F, F', mul_comm] using ((hasDerivAt_id z).mul_const (ψ x)).cexp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ one_pos)
    hF_meas (integrable_exp_mul_piecewiseLinearPhase u v z₀) hF'_meas h_bound hbound_int
    h_diff).2.differentiableAt

/-- As `L → ∞`, the truncated Gaussian partition functions converge locally uniformly on `ℂ` to
the untruncated Gaussian partition function. -/
theorem tendstoLocallyUniformly_gauss_trunc (u v : ℂ) :
    TendstoLocallyUniformly
      (fun L : ℝ ↦ fun z : ℂ ↦
        ∫ x : ℝ, Complex.exp (z * radialProjBall L (piecewiseLinearPhase u v x))
          ∂(gaussianReal 0 1))
      (fun z : ℂ ↦ ∫ x : ℝ, Complex.exp (z * piecewiseLinearPhase u v x) ∂(gaussianReal 0 1))
      atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right _ _
  have hK_norm : ∀ z ∈ K, ‖z‖ ≤ R₀ := fun z hz ↦ by
    have hmem : z ∈ Metric.closedBall (0 : ℂ) R := hR hz
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  let τ : ℝ := max ‖u‖ ‖v‖
  let ψ : ℝ → ℂ := piecewiseLinearPhase u v
  let B : ℝ → ℝ := fun x ↦ 2 * Real.exp (R₀ * τ * |x|)
  have hB_int : Integrable B (gaussianReal 0 1) :=
    (integrable_exp_mul_abs_gaussianReal' (R₀ * τ)).const_mul 2
  let tail : ℝ → ℝ → ℝ := fun L x ↦ if L < ‖ψ x‖ then B x else 0
  have htail_meas_fn (L : ℝ) : AEStronglyMeasurable (tail L) (gaussianReal 0 1) := by
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.ite (measurableSet_lt measurable_const
      (continuous_norm.comp (continuous_piecewiseLinearPhase u v)).measurable) ?_
      measurable_const
    exact measurable_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).measurable
  have htail_bound_fn (L : ℝ) : ∀ x : ℝ, ‖tail L x‖ ≤ B x := fun x ↦ by
    dsimp [tail, B]
    split_ifs
    · rw [abs_of_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le)]
    · rw [abs_zero]
      positivity
  have htail_lim : ∀ᵐ x ∂(gaussianReal 0 1),
      Tendsto (fun L : ℝ ↦ tail L x) atTop (𝓝 0) := by
    refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
    refine eventually_atTop.2 ⟨‖ψ x‖, fun L hL ↦ ?_⟩
    simp [tail, not_lt_of_ge hL]
  have htail_tendsto : Tendsto (fun L : ℝ ↦ ∫ x : ℝ, tail L x ∂(gaussianReal 0 1))
      atTop (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall htail_meas_fn)
      (Eventually.of_forall fun L ↦ ae_of_all _ (htail_bound_fn L)) hB_int htail_lim
  filter_upwards [eventually_ge_atTop (0 : ℝ), htail_tendsto.eventually_lt_const hε]
    with L hL hL_lt z hz
  have hψL_cont : Continuous (fun x : ℝ ↦ radialProjBall L (ψ x)) :=
    (continuous_radialProjBall hL).comp (continuous_piecewiseLinearPhase u v)
  have hψL_int : Integrable (fun x : ℝ ↦ Complex.exp (z * radialProjBall L (ψ x)))
      (gaussianReal 0 1) := by
    refine (integrable_const (Real.exp (‖z‖ * L))).mono'
      (Complex.continuous_exp.comp_aestronglyMeasurable (hψL_cont.aestronglyMeasurable.const_mul z))
      (ae_of_all _ fun x ↦ ?_)
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    calc
      (z * radialProjBall L (ψ x)).re ≤ ‖z * radialProjBall L (ψ x)‖ := Complex.re_le_norm _
      _ = ‖z‖ * ‖radialProjBall L (ψ x)‖ := norm_mul _ _
      _ ≤ ‖z‖ * L := mul_le_mul_of_nonneg_left (norm_radialProjBall_le hL _) (norm_nonneg _)
  have hψ_int := integrable_exp_mul_piecewiseLinearPhase u v z
  have htail_int : Integrable (tail L) (gaussianReal 0 1) :=
    hB_int.mono' (htail_meas_fn L) (ae_of_all _ (htail_bound_fn L))
  have hdiff_le : ∀ x : ℝ, ‖Complex.exp (z * ψ x) - Complex.exp (z * radialProjBall L (ψ x))‖ ≤
      tail L x := by
    intro x
    by_cases hx : ‖ψ x‖ ≤ L
    · have h0 : Complex.exp (z * ψ x) - Complex.exp (z * radialProjBall L (ψ x)) = 0 := by
        rw [radialProjBall_eq_self hx, sub_self]
      rw [h0, norm_zero]
      dsimp [tail, B]
      split_ifs <;> positivity
    · have hlt : L < ‖ψ x‖ := lt_of_not_ge hx
      simp only [tail, B, hlt, ↓reduceIte]
      have hzR : ‖z‖ ≤ R₀ := hK_norm z hz
      have h1 : ‖Complex.exp (z * ψ x)‖ ≤ Real.exp (R₀ * τ * |x|) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        calc
          (z * ψ x).re ≤ ‖z * ψ x‖ := Complex.re_le_norm _
          _ = ‖z‖ * ‖ψ x‖ := norm_mul _ _
          _ ≤ R₀ * (τ * |x|) :=
            mul_le_mul hzR (norm_piecewiseLinearPhase_le u v x) (norm_nonneg _) hR₀
          _ = R₀ * τ * |x| := by ring
      have h2 : ‖Complex.exp (z * radialProjBall L (ψ x))‖ ≤ Real.exp (R₀ * τ * |x|) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        calc
          (z * radialProjBall L (ψ x)).re ≤ ‖z * radialProjBall L (ψ x)‖ :=
            Complex.re_le_norm _
          _ = ‖z‖ * ‖radialProjBall L (ψ x)‖ := norm_mul _ _
          _ ≤ R₀ * (τ * |x|) :=
            mul_le_mul hzR ((norm_radialProjBall_le_norm hL _).trans
              (norm_piecewiseLinearPhase_le u v x)) (norm_nonneg _) hR₀
          _ = R₀ * τ * |x| := by ring
      calc
        ‖Complex.exp (z * ψ x) - Complex.exp (z * radialProjBall L (ψ x))‖
            ≤ ‖Complex.exp (z * ψ x)‖ + ‖Complex.exp (z * radialProjBall L (ψ x))‖ :=
          norm_sub_le _ _
        _ ≤ 2 * Real.exp (R₀ * τ * |x|) := by linarith
  calc
    dist (∫ x : ℝ, Complex.exp (z * ψ x) ∂(gaussianReal 0 1))
        (∫ x : ℝ, Complex.exp (z * radialProjBall L (ψ x)) ∂(gaussianReal 0 1))
        = ‖∫ x : ℝ, (Complex.exp (z * ψ x) - Complex.exp (z * radialProjBall L (ψ x)))
            ∂(gaussianReal 0 1)‖ := by
      rw [dist_eq_norm, integral_sub hψ_int hψL_int]
    _ ≤ ∫ x : ℝ, ‖Complex.exp (z * ψ x) - Complex.exp (z * radialProjBall L (ψ x))‖
          ∂(gaussianReal 0 1) := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, tail L x ∂(gaussianReal 0 1) :=
      integral_mono ((hψ_int.sub hψL_int).norm) htail_int hdiff_le
    _ < ε := hL_lt

/-- Locally uniform convergence of the Lebesgue-density truncated Gaussian partition functions as
`L → ∞`. -/
theorem tendstoLocallyUniformly_lebesgue_gauss_trunc (u v : ℂ) :
    TendstoLocallyUniformly
      (fun L : ℝ ↦ fun z : ℂ ↦
        ∫ x : ℝ, Complex.exp (z * radialProjBall L (piecewiseLinearPhase u v x)) *
          (Real.exp (-x ^ 2 / 2) : ℂ))
      (fun z : ℂ ↦
        ∫ x : ℝ, Complex.exp (z * piecewiseLinearPhase u v x) * (Real.exp (-x ^ 2 / 2) : ℂ))
      atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let c : ℝ := √(2 * Real.pi)
  have hc_pos : 0 < c := by positivity
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hbase := (Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformly_iff_forall_isCompact.mp
      (tendstoLocallyUniformly_gauss_trunc u v)) K hK)) (ε / c) (div_pos hε hc_pos)
  filter_upwards [hbase] with L hL z hz
  have hLz := hL z hz
  have hrew1 : (∫ x : ℝ, Complex.exp (z * piecewiseLinearPhase u v x) *
        (Real.exp (-x ^ 2 / 2) : ℂ)) =
      (c : ℂ) * ∫ x : ℝ, Complex.exp (z * piecewiseLinearPhase u v x) ∂(gaussianReal 0 1) := by
    rw [integral_gaussianReal_std_eq, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  have hrew2 : (∫ x : ℝ, Complex.exp (z * radialProjBall L (piecewiseLinearPhase u v x)) *
        (Real.exp (-x ^ 2 / 2) : ℂ)) =
      (c : ℂ) * ∫ x : ℝ, Complex.exp (z * radialProjBall L (piecewiseLinearPhase u v x))
        ∂(gaussianReal 0 1) := by
    rw [integral_gaussianReal_std_eq, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  rw [dist_eq_norm, hrew1, hrew2, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hc_pos.le]
  rw [dist_eq_norm] at hLz
  calc
    c * ‖(∫ x : ℝ, Complex.exp (z * piecewiseLinearPhase u v x) ∂(gaussianReal 0 1)) -
        ∫ x : ℝ, Complex.exp (z * radialProjBall L (piecewiseLinearPhase u v x))
          ∂(gaussianReal 0 1)‖
        < c * (ε / c) := mul_lt_mul_of_pos_left hLz hc_pos
    _ = ε := mul_div_cancel₀ ε hc_pos.ne'

/-- For `ρ > 1` and any `u, v : ℂ` whose piecewise-linear phase has zero Gaussian integral,
every sufficiently large `L` yields a zero of the truncated Gaussian partition function inside
`Metric.ball (0 : ℂ) ρ`. -/
theorem exists_trunc_gauss_zero_in_ball {u v : ℂ}
    (huv : ∫ x : ℝ, Complex.exp (piecewiseLinearPhase u v x) ∂(gaussianReal 0 1) = 0)
    {ρ : ℝ} (hρ : 1 < ρ) :
    ∀ᶠ L in atTop, ∃ z ∈ Metric.ball (0 : ℂ) ρ,
      ∫ x : ℝ, Complex.exp (z * radialProjBall L (piecewiseLinearPhase u v x))
        ∂(gaussianReal 0 1) = 0 := by
  let Ω : Set ℂ := Metric.ball (0 : ℂ) ρ
  let F : ℝ → ℂ → ℂ := fun L z ↦
    ∫ x : ℝ, Complex.exp (z * radialProjBall L (piecewiseLinearPhase u v x)) ∂(gaussianReal 0 1)
  let g : ℂ → ℂ := fun z ↦
    ∫ x : ℝ, Complex.exp (z * piecewiseLinearPhase u v x) ∂(gaussianReal 0 1)
  have hF_diff : ∀ᶠ L in (atTop : Filter ℝ), DifferentiableOn ℂ (F L) Ω := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    exact (differentiable_integral_exp_mul_radialProjBall u v hL).differentiableOn
  have hconv : TendstoLocallyUniformlyOn F g atTop Ω :=
    (tendstoLocallyUniformly_gauss_trunc u v).tendstoLocallyUniformlyOn
  have hz₁ : (1 : ℂ) ∈ Ω := by simp [Ω, Metric.mem_ball, hρ]
  have hg₁ : g 1 = 0 := by simpa [g] using huv
  have hnc : ¬ ∀ z ∈ Ω, g z = 0 := by
    intro h
    have hz₀ : (0 : ℂ) ∈ Ω := by simp [Ω, Metric.mem_ball]; linarith
    have hg₀ : g 0 = 1 := by simp [g]
    exact one_ne_zero (hg₀ ▸ h 0 hz₀)
  have hhurw := TauCeti.hurwitz_eventually_exists_eq_zero Metric.isOpen_ball
    (convex_ball (0 : ℂ) ρ).isPreconnected hF_diff hconv hz₁ hg₁ hnc one_pos
  exact hhurw.mono fun L ⟨z, hz, hFz⟩ ↦ ⟨z, hz.1, hFz⟩

/-- Lebesgue-integral counterpart of `exists_trunc_gauss_zero_in_ball`. -/
theorem exists_trunc_lebesgue_gauss_zero_in_ball {u v : ℂ}
    (huv : ∫ x : ℝ, Complex.exp (piecewiseLinearPhase u v x) * (Real.exp (-x ^ 2 / 2) : ℂ) = 0)
    {ρ : ℝ} (hρ : 1 < ρ) :
    ∀ᶠ L in atTop, ∃ z ∈ Metric.ball (0 : ℂ) ρ,
      ∫ x : ℝ, Complex.exp (z * radialProjBall L (piecewiseLinearPhase u v x)) *
        (Real.exp (-x ^ 2 / 2) : ℂ) = 0 := by
  have huv' : ∫ x : ℝ, Complex.exp (piecewiseLinearPhase u v x) ∂(gaussianReal 0 1) = 0 := by
    rw [integral_gaussianReal_std_eq, huv, mul_zero]
  refine (exists_trunc_gauss_zero_in_ball huv' hρ).mono fun L ⟨z, hz, hLz⟩ ↦ ⟨z, hz, ?_⟩
  rw [integral_gaussianReal_std_eq] at hLz
  have hne : (√(2 * Real.pi) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  exact (mul_eq_zero.mp hLz).resolve_left hne

end TruncationZero

end Papers.arxiv_2406_04179
