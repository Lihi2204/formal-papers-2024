module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashot V. Kakosyan, Lev B. Klebanov, "On an
   arithmetical property of moments and cumulants", arXiv:2403.11906,
   https://arxiv.org/abs/2403.11906. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_11906/README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2403_11906.Defs
public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation

import PaperLib.Probability.CharacteristicFunction.AnalyticStrip
import PaperLib.Probability.Moments.Cumulant
import PaperLib.Probability.Moments.CumulantSeries
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder

/-!
# Remark 3.1: Disproof of Equations (3.4)–(3.5) and Constructive Degree-6 Example

This module formalizes two results concerning Remark 3.1 of arXiv:2403.11906 under standard Lean
axioms:

1. **Disproof of the paper's proposed argument (`eq. (3.4)–(3.5)`)**: the function
   `h(s) = exp(-1 + 1/(1 + s) - 5 s - s^2 / 10)` is not the Laplace transform of any finite
   nonnegative measure on `[0, ∞)` (failing midpoint log-convexity at `s = 2, 3, 4`), hence is
   neither continuous completely monotone on `(0, ∞)` nor completely monotone on `[0, ∞)`, and
   cannot satisfy the paper's claimed nonnegative-polynomial derivative formula (3.5).
2. **Rigorous constructive proof of Remark 3.1**: for an explicit small `ε > 0`, the convolution
   of the compound Poisson(1)–Laplace(1) distribution with the signed density having Fourier
   transform `exp(-t^2 - ε t^4)` has a strictly positive probability density on `ℝ`, yielding a
   non-degenerate probability measure `degSixMeasure` whose characteristic function is
   `exp(P(t) / (1 + t^2))` with `P` of degree `6`, coprime to `1 + t^2`, analytic at `0` on the
   unit disk, and with finite normalized cumulant set `cumulantQuotSet degSixMeasure`.
-/

public section

namespace Papers.arxiv_2403_11906

open MeasureTheory ProbabilityTheory Filter Topology PaperLib
open scoped ENNReal NNReal Real FourierTransform

/-! ### Part 1: Formal disproof of the paper's proof of Remark 3.1 (eq. (3.4)–(3.5)) -/

/-- The function `h(s) = exp(-1 + 1/(1 + s) - 5s - s^2/10)` from eq. (3.4) of arXiv:2403.11906. -/
noncomputable def paperH (s : ℝ) : ℝ :=
  Real.exp (-1 + 1 / (1 + s) - 5 * s - s ^ 2 / 10)

/-- Definitional equation for `paperH`. -/
theorem paperH_def :
    paperH = fun s : ℝ ↦ Real.exp (-1 + 1 / (1 + s) - 5 * s - s ^ 2 / 10) := by rfl

/-- Evaluation formula for `paperH`. -/
@[simp]
theorem paperH_apply (s : ℝ) :
    paperH s = Real.exp (-1 + 1 / (1 + s) - 5 * s - s ^ 2 / 10) := by rfl

private theorem integrable_exp_neg_mul_nnreal (ν : Measure ℝ≥0) [IsFiniteMeasure ν] {t : ℝ}
    (ht : 0 ≤ t) :
    Integrable (fun x : ℝ≥0 ↦ Real.exp (-(t * (x : ℝ)))) ν :=
  Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht x.2)))

/-- The function `paperH` is not the Laplace transform of any finite nonnegative measure on
`[0, ∞)`, because it violates midpoint log-convexity `h(3)^2 ≤ h(2) * h(4)`. -/
theorem not_representsLaplace_paperH :
    ¬ ∃ ν : Measure ℝ≥0, TauCeti.RepresentsLaplace ν paperH := by
  rintro ⟨ν, hν⟩
  obtain ⟨hfin, hlap⟩ := TauCeti.representsLaplace_iff.mp hν
  have h2 : paperH 2 = ∫ x : ℝ≥0, Real.exp (-(2 * (x : ℝ))) ∂ν := by
    rw [hlap 2 (by norm_num), TauCeti.laplaceTransform_apply]
  have h3 : paperH 3 = ∫ x : ℝ≥0, Real.exp (-(3 * (x : ℝ))) ∂ν := by
    rw [hlap 3 (by norm_num), TauCeti.laplaceTransform_apply]
  have h4 : paperH 4 = ∫ x : ℝ≥0, Real.exp (-(4 * (x : ℝ))) ∂ν := by
    rw [hlap 4 (by norm_num), TauCeti.laplaceTransform_apply]
  let c : ℝ := paperH 3 / paperH 4
  have hint2 := integrable_exp_neg_mul_nnreal ν (by norm_num : (0 : ℝ) ≤ 2)
  have hint3 := integrable_exp_neg_mul_nnreal ν (by norm_num : (0 : ℝ) ≤ 3)
  have hint4 := integrable_exp_neg_mul_nnreal ν (by norm_num : (0 : ℝ) ≤ 4)
  have hnn :
      0 ≤ ∫ x : ℝ≥0, (Real.exp (-(2 * (x : ℝ))) - 2 * c * Real.exp (-(3 * (x : ℝ))) +
        c ^ 2 * Real.exp (-(4 * (x : ℝ)))) ∂ν := by
    refine integral_nonneg fun x ↦ ?_
    have e2 : Real.exp (-(2 * (x : ℝ))) = Real.exp (-((x : ℝ))) * Real.exp (-((x : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (-(3 * (x : ℝ))) = Real.exp (-((x : ℝ))) * Real.exp (-(2 * (x : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    have e4 : Real.exp (-(4 * (x : ℝ))) =
        Real.exp (-(2 * (x : ℝ))) * Real.exp (-(2 * (x : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show Real.exp (-(2 * (x : ℝ))) - 2 * c * Real.exp (-(3 * (x : ℝ))) +
        c ^ 2 * Real.exp (-(4 * (x : ℝ))) =
        (Real.exp (-((x : ℝ))) - c * Real.exp (-(2 * (x : ℝ)))) ^ 2 by rw [e4, e3, e2]; ring]
    exact sq_nonneg _
  have h23 : Integrable
      (fun x : ℝ≥0 ↦ Real.exp (-(2 * (x : ℝ))) - 2 * c * Real.exp (-(3 * (x : ℝ)))) ν :=
    hint2.sub (hint3.const_mul (2 * c))
  rw [integral_add h23 (hint4.const_mul (c ^ 2)), integral_sub hint2 (hint3.const_mul (2 * c)),
    integral_const_mul, integral_const_mul, ← h2, ← h3, ← h4] at hnn
  have h4pos : 0 < paperH 4 := Real.exp_pos _
  have hquad : paperH 2 - 2 * c * paperH 3 + c ^ 2 * paperH 4 =
      (paperH 2 * paperH 4 - paperH 3 ^ 2) / paperH 4 := by
    dsimp only [c]; field_simp [h4pos.ne']; ring
  rw [hquad, div_nonneg_iff] at hnn
  have hle : paperH 3 ^ 2 ≤ paperH 2 * paperH 4 := by
    rcases hnn with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  have hlt : paperH 2 * paperH 4 < paperH 3 ^ 2 := by
    rw [sq, paperH_apply, paperH_apply, paperH_apply, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- The function `paperH` is not continuous completely monotone on `(0, ∞)`. -/
theorem not_isContinuousCompletelyMonotoneOnIoi_paperH :
    ¬ TauCeti.IsContinuousCompletelyMonotoneOnIoi paperH :=
  (TauCeti.hausdorff_bernstein_widder paperH).not.mpr not_representsLaplace_paperH

/-- The function `paperH` is not completely monotone on `[0, ∞)`. -/
theorem not_isCompletelyMonotone_paperH :
    ¬ TauCeti.IsCompletelyMonotone paperH :=
  fun h ↦ not_isContinuousCompletelyMonotoneOnIoi_paperH
    (TauCeti.IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone h)

private theorem contDiffOn_paperH_Ici : ContDiffOn ℝ (⊤ : ℕ∞) paperH (Set.Ici 0) :=
  Real.contDiff_exp.comp_contDiffOn
    (((contDiffOn_const.add (contDiffOn_const.div (contDiffOn_const.add contDiffOn_id)
      fun s (hs : 0 ≤ s) ↦ by simp only [id_eq]; linarith)).sub
      (contDiffOn_const.mul contDiffOn_id)).sub ((contDiffOn_id.pow 2).div_const 10))

/-- The paper's claimed derivative identity (3.5) with nonnegative-coefficient polynomials is
false, since it would imply that `paperH` is continuous completely monotone on `(0, ∞)`. -/
theorem not_paperH_eqc5_nonneg_poly :
    ¬ ∀ k : ℕ, 1 ≤ k → ∃ P : Polynomial ℝ, (∀ j : ℕ, 0 ≤ P.coeff j) ∧
      ∀ s : ℝ, 0 ≤ s →
        iteratedDeriv k paperH s = paperH s * (-1) ^ k / (1 + s) ^ (2 * k) * P.eval s := by
  intro hclaim
  apply not_isContinuousCompletelyMonotoneOnIoi_paperH
  rw [TauCeti.isContinuousCompletelyMonotoneOnIoi_iff,
    TauCeti.isCompletelyMonotoneOnIoi_iff_completelyMonotoneOn,
    TauCeti.CompletelyMonotoneOn.iff_neg_one_pow_mul_iteratedDerivWithin_nonneg
      (uniqueDiffOn_Ioi 0)]
  refine ⟨contDiffOn_paperH_Ici.continuousOn,
    contDiffOn_paperH_Ici.mono Set.Ioi_subset_Ici_self, fun n t ht ↦ ?_⟩
  have ht0 : 0 < t := ht
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioi ht]
  cases n with
  | zero => simp [paperH_apply, Real.exp_nonneg]
  | succ m =>
    obtain ⟨P, hP, hderiv⟩ := hclaim (m + 1) (Nat.succ_pos m)
    rw [hderiv t ht0.le]
    have hPeval : 0 ≤ P.eval t := by
      rw [Polynomial.eval_eq_sum_range]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP j) (pow_nonneg ht0.le j)
    have hsign : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
    rw [show (-1 : ℝ) ^ (m + 1) * (paperH t * (-1) ^ (m + 1) / (1 + t) ^ (2 * (m + 1)) * P.eval t) =
        paperH t / (1 + t) ^ (2 * (m + 1)) * P.eval t by
      calc
        _ = paperH t * ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) /
              (1 + t) ^ (2 * (m + 1)) * P.eval t := by ring
        _ = _ := by rw [hsign, mul_one]]
    exact mul_nonneg (div_nonneg (Real.exp_nonneg _) (by positivity)) hPeval

/-! ### Part 2: Constructive proof of Remark 3.1 (degree 6) -/

/-- The Gaussian `N(0, 2)` density `u ↦ (4π)^(-1/2) exp(-u^2 / 4)`. -/
noncomputable def gaussKernel (u : ℝ) : ℝ :=
  (1 / Real.sqrt (4 * Real.pi)) * Real.exp (-u ^ 2 / 4)

/-- Definitional equation for `gaussKernel`. -/
theorem gaussKernel_def :
    gaussKernel = fun u : ℝ ↦ (1 / Real.sqrt (4 * Real.pi)) * Real.exp (-u ^ 2 / 4) := by rfl

/-- Evaluation formula for `gaussKernel`. -/
@[simp]
theorem gaussKernel_apply (u : ℝ) :
    gaussKernel u = (1 / Real.sqrt (4 * Real.pi)) * Real.exp (-u ^ 2 / 4) := by rfl

/-- Difference kernel between the quartic Fourier inverse and `gaussKernel`. -/
noncomputable def diffKernel (ε u : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
      Complex.exp (-((t : ℂ) ^ 2)) * (Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 4) - 1)).re

/-- Definitional equation for `diffKernel`. -/
theorem diffKernel_def (ε : ℝ) :
    diffKernel ε = fun u : ℝ ↦ (2 * Real.pi)⁻¹ *
      (∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
        Complex.exp (-((t : ℂ) ^ 2)) * (Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 4) - 1)).re := by rfl

/-- Evaluation formula for `diffKernel`. -/
@[simp]
theorem diffKernel_apply (ε u : ℝ) :
    diffKernel ε u = (2 * Real.pi)⁻¹ *
      (∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
        Complex.exp (-((t : ℂ) ^ 2)) * (Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 4) - 1)).re := by rfl

/-- Inverse Fourier density of `t ↦ exp(-t^2 - ε t^4)`, decomposed as `gaussKernel + diffKernel`.
-/
noncomputable def quarticKernel (ε u : ℝ) : ℝ :=
  gaussKernel u + diffKernel ε u

/-- Definitional equation for `quarticKernel`. -/
theorem quarticKernel_def (ε : ℝ) :
    quarticKernel ε = fun u : ℝ ↦ gaussKernel u + diffKernel ε u := by rfl

/-- Evaluation formula for `quarticKernel`. -/
@[simp]
theorem quarticKernel_apply (ε u : ℝ) :
    quarticKernel ε u = gaussKernel u + diffKernel ε u := by rfl

/-! #### Elementary analytic bounds and horizontal contour shift for `diffKernel` -/

private theorem norm_cexp_sub_one_le (w : ℂ) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp (max 0 w.re) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * w)) (w * Complex.exp ((s : ℂ) * w)) s := by
    intro s _
    have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * w) w s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w
    simpa [mul_comm] using h1.cexp
  have hint : IntervalIntegrable (fun s : ℝ ↦ w * Complex.exp ((s : ℂ) * w)) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ w * Complex.exp ((s : ℂ) * w)).intervalIntegrable 0 1
  have hsub : Complex.exp w - 1 = ∫ s in (0 : ℝ)..1, w * Complex.exp ((s : ℂ) * w) := by
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  rw [hsub]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖w‖ * Real.exp (max 0 w.re)) (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ ↦ w * Complex.exp ((s : ℂ) * w)) fun s hs ↦ by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [norm_mul, Complex.norm_exp, show ((s : ℂ) * w).re = s * w.re by simp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg w)
      rcases le_total w.re 0 with hw | hw
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hs.1.le hw) (le_max_left _ _)
      · exact le_trans (by nlinarith [hs.2]) (le_max_right _ _)
  simpa using hbound

private theorem sq_add_four_sq_mul_exp_le (x : ℝ) :
    (x ^ 2 + 4) ^ 2 * Real.exp (-x ^ 2 / 2) ≤ 32 * Real.exp (-x ^ 2 / 4) := by
  have hexp := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x ^ 2 / 4) 3
  have hsum : ∑ i ∈ Finset.range 3, (x ^ 2 / 4) ^ i / (i.factorial : ℝ) =
      1 + x ^ 2 / 4 + (x ^ 2 / 4) ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hpoly : (x ^ 2 + 4) ^ 2 ≤ 32 * Real.exp (x ^ 2 / 4) := by nlinarith [hexp, hsum]
  calc
    (x ^ 2 + 4) ^ 2 * Real.exp (-x ^ 2 / 2)
        ≤ 32 * Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
    _ = 32 * (Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 2)) := by ring
    _ = 32 * Real.exp (-x ^ 2 / 4) := by rw [← Real.exp_add]; congr 2; ring

private noncomputable def shiftIntegrand (ε u : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(Complex.I * z * (u : ℂ)) - z ^ 2) * (Complex.exp (-(ε : ℂ) * z ^ 4) - 1)

private theorem differentiable_shiftIntegrand (ε u : ℝ) :
    Differentiable ℂ (shiftIntegrand ε u) := by
  unfold shiftIntegrand; fun_prop

private theorem norm_shiftIntegrand_le {ε u x y : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 48)
    (hy_lo : -2 ≤ y) (hy_hi : y ≤ 0) :
    ‖shiftIntegrand ε u ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      ε * Real.exp (y * u) * Real.exp 4 * (32 * Real.exp (-x ^ 2 / 4)) := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  set w : ℂ := -(ε : ℂ) * z ^ 4
  have hre1 : (-(Complex.I * z * (u : ℂ)) - z ^ 2).re = y * u - x ^ 2 + y ^ 2 := by
    simp [z, pow_two]; ring
  have hrew : w.re = -ε * x ^ 4 + 6 * ε * x ^ 2 * y ^ 2 - ε * y ^ 4 := by
    simp [w, z, pow_succ]; ring
  have hy2 : y ^ 2 ≤ 4 := by nlinarith
  have hwre_le : w.re ≤ x ^ 2 / 2 := by
    have h1 : 0 ≤ ε * x ^ 4 := by positivity
    have h2 : 0 ≤ ε * y ^ 4 := by positivity
    have h3 : 6 * ε * x ^ 2 * y ^ 2 ≤ x ^ 2 / 2 := by
      have : 6 * ε * y ^ 2 ≤ 1 / 2 := by nlinarith
      nlinarith [sq_nonneg x]
    linarith
  have hznorm2 : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
  have hwnorm : ‖w‖ ≤ ε * (x ^ 2 + 4) ^ 2 := by
    rw [show ‖w‖ = ε * ‖z‖ ^ 4 by simp [w, abs_of_pos hε0],
      show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, hznorm2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) hε0.le
  have hexp_w' : ‖Complex.exp w - 1‖ ≤ ε * (x ^ 2 + 4) ^ 2 * Real.exp (x ^ 2 / 2) :=
    le_trans (norm_cexp_sub_one_le w)
      (mul_le_mul hwnorm (Real.exp_le_exp.mpr (max_le (by positivity) hwre_le))
        (Real.exp_nonneg _) (by positivity))
  have hexp1_le : ‖Complex.exp (-(Complex.I * z * (u : ℂ)) - z ^ 2)‖ ≤
      Real.exp (y * u) * Real.exp 4 * Real.exp (-x ^ 2) := by
    rw [Complex.norm_exp, hre1]
    calc
      Real.exp (y * u - x ^ 2 + y ^ 2) ≤ Real.exp (y * u - x ^ 2 + 4) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (y * u) * Real.exp 4 * Real.exp (-x ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc
    ‖shiftIntegrand ε u z‖
        = ‖Complex.exp (-(Complex.I * z * (u : ℂ)) - z ^ 2)‖ * ‖Complex.exp w - 1‖ := norm_mul _ _
    _ ≤ (Real.exp (y * u) * Real.exp 4 * Real.exp (-x ^ 2)) *
          (ε * (x ^ 2 + 4) ^ 2 * Real.exp (x ^ 2 / 2)) :=
        mul_le_mul hexp1_le hexp_w' (norm_nonneg _) (by positivity)
    _ = ε * Real.exp (y * u) * Real.exp 4 *
          ((x ^ 2 + 4) ^ 2 * (Real.exp (-x ^ 2) * Real.exp (x ^ 2 / 2))) := by ring
    _ = ε * Real.exp (y * u) * Real.exp 4 * ((x ^ 2 + 4) ^ 2 * Real.exp (-x ^ 2 / 2)) := by
        rw [← Real.exp_add]; congr 3; ring
    _ ≤ ε * Real.exp (y * u) * Real.exp 4 * (32 * Real.exp (-x ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left (sq_add_four_sq_mul_exp_le x) (by positivity)

private theorem integrable_exp_neg_div_four :
    Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2 / 4)) volume :=
  (integrable_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num)).congr
    (Filter.Eventually.of_forall fun x ↦ by dsimp only; congr 1; ring)

private theorem integral_exp_neg_div_four :
    ∫ x : ℝ, Real.exp (-x ^ 2 / 4) = Real.sqrt (4 * Real.pi) := by
  have hEq : (fun x : ℝ ↦ Real.exp (-x ^ 2 / 4)) = fun x : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * x ^ 2) :=
    funext fun x ↦ by congr 1; ring
  rw [hEq, integral_gaussian (1 / 4 : ℝ)]; congr 1; ring

private theorem integrable_shiftIntegrand_line {ε u y : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 48)
    (hy_lo : -2 ≤ y) (hy_hi : y ≤ 0) :
    Integrable (fun x : ℝ ↦ shiftIntegrand ε u ((x : ℂ) + (y : ℂ) * Complex.I)) volume := by
  have hcont : Continuous (fun x : ℝ ↦ shiftIntegrand ε u ((x : ℂ) + (y : ℂ) * Complex.I)) :=
    (differentiable_shiftIntegrand ε u).continuous.comp
      (Complex.continuous_ofReal.add continuous_const)
  refine (integrable_exp_neg_div_four.const_mul
    (ε * Real.exp (y * u) * Real.exp 4 * 32)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  linarith [norm_shiftIntegrand_le (u := u) (x := x) hε0 hε1 hy_lo hy_hi]

private theorem shift_contour_diffKernel {ε u : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 48) (hu : 0 ≤ u) :
    ∫ t : ℝ, shiftIntegrand ε u (t : ℂ) =
      ∫ t : ℝ, shiftIntegrand ε u ((t : ℂ) + ((-2 : ℝ) : ℂ) * Complex.I) := by
  have hint0 : Integrable (fun x : ℝ ↦ shiftIntegrand ε u (x : ℂ)) volume := by
    simpa using integrable_shiftIntegrand_line (u := u) (y := 0) hε0 hε1 (by norm_num) le_rfl
  have hint2 : Integrable (fun x : ℝ ↦ shiftIntegrand ε u ((x : ℂ) + ((-2 : ℝ) : ℂ) * Complex.I))
      volume :=
    integrable_shiftIntegrand_line (u := u) (y := -2) hε0 hε1 le_rfl (by norm_num)
  have htop := intervalIntegral_tendsto_integral hint0 tendsto_neg_atTop_atBot tendsto_id
  have hbot := intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id
  have hvert : ∀ s : ℝ, s = 1 ∨ s = -1 →
      Tendsto (fun R : ℝ ↦ ∫ y in (-2 : ℝ)..0, shiftIntegrand ε u (((s * R : ℝ) : ℂ) +
        (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro s hs
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine squeeze_zero_norm
      (a := fun R : ℝ ↦ 2 * (ε * Real.exp 4 * (32 * Real.exp (-R ^ 2 / 4)))) (fun R ↦ ?_) ?_
    · have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ε * Real.exp 4 * (32 * Real.exp (-R ^ 2 / 4))) (a := (-2 : ℝ)) (b := 0)
        (f := fun y : ℝ ↦ shiftIntegrand ε u (((s * R : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        fun y hy ↦ by
          rw [Set.uIoc_of_le (by norm_num : (-2 : ℝ) ≤ 0)] at hy
          have h1 := norm_shiftIntegrand_le (u := u) (x := s * R) hε0 hε1 hy.1.le hy.2
          have hyu : Real.exp (y * u) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hy.2 hu)
          rw [show -(s * R) ^ 2 / 4 = -R ^ 2 / 4 by rw [mul_pow, hs2, one_mul]] at h1
          have h2 : ε * Real.exp (y * u) ≤ ε * 1 := mul_le_mul_of_nonneg_left hyu hε0.le
          have h3 := mul_le_mul_of_nonneg_right h2
            (by positivity : 0 ≤ Real.exp 4 * (32 * Real.exp (-R ^ 2 / 4)))
          linarith
      rw [show |(0 : ℝ) - (-2 : ℝ)| = 2 by norm_num] at hb
      linarith
    · have h1 : Tendsto (fun R : ℝ ↦ R ^ 2 / 4) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 4)
      have hsq : Tendsto (fun R : ℝ ↦ -R ^ 2 / 4) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp h1).congr fun R ↦ by dsimp only [Function.comp_apply]; ring
      simpa [mul_assoc, mul_zero] using
        (Real.tendsto_exp_atBot.comp hsq).const_mul (2 * (ε * Real.exp 4 * 32))
  have hrect : ∀ R : ℝ,
      (∫ x in (-R)..R, shiftIntegrand ε u (x : ℂ)) -
        (∫ x in (-R)..R, shiftIntegrand ε u ((x : ℂ) + ((-2 : ℝ) : ℂ) * Complex.I)) =
      Complex.I • (∫ y in (-2 : ℝ)..0, shiftIntegrand ε u ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y in (-2 : ℝ)..0,
          shiftIntegrand ε u (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    intro R
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      (shiftIntegrand ε u) ((-R : ℂ) + ((-2 : ℝ) : ℂ) * Complex.I) (R : ℂ)
      (differentiable_shiftIntegrand ε u).continuous.continuousOn
      (differentiable_shiftIntegrand ε u).differentiableOn
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.neg_im, neg_zero, zero_add, Complex.mul_im, zero_mul,
      Complex.ofReal_zero] at hcauchy
    have hsimp :
        (∫ x in (-R)..R, shiftIntegrand ε u ((x : ℂ) + ((-2 : ℝ) : ℂ) * Complex.I)) -
          (∫ x in (-R)..R, shiftIntegrand ε u (x : ℂ)) +
          Complex.I • (∫ y in (-2 : ℝ)..0, shiftIntegrand ε u ((R : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y in (-2 : ℝ)..0,
            shiftIntegrand ε u (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
      simpa [Complex.ofReal_neg] using hcauchy
    linear_combination -hsimp
  have hdiff_lim :
      Tendsto (fun R : ℝ ↦ (∫ x in (-R)..R, shiftIntegrand ε u (x : ℂ)) -
        (∫ x in (-R)..R, shiftIntegrand ε u ((x : ℂ) + ((-2 : ℝ) : ℂ) * Complex.I)))
        atTop (𝓝 0) := by
    have hsub := ((hvert 1 (Or.inl rfl)).const_smul Complex.I).sub
      ((hvert (-1) (Or.inr rfl)).const_smul Complex.I)
    simp only [smul_zero, sub_zero, one_mul, neg_one_mul] at hsub
    exact hsub.congr fun R ↦ (hrect R).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique (htop.sub hbot) hdiff_lim)

private theorem integral_neg_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ t : ℝ, g (-t) = ∫ t : ℝ, g t := by
  have h := Measure.integral_comp_mul_left g (-1 : ℝ)
  simpa using h

private theorem diffKernel_neg (ε u : ℝ) : diffKernel ε (-u) = diffKernel ε u := by
  rw [diffKernel_apply, diffKernel_apply]
  congr 2
  rw [← integral_neg_real (fun t : ℝ ↦
    Complex.exp (-(Complex.I * (t : ℂ) * ((-u : ℝ) : ℂ))) *
      Complex.exp (-((t : ℂ) ^ 2)) * (Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 4) - 1))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  push_cast
  ring_nf

private noncomputable def diffConst : ℝ :=
  (2 * Real.pi)⁻¹ * Real.exp 4 * (32 * Real.sqrt (4 * Real.pi))

private theorem diffConst_pos : 0 < diffConst := by
  unfold diffConst; positivity

private theorem abs_diffKernel_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 48) (u : ℝ) :
    |diffKernel ε u| ≤ ε * diffConst * Real.exp (-2 * |u|) := by
  have hnonneg : ∀ v : ℝ, 0 ≤ v → |diffKernel ε v| ≤ ε * diffConst * Real.exp (-2 * v) := by
    intro v hv
    have hrew :
        (∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (v : ℂ))) *
          Complex.exp (-((t : ℂ) ^ 2)) * (Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 4) - 1)) =
        ∫ t : ℝ, shiftIntegrand ε v (t : ℂ) :=
      integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; unfold shiftIntegrand; rw [← Complex.exp_add, ← sub_eq_add_neg])
    rw [diffKernel_apply, hrew, shift_contour_diffKernel hε0 hε1 hv,
      abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi))]
    have hint_dom :
        Integrable (fun t : ℝ ↦ ε * Real.exp (-2 * v) * Real.exp 4 * (32 * Real.exp (-t ^ 2 / 4)))
          volume :=
      (integrable_exp_neg_div_four.const_mul (ε * Real.exp (-2 * v) * Real.exp 4 * 32)).congr
        (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)
    have hmono :
        ∫ t : ℝ, ‖shiftIntegrand ε v ((t : ℂ) + ((-2 : ℝ) : ℂ) * Complex.I)‖ ≤
          ∫ t : ℝ, ε * Real.exp (-2 * v) * Real.exp 4 * (32 * Real.exp (-t ^ 2 / 4)) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_dom
        (Filter.Eventually.of_forall fun t ↦
          norm_shiftIntegrand_le (u := v) (x := t) (y := -2) hε0 hε1 le_rfl (by norm_num))
    have hval :
        ∫ t : ℝ, ε * Real.exp (-2 * v) * Real.exp 4 * (32 * Real.exp (-t ^ 2 / 4)) =
          ε * Real.exp (-2 * v) * Real.exp 4 * (32 * Real.sqrt (4 * Real.pi)) := by
      have hEq :
          (fun t : ℝ ↦ ε * Real.exp (-2 * v) * Real.exp 4 * (32 * Real.exp (-t ^ 2 / 4))) =
            fun t : ℝ ↦ (ε * Real.exp (-2 * v) * Real.exp 4 * 32) * Real.exp (-t ^ 2 / 4) :=
        funext fun t ↦ by ring
      rw [hEq, integral_const_mul, integral_exp_neg_div_four]; ring
    have hstep := le_trans (Complex.abs_re_le_norm _)
      (le_trans (norm_integral_le_integral_norm _) (hval ▸ hmono))
    have hmul := mul_le_mul_of_nonneg_left hstep
      (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
    unfold diffConst; linarith
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]; exact hnonneg u hu
  · rw [abs_of_nonpos hu, ← diffKernel_neg ε u]; exact hnonneg (-u) (neg_nonneg.mpr hu)

/-! #### Continuity, integrability, and Fourier inversion of `quarticKernel` -/

private theorem integrable_exp_neg_sq_complex :
    Integrable (fun t : ℝ ↦ Complex.exp (-((t : ℂ) ^ 2))) volume := by
  refine (integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Complex.norm_exp, show (-((t : ℂ) ^ 2)).re = -1 * t ^ 2 by simp [sq]]

private theorem integrable_quarticCharFun {ε : ℝ} (hε : 0 ≤ ε) :
    Integrable (fun t : ℝ ↦ Complex.exp (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4)) volume := by
  refine (integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Complex.norm_exp,
    show (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4).re = -t ^ 2 - ε * t ^ 4 by simp [pow_succ]]
  exact Real.exp_le_exp.mpr (by nlinarith [pow_nonneg (sq_nonneg t) 2])

private theorem continuous_diffKernel {ε : ℝ} (hε : 0 ≤ ε) : Continuous (diffKernel ε) := by
  have hbound : Integrable (fun t : ℝ ↦ 2 * Real.exp (-t ^ 2)) volume :=
    ((integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one).const_mul 2).congr
      (Filter.Eventually.of_forall fun t ↦ by simp)
  have hint_cont :
      Continuous (fun u : ℝ ↦ ∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
        Complex.exp (-((t : ℂ) ^ 2)) * (Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 4) - 1)) := by
    refine continuous_of_dominated (bound := fun t : ℝ ↦ 2 * Real.exp (-t ^ 2))
      (fun u ↦ by fun_prop) (fun u ↦ Filter.Eventually.of_forall fun t ↦ ?_) hbound
      (Filter.Eventually.of_forall fun t ↦ by fun_prop)
    have h1 : ‖Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have h2 : ‖Complex.exp (-((t : ℂ) ^ 2))‖ = Real.exp (-t ^ 2) := by
      rw [Complex.norm_exp]; simp [sq]
    have h3 : ‖Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 4) - 1‖ ≤ 2 := by
      have hle1 : ‖Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 4)‖ ≤ 1 := by
        rw [Complex.norm_exp,
          show (-(ε : ℂ) * (t : ℂ) ^ 4).re = -ε * t ^ 4 by simp [pow_succ]]
        exact Real.exp_le_one_iff.mpr (by nlinarith [pow_nonneg (sq_nonneg t) 2])
      have hsub := norm_sub_le (Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 4)) 1
      rw [norm_one] at hsub
      linarith
    rw [norm_mul, norm_mul, h1, one_mul, h2]
    nlinarith [Real.exp_nonneg (-t ^ 2)]
  rw [diffKernel_def]
  exact continuous_const.mul (Complex.continuous_re.comp hint_cont)

private theorem continuous_gaussKernel : Continuous gaussKernel := by
  rw [gaussKernel_def]; fun_prop

private theorem continuous_quarticKernel {ε : ℝ} (hε : 0 ≤ ε) : Continuous (quarticKernel ε) :=
  continuous_gaussKernel.add (continuous_diffKernel hε)

private theorem integrable_gaussKernel : Integrable gaussKernel volume := by
  rw [gaussKernel_def]; exact integrable_exp_neg_div_four.const_mul _

private theorem integrable_exp_neg_abs : Integrable (fun u : ℝ ↦ Real.exp (-|u|)) volume :=
  ((integrable_laplaceIterDensity 0).const_mul 2).congr
    (Filter.Eventually.of_forall fun u ↦ by dsimp only; rw [laplaceIterDensity_zero]; ring)

private theorem integral_exp_neg_abs : ∫ u : ℝ, Real.exp (-|u|) = 2 := by
  have hEq : (fun x : ℝ ↦ Real.exp (-|x|)) = fun x : ℝ ↦ 2 * laplaceIterDensity 0 x :=
    funext fun x ↦ by rw [laplaceIterDensity_zero]; ring
  rw [hEq, integral_const_mul, integral_laplaceIterDensity 0, mul_one]

private theorem integrable_diffKernel {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 48) :
    Integrable (diffKernel ε) volume := by
  refine (integrable_exp_neg_abs.const_mul (ε * diffConst)).mono'
    (continuous_diffKernel hε0.le).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs]
  exact le_trans (abs_diffKernel_le hε0 hε1 u)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [abs_nonneg u]))
      (mul_nonneg hε0.le diffConst_pos.le))

private theorem integrable_quarticKernel {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 48) :
    Integrable (quarticKernel ε) volume :=
  integrable_gaussKernel.add (integrable_diffKernel hε0 hε1)

private theorem gaussKernel_eq_fourierInv (u : ℝ) :
    gaussKernel u = (2 * Real.pi)⁻¹ *
      (∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
        Complex.exp (-((t : ℂ) ^ 2))).re := by
  have hg := fourierIntegral_gaussian (b := (1 : ℂ)) (by simp) (-(u : ℂ))
  have hlhs :
      (∫ t : ℝ, Complex.exp (Complex.I * (-(u : ℂ)) * (t : ℂ)) *
        Complex.exp (-1 * (t : ℂ) ^ 2)) =
      ∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
        Complex.exp (-((t : ℂ) ^ 2)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      dsimp only
      congr 1
      · congr 1; ring
      · congr 1; ring)
  rw [hlhs] at hg
  have hrhs :
      ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) * Complex.exp (-(-(u : ℂ)) ^ 2 / (4 * 1)) =
      ((Real.sqrt Real.pi * Real.exp (-u ^ 2 / 4) : ℝ) : ℂ) := by
    rw [div_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
    rw [show Complex.exp (-(-(u : ℂ)) ^ 2 / (4 * 1)) = (Real.exp (-u ^ 2 / 4) : ℂ) by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring, Complex.ofReal_mul]
  rw [hg, hrhs, Complex.ofReal_re, gaussKernel_apply]
  have hsqrt4 : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [hsqrt4]
  field_simp [hsqrt_pos.ne', Real.pi_pos.ne']
  nlinarith [hpi]

private theorem quarticKernel_ofReal_eq_fourierInv {ε : ℝ} (hε : 0 ≤ ε) (u : ℝ) :
    (quarticKernel ε u : ℂ) =
      𝓕⁻ (fun v : ℝ ↦ Complex.exp (-(((-2 * Real.pi * v : ℝ) : ℂ) ^ 2) -
        (ε : ℂ) * ((-2 * Real.pi * v : ℝ) : ℂ) ^ 4)) u := by
  have hint1 : Integrable (fun t : ℝ ↦
      Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * Complex.exp (-((t : ℂ) ^ 2))) volume :=
    integrable_exp_neg_sq_complex.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun t ↦ by
      rw [norm_mul, Complex.norm_exp, show (-(Complex.I * (t : ℂ) * (u : ℂ))).re = 0 by simp,
        Real.exp_zero, one_mul])
  have hint2 : Integrable (fun t : ℝ ↦
      Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
        Complex.exp (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4)) volume :=
    (integrable_quarticCharFun hε).norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun t ↦ by
      rw [norm_mul, Complex.norm_exp, show (-(Complex.I * (t : ℂ) * (u : ℂ))).re = 0 by simp,
        Real.exp_zero, one_mul])
  have hsum :
      (∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * Complex.exp (-((t : ℂ) ^ 2))) +
        (∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * Complex.exp (-((t : ℂ) ^ 2)) *
          (Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 4) - 1)) =
      ∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
        Complex.exp (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4) := by
    have hdiff_eq :
        (fun t : ℝ ↦ Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * Complex.exp (-((t : ℂ) ^ 2)) *
          (Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 4) - 1)) =
        fun t : ℝ ↦
          Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
            Complex.exp (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4) -
          Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * Complex.exp (-((t : ℂ) ^ 2)) :=
      funext fun t ↦ by rw [sub_eq_add_neg (-((t : ℂ) ^ 2)), Complex.exp_add, neg_mul]; ring
    rw [hdiff_eq, integral_sub hint2 hint1]; ring
  have hre : quarticKernel ε u = (2 * Real.pi)⁻¹ *
      (∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
        Complex.exp (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4)).re := by
    rw [quarticKernel_apply, gaussKernel_eq_fourierInv, diffKernel_apply, ← mul_add,
      ← Complex.add_re, hsum]
  have hconj :
      starRingEnd ℂ (∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
        Complex.exp (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4)) =
      ∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
        Complex.exp (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4) := by
    rw [← integral_conj, ← integral_neg_real (fun t : ℝ ↦
      Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
        Complex.exp (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
    simp only [map_neg, map_sub, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring_nf
  have him :
      (∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
        Complex.exp (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4)).im = 0 := by
    have h := congr_arg Complex.im hconj
    simp only [Complex.conj_im] at h; linarith
  have hreal :
      (((∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
        Complex.exp (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4)).re : ℝ) : ℂ) =
      ∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
        Complex.exp (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4) :=
    Complex.ext (by simp) (by simp [him])
  have hsub := Measure.integral_comp_mul_left (fun t : ℝ ↦
    Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
      Complex.exp (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4)) (-2 * Real.pi)
  rw [abs_inv, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos] at hsub
  rw [hre, Complex.ofReal_mul, hreal, Real.fourierInv_eq',
    show (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      (∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
        Complex.exp (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4)) =
      ((2 * Real.pi)⁻¹ : ℝ) •
      (∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) *
        Complex.exp (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4)) by rw [Complex.real_smul],
    ← hsub]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  congr 1; congr 1; push_cast; ring

private theorem fourier_quarticKernel {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 48) (t : ℝ) :
    ∫ u : ℝ, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * (quarticKernel ε u : ℂ) =
      Complex.exp (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4) := by
  let f : ℝ → ℂ := fun v ↦
    Complex.exp (-(((-2 * Real.pi * v : ℝ) : ℂ) ^ 2) -
      (ε : ℂ) * ((-2 * Real.pi * v : ℝ) : ℂ) ^ 4)
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hf_int : Integrable f volume :=
    (integrable_quarticCharFun hε0.le).comp_mul_left'
      (show (-2 * Real.pi : ℝ) ≠ 0 by positivity)
  have hinv_eq : 𝓕⁻ f = fun u : ℝ ↦ (quarticKernel ε u : ℂ) :=
    funext fun u ↦ (quarticKernel_ofReal_eq_fourierInv hε0.le u).symm
  have hf_fourier_eq : 𝓕 f = fun u : ℝ ↦ (quarticKernel ε (-u) : ℂ) := by
    ext u
    rw [Real.fourier_eq', quarticKernel_ofReal_eq_fourierInv hε0.le (-u), Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    congr 1; congr 1; push_cast; ring
  have hf_fourier_int : Integrable (𝓕 f) volume := by
    rw [hf_fourier_eq]
    exact (Complex.ofRealCLM.integrable_comp (integrable_quarticKernel hε0 hε1)).comp_neg
  have heval := congr_fun (hf_cont.fourier_fourierInv_eq hf_int hf_fourier_int) (-t / (2 * Real.pi))
  rw [Real.fourier_eq', hinv_eq] at heval
  have hlhs :
      ∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * inner ℝ u (-t / (2 * Real.pi))) * Complex.I) •
        (quarticKernel ε u : ℂ) =
      ∫ u : ℝ, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * (quarticKernel ε u : ℂ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    congr 1; congr 1; push_cast; field_simp [Real.pi_pos.ne']
  have hrhs : f (-t / (2 * Real.pi)) = Complex.exp (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4) := by
    dsimp only [f]
    rw [show -2 * Real.pi * (-t / (2 * Real.pi)) = t by field_simp [Real.pi_pos.ne']]
  rw [← hlhs, ← hrhs]
  exact heval

/-! #### Explicit parameter `degSixEps`, strictly positive density, and probability measure -/

private noncomputable def gaussLaplaceConst : ℝ :=
  ∫ u : ℝ, gaussKernel u * Real.exp (-|u|)

private theorem integrable_gaussKernel_mul_exp_neg_abs :
    Integrable (fun u : ℝ ↦ gaussKernel u * Real.exp (-|u|)) volume := by
  refine integrable_gaussKernel.mono'
    (continuous_gaussKernel.mul
      (Real.continuous_exp.comp continuous_abs.neg)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  have hg : 0 ≤ gaussKernel u := by rw [gaussKernel_apply]; positivity
  have he : Real.exp (-|u|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg u])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg (Real.exp_nonneg _))]
  exact mul_le_of_le_one_right hg he

private theorem gaussLaplaceConst_pos : 0 < gaussLaplaceConst := by
  have hcont : Continuous (fun u : ℝ ↦ gaussKernel u * Real.exp (-|u|)) :=
    continuous_gaussKernel.mul (Real.continuous_exp.comp continuous_abs.neg)
  have hpos : ∀ u : ℝ, 0 < gaussKernel u * Real.exp (-|u|) := fun u ↦ by
    rw [gaussKernel_apply]; positivity
  exact integral_pos_of_integrable_nonneg_ne_zero hcont integrable_gaussKernel_mul_exp_neg_abs
    (fun u ↦ (hpos u).le) (x := 0) (hpos 0).ne'

/-- Explicit positive perturbation parameter for the degree-6 characteristic function. -/
noncomputable def degSixEps : ℝ :=
  min (1 / 48) (gaussLaplaceConst / (8 * diffConst))

private theorem degSixEps_def :
    degSixEps = min (1 / 48) (gaussLaplaceConst / (8 * diffConst)) := by rfl

/-- Strict positivity of `degSixEps`. -/
theorem degSixEps_pos : 0 < degSixEps := by
  rw [degSixEps_def]
  exact lt_min (by norm_num) (div_pos gaussLaplaceConst_pos (by linarith [diffConst_pos]))

private theorem degSixEps_le : degSixEps ≤ 1 / 48 := by
  rw [degSixEps_def]; exact min_le_left _ _

private theorem four_mul_degSixEps_mul_diffConst_le :
    4 * degSixEps * diffConst ≤ gaussLaplaceConst / 2 := by
  have h8 : 0 < 8 * diffConst := by linarith [diffConst_pos]
  have hmul := mul_le_mul_of_nonneg_right
    (show degSixEps ≤ gaussLaplaceConst / (8 * diffConst) by
      rw [degSixEps_def]; exact min_le_right _ _)
    h8.le
  rw [div_mul_cancel₀ _ h8.ne'] at hmul; linarith

/-- The convolution density of the compound Poisson(1)–Laplace(1) distribution with `quarticKernel`.
-/
noncomputable def degSixDensity (ε x : ℝ) : ℝ :=
  Real.exp (-1) * quarticKernel ε x + ∫ u : ℝ, quarticKernel ε u * cpLaplaceDensity (x - u)

/-- Definitional equation for `degSixDensity`. -/
theorem degSixDensity_def (ε : ℝ) :
    degSixDensity ε = fun x : ℝ ↦
      Real.exp (-1) * quarticKernel ε x +
        ∫ u : ℝ, quarticKernel ε u * cpLaplaceDensity (x - u) := by rfl

/-- Evaluation formula for `degSixDensity`. -/
@[simp]
theorem degSixDensity_apply (ε x : ℝ) :
    degSixDensity ε x =
      Real.exp (-1) * quarticKernel ε x +
        ∫ u : ℝ, quarticKernel ε u * cpLaplaceDensity (x - u) := by rfl

private theorem integrable_gaussKernel_mul_cpLaplace (x : ℝ) :
    Integrable (fun u : ℝ ↦ gaussKernel u * cpLaplaceDensity (x - u)) volume := by
  have hdom : Integrable (fun u : ℝ ↦
      cpLaplaceDensity x * ((1 / Real.sqrt (4 * Real.pi)) * Real.exp 2) *
        Real.exp (-u ^ 2 / 8)) volume :=
    ((integrable_exp_neg_mul_sq (b := (1 / 8 : ℝ)) (by norm_num)).const_mul
      (cpLaplaceDensity x * ((1 / Real.sqrt (4 * Real.pi)) * Real.exp 2))).congr
      (Filter.Eventually.of_forall fun u ↦ by dsimp only; congr 2; ring)
  refine hdom.mono'
    (continuous_gaussKernel.mul
      (continuous_cpLaplaceDensity.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  have hg : 0 ≤ gaussKernel u := by rw [gaussKernel_apply]; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg (cpLaplaceDensity_pos _).le)]
  have hexp_le : -u ^ 2 / 4 + |u| ≤ 2 - u ^ 2 / 8 := by nlinarith [sq_nonneg (|u| - 4), sq_abs u]
  calc
    gaussKernel u * cpLaplaceDensity (x - u)
        ≤ gaussKernel u * (Real.exp |u| * cpLaplaceDensity x) :=
          mul_le_mul_of_nonneg_left (harnack_upper_cpLaplaceDensity x u) hg
    _ = cpLaplaceDensity x * (1 / Real.sqrt (4 * Real.pi)) * Real.exp (-u ^ 2 / 4 + |u|) := by
          rw [gaussKernel_apply, Real.exp_add]; ring
    _ ≤ cpLaplaceDensity x * (1 / Real.sqrt (4 * Real.pi)) * Real.exp (2 - u ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
            (mul_nonneg (cpLaplaceDensity_pos x).le (by positivity))
    _ = cpLaplaceDensity x * ((1 / Real.sqrt (4 * Real.pi)) * Real.exp 2) *
          Real.exp (-u ^ 2 / 8) := by
          rw [sub_eq_add_neg, Real.exp_add, ← neg_div]; ring

private theorem integrable_diffKernel_mul_cpLaplace {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 48)
    (x : ℝ) :
    Integrable (fun u : ℝ ↦ diffKernel ε u * cpLaplaceDensity (x - u)) volume := by
  refine (integrable_exp_neg_abs.const_mul (ε * diffConst * cpLaplaceDensity x)).mono'
    ((continuous_diffKernel hε0.le).mul
      (continuous_cpLaplaceDensity.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cpLaplaceDensity_pos _)]
  calc
    |diffKernel ε u| * cpLaplaceDensity (x - u)
        ≤ (ε * diffConst * Real.exp (-2 * |u|)) * (Real.exp |u| * cpLaplaceDensity x) :=
          mul_le_mul (abs_diffKernel_le hε0 hε1 u) (harnack_upper_cpLaplaceDensity x u)
            (cpLaplaceDensity_pos _).le
            (mul_nonneg (mul_nonneg hε0.le diffConst_pos.le) (Real.exp_nonneg _))
    _ = ε * diffConst * cpLaplaceDensity x * (Real.exp (-2 * |u|) * Real.exp |u|) := by ring
    _ = ε * diffConst * cpLaplaceDensity x * Real.exp (-|u|) := by
          rw [← Real.exp_add]; congr 2; ring

/-- Pointwise strict positivity of `degSixDensity degSixEps`. -/
theorem degSixDensity_pos (x : ℝ) : 0 < degSixDensity degSixEps x := by
  have hsplit :
      degSixDensity degSixEps x =
        (Real.exp (-1) * gaussKernel x + ∫ u : ℝ, gaussKernel u * cpLaplaceDensity (x - u)) +
        (Real.exp (-1) * diffKernel degSixEps x +
          ∫ u : ℝ, diffKernel degSixEps u * cpLaplaceDensity (x - u)) := by
    rw [degSixDensity_apply, quarticKernel_apply,
      show (fun u : ℝ ↦ quarticKernel degSixEps u * cpLaplaceDensity (x - u)) =
        fun u : ℝ ↦ gaussKernel u * cpLaplaceDensity (x - u) +
          diffKernel degSixEps u * cpLaplaceDensity (x - u) from
        funext fun u ↦ by rw [quarticKernel_apply, add_mul],
      integral_add (integrable_gaussKernel_mul_cpLaplace x)
        (integrable_diffKernel_mul_cpLaplace degSixEps_pos degSixEps_le x)]
    ring
  have hgauss_lb :
      gaussLaplaceConst * cpLaplaceDensity x ≤
        Real.exp (-1) * gaussKernel x + ∫ u : ℝ, gaussKernel u * cpLaplaceDensity (x - u) := by
    have hterm1 : 0 ≤ Real.exp (-1) * gaussKernel x := by rw [gaussKernel_apply]; positivity
    have hterm2 :
        gaussLaplaceConst * cpLaplaceDensity x ≤
          ∫ u : ℝ, gaussKernel u * cpLaplaceDensity (x - u) := by
      rw [show gaussLaplaceConst * cpLaplaceDensity x =
          ∫ u : ℝ, gaussKernel u * (Real.exp (-|u|) * cpLaplaceDensity x) by
        unfold gaussLaplaceConst; rw [← integral_mul_const]
        exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by dsimp only; ring)]
      refine integral_mono
        ((integrable_gaussKernel_mul_exp_neg_abs.mul_const (cpLaplaceDensity x)).congr
          (Filter.Eventually.of_forall fun u ↦ by dsimp only; ring))
        (integrable_gaussKernel_mul_cpLaplace x) fun u ↦
          mul_le_mul_of_nonneg_left (harnack_lower_cpLaplaceDensity x u)
            (by rw [gaussKernel_apply]; positivity)
    linarith
  have hp1 :
      |Real.exp (-1) * diffKernel degSixEps x| ≤
        2 * degSixEps * diffConst * cpLaplaceDensity x := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp2 : Real.exp (-2 * |x|) ≤ Real.exp (-|x|) :=
      Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
    have hcp2 : Real.exp (-1) * Real.exp (-2 * |x|) ≤ 2 * cpLaplaceDensity x := by
      linarith [cpLaplaceDensity_ge_exp_mul_laplace x,
        mul_le_mul_of_nonneg_left hexp2 (Real.exp_nonneg (-1))]
    calc
      Real.exp (-1) * |diffKernel degSixEps x|
          ≤ Real.exp (-1) * (degSixEps * diffConst * Real.exp (-2 * |x|)) :=
            mul_le_mul_of_nonneg_left (abs_diffKernel_le degSixEps_pos degSixEps_le x)
              (Real.exp_nonneg _)
      _ = degSixEps * diffConst * (Real.exp (-1) * Real.exp (-2 * |x|)) := by ring
      _ ≤ degSixEps * diffConst * (2 * cpLaplaceDensity x) :=
            mul_le_mul_of_nonneg_left hcp2 (mul_nonneg degSixEps_pos.le diffConst_pos.le)
      _ = 2 * degSixEps * diffConst * cpLaplaceDensity x := by ring
  have hp2 :
      |∫ u : ℝ, diffKernel degSixEps u * cpLaplaceDensity (x - u)| ≤
        2 * degSixEps * diffConst * cpLaplaceDensity x := by
    calc
      |∫ u : ℝ, diffKernel degSixEps u * cpLaplaceDensity (x - u)|
          ≤ ∫ u : ℝ, |diffKernel degSixEps u * cpLaplaceDensity (x - u)| := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm
                (fun u : ℝ ↦ diffKernel degSixEps u * cpLaplaceDensity (x - u))
      _ ≤ ∫ u : ℝ, degSixEps * diffConst * cpLaplaceDensity x * Real.exp (-|u|) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_exp_neg_abs.const_mul _) (Filter.Eventually.of_forall fun u ↦ ?_)
            dsimp only
            rw [abs_mul, abs_of_pos (cpLaplaceDensity_pos _)]
            have hnn : 0 ≤ degSixEps * diffConst * Real.exp (-2 * |u|) :=
              mul_nonneg (mul_nonneg degSixEps_pos.le diffConst_pos.le) (Real.exp_nonneg _)
            calc
              |diffKernel degSixEps u| * cpLaplaceDensity (x - u)
                  ≤ (degSixEps * diffConst * Real.exp (-2 * |u|)) *
                      (Real.exp |u| * cpLaplaceDensity x) :=
                    mul_le_mul (abs_diffKernel_le degSixEps_pos degSixEps_le u)
                      (harnack_upper_cpLaplaceDensity x u) (cpLaplaceDensity_pos _).le hnn
              _ = degSixEps * diffConst * cpLaplaceDensity x *
                    (Real.exp (-2 * |u|) * Real.exp |u|) := by ring
              _ = degSixEps * diffConst * cpLaplaceDensity x * Real.exp (-|u|) := by
                    rw [← Real.exp_add]; congr 2; ring
      _ = degSixEps * diffConst * cpLaplaceDensity x * ∫ u : ℝ, Real.exp (-|u|) :=
            integral_const_mul _ _
      _ = 2 * degSixEps * diffConst * cpLaplaceDensity x := by rw [integral_exp_neg_abs]; ring
  have hdiff_ub :
      |Real.exp (-1) * diffKernel degSixEps x +
        ∫ u : ℝ, diffKernel degSixEps u * cpLaplaceDensity (x - u)| ≤
      4 * degSixEps * diffConst * cpLaplaceDensity x := by
    linarith [abs_add_le (Real.exp (-1) * diffKernel degSixEps x)
      (∫ u : ℝ, diffKernel degSixEps u * cpLaplaceDensity (x - u))]
  have h4 := mul_le_mul_of_nonneg_right four_mul_degSixEps_mul_diffConst_le
    (cpLaplaceDensity_pos x).le
  have habs := neg_abs_le (Real.exp (-1) * diffKernel degSixEps x +
    ∫ u : ℝ, diffKernel degSixEps u * cpLaplaceDensity (x - u))
  have hpos : 0 < (gaussLaplaceConst / 2) * cpLaplaceDensity x :=
    mul_pos (half_pos gaussLaplaceConst_pos) (cpLaplaceDensity_pos x)
  linarith

private theorem integrable_prod_quartic_cp {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 48) :
    Integrable (fun p : ℝ × ℝ ↦ quarticKernel ε p.2 * cpLaplaceDensity (p.1 - p.2))
      (volume.prod volume) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ quarticKernel ε p.2 * cpLaplaceDensity (p.1 - p.2)) :=
    ((continuous_quarticKernel hε0.le).comp continuous_snd).mul
      (continuous_cpLaplaceDensity.comp (continuous_fst.sub continuous_snd))
  rw [integrable_prod_iff' hcont.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun u ↦
    (integrable_cpLaplaceDensity.comp_sub_right u).const_mul (quarticKernel ε u), ?_⟩
  have hEq :
      (fun u : ℝ ↦ ∫ x : ℝ, ‖quarticKernel ε u * cpLaplaceDensity (x - u)‖) =
        fun u : ℝ ↦ (1 - Real.exp (-1)) * ‖quarticKernel ε u‖ := by
    ext u
    have hnorm :
        (fun x : ℝ ↦ ‖quarticKernel ε u * cpLaplaceDensity (x - u)‖) =
          fun x : ℝ ↦ ‖quarticKernel ε u‖ * cpLaplaceDensity (x - u) :=
      funext fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (cpLaplaceDensity_pos _)]
    rw [hnorm, integral_const_mul, integral_sub_right_eq_self, integral_cpLaplaceDensity]; ring
  rw [hEq]
  exact (integrable_quarticKernel hε0 hε1).norm.const_mul _

private theorem integrable_degSixDensity {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 48) :
    Integrable (degSixDensity ε) volume := by
  rw [degSixDensity_def]
  exact ((integrable_quarticKernel hε0 hε1).const_mul _).add
    (integrable_prod_quartic_cp hε0 hε1).integral_prod_left

private theorem measurable_degSixDensity {ε : ℝ} (hε0 : 0 < ε) :
    Measurable (degSixDensity ε) := by
  rw [degSixDensity_def]
  have hcont : Continuous (fun p : ℝ × ℝ ↦ quarticKernel ε p.2 * cpLaplaceDensity (p.1 - p.2)) :=
    ((continuous_quarticKernel hε0.le).comp continuous_snd).mul
      (continuous_cpLaplaceDensity.comp (continuous_fst.sub continuous_snd))
  exact ((continuous_const.mul (continuous_quarticKernel hε0.le)).measurable).add
    (hcont.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable

private theorem fourier_degSixDensity {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 48) (t : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (degSixDensity ε x : ℂ) =
      Complex.exp (1 / (1 + (t : ℂ) ^ 2) - 1 - (t : ℂ) ^ 2 - (ε : ℂ) * (t : ℂ) ^ 4) := by
  have hint_prod_c :
      Integrable (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ)) *
        ((quarticKernel ε p.2 * cpLaplaceDensity (p.1 - p.2) : ℝ) : ℂ)) (volume.prod volume) := by
    refine (integrable_prod_quartic_cp hε0 hε1).norm.mono' ?_
      (Filter.Eventually.of_forall fun p ↦ by
        rw [norm_mul, Complex.norm_exp, show (Complex.I * (t : ℂ) * (p.1 : ℂ)).re = 0 by simp,
          Real.exp_zero, one_mul, Complex.norm_real])
    have hc : Continuous (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ)) *
          ((quarticKernel ε p.2 * cpLaplaceDensity (p.1 - p.2) : ℝ) : ℂ)) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).mul
        (Complex.continuous_ofReal.comp
          (((continuous_quarticKernel hε0.le).comp continuous_snd).mul
            (continuous_cpLaplaceDensity.comp (continuous_fst.sub continuous_snd))))
    exact hc.aestronglyMeasurable
  have hint_term1 :
      Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        ((Real.exp (-1) * quarticKernel ε x : ℝ) : ℂ)) volume :=
    ((integrable_quarticKernel hε0 hε1).const_mul (Real.exp (-1))).norm.mono'
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_quarticKernel hε0.le)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_mul, Complex.norm_exp, show (Complex.I * (t : ℂ) * (x : ℂ)).re = 0 by simp,
          Real.exp_zero, one_mul, Complex.norm_real])
  have hint_term2 :
      Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        ((∫ u : ℝ, quarticKernel ε u * cpLaplaceDensity (x - u) : ℝ) : ℂ)) volume := by
    have hmeas_conv : Measurable (fun x : ℝ ↦ ∫ u : ℝ, quarticKernel ε u *
        cpLaplaceDensity (x - u)) :=
      ((((continuous_quarticKernel hε0.le).comp continuous_snd).mul
        (continuous_cpLaplaceDensity.comp
          (continuous_fst.sub continuous_snd))).stronglyMeasurable.integral_prod_right'
        (ν := (volume : Measure ℝ))).measurable
    refine (integrable_prod_quartic_cp hε0 hε1).integral_prod_left.norm.mono'
      (((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable.mul
        (Complex.continuous_ofReal.measurable.comp hmeas_conv)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_mul, Complex.norm_exp, show (Complex.I * (t : ℂ) * (x : ℂ)).re = 0 by simp,
          Real.exp_zero, one_mul, Complex.norm_real])
  rw [show (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (degSixDensity ε x : ℂ)) =
      fun x : ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
          ((Real.exp (-1) * quarticKernel ε x : ℝ) : ℂ) +
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
          ((∫ u : ℝ, quarticKernel ε u * cpLaplaceDensity (x - u) : ℝ) : ℂ) from
      funext fun x ↦ by rw [degSixDensity_apply, Complex.ofReal_add, mul_add],
    integral_add hint_term1 hint_term2]
  have h1 :
      ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        ((Real.exp (-1) * quarticKernel ε x : ℝ) : ℂ) =
      Complex.exp (-1) * Complex.exp (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4) := by
    rw [show (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        ((Real.exp (-1) * quarticKernel ε x : ℝ) : ℂ)) =
      fun x : ℝ ↦ Complex.exp (-1) *
        (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (quarticKernel ε x : ℂ)) from
      funext fun x ↦ by rw [Complex.ofReal_mul, Complex.ofReal_exp]; push_cast; ring,
      integral_const_mul, fourier_quarticKernel hε0 hε1 t]
  have h2 :
      ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        ((∫ u : ℝ, quarticKernel ε u * cpLaplaceDensity (x - u) : ℝ) : ℂ) =
      Complex.exp (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4) *
        (Complex.exp (1 / (1 + (t : ℂ) ^ 2) - 1) - Complex.exp (-1)) := by
    have hpull :
        ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
          ((∫ u : ℝ, quarticKernel ε u * cpLaplaceDensity (x - u) : ℝ) : ℂ) =
        ∫ x : ℝ, ∫ u : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
          ((quarticKernel ε u * cpLaplaceDensity (x - u) : ℝ) : ℂ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      have hslice : Integrable (fun u : ℝ ↦ quarticKernel ε u * cpLaplaceDensity (x - u))
          volume := by
        rw [show (fun u : ℝ ↦ quarticKernel ε u * cpLaplaceDensity (x - u)) =
            fun u : ℝ ↦ gaussKernel u * cpLaplaceDensity (x - u) +
              diffKernel ε u * cpLaplaceDensity (x - u) from
          funext fun u ↦ by rw [quarticKernel_apply, add_mul]]
        exact (integrable_gaussKernel_mul_cpLaplace x).add
          (integrable_diffKernel_mul_cpLaplace hε0 hε1 x)
      change Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        Complex.ofRealCLM (∫ u : ℝ, quarticKernel ε u * cpLaplaceDensity (x - u)) = _
      rw [← Complex.ofRealCLM.integral_comp_comm hslice, ← integral_const_mul]; rfl
    rw [hpull, integral_integral_swap hint_prod_c]
    have hinner : ∀ u : ℝ,
        ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
          ((quarticKernel ε u * cpLaplaceDensity (x - u) : ℝ) : ℂ) =
        (Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * (quarticKernel ε u : ℂ)) *
          (∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (cpLaplaceDensity x : ℂ)) := by
      intro u
      rw [← integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
          ((quarticKernel ε u * cpLaplaceDensity (x - u) : ℝ) : ℂ)) u]
      rw [show (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * ((x + u : ℝ) : ℂ)) *
          ((quarticKernel ε u * cpLaplaceDensity (x + u - u) : ℝ) : ℂ)) =
        fun x : ℝ ↦ (Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * (quarticKernel ε u : ℂ)) *
          (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (cpLaplaceDensity x : ℂ)) from
        funext fun x ↦ by
          rw [add_sub_cancel_right, Complex.ofReal_add, Complex.ofReal_mul, mul_add,
            Complex.exp_add]; ring,
        integral_const_mul]
    simp_rw [hinner]
    rw [integral_mul_const, fourier_quarticKernel hε0 hε1 t, fourier_cpLaplaceDensity t]
  rw [h1, h2]
  have hexp_mul :
      Complex.exp (-((t : ℂ) ^ 2) - (ε : ℂ) * (t : ℂ) ^ 4) *
        Complex.exp (1 / (1 + (t : ℂ) ^ 2) - 1) =
      Complex.exp (1 / (1 + (t : ℂ) ^ 2) - 1 - (t : ℂ) ^ 2 - (ε : ℂ) * (t : ℂ) ^ 4) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination hexp_mul

private theorem integral_degSixDensity_eq_one :
    ∫ x : ℝ, degSixDensity degSixEps x = 1 := by
  have h := fourier_degSixDensity degSixEps_pos degSixEps_le 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_one, sub_self] at h
  have hreal : (∫ x : ℝ, (degSixDensity degSixEps x : ℂ)) =
      ((∫ x : ℝ, degSixDensity degSixEps x : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (integrable_degSixDensity degSixEps_pos degSixEps_le)
  rw [hreal] at h
  exact Complex.ofReal_injective h

/-- The explicit non-degenerate probability measure witnessing Remark 3.1 with degree 6. -/
noncomputable def degSixMeasure : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (degSixDensity degSixEps x))

/-- Definitional equation for `degSixMeasure`. -/
theorem degSixMeasure_def :
    degSixMeasure = volume.withDensity (fun x ↦ ENNReal.ofReal (degSixDensity degSixEps x)) := by
  rfl

/-- `degSixMeasure` is a probability measure. -/
instance isProbabilityMeasure_degSixMeasure : IsProbabilityMeasure degSixMeasure := by
  constructor
  rw [degSixMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_degSixDensity degSixEps_pos degSixEps_le)
      (Filter.Eventually.of_forall fun x ↦ (degSixDensity_pos x).le),
    integral_degSixDensity_eq_one, ENNReal.ofReal_one]

/-- `degSixMeasure` is non-degenerate. -/
theorem isNonDegenerate_degSixMeasure : IsNonDegenerate degSixMeasure := by
  refine isNonDegenerate_of_ne_dirac fun c hc ↦ ?_
  have h0 : degSixMeasure {c} = 0 := by
    rw [degSixMeasure_def, withDensity_apply _ (measurableSet_singleton c)]; simp
  rw [hc, Measure.dirac_apply' c (measurableSet_singleton c),
    Set.indicator_of_mem (rfl : c ∈ {c}), Pi.one_apply] at h0
  exact zero_ne_one h0.symm

/-- The degree-6 numerator polynomial `P(z) = -2 z^2 - (1 + ε) z^4 - ε z^6` for `degSixMeasure`. -/
noncomputable def degSixPoly : Polynomial ℂ :=
  Polynomial.C (-2 : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C (-((1 + degSixEps : ℝ) : ℂ)) * Polynomial.X ^ 4 +
    Polynomial.C (-(degSixEps : ℂ)) * Polynomial.X ^ 6

/-- Definitional equation for `degSixPoly`. -/
theorem degSixPoly_def :
    degSixPoly =
      Polynomial.C (-2 : ℂ) * Polynomial.X ^ 2 +
        Polynomial.C (-((1 + degSixEps : ℝ) : ℂ)) * Polynomial.X ^ 4 +
        Polynomial.C (-(degSixEps : ℂ)) * Polynomial.X ^ 6 := by rfl

private theorem degSixPoly_eval (z : ℂ) :
    degSixPoly.eval z =
      (-2 : ℂ) * z ^ 2 - ((1 + degSixEps : ℝ) : ℂ) * z ^ 4 - (degSixEps : ℂ) * z ^ 6 := by
  rw [degSixPoly_def]
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

private theorem degSixPoly_div_eq {z : ℂ} (hz : 1 + z ^ 2 ≠ 0) :
    degSixPoly.eval z / (1 + z ^ 2) =
      1 / (1 + z ^ 2) - 1 - z ^ 2 - (degSixEps : ℂ) * z ^ 4 := by
  rw [degSixPoly_eval]; field_simp [hz]; push_cast; ring

/-- Characteristic function of `degSixMeasure`. -/
theorem charFun_degSixMeasure (t : ℝ) :
    charFun degSixMeasure t = Complex.exp (degSixPoly.eval (t : ℂ) / (1 + (t : ℂ) ^ 2)) := by
  have hden : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
  rw [degSixPoly_div_eq hden, charFun_apply_real, degSixMeasure_def]
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (degSixDensity degSixEps x)) :=
    ENNReal.measurable_ofReal.comp (measurable_degSixDensity degSixEps_pos)
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hrew :
      ∫ x : ℝ, (ENNReal.ofReal (degSixDensity degSixEps x)).toReal •
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
      ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (degSixDensity degSixEps x : ℂ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (degSixDensity_pos x).le, Complex.real_smul]; ring_nf)
  rw [hrew, fourier_degSixDensity degSixEps_pos degSixEps_le t]

/-- Explicit degree-6 characteristic-function formula for `degSixMeasure` with parameter `ε > 0`.
-/
theorem exists_eps_charFun_degSixMeasure :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ,
      charFun degSixMeasure t =
        Complex.exp (((-2 : ℂ) * (t : ℂ) ^ 2 - ((1 + ε : ℝ) : ℂ) * (t : ℂ) ^ 4 -
          (ε : ℂ) * (t : ℂ) ^ 6) / (1 + (t : ℂ) ^ 2)) :=
  ⟨degSixEps, degSixEps_pos, fun t ↦ by rw [charFun_degSixMeasure, degSixPoly_eval]⟩

/-- `degSixPoly` has degree `6`. -/
theorem degSixPoly_natDegree : degSixPoly.natDegree = 6 := by
  have hne : -(degSixEps : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr degSixEps_pos.ne')
  have hdeg6 : (Polynomial.C (-(degSixEps : ℂ)) * Polynomial.X ^ 6).natDegree = 6 :=
    Polynomial.natDegree_C_mul_X_pow 6 _ hne
  have hdeg_lo :
      (Polynomial.C (-2 : ℂ) * Polynomial.X ^ 2 +
        Polynomial.C (-((1 + degSixEps : ℝ) : ℂ)) * Polynomial.X ^ 4).natDegree <
      (Polynomial.C (-(degSixEps : ℂ)) * Polynomial.X ^ 6).natDegree := by
    rw [hdeg6]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      (by have := Polynomial.natDegree_C_mul_X_pow_le (-2 : ℂ) 2
          have := Polynomial.natDegree_C_mul_X_pow_le (-((1 + degSixEps : ℝ) : ℂ)) 4
          omega)
  rw [degSixPoly_def, Polynomial.natDegree_add_eq_right_of_natDegree_lt hdeg_lo, hdeg6]

/-- `degSixPoly` does not vanish at `I`. -/
theorem degSixPoly_eval_I_ne_zero : degSixPoly.eval Complex.I ≠ 0 := by
  rw [degSixPoly_eval]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hI2]; norm_num
  have hI6 : Complex.I ^ 6 = -1 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hI2]; norm_num
  rw [hI2, hI4, hI6]
  have hval : (-2 : ℂ) * (-1) - ((1 + degSixEps : ℝ) : ℂ) * 1 - (degSixEps : ℂ) * (-1) = 1 := by
    push_cast; ring
  rw [hval]; exact one_ne_zero

/-- `degSixPoly` does not vanish at `-I`. -/
theorem degSixPoly_eval_neg_I_ne_zero : degSixPoly.eval (-Complex.I) ≠ 0 := by
  have heven : degSixPoly.eval (-Complex.I) = degSixPoly.eval Complex.I := by
    rw [degSixPoly_eval, degSixPoly_eval]; ring
  rw [heven]
  exact degSixPoly_eval_I_ne_zero

private theorem one_add_sq_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z ^ 2 ≠ 0 := by
  intro h
  have hlt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have h1 : ‖z ^ 2‖ = 1 := by rw [show z ^ 2 = -1 by linear_combination h, norm_neg, norm_one]
  rw [norm_pow] at h1
  nlinarith [norm_nonneg z]

private theorem analyticOnNhd_degSixExponent :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ degSixPoly.eval z / (1 + z ^ 2)) (Metric.ball 0 1) := by
  have hnum : AnalyticOnNhd ℂ (fun z : ℂ ↦ degSixPoly.eval z) (Metric.ball 0 1) := by
    rw [show (fun z : ℂ ↦ degSixPoly.eval z) =
        fun z : ℂ ↦ (-2 : ℂ) * z ^ 2 - ((1 + degSixEps : ℝ) : ℂ) * z ^ 4 -
          (degSixEps : ℂ) * z ^ 6 from funext degSixPoly_eval]
    fun_prop
  exact hnum.div (by fun_prop) fun z hz ↦ one_add_sq_ne_zero_of_mem_ball hz

/-- The characteristic function of `degSixMeasure` is analytic on the open unit disk. -/
theorem isAnalyticCharFunAtZero_degSixMeasure : IsAnalyticCharFunAtZero degSixMeasure 1 := by
  rw [isAnalyticCharFunAtZero_iff]
  exact ⟨zero_lt_one, fun z ↦ Complex.exp (degSixPoly.eval z / (1 + z ^ 2)),
    analyticOnNhd_degSixExponent.cexp, fun t _ ↦ (charFun_degSixMeasure t).symm⟩

/-! #### Power-series expansion of the complex CGF and finiteness of `cumulantQuotSet` -/

private noncomputable def degSixCumulantCoeff : ℕ → ℝ
  | 0 => 0
  | 2 => 2
  | 4 => 1 - degSixEps
  | k => if Even k then 1 else 0

private theorem hasSum_degSixCumulantCoeff_cgf {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ (degSixCumulantCoeff k : ℂ) * w ^ k)
      (1 / (1 - w ^ 2) - 1 + w ^ 2 - (degSixEps : ℂ) * w ^ 4) := by
  have hnorm : ‖w ^ 2‖ < 1 := by
    have hlt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    rw [norm_pow]; nlinarith [norm_nonneg w]
  have hgeom : HasSum (fun n : ℕ ↦ (w ^ 2) ^ n) (1 - w ^ 2)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hnorm
  have heven : HasSum (fun k : ℕ ↦ if Even k then w ^ k else 0) (1 - w ^ 2)⁻¹ := by
    have hcomp : HasSum ((fun k : ℕ ↦ if Even k then w ^ k else 0) ∘ (fun n : ℕ ↦ 2 * n))
        (1 - w ^ 2)⁻¹ :=
      hgeom.congr_fun fun n ↦ by simp [Function.comp_apply, pow_mul, even_two.mul_right n]
    have hsupp : ∀ k : ℕ, k ∉ Set.range (fun n : ℕ ↦ 2 * n) →
        (if Even k then w ^ k else 0) = 0 := by
      intro k hk
      split_ifs with hev
      · exfalso; rcases hev with ⟨n, rfl⟩; exact hk ⟨n, by dsimp only; omega⟩
      · rfl
    exact (Function.Injective.hasSum_iff (by intro a b h; dsimp only at h; omega) hsupp).mp hcomp
  have hdiff_fin :
      HasSum (fun k : ℕ ↦ (degSixCumulantCoeff k : ℂ) * w ^ k - (if Even k then w ^ k else 0))
        ((-1 : ℂ) + w ^ 2 - (degSixEps : ℂ) * w ^ 4) := by
    have h0 := hasSum_ite_eq (0 : ℕ) (-1 : ℂ)
    have h2 := hasSum_ite_eq (2 : ℕ) (w ^ 2)
    have h4 := hasSum_ite_eq (4 : ℕ) (-(degSixEps : ℂ) * w ^ 4)
    have hsum : HasSum (fun b : ℕ ↦ ((if b = 0 then (-1 : ℂ) else 0) +
        if b = 2 then w ^ 2 else 0) + if b = 4 then -(degSixEps : ℂ) * w ^ 4 else 0)
        ((-1 : ℂ) + w ^ 2 - (degSixEps : ℂ) * w ^ 4) := by
      convert (h0.add h2).add h4 using 1; ring
    refine hsum.congr_fun fun k ↦ ?_
    match k with
    | 0 => simp [degSixCumulantCoeff]
    | 1 => simp [degSixCumulantCoeff, show ¬ Even (1 : ℕ) by decide]
    | 2 => simp [degSixCumulantCoeff]; ring
    | 3 => simp [degSixCumulantCoeff, show ¬ Even (3 : ℕ) by decide]
    | 4 => simp [degSixCumulantCoeff, show Even (4 : ℕ) from ⟨2, rfl⟩]; ring
    | k + 5 =>
      have hk0 : k + 5 ≠ 0 := by omega
      have hk2 : k + 5 ≠ 2 := by omega
      have hk4 : k + 5 ≠ 4 := by omega
      simp only [degSixCumulantCoeff, hk0, hk2, hk4, ↓reduceIte, add_zero]
      split_ifs <;> simp
  convert hdiff_fin.add heven using 1
  · ext k; ring
  · rw [one_div]; ring

private theorem complexCGF_degSixMeasure_eventuallyEq :
    ProbabilityTheory.complexCGF id degSixMeasure =ᶠ[𝓝 0]
      fun w : ℂ ↦ 1 / (1 - w ^ 2) - 1 + w ^ 2 - (degSixEps : ℂ) * w ^ 4 := by
  let h : ℂ → ℂ := fun w ↦ 1 / (1 - w ^ 2) - 1 + w ^ 2 - (degSixEps : ℂ) * w ^ 4
  have hmgf : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ProbabilityTheory.complexMGF id degSixMeasure w = Complex.exp (h w) := by
    intro w hw
    have hmem : -Complex.I * w ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right, norm_mul] using hw
    have hcf := MeasureTheory.complexMGF_I_mul_eq_on_ball_of_analyticOnNhd_charFun
      zero_lt_one analyticOnNhd_degSixExponent.cexp (fun t _ ↦ (charFun_degSixMeasure t).symm) hmem
    rw [show Complex.I * (-Complex.I * w) = w by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]] at hcf
    rw [hcf, degSixPoly_div_eq (one_add_sq_ne_zero_of_mem_ball hmem)]
    congr 1; dsimp only [h]
    have hsq : (-Complex.I * w) ^ 2 = -w ^ 2 := by rw [mul_pow, neg_sq, Complex.I_sq]; ring
    have h4 : (-Complex.I * w) ^ 4 = w ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, neg_sq, ← pow_mul]
    rw [hsq, h4]; ring
  have hcont : ContinuousAt h 0 := by
    have hne : (1 : ℂ) - (0 : ℂ) ^ 2 ≠ 0 := by norm_num
    dsimp only [h]; fun_prop (disch := assumption)
  have h0 : h 0 = 0 := by dsimp only [h]; norm_num
  have him_cont : ContinuousAt (fun w : ℂ ↦ (h w).im) 0 :=
    Complex.continuous_im.continuousAt.comp hcont
  have hlt1 : ∀ᶠ w : ℂ in 𝓝 0, -Real.pi < (h w).im :=
    him_cont.eventually (isOpen_Ioi.mem_nhds (show -Real.pi < (h 0).im by
      rw [h0, Complex.zero_im]; linarith [Real.pi_pos]))
  have hlt2 : ∀ᶠ w : ℂ in 𝓝 0, (h w).im < Real.pi :=
    him_cont.eventually (isOpen_Iio.mem_nhds (show (h 0).im < Real.pi by
      rw [h0, Complex.zero_im]; exact Real.pi_pos))
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one, hlt1, hlt2] with w hw hw1 hw2
  rw [ProbabilityTheory.complexCGF_def, hmgf w hw, Complex.log_exp hw1 hw2.le]

private theorem cumulant_degSixMeasure_div_factorial (k : ℕ) :
    ProbabilityTheory.cumulant id k degSixMeasure / (k.factorial : ℝ) =
      degSixCumulantCoeff k := by
  have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ ProbabilityTheory.integrableExpSet id degSixMeasure :=
    MeasureTheory.Ioo_subset_integrableExpSet_of_analyticOnNhd_charFun zero_lt_one
      analyticOnNhd_degSixExponent.cexp (fun t _ ↦ (charFun_degSixMeasure t).symm)
  have h0int : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet id degSixMeasure) :=
    ProbabilityTheory.zero_mem_interior_integrableExpSet_of_Ioo_subset zero_lt_one hsub
  let h : ℂ → ℂ := fun w ↦ 1 / (1 - w ^ 2) - 1 + w ^ 2 - (degSixEps : ℂ) * w ^ 4
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (degSixCumulantCoeff n : ℂ))
  have hp_rad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine FormalMultilinearSeries.le_radius_of_bound p (max 2 (|1 - degSixEps| + 1))
      (r := (1 : ℝ≥0)) fun n ↦ ?_
    rw [show ‖p n‖ = ‖(degSixCumulantCoeff n : ℂ)‖ by simp [p]]
    simp only [NNReal.coe_one, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
    match n with
    | 0 => simp [degSixCumulantCoeff]
    | 1 => simp [degSixCumulantCoeff, show ¬ Even (1 : ℕ) by decide]
    | 2 => simp [degSixCumulantCoeff]
    | 3 => simp [degSixCumulantCoeff, show ¬ Even (3 : ℕ) by decide]
    | 4 =>
      simp only [degSixCumulantCoeff]
      exact le_trans (le_add_of_nonneg_right zero_le_one) (le_max_right _ _)
    | _ + 5 =>
      simp only [degSixCumulantCoeff]
      split_ifs <;> exact le_trans (by norm_num) (le_max_left _ _)
  have hfps : HasFPowerSeriesOnBall h p 0 (1 : ℝ≥0∞) := by
    refine ⟨hp_rad, zero_lt_one, fun {w} hw ↦ ?_⟩
    have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      have he : (‖w‖₊ : ℝ≥0∞) < (1 : ℝ≥0) := by
        simpa [edist_zero_right, eNorm_eq_nnNorm] using hw
      exact_mod_cast (ENNReal.coe_lt_coe.mp he)
    rw [zero_add]
    exact (hasSum_degSixCumulantCoeff_cgf hw1).congr_fun fun n ↦ by
      simp [p, smul_eq_mul, mul_comm]
  have hderiv_h : iteratedDeriv k h 0 = (k.factorial : ℂ) * (degSixCumulantCoeff k : ℂ) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, hfps.iteratedFDeriv_eq_sum_of_completeSpace]
    simp [p, Fintype.card_perm]
  have hcum : (ProbabilityTheory.cumulant id k degSixMeasure : ℂ) =
      ((k.factorial : ℝ) * degSixCumulantCoeff k : ℝ) := by
    rw [← ProbabilityTheory.iteratedDeriv_complexCGF_zero h0int k,
      complexCGF_degSixMeasure_eventuallyEq.iteratedDeriv_eq, hderiv_h]
    push_cast; rfl
  have hreal : ProbabilityTheory.cumulant id k degSixMeasure =
      (k.factorial : ℝ) * degSixCumulantCoeff k := Complex.ofReal_injective hcum
  rw [hreal, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- The normalized cumulant set of `degSixMeasure` is finite. -/
theorem finite_cumulantQuotSet_degSixMeasure : (cumulantQuotSet degSixMeasure).Finite := by
  have hsub : cumulantQuotSet degSixMeasure ⊆ ({0, 2, 1 - degSixEps, 1} : Set ℝ) := by
    intro y hy
    rw [mem_cumulantQuotSet_iff] at hy
    obtain ⟨k, rfl⟩ := hy
    rw [cumulant_degSixMeasure_div_factorial k]
    match k with
    | 0 => simp [degSixCumulantCoeff]
    | 1 => simp [degSixCumulantCoeff, show ¬ Even (1 : ℕ) by decide]
    | 2 => simp [degSixCumulantCoeff]
    | 3 => simp [degSixCumulantCoeff, show ¬ Even (3 : ℕ) by decide]
    | 4 => simp [degSixCumulantCoeff]
    | _ + 5 => simp only [degSixCumulantCoeff]; split_ifs <;> simp
  exact (((Set.finite_singleton _).insert _).insert _).insert _ |>.subset hsub

/-- Power-series identity for the cumulant generating function of `degSixMeasure` on the open
unit disk. -/
theorem hasSum_cumulant_degSixMeasure {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ Complex.I ^ k *
      ((ProbabilityTheory.cumulant id k degSixMeasure / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ k)
      (degSixPoly.eval z / (1 + z ^ 2)) := by
  have hw : Complex.I * z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right, norm_mul] using hz
  have hsum := hasSum_degSixCumulantCoeff_cgf hw
  have hrhs :
      1 / (1 - (Complex.I * z) ^ 2) - 1 + (Complex.I * z) ^ 2 -
        (degSixEps : ℂ) * (Complex.I * z) ^ 4 =
      degSixPoly.eval z / (1 + z ^ 2) := by
    rw [degSixPoly_div_eq (one_add_sq_ne_zero_of_mem_ball hz)]
    have h2 : (Complex.I * z) ^ 2 = -z ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
    have h4 : (Complex.I * z) ^ 4 = z ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, neg_sq, ← pow_mul]
    rw [h2, h4]; ring
  rw [hrhs] at hsum
  exact hsum.congr_fun fun k ↦ by rw [cumulant_degSixMeasure_div_factorial k, mul_pow]; ring

/-- **Remark 3.1**: In Theorem 3.1 eq. (3.3), the degree of the numerator
polynomial `P(t)` can be strictly greater than `4` (specifically `P.natDegree = 6`, coprime to
`1 + t^2`). -/
theorem remark_3_1 :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (P : Polynomial ℂ),
      IsNonDegenerate μ ∧
      IsAnalyticCharFunAtZero μ 1 ∧
      (cumulantQuotSet μ).Finite ∧
      4 < P.natDegree ∧
      P.eval Complex.I ≠ 0 ∧
      P.eval (-Complex.I) ≠ 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦
        Complex.I ^ k * ((ProbabilityTheory.cumulant id k μ / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ k)
        (P.eval z / (1 + z ^ 2))) ∧
      (∀ t : ℝ, charFun μ t = Complex.exp (P.eval (t : ℂ) / (1 + (t : ℂ) ^ 2))) :=
  ⟨degSixMeasure, isProbabilityMeasure_degSixMeasure, degSixPoly,
    isNonDegenerate_degSixMeasure, isAnalyticCharFunAtZero_degSixMeasure,
    finite_cumulantQuotSet_degSixMeasure, by rw [degSixPoly_natDegree]; norm_num,
    degSixPoly_eval_I_ne_zero, degSixPoly_eval_neg_I_ne_zero,
    fun z hz ↦ hasSum_cumulant_degSixMeasure hz, charFun_degSixMeasure⟩

end Papers.arxiv_2403_11906
