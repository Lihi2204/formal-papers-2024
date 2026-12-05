module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blake Pehrson, "Computing Your Ideal
   Haircut Routine", arXiv:2412.14066, https://arxiv.org/abs/2412.14066. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14066.Defs
public import Papers.arxiv_2412_14066.TimingExponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRight

/-!
# Rattiness of Growing Processes and the Infinitesimal Generator

This module formalizes Sections 4.1 and 5 of `arXiv:2412.14066` (*Computing Your Ideal Haircut
Routine* by Blake Pehrson) using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* **Definition 7 scaling and law invariance**:
  * `Papers.«arxiv-2412.14066».rattiness_const_mul`,
    `Papers.«arxiv-2412.14066».rattiness_const_mul_neg`,
    `Papers.«arxiv-2412.14066».rattiness_eq_of_identDistrib`,
    `Papers.«arxiv-2412.14066».rattiness_congr_ae`.
* **Scale function `g` (`rattinessScale`) and its inverse (`rattinessScaleInv`)**:
  * `Papers.«arxiv-2412.14066».rattinessScale_pos`,
    `Papers.«arxiv-2412.14066».rattinessScale_nonneg`,
    `Papers.«arxiv-2412.14066».rattinessScale_lt_one`,
    `Papers.«arxiv-2412.14066».strictMonoOn_rattinessScale`,
    `Papers.«arxiv-2412.14066».continuousOn_rattinessScale`,
    `Papers.«arxiv-2412.14066».tendsto_rattinessScale_atTop`,
    `Papers.«arxiv-2412.14066».rattinessScale_surjOn`,
    `Papers.«arxiv-2412.14066».rattinessScale_bijOn`,
    `Papers.«arxiv-2412.14066».rattinessScaleOrderIso`,
    `Papers.«arxiv-2412.14066».rattinessScaleInv`.
* **Proposition 4**:
  * `Papers.«arxiv-2412.14066».rattiness_timingProcess_eq_of_expMeasure`,
    `Papers.«arxiv-2412.14066».integral_growingProcess_pos_of_expMeasure`,
    `Papers.«arxiv-2412.14066».memLp_growingProcess_of_expMeasure`,
    `Papers.«arxiv-2412.14066».rattiness_growingProcess_eq_of_expMeasure`.
* **Section 5 (Infinitesimal generator)**:
  * `Papers.«arxiv-2412.14066».integrable_comp_startedTimingProcess`,
    `Papers.«arxiv-2412.14066».integral_comp_startedTimingProcess_of_expMeasure`,
    `Papers.«arxiv-2412.14066».tendsto_generator_startedTimingProcess`,
    `Papers.«arxiv-2412.14066».tendsto_generator_startedTimingProcess_of_differentiable`.

## Source correspondence

* `main.tex`:
  * `\label{def:rattiness}` (`main.tex:530-535`, `main.tex:564`): `rattiness_const_mul`,
    `rattiness_const_mul_neg`, `rattiness_eq_of_identDistrib`.
  * `\label{prop:rattiness of growing process}` (`main.tex:548-578`):
    `rattinessScale_pos` through `rattinessScaleInv`,
    `rattiness_timingProcess_eq_of_expMeasure`, `rattiness_growingProcess_eq_of_expMeasure`.
  * Section 5 (`main.tex:629-633`): `integrable_comp_startedTimingProcess`,
    `tendsto_generator_startedTimingProcess`,
    `tendsto_generator_startedTimingProcess_of_differentiable`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_14066

open TauCeti.Probability

section RattinessScaling

/-- Positive scaling invariance of rattiness: `R(c * K) = R(K)` for `0 < c`. -/
theorem rattiness_const_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K : Ω → ℝ) {c : ℝ} (hc : 0 < c) :
    rattiness (fun ω ↦ c * K ω) P = rattiness K P := by
  simp only [rattiness_def, variance_const_mul, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  exact mul_div_mul_left _ _ hc.ne'

/-- Negative scaling reverses the sign of rattiness: `R(c * K) = -R(K)` for `c < 0`. -/
theorem rattiness_const_mul_neg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K : Ω → ℝ) {c : ℝ} (hc : c < 0) :
    rattiness (fun ω ↦ c * K ω) P = -rattiness K P := by
  simp only [rattiness_def, variance_const_mul, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, abs_of_neg hc, neg_mul,
    neg_div, mul_div_mul_left _ _ hc.ne]

/-- Law invariance of rattiness: identically distributed random variables have equal rattiness. -/
theorem rattiness_eq_of_identDistrib {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {K₁ : Ω₁ → ℝ} {K₂ : Ω₂ → ℝ}
    (h : IdentDistrib K₁ K₂ P₁ P₂) :
    rattiness K₁ P₁ = rattiness K₂ P₂ := by
  simp only [rattiness_def, h.variance_eq, h.integral_eq]

/-- Almost-everywhere congruence for `rattiness`. -/
theorem rattiness_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K₁ K₂ : Ω → ℝ} (h : K₁ =ᵐ[P] K₂) :
    rattiness K₁ P = rattiness K₂ P := by
  simp only [rattiness_def, variance_congr h, integral_congr_ae h]

end RattinessScaling

section RattinessScale

private lemma numer_rattinessScale_pos {x : ℝ} (hx : 0 < x) :
    0 < 1 - 2 * x * Real.exp (-x) - Real.exp (-(2 * x)) := by
  let p : ℝ → ℝ := fun u ↦ Real.exp (2 * u) - 2 * u * Real.exp u - 1
  have hp_cont : ContinuousOn p (Set.Ici 0) :=
    ((continuous_const.mul continuous_id).rexp.sub
      ((continuous_const.mul continuous_id).mul Real.continuous_exp)).sub continuous_const
      |>.continuousOn
  have hp_deriv : ∀ u ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv p u := by
    intro u hu
    rw [interior_Ici] at hu
    have h1 : HasDerivAt (fun v : ℝ ↦ Real.exp (2 * v)) (2 * Real.exp (2 * u)) u := by
      have h := (hasDerivAt_const_mul (2 : ℝ) (x := u)).exp
      simpa [mul_comm] using h
    have h2 : HasDerivAt (fun v : ℝ ↦ 2 * v * Real.exp v)
        (2 * Real.exp u + 2 * u * Real.exp u) u :=
      (hasDerivAt_const_mul (2 : ℝ) (x := u)).fun_mul (Real.hasDerivAt_exp u)
    have hd : HasDerivAt p (2 * Real.exp u * (Real.exp u - 1 - u)) u := by
      convert (h1.fun_sub h2).sub_const 1 using 1
      rw [show Real.exp (2 * u) = Real.exp u * Real.exp u by rw [← Real.exp_add, two_mul]]
      ring
    rw [hd.deriv]
    have hexp : 0 < Real.exp u - 1 - u := by linarith [Real.add_one_lt_exp hu.ne']
    positivity
  have hp_mono : StrictMonoOn p (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hp_cont hp_deriv
  have hp_pos : 0 < p x := by
    have h0 := hp_mono Set.self_mem_Ici hx.le hx
    simpa [p] using h0
  have heq : 1 - 2 * x * Real.exp (-x) - Real.exp (-(2 * x)) = Real.exp (-(2 * x)) * p x := by
    dsimp [p]
    rw [Real.exp_neg, Real.exp_neg]
    have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add, two_mul]
    have hx0 : Real.exp x ≠ 0 := Real.exp_ne_zero x
    have h2x0 : Real.exp (2 * x) ≠ 0 := Real.exp_ne_zero (2 * x)
    field_simp
    rw [h2x]
    ring
  rw [heq]
  exact mul_pos (Real.exp_pos _) hp_pos

/-- Positivity of `rattinessScale` on `(0, ∞)`. -/
theorem rattinessScale_pos {x : ℝ} (hx : 0 < x) : 0 < rattinessScale x := by
  rw [rattinessScale_of_ne_zero hx.ne']
  have hnum : 0 < Real.sqrt (1 - 2 * x * Real.exp (-x) - Real.exp (-(2 * x))) :=
    Real.sqrt_pos.mpr (numer_rattinessScale_pos hx)
  have hden : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  exact div_pos hnum hden

/-- Nonnegativity of `rattinessScale` on `[0, ∞)`. -/
theorem rattinessScale_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rattinessScale x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · exact (rattinessScale_pos hpos).le

private lemma numer_rattinessScale_lt_sq {x : ℝ} (hx : 0 < x) :
    1 - 2 * x * Real.exp (-x) - Real.exp (-(2 * x)) < (1 - Real.exp (-x)) ^ 2 := by
  have h1 : 0 < x - 1 + Real.exp (-x) := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')]
  have h2 : 0 < 2 * Real.exp (-x) * (x - 1 + Real.exp (-x)) :=
    mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) h1
  have hexp2 : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith [hexp2]

/-- `rattinessScale x < 1` for all `x ≥ 0`. -/
theorem rattinessScale_lt_one {x : ℝ} (hx : 0 ≤ x) : rattinessScale x < 1 := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · rw [rattinessScale_of_ne_zero hpos.ne']
    have hden : 0 < 1 - Real.exp (-x) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos))
    rw [div_lt_one hden, Real.sqrt_lt' hden]
    exact numer_rattinessScale_lt_sq hpos

private lemma rattinessScale_sq_eq {x : ℝ} (hx : 0 < x) :
    rattinessScale x ^ 2 =
      1 - 2 * ((x * Real.exp x - Real.exp x + 1) / (Real.exp x - 1) ^ 2) := by
  rw [rattinessScale_of_ne_zero hx.ne', div_pow,
    Real.sq_sqrt (numer_rattinessScale_pos hx).le]
  have hx0 : Real.exp x ≠ 0 := Real.exp_ne_zero x
  have hden0 : Real.exp x - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
  have hden1 : 1 - Real.exp (-x) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).ne'
  have hexp2 : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp2, Real.exp_neg]
  field_simp
  ring

/-- `rattinessScale` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_rattinessScale : StrictMonoOn rattinessScale (Set.Ici 0) := by
  let q' : ℝ → ℝ := fun u ↦ (1 - u) * Real.exp u - 1
  have hq'_cont : ContinuousOn q' (Set.Ici 0) :=
    (((continuous_const.sub continuous_id).mul Real.continuous_exp).sub
      continuous_const).continuousOn
  have hq'_deriv : ∀ u ∈ interior (Set.Ici (0 : ℝ)), deriv q' u < 0 := by
    intro u hu
    rw [interior_Ici] at hu
    have hd : HasDerivAt q' (-u * Real.exp u) u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) u := (hasDerivAt_id u).const_sub 1
      convert (h1.fun_mul (Real.hasDerivAt_exp u)).sub_const 1 using 1
      ring
    rw [hd.deriv]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hu) (Real.exp_pos u)
  have hq'_anti : StrictAntiOn q' (Set.Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) hq'_cont hq'_deriv
  let q : ℝ → ℝ := fun u ↦ (2 - u) * Real.exp u - (2 + u)
  have hq_cont : ContinuousOn q (Set.Ici 0) :=
    (((continuous_const.sub continuous_id).mul Real.continuous_exp).sub
      (continuous_const.add continuous_id)).continuousOn
  have hq_deriv : ∀ u ∈ interior (Set.Ici (0 : ℝ)), deriv q u < 0 := by
    intro u hu
    rw [interior_Ici] at hu
    have hd : HasDerivAt q (q' u) u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ 2 - v) (-1) u := (hasDerivAt_id u).const_sub 2
      have h2 : HasDerivAt (fun v : ℝ ↦ 2 + v) 1 u := (hasDerivAt_id u).const_add 2
      convert (h1.fun_mul (Real.hasDerivAt_exp u)).fun_sub h2 using 1
      dsimp [q']
      ring
    rw [hd.deriv]
    have h0 := hq'_anti Set.self_mem_Ici hu.le hu
    simpa [q'] using h0
  have hq_anti : StrictAntiOn q (Set.Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) hq_cont hq_deriv
  let φ : ℝ → ℝ := fun u ↦ (u * Real.exp u - Real.exp u + 1) / (Real.exp u - 1) ^ 2
  have hφ_cont : ContinuousOn φ (Set.Ioi 0) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (((continuous_id.mul Real.continuous_exp).sub Real.continuous_exp).add
        continuous_const).continuousOn
    · exact ((Real.continuous_exp.sub continuous_const).pow 2).continuousOn
    · intro u hu
      exact pow_ne_zero 2 (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)).ne'
  have hφ_deriv : ∀ u ∈ interior (Set.Ioi (0 : ℝ)), deriv φ u < 0 := by
    intro u hu
    rw [interior_Ioi] at hu
    have hden : Real.exp u - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)).ne'
    have hnum_d : HasDerivAt (fun v : ℝ ↦ v * Real.exp v - Real.exp v + 1)
        (u * Real.exp u) u := by
      have h1 := ((hasDerivAt_id' u).fun_mul (Real.hasDerivAt_exp u)).fun_sub
        (Real.hasDerivAt_exp u)
      convert h1.add_const 1 using 1
      ring
    have hden_d : HasDerivAt (fun v : ℝ ↦ (Real.exp v - 1) ^ 2)
        (2 * (Real.exp u - 1) * Real.exp u) u := by
      have h1 := (Real.hasDerivAt_exp u).sub_const 1
      convert h1.pow 2 using 1
      ring
    have hd := hnum_d.fun_div hden_d (pow_ne_zero 2 hden)
    rw [hd.deriv]
    have hnum_eq : u * Real.exp u * (Real.exp u - 1) ^ 2 -
        (u * Real.exp u - Real.exp u + 1) * (2 * (Real.exp u - 1) * Real.exp u) =
        Real.exp u * (Real.exp u - 1) * q u := by
      dsimp [q]
      ring
    rw [hnum_eq]
    have hq_neg : q u < 0 := by
      have h0 := hq_anti Set.self_mem_Ici hu.le hu
      simpa [q] using h0
    have hpos1 : 0 < Real.exp u * (Real.exp u - 1) :=
      mul_pos (Real.exp_pos u) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu))
    have hpos2 : 0 < ((Real.exp u - 1) ^ 2) ^ 2 := pow_pos (pow_pos (sub_pos.mpr
      (Real.one_lt_exp_iff.mpr hu)) 2) 2
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos1 hq_neg) hpos2
  have hφ_anti : StrictAntiOn φ (Set.Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0) hφ_cont hφ_deriv
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · simpa using rattinessScale_pos hxy
  · have hy_pos : 0 < y := hx_pos.trans hxy
    have hsq : rattinessScale x ^ 2 < rattinessScale y ^ 2 := by
      rw [rattinessScale_sq_eq hx_pos, rattinessScale_sq_eq hy_pos]
      have hφ := hφ_anti hx_pos hy_pos hxy
      linarith
    have hnx := (rattinessScale_pos hx_pos).le
    have hny := (rattinessScale_pos hy_pos).le
    nlinarith

private lemma exp_sub_one_sub_le_two_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 - x ≤ 2 * x ^ 2 := by
  let k' : ℝ → ℝ := fun u ↦ 4 * u + 1 - Real.exp u
  have hk'_cont : ContinuousOn k' (Set.Icc 0 1) :=
    (((continuous_const.mul continuous_id).add continuous_const).sub
      Real.continuous_exp).continuousOn
  have hk'_deriv : ∀ u ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ deriv k' u := by
    intro u hu
    rw [interior_Icc] at hu
    have hd : HasDerivAt k' (4 - Real.exp u) u := by
      have h1 := ((hasDerivAt_const_mul (4 : ℝ) (x := u)).add_const 1).fun_sub
        (Real.hasDerivAt_exp u)
      simpa [k'] using h1
    rw [hd.deriv]
    have hexp_le : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr hu.2.le
    linarith [Real.exp_one_lt_d9]
  have hk'_mono : MonotoneOn k' (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hk'_cont
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        exact (((hasDerivAt_const_mul (4 : ℝ) (x := u)).add_const 1).fun_sub
          (Real.hasDerivAt_exp u)).differentiableAt.differentiableWithinAt)
      hk'_deriv
  let k : ℝ → ℝ := fun u ↦ 2 * u ^ 2 + u + 1 - Real.exp u
  have hk_cont : ContinuousOn k (Set.Icc 0 1) :=
    ((((continuous_const.mul (continuous_pow 2)).add continuous_id).add continuous_const).sub
      Real.continuous_exp).continuousOn
  have hk_deriv : ∀ u ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ deriv k u := by
    intro u hu
    rw [interior_Icc] at hu
    have hd : HasDerivAt k (k' u) u := by
      have h1 := (((hasDerivAt_pow 2 u).const_mul 2).fun_add
        (hasDerivAt_id' u) |>.add_const 1).fun_sub (Real.hasDerivAt_exp u)
      convert h1 using 1
      dsimp [k']
      norm_num
      ring
    rw [hd.deriv]
    have h0 := hk'_mono (Set.left_mem_Icc.mpr zero_le_one) ⟨hu.1.le, hu.2.le⟩ hu.1.le
    simpa [k'] using h0
  have hk_mono : MonotoneOn k (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hk_cont
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        have h1 := (((hasDerivAt_pow 2 u).const_mul 2).fun_add
          (hasDerivAt_id' u) |>.add_const 1).fun_sub (Real.hasDerivAt_exp u)
        exact h1.differentiableAt.differentiableWithinAt)
      hk_deriv
  have h0 := hk_mono (Set.left_mem_Icc.mpr zero_le_one) ⟨hx0, hx1⟩ hx0
  simp only [k, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    zero_add, Real.exp_zero, sub_self] at h0
  linarith

private lemma exp_two_mul_sub_le_four_cube {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (2 * x) - 2 * x * Real.exp x - 1 ≤ 4 * x ^ 3 := by
  let w : ℝ → ℝ := fun u ↦ 4 * u ^ 3 - (Real.exp (2 * u) - 2 * u * Real.exp u - 1)
  have hw_cont : ContinuousOn w (Set.Icc 0 1) :=
    ((continuous_const.mul (continuous_pow 3)).sub
      (((continuous_const.mul continuous_id).rexp.sub
        ((continuous_const.mul continuous_id).mul Real.continuous_exp)).sub
          continuous_const)).continuousOn
  have hw_diff : DifferentiableOn ℝ w (interior (Set.Icc 0 1)) := by
    intro u _
    have h1 : HasDerivAt (fun v : ℝ ↦ 4 * v ^ 3) (12 * u ^ 2) u := by
      convert (hasDerivAt_pow 3 u).const_mul 4 using 1
      ring
    have h2 : HasDerivAt (fun v : ℝ ↦ Real.exp (2 * v)) (2 * Real.exp (2 * u)) u := by
      have h := (hasDerivAt_const_mul (2 : ℝ) (x := u)).exp
      simpa [mul_comm] using h
    have h3 : HasDerivAt (fun v : ℝ ↦ 2 * v * Real.exp v)
        (2 * Real.exp u + 2 * u * Real.exp u) u :=
      (hasDerivAt_const_mul (2 : ℝ) (x := u)).fun_mul (Real.hasDerivAt_exp u)
    exact (h1.fun_sub ((h2.fun_sub h3).sub_const 1)).differentiableAt.differentiableWithinAt
  have hw_deriv : ∀ u ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ deriv w u := by
    intro u hu
    rw [interior_Icc] at hu
    have hd : HasDerivAt w (12 * u ^ 2 - 2 * Real.exp u * (Real.exp u - 1 - u)) u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ 4 * v ^ 3) (12 * u ^ 2) u := by
        convert (hasDerivAt_pow 3 u).const_mul 4 using 1
        ring
      have h2 : HasDerivAt (fun v : ℝ ↦ Real.exp (2 * v)) (2 * Real.exp (2 * u)) u := by
        have h := (hasDerivAt_const_mul (2 : ℝ) (x := u)).exp
        simpa [mul_comm] using h
      have h3 : HasDerivAt (fun v : ℝ ↦ 2 * v * Real.exp v)
          (2 * Real.exp u + 2 * u * Real.exp u) u :=
        (hasDerivAt_const_mul (2 : ℝ) (x := u)).fun_mul (Real.hasDerivAt_exp u)
      convert h1.fun_sub ((h2.fun_sub h3).sub_const 1) using 1
      rw [show Real.exp (2 * u) = Real.exp u * Real.exp u by rw [← Real.exp_add, two_mul]]
      ring
    rw [hd.deriv]
    have hle1 : Real.exp u - 1 - u ≤ 2 * u ^ 2 := exp_sub_one_sub_le_two_sq hu.1.le hu.2.le
    have hnn1 : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
    have hexp_le : Real.exp u ≤ 3 := by
      linarith [Real.exp_le_exp.mpr hu.2.le, Real.exp_one_lt_d9]
    have hmul : 2 * Real.exp u * (Real.exp u - 1 - u) ≤ 2 * 3 * (2 * u ^ 2) :=
      mul_le_mul (by linarith) hle1 hnn1 (by norm_num)
    linarith
  have hw_mono : MonotoneOn w (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hw_cont hw_diff hw_deriv
  have h0 := hw_mono (Set.left_mem_Icc.mpr zero_le_one) ⟨hx0, hx1⟩ hx0
  simp only [w, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero] at h0
  linarith

private lemma tendsto_rattinessScale_nhdsWithin_Ioi_zero :
    Tendsto rattinessScale (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo 0 1 :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  have h_le : ∀ᶠ x in 𝓝[>] (0 : ℝ), rattinessScale x ≤ Real.sqrt (4 * x) := by
    filter_upwards [hbound] with x hx
    have hsq_le : rattinessScale x ^ 2 ≤ 4 * x := by
      rw [rattinessScale_of_ne_zero hx.1.ne', div_pow,
        Real.sq_sqrt (numer_rattinessScale_pos hx.1).le]
      have hnum_eq : 1 - 2 * x * Real.exp (-x) - Real.exp (-(2 * x)) =
          Real.exp (-(2 * x)) * (Real.exp (2 * x) - 2 * x * Real.exp x - 1) := by
        rw [Real.exp_neg, Real.exp_neg]
        have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add, two_mul]
        have hx0 : Real.exp x ≠ 0 := Real.exp_ne_zero x
        have h2x0 : Real.exp (2 * x) ≠ 0 := Real.exp_ne_zero (2 * x)
        field_simp
        rw [h2x]
        ring
      have hden_eq : (1 - Real.exp (-x)) ^ 2 = Real.exp (-(2 * x)) * (Real.exp x - 1) ^ 2 := by
        rw [Real.exp_neg, Real.exp_neg]
        have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add, two_mul]
        have hx0 : Real.exp x ≠ 0 := Real.exp_ne_zero x
        have h2x0 : Real.exp (2 * x) ≠ 0 := Real.exp_ne_zero (2 * x)
        field_simp
        rw [h2x]
        ring
      rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (Real.exp_ne_zero _)]
      have h1 : Real.exp (2 * x) - 2 * x * Real.exp x - 1 ≤ 4 * x ^ 3 :=
        exp_two_mul_sub_le_four_cube hx.1.le hx.2.le
      have h2 : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
      have h3 : x ^ 2 ≤ (Real.exp x - 1) ^ 2 := by nlinarith [hx.1]
      have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx.1
      calc
        (Real.exp (2 * x) - 2 * x * Real.exp x - 1) / (Real.exp x - 1) ^ 2
          ≤ (4 * x ^ 3) / (Real.exp x - 1) ^ 2 :=
            div_le_div_of_nonneg_right h1 (sq_nonneg _)
        _ ≤ (4 * x ^ 3) / x ^ 2 := div_le_div_of_nonneg_left
            (mul_nonneg (by norm_num) (pow_nonneg hx.1.le 3)) hx2 h3
        _ = 4 * x := by field_simp
    calc
      rattinessScale x = Real.sqrt (rattinessScale x ^ 2) :=
        (Real.sqrt_sq (rattinessScale_pos hx.1).le).symm
      _ ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt hsq_le
  have h_ge : ∀ᶠ x in 𝓝[>] (0 : ℝ), (0 : ℝ) ≤ rattinessScale x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (rattinessScale_pos hx).le
  have hlim : Tendsto (fun x : ℝ ↦ Real.sqrt (4 * x)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ Real.sqrt (4 * x)) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim h_ge h_le

/-- `rattinessScale` is continuous on `[0, ∞)`. -/
theorem continuousOn_rattinessScale : ContinuousOn rattinessScale (Set.Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · rw [← continuousWithinAt_Ioi_iff_Ici]
    simpa [ContinuousWithinAt] using tendsto_rattinessScale_nhdsWithin_Ioi_zero
  · let f : ℝ → ℝ := fun u ↦
      Real.sqrt (1 - 2 * u * Real.exp (-u) - Real.exp (-(2 * u))) / (1 - Real.exp (-u))
    have hf_cont : ContinuousAt f x := by
      refine ContinuousAt.div ?_ ?_ ?_
      · fun_prop
      · fun_prop
      · exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx_pos))).ne'
    have h_eq : rattinessScale =ᶠ[𝓝 x] f := by
      filter_upwards [isOpen_Ioi.mem_nhds hx_pos] with u hu
      exact rattinessScale_of_ne_zero hu.ne'
    exact (hf_cont.congr_of_eventuallyEq h_eq).continuousWithinAt

/-- As `x → ∞`, `rattinessScale x → 1`. -/
theorem tendsto_rattinessScale_atTop : Tendsto rattinessScale atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h3 : Tendsto (fun x : ℝ ↦ Real.exp (-(2 * x))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr ?_)
    exact tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hnum : Tendsto
      (fun x : ℝ ↦ Real.sqrt (1 - 2 * x * Real.exp (-x) - Real.exp (-(2 * x))))
      atTop (𝓝 1) := by
    have h_in : Tendsto (fun x : ℝ ↦ 1 - 2 * x * Real.exp (-x) - Real.exp (-(2 * x)))
        atTop (𝓝 1) := by
      simpa [mul_assoc] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (h1.const_mul 2)).sub h3
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h_in
  have hden : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-x)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  have hquot : Tendsto
      (fun x : ℝ ↦ Real.sqrt (1 - 2 * x * Real.exp (-x) - Real.exp (-(2 * x))) /
        (1 - Real.exp (-x)))
      atTop (𝓝 1) := by
    have hdiv : Tendsto
        (fun x : ℝ ↦ Real.sqrt (1 - 2 * x * Real.exp (-x) - Real.exp (-(2 * x))) /
          (1 - Real.exp (-x)))
        atTop (𝓝 ((1 : ℝ) / 1)) :=
      (hnum.div hden one_ne_zero).congr fun _ ↦ rfl
    rwa [div_one] at hdiv
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (rattinessScale_of_ne_zero hx.ne').symm

/-- `rattinessScale` maps `[0, ∞)` into `[0, 1)`. -/
theorem rattinessScale_mapsTo : Set.MapsTo rattinessScale (Set.Ici 0) (Set.Ico 0 1) :=
  fun _ hx ↦ ⟨rattinessScale_nonneg hx, rattinessScale_lt_one hx⟩

/-- `rattinessScale` maps `[0, ∞)` surjectively onto `[0, 1)`. -/
theorem rattinessScale_surjOn : Set.SurjOn rattinessScale (Set.Ici 0) (Set.Ico 0 1) := by
  intro y hy
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1
    (tendsto_rattinessScale_atTop.eventually (Ioi_mem_nhds hy.2))
  let b := max 0 b₀
  have hb_nonneg : 0 ≤ b := le_max_left 0 b₀
  have hy_lt_b : y < rattinessScale b := hb₀ b (le_max_right 0 b₀)
  have hcont_Icc : ContinuousOn rattinessScale (Set.Icc 0 b) :=
    continuousOn_rattinessScale.mono Set.Icc_subset_Ici_self
  have hy_mem : y ∈ Set.Icc (rattinessScale 0) (rattinessScale b) := by
    rw [rattinessScale_zero]
    exact ⟨hy.1, hy_lt_b.le⟩
  obtain ⟨x, hx_Icc, rfl⟩ := intermediate_value_Icc hb_nonneg hcont_Icc hy_mem
  exact ⟨x, hx_Icc.1, rfl⟩

/-- `rattinessScale` is a bijection from `[0, ∞)` onto `[0, 1)`. -/
theorem rattinessScale_bijOn : Set.BijOn rattinessScale (Set.Ici 0) (Set.Ico 0 1) :=
  ⟨rattinessScale_mapsTo, strictMonoOn_rattinessScale.injOn, rattinessScale_surjOn⟩

/-- Bundled order isomorphism `[0, ∞) ≃o [0, 1)` induced by `rattinessScale`. -/
def rattinessScaleOrderIso : Set.Ici (0 : ℝ) ≃o Set.Ico (0 : ℝ) 1 where
  toEquiv := rattinessScale_bijOn.equiv rattinessScale
  map_rel_iff' := @fun a b ↦ strictMonoOn_rattinessScale.le_iff_le a.2 b.2

lemma rattinessScaleOrderIso_def :
    rattinessScaleOrderIso.toEquiv = rattinessScale_bijOn.equiv rattinessScale :=
  (rfl)

@[simp]
lemma rattinessScaleOrderIso_apply_coe (x : Set.Ici (0 : ℝ)) :
    (rattinessScaleOrderIso x : ℝ) = rattinessScale (x : ℝ) :=
  (rfl)

/-- Inverse of `rattinessScale : [0, ∞) → [0, 1)`, extended by `0` outside `[0, 1)`. -/
def rattinessScaleInv (y : ℝ) : ℝ :=
  if h : y ∈ Set.Ico (0 : ℝ) 1 then (rattinessScaleOrderIso.symm ⟨y, h⟩ : ℝ) else 0

lemma rattinessScaleInv_def (y : ℝ) :
    rattinessScaleInv y =
      if h : y ∈ Set.Ico (0 : ℝ) 1 then (rattinessScaleOrderIso.symm ⟨y, h⟩ : ℝ) else 0 :=
  (rfl)

lemma rattinessScaleInv_of_mem {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    rattinessScaleInv y = (rattinessScaleOrderIso.symm ⟨y, hy⟩ : ℝ) := by
  simp only [rattinessScaleInv_def, hy, ↓reduceDIte]

/-- Left-inverse identity `rattinessScaleInv (rattinessScale x) = x` on `[0, ∞)`. -/
@[simp]
theorem rattinessScaleInv_rattinessScale {x : ℝ} (hx : 0 ≤ x) :
    rattinessScaleInv (rattinessScale x) = x := by
  have hx_mem : rattinessScale x ∈ Set.Ico (0 : ℝ) 1 := rattinessScale_mapsTo hx
  rw [rattinessScaleInv_of_mem hx_mem]
  have h1 : (⟨rattinessScale x, hx_mem⟩ : Set.Ico (0 : ℝ) 1) =
      rattinessScaleOrderIso ⟨x, hx⟩ := by
    ext
    exact (rattinessScaleOrderIso_apply_coe ⟨x, hx⟩).symm
  rw [h1, OrderIso.symm_apply_apply]

/-- Right-inverse identity `rattinessScale (rattinessScaleInv y) = y` on `[0, 1)`. -/
@[simp]
theorem rattinessScale_rattinessScaleInv {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    rattinessScale (rattinessScaleInv y) = y := by
  have hy_mem : y ∈ Set.Ico (0 : ℝ) 1 := ⟨hy0, hy1⟩
  rw [rattinessScaleInv_of_mem hy_mem]
  have h := congrArg (fun z : Set.Ico (0 : ℝ) 1 ↦ (z : ℝ))
    (rattinessScaleOrderIso.apply_symm_apply ⟨y, hy_mem⟩)
  simpa only [rattinessScaleOrderIso_apply_coe] using h

/-- `rattinessScaleInv` is non-negative everywhere. -/
theorem nonneg_rattinessScaleInv (y : ℝ) : 0 ≤ rattinessScaleInv y := by
  rw [rattinessScaleInv_def]
  split_ifs with hy
  · exact (rattinessScaleOrderIso.symm ⟨y, hy⟩).2
  · exact le_rfl

/-- `rattinessScaleInv` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_rattinessScaleInv : StrictMonoOn rattinessScaleInv (Set.Ico 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hy
  rw [rattinessScaleInv_of_mem hy₁, rattinessScaleInv_of_mem hy₂]
  exact rattinessScaleOrderIso.symm.strictMono (Subtype.mk_lt_mk.mpr hy)

/-- `rattinessScaleInv 0 = 0`. -/
@[simp]
theorem rattinessScaleInv_zero : rattinessScaleInv 0 = 0 := by
  simpa [rattinessScale_zero] using rattinessScaleInv_rattinessScale le_rfl

/-- `rattinessScaleInv y > 0` for `y ∈ (0, 1)`. -/
theorem pos_rattinessScaleInv {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    0 < rattinessScaleInv y := by
  simpa [rattinessScaleInv_zero] using
    strictMonoOn_rattinessScaleInv (Set.left_mem_Ico.mpr zero_lt_one) ⟨hy0.le, hy1⟩ hy0

/-- Strict inequality equivalence `rattinessScaleInv y < x ↔ y < rattinessScale x`. -/
theorem rattinessScaleInv_lt_iff {x y : ℝ} (hx : 0 ≤ x) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    rattinessScaleInv y < x ↔ y < rattinessScale x := by
  conv_lhs => rw [← rattinessScaleInv_rattinessScale hx]
  exact strictMonoOn_rattinessScaleInv.lt_iff_lt ⟨hy0, hy1⟩ (rattinessScale_mapsTo hx)

/-- Strict inequality equivalence `x < rattinessScaleInv y ↔ rattinessScale x < y`. -/
theorem lt_rattinessScaleInv_iff {x y : ℝ} (hx : 0 ≤ x) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    x < rattinessScaleInv y ↔ rattinessScale x < y := by
  conv_lhs => rw [← rattinessScaleInv_rattinessScale hx]
  exact strictMonoOn_rattinessScaleInv.lt_iff_lt (rattinessScale_mapsTo hx) ⟨hy0, hy1⟩

/-- Order-inversion equivalence `rattinessScaleInv y ≤ x ↔ y ≤ rattinessScale x`. -/
theorem rattinessScaleInv_le_iff {x y : ℝ} (hx : 0 ≤ x) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    rattinessScaleInv y ≤ x ↔ y ≤ rattinessScale x := by
  conv_lhs => rw [← rattinessScaleInv_rattinessScale hx]
  exact strictMonoOn_rattinessScaleInv.le_iff_le ⟨hy0, hy1⟩ (rattinessScale_mapsTo hx)

/-- Order-inversion equivalence `x ≤ rattinessScaleInv y ↔ rattinessScale x ≤ y`. -/
theorem le_rattinessScaleInv_iff {x y : ℝ} (hx : 0 ≤ x) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    x ≤ rattinessScaleInv y ↔ rattinessScale x ≤ y := by
  conv_lhs => rw [← rattinessScaleInv_rattinessScale hx]
  exact strictMonoOn_rattinessScaleInv.le_iff_le (rattinessScale_mapsTo hx) ⟨hy0, hy1⟩

end RattinessScale

section Proposition4

/-- Starting a timing process at `0` recovers the original timing process. -/
lemma startedTimingProcess_zero {Ω : Type*} (X : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    startedTimingProcess X 0 t ω = timingProcess X t ω := by
  rw [startedTimingProcess_def, firstHittingTime_zero, zero_add]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ≥0} {lam : ℝ}

/-- `Z_t` is square-integrable (`MemLp · 2 P`) for `exp(λ)` inter-renewal times. -/
theorem memLp_timingProcess_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (t : ℝ≥0) :
    MemLp (fun ω ↦ (timingProcess X t ω : ℝ)) 2 P := by
  have h := memLp_startedTimingProcess_of_expMeasure hX hindep hlaw 0 t
  simp_rw [startedTimingProcess_zero] at h
  exact h

/-- Expectation `𝔼[Z_t] = (1/λ)(1 - e^{-λ t})` for `exp(λ)` inter-renewal times. -/
theorem integral_timingProcess_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (t : ℝ≥0) :
    ∫ ω, (timingProcess X t ω : ℝ) ∂P = (1 / lam) * (1 - Real.exp (-(lam * t))) := by
  have h := integral_startedTimingProcess_of_expMeasure hX hindep hlaw 0 t
  simp_rw [startedTimingProcess_zero] at h
  rw [NNReal.coe_zero, zero_mul, add_zero] at h
  exact h

/-- For `t > 0`, `𝔼[Z_t] > 0`. -/
theorem integral_timingProcess_pos_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {t : ℝ≥0} (ht : 0 < t) :
    0 < ∫ ω, (timingProcess X t ω : ℝ) ∂P := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  rw [integral_timingProcess_of_expMeasure hX hindep hlaw t]
  have hpos : 0 < 1 - Real.exp (-(lam * t)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hlam ht)))
  positivity

/-- Variance `Var(Z_t) = (1/λ²)(1 - 2 λ t e^{-λ t} - e^{-2 λ t})`. -/
theorem variance_timingProcess_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (t : ℝ≥0) :
    Var[fun ω ↦ (timingProcess X t ω : ℝ); P] =
      (1 / lam ^ 2) *
        (1 - 2 * (lam * t) * Real.exp (-(lam * t)) - Real.exp (-(2 * (lam * t)))) := by
  have h := variance_startedTimingProcess_of_expMeasure hX hindep hlaw 0 t
  simp only [startedTimingProcess_zero, NNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul, mul_zero, add_zero, sub_zero, zero_sub] at h
  rw [h]
  congr 1
  rw [show -((t : ℝ) * lam) = -(lam * (t : ℝ)) by ring,
    show -(2 * (t : ℝ) * lam) = -(2 * (lam * (t : ℝ))) by ring]
  ring

/-- Rattiness of a timing process at `t > 0`: `R(Z_t) = g(λ t)`. -/
theorem rattiness_timingProcess_eq_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {t : ℝ≥0} (ht : 0 < t) :
    rattiness (fun ω ↦ (timingProcess X t ω : ℝ)) P = rattinessScale (lam * t) := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  have hlt_ne : lam * (t : ℝ) ≠ 0 := (mul_pos hlam ht).ne'
  rw [rattiness_def, variance_timingProcess_of_expMeasure hX hindep hlaw t,
    integral_timingProcess_of_expMeasure hX hindep hlaw t,
    rattinessScale_of_ne_zero hlt_ne]
  have h1 : 1 / lam ^ 2 = (1 / lam) ^ 2 := by ring
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  exact mul_div_mul_left _ _ (by positivity)

/-- `G_t = r Z_t` is square-integrable (`MemLp · 2 P`). -/
theorem memLp_growingProcess_of_expMeasure
    (r : ℝ≥0) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (t : ℝ≥0) :
    MemLp (fun ω ↦ (growingProcess r X t ω : ℝ)) 2 P := by
  have heq : (fun ω ↦ (growingProcess r X t ω : ℝ)) =
      fun ω ↦ (r : ℝ) * (timingProcess X t ω : ℝ) := by
    funext ω; simp [growingProcess_apply]
  rw [heq]
  exact (memLp_timingProcess_of_expMeasure hX hindep hlaw t).const_mul (r : ℝ)

/-- Expectation `𝔼[G_t] = (r/λ)(1 - e^{-λ t})`. -/
theorem integral_growingProcess_of_expMeasure
    (r : ℝ≥0) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (t : ℝ≥0) :
    ∫ ω, (growingProcess r X t ω : ℝ) ∂P =
      ((r : ℝ) / lam) * (1 - Real.exp (-(lam * t))) := by
  have heq : (fun ω ↦ (growingProcess r X t ω : ℝ)) =
      fun ω ↦ (r : ℝ) * (timingProcess X t ω : ℝ) := by
    funext ω; simp [growingProcess_apply]
  rw [heq, integral_const_mul, integral_timingProcess_of_expMeasure hX hindep hlaw t]
  ring

/-- For `r > 0` and `t > 0`, `𝔼[G_t] > 0`. -/
theorem integral_growingProcess_pos_of_expMeasure
    {r : ℝ≥0} (hr : 0 < r) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {t : ℝ≥0} (ht : 0 < t) :
    0 < ∫ ω, (growingProcess r X t ω : ℝ) ∂P := by
  have heq : (fun ω ↦ (growingProcess r X t ω : ℝ)) =
      fun ω ↦ (r : ℝ) * (timingProcess X t ω : ℝ) := by
    funext ω; simp [growingProcess_apply]
  rw [heq, integral_const_mul]
  exact mul_pos hr (integral_timingProcess_pos_of_expMeasure hX hindep hlaw ht)

/-- Variance `Var(G_t) = (r²/λ²)(1 - 2 λ t e^{-λ t} - e^{-2 λ t})`. -/
theorem variance_growingProcess_of_expMeasure
    (r : ℝ≥0) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (t : ℝ≥0) :
    Var[fun ω ↦ (growingProcess r X t ω : ℝ); P] =
      ((r : ℝ) ^ 2 / lam ^ 2) *
        (1 - 2 * (lam * t) * Real.exp (-(lam * t)) - Real.exp (-(2 * (lam * t)))) := by
  have heq : (fun ω ↦ (growingProcess r X t ω : ℝ)) =
      fun ω ↦ (r : ℝ) * (timingProcess X t ω : ℝ) := by
    funext ω; simp [growingProcess_apply]
  rw [heq, variance_const_mul, variance_timingProcess_of_expMeasure hX hindep hlaw t]
  ring

/-- Rattiness of a growing process with `r > 0` at `t > 0`: `R(G_t) = g(λ t)`. -/
theorem rattiness_growingProcess_eq_of_expMeasure
    {r : ℝ≥0} (hr : 0 < r) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {t : ℝ≥0} (ht : 0 < t) :
    rattiness (fun ω ↦ (growingProcess r X t ω : ℝ)) P = rattinessScale (lam * t) := by
  have heq : (fun ω ↦ (growingProcess r X t ω : ℝ)) =
      fun ω ↦ (r : ℝ) * (timingProcess X t ω : ℝ) := by
    funext ω; simp [growingProcess_apply]
  rw [heq, rattiness_const_mul P _ (NNReal.coe_pos.mpr hr),
    rattiness_timingProcess_eq_of_expMeasure hX hindep hlaw ht]

end Proposition4

section Section5Generator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ≥0} {lam : ℝ}

/-- For any continuous function `f : ℝ → ℝ`, `f(Z_t^x)` is `P`-integrable because `Z_t^x`
is a.s. bounded in `[0, t + x]`. -/
theorem integrable_comp_startedTimingProcess
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {f : ℝ → ℝ} (hf : Continuous f) (x t : ℝ≥0) :
    Integrable (fun ω ↦ f (startedTimingProcess X x t ω : ℝ)) P := by
  have hae_meas : AEMeasurable (fun ω ↦ f (startedTimingProcess X x t ω : ℝ)) P :=
    hf.measurable.comp_aemeasurable
      (hasLaw_startedTimingProcess_of_expMeasure hX hindep hlaw x t).aemeasurable
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Set.Icc (0 : ℝ) ((t : ℝ) + x)))
  have hbound : ∀ᵐ ω ∂P, ‖f (startedTimingProcess X x t ω : ℝ)‖ ≤ C := by
    filter_upwards [startedTimingProcess_ae_eq_shifted hX hindep hlaw x t] with ω hω
    refine hC _ ⟨NNReal.coe_nonneg _, ?_⟩
    rw [hω]
    split_ifs
    · exact_mod_cast le_of_eq (add_comm x t)
    · exact (by exact_mod_cast timingProcess_le_self t ω :
        (timingProcess (fun k ω' ↦ shiftedInterRenewals X x ω' k) t ω : ℝ) ≤ t).trans
        (le_add_of_nonneg_right x.coe_nonneg)
  exact Integrable.of_bound hae_meas.aestronglyMeasurable C hbound

private lemma integrable_comp_piecewise_expMeasure {lam : ℝ} (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : Continuous f) (x t : ℝ≥0) :
    Integrable (fun u : ℝ ↦ f (if (t : ℝ) < u then (t : ℝ) + x else u)) (expMeasure lam) := by
  have := isProbabilityMeasure_expMeasure hlam
  have hg : Measurable (fun u : ℝ ↦ if (t : ℝ) < u then (t : ℝ) + x else u) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_id
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Set.Icc (0 : ℝ) ((t : ℝ) + x)))
  refine Integrable.of_bound (hf.measurable.comp hg).aestronglyMeasurable C ?_
  filter_upwards [ae_pos_expMeasure lam] with u hu
  refine hC _ ?_
  split_ifs with htu
  · exact ⟨add_nonneg t.coe_nonneg x.coe_nonneg, le_rfl⟩
  · exact ⟨hu.le, (not_lt.mp htu).trans (le_add_of_nonneg_right x.coe_nonneg)⟩

private lemma integral_Ioi_exp_density_local {lam : ℝ} (hlam : 0 < lam) (t : ℝ≥0) :
    ∫ u in Set.Ioi (t : ℝ), lam * Real.exp (-(lam * u)) = Real.exp (-(lam * t)) := by
  have := isProbabilityMeasure_expMeasure hlam
  have hind := integral_expMeasure_eq_integral_Ioi hlam ((Set.Ioi (t : ℝ)).indicator (1 : ℝ → ℝ))
  have heq : ∫ u, (Set.Ioi (t : ℝ)).indicator (1 : ℝ → ℝ) u ∂expMeasure lam =
      Real.exp (-(lam * t)) := by
    rw [integral_indicator_one measurableSet_Ioi,
      measureReal_Ioi_expMeasure hlam t, ite_eq_left_iff.mpr (fun h ↦ absurd t.coe_nonneg h)]
  rw [heq] at hind
  have hfun : (fun u : ℝ ↦ (lam * Real.exp (-(lam * u))) •
        (Set.Ioi (t : ℝ)).indicator (1 : ℝ → ℝ) u) =
      (Set.Ioi (t : ℝ)).indicator (fun u : ℝ ↦ lam * Real.exp (-(lam * u))) := by
    funext u; by_cases hu : u ∈ Set.Ioi (t : ℝ) <;> simp [hu]
  rw [hfun, setIntegral_indicator measurableSet_Ioi,
    Set.Ioi_inter_Ioi, max_eq_right t.coe_nonneg] at hind
  exact hind.symm

/-- Explicit conditioning formula for `𝔼[f(Z_t^x)]` under exponential inter-renewal times. -/
theorem integral_comp_startedTimingProcess_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {f : ℝ → ℝ} (hf : Continuous f) (x t : ℝ≥0) :
    ∫ ω, f (startedTimingProcess X x t ω : ℝ) ∂P =
      (∫ u in (0 : ℝ)..(t : ℝ), lam * Real.exp (-(lam * u)) * f u) +
        f ((x : ℝ) + (t : ℝ)) * Real.exp (-(lam * (t : ℝ))) := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  have := isProbabilityMeasure_expMeasure hlam
  let g : ℝ → ℝ := fun u ↦ if (t : ℝ) < u then (t : ℝ) + x else u
  have hg : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_id
  have hlawZ := hasLaw_startedTimingProcess_of_expMeasure hX hindep hlaw x t
  have h1 : ∫ ω, f (startedTimingProcess X x t ω : ℝ) ∂P =
      ∫ u, f (g u) ∂expMeasure lam := by
    change P[f ∘ fun ω ↦ (startedTimingProcess X x t ω : ℝ)] = _
    rw [hlawZ.integral_comp hf.aestronglyMeasurable,
      integral_map hg.aemeasurable hf.aestronglyMeasurable]
  have hint : Integrable (fun u : ℝ ↦ f (g u)) (expMeasure lam) :=
    integrable_comp_piecewise_expMeasure hlam hf x t
  have hint_Ioi := (integrable_expMeasure_iff_integrableOn_Ioi hlam _).1 hint
  rw [h1, integral_expMeasure_eq_integral_Ioi hlam _,
    ← Set.Ioc_union_Ioi_eq_Ioi t.coe_nonneg,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_Ioi.mono_set Set.Ioc_subset_Ioi_self)
      (hint_Ioi.mono_set (Set.Ioi_subset_Ioi t.coe_nonneg))]
  have hIoc_eq : Set.EqOn
      (fun u : ℝ ↦ (lam * Real.exp (-(lam * u))) • f (g u))
      (fun u : ℝ ↦ lam * Real.exp (-(lam * u)) * f u) (Set.Ioc 0 t) := fun u hu ↦ by
    dsimp only [g]
    rw [smul_eq_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hu.2))]
  have hIoi_eq : Set.EqOn
      (fun u : ℝ ↦ (lam * Real.exp (-(lam * u))) • f (g u))
      (fun u : ℝ ↦ lam * Real.exp (-(lam * u)) * f ((x : ℝ) + (t : ℝ))) (Set.Ioi t) :=
    fun u hu ↦ by
      dsimp only [g]
      rw [smul_eq_mul, ite_eq_left_iff.mpr (fun h ↦ absurd (Set.mem_Ioi.1 hu) h), add_comm]
  rw [setIntegral_congr_fun measurableSet_Ioc hIoc_eq,
    setIntegral_congr_fun measurableSet_Ioi hIoi_eq,
    integral_mul_const, integral_Ioi_exp_density_local hlam t,
    intervalIntegral.integral_of_le t.coe_nonneg,
    mul_comm (Real.exp (-(lam * (t : ℝ)))) (f ((x : ℝ) + (t : ℝ)))]

/-- Infinitesimal generator of the exponential timing process `Z_t^x`: for any continuous
`f : ℝ → ℝ` having derivative `f'` at `x ≥ 0`,
`lim_{t ↓ 0} (𝔼[f(Z_t^x)] - f(x)) / t = f' - λ (f(x) - f(0))`. -/
theorem tendsto_generator_startedTimingProcess
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {f : ℝ → ℝ} (hf_cont : Continuous f) {x : ℝ≥0} {f' : ℝ}
    (hf_deriv : HasDerivAt f f' (x : ℝ)) :
    Tendsto
      (fun t : ℝ≥0 ↦ ((∫ ω, f (startedTimingProcess X x t ω : ℝ) ∂P) - f x) / (t : ℝ))
      (𝓝[>] 0) (𝓝 (f' - lam * (f x - f 0))) := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝[>] (0 : ℝ≥0)) (𝓝[>] (0 : ℝ)) :=
    (NNReal.continuous_coe.continuousWithinAt).tendsto_nhdsWithin fun _ ht ↦
      NNReal.coe_pos.mpr ht
  have hterm1 : Tendsto
      (fun u : ℝ ↦ Real.exp (-(lam * u)) * (u⁻¹ * (f ((x : ℝ) + u) - f x)))
      (𝓝[>] (0 : ℝ)) (𝓝 f') := by
    have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-(lam * u))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : ContinuousAt (fun u : ℝ ↦ Real.exp (-(lam * u))) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hexp.mul hf_deriv.tendsto_slope_zero_right
  have hterm2 : Tendsto
      (fun u : ℝ ↦ f x * (u⁻¹ * (Real.exp (-(lam * u)) - 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(lam * f x))) := by
    have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(lam * u))) (-lam) 0 := by
      have h := (hasDerivAt_const_mul (-lam) (x := (0 : ℝ))).exp
      simpa [neg_mul] using h
    have hslope := hd_exp.tendsto_slope_zero_right
    simp only [zero_add, mul_zero, neg_zero, Real.exp_zero] at hslope
    simpa [mul_comm, neg_mul] using hslope.const_mul (f x)
  let h : ℝ → ℝ := fun u ↦ lam * Real.exp (-(lam * u)) * f u
  have hh_cont : Continuous h :=
    (continuous_const.mul (continuous_const.mul continuous_id).neg.rexp).mul hf_cont
  have hterm3 : Tendsto
      (fun u : ℝ ↦ u⁻¹ * ∫ s in (0 : ℝ)..u, h s)
      (𝓝[>] (0 : ℝ)) (𝓝 (lam * f 0)) := by
    have hFTC : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, h s) (h 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 0)
        (hh_cont.stronglyMeasurableAtFilter volume (𝓝 0)) hh_cont.continuousAt
    have hslope := hFTC.tendsto_slope_zero_right
    simpa [h, zero_add, intervalIntegral.integral_same] using hslope
  have hsum : Tendsto
      (fun u : ℝ ↦
        Real.exp (-(lam * u)) * (u⁻¹ * (f ((x : ℝ) + u) - f x)) +
          f x * (u⁻¹ * (Real.exp (-(lam * u)) - 1)) +
          u⁻¹ * ∫ s in (0 : ℝ)..u, h s)
      (𝓝[>] (0 : ℝ)) (𝓝 (f' - lam * (f x - f 0))) := by
    have h123 := (hterm1.add hterm2).add hterm3
    convert h123 using 2
    ring
  refine (hsum.comp hcoe).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  dsimp only [Function.comp_def, h]
  rw [integral_comp_startedTimingProcess_of_expMeasure hX hindep hlaw hf_cont x t]
  field_simp [ht_pos.ne']
  ring

/-- Infinitesimal generator of `Z_t^x` stated directly for `DifferentiableAt` and `deriv`. -/
theorem tendsto_generator_startedTimingProcess_of_differentiableAt
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {f : ℝ → ℝ} (hf_cont : Continuous f) {x : ℝ≥0}
    (hf_diff : DifferentiableAt ℝ f (x : ℝ)) :
    Tendsto
      (fun t : ℝ≥0 ↦ ((∫ ω, f (startedTimingProcess X x t ω : ℝ) ∂P) - f x) / (t : ℝ))
      (𝓝[>] 0) (𝓝 (deriv f x - lam * (f x - f 0))) :=
  tendsto_generator_startedTimingProcess hX hindep hlaw hf_cont hf_diff.hasDerivAt

/-- Infinitesimal generator of `Z_t^x` for any globally differentiable `f : ℝ → ℝ`. -/
theorem tendsto_generator_startedTimingProcess_of_differentiable
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ≥0) :
    Tendsto
      (fun t : ℝ≥0 ↦ ((∫ ω, f (startedTimingProcess X x t ω : ℝ) ∂P) - f x) / (t : ℝ))
      (𝓝[>] 0) (𝓝 (deriv f x - lam * (f x - f 0))) :=
  tendsto_generator_startedTimingProcess hX hindep hlaw hf.continuous (hf (x : ℝ)).hasDerivAt

end Section5Generator

end Papers.arxiv_2412_14066
