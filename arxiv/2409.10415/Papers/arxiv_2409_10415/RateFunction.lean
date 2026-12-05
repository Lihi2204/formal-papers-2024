module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexey Bufetov and Kailun Chen, "Local central limit theorem for Mallows measure",
arXiv:2409.10415 (v1), https://arxiv.org/abs/2409.10415. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2409_10415.DilogarithmIdentities

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Large Deviation Rate Function, Starr Permuton Density, and Conditional-Gaussian Identities

This module formalizes the analytic properties of the large deviation rate function
$a_\beta(x, y; \delta)$, the recovery of Starr's Mallows permuton density by mixed partial
differentiation of $h_\beta(x, y)$, the logarithmic linear relation of Lemma 4.13, and the
perturbed and conditional-Gaussian parameter identities of Section 4.4 in Alexey Bufetov and
Kailun Chen, *Local central limit theorem for Mallows measure* (`arXiv:2409.10415v1`).

## Main declarations

* `Papers.arxiv_2409_10415.continuousOn_rateFun`,
  `Papers.arxiv_2409_10415.hasDerivAt_rateFun`, `Papers.arxiv_2409_10415.deriv_rateFun_eq`,
  `Papers.arxiv_2409_10415.rateFunDeriv_heightLimit_eq_zero`,
  `Papers.arxiv_2409_10415.deriv_rateFun_heightLimit_eq_zero`,
  `Papers.arxiv_2409_10415.hasDerivAt_rateFunDeriv`,
  `Papers.arxiv_2409_10415.hasDerivAt_deriv_rateFun`,
  `Papers.arxiv_2409_10415.secondDeriv_rateFun_pos`,
  `Papers.arxiv_2409_10415.rateFunSecondDeriv_heightLimit`,
  `Papers.arxiv_2409_10415.rateFunSecondDeriv_heightLimit_eq_sigmaBeta_sq`,
  `Papers.arxiv_2409_10415.iteratedDeriv_two_rateFun_heightLimit`,
  `Papers.arxiv_2409_10415.strictConvexOn_rateFun`,
  `Papers.arxiv_2409_10415.convexOn_rateFun`,
  `Papers.arxiv_2409_10415.strictAntiOn_rateFun_left`,
  `Papers.arxiv_2409_10415.strictMonoOn_rateFun_right`,
  `Papers.arxiv_2409_10415.rateFun_nonneg`, `Papers.arxiv_2409_10415.rateFun_pos_of_ne`,
  `Papers.arxiv_2409_10415.rateFun_eq_zero_iff`: convexity, derivatives, monotonicity, and
  unique zero of $a_\beta(x, y; \delta)$
* `Papers.arxiv_2409_10415.starr_denom_pos`,
  `Papers.arxiv_2409_10415.starr_density_eq_mixed_partial`: Starr's Mallows permuton density as
  the mixed partial derivative $\partial_x \partial_y h_\beta(x, y)$
* `Papers.arxiv_2409_10415.log_one_sub_exp_heightLimit`,
  `Papers.arxiv_2409_10415.log_one_sub_exp_sub_left_heightLimit`,
  `Papers.arxiv_2409_10415.log_one_sub_exp_sub_right_heightLimit`,
  `Papers.arxiv_2409_10415.log_one_sub_exp_complement_heightLimit`,
  `Papers.arxiv_2409_10415.log_heightLimit_linear_relation`: logarithmic identities at
  $\delta = h_\beta(x, y)$
* `Papers.arxiv_2409_10415.shift_log_heightLimit_eq_zero`,
  `Papers.arxiv_2409_10415.complement_log_heightLimit_eq_zero`,
  `Papers.arxiv_2409_10415.uBeta_pos`, `Papers.arxiv_2409_10415.vBeta_pos`,
  `Papers.arxiv_2409_10415.uBeta_eq`, `Papers.arxiv_2409_10415.vBeta_eq`,
  `Papers.arxiv_2409_10415.beta_mul_uBeta_eq_sigmaBeta_mul_sqrt`,
  `Papers.arxiv_2409_10415.perturbed_exponent_complete_square`,
  `Papers.arxiv_2409_10415.shift_left_mem_Ioo`,
  `Papers.arxiv_2409_10415.shift_right_mem_Ioo`,
  `Papers.arxiv_2409_10415.heightLimit_shift`,
  `Papers.arxiv_2409_10415.heightLimit_shift_symm`,
  `Papers.arxiv_2409_10415.sigmaBeta_sq_shift`,
  `Papers.arxiv_2409_10415.muBeta_coeff_shift`: perturbed local CLT and multi-point conditional
  Gaussian parameter identities

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.10415v1`):
* Lemma 4.6: `continuousOn_rateFun`,
  `hasDerivAt_rateFun`, `rateFunDeriv_heightLimit_eq_zero`, `hasDerivAt_rateFunDeriv`,
  `secondDeriv_rateFun_pos`, `rateFunSecondDeriv_heightLimit`, `strictConvexOn_rateFun`,
  `convexOn_rateFun`, `rateFun_nonneg`, `rateFun_eq_zero_iff`
* Remark 4.8 (`main.tex` lines 587–591): `starr_denom_pos`, `starr_density_eq_mixed_partial`
* Lemma 4.13: `log_heightLimit_linear_relation`
* Section 4.4 (`main.tex` lines 854–865, 921–927): `shift_log_heightLimit_eq_zero`, `uBeta_eq`,
  `vBeta_eq`, `perturbed_exponent_complete_square`, `heightLimit_shift`, `sigmaBeta_sq_shift`,
  `muBeta_coeff_shift`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_10415

open Filter Set Real
open scoped Topology

/-! ### Logarithmic Identities at the Limiting Height -/

section LogIdentities

/-- Logarithmic factorization $\ln(1 - e^{-\delta \beta}) = \ln(1 - e^{-x \beta}) +
\ln(1 - e^{-y \beta}) - \ln(1 - e^{-\beta})$ for $\delta = h_\beta(x, y)$. -/
theorem log_one_sub_exp_heightLimit {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    Real.log (1 - Real.exp (-heightLimit β x y * β)) =
      Real.log (1 - Real.exp (-x * β)) + Real.log (1 - Real.exp (-y * β)) -
        Real.log (1 - Real.exp (-β)) := by
  have hx1 : 0 < 1 - Real.exp (-β * x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.1]))
  have hy1 : 0 < 1 - Real.exp (-β * y) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hy.1]))
  have hβ1 : 0 < 1 - Real.exp (-β) := one_sub_exp_neg_pos hβ
  rw [show -heightLimit β x y * β = -β * heightLimit β x y by ring,
    show -x * β = -β * x by ring, show -y * β = -β * y by ring,
    one_sub_exp_neg_mul_heightLimit hβ hx hy,
    Real.log_div (mul_pos hx1 hy1).ne' hβ1.ne', Real.log_mul hx1.ne' hy1.ne']

/-- Logarithmic identity for $\ln(1 - e^{-(x - \delta)\beta})$ at $\delta = h_\beta(x, y)$. -/
theorem log_one_sub_exp_sub_left_heightLimit {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    Real.log (1 - Real.exp (-(x - heightLimit β x y) * β)) =
      Real.log (1 - Real.exp (-x * β)) + Real.log (1 - Real.exp (-(1 - y) * β)) - β * y -
        Real.log (Real.exp (-β * x) + Real.exp (-β * y) -
          Real.exp (-β * (x + y)) - Real.exp (-β)) := by
  have hx1 : 0 < 1 - Real.exp (-β * x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.1]))
  have hy1 : 0 < 1 - Real.exp (-β * (1 - y)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hy.2]))
  have hden := heightLimit_denom_pos hβ hx hy
  rw [show -(x - heightLimit β x y) * β = -β * (x - heightLimit β x y) by ring,
    show -x * β = -β * x by ring, show -(1 - y) * β = -β * (1 - y) by ring,
    one_sub_exp_neg_mul_sub_left hβ hx hy,
    Real.log_div (mul_pos (mul_pos hx1 hy1) (Real.exp_pos _)).ne' hden.ne',
    Real.log_mul (mul_pos hx1 hy1).ne' (Real.exp_pos _).ne',
    Real.log_mul hx1.ne' hy1.ne', Real.log_exp]
  ring

/-- Logarithmic identity for $\ln(1 - e^{-(y - \delta)\beta})$ at $\delta = h_\beta(x, y)$. -/
theorem log_one_sub_exp_sub_right_heightLimit {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    Real.log (1 - Real.exp (-(y - heightLimit β x y) * β)) =
      Real.log (1 - Real.exp (-(1 - x) * β)) + Real.log (1 - Real.exp (-y * β)) - β * x -
        Real.log (Real.exp (-β * x) + Real.exp (-β * y) -
          Real.exp (-β * (x + y)) - Real.exp (-β)) := by
  rw [heightLimit_symm β x y, log_one_sub_exp_sub_left_heightLimit hβ hy hx, add_comm y x]
  ring_nf

/-- Logarithmic factorization for $\ln(1 - e^{-(1 - x - y + \delta)\beta})$ at
$\delta = h_\beta(x, y)$. -/
theorem log_one_sub_exp_complement_heightLimit {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    Real.log (1 - Real.exp (-(1 - x - y + heightLimit β x y) * β)) =
      Real.log (1 - Real.exp (-(1 - x) * β)) + Real.log (1 - Real.exp (-(1 - y) * β)) -
        Real.log (1 - Real.exp (-β)) := by
  have hx1 : 0 < 1 - Real.exp (-β * (1 - x)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.2]))
  have hy1 : 0 < 1 - Real.exp (-β * (1 - y)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hy.2]))
  have hβ1 : 0 < 1 - Real.exp (-β) := one_sub_exp_neg_pos hβ
  rw [show -(1 - x - y + heightLimit β x y) * β = -β * (1 - x - y + heightLimit β x y) by ring,
    show -(1 - x) * β = -β * (1 - x) by ring,
    show -(1 - y) * β = -β * (1 - y) by ring,
    one_sub_exp_neg_mul_complement hβ hx hy,
    Real.log_div (mul_pos hx1 hy1).ne' hβ1.ne', Real.log_mul hx1.ne' hy1.ne']

private lemma log_heightLimit_denom_eq {β x y : ℝ} (hβ : 0 < β) :
    Real.log (Real.exp (-β * x) + Real.exp (-β * y) -
        Real.exp (-β * (x + y)) - Real.exp (-β)) =
      Real.log (1 - Real.exp (-β)) - β * heightLimit β x y := by
  rw [heightLimit_def]
  field_simp [hβ.ne']
  ring

/-- Vanishing linear combination of logarithms and quadratic terms at $\delta = h_\beta(x, y)$. -/
theorem log_heightLimit_linear_relation {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    (β ^ 2 / 2) * (x + y) * heightLimit β x y - β ^ 2 * x * y -
      (1 / 2) * Real.log (1 - Real.exp (-heightLimit β x y * β)) -
      (x * β / 2) * Real.log (1 - Real.exp (-(x - heightLimit β x y) * β)) -
      (y * β / 2) * Real.log (1 - Real.exp (-(y - heightLimit β x y) * β)) -
      ((1 + (1 - x - y) * β) / 2) *
        Real.log (1 - Real.exp (-(1 - x - y + heightLimit β x y) * β)) +
      ((1 + x * β) / 2) * Real.log (1 - Real.exp (-x * β)) +
      ((1 + y * β) / 2) * Real.log (1 - Real.exp (-y * β)) +
      ((1 + (1 - x) * β) / 2) * Real.log (1 - Real.exp (-(1 - x) * β)) +
      ((1 + (1 - y) * β) / 2) * Real.log (1 - Real.exp (-(1 - y) * β)) -
      (1 + β / 2) * Real.log (1 - Real.exp (-β)) = 0 := by
  rw [log_one_sub_exp_heightLimit hβ hx hy,
    log_one_sub_exp_sub_left_heightLimit hβ hx hy,
    log_one_sub_exp_sub_right_heightLimit hβ hx hy,
    log_one_sub_exp_complement_heightLimit hβ hx hy,
    log_heightLimit_denom_eq hβ]
  ring

end LogIdentities

/-! ### Convexity, Derivatives, and Unique Minimum of the Rate Function -/

section RateFunction

private lemma polylog_exp_continuousOn {a b : ℝ} {S : Set ℝ} (hnonneg : ∀ δ ∈ S, 0 ≤ a * δ + b) :
    ContinuousOn (fun δ : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-(a * δ + b)))) S := by
  have hcont : ContinuousOn (MultipleZeta.polylog 2) (Icc (-1 : ℝ) 1) :=
    MultipleZeta.continuousOn_polylog_of_two_le le_rfl
  refine hcont.comp (Real.continuous_exp.comp
    ((continuous_const.mul continuous_id').add continuous_const).neg).continuousOn ?_
  intro δ hδ
  refine ⟨by linarith [Real.exp_pos (-(a * δ + b))], Real.exp_le_one_iff.mpr ?_⟩
  linarith [hnonneg δ hδ]

/-- Continuity of the large deviation rate function $a_\beta(x, y; \delta)$ on the admissible
interval $[\max(x + y - 1, 0), \min(x, y)]$. -/
theorem continuousOn_rateFun {β x y : ℝ} (hβ : 0 < β) :
    ContinuousOn (rateFun β x y) (Icc (max (x + y - 1) 0) (min x y)) := by
  have hc1 : ContinuousOn (fun δ : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-β * δ)))
      (Icc (max (x + y - 1) 0) (min x y)) := by
    have h := polylog_exp_continuousOn (a := β) (b := 0)
      (S := Icc (max (x + y - 1) 0) (min x y)) fun δ hδ ↦ by
        have h0 : 0 ≤ δ := (le_max_right _ _).trans hδ.1
        nlinarith
    exact h.congr fun δ _ ↦ by congr 2; ring
  have hc2 : ContinuousOn (fun δ : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-β * (x - δ))))
      (Icc (max (x + y - 1) 0) (min x y)) := by
    have h := polylog_exp_continuousOn (a := -β) (b := β * x)
      (S := Icc (max (x + y - 1) 0) (min x y)) fun δ hδ ↦ by
        have hle : δ ≤ x := hδ.2.trans (min_le_left _ _)
        nlinarith
    exact h.congr fun δ _ ↦ by congr 2; ring
  have hc3 : ContinuousOn (fun δ : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-β * (y - δ))))
      (Icc (max (x + y - 1) 0) (min x y)) := by
    have h := polylog_exp_continuousOn (a := -β) (b := β * y)
      (S := Icc (max (x + y - 1) 0) (min x y)) fun δ hδ ↦ by
        have hle : δ ≤ y := hδ.2.trans (min_le_right _ _)
        nlinarith
    exact h.congr fun δ _ ↦ by congr 2; ring
  have hc4 : ContinuousOn
      (fun δ : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-β * (1 - x - y + δ))))
      (Icc (max (x + y - 1) 0) (min x y)) := by
    have h := polylog_exp_continuousOn (a := β) (b := β * (1 - x - y))
      (S := Icc (max (x + y - 1) 0) (min x y)) fun δ hδ ↦ by
        have hge : x + y - 1 ≤ δ := (le_max_left _ _).trans hδ.1
        nlinarith
    exact h.congr fun δ _ ↦ by congr 2; ring
  have hquad : ContinuousOn (fun δ : ℝ ↦ β ^ 2 * (x - δ) * (y - δ) - Real.pi ^ 2 / 6)
      (Icc (max (x + y - 1) 0) (min x y)) :=
    (((continuous_const.mul (continuous_const.sub continuous_id')).mul
      (continuous_const.sub continuous_id')).sub continuous_const).continuousOn
  refine continuousOn_const.mul ?_
  exact (((((((((hquad.add hc1).add hc2).add hc3).add hc4).add continuousOn_const).sub
    continuousOn_const).sub continuousOn_const).sub continuousOn_const).sub continuousOn_const)

private lemma hasDerivAt_polylog_exp_linear {a b δ : ℝ} (hpos : 0 < a * δ + b) :
    HasDerivAt (fun s : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-(a * s + b))))
      (a * Real.log (1 - Real.exp (-(a * δ + b)))) δ := by
  have hexp_pos : 0 < Real.exp (-(a * δ + b)) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-(a * δ + b)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlin : HasDerivAt (fun s : ℝ ↦ -(a * s + b)) (-a) δ :=
    (((hasDerivAt_id' δ).const_mul a).add_const b).fun_neg.congr_deriv (by ring)
  have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-(a * s + b)))
      (Real.exp (-(a * δ + b)) * (-a)) δ := hlin.exp
  have hd := (MultipleZeta.hasDerivAt_polylog_two hexp_pos.ne'
    (abs_lt.mpr ⟨by linarith, hexp_lt1⟩)).comp δ hexp_d
  refine hd.congr_deriv ?_
  field_simp [hexp_pos.ne']

/-- First derivative of the rate function $a_\beta(x, y; \delta)$ on the open admissible
interval $(\max(x + y - 1, 0), \min(x, y))$. -/
theorem hasDerivAt_rateFun {β x y δ : ℝ} (hβ : 0 < β)
    (hδ : δ ∈ Ioo (max (x + y - 1) 0) (min x y)) :
    HasDerivAt (rateFun β x y) (rateFunDeriv β x y δ) δ := by
  have hδ0 : 0 < δ := (le_max_right _ _).trans_lt hδ.1
  have hδx : δ < x := hδ.2.trans_le (min_le_left _ _)
  have hδy : δ < y := hδ.2.trans_le (min_le_right _ _)
  have hδc : x + y - 1 < δ := (le_max_left _ _).trans_lt hδ.1
  have hquad : HasDerivAt (fun s : ℝ ↦ β ^ 2 * (x - s) * (y - s) - Real.pi ^ 2 / 6)
      (β ^ 2 * (2 * δ - x - y)) δ := by
    have hx_d := (hasDerivAt_id' δ).const_sub x
    have hy_d := (hasDerivAt_id' δ).const_sub y
    refine (((hx_d.const_mul (β ^ 2)).fun_mul hy_d).sub_const (Real.pi ^ 2 / 6)).congr_deriv ?_
    ring
  have hd1 : HasDerivAt (fun s : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-β * s)))
      (β * Real.log (1 - Real.exp (-δ * β))) δ := by
    have h := hasDerivAt_polylog_exp_linear (a := β) (b := 0) (δ := δ) (by nlinarith)
    have hfun : (fun s : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-(β * s + 0)))) =
        (fun s : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-β * s))) := by
      ext s; congr 2; ring
    rw [hfun] at h
    exact h.congr_deriv (by congr 4; ring)
  have hd2 : HasDerivAt (fun s : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-β * (x - s))))
      (-β * Real.log (1 - Real.exp (-(x - δ) * β))) δ := by
    have h := hasDerivAt_polylog_exp_linear (a := -β) (b := β * x) (δ := δ) (by nlinarith)
    have hfun : (fun s : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-(-β * s + β * x)))) =
        (fun s : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-β * (x - s)))) := by
      ext s; congr 2; ring
    rw [hfun] at h
    exact h.congr_deriv (by congr 4; ring)
  have hd3 : HasDerivAt (fun s : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-β * (y - s))))
      (-β * Real.log (1 - Real.exp (-(y - δ) * β))) δ := by
    have h := hasDerivAt_polylog_exp_linear (a := -β) (b := β * y) (δ := δ) (by nlinarith)
    have hfun : (fun s : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-(-β * s + β * y)))) =
        (fun s : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-β * (y - s)))) := by
      ext s; congr 2; ring
    rw [hfun] at h
    exact h.congr_deriv (by congr 4; ring)
  have hd4 : HasDerivAt (fun s : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-β * (1 - x - y + s))))
      (β * Real.log (1 - Real.exp (-(1 - x - y + δ) * β))) δ := by
    have h := hasDerivAt_polylog_exp_linear (a := β) (b := β * (1 - x - y)) (δ := δ) (by nlinarith)
    have hfun : (fun s : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-(β * s + β * (1 - x - y))))) =
        (fun s : ℝ ↦ MultipleZeta.polylog 2 (Real.exp (-β * (1 - x - y + s)))) := by
      ext s; congr 2; ring
    rw [hfun] at h
    exact h.congr_deriv (by congr 4; ring)
  change HasDerivAt (fun s ↦ rateFun β x y s) (rateFunDeriv β x y δ) δ
  simp only [rateFun_def]
  refine ((((((((((hquad.fun_add hd1).fun_add hd2).fun_add hd3).fun_add hd4).add_const
    _).sub_const _).sub_const _).sub_const _).sub_const _).const_mul (1 / β)).congr_deriv ?_
  rw [rateFunDeriv_def]
  field_simp [hβ.ne']
  ring

/-- Explicit `deriv` formula for $a_\beta(x, y; \delta)$ on $(\max(x + y - 1, 0), \min(x, y))$. -/
theorem deriv_rateFun_eq {β x y δ : ℝ} (hβ : 0 < β)
    (hδ : δ ∈ Ioo (max (x + y - 1) 0) (min x y)) :
    deriv (rateFun β x y) δ = rateFunDeriv β x y δ :=
  (hasDerivAt_rateFun hβ hδ).deriv

/-- Vanishing of `rateFunDeriv` at $\delta = h_\beta(x, y)$. -/
theorem rateFunDeriv_heightLimit_eq_zero {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    rateFunDeriv β x y (heightLimit β x y) = 0 := by
  rw [rateFunDeriv_def, log_one_sub_exp_heightLimit hβ hx hy,
    log_one_sub_exp_sub_left_heightLimit hβ hx hy,
    log_one_sub_exp_sub_right_heightLimit hβ hx hy,
    log_one_sub_exp_complement_heightLimit hβ hx hy,
    log_heightLimit_denom_eq hβ]
  ring

/-- Vanishing of the first derivative $\frac{d}{d\delta} a_\beta(x, y; \delta)$ at
$\delta = h_\beta(x, y)$. -/
theorem deriv_rateFun_heightLimit_eq_zero {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    deriv (rateFun β x y) (heightLimit β x y) = 0 := by
  rw [deriv_rateFun_eq hβ (heightLimit_mem_Ioo hβ hx hy),
    rateFunDeriv_heightLimit_eq_zero hβ hx hy]

private lemma hasDerivAt_log_one_sub_exp_linear {a b δ : ℝ} (hpos : 0 < a * δ + b) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 - Real.exp (-(a * s + b))))
      (a * (Real.exp (-(a * δ + b)) / (1 - Real.exp (-(a * δ + b))))) δ := by
  have h1e : 0 < 1 - Real.exp (-(a * δ + b)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hlin : HasDerivAt (fun s : ℝ ↦ -(a * s + b)) (-a) δ :=
    (((hasDerivAt_id' δ).const_mul a).add_const b).fun_neg.congr_deriv (by ring)
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-(a * s + b)))
      (-(Real.exp (-(a * δ + b)) * (-a))) δ :=
    hlin.exp.const_sub 1
  refine (hsub.log h1e.ne').congr_deriv ?_
  ring

/-- Derivative of `rateFunDeriv` on $(\max(x + y - 1, 0), \min(x, y))$. -/
theorem hasDerivAt_rateFunDeriv {β x y δ : ℝ} (hβ : 0 < β)
    (hδ : δ ∈ Ioo (max (x + y - 1) 0) (min x y)) :
    HasDerivAt (rateFunDeriv β x y) (rateFunSecondDeriv β x y δ) δ := by
  have hδ0 : 0 < δ := (le_max_right _ _).trans_lt hδ.1
  have hδx : δ < x := hδ.2.trans_le (min_le_left _ _)
  have hδy : δ < y := hδ.2.trans_le (min_le_right _ _)
  have hδc : x + y - 1 < δ := (le_max_left _ _).trans_lt hδ.1
  have hlin : HasDerivAt (fun s : ℝ ↦ β * (2 * s - x - y)) (2 * β) δ := by
    refine (((((hasDerivAt_id' δ).const_mul 2).sub_const x).sub_const y).const_mul β).congr_deriv
      ?_
    ring
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - Real.exp (-(x - s) * β)))
      (-β * (Real.exp (-(x - δ) * β) / (1 - Real.exp (-(x - δ) * β)))) δ := by
    have h := hasDerivAt_log_one_sub_exp_linear (a := -β) (b := β * x) (δ := δ) (by nlinarith)
    have hfun : (fun s : ℝ ↦ Real.log (1 - Real.exp (-(-β * s + β * x)))) =
        (fun s : ℝ ↦ Real.log (1 - Real.exp (-(x - s) * β))) := by
      ext s; congr 3; ring
    rw [hfun] at h
    exact h.congr_deriv (by rw [show -(-β * δ + β * x) = -(x - δ) * β by ring])
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - Real.exp (-(y - s) * β)))
      (-β * (Real.exp (-(y - δ) * β) / (1 - Real.exp (-(y - δ) * β)))) δ := by
    have h := hasDerivAt_log_one_sub_exp_linear (a := -β) (b := β * y) (δ := δ) (by nlinarith)
    have hfun : (fun s : ℝ ↦ Real.log (1 - Real.exp (-(-β * s + β * y)))) =
        (fun s : ℝ ↦ Real.log (1 - Real.exp (-(y - s) * β))) := by
      ext s; congr 3; ring
    rw [hfun] at h
    exact h.congr_deriv (by rw [show -(-β * δ + β * y) = -(y - δ) * β by ring])
  have hd3 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - Real.exp (-s * β)))
      (β * (Real.exp (-δ * β) / (1 - Real.exp (-δ * β)))) δ := by
    have h := hasDerivAt_log_one_sub_exp_linear (a := β) (b := 0) (δ := δ) (by nlinarith)
    have hfun : (fun s : ℝ ↦ Real.log (1 - Real.exp (-(β * s + 0)))) =
        (fun s : ℝ ↦ Real.log (1 - Real.exp (-s * β))) := by
      ext s; congr 3; ring
    rw [hfun] at h
    exact h.congr_deriv (by rw [show -(β * δ + 0) = -δ * β by ring])
  have hd4 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - Real.exp (-(1 - x - y + s) * β)))
      (β * (Real.exp (-(1 - x - y + δ) * β) / (1 - Real.exp (-(1 - x - y + δ) * β)))) δ := by
    have h := hasDerivAt_log_one_sub_exp_linear (a := β) (b := β * (1 - x - y)) (δ := δ)
      (by nlinarith)
    have hfun : (fun s : ℝ ↦ Real.log (1 - Real.exp (-(β * s + β * (1 - x - y))))) =
        (fun s : ℝ ↦ Real.log (1 - Real.exp (-(1 - x - y + s) * β))) := by
      ext s; congr 3; ring
    rw [hfun] at h
    exact h.congr_deriv (by rw [show -(β * δ + β * (1 - x - y)) = -(1 - x - y + δ) * β by ring])
  refine ((((hlin.fun_sub hd1).fun_sub hd2).fun_add hd3).fun_add hd4).congr_deriv ?_
  rw [rateFunSecondDeriv_def]
  ring

/-- Second derivative of $a_\beta(x, y; \delta)$ on $(\max(x + y - 1, 0), \min(x, y))$. -/
theorem hasDerivAt_deriv_rateFun {β x y δ : ℝ} (hβ : 0 < β)
    (hδ : δ ∈ Ioo (max (x + y - 1) 0) (min x y)) :
    HasDerivAt (deriv (rateFun β x y)) (rateFunSecondDeriv β x y δ) δ := by
  refine (hasDerivAt_rateFunDeriv hβ hδ).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hδ.1 hδ.2] with s hs using deriv_rateFun_eq hβ hs

/-- Strict positivity of the second derivative `rateFunSecondDeriv` on
$(\max(x + y - 1, 0), \min(x, y))$. -/
theorem secondDeriv_rateFun_pos {β x y δ : ℝ} (hβ : 0 < β)
    (hδ : δ ∈ Ioo (max (x + y - 1) 0) (min x y)) :
    0 < rateFunSecondDeriv β x y δ := by
  rw [rateFunSecondDeriv_def]
  have hδ0 : 0 < δ := (le_max_right _ _).trans_lt hδ.1
  have hδx : δ < x := hδ.2.trans_le (min_le_left _ _)
  have hδy : δ < y := hδ.2.trans_le (min_le_right _ _)
  have hδc : x + y - 1 < δ := (le_max_left _ _).trans_lt hδ.1
  have hd1 : 0 < 1 - Real.exp (-δ * β) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hd2 : 0 < 1 - Real.exp (-(x - δ) * β) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hd3 : 0 < 1 - Real.exp (-(y - δ) * β) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hd4 : 0 < 1 - Real.exp (-(1 - x - y + δ) * β) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  positivity

/-- Identity `rateFunSecondDeriv β x y (heightLimit β x y) = sigmaBeta β x y ^ 2`. -/
theorem rateFunSecondDeriv_heightLimit_eq_sigmaBeta_sq {β x y : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    rateFunSecondDeriv β x y (heightLimit β x y) = sigmaBeta β x y ^ 2 := by
  set δ := heightLimit β x y
  have hδ := heightLimit_mem_Ioo hβ hx hy
  have hδ0 : 0 < δ := (le_max_right _ _).trans_lt hδ.1
  have hδx : δ < x := hδ.2.trans_le (min_le_left _ _)
  have hδy : δ < y := hδ.2.trans_le (min_le_right _ _)
  have hδc : x + y - 1 < δ := (le_max_left _ _).trans_lt hδ.1
  have h1Z0 : 0 < 1 - Real.exp (-β) := one_sub_exp_neg_pos hβ
  have h1XB0 : 0 < 1 - Real.exp (-β * (x - δ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have h1YB0 : 0 < 1 - Real.exp (-β * (y - δ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  rw [rateFunSecondDeriv_def, sigmaBeta_def, Real.sq_sqrt (by positivity)]
  have he1 : Real.exp (-δ * β) = Real.exp (-β * δ) := by congr 1; ring
  have he2 : Real.exp (-(x - δ) * β) = Real.exp (-β * x) / Real.exp (-β * δ) := by
    rw [← Real.exp_sub]; congr 1; ring
  have he2' : Real.exp (-β * (x - δ)) = Real.exp (-β * x) / Real.exp (-β * δ) := by
    rw [← Real.exp_sub]; congr 1; ring
  have he3 : Real.exp (-(y - δ) * β) = Real.exp (-β * y) / Real.exp (-β * δ) := by
    rw [← Real.exp_sub]; congr 1; ring
  have he3' : Real.exp (-β * (y - δ)) = Real.exp (-β * y) / Real.exp (-β * δ) := by
    rw [← Real.exp_sub]; congr 1; ring
  have he4 : Real.exp (-(1 - x - y + δ) * β) =
      Real.exp (-β) * Real.exp (-β * δ) / (Real.exp (-β * x) * Real.exp (-β * y)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  have he4' : Real.exp (-β * (1 - x - y + δ)) =
      Real.exp (-β) * Real.exp (-β * δ) / (Real.exp (-β * x) * Real.exp (-β * y)) := by
    rw [← he4]; congr 1; ring
  have h1c0 : 0 < 1 - Real.exp (-β * (1 - x - y + δ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  rw [he2'] at h1XB0
  rw [he3'] at h1YB0
  rw [he4'] at h1c0
  rw [he1, he2, he2', he3, he3', he4]
  have hXY : Real.exp (-β * (x + y)) = Real.exp (-β * x) * Real.exp (-β * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have hB_eq : Real.exp (-β * δ) =
      (Real.exp (-β * x) + Real.exp (-β * y) -
        Real.exp (-β * x) * Real.exp (-β * y) - Real.exp (-β)) / (1 - Real.exp (-β)) := by
    dsimp [δ]; rw [exp_neg_mul_heightLimit hβ hx hy, hXY]
  set X := Real.exp (-β * x)
  set Y := Real.exp (-β * y)
  set Z := Real.exp (-β)
  set B := Real.exp (-β * δ)
  have hX0 : 0 < X := Real.exp_pos _
  have hY0 : 0 < Y := Real.exp_pos _
  have hB0 : 0 < B := Real.exp_pos _
  have h1B : 0 < 1 - B := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hBX : B - X ≠ 0 := by
    intro h; apply h1XB0.ne'; rw [sub_eq_zero.mp h, div_self hX0.ne', sub_self]
  have hBY : B - Y ≠ 0 := by
    intro h; apply h1YB0.ne'; rw [sub_eq_zero.mp h, div_self hY0.ne', sub_self]
  have hXZ : X - Z ≠ 0 := (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith [hx.2]))).ne'
  have hYZ : Y - Z ≠ 0 := (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith [hy.2]))).ne'
  have h1c_eq : 1 - Z * B / (X * Y) = (X - Z) * (Y - Z) / (X * Y * (1 - Z)) := by
    rw [hB_eq]; field_simp [hX0.ne', hY0.ne', h1Z0.ne']; ring
  rw [h1c_eq]
  field_simp [hB0.ne', hX0.ne', hY0.ne', h1Z0.ne', h1B.ne', h1XB0.ne', h1YB0.ne',
    hBX, hBY, hXZ, hYZ]
  rw [hB_eq]
  field_simp [h1Z0.ne']
  ring

/-- Evaluation of the second derivative formula at $\delta = h_\beta(x, y)$:
`rateFunSecondDeriv β x y (heightLimit β x y) = β * Real.exp (2 * dBeta β x y)`. -/
theorem rateFunSecondDeriv_heightLimit {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    rateFunSecondDeriv β x y (heightLimit β x y) = β * Real.exp (2 * dBeta β x y) := by
  rw [rateFunSecondDeriv_heightLimit_eq_sigmaBeta_sq hβ hx hy, sigmaBeta_sq hβ hx hy]

/-- Evaluation of the second iterated derivative $\frac{d^2}{d\delta^2} a_\beta(x, y; \delta)$
at $\delta = h_\beta(x, y)$. -/
theorem iteratedDeriv_two_rateFun_heightLimit {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (rateFun β x y) (heightLimit β x y) = β * Real.exp (2 * dBeta β x y) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (hasDerivAt_deriv_rateFun hβ (heightLimit_mem_Ioo hβ hx hy)).deriv,
    rateFunSecondDeriv_heightLimit hβ hx hy]

/-- Strict convexity of $a_\beta(x, y; \delta)$ on $[\max(x + y - 1, 0), \min(x, y)]$. -/
theorem strictConvexOn_rateFun {β x y : ℝ} (hβ : 0 < β) :
    StrictConvexOn ℝ (Icc (max (x + y - 1) 0) (min x y)) (rateFun β x y) := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc _ _) (continuousOn_rateFun hβ) ?_
  intro δ hδ
  rw [interior_Icc] at hδ
  change 0 < deriv (deriv (rateFun β x y)) δ
  rw [(hasDerivAt_deriv_rateFun hβ hδ).deriv]
  exact secondDeriv_rateFun_pos hβ hδ

/-- Convexity of $a_\beta(x, y; \delta)$ on $[\max(x + y - 1, 0), \min(x, y)]$. -/
theorem convexOn_rateFun {β x y : ℝ} (hβ : 0 < β) :
    ConvexOn ℝ (Icc (max (x + y - 1) 0) (min x y)) (rateFun β x y) :=
  (strictConvexOn_rateFun hβ).convexOn

private lemma strictMonoOn_rateFunDeriv {β x y : ℝ} (hβ : 0 < β) :
    StrictMonoOn (rateFunDeriv β x y) (Ioo (max (x + y - 1) 0) (min x y)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
  · intro δ hδ
    exact (hasDerivAt_rateFunDeriv hβ hδ).continuousAt.continuousWithinAt
  · intro δ hδ
    rw [interior_Ioo] at hδ
    rw [(hasDerivAt_rateFunDeriv hβ hδ).deriv]
    exact secondDeriv_rateFun_pos hβ hδ

/-- Strict antotonicity of $a_\beta(x, y; \delta)$ on $[\max(x + y - 1, 0), h_\beta(x, y)]$. -/
theorem strictAntiOn_rateFun_left {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (rateFun β x y) (Icc (max (x + y - 1) 0) (heightLimit β x y)) := by
  have hh := heightLimit_mem_Ioo hβ hx hy
  have hsub : Icc (max (x + y - 1) 0) (heightLimit β x y) ⊆
      Icc (max (x + y - 1) 0) (min x y) :=
    Icc_subset_Icc_right hh.2.le
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ((continuousOn_rateFun hβ).mono hsub) ?_
  intro δ hδ
  rw [interior_Icc] at hδ
  have hδ_mem : δ ∈ Ioo (max (x + y - 1) 0) (min x y) := ⟨hδ.1, hδ.2.trans hh.2⟩
  rw [deriv_rateFun_eq hβ hδ_mem, ← rateFunDeriv_heightLimit_eq_zero hβ hx hy]
  exact strictMonoOn_rateFunDeriv hβ hδ_mem hh hδ.2

/-- Strict monotonicity of $a_\beta(x, y; \delta)$ on $[h_\beta(x, y), \min(x, y)]$. -/
theorem strictMonoOn_rateFun_right {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (rateFun β x y) (Icc (heightLimit β x y) (min x y)) := by
  have hh := heightLimit_mem_Ioo hβ hx hy
  have hsub : Icc (heightLimit β x y) (min x y) ⊆
      Icc (max (x + y - 1) 0) (min x y) :=
    Icc_subset_Icc_left hh.1.le
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ((continuousOn_rateFun hβ).mono hsub) ?_
  intro δ hδ
  rw [interior_Icc] at hδ
  have hδ_mem : δ ∈ Ioo (max (x + y - 1) 0) (min x y) := ⟨hh.1.trans hδ.1, hδ.2⟩
  rw [deriv_rateFun_eq hβ hδ_mem, ← rateFunDeriv_heightLimit_eq_zero hβ hx hy]
  exact strictMonoOn_rateFunDeriv hβ hh hδ_mem hδ.1

/-- Strict positivity of $a_\beta(x, y; \delta)$ away from $\delta = h_\beta(x, y)$ on
$[\max(x + y - 1, 0), \min(x, y)]$. -/
theorem rateFun_pos_of_ne {β x y δ : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hδ : δ ∈ Icc (max (x + y - 1) 0) (min x y))
    (hne : δ ≠ heightLimit β x y) :
    0 < rateFun β x y δ := by
  have hh := heightLimit_mem_Ioo hβ hx hy
  rw [← rateFun_heightLimit_eq_zero hβ hx hy]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictAntiOn_rateFun_left hβ hx hy ⟨hδ.1, hlt.le⟩ ⟨hh.1.le, le_rfl⟩ hlt
  · exact strictMonoOn_rateFun_right hβ hx hy ⟨le_rfl, hh.2.le⟩ ⟨hgt.le, hδ.2⟩ hgt

/-- Nonnegativity of $a_\beta(x, y; \delta)$ on $[\max(x + y - 1, 0), \min(x, y)]$. -/
theorem rateFun_nonneg {β x y δ : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hδ : δ ∈ Icc (max (x + y - 1) 0) (min x y)) :
    0 ≤ rateFun β x y δ := by
  rcases eq_or_ne δ (heightLimit β x y) with rfl | hne
  · exact (rateFun_heightLimit_eq_zero hβ hx hy).ge
  · exact (rateFun_pos_of_ne hβ hx hy hδ hne).le

/-- Unique zero characterization: on $[\max(x + y - 1, 0), \min(x, y)]$,
$a_\beta(x, y; \delta) = 0$ if and only if $\delta = h_\beta(x, y)$. -/
theorem rateFun_eq_zero_iff {β x y δ : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hδ : δ ∈ Icc (max (x + y - 1) 0) (min x y)) :
    rateFun β x y δ = 0 ↔ δ = heightLimit β x y :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (rateFun_pos_of_ne hβ hx hy hδ hne).ne' h0,
   fun h ↦ h ▸ rateFun_heightLimit_eq_zero hβ hx hy⟩

/-- Global minimum of $a_\beta(x, y; \cdot)$ on $[\max(x + y - 1, 0), \min(x, y)]$ attained at
$\delta = h_\beta(x, y)$. -/
theorem isMinOn_rateFun_heightLimit {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    IsMinOn (rateFun β x y) (Icc (max (x + y - 1) 0) (min x y)) (heightLimit β x y) := by
  intro δ hδ
  rw [rateFun_heightLimit_eq_zero hβ hx hy]
  exact rateFun_nonneg hβ hx hy hδ

/-- Unique minimizer (`∃!`) of $a_\beta(x, y; \cdot)$ on $[\max(x + y - 1, 0), \min(x, y)]$:
$\delta = h_\beta(x, y)$ is the unique point in the support interval minimizing
$a_\beta(x, y; \delta)$ (Lemma 4.6). -/
theorem existsUnique_isMinOn_rateFun {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∃! δ, δ ∈ Icc (max (x + y - 1) 0) (min x y) ∧
      IsMinOn (rateFun β x y) (Icc (max (x + y - 1) 0) (min x y)) δ := by
  have hh := heightLimit_mem_Ioo hβ hx hy
  have hh_mem : heightLimit β x y ∈ Icc (max (x + y - 1) 0) (min x y) :=
    ⟨hh.1.le, hh.2.le⟩
  refine ⟨heightLimit β x y, ⟨hh_mem, isMinOn_rateFun_heightLimit hβ hx hy⟩, ?_⟩
  rintro δ ⟨hδ_mem, hδ_min⟩
  have hle : rateFun β x y δ ≤ 0 := by
    have h1 : rateFun β x y δ ≤ rateFun β x y (heightLimit β x y) := hδ_min hh_mem
    rwa [rateFun_heightLimit_eq_zero hβ hx hy] at h1
  have hge : 0 ≤ rateFun β x y δ := rateFun_nonneg hβ hx hy hδ_mem
  exact (rateFun_eq_zero_iff hβ hx hy hδ_mem).mp (le_antisymm hle hge)

end RateFunction

/-! ### Starr's Permuton Density via Mixed Partial Differentiation -/

section StarrDensity

private lemma heightLimit_denom_eq_starr (β x y : ℝ) :
    Real.exp (-β * x) + Real.exp (-β * y) - Real.exp (-β * (x + y)) - Real.exp (-β) =
      2 * Real.exp (-β / 4 - β * (x + y) / 2) *
        (Real.exp (β / 4) * Real.cosh (β * (x - y) / 2) -
          Real.exp (-β / 4) * Real.cosh (β * (x + y - 1) / 2)) := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp (-β / 4 - β * (x + y) / 2) * Real.exp (β / 4) * Real.exp (β * (x - y) / 2) =
      Real.exp (-β * y) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-β / 4 - β * (x + y) / 2) * Real.exp (β / 4) *
      Real.exp (-(β * (x - y) / 2)) = Real.exp (-β * x) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-β / 4 - β * (x + y) / 2) * Real.exp (-β / 4) *
      Real.exp (β * (x + y - 1) / 2) = Real.exp (-β) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (-β / 4 - β * (x + y) / 2) * Real.exp (-β / 4) *
      Real.exp (-(β * (x + y - 1) / 2)) = Real.exp (-β * (x + y)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination -h1 - h2 + h3 + h4

/-- Strict positivity of the denominator in Starr's Mallows permuton density on $(0, 1)^2$. -/
theorem starr_denom_pos {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < Real.exp (β / 4) * Real.cosh (β * (x - y) / 2) -
      Real.exp (-β / 4) * Real.cosh (β * (x + y - 1) / 2) := by
  have hden := heightLimit_denom_pos hβ hx hy
  rw [heightLimit_denom_eq_starr] at hden
  have hfac : 0 < 2 * Real.exp (-β / 4 - β * (x + y) / 2) := by positivity
  exact pos_of_mul_pos_right hden hfac.le

private lemma deriv_heightLimit_right {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    deriv (fun y' ↦ heightLimit β x y') y =
      Real.exp (-β * y) * (1 - Real.exp (-β * x)) /
        (Real.exp (-β * x) + Real.exp (-β * y) - Real.exp (-β * (x + y)) - Real.exp (-β)) := by
  have hden := heightLimit_denom_pos hβ hx hy
  have hd_den : HasDerivAt
      (fun y' : ℝ ↦ Real.exp (-β * x) + Real.exp (-β * y') -
        Real.exp (-β * (x + y')) - Real.exp (-β))
      (-β * Real.exp (-β * y) + β * Real.exp (-β * (x + y))) y := by
    have h1 : HasDerivAt (fun y' : ℝ ↦ Real.exp (-β * y'))
        (Real.exp (-β * y) * (-β)) y := by
      simpa using (((hasDerivAt_id' y).const_mul (-β)).exp)
    have h2 : HasDerivAt (fun y' : ℝ ↦ Real.exp (-β * (x + y')))
        (Real.exp (-β * (x + y)) * (-β)) y := by
      have hl : HasDerivAt (fun y' : ℝ ↦ -β * (x + y')) (-β) y := by
        simpa using (((hasDerivAt_id' y).const_add x).const_mul (-β))
      exact hl.exp
    refine ((((hasDerivAt_const y _).fun_add h1).fun_sub h2).sub_const _).congr_deriv ?_
    ring
  have hd_h : HasDerivAt (fun y' : ℝ ↦ heightLimit β x y')
      (Real.exp (-β * y) * (1 - Real.exp (-β * x)) /
        (Real.exp (-β * x) + Real.exp (-β * y) - Real.exp (-β * (x + y)) - Real.exp (-β))) y := by
    have hlog := hd_den.log hden.ne'
    have hsub := (hlog.const_sub (Real.log (1 - Real.exp (-β)))).const_mul (1 / β)
    refine hsub.congr_deriv ?_
    have hxy : Real.exp (-β * (x + y)) = Real.exp (-β * x) * Real.exp (-β * y) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hxy]
    field_simp [hβ.ne', hden.ne']
    ring
  exact hd_h.deriv

/-- Starr's Mallows permuton density recovered as the mixed partial derivative
$\frac{\partial^2 h_\beta(x, y)}{\partial x \partial y}$ for $\beta > 0$ and $x, y \in (0, 1)$. -/
theorem starr_density_eq_mixed_partial {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    deriv (fun x' ↦ deriv (fun y' ↦ heightLimit β x' y') y) x =
      ((β / 2) * Real.sinh (β / 2)) /
        (Real.exp (β / 4) * Real.cosh (β * (x - y) / 2) -
          Real.exp (-β / 4) * Real.cosh (β * (x + y - 1) / 2)) ^ 2 := by
  have hden := heightLimit_denom_pos hβ hx hy
  have hstarr := starr_denom_pos hβ hx hy
  have hev : (fun x' : ℝ ↦ deriv (fun y' ↦ heightLimit β x' y') y) =ᶠ[𝓝 x]
      (fun x' : ℝ ↦ Real.exp (-β * y) * (1 - Real.exp (-β * x')) /
        (Real.exp (-β * x') + Real.exp (-β * y) -
          Real.exp (-β * (x' + y)) - Real.exp (-β))) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with x' hx'
    exact deriv_heightLimit_right hβ hx' hy
  have hd_num : HasDerivAt (fun x' : ℝ ↦ Real.exp (-β * y) * (1 - Real.exp (-β * x')))
      (β * Real.exp (-β * y) * Real.exp (-β * x)) x := by
    have h1 : HasDerivAt (fun x' : ℝ ↦ Real.exp (-β * x'))
        (Real.exp (-β * x) * (-β)) x := by
      simpa using (((hasDerivAt_id' x).const_mul (-β)).exp)
    refine ((h1.const_sub 1).const_mul (Real.exp (-β * y))).congr_deriv ?_
    ring
  have hd_den : HasDerivAt
      (fun x' : ℝ ↦ Real.exp (-β * x') + Real.exp (-β * y) -
        Real.exp (-β * (x' + y)) - Real.exp (-β))
      (-β * Real.exp (-β * x) + β * Real.exp (-β * (x + y))) x := by
    have h1 : HasDerivAt (fun x' : ℝ ↦ Real.exp (-β * x'))
        (Real.exp (-β * x) * (-β)) x := by
      simpa using (((hasDerivAt_id' x).const_mul (-β)).exp)
    have h2 : HasDerivAt (fun x' : ℝ ↦ Real.exp (-β * (x' + y)))
        (Real.exp (-β * (x + y)) * (-β)) x := by
      have hl : HasDerivAt (fun x' : ℝ ↦ -β * (x' + y)) (-β) x := by
        simpa using (((hasDerivAt_id' x).add_const y).const_mul (-β))
      exact hl.exp
    refine ((((h1.add_const _).fun_sub h2).sub_const _)).congr_deriv ?_
    ring
  have hd_quot := (hd_num.fun_div hd_den hden.ne').congr_of_eventuallyEq hev
  rw [hd_quot.deriv]
  have hxy : Real.exp (-β * (x + y)) = Real.exp (-β * x) * Real.exp (-β * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnum_simp : (β * Real.exp (-β * y) * Real.exp (-β * x)) *
      (Real.exp (-β * x) + Real.exp (-β * y) - Real.exp (-β * (x + y)) - Real.exp (-β)) -
      Real.exp (-β * y) * (1 - Real.exp (-β * x)) *
        (-β * Real.exp (-β * x) + β * Real.exp (-β * (x + y))) =
      β * Real.exp (-β * (x + y)) * (1 - Real.exp (-β)) := by
    rw [hxy]; ring
  rw [hnum_simp, heightLimit_denom_eq_starr]
  have hsinh : 1 - Real.exp (-β) = 2 * Real.exp (-β / 2) * Real.sinh (β / 2) := by
    rw [Real.sinh_eq]
    have hp : Real.exp (-β / 2) * Real.exp (β / 2) = 1 := by
      rw [← Real.exp_add, show -β / 2 + β / 2 = 0 by ring, Real.exp_zero]
    have hm : Real.exp (-β / 2) * Real.exp (-(β / 2)) = Real.exp (-β) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination -hp + hm
  have hexp_sq : (2 * Real.exp (-β / 4 - β * (x + y) / 2)) ^ 2 =
      4 * Real.exp (-β * (x + y)) * Real.exp (-β / 2) := by
    rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add,
      show (2 : ℝ) ^ 2 = 4 by norm_num]
    congr 2; push_cast; ring
  rw [hsinh, mul_pow, hexp_sq]
  have he1 : Real.exp (-β * (x + y)) ≠ 0 := (Real.exp_pos _).ne'
  have he2 : Real.exp (-β / 2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [he1, he2, hstarr.ne']
  ring

end StarrDensity

/-! ### Perturbed Local CLT and Conditional-Gaussian Shift Identities -/

section PerturbedIdentities

/-- Logarithmic shift cancellation at $\delta = h_\beta(x, y)$:
$\beta(x - \delta) + \ln(1 - e^{-(y - \delta)\beta}) - \ln(1 - e^{-\beta y}) +
\ln(1 - e^{-(1 - y)\beta}) - \ln(1 - e^{-(1 - x - y + \delta)\beta}) = 0$. -/
theorem shift_log_heightLimit_eq_zero {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    β * (x - heightLimit β x y) +
      Real.log (1 - Real.exp (-(y - heightLimit β x y) * β)) -
      Real.log (1 - Real.exp (-β * y)) + Real.log (1 - Real.exp (-(1 - y) * β)) -
      Real.log (1 - Real.exp (-(1 - x - y + heightLimit β x y) * β)) = 0 := by
  rw [log_one_sub_exp_sub_right_heightLimit hβ hx hy,
    log_one_sub_exp_complement_heightLimit hβ hx hy,
    log_heightLimit_denom_eq hβ, show -β * y = -y * β by ring]
  ring

/-- Complement logarithmic cancellation at $\delta = h_\beta(x, y)$:
$\ln(1 - e^{-\beta(1 - x)}) + \ln(1 - e^{-\beta(1 - y)}) - \ln(1 - e^{-\beta}) -
\ln(1 - e^{-\beta(1 - x - y + \delta)}) = 0$. -/
theorem complement_log_heightLimit_eq_zero {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    Real.log (1 - Real.exp (-β * (1 - x))) + Real.log (1 - Real.exp (-β * (1 - y))) -
      Real.log (1 - Real.exp (-β)) -
      Real.log (1 - Real.exp (-β * (1 - x - y + heightLimit β x y))) = 0 := by
  have h := log_one_sub_exp_complement_heightLimit hβ hx hy
  rw [show -(1 - x - y + heightLimit β x y) * β = -β * (1 - x - y + heightLimit β x y) by ring,
    show -(1 - x) * β = -β * (1 - x) by ring,
    show -(1 - y) * β = -β * (1 - y) by ring] at h
  linarith

/-- Strict positivity of `uBeta` for $\beta > 0$ and $x, y \in (0, 1)$. -/
theorem uBeta_pos {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) : 0 < uBeta β x y := by
  rw [uBeta_def]
  have hn : 0 < 1 - Real.exp (-(1 - x) * β) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.2]))
  have hd1 : 0 < 1 - Real.exp (-(y - heightLimit β x y) * β) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [heightLimit_lt_right hβ hx hy]))
  have hd2 : 0 < 1 - Real.exp (-(1 - x - y + heightLimit β x y) * β) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [add_sub_one_lt_heightLimit hβ hx hy]))
  positivity

/-- Strict positivity of `vBeta` for $\beta > 0$ and $x, y \in (0, 1)$. -/
theorem vBeta_pos {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) : 0 < vBeta β x y := by
  rw [vBeta_def]
  have h1β : 0 < 1 - Real.exp (-β) := one_sub_exp_neg_pos hβ
  have hx1 : 0 < 1 - Real.exp (-β * x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.1]))
  have hy1 : 0 < 1 - Real.exp (-β * y) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hy.1]))
  have hx2 : 0 < 1 - Real.exp (-β * (1 - x)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.2]))
  have hy2 : 0 < 1 - Real.exp (-β * (1 - y)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hy.2]))
  positivity

/-- Partial-fraction expansion equal to `uBeta`. -/
theorem uBeta_eq {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    1 + Real.exp (-(y - heightLimit β x y) * β) /
        (1 - Real.exp (-(y - heightLimit β x y) * β)) +
      Real.exp (-(1 - x - y + heightLimit β x y) * β) /
        (1 - Real.exp (-(1 - x - y + heightLimit β x y) * β)) =
      uBeta β x y := by
  have hprod : Real.exp (-(y - heightLimit β x y) * β) *
      Real.exp (-(1 - x - y + heightLimit β x y) * β) = Real.exp (-(1 - x) * β) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [uBeta_def, ← hprod]
  have hd1 : 0 < 1 - Real.exp (-(y - heightLimit β x y) * β) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [heightLimit_lt_right hβ hx hy]))
  have hd2 : 0 < 1 - Real.exp (-(1 - x - y + heightLimit β x y) * β) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [add_sub_one_lt_heightLimit hβ hx hy]))
  set A := Real.exp (-(y - heightLimit β x y) * β)
  set B := Real.exp (-(1 - x - y + heightLimit β x y) * β)
  field_simp [hd1.ne', hd2.ne']
  ring

private lemma one_sub_exp_neg_mul_ne {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    1 - Real.exp (-β * t) ≠ 0 :=
  (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne'

private lemma exp_sub_exp_pos {β t : ℝ} (hβ : 0 < β) (ht : t < 1) :
    0 < Real.exp (-β * t) - Real.exp (-β) :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))

private lemma uBeta_rational_eq {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    uBeta β x y =
      (Real.exp (-β * x) + Real.exp (-β * y) - Real.exp (-β * (x + y)) - Real.exp (-β)) *
        (1 - Real.exp (-β)) /
        (Real.exp (-β * x) * (1 - Real.exp (-β * y)) *
          (1 - Real.exp (-β * (1 - x))) * (1 - Real.exp (-β * (1 - y)))) := by
  rw [uBeta_def,
    show -(1 - x) * β = -β * (1 - x) by ring,
    show -(y - heightLimit β x y) * β = -β * (y - heightLimit β x y) by ring,
    show -(1 - x - y + heightLimit β x y) * β = -β * (1 - x - y + heightLimit β x y) by ring,
    one_sub_exp_neg_mul_sub_right hβ hx hy,
    one_sub_exp_neg_mul_complement hβ hx hy]
  have hden := heightLimit_denom_pos hβ hx hy
  have h1β := one_sub_exp_neg_pos hβ
  have h1y := one_sub_exp_neg_mul_ne hβ hy.1
  have h1x' := one_sub_exp_neg_mul_ne hβ (sub_pos.mpr hx.2)
  have h1y' := one_sub_exp_neg_mul_ne hβ (sub_pos.mpr hy.2)
  set X := Real.exp (-β * x)
  set Y := Real.exp (-β * y)
  set XY := Real.exp (-β * (x + y))
  set Z := Real.exp (-β)
  set X' := Real.exp (-β * (1 - x))
  set Y' := Real.exp (-β * (1 - y))
  have hx0 : X ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hden.ne', h1β.ne', hx0, h1y, h1x', h1y']

/-- Partial-fraction expansion equal to `vBeta`. -/
theorem vBeta_eq {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    Real.exp (-(y - heightLimit β x y) * β) /
        (1 - Real.exp (-(y - heightLimit β x y) * β)) +
      Real.exp (-(1 - x - y + heightLimit β x y) * β) /
        (1 - Real.exp (-(1 - x - y + heightLimit β x y) * β)) -
      Real.exp (-β * y) / (1 - Real.exp (-β * y)) -
      Real.exp (-(1 - y) * β) / (1 - Real.exp (-(1 - y) * β)) =
      vBeta β x y := by
  have hu := uBeta_eq hβ hx hy
  have hrewrite : Real.exp (-(y - heightLimit β x y) * β) /
      (1 - Real.exp (-(y - heightLimit β x y) * β)) +
      Real.exp (-(1 - x - y + heightLimit β x y) * β) /
        (1 - Real.exp (-(1 - x - y + heightLimit β x y) * β)) = uBeta β x y - 1 := by linarith
  rw [hrewrite, uBeta_rational_eq hβ hx hy, vBeta_def,
    show -(1 - y) * β = -β * (1 - y) by ring]
  have hxy : Real.exp (-β * (x + y)) = Real.exp (-β * x) * Real.exp (-β * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1x : Real.exp (-β * (1 - x)) = Real.exp (-β) / Real.exp (-β * x) := by
    rw [← Real.exp_sub]; congr 1; ring
  have h1y : Real.exp (-β * (1 - y)) = Real.exp (-β) / Real.exp (-β * y) := by
    rw [← Real.exp_sub]; congr 1; ring
  have h1y_ne : 1 - Real.exp (-β) / Real.exp (-β * y) ≠ 0 := by
    rw [← h1y]; exact one_sub_exp_neg_mul_ne hβ (sub_pos.mpr hy.2)
  have h1x_ne : 1 - Real.exp (-β) / Real.exp (-β * x) ≠ 0 := by
    rw [← h1x]; exact one_sub_exp_neg_mul_ne hβ (sub_pos.mpr hx.2)
  have h1Y := one_sub_exp_neg_mul_ne hβ hy.1
  have hXZ := (exp_sub_exp_pos hβ hx.2).ne'
  have hYZ := (exp_sub_exp_pos hβ hy.2).ne'
  rw [hxy, h1x, h1y]
  set X := Real.exp (-β * x)
  set Y := Real.exp (-β * y)
  set Z := Real.exp (-β)
  have hX0 : X ≠ 0 := (Real.exp_pos _).ne'
  have hY0 : Y ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hX0, hY0, h1Y, h1x_ne, h1y_ne, hXZ, hYZ]
  ring

/-- Key product relation $\beta u_\beta(x, y) = \sigma_\beta(x, y) \sqrt{\beta v_\beta(x, y)}$. -/
theorem beta_mul_uBeta_eq_sigmaBeta_mul_sqrt {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    β * uBeta β x y = sigmaBeta β x y * Real.sqrt (β * vBeta β x y) := by
  have hu := uBeta_pos hβ hx hy
  have hv := vBeta_pos hβ hx hy
  have hσ := sigmaBeta_pos hβ hx hy
  have hlhs_pos : 0 < β * uBeta β x y := mul_pos hβ hu
  have hrhs_pos : 0 < sigmaBeta β x y * Real.sqrt (β * vBeta β x y) := by positivity
  suffices hsq : (β * uBeta β x y) ^ 2 = (sigmaBeta β x y * Real.sqrt (β * vBeta β x y)) ^ 2 by
    nlinarith
  have h1β := one_sub_exp_neg_pos hβ
  have hxh : 0 < 1 - Real.exp (-β * (x - heightLimit β x y)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [heightLimit_lt_left hβ hx hy]))
  have hyh : 0 < 1 - Real.exp (-β * (y - heightLimit β x y)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [heightLimit_lt_right hβ hx hy]))
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hβ hv).le, sigmaBeta_def,
    Real.sq_sqrt (by positivity), one_sub_exp_neg_mul_sub_left hβ hx hy,
    one_sub_exp_neg_mul_sub_right hβ hx hy, uBeta_rational_eq hβ hx hy, vBeta_def]
  have hden := heightLimit_denom_pos hβ hx hy
  have h1X := one_sub_exp_neg_mul_ne hβ hx.1
  have h1Y := one_sub_exp_neg_mul_ne hβ hy.1
  have h1X' := one_sub_exp_neg_mul_ne hβ (sub_pos.mpr hx.2)
  have h1Y' := one_sub_exp_neg_mul_ne hβ (sub_pos.mpr hy.2)
  set X := Real.exp (-β * x)
  set Y := Real.exp (-β * y)
  set XY := Real.exp (-β * (x + y))
  set Z := Real.exp (-β)
  set X' := Real.exp (-β * (1 - x))
  set Y' := Real.exp (-β * (1 - y))
  have hx0 : X ≠ 0 := (Real.exp_pos _).ne'
  have hy0 : Y ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hden.ne', hx0, hy0, h1X, h1Y, h1X', h1Y']

/-- Completing-the-square identity for the Gaussian exponent in the perturbed local central
limit theorem. -/
theorem perturbed_exponent_complete_square {β x y : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (α γ : ℝ) :
    β * γ * α * uBeta β x y - (γ ^ 2 * β / 2) * vBeta β x y -
      (sigmaBeta β x y ^ 2 / 2) * α ^ 2 =
      -(sigmaBeta β x y ^ 2 / 2) * (α - muBeta β x y γ) ^ 2 := by
  have hσ : sigmaBeta β x y ≠ 0 := (sigmaBeta_pos hβ hx hy).ne'
  have hv := vBeta_pos hβ hx hy
  have hβu : β * γ * α * uBeta β x y = γ * α * (β * uBeta β x y) := by ring
  have hβv : (γ ^ 2 * β / 2) * vBeta β x y =
      γ ^ 2 * Real.sqrt (β * vBeta β x y) ^ 2 / 2 := by
    rw [Real.sq_sqrt (mul_pos hβ hv).le]; ring
  rw [hβu, beta_mul_uBeta_eq_sigmaBeta_mul_sqrt hβ hx hy, hβv, muBeta_def]
  field_simp [hσ]
  ring

/-- Membership of the rescaled horizontal coordinate $(x - h_\beta(x, y_1)) / (1 - y_1)$ in
$(0, 1)$. -/
theorem shift_left_mem_Ioo {β x y₁ : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Ioo (0 : ℝ) 1) :
    (x - heightLimit β x y₁) / (1 - y₁) ∈ Ioo (0 : ℝ) 1 := by
  have h1y : 0 < 1 - y₁ := sub_pos.mpr hy₁.2
  refine ⟨div_pos (sub_pos.mpr (heightLimit_lt_left hβ hx hy₁)) h1y, (div_lt_one h1y).mpr ?_⟩
  linarith [add_sub_one_lt_heightLimit hβ hx hy₁]

/-- Membership of the rescaled vertical increment $(y_2 - y_1) / (1 - y_1)$ in $(0, 1)$ for
$0 < y_1 < y_2 < 1$. -/
theorem shift_right_mem_Ioo {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Ioo (0 : ℝ) 1)
    (hy₂ : y₂ ∈ Ioo (0 : ℝ) 1) (hy12 : y₁ < y₂) :
    (y₂ - y₁) / (1 - y₁) ∈ Ioo (0 : ℝ) 1 := by
  have h1y : 0 < 1 - y₁ := sub_pos.mpr hy₁.2
  exact ⟨div_pos (sub_pos.mpr hy12) h1y, (div_lt_one h1y).mpr (by linarith [hy₂.2])⟩

private lemma exp_neg_mul_heightLimit_rational {β x y : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    Real.exp (-β * heightLimit β x y) =
      (Real.exp (-β * x) + Real.exp (-β * y) -
        Real.exp (-β * x) * Real.exp (-β * y) - Real.exp (-β)) /
        (1 - Real.exp (-β)) := by
  rw [exp_neg_mul_heightLimit hβ hx hy]
  have hxy : Real.exp (-β * (x + y)) = Real.exp (-β * x) * Real.exp (-β * y) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hxy]

private lemma wParam_rational_eq {β y : ℝ} (hβ : 0 < β) (hy : y ∈ Ioo (0 : ℝ) 1) :
    wParam β y =
      Real.exp (-β) * (1 - Real.exp (-β * y)) / (Real.exp (-β * y) - Real.exp (-β)) := by
  rw [wParam_def]
  have hd1 : 1 - Real.exp (-β * (1 - y)) ≠ 0 := one_sub_exp_neg_mul_ne hβ (sub_pos.mpr hy.2)
  have hd2 : Real.exp (-β * y) - Real.exp (-β) ≠ 0 := (exp_sub_exp_pos hβ hy.2).ne'
  have h1y : Real.exp (-β * (1 - y)) = Real.exp (-β) / Real.exp (-β * y) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [h1y] at hd1 ⊢
  set Y := Real.exp (-β * y)
  set Z := Real.exp (-β)
  have hy0 : Y ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hy0, hd1, hd2]

private lemma sigmaBeta_sq_rational_eq {β x y : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    sigmaBeta β x y ^ 2 =
      β * (1 - Real.exp (-β)) ^ 3 * Real.exp (-β * heightLimit β x y) ^ 2 /
        ((1 - Real.exp (-β * x)) * (Real.exp (-β * x) - Real.exp (-β)) *
          (1 - Real.exp (-β * y)) * (Real.exp (-β * y) - Real.exp (-β))) := by
  have h1β := one_sub_exp_neg_pos hβ
  have hxh : 0 < 1 - Real.exp (-β * (x - heightLimit β x y)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [heightLimit_lt_left hβ hx hy]))
  have hyh : 0 < 1 - Real.exp (-β * (y - heightLimit β x y)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [heightLimit_lt_right hβ hx hy]))
  rw [sigmaBeta_def, Real.sq_sqrt (by positivity),
    one_sub_exp_neg_mul_sub_left hβ hx hy, one_sub_exp_neg_mul_sub_right hβ hx hy,
    exp_neg_mul_heightLimit hβ hx hy]
  have hden := heightLimit_denom_pos hβ hx hy
  have h1x : Real.exp (-β * (1 - x)) = Real.exp (-β) / Real.exp (-β * x) := by
    rw [← Real.exp_sub]; congr 1; ring
  have h1y : Real.exp (-β * (1 - y)) = Real.exp (-β) / Real.exp (-β * y) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hd_x := (exp_sub_exp_pos hβ hx.2).ne'
  have hd_y := (exp_sub_exp_pos hβ hy.2).ne'
  have h1X := one_sub_exp_neg_mul_ne hβ hx.1
  have h1Y := one_sub_exp_neg_mul_ne hβ hy.1
  have h1x_ne : 1 - Real.exp (-β) / Real.exp (-β * x) ≠ 0 := by
    rw [← h1x]; exact one_sub_exp_neg_mul_ne hβ (sub_pos.mpr hx.2)
  have h1y_ne : 1 - Real.exp (-β) / Real.exp (-β * y) ≠ 0 := by
    rw [← h1y]; exact one_sub_exp_neg_mul_ne hβ (sub_pos.mpr hy.2)
  rw [h1x, h1y]
  set X := Real.exp (-β * x)
  set Y := Real.exp (-β * y)
  set XY := Real.exp (-β * (x + y))
  set Z := Real.exp (-β)
  have hx0 : X ≠ 0 := (Real.exp_pos _).ne'
  have hy0 : Y ≠ 0 := (Real.exp_pos _).ne'
  field_simp [h1β.ne', hden.ne', hx0, hy0, h1X, h1Y, hd_x, hd_y, h1x_ne, h1y_ne]

private lemma sqrt_vBeta_div_sigmaBeta {β u v : ℝ} (hβ : 0 < β)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    Real.sqrt (β * vBeta β u v) / sigmaBeta β u v =
      Real.exp (-β * v) * (1 - Real.exp (-β * u)) /
        ((1 - Real.exp (-β)) * Real.exp (-β * heightLimit β u v)) := by
  have hu_pos := uBeta_pos hβ hu hv
  have hv_pos := vBeta_pos hβ hu hv
  have hσ_pos := sigmaBeta_pos hβ hu hv
  have hrel := beta_mul_uBeta_eq_sigmaBeta_mul_sqrt hβ hu hv
  have hsq := Real.sq_sqrt (mul_pos hβ hv_pos).le
  have hrat : Real.sqrt (β * vBeta β u v) / sigmaBeta β u v = vBeta β u v / uBeta β u v := by
    rw [div_eq_div_iff hσ_pos.ne' hu_pos.ne']
    have hmul : β * (Real.sqrt (β * vBeta β u v) * uBeta β u v -
        vBeta β u v * sigmaBeta β u v) = 0 := by
      linear_combination Real.sqrt (β * vBeta β u v) * hrel + sigmaBeta β u v * hsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hβ.ne')
  rw [hrat, vBeta_def, uBeta_rational_eq hβ hu hv, exp_neg_mul_heightLimit hβ hu hv]
  have hden := heightLimit_denom_pos hβ hu hv
  have h1β := one_sub_exp_neg_pos hβ
  have h1V := one_sub_exp_neg_mul_ne hβ hv.1
  have h1U' := one_sub_exp_neg_mul_ne hβ (sub_pos.mpr hu.2)
  have h1V' := one_sub_exp_neg_mul_ne hβ (sub_pos.mpr hv.2)
  set U := Real.exp (-β * u)
  set V := Real.exp (-β * v)
  set UV := Real.exp (-β * (u + v))
  set W := Real.exp (-β)
  set U' := Real.exp (-β * (1 - u))
  set V' := Real.exp (-β * (1 - v))
  have hU0 : U ≠ 0 := (Real.exp_pos _).ne'
  field_simp [h1β.ne', hden.ne', hU0, h1V, h1U', h1V']

/-- Conditional shift identity for the limiting height function:
$$h_{\beta(1 - y_1)}\!\left(\frac{x - h_\beta(x, y_1)}{1 - y_1}, \frac{y_2 - y_1}{1 - y_1}\right)
= \frac{h_\beta(x, y_2) - h_\beta(x, y_1)}{1 - y_1}.$$ -/
theorem heightLimit_shift {β x y₁ y₂ : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Ioo (0 : ℝ) 1) (hy₂ : y₂ ∈ Ioo (0 : ℝ) 1) (hy12 : y₁ < y₂) :
    heightLimit (β * (1 - y₁)) ((x - heightLimit β x y₁) / (1 - y₁))
        ((y₂ - y₁) / (1 - y₁)) =
      (heightLimit β x y₂ - heightLimit β x y₁) / (1 - y₁) := by
  have h1y₁ : 0 < 1 - y₁ := sub_pos.mpr hy₁.2
  have hβ' : 0 < β * (1 - y₁) := mul_pos hβ h1y₁
  have hx' := shift_left_mem_Ioo hβ hx hy₁
  have hy' := shift_right_mem_Ioo hy₁ hy₂ hy12
  suffices hexp :
      Real.exp (-(β * (1 - y₁)) *
        heightLimit (β * (1 - y₁)) ((x - heightLimit β x y₁) / (1 - y₁))
          ((y₂ - y₁) / (1 - y₁))) =
      Real.exp (-(β * (1 - y₁)) * ((heightLimit β x y₂ - heightLimit β x y₁) / (1 - y₁))) by
    exact mul_left_cancel₀ (neg_ne_zero.mpr hβ'.ne') (Real.exp_injective hexp)
  rw [exp_neg_mul_heightLimit_rational hβ' hx' hy']
  have he_x : Real.exp (-(β * (1 - y₁)) * ((x - heightLimit β x y₁) / (1 - y₁))) =
      Real.exp (-β * x) / Real.exp (-β * heightLimit β x y₁) := by
    rw [← Real.exp_sub]; congr 1; field_simp [h1y₁.ne']; ring
  have he_y : Real.exp (-(β * (1 - y₁)) * ((y₂ - y₁) / (1 - y₁))) =
      Real.exp (-β * y₂) / Real.exp (-β * y₁) := by
    rw [← Real.exp_sub]; congr 1; field_simp [h1y₁.ne']; ring
  have he_z : Real.exp (-(β * (1 - y₁))) = Real.exp (-β) / Real.exp (-β * y₁) := by
    rw [← Real.exp_sub]; congr 1; ring
  have he_rhs : Real.exp (-(β * (1 - y₁)) *
      ((heightLimit β x y₂ - heightLimit β x y₁) / (1 - y₁))) =
      Real.exp (-β * heightLimit β x y₂) / Real.exp (-β * heightLimit β x y₁) := by
    rw [← Real.exp_sub]; congr 1; field_simp [h1y₁.ne']; ring
  have h1z' : 1 - Real.exp (-β) / Real.exp (-β * y₁) ≠ 0 := by
    rw [← he_z, show -(β * (1 - y₁)) = -β * (1 - y₁) by ring]
    exact one_sub_exp_neg_mul_ne hβ h1y₁
  have hY₁Z := (exp_sub_exp_pos hβ hy₁.2).ne'
  have hB₁_eq := exp_neg_mul_heightLimit_rational hβ hx hy₁
  have hB₂_eq := exp_neg_mul_heightLimit_rational hβ hx hy₂
  rw [he_x, he_y, he_z, he_rhs]
  simp only [neg_mul] at h1z' hY₁Z hB₁_eq hB₂_eq ⊢
  field_simp [(Real.exp_pos (-(β * y₁))).ne',
    (Real.exp_pos (-(β * heightLimit β x y₁))).ne', h1z']
  rw [hB₁_eq, hB₂_eq]
  field_simp [(one_sub_exp_neg_pos hβ).ne', hY₁Z]
  ring

/-- Swapped-argument conditional shift identity for `heightLimit`. -/
theorem heightLimit_shift_symm {β x y₁ y₂ : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Ioo (0 : ℝ) 1) (hy₂ : y₂ ∈ Ioo (0 : ℝ) 1) (hy12 : y₁ < y₂) :
    heightLimit (β * (1 - y₁)) ((y₂ - y₁) / (1 - y₁))
        ((x - heightLimit β x y₁) / (1 - y₁)) =
      (heightLimit β x y₂ - heightLimit β x y₁) / (1 - y₁) := by
  rw [heightLimit_symm, heightLimit_shift hβ hx hy₁ hy₂ hy12]

private lemma shift_exp_identities {β x y₁ y₂ : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Ioo (0 : ℝ) 1) (hy₂ : y₂ ∈ Ioo (0 : ℝ) 1) (hy12 : y₁ < y₂) :
    let β' := β * (1 - y₁)
    let u' := (y₂ - y₁) / (1 - y₁)
    let v' := (x - heightLimit β x y₁) / (1 - y₁)
    Real.exp (-β') = Real.exp (-β) / Real.exp (-β * y₁) ∧
      Real.exp (-β' * u') = Real.exp (-β * y₂) / Real.exp (-β * y₁) ∧
      Real.exp (-β' * v') = Real.exp (-β * x) / Real.exp (-β * heightLimit β x y₁) ∧
      Real.exp (-β' * heightLimit β' u' v') =
        Real.exp (-β * heightLimit β x y₂) / Real.exp (-β * heightLimit β x y₁) := by
  dsimp only
  have h1y₁ : (1 - y₁) ≠ 0 := (sub_pos.mpr hy₁.2).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Real.exp_sub]; congr 1; ring
  · rw [← Real.exp_sub]; congr 1; field_simp [h1y₁]; ring
  · rw [← Real.exp_sub]; congr 1; field_simp [h1y₁]; ring
  · rw [heightLimit_shift_symm hβ hx hy₁ hy₂ hy12, ← Real.exp_sub]
    congr 1; field_simp [h1y₁]; ring

/-- Conditional variance identity relating the shifted precision $\sigma_{\beta(1 - y_1)}$ to
$\sigma_\beta(x, y_2)$ and $w_\beta(y_1) / w_\beta(y_2)$. -/
theorem sigmaBeta_sq_shift {β x y₁ y₂ : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Ioo (0 : ℝ) 1) (hy₂ : y₂ ∈ Ioo (0 : ℝ) 1) (hy12 : y₁ < y₂) :
    sigmaBeta (β * (1 - y₁)) ((y₂ - y₁) / (1 - y₁))
        ((x - heightLimit β x y₁) / (1 - y₁)) ^ 2 / (1 - y₁) =
      sigmaBeta β x y₂ ^ 2 / (1 - wParam β y₁ / wParam β y₂) := by
  have h1y₁ : 0 < 1 - y₁ := sub_pos.mpr hy₁.2
  have hβ' : 0 < β * (1 - y₁) := mul_pos hβ h1y₁
  have hu' := shift_right_mem_Ioo hy₁ hy₂ hy12
  have hv' := shift_left_mem_Ioo hβ hx hy₁
  rcases shift_exp_identities hβ hx hy₁ hy₂ hy12 with ⟨hez, heu, hev, heh⟩
  have h1Z := (one_sub_exp_neg_pos hβ).ne'
  have h1X := one_sub_exp_neg_mul_ne hβ hx.1
  have h1Y₂ := one_sub_exp_neg_mul_ne hβ hy₂.1
  have hXZ := (exp_sub_exp_pos hβ hx.2).ne'
  have hY₁Z := (exp_sub_exp_pos hβ hy₁.2).ne'
  have hY₂Z := (exp_sub_exp_pos hβ hy₂.2).ne'
  have hY₁₂ : Real.exp (-β * y₁) - Real.exp (-β * y₂) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))).ne'
  have hw_sub : 1 - wParam β y₁ / wParam β y₂ =
      (1 - Real.exp (-β)) * (Real.exp (-β * y₁) - Real.exp (-β * y₂)) /
        ((Real.exp (-β * y₁) - Real.exp (-β)) * (1 - Real.exp (-β * y₂))) := by
    rw [wParam_rational_eq hβ hy₁, wParam_rational_eq hβ hy₂]
    have hY₁Z' := hY₁Z; have hY₂Z' := hY₂Z; have h1Y₂' := h1Y₂
    simp only [neg_mul] at hY₁Z' hY₂Z' h1Y₂' ⊢
    field_simp [(Real.exp_pos (-β)).ne', hY₁Z', hY₂Z', h1Y₂']
    ring
  have hB₁_eq := exp_neg_mul_heightLimit_rational hβ hx hy₁
  have hv1_eq : 1 - Real.exp (-β * x) / Real.exp (-β * heightLimit β x y₁) =
      (1 - Real.exp (-β * x)) * (Real.exp (-β * y₁) - Real.exp (-β)) /
        ((1 - Real.exp (-β)) * Real.exp (-β * heightLimit β x y₁)) := by
    have hB₁' := hB₁_eq
    simp only [neg_mul] at hB₁' ⊢
    field_simp [(Real.exp_pos (-(β * heightLimit β x y₁))).ne', h1Z]
    rw [hB₁']; field_simp [h1Z]; ring
  have hv2_eq : Real.exp (-β * x) / Real.exp (-β * heightLimit β x y₁) -
      Real.exp (-β) / Real.exp (-β * y₁) =
      (Real.exp (-β * x) - Real.exp (-β)) * (Real.exp (-β * y₁) - Real.exp (-β)) /
        (Real.exp (-β * y₁) * (1 - Real.exp (-β)) *
          Real.exp (-β * heightLimit β x y₁)) := by
    have hB₁' := hB₁_eq
    simp only [neg_mul] at hB₁' ⊢
    field_simp [(Real.exp_pos (-(β * y₁))).ne',
      (Real.exp_pos (-(β * heightLimit β x y₁))).ne', h1Z]
    rw [hB₁']; field_simp [h1Z]; ring
  have hu1_eq : 1 - Real.exp (-β * y₂) / Real.exp (-β * y₁) =
      (Real.exp (-β * y₁) - Real.exp (-β * y₂)) / Real.exp (-β * y₁) := by
    simp only [neg_mul]; field_simp [(Real.exp_pos (-(β * y₁))).ne']
  have hu2_eq : Real.exp (-β * y₂) / Real.exp (-β * y₁) -
      Real.exp (-β) / Real.exp (-β * y₁) =
      (Real.exp (-β * y₂) - Real.exp (-β)) / Real.exp (-β * y₁) := by
    simp only [neg_mul]; field_simp [(Real.exp_pos (-(β * y₁))).ne']
  have hz_eq : 1 - Real.exp (-β) / Real.exp (-β * y₁) =
      (Real.exp (-β * y₁) - Real.exp (-β)) / Real.exp (-β * y₁) := by
    simp only [neg_mul]; field_simp [(Real.exp_pos (-(β * y₁))).ne']
  rw [hw_sub, sigmaBeta_sq_rational_eq hβ' hu' hv', sigmaBeta_sq_rational_eq hβ hx hy₂,
    hez, heu, hev, heh, hz_eq, hu1_eq, hu2_eq, hv1_eq, hv2_eq]
  simp only [neg_mul] at h1X h1Y₂ hXZ hY₁Z hY₂Z hY₁₂ ⊢
  field_simp [h1y₁.ne', (Real.exp_pos (-(β * y₁))).ne',
    (Real.exp_pos (-(β * heightLimit β x y₁))).ne',
    h1X, h1Y₂, hXZ, hY₁Z, hY₂Z, hY₁₂, h1Z]

/-- Conditional mean coefficient identity relating the shifted perturbation ratio
$1 - \sqrt{\beta(1 - y_1) v_{\beta(1 - y_1)}} / \sigma_{\beta(1 - y_1)}$ to
$(\sigma_\beta(x, y_1) / \sigma_\beta(x, y_2)) \sqrt{w_\beta(y_1) / w_\beta(y_2)}$. -/
theorem muBeta_coeff_shift {β x y₁ y₂ : ℝ} (hβ : 0 < β) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Ioo (0 : ℝ) 1) (hy₂ : y₂ ∈ Ioo (0 : ℝ) 1) (hy12 : y₁ < y₂) :
    1 - Real.sqrt ((β * (1 - y₁)) *
        vBeta (β * (1 - y₁)) ((y₂ - y₁) / (1 - y₁))
          ((x - heightLimit β x y₁) / (1 - y₁))) /
        sigmaBeta (β * (1 - y₁)) ((y₂ - y₁) / (1 - y₁))
          ((x - heightLimit β x y₁) / (1 - y₁)) =
      (sigmaBeta β x y₁ / sigmaBeta β x y₂) * Real.sqrt (wParam β y₁ / wParam β y₂) := by
  have h1y₁ : 0 < 1 - y₁ := sub_pos.mpr hy₁.2
  have hβ' : 0 < β * (1 - y₁) := mul_pos hβ h1y₁
  have hu' := shift_right_mem_Ioo hy₁ hy₂ hy12
  have hv' := shift_left_mem_Ioo hβ hx hy₁
  rcases shift_exp_identities hβ hx hy₁ hy₂ hy12 with ⟨hez, heu, hev, heh⟩
  have h1Z := one_sub_exp_neg_pos hβ
  have hXZ := exp_sub_exp_pos hβ hx.2
  have hY₁Z := exp_sub_exp_pos hβ hy₁.2
  have hY₂Z := exp_sub_exp_pos hβ hy₂.2
  -- Step 1: evaluate the shifted perturbation ratio via `sqrt_vBeta_div_sigmaBeta`
  have hterm1 : Real.sqrt ((β * (1 - y₁)) *
      vBeta (β * (1 - y₁)) ((y₂ - y₁) / (1 - y₁)) ((x - heightLimit β x y₁) / (1 - y₁))) /
      sigmaBeta (β * (1 - y₁)) ((y₂ - y₁) / (1 - y₁))
        ((x - heightLimit β x y₁) / (1 - y₁)) =
      Real.exp (-β * x) * (Real.exp (-β * y₁) - Real.exp (-β * y₂)) /
        (Real.exp (-β * heightLimit β x y₂) * (Real.exp (-β * y₁) - Real.exp (-β))) := by
    rw [sqrt_vBeta_div_sigmaBeta hβ' hu' hv', hez, heu, hev, heh]
    have hd_z' : 1 - Real.exp (-β) / Real.exp (-β * y₁) ≠ 0 := by
      rw [← hez]; exact (one_sub_exp_neg_pos hβ').ne'
    have hY₁Z' := hY₁Z.ne'
    simp only [neg_mul] at hd_z' hY₁Z' ⊢
    field_simp [(Real.exp_pos (-(β * y₁))).ne',
      (Real.exp_pos (-(β * heightLimit β x y₁))).ne',
      (Real.exp_pos (-(β * heightLimit β x y₂))).ne', hd_z', hY₁Z']
  -- Step 2: evaluate the right-hand side covariance ratio
  have hterm2 : (sigmaBeta β x y₁ / sigmaBeta β x y₂) * Real.sqrt (wParam β y₁ / wParam β y₂) =
      (Real.exp (-β * y₂) - Real.exp (-β)) * Real.exp (-β * heightLimit β x y₁) /
        (Real.exp (-β * heightLimit β x y₂) * (Real.exp (-β * y₁) - Real.exp (-β))) := by
    have hσ₁ := sigmaBeta_pos hβ hx hy₁
    have hσ₂ := sigmaBeta_pos hβ hx hy₂
    have hw₁ := wParam_pos hβ hy₁
    have hw₂ := wParam_pos hβ hy₂
    have hlhs_pos : 0 < (sigmaBeta β x y₁ / sigmaBeta β x y₂) *
        Real.sqrt (wParam β y₁ / wParam β y₂) := by positivity
    have hB₁p : 0 < Real.exp (-β * heightLimit β x y₁) := Real.exp_pos _
    have hB₂p : 0 < Real.exp (-β * heightLimit β x y₂) := Real.exp_pos _
    have hrhs_pos : 0 < (Real.exp (-β * y₂) - Real.exp (-β)) *
        Real.exp (-β * heightLimit β x y₁) /
          (Real.exp (-β * heightLimit β x y₂) *
            (Real.exp (-β * y₁) - Real.exp (-β))) := by positivity
    suffices hsq :
        ((sigmaBeta β x y₁ / sigmaBeta β x y₂) * Real.sqrt (wParam β y₁ / wParam β y₂)) ^ 2 =
        ((Real.exp (-β * y₂) - Real.exp (-β)) * Real.exp (-β * heightLimit β x y₁) /
          (Real.exp (-β * heightLimit β x y₂) * (Real.exp (-β * y₁) - Real.exp (-β)))) ^ 2 by
      nlinarith
    rw [mul_pow, div_pow, Real.sq_sqrt (div_pos hw₁ hw₂).le,
      sigmaBeta_sq_rational_eq hβ hx hy₁, sigmaBeta_sq_rational_eq hβ hx hy₂,
      wParam_rational_eq hβ hy₁, wParam_rational_eq hβ hy₂]
    have h1X := one_sub_exp_neg_mul_ne hβ hx.1
    have h1Y₁ := one_sub_exp_neg_mul_ne hβ hy₁.1
    have h1Y₂ := one_sub_exp_neg_mul_ne hβ hy₂.1
    have hXZ' := hXZ.ne'
    have hY₁Z' := hY₁Z.ne'
    have hY₂Z' := hY₂Z.ne'
    have hB₂0 := hB₂p.ne'
    simp only [neg_mul] at h1X h1Y₁ h1Y₂ hXZ' hY₁Z' hY₂Z' hB₂0 ⊢
    field_simp [hβ.ne', h1Z.ne', (Real.exp_pos (-β)).ne', hB₂0, h1X, h1Y₁, h1Y₂,
      hXZ', hY₁Z', hY₂Z']
  -- Step 3: combine the two rational evaluations
  rw [hterm1, hterm2]
  have hB₁_eq := exp_neg_mul_heightLimit_rational hβ hx hy₁
  have hB₂_eq := exp_neg_mul_heightLimit_rational hβ hx hy₂
  have hY₁Z' := hY₁Z.ne'
  simp only [neg_mul] at hB₁_eq hB₂_eq hY₁Z' ⊢
  field_simp [(Real.exp_pos (-(β * heightLimit β x y₂))).ne', hY₁Z']
  rw [hB₁_eq, hB₂_eq]
  field_simp [h1Z.ne']
  ring

end PerturbedIdentities

end Papers.arxiv_2409_10415
