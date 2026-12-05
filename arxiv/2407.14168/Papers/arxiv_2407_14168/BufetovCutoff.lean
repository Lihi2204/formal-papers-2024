module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaofeng Lin, Yanqi Qiu, Kai Wang, "Number
   rigid determinantal point processes induced by generalized Cantor sets", arXiv:2407.14168,
   https://arxiv.org/abs/2407.14168. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Bufetov Logarithmic Cutoff and One-Dimensional Kernel Estimates

This module formalizes Bufetov's logarithmic radial cutoff functions $\phi^{(r,R)}$ and the
one-dimensional calculus, improper integrability, and radial product-domain invariance lemmas
used in Section 3 of Zhaofeng Lin, Yanqi Qiu, and Kai Wang, *Number rigid determinantal point
processes induced by generalized Cantor sets* (`arXiv:2407.14168`).

## Main declarations

- `Papers.«arxiv-2407.14168».bufetovCutoff`: Bufetov's logarithmic cutoff $\phi^{(r,R)}$ on
  $\mathbb{R}$.
- `Papers.«arxiv-2407.14168».bufetovCutoff_def`,
  `Papers.«arxiv-2407.14168».bufetovCutoff_eq_one_of_abs_le`,
  `Papers.«arxiv-2407.14168».bufetovCutoff_eq_zero_of_abs_ge`,
  `Papers.«arxiv-2407.14168».bufetovCutoff_eq_sub_of_lt`: unfolding and piecewise evaluation
  identities for `bufetovCutoff`.
- `Papers.«arxiv-2407.14168».continuous_bufetovCutoff`,
  `Papers.«arxiv-2407.14168».measurable_bufetovCutoff`,
  `Papers.«arxiv-2407.14168».hasCompactSupport_bufetovCutoff`: regularity and compact support of
  $\phi^{(r,R)}$.
- `Papers.«arxiv-2407.14168».abs_log_one_add_sub_le`: Lipschitz comparison between
  $\log(1 + u - r)$ and $\log u$ for $u > r > 0$.
- `Papers.«arxiv-2407.14168».integrableOn_log_div_sub_one_sq`,
  `Papers.«arxiv-2407.14168».integrableOn_log_one_add_div_sq`,
  `Papers.«arxiv-2407.14168».integrableOn_log_div_sub_one_sq_mul_log_one_add`:
  one-dimensional improper integrability estimates for logarithmic kernels.
- `Papers.«arxiv-2407.14168».rpow_log_one_add_mul_le`: fractional power subadditivity bound for
  $\log^\delta(1 + R(1 + t))$.
- `Papers.«arxiv-2407.14168».integrableOn_abs_prod_Ioo`,
  `Papers.«arxiv-2407.14168».setIntegral_abs_prod_Ioo`,
  `Papers.«arxiv-2407.14168».integrableOn_abs_prod_Ioo_Ioi`: four-quadrant product-domain
  integrability and integral formulas for radially symmetric kernels.

## Source correspondence

- `bufetovCutoff`: Section 3, display defining $\phi^{(r,R)}$.
- `abs_log_one_add_sub_le`, `rpow_log_one_add_mul_le`: Section 3.1 and Section 3.4, elementary
  logarithmic inequalities.
- `integrableOn_log_div_sub_one_sq`, `integrableOn_log_one_add_div_sq`,
  `integrableOn_log_div_sub_one_sq_mul_log_one_add`: Section 3.1–3.4, finiteness of the
  reference one-dimensional improper integrals.
-/

public section

namespace Papers.arxiv_2407_14168

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### Bufetov's logarithmic cutoff function -/

/-- Bufetov's logarithmic cutoff function $\phi^{(r,R)} : \mathbb{R} \to \mathbb{R}$, equal to $1$
on $[-r, r]$, interpolating logarithmically on $r < |x| < R$, and vanishing for $|x| \ge R$. -/
noncomputable def bufetovCutoff (r R x : ℝ) : ℝ :=
  if |x| ≤ r then 1
  else if |x| < R then 1 - Real.log (1 + |x| - r) / Real.log (1 + R - r)
  else 0

/-- Unfolding identity for `bufetovCutoff`. -/
theorem bufetovCutoff_def (r R x : ℝ) :
    bufetovCutoff r R x =
      if |x| ≤ r then 1
      else if |x| < R then 1 - Real.log (1 + |x| - r) / Real.log (1 + R - r)
      else 0 := by
  unfold bufetovCutoff
  rfl

/-- `bufetovCutoff r R` is identically `1` on `[-r, r]`. -/
@[simp]
theorem bufetovCutoff_eq_one_of_abs_le {r R x : ℝ} (hx : |x| ≤ r) :
    bufetovCutoff r R x = 1 := by
  simp [bufetovCutoff_def, hx]

/-- `bufetovCutoff r R` vanishes for `|x| ≥ R` whenever `r < R`. -/
@[simp]
theorem bufetovCutoff_eq_zero_of_abs_ge {r R x : ℝ} (hrR : r < R) (hx : R ≤ |x|) :
    bufetovCutoff r R x = 0 := by
  have h1 : ¬(|x| ≤ r) := not_le.mpr (hrR.trans_le hx)
  have h2 : ¬(|x| < R) := not_lt.mpr hx
  simp [bufetovCutoff_def, h1, h2]

/-- Evaluation of `bufetovCutoff r R` on the transition annulus `r < |x| < R`. -/
theorem bufetovCutoff_eq_sub_of_lt {r R x : ℝ} (h1 : r < |x|) (h2 : |x| < R) :
    bufetovCutoff r R x = 1 - Real.log (1 + |x| - r) / Real.log (1 + R - r) := by
  simp [bufetovCutoff_def, not_le.mpr h1, h2]

/-- For `0 < r < R`, `bufetovCutoff r R` takes values in `[0, 1]`. -/
theorem bufetovCutoff_mem_Icc {r R x : ℝ} (_hr0 : 0 < r) (hrR : r < R) :
    bufetovCutoff r R x ∈ Icc (0 : ℝ) 1 := by
  by_cases h1 : |x| ≤ r
  · simp [h1]
  push Not at h1
  by_cases h2 : |x| < R
  · rw [bufetovCutoff_eq_sub_of_lt h1 h2]
    have hlogR : 0 < Real.log (1 + R - r) := Real.log_pos (by linarith)
    have hlogx0 : 0 ≤ Real.log (1 + |x| - r) := Real.log_nonneg (by linarith)
    have hlogxR : Real.log (1 + |x| - r) ≤ Real.log (1 + R - r) :=
      Real.log_le_log (by linarith) (by linarith)
    refine ⟨?_, ?_⟩
    · have hdiv : Real.log (1 + |x| - r) / Real.log (1 + R - r) ≤ 1 :=
        (div_le_one hlogR).mpr hlogxR
      linarith
    · have hdiv : 0 ≤ Real.log (1 + |x| - r) / Real.log (1 + R - r) :=
        div_nonneg hlogx0 hlogR.le
      linarith
  · push Not at h2
    simp [bufetovCutoff_eq_zero_of_abs_ge hrR h2]

private lemma bufetovCutoff_eq_clamp {r R x : ℝ} (hrR : r < R) :
    bufetovCutoff r R x =
      max 0 (min 1 (1 - Real.log (1 + max 0 (|x| - r)) / Real.log (1 + R - r))) := by
  by_cases h1 : |x| ≤ r
  · simp [h1]
  push Not at h1
  have hmax : max 0 (|x| - r) = |x| - r := max_eq_right (sub_nonneg.mpr h1.le)
  have hlogR : 0 < Real.log (1 + R - r) := Real.log_pos (by linarith)
  by_cases h2 : |x| < R
  · rw [bufetovCutoff_eq_sub_of_lt h1 h2, hmax, ← add_sub_assoc]
    have h0 : 0 ≤ 1 - Real.log (1 + |x| - r) / Real.log (1 + R - r) := by
      have hle : Real.log (1 + |x| - r) / Real.log (1 + R - r) ≤ 1 :=
        (div_le_one hlogR).mpr (Real.log_le_log (by linarith) (by linarith))
      linarith
    have h1' : 1 - Real.log (1 + |x| - r) / Real.log (1 + R - r) ≤ 1 := by
      have hge : 0 ≤ Real.log (1 + |x| - r) / Real.log (1 + R - r) :=
        div_nonneg (Real.log_nonneg (by linarith)) hlogR.le
      linarith
    rw [min_eq_right h1', max_eq_right h0]
  · push Not at h2
    rw [bufetovCutoff_eq_zero_of_abs_ge hrR h2, hmax, ← add_sub_assoc]
    have hge1 : 1 ≤ Real.log (1 + |x| - r) / Real.log (1 + R - r) :=
      (one_le_div hlogR).mpr (Real.log_le_log (by linarith) (by linarith))
    have hle0 : 1 - Real.log (1 + |x| - r) / Real.log (1 + R - r) ≤ 0 := by linarith
    rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]

/-- `bufetovCutoff r R` is continuous on $\mathbb{R}$ when `0 < r < R`. -/
theorem continuous_bufetovCutoff {r R : ℝ} (_hr0 : 0 < r) (hrR : r < R) :
    Continuous (bufetovCutoff r R) := by
  have heq : bufetovCutoff r R = fun x ↦
      max 0 (min 1 (1 - Real.log (1 + max 0 (|x| - r)) / Real.log (1 + R - r))) :=
    funext fun _ ↦ bufetovCutoff_eq_clamp hrR
  rw [heq]
  refine continuous_const.max (continuous_const.min (continuous_const.sub ?_))
  refine Continuous.div_const ?_ _
  refine Continuous.log ?_ fun x ↦ ?_
  · exact continuous_const.add (continuous_const.max (continuous_abs.sub continuous_const))
  · have hpos : 0 < 1 + max 0 (|x| - r) := by linarith [le_max_left (0 : ℝ) (|x| - r)]
    exact hpos.ne'

/-- `bufetovCutoff r R` is Borel measurable on $\mathbb{R}$. -/
theorem measurable_bufetovCutoff (r R : ℝ) : Measurable (bufetovCutoff r R) := by
  have heq : bufetovCutoff r R = fun x ↦
      if |x| ≤ r then 1
      else if |x| < R then 1 - Real.log (1 + |x| - r) / Real.log (1 + R - r)
      else 0 :=
    funext (bufetovCutoff_def r R)
  rw [heq]
  have habs : Measurable (fun x : ℝ ↦ |x|) := continuous_abs.measurable
  refine Measurable.ite (measurableSet_le habs measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt habs measurable_const) ?_ measurable_const
  exact measurable_const.sub
    (((measurable_const.add habs).sub measurable_const).log.div_const _)

/-- The topological support of `bufetovCutoff r R` is contained in `[-R, R]` when `r < R`. -/
theorem tsupport_bufetovCutoff_subset {r R : ℝ} (hrR : r < R) :
    tsupport (bufetovCutoff r R) ⊆ Icc (-R) R := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  by_contra hnot
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  have hge : R ≤ |x| := by
    rcases hnot with hlt | hgt
    · exact (by linarith [neg_abs_le x] : R ≤ |x|)
    · exact hgt.le.trans (le_abs_self x)
  exact hx (bufetovCutoff_eq_zero_of_abs_ge hrR hge)

/-- `bufetovCutoff r R` has compact support when `0 < r < R`. -/
theorem hasCompactSupport_bufetovCutoff {r R : ℝ} (_hr0 : 0 < r) (hrR : r < R) :
    HasCompactSupport (bufetovCutoff r R) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (subset_closure.trans (tsupport_bufetovCutoff_subset hrR))

/-! ### One-dimensional calculus and improper integrability estimates -/

private lemma log_one_add_sub_le_of_le {r u v : ℝ} (hr : 0 < r) (hu : r < u) (huv : u ≤ v) :
    Real.log (1 + v - r) - Real.log (1 + u - r) ≤ max 1 r * (Real.log v - Real.log u) := by
  by_cases hr1 : r ≤ 1
  · rw [max_eq_left hr1, one_mul]
    have hu0 : 0 < u := hr.trans hu
    have hv0 : 0 < v := hu0.trans_le huv
    have h1u : 0 < 1 + u - r := by linarith
    have h1v : 0 < 1 + v - r := by linarith
    rw [← Real.log_div h1v.ne' h1u.ne', ← Real.log_div hv0.ne' hu0.ne']
    refine Real.log_le_log (div_pos h1v h1u) ?_
    rw [div_le_div_iff₀ h1u hu0]
    nlinarith
  · push Not at hr1
    rw [max_eq_right hr1.le]
    let f : ℝ → ℝ := fun x ↦ r * Real.log x - Real.log (1 + x - r)
    have hderiv_at : ∀ x ∈ interior (Ici u), HasDerivAt f (r * x⁻¹ - (1 + x - r)⁻¹) x := by
      intro x hx
      rw [interior_Ici] at hx
      have hxr : r < x := hu.trans (mem_Ioi.mp hx)
      have hx0 : 0 < x := hr.trans hxr
      have h1x : 0 < 1 + x - r := by linarith
      have hd1 := (Real.hasDerivAt_log hx0.ne').const_mul r
      have hd2 := (Real.hasDerivAt_log h1x.ne').comp x
        (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).sub_const r)
      convert (hd1.sub hd2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by dsimp [f]) using 1
      ring
    have hmono : MonotoneOn f (Ici u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici u) ?_ ?_ ?_
      · intro x hx
        have hxu : u ≤ x := mem_Ici.mp hx
        have hxr : r < x := hu.trans_le hxu
        have hx0 : 0 < x := hr.trans hxr
        have h1x : 0 < 1 + x - r := by linarith
        exact ((Real.differentiableAt_log hx0.ne').const_mul r).sub
          ((Real.differentiableAt_log h1x.ne').comp x
            ((differentiableAt_id.const_add 1).sub_const r)) |>.continuousAt.continuousWithinAt
      · intro x hx
        exact (hderiv_at x hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hderiv_at x hx).deriv, sub_nonneg, ← div_eq_mul_inv]
        rw [interior_Ici] at hx
        have hxr : r < x := hu.trans (mem_Ioi.mp hx)
        have hx0 : 0 < x := hr.trans hxr
        have h1x : 0 < 1 + x - r := by linarith
        rw [inv_le_comm₀ h1x (div_pos hr hx0)]
        have hrew : (r / x)⁻¹ = x / r := by field_simp
        rw [hrew, div_le_iff₀ hr]
        nlinarith
    have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr huv) huv
    dsimp [f] at hle
    linarith

/-- Logarithmic Lipschitz comparison on `(r, ∞)`: for `0 < r` and `u, v > r`,
`|\log(1 + u - r) - \log(1 + v - r)| ≤ \max(1, r) |\log u - \log v|`. -/
theorem abs_log_one_add_sub_le {r u v : ℝ} (hr : 0 < r) (hu : r < u) (hv : r < v) :
    |Real.log (1 + u - r) - Real.log (1 + v - r)| ≤ max 1 r * |Real.log u - Real.log v| := by
  rcases le_total u v with huv | hvu
  · have h1 : Real.log (1 + u - r) ≤ Real.log (1 + v - r) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log u ≤ Real.log v := Real.log_le_log (hr.trans hu) huv
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1),
      abs_sub_comm (Real.log u), abs_of_nonneg (sub_nonneg.mpr h2)]
    exact log_one_add_sub_le_of_le hr hu huv
  · have h1 : Real.log (1 + v - r) ≤ Real.log (1 + u - r) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log v ≤ Real.log u := Real.log_le_log (hr.trans hv) hvu
    rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr h2)]
    exact log_one_add_sub_le_of_le hr hv hvu

private lemma log_le_four_rpow_quarter {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 4 * t ^ ((1 : ℝ) / 4) := by
  have h1 : Real.log (t ^ ((1 : ℝ) / 4)) ≤ t ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht _)
  rw [Real.log_rpow ht] at h1
  linarith

private lemma log_div_sub_one_le_eight_rpow {t : ℝ} (ht2 : 2 < t) :
    0 ≤ Real.log t / (t - 1) ∧ Real.log t / (t - 1) ≤ 8 * t ^ (-(3 / 4 : ℝ)) := by
  have ht0 : 0 < t := by linarith
  refine ⟨div_nonneg (Real.log_nonneg (by linarith)) (by linarith), ?_⟩
  calc
    Real.log t / (t - 1) ≤ (4 * t ^ ((1 : ℝ) / 4)) / (t / 2) :=
      div_le_div₀ (by positivity) (log_le_four_rpow_quarter ht0) (by linarith) (by linarith)
    _ = 8 * (t ^ ((1 : ℝ) / 4) * t ^ (-(1 : ℝ))) := by rw [Real.rpow_neg_one]; ring
    _ = 8 * t ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_add ht0]; norm_num

private lemma measurable_log_div_sub_one_sq :
    Measurable (fun t : ℝ ↦ (Real.log t / (t - 1)) ^ 2) :=
  (Real.measurable_log.div (measurable_id.sub measurable_const)).pow_const 2

/-- Integrability of $(\log t / (t - 1))^2$ on $(0, +\infty)$. -/
theorem integrableOn_log_div_sub_one_sq :
    IntegrableOn (fun t : ℝ ↦ (Real.log t / (t - 1)) ^ 2) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (1 / 2) ∪ (Ioc (1 / 2) 2 ∪ Ioi 2) := by
    rw [Ioc_union_Ioi_eq_Ioi (by norm_num : (1 / 2 : ℝ) ≤ 2),
      Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hsplit]
  refine IntegrableOn.union ?_ (IntegrableOn.union ?_ ?_)
  · have hdom : IntegrableOn (fun t : ℝ ↦ 64 * t ^ (-(1 / 2 : ℝ))) (Ioc 0 (1 / 2)) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1 / 2)
        (by norm_num)).1).const_mul 64
    refine hdom.mono' measurable_log_div_sub_one_sq.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rcases ht with ⟨ht0, ht12⟩
    have h1t : (1 : ℝ) / 2 ≤ 1 - t := by linarith
    have hlog_neg : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le (by linarith))
    have hlog_bd : -Real.log t ≤ 4 * t ^ (-(1 / 4 : ℝ)) := by
      have h := log_le_four_rpow_quarter (inv_pos.mpr ht0)
      rw [Real.log_inv, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le] at h
      exact h
    have hquot : |Real.log t / (t - 1)| ≤ 8 * t ^ (-(1 / 4 : ℝ)) := by
      rw [abs_div, abs_of_neg (by linarith : t - 1 < 0), neg_sub, abs_of_nonpos (by linarith)]
      calc
        -Real.log t / (1 - t) ≤ -Real.log t / (1 / 2) :=
          div_le_div_of_nonneg_left hlog_neg (by norm_num) h1t
        _ = 2 * (-Real.log t) := by ring
        _ ≤ 2 * (4 * t ^ (-(1 / 4 : ℝ))) := by linarith
        _ = 8 * t ^ (-(1 / 4 : ℝ)) := by ring
    rw [Real.norm_eq_abs, abs_sq]
    calc
      (Real.log t / (t - 1)) ^ 2 = |Real.log t / (t - 1)| ^ 2 := (sq_abs _).symm
      _ ≤ (8 * t ^ (-(1 / 4 : ℝ))) ^ 2 := by gcongr
      _ = 64 * (t ^ (-(1 / 4 : ℝ))) ^ 2 := by ring
      _ = 64 * t ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_two, ← Real.rpow_mul ht0.le]; norm_num
  · have hdom : IntegrableOn (fun _ : ℝ ↦ (4 : ℝ)) (Ioc (1 / 2) 2) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hdom.mono' measurable_log_div_sub_one_sq.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rcases ht with ⟨ht12, ht2⟩
    have ht0 : 0 < t := by linarith
    rw [Real.norm_eq_abs, abs_sq]
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · have hinv : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr hlt
      have hlog_le : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)
      have hquot : |Real.log t / (t - 1)| ≤ 2 := by
        rw [abs_div, abs_of_neg (by linarith : t - 1 < 0), neg_sub,
          abs_of_nonpos (Real.log_nonpos ht0.le hlt.le), ← Real.log_inv]
        have heq : (t⁻¹ - 1) / (1 - t) = t⁻¹ := by
          have h1t : 1 - t ≠ 0 := by linarith
          field_simp [ht0.ne', h1t]
        calc
          Real.log t⁻¹ / (1 - t) ≤ (t⁻¹ - 1) / (1 - t) :=
            div_le_div_of_nonneg_right hlog_le (by linarith)
          _ = t⁻¹ := heq
          _ ≤ 2 := (inv_le_comm₀ ht0 (by norm_num)).mpr (by linarith)
      calc
        (Real.log t / (t - 1)) ^ 2 = |Real.log t / (t - 1)| ^ 2 := (sq_abs _).symm
        _ ≤ 2 ^ 2 := by gcongr
        _ = 4 := by norm_num
    · simp
    · have hquot : 0 ≤ Real.log t / (t - 1) ∧ Real.log t / (t - 1) ≤ 1 :=
        ⟨div_nonneg (Real.log_nonneg hgt.le) (by linarith),
          (div_le_one (by linarith)).mpr (Real.log_le_sub_one_of_pos ht0)⟩
      nlinarith
  · have hdom : IntegrableOn (fun t : ℝ ↦ 64 * t ^ (-(3 / 2 : ℝ))) (Ioi 2) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul 64
    refine hdom.mono' measurable_log_div_sub_one_sq.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht2 : 2 < t := mem_Ioi.mp ht
    have ht0 : 0 < t := by linarith
    have hquot := log_div_sub_one_le_eight_rpow ht2
    rw [Real.norm_eq_abs, abs_sq]
    calc
      (Real.log t / (t - 1)) ^ 2 ≤ (8 * t ^ (-(3 / 4 : ℝ))) ^ 2 := by nlinarith
      _ = 64 * (t ^ (-(3 / 4 : ℝ))) ^ 2 := by ring
      _ = 64 * t ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_two, ← Real.rpow_mul ht0.le]; norm_num

private lemma map_addRight_Ioi (a c : ℝ) :
    Measure.map ⇑(Homeomorph.addRight c) (volume.restrict (Ioi a)) =
      volume.restrict (Ioi (a + c)) := by
  have hpre : Ioi a = ⇑(Homeomorph.addRight c) ⁻¹' Ioi (a + c) := by
    ext x; simp
  have heq : (⇑(Homeomorph.addRight c) : ℝ → ℝ) = (· + c) := rfl
  rw [hpre, ← (Homeomorph.addRight c).measurableEmbedding.restrict_map, heq,
    map_add_right_eq_self]

/-- Integrability of $(\log(1 + t) / t)^2$ on $(0, +\infty)$. -/
theorem integrableOn_log_one_add_div_sq :
    IntegrableOn (fun t : ℝ ↦ (Real.log (1 + t) / t) ^ 2) (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ (Real.log u / (u - 1)) ^ 2) (Ioi 1) :=
    integrableOn_log_div_sub_one_sq.mono_set (Ioi_subset_Ioi zero_le_one)
  have hmap := map_addRight_Ioi 0 1
  rw [zero_add] at hmap
  have h1' : Integrable (fun u : ℝ ↦ (Real.log u / (u - 1)) ^ 2)
      (Measure.map ⇑(Homeomorph.addRight (1 : ℝ)) (volume.restrict (Ioi 0))) :=
    hmap.symm ▸ h1
  have hcomp : IntegrableOn (fun t : ℝ ↦ (Real.log (t + 1) / (t + 1 - 1)) ^ 2) (Ioi 0) :=
    ((Homeomorph.addRight (1 : ℝ)).measurableEmbedding.integrable_map_iff).mp h1'
  refine hcomp.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  ring_nf

/-- Integrability of $(\log t / (t - 1))^2 \log(1 + t)$ on $(1, +\infty)$. -/
theorem integrableOn_log_div_sub_one_sq_mul_log_one_add :
    IntegrableOn (fun t : ℝ ↦ (Real.log t / (t - 1)) ^ 2 * Real.log (1 + t)) (Ioi 1) := by
  have hmeas : Measurable (fun t : ℝ ↦ (Real.log t / (t - 1)) ^ 2 * Real.log (1 + t)) :=
    measurable_log_div_sub_one_sq.mul ((measurable_const.add measurable_id).log)
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2)]
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun _ : ℝ ↦ Real.log 3) (Ioc 1 2) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rcases ht with ⟨ht1, ht2⟩
    have ht0 : 0 < t := by linarith
    have hq0 : 0 ≤ Real.log t / (t - 1) := div_nonneg (Real.log_nonneg ht1.le) (by linarith)
    have hq1 : Real.log t / (t - 1) ≤ 1 :=
      (div_le_one (by linarith)).mpr (Real.log_le_sub_one_of_pos ht0)
    have hqsq : (Real.log t / (t - 1)) ^ 2 ≤ 1 := by nlinarith
    have hl0 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    have hl3 : Real.log (1 + t) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hl0)]
    nlinarith
  · have hdom : IntegrableOn (fun t : ℝ ↦ 512 * t ^ (-(5 / 4 : ℝ))) (Ioi 2) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul 512
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht2 : 2 < t := mem_Ioi.mp ht
    have ht0 : 0 < t := by linarith
    obtain ⟨hq0, hq1⟩ := log_div_sub_one_le_eight_rpow ht2
    have hqsq : (Real.log t / (t - 1)) ^ 2 ≤ (8 * t ^ (-(3 / 4 : ℝ))) ^ 2 := by nlinarith
    have hl0 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    have hl1 : Real.log (1 + t) ≤ 8 * t ^ ((1 : ℝ) / 4) := by
      have hsq : Real.log (1 + t) ≤ Real.log (t ^ 2) :=
        Real.log_le_log (by linarith) (by nlinarith)
      rw [Real.log_pow] at hsq
      norm_num at hsq
      linarith [log_le_four_rpow_quarter ht0]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hl0)]
    calc
      (Real.log t / (t - 1)) ^ 2 * Real.log (1 + t) ≤
          (8 * t ^ (-(3 / 4 : ℝ))) ^ 2 * (8 * t ^ ((1 : ℝ) / 4)) := by nlinarith
      _ = 512 * (t ^ (-(3 / 4 : ℝ)) * t ^ (-(3 / 4 : ℝ)) * t ^ ((1 : ℝ) / 4)) := by ring
      _ = 512 * t ^ (-(5 / 4 : ℝ)) := by
        rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; norm_num

/-- Fractional power bound for $\log^\delta(1 + R(1 + t))$ when $0 < \delta < 1$, $R > 0$,
and $t \ge 0$. -/
theorem rpow_log_one_add_mul_le {δ R t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : 0 < R) (ht : 0 ≤ t) :
    (Real.log (1 + R * (1 + t))) ^ δ ≤
      (Real.log (1 + R)) ^ δ + Real.log (1 + t) / (Real.log (1 + R)) ^ (1 - δ) := by
  have ha : 0 < Real.log (1 + R) := Real.log_pos (by linarith)
  have hb : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  have hab : 0 < Real.log (1 + R) + Real.log (1 + t) := add_pos_of_pos_of_nonneg ha hb
  have hlog_le : Real.log (1 + R * (1 + t)) ≤ Real.log (1 + R) + Real.log (1 + t) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  calc
    (Real.log (1 + R * (1 + t))) ^ δ ≤ (Real.log (1 + R) + Real.log (1 + t)) ^ δ :=
      Real.rpow_le_rpow (Real.log_nonneg (by nlinarith)) hlog_le hδ0.le
    _ = (Real.log (1 + R) + Real.log (1 + t)) /
          (Real.log (1 + R) + Real.log (1 + t)) ^ (1 - δ) := by
      have h1 : (Real.log (1 + R) + Real.log (1 + t)) ^ (1 : ℝ) =
          (Real.log (1 + R) + Real.log (1 + t)) ^ δ *
            (Real.log (1 + R) + Real.log (1 + t)) ^ (1 - δ) := by
        rw [← Real.rpow_add hab]; ring_nf
      rw [Real.rpow_one] at h1
      exact eq_div_of_mul_eq (Real.rpow_pos_of_pos hab _).ne' h1.symm
    _ ≤ (Real.log (1 + R) + Real.log (1 + t)) / (Real.log (1 + R)) ^ (1 - δ) := by
      refine div_le_div_of_nonneg_left hab.le (Real.rpow_pos_of_pos ha _) ?_
      exact Real.rpow_le_rpow ha.le (by linarith) (by linarith)
    _ = Real.log (1 + R) / (Real.log (1 + R)) ^ (1 - δ) +
          Real.log (1 + t) / (Real.log (1 + R)) ^ (1 - δ) := add_div _ _ _
    _ = (Real.log (1 + R)) ^ δ + Real.log (1 + t) / (Real.log (1 + R)) ^ (1 - δ) := by
      congr 1
      nth_rw 1 [← Real.rpow_one (Real.log (1 + R))]
      rw [← Real.rpow_sub ha]
      ring_nf

/-! ### Radial symmetry and product-domain integration lemmas -/

/-- Measurability of `{x : ℝ | |x| < a}`. -/
theorem measurableSet_abs_lt (a : ℝ) : MeasurableSet {x : ℝ | |x| < a} :=
  measurableSet_lt continuous_abs.measurable measurable_const

/-- Measurability of `{x : ℝ | a < |x|}`. -/
theorem measurableSet_abs_gt (a : ℝ) : MeasurableSet {x : ℝ | a < |x|} :=
  measurableSet_lt measurable_const continuous_abs.measurable

/-- Measurability of `{x : ℝ | a < |x| ∧ |x| < b}`. -/
theorem measurableSet_abs_Ioo (a b : ℝ) : MeasurableSet {x : ℝ | a < |x| ∧ |x| < b} :=
  (measurableSet_abs_gt a).inter (measurableSet_abs_lt b)

private lemma abs_Ioo_eq_union {a b : ℝ} (ha : 0 ≤ a) :
    {x : ℝ | a < |x| ∧ |x| < b} = Ioo (-b) (-a) ∪ Ioo a b := by
  ext x; simp only [mem_ofPred_eq, mem_union, mem_Ioo]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; constructor
    · intro h; exact Or.inr h
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · linarith
      · exact ⟨h1, h2⟩
  · rw [abs_of_neg hx]; constructor
    · intro h; exact Or.inl ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨by linarith, by linarith⟩
      · linarith

private lemma abs_gt_eq_union {R : ℝ} (hR : 0 ≤ R) :
    {y : ℝ | R < |y|} = Iio (-R) ∪ Ioi R := by
  ext y; simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi]
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]; constructor
    · intro h; exact Or.inr h
    · rintro (h | h) <;> linarith
  · rw [abs_of_neg hy]; constructor
    · intro h; exact Or.inl (by linarith)
    · rintro (h | h) <;> linarith

private lemma map_neg_Ioo (a b : ℝ) :
    Measure.map ⇑(Homeomorph.neg ℝ) (volume.restrict (Ioo (-b) (-a))) =
      volume.restrict (Ioo a b) := by
  have hpre : Ioo (-b) (-a) = ⇑(Homeomorph.neg ℝ) ⁻¹' Ioo a b := by
    ext x; simp
  have heq : (⇑(Homeomorph.neg ℝ) : ℝ → ℝ) = fun x ↦ -x := rfl
  rw [hpre, ← (Homeomorph.neg ℝ).measurableEmbedding.restrict_map, heq,
    Measure.map_neg_eq_self]

private lemma map_neg_Iio (R : ℝ) :
    Measure.map ⇑(Homeomorph.neg ℝ) (volume.restrict (Iio (-R))) =
      volume.restrict (Ioi R) := by
  have hpre : Iio (-R) = ⇑(Homeomorph.neg ℝ) ⁻¹' Ioi R := by
    ext y; simp
  have heq : (⇑(Homeomorph.neg ℝ) : ℝ → ℝ) = fun y ↦ -y := rfl
  rw [hpre, ← (Homeomorph.neg ℝ).measurableEmbedding.restrict_map, heq,
    Measure.map_neg_eq_self]

/-- Integral of an even function `x ↦ g |x|` over `{x | a < |x| < b}` for `0 ≤ a`. -/
theorem setIntegral_abs_Ioo {a b : ℝ} (ha : 0 ≤ a) (g : ℝ → ℝ) :
    ∫ x in {x : ℝ | a < |x| ∧ |x| < b}, g |x| = 2 * ∫ x in Ioo a b, g x := by
  have hpre : {x : ℝ | a < |x| ∧ |x| < b} = abs ⁻¹' Ioo a b := rfl
  rw [hpre, ← integral_indicator (s := abs ⁻¹' Ioo a b) (measurableSet_abs_Ioo a b)]
  have hind : (abs ⁻¹' Ioo a b).indicator (fun x ↦ g |x|) =
      fun x ↦ (Ioo a b).indicator g |x| := by
    ext x; simp [indicator]
  rw [hind, integral_comp_abs, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha))]

/-- Integral of an even function `y ↦ g |y|` over `{y | R < |y|}` for `0 ≤ R`. -/
theorem setIntegral_abs_Ioi {R : ℝ} (hR : 0 ≤ R) (g : ℝ → ℝ) :
    ∫ y in {y : ℝ | R < |y|}, g |y| = 2 * ∫ y in Ioi R, g y := by
  have hpre : {y : ℝ | R < |y|} = abs ⁻¹' Ioi R := rfl
  rw [hpre, ← integral_indicator (s := abs ⁻¹' Ioi R) (measurableSet_abs_gt R)]
  have hind : (abs ⁻¹' Ioi R).indicator (fun y ↦ g |y|) =
      fun y ↦ (Ioi R).indicator g |y| := by
    ext y; simp [indicator]
  rw [hind, integral_comp_abs, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hR)]

/-- Characterization of `IntegrableOn (fun x ↦ g |x|)` on `{x | a < |x| < b}` for `0 ≤ a`. -/
theorem integrableOn_abs_Ioo_iff {a b : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ} :
    IntegrableOn (fun x ↦ g |x|) {x : ℝ | a < |x| ∧ |x| < b} ↔ IntegrableOn g (Ioo a b) := by
  rw [abs_Ioo_eq_union ha, integrableOn_union]
  refine ⟨fun h ↦ h.2.congr_fun
      (fun x hx ↦ by simp [abs_of_pos (ha.trans_lt (mem_Ioo.mp hx).1)]) measurableSet_Ioo,
    fun h ↦ ⟨?_, h.congr_fun
      (fun x hx ↦ by simp [abs_of_pos (ha.trans_lt (mem_Ioo.mp hx).1)]) measurableSet_Ioo⟩⟩
  have h' : Integrable g (Measure.map ⇑(Homeomorph.neg ℝ) (volume.restrict (Ioo (-b) (-a)))) :=
    (map_neg_Ioo a b).symm ▸ h
  have hneg : Integrable (fun x ↦ g (-x)) (volume.restrict (Ioo (-b) (-a))) :=
    ((Homeomorph.neg ℝ).measurableEmbedding.integrable_map_iff).mp h'
  refine IntegrableOn.congr_fun hneg (fun x hx ↦ ?_) measurableSet_Ioo
  have hx0 : x < 0 := lt_of_lt_of_le (mem_Ioo.mp hx).2 (neg_nonpos.mpr ha)
  simp [abs_of_neg hx0]

/-- Characterization of `IntegrableOn (fun y ↦ g |y|)` on `{y | R < |y|}` for `0 ≤ R`. -/
theorem integrableOn_abs_Ioi_iff {R : ℝ} (hR : 0 ≤ R) {g : ℝ → ℝ} :
    IntegrableOn (fun y ↦ g |y|) {y : ℝ | R < |y|} ↔ IntegrableOn g (Ioi R) := by
  rw [abs_gt_eq_union hR, integrableOn_union]
  refine ⟨fun h ↦ h.2.congr_fun
      (fun y hy ↦ by simp [abs_of_pos (hR.trans_lt (mem_Ioi.mp hy))]) measurableSet_Ioi,
    fun h ↦ ⟨?_, h.congr_fun
      (fun y hy ↦ by simp [abs_of_pos (hR.trans_lt (mem_Ioi.mp hy))]) measurableSet_Ioi⟩⟩
  have h' : Integrable g (Measure.map ⇑(Homeomorph.neg ℝ) (volume.restrict (Iio (-R)))) :=
    (map_neg_Iio R).symm ▸ h
  have hneg : Integrable (fun y ↦ g (-y)) (volume.restrict (Iio (-R))) :=
    ((Homeomorph.neg ℝ).measurableEmbedding.integrable_map_iff).mp h'
  refine IntegrableOn.congr_fun hneg (fun y hy ↦ ?_) measurableSet_Iio
  have hy0 : y < 0 := lt_of_lt_of_le (mem_Iio.mp hy) (neg_nonpos.mpr hR)
  simp [abs_of_neg hy0]

/-- Scaled integrability of `y ↦ (log (x⁻¹ * y) / (x⁻¹ * y - 1)) ^ 2` on `(0, ∞)` for `0 < x`. -/
theorem integrableOn_scaled_log_div_sub_one_sq {x : ℝ} (hx0 : 0 < x) :
    IntegrableOn (fun y : ℝ ↦ (Real.log (x⁻¹ * y) / (x⁻¹ * y - 1)) ^ 2) (Ioi 0) := by
  have hpre : Ioi (0 : ℝ) = ⇑(Homeomorph.mulLeft₀ x⁻¹ (inv_ne_zero hx0.ne')) ⁻¹' Ioi 0 := by
    ext y; simp [inv_pos, hx0]
  have heq : (⇑(Homeomorph.mulLeft₀ x⁻¹ (inv_ne_zero hx0.ne')) : ℝ → ℝ) = (x⁻¹ * ·) := rfl
  have hmap : Measure.map ⇑(Homeomorph.mulLeft₀ x⁻¹ (inv_ne_zero hx0.ne'))
      (volume.restrict (Ioi 0)) = ENNReal.ofReal x • volume.restrict (Ioi 0) := by
    rw [hpre, ← (Homeomorph.mulLeft₀ x⁻¹ (inv_ne_zero hx0.ne')).measurableEmbedding.restrict_map,
      heq, Real.map_volume_mul_left (inv_ne_zero hx0.ne'), Measure.restrict_smul, ← heq, ← hpre]
    simp [abs_of_pos hx0]
  have hbase := integrableOn_log_div_sub_one_sq.smul_measure (c := ENNReal.ofReal x)
    ENNReal.ofReal_ne_top
  have hbase' : Integrable (fun y : ℝ ↦ (Real.log y / (y - 1)) ^ 2)
      (Measure.map ⇑(Homeomorph.mulLeft₀ x⁻¹ (inv_ne_zero hx0.ne')) (volume.restrict (Ioi 0))) :=
    hmap.symm ▸ hbase
  exact ((Homeomorph.mulLeft₀ x⁻¹
    (inv_ne_zero hx0.ne')).measurableEmbedding.integrable_map_iff).mp hbase'

/-- Evaluation of $\int_r^R x^{-1}\,dx = \log R - \log r$ for $0 < r < R$. -/
theorem integral_Ioo_inv {r R : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    ∫ x in Ioo r R, x⁻¹ = Real.log R - Real.log r := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hrR.le,
    integral_inv_of_pos hr0 (hr0.trans hrR), Real.log_div (hr0.trans hrR).ne' hr0.ne']

/-- Product-domain integrability of `(x, y) ↦ ((log x - log y) / (x - y)) ^ 2` on
`(r, R) ×ˢ (r, R)` for `0 < r < R`. -/
theorem integrableOn_log_sub_div_sub_sq {r R : ℝ} (hr0 : 0 < r) (_hrR : r < R) :
    IntegrableOn (fun p : ℝ × ℝ ↦ ((Real.log p.1 - Real.log p.2) / (p.1 - p.2)) ^ 2)
      (Ioo r R ×ˢ Ioo r R) (volume.prod volume) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ ((Real.log p.1 - Real.log p.2) / (p.1 - p.2)) ^ 2) :=
    (((Real.measurable_log.comp measurable_fst).sub (Real.measurable_log.comp measurable_snd)).div
      (measurable_fst.sub measurable_snd)).pow_const 2
  rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hr0.trans hx.1
    have hsub := ((integrableOn_scaled_log_div_sub_one_sq hx0).mul_const (x⁻¹ ^ 2)).mono_measure
      (Measure.restrict_mono (show Ioo r R ⊆ Ioi 0 from fun _ hy ↦ hr0.trans hy.1) le_rfl)
    refine IntegrableOn.congr_fun hsub (fun y hy ↦ ?_) measurableSet_Ioo
    have hy0 : 0 < y := hr0.trans hy.1
    rw [← inv_mul_eq_div, Real.log_mul (inv_ne_zero hx0.ne') hy0.ne', Real.log_inv]
    field_simp [hx0.ne']; ring
  · have hbound : IntegrableOn
        (fun x : ℝ ↦ x⁻¹ * ∫ t in Ioi (0 : ℝ), (Real.log t / (t - 1)) ^ 2) (Ioo r R) := by
      refine ((ContinuousOn.integrableOn_Icc (f := fun x : ℝ ↦ x⁻¹) ?_).mono_set
        Ioo_subset_Icc_self).mul_const _
      exact fun x hx ↦ (continuousAt_inv₀ (hr0.trans_le hx.1).ne').continuousWithinAt
    refine hbound.mono' (hmeas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hr0.trans hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp_rw [Real.norm_eq_abs, abs_sq]
    have hrew : ∫ y in Ioo r R, ((Real.log x - Real.log y) / (x - y)) ^ 2 =
        x⁻¹ ^ 2 * ∫ y in Ioo r R, (Real.log (x⁻¹ * y) / (x⁻¹ * y - 1)) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hy0 : 0 < y := hr0.trans hy.1
      rw [← inv_mul_eq_div, Real.log_mul (inv_ne_zero hx0.ne') hy0.ne', Real.log_inv]
      field_simp [hx0.ne']; ring
    rw [hrew]
    have hmono : ∫ y in Ioo r R, (Real.log (x⁻¹ * y) / (x⁻¹ * y - 1)) ^ 2 ≤
        x * ∫ t in Ioi 0, (Real.log t / (t - 1)) ^ 2 := by
      calc
        ∫ y in Ioo r R, (Real.log (x⁻¹ * y) / (x⁻¹ * y - 1)) ^ 2 ≤
            ∫ y in Ioi 0, (Real.log (x⁻¹ * y) / (x⁻¹ * y - 1)) ^ 2 :=
          setIntegral_mono_set (integrableOn_scaled_log_div_sub_one_sq hx0)
            (ae_of_all _ fun _ ↦ sq_nonneg _)
            (ae_of_all _ fun _ hy ↦ hr0.trans hy.1)
        _ = x * ∫ t in Ioi 0, (Real.log t / (t - 1)) ^ 2 := by
          rw [integral_comp_mul_left_Ioi (fun t : ℝ ↦ (Real.log t / (t - 1)) ^ 2) 0
            (inv_pos.mpr hx0), inv_inv, mul_zero, smul_eq_mul]
    calc
      x⁻¹ ^ 2 * ∫ y in Ioo r R, (Real.log (x⁻¹ * y) / (x⁻¹ * y - 1)) ^ 2 ≤
          x⁻¹ ^ 2 * (x * ∫ t in Ioi 0, (Real.log t / (t - 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
      _ = x⁻¹ * ∫ t in Ioi 0, (Real.log t / (t - 1)) ^ 2 := by field_simp [hx0.ne']

/-- Four-quadrant product-domain integrability under coordinatewise absolute value on
`{x | a < |x| < b} ×ˢ {y | a < |y| < b}` for `0 ≤ a`. -/
theorem integrableOn_abs_prod_Ioo {a b : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ → ℝ}
    (_hgm : Measurable (fun p : ℝ × ℝ ↦ g p.1 p.2))
    (hg : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Ioo a b ×ˢ Ioo a b) (volume.prod volume)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ g |p.1| |p.2|)
      ({x : ℝ | a < |x| ∧ |x| < b} ×ˢ {y : ℝ | a < |y| ∧ |y| < b}) (volume.prod volume) := by
  have hrefl : (⇑(Homeomorph.refl ℝ) : ℝ → ℝ) = id := rfl
  let e1 := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)
  let e2 := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)
  have h2 : IntegrableOn (fun p : ℝ × ℝ ↦ g (-p.1) p.2) (Ioo (-b) (-a) ×ˢ Ioo a b)
      (volume.prod volume) := by
    have heq : (⇑e1 : ℝ × ℝ → ℝ × ℝ) = Prod.map ⇑(Homeomorph.neg ℝ) ⇑(Homeomorph.refl ℝ) := rfl
    have hmap : Measure.map ⇑e1 ((volume.prod volume).restrict (Ioo (-b) (-a) ×ˢ Ioo a b)) =
        (volume.prod volume).restrict (Ioo a b ×ˢ Ioo a b) := by
      rw [← Measure.prod_restrict, ← Measure.prod_restrict, heq,
        ← Measure.map_prod_map _ _ (Homeomorph.neg ℝ).measurable (Homeomorph.refl ℝ).measurable,
        map_neg_Ioo, hrefl, Measure.map_id]
    have hg' : Integrable (fun p : ℝ × ℝ ↦ g p.1 p.2)
        (Measure.map ⇑e1 ((volume.prod volume).restrict (Ioo (-b) (-a) ×ˢ Ioo a b))) :=
      hmap.symm ▸ hg
    exact (e1.measurableEmbedding.integrable_map_iff).mp hg'
  have h3 : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 (-p.2)) (Ioo a b ×ˢ Ioo (-b) (-a))
      (volume.prod volume) := by
    have heq : (⇑e2 : ℝ × ℝ → ℝ × ℝ) = Prod.map ⇑(Homeomorph.refl ℝ) ⇑(Homeomorph.neg ℝ) := rfl
    have hmap : Measure.map ⇑e2 ((volume.prod volume).restrict (Ioo a b ×ˢ Ioo (-b) (-a))) =
        (volume.prod volume).restrict (Ioo a b ×ˢ Ioo a b) := by
      rw [← Measure.prod_restrict, ← Measure.prod_restrict, heq,
        ← Measure.map_prod_map _ _ (Homeomorph.refl ℝ).measurable (Homeomorph.neg ℝ).measurable,
        hrefl, Measure.map_id, map_neg_Ioo]
    have hg' : Integrable (fun p : ℝ × ℝ ↦ g p.1 p.2)
        (Measure.map ⇑e2 ((volume.prod volume).restrict (Ioo a b ×ˢ Ioo (-b) (-a)))) :=
      hmap.symm ▸ hg
    exact (e2.measurableEmbedding.integrable_map_iff).mp hg'
  have h4 : IntegrableOn (fun p : ℝ × ℝ ↦ g (-p.1) (-p.2)) (Ioo (-b) (-a) ×ˢ Ioo (-b) (-a))
      (volume.prod volume) := by
    have heq : (⇑e1 : ℝ × ℝ → ℝ × ℝ) = Prod.map ⇑(Homeomorph.neg ℝ) ⇑(Homeomorph.refl ℝ) := rfl
    have hmap : Measure.map ⇑e1 ((volume.prod volume).restrict (Ioo (-b) (-a) ×ˢ Ioo (-b) (-a))) =
        (volume.prod volume).restrict (Ioo a b ×ˢ Ioo (-b) (-a)) := by
      rw [← Measure.prod_restrict, ← Measure.prod_restrict, heq,
        ← Measure.map_prod_map _ _ (Homeomorph.neg ℝ).measurable (Homeomorph.refl ℝ).measurable,
        map_neg_Ioo, hrefl, Measure.map_id]
    have h3' : Integrable (fun p : ℝ × ℝ ↦ g p.1 (-p.2))
        (Measure.map ⇑e1 ((volume.prod volume).restrict (Ioo (-b) (-a) ×ˢ Ioo (-b) (-a)))) :=
      hmap.symm ▸ h3
    exact (e1.measurableEmbedding.integrable_map_iff).mp h3'
  rw [abs_Ioo_eq_union ha, union_prod, prod_union, prod_union, integrableOn_union,
    integrableOn_union, integrableOn_union]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine h4.congr_fun (fun p hp ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
    rw [abs_of_neg (lt_of_lt_of_le hp.1.2 (neg_nonpos.mpr ha)),
      abs_of_neg (lt_of_lt_of_le hp.2.2 (neg_nonpos.mpr ha))]
  · refine h2.congr_fun (fun p hp ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
    rw [abs_of_neg (lt_of_lt_of_le hp.1.2 (neg_nonpos.mpr ha)),
      abs_of_pos (ha.trans_lt hp.2.1)]
  · refine h3.congr_fun (fun p hp ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
    rw [abs_of_pos (ha.trans_lt hp.1.1),
      abs_of_neg (lt_of_lt_of_le hp.2.2 (neg_nonpos.mpr ha))]
  · refine hg.congr_fun (fun p hp ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
    rw [abs_of_pos (ha.trans_lt hp.1.1), abs_of_pos (ha.trans_lt hp.2.1)]

/-- Four-quadrant product integral formula for `(x, y) ↦ g |x| |y|` over
`{x | a < |x| < b} ×ˢ {y | a < |y| < b}` for `0 ≤ a`. -/
theorem setIntegral_abs_prod_Ioo {a b : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ → ℝ}
    (hgm : Measurable (fun p : ℝ × ℝ ↦ g p.1 p.2))
    (hg : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Ioo a b ×ˢ Ioo a b) (volume.prod volume)) :
    ∫ p in {x : ℝ | a < |x| ∧ |x| < b} ×ˢ {y : ℝ | a < |y| ∧ |y| < b}, g |p.1| |p.2|
        ∂(volume.prod volume) =
      4 * ∫ p in Ioo a b ×ˢ Ioo a b, g p.1 p.2 ∂(volume.prod volume) := by
  have hint := integrableOn_abs_prod_Ioo ha hgm hg
  rw [setIntegral_prod _ hint, setIntegral_prod _ hg]
  simp_rw [setIntegral_abs_Ioo ha]
  rw [integral_const_mul, setIntegral_abs_Ioo ha (fun x ↦ ∫ y in Ioo a b, g x y)]
  ring

/-- Four-quadrant product-domain integrability under coordinatewise absolute value on
`{x | a < |x| < b} ×ˢ {y | R < |y|}` for `0 ≤ a` and `0 ≤ R`. -/
theorem integrableOn_abs_prod_Ioo_Ioi {a b R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R)
    {g : ℝ → ℝ → ℝ} (_hgm : Measurable (fun p : ℝ × ℝ ↦ g p.1 p.2))
    (hg : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Ioo a b ×ˢ Ioi R) (volume.prod volume)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ g |p.1| |p.2|)
      ({x : ℝ | a < |x| ∧ |x| < b} ×ˢ {y : ℝ | R < |y|}) (volume.prod volume) := by
  have hrefl : (⇑(Homeomorph.refl ℝ) : ℝ → ℝ) = id := rfl
  let e1 := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)
  let e2 := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)
  have h2 : IntegrableOn (fun p : ℝ × ℝ ↦ g (-p.1) p.2) (Ioo (-b) (-a) ×ˢ Ioi R)
      (volume.prod volume) := by
    have heq : (⇑e1 : ℝ × ℝ → ℝ × ℝ) = Prod.map ⇑(Homeomorph.neg ℝ) ⇑(Homeomorph.refl ℝ) := rfl
    have hmap : Measure.map ⇑e1 ((volume.prod volume).restrict (Ioo (-b) (-a) ×ˢ Ioi R)) =
        (volume.prod volume).restrict (Ioo a b ×ˢ Ioi R) := by
      rw [← Measure.prod_restrict, ← Measure.prod_restrict, heq,
        ← Measure.map_prod_map _ _ (Homeomorph.neg ℝ).measurable (Homeomorph.refl ℝ).measurable,
        map_neg_Ioo, hrefl, Measure.map_id]
    have hg' : Integrable (fun p : ℝ × ℝ ↦ g p.1 p.2)
        (Measure.map ⇑e1 ((volume.prod volume).restrict (Ioo (-b) (-a) ×ˢ Ioi R))) :=
      hmap.symm ▸ hg
    exact (e1.measurableEmbedding.integrable_map_iff).mp hg'
  have h3 : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 (-p.2)) (Ioo a b ×ˢ Iio (-R))
      (volume.prod volume) := by
    have heq : (⇑e2 : ℝ × ℝ → ℝ × ℝ) = Prod.map ⇑(Homeomorph.refl ℝ) ⇑(Homeomorph.neg ℝ) := rfl
    have hmap : Measure.map ⇑e2 ((volume.prod volume).restrict (Ioo a b ×ˢ Iio (-R))) =
        (volume.prod volume).restrict (Ioo a b ×ˢ Ioi R) := by
      rw [← Measure.prod_restrict, ← Measure.prod_restrict, heq,
        ← Measure.map_prod_map _ _ (Homeomorph.refl ℝ).measurable (Homeomorph.neg ℝ).measurable,
        hrefl, Measure.map_id, map_neg_Iio]
    have hg' : Integrable (fun p : ℝ × ℝ ↦ g p.1 p.2)
        (Measure.map ⇑e2 ((volume.prod volume).restrict (Ioo a b ×ˢ Iio (-R)))) :=
      hmap.symm ▸ hg
    exact (e2.measurableEmbedding.integrable_map_iff).mp hg'
  have h4 : IntegrableOn (fun p : ℝ × ℝ ↦ g (-p.1) (-p.2)) (Ioo (-b) (-a) ×ˢ Iio (-R))
      (volume.prod volume) := by
    have heq : (⇑e1 : ℝ × ℝ → ℝ × ℝ) = Prod.map ⇑(Homeomorph.neg ℝ) ⇑(Homeomorph.refl ℝ) := rfl
    have hmap : Measure.map ⇑e1 ((volume.prod volume).restrict (Ioo (-b) (-a) ×ˢ Iio (-R))) =
        (volume.prod volume).restrict (Ioo a b ×ˢ Iio (-R)) := by
      rw [← Measure.prod_restrict, ← Measure.prod_restrict, heq,
        ← Measure.map_prod_map _ _ (Homeomorph.neg ℝ).measurable (Homeomorph.refl ℝ).measurable,
        map_neg_Ioo, hrefl, Measure.map_id]
    have h3' : Integrable (fun p : ℝ × ℝ ↦ g p.1 (-p.2))
        (Measure.map ⇑e1 ((volume.prod volume).restrict (Ioo (-b) (-a) ×ˢ Iio (-R)))) :=
      hmap.symm ▸ h3
    exact (e1.measurableEmbedding.integrable_map_iff).mp h3'
  rw [abs_Ioo_eq_union ha, abs_gt_eq_union hR, union_prod, prod_union, prod_union,
    integrableOn_union, integrableOn_union, integrableOn_union]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine h4.congr_fun (fun p hp ↦ ?_) (measurableSet_Ioo.prod measurableSet_Iio)
    rw [abs_of_neg (lt_of_lt_of_le hp.1.2 (neg_nonpos.mpr ha)),
      abs_of_neg (lt_of_lt_of_le hp.2 (neg_nonpos.mpr hR))]
  · refine h2.congr_fun (fun p hp ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioi)
    rw [abs_of_neg (lt_of_lt_of_le hp.1.2 (neg_nonpos.mpr ha)),
      abs_of_pos (hR.trans_lt hp.2)]
  · refine h3.congr_fun (fun p hp ↦ ?_) (measurableSet_Ioo.prod measurableSet_Iio)
    rw [abs_of_pos (ha.trans_lt hp.1.1),
      abs_of_neg (lt_of_lt_of_le hp.2 (neg_nonpos.mpr hR))]
  · refine hg.congr_fun (fun p hp ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioi)
    rw [abs_of_pos (ha.trans_lt hp.1.1), abs_of_pos (hR.trans_lt hp.2)]

end Papers.arxiv_2407_14168
