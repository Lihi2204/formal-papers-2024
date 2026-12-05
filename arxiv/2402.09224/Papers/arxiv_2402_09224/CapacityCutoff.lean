module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Petraszczuk, "Prescribing
   singularities of weak solutions of a nonlinear elliptic system in the plane",
   arXiv:2402.09224, https://arxiv.org/abs/2402.09224, DOI:
   https://doi.org/10.1007/s00209-025-03851-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2402_09224.SobolevEstimate

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Smooth Logarithmic Capacity Cutoffs in the Plane

This file defines the smooth two-dimensional logarithmic capacity cutoffs around one pole and
finitely many poles used in Section 3 of `arXiv:2402.09224` (`\label{helper 1}`).

Smoothing `(k + 1) - log(log(‖x - c‖⁻¹))` via `Real.smoothTransition` produces `C^∞` functions
`logCapacityCutoff c k : ℝ² → ℝ` taking values in `[0, 1]`, equal to `0` on
`closedBall c (exp (-exp (k + 1)))` and `1` outside `ball c (exp (-exp k))`, with both
`‖1 - logCapacityCutoff c k‖_{L²}` and `‖fderiv ℝ (logCapacityCutoff c k)‖_{L²}` tending to `0`
as `k → ∞`. Taking finite products `multiPoleCutoff p N k` yields `C^∞` cutoffs whose supports
are disjoint from the pole set `{p 0, ..., p (N - 1)}` while converging to `1` in `W^{1,2}(ℝ²)`.

## Main declarations

* `Papers.«arxiv-2402.09224».logCapacityCutoff`: smooth single-pole capacity cutoff.
* `Papers.«arxiv-2402.09224».contDiff_logCapacityCutoff`: global `C^∞` regularity of
  `logCapacityCutoff c k`.
* `Papers.«arxiv-2402.09224».tendsto_lintegral_one_sub_logCapacityCutoff`,
  `Papers.«arxiv-2402.09224».tendsto_lintegral_fderiv_logCapacityCutoff`: `L²(ℝ²)` convergence of
  `1 - logCapacityCutoff c k` and `fderiv ℝ (logCapacityCutoff c k)` to `0`.
* `Papers.«arxiv-2402.09224».multiPoleCutoff`: finite product of single-pole capacity cutoffs.
* `Papers.«arxiv-2402.09224».contDiff_multiPoleCutoff`,
  `Papers.«arxiv-2402.09224».tsupport_multiPoleCutoff_disjoint`,
  `Papers.«arxiv-2402.09224».tendsto_lintegral_one_sub_multiPoleCutoff`,
  `Papers.«arxiv-2402.09224».tendsto_lintegral_fderiv_multiPoleCutoff`: `C^∞` regularity,
  pole-disjoint support, and `W^{1,2}(ℝ²)` convergence to `1` for `multiPoleCutoff p N k`.

## Source correspondence

* Logarithmic capacity cutoffs `ζ_i^k` and `ζ^k` in Lemma 3.2 (`main.tex`, lines 297–338):
  `Papers.«arxiv-2402.09224».logCapacityCutoff`, `Papers.«arxiv-2402.09224».multiPoleCutoff`,
  `Papers.«arxiv-2402.09224».tendsto_lintegral_one_sub_multiPoleCutoff`,
  `Papers.«arxiv-2402.09224».tendsto_lintegral_fderiv_multiPoleCutoff`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2402_09224

/-! ### Smooth single-pole logarithmic capacity cutoffs -/

/-- Smooth single-pole logarithmic capacity cutoff vanishing near `c` (`‖x - c‖ ≤ e^(-e^(k+1))`)
and equal to `1` outside `B(c, e^(-e^k))`:
`0` at `x = c`, `Real.smoothTransition ((k + 1 : ℝ) - Real.log (Real.log (‖x - c‖⁻¹)))` on
`0 < ‖x - c‖ < 1`, and `1` for `1 ≤ ‖x - c‖`. -/
def logCapacityCutoff (c : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x = c then 0
  else if ‖x - c‖ < 1 then
    Real.smoothTransition ((k + 1 : ℝ) - Real.log (Real.log (‖x - c‖⁻¹)))
  else 1

/-- Explicit piecewise formula for `logCapacityCutoff`. -/
theorem logCapacityCutoff_def (c : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    logCapacityCutoff c k x =
      if x = c then 0
      else if ‖x - c‖ < 1 then
        Real.smoothTransition ((k + 1 : ℝ) - Real.log (Real.log (‖x - c‖⁻¹)))
      else 1 := by
  rfl

/-- On the punctured ball `0 < ‖x - c‖ < 1`, `logCapacityCutoff c k` agrees with the smooth
transition formula. -/
theorem logCapacityCutoff_of_mem_ball_one {c x : EuclideanSpace ℝ (Fin 2)} (k : ℕ)
    (hx_ne : x ≠ c) (hx : ‖x - c‖ < 1) :
    logCapacityCutoff c k x =
      Real.smoothTransition ((k + 1 : ℝ) - Real.log (Real.log (‖x - c‖⁻¹))) := by
  simp only [logCapacityCutoff_def, hx_ne, ↓reduceIte, hx]

@[simp, grind =]
theorem logCapacityCutoff_self (c : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    logCapacityCutoff c k c = 0 := by
  simp [logCapacityCutoff_def]

/-- `logCapacityCutoff c k` takes values in `[0, 1]`. -/
theorem logCapacityCutoff_mem_Icc (c : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ logCapacityCutoff c k x ∧ logCapacityCutoff c k x ≤ 1 := by
  by_cases hxc : x = c
  · subst hxc; simp
  · by_cases hx : ‖x - c‖ < 1
    · rw [logCapacityCutoff_of_mem_ball_one k hxc hx]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · simp only [logCapacityCutoff_def, hxc, ↓reduceIte, hx]
      exact ⟨zero_le_one, le_rfl⟩

private lemma exp_neg_exp_lt_one (k : ℕ) : Real.exp (-Real.exp (k : ℝ)) < 1 :=
  Real.exp_lt_one_iff.2 (neg_lt_zero.2 (Real.exp_pos _))

private lemma exp_neg_exp_succ_lt (k : ℕ) :
    Real.exp (-Real.exp ((k : ℝ) + 1)) < Real.exp (-Real.exp (k : ℝ)) := by
  refine Real.exp_strictMono (neg_lt_neg (Real.exp_strictMono ?_))
  linarith

/-- On the inner closed ball `closedBall c (exp (-exp (k + 1)))`, `logCapacityCutoff c k` vanishes
identically. -/
theorem logCapacityCutoff_eq_zero_of_mem_closedBall {c x : EuclideanSpace ℝ (Fin 2)} (k : ℕ)
    (hx : x ∈ Metric.closedBall c (Real.exp (-Real.exp ((k : ℝ) + 1)))) :
    logCapacityCutoff c k x = 0 := by
  rcases eq_or_ne x c with rfl | hxc
  · simp
  · have hle : ‖x - c‖ ≤ Real.exp (-Real.exp ((k : ℝ) + 1)) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hlt1 : ‖x - c‖ < 1 :=
      hle.trans_lt ((exp_neg_exp_succ_lt k).trans (exp_neg_exp_lt_one k))
    rw [logCapacityCutoff_of_mem_ball_one k hxc hlt1]
    apply Real.smoothTransition.zero_of_nonpos
    have hpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
    have hinv : Real.exp (Real.exp ((k : ℝ) + 1)) ≤ ‖x - c‖⁻¹ := by
      calc Real.exp (Real.exp ((k : ℝ) + 1))
          = (Real.exp (-Real.exp ((k : ℝ) + 1)))⁻¹ := by rw [Real.exp_neg, inv_inv]
        _ ≤ ‖x - c‖⁻¹ := inv_anti₀ hpos hle
    have hlog1 : Real.exp ((k : ℝ) + 1) ≤ Real.log (‖x - c‖⁻¹) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hinv
    have hlog2 : (k : ℝ) + 1 ≤ Real.log (Real.log (‖x - c‖⁻¹)) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlog1
    linarith

/-- Outside the outer ball `ball c (exp (-exp k))`, `logCapacityCutoff c k` equals `1`. -/
theorem logCapacityCutoff_eq_one_of_notMem_ball {c x : EuclideanSpace ℝ (Fin 2)} (k : ℕ)
    (hx : x ∉ Metric.ball c (Real.exp (-Real.exp (k : ℝ)))) :
    logCapacityCutoff c k x = 1 := by
  have hxc : x ≠ c := fun h ↦ hx (h ▸ Metric.mem_ball_self (Real.exp_pos _))
  by_cases hlt1 : ‖x - c‖ < 1
  · have hge : Real.exp (-Real.exp (k : ℝ)) ≤ ‖x - c‖ := by
      simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hx
    have hpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
    have hlog_pos : 0 < Real.log (‖x - c‖⁻¹) := Real.log_pos ((one_lt_inv₀ hpos).2 hlt1)
    have hinv : ‖x - c‖⁻¹ ≤ Real.exp (Real.exp (k : ℝ)) := by
      calc ‖x - c‖⁻¹
          ≤ (Real.exp (-Real.exp (k : ℝ)))⁻¹ := inv_anti₀ (Real.exp_pos _) hge
        _ = Real.exp (Real.exp (k : ℝ)) := by rw [Real.exp_neg, inv_inv]
    have hlog1 : Real.log (‖x - c‖⁻¹) ≤ Real.exp (k : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log (inv_pos.2 hpos) hinv
    have hlog2 : Real.log (Real.log (‖x - c‖⁻¹)) ≤ (k : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log hlog_pos hlog1
    rw [logCapacityCutoff_of_mem_ball_one k hxc hlt1]
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · simp only [logCapacityCutoff_def, hxc, ↓reduceIte, hlt1]

/-- Outside `closedBall c (exp (-exp k))`, `logCapacityCutoff c k` is eventually `1`. -/
theorem logCapacityCutoff_eventuallyEq_one_of_notMem_closedBall
    {c x : EuclideanSpace ℝ (Fin 2)} (k : ℕ)
    (hx : x ∉ Metric.closedBall c (Real.exp (-Real.exp (k : ℝ)))) :
    logCapacityCutoff c k =ᶠ[𝓝 x] fun _ ↦ 1 := by
  have hopen : IsOpen (Metric.closedBall c (Real.exp (-Real.exp (k : ℝ))))ᶜ :=
    Metric.isClosed_closedBall.isOpen_compl
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact logCapacityCutoff_eq_one_of_notMem_ball k fun hyb ↦ hy (Metric.ball_subset_closedBall hyb)

/-- `logCapacityCutoff c k` is `C^∞` on all of `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_logCapacityCutoff (c : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ContDiff ℝ ∞ (logCapacityCutoff c k) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx_in : x ∈ Metric.ball c (Real.exp (-Real.exp ((k : ℝ) + 1)))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx_in] with y hy
    exact logCapacityCutoff_eq_zero_of_mem_closedBall k (Metric.ball_subset_closedBall hy)
  · by_cases hx_out : x ∉ Metric.closedBall c (Real.exp (-Real.exp (k : ℝ)))
    · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
        (logCapacityCutoff_eventuallyEq_one_of_notMem_closedBall k hx_out)
    · have hle : ‖x - c‖ ≤ Real.exp (-Real.exp (k : ℝ)) := by
        simpa [Metric.mem_closedBall, dist_eq_norm, not_not] using hx_out
      have hge : Real.exp (-Real.exp ((k : ℝ) + 1)) ≤ ‖x - c‖ := by
        simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hx_in
      have hxc : x ≠ c := fun h ↦ by
        rw [h, sub_self, norm_zero] at hge
        exact (Real.exp_pos _).not_ge hge
      have hx_ball1 : x ∈ Metric.ball c 1 := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact hle.trans_lt (exp_neg_exp_lt_one k)
      have hx_diff : ContDiffAt ℝ ∞
          (fun y ↦ Real.smoothTransition ((k + 1 : ℝ) - Real.log (Real.log (‖y - c‖⁻¹)))) x := by
        have hsq_ne : ‖x - c‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hxc))
        have hsq : ContDiffAt ℝ ∞ (fun y ↦ ‖y - c‖ ^ 2) x :=
          ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
        have hlog1 : ContDiffAt ℝ ∞ (fun y ↦ -(2⁻¹ * Real.log (‖y - c‖ ^ 2))) x :=
          (contDiffAt_const.mul ((Real.contDiffAt_log.2 hsq_ne).comp x hsq)).neg
        have hlog1_eq : ContDiffAt ℝ ∞ (fun y ↦ Real.log (‖y - c‖⁻¹)) x := by
          refine hlog1.congr_of_eventuallyEq ?_
          filter_upwards [eventually_ne_nhds hxc] with y hy
          simp only [Real.log_inv, Real.log_pow, Nat.cast_ofNat]
          ring
        have hpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
        have hlt1 : ‖x - c‖ < 1 := hle.trans_lt (exp_neg_exp_lt_one k)
        have hlog_pos : 0 < Real.log (‖x - c‖⁻¹) := Real.log_pos ((one_lt_inv₀ hpos).2 hlt1)
        exact Real.smoothTransition.contDiffAt.comp x
          (contDiffAt_const.sub (hlog1_eq.log hlog_pos.ne'))
      refine hx_diff.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball1, eventually_ne_nhds hxc] with y hy hyne
      exact logCapacityCutoff_of_mem_ball_one k hyne
        (by simpa [Metric.mem_ball, dist_eq_norm] using hy)

/-- Outside `closedBall c (exp (-exp k))`, `fderiv ℝ (logCapacityCutoff c k) x = 0`. -/
theorem fderiv_logCapacityCutoff_eq_zero_of_notMem_closedBall {c x : EuclideanSpace ℝ (Fin 2)}
    (k : ℕ) (hx : x ∉ Metric.closedBall c (Real.exp (-Real.exp (k : ℝ)))) :
    fderiv ℝ (logCapacityCutoff c k) x = 0 := by
  have hev := logCapacityCutoff_eventuallyEq_one_of_notMem_closedBall k hx
  simpa [fderiv_const_apply] using hev.fderiv_eq

/-- Inside `ball c (exp (-exp (k + 1)))`, `fderiv ℝ (logCapacityCutoff c k) x = 0`. -/
theorem fderiv_logCapacityCutoff_eq_zero_of_mem_ball {c x : EuclideanSpace ℝ (Fin 2)} (k : ℕ)
    (hx : x ∈ Metric.ball c (Real.exp (-Real.exp ((k : ℝ) + 1)))) :
    fderiv ℝ (logCapacityCutoff c k) x = 0 := by
  have hev : logCapacityCutoff c k =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact logCapacityCutoff_eq_zero_of_mem_closedBall k (Metric.ball_subset_closedBall hy)
  simpa [fderiv_const_apply] using hev.fderiv_eq

private lemma exists_smoothTransition_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv Real.smoothTransition t‖ ≤ M := by
  have hcont : Continuous (fun t : ℝ ↦ ‖deriv Real.smoothTransition t‖) :=
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).norm
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by simp⟩ : (Set.Icc (0 : ℝ) 1).Nonempty) hcont.continuousOn
  exact ⟨‖deriv Real.smoothTransition t₀‖, norm_nonneg _, fun t ht ↦ ht₀ ht⟩

private lemma norm_fderiv_logCapacityCutoff_annulus_le {c y : EuclideanSpace ℝ (Fin 2)}
    (k : ℕ) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv Real.smoothTransition t‖ ≤ M)
    (hy : y ∈ Metric.closedBall c (Real.exp (-Real.exp (k : ℝ))) \
      Metric.ball c (Real.exp (-Real.exp ((k : ℝ) + 1)))) :
    ‖fderiv ℝ (logCapacityCutoff c k) y‖ ≤ M * (‖y - c‖ * Real.log (‖y - c‖⁻¹))⁻¹ := by
  have hy_le : ‖y - c‖ ≤ Real.exp (-Real.exp (k : ℝ)) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy.1
  have hy_ge : Real.exp (-Real.exp ((k : ℝ) + 1)) ≤ ‖y - c‖ := by
    simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hy.2
  have hyc : y ≠ c := fun h ↦ by
    rw [h, sub_self, norm_zero] at hy_ge
    exact (Real.exp_pos _).not_ge hy_ge
  have hy_lt1 : ‖y - c‖ < 1 := hy_le.trans_lt (exp_neg_exp_lt_one k)
  have hy_pos : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hyc)
  have hlog_pos : 0 < Real.log (‖y - c‖⁻¹) := Real.log_pos ((one_lt_inv₀ hy_pos).2 hy_lt1)
  have hf1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.log (‖z - c‖⁻¹))
      (logNormInvFDeriv c y) y :=
    hasFDerivAt_log_norm_inv hyc
  have hf2 : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (k + 1 : ℝ) - Real.log (Real.log (‖z - c‖⁻¹)))
      (-((Real.log (‖y - c‖⁻¹))⁻¹ • logNormInvFDeriv c y)) y := by
    have hloglog : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.log (Real.log (‖z - c‖⁻¹)))
        ((Real.log (‖y - c‖⁻¹))⁻¹ • logNormInvFDeriv c y) y :=
      hf1.log hlog_pos.ne'
    have hsub := (hasFDerivAt_const ((k : ℝ) + 1) y).fun_sub hloglog
    simpa only [zero_sub] using hsub
  let u : ℝ := (k + 1 : ℝ) - Real.log (Real.log (‖y - c‖⁻¹))
  have hd_smooth : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition u) u :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero u).hasDerivAt
  have hcomp : HasFDerivAt
      (fun z ↦ Real.smoothTransition ((k + 1 : ℝ) - Real.log (Real.log (‖z - c‖⁻¹))))
      (deriv Real.smoothTransition u •
        (-((Real.log (‖y - c‖⁻¹))⁻¹ • logNormInvFDeriv c y))) y :=
    hd_smooth.comp_hasFDerivAt y (f := fun z ↦ (k + 1 : ℝ) - Real.log (Real.log (‖z - c‖⁻¹))) hf2
  have hev : logCapacityCutoff c k =ᶠ[𝓝 y]
      fun z ↦ Real.smoothTransition ((k + 1 : ℝ) - Real.log (Real.log (‖z - c‖⁻¹))) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (by simpa [Metric.mem_ball, dist_eq_norm] using hy_lt1), eventually_ne_nhds hyc] with z hz hzc
    exact logCapacityCutoff_of_mem_ball_one k hzc
      (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
  rw [(hcomp.congr_of_eventuallyEq hev).fderiv, norm_smul, norm_neg, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_inv, abs_of_pos hlog_pos, norm_logNormInvFDeriv hyc, ← mul_assoc]
  have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 := by
    have hinv_le : ‖y - c‖⁻¹ ≤ Real.exp (Real.exp ((k : ℝ) + 1)) := by
      have h1 : ‖y - c‖⁻¹ ≤ (Real.exp (-Real.exp ((k : ℝ) + 1)))⁻¹ :=
        (inv_le_inv₀ hy_pos (Real.exp_pos _)).2 hy_ge
      rwa [Real.exp_neg, inv_inv] at h1
    have hinv_ge : Real.exp (Real.exp (k : ℝ)) ≤ ‖y - c‖⁻¹ := by
      have h1 : (Real.exp (-Real.exp (k : ℝ)))⁻¹ ≤ ‖y - c‖⁻¹ :=
        (inv_le_inv₀ (Real.exp_pos _) hy_pos).2 hy_le
      rwa [Real.exp_neg, inv_inv] at h1
    have hl1 : Real.log (‖y - c‖⁻¹) ≤ Real.exp ((k : ℝ) + 1) := by
      simpa [Real.log_exp] using Real.log_le_log (inv_pos.2 hy_pos) hinv_le
    have hl2 : Real.exp (k : ℝ) ≤ Real.log (‖y - c‖⁻¹) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hinv_ge
    have hl3 : Real.log (Real.log (‖y - c‖⁻¹)) ≤ (k : ℝ) + 1 := by
      simpa [Real.log_exp] using Real.log_le_log hlog_pos hl1
    have hl4 : (k : ℝ) ≤ Real.log (Real.log (‖y - c‖⁻¹)) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hl2
    exact ⟨by linarith, by linarith⟩
  have hM_le : |deriv Real.smoothTransition u| ≤ M := by
    simpa [Real.norm_eq_abs] using hM u hu_Icc
  calc |deriv Real.smoothTransition u| * (Real.log (‖y - c‖⁻¹))⁻¹ * ‖y - c‖⁻¹
      = |deriv Real.smoothTransition u| * (‖y - c‖ * Real.log (‖y - c‖⁻¹))⁻¹ := by
          rw [mul_inv]; ring
    _ ≤ M * (‖y - c‖ * Real.log (‖y - c‖⁻¹))⁻¹ := by gcongr

/-- `‖1 - logCapacityCutoff c k‖_{L²(volume)}` tends to `0` as `k → ∞`. -/
theorem tendsto_lintegral_one_sub_logCapacityCutoff (c : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (fun k ↦ ∫ x, ‖1 - logCapacityCutoff c k x‖ ^ 2) Filter.atTop (𝓝 0) := by
  have hle : ∀ k : ℕ, ∫ x, ‖1 - logCapacityCutoff c k x‖ ^ 2 ≤
      Real.exp (-Real.exp (k : ℝ)) ^ 2 * Real.pi := by
    intro k
    have hcont : Continuous (fun x ↦ ‖1 - logCapacityCutoff c k x‖ ^ 2) :=
      ((continuous_const.sub (contDiff_logCapacityCutoff c k).continuous).norm).pow 2
    have hint_cb : IntegrableOn (fun x ↦ ‖1 - logCapacityCutoff c k x‖ ^ 2)
        (Metric.closedBall c (Real.exp (-Real.exp (k : ℝ)))) volume :=
      hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hset_eq : ∫ x, ‖1 - logCapacityCutoff c k x‖ ^ 2 =
        ∫ x in Metric.closedBall c (Real.exp (-Real.exp (k : ℝ))),
          ‖1 - logCapacityCutoff c k x‖ ^ 2 := by
      rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
      congr 1
      funext x
      by_cases hx : x ∈ Metric.closedBall c (Real.exp (-Real.exp (k : ℝ)))
      · simp [hx]
      · have hx1 : logCapacityCutoff c k x = 1 :=
          logCapacityCutoff_eq_one_of_notMem_ball k fun hb ↦ hx (Metric.ball_subset_closedBall hb)
        simp [hx, hx1]
    rw [hset_eq]
    have hmono : ∫ x in Metric.closedBall c (Real.exp (-Real.exp (k : ℝ))),
        ‖1 - logCapacityCutoff c k x‖ ^ 2 ≤
        ∫ _ in Metric.closedBall c (Real.exp (-Real.exp (k : ℝ))), (1 : ℝ) := by
      refine setIntegral_mono_on hint_cb
        (integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne)
        Metric.isClosed_closedBall.measurableSet fun x _ ↦ ?_
      obtain ⟨h0, h1⟩ := logCapacityCutoff_mem_Icc c k x
      rw [Real.norm_of_nonneg (sub_nonneg.2 h1)]
      nlinarith
    refine hmono.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal Real.pi_pos.le]
  have hlim_rhs : Filter.Tendsto (fun k : ℕ ↦ Real.exp (-Real.exp (k : ℝ)) ^ 2 * Real.pi)
      Filter.atTop (𝓝 0) := by
    have h_exp_top : Filter.Tendsto (fun k : ℕ ↦ Real.exp (k : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
    have h_neg : Filter.Tendsto (fun k : ℕ ↦ Real.exp (-Real.exp (k : ℝ))) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h_exp_top
    simpa using (h_neg.pow 2).mul_const Real.pi
  exact squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle hlim_rhs

private lemma setIntegral_radial_annulus_inv_sq_log_sq
    (c : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ∫ x in Metric.ball c (Real.exp (-Real.exp (k : ℝ))),
        (‖x - c‖ ^ 2 * Real.log (‖x - c‖⁻¹) ^ 2)⁻¹ =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ *
        Real.exp (-(k : ℝ)) := by
  have h := (integrableOn_inv_norm_sq_mul_log_rpow_ball c (Real.exp_pos _)
    (exp_neg_exp_lt_one k) (by norm_num : (1 : ℝ) < 2)).2
  have hval : (2 - 1 : ℝ)⁻¹ * Real.log ((Real.exp (-Real.exp (k : ℝ)))⁻¹) ^ (1 - (2 : ℝ)) =
      Real.exp (-(k : ℝ)) := by
    rw [Real.exp_neg, inv_inv, Real.log_exp]
    norm_num [Real.rpow_neg_one, Real.exp_neg]
  rw [hval] at h
  refine Eq.trans ?_ h
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
  norm_cast

/-- `∫ ‖fderiv ℝ (logCapacityCutoff c k) x‖ ^ 2` tends to `0` as `k → ∞`. -/
theorem tendsto_lintegral_fderiv_logCapacityCutoff (c : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (fun k ↦ ∫ x, ‖fderiv ℝ (logCapacityCutoff c k) x‖ ^ 2) Filter.atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := exists_smoothTransition_deriv_bound
  let S : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ
  have hle : ∀ k : ℕ, ∫ x, ‖fderiv ℝ (logCapacityCutoff c k) x‖ ^ 2 ≤
      M ^ 2 * (S * Real.exp (-(k : ℝ))) := by
    intro k
    have hcont : Continuous (fun x ↦ ‖fderiv ℝ (logCapacityCutoff c k) x‖ ^ 2) :=
      (((contDiff_logCapacityCutoff c k).continuous_fderiv (by simp)).norm).pow 2
    let rk : ℝ := Real.exp (-Real.exp (k : ℝ))
    have hint_cb : IntegrableOn (fun x ↦ ‖fderiv ℝ (logCapacityCutoff c k) x‖ ^ 2)
        (Metric.closedBall c rk) volume :=
      hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hset_eq : ∫ x, ‖fderiv ℝ (logCapacityCutoff c k) x‖ ^ 2 =
        ∫ x in Metric.ball c rk, ‖fderiv ℝ (logCapacityCutoff c k) x‖ ^ 2 := by
      have hsph : (volume : Measure (EuclideanSpace ℝ (Fin 2))) (Metric.sphere c rk) = 0 :=
        MeasureTheory.Measure.addHaar_sphere volume c rk
      have hae : (Metric.closedBall c rk : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume]
          Metric.ball c rk := by
        rw [ae_eq_set]
        exact ⟨by rwa [Metric.closedBall_sdiff_ball],
          by rw [Set.sdiff_eq_empty.2 Metric.ball_subset_closedBall, measure_empty]⟩
      have hcb_int : ∫ x, (Metric.closedBall c rk).indicator
          (fun y ↦ ‖fderiv ℝ (logCapacityCutoff c k) y‖ ^ 2) x =
          ∫ x in Metric.closedBall c rk, ‖fderiv ℝ (logCapacityCutoff c k) x‖ ^ 2 :=
        integral_indicator Metric.isClosed_closedBall.measurableSet
      have heq_fn : (fun x ↦ ‖fderiv ℝ (logCapacityCutoff c k) x‖ ^ 2) =
          (Metric.closedBall c rk).indicator
            (fun y ↦ ‖fderiv ℝ (logCapacityCutoff c k) y‖ ^ 2) := by
        funext x
        by_cases hx : x ∈ Metric.closedBall c rk
        · simp [hx]
        · simp [hx, fderiv_logCapacityCutoff_eq_zero_of_notMem_closedBall k hx]
      rw [← heq_fn] at hcb_int
      rw [hcb_int, setIntegral_congr_set hae]
    rw [hset_eq]
    obtain ⟨hint_rad, _⟩ := integrableOn_inv_norm_sq_mul_log_rpow_ball c
      (Real.exp_pos _) (exp_neg_exp_lt_one k) (by norm_num : (1 : ℝ) < 2)
    have hint_ball : IntegrableOn (fun x ↦ ‖fderiv ℝ (logCapacityCutoff c k) x‖ ^ 2)
        (Metric.ball c rk) volume :=
      hint_cb.mono_set Metric.ball_subset_closedBall
    have hint_rhs : IntegrableOn
        (fun x ↦ M ^ 2 * (‖x - c‖ ^ 2 * Real.log (‖x - c‖⁻¹) ^ 2)⁻¹)
        (Metric.ball c rk) volume := by
      have hc : Integrable (fun x ↦ M ^ 2 * (‖x - c‖ ^ 2 * Real.log (‖x - c‖⁻¹) ^ (2 : ℝ))⁻¹)
          (volume.restrict (Metric.ball c rk)) := hint_rad.const_mul (M ^ 2)
      refine hc.congr ?_
      filter_upwards with x
      norm_cast
    have hmono : ∫ x in Metric.ball c rk, ‖fderiv ℝ (logCapacityCutoff c k) x‖ ^ 2 ≤
        ∫ x in Metric.ball c rk,
          M ^ 2 * (‖x - c‖ ^ 2 * Real.log (‖x - c‖⁻¹) ^ 2)⁻¹ := by
      refine setIntegral_mono_on hint_ball hint_rhs Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
      by_cases hx_in : x ∈ Metric.ball c (Real.exp (-Real.exp ((k : ℝ) + 1)))
      · rw [fderiv_logCapacityCutoff_eq_zero_of_mem_ball k hx_in, norm_zero, sq, mul_zero]
        exact mul_nonneg (sq_nonneg _) (inv_nonneg.2 (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      · have hle_ann : ‖fderiv ℝ (logCapacityCutoff c k) x‖ ≤
            M * (‖x - c‖ * Real.log (‖x - c‖⁻¹))⁻¹ :=
          norm_fderiv_logCapacityCutoff_annulus_le k hM ⟨Metric.ball_subset_closedBall hx, hx_in⟩
        calc ‖fderiv ℝ (logCapacityCutoff c k) x‖ ^ 2
            ≤ (M * (‖x - c‖ * Real.log (‖x - c‖⁻¹))⁻¹) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle_ann 2
          _ = M ^ 2 * (‖x - c‖ ^ 2 * Real.log (‖x - c‖⁻¹) ^ 2)⁻¹ := by
              rw [mul_pow, inv_pow, mul_pow]
    refine hmono.trans_eq ?_
    rw [integral_const_mul]
    exact congrArg (M ^ 2 * ·) (setIntegral_radial_annulus_inv_sq_log_sq c k)
  have hlim_rhs : Filter.Tendsto (fun k : ℕ ↦ M ^ 2 * (S * Real.exp (-(k : ℝ))))
      Filter.atTop (𝓝 0) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ))) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using (h0.const_mul S).const_mul (M ^ 2)
  exact squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle hlim_rhs

/-! ### Finite-pole product capacity cutoff `multiPoleCutoff` -/

/-- Smooth multi-pole capacity cutoff removing the finite pole set `{p 0, ..., p (N - 1)}`:
`multiPoleCutoff p N k x = ∏ i ∈ Finset.range N, logCapacityCutoff (p i) k x`. -/
def multiPoleCutoff (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∏ i ∈ Finset.range N, logCapacityCutoff (p i) k x

/-- Explicit finite-product formula for `multiPoleCutoff`. -/
theorem multiPoleCutoff_def (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    multiPoleCutoff p N k x = ∏ i ∈ Finset.range N, logCapacityCutoff (p i) k x := by
  rfl

@[simp, grind =]
theorem multiPoleCutoff_zero (p : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    multiPoleCutoff p 0 k x = 1 := by
  simp [multiPoleCutoff_def]

/-- Inductive product step for `multiPoleCutoff`. -/
theorem multiPoleCutoff_succ (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    multiPoleCutoff p (N + 1) k x =
      multiPoleCutoff p N k x * logCapacityCutoff (p N) k x := by
  rw [multiPoleCutoff_def, multiPoleCutoff_def, Finset.prod_range_succ]

/-- `multiPoleCutoff p N k` is `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_multiPoleCutoff (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N k : ℕ) :
    ContDiff ℝ ∞ (multiPoleCutoff p N k) := by
  induction N with
  | zero =>
      have h0 : multiPoleCutoff p 0 k = fun _ ↦ (1 : ℝ) := funext (multiPoleCutoff_zero p k)
      rw [h0]
      exact contDiff_const
  | succ m ih =>
      have hsucc : multiPoleCutoff p (m + 1) k =
          fun y ↦ multiPoleCutoff p m k y * logCapacityCutoff (p m) k y :=
        funext (multiPoleCutoff_succ p m k)
      rw [hsucc]
      exact ih.mul (contDiff_logCapacityCutoff (p m) k)

/-- `multiPoleCutoff p N k` takes values in `[0, 1]`. -/
theorem multiPoleCutoff_mem_Icc (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ multiPoleCutoff p N k x ∧ multiPoleCutoff p N k x ≤ 1 := by
  rw [multiPoleCutoff_def]
  refine ⟨Finset.prod_nonneg fun i _ ↦ (logCapacityCutoff_mem_Icc (p i) k x).1, ?_⟩
  exact Finset.prod_le_one₀ (fun i _ ↦ (logCapacityCutoff_mem_Icc (p i) k x).1)
    fun i _ ↦ (logCapacityCutoff_mem_Icc (p i) k x).2

/-- On the union of inner closed balls around `p i` (`i < N`), `multiPoleCutoff p N k` vanishes. -/
theorem multiPoleCutoff_eq_zero_of_mem_closedBall {p : ℕ → EuclideanSpace ℝ (Fin 2)}
    {N k i : ℕ} (hi : i < N) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (p i) (Real.exp (-Real.exp ((k : ℝ) + 1)))) :
    multiPoleCutoff p N k x = 0 := by
  rw [multiPoleCutoff_def]
  exact Finset.prod_eq_zero (Finset.mem_range.2 hi)
    (logCapacityCutoff_eq_zero_of_mem_closedBall k hx)

/-- `tsupport (multiPoleCutoff p N k)` is disjoint from `(Finset.range N).image p`. -/
theorem tsupport_multiPoleCutoff_disjoint (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N k : ℕ) :
    Disjoint (tsupport (multiPoleCutoff p N k))
      ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [Set.disjoint_left]
  intro x hx hmem
  rcases Finset.mem_image.1 (Finset.mem_coe.1 hmem) with ⟨i, hi, rfl⟩
  have hzero : multiPoleCutoff p N k =ᶠ[𝓝 (p i)] fun _ ↦ 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (Real.exp_pos _))] with y hy
    exact multiPoleCutoff_eq_zero_of_mem_closedBall (Finset.mem_range.1 hi)
      (Metric.ball_subset_closedBall hy)
  exact notMem_tsupport_iff_eventuallyEq.2 hzero hx

private lemma norm_one_sub_multiPoleCutoff_sq_le (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖1 - multiPoleCutoff p N k x‖ ^ 2 ≤
      (N : ℝ) * ∑ i ∈ Finset.range N, ‖1 - logCapacityCutoff (p i) k x‖ ^ 2 := by
  have hdiff : ∀ n : ℕ,
      |1 - multiPoleCutoff p n k x| ≤ ∑ i ∈ Finset.range n, |1 - logCapacityCutoff (p i) k x| := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
        have hm0 : 0 ≤ multiPoleCutoff p m k x := (multiPoleCutoff_mem_Icc p m k x).1
        have hm1 : multiPoleCutoff p m k x ≤ 1 := (multiPoleCutoff_mem_Icc p m k x).2
        have hc0 : 0 ≤ logCapacityCutoff (p m) k x := (logCapacityCutoff_mem_Icc (p m) k x).1
        have hc1 : logCapacityCutoff (p m) k x ≤ 1 := (logCapacityCutoff_mem_Icc (p m) k x).2
        rw [Finset.sum_range_succ, multiPoleCutoff_succ]
        have hid : 1 - multiPoleCutoff p m k x * logCapacityCutoff (p m) k x =
            (1 - multiPoleCutoff p m k x) +
              multiPoleCutoff p m k x * (1 - logCapacityCutoff (p m) k x) := by ring
        rw [hid, abs_of_nonneg (add_nonneg (sub_nonneg.2 hm1) (mul_nonneg hm0 (sub_nonneg.2 hc1))),
          abs_of_nonneg (sub_nonneg.2 hc1)]
        rw [abs_of_nonneg (sub_nonneg.2 hm1)] at ih
        nlinarith
  have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.range N)
    (f := fun i ↦ ‖1 - logCapacityCutoff (p i) k x‖)
  simp only [Finset.card_range, Real.norm_eq_abs, sq_abs] at hsq ⊢
  calc (1 - multiPoleCutoff p N k x) ^ 2
      = |1 - multiPoleCutoff p N k x| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ i ∈ Finset.range N, |1 - logCapacityCutoff (p i) k x|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hdiff N) 2
    _ ≤ (N : ℝ) * ∑ i ∈ Finset.range N, (1 - logCapacityCutoff (p i) k x) ^ 2 := by
        simpa only [sq_abs] using hsq

private lemma norm_fderiv_multiPoleCutoff_sq_le (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (multiPoleCutoff p N k) x‖ ^ 2 ≤
      (N : ℝ) * ∑ i ∈ Finset.range N, ‖fderiv ℝ (logCapacityCutoff (p i) k) x‖ ^ 2 := by
  have hfderiv : ‖fderiv ℝ (multiPoleCutoff p N k) x‖ ≤
      ∑ i ∈ Finset.range N, ‖fderiv ℝ (logCapacityCutoff (p i) k) x‖ := by
    induction N with
    | zero =>
        have h0 : multiPoleCutoff p 0 k = fun _ ↦ 1 := funext (multiPoleCutoff_zero p k)
        simp [h0, fderiv_const_apply]
    | succ m ih =>
        have hsucc : multiPoleCutoff p (m + 1) k =
            fun y ↦ multiPoleCutoff p m k y * logCapacityCutoff (p m) k y :=
          funext (multiPoleCutoff_succ p m k)
        have hdm : DifferentiableAt ℝ (multiPoleCutoff p m k) x :=
          (contDiff_multiPoleCutoff p m k).differentiable (by simp) x
        have hdc : DifferentiableAt ℝ (logCapacityCutoff (p m) k) x :=
          (contDiff_logCapacityCutoff (p m) k).differentiable (by simp) x
        rw [hsucc, Finset.sum_range_succ, fderiv_fun_mul hdm hdc]
        have hm := multiPoleCutoff_mem_Icc p m k x
        have hc := logCapacityCutoff_mem_Icc (p m) k x
        have htri : ‖multiPoleCutoff p m k x • fderiv ℝ (logCapacityCutoff (p m) k) x +
            logCapacityCutoff (p m) k x • fderiv ℝ (multiPoleCutoff p m k) x‖ ≤
            ‖multiPoleCutoff p m k x • fderiv ℝ (logCapacityCutoff (p m) k) x‖ +
              ‖logCapacityCutoff (p m) k x • fderiv ℝ (multiPoleCutoff p m k) x‖ :=
          norm_add_le _ _
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hm.1, Real.norm_of_nonneg hc.1] at htri
        have hle1 : multiPoleCutoff p m k x * ‖fderiv ℝ (logCapacityCutoff (p m) k) x‖ ≤
            ‖fderiv ℝ (logCapacityCutoff (p m) k) x‖ :=
          mul_le_of_le_one_left (norm_nonneg _) hm.2
        have hle2 : logCapacityCutoff (p m) k x * ‖fderiv ℝ (multiPoleCutoff p m k) x‖ ≤
            ‖fderiv ℝ (multiPoleCutoff p m k) x‖ :=
          mul_le_of_le_one_left (norm_nonneg _) hc.2
        linarith
  have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.range N)
    (f := fun i ↦ ‖fderiv ℝ (logCapacityCutoff (p i) k) x‖)
  simp only [Finset.card_range] at hsq
  exact (pow_le_pow_left₀ (norm_nonneg _) hfderiv 2).trans hsq

/-- `∫ ‖1 - multiPoleCutoff p N k x‖ ^ 2` tends to `0` as `k → ∞`. -/
theorem tendsto_lintegral_one_sub_multiPoleCutoff
    (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) :
    Filter.Tendsto (fun k ↦ ∫ x, ‖1 - multiPoleCutoff p N k x‖ ^ 2) Filter.atTop (𝓝 0) := by
  have hint_each : ∀ i k, Integrable (fun x ↦ ‖1 - logCapacityCutoff (p i) k x‖ ^ 2) volume := by
    intro i k
    have hcont : Continuous (fun x ↦ ‖1 - logCapacityCutoff (p i) k x‖ ^ 2) :=
      ((continuous_const.sub (contDiff_logCapacityCutoff (p i) k).continuous).norm).pow 2
    have heq : (fun x ↦ ‖1 - logCapacityCutoff (p i) k x‖ ^ 2) =
        (Metric.closedBall (p i) (Real.exp (-Real.exp (k : ℝ)))).indicator
          (fun x ↦ ‖1 - logCapacityCutoff (p i) k x‖ ^ 2) := by
      funext x
      by_cases hx : x ∈ Metric.closedBall (p i) (Real.exp (-Real.exp (k : ℝ)))
      · simp [hx]
      · have hx1 : logCapacityCutoff (p i) k x = 1 :=
          logCapacityCutoff_eq_one_of_notMem_ball k fun hb ↦ hx (Metric.ball_subset_closedBall hb)
        simp [hx, hx1]
    rw [heq, integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hint_lhs : ∀ k, Integrable (fun x ↦ ‖1 - multiPoleCutoff p N k x‖ ^ 2) volume := by
    intro k
    have hcont : Continuous (fun x ↦ ‖1 - multiPoleCutoff p N k x‖ ^ 2) :=
      ((continuous_const.sub (contDiff_multiPoleCutoff p N k).continuous).norm).pow 2
    have hint_sum : Integrable
        (fun x ↦ (N : ℝ) * ∑ i ∈ Finset.range N, ‖1 - logCapacityCutoff (p i) k x‖ ^ 2)
        volume :=
      (integrable_finsetSum _ fun i _ ↦ hint_each i k).const_mul _
    refine hint_sum.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_one_sub_multiPoleCutoff_sq_le p N k x
  have hle : ∀ k, ∫ x, ‖1 - multiPoleCutoff p N k x‖ ^ 2 ≤
      (N : ℝ) * ∑ i ∈ Finset.range N, ∫ x, ‖1 - logCapacityCutoff (p i) k x‖ ^ 2 := by
    intro k
    have hint_sum : Integrable
        (fun x ↦ (N : ℝ) * ∑ i ∈ Finset.range N, ‖1 - logCapacityCutoff (p i) k x‖ ^ 2)
        volume :=
      (integrable_finsetSum _ fun i _ ↦ hint_each i k).const_mul _
    refine (integral_mono (hint_lhs k) hint_sum
      (norm_one_sub_multiPoleCutoff_sq_le p N k)).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_each i k]
  have hlim_rhs : Filter.Tendsto
      (fun k ↦ (N : ℝ) * ∑ i ∈ Finset.range N, ∫ x, ‖1 - logCapacityCutoff (p i) k x‖ ^ 2)
      Filter.atTop (𝓝 0) := by
    have hsum : Filter.Tendsto
        (fun k ↦ ∑ i ∈ Finset.range N, ∫ x, ‖1 - logCapacityCutoff (p i) k x‖ ^ 2)
        Filter.atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range N) fun i _ ↦
        tendsto_lintegral_one_sub_logCapacityCutoff (p i)
    simpa using hsum.const_mul (N : ℝ)
  exact squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle hlim_rhs

/-- `∫ ‖fderiv ℝ (multiPoleCutoff p N k) x‖ ^ 2` tends to `0` as `k → ∞`. -/
theorem tendsto_lintegral_fderiv_multiPoleCutoff
    (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) :
    Filter.Tendsto (fun k ↦ ∫ x, ‖fderiv ℝ (multiPoleCutoff p N k) x‖ ^ 2) Filter.atTop (𝓝 0) := by
  have hint_each : ∀ i k, Integrable (fun x ↦ ‖fderiv ℝ (logCapacityCutoff (p i) k) x‖ ^ 2)
      volume := by
    intro i k
    have hcont : Continuous (fun x ↦ ‖fderiv ℝ (logCapacityCutoff (p i) k) x‖ ^ 2) :=
      (((contDiff_logCapacityCutoff (p i) k).continuous_fderiv (by simp)).norm).pow 2
    have heq : (fun x ↦ ‖fderiv ℝ (logCapacityCutoff (p i) k) x‖ ^ 2) =
        (Metric.closedBall (p i) (Real.exp (-Real.exp (k : ℝ)))).indicator
          (fun x ↦ ‖fderiv ℝ (logCapacityCutoff (p i) k) x‖ ^ 2) := by
      funext x
      by_cases hx : x ∈ Metric.closedBall (p i) (Real.exp (-Real.exp (k : ℝ)))
      · simp [hx]
      · simp [hx, fderiv_logCapacityCutoff_eq_zero_of_notMem_closedBall k hx]
    rw [heq, integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hint_lhs : ∀ k, Integrable (fun x ↦ ‖fderiv ℝ (multiPoleCutoff p N k) x‖ ^ 2) volume := by
    intro k
    have hcont : Continuous (fun x ↦ ‖fderiv ℝ (multiPoleCutoff p N k) x‖ ^ 2) :=
      (((contDiff_multiPoleCutoff p N k).continuous_fderiv (by simp)).norm).pow 2
    have hint_sum : Integrable
        (fun x ↦ (N : ℝ) * ∑ i ∈ Finset.range N, ‖fderiv ℝ (logCapacityCutoff (p i) k) x‖ ^ 2)
        volume :=
      (integrable_finsetSum _ fun i _ ↦ hint_each i k).const_mul _
    refine hint_sum.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_fderiv_multiPoleCutoff_sq_le p N k x
  have hle : ∀ k, ∫ x, ‖fderiv ℝ (multiPoleCutoff p N k) x‖ ^ 2 ≤
      (N : ℝ) * ∑ i ∈ Finset.range N, ∫ x, ‖fderiv ℝ (logCapacityCutoff (p i) k) x‖ ^ 2 := by
    intro k
    have hint_sum : Integrable
        (fun x ↦ (N : ℝ) * ∑ i ∈ Finset.range N, ‖fderiv ℝ (logCapacityCutoff (p i) k) x‖ ^ 2)
        volume :=
      (integrable_finsetSum _ fun i _ ↦ hint_each i k).const_mul _
    refine (integral_mono (hint_lhs k) hint_sum
      (norm_fderiv_multiPoleCutoff_sq_le p N k)).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_each i k]
  have hlim_rhs : Filter.Tendsto
      (fun k ↦ (N : ℝ) * ∑ i ∈ Finset.range N, ∫ x, ‖fderiv ℝ (logCapacityCutoff (p i) k) x‖ ^ 2)
      Filter.atTop (𝓝 0) := by
    have hsum : Filter.Tendsto
        (fun k ↦ ∑ i ∈ Finset.range N, ∫ x, ‖fderiv ℝ (logCapacityCutoff (p i) k) x‖ ^ 2)
        Filter.atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range N) fun i _ ↦
        tendsto_lintegral_fderiv_logCapacityCutoff (p i)
    simpa using hsum.const_mul (N : ℝ)
  exact squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle hlim_rhs

end Papers.arxiv_2402_09224
