module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Xie, Zhiyuan Li, "Implicit Bias of
   AdamW: $\ell_\infty$ Norm Constrained Optimization", arXiv:2404.04454 (v1),
   https://arxiv.org/abs/2404.04454v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04454.Preliminaries
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# KKT Convergence of Normalized Steepest Descent with Weight Decay

This module formalizes the norm-ball KKT characterization, convex optimality of KKT points,
weighted-average convergence helpers, and convergence of limit points of normalized steepest
descent with decoupled weight decay (`NSD-WD`) to norm-ball KKT points from Xie and Li
(`arXiv:2404.04454v1`), over arbitrary real normed spaces `E` using only standard Lean axioms.

## Main declarations

* `mem_subdifferential_smul_norm_iff`: subdifferential characterization of `z ↦ s * ‖z‖` for
  `0 ≤ s`.
* `IsNormBallKKT`, `isNormBallKKT_def`, `isNormBallKKT_iff_norm_le`: KKT condition for the
  constrained optimization problem `min_{‖x‖ ≤ λ⁻¹} L x`.
* `IsNormBallKKT.isMinOn_of_convexOn`: every KKT point of a convex objective `L` is a global
  minimizer on `Metric.closedBall 0 λ⁻¹`.
* `isNormBallKKT_iff`: alternative KKT characterization `‖x‖ ≤ λ⁻¹ ∧ fderiv ℝ L x (-λ • x) =
  ‖fderiv ℝ L x‖` for `0 < λ`.
* `tendsto_weightedAvg_of_tendsto`, `tendsto_weightedAvg_of_wd_recurrence`: weighted Cesàro limit
  theorems for divergent nonnegative step-size schedules.
* `nsdWd_tendsto_weightedAvg`, `nsdWd_fderiv_apply_neg_smul_eq_norm`,
  `nsdWd_norm_neg_smul_le_one`, `nsdWd_weightedAvg_kkt_properties`: weighted-average convergence
  properties for `NSD-WD`.
* `isNormBallKKT_of_tendsto_isNsdWdSeq`, `isMinOn_of_tendsto_isNsdWdSeq_of_convexOn`: main
  non-convex KKT theorem and convex constrained-optimality corollary for `NSD-WD`.

## Source correspondence

* `IsNormBallKKT`, `IsNormBallKKT.isMinOn_of_convexOn`: `sections/warm_up.tex`, §3.2
  (`defi:KKT_points`, lines 65–69).
* `isNormBallKKT_iff`: `sections/warm_up.tex`, §3.2 (`lem:alternative_KKT`, lines 79–81).
* `nsdWd_weightedAvg_kkt_properties`: `sections/warm_up.tex`, §3.2 (`lem:nsd_wd_KKT`,
  lines 90–97) and `sections/normalized_sd_wd.tex`, §A.3 (`sec:proof_nsd_wd_KKT`,
  lines 108–145).
* `isNormBallKKT_of_tendsto_isNsdWdSeq`: `sections/warm_up.tex`, §3.2 (`thm:nsd_wd_main`,
  lines 72–75).
-/

public section

namespace Papers.arxiv_2404_04454

open Set Filter Topology

section KKT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Characterization of the convex subdifferential of the scaled norm `z ↦ s * ‖z‖` for `0 ≤ s`:
`φ ∈ ∂(s ‖·‖)(x)` if and only if `‖φ‖ ≤ s` and `φ x = s * ‖x‖`. -/
theorem mem_subdifferential_smul_norm_iff {s : ℝ} (hs : 0 ≤ s) {φ : StrongDual ℝ E} {x : E} :
    φ ∈ TauCeti.subdifferential (TauCeti.strongDualPairing (E := E))
      (fun z : E ↦ ((s * ‖z‖ : ℝ) : EReal)) x ↔
      ‖φ‖ ≤ s ∧ φ x = s * ‖x‖ := by
  rcases hs.eq_or_lt with rfl | hspos
  · rw [TauCeti.mem_subdifferential_coe_iff]
    constructor
    · intro h
      have hle : ‖φ‖ ≤ 0 := by
        refine ContinuousLinearMap.opNorm_le_bound φ le_rfl fun w ↦ ?_
        have hw1 := h (x + w)
        have hw2 := h (x - w)
        rw [TauCeti.strongDualPairing_apply] at hw1 hw2
        simp only [zero_mul, zero_add, add_sub_cancel_left] at hw1
        have hsub : x - w - x = -w := by abel
        simp only [zero_mul, zero_add, hsub, map_neg] at hw2
        have hzero : φ w = 0 := by linarith
        simp [hzero]
      have hφ0 : φ = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg φ))
      simp [hφ0]
    · rintro ⟨hnorm, _⟩ z
      have hφ0 : φ = 0 := norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg φ))
      simp [hφ0]
  · have hsub :
        φ ∈ TauCeti.subdifferential (TauCeti.strongDualPairing (E := E))
          (fun z : E ↦ ((s * ‖z‖ : ℝ) : EReal)) x ↔
          s⁻¹ • φ ∈ normSubdifferential x := by
      rw [normSubdifferential_def, TauCeti.mem_subdifferential_coe_iff,
        TauCeti.mem_subdifferential_coe_iff]
      constructor
      · intro h z
        have hz := h z
        rw [TauCeti.strongDualPairing_apply] at hz ⊢
        simp only [smul_apply, smul_eq_mul]
        have hmul := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hspos.le)
        have hcancel : s⁻¹ * (s * ‖x‖ + φ (z - x)) = ‖x‖ + s⁻¹ * φ (z - x) := by
          field_simp [hspos.ne']
        have hcancelR : s⁻¹ * (s * ‖z‖) = ‖z‖ := by
          field_simp [hspos.ne']
        linarith [hcancel, hcancelR]
      · intro h z
        have hz := h z
        rw [TauCeti.strongDualPairing_apply] at hz ⊢
        simp only [smul_apply, smul_eq_mul] at hz
        have hmul := mul_le_mul_of_nonneg_left hz hspos.le
        have hcancel : s * (‖x‖ + s⁻¹ * φ (z - x)) = s * ‖x‖ + φ (z - x) := by
          field_simp [hspos.ne']
        linarith [hcancel]
    rw [hsub, mem_normSubdifferential_iff]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hspos.le), smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨hnorm, heq⟩
      have h1 : ‖φ‖ ≤ s := by
        have hmul := mul_le_mul_of_nonneg_left hnorm hspos.le
        have hcancel : s * (s⁻¹ * ‖φ‖) = ‖φ‖ := by field_simp [hspos.ne']
        linarith [hcancel]
      have h2 : φ x = s * ‖x‖ := by
        have hmul := congrArg (s * ·) heq
        have hcancel : s * (s⁻¹ * φ x) = φ x := by field_simp [hspos.ne']
        linarith [hcancel]
      exact ⟨h1, h2⟩
    · rintro ⟨hnorm, heq⟩
      refine ⟨?_, ?_⟩
      · have hmul := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hspos.le)
        have hcancel : s⁻¹ * s = 1 := inv_mul_cancel₀ hspos.ne'
        linarith [hcancel]
      · rw [heq]
        field_simp [hspos.ne']

/-- `x : E` is a KKT point of the norm-constrained problem `min_{‖z‖ ≤ lam⁻¹} L z` if there exists
a nonnegative dual multiplier `s` satisfying primal feasibility `‖x‖ ≤ lam⁻¹`, stationarity
`-(fderiv ℝ L x) ∈ ∂(s ‖·‖)(x)`, and complementary slackness `s * (‖x‖ - lam⁻¹) = 0`. -/
def IsNormBallKKT (L : E → ℝ) (lam : ℝ) (x : E) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ ‖x‖ ≤ lam⁻¹ ∧
    -(fderiv ℝ L x) ∈ TauCeti.subdifferential (TauCeti.strongDualPairing (E := E))
      (fun z : E ↦ ((s * ‖z‖ : ℝ) : EReal)) x ∧
    s * (‖x‖ - lam⁻¹) = 0

/-- Defining formula for `IsNormBallKKT`. -/
theorem isNormBallKKT_def (L : E → ℝ) (lam : ℝ) (x : E) :
    IsNormBallKKT L lam x ↔
      ∃ s : ℝ, 0 ≤ s ∧ ‖x‖ ≤ lam⁻¹ ∧
        -(fderiv ℝ L x) ∈ TauCeti.subdifferential (TauCeti.strongDualPairing (E := E))
          (fun z : E ↦ ((s * ‖z‖ : ℝ) : EReal)) x ∧
        s * (‖x‖ - lam⁻¹) = 0 :=
  Iff.rfl

/-- Norm-characterization equivalence for `IsNormBallKKT`. -/
@[simp, grind =]
theorem isNormBallKKT_iff_norm_le {L : E → ℝ} {lam : ℝ} {x : E} :
    IsNormBallKKT L lam x ↔
      ∃ s : ℝ, 0 ≤ s ∧ ‖x‖ ≤ lam⁻¹ ∧ ‖fderiv ℝ L x‖ ≤ s ∧
        -(fderiv ℝ L x) x = s * ‖x‖ ∧ s * (‖x‖ - lam⁻¹) = 0 := by
  rw [isNormBallKKT_def]
  constructor
  · rintro ⟨s, hs, hx, hsub, hcomp⟩
    rw [mem_subdifferential_smul_norm_iff hs, norm_neg, neg_apply] at hsub
    exact ⟨s, hs, hx, hsub.1, hsub.2, hcomp⟩
  · rintro ⟨s, hs, hx, hnorm, heq, hcomp⟩
    refine ⟨s, hs, hx, ?_, hcomp⟩
    rw [mem_subdifferential_smul_norm_iff hs, norm_neg, neg_apply]
    exact ⟨hnorm, heq⟩

/-- Pointwise tangent lower bound for a convex function differentiable at `x`. -/
private theorem fderiv_apply_sub_le_of_convexOn {L : E → ℝ} {x y : E}
    (hconv : ConvexOn ℝ univ L) (hdiff : DifferentiableAt ℝ L x) :
    L x + fderiv ℝ L x (y - x) ≤ L y := by
  let g : ℝ → ℝ := fun t ↦ L (x + t • (y - x))
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hfx : HasFDerivAt L (fderiv ℝ L x) (x + (0 : ℝ) • (y - x)) := by
    simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
  have hgderiv : HasDerivAt g (fderiv ℝ L x (y - x)) 0 :=
    hfx.comp_hasDerivAt (0 : ℝ) hpath
  have hslope : Tendsto (slope g 0) (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ L x (y - x))) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hgderiv).2
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope g 0 t ≤ L y - L x := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht1 ht0
    change 0 < t at ht0
    change t < 1 at ht1
    have hpt : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hconv_t : L ((1 - t) • x + t • y) ≤ (1 - t) * L x + t * L y :=
      hconv.2 (mem_univ x) (mem_univ y) (by linarith) ht0.le (by ring)
    rw [slope_def_field, sub_zero]
    have hg0 : g 0 = L x := by simp [g]
    have hgt : g t = L ((1 - t) • x + t • y) := by simp [g, hpt]
    rw [hg0, hgt, div_le_iff₀ ht0]
    linarith
  linarith [le_of_tendsto hslope hev]

/-- Every KKT point of a globally convex function `L : E → ℝ` differentiable at `x` is a
constrained minimizer of `L` on the closed ball `Metric.closedBall 0 lam⁻¹`. -/
theorem IsNormBallKKT.isMinOn_of_convexOn {L : E → ℝ} {lam : ℝ} {x : E}
    (hKKT : IsNormBallKKT L lam x) (hconv : ConvexOn ℝ univ L)
    (hdiff : DifferentiableAt ℝ L x) :
    IsMinOn L (Metric.closedBall 0 lam⁻¹) x := by
  rw [isNormBallKKT_def] at hKKT
  obtain ⟨s, hs, _, hsub, hcomp⟩ := hKKT
  rw [TauCeti.mem_subdifferential_coe_iff] at hsub
  intro y hy
  have hy_norm : ‖y‖ ≤ lam⁻¹ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have htan : L x + fderiv ℝ L x (y - x) ≤ L y :=
    fderiv_apply_sub_le_of_convexOn hconv hdiff
  have hnorm_sub := hsub y
  rw [TauCeti.strongDualPairing_apply, neg_apply] at hnorm_sub
  have hcomp' : s * ‖x‖ - s * lam⁻¹ = 0 := by linarith [hcomp]
  have hslack : s * ‖y‖ - s * lam⁻¹ ≤ 0 := by
    have hmul : s * (‖y‖ - lam⁻¹) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hy_norm)
    linarith [hmul]
  change L x ≤ L y
  linarith

/-- Alternative characterization of KKT points for `0 < lam`:
`IsNormBallKKT L lam x ↔ ‖x‖ ≤ lam⁻¹ ∧ fderiv ℝ L x (-lam • x) = ‖fderiv ℝ L x‖`. -/
theorem isNormBallKKT_iff {L : E → ℝ} {lam : ℝ} (hlam : 0 < lam) {x : E} :
    IsNormBallKKT L lam x ↔
      ‖x‖ ≤ lam⁻¹ ∧ fderiv ℝ L x (-lam • x) = ‖fderiv ℝ L x‖ := by
  rw [isNormBallKKT_iff_norm_le]
  constructor
  · rintro ⟨s, hs, hx, hnorm, heq, hcomp⟩
    refine ⟨hx, ?_⟩
    have hval : fderiv ℝ L x (-lam • x) = s * (lam * ‖x‖) := by
      rw [neg_smul, map_neg, map_smul, smul_eq_mul]
      calc
        -(lam * fderiv ℝ L x x) = lam * (-(fderiv ℝ L x x)) := by ring
        _ = lam * (s * ‖x‖) := by rw [heq]
        _ = s * (lam * ‖x‖) := by ring
    rcases mul_eq_zero.mp hcomp with rfl | hbd
    · have hφ0 : ‖fderiv ℝ L x‖ = 0 := le_antisymm hnorm (norm_nonneg _)
      rw [hval, hφ0, zero_mul]
    · have hnorm_x : ‖x‖ = lam⁻¹ := sub_eq_zero.mp hbd
      have hlamx : lam * ‖x‖ = 1 := by rw [hnorm_x, mul_inv_cancel₀ hlam.ne']
      rw [hval, hlamx, mul_one]
      have hs_le : s ≤ ‖fderiv ℝ L x‖ := by
        calc
          s = fderiv ℝ L x (-lam • x) := by rw [hval, hlamx, mul_one]
          _ ≤ |fderiv ℝ L x (-lam • x)| := le_abs_self _
          _ = ‖fderiv ℝ L x (-lam • x)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ L x‖ * ‖-lam • x‖ := (fderiv ℝ L x).le_opNorm (-lam • x)
          _ = ‖fderiv ℝ L x‖ := by
            rw [norm_smul, norm_neg, Real.norm_of_nonneg hlam.le, hlamx, mul_one]
      exact le_antisymm hs_le hnorm
  · rintro ⟨hx, heq⟩
    refine ⟨‖fderiv ℝ L x‖, norm_nonneg _, hx, le_rfl, ?_, ?_⟩
    · by_cases hφ : fderiv ℝ L x = 0
      · simp [hφ]
      · have hφ_pos : 0 < ‖fderiv ℝ L x‖ := norm_pos_iff.mpr hφ
        have hle_mul : ‖fderiv ℝ L x‖ * 1 ≤ ‖fderiv ℝ L x‖ * (lam * ‖x‖) := by
          calc
            ‖fderiv ℝ L x‖ * 1 = fderiv ℝ L x (-lam • x) := by rw [mul_one, heq]
            _ ≤ |fderiv ℝ L x (-lam • x)| := le_abs_self _
            _ = ‖fderiv ℝ L x (-lam • x)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ L x‖ * ‖-lam • x‖ := (fderiv ℝ L x).le_opNorm (-lam • x)
            _ = ‖fderiv ℝ L x‖ * (lam * ‖x‖) := by
              rw [norm_smul, norm_neg, Real.norm_of_nonneg hlam.le]
        have h1 : 1 ≤ lam * ‖x‖ := le_of_mul_le_mul_left hle_mul hφ_pos
        have hge : lam⁻¹ ≤ ‖x‖ := (inv_le_iff_one_le_mul₀ hlam).mpr (by linarith)
        have hnorm_x : ‖x‖ = lam⁻¹ := le_antisymm hx hge
        have hneg : -(fderiv ℝ L x x) = lam⁻¹ * fderiv ℝ L x (-lam • x) := by
          rw [neg_smul, map_neg, map_smul, smul_eq_mul]
          field_simp [hlam.ne']
        rw [hneg, heq, hnorm_x, mul_comm]
    · by_cases hφ : fderiv ℝ L x = 0
      · simp [hφ]
      · have hφ_pos : 0 < ‖fderiv ℝ L x‖ := norm_pos_iff.mpr hφ
        have hle_mul : ‖fderiv ℝ L x‖ * 1 ≤ ‖fderiv ℝ L x‖ * (lam * ‖x‖) := by
          calc
            ‖fderiv ℝ L x‖ * 1 = fderiv ℝ L x (-lam • x) := by rw [mul_one, heq]
            _ ≤ |fderiv ℝ L x (-lam • x)| := le_abs_self _
            _ = ‖fderiv ℝ L x (-lam • x)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ L x‖ * ‖-lam • x‖ := (fderiv ℝ L x).le_opNorm (-lam • x)
            _ = ‖fderiv ℝ L x‖ * (lam * ‖x‖) := by
              rw [norm_smul, norm_neg, Real.norm_of_nonneg hlam.le]
        have h1 : 1 ≤ lam * ‖x‖ := le_of_mul_le_mul_left hle_mul hφ_pos
        have hge : lam⁻¹ ≤ ‖x‖ := (inv_le_iff_one_le_mul₀ hlam).mpr (by linarith)
        have hnorm_x : ‖x‖ = lam⁻¹ := le_antisymm hx hge
        rw [hnorm_x, sub_self, mul_zero]

end KKT

section WeightedAverage

/-- Splitting `Finset.Icc 1 T` at an index `N ≤ T` into `Icc 1 N` and `Icc (N + 1) T`. -/
private theorem sum_Icc_split {M : Type*} [AddCommMonoid M] {N T : ℕ} (hNT : N ≤ T) (f : ℕ → M) :
    ∑ t ∈ Finset.Icc 1 T, f t =
      ∑ t ∈ Finset.Icc 1 N, f t + ∑ t ∈ Finset.Icc (N + 1) T, f t := by
  have hunion : Finset.Icc 1 T = Finset.Icc 1 N ∪ Finset.Icc (N + 1) T := by
    ext t
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) T) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_Icc] at ht1 ht2
    omega
  rw [hunion, Finset.sum_union hdisj]

/-- Weighted Cesàro convergence in any real normed space: if `u t → uInf`, weights `η t ≥ 0`
for `t ≥ 1`, and `∑_{t=1}^T η t → ∞`, then the weighted average converges to `uInf`. -/
theorem tendsto_weightedAvg_of_tendsto {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℕ → F} {η : ℕ → ℝ} {uInf : F}
    (hu : Tendsto u atTop (𝓝 uInf))
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t)
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop) :
    Tendsto
      (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T, η t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, η t • u t)
      atTop (𝓝 uInf) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hu (ε / 3) (by positivity)
  let C₀ : ℝ := ‖∑ t ∈ Finset.Icc 1 N₁, η t • (u t - uInf)‖
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (tendsto_atTop.mp hη_sum (max 1 (3 * C₀ / ε + 1)))
  refine ⟨max N₁ N₂, fun T hT ↦ ?_⟩
  have hTN₁ : N₁ ≤ T := le_trans (le_max_left _ _) hT
  have hTN₂ : N₂ ≤ T := le_trans (le_max_right _ _) hT
  let S : ℝ := ∑ t ∈ Finset.Icc 1 T, η t
  have hS_ge : max 1 (3 * C₀ / ε + 1) ≤ S := hN₂ T hTN₂
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hS_ge)
  have hS_big : 3 * C₀ / ε < S := lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hS_ge)
  have hC₀_div : C₀ / S < ε / 3 := by
    rw [div_lt_iff₀ hS_pos]
    have hmul := (div_lt_iff₀ hε).mp hS_big
    linarith
  have huInf_eq : uInf = S⁻¹ • ∑ t ∈ Finset.Icc 1 T, η t • uInf := by
    rw [← Finset.sum_smul]
    change uInf = S⁻¹ • (S • uInf)
    rw [inv_smul_smul₀ hS_pos.ne']
  have hdiff : S⁻¹ • (∑ t ∈ Finset.Icc 1 T, η t • u t) - uInf =
      S⁻¹ • ∑ t ∈ Finset.Icc 1 T, η t • (u t - uInf) := by
    nth_rw 1 [huInf_eq]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [smul_sub]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le)]
  have hsplit : ‖∑ t ∈ Finset.Icc 1 T, η t • (u t - uInf)‖ ≤ C₀ + S * (ε / 3) := by
    rw [sum_Icc_split hTN₁]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    calc
      ‖∑ t ∈ Finset.Icc (N₁ + 1) T, η t • (u t - uInf)‖
          ≤ ∑ t ∈ Finset.Icc (N₁ + 1) T, ‖η t • (u t - uInf)‖ := norm_sum_le _ _
      _ = ∑ t ∈ Finset.Icc (N₁ + 1) T, η t * ‖u t - uInf‖ := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have ht1 : 1 ≤ t := by
          simp only [Finset.mem_Icc] at ht
          omega
        rw [norm_smul, Real.norm_of_nonneg (hη_nonneg t ht1)]
      _ ≤ ∑ t ∈ Finset.Icc (N₁ + 1) T, η t * (ε / 3) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        simp only [Finset.mem_Icc] at ht
        have ht1 : 1 ≤ t := by omega
        have htN₁ : N₁ ≤ t := by omega
        have hdist : ‖u t - uInf‖ < ε / 3 := by
          rw [← dist_eq_norm]
          exact hN₁ t htN₁
        exact mul_le_mul_of_nonneg_left hdist.le (hη_nonneg t ht1)
      _ = (∑ t ∈ Finset.Icc (N₁ + 1) T, η t) * (ε / 3) := (Finset.sum_mul _ _ _).symm
      _ ≤ S * (ε / 3) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro t ht
          simp only [Finset.mem_Icc] at ht ⊢
          omega
        · intro t ht _
          simp only [Finset.mem_Icc] at ht
          exact hη_nonneg t ht.1
  calc
    S⁻¹ * ‖∑ t ∈ Finset.Icc 1 T, η t • (u t - uInf)‖
        ≤ S⁻¹ * (C₀ + S * (ε / 3)) :=
      mul_le_mul_of_nonneg_left hsplit (inv_nonneg.mpr hS_pos.le)
    _ = C₀ / S + ε / 3 := by
      field_simp [hS_pos.ne']
    _ < ε / 3 + ε / 3 := by linarith [hC₀_div]
    _ < ε := by linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Algebraic telescoping identity for the weight-decay recurrence
`x (t + 1) = (1 - lam * η (t + 1)) • x t - η (t + 1) • Δ (t + 1)`. -/
private theorem sum_Icc_smul_update_eq {x Δ : ℕ → E} {η : ℕ → ℝ} {lam : ℝ}
    (hrec : ∀ t : ℕ, x (t + 1) = (1 - lam * η (t + 1)) • x t - η (t + 1) • Δ (t + 1))
    (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, η t • Δ t =
      (x 0 - x T) - lam • ∑ t ∈ Finset.Icc 1 T, η t • x (t - 1) := by
  induction T with
  | zero =>
    simp
  | succ T ih =>
    have hsplit : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
      ext t
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnotmem : T + 1 ∉ Finset.Icc 1 T := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ih]
    have hstep : η (T + 1) • Δ (T + 1) =
        x T - x (T + 1) - lam • (η (T + 1) • x T) := by
      have hr := hrec T
      have hsub : η (T + 1) • Δ (T + 1) = (1 - lam * η (T + 1)) • x T - x (T + 1) := by
        rw [hr]
        abel
      rw [hsub, sub_smul, one_smul, smul_smul]
      abel
    simp only [Nat.add_sub_cancel, smul_add]
    rw [hstep]
    abel

/-- Weighted-average convergence for any weight-decay recurrence
`x (t + 1) = (1 - lam * η (t + 1)) • x t - η (t + 1) • Δ (t + 1)`: if `x t → xInf`,
`η t ≥ 0` for `t ≥ 1`, and `∑_{t=1}^T η t → ∞`, then the `η`-weighted average of `Δ t`
converges to `-lam • xInf`. -/
theorem tendsto_weightedAvg_of_wd_recurrence {x Δ : ℕ → E} {η : ℕ → ℝ} {lam : ℝ} {xInf : E}
    (hrec : ∀ t : ℕ, x (t + 1) = (1 - lam * η (t + 1)) • x t - η (t + 1) • Δ (t + 1))
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t)
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hx : Tendsto x atTop (𝓝 xInf)) :
    Tendsto
      (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T, η t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, η t • Δ t)
      atTop (𝓝 (-lam • xInf)) := by
  have hrew :
      (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T, η t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, η t • Δ t) =
      fun T : ℕ ↦
        (∑ t ∈ Finset.Icc 1 T, η t)⁻¹ • (x 0 - x T) -
          lam • ((∑ t ∈ Finset.Icc 1 T, η t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, η t • x (t - 1)) := by
    ext T
    rw [sum_Icc_smul_update_eq hrec T, smul_sub, smul_comm]
  rw [hrew]
  have hinv : Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T, η t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hη_sum
  have hdiff_lim : Tendsto (fun T : ℕ ↦ x 0 - x T) atTop (𝓝 (x 0 - xInf)) :=
    tendsto_const_nhds.sub hx
  have hterm1 :
      Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T, η t)⁻¹ • (x 0 - x T))
        atTop (𝓝 ((0 : ℝ) • (x 0 - xInf))) :=
    hinv.smul hdiff_lim
  rw [zero_smul] at hterm1
  have hshift : Tendsto (fun t : ℕ ↦ x (t - 1)) atTop (𝓝 xInf) :=
    hx.comp (Filter.tendsto_sub_atTop_nat 1)
  have hterm2 :
      Tendsto
        (fun T : ℕ ↦
          lam • ((∑ t ∈ Finset.Icc 1 T, η t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, η t • x (t - 1)))
        atTop (𝓝 (lam • xInf)) :=
    (tendsto_weightedAvg_of_tendsto hshift hη_nonneg hη_sum).const_smul lam
  have hlim : (0 : E) - lam • xInf = -lam • xInf := by
    rw [zero_sub, neg_smul]
  simpa only [hlim] using hterm1.sub hterm2

end WeightedAverage

section NsdWdKKT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Part 1 of Lemma `lem:nsd_wd_KKT`: for a convergent `NSD-WD` trajectory with divergent
nonnegative learning-rate schedule, the `η`-weighted average of the normalized steepest updates
converges to `-lam • xInf`. -/
theorem nsdWd_tendsto_weightedAvg {L : E → ℝ} {lam : ℝ} {η : ℕ → ℝ} {x Δ : ℕ → E} {xInf : E}
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t)
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hseq : IsNsdWdSeq L lam η x Δ)
    (hx : Tendsto x atTop (𝓝 xInf)) :
    Tendsto
      (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T, η t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, η t • Δ t)
      atTop (𝓝 (-lam • xInf)) :=
  tendsto_weightedAvg_of_wd_recurrence hseq.eq_sub_succ hη_nonneg hη_sum hx

/-- Part 2 of Lemma `lem:nsd_wd_KKT`: when `L` is `C¹`, the limit point `xInf` of an `NSD-WD`
trajectory satisfies `fderiv ℝ L xInf (-lam • xInf) = ‖fderiv ℝ L xInf‖`. -/
theorem nsdWd_fderiv_apply_neg_smul_eq_norm {L : E → ℝ} {lam : ℝ} {η : ℕ → ℝ} {x Δ : ℕ → E}
    {xInf : E}
    (hL : ContDiff ℝ 1 L)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t)
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hseq : IsNsdWdSeq L lam η x Δ)
    (hx : Tendsto x atTop (𝓝 xInf)) :
    fderiv ℝ L xInf (-lam • xInf) = ‖fderiv ℝ L xInf‖ := by
  have havg := nsdWd_tendsto_weightedAvg hη_nonneg hη_sum hseq hx
  have hlim1 :
      Tendsto
        (fun T : ℕ ↦
          fderiv ℝ L xInf ((∑ t ∈ Finset.Icc 1 T, η t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, η t • Δ t))
        atTop (𝓝 (fderiv ℝ L xInf (-lam • xInf))) :=
    (fderiv ℝ L xInf).continuous.continuousAt.tendsto.comp havg
  have hrew :
      (fun T : ℕ ↦
        fderiv ℝ L xInf ((∑ t ∈ Finset.Icc 1 T, η t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, η t • Δ t)) =
      fun T : ℕ ↦
        (∑ t ∈ Finset.Icc 1 T, η t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, η t • fderiv ℝ L xInf (Δ t) := by
    ext T
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_smul]
  have hcont_fderiv : Continuous (fderiv ℝ L) := hL.continuous_fderiv one_ne_zero
  have hgrad_lim : Tendsto (fun t : ℕ ↦ fderiv ℝ L (x (t - 1))) atTop (𝓝 (fderiv ℝ L xInf)) :=
    hcont_fderiv.continuousAt.tendsto.comp (hx.comp (Filter.tendsto_sub_atTop_nat 1))
  have hu_lim : Tendsto (fun t : ℕ ↦ fderiv ℝ L xInf (Δ t)) atTop (𝓝 ‖fderiv ℝ L xInf‖) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hgrad_lim (ε / 2) (by positivity)
    refine ⟨max N₁ 1, fun t ht ↦ ?_⟩
    have htN₁ : N₁ ≤ t := le_trans (le_max_left _ _) ht
    have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
    have htsucc : t - 1 + 1 = t := Nat.sub_add_cancel ht1
    have hΔnorm : ‖Δ t‖ ≤ 1 := by
      simpa only [htsucc] using hseq.norm_le_one (t - 1)
    have hΔatt : fderiv ℝ L (x (t - 1)) (Δ t) = ‖fderiv ℝ L (x (t - 1))‖ := by
      simpa only [htsucc] using hseq.apply_eq_norm (t - 1)
    have hdist : ‖fderiv ℝ L (x (t - 1)) - fderiv ℝ L xInf‖ < ε / 2 := by
      rw [← dist_eq_norm]
      exact hN₁ t htN₁
    have h1 : |fderiv ℝ L xInf (Δ t) - fderiv ℝ L (x (t - 1)) (Δ t)| ≤
        ‖fderiv ℝ L (x (t - 1)) - fderiv ℝ L xInf‖ := by
      have hsub : fderiv ℝ L xInf (Δ t) - fderiv ℝ L (x (t - 1)) (Δ t) =
          -(fderiv ℝ L (x (t - 1)) - fderiv ℝ L xInf) (Δ t) := by
        simp [sub_apply]
      rw [hsub, abs_neg, ← Real.norm_eq_abs]
      calc
        ‖(fderiv ℝ L (x (t - 1)) - fderiv ℝ L xInf) (Δ t)‖
            ≤ ‖fderiv ℝ L (x (t - 1)) - fderiv ℝ L xInf‖ * ‖Δ t‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ L (x (t - 1)) - fderiv ℝ L xInf‖ * 1 :=
          mul_le_mul_of_nonneg_left hΔnorm (norm_nonneg _)
        _ = ‖fderiv ℝ L (x (t - 1)) - fderiv ℝ L xInf‖ := mul_one _
    have h2 : |‖fderiv ℝ L (x (t - 1))‖ - ‖fderiv ℝ L xInf‖| ≤
        ‖fderiv ℝ L (x (t - 1)) - fderiv ℝ L xInf‖ :=
      abs_norm_sub_norm_le _ _
    rw [Real.dist_eq]
    calc
      |fderiv ℝ L xInf (Δ t) - ‖fderiv ℝ L xInf‖|
          = |(fderiv ℝ L xInf (Δ t) - fderiv ℝ L (x (t - 1)) (Δ t)) +
              (‖fderiv ℝ L (x (t - 1))‖ - ‖fderiv ℝ L xInf‖)| := by
            rw [hΔatt, sub_add_sub_cancel]
      _ ≤ |fderiv ℝ L xInf (Δ t) - fderiv ℝ L (x (t - 1)) (Δ t)| +
            |‖fderiv ℝ L (x (t - 1))‖ - ‖fderiv ℝ L xInf‖| := abs_add_le _ _
      _ ≤ ‖fderiv ℝ L (x (t - 1)) - fderiv ℝ L xInf‖ +
            ‖fderiv ℝ L (x (t - 1)) - fderiv ℝ L xInf‖ := add_le_add h1 h2
      _ < ε / 2 + ε / 2 := add_lt_add hdist hdist
      _ = ε := add_halves ε
  have hlim2 := tendsto_weightedAvg_of_tendsto hu_lim hη_nonneg hη_sum
  rw [← hrew] at hlim2
  exact tendsto_nhds_unique hlim1 hlim2

/-- Part 3 of Lemma `lem:nsd_wd_KKT`: for a convergent `NSD-WD` trajectory with divergent
nonnegative learning-rate schedule, `‖-lam • xInf‖ ≤ 1`. -/
theorem nsdWd_norm_neg_smul_le_one {L : E → ℝ} {lam : ℝ} {η : ℕ → ℝ} {x Δ : ℕ → E} {xInf : E}
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t)
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hseq : IsNsdWdSeq L lam η x Δ)
    (hx : Tendsto x atTop (𝓝 xInf)) :
    ‖-lam • xInf‖ ≤ 1 := by
  have havg := nsdWd_tendsto_weightedAvg hη_nonneg hη_sum hseq hx
  have hnorm_lim :
      Tendsto
        (fun T : ℕ ↦ ‖(∑ t ∈ Finset.Icc 1 T, η t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, η t • Δ t‖)
        atTop (𝓝 ‖-lam • xInf‖) :=
    havg.norm
  have hev : ∀ᶠ T : ℕ in atTop,
      ‖(∑ t ∈ Finset.Icc 1 T, η t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, η t • Δ t‖ ≤ 1 := by
    filter_upwards [tendsto_atTop.mp hη_sum 1] with T hT
    let S : ℝ := ∑ t ∈ Finset.Icc 1 T, η t
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hT
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le)]
    calc
      S⁻¹ * ‖∑ t ∈ Finset.Icc 1 T, η t • Δ t‖
          ≤ S⁻¹ * ∑ t ∈ Finset.Icc 1 T, ‖η t • Δ t‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hS_pos.le)
      _ = S⁻¹ * ∑ t ∈ Finset.Icc 1 T, η t * ‖Δ t‖ := by
        congr 1
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        simp only [Finset.mem_Icc] at ht
        rw [norm_smul, Real.norm_of_nonneg (hη_nonneg t ht.1)]
      _ ≤ S⁻¹ * ∑ t ∈ Finset.Icc 1 T, η t * 1 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ ?_)
          (inv_nonneg.mpr hS_pos.le)
        simp only [Finset.mem_Icc] at ht
        have htsucc : t - 1 + 1 = t := Nat.sub_add_cancel ht.1
        have hΔnorm : ‖Δ t‖ ≤ 1 := by
          simpa only [htsucc] using hseq.norm_le_one (t - 1)
        exact mul_le_mul_of_nonneg_left hΔnorm (hη_nonneg t ht.1)
      _ = S⁻¹ * S := by simp [S]
      _ = 1 := inv_mul_cancel₀ hS_pos.ne'
  exact le_of_tendsto hnorm_lim hev

/-- Bundled statement of Lemma `lem:nsd_wd_KKT`: weighted-average convergence, dual-norm
attainment at `-lam • xInf`, and unit-ball bound `‖-lam • xInf‖ ≤ 1`. -/
theorem nsdWd_weightedAvg_kkt_properties {L : E → ℝ} {lam : ℝ} {η : ℕ → ℝ} {x Δ : ℕ → E}
    {xInf : E}
    (hL : ContDiff ℝ 1 L)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t)
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hseq : IsNsdWdSeq L lam η x Δ)
    (hx : Tendsto x atTop (𝓝 xInf)) :
    Tendsto
        (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T, η t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, η t • Δ t)
        atTop (𝓝 (-lam • xInf)) ∧
      fderiv ℝ L xInf (-lam • xInf) = ‖fderiv ℝ L xInf‖ ∧
      ‖-lam • xInf‖ ≤ 1 :=
  ⟨nsdWd_tendsto_weightedAvg hη_nonneg hη_sum hseq hx,
    nsdWd_fderiv_apply_neg_smul_eq_norm hL hη_nonneg hη_sum hseq hx,
    nsdWd_norm_neg_smul_le_one hη_nonneg hη_sum hseq hx⟩

/-- Main non-convex KKT convergence theorem for `NSD-WD` (`thm:nsd_wd_main`): if `0 < lam`, `L` is
`C¹`, the learning rates `η t ≥ 0` have divergent sum, and an `NSD-WD` trajectory converges to
`xInf`, then `xInf` is a KKT point of `min_{‖x‖ ≤ lam⁻¹} L x`. -/
theorem isNormBallKKT_of_tendsto_isNsdWdSeq {L : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {η : ℕ → ℝ} {x Δ : ℕ → E} {xInf : E}
    (hL : ContDiff ℝ 1 L)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t)
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hseq : IsNsdWdSeq L lam η x Δ)
    (hx : Tendsto x atTop (𝓝 xInf)) :
    IsNormBallKKT L lam xInf := by
  obtain ⟨_, hatt, hnorm⟩ := nsdWd_weightedAvg_kkt_properties hL hη_nonneg hη_sum hseq hx
  have hx_le : ‖xInf‖ ≤ lam⁻¹ := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hlam.le] at hnorm
    calc
      ‖xInf‖ = lam⁻¹ * (lam * ‖xInf‖) := by field_simp [hlam.ne']
      _ ≤ lam⁻¹ * 1 := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hlam.le)
      _ = lam⁻¹ := mul_one _
  exact (isNormBallKKT_iff hlam).mpr ⟨hx_le, hatt⟩

/-- Convex corollary of `thm:nsd_wd_main`: if in addition `L` is convex on `Set.univ`, then the
limit point `xInf` of a convergent `NSD-WD` trajectory minimizes `L` over
`Metric.closedBall 0 lam⁻¹`. -/
theorem isMinOn_of_tendsto_isNsdWdSeq_of_convexOn {L : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {η : ℕ → ℝ} {x Δ : ℕ → E} {xInf : E}
    (hconv : ConvexOn ℝ univ L)
    (hL : ContDiff ℝ 1 L)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t)
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hseq : IsNsdWdSeq L lam η x Δ)
    (hx : Tendsto x atTop (𝓝 xInf)) :
    IsMinOn L (Metric.closedBall 0 lam⁻¹) xInf :=
  (isNormBallKKT_of_tendsto_isNsdWdSeq hlam hL hη_nonneg hη_sum hseq hx).isMinOn_of_convexOn
    hconv (hL.differentiable_one xInf)

end NsdWdKKT

end Papers.arxiv_2404_04454
