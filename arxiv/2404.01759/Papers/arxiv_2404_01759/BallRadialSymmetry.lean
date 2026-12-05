module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Anouar Bahrouni, Abdelhakim Sahbani, Ariel Salort,
"Maximum principles and moving planes method for the fractional p(x,·)-Laplacian",
arXiv:2404.01759 (v1), https://arxiv.org/abs/2404.01759.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2404.01759/README.md.
-/

public import Papers.arxiv_2404_01759.Defs
public import Papers.arxiv_2404_01759.TechnicalLemmas
public import Papers.arxiv_2404_01759.OperatorRegularity
public import Papers.arxiv_2404_01759.MovingPlaneGeometry
public import Papers.arxiv_2404_01759.MaximumPrinciples
public import Papers.arxiv_2404_01759.BoundaryHopf

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Radial Symmetry and Decreasing Monotonicity in the Unit Ball

This module formalizes Section 4, `Theorem 4.1` (`\label{th3}`) of Bahrouni–Sahbani–Salort,
*Maximum principles and moving planes method for the fractional `p(x, ·)`-Laplacian*
(`arXiv:2404.01759v1`):

If `(P₁)`–`(P₂)` hold and `u ∈ C^{1,1}_{loc}(ℝ^N) ∩ L_{s p(x,·)}` solves
`(-Δ)^s_{p(x,·)} u(x) = u(x)^{q(x)}` in `B_1(0)` with `0 < u < m` in `B_1(0)` and `u = 0`
outside `B_1(0)`, where `q` is continuous on `B_1(0)`, radially nondecreasing, and satisfies
`max(1, p⁺ - 1) ≤ q(x)`, then `u` is radially decreasing (`radiallyDecreasing_of_ball_eq_pow`)
and radially symmetric (`radiallySymmetric_of_ball_eq_pow`) about the origin, including the
constant-exponent case (`radiallySymmetric_of_ball_eq_const_pow`).

## Main declarations

* `Papers.«arxiv-2404.01759».radiallyDecreasing_of_ball_eq_pow`,
  `Papers.«arxiv-2404.01759».radiallySymmetric_of_ball_eq_pow`,
  `Papers.«arxiv-2404.01759».radiallySymmetric_of_ball_eq_const_pow`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_01759

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

/-! ### Section 4, Theorem 4.1 (`\label{th3}`): Radial Symmetry in the Unit Ball -/

section BallRadialSymmetry

variable {N : ℕ}

private theorem norm_reflectDir_le_norm_of_mem_leftHalfSpaceDir
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) {lam : ℝ} (hlam : lam ≤ 0)
    {x : EuclideanSpace ℝ (Fin N)} (hxH : x ∈ leftHalfSpaceDir ν lam) :
    ‖reflectDir ν lam x‖ ≤ ‖x‖ := by
  have hx_lt : inner ℝ x ν < lam := (mem_leftHalfSpaceDir_iff ν lam x).mp hxH
  have hsq := norm_sub_reflectDir_sq_sub hν lam x 0
  have hiso : ‖x - reflectDir ν lam 0‖ = ‖reflectDir ν lam x‖ := by
    simpa [dist_eq_norm, reflectDir_involutive hν lam x, zero_sub, norm_neg] using
      (isometry_reflectDir hν lam).dist_eq (reflectDir ν lam x) 0
  rw [hiso] at hsq
  simp only [sub_zero, inner_zero_left] at hsq
  have hnonpos : 4 * (lam - inner ℝ x ν) * lam ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hlam
  nlinarith [norm_nonneg (reflectDir ν lam x), norm_nonneg x]

private theorem reflectDir_mem_ball_of_mem_leftHalfSpaceDir
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) {lam : ℝ} (hlam : lam ≤ 0)
    {x : EuclideanSpace ℝ (Fin N)} (hxH : x ∈ leftHalfSpaceDir ν lam)
    (hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :
    reflectDir ν lam x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hxB ⊢
  exact (norm_reflectDir_le_norm_of_mem_leftHalfSpaceDir hν hlam hxH).trans_lt hxB

private theorem ball_pde_operator_diff_ge_nonneg {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp2 : IsRadialExponentP2 Q p)
    {u q : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_in : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x ∈ Set.Ioo 0 m)
    (hm1 : m < 1)
    (hq_gt : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, 1 < q x)
    (hq_rad : ∀ x y, ‖x‖ ≤ ‖y‖ → q x ≤ q y)
    (hu_sol : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      fracVarPLaplacian s p u x = u x ^ q x)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) {lam : ℝ} (hlam : lam ≤ 0)
    {x : EuclideanSpace ℝ (Fin N)}
    (hxH : x ∈ leftHalfSpaceDir ν lam)
    (hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
    (hw_nonneg : 0 ≤ antiSymmDiffDir ν lam u x) :
    0 ≤ fracVarPLaplacian s p (reflectedFunDir ν lam u) x - fracVarPLaplacian s p u x := by
  have href_ball : reflectDir ν lam x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    reflectDir_mem_ball_of_mem_leftHalfSpaceDir hν hlam hxH hxB
  have hnorm_le : ‖reflectDir ν lam x‖ ≤ ‖x‖ :=
    norm_reflectDir_le_norm_of_mem_leftHalfSpaceDir hν hlam hxH
  have hop_eq : fracVarPLaplacian s p (reflectedFunDir ν lam u) x - fracVarPLaplacian s p u x =
      u (reflectDir ν lam x) ^ q (reflectDir ν lam x) - u x ^ q x := by
    rw [fracVarPLaplacian_reflectedFunDir hp2 hν lam u x, hu_sol _ href_ball, hu_sol _ hxB]
  have huxl_pos : 0 < reflectedFunDir ν lam u x := (hu_in _ href_ball).1
  have hux_pos : 0 < u x := (hu_in _ hxB).1
  have huxl_lt_one : reflectedFunDir ν lam u x < 1 := (hu_in _ href_ball).2.trans hm1
  have hux_le_uxl : u x ≤ reflectedFunDir ν lam u x := by
    simp only [antiSymmDiffDir_apply] at hw_nonneg
    linarith
  have hpow_exp : reflectedFunDir ν lam u x ^ q x ≤
      u (reflectDir ν lam x) ^ q (reflectDir ν lam x) := by
    rw [reflectedFunDir_apply]
    exact Real.rpow_le_rpow_of_exponent_ge huxl_pos huxl_lt_one.le (hq_rad _ _ hnorm_le)
  have hpow_base : u x ^ q x ≤ reflectedFunDir ν lam u x ^ q x :=
    Real.rpow_le_rpow hux_pos.le hux_le_uxl (by linarith [hq_gt x hxB])
  linarith

private theorem ball_pde_operator_diff_ge {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp2 : IsRadialExponentP2 Q p)
    {u q : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_in : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x ∈ Set.Ioo 0 m)
    (hm1 : m < 1)
    (hq_gt : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, 1 < q x)
    (hq_rad : ∀ x y, ‖x‖ ≤ ‖y‖ → q x ≤ q y)
    (hu_sol : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      fracVarPLaplacian s p u x = u x ^ q x)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) {lam : ℝ} (hlam : lam ≤ 0)
    {x : EuclideanSpace ℝ (Fin N)}
    (hxH : x ∈ leftHalfSpaceDir ν lam)
    (hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
    (hw_nonpos : antiSymmDiffDir ν lam u x ≤ 0) :
    q x * u x ^ (q x - 1) * antiSymmDiffDir ν lam u x ≤
      fracVarPLaplacian s p (reflectedFunDir ν lam u) x - fracVarPLaplacian s p u x := by
  have href_ball : reflectDir ν lam x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    reflectDir_mem_ball_of_mem_leftHalfSpaceDir hν hlam hxH hxB
  have hnorm_le : ‖reflectDir ν lam x‖ ≤ ‖x‖ :=
    norm_reflectDir_le_norm_of_mem_leftHalfSpaceDir hν hlam hxH
  have hop_eq : fracVarPLaplacian s p (reflectedFunDir ν lam u) x - fracVarPLaplacian s p u x =
      u (reflectDir ν lam x) ^ q (reflectDir ν lam x) - u x ^ q x := by
    rw [fracVarPLaplacian_reflectedFunDir hp2 hν lam u x, hu_sol _ href_ball, hu_sol _ hxB]
  have huxl_pos : 0 < reflectedFunDir ν lam u x := (hu_in _ href_ball).1
  have hux_pos : 0 < u x := (hu_in _ hxB).1
  have hux_lt_one : u x < 1 := (hu_in _ hxB).2.trans hm1
  have huxl_le_ux : reflectedFunDir ν lam u x ≤ u x := by
    simp only [antiSymmDiffDir_apply] at hw_nonpos
    linarith
  have huxl_lt_one : reflectedFunDir ν lam u x < 1 := huxl_le_ux.trans_lt hux_lt_one
  have hpow_exp : reflectedFunDir ν lam u x ^ q x ≤
      u (reflectDir ν lam x) ^ q (reflectDir ν lam x) := by
    rw [reflectedFunDir_apply]
    exact Real.rpow_le_rpow_of_exponent_ge huxl_pos huxl_lt_one.le (hq_rad _ _ hnorm_le)
  have hmvt : u x ^ q x - reflectedFunDir ν lam u x ^ q x ≤
      q x * u x ^ (q x - 1) * (u x - reflectedFunDir ν lam u x) := by
    let g : ℝ → ℝ := fun r ↦ q x * u x ^ (q x - 1) * r - r ^ q x
    have hdiff : ∀ t ∈ Set.Icc (reflectedFunDir ν lam u x) (u x),
        HasDerivAt g (q x * u x ^ (q x - 1) - q x * t ^ (q x - 1)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le huxl_pos ht.1
      have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ q x) (q x * t ^ (q x - 1)) t := by
        have hsp := hasDerivAt_signedPow (by linarith [hq_gt x hxB] : 2 < q x + 1) t
        have hev : (fun r : ℝ ↦ r ^ q x) =ᶠ[𝓝 t] signedPow (q x + 1) := by
          filter_upwards [Ioi_mem_nhds ht_pos] with r (hr : 0 < r)
          simp only [signedPow_def, abs_of_pos hr]
          calc
            r ^ q x = r ^ ((q x + 1 - 2) + 1) := by ring_nf
            _ = r ^ (q x + 1 - 2) * r := Real.rpow_add_one hr.ne' _
        have hsp' := hsp.congr_of_eventuallyEq hev
        have hval : (q x + 1 - 1) * |t| ^ (q x + 1 - 2) = q x * t ^ (q x - 1) := by
          rw [abs_of_pos ht_pos]
          ring_nf
        rwa [hval] at hsp'
      have hlin : HasDerivAt (fun r : ℝ ↦ q x * u x ^ (q x - 1) * r)
          (q x * u x ^ (q x - 1)) t := by
        simpa using (hasDerivAt_id t).const_mul (q x * u x ^ (q x - 1))
      exact hlin.sub hrpow
    have hmono : MonotoneOn g (Set.Icc (reflectedFunDir ν lam u x) (u x)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hdiff t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht_mem := interior_subset ht
      have ht_pos : 0 < t := lt_of_lt_of_le huxl_pos ht_mem.1
      rw [(hdiff t ht_mem).deriv]
      have hle_pow : t ^ (q x - 1) ≤ u x ^ (q x - 1) :=
        Real.rpow_le_rpow ht_pos.le ht_mem.2 (by linarith [hq_gt x hxB])
      have hmul := mul_le_mul_of_nonneg_left hle_pow (by linarith [hq_gt x hxB] : 0 ≤ q x)
      linarith
    have hgle := hmono ⟨le_rfl, huxl_le_ux⟩ ⟨huxl_le_ux, le_rfl⟩ huxl_le_ux
    dsimp only [g] at hgle
    linarith
  rw [hop_eq, antiSymmDiffDir_apply]
  linarith

private theorem rpow_mul_half_rpow_le_three {r : ℝ} (hr : 1 ≤ r) :
    r * (1 / 2 : ℝ) ^ (r - 1) ≤ 3 := by
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hexp_eq : (1 / 2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ (-(r - 1)) := by
    rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
  rcases le_or_gt r 3 with hr3 | hr3
  · have hpow_le : (1 / 2 : ℝ) ^ (r - 1) ≤ 1 :=
      Real.rpow_le_one hhalf_pos.le (by norm_num) (by linarith)
    nlinarith
  · have hlog2 : (3 / 8 : ℝ) ≤ Real.log 2 := by
      have hexp_neg : (1 / 4 : ℝ) ≤ Real.exp (-(3 / 4 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(3 / 4 : ℝ))]
      have hexp_pos : Real.exp (3 / 4 : ℝ) ≤ 4 := by
        rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at hexp_neg
        linarith
      have hexp_half : Real.exp (3 / 8 : ℝ) ≤ 2 := by
        have hsq : Real.exp (3 / 8 : ℝ) ^ 2 = Real.exp (3 / 4 : ℝ) := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (3 / 8 : ℝ)]
      exact (Real.le_log_iff_exp_le zero_lt_two).mpr hexp_half
    have hexp_ge : 1 + (r - 1) * Real.log 2 ≤ (2 : ℝ) ^ (r - 1) := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      linarith [Real.add_one_le_exp (Real.log 2 * (r - 1))]
    have hpow2_ge : r / 3 ≤ (2 : ℝ) ^ (r - 1) := by
      have hmul : (r - 1) * (3 / 8) ≤ (r - 1) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2 (by linarith)
      linarith
    have hinv_le : (2 : ℝ) ^ (-(r - 1)) ≤ 3 / r := by
      rw [Real.rpow_neg zero_le_two, inv_eq_one_div, div_le_div_iff₀
        (Real.rpow_pos_of_pos zero_lt_two _) (by linarith)]
      nlinarith
    rw [hexp_eq]
    calc
      r * (2 : ℝ) ^ (-(r - 1)) ≤ r * (3 / r) :=
        mul_le_mul_of_nonneg_left hinv_le (by linarith)
      _ = 3 := by field_simp [(by linarith : r ≠ 0)]

private theorem step1_j2_lower_bound {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hu_in : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x ∈ Set.Ioo 0 m)
    (hu_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x = 0)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1)
    {lam : ℝ} (hlam_gt : -1 < lam) (hlam_lt : lam < -1 + 1 / 36)
    {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx₀H : x₀ ∈ leftHalfSpaceDir ν lam)
    (hx₀B : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
    (hx₀_min : ∀ y ∈ leftHalfSpaceDir ν lam,
      antiSymmDiffDir ν lam u x₀ ≤ antiSymmDiffDir ν lam u y)
    (hx₀_neg : antiSymmDiffDir ν lam u x₀ < 0) :
    let δ : ℝ := lam + 1
    let pMin : ℝ := expLowerBound p
    let pMax : ℝ := expUpperBound p
    let c₀ : ℝ := mvtSignedPowConst pMin pMax
    let C₁ : ℝ := c₀ * (pMin - 1) * (1 / 2 : ℝ) ^ N *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) /
      (6 : ℝ) ^ ((N : ℝ) + s * pMin)
    fracVarPLaplacian s p (reflectedFunDir ν lam u) x₀ - fracVarPLaplacian s p u x₀ ≤
      C₁ * min (u x₀ ^ (pMax - 2)) (u x₀ ^ (pMin - 2)) *
        δ ^ (-(s * pMin) / 2) * antiSymmDiffDir ν lam u x₀ := by
  have : NeZero N := hp1.neZero
  intro δ pMin pMax c₀ C₁
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < 1 / 36 := by dsimp [δ]; linarith
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
  have hsqrt_lt : Real.sqrt δ < 1 / 6 := by
    have h6 : Real.sqrt (1 / 36) = 1 / 6 := by
      rw [show (1 / 36 : ℝ) = (1 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h6]
    exact Real.sqrt_lt_sqrt hδ_pos.le hδ_lt
  have hδ_le_sqrt : δ ≤ Real.sqrt δ := by
    have h1 : δ ≤ 1 := by linarith
    have h2 : δ ^ 2 ≤ δ := by nlinarith
    calc
      δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ_pos.le).symm
      _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt h2
  have hu_bounds : ∀ z, u z ∈ Set.Icc 0 m := by
    intro z
    by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1
    · exact ⟨(hu_in z hz).1.le, (hu_in z hz).2.le⟩
    · rw [hu_out z hz]
      exact ⟨le_rfl, hp1.m_pos.le⟩
  let r : ℝ := Real.sqrt δ / 2
  have hr_pos : 0 < r := half_pos hsqrt_pos
  let z₀ : EuclideanSpace ℝ (Fin N) := x₀ - (2 * Real.sqrt δ + δ) • ν
  have hx₀_in_range : -1 < inner ℝ x₀ ν ∧ inner ℝ x₀ ν < -1 + δ := by
    rw [Metric.mem_ball, dist_zero_right] at hx₀B
    have habs : |inner ℝ x₀ ν| ≤ ‖x₀‖ := by
      simpa [hν, mul_one] using abs_real_inner_le_norm x₀ ν
    have hlt := (mem_leftHalfSpaceDir_iff ν lam x₀).mp hx₀H
    dsimp [δ]
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith⟩
  have hball_sub_D : Metric.ball z₀ r ⊆
      leftHalfSpaceDir ν lam \ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hy_in_lt : inner ℝ y ν < -1 - 3 * Real.sqrt δ / 2 := by
      have hid : inner ℝ y ν = inner ℝ z₀ ν + inner ℝ (y - z₀) ν := by
        rw [← inner_add_left, add_sub_cancel]
      have hz₀_in : inner ℝ z₀ ν = inner ℝ x₀ ν - (2 * Real.sqrt δ + δ) := by
        dsimp [z₀]
        rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
          real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
      have hyz : inner ℝ (y - z₀) ν ≤ ‖y - z₀‖ := by
        have h1 := abs_real_inner_le_norm (y - z₀) ν
        rw [hν, mul_one] at h1
        exact (le_abs_self _).trans h1
      dsimp [r] at hy
      linarith [hx₀_in_range.2]
    refine ⟨?_, ?_⟩
    · rw [mem_leftHalfSpaceDir_iff]
      dsimp [δ] at hy_in_lt
      linarith
    · rw [Metric.mem_ball, dist_zero_right, not_lt]
      have habs : |inner ℝ y ν| ≤ ‖y‖ := by
        simpa [hν, mul_one] using abs_real_inner_le_norm y ν
      have hneg : 1 + 3 * Real.sqrt δ / 2 ≤ -inner ℝ y ν := by linarith
      linarith [(abs_le.mp habs).1]
  have hball_sub_H : Metric.ball z₀ r ⊆ leftHalfSpaceDir ν lam :=
    hball_sub_D.trans Set.sdiff_subset
  have hball_sep : Disjoint (Metric.ball z₀ r) (Metric.ball x₀ r) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    rw [Metric.mem_ball, dist_eq_norm] at hy1 hy2
    have hz₀x₀ : ‖x₀ - z₀‖ = 2 * Real.sqrt δ + δ := by
      have hid : x₀ - z₀ = (2 * Real.sqrt δ + δ) • ν := by dsimp [z₀]; abel
      rw [hid, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hν, mul_one]
    have htri : ‖x₀ - z₀‖ ≤ ‖y - x₀‖ + ‖y - z₀‖ := by
      have hid : x₀ - z₀ = (y - z₀) - (y - x₀) := by abel
      rw [hid]
      exact (norm_sub_le _ _).trans (by rw [add_comm])
    dsimp [r] at hy1 hy2
    linarith
  have href_dist_le : ∀ y ∈ Metric.ball z₀ r, ‖x₀ - reflectDir ν lam y‖ ≤ 6 * Real.sqrt δ := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hz₀_ref : x₀ - reflectDir ν lam z₀ =
        -(2 * (lam - inner ℝ x₀ ν) + 2 * Real.sqrt δ + δ) • ν := by
      dsimp [z₀]
      rw [reflectDir_def, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, hν, one_pow, mul_one, neg_smul]
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hz₀_norm : ‖x₀ - reflectDir ν lam z₀‖ ≤ 5 * Real.sqrt δ := by
      rw [hz₀_ref, norm_smul, norm_neg, Real.norm_eq_abs,
        abs_of_pos (by have := (mem_leftHalfSpaceDir_iff ν lam x₀).mp hx₀H; positivity),
        hν, mul_one]
      have hlam_diff : lam - inner ℝ x₀ ν < δ := by
        dsimp [δ]; linarith [hx₀_in_range.1]
      linarith
    have hy_iso : ‖reflectDir ν lam y - reflectDir ν lam z₀‖ = ‖y - z₀‖ :=
      (isometry_reflectDir hν lam).dist_eq y z₀
    have htri : ‖x₀ - reflectDir ν lam y‖ ≤
        ‖x₀ - reflectDir ν lam z₀‖ + ‖reflectDir ν lam y - reflectDir ν lam z₀‖ := by
      have hid : x₀ - reflectDir ν lam y =
          (x₀ - reflectDir ν lam z₀) - (reflectDir ν lam y - reflectDir ν lam z₀) := by abel
      rw [hid]
      exact norm_sub_le _ _
    dsimp [r] at hy
    linarith
  have hux₀_pos : 0 < u x₀ := (hu_in x₀ hx₀B).1
  have hux₀_lt1 : u x₀ < 1 := (hu_in x₀ hx₀B).2.trans hp1.m_lt_one
  have hc₀_pos : 0 < c₀ := mvtSignedPowConst_pos hp1.two_lt_expLowerBound
    hp1.expLowerBound_le_expUpperBound
  let αMin : ℝ := (N : ℝ) + s * pMin
  have hαMin_pos : 0 < αMin := by
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hp1.dim_pos
    have hs : 0 < s := hp1.s_pos
    have hp : 0 < pMin := lt_trans zero_lt_two hp1.two_lt_expLowerBound
    dsimp [αMin]; positivity
  let cBall : ℝ := (c₀ * (pMin - 1) * min (u x₀ ^ (pMax - 2)) (u x₀ ^ (pMin - 2)) *
      (-antiSymmDiffDir ν lam u x₀)) / (6 * Real.sqrt δ) ^ αMin
  have hcBall_pos : 0 < cBall := by
    have hmin_pos : 0 < min (u x₀ ^ (pMax - 2)) (u x₀ ^ (pMin - 2)) :=
      lt_min (Real.rpow_pos_of_pos hux₀_pos _) (Real.rpow_pos_of_pos hux₀_pos _)
    have hpmin : 0 < pMin - 1 := by linarith [hp1.two_lt_expLowerBound]
    have hw : 0 < -antiSymmDiffDir ν lam u x₀ := neg_pos.mpr hx₀_neg
    have hden : 0 < (6 * Real.sqrt δ) ^ αMin := Real.rpow_pos_of_pos (by positivity) _
    dsimp [cBall]
    exact div_pos (mul_pos (mul_pos (mul_pos hc₀_pos hpmin) hmin_pos) hw) hden
  have hball_le : ∀ y ∈ Metric.ball z₀ r,
      reflectedPairIntegrand s p u ν lam x₀ y ≤ -cBall := by
    intro y hy
    have hyD := hball_sub_D hy
    have hyH : y ∈ leftHalfSpaceDir ν lam := hyD.1
    have huy_zero : u y = 0 := hu_out y hyD.2
    have hx₀_ne_y : x₀ ≠ y := fun h ↦ hyD.2 (h ▸ hx₀B)
    rw [reflectedPairIntegrand_eq hp2 hν lam u x₀ y]
    have hker : 0 ≤ reflectedKernelDiff s p ν lam x₀ y :=
      reflectedKernelDiff_nonneg_of_mem_closure hp1 hp2 hν lam (subset_closure hx₀H) hyH hx₀_ne_y
    have hdiff_le : reflectedFunDir ν lam u x₀ - reflectedFunDir ν lam u y ≤ u x₀ - u y := by
      have := hx₀_min y hyH
      simp only [antiSymmDiffDir_apply] at this
      linarith
    have hterm1 : reflectedKernelDiff s p ν lam x₀ y *
        (signedPow (p (x₀, y)) (reflectedFunDir ν lam u x₀ - reflectedFunDir ν lam u y) -
          signedPow (p (x₀, y)) (u x₀ - u y)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hker (sub_nonpos.mpr
        ((strictMono_signedPow (one_lt_two.trans (hp1.two_lt (x₀, y)))).monotone hdiff_le))
    have hp12 : p (x₀, y) ≤ p (x₀, reflectDir ν lam y) := by
      rw [hp2.eq_apply (x₀, y), hp2.eq_apply (x₀, reflectDir ν lam y)]
      exact hp2.monotoneOn (norm_nonneg _) (norm_nonneg _)
        (norm_sub_lt_norm_sub_reflectDir hν lam hx₀H hyH).le
    have huxl_lt : reflectedFunDir ν lam u x₀ < u x₀ := by
      simp only [antiSymmDiffDir_apply] at hx₀_neg; linarith
    have huxl_le : reflectedFunDir ν lam u x₀ ≤ u x₀ := huxl_lt.le
    have hsub_le : reflectedFunDir ν lam u x₀ - u x₀ ≤ reflectedFunDir ν lam u y - u y := by
      simpa only [antiSymmDiffDir_apply] using hx₀_min y hyH
    have hfour1 := fourTerm_signedPow_le_sub hp1.m_pos hp1.m_lt_one (hp1.two_lt (x₀, y))
      ((hp1.one_sub_inv_log_le).trans (hp1.expLowerBound_le (x₀, y))) hp12
      (hu_bounds x₀) (hu_bounds (reflectDir ν lam x₀))
      (hu_bounds y) (hu_bounds (reflectDir ν lam y)) huxl_le hsub_le
    rw [huy_zero, sub_zero, sub_zero] at hfour1
    simp only [← reflectedFunDir_apply] at hfour1
    set p₂ : ℝ := p (x₀, reflectDir ν lam y)
    have hp₂_bounds : pMin ≤ p₂ ∧ p₂ ≤ pMax :=
      ⟨hp1.expLowerBound_le (x₀, reflectDir ν lam y), hp1.le_expUpperBound (x₀, reflectDir ν lam y)⟩
    have hp₂_gt2 : 2 < p₂ := lt_of_lt_of_le hp1.two_lt_expLowerBound hp₂_bounds.1
    obtain ⟨α, hα_mem, hα_slope⟩ := exists_hasDerivAt_eq_slope (signedPow p₂)
      (fun t ↦ (p₂ - 1) * |t| ^ (p₂ - 2)) huxl_lt
      (fun t _ ↦ (hasDerivAt_signedPow hp₂_gt2 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hasDerivAt_signedPow hp₂_gt2 t)
    have hmvt_eq : signedPow p₂ (u x₀) - signedPow p₂ (reflectedFunDir ν lam u x₀) =
        (p₂ - 1) * |α| ^ (p₂ - 2) * (u x₀ - reflectedFunDir ν lam u x₀) :=
      (div_eq_iff (sub_ne_zero.mpr huxl_lt.ne')).mp hα_slope.symm
    have hα_icc : α ∈ Set.Icc (min (reflectedFunDir ν lam u x₀) (u x₀))
        (max (reflectedFunDir ν lam u x₀) (u x₀)) := by
      rw [min_eq_left huxl_lt.le, max_eq_right huxl_lt.le]
      exact Set.Ioo_subset_Icc_self hα_mem
    have hmvt_sp := mvt_signedPow_lowerBound hp1.two_lt_expLowerBound
      hp₂_bounds.1 hp₂_bounds.2 hα_icc hmvt_eq
    have habs_ux₀ : |u x₀| = u x₀ := abs_of_pos hux₀_pos
    have hsub_eq : u x₀ - reflectedFunDir ν lam u x₀ = -antiSymmDiffDir ν lam u x₀ := by
      simp only [antiSymmDiffDir_apply]; ring
    rw [habs_ux₀] at hmvt_sp
    rw [hsub_eq] at hmvt_eq
    have hsp_diff_le : signedPow p₂ (reflectedFunDir ν lam u x₀) - signedPow p₂ (u x₀) ≤
        -(c₀ * (p₂ - 1) * max (|reflectedFunDir ν lam u x₀| ^ (p₂ - 2)) (u x₀ ^ (p₂ - 2)) *
          (-antiSymmDiffDir ν lam u x₀)) := by
      have hw_pos : 0 < -antiSymmDiffDir ν lam u x₀ := neg_pos.mpr hx₀_neg
      have hp2_pos : 0 < p₂ - 1 := by linarith
      have hmul_α := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmvt_sp hp2_pos.le) hw_pos.le
      have hmul_eq : (p₂ - 1) * (mvtSignedPowConst (expLowerBound p) pMax *
            max (|reflectedFunDir ν lam u x₀| ^ (p₂ - 2)) (u x₀ ^ (p₂ - 2))) *
          (-antiSymmDiffDir ν lam u x₀) =
          c₀ * (p₂ - 1) * max (|reflectedFunDir ν lam u x₀| ^ (p₂ - 2)) (u x₀ ^ (p₂ - 2)) *
            (-antiSymmDiffDir ν lam u x₀) := by
        dsimp only [c₀, pMin, pMax]; ring
      linarith
    have hpow_min : min (u x₀ ^ (pMax - 2)) (u x₀ ^ (pMin - 2)) ≤ u x₀ ^ (p₂ - 2) :=
      (min_le_left _ _).trans
        (Real.rpow_le_rpow_of_exponent_ge hux₀_pos hux₀_lt1.le (by linarith [hp₂_bounds.2]))
    have hmul1 : c₀ * (pMin - 1) * min (u x₀ ^ (pMax - 2)) (u x₀ ^ (pMin - 2)) *
        (-antiSymmDiffDir ν lam u x₀) ≤
        c₀ * (p₂ - 1) * max (|reflectedFunDir ν lam u x₀| ^ (p₂ - 2)) (u x₀ ^ (p₂ - 2)) *
          (-antiSymmDiffDir ν lam u x₀) := by
      have hw : 0 ≤ -antiSymmDiffDir ν lam u x₀ := by linarith
      refine mul_le_mul_of_nonneg_right ?_ hw
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hp₂_bounds.1]) hc₀_pos.le)
        (hpow_min.trans (le_max_right _ _))
        (le_min (Real.rpow_nonneg hux₀_pos.le _) (Real.rpow_nonneg hux₀_pos.le _))
        (mul_nonneg hc₀_pos.le (by linarith [hp1.two_lt_expLowerBound]))
    have hnum_le : signedPow (p (x₀, y)) (reflectedFunDir ν lam u x₀ - reflectedFunDir ν lam u y) -
        signedPow (p (x₀, y)) (u x₀) +
        signedPow p₂ (reflectedFunDir ν lam u x₀) -
        signedPow p₂ (u x₀ - reflectedFunDir ν lam u y) ≤
        -c₀ * (pMin - 1) * min (u x₀ ^ (pMax - 2)) (u x₀ ^ (pMin - 2)) *
          (-antiSymmDiffDir ν lam u x₀) := by
      linarith
    have h6_le1 : 6 * Real.sqrt δ ≤ 1 := by linarith
    have hα_ge : αMin ≤ (N : ℝ) + s * p₂ := by
      dsimp [αMin]; linarith [mul_le_mul_of_nonneg_left hp₂_bounds.1 hp1.s_pos.le]
    have hden_pos : 0 < ‖x₀ - reflectDir ν lam y‖ ^ ((N : ℝ) + s * p₂) :=
      Real.rpow_pos_of_pos ((norm_nonneg _).trans_lt
        (norm_sub_lt_norm_sub_reflectDir hν lam hx₀H hyH)) _
    have hden_le : ‖x₀ - reflectDir ν lam y‖ ^ ((N : ℝ) + s * p₂) ≤
        (6 * Real.sqrt δ) ^ αMin := by
      have h1 : ‖x₀ - reflectDir ν lam y‖ ^ ((N : ℝ) + s * p₂) ≤
          (6 * Real.sqrt δ) ^ ((N : ℝ) + s * p₂) :=
        Real.rpow_le_rpow (norm_nonneg _) (href_dist_le y hy) (by linarith)
      exact h1.trans (Real.rpow_le_rpow_of_exponent_ge (by positivity) h6_le1 hα_ge)
    have hterm2 : (signedPow (p (x₀, y)) (reflectedFunDir ν lam u x₀ - reflectedFunDir ν lam u y) -
        signedPow (p (x₀, y)) (u x₀) +
        signedPow p₂ (reflectedFunDir ν lam u x₀) -
        signedPow p₂ (u x₀ - reflectedFunDir ν lam u y)) /
        ‖x₀ - reflectDir ν lam y‖ ^ ((N : ℝ) + s * p₂) ≤ -cBall := by
      calc
        (signedPow (p (x₀, y)) (reflectedFunDir ν lam u x₀ - reflectedFunDir ν lam u y) -
            signedPow (p (x₀, y)) (u x₀) +
            signedPow p₂ (reflectedFunDir ν lam u x₀) -
            signedPow p₂ (u x₀ - reflectedFunDir ν lam u y)) /
            ‖x₀ - reflectDir ν lam y‖ ^ ((N : ℝ) + s * p₂)
            ≤ (-c₀ * (pMin - 1) * min (u x₀ ^ (pMax - 2)) (u x₀ ^ (pMin - 2)) *
                (-antiSymmDiffDir ν lam u x₀)) /
                ‖x₀ - reflectDir ν lam y‖ ^ ((N : ℝ) + s * p₂) :=
              div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ ≤ (-c₀ * (pMin - 1) * min (u x₀ ^ (pMax - 2)) (u x₀ ^ (pMin - 2)) *
                (-antiSymmDiffDir ν lam u x₀)) / (6 * Real.sqrt δ) ^ αMin := by
              have hpos_num : 0 ≤ c₀ * (pMin - 1) *
                  min (u x₀ ^ (pMax - 2)) (u x₀ ^ (pMin - 2)) *
                  (-antiSymmDiffDir ν lam u x₀) := by
                have h1 : 0 ≤ min (u x₀ ^ (pMax - 2)) (u x₀ ^ (pMin - 2)) :=
                  le_min (Real.rpow_nonneg hux₀_pos.le (pMax - 2))
                    (Real.rpow_nonneg hux₀_pos.le (pMin - 2))
                have h2 : 0 ≤ pMin - 1 := by linarith [hp1.two_lt_expLowerBound]
                have h3 : 0 ≤ -antiSymmDiffDir ν lam u x₀ := by linarith
                exact mul_nonneg (mul_nonneg (mul_nonneg hc₀_pos.le h2) h1) h3
              have heq_neg : -c₀ * (pMin - 1) * min (u x₀ ^ (pMax - 2)) (u x₀ ^ (pMin - 2)) *
                  (-antiSymmDiffDir ν lam u x₀) =
                  -(c₀ * (pMin - 1) * min (u x₀ ^ (pMax - 2)) (u x₀ ^ (pMin - 2)) *
                    (-antiSymmDiffDir ν lam u x₀)) := by ring
              rw [heq_neg, neg_div, neg_div, neg_le_neg_iff]
              exact div_le_div_of_nonneg_left hpos_num hden_pos hden_le
        _ = -cBall := by dsimp [cBall]; ring
    rw [huy_zero, sub_zero] at hterm1
    rw [huy_zero, sub_zero, sub_zero]
    linarith
  have hop_le := fracVarPLaplacian_sub_le_neg_of_ball hp1 hp2 hν lam hu_reg hu_tail hu_bounds
    hx₀H hx₀_neg.le hx₀_min hr_pos hcBall_pos hball_sub_H hball_sep hball_le
  have hvol_eq : volume.real (Metric.ball z₀ r) =
      (Real.sqrt δ / 2) ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      volume.addHaar_ball z₀ hr_pos.le, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr_pos.le N)]
  have h6_rpow : (6 * Real.sqrt δ) ^ αMin = (6 : ℝ) ^ αMin * δ ^ ((s * pMin) / 2) *
      (Real.sqrt δ) ^ N := by
    have h6_pos : (0 : ℝ) < 6 := by norm_num
    rw [Real.mul_rpow h6_pos.le hsqrt_pos.le]
    have hsqrt_pow : (Real.sqrt δ) ^ αMin =
        (Real.sqrt δ) ^ (N : ℝ) * (Real.sqrt δ) ^ (s * pMin) := by
      dsimp [αMin]
      exact Real.rpow_add hsqrt_pos (N : ℝ) (s * pMin)
    have hsqrt_sp : (Real.sqrt δ) ^ (s * pMin) = δ ^ ((s * pMin) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ_pos.le]
      congr 1; ring
    rw [hsqrt_pow, hsqrt_sp, Real.rpow_natCast]
    ring
  have hscale : (Real.sqrt δ / 2) ^ N / (6 * Real.sqrt δ) ^ αMin =
      ((1 / 2 : ℝ) ^ N / (6 : ℝ) ^ αMin) * δ ^ (-(s * pMin) / 2) := by
    rw [h6_rpow]
    have hsr : (Real.sqrt δ) ^ N ≠ 0 := pow_ne_zero N hsqrt_pos.ne'
    have hneg_pow : δ ^ (-(s * pMin) / 2) = (δ ^ ((s * pMin) / 2))⁻¹ := by
      rw [show -(s * pMin) / 2 = -((s * pMin) / 2) by ring, Real.rpow_neg hδ_pos.le]
    have hdiv_pow : (Real.sqrt δ / 2) ^ N = (1 / 2 : ℝ) ^ N * (Real.sqrt δ) ^ N := by ring
    rw [hdiv_pow, hneg_pow]
    field_simp [hsr, (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6) αMin).ne',
      (Real.rpow_pos_of_pos hδ_pos ((s * pMin) / 2)).ne']
  have hprod_eq : -cBall * volume.real (Metric.ball z₀ r) =
      C₁ * min (u x₀ ^ (pMax - 2)) (u x₀ ^ (pMin - 2)) *
        δ ^ (-(s * pMin) / 2) * antiSymmDiffDir ν lam u x₀ := by
    dsimp [cBall, C₁, αMin]
    rw [hvol_eq]
    calc
      -(c₀ * (pMin - 1) * min (u x₀ ^ (pMax - 2)) (u x₀ ^ (pMin - 2)) *
            (-antiSymmDiffDir ν lam u x₀) / (6 * Real.sqrt δ) ^ ((N : ℝ) + s * pMin)) *
          ((Real.sqrt δ / 2) ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))
          = c₀ * (pMin - 1) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
              min (u x₀ ^ (pMax - 2)) (u x₀ ^ (pMin - 2)) *
              ((Real.sqrt δ / 2) ^ N / (6 * Real.sqrt δ) ^ αMin) *
              antiSymmDiffDir ν lam u x₀ := by
            dsimp [αMin]; ring
      _ = C₁ * min (u x₀ ^ (pMax - 2)) (u x₀ ^ (pMin - 2)) *
            δ ^ (-(s * pMin) / 2) * antiSymmDiffDir ν lam u x₀ := by
            rw [hscale]
            dsimp [C₁, αMin]
            ring
  rwa [hprod_eq] at hop_le

private theorem exists_neg_start_movingPlanes_ball {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {u q : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hu_in : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x ∈ Set.Ioo 0 m)
    (hu_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x = 0)
    (hq_gt : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, 1 < q x)
    (hq_ge : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, expUpperBound p - 1 ≤ q x)
    (hq_rad : ∀ x y, ‖x‖ ≤ ‖y‖ → q x ≤ q y)
    (hu_sol : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      fracVarPLaplacian s p u x = u x ^ q x)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) :
    ∃ δ₀ > 0, δ₀ < 1 / 36 ∧ ∀ lam ∈ Set.Icc (-1 : ℝ) (-1 + δ₀),
      ∀ x ∈ leftHalfSpaceDir ν lam, 0 ≤ antiSymmDiffDir ν lam u x := by
  have : NeZero N := hp1.neZero
  have hu_bounds : ∀ z, u z ∈ Set.Icc 0 m := by
    intro z
    by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1
    · exact ⟨(hu_in z hz).1.le, (hu_in z hz).2.le⟩
    · rw [hu_out z hz]
      exact ⟨le_rfl, hp1.m_pos.le⟩
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ lam ∈ Set.Icc (-1 : ℝ) (-1 + 1 / (36 * ((n : ℝ) + 2))),
      ∃ x ∈ leftHalfSpaceDir ν lam, antiSymmDiffDir ν lam u x < 0 := by
    intro n
    have hn_pos : 0 < 1 / (36 * ((n : ℝ) + 2)) := by positivity
    have hn_lt : 1 / (36 * ((n : ℝ) + 2)) < 1 / 36 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact hnot (1 / (36 * ((n : ℝ) + 2))) hn_pos hn_lt
  choose lam_seq hlam_mem x_raw hx_raw_half hx_raw_neg using hex
  have hmin_ex : ∀ n : ℕ, ∃ x₀ ∈ leftHalfSpaceDir ν (lam_seq n) ∩
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      (∀ y ∈ leftHalfSpaceDir ν (lam_seq n),
        antiSymmDiffDir ν (lam_seq n) u x₀ ≤ antiSymmDiffDir ν (lam_seq n) u y) ∧
      antiSymmDiffDir ν (lam_seq n) u x₀ < 0 := by
    intro n
    have hout_n : ∀ y ∈ leftHalfSpaceDir ν (lam_seq n) \
        Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        0 ≤ antiSymmDiffDir ν (lam_seq n) u y := by
      intro y hy
      rw [antiSymmDiffDir_apply, hu_out y hy.2, sub_zero]
      exact (hu_bounds _).1
    have hx_raw_ball : x_raw n ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
      by_contra hnb
      linarith [hout_n (x_raw n) ⟨hx_raw_half n, hnb⟩, hx_raw_neg n]
    let Ωn : Set (EuclideanSpace ℝ (Fin N)) :=
      leftHalfSpaceDir ν (lam_seq n) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1
    have hcomp : IsCompact (closure Ωn) :=
      (Metric.isBounded_ball.subset Set.inter_subset_right).isCompact_closure
    let w : EuclideanSpace ℝ (Fin N) → ℝ := antiSymmDiffDir ν (lam_seq n) u
    have hw_cont : Continuous w := (hu_reg.antiSymmDiffDir hν (lam_seq n)).continuous
    obtain ⟨x₀, hx₀_cl, hx₀_min⟩ := hcomp.exists_isMinOn
      ⟨x_raw n, subset_closure ⟨hx_raw_half n, hx_raw_ball⟩⟩ hw_cont.continuousOn
    have hx₀_lt : w x₀ < 0 :=
      (hx₀_min (subset_closure ⟨hx_raw_half n, hx_raw_ball⟩)).trans_lt (hx_raw_neg n)
    have hcl_sub : closure Ωn ⊆ {y | inner ℝ y ν ≤ lam_seq n} := by
      have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin N) | inner ℝ y ν ≤ lam_seq n} :=
        isClosed_le (continuous_id.inner continuous_const) continuous_const
      refine hclosed.closure_subset_iff.mpr fun y hy ↦ ?_
      exact ((mem_leftHalfSpaceDir_iff ν (lam_seq n) y).mp hy.1).le
    have hx₀_ne_lam : inner ℝ x₀ ν ≠ lam_seq n := by
      intro heq
      have hz := antiSymmDiffDir_eq_zero_of_mem_splittingPlaneDir hν (lam_seq n) u
        ((mem_splittingPlaneDir_iff ν (lam_seq n) x₀).mpr heq)
      change w x₀ = 0 at hz
      linarith
    have hx₀_half : x₀ ∈ leftHalfSpaceDir ν (lam_seq n) :=
      (mem_leftHalfSpaceDir_iff ν (lam_seq n) x₀).mpr
        (lt_of_le_of_ne (hcl_sub hx₀_cl) hx₀_ne_lam)
    have hx₀_ball : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
      by_contra hnb
      linarith [hout_n x₀ ⟨hx₀_half, hnb⟩]
    refine ⟨x₀, ⟨hx₀_half, hx₀_ball⟩, fun y hy ↦ ?_, hx₀_lt⟩
    by_cases hy_cl : y ∈ closure Ωn
    · exact hx₀_min hy_cl
    · have hy_not_ball : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := fun hb ↦
        hy_cl (subset_closure ⟨hy, hb⟩)
      linarith [hout_n y ⟨hy, hy_not_ball⟩]
  choose x_seq hx_seq_mem hx_seq_min hx_seq_neg using hmin_ex
  have hlam_gt : ∀ n : ℕ, -1 < lam_seq n := by
    intro n
    have hxH := (mem_leftHalfSpaceDir_iff ν (lam_seq n) (x_seq n)).mp (hx_seq_mem n).1
    have hxB := (hx_seq_mem n).2
    rw [Metric.mem_ball, dist_zero_right] at hxB
    have habs : |inner ℝ (x_seq n) ν| ≤ ‖x_seq n‖ := by
      simpa [hν, mul_one] using abs_real_inner_le_norm (x_seq n) ν
    linarith [(abs_le.mp habs).1]
  have hu_unif : UniformContinuousOn u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    (isCompact_closedBall 0 1).uniformContinuousOn_of_continuous hu_reg.continuous.continuousOn
  obtain ⟨η, hη_pos, hη_unif⟩ := Metric.uniformContinuousOn_iff.mp hu_unif (1 / 2) (by norm_num)
  let pMin : ℝ := expLowerBound p
  let pMax : ℝ := expUpperBound p
  let c₀ : ℝ := mvtSignedPowConst pMin pMax
  let C₁ : ℝ := c₀ * (pMin - 1) * (1 / 2 : ℝ) ^ N *
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) /
    (6 : ℝ) ^ ((N : ℝ) + s * pMin)
  have hC₁_pos : 0 < C₁ := by
    have hc₀ : 0 < c₀ := mvtSignedPowConst_pos hp1.two_lt_expLowerBound
      hp1.expLowerBound_le_expUpperBound
    have hpmin : 0 < pMin - 1 := by linarith [hp1.two_lt_expLowerBound]
    have hvol : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
        measure_ball_lt_top.ne
    have hden : 0 < (6 : ℝ) ^ ((N : ℝ) + s * pMin) := Real.rpow_pos_of_pos (by norm_num) _
    dsimp [C₁]
    positivity
  let M : ℝ := 3 * (2 : ℝ) ^ (pMax - 2)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let αExp : ℝ := (s * pMin) / 2
  have hαExp_pos : 0 < αExp := by
    have hs : 0 < s := hp1.s_pos
    have hp : 0 < pMin := lt_trans zero_lt_two hp1.two_lt_expLowerBound
    dsimp [αExp]; positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max (1 / η) (((M + 1) / C₁) ^ (1 / αExp) + 1))
  let n : ℕ := K₀ + 2
  let δ : ℝ := lam_seq n + 1
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith [hlam_gt n]
  have hδ_le_n : δ ≤ 1 / (36 * ((n : ℝ) + 2)) := by
    dsimp [δ]; linarith [(hlam_mem n).2]
  have hδ_lt : δ < 1 / 36 := by
    have : 1 / (36 * ((n : ℝ) + 2)) < 1 / 36 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hδ_lt_η : δ < η := by
    have h1 : 1 / η < (n : ℝ) := (le_max_left _ _).trans_lt (hK₀.trans (by
      dsimp [n]; push_cast; linarith))
    have h2 : 1 / (36 * ((n : ℝ) + 2)) < 1 / (n : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h3 : 1 / (n : ℝ) < η := by
      rw [div_lt_iff₀ (by positivity)] at h1 ⊢
      linarith
    linarith
  have hx_norm_gt : 1 - δ < ‖x_seq n‖ := by
    have hxH := (mem_leftHalfSpaceDir_iff ν (lam_seq n) (x_seq n)).mp (hx_seq_mem n).1
    have habs : |inner ℝ (x_seq n) ν| ≤ ‖x_seq n‖ := by
      simpa [hν, mul_one] using abs_real_inner_le_norm (x_seq n) ν
    dsimp [δ] at hxH ⊢
    linarith [(abs_le.mp habs).1]
  have hx_norm_pos : 0 < ‖x_seq n‖ := by linarith
  let b_pt : EuclideanSpace ℝ (Fin N) := ‖x_seq n‖⁻¹ • x_seq n
  have hb_norm : ‖b_pt‖ = 1 := by
    dsimp [b_pt]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_norm_pos),
      inv_mul_cancel₀ hx_norm_pos.ne']
  have hb_not_ball : b_pt ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hb_norm, not_lt]
  have hub_zero : u b_pt = 0 := hu_out b_pt hb_not_ball
  have hdist_xb : dist (x_seq n) b_pt < η := by
    rw [dist_eq_norm]
    have hsub : x_seq n - b_pt = (‖x_seq n‖ - 1) • b_pt := by
      dsimp [b_pt]
      rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hx_norm_pos.ne', one_smul]
    have hx_lt1 : ‖x_seq n‖ < 1 := by
      have := (hx_seq_mem n).2
      rwa [Metric.mem_ball, dist_zero_right] at this
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith), hb_norm, mul_one]
    linarith
  have hux_le_half : u (x_seq n) ≤ 1 / 2 := by
    have hclose := hη_unif (x_seq n)
      (Metric.ball_subset_closedBall (hx_seq_mem n).2)
      b_pt (by rw [Metric.mem_closedBall, dist_zero_right, hb_norm]) hdist_xb
    rw [hub_zero, Real.dist_eq, sub_zero, abs_of_pos (hu_in _ (hx_seq_mem n).2).1] at hclose
    exact hclose.le
  have hux_pos : 0 < u (x_seq n) := (hu_in _ (hx_seq_mem n).2).1
  have hux_lt1 : u (x_seq n) < 1 := (hu_in _ (hx_seq_mem n).2).2.trans hp1.m_lt_one
  have hop_ge := ball_pde_operator_diff_ge hp2 hu_in hp1.m_lt_one hq_gt hq_rad hu_sol
    hν (by linarith) (hx_seq_mem n).1 (hx_seq_mem n).2 (hx_seq_neg n).le
  have hop_le := step1_j2_lower_bound hp1 hp2 hu_reg hu_tail hu_in hu_out hν
    (hlam_gt n) (by dsimp [δ] at hδ_lt; linarith)
    (hx_seq_mem n).1 (hx_seq_mem n).2 (hx_seq_min n) (hx_seq_neg n)
  dsimp only at hop_le
  have hw_neg : antiSymmDiffDir ν (lam_seq n) u (x_seq n) < 0 := hx_seq_neg n
  have hcomb : C₁ * min (u (x_seq n) ^ (pMax - 2)) (u (x_seq n) ^ (pMin - 2)) *
      δ ^ (-(s * pMin) / 2) ≤ q (x_seq n) * u (x_seq n) ^ (q (x_seq n) - 1) := by
    have hmul := hop_ge.trans hop_le
    nlinarith
  have hmin_eq : min (u (x_seq n) ^ (pMax - 2)) (u (x_seq n) ^ (pMin - 2)) =
      u (x_seq n) ^ (pMax - 2) :=
    min_eq_left (Real.rpow_le_rpow_of_exponent_ge hux_pos hux_lt1.le
      (by linarith [hp1.expLowerBound_le_expUpperBound]))
  have hC₁_bound : C₁ * δ ^ (-αExp) ≤ M := by
    have hupow_pos : 0 < u (x_seq n) ^ (pMax - 2) := Real.rpow_pos_of_pos hux_pos _
    have hright : q (x_seq n) * u (x_seq n) ^ (q (x_seq n) - 1) ≤
        M * u (x_seq n) ^ (pMax - 2) := by
      have hexp_diff : 0 ≤ (q (x_seq n) - 1) - (pMax - 2) := by
        linarith [hq_ge _ (hx_seq_mem n).2]
      have hsplit_pow : u (x_seq n) ^ (q (x_seq n) - 1) =
          u (x_seq n) ^ ((q (x_seq n) - 1) - (pMax - 2)) * u (x_seq n) ^ (pMax - 2) := by
        rw [← Real.rpow_add hux_pos]
        congr 1; ring
      have hsub_le_half : u (x_seq n) ^ ((q (x_seq n) - 1) - (pMax - 2)) ≤
          (1 / 2 : ℝ) ^ ((q (x_seq n) - 1) - (pMax - 2)) :=
        Real.rpow_le_rpow hux_pos.le hux_le_half hexp_diff
      have hhalf_split : (1 / 2 : ℝ) ^ ((q (x_seq n) - 1) - (pMax - 2)) =
          (2 : ℝ) ^ (pMax - 2) * (1 / 2 : ℝ) ^ (q (x_seq n) - 1) := by
        have hpos2 : (0 : ℝ) < 1 / 2 := by norm_num
        rw [sub_eq_add_neg, Real.rpow_add hpos2, mul_comm]
        congr 1
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
      have hq_nonneg : 0 ≤ q (x_seq n) := by linarith [hq_gt _ (hx_seq_mem n).2]
      have h3 := rpow_mul_half_rpow_le_three (hq_gt _ (hx_seq_mem n).2).le
      rw [hsplit_pow]
      calc
        q (x_seq n) * (u (x_seq n) ^ ((q (x_seq n) - 1) - (pMax - 2)) *
            u (x_seq n) ^ (pMax - 2))
            ≤ q (x_seq n) * ((1 / 2 : ℝ) ^ ((q (x_seq n) - 1) - (pMax - 2)) *
                u (x_seq n) ^ (pMax - 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hsub_le_half hupow_pos.le) hq_nonneg
        _ = (2 : ℝ) ^ (pMax - 2) * (q (x_seq n) * (1 / 2 : ℝ) ^ (q (x_seq n) - 1)) *
              u (x_seq n) ^ (pMax - 2) := by
              rw [hhalf_split]; ring
        _ ≤ M * u (x_seq n) ^ (pMax - 2) := by
              dsimp [M]
              nlinarith [mul_pos (Real.rpow_pos_of_pos zero_lt_two (pMax - 2)) hupow_pos]
    rw [hmin_eq] at hcomb
    have hleft_eq : C₁ * u (x_seq n) ^ (pMax - 2) * δ ^ (-(s * pMin) / 2) =
        (C₁ * δ ^ (-αExp)) * u (x_seq n) ^ (pMax - 2) := by
      rw [show -αExp = -(s * pMin) / 2 by dsimp [αExp]; ring]
      ring
    rw [hleft_eq] at hcomb
    exact le_of_mul_le_mul_right (hcomb.trans hright) hupow_pos
  have hδ_large : ((M + 1) / C₁) ^ (1 / αExp) < δ⁻¹ := by
    have h1 : ((M + 1) / C₁) ^ (1 / αExp) < (n : ℝ) := by
      have hlt_K₀ : ((M + 1) / C₁) ^ (1 / αExp) + 1 < (K₀ : ℝ) :=
        (le_max_right _ _).trans_lt hK₀
      dsimp [n]; push_cast; linarith
    have h2 : (n : ℝ) < δ⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ hδ_pos]
      have h3 : 1 / (36 * ((n : ℝ) + 2)) < 1 / (n : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have h4 : δ * (n : ℝ) < 1 := (lt_div_iff₀ (by positivity)).mp (hδ_le_n.trans_lt h3)
      linarith
    exact h1.trans h2
  have hpow_gt : (M + 1) / C₁ < δ ^ (-αExp) := by
    have hpos_base : 0 ≤ (M + 1) / C₁ := by positivity
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hpos_base _) hδ_large hαExp_pos
    rw [← Real.rpow_mul hpos_base, one_div_mul_cancel hαExp_pos.ne', Real.rpow_one,
      Real.inv_rpow hδ_pos.le, ← Real.rpow_neg hδ_pos.le] at h1
    exact h1
  have hcontra : M + 1 < C₁ * δ ^ (-αExp) := by
    rwa [div_lt_iff₀ hC₁_pos, mul_comm] at hpow_gt
  linarith

private theorem movingPlanes_ball_up_to_zero {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {u q : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hu_in : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x ∈ Set.Ioo 0 m)
    (hu_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x = 0)
    (hq_cont : ContinuousOn q (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))
    (hq_gt : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, 1 < q x)
    (hq_ge : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, expUpperBound p - 1 ≤ q x)
    (hq_rad : ∀ x y, ‖x‖ ≤ ‖y‖ → q x ≤ q y)
    (hu_sol : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      fracVarPLaplacian s p u x = u x ^ q x)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) :
    ∀ lam < 0, ∀ x ∈ leftHalfSpaceDir ν lam, 0 ≤ antiSymmDiffDir ν lam u x := by
  have : NeZero N := hp1.neZero
  have hu_bounds : ∀ z, u z ∈ Set.Icc 0 m := by
    intro z
    by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1
    · exact ⟨(hu_in z hz).1.le, (hu_in z hz).2.le⟩
    · rw [hu_out z hz]
      exact ⟨le_rfl, hp1.m_pos.le⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, hstart⟩ := exists_neg_start_movingPlanes_ball hp1 hp2
    hu_reg hu_tail hu_in hu_out hq_gt hq_ge hq_rad hu_sol hν
  let Λ : Set ℝ := {lam : ℝ | lam ≤ 0 ∧
    ∀ μ ≤ lam, ∀ x ∈ leftHalfSpaceDir ν μ, 0 ≤ antiSymmDiffDir ν μ u x}
  have hΛ_ne : Λ.Nonempty := by
    refine ⟨-1 + δ₀, by linarith, fun μ hμ x hx ↦ ?_⟩
    rcases le_or_gt μ (-1) with hμ1 | hμ1
    · have hx_not_ball : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
        rw [Metric.mem_ball, dist_zero_right, not_lt]
        have hxH := (mem_leftHalfSpaceDir_iff ν μ x).mp hx
        have habs : |inner ℝ x ν| ≤ ‖x‖ := by
          simpa [hν, mul_one] using abs_real_inner_le_norm x ν
        linarith [(abs_le.mp habs).1]
      rw [antiSymmDiffDir_apply, hu_out x hx_not_ball, sub_zero]
      exact (hu_bounds _).1
    · exact hstart μ ⟨hμ1.le, hμ⟩ x hx
  have hΛ_bdd : BddAbove Λ := ⟨0, fun _ h ↦ h.1⟩
  let lam₀ : ℝ := sSup Λ
  have hlam₀_le_zero : lam₀ ≤ 0 := csSup_le hΛ_ne fun _ h ↦ h.1
  have hstart_in_Λ : -1 + δ₀ ∈ Λ := by
    refine ⟨by linarith, fun μ hμ x hx ↦ ?_⟩
    rcases le_or_gt μ (-1) with hμ1 | hμ1
    · have hx_not_ball : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
        rw [Metric.mem_ball, dist_zero_right, not_lt]
        have hxH := (mem_leftHalfSpaceDir_iff ν μ x).mp hx
        have habs : |inner ℝ x ν| ≤ ‖x‖ := by
          simpa [hν, mul_one] using abs_real_inner_le_norm x ν
        linarith [(abs_le.mp habs).1]
      rw [antiSymmDiffDir_apply, hu_out x hx_not_ball, sub_zero]
      exact (hu_bounds _).1
    · exact hstart μ ⟨hμ1.le, hμ⟩ x hx
  have hlam₀_ge_start : -1 + δ₀ ≤ lam₀ := le_csSup hΛ_bdd hstart_in_Λ
  have hlam₀_mem : lam₀ ∈ Λ := by
    refine ⟨hlam₀_le_zero, fun μ hμ x hx ↦ ?_⟩
    rcases lt_or_eq_of_le hμ with hlt | rfl
    · obtain ⟨lam, hlam_mem, hlt_lam⟩ := exists_lt_of_lt_csSup hΛ_ne hlt
      exact hlam_mem.2 μ hlt_lam.le x hx
    · have hx_in : inner ℝ x ν < lam₀ := (mem_leftHalfSpaceDir_iff ν lam₀ x).mp hx
      have hcont_w : Continuous (fun r : ℝ ↦ antiSymmDiffDir ν r u x) := by
        simp only [antiSymmDiffDir_def, reflectedFunDir_def, reflectDir_def]
        exact (hu_reg.continuous.comp (continuous_const.add
          ((continuous_const.mul (continuous_id.sub continuous_const)).smul continuous_const))).sub
          continuous_const
      refine ge_of_tendsto
        ((hcont_w.tendsto lam₀).mono_left (nhdsWithin_le_nhds (s := Set.Iio lam₀))) ?_
      filter_upwards [Ioo_mem_nhdsLT hx_in] with r hr
      obtain ⟨lam, hlam_mem, hlt_lam⟩ := exists_lt_of_lt_csSup hΛ_ne hr.2
      exact hlam_mem.2 r hlt_lam.le x ((mem_leftHalfSpaceDir_iff ν r x).mpr hr.1)
  suffices hlam₀_eq : lam₀ = 0 by
    intro lam hlam x hx
    rw [← hlam₀_eq] at hlam
    exact hlam₀_mem.2 lam hlam.le x hx
  by_contra hlam₀_ne
  have hlam₀_neg : lam₀ < 0 := lt_of_le_of_ne hlam₀_le_zero hlam₀_ne
  have hlam₀_gt_neg1 : -1 < lam₀ := by linarith [hδ₀_pos, hlam₀_ge_start]
  have hw₀_nonneg : ∀ x ∈ leftHalfSpaceDir ν lam₀, 0 ≤ antiSymmDiffDir ν lam₀ u x :=
    hlam₀_mem.2 lam₀ le_rfl
  let Ω₀ : Set (EuclideanSpace ℝ (Fin N)) :=
    leftHalfSpaceDir ν lam₀ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1
  have hw₀_pos_Ω₀ : ∀ x ∈ Ω₀, 0 < antiSymmDiffDir ν lam₀ u x := by
    intro x hx
    refine lt_of_le_of_ne (hw₀_nonneg x hx.1) (Ne.symm ?_)
    intro hzero
    have hH_open : IsOpen (leftHalfSpaceDir ν lam₀) := by
      have heq : leftHalfSpaceDir ν lam₀ = (fun y ↦ inner ℝ y ν) ⁻¹' Iio lam₀ := by
        ext y; simp [mem_leftHalfSpaceDir_iff]
      rw [heq]; exact isOpen_Iio.preimage (continuous_id.inner continuous_const)
    have hae := (antiSymmStrongMaxPrincipleDir hν lam₀ hp1 hp2 hu_reg hu_tail hu_bounds
      (hH_open.inter Metric.isOpen_ball)
      (Metric.isBounded_ball.subset Set.inter_subset_right)
      Set.inter_subset_left
      (fun y hy ↦ ball_pde_operator_diff_ge_nonneg hp2 hu_in hp1.m_lt_one hq_gt hq_rad hu_sol
        hν hlam₀_le_zero hy.1 hy.2 (hw₀_nonneg y hy.1))
      (fun y hy ↦ hw₀_nonneg y hy.1)).2 ⟨x, hx, hzero⟩
    have hw_all_zero : ∀ y, antiSymmDiffDir ν lam₀ u y = 0 := by
      have hw_cont : Continuous (antiSymmDiffDir ν lam₀ u) :=
        (hu_reg.antiSymmDiffDir hν lam₀).continuous
      intro y
      by_contra hne
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp
        (hw_cont.continuousAt.eventually (isOpen_ne.mem_nhds hne))
      have hsub_null : Metric.ball y r ⊆ {z | antiSymmDiffDir ν lam₀ u z ≠ 0} :=
        fun _ hz ↦ hr_ball hz
      exact (Metric.measure_ball_pos volume y hr_pos).ne'
        (MeasureTheory.measure_mono_null hsub_null (MeasureTheory.ae_iff.mp hae))
    let y_test : EuclideanSpace ℝ (Fin N) := -ν
    have hy_norm : ‖y_test‖ = 1 := by simp [y_test, norm_neg, hν]
    have huy_zero : u y_test = 0 := hu_out y_test
      (by rw [Metric.mem_ball, dist_zero_right, hy_norm, not_lt])
    have href_ball : reflectDir ν lam₀ y_test ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      have href_eq : reflectDir ν lam₀ y_test = (2 * lam₀ + 1) • ν := by
        dsimp [y_test]
        rw [reflectDir_def, inner_neg_left, real_inner_self_eq_norm_sq, hν, one_pow]
        ext i
        simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [href_eq, norm_smul, Real.norm_eq_abs, hν, mul_one, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hpos_val : 0 < antiSymmDiffDir ν lam₀ u y_test := by
      rw [antiSymmDiffDir_apply, reflectedFunDir_apply, huy_zero, sub_zero]
      exact (hu_in _ href_ball).1
    linarith [hw_all_zero y_test]
  have hex_seq : ∀ k : ℕ, ∃ lam ∈ Set.Ioo lam₀ 0,
      lam < lam₀ + (-lam₀) / (2 * ((k : ℝ) + 2)) ∧
      ∃ x ∈ leftHalfSpaceDir ν lam ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        (∀ y ∈ leftHalfSpaceDir ν lam,
          antiSymmDiffDir ν lam u x ≤ antiSymmDiffDir ν lam u y) ∧
        antiSymmDiffDir ν lam u x < 0 := by
    intro k
    have hneg_lam₀_pos : 0 < -lam₀ := neg_pos.mpr hlam₀_neg
    let b : ℝ := lam₀ + (-lam₀) / (2 * ((k : ℝ) + 2))
    let b' : ℝ := lam₀ + (-lam₀) / (2 * ((k : ℝ) + 3))
    have hb'_gt : lam₀ < b' := by
      have : 0 < (-lam₀) / (2 * ((k : ℝ) + 3)) := by positivity
      dsimp [b']; linarith
    have hb'_lt_b : b' < b := by
      have hdiv : (-lam₀) / (2 * ((k : ℝ) + 3)) < (-lam₀) / (2 * ((k : ℝ) + 2)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      dsimp [b', b]; linarith
    have hb_lt0 : b < 0 := by
      have hdiv : (-lam₀) / (2 * ((k : ℝ) + 2)) < -lam₀ := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      dsimp [b]; linarith
    have hex_raw : ∃ lam ∈ Set.Ioo lam₀ b,
        ∃ x ∈ leftHalfSpaceDir ν lam, antiSymmDiffDir ν lam u x < 0 := by
      by_contra hnone
      push Not at hnone
      have hb'_in_Λ : b' ∈ Λ := by
        refine ⟨(hb'_lt_b.trans hb_lt0).le, fun μ hμ x hx ↦ ?_⟩
        rcases le_or_gt μ lam₀ with hle | hgt
        · exact hlam₀_mem.2 μ hle x hx
        · exact hnone μ ⟨hgt, hμ.trans_lt hb'_lt_b⟩ x hx
      linarith [le_csSup hΛ_bdd hb'_in_Λ]
    obtain ⟨lam, hlam_Ioo, x_raw, hx_raw_half, hx_raw_neg⟩ := hex_raw
    have hout_lam : ∀ y ∈ leftHalfSpaceDir ν lam \ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        0 ≤ antiSymmDiffDir ν lam u y := by
      intro y hy
      rw [antiSymmDiffDir_apply, hu_out y hy.2, sub_zero]
      exact (hu_bounds _).1
    have hx_raw_ball : x_raw ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
      by_contra hnb
      linarith [hout_lam x_raw ⟨hx_raw_half, hnb⟩]
    let Ωlam : Set (EuclideanSpace ℝ (Fin N)) :=
      leftHalfSpaceDir ν lam ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1
    have hcomp : IsCompact (closure Ωlam) :=
      (Metric.isBounded_ball.subset Set.inter_subset_right).isCompact_closure
    let w : EuclideanSpace ℝ (Fin N) → ℝ := antiSymmDiffDir ν lam u
    have hw_cont : Continuous w := (hu_reg.antiSymmDiffDir hν lam).continuous
    obtain ⟨x_min, hx_cl, hx_min⟩ := hcomp.exists_isMinOn
      ⟨x_raw, subset_closure ⟨hx_raw_half, hx_raw_ball⟩⟩ hw_cont.continuousOn
    have hx_lt : w x_min < 0 :=
      (hx_min (subset_closure ⟨hx_raw_half, hx_raw_ball⟩)).trans_lt hx_raw_neg
    have hcl_sub : closure Ωlam ⊆ {y | inner ℝ y ν ≤ lam} := by
      have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin N) | inner ℝ y ν ≤ lam} :=
        isClosed_le (continuous_id.inner continuous_const) continuous_const
      refine hclosed.closure_subset_iff.mpr fun y hy ↦ ?_
      exact ((mem_leftHalfSpaceDir_iff ν lam y).mp hy.1).le
    have hx_ne_lam : inner ℝ x_min ν ≠ lam := by
      intro heq
      have hz := antiSymmDiffDir_eq_zero_of_mem_splittingPlaneDir hν lam u
        ((mem_splittingPlaneDir_iff ν lam x_min).mpr heq)
      change w x_min = 0 at hz
      linarith
    have hx_half : x_min ∈ leftHalfSpaceDir ν lam :=
      (mem_leftHalfSpaceDir_iff ν lam x_min).mpr
        (lt_of_le_of_ne (hcl_sub hx_cl) hx_ne_lam)
    have hx_ball : x_min ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
      by_contra hnb
      linarith [hout_lam x_min ⟨hx_half, hnb⟩]
    refine ⟨lam, ⟨hlam_Ioo.1, hlam_Ioo.2.trans hb_lt0⟩, hlam_Ioo.2,
      x_min, ⟨hx_half, hx_ball⟩, fun y hy ↦ ?_, hx_lt⟩
    by_cases hy_cl : y ∈ closure Ωlam
    · exact hx_min hy_cl
    · have hy_not_ball : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := fun hb ↦
        hy_cl (subset_closure ⟨hy, hb⟩)
      linarith [hout_lam y ⟨hy, hy_not_ball⟩]
  choose lam_seq hlam_Ioo hlam_ub x_seq hx_seq_mem hx_seq_min hx_seq_neg using hex_seq
  have hlam_tendsto : Tendsto lam_seq atTop (𝓝 lam₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun k : ℕ ↦ lam₀ + (-lam₀) / (2 * ((k : ℝ) + 2))) ?_
      (fun k ↦ (hlam_Ioo k).1.le) (fun k ↦ (hlam_ub k).le)
    have hdiv_tendsto : Tendsto (fun k : ℕ ↦ (-lam₀) / (2 * ((k : ℝ) + 2))) atTop (𝓝 0) := by
      refine Tendsto.const_div_atTop ?_ (-lam₀)
      exact Tendsto.const_mul_atTop two_pos
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.add hdiv_tendsto
  obtain ⟨x₀, hx₀_cb, φ, hφ_mono, hxφ_tendsto⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1).tendsto_subseq
      fun k ↦ Metric.ball_subset_closedBall (hx_seq_mem k).2
  have hlamφ_tendsto : Tendsto (lam_seq ∘ φ) atTop (𝓝 lam₀) :=
    hlam_tendsto.comp hφ_mono.tendsto_atTop
  have hw₀_x₀_le : antiSymmDiffDir ν lam₀ u x₀ ≤ 0 := by
    have href_q : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ reflectDir ν q.1 q.2) :=
      continuous_snd.add
        ((continuous_const.mul (continuous_fst.sub
          (continuous_snd.inner continuous_const))).smul continuous_const)
    have h1 : Tendsto (fun k ↦ u (reflectDir ν (lam_seq (φ k)) (x_seq (φ k)))) atTop
        (𝓝 (u (reflectDir ν lam₀ x₀))) :=
      (hu_reg.continuous.tendsto _).comp
        ((href_q.tendsto (lam₀, x₀)).comp (hlamφ_tendsto.prodMk_nhds hxφ_tendsto))
    have h2 : Tendsto (fun k ↦ u (x_seq (φ k))) atTop (𝓝 (u x₀)) :=
      (hu_reg.continuous.tendsto x₀).comp hxφ_tendsto
    have hw_tendsto : Tendsto (fun k ↦ antiSymmDiffDir ν (lam_seq (φ k)) u (x_seq (φ k))) atTop
        (𝓝 (antiSymmDiffDir ν lam₀ u x₀)) := h1.sub h2
    exact le_of_tendsto hw_tendsto (Eventually.of_forall fun k ↦ (hx_seq_neg (φ k)).le)
  have hx₀_in_le : inner ℝ x₀ ν ≤ lam₀ :=
    le_of_tendsto_of_tendsto (((continuous_id.inner continuous_const).tendsto x₀).comp hxφ_tendsto)
      hlamφ_tendsto (Eventually.of_forall fun k ↦
        ((mem_leftHalfSpaceDir_iff ν (lam_seq (φ k)) (x_seq (φ k))).mp (hx_seq_mem (φ k)).1).le)
  have hx₀_plane : x₀ ∈ splittingPlaneDir ν lam₀ := by
    rw [mem_splittingPlaneDir_iff]
    by_contra hx₀_ne
    have hx₀_half : x₀ ∈ leftHalfSpaceDir ν lam₀ :=
      (mem_leftHalfSpaceDir_iff ν lam₀ x₀).mpr (lt_of_le_of_ne hx₀_in_le hx₀_ne)
    by_cases hx₀_ball : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1
    · linarith [hw₀_pos_Ω₀ x₀ ⟨hx₀_half, hx₀_ball⟩]
    · have hx₀_norm : ‖x₀‖ = 1 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hx₀_cb
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hx₀_ball
        linarith
      have hux₀_zero : u x₀ = 0 := hu_out x₀ hx₀_ball
      have href_ball : reflectDir ν lam₀ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        have hsq := norm_sub_reflectDir_sq_sub hν lam₀ x₀ 0
        have hiso : ‖x₀ - reflectDir ν lam₀ 0‖ = ‖reflectDir ν lam₀ x₀‖ := by
          simpa [dist_eq_norm, reflectDir_involutive hν lam₀ x₀, zero_sub, norm_neg] using
            (isometry_reflectDir hν lam₀).dist_eq (reflectDir ν lam₀ x₀) 0
        rw [hiso] at hsq
        simp only [sub_zero, inner_zero_left] at hsq
        have hneg_prod : 4 * (lam₀ - inner ℝ x₀ ν) * lam₀ < 0 :=
          mul_neg_of_pos_of_neg (by linarith [lt_of_le_of_ne hx₀_in_le hx₀_ne]) hlam₀_neg
        nlinarith [norm_nonneg (reflectDir ν lam₀ x₀), hx₀_norm]
      have hpos_val : 0 < antiSymmDiffDir ν lam₀ u x₀ := by
        rw [antiSymmDiffDir_apply, reflectedFunDir_apply, hux₀_zero, sub_zero]
        exact (hu_in _ href_ball).1
      linarith
  let y₀_hopf : EuclideanSpace ℝ (Fin N) := ((lam₀ - 1) / 2) • ν
  have hy₀_hopf_mem : y₀_hopf ∈ Ω₀ := by
    refine ⟨?_, ?_⟩
    · rw [mem_leftHalfSpaceDir_iff]
      dsimp [y₀_hopf]
      rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, hν,
        one_pow, mul_one]
      linarith
    · rw [Metric.mem_ball, dist_zero_right]
      dsimp [y₀_hopf]
      rw [norm_smul, Real.norm_eq_abs, hν, mul_one, abs_lt]
      exact ⟨by linarith, by linarith⟩
  obtain ⟨c_hopf, hc_hopf_pos, hev_hopf⟩ := boundaryHopfEstimateDir_of_exists_pos
    hp1 hp2 hu_reg hu_tail hu_bounds hν hlamφ_tendsto hxφ_tendsto hx₀_plane
    (fun k ↦ (hx_seq_mem (φ k)).1) (fun k ↦ hx_seq_min (φ k))
    (fun k ↦ (hx_seq_neg (φ k)).le) hy₀_hopf_mem.1 (hw₀_pos_Ω₀ y₀_hopf hy₀_hopf_mem)
  have hfderiv_cont : Continuous (fderiv ℝ u) := by
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨K, t, ht, hlip⟩ := hu_reg.locallyLipschitz z
    exact (hlip.continuousOn.continuousAt ht)
  have hderiv_w : ∀ r z,
      HasFDerivAt (antiSymmDiffDir ν r u)
        (((fderiv ℝ u (reflectDir ν r z)).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
            (2 : ℝ) • ((innerSL ℝ ν).smulRight ν))) - fderiv ℝ u z) z := by
    intro r z
    have href_fderiv : HasFDerivAt (reflectDir ν r)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
          (2 : ℝ) • ((innerSL ℝ ν).smulRight ν)) z := by
      have hid_fn : reflectDir ν r = fun y ↦ y + (2 * r) • ν - (2 * inner ℝ y ν) • ν := by
        ext y
        simp only [reflectDir_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hid_fn]
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ y + (2 * r) • ν)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) z :=
        (hasFDerivAt_id z).add_const _
      have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ (2 * inner ℝ y ν) • ν)
          ((2 : ℝ) • ((innerSL ℝ ν).smulRight ν)) z := by
        have hlin : (fun y : EuclideanSpace ℝ (Fin N) ↦ (2 * inner ℝ y ν) • ν) =
            ((2 : ℝ) • ((innerSL ℝ ν).smulRight ν)) := by
          ext y i
          simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm]
          ring
        rw [hlin]
        exact ((2 : ℝ) • ((innerSL ℝ ν).smulRight ν)).hasFDerivAt
      exact h1.sub h2
    have hu1 := (hu_reg.differentiable (reflectDir ν r z)).hasFDerivAt.comp z href_fderiv
    have hu2 := (hu_reg.differentiable z).hasFDerivAt
    exact hu1.sub hu2
  have hderiv_dir_nu : ∀ r z,
      (((fderiv ℝ u (reflectDir ν r z)).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
            (2 : ℝ) • ((innerSL ℝ ν).smulRight ν))) - fderiv ℝ u z) ν =
        fderiv ℝ u (reflectDir ν r z) (-ν) - fderiv ℝ u z ν := by
    intro r z
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, hν, one_pow]
    have hvec : ν - (2 : ℝ) • (1 : ℝ) • ν = -ν := by
      ext i; simp; ring
    rw [hvec]
  have hgrad_x₀ : fderiv ℝ u (reflectDir ν lam₀ x₀) (-ν) - fderiv ℝ u x₀ ν = 0 := by
    have hlim_grad : Tendsto (fun k : ℕ ↦
        fderiv ℝ u (reflectDir ν (lam_seq (φ k)) (x_seq (φ k))) (-ν) -
          fderiv ℝ u (x_seq (φ k)) ν) atTop
        (𝓝 (fderiv ℝ u (reflectDir ν lam₀ x₀) (-ν) - fderiv ℝ u x₀ ν)) := by
      have href_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ reflectDir ν q.1 q.2) :=
        continuous_snd.add ((continuous_const.mul (continuous_fst.sub
          (continuous_snd.inner continuous_const))).smul continuous_const)
      have h1 : Tendsto (fun k : ℕ ↦
          fderiv ℝ u (reflectDir ν (lam_seq (φ k)) (x_seq (φ k))) (-ν)) atTop
          (𝓝 (fderiv ℝ u (reflectDir ν lam₀ x₀) (-ν))) :=
        ((ContinuousLinearMap.apply ℝ ℝ (-ν)).continuous.tendsto _).comp
          (((hfderiv_cont.comp href_cont).tendsto (lam₀, x₀)).comp
            (hlamφ_tendsto.prodMk_nhds hxφ_tendsto))
      have h2 : Tendsto (fun k : ℕ ↦ fderiv ℝ u (x_seq (φ k)) ν) atTop
          (𝓝 (fderiv ℝ u x₀ ν)) :=
        ((ContinuousLinearMap.apply ℝ ℝ ν).continuous.tendsto _).comp
          ((hfderiv_cont.tendsto x₀).comp hxφ_tendsto)
      exact h1.sub h2
    have hzero_seq : ∀ k : ℕ,
        fderiv ℝ u (reflectDir ν (lam_seq (φ k)) (x_seq (φ k))) (-ν) -
          fderiv ℝ u (x_seq (φ k)) ν = 0 := by
      intro k
      have hH_open : IsOpen (leftHalfSpaceDir ν (lam_seq (φ k))) := by
        have heq : leftHalfSpaceDir ν (lam_seq (φ k)) =
            (fun y ↦ inner ℝ y ν) ⁻¹' Iio (lam_seq (φ k)) := by
          ext y; simp [mem_leftHalfSpaceDir_iff]
        rw [heq]; exact isOpen_Iio.preimage (continuous_id.inner continuous_const)
      have hloc_min : IsLocalMin (antiSymmDiffDir ν (lam_seq (φ k)) u) (x_seq (φ k)) :=
        IsMinOn.isLocalMin (hx_seq_min (φ k)) (hH_open.mem_nhds (hx_seq_mem (φ k)).1)
      have hf0 := IsLocalMin.fderiv_eq_zero hloc_min
      rw [(hderiv_w (lam_seq (φ k)) (x_seq (φ k))).fderiv] at hf0
      rw [← hderiv_dir_nu]
      exact congrFun (congrArg DFunLike.coe hf0) ν
    exact tendsto_nhds_unique hlim_grad (by simpa only [hzero_seq] using tendsto_const_nhds)
  let δ_seq : ℕ → ℝ := fun k ↦ lam_seq (φ k) - inner ℝ (x_seq (φ k)) ν
  have hδ_pos : ∀ k, 0 < δ_seq k := fun k ↦
    sub_pos.mpr ((mem_leftHalfSpaceDir_iff ν (lam_seq (φ k)) (x_seq (φ k))).mp (hx_seq_mem (φ k)).1)
  have hδ_tendsto : Tendsto δ_seq atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℕ ↦ lam_seq (φ k) - inner ℝ (x_seq (φ k)) ν) atTop
        (𝓝 (lam₀ - inner ℝ x₀ ν)) :=
      hlamφ_tendsto.sub (((continuous_id.inner continuous_const).tendsto x₀).comp hxφ_tendsto)
    have hx₀_eq : lam₀ - inner ℝ x₀ ν = 0 := by
      linarith [(mem_splittingPlaneDir_iff ν lam₀ x₀).mp hx₀_plane]
    rwa [hx₀_eq] at hlim
  have hmvt_θ : ∀ k : ℕ, ∃ θ ∈ Set.Ioo (0 : ℝ) (δ_seq k),
      antiSymmDiffDir ν (lam_seq (φ k)) u (x_seq (φ k)) / δ_seq k =
        -(fderiv ℝ u (reflectDir ν (lam_seq (φ k)) (x_seq (φ k) + θ • ν)) (-ν) -
          fderiv ℝ u (x_seq (φ k) + θ • ν) ν) := by
    intro k
    let γ : ℝ → ℝ := fun t ↦ antiSymmDiffDir ν (lam_seq (φ k)) u (x_seq (φ k) + t • ν)
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ
        (fderiv ℝ u (reflectDir ν (lam_seq (φ k)) (x_seq (φ k) + t • ν)) (-ν) -
          fderiv ℝ u (x_seq (φ k) + t • ν) ν) t := by
      intro t
      have hline : HasDerivAt (fun s : ℝ ↦ x_seq (φ k) + s • ν) ν t := by
        simpa using (hasDerivAt_id t |>.smul_const ν).const_add (x_seq (φ k))
      have hfw : HasFDerivAt (antiSymmDiffDir ν (lam_seq (φ k)) u)
          (((fderiv ℝ u (reflectDir ν (lam_seq (φ k)) (x_seq (φ k) + t • ν))).comp
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
              (2 : ℝ) • ((innerSL ℝ ν).smulRight ν))) -
            fderiv ℝ u (x_seq (φ k) + t • ν)) (x_seq (φ k) + t • ν) :=
        hderiv_w (lam_seq (φ k)) (x_seq (φ k) + t • ν)
      have hcomp := (hfw.comp t hline.hasFDerivAt).hasDerivAt
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul] at hcomp
      rw [hderiv_dir_nu] at hcomp
      exact hcomp
    have hγ_end : γ (δ_seq k) = 0 := by
      apply antiSymmDiffDir_eq_zero_of_mem_splittingPlaneDir hν (lam_seq (φ k)) u
      rw [mem_splittingPlaneDir_iff]
      dsimp [δ_seq]
      rw [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
      ring
    obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_hasDerivAt_eq_slope γ
      (fun t ↦ fderiv ℝ u (reflectDir ν (lam_seq (φ k)) (x_seq (φ k) + t • ν)) (-ν) -
        fderiv ℝ u (x_seq (φ k) + t • ν) ν) (hδ_pos k)
      (fun t _ ↦ (hγ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hγ_deriv t)
    rw [hγ_end, zero_sub, sub_zero] at hθ_eq
    have hγ0 : γ 0 = antiSymmDiffDir ν (lam_seq (φ k)) u (x_seq (φ k)) := by
      simp [γ]
    rw [hγ0] at hθ_eq
    refine ⟨θ, hθ_mem, ?_⟩
    have hneg : antiSymmDiffDir ν (lam_seq (φ k)) u (x_seq (φ k)) / δ_seq k =
        -(-antiSymmDiffDir ν (lam_seq (φ k)) u (x_seq (φ k)) / δ_seq k) := by ring
    rw [hneg, ← hθ_eq]
  choose θ_seq hθ_mem hθ_slope using hmvt_θ
  have hθ_tendsto : Tendsto θ_seq atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ_tendsto
      (fun k ↦ (hθ_mem k).1.le) (fun k ↦ (hθ_mem k).2.le)
  have hxθ_tendsto : Tendsto (fun k : ℕ ↦ x_seq (φ k) + θ_seq k • ν) atTop (𝓝 x₀) := by
    simpa using hxφ_tendsto.add (hθ_tendsto.smul_const ν)
  have hw_div_tendsto : Tendsto (fun k : ℕ ↦
      antiSymmDiffDir ν (lam_seq (φ k)) u (x_seq (φ k)) / δ_seq k) atTop (𝓝 0) := by
    simp_rw [hθ_slope]
    have href_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ reflectDir ν q.1 q.2) :=
      continuous_snd.add ((continuous_const.mul (continuous_fst.sub
        (continuous_snd.inner continuous_const))).smul continuous_const)
    have h1 : Tendsto (fun k : ℕ ↦
        fderiv ℝ u (reflectDir ν (lam_seq (φ k)) (x_seq (φ k) + θ_seq k • ν)) (-ν)) atTop
        (𝓝 (fderiv ℝ u (reflectDir ν lam₀ x₀) (-ν))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (-ν)).continuous.tendsto _).comp
        (((hfderiv_cont.comp href_cont).tendsto (lam₀, x₀)).comp
          (hlamφ_tendsto.prodMk_nhds hxθ_tendsto))
    have h2 : Tendsto (fun k : ℕ ↦ fderiv ℝ u (x_seq (φ k) + θ_seq k • ν) ν) atTop
        (𝓝 (fderiv ℝ u x₀ ν)) :=
      ((ContinuousLinearMap.apply ℝ ℝ ν).continuous.tendsto _).comp
        ((hfderiv_cont.tendsto x₀).comp hxθ_tendsto)
    have hsub_lim := (h1.sub h2).neg
    rw [hgrad_x₀, neg_zero] at hsub_lim
    exact hsub_lim
  have hq_bdd : ∃ B > 0, ∀ᶠ k in atTop,
      0 ≤ q (x_seq (φ k)) * u (x_seq (φ k)) ^ (q (x_seq (φ k)) - 1) ∧
        q (x_seq (φ k)) * u (x_seq (φ k)) ^ (q (x_seq (φ k)) - 1) ≤ B := by
    by_cases hx₀_in_ball : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1
    · let B : ℝ := q x₀ * u x₀ ^ (q x₀ - 1) + 1
      have hB_pos : 0 < B := by
        have hq0 : 0 < q x₀ := by linarith [hq_gt x₀ hx₀_in_ball]
        have hu0 : 0 < u x₀ ^ (q x₀ - 1) := Real.rpow_pos_of_pos (hu_in x₀ hx₀_in_ball).1 _
        dsimp [B]; positivity
      refine ⟨B, hB_pos, ?_⟩
      have hq_at : ContinuousAt q x₀ :=
        ContinuousOn.continuousAt hq_cont (Metric.isOpen_ball.mem_nhds hx₀_in_ball)
      have hcont_qu : ContinuousAt (fun z ↦ q z * u z ^ (q z - 1)) x₀ :=
        hq_at.mul ((hu_reg.continuous.continuousAt).rpow
          (hq_at.sub continuousAt_const) (Or.inl (hu_in x₀ hx₀_in_ball).1.ne'))
      filter_upwards [(hcont_qu.tendsto.comp hxφ_tendsto).eventually
        (Iic_mem_nhds (lt_add_one (q x₀ * u x₀ ^ (q x₀ - 1))))] with k hk
      refine ⟨?_, hk⟩
      have hq_pos : 0 ≤ q (x_seq (φ k)) := by linarith [hq_gt _ (hx_seq_mem (φ k)).2]
      exact mul_nonneg hq_pos (Real.rpow_nonneg (hu_in _ (hx_seq_mem (φ k)).2).1.le _)
    · have hux₀_zero : u x₀ = 0 := hu_out x₀ hx₀_in_ball
      refine ⟨3, by norm_num, ?_⟩
      have hu_lim : Tendsto (fun k : ℕ ↦ u (x_seq (φ k))) atTop (𝓝 0) := by
        rw [← hux₀_zero]
        exact (hu_reg.continuous.tendsto x₀).comp hxφ_tendsto
      filter_upwards [hu_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k huk
      have hq_gt_k : 1 < q (x_seq (φ k)) := hq_gt _ (hx_seq_mem (φ k)).2
      have hux_pos : 0 < u (x_seq (φ k)) := (hu_in _ (hx_seq_mem (φ k)).2).1
      refine ⟨mul_nonneg (by linarith) (Real.rpow_nonneg hux_pos.le _), ?_⟩
      have hpow : u (x_seq (φ k)) ^ (q (x_seq (φ k)) - 1) ≤
          (1 / 2 : ℝ) ^ (q (x_seq (φ k)) - 1) :=
        Real.rpow_le_rpow hux_pos.le huk (by linarith)
      calc
        q (x_seq (φ k)) * u (x_seq (φ k)) ^ (q (x_seq (φ k)) - 1)
            ≤ q (x_seq (φ k)) * (1 / 2 : ℝ) ^ (q (x_seq (φ k)) - 1) :=
              mul_le_mul_of_nonneg_left hpow (by linarith)
        _ ≤ 3 := rpow_mul_half_rpow_le_three hq_gt_k.le
  obtain ⟨B, hB_pos, hev_B⟩ := hq_bdd
  have hprod_tendsto : Tendsto (fun k : ℕ ↦
      q (x_seq (φ k)) * u (x_seq (φ k)) ^ (q (x_seq (φ k)) - 1) *
        (antiSymmDiffDir ν (lam_seq (φ k)) u (x_seq (φ k)) / δ_seq k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa only [mul_zero, norm_zero] using hw_div_tendsto.norm.const_mul B)
    filter_upwards [hev_B] with k ⟨hlo, hhi⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlo]
    exact mul_le_mul_of_nonneg_right hhi (abs_nonneg _)
  have hev_lhs : ∀ᶠ k in atTop,
      q (x_seq (φ k)) * u (x_seq (φ k)) ^ (q (x_seq (φ k)) - 1) *
        (antiSymmDiffDir ν (lam_seq (φ k)) u (x_seq (φ k)) / δ_seq k) ≤ -c_hopf := by
    filter_upwards [hev_hopf] with k hk
    have hpde := ball_pde_operator_diff_ge hp2 hu_in hp1.m_lt_one hq_gt hq_rad hu_sol
      hν (hlam_Ioo (φ k)).2.le (hx_seq_mem (φ k)).1 (hx_seq_mem (φ k)).2
      (hx_seq_neg (φ k)).le
    have hpde_div : q (x_seq (φ k)) * u (x_seq (φ k)) ^ (q (x_seq (φ k)) - 1) *
        (antiSymmDiffDir ν (lam_seq (φ k)) u (x_seq (φ k)) / δ_seq k) ≤
        (fracVarPLaplacian s p (reflectedFunDir ν (lam_seq (φ k)) u) (x_seq (φ k)) -
          fracVarPLaplacian s p u (x_seq (φ k))) / δ_seq k := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hpde (hδ_pos k).le
    exact hpde_div.trans hk
  have hlim_neg : (0 : ℝ) ≤ -c_hopf := le_of_tendsto hprod_tendsto hev_lhs
  linarith

/-- **Theorem 4.1 (`\label{th3}`), radial decreasing monotonicity**:
if `(P₁)`–`(P₂)` hold and `u ∈ C^{1,1}_{loc}(ℝ^N) ∩ L_{s p(x,·)}` solves
`(-Δ)^s_{p(x,·)} u(x) = u(x)^{q(x)}` in `B_1(0)` with `0 < u(x) < m` in `B_1(0)` and `u(x) = 0`
outside `B_1(0)`, where `q` is continuous on `B_1(0)`, radially nondecreasing, and satisfies
`max(1, p⁺ - 1) ≤ q(x)`, then `u` is radially decreasing about the origin
(`‖x‖ ≤ ‖y‖ → u y ≤ u x`). -/
theorem radiallyDecreasing_of_ball_eq_pow {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {u q : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hu_in : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x ∈ Set.Ioo 0 m)
    (hu_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x = 0)
    (hq_cont : ContinuousOn q (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))
    (hq_gt : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, 1 < q x)
    (hq_ge : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, expUpperBound p - 1 ≤ q x)
    (hq_rad : ∀ x y, ‖x‖ ≤ ‖y‖ → q x ≤ q y)
    (hu_sol : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      fracVarPLaplacian s p u x = u x ^ q x) :
    IsRadiallyDecreasingOrigin u := by
  exact isRadiallyDecreasingOrigin_of_movingPlanes hu_reg.continuous
    fun _ hν lam hlam x hx ↦ movingPlanes_ball_up_to_zero hp1 hp2
      hu_reg hu_tail hu_in hu_out hq_cont hq_gt hq_ge hq_rad hu_sol hν lam hlam x hx

/-- **Theorem 4.1 (`\label{th3}`), radial symmetry about the origin**:
under the hypotheses of `radiallyDecreasing_of_ball_eq_pow`, `u` is radially symmetric about the
origin (`‖x‖ = ‖y‖ → u x = u y`). -/
theorem radiallySymmetric_of_ball_eq_pow {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {u q : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hu_in : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x ∈ Set.Ioo 0 m)
    (hu_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x = 0)
    (hq_cont : ContinuousOn q (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))
    (hq_gt : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, 1 < q x)
    (hq_ge : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, expUpperBound p - 1 ≤ q x)
    (hq_rad : ∀ x y, ‖x‖ ≤ ‖y‖ → q x ≤ q y)
    (hu_sol : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      fracVarPLaplacian s p u x = u x ^ q x) :
    IsRadiallySymmetricOrigin u :=
  (radiallyDecreasing_of_ball_eq_pow hp1 hp2 hu_reg hu_tail hu_in hu_out
    hq_cont hq_gt hq_ge hq_rad hu_sol).isRadiallySymmetricOrigin

/-- Constant-exponent specialization of **Theorem 4.1 (`\label{th3}`)**:
for constant `q₀ ≥ max(1, p⁺ - 1)` (`1 < q₀`), any positive `C^{1,1}_{loc} ∩ L_{s p(x,·)}`
solution of `(-Δ)^s_{p(x,·)} u = u^{q₀}` in `B_1(0)` vanishing outside `B_1(0)` is radially
decreasing and radially symmetric about the origin. -/
theorem radiallySymmetric_of_ball_eq_const_pow {s m q₀ : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hu_in : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x ∈ Set.Ioo 0 m)
    (hu_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x = 0)
    (hq₀_gt : 1 < q₀) (hq₀_ge : expUpperBound p - 1 ≤ q₀)
    (hu_sol : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      fracVarPLaplacian s p u x = u x ^ q₀) :
    IsRadiallyDecreasingOrigin u ∧ IsRadiallySymmetricOrigin u := by
  have hdec := radiallyDecreasing_of_ball_eq_pow (q := fun _ ↦ q₀) hp1 hp2
    hu_reg hu_tail hu_in hu_out continuousOn_const (fun _ _ ↦ hq₀_gt)
    (fun _ _ ↦ hq₀_ge) (fun _ _ _ ↦ le_rfl) hu_sol
  exact ⟨hdec, hdec.isRadiallySymmetricOrigin⟩

end BallRadialSymmetry

end Papers.arxiv_2404_01759
