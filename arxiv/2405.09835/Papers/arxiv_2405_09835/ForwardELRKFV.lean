module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Chen, Joseph Nakao, Jing-Mei Qiu,
   Yang Yang, "A high-order Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for
   scalar nonlinear conservation laws", arXiv:2405.09835, https://arxiv.org/abs/2405.09835.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import Papers.arxiv_2405_09835.MergingStability
public import Papers.arxiv_2405_09835.StrangSplitting2D

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Forward EL-RK-FV Time Discretizations and Mesh Projections

Formalization of backward-characteristic non-intersection and smooth Burgers breaking times,
optimal SSP-RK2 and SSP-RK3 moving-cell flux-integral updates, guarded first- and high-order $L^2$
mesh projections with two-branch reductions and quadratic polynomial reproduction for Jiajie Chen,
Joseph Nakao, Jing-Mei Qiu, and Yang
Yang, *A high-order Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for scalar
nonlinear conservation laws* (`arXiv:2405.09835`).

## Main declarations

- **Backward characteristics & Burgers breaking times**: `forall_mem_Icc_backwardLinearChar_lt_iff`,
  `backwardLinearChar_lt_of_eq_speed`, `backwardLinearChar_step_integral_eq`, `burgersSinCharMap`,
  `hasDerivAt_burgersSinCharMap`, `strictMono_burgersSinCharMap`,
  `hasDerivAt_burgersSinCharMap_pi_zero`, `not_injective_burgersSinCharMap_of_gt`,
  `burgersSinBenchmark_properties`, `burgersShiftedSinBenchmark_properties`.
- **SSP-RK2 & SSP-RK3 moving-cell updates**: `shuOsherRK2Alpha`, `shuOsherRK2Beta`,
  `shuOsherStages_rk2_one`, `shuOsherStages_rk2_two_eq_heunStep`, `shuOsherRK2_strong_stability`,
  `sspRK2_stage2_time_convex_eq`, `sspRK3_stage2_time_convex_eq`, `sspRK3_stage3_time_convex_eq`,
  `forwardEulerCellMass`, `sspRK2CellMassShuOsher`, `sspRK2CellMassButcher`,
  `sspRK3Stage2CellMassShuOsher`, `sspRK3Stage2CellMassButcher`, `sspRK3CellMassShuOsher`,
  `sspRK3CellMassButcher`, `sspRK2CellMassShuOsher_eq_butcher`,
  `sspRK3Stage2CellMassShuOsher_eq_butcher`, `sspRK3CellMassShuOsher_eq_butcher`,
  `sum_partitionByMergedInterfaces_flux_diff`, `sum_partitionByMergedInterfaces_forwardEuler`,
  `sum_partitionByMergedInterfaces_sspRK2`, `sum_partitionByMergedInterfaces_sspRK3`,
  `sum_partitionByMergedInterfaces_forwardEuler_eq_of_flux_eq`,
  `sum_partitionByMergedInterfaces_sspRK2_eq_of_flux_eq`,
  `sum_partitionByMergedInterfaces_sspRK3_eq_of_flux_eq`.
- **$L^2$ mesh projections**: `highOrderMeshProj`, `firstOrderMeshProj`,
  `highOrderMeshProj_single_cell`, `highOrderMeshProj_multi_cell`,
  `highOrderMeshProj_multi_cell_of_cellAvg`, `meshCellWidth`, `wenoAO3MeshPoly`, `eno3MeshPoly`,
  `wenoAO3MeshFun`, `eno3MeshFun`, `integral_wenoAO3MeshFun_eq`, `integral_eno3MeshFun_eq`,
  `highOrderMeshProj_wenoAO3_multi_cell`, `highOrderMeshProj_eno3_multi_cell`,
  `firstOrderMeshProj_single_cell`, `firstOrderMeshProj_multi_cell`, `piecewiseMeshFun`,
  `highOrderMeshProj_eq_cellAverageInt_piecewiseMeshFun`, `highOrderMeshProj_l2_orthog_const`,
  `highOrderMeshProj_const`, `firstOrderMeshProj_const`, `firstOrderMeshProj_mem_Icc`,
  `sum_highOrderMeshProj_mass`, `sum_firstOrderMeshProj_mass`,
  `highOrderMeshProj_eno3_reproduces_deg_le_two`, `periodicMeshProj`, `periodicMeshProj_periodic`,
  `sum_periodicMeshProj_mass`, `periodicMeshProj_const`.

## Source correspondence

- `sec_ELRKFV_backward.tex` Remark 2.1 (lines 46–48): `forall_mem_Icc_backwardLinearChar_lt_iff`,
  `backwardLinearChar_lt_of_eq_speed`, `backwardLinearChar_step_integral_eq`.
- `sec_numerics.tex` Examples 4.2 & 4.3 (lines 77–189): `burgersSinCharMap`,
  `strictMono_burgersSinCharMap`, `hasDerivAt_burgersSinCharMap_pi_zero`,
  `not_injective_burgersSinCharMap_of_gt`, `burgersSinBenchmark_properties`,
  `burgersShiftedSinBenchmark_properties`.
- `sec_ELRKFV_forward.tex` `\label{eq: forwardEuler}`, `\label{eq: SSPRK2_v1}`,
  `\label{eq: SSPRK2_t2}`, `\label{eq: SSPRK3_v1}`, `\label{eq: SSPRK3_t2}`,
  `\label{eq: SSPRK3_t3}`, lines 228–229, `\label{eq: SSPRK2_v2}`, `\label{eq: SSPRK2_t1_v2}`,
  `\label{eq: SSPRK2_t2_v2}`, `\label{eq: SSPRK3_v2}`: `shuOsherRK2Alpha`, `shuOsherRK2Beta`,
  `shuOsherStages_rk2_two_eq_heunStep`, `shuOsherRK2_strong_stability`,
  `sspRK2_stage2_time_convex_eq`, `sspRK3_stage2_time_convex_eq`, `sspRK3_stage3_time_convex_eq`,
  `forwardEulerCellMass`–`sspRK3CellMassShuOsher_eq_butcher`.
- `sec_ELRKFV_forward.tex` `\label{eq: firstorder_projection}`, `\label{eq: highorder_projection}`,
  line 292, `\label{algo1}`, `\label{algo2}`, Section 3.3: `highOrderMeshProj`,
  `firstOrderMeshProj`, `periodicMeshProj`, `periodicMeshProj_periodic`,
  `sum_periodicMeshProj_mass`, `periodicMeshProj_const`.

-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Polynomial

namespace Papers.arxiv_2405_09835

open NumericalAnalysis NumericalAnalysis.FiniteVolume

/-! ### 1. Backward Characteristic Non-Intersection and Smooth Burgers Breaking Times -/
section BackwardAndBreakingTime
/-- Exact criterion for strict backward-characteristic separation over
$[t^{n+1} - \Delta t, t^{n+1}]$ when $x_L^* < x_R^*$ and $\Delta t \ge 0$. -/
theorem forall_mem_Icc_backwardLinearChar_lt_iff {xLStar xRStar νL νR dt : ℝ} (tNext : ℝ)
    (hx : xLStar < xRStar) (hdt : 0 ≤ dt) :
    (∀ t ∈ Icc (tNext - dt) tNext,
        backwardLinearChar xLStar tNext νL t < backwardLinearChar xRStar tNext νR t) ↔
      0 < (xRStar - νR * dt) - (xLStar - νL * dt) := by
  refine ⟨fun h ↦ ?_, fun hpos t ht ↦ ?_⟩
  · have hlt := h (tNext - dt) ⟨le_rfl, by linarith⟩
    rw [backwardLinearChar_sub_dt, backwardLinearChar_sub_dt] at hlt; linarith
  · rw [backwardLinearChar_def, backwardLinearChar_def]
    rcases le_or_gt 0 (νL - νR) with hν | hν <;> nlinarith [ht.1, ht.2]
/-- Uniform-speed backward characteristics from ordered nodes $x_L^* < x_R^*$ remain strictly
ordered across $[t^{n+1} - \Delta t, t^{n+1}]$ for every $\Delta t \ge 0$. -/
theorem backwardLinearChar_lt_of_eq_speed {xLStar xRStar dt t : ℝ} (tNext ν : ℝ)
    (hx : xLStar < xRStar) (hdt : 0 ≤ dt) (ht : t ∈ Icc (tNext - dt) tNext) :
    backwardLinearChar xLStar tNext ν t < backwardLinearChar xRStar tNext ν t :=
  (forall_mem_Icc_backwardLinearChar_lt_iff tNext hx hdt).mpr (by linarith) t ht
/-- Exact integral transport along uniform-speed backward characteristics for a discontinuous step
profile jumping from $u_L$ to $u_R$ across $x = s + \nu\,\Delta t$. -/
theorem backwardLinearChar_step_integral_eq (xLStar xRStar s ν dt uL uR : ℝ) :
    (∫ x in xLStar..xRStar, if x ≤ s + ν * dt then uL else uR) =
      ∫ x in (xLStar - ν * dt)..(xRStar - ν * dt), if x ≤ s then uL else uR := by
  simp_rw [← sub_le_iff_le_add]
  exact intervalIntegral.integral_comp_sub_right (fun y ↦ if y ≤ s then uL else uR) (ν * dt)
/-- Characteristic map $X(x_0, t) = x_0 + t\,(c + A \sin x_0)$ for 1D Burgers' equation with smooth
initial datum $u_0(x) = c + A \sin x$. -/
noncomputable def burgersSinCharMap (A c t x₀ : ℝ) : ℝ := x₀ + t * (c + A * Real.sin x₀)
theorem burgersSinCharMap_def (A c t x₀ : ℝ) :
    burgersSinCharMap A c t x₀ = x₀ + t * (c + A * Real.sin x₀) := rfl
@[simp, grind =] theorem burgersSinCharMap_zero_time (A c x₀ : ℝ) :
    burgersSinCharMap A c 0 x₀ = x₀ := by simp [burgersSinCharMap_def]
/-- Spatial derivative $\partial_{x_0} X(x_0, t) = 1 + A t \cos x_0$ of `burgersSinCharMap`. -/
theorem hasDerivAt_burgersSinCharMap (A c t x₀ : ℝ) :
    HasDerivAt (burgersSinCharMap A c t) (1 + A * t * Real.cos x₀) x₀ := by
  rw [funext (burgersSinCharMap_def A c t)]
  exact ((hasDerivAt_id x₀).add
    (((Real.hasDerivAt_sin x₀).const_mul A).const_add c |>.const_mul t)).congr_deriv (by ring)
/-- Pre-shock invertibility: for $A > 0$ and $0 \le t < 1 / A$, `burgersSinCharMap A c t` is
strictly increasing on $\mathbb{R}$. -/
theorem strictMono_burgersSinCharMap {A t : ℝ} (c : ℝ) (hA : 0 < A) (ht0 : 0 ≤ t)
    (ht : t < 1 / A) : StrictMono (burgersSinCharMap A c t) := by
  have hAt : A * t < 1 := (lt_div_iff₀' hA).mp ht
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_burgersSinCharMap A c t x).deriv]
  nlinarith [Real.neg_one_le_cos x, mul_nonneg hA.le ht0]
/-- Critical gradient blowup at $t_B = 1 / A$ ($A \neq 0$): `burgersSinCharMap A c (1 / A)` has
zero spatial derivative at $x_0 = \pi$. -/
theorem hasDerivAt_burgersSinCharMap_pi_zero {A : ℝ} (c : ℝ) (hA : A ≠ 0) :
    HasDerivAt (burgersSinCharMap A c (1 / A)) 0 Real.pi :=
  (hasDerivAt_burgersSinCharMap A c (1 / A) Real.pi).congr_deriv
    (by rw [Real.cos_pi]; field_simp [hA]; ring)
/-- Post-breaking characteristic crossing: for $A > 0$ and $t > 1 / A$, `burgersSinCharMap A c t`
is not injective on $\mathbb{R}$. -/
theorem not_injective_burgersSinCharMap_of_gt {A t : ℝ} (c : ℝ) (hA : 0 < A) (ht : 1 / A < t) :
    ¬ Function.Injective (burgersSinCharMap A c t) := by
  intro hinj
  have hAt : 1 < A * t := (div_lt_iff₀' hA).mp ht
  let f : ℝ → ℝ := fun y ↦ y - A * t * Real.sin y
  have hf_eq : ∀ y : ℝ, burgersSinCharMap A c t (y + Real.pi) = Real.pi + t * c + f y := fun y ↦ by
    rw [burgersSinCharMap_def, Real.sin_add_pi]; dsimp only [f]; ring
  have hf_deriv : HasDerivAt f (1 - A * t) 0 :=
    ((hasDerivAt_id (0 : ℝ)).sub ((Real.hasDerivAt_sin 0).const_mul (A * t))).congr_deriv
      (by rw [Real.cos_zero]; ring)
  have hev := (hasDerivAt_iff_tendsto_slope.mp hf_deriv).eventually
    (gt_mem_nhds (by linarith : 1 - A * t < 0))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_neg⟩ := hev
  let y₀ : ℝ := min (δ / 2) (Real.pi / 2)
  have hy₀_pos : 0 < y₀ := lt_min (half_pos hδ) (by positivity)
  have hy₀_lt_pi : y₀ < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  have hsl : slope f 0 y₀ < 0 := hδ_neg (by
    rw [Real.dist_0_eq_abs, abs_of_pos hy₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)) hy₀_pos.ne'
  have hf0 : f 0 = 0 := by simp [f]
  rw [slope_def_field, hf0, sub_zero, sub_zero] at hsl
  have hfy₀ : f y₀ < 0 := by
    by_contra hge; push Not at hge; exact not_le_of_gt hsl (div_nonneg hge hy₀_pos.le)
  have hf_pi : 0 ≤ f Real.pi := by dsimp only [f]; rw [Real.sin_pi]; linarith [Real.pi_pos]
  obtain ⟨y₁, hy₁_mem, hy₁_zero⟩ :=
    intermediate_value_Icc hy₀_lt_pi.le (by dsimp only [f]; fun_prop) ⟨hfy₀.le, hf_pi⟩
  have h1 := hf_eq y₁; have h2 := hf_eq 0
  rw [hy₁_zero, add_zero] at h1; rw [hf0, zero_add, add_zero] at h2
  linarith [hinj (h1.trans h2.symm), hy₀_pos.trans_le hy₁_mem.1]
/-- Breaking-time, range, and post-shock Eulerian–Lagrangian time-step properties for 1D Burgers'
equation with initial datum $u_0(x) = \sin x$ ($t_B = 1$, range $[-1, 1]$, EL limit $2\,\Delta x$,
and post-shock step $1.95\,\Delta x$). -/
theorem burgersSinBenchmark_properties {dx : ℝ} (hdx : 0 < dx) :
    (∀ t ∈ Ico (0 : ℝ) 1, StrictMono (burgersSinCharMap 1 0 t)) ∧
      HasDerivAt (burgersSinCharMap 1 0 1) 0 Real.pi ∧
      (∀ t : ℝ, 1 < t → ¬ Function.Injective (burgersSinCharMap 1 0 t)) ∧
      (∀ x : ℝ, Real.sin x ∈ Icc (-1 : ℝ) 1) ∧
      Real.sin (-Real.pi / 2) = -1 ∧ Real.sin (Real.pi / 2) = 1 ∧
      elGlobalLambda 1 (-1) * dx = 2 * dx ∧
      (195 / 100 : ℝ) * dx = eulerian1DCFLStep (195 / 100) dx 1 ∧
      (195 / 100 : ℝ) * dx < elGlobalLambda 1 (-1) * dx := by
  refine ⟨fun t ht ↦ strictMono_burgersSinCharMap 0 one_pos ht.1 (by simpa using ht.2),
    by simpa using hasDerivAt_burgersSinCharMap_pi_zero 0 one_ne_zero,
    fun t ht ↦ not_injective_burgersSinCharMap_of_gt 0 one_pos (by simpa using ht),
    fun x ↦ ⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩,
    by rw [neg_div, Real.sin_neg, Real.sin_pi_div_two], Real.sin_pi_div_two,
    by rw [elGlobalLambda_def]; ring, by rw [eulerian1DCFLStep_def]; ring,
    by rw [elGlobalLambda_def]; linarith⟩
/-- Breaking-time, range, and post-shock Eulerian–Lagrangian time-step properties for 1D Burgers'
equation with initial datum $u_0(x) = 1 + 2\sin x$ ($t_B = 1 / 2$, range $[-1, 3]$, EL limit
$\Delta x$, and post-shock step $0.99\,\Delta x$ at Courant number $2.97$). -/
theorem burgersShiftedSinBenchmark_properties {dx : ℝ} (hdx : 0 < dx) :
    (∀ t ∈ Ico (0 : ℝ) (1 / 2), StrictMono (burgersSinCharMap 2 1 t)) ∧
      HasDerivAt (burgersSinCharMap 2 1 (1 / 2)) 0 Real.pi ∧
      (∀ t : ℝ, 1 / 2 < t → ¬ Function.Injective (burgersSinCharMap 2 1 t)) ∧
      (∀ x : ℝ, 1 + 2 * Real.sin x ∈ Icc (-1 : ℝ) 3) ∧
      1 + 2 * Real.sin (-Real.pi / 2) = -1 ∧ 1 + 2 * Real.sin (Real.pi / 2) = 3 ∧
      elGlobalLambda 3 (-1) * dx = dx ∧
      eulerian1DCFLStep 3 dx 3 = dx ∧
      (99 / 100 : ℝ) * dx = eulerian1DCFLStep (297 / 100) dx 3 ∧
      (99 / 100 : ℝ) * dx < elGlobalLambda 3 (-1) * dx := by
  refine ⟨fun t ht ↦ strictMono_burgersSinCharMap 1 two_pos ht.1 ht.2,
    hasDerivAt_burgersSinCharMap_pi_zero 1 two_ne_zero,
    fun t ht ↦ not_injective_burgersSinCharMap_of_gt 1 two_pos ht,
    fun x ↦ ⟨by linarith [Real.neg_one_le_sin x], by linarith [Real.sin_le_one x]⟩,
    by rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]; ring,
    by rw [Real.sin_pi_div_two]; ring, by rw [elGlobalLambda_def]; ring,
    by rw [eulerian1DCFLStep_def]; ring, by rw [eulerian1DCFLStep_def]; ring,
    by rw [elGlobalLambda_def]; linarith⟩
end BackwardAndBreakingTime

/-! ### 2. SSP-RK2 and SSP-RK3 Time Discretizations and Moving-Cell Conservation -/
section SSPRKAndMovingCellMass
/-- Convex-combination coefficients $\alpha_{ik}$ of optimal 2-stage, 2nd-order Shu–Osher RK2. -/
noncomputable def shuOsherRK2Alpha : ℕ → ℕ → ℝ
  | 1, 0 => 1 | 2, 0 => 1 / 2 | 2, 1 => 1 / 2 | _, _ => 0
/-- Forward-Euler coefficients $\beta_{ik}$ of optimal 2-stage, 2nd-order Shu–Osher RK2. -/
noncomputable def shuOsherRK2Beta : ℕ → ℕ → ℝ
  | 1, 0 => 1 | 2, 1 => 1 / 2 | _, _ => 0
theorem shuOsherRK2Alpha_def (i k : ℕ) : shuOsherRK2Alpha i k =
    match i, k with | 1, 0 => 1 | 2, 0 => 1 / 2 | 2, 1 => 1 / 2 | _, _ => 0 := rfl
theorem shuOsherRK2Beta_def (i k : ℕ) : shuOsherRK2Beta i k =
    match i, k with | 1, 0 => 1 | 2, 1 => 1 / 2 | _, _ => 0 := rfl
@[simp, grind =] theorem shuOsherRK2Alpha_one_zero : shuOsherRK2Alpha 1 0 = 1 := rfl
@[simp, grind =] theorem shuOsherRK2Alpha_two_zero : shuOsherRK2Alpha 2 0 = 1 / 2 := rfl
@[simp, grind =] theorem shuOsherRK2Alpha_two_one : shuOsherRK2Alpha 2 1 = 1 / 2 := rfl
@[simp, grind =] theorem shuOsherRK2Beta_one_zero : shuOsherRK2Beta 1 0 = 1 := rfl
@[simp, grind =] theorem shuOsherRK2Beta_two_zero : shuOsherRK2Beta 2 0 = 0 := rfl
@[simp, grind =] theorem shuOsherRK2Beta_two_one : shuOsherRK2Beta 2 1 = 1 / 2 := rfl

section ModuleRK2
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
/-- Stage `1` of optimal 2-stage Shu–Osher RK2 equals `forwardEulerStep L dt u₀`. -/
@[grind =] theorem shuOsherStages_rk2_one (L : V → V) (dt : ℝ) (u₀ : V) :
    shuOsherStages shuOsherRK2Alpha shuOsherRK2Beta L dt u₀ 1 = forwardEulerStep L dt u₀ := by
  rw [shuOsherStages_succ (i := 0), Fin.sum_univ_one]; simp [forwardEulerStep_apply]
/-- Stage `2` of optimal 2-stage Shu–Osher RK2 coincides with `heunStep L dt u₀` and with
`(1 / 2) • u₀ + (1 / 2) • forwardEulerStep L dt (forwardEulerStep L dt u₀)` over any real module
`V`. -/
theorem shuOsherStages_rk2_two_eq_heunStep (L : V → V) (dt : ℝ) (u₀ : V) :
    shuOsherStages shuOsherRK2Alpha shuOsherRK2Beta L dt u₀ 2 = heunStep L dt u₀ ∧
      shuOsherStages shuOsherRK2Alpha shuOsherRK2Beta L dt u₀ 2 =
        (1 / 2 : ℝ) • u₀ +
          (1 / 2 : ℝ) • forwardEulerStep L dt (forwardEulerStep L dt u₀) := by
  rw [shuOsherStages_succ (i := 1), show (1 + 1 : ℕ) = 2 from rfl, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, shuOsherStages_zero, shuOsherStages_rk2_one]
  simp only [shuOsherRK2Alpha_two_zero, shuOsherRK2Alpha_two_one, shuOsherRK2Beta_two_zero,
    shuOsherRK2Beta_two_one, mul_zero, zero_smul, add_zero, heunStep_apply, forwardEulerStep_apply]
  exact ⟨by module, by module⟩
private lemma shuOsherRK2_coeff_props (i k : ℕ) :
    0 ≤ shuOsherRK2Alpha i k ∧ 0 ≤ shuOsherRK2Beta i k ∧
      shuOsherRK2Beta i k ≤ shuOsherRK2Alpha i k := by
  match i, k with
  | 1, 0 | 2, 0 | 2, 1 => norm_num [shuOsherRK2Alpha_def, shuOsherRK2Beta_def]
  | 0, _ | 1, _ + 1 | 2, _ + 2 | _ + 3, _ => simp [shuOsherRK2Alpha_def, shuOsherRK2Beta_def]
private lemma shuOsherRK2Alpha_sum_eq_one {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2) :
    (∑ k : Fin i, shuOsherRK2Alpha i k) = 1 := by
  interval_cases i
  · simp [shuOsherRK2Alpha_def]
  · simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, shuOsherRK2Alpha_def]; norm_num
/-- Optimal 2-stage Shu–Osher RK2 strong stability preservation for any convex functional `J`
stabilized by forward Euler on `[0, τ_FE]`. -/
theorem shuOsherRK2_strong_stability {J : V → ℝ} {L : V → V} {τ_FE dt : ℝ} (u₀ : V)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : V, J (forwardEulerStep L τ u) ≤ J u)
    (hdt_nonneg : 0 ≤ dt) (hdt_le : dt ≤ τ_FE) :
    (∀ i ≤ 2, J (shuOsherStages shuOsherRK2Alpha shuOsherRK2Beta L dt u₀ i) ≤ J u₀) ∧
      J (heunStep L dt u₀) ≤ J u₀ := by
  have hall : ∀ i ≤ 2, J (shuOsherStages shuOsherRK2Alpha shuOsherRK2Beta L dt u₀ i) ≤ J u₀ :=
    gottlieb_shu_osher_ssp u₀ hJ hFE
      (fun i _ _ k ↦ (shuOsherRK2_coeff_props i k).1)
      (fun _ hi1 hi2 ↦ shuOsherRK2Alpha_sum_eq_one hi1 hi2)
      (fun i _ _ k ↦ (shuOsherRK2_coeff_props i k).2.1) hdt_nonneg
      (fun i _ _ k ↦ (mul_le_mul_of_nonneg_right hdt_le (shuOsherRK2_coeff_props i k).2.1).trans
        (mul_le_mul_of_nonneg_left (shuOsherRK2_coeff_props i k).2.2 (hdt_nonneg.trans hdt_le)))
  exact ⟨hall, (shuOsherStages_rk2_two_eq_heunStep L dt u₀).1 ▸ hall 2 le_rfl⟩
end ModuleRK2

/-- Stage-2 abscissa and characteristic convex combination for SSP-RK2:
$\frac{1}{2} t^n + \frac{1}{2}(t^n + 2\Delta t) = t^n + \Delta t$. -/
theorem sspRK2_stage2_time_convex_eq (xNode tCurr ν dt : ℝ) :
    (1 / 2 : ℝ) * tCurr + (1 / 2 : ℝ) * (tCurr + 2 * dt) = tCurr + dt ∧
      (1 / 2 : ℝ) * forwardLinearChar xNode tCurr ν tCurr +
        (1 / 2 : ℝ) * forwardLinearChar xNode tCurr ν (tCurr + 2 * dt) =
          forwardLinearChar xNode tCurr ν (tCurr + dt) := by
  rw [forwardLinearChar_def, forwardLinearChar_def, forwardLinearChar_def]; exact ⟨by ring, by ring⟩
/-- Stage-2 abscissa and characteristic convex combination for SSP-RK3:
$\frac{3}{4} t^n + \frac{1}{4}(t^n + 2\Delta t) = t^n + \frac{1}{2}\Delta t$. -/
theorem sspRK3_stage2_time_convex_eq (xNode tCurr ν dt : ℝ) :
    (3 / 4 : ℝ) * tCurr + (1 / 4 : ℝ) * (tCurr + 2 * dt) = tCurr + dt / 2 ∧
      (3 / 4 : ℝ) * forwardLinearChar xNode tCurr ν tCurr +
        (1 / 4 : ℝ) * forwardLinearChar xNode tCurr ν (tCurr + 2 * dt) =
          forwardLinearChar xNode tCurr ν (tCurr + dt / 2) := by
  rw [forwardLinearChar_def, forwardLinearChar_def, forwardLinearChar_def]; exact ⟨by ring, by ring⟩
/-- Stage-3 abscissa and characteristic convex combination for SSP-RK3:
$\frac{1}{3} t^n + \frac{2}{3}(t^n + \frac{3}{2}\Delta t) = t^n + \Delta t$. -/
theorem sspRK3_stage3_time_convex_eq (xNode tCurr ν dt : ℝ) :
    (1 / 3 : ℝ) * tCurr + (2 / 3 : ℝ) * (tCurr + (3 / 2 : ℝ) * dt) = tCurr + dt ∧
      (1 / 3 : ℝ) * forwardLinearChar xNode tCurr ν tCurr +
        (2 / 3 : ℝ) * forwardLinearChar xNode tCurr ν (tCurr + (3 / 2 : ℝ) * dt) =
          forwardLinearChar xNode tCurr ν (tCurr + dt) := by
  rw [forwardLinearChar_def, forwardLinearChar_def, forwardLinearChar_def]; exact ⟨by ring, by ring⟩
/-- Forward-Euler moving-cell mass update across merged block $[l, r]$. -/
def forwardEulerCellMass (m0 dt : ℝ) (F0 : ℤ → ℝ) (l r : ℤ) : ℝ := m0 - dt * (F0 r - F0 (l - 1))
/-- Optimal SSP-RK2 moving-cell mass update in Shu–Osher form across $[l, r]$. -/
noncomputable def sspRK2CellMassShuOsher (m0 dt : ℝ) (F0 F1 : ℤ → ℝ) (l r : ℤ) : ℝ :=
  (1 / 2 : ℝ) * m0 +
    (1 / 2 : ℝ) * forwardEulerCellMass (forwardEulerCellMass m0 dt F0 l r) dt F1 l r
/-- Optimal SSP-RK2 moving-cell mass update in Butcher flux-integral form across $[l, r]$. -/
noncomputable def sspRK2CellMassButcher (m0 dt : ℝ) (F0 F1 : ℤ → ℝ) (l r : ℤ) : ℝ :=
  m0 - (dt / 2) * (F0 r - F0 (l - 1)) - (dt / 2) * (F1 r - F1 (l - 1))
/-- Stage-2 SSP-RK3 moving-cell mass update in Shu–Osher form across $[l, r]$. -/
noncomputable def sspRK3Stage2CellMassShuOsher (m0 dt : ℝ) (F0 F1 : ℤ → ℝ) (l r : ℤ) : ℝ :=
  (3 / 4 : ℝ) * m0 +
    (1 / 4 : ℝ) * forwardEulerCellMass (forwardEulerCellMass m0 dt F0 l r) dt F1 l r
/-- Stage-2 SSP-RK3 moving-cell mass update in Butcher flux-integral form across $[l, r]$. -/
noncomputable def sspRK3Stage2CellMassButcher (m0 dt : ℝ) (F0 F1 : ℤ → ℝ) (l r : ℤ) : ℝ :=
  m0 - (dt / 4) * (F0 r - F0 (l - 1)) - (dt / 4) * (F1 r - F1 (l - 1))
/-- Final SSP-RK3 moving-cell mass update in Shu–Osher form across $[l, r]$. -/
noncomputable def sspRK3CellMassShuOsher (m0 dt : ℝ) (F0 F1 F2 : ℤ → ℝ) (l r : ℤ) : ℝ :=
  (1 / 3 : ℝ) * m0 +
    (2 / 3 : ℝ) * forwardEulerCellMass (sspRK3Stage2CellMassShuOsher m0 dt F0 F1 l r) dt F2 l r
/-- Final SSP-RK3 moving-cell mass update in Butcher flux-integral form across $[l, r]$. -/
noncomputable def sspRK3CellMassButcher (m0 dt : ℝ) (F0 F1 F2 : ℤ → ℝ) (l r : ℤ) : ℝ :=
  m0 - (dt / 6) * (F0 r - F0 (l - 1)) - (2 * dt / 3) * (F2 r - F2 (l - 1)) -
    (dt / 6) * (F1 r - F1 (l - 1))
theorem forwardEulerCellMass_def (m0 dt : ℝ) (F0 : ℤ → ℝ) (l r : ℤ) :
    forwardEulerCellMass m0 dt F0 l r = m0 - dt * (F0 r - F0 (l - 1)) := rfl
theorem sspRK2CellMassShuOsher_def (m0 dt : ℝ) (F0 F1 : ℤ → ℝ) (l r : ℤ) :
    sspRK2CellMassShuOsher m0 dt F0 F1 l r = (1 / 2 : ℝ) * m0 +
      (1 / 2 : ℝ) * forwardEulerCellMass (forwardEulerCellMass m0 dt F0 l r) dt F1 l r := rfl
theorem sspRK2CellMassButcher_def (m0 dt : ℝ) (F0 F1 : ℤ → ℝ) (l r : ℤ) :
    sspRK2CellMassButcher m0 dt F0 F1 l r =
      m0 - (dt / 2) * (F0 r - F0 (l - 1)) - (dt / 2) * (F1 r - F1 (l - 1)) := rfl
theorem sspRK3Stage2CellMassShuOsher_def (m0 dt : ℝ) (F0 F1 : ℤ → ℝ) (l r : ℤ) :
    sspRK3Stage2CellMassShuOsher m0 dt F0 F1 l r = (3 / 4 : ℝ) * m0 +
      (1 / 4 : ℝ) * forwardEulerCellMass (forwardEulerCellMass m0 dt F0 l r) dt F1 l r := rfl
theorem sspRK3Stage2CellMassButcher_def (m0 dt : ℝ) (F0 F1 : ℤ → ℝ) (l r : ℤ) :
    sspRK3Stage2CellMassButcher m0 dt F0 F1 l r =
      m0 - (dt / 4) * (F0 r - F0 (l - 1)) - (dt / 4) * (F1 r - F1 (l - 1)) := rfl
theorem sspRK3CellMassShuOsher_def (m0 dt : ℝ) (F0 F1 F2 : ℤ → ℝ) (l r : ℤ) :
    sspRK3CellMassShuOsher m0 dt F0 F1 F2 l r = (1 / 3 : ℝ) * m0 +
      (2 / 3 : ℝ) * forwardEulerCellMass (sspRK3Stage2CellMassShuOsher m0 dt F0 F1 l r) dt F2 l r :=
  rfl
theorem sspRK3CellMassButcher_def (m0 dt : ℝ) (F0 F1 F2 : ℤ → ℝ) (l r : ℤ) :
    sspRK3CellMassButcher m0 dt F0 F1 F2 l r =
      m0 - (dt / 6) * (F0 r - F0 (l - 1)) - (2 * dt / 3) * (F2 r - F2 (l - 1)) -
        (dt / 6) * (F1 r - F1 (l - 1)) := rfl
@[simp, grind =] theorem forwardEulerCellMass_zero_dt (m0 : ℝ) (F0 : ℤ → ℝ) (l r : ℤ) :
    forwardEulerCellMass m0 0 F0 l r = m0 := by simp [forwardEulerCellMass_def]
@[simp, grind =] theorem sspRK2CellMassButcher_zero_dt (m0 : ℝ) (F0 F1 : ℤ → ℝ) (l r : ℤ) :
    sspRK2CellMassButcher m0 0 F0 F1 l r = m0 := by simp [sspRK2CellMassButcher_def]
@[simp, grind =] theorem sspRK3CellMassButcher_zero_dt (m0 : ℝ) (F0 F1 F2 : ℤ → ℝ) (l r : ℤ) :
    sspRK3CellMassButcher m0 0 F0 F1 F2 l r = m0 := by simp [sspRK3CellMassButcher_def]
/-- Equivalence of Shu–Osher and Butcher moving-cell mass updates for SSP-RK2. -/
@[simp, grind =] theorem sspRK2CellMassShuOsher_eq_butcher (m0 dt : ℝ) (F0 F1 : ℤ → ℝ) (l r : ℤ) :
    sspRK2CellMassShuOsher m0 dt F0 F1 l r = sspRK2CellMassButcher m0 dt F0 F1 l r := by
  rw [sspRK2CellMassShuOsher_def, sspRK2CellMassButcher_def, forwardEulerCellMass_def,
    forwardEulerCellMass_def]; ring
/-- Equivalence of Shu–Osher and Butcher stage-2 moving-cell mass updates for SSP-RK3. -/
@[simp, grind =] theorem sspRK3Stage2CellMassShuOsher_eq_butcher (m0 dt : ℝ) (F0 F1 : ℤ → ℝ)
    (l r : ℤ) : sspRK3Stage2CellMassShuOsher m0 dt F0 F1 l r =
      sspRK3Stage2CellMassButcher m0 dt F0 F1 l r := by
  rw [sspRK3Stage2CellMassShuOsher_def, sspRK3Stage2CellMassButcher_def, forwardEulerCellMass_def,
    forwardEulerCellMass_def]; ring
/-- Equivalence of Shu–Osher and Butcher final moving-cell mass updates for SSP-RK3. -/
@[simp, grind =] theorem sspRK3CellMassShuOsher_eq_butcher (m0 dt : ℝ) (F0 F1 F2 : ℤ → ℝ)
    (l r : ℤ) : sspRK3CellMassShuOsher m0 dt F0 F1 F2 l r =
      sspRK3CellMassButcher m0 dt F0 F1 F2 l r := by
  rw [sspRK3CellMassShuOsher_def, sspRK3Stage2CellMassShuOsher_eq_butcher,
    sspRK3Stage2CellMassButcher_def, forwardEulerCellMass_def, sspRK3CellMassButcher_def]; ring
/-- Exact flux telescoping across `partitionByMergedInterfaces`. -/
theorem sum_partitionByMergedInterfaces_flux_diff (isMerged : ℤ → Prop) [DecidablePred isMerged]
    (F : ℤ → ℝ) (l₀ : ℤ) (n : ℕ) :
    ((partitionByMergedInterfaces isMerged l₀ n).map (fun p ↦ F p.2 - F (p.1 - 1))).sum =
      F (l₀ + (n : ℤ)) - F (l₀ - 1) := by
  have hmap : (partitionByMergedInterfaces isMerged l₀ n).map (fun p ↦ F p.2 - F (p.1 - 1)) =
      (partitionByMergedInterfaces isMerged l₀ n).map
        (fun p ↦ ∑ i ∈ Finset.Icc p.1 p.2, (F i - F (i - 1))) :=
    List.map_congr_left fun p hp ↦ (sum_Icc_sub_pred_int F
      ((partitionByMergedInterfaces_invariants isMerged l₀ n).1 p hp).1).symm
  rw [hmap, sum_map_Icc_partitionByMergedInterfaces, sum_Icc_sub_pred_int F (by omega)]
private lemma list_sum_map_sub {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun x ↦ f x - g x)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring
private lemma list_sum_map_const_mul {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map (fun x ↦ c * f x)).sum = c * (L.map f).sum := by
  induction L with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring
/-- Telescoping discrete mass balance of `forwardEulerCellMass` over
`partitionByMergedInterfaces`. -/
theorem sum_partitionByMergedInterfaces_forwardEuler (isMerged : ℤ → Prop) [DecidablePred isMerged]
    (u F0 : ℤ → ℝ) (dx dt : ℝ) (l₀ : ℤ) (n : ℕ) :
    ((partitionByMergedInterfaces isMerged l₀ n).map (fun p ↦
        forwardEulerCellMass (((p.2 - p.1 + 1 : ℤ) : ℝ) * dx * mergedCellAvg u p.1 p.2) dt F0
          p.1 p.2)).sum =
      (∑ i ∈ Finset.Icc l₀ (l₀ + (n : ℤ)), dx * u i) - dt * (F0 (l₀ + (n : ℤ)) - F0 (l₀ - 1)) := by
  simp_rw [forwardEulerCellMass_def]
  rw [list_sum_map_sub, list_sum_map_const_mul, sum_partitionByMergedInterfaces_mass,
    sum_partitionByMergedInterfaces_flux_diff]
/-- Telescoping discrete mass balance of `sspRK2CellMassShuOsher` over
`partitionByMergedInterfaces`. -/
theorem sum_partitionByMergedInterfaces_sspRK2 (isMerged : ℤ → Prop) [DecidablePred isMerged]
    (u F0 F1 : ℤ → ℝ) (dx dt : ℝ) (l₀ : ℤ) (n : ℕ) :
    ((partitionByMergedInterfaces isMerged l₀ n).map (fun p ↦
        sspRK2CellMassShuOsher (((p.2 - p.1 + 1 : ℤ) : ℝ) * dx * mergedCellAvg u p.1 p.2) dt F0 F1
          p.1 p.2)).sum =
      (∑ i ∈ Finset.Icc l₀ (l₀ + (n : ℤ)), dx * u i) -
        (dt / 2) * (F0 (l₀ + (n : ℤ)) - F0 (l₀ - 1)) -
        (dt / 2) * (F1 (l₀ + (n : ℤ)) - F1 (l₀ - 1)) := by
  simp_rw [sspRK2CellMassShuOsher_eq_butcher, sspRK2CellMassButcher_def]
  rw [list_sum_map_sub, list_sum_map_sub, list_sum_map_const_mul, list_sum_map_const_mul,
    sum_partitionByMergedInterfaces_mass, sum_partitionByMergedInterfaces_flux_diff,
    sum_partitionByMergedInterfaces_flux_diff]
/-- Telescoping discrete mass balance of `sspRK3CellMassShuOsher` over
`partitionByMergedInterfaces`. -/
theorem sum_partitionByMergedInterfaces_sspRK3 (isMerged : ℤ → Prop) [DecidablePred isMerged]
    (u F0 F1 F2 : ℤ → ℝ) (dx dt : ℝ) (l₀ : ℤ) (n : ℕ) :
    ((partitionByMergedInterfaces isMerged l₀ n).map (fun p ↦
        sspRK3CellMassShuOsher (((p.2 - p.1 + 1 : ℤ) : ℝ) * dx * mergedCellAvg u p.1 p.2) dt
          F0 F1 F2 p.1 p.2)).sum =
      (∑ i ∈ Finset.Icc l₀ (l₀ + (n : ℤ)), dx * u i) -
        (dt / 6) * (F0 (l₀ + (n : ℤ)) - F0 (l₀ - 1)) -
        (2 * dt / 3) * (F2 (l₀ + (n : ℤ)) - F2 (l₀ - 1)) -
        (dt / 6) * (F1 (l₀ + (n : ℤ)) - F1 (l₀ - 1)) := by
  simp_rw [sspRK3CellMassShuOsher_eq_butcher, sspRK3CellMassButcher_def]
  rw [list_sum_map_sub, list_sum_map_sub, list_sum_map_sub, list_sum_map_const_mul,
    list_sum_map_const_mul, list_sum_map_const_mul, sum_partitionByMergedInterfaces_mass,
    sum_partitionByMergedInterfaces_flux_diff, sum_partitionByMergedInterfaces_flux_diff,
    sum_partitionByMergedInterfaces_flux_diff]
/-- Matching-boundary discrete mass conservation of `forwardEulerCellMass` over
`partitionByMergedInterfaces`. -/
theorem sum_partitionByMergedInterfaces_forwardEuler_eq_of_flux_eq (isMerged : ℤ → Prop)
    [DecidablePred isMerged] (u F0 : ℤ → ℝ) (dx dt : ℝ) {l₀ : ℤ} {n : ℕ}
    (hF0 : F0 (l₀ + (n : ℤ)) = F0 (l₀ - 1)) :
    ((partitionByMergedInterfaces isMerged l₀ n).map (fun p ↦
        forwardEulerCellMass (((p.2 - p.1 + 1 : ℤ) : ℝ) * dx * mergedCellAvg u p.1 p.2) dt F0
          p.1 p.2)).sum = ∑ i ∈ Finset.Icc l₀ (l₀ + (n : ℤ)), dx * u i := by
  rw [sum_partitionByMergedInterfaces_forwardEuler, hF0]; ring
/-- Matching-boundary discrete mass conservation of `sspRK2CellMassShuOsher` over
`partitionByMergedInterfaces`. -/
theorem sum_partitionByMergedInterfaces_sspRK2_eq_of_flux_eq (isMerged : ℤ → Prop)
    [DecidablePred isMerged] (u F0 F1 : ℤ → ℝ) (dx dt : ℝ) {l₀ : ℤ} {n : ℕ}
    (hF0 : F0 (l₀ + (n : ℤ)) = F0 (l₀ - 1)) (hF1 : F1 (l₀ + (n : ℤ)) = F1 (l₀ - 1)) :
    ((partitionByMergedInterfaces isMerged l₀ n).map (fun p ↦
        sspRK2CellMassShuOsher (((p.2 - p.1 + 1 : ℤ) : ℝ) * dx * mergedCellAvg u p.1 p.2) dt F0 F1
          p.1 p.2)).sum = ∑ i ∈ Finset.Icc l₀ (l₀ + (n : ℤ)), dx * u i := by
  rw [sum_partitionByMergedInterfaces_sspRK2, hF0, hF1]; ring
/-- Matching-boundary discrete mass conservation of `sspRK3CellMassShuOsher` over
`partitionByMergedInterfaces`. -/
theorem sum_partitionByMergedInterfaces_sspRK3_eq_of_flux_eq (isMerged : ℤ → Prop)
    [DecidablePred isMerged] (u F0 F1 F2 : ℤ → ℝ) (dx dt : ℝ) {l₀ : ℤ} {n : ℕ}
    (hF0 : F0 (l₀ + (n : ℤ)) = F0 (l₀ - 1)) (hF1 : F1 (l₀ + (n : ℤ)) = F1 (l₀ - 1))
    (hF2 : F2 (l₀ + (n : ℤ)) = F2 (l₀ - 1)) :
    ((partitionByMergedInterfaces isMerged l₀ n).map (fun p ↦
        sspRK3CellMassShuOsher (((p.2 - p.1 + 1 : ℤ) : ℝ) * dx * mergedCellAvg u p.1 p.2) dt
          F0 F1 F2 p.1 p.2)).sum = ∑ i ∈ Finset.Icc l₀ (l₀ + (n : ℤ)), dx * u i := by
  rw [sum_partitionByMergedInterfaces_sspRK3, hF0, hF1, hF2]; ring
end SSPRKAndMovingCellMass

/-! ### 3. First-Order and High-Order $L^2$ Mesh Projections -/
section MeshProjections
/-- Guarded $L^2$ overlap projection $\frac{1}{\Delta x}\sum_{k = K_1}^{K_2}
\int_{I_j \cap I_k^*} P_k(x)\,\mathrm{d}x$ onto uniform cell `I_j`. -/
noncomputable def highOrderMeshProj (dx : ℝ) (xStar : ℤ → ℝ) (P : ℤ → ℝ → ℝ)
    (K₁ K₂ j : ℤ) : ℝ :=
  dx⁻¹ * ∑ k ∈ Finset.Icc K₁ K₂,
    if max (cellLeftEdge dx j) (xStar k) ≤ min (cellRightEdge dx j) (xStar (k + 1)) then
      ∫ x in max (cellLeftEdge dx j) (xStar k)..min (cellRightEdge dx j) (xStar (k + 1)), P k x
    else 0
/-- First-order piecewise-constant $L^2$ mesh projection onto uniform cell `I_j`. -/
noncomputable def firstOrderMeshProj (dx : ℝ) (xStar uTilde : ℤ → ℝ) (K₁ K₂ j : ℤ) : ℝ :=
  highOrderMeshProj dx xStar (fun k _ ↦ uTilde k) K₁ K₂ j
theorem highOrderMeshProj_def (dx : ℝ) (xStar : ℤ → ℝ) (P : ℤ → ℝ → ℝ) (K₁ K₂ j : ℤ) :
    highOrderMeshProj dx xStar P K₁ K₂ j = dx⁻¹ * ∑ k ∈ Finset.Icc K₁ K₂,
      if max (cellLeftEdge dx j) (xStar k) ≤ min (cellRightEdge dx j) (xStar (k + 1)) then
        ∫ x in max (cellLeftEdge dx j) (xStar k)..min (cellRightEdge dx j) (xStar (k + 1)), P k x
      else 0 := rfl
theorem firstOrderMeshProj_def (dx : ℝ) (xStar uTilde : ℤ → ℝ) (K₁ K₂ j : ℤ) :
    firstOrderMeshProj dx xStar uTilde K₁ K₂ j =
      highOrderMeshProj dx xStar (fun k _ ↦ uTilde k) K₁ K₂ j := rfl
@[simp, grind =] theorem highOrderMeshProj_zero (dx : ℝ) (xStar : ℤ → ℝ) (K₁ K₂ j : ℤ) :
    highOrderMeshProj dx xStar (fun _ _ ↦ 0) K₁ K₂ j = 0 := by simp [highOrderMeshProj_def]
@[simp, grind =] theorem firstOrderMeshProj_zero (dx : ℝ) (xStar : ℤ → ℝ) (K₁ K₂ j : ℤ) :
    firstOrderMeshProj dx xStar (fun _ ↦ 0) K₁ K₂ j = 0 := by simp [firstOrderMeshProj_def]
private def clampEdge (a b z : ℝ) : ℝ := min b (max a z)
private lemma clampEdge_mem {a b : ℝ} (hab : a ≤ b) (z : ℝ) : clampEdge a b z ∈ Icc a b :=
  ⟨le_min hab (le_max_left a z), min_le_left b _⟩
private lemma clampEdge_mono (a b : ℝ) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    clampEdge a b z₁ ≤ clampEdge a b z₂ := min_le_min_left b (max_le_max_left a hz)
private lemma clampEdge_bounds_of_lt {a b z₁ z₂ : ℝ} (hab : a ≤ b)
    (hlt : clampEdge a b z₁ < clampEdge a b z₂) :
    z₁ ≤ clampEdge a b z₁ ∧ clampEdge a b z₂ ≤ z₂ := by
  have hlt_b : clampEdge a b z₁ < b := hlt.trans_le (min_le_left b _)
  have ha_lt : a < clampEdge a b z₂ := (le_min hab (le_max_left a z₁)).trans_lt hlt
  have hc1 : clampEdge a b z₁ = max a z₁ := by
    dsimp only [clampEdge] at hlt_b ⊢
    rcases min_cases b (max a z₁) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
  have hc2 : max a z₂ = z₂ := by
    dsimp only [clampEdge] at ha_lt
    rcases max_cases a z₂ with ⟨hm, _⟩ | ⟨hm, _⟩
    · exfalso; linarith [min_le_right b (max a z₂)]
    · exact hm
  exact ⟨hc1 ▸ le_max_right a z₁, by dsimp only [clampEdge]; rw [hc2]; exact min_le_right b z₂⟩
private lemma overlap_eq_clampEdge {a b z₁ z₂ : ℝ} (hab : a ≤ b) (hz : z₁ ≤ z₂) (f : ℝ → ℝ) :
    (if max a z₁ ≤ min b z₂ then ∫ x in max a z₁..min b z₂, f x else 0) =
      ∫ x in clampEdge a b z₁..clampEdge a b z₂, f x := by
  dsimp only [clampEdge]
  by_cases h : max a z₁ ≤ min b z₂
  · rw [ite_eq_left h, min_eq_right (h.trans (min_le_left b z₂)),
      max_eq_right ((le_max_left a z₁).trans (h.trans (min_le_right b z₂)))]
  · rw [ite_eq_right h]; push Not at h
    by_cases hz1 : b < z₁
    · rw [min_eq_left (hz1.le.trans (le_max_right a z₁)),
        min_eq_left ((hz1.le.trans hz).trans (le_max_right a z₂)), intervalIntegral.integral_same]
    · push Not at hz1
      have hz2_lt : z₂ < max a z₁ := by
        rcases min_cases b z₂ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith [max_le hab hz1]
      have hz2a : z₂ < a := by rcases max_cases a z₁ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
      rw [max_eq_left (hz.trans hz2a.le), max_eq_left hz2a.le, min_eq_right hab,
        intervalIntegral.integral_same]
private lemma sum_Icc_adjacent_intervalIntegral {g : ℝ → ℝ} (d : ℤ → ℝ) {m₁ m₂ : ℤ}
    (hm : m₁ ≤ m₂) (hint : ∀ m ∈ Finset.Icc m₁ m₂, IntervalIntegrable g volume (d m) (d (m + 1))) :
    IntervalIntegrable g volume (d m₁) (d (m₂ + 1)) ∧
      (∑ m ∈ Finset.Icc m₁ m₂, ∫ x in d m..d (m + 1), g x) = ∫ x in d m₁..d (m₂ + 1), g x := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m₂ = m₁ + n := ⟨(m₂ - m₁).toNat, by omega⟩
  clear hm
  induction n with
  | zero => exact ⟨by simpa only [Nat.cast_zero, add_zero] using hint m₁ (by simp), by simp⟩
  | succ k ih =>
    obtain ⟨hi_pre, hsum_pre⟩ := ih fun m hm ↦ hint m (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans (by push_cast; omega)⟩)
    have hlast := hint (m₁ + (k + 1 : ℕ)) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hset : Finset.Icc m₁ (m₁ + (k + 1 : ℕ)) =
        insert (m₁ + (k + 1 : ℕ)) (Finset.Icc m₁ (m₁ + k)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hidx : m₁ + (k : ℤ) + 1 = m₁ + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx] at hi_pre hsum_pre
    refine ⟨hi_pre.trans hlast, ?_⟩
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega),
      hsum_pre, add_comm, intervalIntegral.integral_add_adjacent_intervals hi_pre hlast]
private lemma overlap_eq_zero_of_outside {dx : ℝ} {xStar : ℤ → ℝ} {j k : ℤ}
    (hab : cellLeftEdge dx j ≤ cellRightEdge dx j) (hmono : Monotone xStar)
    (hout : xStar (k + 1) ≤ cellLeftEdge dx j ∨ cellRightEdge dx j ≤ xStar k) (f : ℝ → ℝ) :
    (if max (cellLeftEdge dx j) (xStar k) ≤ min (cellRightEdge dx j) (xStar (k + 1)) then
      ∫ x in max (cellLeftEdge dx j) (xStar k)..min (cellRightEdge dx j) (xStar (k + 1)), f x
    else 0) = 0 := by
  rw [overlap_eq_clampEdge hab (hmono (by omega)) f]
  by_cases hlt : clampEdge (cellLeftEdge dx j) (cellRightEdge dx j) (xStar k) <
      clampEdge (cellLeftEdge dx j) (cellRightEdge dx j) (xStar (k + 1))
  · obtain ⟨hc1, hc2⟩ := clampEdge_bounds_of_lt hab hlt
    have ha1 := (clampEdge_mem hab (xStar k)).1; have hb2 := (clampEdge_mem hab (xStar (k + 1))).2
    rcases hout with hL | hR <;> linarith
  · rw [le_antisymm (clampEdge_mono _ _ (hmono (by omega))) (not_lt.mp hlt),
      intervalIntegral.integral_same]
/-- Single-cell containment branch of `highOrderMeshProj` ($I_j \subseteq [x_l^*, x_{l+1}^*]$). -/
theorem highOrderMeshProj_single_cell {dx : ℝ} {xStar : ℤ → ℝ} (P : ℤ → ℝ → ℝ)
    {K₁ K₂ l j : ℤ} (hdx : 0 < dx) (hmono : Monotone xStar) (hK₁ : K₁ ≤ l) (hK₂ : l ≤ K₂)
    (hL : xStar l ≤ cellLeftEdge dx j) (hR : cellRightEdge dx j ≤ xStar (l + 1)) :
    dx * highOrderMeshProj dx xStar P K₁ K₂ j =
      ∫ x in cellLeftEdge dx j..cellRightEdge dx j, P l x := by
  have hab : cellLeftEdge dx j ≤ cellRightEdge dx j := (cellLeftEdge_lt_cellRightEdge hdx j).le
  rw [highOrderMeshProj_def, mul_inv_cancel_left₀ hdx.ne', Finset.sum_eq_single l]
  · rw [max_eq_left hL, min_eq_left hR, ite_eq_left hab]
  · intro k _ hkl; refine overlap_eq_zero_of_outside hab hmono ?_ (P k)
    rcases lt_or_gt_of_ne hkl with h | h
    · exact Or.inl ((hmono (by omega)).trans hL)
    · exact Or.inr (hR.trans (hmono (by omega)))
  · intro hl; exact (hl (Finset.mem_Icc.mpr ⟨hK₁, hK₂⟩)).elim
/-- Multi-cell spanning branch of `highOrderMeshProj` ($l < r$). -/
theorem highOrderMeshProj_multi_cell {dx : ℝ} {xStar : ℤ → ℝ} (P : ℤ → ℝ → ℝ)
    {K₁ K₂ l r j : ℤ} (hdx : 0 < dx) (hmono : Monotone xStar) (hlr : l < r)
    (hK₁ : K₁ ≤ l) (hK₂ : r ≤ K₂)
    (hLl : xStar l ≤ cellLeftEdge dx j) (hLr : cellLeftEdge dx j ≤ xStar (l + 1))
    (hRl : xStar r ≤ cellRightEdge dx j) (hRr : cellRightEdge dx j ≤ xStar (r + 1)) :
    dx * highOrderMeshProj dx xStar P K₁ K₂ j =
      (∫ x in cellLeftEdge dx j..xStar (l + 1), P l x) +
        (∑ k ∈ Finset.Ico (l + 1) r, ∫ x in xStar k..xStar (k + 1), P k x) +
        ∫ x in xStar r..cellRightEdge dx j, P r x := by
  have hab : cellLeftEdge dx j ≤ cellRightEdge dx j := (cellLeftEdge_lt_cellRightEdge hdx j).le
  rw [highOrderMeshProj_def, mul_inv_cancel_left₀ hdx.ne',
    ← Finset.sum_subset (Finset.Icc_subset_Icc hK₁ hK₂)]
  · have hs1 : Finset.Icc l r = insert l (Finset.Icc (l + 1) r) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hs2 : Finset.Icc (l + 1) r = insert r (Finset.Ico (l + 1) r) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hs1, Finset.sum_insert (by simp), hs2, Finset.sum_insert (by simp),
      max_eq_left hLl, min_eq_right ((hmono (by omega)).trans hRl), ite_eq_left hLr,
      max_eq_right (hLr.trans (hmono (by omega))), min_eq_left hRr, ite_eq_left hRl]
    have hint : ∑ k ∈ Finset.Ico (l + 1) r,
        (if max (cellLeftEdge dx j) (xStar k) ≤ min (cellRightEdge dx j) (xStar (k + 1)) then
          ∫ x in max (cellLeftEdge dx j) (xStar k)..min (cellRightEdge dx j) (xStar (k + 1)), P k x
        else 0) = ∑ k ∈ Finset.Ico (l + 1) r, ∫ x in xStar k..xStar (k + 1), P k x :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        rw [max_eq_right (hLr.trans (hmono hk.1)), min_eq_right ((hmono (by omega)).trans hRl),
          ite_eq_left (hmono (by omega))]
    rw [hint]; ring
  · intro k _ hnot; rw [Finset.mem_Icc, not_and_or] at hnot
    exact overlap_eq_zero_of_outside hab hmono (hnot.imp
      (fun h ↦ (hmono (by omega)).trans hLl) (fun h ↦ hRr.trans (hmono (by omega)))) (P k)
/-- Interior simplification of `highOrderMeshProj` when interior polynomials conserve cell mass. -/
theorem highOrderMeshProj_multi_cell_of_cellAvg {dx : ℝ} {xStar uTilde : ℤ → ℝ}
    {P : ℤ → ℝ → ℝ} {K₁ K₂ l r j : ℤ} (hdx : 0 < dx) (hmono : Monotone xStar) (hlr : l < r)
    (hK₁ : K₁ ≤ l) (hK₂ : r ≤ K₂)
    (hLl : xStar l ≤ cellLeftEdge dx j) (hLr : cellLeftEdge dx j ≤ xStar (l + 1))
    (hRl : xStar r ≤ cellRightEdge dx j) (hRr : cellRightEdge dx j ≤ xStar (r + 1))
    (havg : ∀ k ∈ Finset.Ico (l + 1) r,
      (∫ x in xStar k..xStar (k + 1), P k x) = (xStar (k + 1) - xStar k) * uTilde k) :
    dx * highOrderMeshProj dx xStar P K₁ K₂ j =
      (∫ x in cellLeftEdge dx j..xStar (l + 1), P l x) +
        (∑ k ∈ Finset.Ico (l + 1) r, (xStar (k + 1) - xStar k) * uTilde k) +
        ∫ x in xStar r..cellRightEdge dx j, P r x := by
  rw [highOrderMeshProj_multi_cell P hdx hmono hlr hK₁ hK₂ hLl hLr hRl hRr,
    Finset.sum_congr rfl havg]
/-- Nonuniform cell width $\Delta x_k^* = x_{k+1}^* - x_k^*$ on grid `xStar`. -/
def meshCellWidth (xStar : ℤ → ℝ) (k : ℤ) : ℝ := xStar (k + 1) - xStar k
/-- Local-coordinate WENO-AO3 reconstruction polynomial on cell `k` of `(xStar, uTilde)`. -/
noncomputable def wenoAO3MeshPoly (ε : ℝ) (xStar uTilde : ℤ → ℝ) (k : ℤ) : Polynomial ℝ :=
  wenoAO3ReconPoly ε (meshCellWidth xStar (k - 1)) (meshCellWidth xStar k)
    (meshCellWidth xStar (k + 1)) (uTilde (k - 1)) (uTilde k) (uTilde (k + 1))
/-- Local-coordinate ENO3 reconstruction polynomial on cell `k` of `(xStar, uTilde)`. -/
noncomputable def eno3MeshPoly (xStar uTilde : ℤ → ℝ) (k : ℤ) : Polynomial ℝ :=
  eno3ReconPoly (meshCellWidth xStar (k - 2)) (meshCellWidth xStar (k - 1))
    (meshCellWidth xStar k) (meshCellWidth xStar (k + 1)) (meshCellWidth xStar (k + 2))
    (uTilde (k - 2)) (uTilde (k - 1)) (uTilde k) (uTilde (k + 1)) (uTilde (k + 2))
/-- Physical-space evaluation of `wenoAO3MeshPoly` on cell `k` of `(xStar, uTilde)`. -/
noncomputable def wenoAO3MeshFun (ε : ℝ) (xStar uTilde : ℤ → ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  evalCellPoly ((xStar k + xStar (k + 1)) / 2) (meshCellWidth xStar k)
    (wenoAO3MeshPoly ε xStar uTilde k) x
/-- Physical-space evaluation of `eno3MeshPoly` on cell `k` of `(xStar, uTilde)`. -/
noncomputable def eno3MeshFun (xStar uTilde : ℤ → ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  evalCellPoly ((xStar k + xStar (k + 1)) / 2) (meshCellWidth xStar k)
    (eno3MeshPoly xStar uTilde k) x
theorem meshCellWidth_def (xStar : ℤ → ℝ) (k : ℤ) :
    meshCellWidth xStar k = xStar (k + 1) - xStar k := rfl
theorem wenoAO3MeshPoly_def (ε : ℝ) (xStar uTilde : ℤ → ℝ) (k : ℤ) :
    wenoAO3MeshPoly ε xStar uTilde k = wenoAO3ReconPoly ε (meshCellWidth xStar (k - 1))
      (meshCellWidth xStar k) (meshCellWidth xStar (k + 1))
      (uTilde (k - 1)) (uTilde k) (uTilde (k + 1)) := rfl
theorem eno3MeshPoly_def (xStar uTilde : ℤ → ℝ) (k : ℤ) :
    eno3MeshPoly xStar uTilde k = eno3ReconPoly (meshCellWidth xStar (k - 2))
      (meshCellWidth xStar (k - 1)) (meshCellWidth xStar k) (meshCellWidth xStar (k + 1))
      (meshCellWidth xStar (k + 2)) (uTilde (k - 2)) (uTilde (k - 1)) (uTilde k)
      (uTilde (k + 1)) (uTilde (k + 2)) := rfl
theorem wenoAO3MeshFun_def (ε : ℝ) (xStar uTilde : ℤ → ℝ) (k : ℤ) (x : ℝ) :
    wenoAO3MeshFun ε xStar uTilde k x = evalCellPoly ((xStar k + xStar (k + 1)) / 2)
      (meshCellWidth xStar k) (wenoAO3MeshPoly ε xStar uTilde k) x := rfl
theorem eno3MeshFun_def (xStar uTilde : ℤ → ℝ) (k : ℤ) (x : ℝ) :
    eno3MeshFun xStar uTilde k x = evalCellPoly ((xStar k + xStar (k + 1)) / 2)
      (meshCellWidth xStar k) (eno3MeshPoly xStar uTilde k) x := rfl
/-- Strict positivity of `meshCellWidth xStar k` on a strictly increasing grid `xStar`. -/
theorem meshCellWidth_pos {xStar : ℤ → ℝ} (h : StrictMono xStar) (k : ℤ) :
    0 < meshCellWidth xStar k := sub_pos.mpr (h (by omega))
/-- Exact integral of `evalCellPoly` over a strictly increasing grid cell `[x_k^*, x_{k+1}^*]`.
-/
theorem integral_evalCellPoly_meshCell {xStar : ℤ → ℝ} (h : StrictMono xStar) (k : ℤ)
    (P : Polynomial ℝ) :
    (∫ x in xStar k..xStar (k + 1),
        evalCellPoly ((xStar k + xStar (k + 1)) / 2) (meshCellWidth xStar k) P x) =
      (xStar (k + 1) - xStar k) * polyScaledAvg (-1 / 2) (1 / 2) P := by
  have h1 := integral_evalCellPoly_div_eq_polyScaledAvg (meshCellWidth_pos h k)
    ((xStar k + xStar (k + 1)) / 2) (-1 / 2) (1 / 2) P
  have hL : (xStar k + xStar (k + 1)) / 2 + meshCellWidth xStar k * (-1 / 2) = xStar k := by
    rw [meshCellWidth_def]; ring
  have hR : (xStar k + xStar (k + 1)) / 2 + meshCellWidth xStar k * (1 / 2) = xStar (k + 1) := by
    rw [meshCellWidth_def]; ring
  have hlen : meshCellWidth xStar k * ((1 / 2 : ℝ) - (-1 / 2)) = xStar (k + 1) - xStar k := by
    rw [meshCellWidth_def]; ring
  rw [hL, hR, hlen] at h1
  rw [← h1, mul_inv_cancel_left₀ (sub_ne_zero.mpr (h (by omega)).ne')]
/-- Cell-mass conservation of `wenoAO3MeshFun` on a strictly increasing grid ($\varepsilon > 0$). -/
@[simp, grind =] theorem integral_wenoAO3MeshFun_eq {ε : ℝ} {xStar : ℤ → ℝ} (hε : 0 < ε)
    (hx : StrictMono xStar) (uTilde : ℤ → ℝ) (k : ℤ) :
    (∫ x in xStar k..xStar (k + 1), wenoAO3MeshFun ε xStar uTilde k x) =
      (xStar (k + 1) - xStar k) * uTilde k := by
  simp_rw [wenoAO3MeshFun_def]
  rw [integral_evalCellPoly_meshCell hx k, wenoAO3MeshPoly_def,
    wenoAO3ReconPoly_cellAvg_center hε (meshCellWidth_pos hx _) (meshCellWidth_pos hx _)
      (meshCellWidth_pos hx _)]
/-- Cell-mass conservation of `eno3MeshFun` on a strictly increasing grid. -/
@[simp, grind =] theorem integral_eno3MeshFun_eq {xStar : ℤ → ℝ} (hx : StrictMono xStar)
    (uTilde : ℤ → ℝ) (k : ℤ) :
    (∫ x in xStar k..xStar (k + 1), eno3MeshFun xStar uTilde k x) =
      (xStar (k + 1) - xStar k) * uTilde k := by
  simp_rw [eno3MeshFun_def]
  rw [integral_evalCellPoly_meshCell hx k, eno3MeshPoly_def,
    eno3ReconPoly_cellAvg_center (meshCellWidth_pos hx _) (meshCellWidth_pos hx _)
      (meshCellWidth_pos hx _) (meshCellWidth_pos hx _) (meshCellWidth_pos hx _)]
/-- Multi-cell spanning formula for `highOrderMeshProj` with `wenoAO3MeshFun`. -/
theorem highOrderMeshProj_wenoAO3_multi_cell {ε dx : ℝ} {xStar uTilde : ℤ → ℝ}
    {K₁ K₂ l r j : ℤ} (hε : 0 < ε) (hdx : 0 < dx) (hx : StrictMono xStar) (hlr : l < r)
    (hK₁ : K₁ ≤ l) (hK₂ : r ≤ K₂)
    (hLl : xStar l ≤ cellLeftEdge dx j) (hLr : cellLeftEdge dx j ≤ xStar (l + 1))
    (hRl : xStar r ≤ cellRightEdge dx j) (hRr : cellRightEdge dx j ≤ xStar (r + 1)) :
    dx * highOrderMeshProj dx xStar (wenoAO3MeshFun ε xStar uTilde) K₁ K₂ j =
      (∫ x in cellLeftEdge dx j..xStar (l + 1), wenoAO3MeshFun ε xStar uTilde l x) +
        (∑ k ∈ Finset.Ico (l + 1) r, (xStar (k + 1) - xStar k) * uTilde k) +
        ∫ x in xStar r..cellRightEdge dx j, wenoAO3MeshFun ε xStar uTilde r x :=
  highOrderMeshProj_multi_cell_of_cellAvg hdx hx.monotone hlr hK₁ hK₂ hLl hLr hRl hRr
    fun k _ ↦ integral_wenoAO3MeshFun_eq hε hx uTilde k
/-- Multi-cell spanning formula for `highOrderMeshProj` with `eno3MeshFun`. -/
theorem highOrderMeshProj_eno3_multi_cell {dx : ℝ} {xStar uTilde : ℤ → ℝ}
    {K₁ K₂ l r j : ℤ} (hdx : 0 < dx) (hx : StrictMono xStar) (hlr : l < r)
    (hK₁ : K₁ ≤ l) (hK₂ : r ≤ K₂)
    (hLl : xStar l ≤ cellLeftEdge dx j) (hLr : cellLeftEdge dx j ≤ xStar (l + 1))
    (hRl : xStar r ≤ cellRightEdge dx j) (hRr : cellRightEdge dx j ≤ xStar (r + 1)) :
    dx * highOrderMeshProj dx xStar (eno3MeshFun xStar uTilde) K₁ K₂ j =
      (∫ x in cellLeftEdge dx j..xStar (l + 1), eno3MeshFun xStar uTilde l x) +
        (∑ k ∈ Finset.Ico (l + 1) r, (xStar (k + 1) - xStar k) * uTilde k) +
        ∫ x in xStar r..cellRightEdge dx j, eno3MeshFun xStar uTilde r x :=
  highOrderMeshProj_multi_cell_of_cellAvg hdx hx.monotone hlr hK₁ hK₂ hLl hLr hRl hRr
    fun k _ ↦ integral_eno3MeshFun_eq hx uTilde k
/-- Single-cell containment branch of `firstOrderMeshProj`. -/
theorem firstOrderMeshProj_single_cell {dx : ℝ} {xStar : ℤ → ℝ} (uTilde : ℤ → ℝ)
    {K₁ K₂ l j : ℤ} (hdx : 0 < dx) (hmono : Monotone xStar) (hK₁ : K₁ ≤ l) (hK₂ : l ≤ K₂)
    (hL : xStar l ≤ cellLeftEdge dx j) (hR : cellRightEdge dx j ≤ xStar (l + 1)) :
    dx * firstOrderMeshProj dx xStar uTilde K₁ K₂ j = dx * uTilde l ∧
      firstOrderMeshProj dx xStar uTilde K₁ K₂ j = uTilde l := by
  have hm := highOrderMeshProj_single_cell (fun k _ ↦ uTilde k) hdx hmono hK₁ hK₂ hL hR
  rw [← firstOrderMeshProj_def, intervalIntegral.integral_const, cellRightEdge_sub_cellLeftEdge,
    smul_eq_mul] at hm
  exact ⟨hm, mul_left_cancel₀ hdx.ne' hm⟩
/-- Multi-cell spanning branch of `firstOrderMeshProj`. -/
theorem firstOrderMeshProj_multi_cell {dx : ℝ} {xStar : ℤ → ℝ} (uTilde : ℤ → ℝ)
    {K₁ K₂ l r j : ℤ} (hdx : 0 < dx) (hmono : Monotone xStar) (hlr : l < r)
    (hK₁ : K₁ ≤ l) (hK₂ : r ≤ K₂)
    (hLl : xStar l ≤ cellLeftEdge dx j) (hLr : cellLeftEdge dx j ≤ xStar (l + 1))
    (hRl : xStar r ≤ cellRightEdge dx j) (hRr : cellRightEdge dx j ≤ xStar (r + 1)) :
    dx * firstOrderMeshProj dx xStar uTilde K₁ K₂ j =
      (xStar (l + 1) - cellLeftEdge dx j) * uTilde l +
        (∑ k ∈ Finset.Ico (l + 1) r, (xStar (k + 1) - xStar k) * uTilde k) +
        (cellRightEdge dx j - xStar r) * uTilde r := by
  rw [firstOrderMeshProj_def,
    highOrderMeshProj_multi_cell (fun k _ ↦ uTilde k) hdx hmono hlr hK₁ hK₂ hLl hLr hRl hRr]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
/-- Global piecewise function evaluating `P k x` on each half-open cell $[x_k^*, x_{k+1}^*)$. -/
noncomputable def piecewiseMeshFun (xStar : ℤ → ℝ) (P : ℤ → ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact P (if h : ∃ k : ℤ, xStar k ≤ x ∧ x < xStar (k + 1) then Classical.choose h else 0) x
theorem piecewiseMeshFun_def (xStar : ℤ → ℝ) (P : ℤ → ℝ → ℝ) (x : ℝ) :
    piecewiseMeshFun xStar P x = by
      classical
      exact P (if h : ∃ k : ℤ, xStar k ≤ x ∧ x < xStar (k + 1) then Classical.choose h else 0) x :=
  rfl
/-- Constant-cell specialization of `piecewiseMeshFun`. -/
@[simp] theorem piecewiseMeshFun_const_cell (xStar : ℤ → ℝ) (g : ℝ → ℝ) (x : ℝ) :
    piecewiseMeshFun xStar (fun _ ↦ g) x = g x := rfl
private lemma piecewiseMeshFun_of_mem_Ico {xStar : ℤ → ℝ} (hmono : Monotone xStar) (P : ℤ → ℝ → ℝ)
    {k : ℤ} {x : ℝ} (hx : x ∈ Ico (xStar k) (xStar (k + 1))) :
    piecewiseMeshFun xStar P x = P k x := by
  have hex : ∃ m : ℤ, xStar m ≤ x ∧ x < xStar (m + 1) := ⟨k, hx.1, hx.2⟩
  rw [piecewiseMeshFun_def]; simp only [hex, ↓reduceDIte]
  obtain ⟨hlo, hhi⟩ := Classical.choose_spec hex
  rcases lt_trichotomy (Classical.choose hex) k with hlt | hEq | hgt
  · exfalso; linarith [hmono (by omega : Classical.choose hex + 1 ≤ k), hx.1]
  · rw [hEq]
  · exfalso; linarith [hmono (by omega : k + 1 ≤ Classical.choose hex), hx.2]
private lemma ae_eq_piecewiseMeshFun_on_subinterval {xStar : ℤ → ℝ} (hmono : Monotone xStar)
    {P : ℤ → ℝ → ℝ} {k : ℤ} {a b : ℝ} (hab : a ≤ b) (ha : xStar k ≤ a) (hb : b ≤ xStar (k + 1))
    (hcont : ContinuousOn (P k) (Icc (xStar k) (xStar (k + 1)))) :
    IntervalIntegrable (piecewiseMeshFun xStar P) volume a b ∧
      (∫ x in a..b, piecewiseMeshFun xStar P x) = ∫ x in a..b, P k x := by
  have hint_Pk : IntervalIntegrable (P k) volume a b :=
    (hcont.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨IntervalIntegrable.refl, by simp⟩
  · have hae_Ioc : ∀ᵐ x ∂volume, x ∈ uIoc a b → piecewiseMeshFun xStar P x = P k x := by
      rw [uIoc_of_le hab]; filter_upwards [Ioo_ae_eq_Ioc.mem_iff] with x hiff hx
      exact piecewiseMeshFun_of_mem_Ico hmono P
        ⟨ha.trans (hiff.mpr hx).1.le, (hiff.mpr hx).2.trans_le hb⟩
    have hae_r : piecewiseMeshFun xStar P =ᵐ[volume.restrict (uIoc a b)] P k :=
      (ae_restrict_iff' measurableSet_uIoc).mpr hae_Ioc
    exact ⟨hint_Pk.congr_ae hae_r.symm, intervalIntegral.integral_congr_ae hae_Ioc⟩
/-- Identification of `highOrderMeshProj` with `cellAverageInt dx (piecewiseMeshFun xStar P) j`. -/
theorem highOrderMeshProj_eq_cellAverageInt_piecewiseMeshFun {dx : ℝ} {xStar : ℤ → ℝ}
    {P : ℤ → ℝ → ℝ} {K₁ K₂ j : ℤ} (hdx : 0 < dx) (hmono : Monotone xStar) (hK : K₁ ≤ K₂)
    (hcovL : xStar K₁ ≤ cellLeftEdge dx j) (hcovR : cellRightEdge dx j ≤ xStar (K₂ + 1))
    (hcont : ∀ k ∈ Finset.Icc K₁ K₂, ContinuousOn (P k) (Icc (xStar k) (xStar (k + 1)))) :
    IntervalIntegrable (piecewiseMeshFun xStar P) volume
        (cellLeftEdge dx j) (cellRightEdge dx j) ∧
      highOrderMeshProj dx xStar P K₁ K₂ j = cellAverageInt dx (piecewiseMeshFun xStar P) j := by
  have hab : cellLeftEdge dx j ≤ cellRightEdge dx j := (cellLeftEdge_lt_cellRightEdge hdx j).le
  let cl : ℤ → ℝ := fun k ↦ clampEdge (cellLeftEdge dx j) (cellRightEdge dx j) (xStar k)
  have hstep : ∀ k ∈ Finset.Icc K₁ K₂,
      IntervalIntegrable (piecewiseMeshFun xStar P) volume (cl k) (cl (k + 1)) ∧
        (if max (cellLeftEdge dx j) (xStar k) ≤ min (cellRightEdge dx j) (xStar (k + 1)) then
          ∫ x in max (cellLeftEdge dx j) (xStar k)..min (cellRightEdge dx j) (xStar (k + 1)), P k x
        else 0) = ∫ x in cl k..cl (k + 1), piecewiseMeshFun xStar P x := fun k hk ↦ by
    have hle : cl k ≤ cl (k + 1) := clampEdge_mono _ _ (hmono (by omega))
    rw [overlap_eq_clampEdge hab (hmono (by omega)) (P k)]
    rcases eq_or_lt_of_le hle with hsame | hlt
    · change IntervalIntegrable _ _ (cl k) (cl (k + 1)) ∧ (∫ x in cl k..cl (k + 1), P k x) = _
      rw [hsame]; exact ⟨IntervalIntegrable.refl, by simp⟩
    · obtain ⟨hz1, hz2⟩ := clampEdge_bounds_of_lt hab hlt
      obtain ⟨hi, heq⟩ := ae_eq_piecewiseMeshFun_on_subinterval hmono hle hz1 hz2 (hcont k hk)
      exact ⟨hi, heq.symm⟩
  obtain ⟨hint_tot, hsum_tot⟩ :=
    sum_Icc_adjacent_intervalIntegral cl hK fun k hk ↦ (hstep k hk).1
  have h1 : cl K₁ = cellLeftEdge dx j := by
    simp only [cl, clampEdge, max_eq_left hcovL, min_eq_right hab]
  have h2 : cl (K₂ + 1) = cellRightEdge dx j := by
    simp only [cl, clampEdge, max_eq_right (hab.trans hcovR), min_eq_left hcovR]
  rw [h1, h2] at hint_tot hsum_tot
  refine ⟨hint_tot, ?_⟩
  rw [highOrderMeshProj_def, Finset.sum_congr rfl fun k hk ↦ (hstep k hk).2, hsum_tot,
    cellAverageInt_def, smul_eq_mul]
/-- $L^2$-orthogonality of `highOrderMeshProj` onto constants over $I_j$. -/
theorem highOrderMeshProj_l2_orthog_const {dx : ℝ} {xStar : ℤ → ℝ} {P : ℤ → ℝ → ℝ}
    {K₁ K₂ j : ℤ} (c : ℝ) (hdx : 0 < dx) (hmono : Monotone xStar) (hK : K₁ ≤ K₂)
    (hcovL : xStar K₁ ≤ cellLeftEdge dx j) (hcovR : cellRightEdge dx j ≤ xStar (K₂ + 1))
    (hcont : ∀ k ∈ Finset.Icc K₁ K₂, ContinuousOn (P k) (Icc (xStar k) (xStar (k + 1)))) :
    ∫ x in cellLeftEdge dx j..cellRightEdge dx j,
      (piecewiseMeshFun xStar P x - highOrderMeshProj dx xStar P K₁ K₂ j) * c = 0 := by
  obtain ⟨hint, havg⟩ :=
    highOrderMeshProj_eq_cellAverageInt_piecewiseMeshFun hdx hmono hK hcovL hcovR hcont
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub hint intervalIntegrable_const, intervalIntegral.integral_const,
    cellRightEdge_sub_cellLeftEdge, smul_eq_mul, havg]
  have hdx_mul := dx_smul_cellAverageInt hdx.ne' (piecewiseMeshFun xStar P) j
  rw [smul_eq_mul] at hdx_mul; rw [hdx_mul, sub_self, zero_mul]
/-- Constant-state reproduction of `highOrderMeshProj`. -/
theorem highOrderMeshProj_const {dx : ℝ} {xStar : ℤ → ℝ} {K₁ K₂ j : ℤ} (c : ℝ)
    (hdx : 0 < dx) (hmono : Monotone xStar) (hK : K₁ ≤ K₂)
    (hcovL : xStar K₁ ≤ cellLeftEdge dx j) (hcovR : cellRightEdge dx j ≤ xStar (K₂ + 1)) :
    highOrderMeshProj dx xStar (fun _ _ ↦ c) K₁ K₂ j = c := by
  rw [(highOrderMeshProj_eq_cellAverageInt_piecewiseMeshFun hdx hmono hK hcovL hcovR
    fun _ _ ↦ continuousOn_const).2]
  exact cellAverageInt_const hdx.ne' c j
/-- Constant-state reproduction of `firstOrderMeshProj`. -/
theorem firstOrderMeshProj_const {dx : ℝ} {xStar : ℤ → ℝ} {K₁ K₂ j : ℤ} (c : ℝ)
    (hdx : 0 < dx) (hmono : Monotone xStar) (hK : K₁ ≤ K₂)
    (hcovL : xStar K₁ ≤ cellLeftEdge dx j) (hcovR : cellRightEdge dx j ≤ xStar (K₂ + 1)) :
    firstOrderMeshProj dx xStar (fun _ ↦ c) K₁ K₂ j = c :=
  highOrderMeshProj_const c hdx hmono hK hcovL hcovR
/-- Maximum-principle (`[b, a]`) preservation of `firstOrderMeshProj`. -/
theorem firstOrderMeshProj_mem_Icc {dx b a : ℝ} {xStar uTilde : ℤ → ℝ} {K₁ K₂ j : ℤ}
    (hdx : 0 < dx) (hmono : Monotone xStar) (hK : K₁ ≤ K₂)
    (hcovL : xStar K₁ ≤ cellLeftEdge dx j) (hcovR : cellRightEdge dx j ≤ xStar (K₂ + 1))
    (hbd : ∀ k ∈ Finset.Icc K₁ K₂, b ≤ uTilde k ∧ uTilde k ≤ a) :
    firstOrderMeshProj dx xStar uTilde K₁ K₂ j ∈ Icc b a := by
  have hab : cellLeftEdge dx j ≤ cellRightEdge dx j := (cellLeftEdge_lt_cellRightEdge hdx j).le
  have hle : ∀ {f g : ℤ → ℝ}, (∀ k ∈ Finset.Icc K₁ K₂, f k ≤ g k) →
      firstOrderMeshProj dx xStar f K₁ K₂ j ≤ firstOrderMeshProj dx xStar g K₁ K₂ j := by
    intro f g hfg
    rw [firstOrderMeshProj_def, firstOrderMeshProj_def, highOrderMeshProj_def,
      highOrderMeshProj_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (inv_nonneg.mpr hdx.le)
    rw [overlap_eq_clampEdge hab (hmono (by omega)), overlap_eq_clampEdge hab (hmono (by omega)),
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hfg k hk)
      (sub_nonneg.mpr (clampEdge_mono _ _ (hmono (by omega))))
  exact ⟨firstOrderMeshProj_const b hdx hmono hK hcovL hcovR ▸ hle fun k hk ↦ (hbd k hk).1,
    firstOrderMeshProj_const a hdx hmono hK hcovL hcovR ▸ hle fun k hk ↦ (hbd k hk).2⟩
/-- Exact discrete mass conservation of `highOrderMeshProj` across aligned uniform and nonuniform
partitions (`xStar K₁ = cellLeftEdge dx j₁` and `xStar (K₂ + 1) = cellRightEdge dx j₂`). -/
theorem sum_highOrderMeshProj_mass {dx : ℝ} {xStar : ℤ → ℝ} {P : ℤ → ℝ → ℝ}
    {j₁ j₂ K₁ K₂ : ℤ} (hj : j₁ ≤ j₂) (hdx : 0 < dx) (hmono : Monotone xStar)
    (halignL : xStar K₁ = cellLeftEdge dx j₁) (halignR : xStar (K₂ + 1) = cellRightEdge dx j₂)
    (hcont : ∀ k ∈ Finset.Icc K₁ K₂, ContinuousOn (P k) (Icc (xStar k) (xStar (k + 1)))) :
    ∑ j ∈ Finset.Icc j₁ j₂, dx * highOrderMeshProj dx xStar P K₁ K₂ j =
      ∑ k ∈ Finset.Icc K₁ K₂, ∫ x in xStar k..xStar (k + 1), P k x := by
  simp_rw [highOrderMeshProj_def, mul_inv_cancel_left₀ hdx.ne']
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_bounds := Finset.mem_Icc.mp hk; have hx_le : xStar k ≤ xStar (k + 1) := hmono (by omega)
  let d : ℤ → ℝ := fun j ↦ clampEdge (xStar k) (xStar (k + 1)) (cellLeftEdge dx j)
  have hterm : ∀ j ∈ Finset.Icc j₁ j₂,
      (if max (cellLeftEdge dx j) (xStar k) ≤ min (cellRightEdge dx j) (xStar (k + 1)) then
        ∫ x in max (cellLeftEdge dx j) (xStar k)..min (cellRightEdge dx j) (xStar (k + 1)), P k x
      else 0) = ∫ x in d j..d (j + 1), P k x := fun j _ ↦ by
    rw [max_comm, min_comm, overlap_eq_clampEdge hx_le (cellLeftEdge_lt_cellRightEdge hdx j).le,
      cellRightEdge_eq_succ_cellLeftEdge]
  have hint : ∀ j ∈ Finset.Icc j₁ j₂, IntervalIntegrable (P k) volume (d j) (d (j + 1)) :=
    fun j _ ↦ ((hcont k hk).mono (uIcc_subset_Icc (clampEdge_mem hx_le _)
      (clampEdge_mem hx_le _))).intervalIntegrable
  rw [Finset.sum_congr rfl hterm, (sum_Icc_adjacent_intervalIntegral d hj hint).2]
  have hd_L : d j₁ = xStar k := by
    simp only [d, clampEdge, max_eq_left (halignL ▸ hmono hk_bounds.1), min_eq_right hx_le]
  have hd_R : d (j₂ + 1) = xStar (k + 1) := by
    have h2 : xStar (k + 1) ≤ cellLeftEdge dx (j₂ + 1) :=
      cellRightEdge_eq_succ_cellLeftEdge dx j₂ ▸ halignR ▸ hmono (by omega)
    simp only [d, clampEdge, max_eq_right (hx_le.trans h2), min_eq_left h2]
  rw [hd_L, hd_R]
/-- Exact discrete mass conservation of `firstOrderMeshProj` across aligned partitions. -/
theorem sum_firstOrderMeshProj_mass {dx : ℝ} {xStar uTilde : ℤ → ℝ}
    {j₁ j₂ K₁ K₂ : ℤ} (hj : j₁ ≤ j₂) (hdx : 0 < dx) (hmono : Monotone xStar)
    (halignL : xStar K₁ = cellLeftEdge dx j₁) (halignR : xStar (K₂ + 1) = cellRightEdge dx j₂) :
    ∑ j ∈ Finset.Icc j₁ j₂, dx * firstOrderMeshProj dx xStar uTilde K₁ K₂ j =
      ∑ k ∈ Finset.Icc K₁ K₂, (xStar (k + 1) - xStar k) * uTilde k := by
  simp_rw [firstOrderMeshProj_def]
  rw [sum_highOrderMeshProj_mass hj hdx hmono halignL halignR fun _ _ ↦ continuousOn_const]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [intervalIntegral.integral_const, smul_eq_mul]
/-- Exact quadratic polynomial reproduction of `highOrderMeshProj` with `eno3MeshFun` on any
strictly increasing nonuniform mesh `xStar`. -/
theorem highOrderMeshProj_eno3_reproduces_deg_le_two {dx : ℝ} {xStar : ℤ → ℝ}
    {K₁ K₂ j : ℤ} (hdx : 0 < dx) (hx : StrictMono xStar) (hK : K₁ ≤ K₂)
    (hcovL : xStar K₁ ≤ cellLeftEdge dx j) (hcovR : cellRightEdge dx j ≤ xStar (K₂ + 1))
    {q : ℝ[X]} (hq : q.natDegree ≤ 2) :
    let uExact := fun m ↦ nonuniformCellAvg (xStar m) (xStar (m + 1)) (fun x ↦ q.eval x)
    highOrderMeshProj dx xStar (eno3MeshFun xStar uExact) K₁ K₂ j =
      cellAverageInt dx (fun x ↦ q.eval x) j := by
  intro uExact
  have hfn : eno3MeshFun xStar uExact = fun _ x ↦ q.eval x := by
    ext k x
    let dx0 := meshCellWidth xStar k; let xMid := (xStar k + xStar (k + 1)) / 2
    have hdx0 : 0 < dx0 := meshCellWidth_pos hx k
    let A : ℝ[X] := Polynomial.C xMid + Polynomial.C dx0 * Polynomial.X
    have hA_deg : A.natDegree ≤ 1 := Polynomial.natDegree_add_le_of_degree_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp))
    let qLoc : ℝ[X] := q.comp A
    have hqLoc_deg : qLoc.natDegree ≤ 2 :=
      Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hA_deg).trans (by omega))
    have hqLoc_eval : ∀ y : ℝ, evalCellPoly xMid dx0 qLoc y = q.eval y := fun y ↦ by
      rw [evalCellPoly_def, cellLocalCoord_def]
      simp only [qLoc, A, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      rw [mul_div_cancel₀ _ hdx0.ne', add_sub_cancel]
    have havg_eq : ∀ (m : ℤ) (sL sR : ℝ),
        xMid + dx0 * sL = xStar m → xMid + dx0 * sR = xStar (m + 1) →
          uExact m = polyScaledAvg sL sR qLoc := fun m sL sR hL hR ↦ by
      rw [← integral_evalCellPoly_div_eq_polyScaledAvg hdx0 xMid sL sR qLoc]; simp_rw [hqLoc_eval]
      rw [hL, hR, show dx0 * (sR - sL) = xStar (m + 1) - xStar m by linarith,
        ← nonuniformCellAvg_def]
    have hcancel : ∀ w : ℝ, dx0 * (w / dx0) = w := fun w ↦ mul_div_cancel₀ w hdx0.ne'
    have he2 : xMid + dx0 * (-1 / 2) = xStar k := by dsimp [xMid, dx0]; rw [meshCellWidth_def]; ring
    have he3 : xMid + dx0 * (1 / 2) = xStar (k + 1) := by
      dsimp [xMid, dx0]; rw [meshCellWidth_def]; ring
    have he1 : xMid + dx0 * (-1 / 2 - meshCellWidth xStar (k - 1) / dx0) = xStar (k - 1) := by
      rw [mul_sub, hcancel, ← add_sub_assoc, he2, meshCellWidth_def, show k - 1 + 1 = k by ring]
      ring
    have he0 : xMid + dx0 * (-1 / 2 - (meshCellWidth xStar (k - 1) +
        meshCellWidth xStar (k - 2)) / dx0) = xStar (k - 2) := by
      rw [mul_sub, hcancel, ← add_sub_assoc, he2, meshCellWidth_def, meshCellWidth_def,
        show k - 1 + 1 = k by ring, show k - 2 + 1 = k - 1 by ring]; ring
    have he4 : xMid + dx0 * (1 / 2 + meshCellWidth xStar (k + 1) / dx0) = xStar (k + 2) := by
      rw [mul_add, hcancel, ← add_assoc, he3, meshCellWidth_def, show k + 1 + 1 = k + 2 by ring]
      ring
    have he5 : xMid + dx0 * (1 / 2 + (meshCellWidth xStar (k + 1) +
        meshCellWidth xStar (k + 2)) / dx0) = xStar (k + 3) := by
      rw [mul_add, hcancel, ← add_assoc, he3, meshCellWidth_def, meshCellWidth_def,
        show k + 1 + 1 = k + 2 by ring, show k + 2 + 1 = k + 3 by ring]; ring
    have hpoly : eno3MeshPoly xStar uExact k = qLoc := by
      rw [eno3MeshPoly_def,
        havg_eq (k - 2) _ _ he0 (by rw [show k - 2 + 1 = k - 1 by ring]; exact he1),
        havg_eq (k - 1) _ _ he1 (by rw [show k - 1 + 1 = k by ring]; exact he2),
        havg_eq k _ _ he2 he3,
        havg_eq (k + 1) _ _ he3 (by rw [show k + 1 + 1 = k + 2 by ring]; exact he4),
        havg_eq (k + 2) _ _ he4 (by rw [show k + 2 + 1 = k + 3 by ring]; exact he5)]
      exact eno3ReconPoly_reproduces_deg_le_two (meshCellWidth_pos hx _) (meshCellWidth_pos hx _)
        hdx0 (meshCellWidth_pos hx _) (meshCellWidth_pos hx _) hqLoc_deg
    rw [eno3MeshFun_def, hpoly, hqLoc_eval]
  rw [hfn, (highOrderMeshProj_eq_cellAverageInt_piecewiseMeshFun hdx hx.monotone hK hcovL hcovR
    fun _ _ ↦ (Polynomial.continuous q).continuousOn).2]
  rfl
private noncomputable def periodicProjLeftIdx (M N : ℕ) (dx : ℝ) (xStar : ℤ → ℝ) (j : ℤ) : ℤ :=
  ⌊(cellLeftEdge dx j - xStar 0) / ((N : ℝ) * dx)⌋ * (M : ℤ)
private noncomputable def periodicProjRightIdx (M N : ℕ) (dx : ℝ) (xStar : ℤ → ℝ) (j : ℤ) : ℤ :=
  (⌊(cellRightEdge dx j - xStar 0) / ((N : ℝ) * dx)⌋ + 1) * (M : ℤ) - 1
/-- Dynamic-window $L^2$ mesh projection for an `(M, N * dx)`-periodic mesh `(xStar, P)`. -/
noncomputable def periodicMeshProj (M N : ℕ) (dx : ℝ) (xStar : ℤ → ℝ) (P : ℤ → ℝ → ℝ)
    (j : ℤ) : ℝ :=
  highOrderMeshProj dx xStar P
    (⌊(cellLeftEdge dx j - xStar 0) / ((N : ℝ) * dx)⌋ * (M : ℤ))
    ((⌊(cellRightEdge dx j - xStar 0) / ((N : ℝ) * dx)⌋ + 1) * (M : ℤ) - 1) j
theorem periodicMeshProj_def (M N : ℕ) (dx : ℝ) (xStar : ℤ → ℝ) (P : ℤ → ℝ → ℝ) (j : ℤ) :
    periodicMeshProj M N dx xStar P j = highOrderMeshProj dx xStar P
      (⌊(cellLeftEdge dx j - xStar 0) / ((N : ℝ) * dx)⌋ * (M : ℤ))
      ((⌊(cellRightEdge dx j - xStar 0) / ((N : ℝ) * dx)⌋ + 1) * (M : ℤ) - 1) j := rfl
/-- Integer-multiple shift identity for an `(M, L)`-periodic grid node sequence `xStar`. -/
theorem xStar_add_zsmul {M : ℕ} {L : ℝ} {xStar : ℤ → ℝ}
    (hper : ∀ k : ℤ, xStar (k + (M : ℤ)) = xStar k + L) (k q : ℤ) :
    xStar (k + q * (M : ℤ)) = xStar k + (q : ℝ) * L := by
  induction q using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show k + ((n : ℤ) + 1) * (M : ℤ) = (k + (n : ℤ) * (M : ℤ)) + (M : ℤ) by ring, hper, ih]
    push_cast; ring
  | pred n ih =>
    have hstep := hper (k + (-(n : ℤ) - 1) * (M : ℤ))
    rw [show k + (-(n : ℤ) - 1) * (M : ℤ) + (M : ℤ) = k + -(n : ℤ) * (M : ℤ) by ring, ih] at hstep
    push_cast at hstep ⊢; linarith
private lemma periodicProj_window_bounds {M N : ℕ} {dx : ℝ} {xStar : ℤ → ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hdx : 0 < dx)
    (hx_per : ∀ k : ℤ, xStar (k + (M : ℤ)) = xStar k + (N : ℝ) * dx) (j : ℤ) :
    periodicProjLeftIdx M N dx xStar j ≤ periodicProjRightIdx M N dx xStar j ∧
      xStar (periodicProjLeftIdx M N dx xStar j) ≤ cellLeftEdge dx j ∧
      cellRightEdge dx j ≤ xStar (periodicProjRightIdx M N dx xStar j + 1) := by
  set L : ℝ := (N : ℝ) * dx; have hL_pos : 0 < L := mul_pos (by exact_mod_cast hN) hdx
  set qL := ⌊(cellLeftEdge dx j - xStar 0) / L⌋; set qR := ⌊(cellRightEdge dx j - xStar 0) / L⌋
  have hq_le : qL ≤ qR := Int.floor_mono <|
    div_le_div_of_nonneg_right (by linarith [cellLeftEdge_lt_cellRightEdge hdx j]) hL_pos.le
  have hM_int : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  refine ⟨?_, ?_, ?_⟩
  · change qL * (M : ℤ) ≤ (qR + 1) * (M : ℤ) - 1; nlinarith
  · have hxL := xStar_add_zsmul hx_per 0 qL; rw [zero_add] at hxL
    change xStar (qL * (M : ℤ)) ≤ _; rw [hxL]
    linarith [(le_div_iff₀ hL_pos).mp (Int.floor_le ((cellLeftEdge dx j - xStar 0) / L))]
  · have hxR := xStar_add_zsmul hx_per 0 (qR + 1); rw [zero_add] at hxR
    change _ ≤ xStar ((qR + 1) * (M : ℤ) - 1 + 1); rw [sub_add_cancel, hxR]
    have hfl : (cellRightEdge dx j - xStar 0) / L < ((qR + 1 : ℤ) : ℝ) := by
      push_cast; exact Int.lt_floor_add_one _
    linarith [(div_lt_iff₀ hL_pos).mp hfl]
private lemma periodic_piecewiseMeshFun {M : ℕ} {L : ℝ} {xStar : ℤ → ℝ} {P : ℤ → ℝ → ℝ}
    (hL : 0 < L) (hmono : Monotone xStar)
    (hx_per : ∀ k : ℤ, xStar (k + (M : ℤ)) = xStar k + L)
    (hP_per : ∀ (k : ℤ) (x : ℝ), P (k + (M : ℤ)) (x + L) = P k x) :
    Function.Periodic (piecewiseMeshFun xStar P) L := fun x ↦ by
  set q := ⌊(x - xStar 0) / L⌋
  have hlo : xStar (q * (M : ℤ)) ≤ x := by
    have hxL := xStar_add_zsmul hx_per 0 q; rw [zero_add] at hxL; rw [hxL]
    linarith [(le_div_iff₀ hL).mp (Int.floor_le ((x - xStar 0) / L))]
  have hhi : x < xStar ((q + 1) * (M : ℤ)) := by
    have hxR := xStar_add_zsmul hx_per 0 (q + 1); rw [zero_add] at hxR; rw [hxR]
    have h1 : (x - xStar 0) / L < ((q + 1 : ℤ) : ℝ) := by push_cast; exact Int.lt_floor_add_one _
    linarith [(div_lt_iff₀ hL).mp h1]
  have hex : ∃ k : ℤ, xStar k ≤ x ∧ x < xStar (k + 1) := by
    by_contra hnone; push Not at hnone
    have hall : ∀ n : ℕ, n ≤ M → xStar (q * (M : ℤ) + (n : ℤ)) ≤ x := fun n _ ↦ by
      induction n with
      | zero => simpa using hlo
      | succ m ih =>
        have hstep := hnone (q * (M : ℤ) + (m : ℤ)) (ih (by omega))
        rwa [show q * (M : ℤ) + ((m + 1 : ℕ) : ℤ) = q * (M : ℤ) + (m : ℤ) + 1 by push_cast; ring]
    have hM_le := hall M le_rfl
    rw [show q * (M : ℤ) + (M : ℤ) = (q + 1) * (M : ℤ) by ring] at hM_le; linarith
  obtain ⟨k, hkL, hkR⟩ := hex
  have hk_shift : x + L ∈ Ico (xStar (k + (M : ℤ))) (xStar (k + (M : ℤ) + 1)) := by
    rw [mem_Ico, hx_per k, show k + (M : ℤ) + 1 = (k + 1) + (M : ℤ) by ring, hx_per (k + 1)]
    exact ⟨by linarith, by linarith⟩
  rw [piecewiseMeshFun_of_mem_Ico hmono P hk_shift,
    piecewiseMeshFun_of_mem_Ico hmono P ⟨hkL, hkR⟩, hP_per k x]
private lemma periodicMeshProj_eq_cellAvg_piecewise {M N : ℕ} {dx : ℝ} {xStar : ℤ → ℝ}
    {P : ℤ → ℝ → ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hdx : 0 < dx) (hmono : Monotone xStar)
    (hx_per : ∀ k : ℤ, xStar (k + (M : ℤ)) = xStar k + (N : ℝ) * dx)
    (hcont : ∀ k : ℤ, ContinuousOn (P k) (Icc (xStar k) (xStar (k + 1)))) (j : ℤ) :
    IntervalIntegrable (piecewiseMeshFun xStar P) volume
        (cellLeftEdge dx j) (cellRightEdge dx j) ∧
      periodicMeshProj M N dx xStar P j = cellAverageInt dx (piecewiseMeshFun xStar P) j := by
  obtain ⟨hK, hcL, hcR⟩ := periodicProj_window_bounds hM hN hdx hx_per j
  dsimp only [periodicProjLeftIdx, periodicProjRightIdx] at hK hcL hcR
  rw [periodicMeshProj_def]
  exact highOrderMeshProj_eq_cellAverageInt_piecewiseMeshFun hdx hmono hK hcL hcR fun k _ ↦ hcont k
/-- Exact `N`-periodicity of `periodicMeshProj` on a monotone `(M, N * dx)`-periodic mesh. -/
theorem periodicMeshProj_periodic {M N : ℕ} {dx : ℝ} {xStar : ℤ → ℝ} {P : ℤ → ℝ → ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hdx : 0 < dx) (hmono : Monotone xStar)
    (hx_per : ∀ k : ℤ, xStar (k + (M : ℤ)) = xStar k + (N : ℝ) * dx)
    (hP_per : ∀ (k : ℤ) (x : ℝ), P (k + (M : ℤ)) (x + (N : ℝ) * dx) = P k x)
    (hcont : ∀ k : ℤ, ContinuousOn (P k) (Icc (xStar k) (xStar (k + 1)))) (j : ℤ) :
    periodicMeshProj M N dx xStar P (j + (N : ℤ)) = periodicMeshProj M N dx xStar P j := by
  set L : ℝ := (N : ℝ) * dx
  have hf := periodic_piecewiseMeshFun (mul_pos (by exact_mod_cast hN) hdx) hmono hx_per hP_per
  rw [(periodicMeshProj_eq_cellAvg_piecewise hM hN hdx hmono hx_per hcont (j + (N : ℤ))).2,
    (periodicMeshProj_eq_cellAvg_piecewise hM hN hdx hmono hx_per hcont j).2,
    cellAverageInt_def, cellAverageInt_def,
    show cellLeftEdge dx (j + (N : ℤ)) = cellLeftEdge dx j + L by
      rw [cellLeftEdge_def, cellLeftEdge_def]; dsimp only [L]; push_cast; ring,
    show cellRightEdge dx (j + (N : ℤ)) = cellRightEdge dx j + L by
      rw [cellRightEdge_def, cellRightEdge_def]; dsimp only [L]; push_cast; ring,
    ← intervalIntegral.integral_comp_add_right _ L]
  congr 1; exact intervalIntegral.integral_congr fun x _ ↦ hf x
/-- Exact periodic discrete mass conservation of `periodicMeshProj` over one uniform period
`1 .. N`. -/
theorem sum_periodicMeshProj_mass {M N : ℕ} {dx : ℝ} {xStar : ℤ → ℝ} {P : ℤ → ℝ → ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hdx : 0 < dx) (hmono : Monotone xStar)
    (hx_per : ∀ k : ℤ, xStar (k + (M : ℤ)) = xStar k + (N : ℝ) * dx)
    (hP_per : ∀ (k : ℤ) (x : ℝ), P (k + (M : ℤ)) (x + (N : ℝ) * dx) = P k x)
    (hcont : ∀ k : ℤ, ContinuousOn (P k) (Icc (xStar k) (xStar (k + 1)))) :
    ∑ j ∈ Finset.Icc 1 (N : ℤ), dx * periodicMeshProj M N dx xStar P j =
      ∑ k ∈ Finset.Ico 0 (M : ℤ), ∫ x in xStar k..xStar (k + 1), P k x := by
  set f := piecewiseMeshFun xStar P
  have hf_per := periodic_piecewiseMeshFun (mul_pos (by exact_mod_cast hN) hdx) hmono hx_per hP_per
  have hj_eq : ∀ j : ℤ, IntervalIntegrable f volume (cellLeftEdge dx j) (cellRightEdge dx j) ∧
      dx * periodicMeshProj M N dx xStar P j = ∫ x in cellLeftEdge dx j..cellRightEdge dx j, f x :=
    fun j ↦ by
      obtain ⟨hi, havg⟩ := periodicMeshProj_eq_cellAvg_piecewise hM hN hdx hmono hx_per hcont j
      have hm := dx_smul_cellAverageInt hdx.ne' f j; rw [smul_eq_mul] at hm; exact ⟨hi, havg ▸ hm⟩
  have h1N : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have hsum_unif : ∑ j ∈ Finset.Icc 1 (N : ℤ), dx * periodicMeshProj M N dx xStar P j =
      ∫ x in cellLeftEdge dx 1..cellLeftEdge dx (1 + (N : ℤ)), f x := by
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [(hj_eq j).2, cellRightEdge_eq_succ_cellLeftEdge],
      (sum_Icc_adjacent_intervalIntegral (cellLeftEdge dx) h1N fun j _ ↦ by
        rw [← cellRightEdge_eq_succ_cellLeftEdge]; exact (hj_eq j).1).2, add_comm (N : ℤ) 1]
  rw [hsum_unif, show cellLeftEdge dx (1 + (N : ℤ)) = cellLeftEdge dx 1 + (N : ℝ) * dx by
    rw [cellLeftEdge_def, cellLeftEdge_def]; push_cast; ring,
    hf_per.intervalIntegral_add_eq (cellLeftEdge dx 1) (xStar 0),
    show xStar 0 + (N : ℝ) * dx = xStar (M : ℤ) by simpa using (hx_per 0).symm]
  have hIco : Finset.Ico (0 : ℤ) (M : ℤ) = Finset.Icc 0 ((M : ℤ) - 1) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hk_step := fun k ↦ ae_eq_piecewiseMeshFun_on_subinterval hmono (hmono (by omega))
    le_rfl le_rfl (hcont k)
  rw [hIco, ← Finset.sum_congr rfl fun k _ ↦ (hk_step k).2,
    (sum_Icc_adjacent_intervalIntegral xStar (by omega : (0 : ℤ) ≤ (M : ℤ) - 1)
      fun k _ ↦ (hk_step k).1).2, sub_add_cancel]
/-- Constant-state preservation of `periodicMeshProj` on a monotone `(M, N * dx)`-periodic mesh. -/
theorem periodicMeshProj_const {M N : ℕ} {dx : ℝ} {xStar : ℤ → ℝ} (c : ℝ)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hdx : 0 < dx) (hmono : Monotone xStar)
    (hx_per : ∀ k : ℤ, xStar (k + (M : ℤ)) = xStar k + (N : ℝ) * dx) (j : ℤ) :
    periodicMeshProj M N dx xStar (fun _ _ ↦ c) j = c := by
  obtain ⟨hK, hcL, hcR⟩ := periodicProj_window_bounds hM hN hdx hx_per j
  dsimp only [periodicProjLeftIdx, periodicProjRightIdx] at hK hcL hcR
  rw [periodicMeshProj_def]; exact highOrderMeshProj_const c hdx hmono hK hcL hcR
end MeshProjections

end Papers.arxiv_2405_09835
