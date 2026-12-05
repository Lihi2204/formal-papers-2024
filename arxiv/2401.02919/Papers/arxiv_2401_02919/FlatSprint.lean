module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogna Jaszczak, Łukasz Płociniczak,
   "Optimal strategy for trail running with nutrition and fatigue factors", arXiv:2401.02919v1,
   https://arxiv.org/abs/2401.02919v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02919.AdjointSwitching
public import Papers.arxiv_2401_02919.Model

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Flat-Route Sprint Optimality, Duhamel Distance-Gap Identity, and Optimality Counterexamples

This module formalizes the exact flat-route Duhamel distance-gap identity, global uniqueness of the
one-phase maximal-force sprint under ample initial/metabolic energy, normalized logistic nutrition
bounds, and counterexamples to the uncalibrated optimality claims in Section 3 of Bogna Jaszczak
and Łukasz Płociniczak, *Optimal strategy for trail running with nutrition and fatigue factors*
(`main.tex`), inside `namespace Papers.arxiv_2401_02919`:

1. **Flat-route Duhamel distance-gap identity and uniqueness**: defines the closed-form maximal
   sprint velocity (`Dynamics.flatSprintVel`) and displacement (`Dynamics.flatSprintPos`) on a
   drag-free flat route (`γ = 0`, `α = 0`), proves the exact Duhamel integral representation of the
   terminal distance deficit (`Dynamics.flat_sprint_distance_sub_eq_integral`), derives the sharp
   global upper bound `x 1 ≤ flatSprintPos ι 1` (`Dynamics.flat_sprint_distance_ge`) and the
   almost-everywhere uniqueness equivalence `x 1 = flatSprintPos ι 1 ↔ f =ᵐ 1`
   (`Dynamics.flat_sprint_distance_eq_iff_ae_eq_one`), and deduces strict suboptimality whenever a
   competitor control drops below `1` on a non-empty open subinterval
   (`Dynamics.flat_sprint_distance_lt_of_lt_on_Ioo`).
2. **Normalized logistic carbohydrate oxidation bounds**: proves global continuity
   (`Dynamics.continuous_nutritionRate_div`) and `[0, 1]` range bounds
   (`Dynamics.nutritionRate_div_mem_Icc`) for the nondimensionalized oxidation curve
   `t ↦ nutritionRate k M N₀ t / M`.
3. **Counterexamples to uncalibrated optimality claims**: establishes that the 1-phase pure sprint
   `f ≡ 1` is uniquely globally optimal with strictly interior energy `0 < E(t) < 1` at `E₀ = 1 / 2`
   (`Dynamics.counterexample_thm1_flat_one_phase_unique_optimal`,
   `Dynamics.witness_flat_one_phase_unique_optimal`) and at `E ≡ 1` in the `E₀ = 1` tank-overflow
   model (`Dynamics.counterexample_thm1_flat_one_phase_overflow_unique_optimal`,
   `Dynamics.witness_flat_one_phase_overflow_unique_optimal`), constructs an explicit strictly
   suboptimal 2-phase bang-plus-interior process
   (`Dynamics.counterexample_thm1_suboptimal_bang_singular_switch`), and exhibits a steep-uphill
   (`α = π / 6`) upper-boundary singular state violating the Generalized Legendre–Clebsch condition
   (`Dynamics.counterexample_thm1_uphill_glc_violation`).

## Main declarations

- `Dynamics.flatSprintVel`, `Dynamics.flatSprintPos`,
  `Dynamics.flat_sprint_distance_sub_eq_integral`,
  `Dynamics.flat_sprint_distance_sub_eq_integral_caratheodory`,
  `Dynamics.flat_sprint_distance_ge`, `Dynamics.flat_sprint_distance_ge_caratheodory`,
  `Dynamics.flat_sprint_distance_eq_iff_ae_eq_one`,
  `Dynamics.flat_sprint_distance_eq_iff_ae_eq_one_caratheodory`,
  `Dynamics.flat_sprint_distance_lt_of_lt_on_Ioo`.
- `Dynamics.continuous_nutritionRate_div`, `Dynamics.nutritionRate_div_mem_Icc`.
- `Dynamics.counterexample_thm1_flat_one_phase_unique_optimal`,
  `Dynamics.witness_flat_one_phase_unique_optimal`,
  `Dynamics.counterexample_thm1_flat_one_phase_overflow_unique_optimal`,
  `Dynamics.witness_flat_one_phase_overflow_unique_optimal`,
  `Dynamics.counterexample_thm1_suboptimal_bang_singular_switch`,
  `Dynamics.counterexample_thm1_uphill_glc_violation`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{eqn:MainEqNondim}`, `\label{eqn:OptimalControl}`:
  `Dynamics.flatSprintVel`, `Dynamics.flatSprintPos`,
  `Dynamics.flat_sprint_distance_sub_eq_integral`,
  `Dynamics.flat_sprint_distance_sub_eq_integral_caratheodory`,
  `Dynamics.flat_sprint_distance_ge`, `Dynamics.flat_sprint_distance_ge_caratheodory`,
  `Dynamics.flat_sprint_distance_eq_iff_ae_eq_one`,
  `Dynamics.flat_sprint_distance_eq_iff_ae_eq_one_caratheodory`,
  `Dynamics.flat_sprint_distance_lt_of_lt_on_Ioo`,
  `Dynamics.continuous_nutritionRate_div`, `Dynamics.nutritionRate_div_mem_Icc`.
- `\label{thm:optimalSolution}`, `\label{eqn:GLC}`:
  `Dynamics.counterexample_thm1_flat_one_phase_unique_optimal`,
  `Dynamics.witness_flat_one_phase_unique_optimal`,
  `Dynamics.counterexample_thm1_flat_one_phase_overflow_unique_optimal`,
  `Dynamics.witness_flat_one_phase_overflow_unique_optimal`,
  `Dynamics.counterexample_thm1_suboptimal_bang_singular_switch`,
  `Dynamics.counterexample_thm1_uphill_glc_violation`.

## Formalization Notes

1. **Flat-route 1-phase necessity failure (`\label{thm:optimalSolution}`)**: even with all
   physiological parameters `(ι, β, κ, χ, φ, ω)` strictly positive and normalized logistic
   carbohydrate oxidation `N`, the 1-phase pure maximal-force sprint `f ≡ 1` remains strictly
   inside `0 < E(t) < 1` across `[0, 1]` (in the `E₀ = 1 / 2` sub-capacity model) or at `E ≡ 1`
   (in the `E₀ = 1` tank-overflow model) and strictly beats every competitor control not almost
   everywhere equal to `1`, refuting unconditional necessity of the 5-phase flat-route regime
   sequence.
2. **Uncalibrated bang-singular suboptimality (`\label{thm:optimalSolution}`)**: a feasible 2-phase
   trajectory starting with maximal force (`f = 1` on `[0, 1 / 2]`) followed by an interior effort
   arc (`f = 1 / 2 ∈ (0, 1)` on `(1 / 2, 1]`) with `0 < E(t) < 1` everywhere and strictly positive
   parameters can be strictly suboptimal without Pontryagin adjoint calibration.
3. **Steep-uphill upper-boundary GLC violation (`\label{thm:optimalSolution}`, `\eqref{eqn:GLC}`)**:
   on an upper-boundary singular arc (`E = 1`) with strictly positive physiological parameters,
   `lx = 1`, `0 < lE`, `lQ < 0`, `0 < η = trailBoundaryPenalty`, `trailSwitching = 0`, and
   `trailSwitchingDeriv = 0`, an uphill slope `α = π / 6 ∈ (0, π / 2)` can violate the Generalized
   Legendre–Clebsch condition (`trailGLC < 0`), refuting an arbitrary uncalibrated uphill cutoff
   `α₀ > 0`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2401_02919

/-! ### 1. Flat-route Duhamel distance-gap identity and sprint uniqueness -/

/-- Closed-form nondimensional velocity `1 - exp (-ι * t)` under constant maximal propulsion `f = 1`
from rest on a drag-free flat route (`γ = 0`, `α = 0`). -/
noncomputable def flatSprintVel (ι t : ℝ) : ℝ := 1 - Real.exp (-ι * t)

lemma flatSprintVel_def (ι t : ℝ) : flatSprintVel ι t = 1 - Real.exp (-ι * t) := rfl

@[simp, grind =] lemma flatSprintVel_apply (ι t : ℝ) :
    flatSprintVel ι t = 1 - Real.exp (-ι * t) := rfl

/-- Closed-form nondimensional displacement `t + (exp (-ι * t) - 1) / ι` (for `ι ≠ 0`) under
constant maximal propulsion `f = 1` from rest on a drag-free flat route (`γ = 0`, `α = 0`). -/
noncomputable def flatSprintPos (ι t : ℝ) : ℝ := t + (Real.exp (-ι * t) - 1) / ι

lemma flatSprintPos_def (ι t : ℝ) :
    flatSprintPos ι t = t + (Real.exp (-ι * t) - 1) / ι := rfl

@[simp, grind =] lemma flatSprintPos_apply (ι t : ℝ) :
    flatSprintPos ι t = t + (Real.exp (-ι * t) - 1) / ι := rfl

private lemma integrableOn_control_of_mem_Icc {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 1)))
    (hf_ae : ∀ᵐ t ∂volume.restrict (Icc 0 1), f t ∈ Icc 0 1) :
    IntegrableOn f (Icc 0 1) volume :=
  (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := (1 : ℝ))).mono' hf_meas
    (hf_ae.mono fun _ hs ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hs.1]; exact hs.2)

private lemma integrableOn_mul_continuousOn_Icc {g u : ℝ → ℝ}
    (hg : IntegrableOn g (Icc 0 1) volume) (hu : ContinuousOn u (Icc 0 1)) :
    IntegrableOn (fun s ↦ g s * u s) (Icc 0 1) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hg.norm.mul_const (max M 0)).mono'
    (hg.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

/-- **Exact flat-route Duhamel distance-gap identity.** For `0 < ι` and any tank-overflow process
`(x, v, E, Q, f, w)` starting from `(0, 0, E₀, 0)` on a drag-free flat route (`γ = 0`, `α = 0`),
the terminal distance deficit below `flatSprintPos ι 1` equals
`∫ s in 0..1, (1 - exp (-ι * (1 - s))) * (1 - f s)`. -/
theorem flat_sprint_distance_sub_eq_integral
    {ι β κ χ φ ω E₀ : ℝ} {N x v E Q f w : ℝ → ℝ} (hι : 0 < ι)
    (hproc : IsOverflowTrailProcess ι β 0 κ χ φ ω 0 0 E₀ 0 (fun _ ↦ 0) N x v E Q f w) :
    flatSprintPos ι 1 - x 1 = ∫ s in 0..1, (1 - Real.exp (-ι * (1 - s))) * (1 - f s) := by
  have hx0 := hproc.init_x; have hv0 := hproc.init_v
  rcases isOverflowTrailProcess_iff.mp hproc with ⟨hf_meas, -, hf_ae, -, -, -, hv_c, -, -, hint⟩
  have hf_int := integrableOn_control_of_mem_Icc hf_meas hf_ae
  have hv_int : IntegrableOn v (Icc 0 1) volume := hv_c.integrableOn_compact isCompact_Icc
  have hgv_eq : ∀ s, nondimVelocityRHS ι β 0 0 (f s) (v s) = ι * (f s - v s) := fun s ↦ by
    rw [nondimVelocityRHS_apply, Real.sin_zero]; ring
  have hgv_int : IntegrableOn (fun s ↦ nondimVelocityRHS ι β 0 0 (f s) (v s)) (Icc 0 1) volume :=
    ((hf_int.sub hv_int).const_mul ι).congr (Eventually.of_forall fun s ↦ (hgv_eq s).symm)
  have hx_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := x) zero_le_one hv_int).mpr fun t ht ↦ by rw [hx0]; exact (hint t ht).1
  have hv_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := v) zero_le_one hgv_int).mpr fun t ht ↦ by rw [hv0]; exact (hint t ht).2.1
  let p : ℝ → ℝ := fun t ↦ (1 - Real.exp (-ι * (1 - t))) / ι
  have hp_cd : ContDiff ℝ 1 p := (contDiff_const.sub (Real.contDiff_exp.comp
    (contDiff_const.mul (contDiff_const.sub contDiff_id)))).div_const ι
  have hvS_cd : ContDiff ℝ 1 (flatSprintVel ι) :=
    contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hxS_cd : ContDiff ℝ 1 (flatSprintPos ι) := contDiff_id.add
    (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const).div_const ι)
  let Ψ : ℝ → ℝ := fun t ↦ p t * (flatSprintVel ι t - v t) + (flatSprintPos ι t - x t)
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ 0 1 :=
    ((hp_cd.contDiffOn.absolutelyContinuousOnInterval).fun_mul
      ((hvS_cd.contDiffOn.absolutelyContinuousOnInterval).fun_sub hv_ac.1)).fun_add
      ((hxS_cd.contDiffOn.absolutelyContinuousOnInterval).fun_sub hx_ac.1)
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (ι * p t - 1) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    refine (((hasDerivAt_const t (1 : ℝ)).fun_sub (h1.const_mul (-ι)).exp).div_const ι).congr_deriv
      (by dsimp only [p]; field_simp [hι.ne']; ring)
  have hvS_deriv : ∀ t : ℝ, HasDerivAt (flatSprintVel ι) (ι * (1 - flatSprintVel ι t)) t :=
    fun t ↦ (((hasDerivAt_const t (1 : ℝ)).fun_sub
      (by simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-ι)).exp)).congr_deriv
      (by rw [flatSprintVel_apply]; ring))
  have hxS_deriv : ∀ t : ℝ, HasDerivAt (flatSprintPos ι) (flatSprintVel ι t) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-ι * s)) (Real.exp (-ι * t) * (-ι)) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-ι)).exp
    refine ((hasDerivAt_id' t).fun_add ((hexp.sub_const 1).div_const ι)).congr_deriv ?_
    rw [flatSprintVel_apply]; field_simp [hι.ne']; ring
  let K : ℝ → ℝ := fun s ↦ (1 - Real.exp (-ι * (1 - s))) * (1 - f s)
  have hK_int : IntegrableOn K (Icc 0 1) volume := (integrableOn_mul_continuousOn_Icc
    ((integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).sub hf_int)
    ((continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id)))).continuousOn)).congr
    (Eventually.of_forall fun s ↦ mul_comm _ _)
  have hΨ_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 1), HasDerivAt Ψ (K t) t := by
    filter_upwards [hx_ac.2, hv_ac.2] with t hxt hvt
    refine (((hp_deriv t).fun_mul ((hvS_deriv t).fun_sub hvt)).fun_add
      ((hxS_deriv t).fun_sub hxt)).congr_deriv ?_
    rw [hgv_eq t]; dsimp only [p, K]; field_simp [hι.ne']; ring
  have hftc := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    zero_le_one hK_int).mp ⟨hΨ_ac, hΨ_deriv⟩ 1 ⟨zero_le_one, le_rfl⟩
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ, flatSprintVel_apply, flatSprintPos_apply, hx0, hv0]
  have hΨ1 : Ψ 1 = flatSprintPos ι 1 - x 1 := by simp [Ψ, p]
  linarith

/-- Specialization of `flat_sprint_distance_sub_eq_integral` to `IsCaratheodoryTrailProcess`: for
`0 < ι` and any Carathéodory trail process starting from `(0, 0, E₀, 0)` on a drag-free flat route,
`flatSprintPos ι 1 - x 1 = ∫ s in 0..1, (1 - exp (-ι * (1 - s))) * (1 - f s)`. -/
theorem flat_sprint_distance_sub_eq_integral_caratheodory
    {ι β κ χ φ ω E₀ : ℝ} {N x v E Q f : ℝ → ℝ} (hι : 0 < ι)
    (hproc : IsCaratheodoryTrailProcess ι β 0 κ χ φ ω 0 0 E₀ 0 (fun _ ↦ 0) N x v E Q f) :
    flatSprintPos ι 1 - x 1 = ∫ s in 0..1, (1 - Real.exp (-ι * (1 - s))) * (1 - f s) :=
  flat_sprint_distance_sub_eq_integral hι hproc.isOverflowTrailProcess_zero

/-- **Flat-route sprint upper distance bound.** For `0 < ι`, every `IsOverflowTrailProcess` starting
from `(0, 0, E₀, 0)` on a drag-free flat route satisfies `x 1 ≤ flatSprintPos ι 1`. -/
theorem flat_sprint_distance_ge
    {ι β κ χ φ ω E₀ : ℝ} {N x v E Q f w : ℝ → ℝ} (hι : 0 < ι)
    (hproc : IsOverflowTrailProcess ι β 0 κ χ φ ω 0 0 E₀ 0 (fun _ ↦ 0) N x v E Q f w) :
    x 1 ≤ flatSprintPos ι 1 := by
  have hgap := flat_sprint_distance_sub_eq_integral hι hproc
  have hnn : 0 ≤ ∫ s in 0..1, (1 - Real.exp (-ι * (1 - s))) * (1 - f s) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_nonneg_of_ae_restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae_restrict_of_subset
      Ioc_subset_Icc_self (isOverflowTrailProcess_iff.mp hproc).2.2.1] with s hs hfs
    exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])))
      (sub_nonneg.mpr hfs.2)
  linarith

/-- Specialization of `flat_sprint_distance_ge` to `IsCaratheodoryTrailProcess`: for `0 < ι`, every
Carathéodory trail process starting from `(0, 0, E₀, 0)` on a drag-free flat route satisfies
`x 1 ≤ flatSprintPos ι 1`. -/
theorem flat_sprint_distance_ge_caratheodory
    {ι β κ χ φ ω E₀ : ℝ} {N x v E Q f : ℝ → ℝ} (hι : 0 < ι)
    (hproc : IsCaratheodoryTrailProcess ι β 0 κ χ φ ω 0 0 E₀ 0 (fun _ ↦ 0) N x v E Q f) :
    x 1 ≤ flatSprintPos ι 1 :=
  flat_sprint_distance_ge hι hproc.isOverflowTrailProcess_zero

/-- **Sharp flat-route sprint uniqueness characterization.** For `0 < ι` and any
`IsOverflowTrailProcess` starting from `(0, 0, E₀, 0)` on a drag-free flat route, terminal distance
`x 1` attains `flatSprintPos ι 1` if and only if `f = 1` almost everywhere on `[0, 1]`. -/
theorem flat_sprint_distance_eq_iff_ae_eq_one
    {ι β κ χ φ ω E₀ : ℝ} {N x v E Q f w : ℝ → ℝ} (hι : 0 < ι)
    (hproc : IsOverflowTrailProcess ι β 0 κ χ φ ω 0 0 E₀ 0 (fun _ ↦ 0) N x v E Q f w) :
    x 1 = flatSprintPos ι 1 ↔ f =ᵐ[volume.restrict (Icc 0 1)] (fun _ ↦ 1) := by
  have hgap := flat_sprint_distance_sub_eq_integral hι hproc
  rcases isOverflowTrailProcess_iff.mp hproc with ⟨hf_meas, -, hf_ae, -⟩
  let K : ℝ → ℝ := fun s ↦ (1 - Real.exp (-ι * (1 - s))) * (1 - f s)
  have hf_int := integrableOn_control_of_mem_Icc hf_meas hf_ae
  have hK_int : IntegrableOn K (Icc 0 1) volume := (integrableOn_mul_continuousOn_Icc
    ((integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).sub hf_int)
    ((continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id)))).continuousOn)).congr
    (Eventually.of_forall fun s ↦ mul_comm _ _)
  have hK_nn : 0 ≤ᵐ[volume.restrict (Icc 0 1)] K := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hf_ae] with s hs hfs
    exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])))
      (sub_nonneg.mpr hfs.2)
  have hint_eq : (∫ s in 0..1, K s) = ∫ s in Icc 0 1, K s := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
  constructor
  · intro hx_eq
    have hK_ae0 : K =ᵐ[volume.restrict (Icc 0 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hK_nn hK_int).mp (by linarith)
    have hne1 : ∀ᵐ s ∂volume.restrict (Icc 0 1), s ≠ (1 : ℝ) :=
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne1, hK_ae0] with s hs hs1 hKs
    have hw_pos : 0 < 1 - Real.exp (-ι * (1 - s)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [lt_of_le_of_ne hs.2 hs1]))
    linarith [(mul_eq_zero.mp hKs).resolve_left hw_pos.ne']
  · intro hf1
    have hK_ae0 : K =ᵐ[volume.restrict (Icc 0 1)] (fun _ ↦ (0 : ℝ)) :=
      hf1.mono fun s hfs ↦ by change (1 - Real.exp (-ι * (1 - s))) * (1 - f s) = 0; rw [hfs]; ring
    have hK_int0 : ∫ s in Icc 0 1, K s = 0 := by rw [integral_congr_ae hK_ae0]; simp
    linarith

/-- Specialization of `flat_sprint_distance_eq_iff_ae_eq_one` to `IsCaratheodoryTrailProcess`: for
`0 < ι` and any Carathéodory trail process starting from `(0, 0, E₀, 0)` on a drag-free flat route,
`x 1 = flatSprintPos ι 1` holds if and only if `f = 1` almost everywhere on `[0, 1]`. -/
theorem flat_sprint_distance_eq_iff_ae_eq_one_caratheodory
    {ι β κ χ φ ω E₀ : ℝ} {N x v E Q f : ℝ → ℝ} (hι : 0 < ι)
    (hproc : IsCaratheodoryTrailProcess ι β 0 κ χ φ ω 0 0 E₀ 0 (fun _ ↦ 0) N x v E Q f) :
    x 1 = flatSprintPos ι 1 ↔ f =ᵐ[volume.restrict (Icc 0 1)] (fun _ ↦ 1) :=
  flat_sprint_distance_eq_iff_ae_eq_one hι hproc.isOverflowTrailProcess_zero

private lemma not_ae_eq_one_of_lt_on_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hsub : Ioo a b ⊆ Icc (0 : ℝ) 1) (hlt : ∀ t ∈ Ioo a b, f t < 1) :
    ¬ (f =ᵐ[volume.restrict (Icc 0 1)] (fun _ ↦ 1)) := by
  intro hae
  have hmeas_pos : volume.restrict (Ioo a b) ≠ 0 := fun h0 ↦ by
    have h1 : volume (Ioo a b) = 0 := by
      have := congrArg (fun μ : Measure ℝ ↦ μ (Ioo a b)) h0
      simpa only [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply] using this
    rw [Real.volume_Ioo] at h1
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' h1
  have : NeZero (volume.restrict (Ioo a b)) := ⟨hmeas_pos⟩
  obtain ⟨t, ht_mem, hft1⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset hsub hae)).exists
  exact (hlt t ht_mem).ne hft1

/-- Strict terminal distance suboptimality `x 1 < flatSprintPos ι 1` for `0 < ι` whenever an
`IsOverflowTrailProcess` starting from `(0, 0, E₀, 0)` on a drag-free flat route uses a control `f`
satisfying `f t < 1` on a non-empty open subinterval `(a, b) ⊆ [0, 1]`. -/
theorem flat_sprint_distance_lt_of_lt_on_Ioo
    {ι β κ χ φ ω E₀ a b : ℝ} {N x v E Q f w : ℝ → ℝ} (hι : 0 < ι)
    (hproc : IsOverflowTrailProcess ι β 0 κ χ φ ω 0 0 E₀ 0 (fun _ ↦ 0) N x v E Q f w)
    (hab : a < b) (hsub : Ioo a b ⊆ Icc (0 : ℝ) 1) (hlt : ∀ t ∈ Ioo a b, f t < 1) :
    x 1 < flatSprintPos ι 1 :=
  lt_of_le_of_ne (flat_sprint_distance_ge hι hproc) fun heq ↦
    not_ae_eq_one_of_lt_on_Ioo hab hsub hlt
      ((flat_sprint_distance_eq_iff_ae_eq_one hι hproc).mp heq)

/-! ### 2. Normalized logistic carbohydrate oxidation continuity and box bounds -/

/-- Global continuity of the normalized logistic carbohydrate oxidation rate
`fun t ↦ nutritionRate k M N₀ t / M` when `0 < N₀` and `N₀ < M`. -/
theorem continuous_nutritionRate_div {k M N₀ : ℝ} (hN₀ : 0 < N₀) (hlt : N₀ < M) :
    Continuous (fun t ↦ nutritionRate k M N₀ t / M) := by
  have hM : 0 < M := hN₀.trans hlt
  have hden : Continuous (fun t : ℝ ↦ 1 / M + (1 / N₀ - 1 / M) * Real.exp (-k * t)) :=
    continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hN_eq : nutritionRate k M N₀ = fun t ↦ (1 / M + (1 / N₀ - 1 / M) * Real.exp (-k * t))⁻¹ :=
    funext (nutritionRate_apply k M N₀)
  have hN_c : Continuous (nutritionRate k M N₀) := by
    rw [hN_eq]
    exact hden.inv₀ fun t ↦ (add_pos (one_div_pos.mpr hM)
      (mul_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hN₀ hlt)) (Real.exp_pos _))).ne'
  exact hN_c.div_const M

/-- Unit-interval range bound `nutritionRate k M N₀ t / M ∈ [0, 1]` for `t ∈ [0, 1]` when `0 < k`,
`0 < N₀`, and `N₀ < M`. -/
theorem nutritionRate_div_mem_Icc {k M N₀ t : ℝ}
    (hk : 0 < k) (hN₀ : 0 < N₀) (hlt : N₀ < M) (ht : t ∈ Icc (0 : ℝ) 1) :
    nutritionRate k M N₀ t / M ∈ Icc (0 : ℝ) 1 := by
  have hM : 0 < M := hN₀.trans hlt
  have hmem := nutritionRate_mem_Ico hk hN₀ hlt ht.1
  exact ⟨div_nonneg (hN₀.le.trans hmem.1) hM.le, (div_le_one hM).mpr hmem.2.le⟩

/-! ### 3. Optimality counterexamples and concrete physiological witnesses -/

/-- **Counterexample to flat-route 5-phase necessity (sub-capacity `E₀ = 1 / 2` model).** For
`0 < ι`, `0 ≤ κ, χ, φ, ω`, normalized logistic carbohydrate oxidation
`N t = nutritionRate k M N₀ t / M` (`0 < k`, `0 < N₀ < M`), `κ + φ ≤ 1 / 4`, and `χ + ω ≤ 1 / 4`
(and any slope coupling `β`), the 1-phase pure maximal-force trajectory `f = fun _ ↦ 1` satisfies
both `IsPiecewiseTrailProcess` and `IsCaratheodoryTrailProcess`, remains strictly inside
`0 < E(t) < 1` across `[0, 1]`, and strictly beats every `IsCaratheodoryTrailProcess` competitor
whose control is not almost everywhere equal to `1` on `[0, 1]`. -/
theorem counterexample_thm1_flat_one_phase_unique_optimal
    {ι β κ χ φ ω k M N₀ : ℝ}
    (hι : 0 < ι) (hκ : 0 ≤ κ) (hχ : 0 ≤ χ) (hφ : 0 ≤ φ) (hω : 0 ≤ ω)
    (hk : 0 < k) (hN₀ : 0 < N₀) (hlt : N₀ < M)
    (hsup : κ + φ ≤ 1 / 4) (hloss : χ + ω ≤ 1 / 4) :
    let N : ℝ → ℝ := fun t ↦ nutritionRate k M N₀ t / M
    let E : ℝ → ℝ := fun t ↦
      1 / 2 + ∫ s in (0 : ℝ)..t,
        nondimEnergyRHS κ χ φ ω 1 (flatSprintVel ι s) (N s) (flatSprintPos ι s)
    IsPiecewiseTrailProcess ι β 0 κ χ φ ω 0 0 (1 / 2) 0 (fun _ ↦ 0) N
      (flatSprintPos ι) (flatSprintVel ι) E (flatSprintPos ι) (fun _ ↦ 1) ∧
    IsCaratheodoryTrailProcess ι β 0 κ χ φ ω 0 0 (1 / 2) 0 (fun _ ↦ 0) N
      (flatSprintPos ι) (flatSprintVel ι) E (flatSprintPos ι) (fun _ ↦ 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, E t ∈ Ioo (0 : ℝ) 1) ∧
    (∀ x v Ec Qc f : ℝ → ℝ,
      IsCaratheodoryTrailProcess ι β 0 κ χ φ ω 0 0 (1 / 2) 0 (fun _ ↦ 0) N x v Ec Qc f →
      ¬ (f =ᵐ[volume.restrict (Icc 0 1)] (fun _ ↦ 1)) → x 1 < flatSprintPos ι 1) ∧
    (∀ (a b : ℝ) (x v Ec Qc f : ℝ → ℝ), a < b → Ioo a b ⊆ Icc (0 : ℝ) 1 →
      IsCaratheodoryTrailProcess ι β 0 κ χ φ ω 0 0 (1 / 2) 0 (fun _ ↦ 0) N x v Ec Qc f →
      (∀ t ∈ Ioo a b, f t ∈ Ico (0 : ℝ) 1) → x 1 < flatSprintPos ι 1) := by
  intro N E
  have hN_cont : Continuous N := continuous_nutritionRate_div hN₀ hlt
  have hN_box : ∀ t ∈ Icc (0 : ℝ) 1, N t ∈ Icc 0 1 :=
    fun t ht ↦ nutritionRate_div_mem_Icc hk hN₀ hlt ht
  have hact := exists_active_piecewiseTrailProcess β hι hκ hχ hφ hω hN_cont hN_box
    (by linarith) (by linarith)
  refine ⟨hact.1, hact.2.1, ?_, fun x v Ec Qc f hproc hne ↦
    lt_of_le_of_ne (flat_sprint_distance_ge_caratheodory hι hproc) fun heq ↦
      hne ((flat_sprint_distance_eq_iff_ae_eq_one_caratheodory hι hproc).mp heq),
    fun a b x v Ec Qc f hab hsub hproc hlt_ab ↦
      flat_sprint_distance_lt_of_lt_on_Ioo hι hproc.isOverflowTrailProcess_zero hab hsub
        fun t ht ↦ (hlt_ab t ht).2⟩
  intro t ht
  let gE : ℝ → ℝ := fun s ↦ nondimEnergyRHS κ χ φ ω 1 (flatSprintVel ι s) (N s) (flatSprintPos ι s)
  have hv_c : Continuous (flatSprintVel ι) :=
    continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hx_c : Continuous (flatSprintPos ι) := continuous_id.add
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      continuous_const).div_const ι)
  have hgE_cont : Continuous gE := ((continuous_const.sub (continuous_const.mul hv_c)).add
    (continuous_const.mul hN_cont)).sub (continuous_const.mul hx_c)
  have hv_box : ∀ s ∈ Icc (0 : ℝ) 1, flatSprintVel ι s ∈ Icc 0 1 := fun s hs ↦
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hs.1])),
      by rw [flatSprintVel_apply]; linarith [Real.exp_pos (-ι * s)]⟩
  have hx_box : ∀ s ∈ Icc (0 : ℝ) 1, flatSprintPos ι s ∈ Icc 0 1 := fun s hs ↦ by
    have hx_eq : flatSprintPos ι s = ∫ u in (0 : ℝ)..s, flatSprintVel ι u := by
      have hd : ∀ u : ℝ, HasDerivAt (flatSprintPos ι) (flatSprintVel ι u) u := fun u ↦ by
        have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-ι * r)) (Real.exp (-ι * u) * (-ι)) u := by
          simpa only [mul_one] using ((hasDerivAt_id' u).const_mul (-ι)).exp
        refine ((hasDerivAt_id' u).add ((hexp.sub_const 1).div_const ι)).congr_deriv ?_
        rw [flatSprintVel_apply]; field_simp [hι.ne']; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
        (hv_c.intervalIntegrable 0 s)
      have hx0 : flatSprintPos ι 0 = 0 := by simp [flatSprintPos_apply]
      linarith
    rw [hx_eq]
    refine ⟨intervalIntegral.integral_nonneg hs.1 fun u hu ↦ (hv_box u ⟨hu.1, hu.2.trans hs.2⟩).1,
      ?_⟩
    have hle := intervalIntegral.integral_mono_on hs.1
      (hv_c.intervalIntegrable (μ := volume) 0 s)
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
      fun u hu ↦ (hv_box u ⟨hu.1, hu.2.trans hs.2⟩).2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
    exact hle.trans hs.2
  have hgE_bds : ∀ s ∈ Icc (0 : ℝ) 1, -(1 / 4 : ℝ) ≤ gE s ∧ gE s ≤ 1 / 4 := fun s hs ↦ by
    rcases hv_box s hs with ⟨hv0_s, hv1_s⟩; rcases hx_box s hs with ⟨hx0_s, hx1_s⟩
    rcases hN_box s hs with ⟨hN0_s, hN1_s⟩
    dsimp only [gE]; rw [nondimEnergyRHS_apply]; exact ⟨by nlinarith, by nlinarith⟩
  have hlow := intervalIntegral.integral_mono_on ht.1
    (intervalIntegrable_const (μ := volume) (c := -(1 / 4 : ℝ)))
    (hgE_cont.intervalIntegrable (μ := volume) 0 t)
    fun s hs ↦ (hgE_bds s ⟨hs.1, hs.2.trans ht.2⟩).1
  have hhigh := intervalIntegral.integral_mono_on ht.1
    (hgE_cont.intervalIntegrable (μ := volume) 0 t)
    (intervalIntegrable_const (μ := volume) (c := (1 / 4 : ℝ)))
    fun s hs ↦ (hgE_bds s ⟨hs.1, hs.2.trans ht.2⟩).2
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlow hhigh
  exact ⟨by dsimp only [E, gE] at hlow ⊢; nlinarith [ht.1, ht.2],
    by dsimp only [E, gE] at hhigh ⊢; nlinarith [ht.1, ht.2]⟩

/-- Zero-hypothesis numerical witness (`ι = 1`, `β = 1`, `κ = χ = φ = ω = 1 / 8`, `k = 1`,
`N₀ = 1 / 2`, `M = 1`) for `counterexample_thm1_flat_one_phase_unique_optimal` with all six
physiological parameters strictly positive. -/
theorem witness_flat_one_phase_unique_optimal :
    ∃ (ι β κ χ φ ω : ℝ) (N E : ℝ → ℝ),
      0 < ι ∧ 0 < β ∧ 0 < κ ∧ 0 < χ ∧ 0 < φ ∧ 0 < ω ∧
      IsPiecewiseTrailProcess ι β 0 κ χ φ ω 0 0 (1 / 2) 0 (fun _ ↦ 0) N
        (flatSprintPos ι) (flatSprintVel ι) E (flatSprintPos ι) (fun _ ↦ 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, E t ∈ Ioo (0 : ℝ) 1) ∧
      (∀ x v Ec Qc f : ℝ → ℝ,
        IsCaratheodoryTrailProcess ι β 0 κ χ φ ω 0 0 (1 / 2) 0 (fun _ ↦ 0) N x v Ec Qc f →
        ¬ (f =ᵐ[volume.restrict (Icc 0 1)] (fun _ ↦ 1)) → x 1 < flatSprintPos ι 1) := by
  have hc := counterexample_thm1_flat_one_phase_unique_optimal
    (ι := 1) (β := 1) (κ := 1 / 8) (χ := 1 / 8) (φ := 1 / 8) (ω := 1 / 8)
    (k := 1) (N₀ := 1 / 2) (M := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨1, 1, 1 / 8, 1 / 8, 1 / 8, 1 / 8, _, _, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hc.1, hc.2.2.1, hc.2.2.2.1⟩

/-- **Counterexample to flat-route 5-phase necessity (tank-overflow `E₀ = 1` model).** At initial
state `(0, 0, 1, 0)` with `0 < ι`, `0 ≤ χ, φ, ω`, normalized logistic carbohydrate oxidation
`N t = nutritionRate k M N₀ t / M` (`0 < k`, `0 < N₀ < M`), and `χ + ω ≤ κ` (and any slope coupling
`β`), the 1-phase sprint `f = 1` with `E ≡ 1` satisfies `IsOverflowTrailProcess` and strictly beats
every `IsOverflowTrailProcess` competitor whose control is not almost everywhere equal to `1` on
`[0, 1]`. -/
theorem counterexample_thm1_flat_one_phase_overflow_unique_optimal
    {ι β κ χ φ ω k M N₀ : ℝ}
    (hι : 0 < ι) (hχ : 0 ≤ χ) (hφ : 0 ≤ φ) (hω : 0 ≤ ω)
    (hk : 0 < k) (hN₀ : 0 < N₀) (hlt : N₀ < M) (hdom : χ + ω ≤ κ) :
    let N : ℝ → ℝ := fun t ↦ nutritionRate k M N₀ t / M
    let wSprint : ℝ → ℝ := fun t ↦
      nondimEnergyRHS κ χ φ ω 1 (flatSprintVel ι t) (N t) (flatSprintPos ι t)
    IsOverflowTrailProcess ι β 0 κ χ φ ω 0 0 1 0 (fun _ ↦ 0) N
      (flatSprintPos ι) (flatSprintVel ι) (fun _ ↦ 1) (flatSprintPos ι) (fun _ ↦ 1) wSprint ∧
    (∀ x v E Q f w : ℝ → ℝ,
      IsOverflowTrailProcess ι β 0 κ χ φ ω 0 0 1 0 (fun _ ↦ 0) N x v E Q f w →
      ¬ (f =ᵐ[volume.restrict (Icc 0 1)] (fun _ ↦ 1)) → x 1 < flatSprintPos ι 1) := by
  intro N wSprint
  have hact := exists_active_overflowTrailProcess_unit_init β hι hχ hφ hω
    (continuous_nutritionRate_div hN₀ hlt).continuousOn
    (fun t ht ↦ (nutritionRate_div_mem_Icc hk hN₀ hlt ht).1) hdom
  exact ⟨hact.1, fun x v E Q f w hproc hne ↦
    lt_of_le_of_ne (flat_sprint_distance_ge hι hproc) fun heq ↦
      hne ((flat_sprint_distance_eq_iff_ae_eq_one hι hproc).mp heq)⟩

/-- Zero-hypothesis numerical witness (`ι = 1`, `β = 1`, `κ = 1`, `χ = φ = ω = 1 / 4`, `k = 1`,
`N₀ = 1 / 2`, `M = 1`) for `counterexample_thm1_flat_one_phase_overflow_unique_optimal` with all six
physiological parameters strictly positive. -/
theorem witness_flat_one_phase_overflow_unique_optimal :
    ∃ (ι β κ χ φ ω : ℝ) (N wSprint : ℝ → ℝ),
      0 < ι ∧ 0 < β ∧ 0 < κ ∧ 0 < χ ∧ 0 < φ ∧ 0 < ω ∧
      IsOverflowTrailProcess ι β 0 κ χ φ ω 0 0 1 0 (fun _ ↦ 0) N
        (flatSprintPos ι) (flatSprintVel ι) (fun _ ↦ 1) (flatSprintPos ι) (fun _ ↦ 1) wSprint ∧
      (∀ x v E Q f w : ℝ → ℝ,
        IsOverflowTrailProcess ι β 0 κ χ φ ω 0 0 1 0 (fun _ ↦ 0) N x v E Q f w →
        ¬ (f =ᵐ[volume.restrict (Icc 0 1)] (fun _ ↦ 1)) → x 1 < flatSprintPos ι 1) := by
  have hc := counterexample_thm1_flat_one_phase_overflow_unique_optimal
    (ι := 1) (β := 1) (κ := 1) (χ := 1 / 4) (φ := 1 / 4) (ω := 1 / 4)
    (k := 1) (N₀ := 1 / 2) (M := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨1, 1, 1, 1 / 4, 1 / 4, 1 / 4, _, _, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hc.1, hc.2⟩

private lemma integral_bounds_of_Icc {a b c₁ c₂ : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hg_c : Continuous g) (hbds : ∀ s ∈ Icc a b, c₁ ≤ g s ∧ g s ≤ c₂) :
    c₁ * (b - a) ≤ ∫ s in a..b, g s ∧ (∫ s in a..b, g s) ≤ c₂ * (b - a) := by
  have hlow := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (μ := volume) (c := c₁))
    (hg_c.intervalIntegrable (μ := volume) a b) fun s hs ↦ (hbds s hs).1
  have hhigh := intervalIntegral.integral_mono_on hab
    (hg_c.intervalIntegrable (μ := volume) a b)
    (intervalIntegrable_const (μ := volume) (c := c₂)) fun s hs ↦ (hbds s hs).2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow hhigh
  exact ⟨by linarith, by linarith⟩

private noncomputable def twoPhasePrimitive (u₀ c : ℝ) (g₁ g₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ c then u₀ + ∫ s in (0 : ℝ)..t, g₁ s
  else (u₀ + ∫ s in (0 : ℝ)..c, g₁ s) + ∫ s in c..t, g₂ s

private lemma twoPhasePrimitive_spec (u₀ c : ℝ) {g₁ g₂ : ℝ → ℝ}
    (hc : 0 ≤ c) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    twoPhasePrimitive u₀ c g₁ g₂ 0 = u₀ ∧
      Continuous (twoPhasePrimitive u₀ c g₁ g₂) ∧
      (∀ t : ℝ, t < c → HasDerivAt (twoPhasePrimitive u₀ c g₁ g₂) (g₁ t) t) ∧
      (∀ t : ℝ, c < t → HasDerivAt (twoPhasePrimitive u₀ c g₁ g₂) (g₂ t) t) := by
  let P₁ : ℝ → ℝ := fun t ↦ u₀ + ∫ s in (0 : ℝ)..t, g₁ s
  let P₂ : ℝ → ℝ := fun t ↦ P₁ c + ∫ s in c..t, g₂ s
  have hP₁_c : Continuous P₁ := continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b ↦ hg₁.intervalIntegrable a b) 0)
  have hP₂_c : Continuous P₂ := continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b ↦ hg₂.intervalIntegrable a b) c)
  refine ⟨by simp [twoPhasePrimitive, hc],
    Continuous.if_le hP₁_c hP₂_c continuous_id continuous_const fun t ht ↦ by subst ht; simp,
    fun t hlt ↦ ((hg₁.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add u₀).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hlt] with s hs; exact ite_eq_left hs.le),
    fun t hgt ↦ ((hg₂.integral_hasStrictDerivAt c t).hasDerivAt.const_add (P₁ c))
      |>.congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hgt] with s hs; exact ite_eq_right (not_le_of_gt hs))⟩

/-- **Counterexample to uncalibrated bang-plus-interior sufficiency.** On a flat route (`α = 0`)
with strictly positive parameters (`ι = 1`, `β = 1`, `κ = χ = φ = ω = 1 / 8`, `E₀ = 1 / 2`) and
logistic oxidation `N = nutritionRate 1 1 (1 / 2)`, there exists an explicit 2-phase
`IsPiecewiseTrailProcess` using maximal force `f = 1` on `[0, 1 / 2]` and interior effort
`f = 1 / 2 ∈ (0, 1)` on `(1 / 2, 1]` with `E(t) ∈ (0, 1)` everywhere that is strictly suboptimal
(`x 1 < xStar 1`). -/
theorem counterexample_thm1_suboptimal_bang_singular_switch :
    let N : ℝ → ℝ := nutritionRate 1 1 (1 / 2)
    ∃ x v E Q f : ℝ → ℝ,
      IsPiecewiseTrailProcess 1 1 0 (1 / 8) (1 / 8) (1 / 8) (1 / 8) 0 0 (1 / 2) 0
        (fun _ ↦ 0) N x v E Q f ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 2), f t = 1) ∧ (∀ t ∈ Ioc (1 / 2 : ℝ) 1, f t = 1 / 2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, E t ∈ Ioo (0 : ℝ) 1) ∧
      ∃ xStar vStar EStar QStar fStar : ℝ → ℝ,
        IsPiecewiseTrailProcess 1 1 0 (1 / 8) (1 / 8) (1 / 8) (1 / 8) 0 0 (1 / 2) 0
          (fun _ ↦ 0) N xStar vStar EStar QStar fStar ∧ x 1 < xStar 1 := by
  let N : ℝ → ℝ := nutritionRate 1 1 (1 / 2)
  have hN_cont : Continuous N := by
    simpa only [N, div_one] using continuous_nutritionRate_div
      (k := 1) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hN_box : ∀ t ∈ Icc (0 : ℝ) 1, N t ∈ Icc 0 1 := fun t ht ↦ by
    simpa only [N, div_one] using nutritionRate_div_mem_Icc zero_lt_one
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) ht
  let f : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 1 else 1 / 2
  let v₁ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
  let v₂ : ℝ → ℝ := fun t ↦ 1 / 2 + (1 / 2 - Real.exp (-(1 / 2 : ℝ))) * Real.exp (1 / 2 - t)
  let v : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then v₁ t else v₂ t
  have hv_c : Continuous v := Continuous.if_le
    (continuous_const.sub (Real.continuous_exp.comp continuous_id.neg))
    (continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.sub continuous_id))))
    continuous_id continuous_const
    fun t ht ↦ by subst ht; simp only [v₁, v₂, sub_self, Real.exp_zero]; ring
  let x : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, v s
  let Q : ℝ → ℝ := twoPhasePrimitive 0 (1 / 2) v (fun s ↦ (1 / 2 : ℝ) * v s)
  obtain ⟨hQ0, hQ_c, hQ_d1, hQ_d2⟩ := twoPhasePrimitive_spec 0 (1 / 2) (by norm_num) hv_c
    ((continuous_const (y := (1 / 2 : ℝ))).fun_mul hv_c)
  let gE₁ : ℝ → ℝ :=
    fun s ↦ nondimEnergyRHS (1 / 8) (1 / 8) (1 / 8) (1 / 8) 1 (v s) (N s) (Q s)
  let gE₂ : ℝ → ℝ :=
    fun s ↦ nondimEnergyRHS (1 / 8) (1 / 8) (1 / 8) (1 / 8) (1 / 2) (v s) (N s) (Q s)
  have hgE_c : Continuous gE₁ ∧ Continuous gE₂ := ⟨
    ((continuous_const.sub (continuous_const.mul hv_c)).add
      (continuous_const.mul hN_cont)).sub (continuous_const.mul hQ_c),
    ((continuous_const.sub (continuous_const.mul hv_c)).add
      (continuous_const.mul hN_cont)).sub (continuous_const.mul hQ_c)⟩
  let E : ℝ → ℝ := twoPhasePrimitive (1 / 2) (1 / 2) gE₁ gE₂
  obtain ⟨hE0, hE_c, hE_d1, hE_d2⟩ :=
    twoPhasePrimitive_spec (1 / 2) (1 / 2) (by norm_num) hgE_c.1 hgE_c.2
  have hv_box : ∀ s ∈ Icc (0 : ℝ) 1, v s ∈ Icc 0 1 := fun s hs ↦ by
    dsimp only [v]; split_ifs with hle
    · exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hs.1])),
        by dsimp only [v₁]; linarith [Real.exp_pos (-s)]⟩
    · push Not at hle
      have hm1 : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 - s) = Real.exp (-s) := by
        rw [← Real.exp_add]; congr 1; ring
      have hm2 : Real.exp (-s) * Real.exp (1 / 2) = Real.exp (1 / 2 - s) := by
        rw [← Real.exp_add]; congr 1; ring
      have hv₂_eq1 : v₂ s = (1 - Real.exp (-s)) - (1 / 2) * (1 - Real.exp (1 / 2 - s)) := by
        dsimp only [v₂]; linear_combination -hm1
      have hv₂_eq2 : v₂ s =
          (1 / 2) * (1 - Real.exp (-s)) + (1 / 2) * Real.exp (-s) * (Real.exp (1 / 2) - 1) := by
        rw [hv₂_eq1]; linear_combination -(1 / 2) * hm2
      refine ⟨by
          rw [hv₂_eq2]
          have h1 : 0 ≤ 1 - Real.exp (-s) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hs.1]))
          have h2 : 0 ≤ Real.exp (1 / 2 : ℝ) - 1 :=
            sub_nonneg.mpr (Real.one_le_exp (by norm_num))
          positivity,
        by
          rw [hv₂_eq1]
          have h1 : 0 ≤ 1 - Real.exp (1 / 2 - s) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
          linarith [Real.exp_pos (-s)]⟩
  have hQ_box : ∀ s ∈ Icc (0 : ℝ) 1, Q s ∈ Icc 0 1 := fun s hs ↦ by
    dsimp only [Q, twoPhasePrimitive]; split_ifs with hle
    · have hb := integral_bounds_of_Icc hs.1 hv_c fun u hu ↦ hv_box u ⟨hu.1, hu.2.trans hs.2⟩
      exact ⟨by linarith [hb.1], by linarith [hb.2, hs.2]⟩
    · push Not at hle
      have hb1 := integral_bounds_of_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hv_c
        fun u hu ↦ hv_box u ⟨hu.1, hu.2.trans (by norm_num)⟩
      have hb2 := integral_bounds_of_Icc (c₁ := 0) (c₂ := 1 / 2) hle.le
        ((continuous_const (y := (1 / 2 : ℝ))).fun_mul hv_c) fun u hu ↦ by
          rcases hv_box u ⟨by linarith [hu.1], hu.2.trans hs.2⟩ with ⟨h0, h1⟩
          exact ⟨by linarith, by linarith⟩
      exact ⟨by linarith [hb1.1, hb2.1], by linarith [hb1.2, hb2.2, hs.2]⟩
  have hE_Ioo : ∀ t ∈ Icc (0 : ℝ) 1, E t ∈ Ioo (0 : ℝ) 1 := by
    have hg_b : ∀ s ∈ Icc (0 : ℝ) 1,
        (-(1 / 4 : ℝ) ≤ gE₁ s ∧ gE₁ s ≤ 1 / 4) ∧ (-(1 / 4 : ℝ) ≤ gE₂ s ∧ gE₂ s ≤ 1 / 4) :=
      fun s hs ↦ by
        rcases hv_box s hs with ⟨hv0, hv1⟩; rcases hQ_box s hs with ⟨hQ0', hQ1⟩
        rcases hN_box s hs with ⟨hN0, hN1⟩
        dsimp only [gE₁, gE₂]; rw [nondimEnergyRHS_apply, nondimEnergyRHS_apply]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    intro t ht; dsimp only [E, twoPhasePrimitive]; split_ifs with hle
    · have hb := integral_bounds_of_Icc ht.1 hgE_c.1
        fun s hs ↦ (hg_b s ⟨hs.1, hs.2.trans ht.2⟩).1
      exact ⟨by linarith [hb.1, ht.2], by linarith [hb.2, ht.2]⟩
    · push Not at hle
      have hb1 := integral_bounds_of_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hgE_c.1
        fun s hs ↦ (hg_b s ⟨hs.1, hs.2.trans (by norm_num)⟩).1
      have hb2 := integral_bounds_of_Icc hle.le hgE_c.2
        fun s hs ↦ (hg_b s ⟨by linarith [hs.1], hs.2.trans ht.2⟩).2
      exact ⟨by linarith [hb1.1, hb2.1, ht.2], by linarith [hb1.2, hb2.2, ht.2]⟩
  have hproc : IsPiecewiseTrailProcess 1 1 0 (1 / 8) (1 / 8) (1 / 8) (1 / 8) 0 0 (1 / 2) 0
      (fun _ ↦ 0) N x v E Q f := by
    rw [isPiecewiseTrailProcess_iff]
    refine ⟨by simp [x], by simp [v, v₁], hE0, hQ0,
      (intervalIntegral.continuous_primitive
        (fun a b ↦ hv_c.intervalIntegrable a b) 0).continuousOn,
      hv_c.continuousOn, hE_c.continuousOn, hQ_c.continuousOn,
      (measurable_const.piecewise measurableSet_Iic measurable_const).aestronglyMeasurable,
      fun t ht ↦ ⟨by dsimp only [f]; split_ifs <;> constructor <;> norm_num,
        Ioo_subset_Icc_self (hE_Ioo t ht)⟩, {(1 / 2 : ℝ)}, fun t ht ↦ ?_⟩
    have ht_ne : t ≠ 1 / 2 := by simpa using ht.2
    refine ⟨(hv_c.integral_hasStrictDerivAt 0 t).hasDerivAt, ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne ht_ne with hlt | hgt
      · refine (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t).fun_neg.exp).congr_deriv
          ?_).congr_of_eventuallyEq
          (by filter_upwards [Iio_mem_nhds hlt] with s hs; exact ite_eq_left hs.le)
        rw [nondimVelocityRHS_apply, Real.sin_zero,
          show f t = 1 from ite_eq_left hlt.le, show v t = v₁ t from ite_eq_left hlt.le]
        dsimp only [v₁]; ring
      · have hexp :
            HasDerivAt (fun s : ℝ ↦ Real.exp (1 / 2 - s)) (Real.exp (1 / 2 - t) * (-1)) t := by
          simpa only [zero_sub] using
            ((hasDerivAt_const t (1 / 2 : ℝ)).fun_sub (hasDerivAt_id' t)).exp
        refine (((hasDerivAt_const t (1 / 2 : ℝ)).fun_add
          (hexp.const_mul (1 / 2 - Real.exp (-(1 / 2 : ℝ))))).congr_deriv ?_).congr_of_eventuallyEq
          (by filter_upwards [Ioi_mem_nhds hgt] with s hs; exact ite_eq_right (not_le_of_gt hs))
        rw [nondimVelocityRHS_apply, Real.sin_zero,
          show f t = 1 / 2 from ite_eq_right (not_le_of_gt hgt),
          show v t = v₂ t from ite_eq_right (not_le_of_gt hgt)]
        dsimp only [v₂]; ring
    · rcases lt_or_gt_of_ne ht_ne with hlt | hgt
      · exact (hE_d1 t hlt).congr_deriv
          (by dsimp only [gE₁]; rw [show f t = 1 from ite_eq_left hlt.le])
      · exact (hE_d2 t hgt).congr_deriv
          (by dsimp only [gE₂]; rw [show f t = 1 / 2 from ite_eq_right (not_le_of_gt hgt)])
    · rcases lt_or_gt_of_ne ht_ne with hlt | hgt
      · exact (hQ_d1 t hlt).congr_deriv (by rw [show f t = 1 from ite_eq_left hlt.le, one_mul])
      · exact (hQ_d2 t hgt).congr_deriv
          (by rw [show f t = 1 / 2 from ite_eq_right (not_le_of_gt hgt)])
  have hc := counterexample_thm1_flat_one_phase_unique_optimal
    (ι := 1) (β := 1) (κ := 1 / 8) (χ := 1 / 8) (φ := 1 / 8) (ω := 1 / 8)
    (k := 1) (N₀ := 1 / 2) (M := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hN_eq : (fun t ↦ nutritionRate 1 1 (1 / 2) t / 1) = N := by ext t; simp [N]
  rw [hN_eq] at hc
  refine ⟨x, v, E, Q, f, hproc, fun t ht ↦ ite_eq_left ht.2,
    fun t ht ↦ ite_eq_right (not_le_of_gt ht.1), hE_Ioo,
    flatSprintPos 1, flatSprintVel 1, _, flatSprintPos 1, fun _ ↦ 1, hc.1, ?_⟩
  exact hc.2.2.2.2 (1 / 2) 1 x v E Q f (by norm_num)
    (fun s hs ↦ ⟨by linarith [hs.1], hs.2.le⟩)
    (hproc.isCaratheodoryTrailProcess continuous_const hN_cont.continuousOn) fun s hs ↦ by
      rw [show f s = 1 / 2 from ite_eq_right (not_le_of_gt hs.1)]
      exact ⟨by norm_num, by norm_num⟩

/-- **Counterexample to arbitrary uphill cutoff `α₀ > 0` on upper-boundary singular arcs.** There
exist strictly positive physiological parameters (`0 < ι, β, χ, ω, v`), unit position costate
`lx = 1`, `0 < lE`, `lQ < 0`, `0 < η`, and an uphill slope `α = π / 6 ∈ (0, π / 2)` satisfying
`trailSwitching = 0`, `trailSwitchingDeriv = 0`, and `η = trailBoundaryPenalty` at `E = 1`, while
violating the Generalized Legendre–Clebsch condition (`trailGLC < 0`). -/
theorem counterexample_thm1_uphill_glc_violation :
    ∃ ι β χ ω α v lv lE lQ η : ℝ,
      0 < ι ∧ 0 < β ∧ 0 < χ ∧ 0 < ω ∧ 0 < v ∧ α ∈ Ioo 0 (Real.pi / 2) ∧
      0 < lE ∧ lQ < 0 ∧ 0 < η ∧
      trailSwitching ι χ lv lE lQ v = 0 ∧
      η = trailBoundaryPenalty ι β χ ω α v 1 1 lv lE lQ ∧
      trailSwitchingDeriv ι β χ ω α v 1 1 lv lE lQ η = 0 ∧
      trailGLC ι χ ω v 1 lE lQ η < 0 := by
  refine ⟨4, 8, 1, 1, Real.pi / 6, 1 / 2, 1 / 4, 1, -1, 25,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [trailSwitching_apply]; norm_num
  · rw [trailBoundaryPenalty_apply, Real.sin_pi_div_six]; norm_num
  · rw [trailSwitchingDeriv_apply, Real.sin_pi_div_six]; norm_num
  · rw [trailGLC_apply]; norm_num

end Papers.arxiv_2401_02919
