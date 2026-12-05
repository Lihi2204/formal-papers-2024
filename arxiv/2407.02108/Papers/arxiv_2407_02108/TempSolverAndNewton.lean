module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, "Numerical Simulation of
   Polarized Light and Temperature with a Refractive Interface", arXiv:2407.02108,
   https://arxiv.org/abs/2407.02108. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02108.ModelAndStokes

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Temperature Equation Solver, Newton Convergence, and Section 10 Physical Setups

This module formalizes the local radiative-equilibrium temperature solver `\eqref{getT}` for
arXiv:2407.02108 (`NotesVRRTE3.tex`, Section 8 and Section 10), using only standard Lean axioms:

1. Existence, uniqueness, continuity, strict monotonicity, and divergence of the Planck emission
   integral over both bounded bands `[\nu_m, \nu_M]` (`0 < \nu_m < \nu_M`) and `(0, \infty)`.
2. Differentiation under the integral sign for first and second temperature derivatives of the
   bounded-band Planck emission integral, plus local quadratic convergence of Newton's method.
3. Concrete Section 10 atmospheric and ocean physical parameter setups (`stepRefractiveIndex`,
   `co2ModifiedKappa`, `paperScatteringAlbedo`, Case 1/2/3 boundary and density data) and
   joint non-vacuity witnesses for the standing radiative-transfer model hypotheses.
-/

namespace Papers.arxiv_2407_02108

open MeasureTheory Filter
open scoped Topology Interval

public section

-- ## 1. Bounded-Band and Half-Line Planck Emission Integrals

/-- Bounded-band Planck emission integral $\int_{\nu_m}^{\nu_M} \kappa_a(\nu) B_\nu(T)\,d\nu$.
-/
noncomputable def planckEmissionIntegral (κ_a : ℝ → ℝ) (ν_m ν_M T : ℝ) : ℝ :=
  ∫ ν in ν_m..ν_M, κ_a ν * rescaledPlanck ν T

/-- Definitional unfolding of `planckEmissionIntegral`. -/
theorem planckEmissionIntegral_def : planckEmissionIntegral = fun κ_a ν_m ν_M T ↦
    ∫ ν in ν_m..ν_M, κ_a ν * rescaledPlanck ν T := (rfl)

/-- Evaluation formula for `planckEmissionIntegral`. -/
@[simp, grind =] theorem planckEmissionIntegral_apply (κ_a : ℝ → ℝ) (ν_m ν_M T : ℝ) :
    planckEmissionIntegral κ_a ν_m ν_M T =
      ∫ ν in ν_m..ν_M, κ_a ν * rescaledPlanck ν T := (rfl)

/-- Half-line Planck emission integral $\int_0^\infty \kappa_a(\nu) B_\nu(T)\,d\nu$. -/
noncomputable def planckEmissionIoi (κ_a : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ ν in Set.Ioi (0 : ℝ), κ_a ν * rescaledPlanck ν T

/-- Definitional unfolding of `planckEmissionIoi`. -/
theorem planckEmissionIoi_def : planckEmissionIoi = fun κ_a T ↦
    ∫ ν in Set.Ioi (0 : ℝ), κ_a ν * rescaledPlanck ν T := (rfl)

/-- Evaluation formula for `planckEmissionIoi`. -/
@[simp, grind =] theorem planckEmissionIoi_apply (κ_a : ℝ → ℝ) (T : ℝ) :
    planckEmissionIoi κ_a T =
      ∫ ν in Set.Ioi (0 : ℝ), κ_a ν * rescaledPlanck ν T := (rfl)

/-- Vanishing of `planckEmissionIntegral` at zero temperature. -/
theorem planckEmissionIntegral_zero (κ_a : ℝ → ℝ) (ν_m ν_M : ℝ) :
    planckEmissionIntegral κ_a ν_m ν_M 0 = 0 := by simp

/-- Vanishing of `planckEmissionIntegral` at nonpositive temperature. -/
theorem planckEmissionIntegral_nonpos (κ_a : ℝ → ℝ) (ν_m ν_M : ℝ) {T : ℝ} (hT : T ≤ 0) :
    planckEmissionIntegral κ_a ν_m ν_M T = 0 := by
  rw [planckEmissionIntegral_apply]; simp_rw [rescaledPlanck_nonpos_temp hT]; simp

/-- Vanishing of `planckEmissionIoi` at zero temperature. -/
theorem planckEmissionIoi_zero (κ_a : ℝ → ℝ) : planckEmissionIoi κ_a 0 = 0 := by simp

/-- Vanishing of `planckEmissionIoi` at nonpositive temperature. -/
theorem planckEmissionIoi_nonpos (κ_a : ℝ → ℝ) {T : ℝ} (hT : T ≤ 0) :
    planckEmissionIoi κ_a T = 0 := by
  rw [planckEmissionIoi_apply]; simp_rw [rescaledPlanck_nonpos_temp hT]; simp

/-- Scaling relation between `tildePlanck` and `planckEmissionIntegral` on a frequency band. -/
theorem planckEmissionIntegral_tildePlanck (κ_a : ℝ → ℝ) (n ν_m ν_M T : ℝ) :
    (∫ ν in ν_m..ν_M, κ_a ν * tildePlanck n ν T) =
      planckEmissionIntegral κ_a ν_m ν_M T / n ^ 2 := by
  simp only [tildePlanck_apply, mul_div_assoc', intervalIntegral.integral_div,
    planckEmissionIntegral_apply]

/-- Scaling relation between `tildePlanck` and `planckEmissionIoi` on `(0, ∞)`. -/
theorem planckEmissionIoi_tildePlanck (κ_a : ℝ → ℝ) (n T : ℝ) :
    (∫ ν in Set.Ioi (0 : ℝ), κ_a ν * tildePlanck n ν T) =
      planckEmissionIoi κ_a T / n ^ 2 := by
  simp only [tildePlanck_apply, mul_div_assoc', integral_div, planckEmissionIoi_apply]

private theorem continuousOn_rescaledPlanck_freq_of_pos (s : Set ℝ)
    (hs : ∀ ν ∈ s, 0 < ν) {T : ℝ} (hT : 0 < T) :
    ContinuousOn (fun ν ↦ rescaledPlanck ν T) s := by
  refine ContinuousOn.congr (f := fun ν ↦ ν ^ 3 / (Real.exp (ν / T) - 1)) ?_ fun ν hν ↦ ?_
  · intro ν hν
    have hden : Real.exp (ν / T) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (hs ν hν) hT))).ne'
    have hnum : ContinuousAt (fun x : ℝ ↦ x ^ 3) ν := by fun_prop
    have hexp : ContinuousAt (fun x : ℝ ↦ Real.exp (x / T) - 1) ν := by fun_prop
    exact (hnum.div hexp hden).continuousWithinAt
  · rw [rescaledPlanck_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hT, hs ν hν⟩ h)]

/-- Interval integrability of `κ_a ν * rescaledPlanck ν T` on `[ν_m, ν_M]`. -/
theorem intervalIntegrable_mul_rescaledPlanck {κ_a : ℝ → ℝ} {ν_m ν_M : ℝ}
    (hνm : 0 < ν_m) (hν : ν_m ≤ ν_M) (hκ : IntervalIntegrable κ_a volume ν_m ν_M) (T : ℝ) :
    IntervalIntegrable (fun ν ↦ κ_a ν * rescaledPlanck ν T) volume ν_m ν_M := by
  by_cases hT : 0 < T
  · refine hκ.mul_continuousOn ?_
    rw [Set.uIcc_of_le hν]
    exact continuousOn_rescaledPlanck_freq_of_pos (Set.Icc ν_m ν_M)
      (fun _ h ↦ hνm.trans_le h.1) hT
  · simp only [rescaledPlanck_nonpos_temp (not_lt.mp hT), mul_zero]
    exact intervalIntegrable_const

/-- Nonnegativity of `planckEmissionIntegral` for nonnegative `κ_a`. -/
theorem planckEmissionIntegral_nonneg {κ_a : ℝ → ℝ} {ν_m ν_M : ℝ}
    (hν : ν_m ≤ ν_M) (hκ_nonneg : ∀ ν ∈ Set.Icc ν_m ν_M, 0 ≤ κ_a ν) (T : ℝ) :
    0 ≤ planckEmissionIntegral κ_a ν_m ν_M T := by
  rw [planckEmissionIntegral_apply]
  exact intervalIntegral.integral_nonneg hν fun ν hν_mem ↦
    mul_nonneg (hκ_nonneg ν hν_mem) (rescaledPlanck_nonneg ν T)

/-- Nonnegativity of `planckEmissionIoi` for nonnegative `κ_a`. -/
theorem planckEmissionIoi_nonneg {κ_a : ℝ → ℝ}
    (hκ_nonneg : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ κ_a ν) (T : ℝ) :
    0 ≤ planckEmissionIoi κ_a T := by
  rw [planckEmissionIoi_apply]
  exact setIntegral_nonneg measurableSet_Ioi fun ν hν ↦
    mul_nonneg (hκ_nonneg ν hν) (rescaledPlanck_nonneg ν T)

/-- Strict monotonicity of `T ↦ planckEmissionIntegral κ_a ν_m ν_M T` on `[0, ∞)`. -/
theorem strictMonoOn_planckEmissionIntegral {κ_a : ℝ → ℝ} {ν_m ν_M : ℝ}
    (hνm : 0 < ν_m) (hν : ν_m < ν_M)
    (hκ_int : IntervalIntegrable κ_a volume ν_m ν_M)
    (hκ_nonneg : ∀ ν ∈ Set.Icc ν_m ν_M, 0 ≤ κ_a ν)
    (hκ_pos : 0 < ∫ ν in ν_m..ν_M, κ_a ν) :
    StrictMonoOn (planckEmissionIntegral κ_a ν_m ν_M) (Set.Ici 0) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  rw [planckEmissionIntegral_apply, planckEmissionIntegral_apply]
  have h1 := intervalIntegrable_mul_rescaledPlanck hνm hν.le hκ_int T₁
  have h2 := intervalIntegrable_mul_rescaledPlanck hνm hν.le hκ_int T₂
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc ν_m ν_M)] κ_a :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun ν hν_mem ↦
      hκ_nonneg ν (Set.Ioc_subset_Icc_self hν_mem)
  rw [intervalIntegral.integral_of_le hν.le,
    MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn hκ_int.1] at hκ_pos
  refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
    hν.le h1 h2 ?_ ?_
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun ν hν_mem ↦
      mul_le_mul_of_nonneg_left
        (strictMonoOn_rescaledPlanck_temp (hνm.trans hν_mem.1) hT₁ hT₂ hlt).le
        (hκ_nonneg ν (Set.Ioc_subset_Icc_self hν_mem))
  · have hsub : Function.support κ_a ∩ Set.Ioc ν_m ν_M ⊆
        {ν | κ_a ν * rescaledPlanck ν T₁ < κ_a ν * rescaledPlanck ν T₂} ∩ Set.Ioc ν_m ν_M :=
      fun ν hν_mem ↦ ⟨mul_lt_mul_of_pos_left
        (strictMonoOn_rescaledPlanck_temp (hνm.trans hν_mem.2.1) hT₁ hT₂ hlt)
        (lt_of_le_of_ne (hκ_nonneg ν (Set.Ioc_subset_Icc_self hν_mem.2))
          (Ne.symm hν_mem.1)), hν_mem.2⟩
    intro hzero
    rw [Measure.restrict_apply' measurableSet_Ioc] at hzero
    exact hκ_pos.ne' (measure_mono_null hsub hzero)

/-- Continuity of `T ↦ planckEmissionIntegral κ_a ν_m ν_M T` on `[0, ∞)`. -/
theorem continuousOn_planckEmissionIntegral {κ_a : ℝ → ℝ} {ν_m ν_M : ℝ}
    (hνm : 0 < ν_m) (hν : ν_m ≤ ν_M)
    (hκ_int : IntervalIntegrable κ_a volume ν_m ν_M) :
    ContinuousOn (planckEmissionIntegral κ_a ν_m ν_M) (Set.Ici 0) := by
  intro T₀ hT₀
  let T_hi : ℝ := T₀ + 1
  have hT_hi_pos : 0 < T_hi := by dsimp [T_hi]; linarith [Set.mem_Ici.mp hT₀]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := ν_m) (b := ν_M)).exists_bound_of_continuousOn
    (continuousOn_rescaledPlanck_freq_of_pos (Set.Icc ν_m ν_M)
      (fun _ h ↦ hνm.trans_le h.1) hT_hi_pos)
  have hcont_cc : ContinuousOn (planckEmissionIntegral κ_a ν_m ν_M) (Set.Icc 0 T_hi) := by
    refine ContinuousOn.congr (f := fun T ↦ ∫ ν, κ_a ν * rescaledPlanck ν T ∂
        (volume.restrict (Set.Ioc ν_m ν_M))) ?_ fun T _ ↦ by
      rw [planckEmissionIntegral_apply, intervalIntegral.integral_of_le hν]
    refine MeasureTheory.continuousOn_of_dominated (bound := fun ν ↦ C * ‖κ_a ν‖)
      (fun T _ ↦ (intervalIntegrable_mul_rescaledPlanck hνm hν hκ_int T).1.aestronglyMeasurable)
      ?_ (hκ_int.1.norm.const_mul C) ?_
    · intro T hT
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun ν hν_mem ↦ ?_
      have hmono := (strictMonoOn_rescaledPlanck_temp (hνm.trans hν_mem.1)).monotoneOn
        hT.1 hT_hi_pos.le hT.2
      have hbd : ‖rescaledPlanck ν T‖ ≤ C := by
        rw [Real.norm_of_nonneg (rescaledPlanck_nonneg ν T)]
        exact hmono.trans ((le_abs_self _).trans
          (by simpa [Real.norm_eq_abs] using hC ν (Set.Ioc_subset_Icc_self hν_mem)))
      rw [norm_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun ν hν_mem ↦
        (continuousOn_const.mul
          (continuousOn_rescaledPlanck_temp (hνm.trans hν_mem.1))).mono Set.Icc_subset_Ici_self
  have hnhds : Set.Icc 0 T_hi ∈ 𝓝[Set.Ici 0] T₀ := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio T_hi, isOpen_Iio, show T₀ < T_hi by dsimp [T_hi]; linarith,
      fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact (hcont_cc.continuousWithinAt
    ⟨Set.mem_Ici.mp hT₀, show T₀ ≤ T_hi by dsimp [T_hi]; linarith⟩).mono_of_mem_nhdsWithin hnhds

/-- Divergence of `planckEmissionIntegral κ_a ν_m ν_M T` to `+∞` as `T → +∞`. -/
theorem tendsto_planckEmissionIntegral_atTop {κ_a : ℝ → ℝ} {ν_m ν_M : ℝ}
    (hνm : 0 < ν_m) (hν : ν_m < ν_M)
    (hκ_int : IntervalIntegrable κ_a volume ν_m ν_M)
    (hκ_nonneg : ∀ ν ∈ Set.Icc ν_m ν_M, 0 ≤ κ_a ν)
    (hκ_pos : 0 < ∫ ν in ν_m..ν_M, κ_a ν) :
    Tendsto (planckEmissionIntegral κ_a ν_m ν_M) atTop atTop := by
  let c : ℝ := (∫ ν in ν_m..ν_M, κ_a ν) * (ν_m / ν_M) ^ 3
  have hνM : 0 < ν_M := hνm.trans hν
  refine tendsto_atTop_mono' _ ?_
    (Filter.Tendsto.const_mul_atTop (mul_pos hκ_pos (pow_pos (div_pos hνm hνM) 3))
      (tendsto_rescaledPlanck_atTop hνM))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hlower : ∀ ν ∈ Set.Icc ν_m ν_M,
      (ν_m / ν_M) ^ 3 * rescaledPlanck ν_M T ≤ rescaledPlanck ν T := by
    intro ν hν_mem
    have hν_pos : 0 < ν := hνm.trans_le hν_mem.1
    have hmul : (ν_m / ν_M) ^ 3 * (ν_M ^ 3 / (Real.exp (ν_M / T) - 1)) =
        ν_m ^ 3 / (Real.exp (ν_M / T) - 1) := by field_simp [hνM.ne']
    rw [rescaledPlanck_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hT, hνM⟩ h),
      rescaledPlanck_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hT, hν_pos⟩ h), hmul]
    exact div_le_div₀ (pow_nonneg hν_pos.le 3) (pow_le_pow_left₀ hνm.le hν_mem.1 3)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hν_pos hT)))
      (sub_le_sub_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hν_mem.2 hT.le)) 1)
  have hint_le : (∫ ν in ν_m..ν_M, κ_a ν * ((ν_m / ν_M) ^ 3 * rescaledPlanck ν_M T)) ≤
      planckEmissionIntegral κ_a ν_m ν_M T := by
    rw [planckEmissionIntegral_apply]
    exact intervalIntegral.integral_mono_on hν.le (hκ_int.mul_const _)
      (intervalIntegrable_mul_rescaledPlanck hνm hν.le hκ_int T) fun ν hν_mem ↦
        mul_le_mul_of_nonneg_left (hlower ν hν_mem) (hκ_nonneg ν hν_mem)
  have heq : (∫ ν in ν_m..ν_M, κ_a ν * ((ν_m / ν_M) ^ 3 * rescaledPlanck ν_M T)) =
      c * rescaledPlanck ν_M T := by
    rw [intervalIntegral.integral_mul_const]; dsimp [c]; ring
  linarith

/-- Existence and uniqueness of a nonnegative temperature solving `\eqref{getT}` on `[ν_m, ν_M]`.
-/
theorem existsUnique_tempEq {κ_a : ℝ → ℝ} {ν_m ν_M rhs : ℝ}
    (hνm : 0 < ν_m) (hν : ν_m < ν_M)
    (hκ_int : IntervalIntegrable κ_a volume ν_m ν_M)
    (hκ_nonneg : ∀ ν ∈ Set.Icc ν_m ν_M, 0 ≤ κ_a ν)
    (hκ_pos : 0 < ∫ ν in ν_m..ν_M, κ_a ν)
    (hrhs : 0 ≤ rhs) :
    ∃! T : ℝ, 0 ≤ T ∧ planckEmissionIntegral κ_a ν_m ν_M T = rhs := by
  have him := intermediate_value_Ici
    (continuousOn_planckEmissionIntegral hνm hν.le hκ_int)
    (tendsto_planckEmissionIntegral_atTop hνm hν hκ_int hκ_nonneg hκ_pos)
  rw [planckEmissionIntegral_zero] at him
  obtain ⟨T, hT_mem, hT_eq⟩ := him (Set.mem_Ici.mpr hrhs)
  exact ⟨T, ⟨hT_mem, hT_eq⟩, fun T' ⟨hT'_mem, hT'_eq⟩ ↦
    (strictMonoOn_planckEmissionIntegral hνm hν hκ_int hκ_nonneg hκ_pos).injOn
      hT'_mem hT_mem (hT'_eq.trans hT_eq.symm)⟩

/-- Nonnegative temperature solver for the bounded-band equation `\eqref{getT}`, returning `0`
when the solution set is empty. -/
noncomputable def solveTempEq (κ_a : ℝ → ℝ) (ν_m ν_M rhs : ℝ) : ℝ :=
  sInf {T : ℝ | 0 ≤ T ∧ planckEmissionIntegral κ_a ν_m ν_M T = rhs}

/-- Definitional unfolding of `solveTempEq`. -/
theorem solveTempEq_def : solveTempEq = fun κ_a ν_m ν_M rhs ↦
    sInf {T : ℝ | 0 ≤ T ∧ planckEmissionIntegral κ_a ν_m ν_M T = rhs} := (rfl)

/-- Evaluation formula for `solveTempEq`. -/
@[simp, grind =] theorem solveTempEq_apply (κ_a : ℝ → ℝ) (ν_m ν_M rhs : ℝ) :
    solveTempEq κ_a ν_m ν_M rhs =
      sInf {T : ℝ | 0 ≤ T ∧ planckEmissionIntegral κ_a ν_m ν_M T = rhs} := (rfl)

private theorem sInf_of_existsUnique_nonneg {P : ℝ → Prop} (h : ∃! T : ℝ, 0 ≤ T ∧ P T) :
    0 ≤ sInf {T : ℝ | 0 ≤ T ∧ P T} ∧ P (sInf {T : ℝ | 0 ≤ T ∧ P T}) := by
  obtain ⟨T, hT, huniq⟩ := h
  have hset : {T' : ℝ | 0 ≤ T' ∧ P T'} = {T} := by
    ext T'; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ huniq T' hx, fun hx ↦ hx ▸ hT⟩
  rw [hset, csInf_singleton]; exact hT

/-- Nonnegativity of `solveTempEq` everywhere. -/
theorem solveTempEq_nonneg (κ_a : ℝ → ℝ) (ν_m ν_M rhs : ℝ) :
    0 ≤ solveTempEq κ_a ν_m ν_M rhs := by
  rw [solveTempEq_apply]; exact Real.sInf_nonneg fun _ h ↦ h.1

/-- Correctness of `solveTempEq` under standard band and absorption hypotheses. -/
theorem solveTempEq_spec {κ_a : ℝ → ℝ} {ν_m ν_M rhs : ℝ}
    (hνm : 0 < ν_m) (hν : ν_m < ν_M)
    (hκ_int : IntervalIntegrable κ_a volume ν_m ν_M)
    (hκ_nonneg : ∀ ν ∈ Set.Icc ν_m ν_M, 0 ≤ κ_a ν)
    (hκ_pos : 0 < ∫ ν in ν_m..ν_M, κ_a ν)
    (hrhs : 0 ≤ rhs) :
    0 ≤ solveTempEq κ_a ν_m ν_M rhs ∧
      planckEmissionIntegral κ_a ν_m ν_M (solveTempEq κ_a ν_m ν_M rhs) = rhs :=
  sInf_of_existsUnique_nonneg (existsUnique_tempEq hνm hν hκ_int hκ_nonneg hκ_pos hrhs)

/-- Characterization of `solveTempEq κ_a ν_m ν_M rhs = T` for `T ≥ 0`. -/
theorem solveTempEq_eq_iff {κ_a : ℝ → ℝ} {ν_m ν_M rhs T : ℝ}
    (hνm : 0 < ν_m) (hν : ν_m < ν_M)
    (hκ_int : IntervalIntegrable κ_a volume ν_m ν_M)
    (hκ_nonneg : ∀ ν ∈ Set.Icc ν_m ν_M, 0 ≤ κ_a ν)
    (hκ_pos : 0 < ∫ ν in ν_m..ν_M, κ_a ν)
    (hrhs : 0 ≤ rhs) (hT : 0 ≤ T) :
    solveTempEq κ_a ν_m ν_M rhs = T ↔ planckEmissionIntegral κ_a ν_m ν_M T = rhs := by
  have hspec := solveTempEq_spec hνm hν hκ_int hκ_nonneg hκ_pos hrhs
  exact ⟨fun h ↦ h ▸ hspec.2, fun heq ↦
    (strictMonoOn_planckEmissionIntegral hνm hν hκ_int hκ_nonneg hκ_pos).injOn
      hspec.1 hT (hspec.2.trans heq.symm)⟩

/-- Monotonicity of `solveTempEq` with respect to the right-hand side. -/
theorem solveTempEq_mono {κ_a : ℝ → ℝ} {ν_m ν_M rhs₁ rhs₂ : ℝ}
    (hνm : 0 < ν_m) (hν : ν_m < ν_M)
    (hκ_int : IntervalIntegrable κ_a volume ν_m ν_M)
    (hκ_nonneg : ∀ ν ∈ Set.Icc ν_m ν_M, 0 ≤ κ_a ν)
    (hκ_pos : 0 < ∫ ν in ν_m..ν_M, κ_a ν)
    (hrhs₁ : 0 ≤ rhs₁) (hle : rhs₁ ≤ rhs₂) :
    solveTempEq κ_a ν_m ν_M rhs₁ ≤ solveTempEq κ_a ν_m ν_M rhs₂ := by
  have hspec₁ := solveTempEq_spec hνm hν hκ_int hκ_nonneg hκ_pos hrhs₁
  have hspec₂ := solveTempEq_spec hνm hν hκ_int hκ_nonneg hκ_pos (hrhs₁.trans hle)
  by_contra! hlt
  linarith [strictMonoOn_planckEmissionIntegral hνm hν hκ_int hκ_nonneg hκ_pos
    hspec₂.1 hspec₁.1 hlt, hspec₁.2, hspec₂.2]

/-- Value of `solveTempEq` at zero right-hand side. -/
theorem solveTempEq_zero {κ_a : ℝ → ℝ} {ν_m ν_M : ℝ}
    (hνm : 0 < ν_m) (hν : ν_m < ν_M)
    (hκ_int : IntervalIntegrable κ_a volume ν_m ν_M)
    (hκ_nonneg : ∀ ν ∈ Set.Icc ν_m ν_M, 0 ≤ κ_a ν)
    (hκ_pos : 0 < ∫ ν in ν_m..ν_M, κ_a ν) :
    solveTempEq κ_a ν_m ν_M 0 = 0 :=
  (solveTempEq_eq_iff hνm hν hκ_int hκ_nonneg hκ_pos le_rfl le_rfl).mpr
    (planckEmissionIntegral_zero κ_a ν_m ν_M)

/-- Integrability of `ν ↦ rescaledPlanck ν T` on `(0, ∞)` for every temperature `T : ℝ`. -/
theorem integrableOn_rescaledPlanck_Ioi (T : ℝ) :
    IntegrableOn (fun ν ↦ rescaledPlanck ν T) (Set.Ioi (0 : ℝ)) volume := by
  by_cases hT : 0 < T
  · have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
      ext ν; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      refine ⟨fun h0 ↦ (le_or_gt ν 1).imp (fun h1 ↦ ⟨h0, h1⟩) id, ?_⟩
      rintro (⟨h0, _⟩ | h1)
      · exact h0
      · exact zero_lt_one.trans h1
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · refine IntegrableOn.of_bound measure_Ioc_lt_top
        ((continuousOn_rescaledPlanck_freq_of_pos (Set.Ioc (0 : ℝ) 1)
          (fun _ h ↦ h.1) hT).aestronglyMeasurable measurableSet_Ioc) T ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun ν hν ↦ ?_
      rw [Real.norm_of_nonneg (rescaledPlanck_nonneg ν T), rescaledPlanck_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hT, hν.1⟩ h)]
      have hdiv := div_le_div_of_nonneg_left (pow_nonneg hν.1.le 3) (div_pos hν.1 hT)
        (show ν / T ≤ Real.exp (ν / T) - 1 by linarith [Real.add_one_le_exp (ν / T)])
      have heq : ν ^ 3 / (ν / T) = T * ν ^ 2 := by field_simp [hν.1.ne', hT.ne']
      rw [heq] at hdiv
      have hν2 : ν ^ 2 ≤ 1 := by nlinarith [hν.1, hν.2]
      exact hdiv.trans (by nlinarith)
    · have hrpow : IntegrableOn (fun ν : ℝ ↦ (120 * T ^ 5) * ν ^ (-2 : ℝ)) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul (120 * T ^ 5)
      refine hrpow.mono' ((continuousOn_rescaledPlanck_freq_of_pos (Set.Ioi (1 : ℝ))
        (fun _ h ↦ zero_lt_one.trans h) hT).aestronglyMeasurable measurableSet_Ioi) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun ν hν ↦ ?_
      have hν_pos : 0 < ν := zero_lt_one.trans hν
      rw [Real.norm_of_nonneg (rescaledPlanck_nonneg ν T), rescaledPlanck_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hT, hν_pos⟩ h)]
      have hsum := Real.sum_le_exp_of_nonneg (div_nonneg hν_pos.le hT.le) 6
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun i : ℕ ↦ (ν / T) ^ i / (i.factorial : ℝ))
        (show ({0, 5} : Finset ℕ) ⊆ Finset.range 6 by decide) fun i _ _ ↦
          div_nonneg (pow_nonneg (div_nonneg hν_pos.le hT.le) i) (Nat.cast_nonneg _)
      norm_num [Finset.sum_pair (by decide : (0 : ℕ) ≠ 5)] at h2
      have hdiv5 : ν ^ 3 / (Real.exp (ν / T) - 1) ≤ ν ^ 3 / ((ν / T) ^ 5 / 120) :=
        div_le_div_of_nonneg_left (pow_nonneg hν_pos.le 3)
          (div_pos (pow_pos (div_pos hν_pos hT) 5) (by norm_num)) (by linarith)
      refine hdiv5.trans_eq ?_
      have hr2 : ν ^ (-2 : ℝ) = (ν ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hν_pos.le,
          Real.rpow_natCast]
      rw [hr2]; field_simp [hν_pos.ne', hT.ne']
  · simp only [rescaledPlanck_nonpos_temp (not_lt.mp hT)]; exact integrableOn_zero

/-- Integrability of `κ_a ν * rescaledPlanck ν T` on `(0, ∞)` for measurable bounded `κ_a`. -/
theorem integrableOn_mul_rescaledPlanck_Ioi_of_bound {κ_a : ℝ → ℝ} {C : ℝ}
    (hκ_meas : AEStronglyMeasurable κ_a (volume.restrict (Set.Ioi (0 : ℝ))))
    (hκ_bd : ∀ᵐ ν ∂volume.restrict (Set.Ioi (0 : ℝ)), |κ_a ν| ≤ C) (T : ℝ) :
    IntegrableOn (fun ν ↦ κ_a ν * rescaledPlanck ν T) (Set.Ioi (0 : ℝ)) volume := by
  refine ((integrableOn_rescaledPlanck_Ioi T).const_mul (max C 0)).mono'
    (hκ_meas.mul (integrableOn_rescaledPlanck_Ioi T).aestronglyMeasurable) ?_
  filter_upwards [hκ_bd] with ν hν
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rescaledPlanck_nonneg ν T)]
  exact mul_le_mul_of_nonneg_right (hν.trans (le_max_left C 0)) (rescaledPlanck_nonneg ν T)

private theorem planckEmissionIoi_lt_of_lt {κ_a : ℝ → ℝ} {T₁ T₂ : ℝ}
    (hκ_nonneg : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ κ_a ν)
    (hκ_pos : 0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < κ_a ν}))
    (hT₁ : 0 ≤ T₁) (hlt : T₁ < T₂)
    (h_int₁ : IntegrableOn (fun ν ↦ κ_a ν * rescaledPlanck ν T₁) (Set.Ioi (0 : ℝ)))
    (h_int₂ : IntegrableOn (fun ν ↦ κ_a ν * rescaledPlanck ν T₂) (Set.Ioi (0 : ℝ))) :
    planckEmissionIoi κ_a T₁ < planckEmissionIoi κ_a T₂ := by
  have hT₂ : 0 ≤ T₂ := hT₁.trans hlt.le
  let g : ℝ → ℝ := fun ν ↦ κ_a ν * rescaledPlanck ν T₂ - κ_a ν * rescaledPlanck ν T₁
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun ν hν ↦ sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (strictMonoOn_rescaledPlanck_temp hν hT₁ hT₂ hlt).le
        (hκ_nonneg ν hν))
  have hsupp : Function.support g ∩ Set.Ioi (0 : ℝ) = {ν ∈ Set.Ioi (0 : ℝ) | 0 < κ_a ν} := by
    ext ν; simp only [Function.mem_support, ne_eq, Set.mem_inter_iff, Set.mem_Ioi,
      Set.mem_ofPred_eq, and_comm]
    constructor
    · rintro ⟨hν, hgnz⟩
      exact ⟨hν, lt_of_le_of_ne (hκ_nonneg ν hν) fun hz ↦ hgnz (by dsimp [g]; simp [hz.symm])⟩
    · rintro ⟨hν, hκ_gt⟩
      exact ⟨hν, (sub_pos.mpr (mul_lt_mul_of_pos_left
        (strictMonoOn_rescaledPlanck_temp hν hT₁ hT₂ hlt) hκ_gt)).ne'⟩
  have hg_pos : 0 < ∫ ν in Set.Ioi (0 : ℝ), g ν := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hg_nonneg (h_int₂.sub h_int₁),
      hsupp]
    exact hκ_pos
  have hsub_eq : ∫ ν in Set.Ioi (0 : ℝ), g ν =
      planckEmissionIoi κ_a T₂ - planckEmissionIoi κ_a T₁ := by
    rw [planckEmissionIoi_apply, planckEmissionIoi_apply]; exact integral_sub h_int₂ h_int₁
  linarith

/-- Half-line monotonicity theorem matching `\eqref{getT}` (`NotesVRRTE3.tex:1040-1047`). -/
theorem temp_le_of_planckIoi_le {κ_a : ℝ → ℝ} {T₁ T₂ : ℝ}
    (hκ_nonneg : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ κ_a ν)
    (hκ_pos : 0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < κ_a ν}))
    (_hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (h_int₁ : IntegrableOn (fun ν ↦ κ_a ν * rescaledPlanck ν T₁) (Set.Ioi (0 : ℝ)))
    (h_int₂ : IntegrableOn (fun ν ↦ κ_a ν * rescaledPlanck ν T₂) (Set.Ioi (0 : ℝ)))
    (hle : planckEmissionIoi κ_a T₁ ≤ planckEmissionIoi κ_a T₂) :
    T₁ ≤ T₂ := by
  by_contra! hlt
  linarith [planckEmissionIoi_lt_of_lt hκ_nonneg hκ_pos hT₂ hlt h_int₂ h_int₁]

/-- Strict monotonicity of `T ↦ planckEmissionIoi κ_a T` on `[0, ∞)`. -/
theorem strictMonoOn_planckEmissionIoi {κ_a : ℝ → ℝ}
    (hκ_nonneg : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ κ_a ν)
    (hκ_pos : 0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < κ_a ν}))
    (h_int : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun ν ↦ κ_a ν * rescaledPlanck ν T) (Set.Ioi (0 : ℝ))) :
    StrictMonoOn (planckEmissionIoi κ_a) (Set.Ici 0) :=
  fun T₁ hT₁ T₂ hT₂ hlt ↦
    planckEmissionIoi_lt_of_lt hκ_nonneg hκ_pos hT₁ hlt (h_int T₁ hT₁) (h_int T₂ hT₂)

/-- Continuity of `T ↦ planckEmissionIoi κ_a T` on `[0, ∞)`. -/
theorem continuousOn_planckEmissionIoi {κ_a : ℝ → ℝ}
    (hκ_nonneg : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ κ_a ν)
    (h_int : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun ν ↦ κ_a ν * rescaledPlanck ν T) (Set.Ioi (0 : ℝ))) :
    ContinuousOn (planckEmissionIoi κ_a) (Set.Ici 0) := by
  intro T₀ hT₀
  let T_hi : ℝ := T₀ + 1
  have hT_hi_pos : 0 < T_hi := by dsimp [T_hi]; linarith [Set.mem_Ici.mp hT₀]
  have hcont_cc : ContinuousOn (planckEmissionIoi κ_a) (Set.Icc 0 T_hi) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun ν ↦ κ_a ν * rescaledPlanck ν T_hi)
      (fun T hT ↦ (h_int T hT.1).aestronglyMeasurable) ?_ (h_int T_hi hT_hi_pos.le) ?_
    · intro T hT
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun ν hν ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (hκ_nonneg ν hν) (rescaledPlanck_nonneg ν T))]
      exact mul_le_mul_of_nonneg_left
        ((strictMonoOn_rescaledPlanck_temp hν).monotoneOn hT.1 hT_hi_pos.le hT.2)
        (hκ_nonneg ν hν)
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun ν hν ↦
        (continuousOn_const.mul (continuousOn_rescaledPlanck_temp hν)).mono
          Set.Icc_subset_Ici_self
  have hnhds : Set.Icc 0 T_hi ∈ 𝓝[Set.Ici 0] T₀ := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio T_hi, isOpen_Iio, show T₀ < T_hi by dsimp [T_hi]; linarith,
      fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact (hcont_cc.continuousWithinAt
    ⟨Set.mem_Ici.mp hT₀, show T₀ ≤ T_hi by dsimp [T_hi]; linarith⟩).mono_of_mem_nhdsWithin hnhds

/-- Divergence of `planckEmissionIoi κ_a T` to `+∞` as `T → +∞`. -/
theorem tendsto_planckEmissionIoi_atTop {κ_a : ℝ → ℝ}
    (hκ_nonneg : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ κ_a ν)
    (hκ_pos : 0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < κ_a ν}))
    (h_int : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun ν ↦ κ_a ν * rescaledPlanck ν T) (Set.Ioi (0 : ℝ))) :
    Tendsto (planckEmissionIoi κ_a) atTop atTop := by
  let S : Set ℝ := {ν ∈ Set.Ioi (0 : ℝ) | 0 < κ_a ν}
  let A : ℕ → Set ℝ := fun n ↦ Set.Ioc (1 / (n + 2 : ℝ)) (n + 2 : ℝ)
  have hcover : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, A n := by
    ext ν; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc, A]; constructor
    · intro hν
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hν
      obtain ⟨m, hm⟩ := exists_nat_gt ν
      have hkn : (n : ℝ) ≤ max n m := by exact_mod_cast le_max_left n m
      have hkm : (m : ℝ) ≤ max n m := by exact_mod_cast le_max_right n m
      exact ⟨max n m, lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn,
        by linarith⟩
    · rintro ⟨n, h1, _⟩; exact lt_trans (by positivity) h1
  have hS_eq : S = ⋃ n : ℕ, S ∩ A n := by
    have hsub : S ⊆ Set.Ioi (0 : ℝ) := fun _ (h : _ ∈ S) ↦ h.1
    rw [← Set.inter_iUnion, ← hcover, Set.inter_eq_left.mpr hsub]
  have hnot_all_null : ∃ n : ℕ, volume (S ∩ A n) ≠ 0 := by
    by_contra! hnull
    have hS0 : volume S = 0 := by rw [hS_eq, measure_iUnion_null hnull]
    exact hκ_pos.ne' hS0
  obtain ⟨n, hn_pos⟩ := hnot_all_null
  let ν_m : ℝ := 1 / (n + 2 : ℝ)
  let ν_M : ℝ := n + 2
  have hνm_pos : 0 < ν_m := by positivity
  have hν_lt : ν_m < ν_M := by
    have hge : (2 : ℝ) ≤ n + 2 := by linarith
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hge]
  have hsub_Ioi : Set.Ioc ν_m ν_M ⊆ Set.Ioi (0 : ℝ) := fun _ h ↦ hνm_pos.trans h.1
  have hκ_int_band : IntervalIntegrable κ_a volume ν_m ν_M := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hν_lt.le]
    let c₀ : ℝ := ν_m ^ 3 / (Real.exp ν_M - 1)
    have hc₀_pos : 0 < c₀ :=
      div_pos (pow_pos hνm_pos 3) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (hνm_pos.trans hν_lt)))
    have h1_band := (h_int 1 zero_le_one).mono_set hsub_Ioi
    refine (h1_band.const_mul c₀⁻¹).mono' ?_ ?_
    · have hB_cont : ContinuousOn (fun ν ↦ (rescaledPlanck ν 1)⁻¹) (Set.Ioc ν_m ν_M) :=
        (continuousOn_rescaledPlanck_freq_of_pos (Set.Ioc ν_m ν_M)
          (fun _ h ↦ hνm_pos.trans h.1) one_pos).inv₀
          fun ν h ↦ (rescaledPlanck_pos (hνm_pos.trans h.1) one_pos).ne'
      refine (h1_band.aestronglyMeasurable.mul
        (hB_cont.aestronglyMeasurable measurableSet_Ioc)).congr ?_
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun ν hν ↦ by
        have hB : rescaledPlanck ν 1 ≠ 0 := (rescaledPlanck_pos (hνm_pos.trans hν.1) one_pos).ne'
        dsimp; field_simp [hB]
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun ν hν ↦ ?_
      have hν_pos : 0 < ν := hνm_pos.trans hν.1
      have hB_ge : c₀ ≤ rescaledPlanck ν 1 := by
        rw [rescaledPlanck_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨one_pos, hν_pos⟩ h)]
        exact div_le_div₀ (pow_nonneg hν_pos.le 3) (pow_le_pow_left₀ hνm_pos.le hν.1.le 3)
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))
          (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith [hν.2])) 1)
      have hκ_nn : 0 ≤ κ_a ν := hκ_nonneg ν (hsub_Ioi hν)
      rw [Real.norm_of_nonneg hκ_nn]
      calc
        κ_a ν = c₀⁻¹ * (κ_a ν * c₀) := by field_simp [hc₀_pos.ne']
        _ ≤ c₀⁻¹ * (κ_a ν * rescaledPlanck ν 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB_ge hκ_nn)
            (inv_nonneg.mpr hc₀_pos.le)
  have hκ_pos_band : 0 < ∫ ν in ν_m..ν_M, κ_a ν := by
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc ν_m ν_M)] κ_a :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun ν hν ↦ hκ_nonneg ν (hsub_Ioi hν)
    rw [intervalIntegral.integral_of_le hν_lt.le,
      MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn hκ_int_band.1]
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hn_pos)
      (measure_mono fun ν hν ↦ ⟨hν.1.2.ne', hν.2⟩)
  refine tendsto_atTop_mono' _ ?_
    (tendsto_planckEmissionIntegral_atTop hνm_pos hν_lt hκ_int_band
      (fun ν hν ↦ hκ_nonneg ν (hνm_pos.trans_le hν.1)) hκ_pos_band)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [planckEmissionIntegral_apply, intervalIntegral.integral_of_le hν_lt.le,
    planckEmissionIoi_apply]
  exact setIntegral_mono_set (h_int T hT)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun ν hν ↦
      mul_nonneg (hκ_nonneg ν hν) (rescaledPlanck_nonneg ν T)) hsub_Ioi.eventuallySubset

/-- Existence and uniqueness of a nonnegative temperature solving `\eqref{getT}` on `(0, ∞)`. -/
theorem existsUnique_tempEqIoi {κ_a : ℝ → ℝ} {rhs : ℝ}
    (hκ_nonneg : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ κ_a ν)
    (hκ_pos : 0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < κ_a ν}))
    (h_int : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun ν ↦ κ_a ν * rescaledPlanck ν T) (Set.Ioi (0 : ℝ)))
    (hrhs : 0 ≤ rhs) :
    ∃! T : ℝ, 0 ≤ T ∧ planckEmissionIoi κ_a T = rhs := by
  have him := intermediate_value_Ici
    (continuousOn_planckEmissionIoi hκ_nonneg h_int)
    (tendsto_planckEmissionIoi_atTop hκ_nonneg hκ_pos h_int)
  rw [planckEmissionIoi_zero] at him
  obtain ⟨T, hT_mem, hT_eq⟩ := him (Set.mem_Ici.mpr hrhs)
  exact ⟨T, ⟨hT_mem, hT_eq⟩, fun T' ⟨hT'_mem, hT'_eq⟩ ↦
    (strictMonoOn_planckEmissionIoi hκ_nonneg hκ_pos h_int).injOn
      hT'_mem hT_mem (hT'_eq.trans hT_eq.symm)⟩

/-- Nonnegative temperature solver for `\eqref{getT}` on `(0, ∞)`, returning `0` when the
solution set is empty. -/
noncomputable def solveTempEqIoi (κ_a : ℝ → ℝ) (rhs : ℝ) : ℝ :=
  sInf {T : ℝ | 0 ≤ T ∧ planckEmissionIoi κ_a T = rhs}

/-- Definitional unfolding of `solveTempEqIoi`. -/
theorem solveTempEqIoi_def : solveTempEqIoi = fun κ_a rhs ↦
    sInf {T : ℝ | 0 ≤ T ∧ planckEmissionIoi κ_a T = rhs} := (rfl)

/-- Evaluation formula for `solveTempEqIoi`. -/
@[simp, grind =] theorem solveTempEqIoi_apply (κ_a : ℝ → ℝ) (rhs : ℝ) :
    solveTempEqIoi κ_a rhs =
      sInf {T : ℝ | 0 ≤ T ∧ planckEmissionIoi κ_a T = rhs} := (rfl)

/-- Nonnegativity of `solveTempEqIoi` everywhere. -/
theorem solveTempEqIoi_nonneg (κ_a : ℝ → ℝ) (rhs : ℝ) :
    0 ≤ solveTempEqIoi κ_a rhs := by
  rw [solveTempEqIoi_apply]; exact Real.sInf_nonneg fun _ h ↦ h.1

/-- Correctness of `solveTempEqIoi` under half-line integrability and positivity hypotheses. -/
theorem solveTempEqIoi_spec {κ_a : ℝ → ℝ} {rhs : ℝ}
    (hκ_nonneg : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ κ_a ν)
    (hκ_pos : 0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < κ_a ν}))
    (h_int : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun ν ↦ κ_a ν * rescaledPlanck ν T) (Set.Ioi (0 : ℝ)))
    (hrhs : 0 ≤ rhs) :
    0 ≤ solveTempEqIoi κ_a rhs ∧
      planckEmissionIoi κ_a (solveTempEqIoi κ_a rhs) = rhs :=
  sInf_of_existsUnique_nonneg (existsUnique_tempEqIoi hκ_nonneg hκ_pos h_int hrhs)

/-- Characterization of `solveTempEqIoi κ_a rhs = T` for `T ≥ 0`. -/
theorem solveTempEqIoi_eq_iff {κ_a : ℝ → ℝ} {rhs T : ℝ}
    (hκ_nonneg : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ κ_a ν)
    (hκ_pos : 0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < κ_a ν}))
    (h_int : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun ν ↦ κ_a ν * rescaledPlanck ν T) (Set.Ioi (0 : ℝ)))
    (hrhs : 0 ≤ rhs) (hT : 0 ≤ T) :
    solveTempEqIoi κ_a rhs = T ↔ planckEmissionIoi κ_a T = rhs := by
  have hspec := solveTempEqIoi_spec hκ_nonneg hκ_pos h_int hrhs
  exact ⟨fun h ↦ h ▸ hspec.2, fun heq ↦
    (strictMonoOn_planckEmissionIoi hκ_nonneg hκ_pos h_int).injOn
      hspec.1 hT (hspec.2.trans heq.symm)⟩

/-- Monotonicity of `solveTempEqIoi` with respect to the right-hand side. -/
theorem solveTempEqIoi_mono {κ_a : ℝ → ℝ} {rhs₁ rhs₂ : ℝ}
    (hκ_nonneg : ∀ ν ∈ Set.Ioi (0 : ℝ), 0 ≤ κ_a ν)
    (hκ_pos : 0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < κ_a ν}))
    (h_int : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun ν ↦ κ_a ν * rescaledPlanck ν T) (Set.Ioi (0 : ℝ)))
    (hrhs₁ : 0 ≤ rhs₁) (hle : rhs₁ ≤ rhs₂) :
    solveTempEqIoi κ_a rhs₁ ≤ solveTempEqIoi κ_a rhs₂ := by
  have hspec₁ := solveTempEqIoi_spec hκ_nonneg hκ_pos h_int hrhs₁
  have hspec₂ := solveTempEqIoi_spec hκ_nonneg hκ_pos h_int (hrhs₁.trans hle)
  by_contra! hlt
  linarith [strictMonoOn_planckEmissionIoi hκ_nonneg hκ_pos h_int hspec₂.1 hspec₁.1 hlt,
    hspec₁.2, hspec₂.2]

-- ## 2. Differentiation Under the Integral Sign and Newton Convergence

/-- Residual of the bounded-band temperature equation `\eqref{getT}`:
$F(T) = \int_{\nu_m}^{\nu_M} \kappa_a(\nu) B_\nu(T)\,d\nu - \mathrm{rhs}$. -/
noncomputable def tempEqResidual (κ_a : ℝ → ℝ) (ν_m ν_M rhs T : ℝ) : ℝ :=
  planckEmissionIntegral κ_a ν_m ν_M T - rhs

/-- Definitional unfolding of `tempEqResidual`. -/
theorem tempEqResidual_def : tempEqResidual = fun κ_a ν_m ν_M rhs T ↦
    planckEmissionIntegral κ_a ν_m ν_M T - rhs := (rfl)

/-- Evaluation formula for `tempEqResidual`. -/
@[simp, grind =] theorem tempEqResidual_apply (κ_a : ℝ → ℝ) (ν_m ν_M rhs T : ℝ) :
    tempEqResidual κ_a ν_m ν_M rhs T =
      planckEmissionIntegral κ_a ν_m ν_M T - rhs := (rfl)

/-- One step of Newton's method for solving `tempEqResidual κ_a ν_m ν_M rhs T = 0`. -/
noncomputable def tempNewtonStep (κ_a : ℝ → ℝ) (ν_m ν_M rhs T : ℝ) : ℝ :=
  T - tempEqResidual κ_a ν_m ν_M rhs T / deriv (planckEmissionIntegral κ_a ν_m ν_M) T

/-- Definitional unfolding of `tempNewtonStep`. -/
theorem tempNewtonStep_def : tempNewtonStep = fun κ_a ν_m ν_M rhs T ↦
    T - tempEqResidual κ_a ν_m ν_M rhs T /
      deriv (planckEmissionIntegral κ_a ν_m ν_M) T := (rfl)

/-- Evaluation formula for `tempNewtonStep`. -/
@[simp, grind =] theorem tempNewtonStep_apply (κ_a : ℝ → ℝ) (ν_m ν_M rhs T : ℝ) :
    tempNewtonStep κ_a ν_m ν_M rhs T =
      T - tempEqResidual κ_a ν_m ν_M rhs T /
        deriv (planckEmissionIntegral κ_a ν_m ν_M) T := (rfl)

private theorem continuousOn_deriv_rescaledPlanck {ν_m ν_M T_m T_M : ℝ}
    (hν : 0 < ν_m) (hT : 0 < T_m) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (rescaledPlanck p.1) p.2)
      (Set.Icc ν_m ν_M ×ˢ Set.Icc T_m T_M) := by
  refine ContinuousOn.congr (f := fun p : ℝ × ℝ ↦ p.1 ^ 4 * Real.exp (p.1 / p.2) /
      (p.2 ^ 2 * (Real.exp (p.1 / p.2) - 1) ^ 2)) ?_ fun p hp ↦
    deriv_rescaledPlanck_temp (hν.trans_le hp.1.1) (hT.trans_le hp.2.1)
  intro p hp
  have hp1 : 0 < p.1 := hν.trans_le hp.1.1
  have hp2 : 0 < p.2 := hT.trans_le hp.2.1
  have hden1 : Real.exp (p.1 / p.2) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hp1 hp2))).ne'
  have hnum : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 ^ 4 * Real.exp (q.1 / q.2)) p := by
    fun_prop (disch := exact hp2.ne')
  have hden : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 ^ 2 * (Real.exp (q.1 / q.2) - 1) ^ 2) p := by
    fun_prop (disch := exact hp2.ne')
  exact (hnum.div hden
    (mul_ne_zero (pow_ne_zero 2 hp2.ne') (pow_ne_zero 2 hden1))).continuousWithinAt

private theorem continuousOn_deriv_rescaledPlanck_freq {ν_m ν_M T : ℝ}
    (hνm : 0 < ν_m) (hT : 0 < T) :
    ContinuousOn (fun ν ↦ deriv (rescaledPlanck ν) T) (Set.Icc ν_m ν_M) :=
  (continuousOn_deriv_rescaledPlanck (T_M := T) hνm hT).comp
    (continuousOn_id.prodMk continuousOn_const) fun _ hν ↦ ⟨hν, le_rfl, le_rfl⟩

private theorem continuousOn_deriv2_rescaledPlanck_freq {ν_m ν_M T : ℝ}
    (hνm : 0 < ν_m) (hT : 0 < T) :
    ContinuousOn (fun ν ↦ deriv (deriv (rescaledPlanck ν)) T) (Set.Icc ν_m ν_M) :=
  (continuousOn_deriv2_rescaledPlanck (T_M := T) hνm hT).comp
    (continuousOn_id.prodMk continuousOn_const) fun _ hν ↦ ⟨hν, le_rfl, le_rfl⟩

/-- Differentiation under the integral sign for `planckEmissionIntegral` at `T > 0`. -/
theorem hasDerivAt_planckEmissionIntegral {κ_a : ℝ → ℝ} {ν_m ν_M T : ℝ}
    (hνm : 0 < ν_m) (hν : ν_m ≤ ν_M) (hκ_int : IntervalIntegrable κ_a volume ν_m ν_M)
    (hT : 0 < T) :
    HasDerivAt (planckEmissionIntegral κ_a ν_m ν_M)
      (∫ ν in ν_m..ν_M, κ_a ν * deriv (rescaledPlanck ν) T) T := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc ν_m ν_M)
  let s : Set ℝ := Set.Ioo (T / 2) (2 * T)
  have hT_half : 0 < T / 2 := by linarith
  have hs : s ∈ 𝓝 T := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_deriv_rescaledPlanck (ν_M := ν_M) (T_M := 2 * T) hνm hT_half)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Filter.Eventually.of_forall fun t ↦
      (intervalIntegrable_mul_rescaledPlanck hνm hν hκ_int t).1.aestronglyMeasurable)
    (intervalIntegrable_mul_rescaledPlanck hνm hν hκ_int T).1
    (hκ_int.1.aestronglyMeasurable.mul (((continuousOn_deriv_rescaledPlanck_freq hνm hT).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun ν hν_mem t ht ↦ by
      have hbd := hM₁ (ν, t) ⟨Set.Ioc_subset_Icc_self hν_mem, ⟨ht.1.le, ht.2.le⟩⟩
      rw [Real.norm_eq_abs] at hbd; rw [norm_mul, mul_comm (max M₁ 0)]
      exact mul_le_mul_of_nonneg_left (hbd.trans (le_max_left _ 0)) (norm_nonneg _))
    (hκ_int.1.norm.const_mul (max M₁ 0))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun ν hν_mem t ht ↦ by
      have hd := hasDerivAt_rescaledPlanck_temp (hνm.trans hν_mem.1) (hT_half.trans ht.1)
      rw [← deriv_rescaledPlanck_temp (hνm.trans hν_mem.1) (hT_half.trans ht.1)] at hd
      exact hd.const_mul (κ_a ν))).2
  have heq : (fun t ↦ ∫ ν, κ_a ν * rescaledPlanck ν t ∂μ) =
      planckEmissionIntegral κ_a ν_m ν_M := by
    ext t; rw [planckEmissionIntegral_apply, intervalIntegral.integral_of_le hν]
  rw [heq, ← intervalIntegral.integral_of_le hν] at hmain; exact hmain

/-- Exact formula for `deriv (planckEmissionIntegral κ_a ν_m ν_M) T` at `T > 0`. -/
theorem deriv_planckEmissionIntegral_eq {κ_a : ℝ → ℝ} {ν_m ν_M T : ℝ}
    (hνm : 0 < ν_m) (hν : ν_m ≤ ν_M) (hκ_int : IntervalIntegrable κ_a volume ν_m ν_M)
    (hT : 0 < T) :
    deriv (planckEmissionIntegral κ_a ν_m ν_M) T =
      ∫ ν in ν_m..ν_M, κ_a ν * deriv (rescaledPlanck ν) T :=
  (hasDerivAt_planckEmissionIntegral hνm hν hκ_int hT).deriv

/-- Strict positivity of `deriv (planckEmissionIntegral κ_a ν_m ν_M) T` for `T > 0`. -/
theorem deriv_planckEmissionIntegral_pos {κ_a : ℝ → ℝ} {ν_m ν_M T : ℝ}
    (hνm : 0 < ν_m) (hν : ν_m < ν_M)
    (hκ_int : IntervalIntegrable κ_a volume ν_m ν_M)
    (hκ_nonneg : ∀ ν ∈ Set.Icc ν_m ν_M, 0 ≤ κ_a ν)
    (hκ_pos : 0 < ∫ ν in ν_m..ν_M, κ_a ν) (hT : 0 < T) :
    0 < deriv (planckEmissionIntegral κ_a ν_m ν_M) T := by
  rw [deriv_planckEmissionIntegral_eq hνm hν.le hκ_int hT, intervalIntegral.integral_of_le hν.le]
  have h_ii : IntervalIntegrable (fun ν ↦ κ_a ν * deriv (rescaledPlanck ν) T) volume ν_m ν_M := by
    refine hκ_int.mul_continuousOn ?_
    rw [Set.uIcc_of_le hν.le]; exact continuousOn_deriv_rescaledPlanck_freq hνm hT
  have hnn_κ : 0 ≤ᵐ[volume.restrict (Set.Ioc ν_m ν_M)] κ_a :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun ν hν_mem ↦
      hκ_nonneg ν (Set.Ioc_subset_Icc_self hν_mem)
  have hnn_d : 0 ≤ᵐ[volume.restrict (Set.Ioc ν_m ν_M)]
      (fun ν ↦ κ_a ν * deriv (rescaledPlanck ν) T) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun ν hν_mem ↦
      mul_nonneg (hκ_nonneg ν (Set.Ioc_subset_Icc_self hν_mem))
        (deriv_rescaledPlanck_temp_pos (hνm.trans hν_mem.1) hT).le
  rw [intervalIntegral.integral_of_le hν.le,
    MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn_κ hκ_int.1] at hκ_pos
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn_d h_ii.1]
  have hsupp : Function.support (fun ν ↦ κ_a ν * deriv (rescaledPlanck ν) T) ∩ Set.Ioc ν_m ν_M =
      Function.support κ_a ∩ Set.Ioc ν_m ν_M := by
    ext ν; simp only [Function.mem_support, Set.mem_inter_iff, mul_ne_zero_iff]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1, (deriv_rescaledPlanck_temp_pos (hνm.trans h2.1) hT).ne'⟩, h2⟩⟩
  rwa [hsupp]

/-- Second-order differentiation under the integral sign for `planckEmissionIntegral` at
`T > 0`. -/
theorem hasDerivAt_deriv_planckEmissionIntegral {κ_a : ℝ → ℝ} {ν_m ν_M T : ℝ}
    (hνm : 0 < ν_m) (hν : ν_m ≤ ν_M) (hκ_int : IntervalIntegrable κ_a volume ν_m ν_M)
    (hT : 0 < T) :
    HasDerivAt (deriv (planckEmissionIntegral κ_a ν_m ν_M))
      (∫ ν in ν_m..ν_M, κ_a ν * deriv (deriv (rescaledPlanck ν)) T) T := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc ν_m ν_M)
  let s : Set ℝ := Set.Ioo (T / 2) (2 * T)
  have hT_half : 0 < T / 2 := by linarith
  have hs : s ∈ 𝓝 T := Ioo_mem_nhds (by linarith) (by linarith)
  have hIoi : Set.Ioi (0 : ℝ) ∈ 𝓝 T := isOpen_Ioi.mem_nhds hT
  obtain ⟨M₂, hM₂⟩ := exists_bound_deriv2_rescaledPlanck (ν_M := ν_M) (T_M := 2 * T) hνm hT_half
  have hF_meas : ∀ᶠ t in 𝓝 T,
      AEStronglyMeasurable (fun ν ↦ κ_a ν * deriv (rescaledPlanck ν) t) μ := by
    filter_upwards [hIoi] with t ht
    refine (hκ_int.mul_continuousOn ?_).1.aestronglyMeasurable
    rw [Set.uIcc_of_le hν]; exact continuousOn_deriv_rescaledPlanck_freq hνm ht
  have hF_int : Integrable (fun ν ↦ κ_a ν * deriv (rescaledPlanck ν) T) μ := by
    refine (hκ_int.mul_continuousOn ?_).1
    rw [Set.uIcc_of_le hν]; exact continuousOn_deriv_rescaledPlanck_freq hνm hT
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    (hκ_int.1.aestronglyMeasurable.mul (((continuousOn_deriv2_rescaledPlanck_freq hνm hT).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun ν hν_mem t ht ↦ by
      have hbd := hM₂ ν (Set.Ioc_subset_Icc_self hν_mem) t ⟨ht.1.le, ht.2.le⟩
      rw [norm_mul, mul_comm (max M₂ 0)]
      exact mul_le_mul_of_nonneg_left (hbd.trans (le_max_left _ 0)) (norm_nonneg _))
    (hκ_int.1.norm.const_mul (max M₂ 0))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun ν hν_mem t ht ↦ by
      have hd := hasDerivAt_deriv_rescaledPlanck_temp (hνm.trans hν_mem.1) (hT_half.trans ht.1)
      rw [← deriv2_rescaledPlanck_eq (hνm.trans hν_mem.1) (hT_half.trans ht.1)] at hd
      exact hd.const_mul (κ_a ν))).2
  have heq : deriv (planckEmissionIntegral κ_a ν_m ν_M) =ᶠ[𝓝 T]
      fun t ↦ ∫ ν, κ_a ν * deriv (rescaledPlanck ν) t ∂μ := by
    filter_upwards [hIoi] with t ht
    rw [deriv_planckEmissionIntegral_eq hνm hν hκ_int ht, intervalIntegral.integral_of_le hν]
  rw [← intervalIntegral.integral_of_le hν] at hmain
  exact hmain.congr_of_eventuallyEq heq

/-- Exact formula for `deriv (deriv (planckEmissionIntegral κ_a ν_m ν_M)) T` at `T > 0`. -/
theorem deriv2_planckEmissionIntegral_eq {κ_a : ℝ → ℝ} {ν_m ν_M T : ℝ}
    (hνm : 0 < ν_m) (hν : ν_m ≤ ν_M) (hκ_int : IntervalIntegrable κ_a volume ν_m ν_M)
    (hT : 0 < T) :
    deriv (deriv (planckEmissionIntegral κ_a ν_m ν_M)) T =
      ∫ ν in ν_m..ν_M, κ_a ν * deriv (deriv (rescaledPlanck ν)) T :=
  (hasDerivAt_deriv_planckEmissionIntegral hνm hν hκ_int hT).deriv

/-- Uniform bound on `|deriv (deriv (planckEmissionIntegral κ_a ν_m ν_M)) T|` over `[T_m, T_M]`.
-/
theorem exists_bound_deriv2_planckEmissionIntegral {κ_a : ℝ → ℝ}
    {ν_m ν_M T_m T_M : ℝ} (hνm : 0 < ν_m) (hν : ν_m ≤ ν_M) (hTm : 0 < T_m)
    (hκ_int : IntervalIntegrable κ_a volume ν_m ν_M) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T ∈ Set.Icc T_m T_M,
      |deriv (deriv (planckEmissionIntegral κ_a ν_m ν_M)) T| ≤ M := by
  obtain ⟨M₂, hM₂⟩ := exists_bound_deriv2_rescaledPlanck (ν_M := ν_M) (T_M := T_M) hνm hTm
  refine ⟨max M₂ 0 * ∫ ν in Set.Ioc ν_m ν_M, |κ_a ν|,
    mul_nonneg (le_max_right _ _) (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _),
    fun T hT ↦ ?_⟩
  rw [deriv2_planckEmissionIntegral_eq hνm hν hκ_int (hTm.trans_le hT.1),
    intervalIntegral.integral_of_le hν, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint_ii : IntervalIntegrable (fun ν ↦ κ_a ν * deriv (deriv (rescaledPlanck ν)) T)
      volume ν_m ν_M := by
    refine hκ_int.mul_continuousOn ?_
    rw [Set.uIcc_of_le hν]
    exact continuousOn_deriv2_rescaledPlanck_freq hνm (hTm.trans_le hT.1)
  have hmono : (∫ ν, ‖κ_a ν * deriv (deriv (rescaledPlanck ν)) T‖ ∂
      (volume.restrict (Set.Ioc ν_m ν_M))) ≤
      ∫ ν, max M₂ 0 * ‖κ_a ν‖ ∂(volume.restrict (Set.Ioc ν_m ν_M)) := by
    refine integral_mono_ae hint_ii.1.norm (hκ_int.1.norm.const_mul (max M₂ 0)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun ν hν_mem ↦ ?_
    dsimp only; rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm (max M₂ 0)]
    exact mul_le_mul_of_nonneg_left
      ((hM₂ ν (Set.Ioc_subset_Icc_self hν_mem) T hT).trans (le_max_left _ 0)) (abs_nonneg _)
  simpa [Real.norm_eq_abs, MeasureTheory.integral_const_mul] using hmono

/-- Positive lower bound for `deriv (planckEmissionIntegral κ_a ν_m ν_M)` on `[T_m, T_M]`. -/
theorem exists_pos_lower_bound_deriv_planckEmissionIntegral {κ_a : ℝ → ℝ}
    {ν_m ν_M T_m T_M : ℝ} (hνm : 0 < ν_m) (hν : ν_m < ν_M) (hTm : 0 < T_m)
    (hTmM : T_m ≤ T_M) (hκ_int : IntervalIntegrable κ_a volume ν_m ν_M)
    (hκ_nonneg : ∀ ν ∈ Set.Icc ν_m ν_M, 0 ≤ κ_a ν)
    (hκ_pos : 0 < ∫ ν in ν_m..ν_M, κ_a ν) :
    ∃ m : ℝ, 0 < m ∧ ∀ T ∈ Set.Icc T_m T_M,
      m ≤ deriv (planckEmissionIntegral κ_a ν_m ν_M) T := by
  have hcont : ContinuousOn (deriv (planckEmissionIntegral κ_a ν_m ν_M)) (Set.Icc T_m T_M) :=
    fun T hT ↦ (hasDerivAt_deriv_planckEmissionIntegral hνm hν.le hκ_int
      (hTm.trans_le hT.1)).continuousAt.continuousWithinAt
  obtain ⟨T_min, hT_min_mem, hT_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨T_m, Set.left_mem_Icc.mpr hTmM⟩ hcont
  refine ⟨deriv (planckEmissionIntegral κ_a ν_m ν_M) T_min,
    deriv_planckEmissionIntegral_pos hνm hν hκ_int hκ_nonneg hκ_pos
      (hTm.trans_le hT_min_mem.1), fun T hT ↦ hT_min hT⟩

private theorem newton_quadratic_convergence_1d {F : ℝ → ℝ} {T_m T_M TStar m M : ℝ}
    (hTm : T_m < TStar) (hTM : TStar < T_M) (hm : 0 < m) (hM : 0 ≤ M) (hroot : F TStar = 0)
    (hF : ∀ T ∈ Set.Ioo T_m T_M, HasDerivAt F (deriv F T) T)
    (hF' : ∀ T ∈ Set.Ioo T_m T_M, HasDerivAt (deriv F) (deriv (deriv F) T) T)
    (hF'_lo : ∀ T ∈ Set.Ioo T_m T_M, m ≤ deriv F T)
    (hF''_hi : ∀ T ∈ Set.Ioo T_m T_M, |deriv (deriv F) T| ≤ M) :
    let step := fun T ↦ T - F T / deriv F T
    ∃ δ > 0, ∃ C ≥ 0, ∀ T₀ : ℝ, |T₀ - TStar| < δ →
      (∀ n : ℕ, step^[n] T₀ ∈ Set.Ioo T_m T_M) ∧
      (∀ n : ℕ, |step^[n + 1] T₀ - TStar| ≤ C * |step^[n] T₀ - TStar| ^ 2) ∧
      Tendsto (fun n ↦ step^[n] T₀) atTop (𝓝 TStar) := by
  intro step
  let C : ℝ := M / (2 * m)
  have hC : 0 ≤ C := div_nonneg hM (by linarith)
  have hone_step : ∀ T ∈ Set.Ioo T_m T_M, |step T - TStar| ≤ C * |T - TStar| ^ 2 := by
    intro T hT
    rcases eq_or_ne T TStar with rfl | hne
    · simp [step, hroot]
    · let u : ℝ → ℝ := fun t ↦ F TStar - F t - deriv F t * (TStar - t)
      let v : ℝ → ℝ := fun t ↦ (TStar - t) ^ 2
      have hderiv_u : ∀ t ∈ Set.Ioo T_m T_M,
          HasDerivAt u (-deriv (deriv F) t * (TStar - t)) t := fun t ht ↦
        (((hasDerivAt_const t (F TStar)).sub (hF t ht)).sub
          ((hF' t ht).mul ((hasDerivAt_const t TStar).sub (hasDerivAt_id t)))).congr_deriv
          (by simp only [Pi.sub_apply, id_eq]; ring)
      have hderiv_v : ∀ t : ℝ, HasDerivAt v (-2 * (TStar - t)) t := fun t ↦
        (((hasDerivAt_const t TStar).sub (hasDerivAt_id t)).pow 2).congr_deriv
          (by simp only [Pi.sub_apply, id_eq]; ring)
      let a := min T TStar; let b := max T TStar
      have hsub : Set.Icc a b ⊆ Set.Ioo T_m T_M := fun t ht ↦
        ⟨lt_of_lt_of_le (lt_min hT.1 hTm) ht.1, lt_of_le_of_lt ht.2 (max_lt hT.2 hTM)⟩
      obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope u _ (min_lt_max.mpr hne)
        (fun t ht ↦ (hderiv_u t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ hderiv_u t (hsub (Set.Ioo_subset_Icc_self ht)))
        v _ (fun t _ ↦ (hderiv_v t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv_v t)
      have hξ_ne : TStar - ξ ≠ 0 := by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : b = TStar := max_eq_right hlt.le; linarith [hξ.2]
        · have : a = TStar := min_eq_right hlt.le; linarith [hξ.1]
      have huT_eq : 2 * u T = deriv (deriv F) ξ * (TStar - T) ^ 2 := by
        have hv_eq : v TStar = 0 := by dsimp [v]; ring
        have hu_eq : u TStar = 0 := by dsimp [u]; ring
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le, hv_eq, hu_eq] at hratio
          exact mul_right_cancel₀ hξ_ne (by dsimp [v] at hratio; linarith)
        · rw [min_eq_right hlt.le, max_eq_left hlt.le, hv_eq, hu_eq] at hratio
          exact mul_right_cancel₀ hξ_ne (by dsimp [v] at hratio; linarith)
      have hd_pos : 0 < deriv F T := hm.trans_le (hF'_lo T hT)
      have hstep_sub : step T - TStar = u T / deriv F T := by
        dsimp [step, u]; rw [hroot]; field_simp [hd_pos.ne']; ring
      have hdd_bd := hF''_hi ξ (hsub (Set.Ioo_subset_Icc_self hξ))
      have huT_bd : |u T| ≤ M * |T - TStar| ^ 2 / 2 := by
        have h1 : 2 * |u T| = |deriv (deriv F) ξ| * (TStar - T) ^ 2 := by
          rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul, huT_eq, abs_mul,
            abs_of_nonneg (sq_nonneg (TStar - T))]
        rw [← sq_abs (TStar - T), abs_sub_comm TStar T] at h1
        linarith [h1.le.trans (mul_le_mul_of_nonneg_right hdd_bd (sq_nonneg _))]
      rw [hstep_sub, abs_div, abs_of_pos hd_pos]
      exact (div_le_div₀ (by positivity) huT_bd hm (hF'_lo T hT)).trans_eq (by dsimp [C]; ring)
  let δ : ℝ := min (min (TStar - T_m) (T_M - TStar)) (1 / (2 * (C + 1)))
  have hδ_pos : 0 < δ := lt_min (lt_min (sub_pos.mpr hTm) (sub_pos.mpr hTM)) (by positivity)
  have hCδ : C * δ ≤ 1 / 2 := by
    calc
      C * δ ≤ C * (1 / (2 * (C + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC
      _ ≤ (C + 1) * (1 / (2 * (C + 1))) := by gcongr; linarith
      _ = 1 / 2 := by field_simp [show C + 1 ≠ 0 by linarith]
  have hmem_of_lt : ∀ {T : ℝ}, |T - TStar| < δ → T ∈ Set.Ioo T_m T_M := fun hT ↦ by
    have h1 : δ ≤ TStar - T_m := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δ ≤ T_M - TStar := (min_le_left _ _).trans (min_le_right _ _)
    have h3 := abs_sub_lt_iff.mp hT
    exact ⟨by linarith, by linarith⟩
  refine ⟨δ, hδ_pos, C, hC, fun T₀ hT₀ ↦ ?_⟩
  have hdecay : ∀ n : ℕ, |step^[n] T₀ - TStar| ≤ (1 / 2 : ℝ) ^ n * |T₀ - TStar| := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have h_in : |step^[n] T₀ - TStar| < δ := ih.trans_lt (lt_of_le_of_lt
        (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))) hT₀)
      rw [Function.iterate_succ_apply']
      calc
        |step (step^[n] T₀) - TStar| ≤ C * |step^[n] T₀ - TStar| ^ 2 :=
          hone_step _ (hmem_of_lt h_in)
        _ = (C * |step^[n] T₀ - TStar|) * |step^[n] T₀ - TStar| := by ring
        _ ≤ (1 / 2) * |step^[n] T₀ - TStar| := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left h_in.le hC).trans hCδ) (abs_nonneg _)
        _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ n * |T₀ - TStar|) := by gcongr
        _ = (1 / 2 : ℝ) ^ (n + 1) * |T₀ - TStar| := by rw [pow_succ']; ring
  have hmem_all : ∀ n : ℕ, step^[n] T₀ ∈ Set.Ioo T_m T_M := fun n ↦ hmem_of_lt <|
    (hdecay n).trans_lt (lt_of_le_of_lt
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))) hT₀)
  refine ⟨hmem_all, fun n ↦ ?_, ?_⟩
  · rw [Function.iterate_succ_apply']; exact hone_step (step^[n] T₀) (hmem_all n)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * |T₀ - TStar|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const |T₀ - TStar|
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [Real.norm_eq_abs] using hdecay n) ht0

/-- Local quadratic convergence of Newton's method for the bounded-band temperature equation
`\eqref{getT}` (`NotesVRRTE3.tex:985`). -/
theorem tempNewton_quadratic_convergence {κ_a : ℝ → ℝ}
    {ν_m ν_M rhs T_m T_M TStar : ℝ}
    (hνm : 0 < ν_m) (hν : ν_m < ν_M) (hTm : 0 < T_m)
    (hκ_int : IntervalIntegrable κ_a volume ν_m ν_M)
    (hκ_nonneg : ∀ ν ∈ Set.Icc ν_m ν_M, 0 ≤ κ_a ν)
    (hκ_pos : 0 < ∫ ν in ν_m..ν_M, κ_a ν)
    (hTStar_mem : TStar ∈ Set.Ioo T_m T_M)
    (hTStar_sol : tempEqResidual κ_a ν_m ν_M rhs TStar = 0) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ T₀ : ℝ, |T₀ - TStar| < δ →
      (∀ n : ℕ, (tempNewtonStep κ_a ν_m ν_M rhs)^[n] T₀ ∈ Set.Ioo T_m T_M) ∧
      (∀ n : ℕ,
        |(tempNewtonStep κ_a ν_m ν_M rhs)^[n + 1] T₀ - TStar| ≤
          C * |(tempNewtonStep κ_a ν_m ν_M rhs)^[n] T₀ - TStar| ^ 2) ∧
      Tendsto (fun n ↦ (tempNewtonStep κ_a ν_m ν_M rhs)^[n] T₀) atTop (𝓝 TStar) := by
  have hTmM : T_m ≤ T_M := (hTStar_mem.1.trans hTStar_mem.2).le
  obtain ⟨m, hm_pos, hm⟩ := exists_pos_lower_bound_deriv_planckEmissionIntegral
    hνm hν hTm hTmM hκ_int hκ_nonneg hκ_pos
  obtain ⟨M, hM_nonneg, hM⟩ := exists_bound_deriv2_planckEmissionIntegral
    hνm hν.le hTm hκ_int (T_M := T_M)
  have hderiv_eq : deriv (tempEqResidual κ_a ν_m ν_M rhs) =
      deriv (planckEmissionIntegral κ_a ν_m ν_M) := by
    ext T; change deriv (fun t ↦ planckEmissionIntegral κ_a ν_m ν_M t - rhs) T = _
    exact deriv_sub_const rhs
  have hF : ∀ T ∈ Set.Ioo T_m T_M, HasDerivAt (tempEqResidual κ_a ν_m ν_M rhs)
      (deriv (tempEqResidual κ_a ν_m ν_M rhs) T) T := fun T hT ↦ by
    have hd := (hasDerivAt_planckEmissionIntegral hνm hν.le hκ_int (hTm.trans hT.1)).sub_const rhs
    rwa [← deriv_planckEmissionIntegral_eq hνm hν.le hκ_int (hTm.trans hT.1), ← hderiv_eq] at hd
  have hF' : ∀ T ∈ Set.Ioo T_m T_M, HasDerivAt (deriv (tempEqResidual κ_a ν_m ν_M rhs))
      (deriv (deriv (tempEqResidual κ_a ν_m ν_M rhs)) T) T := fun T hT ↦ by
    rw [hderiv_eq]
    have hd := hasDerivAt_deriv_planckEmissionIntegral hνm hν.le hκ_int (hTm.trans hT.1)
    rwa [← deriv2_planckEmissionIntegral_eq hνm hν.le hκ_int (hTm.trans hT.1)] at hd
  have hstep_eq : (fun T ↦ T - tempEqResidual κ_a ν_m ν_M rhs T /
      deriv (tempEqResidual κ_a ν_m ν_M rhs) T) = tempNewtonStep κ_a ν_m ν_M rhs := by
    ext T; rw [tempNewtonStep_apply, hderiv_eq]
  have hconv := newton_quadratic_convergence_1d hTStar_mem.1 hTStar_mem.2 hm_pos hM_nonneg
    hTStar_sol hF hF' (fun T hT ↦ by rw [hderiv_eq]; exact hm T (Set.Ioo_subset_Icc_self hT))
    (fun T hT ↦ by rw [hderiv_eq]; exact hM T (Set.Ioo_subset_Icc_self hT))
  rwa [hstep_eq] at hconv

-- ## 3. Section 10 Physical Setups and Non-Vacuity Witnesses

/-- Piecewise-constant refractive index profile $n(z) = 1 + \varepsilon \mathbf{1}_{z > Y}$
(`NotesVRRTE3.tex:1104`). -/
noncomputable def stepRefractiveIndex (ε Y z : ℝ) : ℝ := 1 + if Y < z then ε else 0

/-- Definitional unfolding of `stepRefractiveIndex`. -/
theorem stepRefractiveIndex_def : stepRefractiveIndex = fun ε Y z ↦
    1 + if Y < z then ε else 0 := (rfl)

/-- Evaluation formula for `stepRefractiveIndex`. -/
@[simp, grind =] theorem stepRefractiveIndex_apply (ε Y z : ℝ) :
    stepRefractiveIndex ε Y z = 1 + if Y < z then ε else 0 := (rfl)

/-- Strict positivity of `stepRefractiveIndex` when `-1 < ε`. -/
theorem stepRefractiveIndex_pos {ε : ℝ} (hε : -1 < ε) (Y z : ℝ) :
    0 < stepRefractiveIndex ε Y z := by
  rw [stepRefractiveIndex_apply]; split_ifs <;> linarith

/-- Strict positivity of the atmospheric refractive index (`ε = -0.01`). -/
theorem stepRefractiveIndex_atmos_pos (Y z : ℝ) : 0 < stepRefractiveIndex (-0.01) Y z :=
  stepRefractiveIndex_pos (by norm_num) Y z

/-- Strict positivity of the ocean-atmosphere refractive index (`ε = -0.3`). -/
theorem stepRefractiveIndex_ocean_pos (Y z : ℝ) : 0 < stepRefractiveIndex (-0.3) Y z :=
  stepRefractiveIndex_pos (by norm_num) Y z

/-- Piecewise-constant density profile `ρ(z)` across an interface `Y` (`NotesVRRTE3.tex:1099`). -/
noncomputable def stepDensity (ρ₁ ρ₂ Y z : ℝ) : ℝ := if z ≤ Y then ρ₁ else ρ₂

/-- Definitional unfolding of `stepDensity`. -/
theorem stepDensity_def : stepDensity = fun ρ₁ ρ₂ Y z ↦ if z ≤ Y then ρ₁ else ρ₂ := (rfl)

/-- Evaluation formula for `stepDensity`. -/
@[simp, grind =] theorem stepDensity_apply (ρ₁ ρ₂ Y z : ℝ) :
    stepDensity ρ₁ ρ₂ Y z = if z ≤ Y then ρ₁ else ρ₂ := (rfl)

/-- Strict positivity of `stepDensity` for positive layer densities. -/
theorem stepDensity_pos {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂) (Y z : ℝ) :
    0 < stepDensity ρ₁ ρ₂ Y z := by
  rw [stepDensity_apply]; split_ifs <;> assumption

/-- Strict positivity of the Case 3 ocean-atmosphere density (`ρ₁ = 10`, `ρ₂ = 1/10`). -/
theorem stepDensity_case3_pos (Y z : ℝ) : 0 < stepDensity 10 (1 / 10) Y z :=
  stepDensity_pos (by norm_num) (by norm_num) Y z

/-- CO₂-modified absorption factor $\overline{\kappa}^1_\nu = \min(1.2, 1.8\,\overline{\kappa})$
on $[\frac{3}{18}, \frac{3}{14}] \cup [\frac{3}{5}, \frac{3}{2}]$ (`NotesVRRTE3.tex:1076-1079`).
-/
noncomputable def co2ModifiedKappa (κbar ν : ℝ) : ℝ :=
  if ν ∈ Set.Icc (3 / 18 : ℝ) (3 / 14) ∨ ν ∈ Set.Icc (3 / 5 : ℝ) (3 / 2) then
    min (1.2 : ℝ) (1.8 * κbar)
  else κbar

/-- Definitional unfolding of `co2ModifiedKappa`. -/
theorem co2ModifiedKappa_def : co2ModifiedKappa = fun κbar ν ↦
    if ν ∈ Set.Icc (3 / 18 : ℝ) (3 / 14) ∨ ν ∈ Set.Icc (3 / 5 : ℝ) (3 / 2) then
      min (1.2 : ℝ) (1.8 * κbar)
    else κbar := (rfl)

/-- Evaluation formula for `co2ModifiedKappa`. -/
@[simp, grind =] theorem co2ModifiedKappa_apply (κbar ν : ℝ) :
    co2ModifiedKappa κbar ν =
      if ν ∈ Set.Icc (3 / 18 : ℝ) (3 / 14) ∨ ν ∈ Set.Icc (3 / 5 : ℝ) (3 / 2) then
        min (1.2 : ℝ) (1.8 * κbar)
      else κbar := (rfl)

/-- Adding CO₂ does not decrease `κbar` when `0 ≤ κbar ≤ 1.2`. -/
theorem co2ModifiedKappa_ge_of_le {κbar : ℝ} (h0 : 0 ≤ κbar) (hle : κbar ≤ 1.2) (ν : ℝ) :
    κbar ≤ co2ModifiedKappa κbar ν := by
  rw [co2ModifiedKappa_apply]
  split_ifs
  · exact le_min hle (by linarith)
  · exact le_rfl

/-- Strict positivity of `co2ModifiedKappa` when `0 < κbar`. -/
theorem co2ModifiedKappa_pos {κbar : ℝ} (h0 : 0 < κbar) (ν : ℝ) :
    0 < co2ModifiedKappa κbar ν := by
  rw [co2ModifiedKappa_apply]
  split_ifs
  · exact lt_min (by norm_num) (by linarith)
  · exact h0

/-- Upper bound for `co2ModifiedKappa` when `0 ≤ κbar`. -/
theorem co2ModifiedKappa_le {κbar : ℝ} (_h0 : 0 ≤ κbar) (ν : ℝ) :
    co2ModifiedKappa κbar ν ≤ max 1.2 κbar := by
  rw [co2ModifiedKappa_apply]; split_ifs
  · exact (min_le_left _ _).trans (le_max_left _ _)
  · exact le_max_right _ _

/-- Bounds for the Section 10 constant baseline `κbar = 0.5`: `0.5 ≤ κ̄¹ ≤ 1.2`. -/
theorem co2ModifiedKappa_half_mem_Icc (ν : ℝ) :
    co2ModifiedKappa 0.5 ν ∈ Set.Icc (0.5 : ℝ) 1.2 :=
  ⟨co2ModifiedKappa_ge_of_le (by norm_num) (by norm_num) ν,
    (co2ModifiedKappa_le (by norm_num) ν).trans_eq (by norm_num)⟩

/-- Scattering albedo $a_s(z,\nu) = a_1 \mathbf{1}_{z \in (z_1, z_2)} +
a_2 \mathbf{1}_{z > z_2}\mathbf{1}_{\nu \in (\nu_1, \nu_2)}(\nu / \nu_2)^4$
(`NotesVRRTE3.tex:1106`). -/
noncomputable def paperScatteringAlbedo (a₁ a₂ z₁ z₂ ν₁ ν₂ z ν : ℝ) : ℝ :=
  (if z ∈ Set.Ioo z₁ z₂ then a₁ else 0) +
    if z₂ < z ∧ ν ∈ Set.Ioo ν₁ ν₂ then a₂ * (ν / ν₂) ^ 4 else 0

/-- Definitional unfolding of `paperScatteringAlbedo`. -/
theorem paperScatteringAlbedo_def : paperScatteringAlbedo = fun a₁ a₂ z₁ z₂ ν₁ ν₂ z ν ↦
    (if z ∈ Set.Ioo z₁ z₂ then a₁ else 0) +
      if z₂ < z ∧ ν ∈ Set.Ioo ν₁ ν₂ then a₂ * (ν / ν₂) ^ 4 else 0 := (rfl)

/-- Evaluation formula for `paperScatteringAlbedo`. -/
@[simp, grind =] theorem paperScatteringAlbedo_apply (a₁ a₂ z₁ z₂ ν₁ ν₂ z ν : ℝ) :
    paperScatteringAlbedo a₁ a₂ z₁ z₂ ν₁ ν₂ z ν =
      (if z ∈ Set.Ioo z₁ z₂ then a₁ else 0) +
        if z₂ < z ∧ ν ∈ Set.Ioo ν₁ ν₂ then a₂ * (ν / ν₂) ^ 4 else 0 := (rfl)

/-- Physical range `[0, 1)` for `paperScatteringAlbedo` when layers do not overlap (`z₁ ≤ z₂`)
and `a₁, a₂ ∈ [0, 1)`, `0 ≤ ν₁`, `0 < ν₂`. -/
theorem paperScatteringAlbedo_mem_Ico {a₁ a₂ z₁ z₂ ν₁ ν₂ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁1 : a₁ < 1) (ha₂0 : 0 ≤ a₂) (ha₂1 : a₂ < 1)
    (_hz : z₁ ≤ z₂) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 < ν₂) (z ν : ℝ) :
    paperScatteringAlbedo a₁ a₂ z₁ z₂ ν₁ ν₂ z ν ∈ Set.Ico 0 1 := by
  rw [paperScatteringAlbedo_apply]
  split_ifs with h1 h2 h2
  · exact absurd (h1.2.trans h2.1) (lt_irrefl z)
  · simp only [add_zero, Set.mem_Ico]; exact ⟨ha₁0, ha₁1⟩
  · have hratio0 : 0 ≤ ν / ν₂ := div_nonneg (hν₁.trans h2.2.1.le) hν₂.le
    have hpow1 : (ν / ν₂) ^ 4 ≤ 1 := pow_le_one₀ hratio0 ((div_le_one hν₂).mpr h2.2.2.le)
    simp only [zero_add, Set.mem_Ico]
    exact ⟨mul_nonneg ha₂0 (pow_nonneg hratio0 4),
      (mul_le_of_le_one_right ha₂0 hpow1).trans_lt ha₂1⟩
  · simp only [add_zero, Set.mem_Ico]; exact ⟨le_rfl, zero_lt_one⟩

/-- Physical range `[0, 1)` for the concrete Section 10 scattering albedo (`a₁ = 0.7`,
`a₂ = 0.3`, `z₁ = 0.4`, `z₂ = 0.8`, `ν₁ = 0.6`, `ν₂ = 1.5`). -/
theorem paperScatteringAlbedo_paper_mem_Ico (z ν : ℝ) :
    paperScatteringAlbedo 0.7 0.3 0.4 0.8 0.6 1.5 z ν ∈ Set.Ico 0 1 :=
  paperScatteringAlbedo_mem_Ico (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) z ν

/-- Section 10 Case 1 boundary data `(I(0, μ), I(Z, -μ))` for visible sunlight entering at `z = Z`
(`c_S = 2e-5`, `T_S = 5700/4798`, `NotesVRRTE3.tex:1089, 1108`). -/
noncomputable def case1Boundary (ν μ : ℝ) : ℝ × ℝ :=
  (0, (2e-5 : ℝ) * rescaledPlanck ν (5700 / 4798) * μ)

/-- Definitional unfolding of `case1Boundary`. -/
theorem case1Boundary_def : case1Boundary = fun ν μ ↦
    (0, (2e-5 : ℝ) * rescaledPlanck ν (5700 / 4798) * μ) := (rfl)

/-- Evaluation formula for `case1Boundary`. -/
@[simp, grind =] theorem case1Boundary_apply (ν μ : ℝ) :
    case1Boundary ν μ = (0, (2e-5 : ℝ) * rescaledPlanck ν (5700 / 4798) * μ) := (rfl)

/-- Section 10 Case 2 boundary data `(I(0, μ), I(Z, -μ))` for Earth infrared emission at `z = 0`
(`c_E = 2.5`, `T_E = 300/4798`, `NotesVRRTE3.tex:1094, 1108`). -/
noncomputable def case2Boundary (ν μ : ℝ) : ℝ × ℝ :=
  ((2.5 : ℝ) * rescaledPlanck ν (300 / 4798) * μ, 0)

/-- Definitional unfolding of `case2Boundary`. -/
theorem case2Boundary_def : case2Boundary = fun ν μ ↦
    ((2.5 : ℝ) * rescaledPlanck ν (300 / 4798) * μ, 0) := (rfl)

/-- Evaluation formula for `case2Boundary`. -/
@[simp, grind =] theorem case2Boundary_apply (ν μ : ℝ) :
    case2Boundary ν μ = ((2.5 : ℝ) * rescaledPlanck ν (300 / 4798) * μ, 0) := (rfl)

/-- Nonnegativity of `case1Boundary` for `μ ≥ 0`. -/
theorem case1Boundary_nonneg (ν : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    0 ≤ (case1Boundary ν μ).1 ∧ 0 ≤ (case1Boundary ν μ).2 := by
  rw [case1Boundary_apply]
  exact ⟨le_rfl, mul_nonneg (mul_nonneg (by norm_num) (rescaledPlanck_nonneg _ _)) hμ⟩

/-- Strict positivity of the top solar inflow in `case1Boundary` for `ν, μ > 0`. -/
theorem case1Boundary_snd_pos {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) :
    0 < (case1Boundary ν μ).2 := by
  rw [case1Boundary_apply]
  exact mul_pos (mul_pos (by norm_num) (rescaledPlanck_pos hν (by norm_num))) hμ

/-- Nonnegativity of `case2Boundary` for `μ ≥ 0`. -/
theorem case2Boundary_nonneg (ν : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    0 ≤ (case2Boundary ν μ).1 ∧ 0 ≤ (case2Boundary ν μ).2 := by
  rw [case2Boundary_apply]
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) (rescaledPlanck_nonneg _ _)) hμ, le_rfl⟩

/-- Strict positivity of the bottom Earth inflow in `case2Boundary` for `ν, μ > 0`. -/
theorem case2Boundary_fst_pos {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) :
    0 < (case2Boundary ν μ).1 := by
  rw [case2Boundary_apply]
  exact mul_pos (mul_pos (by norm_num) (rescaledPlanck_pos hν (by norm_num))) hμ

private theorem measurable_paperAbsorption (ρ z : ℝ) :
    Measurable fun ν : ℝ ↦
      absorptionCoeff (ρ * co2ModifiedKappa 0.5 ν)
        (paperScatteringAlbedo 0.7 0.3 0.4 0.8 0.6 1.5 z ν) := by
  have hm1 : Measurable fun ν : ℝ ↦ co2ModifiedKappa 0.5 ν := by
    simp only [co2ModifiedKappa_def]
    exact Measurable.ite (measurableSet_Icc.union measurableSet_Icc)
      measurable_const measurable_const
  have hm2 : Measurable fun ν : ℝ ↦ paperScatteringAlbedo 0.7 0.3 0.4 0.8 0.6 1.5 z ν := by
    simp only [paperScatteringAlbedo_def]
    refine measurable_const.add ?_
    by_cases hz : (0.8 : ℝ) < z
    · simp only [hz, true_and]
      exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const
    · simp only [hz, false_and, ↓reduceIte]; exact measurable_const
  simp only [absorptionCoeff_def]
  exact (measurable_const.mul hm1).mul (measurable_const.sub hm2)

/-- Joint non-vacuity witness on the actual Section 10 setups (atmospheric Case 1/2 with
`ε = -0.01`, `ρ = 1`, `Y = 5`, and ocean-atmosphere Case 3 with `ε = -0.3`,
`ρ = stepDensity 10 (1/10) Y z`, with CO₂-modified baseline `0.5` and `paperScatteringAlbedo`):
all standing model positivity, boundedness, measurability, integrability, and temperature-solver
hypotheses hold simultaneously on any band `[ν_m, ν_M]` (`0 < ν_m < ν_M`) and on `(0, ∞)`. -/
theorem section10_standing_hypotheses_inhabited
    {ε Y ρ₁ ρ₂ z ν_m ν_M rhs : ℝ}
    (hε : -1 < ε) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hνm : 0 < ν_m) (hν : ν_m < ν_M) (hrhs : 0 ≤ rhs) :
    let n := stepRefractiveIndex ε Y z
    let ρ := stepDensity ρ₁ ρ₂ Y z
    let a_s := fun ν ↦ paperScatteringAlbedo 0.7 0.3 0.4 0.8 0.6 1.5 z ν
    let κ_a := fun ν ↦ absorptionCoeff (ρ * co2ModifiedKappa 0.5 ν) (a_s ν)
    0 < n ∧
      (∀ ν, a_s ν ∈ Set.Ico 0 1) ∧
      (∀ ν, 0 < κ_a ν) ∧
      IntervalIntegrable κ_a volume ν_m ν_M ∧
      0 < ∫ ν in ν_m..ν_M, κ_a ν ∧
      (∃! T : ℝ, 0 ≤ T ∧ planckEmissionIntegral κ_a ν_m ν_M T = rhs) ∧
      (∀ T : ℝ, 0 ≤ T → IntegrableOn (fun ν ↦ κ_a ν * rescaledPlanck ν T) (Set.Ioi 0)) ∧
      (∃! T : ℝ, 0 ≤ T ∧ planckEmissionIoi κ_a T = rhs) := by
  intro n ρ a_s κ_a
  have hn_pos := stepRefractiveIndex_pos hε Y z
  have hρ_pos := stepDensity_pos hρ₁ hρ₂ Y z
  have ha_mem := paperScatteringAlbedo_paper_mem_Ico z
  have hκ_pos_pt : ∀ ν, 0 < κ_a ν := fun ν ↦ by
    dsimp [κ_a]; rw [absorptionCoeff_apply]
    exact mul_pos (mul_pos hρ_pos (co2ModifiedKappa_pos (by norm_num) ν))
      (sub_pos.mpr (ha_mem ν).2)
  have hκ_bd : ∀ ν, |κ_a ν| ≤ 1.2 * ρ := fun ν ↦ by
    rw [abs_of_pos (hκ_pos_pt ν)]; dsimp [κ_a]; rw [absorptionCoeff_apply]
    have h2 : 1 - a_s ν ≤ 1 := sub_le_self 1 (Set.mem_Ico.mp (ha_mem ν)).1
    have h3 : 0 ≤ ρ * co2ModifiedKappa 0.5 ν :=
      mul_nonneg hρ_pos.le (co2ModifiedKappa_pos (by norm_num) ν).le
    calc
      ρ * co2ModifiedKappa 0.5 ν * (1 - a_s ν) ≤ ρ * co2ModifiedKappa 0.5 ν * 1 :=
        mul_le_mul_of_nonneg_left h2 h3
      _ ≤ 1.2 * ρ := by nlinarith [hρ_pos, (co2ModifiedKappa_half_mem_Icc ν).2]
  have hκ_meas : Measurable κ_a := measurable_paperAbsorption ρ z
  have hκ_int_band : IntervalIntegrable κ_a volume ν_m ν_M := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hν.le]
    exact IntegrableOn.of_bound measure_Ioc_lt_top hκ_meas.aestronglyMeasurable (1.2 * ρ)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun ν _ ↦ by
        rw [Real.norm_eq_abs]; exact hκ_bd ν)
  have hκ_int_pos : 0 < ∫ ν in ν_m..ν_M, κ_a ν := by
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc ν_m ν_M)] κ_a :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun ν _ ↦ (hκ_pos_pt ν).le
    rw [intervalIntegral.integral_of_le hν.le,
      MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn hκ_int_band.1,
      Set.inter_eq_right.mpr (fun ν _ ↦ (hκ_pos_pt ν).ne'), Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hν)
  have hIoi_pos : 0 < volume ({ν ∈ Set.Ioi (0 : ℝ) | 0 < κ_a ν}) := by
    have hset : {ν ∈ Set.Ioi (0 : ℝ) | 0 < κ_a ν} = Set.Ioi (0 : ℝ) := by
      ext ν; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, and_iff_left_iff_imp]
      intro _; exact hκ_pos_pt ν
    rw [hset, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  have hIoi_int : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun ν ↦ κ_a ν * rescaledPlanck ν T) (Set.Ioi 0) := fun T _ ↦
    integrableOn_mul_rescaledPlanck_Ioi_of_bound hκ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hκ_bd) T
  exact ⟨hn_pos, ha_mem, hκ_pos_pt, hκ_int_band, hκ_int_pos,
    existsUnique_tempEq hνm hν hκ_int_band (fun ν _ ↦ (hκ_pos_pt ν).le) hκ_int_pos hrhs,
    hIoi_int,
    existsUnique_tempEqIoi (fun ν _ ↦ (hκ_pos_pt ν).le) hIoi_pos hIoi_int hrhs⟩

/-- Concrete Section 10 Case 1/2 atmospheric witness (`ε = -0.01`, `Y = 5`, `ρ = 1`) on
`[0.1, 2.0]` with `rhs = (case1Boundary 1 1).2`. -/
theorem section10_case1_witness (z : ℝ) :
    0 < stepRefractiveIndex (-0.01) 5 z ∧
      0 ≤ (case1Boundary 1 1).2 ∧
      (∃! T : ℝ, 0 ≤ T ∧
        planckEmissionIntegral
          (fun ν ↦ absorptionCoeff (stepDensity 1 1 5 z * co2ModifiedKappa 0.5 ν)
            (paperScatteringAlbedo 0.7 0.3 0.4 0.8 0.6 1.5 z ν))
          0.1 2.0 T = (case1Boundary 1 1).2) := by
  have h := section10_standing_hypotheses_inhabited (ε := -0.01) (Y := 5) (ρ₁ := 1) (ρ₂ := 1)
    (z := z) (ν_m := 0.1) (ν_M := 2.0) (rhs := (case1Boundary 1 1).2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (case1Boundary_nonneg 1 zero_le_one).2
  exact ⟨h.1, (case1Boundary_nonneg 1 zero_le_one).2, h.2.2.2.2.2.1⟩

/-- Concrete Section 10 Case 3 ocean-atmosphere witness (`ε = -0.3`, `ρ₁ = 10`, `ρ₂ = 1/10`)
with `rhs = (case2Boundary 1 1).1`. -/
theorem section10_case3_witness (Y z : ℝ) :
    0 < stepRefractiveIndex (-0.3) Y z ∧
      0 < stepDensity 10 (1 / 10) Y z ∧
      (∃! T : ℝ, 0 ≤ T ∧
        planckEmissionIoi
          (fun ν ↦ absorptionCoeff (stepDensity 10 (1 / 10) Y z * co2ModifiedKappa 0.5 ν)
            (paperScatteringAlbedo 0.7 0.3 0.4 0.8 0.6 1.5 z ν))
          T = (case2Boundary 1 1).1) := by
  have h := section10_standing_hypotheses_inhabited (ε := -0.3) (Y := Y) (ρ₁ := 10) (ρ₂ := 1 / 10)
    (z := z) (ν_m := 0.1) (ν_M := 2.0) (rhs := (case2Boundary 1 1).1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (case2Boundary_nonneg 1 zero_le_one).1
  exact ⟨h.1, stepDensity_case3_pos Y z, h.2.2.2.2.2.2.2⟩

end

end Papers.arxiv_2407_02108
