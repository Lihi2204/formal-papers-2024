/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2412_08772.RegularPerturbationBase

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Regular Perturbation Sensitivity for Weakly-Controlled ODEs

Linear backward adjoint trajectories, linear variational trajectories, adjoint duality,
measurable extremal control selectors, small-`ε` bounded trajectory existence, second-order
state/cost expansions, and `O(ε²)` suboptimality bounds for the zeroth-order extremal control.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Dynamics

section LinearAdjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Carathéodory-Lipschitz regularity for the linear backward adjoint vector field. -/
theorem linearAdjoint_caratheodory {f₀ : E → E} {θ0 : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 1 f₀) (hθ0 : ContinuousOn θ0 (Icc 0 T)) :
    ODE.IsCaratheodoryLipschitzOn
      (fun s p ↦ -(fderiv ℝ f₀ (θ0 s)).adjoint p - (0 : E)) 0 T
      (fun s ↦ ‖fderiv ℝ f₀ (θ0 s)‖) := by
  have hA_cont : ContinuousOn (fun s ↦ fderiv ℝ f₀ (θ0 s)) (Icc 0 T) :=
    (hf₀.continuous_fderiv one_ne_zero).comp_continuousOn hθ0
  exact ODE.isCaratheodoryLipschitzOn_neg_adjoint hT
    (hA_cont.aestronglyMeasurable measurableSet_Icc)
    hA_cont.norm.integrableOn_Icc (integrableOn_zero (μ := volume))

/-- Canonical backward linear adjoint trajectory solving
`p(t) = -∇Φ(θ₀(T)) + ∫_t^T (Df₀(θ₀(s)))^* p(s) ds` on `[0, T]`. -/
noncomputable def linearAdjointTraj (f₀ : E → E) (Φ : E → ℝ) (θ0 : ℝ → E) (T : ℝ) (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 1 f₀) (hθ0 : ContinuousOn θ0 (Icc 0 T)) : ℝ → E :=
  (linearAdjoint_caratheodory hT hf₀ hθ0).backwardSol (-gradient Φ (θ0 T))

/-- Terminal value of `linearAdjointTraj` at `T`. -/
@[simp]
theorem linearAdjointTraj_terminal (f₀ : E → E) (Φ : E → ℝ) (θ0 : ℝ → E) (T : ℝ) (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 1 f₀) (hθ0 : ContinuousOn θ0 (Icc 0 T)) :
    linearAdjointTraj f₀ Φ θ0 T hT hf₀ hθ0 T = -gradient Φ (θ0 T) :=
  (linearAdjoint_caratheodory hT hf₀ hθ0).backwardSol_terminal (-gradient Φ (θ0 T))

/-- Continuity of `linearAdjointTraj` on `[0, T]`. -/
theorem continuousOn_linearAdjointTraj (f₀ : E → E) (Φ : E → ℝ) (θ0 : ℝ → E) (T : ℝ) (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 1 f₀) (hθ0 : ContinuousOn θ0 (Icc 0 T)) :
    ContinuousOn (linearAdjointTraj f₀ Φ θ0 T hT hf₀ hθ0) (Icc 0 T) :=
  (linearAdjoint_caratheodory hT hf₀ hθ0).continuousOn_backwardSol (-gradient Φ (θ0 T))

/-- Integral equation satisfied by `linearAdjointTraj` on `[0, T]`. -/
theorem linearAdjointTraj_eq_intervalIntegral (f₀ : E → E) (Φ : E → ℝ) (θ0 : ℝ → E) (T : ℝ)
    (hT : 0 ≤ T) (hf₀ : ContDiff ℝ 1 f₀) (hθ0 : ContinuousOn θ0 (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, linearAdjointTraj f₀ Φ θ0 T hT hf₀ hθ0 t =
      -gradient Φ (θ0 T) + ∫ s in t..T, (fderiv ℝ f₀ (θ0 s)).adjoint
        (linearAdjointTraj f₀ Φ θ0 T hT hf₀ hθ0 s) := by
  intro t ht
  have h := (linearAdjoint_caratheodory hT hf₀ hθ0).backwardSol_eq_sub_intervalIntegral
    (-gradient Φ (θ0 T)) t ht
  change linearAdjointTraj f₀ Φ θ0 T hT hf₀ hθ0 t = _ at h
  rw [h, sub_eq_add_neg, ← intervalIntegral.integral_neg]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ by simp [linearAdjointTraj]

/-- Uniqueness of continuous solutions to the linear adjoint integral equation on `[0, T]`. -/
theorem eqOn_linearAdjointTraj_of_eq_intervalIntegral {f₀ : E → E} {Φ : E → ℝ} {θ0 q : ℝ → E}
    {T : ℝ} (hT : 0 ≤ T) (hf₀ : ContDiff ℝ 1 f₀) (hθ0 : ContinuousOn θ0 (Icc 0 T))
    (hq_cont : ContinuousOn q (Icc 0 T))
    (hq_sol : ∀ t ∈ Icc 0 T,
      q t = -gradient Φ (θ0 T) + ∫ s in t..T, (fderiv ℝ f₀ (θ0 s)).adjoint (q s)) :
    EqOn q (linearAdjointTraj f₀ Φ θ0 T hT hf₀ hθ0) (Icc 0 T) := by
  refine (linearAdjoint_caratheodory hT hf₀ hθ0).eqOn_backwardSol_of_eq_sub_intervalIntegral
    hq_cont fun t ht ↦ ?_
  rw [hq_sol t ht, sub_eq_add_neg, ← intervalIntegral.integral_neg]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ by simp

end LinearAdjoint

section ExtremalControl

/-- Canonical bang-bang extremal control selector maximizing `v ↦ v * ⟪p0 t, g (θ0 t)⟫` on `U`. -/
noncomputable def extremalControlSelector {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Set ℝ) (p0 θ0 : ℝ → E) (g : E → E) (t : ℝ) : ℝ :=
  if 0 ≤ inner ℝ (p0 t) (g (θ0 t)) then sSup U else sInf U

/-- Membership in `U` for `extremalControlSelector` when `U` is compact and nonempty. -/
theorem extremalControlSelector_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set ℝ} (hUne : U.Nonempty) (hU : IsCompact U) (p0 θ0 : ℝ → E) (g : E → E) (t : ℝ) :
    extremalControlSelector U p0 θ0 g t ∈ U := by
  unfold extremalControlSelector
  split_ifs
  · exact hU.isClosed.csSup_mem hUne hU.bddAbove
  · exact hU.isClosed.csInf_mem hUne hU.bddBelow

/-- Measurability of `extremalControlSelector` on `[0, T]`. -/
theorem aestronglyMeasurable_extremalControlSelector {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Set ℝ) {T : ℝ} {p0 θ0 : ℝ → E} {g : E → E}
    (hp0 : ContinuousOn p0 (Icc 0 T)) (hg : Continuous g) (hθ0 : ContinuousOn θ0 (Icc 0 T)) :
    AEStronglyMeasurable (extremalControlSelector U p0 θ0 g) (volume.restrict (Icc 0 T)) := by
  let ψ : ℝ → ℝ := fun t ↦ inner ℝ (p0 t) (g (θ0 t))
  have hψ_cont : ContinuousOn ψ (Icc 0 T) := hp0.inner (hg.comp_continuousOn hθ0)
  have hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Icc 0 T)) :=
    hψ_cont.aestronglyMeasurable measurableSet_Icc
  obtain ⟨φ, hφ_sm, hφ_ae⟩ := hψ_meas
  have hφ_m : Measurable φ := hφ_sm.measurable
  have hset : MeasurableSet {t : ℝ | 0 ≤ φ t} := hφ_m measurableSet_Ici
  have hite : StronglyMeasurable (fun t ↦ if 0 ≤ φ t then sSup U else sInf U) :=
    StronglyMeasurable.ite hset stronglyMeasurable_const stronglyMeasurable_const
  refine hite.aestronglyMeasurable.congr ?_
  filter_upwards [hφ_ae] with t ht
  simp only [extremalControlSelector, ψ] at ht ⊢
  rw [ht]

/-- Pointwise Hamiltonian maximization for `extremalControlSelector` over compact `U`. -/
theorem isMaxOn_extremalControlSelector {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set ℝ} (hU : IsCompact U) (p0 θ0 : ℝ → E) (g : E → E) (t : ℝ) {v : ℝ} (hv : v ∈ U) :
    v * inner ℝ (p0 t) (g (θ0 t)) ≤
      extremalControlSelector U p0 θ0 g t * inner ℝ (p0 t) (g (θ0 t)) := by
  unfold extremalControlSelector
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (le_csSup hU.bddAbove hv) h
  · exact mul_le_mul_of_nonpos_right (csInf_le hU.bddBelow hv) (le_of_not_ge h)

/-- Bang-bang switching specialization on `U = [-1, 1]`. -/
theorem extremalControlSelector_Icc_neg_one_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p0 θ0 : ℝ → E) (g : E → E) (t : ℝ) :
    extremalControlSelector (Icc (-1 : ℝ) 1) p0 θ0 g t =
      if 0 ≤ inner ℝ (p0 t) (g (θ0 t)) then 1 else -1 := by
  unfold extremalControlSelector
  rw [csSup_Icc (by norm_num), csInf_Icc (by norm_num)]

end ExtremalControl

section LinearVar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Carathéodory-Lipschitz regularity for the linear variational vector field. -/
theorem linearVar_caratheodory {f₀ g : E → E} {θ0 : ℝ → E} {u : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hf₀ : ContDiff ℝ 1 f₀) (hg : Continuous g) (hθ0 : ContinuousOn θ0 (Icc 0 T))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) :
    ODE.IsCaratheodoryLipschitzOn
      (fun s y ↦ fderiv ℝ f₀ (θ0 s) y + u s • g (θ0 s)) 0 T
      (fun s ↦ ‖fderiv ℝ f₀ (θ0 s)‖) := by
  have hA_cont : ContinuousOn (fun s ↦ fderiv ℝ f₀ (θ0 s)) (Icc 0 T) :=
    (hf₀.continuous_fderiv one_ne_zero).comp_continuousOn hθ0
  obtain ⟨M_U, hU⟩ := hu_bd
  obtain ⟨M_g, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.comp_continuousOn hθ0)
  have hforcing_int : IntegrableOn (fun s ↦ u s • g (θ0 s)) (Icc 0 T) := by
    refine (integrableOn_const (C := max M_U 0 * max M_g 0)
      (hs := measure_Icc_lt_top.ne)).mono'
      (hu_meas.smul ((hg.comp_continuousOn hθ0).aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ((hU s hs).trans (le_max_left _ _))
      ((hMg s hs).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  exact ODE.isCaratheodoryLipschitzOn_linear hT
    (hA_cont.aestronglyMeasurable measurableSet_Icc)
    hA_cont.norm.integrableOn_Icc hforcing_int

/-- Canonical linear variational trajectory solving
`θ¹(t) = ∫_0^t (Df₀(θ₀(s)) θ¹(s) + u(s) g(θ₀(s))) ds` on `[0, T]`. -/
noncomputable def linearVarTraj (f₀ g : E → E) (θ0 : ℝ → E) (u : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 1 f₀) (hg : Continuous g) (hθ0 : ContinuousOn θ0 (Icc 0 T))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) : ℝ → E :=
  (linearVar_caratheodory hT hf₀ hg hθ0 hu_meas hu_bd).forwardSol 0

/-- Continuity of `linearVarTraj` on `[0, T]`. -/
theorem continuousOn_linearVarTraj (f₀ g : E → E) (θ0 : ℝ → E) (u : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 1 f₀) (hg : Continuous g) (hθ0 : ContinuousOn θ0 (Icc 0 T))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) :
    ContinuousOn (linearVarTraj f₀ g θ0 u T hT hf₀ hg hθ0 hu_meas hu_bd) (Icc 0 T) :=
  (linearVar_caratheodory hT hf₀ hg hθ0 hu_meas hu_bd).continuousOn_forwardSol 0

/-- Integral equation satisfied by `linearVarTraj` on `[0, T]`. -/
theorem linearVarTraj_eq_intervalIntegral (f₀ g : E → E) (θ0 : ℝ → E) (u : ℝ → ℝ) (T : ℝ)
    (hT : 0 ≤ T) (hf₀ : ContDiff ℝ 1 f₀) (hg : Continuous g) (hθ0 : ContinuousOn θ0 (Icc 0 T))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) :
    ∀ t ∈ Icc 0 T, linearVarTraj f₀ g θ0 u T hT hf₀ hg hθ0 hu_meas hu_bd t =
      ∫ s in (0 : ℝ)..t,
        (fderiv ℝ f₀ (θ0 s) (linearVarTraj f₀ g θ0 u T hT hf₀ hg hθ0 hu_meas hu_bd s) +
          u s • g (θ0 s)) := by
  intro t ht
  unfold linearVarTraj
  simpa only [zero_add] using
    (linearVar_caratheodory hT hf₀ hg hθ0 hu_meas hu_bd).forwardSol_eq_add_intervalIntegral 0 t ht

/-- Uniqueness of continuous solutions to the linear variational integral equation on `[0, T]`. -/
theorem eqOn_linearVarTraj_of_eq_intervalIntegral {f₀ g : E → E} {θ0 y : ℝ → E} {u : ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hf₀ : ContDiff ℝ 1 f₀) (hg : Continuous g)
    (hθ0 : ContinuousOn θ0 (Icc 0 T))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U)
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_sol : ∀ t ∈ Icc 0 T, y t = ∫ s in (0 : ℝ)..t, (fderiv ℝ f₀ (θ0 s) (y s) + u s • g (θ0 s))) :
    EqOn y (linearVarTraj f₀ g θ0 u T hT hf₀ hg hθ0 hu_meas hu_bd) (Icc 0 T) :=
  (linearVar_caratheodory hT hf₀ hg hθ0 hu_meas hu_bd).eqOn_forwardSol_of_eq_add_intervalIntegral
    hy_cont fun t ht ↦ by simpa only [zero_add] using hy_sol t ht

/-- Adjoint duality pairing between `linearAdjointTraj` and `linearVarTraj` on `[0, T]`. -/
theorem linearAdjoint_inner_linearVarTraj {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f₀ g : H → H) (Φ : H → ℝ) (θ0 : ℝ → H) (u : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 1 f₀) (hg : Continuous g) (hθ0 : ContinuousOn θ0 (Icc 0 T))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) :
    inner ℝ (linearAdjointTraj f₀ Φ θ0 T hT hf₀ hθ0 T)
        (linearVarTraj f₀ g θ0 u T hT hf₀ hg hθ0 hu_meas hu_bd T) =
      ∫ t in (0 : ℝ)..T, u t *
        inner ℝ (linearAdjointTraj f₀ Φ θ0 T hT hf₀ hθ0 t) (g (θ0 t)) := by
  have hA_cont : ContinuousOn (fun s ↦ fderiv ℝ f₀ (θ0 s)) (Icc 0 T) :=
    (hf₀.continuous_fderiv one_ne_zero).comp_continuousOn hθ0
  obtain ⟨M_U, hU⟩ := hu_bd
  obtain ⟨M_g, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.comp_continuousOn hθ0)
  have hforcing_int : IntegrableOn (fun s ↦ u s • g (θ0 s)) (Icc 0 T) := by
    refine (integrableOn_const (C := max M_U 0 * max M_g 0)
      (hs := measure_Icc_lt_top.ne)).mono'
      (hu_meas.smul ((hg.comp_continuousOn hθ0).aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ((hU s hs).trans (le_max_left _ _))
      ((hMg s hs).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  have hy0 : linearVarTraj f₀ g θ0 u T hT hf₀ hg hθ0 hu_meas ⟨M_U, hU⟩ 0 = 0 :=
    (linearVar_caratheodory hT hf₀ hg hθ0 hu_meas ⟨M_U, hU⟩).forwardSol_initial 0
  have hdual := ODE.inner_adjoint_sub_eq_integral (g := fun _ ↦ (0 : H)) hT
    (hA_cont.aestronglyMeasurable measurableSet_Icc)
    hA_cont.norm.integrableOn_Icc hforcing_int (integrableOn_zero (μ := volume))
    (continuousOn_linearVarTraj f₀ g θ0 u T hT hf₀ hg hθ0 hu_meas ⟨M_U, hU⟩)
    (continuousOn_linearAdjointTraj f₀ Φ θ0 T hT hf₀ hθ0)
    (fun t ht ↦ by
      rw [hy0, zero_add]
      exact linearVarTraj_eq_intervalIntegral f₀ g θ0 u T hT hf₀ hg hθ0 hu_meas ⟨M_U, hU⟩ t ht)
    (fun t ht ↦ by
      rw [linearAdjointTraj_terminal]
      simpa only [add_zero] using linearAdjointTraj_eq_intervalIntegral f₀ Φ θ0 T hT hf₀ hθ0 t ht)
  simp only [hy0, inner_zero_right, inner_zero_left, sub_zero] at hdual
  rw [hdual]
  exact intervalIntegral.integral_congr fun t _ ↦ inner_smul_right _ _ _

end LinearVar

section PerturbedTraj

/-- Small-`ε` existence and uniqueness of `Metric.ball 0 R`-bounded perturbed Carathéodory
trajectories around an unperturbed trajectory staying strictly inside `Metric.ball 0 R₀`
(`R₀ < R`). -/
theorem exists_bounded_perturbedTraj {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {f₀ g : E → E} {R₀ R T M_U : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hT : 0 ≤ T)
    (hf₀ : ContDiff ℝ 1 f₀) (hg : ContDiff ℝ 1 g)
    (x₀ : E) (θ0 : ℝ → E)
    (hθ0_cont : ContinuousOn θ0 (Icc 0 T))
    (hθ0_sol : ∀ t ∈ Icc 0 T, θ0 t = x₀ + ∫ s in (0 : ℝ)..t, f₀ (θ0 s))
    (hθ0_bd : ∀ t ∈ Icc 0 T, ‖θ0 t‖ < R₀) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| ≤ ε₀ → ∀ u : ℝ → ℝ,
      AEStronglyMeasurable u (volume.restrict (Icc 0 T)) →
      (∀ t ∈ Icc 0 T, |u t| ≤ M_U) →
      ∃ θ : ℝ → E,
        ContinuousOn θ (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, θ t = x₀ + ∫ s in (0 : ℝ)..t, (f₀ (θ s) + (ε * u s) • g (θ s))) ∧
        (∀ t ∈ Icc 0 T, θ t ∈ Metric.ball (0 : E) R) ∧
        ∀ y : ℝ → E, ContinuousOn y (Icc 0 T) →
          (∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in (0 : ℝ)..t, (f₀ (y s) + (ε * u s) • g (y s))) →
          (∀ t ∈ Icc 0 T, y t ∈ Metric.ball (0 : E) R) →
          EqOn y θ (Icc 0 T) := by
  have hRpos : 0 < R := hR₀.trans hR
  let F : E × Unit → E := fun q ↦ f₀ q.1
  let G : E × Unit → E := fun q ↦ g q.1
  obtain ⟨Mf, Lf, hF_reg⟩ := exists_isRegularControlField_cutoffControlField (F := F)
    (hf₀.continuous.comp continuous_fst) (fun _ ↦ hf₀)
    ((hf₀.continuous_fderiv one_ne_zero).comp continuous_fst) hRpos
  obtain ⟨Mg, Lg, hG_reg⟩ := exists_isRegularControlField_cutoffControlField (F := G)
    (hg.continuous.comp continuous_fst) (fun _ ↦ hg)
    ((hg.continuous_fderiv one_ne_zero).comp continuous_fst) hRpos
  let MU : ℝ := max M_U 0
  have hMU_nn : 0 ≤ MU := le_max_right _ _
  have hMf : 0 ≤ Mf := hF_reg.nonneg_bound
  have hLf : 0 ≤ Lf := hF_reg.nonneg_lip
  have hMg : 0 ≤ Mg := hG_reg.nonneg_bound
  have hLg : 0 ≤ Lg := hG_reg.nonneg_lip
  let K_lip : ℝ := Lf + MU * Lg
  let B : ℝ := MU * Mg * T * Real.exp (K_lip * T)
  let ε₀ : ℝ := min 1 ((R - R₀) / (2 * (B + 1)))
  have hB_nn : 0 ≤ B := by positivity
  have hRR₀ : 0 < R - R₀ := sub_pos.mpr hR
  have hε₀_pos : 0 < ε₀ := by positivity
  refine ⟨ε₀, hε₀_pos, fun ε hε u hu_meas hu_bd ↦ ?_⟩
  have hε_le1 : |ε| ≤ 1 := hε.trans (min_le_left _ _)
  let F_tr : ℝ → E → E := fun s ϑ ↦
    cutoffControlField F R hRpos (ϑ, ()) + (ε * u s) • cutoffControlField G R hRpos (ϑ, ())
  have hF_car : ODE.IsCaratheodoryLipschitzOn F_tr 0 T (fun _ ↦ Lf + |ε| * MU * Lg) := by
    refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ by positivity,
      fun ϑ ↦ aestronglyMeasurable_const.add
        ((hu_meas.const_mul ε).smul aestronglyMeasurable_const),
      (integrableOn_const (C := Mf + |ε| * MU * Mg)
        (hs := measure_Icc_lt_top.ne)).mono'
        (aestronglyMeasurable_const.add ((hu_meas.const_mul ε).smul aestronglyMeasurable_const))
        ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hg0 : ‖(ε * u s) • cutoffControlField G R hRpos (0, ())‖ ≤ |ε| * MU * Mg := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left ((hu_bd s hs).trans (le_max_left _ _))
          (abs_nonneg ε)) (hG_reg.norm_le 0 ()) (norm_nonneg _) (by positivity)
      exact (norm_add_le _ _).trans (add_le_add (hF_reg.norm_le 0 ()) hg0)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs ϑ₁ ϑ₂
      have hid : F_tr s ϑ₁ - F_tr s ϑ₂ =
          (cutoffControlField F R hRpos (ϑ₁, ()) - cutoffControlField F R hRpos (ϑ₂, ())) +
          (ε * u s) • (cutoffControlField G R hRpos (ϑ₁, ()) -
            cutoffControlField G R hRpos (ϑ₂, ())) := by
        dsimp only [F_tr]; rw [smul_sub]; abel
      rw [hid]
      refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hle : ‖cutoffControlField F R hRpos (ϑ₁, ()) -
            cutoffControlField F R hRpos (ϑ₂, ())‖ +
          |ε| * |u s| * ‖cutoffControlField G R hRpos (ϑ₁, ()) -
            cutoffControlField G R hRpos (ϑ₂, ())‖ ≤
          Lf * ‖ϑ₁ - ϑ₂‖ + |ε| * MU * (Lg * ‖ϑ₁ - ϑ₂‖) :=
        add_le_add (hF_reg.lipschitz_state ϑ₁ ϑ₂ ()) (mul_le_mul (mul_le_mul_of_nonneg_left
          ((hu_bd s hs).trans (le_max_left _ _)) (abs_nonneg ε))
          (hG_reg.lipschitz_state ϑ₁ ϑ₂ ()) (norm_nonneg _) (by positivity))
      exact hle.trans_eq (by ring)
  let θ : ℝ → E := hF_car.forwardSol x₀
  have hθ_cont : ContinuousOn θ (Icc 0 T) := hF_car.continuousOn_forwardSol x₀
  have hθ_sol_tr : ∀ t ∈ Icc 0 T, θ t = x₀ + ∫ s in (0 : ℝ)..t, F_tr s (θ s) :=
    hF_car.forwardSol_eq_add_intervalIntegral x₀
  have hθ0_tr : ∀ t ∈ Icc 0 T, θ0 t = x₀ + ∫ s in (0 : ℝ)..t, cutoffControlField F R hRpos
      (θ0 s, ()) := fun t ht ↦ by
    rw [hθ0_sol t ht]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hcb : θ0 s ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hθ0_bd s ⟨hs.1, hs.2.trans ht.2⟩).le.trans hR.le
    exact (cutoffControlField_eq_of_mem_closedBall F hRpos (q := (θ0 s, ())) hcb).symm
  have hθ0_0 : θ0 0 = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hθ0_sol 0 (left_mem_Icc.mpr hT)
  have hθ_0 : θ 0 = x₀ := hF_car.forwardSol_initial x₀
  have hθ_ball : ∀ t ∈ Icc 0 T, θ t ∈ Metric.ball (0 : E) R := by
    intro t ht
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₂ := fun _ y ↦ cutoffControlField F R hRpos (y, ()))
      hF_car hθ_cont hθ0_cont
      (hf₀.continuous.comp_continuousOn hθ0_cont |>.integrableOn_Icc.congr_fun
        (fun s hs ↦ by
          have hcb : θ0 s ∈ Metric.closedBall (0 : E) R := by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact (hθ0_bd s hs).le.trans hR.le
          exact (cutoffControlField_eq_of_mem_closedBall F hRpos (q := (θ0 s, ())) hcb).symm)
        measurableSet_Icc)
      (fun r hr ↦ by rw [hθ_0]; exact hθ_sol_tr r hr)
      (fun r hr ↦ by rw [hθ0_0]; exact hθ0_tr r hr) t ht
    rw [hθ_0, hθ0_0, sub_self, norm_zero, zero_add] at hgr
    have hint_le : (∫ s in (0 : ℝ)..t,
        ‖F_tr s (θ0 s) - cutoffControlField F R hRpos (θ0 s, ())‖) ≤ |ε| * MU * Mg * T := by
      have hpt : ∀ s ∈ Ioc 0 t,
          ‖F_tr s (θ0 s) - cutoffControlField F R hRpos (θ0 s, ())‖ ≤ |ε| * MU * Mg := by
        intro s hs
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        dsimp only [F_tr]
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left ((hu_bd s hsT).trans (le_max_left _ _))
          (abs_nonneg ε)) (hG_reg.norm_le (θ0 s) ()) (norm_nonneg _) (by positivity)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
        (f := fun s ↦ ‖F_tr s (θ0 s) - cutoffControlField F R hRpos (θ0 s, ())‖)
        (C := |ε| * MU * Mg) fun s hs ↦ by
          rw [uIoc_of_le ht.1] at hs
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hpt s hs
      rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _),
        sub_zero, abs_of_nonneg ht.1] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    have hexp_le : Real.exp (∫ s in (0 : ℝ)..t, (Lf + |ε| * MU * Lg)) ≤ Real.exp (K_lip * T) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      apply Real.exp_le_exp.mpr
      have h1 : Lf + |ε| * MU * Lg ≤ K_lip := by
        dsimp only [K_lip]; nlinarith [mul_nonneg hMU_nn hLg]
      nlinarith [ht.1, ht.2, h1, show 0 ≤ K_lip by positivity]
    have hdiff_le : ‖θ t - θ0 t‖ ≤ |ε| * B := by
      calc ‖θ t - θ0 t‖
        _ ≤ (|ε| * MU * Mg * T) * Real.exp (K_lip * T) :=
            hgr.trans (mul_le_mul hint_le hexp_le (Real.exp_nonneg _) (by positivity))
        _ = |ε| * B := by dsimp only [B]; ring
    have hεB : |ε| * B < R - R₀ := by
      have h1 : |ε| ≤ (R - R₀) / (2 * (B + 1)) := hε.trans (min_le_right _ _)
      have h2 : |ε| * B ≤ ((R - R₀) / (2 * (B + 1))) * B :=
        mul_le_mul_of_nonneg_right h1 hB_nn
      have h3 : ((R - R₀) / (2 * (B + 1))) * B < R - R₀ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (B + 1))]
        nlinarith
      exact h2.trans_lt h3
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖θ t‖ ≤ ‖θ t - θ0 t‖ + ‖θ0 t‖ := by
      simpa only [sub_add_cancel] using norm_add_le (θ t - θ0 t) (θ0 t)
    linarith [hθ0_bd t ht]
  have hsol_orig : ∀ y : ℝ → E, (∀ t ∈ Icc 0 T, y t ∈ Metric.ball (0 : E) R) →
      ((∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in (0 : ℝ)..t, (f₀ (y s) + (ε * u s) • g (y s))) ↔
        (∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in (0 : ℝ)..t, F_tr s (y s))) := by
    intro y hy_b
    constructor <;> intro h t ht <;> rw [h t ht] <;> congr 1 <;>
      refine intervalIntegral.integral_congr fun s hs ↦ ?_ <;>
      (rw [uIcc_of_le ht.1] at hs;
       have hcb : y s ∈ Metric.closedBall (0 : E) R :=
         Metric.ball_subset_closedBall (hy_b s ⟨hs.1, hs.2.trans ht.2⟩);
       dsimp only [F_tr];
       rw [cutoffControlField_eq_of_mem_closedBall F hRpos (q := (y s, ())) hcb,
         cutoffControlField_eq_of_mem_closedBall G hRpos (q := (y s, ())) hcb])
  refine ⟨θ, hθ_cont, (hsol_orig θ hθ_ball).mpr hθ_sol_tr, hθ_ball,
    fun y hy_c hy_s hy_b ↦ hF_car.eqOn_forwardSol_of_eq_add_intervalIntegral hy_c
      ((hsol_orig y hy_b).mp hy_s)⟩

/-- Uniform `O(|ε|)` and `O(ε²)` state and terminal-cost expansion constants for perturbed
trajectories staying in `Metric.closedBall 0 R`. -/
theorem exists_perturbed_expansion_constants {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {f₀ g : E → E} {Φ : E → ℝ} {R T M_U : ℝ}
    (_hR : 0 < R) (hf₀ : ContDiff ℝ 2 f₀) (hg : ContDiff ℝ 1 g) (hΦ : ContDiff ℝ 2 Φ)
    (hT : 0 ≤ T) (hMU : 0 ≤ M_U) :
    ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ (x₀ : E) (θ0 : ℝ → E) (hθ0_cont : ContinuousOn θ0 (Icc 0 T)),
        (∀ t ∈ Icc 0 T, θ0 t = x₀ + ∫ s in (0 : ℝ)..t, f₀ (θ0 s)) →
        (∀ t ∈ Icc 0 T, θ0 t ∈ Metric.closedBall (0 : E) R) →
        ∀ (ε : ℝ) (u : ℝ → ℝ) (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
          (hu_bd : ∀ t ∈ Icc 0 T, |u t| ≤ M_U),
          ∀ (θ : ℝ → E), ContinuousOn θ (Icc 0 T) →
            (∀ t ∈ Icc 0 T, θ t = x₀ + ∫ s in (0 : ℝ)..t, (f₀ (θ s) + (ε * u s) • g (θ s))) →
            (∀ t ∈ Icc 0 T, θ t ∈ Metric.closedBall (0 : E) R) →
            let θ1 := linearVarTraj f₀ g θ0 u T hT (hf₀.of_le one_le_two) hg.continuous
              hθ0_cont hu_meas ⟨M_U, hu_bd⟩
            let p0 := linearAdjointTraj f₀ Φ θ0 T hT (hf₀.of_le one_le_two) hθ0_cont
            (∀ t ∈ Icc 0 T, ‖θ t - θ0 t‖ ≤ C₁ * |ε|) ∧
            (∀ t ∈ Icc 0 T, ‖θ t - (θ0 t + ε • θ1 t)‖ ≤ C₂ * ε ^ 2) ∧
            |Φ (θ T) - (Φ (θ0 T) - ε * inner ℝ (p0 T) (θ1 T))| ≤ C₃ * ε ^ 2 ∧
            |Φ (θ T) - (Φ (θ0 T) - ε * ∫ t in (0 : ℝ)..T, u t * inner ℝ (p0 t) (g (θ0 t)))| ≤
              C₃ * ε ^ 2 := by
  have hK : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall (0 : E) R
  have hf₀_c1 : ContDiff ℝ 1 f₀ := hf₀.of_le one_le_two
  obtain ⟨Lf₀, hLf₀⟩ := hK.exists_bound_of_continuousOn
    (hf₀_c1.continuous_fderiv one_ne_zero).continuousOn
  have hdf₀_c1 : ContDiff ℝ 1 (fderiv ℝ f₀) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hf₀).2.2
  obtain ⟨L₂₀, hL₂₀⟩ := hK.exists_bound_of_continuousOn
    (hdf₀_c1.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨Mg₀, hMg₀⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨Lg₀, hLg₀⟩ := hK.exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  have hgrad_c1 : ContDiff ℝ 1 (gradient Φ) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ Φ) := ((contDiff_succ_iff_fderiv (n := 1)).mp hΦ).2.2
    have heq : gradient Φ = fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ Φ x) := by
      ext x : 1
      exact (InnerProductSpace.toDual ℝ E).eq_symm_apply.mpr
        ((hΦ.differentiable (by norm_num) x).hasGradientAt.hasFDerivAt.fderiv).symm
    rw [heq]
    let L := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact L.contDiff.comp h1
  obtain ⟨MΦ₀, hMΦ₀⟩ := hK.exists_bound_of_continuousOn hgrad_c1.continuous.continuousOn
  obtain ⟨LΦ₀, hLΦ₀⟩ := hK.exists_bound_of_continuousOn
    (hgrad_c1.continuous_fderiv one_ne_zero).continuousOn
  let Lf : ℝ := max Lf₀ 0
  let L₂ : ℝ := max L₂₀ 0
  let Mg : ℝ := max Mg₀ 0
  let Lg : ℝ := max Lg₀ 0
  let MΦ : ℝ := max MΦ₀ 0
  let LΦ : ℝ := max LΦ₀ 0
  have hLf_nn : 0 ≤ Lf := le_max_right _ _
  have hL₂_nn : 0 ≤ L₂ := le_max_right _ _
  have hMg_nn : 0 ≤ Mg := le_max_right _ _
  have hLg_nn : 0 ≤ Lg := le_max_right _ _
  have hMΦ_nn : 0 ≤ MΦ := le_max_right _ _
  have hLΦ_nn : 0 ≤ LΦ := le_max_right _ _
  have hf₀_lip : ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
      ‖f₀ x - f₀ y‖ ≤ Lf * ‖x - y‖ := fun x hx y hy ↦
    (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le (C := Lf)
      (fun z _ ↦ hf₀_c1.differentiable one_ne_zero z)
      (fun z hz ↦ (hLf₀ z hz).trans (le_max_left _ _)) hy hx
  have hdf₀_lip : ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
      ‖fderiv ℝ f₀ x - fderiv ℝ f₀ y‖ ≤ L₂ * ‖x - y‖ := fun x hx y hy ↦
    (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le (C := L₂)
      (fun z _ ↦ hdf₀_c1.differentiable one_ne_zero z)
      (fun z hz ↦ (hL₂₀ z hz).trans (le_max_left _ _)) hy hx
  have hg_lip : ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
      ‖g x - g y‖ ≤ Lg * ‖x - y‖ := fun x hx y hy ↦
    (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le (C := Lg)
      (fun z _ ↦ hg.differentiable one_ne_zero z)
      (fun z hz ↦ (hLg₀ z hz).trans (le_max_left _ _)) hy hx
  have hgrad_lip : ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
      ‖gradient Φ x - gradient Φ y‖ ≤ LΦ * ‖x - y‖ := fun x hx y hy ↦
    (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le (C := LΦ)
      (fun z _ ↦ hgrad_c1.differentiable one_ne_zero z)
      (fun z hz ↦ (hLΦ₀ z hz).trans (le_max_left _ _)) hy hx
  let C₁ : ℝ := M_U * Mg * T * Real.exp (Lf * T)
  let C₂ : ℝ := (L₂ * C₁ ^ 2 + M_U * Lg * C₁) * T * Real.exp (Lf * T)
  let C₃ : ℝ := LΦ * C₁ ^ 2 + MΦ * C₂
  refine ⟨C₁, C₂, C₃, by positivity, by positivity, by positivity, ?_⟩
  intro x₀ θ0 hθ0_cont hθ0_sol hθ0_cb ε u hu_meas hu_bd θ hθ_cont hθ_sol hθ_cb
  dsimp only
  let θ1 := linearVarTraj f₀ g θ0 u T hT hf₀_c1 hg.continuous hθ0_cont hu_meas ⟨M_U, hu_bd⟩
  let p0 := linearAdjointTraj f₀ Φ θ0 T hT hf₀_c1 hθ0_cont
  have hf_int : ∀ y : ℝ → E, ContinuousOn y (Icc 0 T) → IntegrableOn (fun s ↦ f₀ (y s)) (Icc 0 T) :=
    fun y hy ↦ (hf₀_c1.continuous.comp_continuousOn hy).integrableOn_Icc
  have hg_u_int : ∀ y : ℝ → E, ContinuousOn y (Icc 0 T) →
      (∀ s ∈ Icc 0 T, y s ∈ Metric.closedBall (0 : E) R) →
      IntegrableOn (fun s ↦ (ε * u s) • g (y s)) (Icc 0 T) := fun y hy hy_cb ↦ by
    refine (integrableOn_const (C := |ε| * M_U * Mg) (hs := measure_Icc_lt_top.ne)).mono'
      ((hu_meas.const_mul ε).smul
        ((hg.continuous.comp_continuousOn hy).aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hu_bd s hs) (abs_nonneg ε))
      ((hMg₀ (y s) (hy_cb s hs)).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  have hbound1 : ∀ t ∈ Icc 0 T, ‖θ t - θ0 t‖ ≤ C₁ * |ε| := by
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (u := fun r ↦ ‖θ r - θ0 r‖) (k := fun _ ↦ Lf) (a := 0) (b := T) (C := |ε| * M_U * Mg * T)
      ((hθ_cont.sub hθ0_cont).norm) (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hLf_nn) (fun t ht ↦ ?_)
    · intro t ht
      have h := hgr t ht
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
      have hexp : Real.exp (t * Lf) ≤ Real.exp (Lf * T) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.2, hLf_nn])
      calc ‖θ t - θ0 t‖
        _ ≤ (|ε| * M_U * Mg * T) * Real.exp (t * Lf) := h
        _ ≤ (|ε| * M_U * Mg * T) * Real.exp (Lf * T) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = C₁ * |ε| := by dsimp only [C₁]; ring
    · have hi1 : IntervalIntegrable (fun s ↦ f₀ (θ s) + (ε * u s) • g (θ s)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (((hf_int θ hθ_cont).add (hg_u_int θ hθ_cont hθ_cb)).mono_set (Icc_subset_Icc_right ht.2))
      have hi0 : IntervalIntegrable (fun s ↦ f₀ (θ0 s)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hf_int θ0 hθ0_cont).mono_set (Icc_subset_Icc_right ht.2))
      have hdiff : θ t - θ0 t =
          ∫ s in (0 : ℝ)..t, ((f₀ (θ s) - f₀ (θ0 s)) + (ε * u s) • g (θ s)) := by
        rw [hθ_sol t ht, hθ0_sol t ht, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub hi1 hi0]
        exact intervalIntegral.integral_congr fun s _ ↦ by abel
      rw [hdiff]
      have hdom1 : IntervalIntegrable (fun s ↦ Lf * ‖θ s - θ0 s‖) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((((hθ_cont.sub hθ0_cont).norm.integrableOn_Icc).mono_set
            (Icc_subset_Icc_right ht.2)).const_mul Lf)
      have hdom : IntervalIntegrable (fun s ↦ Lf * ‖θ s - θ0 s‖ + |ε| * M_U * Mg) volume 0 t :=
        hdom1.add intervalIntegrable_const
      have hpt : ∀ᵐ s, s ∈ Ioc 0 t →
          ‖(f₀ (θ s) - f₀ (θ0 s)) + (ε * u s) • g (θ s)‖ ≤ Lf * ‖θ s - θ0 s‖ + |ε| * M_U * Mg := by
        refine Eventually.of_forall fun s hs ↦ ?_
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        refine (norm_add_le _ _).trans (add_le_add (hf₀_lip _ (hθ_cb s hsT) _ (hθ0_cb s hsT)) ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hu_bd s hsT) (abs_nonneg ε))
          ((hMg₀ (θ s) (hθ_cb s hsT)).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      have hn := intervalIntegral.norm_integral_le_of_norm_le ht.1 hpt hdom
      rw [intervalIntegral.integral_add hdom1 intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hn
      have ht_le : t * (|ε| * M_U * Mg) ≤ |ε| * M_U * Mg * T := by
        have := mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ |ε| * M_U * Mg by positivity)
        linarith
      linarith
  have hθ1_cont : ContinuousOn θ1 (Icc 0 T) :=
    continuousOn_linearVarTraj f₀ g θ0 u T hT hf₀_c1 hg.continuous hθ0_cont hu_meas ⟨M_U, hu_bd⟩
  have hθ1_sol : ∀ t ∈ Icc 0 T,
      θ1 t = ∫ s in (0 : ℝ)..t, (fderiv ℝ f₀ (θ0 s) (θ1 s) + u s • g (θ0 s)) :=
    linearVarTraj_eq_intervalIntegral f₀ g θ0 u T hT hf₀_c1 hg.continuous hθ0_cont hu_meas
      ⟨M_U, hu_bd⟩
  have hbound2 : ∀ t ∈ Icc 0 T, ‖θ t - (θ0 t + ε • θ1 t)‖ ≤ C₂ * ε ^ 2 := by
    let w : ℝ → E := fun r ↦ θ r - (θ0 r + ε • θ1 r)
    have hw_cont : ContinuousOn w (Icc 0 T) :=
      hθ_cont.sub (hθ0_cont.add (continuousOn_const.smul hθ1_cont))
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (u := fun r ↦ ‖w r‖) (k := fun _ ↦ Lf) (a := 0) (b := T)
      (C := (L₂ * C₁ ^ 2 + M_U * Lg * C₁) * ε ^ 2 * T)
      hw_cont.norm (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hLf_nn) (fun t ht ↦ ?_)
    · intro t ht
      have h := hgr t ht
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
      have hexp : Real.exp (t * Lf) ≤ Real.exp (Lf * T) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.2, hLf_nn])
      calc ‖w t‖
        _ ≤ ((L₂ * C₁ ^ 2 + M_U * Lg * C₁) * ε ^ 2 * T) * Real.exp (t * Lf) := h
        _ ≤ ((L₂ * C₁ ^ 2 + M_U * Lg * C₁) * ε ^ 2 * T) * Real.exp (Lf * T) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = C₂ * ε ^ 2 := by dsimp only [C₂]; ring
    · have hi1 : IntervalIntegrable (fun s ↦ f₀ (θ s) + (ε * u s) • g (θ s)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (((hf_int θ hθ_cont).add (hg_u_int θ hθ_cont hθ_cb)).mono_set (Icc_subset_Icc_right ht.2))
      have hi0 : IntervalIntegrable (fun s ↦ f₀ (θ0 s)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hf_int θ0 hθ0_cont).mono_set (Icc_subset_Icc_right ht.2))
      have hi_var : IntervalIntegrable (fun s ↦ fderiv ℝ f₀ (θ0 s) (θ1 s) + u s • g (θ0 s))
          volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (((linearVar_caratheodory hT hf₀_c1 hg.continuous hθ0_cont hu_meas
            ⟨M_U, hu_bd⟩).integrableOn_comp hθ1_cont).mono_set (Icc_subset_Icc_right ht.2))
      have hi_var' : IntervalIntegrable
          (fun s ↦ ε • (fderiv ℝ f₀ (θ0 s) (θ1 s) + u s • g (θ0 s))) volume 0 t :=
        hi_var.smul ε
      have hw_eq : w t = ∫ s in (0 : ℝ)..t,
          (fderiv ℝ f₀ (θ0 s) (w s) +
            (f₀ (θ s) - f₀ (θ0 s) - fderiv ℝ f₀ (θ0 s) (θ s - θ0 s)) +
            (ε * u s) • (g (θ s) - g (θ0 s))) := by
        dsimp only [w]
        rw [hθ_sol t ht, hθ0_sol t ht, hθ1_sol t ht, ← intervalIntegral.integral_smul,
          show (x₀ + ∫ s in (0 : ℝ)..t, (f₀ (θ s) + (ε * u s) • g (θ s))) -
              ((x₀ + ∫ s in (0 : ℝ)..t, f₀ (θ0 s)) +
                ∫ s in (0 : ℝ)..t, ε • (fderiv ℝ f₀ (θ0 s) (θ1 s) + u s • g (θ0 s))) =
              ((∫ s in (0 : ℝ)..t, (f₀ (θ s) + (ε * u s) • g (θ s))) -
                ∫ s in (0 : ℝ)..t, f₀ (θ0 s)) -
                ∫ s in (0 : ℝ)..t, ε • (fderiv ℝ f₀ (θ0 s) (θ1 s) + u s • g (θ0 s)) by abel,
          ← intervalIntegral.integral_sub hi1 hi0,
          ← intervalIntegral.integral_sub (hi1.sub hi0) hi_var']
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hlin : fderiv ℝ f₀ (θ0 s) (θ s - (θ0 s + ε • θ1 s)) =
            fderiv ℝ f₀ (θ0 s) (θ s - θ0 s) - ε • fderiv ℝ f₀ (θ0 s) (θ1 s) := by
          rw [show θ s - (θ0 s + ε • θ1 s) = (θ s - θ0 s) - ε • θ1 s by abel, map_sub, map_smul]
        rw [hlin, smul_add, smul_sub, smul_smul]
        abel
      rw [hw_eq]
      have hdom1 : IntervalIntegrable (fun s ↦ Lf * ‖w s‖) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (((hw_cont.norm.integrableOn_Icc).mono_set (Icc_subset_Icc_right ht.2)).const_mul Lf)
      have hdom : IntervalIntegrable
          (fun s ↦ Lf * ‖w s‖ + (L₂ * C₁ ^ 2 + M_U * Lg * C₁) * ε ^ 2) volume 0 t :=
        hdom1.add intervalIntegrable_const
      have hpt : ∀ᵐ s, s ∈ Ioc 0 t →
          ‖fderiv ℝ f₀ (θ0 s) (w s) +
            (f₀ (θ s) - f₀ (θ0 s) - fderiv ℝ f₀ (θ0 s) (θ s - θ0 s)) +
            (ε * u s) • (g (θ s) - g (θ0 s))‖ ≤
            Lf * ‖w s‖ + (L₂ * C₁ ^ 2 + M_U * Lg * C₁) * ε ^ 2 := by
        refine Eventually.of_forall fun s hs ↦ ?_
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        have h1 : ‖fderiv ℝ f₀ (θ0 s) (w s)‖ ≤ Lf * ‖w s‖ :=
          ((fderiv ℝ f₀ (θ0 s)).le_opNorm (w s)).trans
            (mul_le_mul_of_nonneg_right ((hLf₀ (θ0 s) (hθ0_cb s hsT)).trans (le_max_left _ _))
              (norm_nonneg _))
        have h2 : ‖f₀ (θ s) - f₀ (θ0 s) - fderiv ℝ f₀ (θ0 s) (θ s - θ0 s)‖ ≤
            L₂ * C₁ ^ 2 * ε ^ 2 := by
          have htay := norm_sub_fderiv_le_of_lipschitzOn_fderiv (convex_closedBall (0 : E) R) hf₀
            hdf₀_lip (θ0 s) (hθ0_cb s hsT) (θ s) (hθ_cb s hsT)
          have hsq : ‖θ s - θ0 s‖ ^ 2 ≤ (C₁ * |ε|) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hbound1 s hsT) 2
          calc ‖f₀ (θ s) - f₀ (θ0 s) - fderiv ℝ f₀ (θ0 s) (θ s - θ0 s)‖
            _ ≤ L₂ * ‖θ s - θ0 s‖ ^ 2 := htay
            _ ≤ L₂ * (C₁ * |ε|) ^ 2 := mul_le_mul_of_nonneg_left hsq hL₂_nn
            _ = L₂ * C₁ ^ 2 * ε ^ 2 := by rw [mul_pow, sq_abs]; ring
        have h3 : ‖(ε * u s) • (g (θ s) - g (θ0 s))‖ ≤ M_U * Lg * C₁ * ε ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          have hgl := hg_lip _ (hθ_cb s hsT) _ (hθ0_cb s hsT)
          have hgl' : ‖g (θ s) - g (θ0 s)‖ ≤ Lg * (C₁ * |ε|) :=
            hgl.trans (mul_le_mul_of_nonneg_left (hbound1 s hsT) hLg_nn)
          have hprod : |ε| * |u s| * ‖g (θ s) - g (θ0 s)‖ ≤ |ε| * M_U * (Lg * (C₁ * |ε|)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hu_bd s hsT) (abs_nonneg ε)) hgl'
              (norm_nonneg _) (by positivity)
          exact hprod.trans_eq (by
            have : |ε| * |ε| = ε ^ 2 := by rw [← sq, sq_abs]
            calc |ε| * M_U * (Lg * (C₁ * |ε|)) = M_U * Lg * C₁ * (|ε| * |ε|) := by ring
              _ = M_U * Lg * C₁ * ε ^ 2 := by rw [this])
        calc ‖fderiv ℝ f₀ (θ0 s) (w s) +
              (f₀ (θ s) - f₀ (θ0 s) - fderiv ℝ f₀ (θ0 s) (θ s - θ0 s)) +
              (ε * u s) • (g (θ s) - g (θ0 s))‖
          _ ≤ ‖fderiv ℝ f₀ (θ0 s) (w s) +
                (f₀ (θ s) - f₀ (θ0 s) - fderiv ℝ f₀ (θ0 s) (θ s - θ0 s))‖ +
              ‖(ε * u s) • (g (θ s) - g (θ0 s))‖ := norm_add_le _ _
          _ ≤ ‖fderiv ℝ f₀ (θ0 s) (w s)‖ +
              ‖f₀ (θ s) - f₀ (θ0 s) - fderiv ℝ f₀ (θ0 s) (θ s - θ0 s)‖ +
              ‖(ε * u s) • (g (θ s) - g (θ0 s))‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ Lf * ‖w s‖ + L₂ * C₁ ^ 2 * ε ^ 2 + M_U * Lg * C₁ * ε ^ 2 := by linarith
          _ = Lf * ‖w s‖ + (L₂ * C₁ ^ 2 + M_U * Lg * C₁) * ε ^ 2 := by ring
      have hn := intervalIntegral.norm_integral_le_of_norm_le ht.1 hpt hdom
      rw [intervalIntegral.integral_add hdom1 intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hn
      have ht_le : t * ((L₂ * C₁ ^ 2 + M_U * Lg * C₁) * ε ^ 2) ≤
          (L₂ * C₁ ^ 2 + M_U * Lg * C₁) * ε ^ 2 * T := by
        have := mul_le_mul_of_nonneg_right ht.2
          (show 0 ≤ (L₂ * C₁ ^ 2 + M_U * Lg * C₁) * ε ^ 2 by positivity)
        linarith
      linarith
  have hT_mem : T ∈ Icc 0 T := right_mem_Icc.mpr hT
  have hcost1 : |Φ (θ T) - (Φ (θ0 T) - ε * inner ℝ (p0 T) (θ1 T))| ≤ C₃ * ε ^ 2 := by
    have hpT : p0 T = -gradient Φ (θ0 T) := linearAdjointTraj_terminal f₀ Φ θ0 T hT hf₀_c1 hθ0_cont
    rw [hpT, inner_neg_left, mul_neg, sub_neg_eq_add]
    have htay : |Φ (θ T) - Φ (θ0 T) - inner ℝ (gradient Φ (θ0 T)) (θ T - θ0 T)| ≤
        LΦ * C₁ ^ 2 * ε ^ 2 := by
      have hb := abs_sub_inner_gradient_le_of_lipschitzOn_gradient (convex_closedBall (0 : E) R)
        hΦ hgrad_lip (θ0 T) (hθ0_cb T hT_mem) (θ T) (hθ_cb T hT_mem)
      have hsq : ‖θ T - θ0 T‖ ^ 2 ≤ (C₁ * |ε|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hbound1 T hT_mem) 2
      exact hb.trans
        ((mul_le_mul_of_nonneg_left hsq hLΦ_nn).trans_eq (by rw [mul_pow, sq_abs]; ring))
    have hlin : |inner ℝ (gradient Φ (θ0 T)) (θ T - (θ0 T + ε • θ1 T))| ≤ MΦ * C₂ * ε ^ 2 :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul
        ((hMΦ₀ (θ0 T) (hθ0_cb T hT_mem)).trans (le_max_left _ _))
        (hbound2 T hT_mem) (norm_nonneg _) hMΦ_nn |>.trans_eq (by ring))
    have hid : Φ (θ T) - (Φ (θ0 T) + ε * inner ℝ (gradient Φ (θ0 T)) (θ1 T)) =
        (Φ (θ T) - Φ (θ0 T) - inner ℝ (gradient Φ (θ0 T)) (θ T - θ0 T)) +
          inner ℝ (gradient Φ (θ0 T)) (θ T - (θ0 T + ε • θ1 T)) := by
      have : inner ℝ (gradient Φ (θ0 T)) (θ T - (θ0 T + ε • θ1 T)) =
          inner ℝ (gradient Φ (θ0 T)) (θ T - θ0 T) - ε * inner ℝ (gradient Φ (θ0 T)) (θ1 T) := by
        rw [show θ T - (θ0 T + ε • θ1 T) = (θ T - θ0 T) - ε • θ1 T by abel,
          inner_sub_right, inner_smul_right]
      linarith
    rw [hid]
    exact (abs_add_le _ _).trans (by dsimp only [C₃]; linarith)
  have hcost2 : |Φ (θ T) - (Φ (θ0 T) - ε * ∫ t in (0 : ℝ)..T, u t * inner ℝ (p0 t) (g (θ0 t)))| ≤
      C₃ * ε ^ 2 := by
    rwa [← linearAdjoint_inner_linearVarTraj f₀ g Φ θ0 u T hT hf₀_c1 hg.continuous hθ0_cont
      hu_meas ⟨M_U, hu_bd⟩]
  exact ⟨hbound1, hbound2, hcost1, hcost2⟩

end PerturbedTraj

section ConvergenceRate

/-- Set of attainable terminal costs `Φ(θ(T))` over `U`-valued measurable controls whose
controlled trajectory stays strictly inside `Metric.ball 0 R` on `[0, T]`. -/
def perturbedTerminalCostSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f₀ g : E → E) (Φ : E → ℝ) (U : Set ℝ) (R T : ℝ) (x₀ : E) (ε : ℝ) : Set ℝ :=
  { c : ℝ | ∃ (u : ℝ → ℝ) (θ : ℝ → E),
      AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, u t ∈ U) ∧
      ContinuousOn θ (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, θ t ∈ Metric.ball (0 : E) R) ∧
      (∀ t ∈ Icc 0 T, θ t = x₀ + ∫ s in (0 : ℝ)..t, (f₀ (θ s) + (ε * u s) • g (θ s))) ∧
      c = Φ (θ T) }

/-- Quantitative `O(ε²)` suboptimality bound for any zeroth-order Hamiltonian-maximizing control
`u0` against any other `U`-valued control `u` on `[0, T]`. -/
theorem zerothControlCost_sub_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {f₀ g : E → E} {Φ : E → ℝ} {U : Set ℝ} {R₀ R T M_U : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hT : 0 ≤ T) (hMU : 0 ≤ M_U)
    (hf₀ : ContDiff ℝ 2 f₀) (hg : ContDiff ℝ 1 g) (hΦ : ContDiff ℝ 2 Φ)
    (hU_abs : ∀ v ∈ U, |v| ≤ M_U)
    (x₀ : E) (θ0 : ℝ → E)
    (hθ0_cont : ContinuousOn θ0 (Icc 0 T))
    (hθ0_sol : ∀ t ∈ Icc 0 T, θ0 t = x₀ + ∫ s in (0 : ℝ)..t, f₀ (θ0 s))
    (hθ0_bd : ∀ t ∈ Icc 0 T, ‖θ0 t‖ < R₀)
    (u0 : ℝ → ℝ) (hu0_meas : AEStronglyMeasurable u0 (volume.restrict (Icc 0 T)))
    (hu0_mem : ∀ t ∈ Icc 0 T, u0 t ∈ U)
    (hu0_max : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ U,
      v * inner ℝ (linearAdjointTraj f₀ Φ θ0 T hT (hf₀.of_le one_le_two) hθ0_cont t) (g (θ0 t)) ≤
        u0 t *
          inner ℝ (linearAdjointTraj f₀ Φ θ0 T hT (hf₀.of_le one_le_two) hθ0_cont t) (g (θ0 t))) :
    ∃ C_sub ≥ 0, ∀ ε : ℝ, 0 ≤ ε →
      ∀ (θ_u0 : ℝ → E), ContinuousOn θ_u0 (Icc 0 T) →
        (∀ t ∈ Icc 0 T, θ_u0 t ∈ Metric.ball (0 : E) R) →
        (∀ t ∈ Icc 0 T, θ_u0 t = x₀ + ∫ s in (0 : ℝ)..t, (f₀ (θ_u0 s) + (ε * u0 s) • g (θ_u0 s))) →
        ∀ (u : ℝ → ℝ) (θ : ℝ → E),
          AEStronglyMeasurable u (volume.restrict (Icc 0 T)) →
          (∀ t ∈ Icc 0 T, u t ∈ U) →
          ContinuousOn θ (Icc 0 T) →
          (∀ t ∈ Icc 0 T, θ t ∈ Metric.ball (0 : E) R) →
          (∀ t ∈ Icc 0 T, θ t = x₀ + ∫ s in (0 : ℝ)..t, (f₀ (θ s) + (ε * u s) • g (θ s))) →
          Φ (θ_u0 T) - Φ (θ T) ≤ C_sub * ε ^ 2 := by
  obtain ⟨C₁, C₂, C₃, _, _, hC3, hexp⟩ := exists_perturbed_expansion_constants
    (f₀ := f₀) (g := g) (Φ := Φ) (hR₀.trans hR) hf₀ hg hΦ hT hMU
  let p0 := linearAdjointTraj f₀ Φ θ0 T hT (hf₀.of_le one_le_two) hθ0_cont
  have hp0_cont : ContinuousOn p0 (Icc 0 T) :=
    continuousOn_linearAdjointTraj f₀ Φ θ0 T hT (hf₀.of_le one_le_two) hθ0_cont
  have hψ_cont : ContinuousOn (fun t ↦ inner ℝ (p0 t) (g (θ0 t))) (Icc 0 T) :=
    hp0_cont.inner (hg.continuous.comp_continuousOn hθ0_cont)
  obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont
  have hθ0_cb : ∀ t ∈ Icc 0 T, θ0 t ∈ Metric.closedBall (0 : E) R := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hθ0_bd t ht).le.trans hR.le
  refine ⟨2 * C₃, by positivity,
    fun ε hε θ_u0 hθu0_c hθu0_b hθu0_s u θ hu_m hu_mem hθ_c hθ_b hθ_s ↦ ?_⟩
  have hb_u0 := (hexp x₀ θ0 hθ0_cont hθ0_sol hθ0_cb ε u0 hu0_meas
    (fun t ht ↦ hU_abs (u0 t) (hu0_mem t ht)) θ_u0 hθu0_c hθu0_s
    (fun t ht ↦ Metric.ball_subset_closedBall (hθu0_b t ht))).2.2.2
  have hb_u := (hexp x₀ θ0 hθ0_cont hθ0_sol hθ0_cb ε u hu_m
    (fun t ht ↦ hU_abs (u t) (hu_mem t ht)) θ hθ_c hθ_s
    (fun t ht ↦ Metric.ball_subset_closedBall (hθ_b t ht))).2.2.2
  have hint_fn : ∀ (w : ℝ → ℝ), AEStronglyMeasurable w (volume.restrict (Icc 0 T)) →
      (∀ t ∈ Icc 0 T, w t ∈ U) →
      IntervalIntegrable (fun t ↦ w t * inner ℝ (p0 t) (g (θ0 t))) volume 0 T := fun w hw hwU ↦ by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ?_
    refine (integrableOn_const (C := M_U * max Mψ 0) (hs := measure_Icc_lt_top.ne)).mono'
      (hw.mul (hψ_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hU_abs (w t) (hwU t ht)) ((hMψ t ht).trans (le_max_left _ _))
      (abs_nonneg _) hMU
  have hint_le : (∫ t in (0 : ℝ)..T, u t * inner ℝ (p0 t) (g (θ0 t))) ≤
      ∫ t in (0 : ℝ)..T, u0 t * inner ℝ (p0 t) (g (θ0 t)) := by
    refine intervalIntegral.integral_mono_ae_restrict hT (hint_fn u hu_m hu_mem)
      (hint_fn u0 hu0_meas hu0_mem) ?_
    filter_upwards [hu0_max, ae_restrict_mem measurableSet_Icc] with t ht ht_mem
    exact ht (u t) (hu_mem t ht_mem)
  have hmul_le : ε * (∫ t in (0 : ℝ)..T, u t * inner ℝ (p0 t) (g (θ0 t))) ≤
      ε * ∫ t in (0 : ℝ)..T, u0 t * inner ℝ (p0 t) (g (θ0 t)) :=
    mul_le_mul_of_nonneg_left hint_le hε
  linarith [(abs_le.mp hb_u0).2, (abs_le.mp hb_u).1]

/-- Quantitative `O(ε²)` gap between `sInf (perturbedTerminalCostSet ...)` and the cost of the
zeroth-order Hamiltonian-maximizing control `u0`. -/
theorem abs_optimalCost_sub_zerothControlCost_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {f₀ g : E → E} {Φ : E → ℝ} {U : Set ℝ} {R₀ R T M_U : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hT : 0 ≤ T) (hMU : 0 ≤ M_U)
    (hf₀ : ContDiff ℝ 2 f₀) (hg : ContDiff ℝ 1 g) (hΦ : ContDiff ℝ 2 Φ)
    (hU_abs : ∀ v ∈ U, |v| ≤ M_U)
    (x₀ : E) (θ0 : ℝ → E)
    (hθ0_cont : ContinuousOn θ0 (Icc 0 T))
    (hθ0_sol : ∀ t ∈ Icc 0 T, θ0 t = x₀ + ∫ s in (0 : ℝ)..t, f₀ (θ0 s))
    (hθ0_bd : ∀ t ∈ Icc 0 T, ‖θ0 t‖ < R₀)
    (u0 : ℝ → ℝ) (hu0_meas : AEStronglyMeasurable u0 (volume.restrict (Icc 0 T)))
    (hu0_mem : ∀ t ∈ Icc 0 T, u0 t ∈ U)
    (hu0_max : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ U,
      v * inner ℝ (linearAdjointTraj f₀ Φ θ0 T hT (hf₀.of_le one_le_two) hθ0_cont t) (g (θ0 t)) ≤
        u0 t *
          inner ℝ (linearAdjointTraj f₀ Φ θ0 T hT (hf₀.of_le one_le_two) hθ0_cont t) (g (θ0 t))) :
    ∃ (ε₀ C_inf : ℝ), 0 < ε₀ ∧ 0 ≤ C_inf ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
        ∀ (θ_u0 : ℝ → E), ContinuousOn θ_u0 (Icc 0 T) →
          (∀ t ∈ Icc 0 T, θ_u0 t ∈ Metric.ball (0 : E) R) →
          (∀ t ∈ Icc 0 T,
            θ_u0 t = x₀ + ∫ s in (0 : ℝ)..t, (f₀ (θ_u0 s) + (ε * u0 s) • g (θ_u0 s))) →
          |sInf (perturbedTerminalCostSet f₀ g Φ U R T x₀ ε) - Φ (θ_u0 T)| ≤ C_inf * ε ^ 2 := by
  obtain ⟨C_sub, hC_sub, hsub⟩ := zerothControlCost_sub_le (f₀ := f₀) (g := g) (Φ := Φ)
    hR₀ hR hT hMU hf₀ hg hΦ hU_abs x₀ θ0 hθ0_cont hθ0_sol hθ0_bd u0 hu0_meas hu0_mem hu0_max
  refine ⟨1, C_sub, zero_lt_one, hC_sub, fun ε hε _ θ_u0 hθu0_c hθu0_b hθu0_s ↦ ?_⟩
  let S := perturbedTerminalCostSet f₀ g Φ U R T x₀ ε
  have hmem : Φ (θ_u0 T) ∈ S := ⟨u0, θ_u0, hu0_meas, hu0_mem, hθu0_c, hθu0_b, hθu0_s, rfl⟩
  have hlb : ∀ c ∈ S, Φ (θ_u0 T) - C_sub * ε ^ 2 ≤ c := by
    rintro c ⟨u, θ, hu_m, hu_mem, hθ_c, hθ_b, hθ_s, rfl⟩
    have h := hsub ε hε θ_u0 hθu0_c hθu0_b hθu0_s u θ hu_m hu_mem hθ_c hθ_b hθ_s
    linarith
  have hbdd : BddBelow S := ⟨Φ (θ_u0 T) - C_sub * ε ^ 2, hlb⟩
  have h1 : sInf S ≤ Φ (θ_u0 T) := csInf_le hbdd hmem
  have h2 : Φ (θ_u0 T) - C_sub * ε ^ 2 ≤ sInf S := le_csInf ⟨Φ (θ_u0 T), hmem⟩ hlb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ConvergenceRate

end Dynamics
