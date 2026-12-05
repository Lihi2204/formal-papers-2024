module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel R. Barrenechea, Tristan Pryer, Alex
   Trenam, "A nodally bound-preserving discontinuous Galerkin method for the drift-diffusion
   equation", arXiv:2410.05040v1, https://arxiv.org/abs/2410.05040v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2410_05040.Domain
public import Papers.arxiv_2410_05040.SemiDiscrete
public import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.PDE.Parabolic.EnergyEstimate
import TauCeti.Analysis.PDE.Parabolic.Existence
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Section 2: Continuous Drift-Diffusion PDE, Well-Posedness, and Energy Identity

This module formalizes the continuous drift-diffusion initial-boundary value problem of Section 2
(`sec:pde`, `\eqref{eq:drift-diffusion}`) of Barrenechea, Pryer, and Trenam (`arXiv:2410.05040`),
together with its well-posedness and `L²`-energy dissipation identity:

* `IsDriftDiffusionVariationalSol` and `IsDriftDiffusionWeakSol`: variational and weak
  formulations of `\eqref{eq:drift-diffusion}` in `L²(0, T; H¹₀(Ω)) ∩ H¹(0, T; H⁻¹(Ω))`,
  together with their equivalence (`isDriftDiffusionVariationalSol_of_weakSol`,
  `exists_weakSol_of_variationalSol`).
* `exists_isDriftDiffusionWeakSol`, `isDriftDiffusionWeakSol_ae_eq`,
  `isDriftDiffusionWeakSol_eqOn`, `driftDiffusionWellPosedness`, `driftDiffusionSolU`,
  `driftDiffusionSolDeriv`, `driftDiffusionSolW`, `driftDiffusionSol_spec`,
  `driftDiffusionSol_variational`, and `driftDiffusionSolLinfty*`
  (`lem:drift-diffusion-well-posedness`): existence and uniqueness of weak and variational
  solutions for arbitrary `ψ ∈ W^{2,∞}(Ω)` and `u₀ ∈ L²(Ω)` (and `L^∞(Ω)` on bounded domains).
* `half_norm_sq_sub_eq_integral`, `ae_hasDerivAt_half_norm_sq`, `ae_deriv_half_norm_sq_eq`, and
  `norm_sq_le_of_le_of_laplacian_nonpos` (`lem:drift-diffusion-pde-energy`): integral and a.e.
  differential energy identities on `(0, T)` and monotone `L²`-energy decay when `Δψ ≤ 0` a.e.

## Source correspondence

Anchored to `BAIL_proceedings_clean.tex`:
* `\label{eq:IBVP}` and `\label{eq:drift-diffusion}`:
  `IsDriftDiffusionVariationalSol`, `IsDriftDiffusionWeakSol`.
* `\label{lem:drift-diffusion-well-posedness}`: `exists_isDriftDiffusionWeakSol`,
  `isDriftDiffusionWeakSol_ae_eq`, `isDriftDiffusionWeakSol_eqOn`,
  `driftDiffusionWellPosedness`, `driftDiffusionSolU`, `driftDiffusionSolDeriv`,
  `driftDiffusionSolW`, `driftDiffusionSol_spec`, `driftDiffusionSol_variational`,
  `driftDiffusionSolLinftyU`, `driftDiffusionSolLinftyDeriv`, `driftDiffusionSolLinftyW`,
  `driftDiffusionSolLinfty_spec`, `driftDiffusionWellPosedness_linfty`.
* `\label{lem:drift-diffusion-pde-energy}`: `half_norm_sq_sub_eq_integral`,
  `ae_hasDerivAt_half_norm_sq`, `ae_deriv_half_norm_sq_eq`,
  `norm_sq_le_of_le_of_laplacian_nonpos`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_05040

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal RealInnerProductSpace Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private abbrev L2Ω {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

private abbrev H10Ω {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  TauCeti.W1p0 volume Ω 2

private abbrev valΩ {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (v : H10Ω Ω) : L2Ω Ω :=
  TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)

/-! ### 1. Abstract Gelfand-Triple Helpers -/

section AbstractGelfand

private lemma continuous_memLp_Ioo {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {g : ℝ → E} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Ioo 0 T)) :=
  (ContinuousOn.memLp_top_restrict_of_subset_isCompact hg.continuousOn isCompact_Icc
    measurableSet_Ioo Ioo_subset_Icc_self).mono_exponent le_top

private lemma hasWeakLineDerivOn_gelfandDual_contDiff_abs {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) {T : ℝ} {φ : ℝ → V} (hφ : ContDiff ℝ 1 φ) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (φ t))) (fun t ↦ ι.gelfandDual (ι (deriv φ t))) 1 := by
  let L : V →L[ℝ] StrongDual ℝ V := ι.gelfandDual.comp ι
  refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    ((L.continuous.comp hφ.continuous).locallyIntegrable.locallyIntegrableOn _)
    ((L.continuous.comp (hφ.continuous_deriv le_rfl)).locallyIntegrable.locallyIntegrableOn _)
    fun t _ ↦ ?_
  have hd : HasLineDerivAt ℝ (⇑L ∘ φ) (L (deriv φ t)) t 1 := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      ((L.hasFDerivAt.comp_hasDerivAt t
        (hφ.differentiable one_ne_zero t).hasDerivAt).hasFDerivAt).hasLineDerivAt 1
  exact hd

private lemma variational_integral_of_weak_abs {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (Aform : V → V → ℝ) {T : ℝ} (hT : 0 < T) {u₀ : H}
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V} {w : ℝ → H}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo 0 T)))
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (heq : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : V, u' t v + Aform (u t) v = 0)
    (hw_cont : ContinuousOn w (Icc 0 T))
    (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo 0 T)] w)
    (hw0 : w 0 = u₀) {φ : ℝ → V} (hφ : ContDiff ℝ 1 φ) (hφT : φ T = 0) :
    ∫ t in Ioo 0 T, (Aform (u t) (φ t) - ⟪ι (u t), ι (deriv φ t)⟫_ℝ) = ⟪u₀, ι (φ 0)⟫_ℝ := by
  let L : V →L[ℝ] StrongDual ℝ V := ι.gelfandDual.comp ι
  have hφ_mem : MemLp φ 2 (volume.restrict (Ioo 0 T)) := continuous_memLp_Ioo hφ.continuous
  have hφ'_mem : MemLp (fun t ↦ ι.gelfandDual (ι (deriv φ t))) 2
      (volume.restrict (Ioo 0 T)) :=
    continuous_memLp_Ioo (L.continuous.comp (hφ.continuous_deriv le_rfl))
  have hq_cont : ContinuousOn (fun t ↦ ι (φ t)) (Icc 0 T) :=
    (ι.continuous.comp hφ.continuous).continuousOn
  have hibp := hweak.inner_sub_inner_eq_integral_of_gelfandDual
    (hasWeakLineDerivOn_gelfandDual_contDiff_abs ι hφ) hu hu' hφ_mem hφ'_mem hw_cont hq_cont hae
    EventuallyEq.rfl (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
  have hae_int : (fun r ↦ u' r (φ r) + (ι.gelfandDual (ι (deriv φ r))) (u r)) =ᵐ[
      volume.restrict (Ioo 0 T)]
      fun r ↦ -(Aform (u r) (φ r) - ⟪ι (u r), ι (deriv φ r)⟫_ℝ) := by
    filter_upwards [heq] with r hr
    have hrv := hr (φ r)
    rw [ContinuousLinearMap.gelfandDual_apply, real_inner_comm]
    linarith
  rw [hφT, map_zero, inner_zero_right, zero_sub, hw0,
    intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
    integral_congr_ae hae_int, integral_neg] at hibp
  linarith

private lemma exists_weakSol_of_variationalSol_abs {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : V →L[ℝ] H) (hι : DenseRange ι) (Aop : V →L[ℝ] StrongDual ℝ V)
    {T : ℝ} (hT : 0 < T) {u₀ : H} {u : ℝ → V}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hvar : ∀ φ : ℝ → V, ContDiff ℝ 1 φ → φ T = 0 →
      ∫ t in Ioo 0 T, (Aop (u t) (φ t) - ⟪ι (u t), ι (deriv φ t)⟫_ℝ) = ⟪u₀, ι (φ 0)⟫_ℝ) :
    ∃ (u' : ℝ → StrongDual ℝ V) (w : ℝ → H),
      MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ ι.gelfandDual (ι (u t))) u' 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : V, u' t v + Aop (u t) v = 0) ∧
      ContinuousOn w (Icc 0 T) ∧
      (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo 0 T)] w ∧
      w 0 = u₀ := by
  have hvar' : ∀ φ : ℝ → V, ContDiff ℝ 1 φ → φ T = 0 →
      ∫ t in Ioo 0 T, (Aop (u t) (φ t) - ⟪ι (u t), ι (deriv φ t)⟫_ℝ) =
        (∫ t in Ioo 0 T, (0 : ℝ → StrongDual ℝ V) t (φ t)) + ⟪u₀, ι (φ 0)⟫_ℝ := fun φ hφ hφT ↦ by
    simpa only [Pi.zero_apply, zero_apply, integral_zero, zero_add] using hvar φ hφ hφT
  have hweak := TauCeti.hasWeakLineDerivOn_gelfandDual_of_forall_setIntegral_eq_add_inner
    (A := fun _ ↦ Aop) (Λ := ‖Aop‖) (f := (0 : ℝ → StrongDual ℝ V)) (a := 0) (b := T) (ι := ι)
    (fun _ _ ↦ aestronglyMeasurable_const) (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    MemLp.zero hu hvar'
  have hu'_mem : MemLp (fun t ↦ (0 : ℝ → StrongDual ℝ V) t - Aop (u t)) 2
      (volume.restrict (Ioo 0 T)) :=
    MemLp.zero.sub (Aop.comp_memLp' hu)
  obtain ⟨w, hw_cont, hae⟩ := hweak.exists_continuousOn_ae_eq_of_gelfandDual hu hu'_mem
  have hg := TauCeti.gelfandDual_eq_of_forall_setIntegral_eq_add_inner
    (A := fun _ ↦ Aop) (Λ := ‖Aop‖) (f := (0 : ℝ → StrongDual ℝ V)) (a := 0) (b := T) (ι := ι) hT
    (fun _ _ ↦ aestronglyMeasurable_const) (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    MemLp.zero hu hvar' hw_cont hae
  have hw0 : w 0 = u₀ := ContinuousLinearMap.gelfandDual_injective _ hι hg
  have heq : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : V,
      ((0 : ℝ → StrongDual ℝ V) t - Aop (u t)) v + Aop (u t) v = 0 :=
    Filter.Eventually.of_forall fun t v ↦ by simp only [Pi.zero_apply, sub_apply, zero_apply]; ring
  exact ⟨fun t ↦ (0 : ℝ → StrongDual ℝ V) t - Aop (u t), w, hu'_mem, hweak, heq, hw_cont, hae,
    hw0⟩

private lemma exists_weakSol_abs {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : V →L[ℝ] H) (hι : DenseRange ι) (Aop : V →L[ℝ] StrongDual ℝ V)
    {α β : ℝ} (hα : 0 < α) (hgard : ∀ v : V, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ Aop v v)
    {T : ℝ} (hT : 0 < T) (u₀ : H) :
    ∃ (u : ℝ → V) (u' : ℝ → StrongDual ℝ V) (w : ℝ → H),
      MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
      MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ ι.gelfandDual (ι (u t))) u' 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : V, u' t v + Aop (u t) v = 0) ∧
      ContinuousOn w (Icc 0 T) ∧
      (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo 0 T)] w ∧
      w 0 = u₀ := by
  obtain ⟨u, w, hu, hu', hweak, hw_cont, hae, hw0⟩ := TauCeti.exists_hasWeakLineDerivOn_gelfandDual
    (A := fun _ ↦ Aop) (f := (0 : ℝ → StrongDual ℝ V)) (α := α) (β := β) (Λ := ‖Aop‖)
    hι hT.le (fun _ _ ↦ aestronglyMeasurable_const) (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    hα (Filter.Eventually.of_forall fun _ ↦ hgard) MemLp.zero u₀
  have hu'eq : (fun t ↦ (0 : ℝ → StrongDual ℝ V) t - Aop (u t)) = fun t ↦ -Aop (u t) :=
    funext fun t ↦ zero_sub (Aop (u t))
  rw [hu'eq] at hweak hu'
  have heq : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : V, (-Aop (u t)) v + Aop (u t) v = 0 :=
    Filter.Eventually.of_forall fun t v ↦ by simp only [neg_apply]; ring
  exact ⟨u, fun t ↦ -Aop (u t), w, hu, hu', hweak, heq, hw_cont, hae, hw0⟩

private lemma eqOn_weakSol_abs {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} {Aop : V →L[ℝ] StrongDual ℝ V}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hgard : ∀ v : V, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ Aop v v)
    {T : ℝ} {u₀ : H} {u₁ u₂ : ℝ → V} {u₁' u₂' : ℝ → StrongDual ℝ V} {w₁ w₂ : ℝ → H}
    (h1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u₁ t))) u₁' 1)
    (h2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo 0 T)))
    (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo 0 T)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo 0 T)))
    (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo 0 T)))
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), u₁' t + Aop (u₁ t) = 0)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), u₂' t + Aop (u₂ t) = 0)
    (hw₁ : ContinuousOn w₁ (Icc 0 T))
    (hae₁ : (fun t ↦ ι (u₁ t)) =ᵐ[volume.restrict (Ioo 0 T)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc 0 T))
    (hae₂ : (fun t ↦ ι (u₂ t)) =ᵐ[volume.restrict (Ioo 0 T)] w₂)
    (h01 : w₁ 0 = u₀) (h02 : w₂ 0 = u₀) :
    EqOn w₁ w₂ (Icc 0 T) := by
  rcases le_or_gt T 0 with hT0 | _
  · intro t ht
    rw [le_antisymm (ht.2.trans hT0) ht.1, h01, h02]
  exact TauCeti.HasWeakLineDerivOn.eqOn_of_gelfandDual
    (A := fun _ ↦ Aop) (f := (0 : ℝ → StrongDual ℝ V)) h1 h2 hu₁ hu₁' hu₂ hu₂' hα hβ
    (Filter.Eventually.of_forall fun _ ↦ hgard) heq₁ heq₂ hw₁ hae₁ hw₂ hae₂ (h01.trans h02.symm)

private lemma ae_eq_weakSol_abs {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} {Aop : V →L[ℝ] StrongDual ℝ V}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hgard : ∀ v : V, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ Aop v v)
    {T : ℝ} {u₀ : H} {u₁ u₂ : ℝ → V} {u₁' u₂' : ℝ → StrongDual ℝ V} {w₁ w₂ : ℝ → H}
    (h1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u₁ t))) u₁' 1)
    (h2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo 0 T)))
    (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo 0 T)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo 0 T)))
    (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo 0 T)))
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), u₁' t + Aop (u₁ t) = 0)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), u₂' t + Aop (u₂ t) = 0)
    (hw₁ : ContinuousOn w₁ (Icc 0 T))
    (hae₁ : (fun t ↦ ι (u₁ t)) =ᵐ[volume.restrict (Ioo 0 T)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc 0 T))
    (hae₂ : (fun t ↦ ι (u₂ t)) =ᵐ[volume.restrict (Ioo 0 T)] w₂)
    (h01 : w₁ 0 = u₀) (h02 : w₂ 0 = u₀) :
    u₁ =ᵐ[volume.restrict (Ioo 0 T)] u₂ :=
  TauCeti.HasWeakLineDerivOn.ae_eq_of_gelfandDual
    (A := fun _ ↦ Aop) (f := (0 : ℝ → StrongDual ℝ V)) h1 h2 hu₁ hu₁' hu₂ hu₂' hα hβ
    (Filter.Eventually.of_forall fun _ ↦ hgard) heq₁ heq₂ hw₁ hae₁ hw₂ hae₂ (h01.trans h02.symm)

end AbstractGelfand

/-! ### 2. Weak & Variational Formulations (`\eqref{eq:drift-diffusion}`) -/

section WeakFormulation

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Variational formulation of `\eqref{eq:drift-diffusion}` on `(0, T)`: `u ∈ L²(0, T; H¹₀(Ω))`
satisfies `∫₀ᵀ (a(u, φ) + b(u, φ) - ⟨u, ∂ₜφ⟩_{L²(Ω)}) dt = ⟨u₀, φ(0)⟩_{L²(Ω)}` for all
`φ ∈ C¹(ℝ; H¹₀(Ω))` with `φ(T) = 0`. -/
def IsDriftDiffusionVariationalSol (ψ : TauCeti.Wkp volume Ω ⊤ 2) (T : ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : ℝ → TauCeti.W1p0 volume Ω 2) : Prop :=
  MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
    ∀ φ : ℝ → TauCeti.W1p0 volume Ω 2, ContDiff ℝ 1 φ → φ T = 0 →
      ∫ t in Ioo 0 T,
        (formA (u t) (φ t) + formB ψ (u t) (φ t) -
          ⟪TauCeti.W1p.value (u t : TauCeti.W1p volume Ω 2),
            TauCeti.W1p.value ((deriv φ t : TauCeti.W1p0 volume Ω 2) :
              TauCeti.W1p volume Ω 2)⟫_ℝ) =
        ⟪u₀, TauCeti.W1p.value (φ 0 : TauCeti.W1p volume Ω 2)⟫_ℝ

/-- Definitional unfolding of `IsDriftDiffusionVariationalSol`. -/
theorem isDriftDiffusionVariationalSol_def (ψ : TauCeti.Wkp volume Ω ⊤ 2) (T : ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : ℝ → TauCeti.W1p0 volume Ω 2) :
    IsDriftDiffusionVariationalSol ψ T u₀ u ↔
      MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
        ∀ φ : ℝ → TauCeti.W1p0 volume Ω 2, ContDiff ℝ 1 φ → φ T = 0 →
          ∫ t in Ioo 0 T,
            (formA (u t) (φ t) + formB ψ (u t) (φ t) -
              ⟪TauCeti.W1p.value (u t : TauCeti.W1p volume Ω 2),
                TauCeti.W1p.value ((deriv φ t : TauCeti.W1p0 volume Ω 2) :
                  TauCeti.W1p volume Ω 2)⟫_ℝ) =
            ⟪u₀, TauCeti.W1p.value (φ 0 : TauCeti.W1p volume Ω 2)⟫_ℝ :=
  Iff.rfl

/-- Characterization of `IsDriftDiffusionVariationalSol`. -/
@[simp]
theorem isDriftDiffusionVariationalSol_iff (ψ : TauCeti.Wkp volume Ω ⊤ 2) (T : ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : ℝ → TauCeti.W1p0 volume Ω 2) :
    IsDriftDiffusionVariationalSol ψ T u₀ u ↔
      MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
        ∀ φ : ℝ → TauCeti.W1p0 volume Ω 2, ContDiff ℝ 1 φ → φ T = 0 →
          ∫ t in Ioo 0 T,
            (formA (u t) (φ t) + formB ψ (u t) (φ t) -
              ⟪TauCeti.W1p.value (u t : TauCeti.W1p volume Ω 2),
                TauCeti.W1p.value ((deriv φ t : TauCeti.W1p0 volume Ω 2) :
                  TauCeti.W1p volume Ω 2)⟫_ℝ) =
            ⟪u₀, TauCeti.W1p.value (φ 0 : TauCeti.W1p volume Ω 2)⟫_ℝ :=
  Iff.rfl

/-- Weak solution predicate for `\eqref{eq:drift-diffusion}` in
`L²(0, T; H¹₀(Ω)) ∩ H¹(0, T; H⁻¹(Ω))`. -/
def IsDriftDiffusionWeakSol (ψ : TauCeti.Wkp volume Ω ⊤ 2) (T : ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : ℝ → TauCeti.W1p0 volume Ω 2)
    (u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2))
    (w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Prop :=
  MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
    MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (TauCeti.W1p0.valueL (u t))) u' 1 ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : TauCeti.W1p0 volume Ω 2,
      u' t v + formA (u t) v + formB ψ (u t) v = 0) ∧
    ContinuousOn w (Icc 0 T) ∧
    (fun t ↦ TauCeti.W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo 0 T)] w ∧
    w 0 = u₀

/-- Definitional unfolding of `IsDriftDiffusionWeakSol`. -/
theorem isDriftDiffusionWeakSol_def (ψ : TauCeti.Wkp volume Ω ⊤ 2) (T : ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : ℝ → TauCeti.W1p0 volume Ω 2)
    (u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2))
    (w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsDriftDiffusionWeakSol ψ T u₀ u u' w ↔
      MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
        MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
          (fun t ↦ (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
            (TauCeti.W1p0.valueL (u t))) u' 1 ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : TauCeti.W1p0 volume Ω 2,
          u' t v + formA (u t) v + formB ψ (u t) v = 0) ∧
        ContinuousOn w (Icc 0 T) ∧
        (fun t ↦ TauCeti.W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo 0 T)] w ∧
        w 0 = u₀ :=
  Iff.rfl

/-- Characterization of `IsDriftDiffusionWeakSol`. -/
@[simp]
theorem isDriftDiffusionWeakSol_iff (ψ : TauCeti.Wkp volume Ω ⊤ 2) (T : ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : ℝ → TauCeti.W1p0 volume Ω 2)
    (u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2))
    (w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsDriftDiffusionWeakSol ψ T u₀ u u' w ↔
      MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
        MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
          (fun t ↦ (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
            (TauCeti.W1p0.valueL (u t))) u' 1 ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : TauCeti.W1p0 volume Ω 2,
          u' t v + formA (u t) v + formB ψ (u t) v = 0) ∧
        ContinuousOn w (Icc 0 T) ∧
        (fun t ↦ TauCeti.W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo 0 T)] w ∧
        w 0 = u₀ :=
  Iff.rfl

/-- `L²` time integrability extracted from `IsDriftDiffusionVariationalSol`. -/
theorem IsDriftDiffusionVariationalSol.memLp_u {ψ : TauCeti.Wkp volume Ω ⊤ 2} {T : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℝ → TauCeti.W1p0 volume Ω 2} (hU : IsDriftDiffusionVariationalSol ψ T u₀ u) :
    MemLp u 2 (volume.restrict (Ioo 0 T)) :=
  (isDriftDiffusionVariationalSol_iff ψ T u₀ u).mp hU |>.1

/-- Variational integral identity extracted from `IsDriftDiffusionVariationalSol`. -/
theorem IsDriftDiffusionVariationalSol.variational {ψ : TauCeti.Wkp volume Ω ⊤ 2} {T : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℝ → TauCeti.W1p0 volume Ω 2} (hU : IsDriftDiffusionVariationalSol ψ T u₀ u)
    {φ : ℝ → TauCeti.W1p0 volume Ω 2} (hφ : ContDiff ℝ 1 φ) (hφT : φ T = 0) :
    ∫ t in Ioo 0 T,
      (formA (u t) (φ t) + formB ψ (u t) (φ t) -
        ⟪TauCeti.W1p.value (u t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.value ((deriv φ t : TauCeti.W1p0 volume Ω 2) :
            TauCeti.W1p volume Ω 2)⟫_ℝ) =
      ⟪u₀, TauCeti.W1p.value (φ 0 : TauCeti.W1p volume Ω 2)⟫_ℝ :=
  ((isDriftDiffusionVariationalSol_iff ψ T u₀ u).mp hU).2 φ hφ hφT

/-- Spatial regularity `u ∈ L²(0, T; H¹₀(Ω))` from `IsDriftDiffusionWeakSol`. -/
theorem IsDriftDiffusionWeakSol.memLp_u {ψ : TauCeti.Wkp volume Ω ⊤ 2} {T : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℝ → TauCeti.W1p0 volume Ω 2}
    {u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2)}
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hU : IsDriftDiffusionWeakSol ψ T u₀ u u' w) :
    MemLp u 2 (volume.restrict (Ioo 0 T)) :=
  ((isDriftDiffusionWeakSol_iff ψ T u₀ u u' w).mp hU).1

/-- Weak time derivative regularity `u' ∈ L²(0, T; H⁻¹(Ω))` from `IsDriftDiffusionWeakSol`. -/
theorem IsDriftDiffusionWeakSol.memLp_deriv {ψ : TauCeti.Wkp volume Ω ⊤ 2} {T : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℝ → TauCeti.W1p0 volume Ω 2}
    {u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2)}
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hU : IsDriftDiffusionWeakSol ψ T u₀ u u' w) :
    MemLp u' 2 (volume.restrict (Ioo 0 T)) :=
  ((isDriftDiffusionWeakSol_iff ψ T u₀ u u' w).mp hU).2.1

/-- Weak time derivative witness from `IsDriftDiffusionWeakSol`. -/
theorem IsDriftDiffusionWeakSol.hasWeakLineDerivOn {ψ : TauCeti.Wkp volume Ω ⊤ 2} {T : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℝ → TauCeti.W1p0 volume Ω 2}
    {u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2)}
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hU : IsDriftDiffusionWeakSol ψ T u₀ u u' w) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (TauCeti.W1p0.valueL (u t))) u' 1 :=
  ((isDriftDiffusionWeakSol_iff ψ T u₀ u u' w).mp hU).2.2.1

/-- Almost-everywhere weak PDE residual from `IsDriftDiffusionWeakSol`. -/
theorem IsDriftDiffusionWeakSol.ae_eq {ψ : TauCeti.Wkp volume Ω ⊤ 2} {T : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℝ → TauCeti.W1p0 volume Ω 2}
    {u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2)}
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hU : IsDriftDiffusionWeakSol ψ T u₀ u u' w) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : TauCeti.W1p0 volume Ω 2,
      u' t v + formA (u t) v + formB ψ (u t) v = 0 :=
  ((isDriftDiffusionWeakSol_iff ψ T u₀ u u' w).mp hU).2.2.2.1

/-- Continuity `w ∈ C([0, T]; L²(Ω))` extracted from `IsDriftDiffusionWeakSol`. -/
theorem IsDriftDiffusionWeakSol.continuousOn_w {ψ : TauCeti.Wkp volume Ω ⊤ 2} {T : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℝ → TauCeti.W1p0 volume Ω 2}
    {u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2)}
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hU : IsDriftDiffusionWeakSol ψ T u₀ u u' w) :
    ContinuousOn w (Icc 0 T) :=
  ((isDriftDiffusionWeakSol_iff ψ T u₀ u u' w).mp hU).2.2.2.2.1

/-- Almost-everywhere agreement `valueL (u t) = w t` on `(0, T)`. -/
theorem IsDriftDiffusionWeakSol.value_ae_eq_w {ψ : TauCeti.Wkp volume Ω ⊤ 2} {T : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℝ → TauCeti.W1p0 volume Ω 2}
    {u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2)}
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hU : IsDriftDiffusionWeakSol ψ T u₀ u u' w) :
    (fun t ↦ TauCeti.W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo 0 T)] w :=
  ((isDriftDiffusionWeakSol_iff ψ T u₀ u u' w).mp hU).2.2.2.2.2.1

/-- Initial condition `w 0 = u₀` extracted from `IsDriftDiffusionWeakSol`. -/
theorem IsDriftDiffusionWeakSol.w_zero {ψ : TauCeti.Wkp volume Ω ⊤ 2} {T : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℝ → TauCeti.W1p0 volume Ω 2}
    {u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2)}
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hU : IsDriftDiffusionWeakSol ψ T u₀ u u' w) :
    w 0 = u₀ :=
  ((isDriftDiffusionWeakSol_iff ψ T u₀ u u' w).mp hU).2.2.2.2.2.2

/-- Spatial drift-diffusion operator `u ↦ a(u, ·) + b(u, ·)` as a CLM `H¹₀(Ω) →L[ℝ] H⁻¹(Ω)`. -/
def driftDiffusionOp (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (TauCeti.W1p0 volume Ω 2) :=
  TauCeti.PDE.energyFormH1L0 (memLp_driftDiffusionIntegrand ψ)

/-- Action of `driftDiffusionOp ψ` on `w, v ∈ H¹₀(Ω)`: equals `a(w, v) + b(w, v)`. -/
@[simp]
theorem driftDiffusionOp_apply (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (w v : TauCeti.W1p0 volume Ω 2) :
    driftDiffusionOp ψ w v = formA w v + formB ψ w v :=
  (TauCeti.PDE.energyFormH1L0_apply (memLp_driftDiffusionIntegrand ψ) w v).trans
    (formA_add_formB_eq_energyFormH1 ψ w v).symm

private lemma norm_valΩ_le (v : H10Ω Ω) : ‖valΩ v‖ ≤ ‖v‖ := by
  have h := semiDiscreteNormSq_le_max_mul_norm_sq (1 : ℝ) v
  rw [max_self, one_mul, semiDiscreteNormSq_def] at h
  have hsq : ‖valΩ v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    linarith [sq_nonneg ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖]
  nlinarith [norm_nonneg (valΩ v), norm_nonneg v]

private lemma norm_grad_coe_le (v : H10Ω Ω) :
    ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖ ≤ ‖v‖ := by
  have h := semiDiscreteNormSq_le_max_mul_norm_sq (1 : ℝ) v
  rw [max_self, one_mul, semiDiscreteNormSq_def] at h
  have hsq : ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    linarith [sq_nonneg ‖valΩ v‖]
  nlinarith [norm_nonneg ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖, norm_nonneg v]

private lemma driftDiffusionOp_garding (ψ : TauCeti.Wkp volume Ω ⊤ 2) (v : H10Ω Ω) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 -
      (1 / 2 + (1 / 2) * ‖gradWkp ψ‖ ^ 2) *
        ‖TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) v‖ ^ 2 ≤
      driftDiffusionOp ψ v v := by
  have hnv : ‖v‖ ^ 2 ≤
      ‖valΩ v‖ ^ 2 + ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
    have h := min_mul_norm_sq_le_semiDiscreteNormSq (1 : ℝ) v
    simpa only [min_self, one_mul, semiDiscreteNormSq_def] using h
  rw [driftDiffusionOp_apply, formA_self, TauCeti.W1p0.valueL_apply]
  have hb := abs_formBL2_le ψ (valΩ v) v
  rw [formBL2_def, ← formB_def] at hb
  have hneg : -|formB ψ v v| ≤ formB ψ v v := neg_abs_le _
  nlinarith [hnv, sq_nonneg
    (‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖ - ‖gradWkp ψ‖ * ‖valΩ v‖)]

/-- Every weak solution of `\eqref{eq:drift-diffusion}` on `(0, T)` (`0 ≤ T`) solves the
variational formulation `IsDriftDiffusionVariationalSol`. -/
theorem isDriftDiffusionVariationalSol_of_weakSol {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    {T : ℝ} (hT : 0 ≤ T)
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℝ → TauCeti.W1p0 volume Ω 2}
    {u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2)}
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hU : IsDriftDiffusionWeakSol ψ T u₀ u u' w) :
    IsDriftDiffusionVariationalSol ψ T u₀ u := by
  obtain ⟨hu, hu', hweak, heq, hw_cont, hae, hw0⟩ := hU
  refine ⟨hu, fun φ hφ hφT ↦ ?_⟩
  rcases hT.eq_or_lt with rfl | hTlt
  · rw [hφT, ← TauCeti.W1p0.valueL_apply, map_zero, inner_zero_right]
    simp
  · have heq' : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : H10Ω Ω,
        u' t v + (formA (u t) v + formB ψ (u t) v) = 0 := by
      filter_upwards [heq] with t ht v
      linarith [ht v]
    have hins := variational_integral_of_weak_abs
      (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))
      (fun a b ↦ formA a b + formB ψ a b) hTlt hu hu' hweak heq' hw_cont hae hw0 hφ hφT
    simpa only [TauCeti.W1p0.valueL_apply] using hins

/-- Every variational solution `u ∈ L²(0, T; H¹₀(Ω))` of `\eqref{eq:drift-diffusion}` on
`(0, T)` (`0 < T`) admits weak time derivative `u' ∈ L²(0, T; H⁻¹(Ω))` and continuous
`L²(Ω)`-valued trace `w ∈ C([0, T]; L²(Ω))` forming a weak solution. -/
theorem exists_weakSol_of_variationalSol {ψ : TauCeti.Wkp volume Ω ⊤ 2} {T : ℝ} (hT : 0 < T)
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℝ → TauCeti.W1p0 volume Ω 2}
    (hu : IsDriftDiffusionVariationalSol ψ T u₀ u) :
    ∃ (u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2))
      (w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      IsDriftDiffusionWeakSol ψ T u₀ u u' w := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hvar : ∀ φ : ℝ → H10Ω Ω, ContDiff ℝ 1 φ → φ T = 0 →
      ∫ t in Ioo 0 T, (driftDiffusionOp ψ (u t) (φ t) -
        ⟪TauCeti.W1p0.valueL (u t), TauCeti.W1p0.valueL (deriv φ t)⟫_ℝ) =
        ⟪u₀, TauCeti.W1p0.valueL (φ 0)⟫_ℝ := fun φ hφ hφT ↦ by
    simpa only [driftDiffusionOp_apply, TauCeti.W1p0.valueL_apply] using hu.2 φ hφ hφT
  have hsol : ∃ (u' : ℝ → StrongDual ℝ (H10Ω Ω)) (w : ℝ → L2Ω Ω),
      MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (TauCeti.W1p0.valueL (u t))) u' 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : H10Ω Ω,
        u' t v + driftDiffusionOp ψ (u t) v = 0) ∧
      ContinuousOn w (Icc 0 T) ∧
      (fun t ↦ TauCeti.W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo 0 T)] w ∧
      w 0 = u₀ := by
    exact exists_weakSol_of_variationalSol_abs
      (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))
      TauCeti.W1p0.denseRange_valueL_two (driftDiffusionOp ψ) hT hu.1 hvar
  obtain ⟨u', w, hu', hweak, heq, hw_cont, hae, hw0⟩ := hsol
  refine ⟨u', w, hu.1, hu', hweak, ?_, hw_cont, hae, hw0⟩
  filter_upwards [heq] with t ht v
  have htv := ht v
  rw [driftDiffusionOp_apply] at htv
  exact (add_assoc _ _ _).trans htv

end WeakFormulation

/-! ### 3. Well-Posedness (`lem:drift-diffusion-well-posedness`) -/

section WellPosedness

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma weakSol_op_eq {ψ : TauCeti.Wkp volume Ω ⊤ 2} {T : ℝ}
    {u₀ : L2Ω Ω} {u : ℝ → H10Ω Ω} {u' : ℝ → StrongDual ℝ (H10Ω Ω)} {w : ℝ → L2Ω Ω}
    (hU : IsDriftDiffusionWeakSol ψ T u₀ u u' w) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), u' t + driftDiffusionOp ψ (u t) = 0 := by
  filter_upwards [hU.2.2.2.1] with t ht
  ext v
  change (u' t) v + (driftDiffusionOp ψ (u t)) v = 0
  rw [driftDiffusionOp_apply, ← add_assoc]
  exact ht v

/-- Uniqueness of the continuous `L²(Ω)`-valued trace `w` on `[0, T]`
(`lem:drift-diffusion-well-posedness`). -/
theorem isDriftDiffusionWeakSol_eqOn {ψ : TauCeti.Wkp volume Ω ⊤ 2} {T : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u₁ u₂ : ℝ → TauCeti.W1p0 volume Ω 2}
    {u₁' u₂' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2)}
    {w₁ w₂ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (h₁ : IsDriftDiffusionWeakSol ψ T u₀ u₁ u₁' w₁)
    (h₂ : IsDriftDiffusionWeakSol ψ T u₀ u₂ u₂' w₂) :
    EqOn w₁ w₂ (Icc 0 T) :=
  eqOn_weakSol_abs (by norm_num) (by positivity) (driftDiffusionOp_garding ψ)
    h₁.2.2.1 h₂.2.2.1 h₁.1 h₁.2.1 h₂.1 h₂.2.1 (weakSol_op_eq h₁) (weakSol_op_eq h₂)
    h₁.2.2.2.2.1 h₁.2.2.2.2.2.1 h₂.2.2.2.2.1 h₂.2.2.2.2.2.1 h₁.2.2.2.2.2.2 h₂.2.2.2.2.2.2

/-- Uniqueness a.e. on `(0, T)` of `u` in `H¹₀(Ω)` (`lem:drift-diffusion-well-posedness`). -/
theorem isDriftDiffusionWeakSol_ae_eq {ψ : TauCeti.Wkp volume Ω ⊤ 2} {T : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u₁ u₂ : ℝ → TauCeti.W1p0 volume Ω 2}
    {u₁' u₂' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2)}
    {w₁ w₂ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (h₁ : IsDriftDiffusionWeakSol ψ T u₀ u₁ u₁' w₁)
    (h₂ : IsDriftDiffusionWeakSol ψ T u₀ u₂ u₂' w₂) :
    u₁ =ᵐ[volume.restrict (Ioo 0 T)] u₂ :=
  ae_eq_weakSol_abs (by norm_num) (by positivity) (driftDiffusionOp_garding ψ)
    h₁.2.2.1 h₂.2.2.1 h₁.1 h₁.2.1 h₂.1 h₂.2.1 (weakSol_op_eq h₁) (weakSol_op_eq h₂)
    h₁.2.2.2.2.1 h₁.2.2.2.2.2.1 h₂.2.2.2.2.1 h₂.2.2.2.2.2.1 h₁.2.2.2.2.2.2 h₂.2.2.2.2.2.2

/-- Existence of a weak solution `(u, u', w)` to `\eqref{eq:drift-diffusion}` for any
`ψ ∈ W^{2,∞}(Ω)`, `0 < T`, and `u₀ ∈ L²(Ω)`. -/
theorem exists_isDriftDiffusionWeakSol (ψ : TauCeti.Wkp volume Ω ⊤ 2) {T : ℝ} (hT : 0 < T)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ (u : ℝ → TauCeti.W1p0 volume Ω 2)
      (u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2))
      (w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      IsDriftDiffusionWeakSol ψ T u₀ u u' w := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hsol : ∃ (u : ℝ → H10Ω Ω) (u' : ℝ → StrongDual ℝ (H10Ω Ω)) (w : ℝ → L2Ω Ω),
      MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
      MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (TauCeti.W1p0.valueL (u t))) u' 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : H10Ω Ω, u' t v + driftDiffusionOp ψ (u t) v = 0) ∧
      ContinuousOn w (Icc 0 T) ∧
      (fun t ↦ TauCeti.W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo 0 T)] w ∧
      w 0 = u₀ := by
    exact exists_weakSol_abs (α := (1 / 2 : ℝ)) (β := (1 / 2 + (1 / 2) * ‖gradWkp ψ‖ ^ 2))
      (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))
      TauCeti.W1p0.denseRange_valueL_two (driftDiffusionOp ψ) (by norm_num)
      (by exact driftDiffusionOp_garding ψ) hT u₀
  obtain ⟨u, u', w, hu, hu', hweak, heq, hw_cont, hae, hw0⟩ := hsol
  refine ⟨u, u', w, hu, hu', hweak, ?_, hw_cont, hae, hw0⟩
  filter_upwards [heq] with t ht v
  have htv := ht v
  rw [driftDiffusionOp_apply] at htv
  linarith

/-- **Lemma `lem:drift-diffusion-well-posedness`**: for any potential `ψ ∈ W^{2,∞}(Ω)`, horizon
`0 < T`, and initial datum `u₀ ∈ L²(Ω)`, there exists a weak solution
`(u, u', w)` in `L²(0, T; H¹₀(Ω)) × L²(0, T; H⁻¹(Ω)) × C([0, T]; L²(Ω))` of
`\eqref{eq:drift-diffusion}`, unique a.e. on `(0, T)` and identically on `[0, T]` for `w`. -/
theorem driftDiffusionWellPosedness (ψ : TauCeti.Wkp volume Ω ⊤ 2) {T : ℝ} (hT : 0 < T)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ (u : ℝ → TauCeti.W1p0 volume Ω 2)
      (u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2))
      (w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      IsDriftDiffusionWeakSol ψ T u₀ u u' w ∧
      ∀ (v : ℝ → TauCeti.W1p0 volume Ω 2)
        (v' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2))
        (z : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
        IsDriftDiffusionWeakSol ψ T u₀ v v' z →
        v =ᵐ[volume.restrict (Ioo 0 T)] u ∧ EqOn z w (Icc 0 T) := by
  obtain ⟨u, u', w, hU⟩ := exists_isDriftDiffusionWeakSol ψ hT u₀
  exact ⟨u, u', w, hU, fun v v' z hV ↦
    ⟨isDriftDiffusionWeakSol_ae_eq hV hU, isDriftDiffusionWeakSol_eqOn hV hU⟩⟩

private def chosenWeakSol (ψ : TauCeti.Wkp volume Ω ⊤ 2) {T : ℝ} (hT : 0 < T)
    (u₀ : L2Ω Ω) :
    (ℝ → H10Ω Ω) × (ℝ → StrongDual ℝ (H10Ω Ω)) × (ℝ → L2Ω Ω) :=
  Classical.choose <| show ∃ p : (ℝ → H10Ω Ω) × (ℝ → StrongDual ℝ (H10Ω Ω)) × (ℝ → L2Ω Ω),
      IsDriftDiffusionWeakSol ψ T u₀ p.1 p.2.1 p.2.2 by
    obtain ⟨u, u', w, hU⟩ := exists_isDriftDiffusionWeakSol ψ hT u₀
    exact ⟨(u, u', w), hU⟩

/-- Canonical `H¹₀(Ω)`-valued weak solution `u(t)` of `\eqref{eq:drift-diffusion}`. -/
def driftDiffusionSolU (ψ : TauCeti.Wkp volume Ω ⊤ 2) {T : ℝ} (hT : 0 < T)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ℝ → TauCeti.W1p0 volume Ω 2 :=
  (chosenWeakSol ψ hT u₀).1

/-- Canonical `H⁻¹(Ω)`-valued weak time derivative `u'(t)` of `driftDiffusionSolU`. -/
def driftDiffusionSolDeriv (ψ : TauCeti.Wkp volume Ω ⊤ 2) {T : ℝ} (hT : 0 < T)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2) :=
  (chosenWeakSol ψ hT u₀).2.1

/-- Canonical continuous `L²(Ω)`-valued trace `w ∈ C([0, T]; L²(Ω))` of `driftDiffusionSolU`. -/
def driftDiffusionSolW (ψ : TauCeti.Wkp volume Ω ⊤ 2) {T : ℝ} (hT : 0 < T)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (chosenWeakSol ψ hT u₀).2.2

/-- `(driftDiffusionSolU, driftDiffusionSolDeriv, driftDiffusionSolW)` satisfies
`IsDriftDiffusionWeakSol`. -/
theorem driftDiffusionSol_spec (ψ : TauCeti.Wkp volume Ω ⊤ 2) {T : ℝ} (hT : 0 < T)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsDriftDiffusionWeakSol ψ T u₀ (driftDiffusionSolU ψ hT u₀)
      (driftDiffusionSolDeriv ψ hT u₀) (driftDiffusionSolW ψ hT u₀) :=
  Classical.choose_spec <|
    show ∃ p : (ℝ → H10Ω Ω) × (ℝ → StrongDual ℝ (H10Ω Ω)) × (ℝ → L2Ω Ω),
      IsDriftDiffusionWeakSol ψ T u₀ p.1 p.2.1 p.2.2 by
    obtain ⟨u, u', w, hU⟩ := exists_isDriftDiffusionWeakSol ψ hT u₀
    exact ⟨(u, u', w), hU⟩

/-- `driftDiffusionSolU ψ hT u₀` solves the variational formulation
`IsDriftDiffusionVariationalSol`. -/
theorem driftDiffusionSol_variational (ψ : TauCeti.Wkp volume Ω ⊤ 2) {T : ℝ} (hT : 0 < T)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsDriftDiffusionVariationalSol ψ T u₀ (driftDiffusionSolU ψ hT u₀) :=
  isDriftDiffusionVariationalSol_of_weakSol hT.le (driftDiffusionSol_spec ψ hT u₀)

/-- Canonical inclusion `L^∞(Ω) ↪ L²(Ω)` on a bounded open domain `Ω`. -/
def lpTopToL2 (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u₀ : Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict_of_isBounded hbdd
  ⟨u₀.1, Lp.antitone le_top u₀.2⟩

/-- Pointwise a.e. equality between `lpTopToL2 hbdd u₀` and `u₀`. -/
theorem lpTopToL2_ae_eq (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u₀ : Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (lpTopToL2 hbdd u₀ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin d)))] u₀ :=
  Filter.EventuallyEq.rfl

/-- Unique `H¹₀(Ω)`-valued weak solution of `\eqref{eq:drift-diffusion}` for `L^∞(Ω)` initial data
on bounded `Ω`. -/
def driftDiffusionSolLinftyU (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) {T : ℝ} (hT : 0 < T)
    (u₀ : Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ℝ → TauCeti.W1p0 volume Ω 2 :=
  driftDiffusionSolU ψ hT (lpTopToL2 hbdd u₀)

/-- Weak time derivative for `L^∞(Ω)` initial data on bounded `Ω`. -/
def driftDiffusionSolLinftyDeriv (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) {T : ℝ} (hT : 0 < T)
    (u₀ : Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2) :=
  driftDiffusionSolDeriv ψ hT (lpTopToL2 hbdd u₀)

/-- Continuous `L²(Ω)`-valued trace for `L^∞(Ω)` initial data on bounded `Ω`. -/
def driftDiffusionSolLinftyW (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) {T : ℝ} (hT : 0 < T)
    (u₀ : Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  driftDiffusionSolW ψ hT (lpTopToL2 hbdd u₀)

/-- `driftDiffusionSolLinfty*` satisfies `IsDriftDiffusionWeakSol`. -/
theorem driftDiffusionSolLinfty_spec (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) {T : ℝ} (hT : 0 < T)
    (u₀ : Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsDriftDiffusionWeakSol ψ T (lpTopToL2 hbdd u₀) (driftDiffusionSolLinftyU hbdd ψ hT u₀)
      (driftDiffusionSolLinftyDeriv hbdd ψ hT u₀) (driftDiffusionSolLinftyW hbdd ψ hT u₀) :=
  driftDiffusionSol_spec ψ hT (lpTopToL2 hbdd u₀)

/-- Existence and uniqueness for `L^∞(Ω)` initial data (`lem:drift-diffusion-well-posedness`). -/
theorem driftDiffusionWellPosedness_linfty
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) {T : ℝ} (hT : 0 < T)
    (u₀ : Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ (u : ℝ → TauCeti.W1p0 volume Ω 2)
      (u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2))
      (w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      IsDriftDiffusionWeakSol ψ T (lpTopToL2 hbdd u₀) u u' w ∧
      ∀ (v : ℝ → TauCeti.W1p0 volume Ω 2)
        (v' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2))
        (z : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
        IsDriftDiffusionWeakSol ψ T (lpTopToL2 hbdd u₀) v v' z →
        v =ᵐ[volume.restrict (Ioo 0 T)] u ∧ EqOn z w (Icc 0 T) :=
  driftDiffusionWellPosedness ψ hT (lpTopToL2 hbdd u₀)

end WellPosedness

/-! ### 4. Continuous PDE Energy Identity & Decay (`lem:drift-diffusion-pde-energy`) -/

section EnergyIdentity

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private def energyDissipation (ψ : TauCeti.Wkp volume Ω ⊤ 2) (u : ℝ → H10Ω Ω) (r : ℝ) : ℝ :=
  -‖TauCeti.W1p.gradient (u r : TauCeti.W1p volume Ω 2)‖ ^ 2 +
    (1 / 2 : ℝ) * ∫ x in Ω, laplacianWkp ψ x * (valΩ (u r) x) ^ 2

private lemma ae_timeDeriv_apply_self_eq {ψ : TauCeti.Wkp volume Ω ⊤ 2} {T : ℝ}
    {u₀ : L2Ω Ω} {u : ℝ → H10Ω Ω} {u' : ℝ → StrongDual ℝ (H10Ω Ω)} {w : ℝ → L2Ω Ω}
    (hU : IsDriftDiffusionWeakSol ψ T u₀ u u' w) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 T), u' r (u r) = energyDissipation ψ u r := by
  filter_upwards [hU.2.2.2.1] with r hr
  have hrv := hr (u r)
  have hsign := laplacian_sign ψ (u r)
  dsimp only [energyDissipation, valΩ]
  linarith

/-- **Lemma `lem:drift-diffusion-pde-energy` (Integral form)**: for any weak solution
`(u, u', w)` of `\eqref{eq:drift-diffusion}` and all `s, t ∈ [0, T]`,
`(1/2) ‖w(t)‖²_{L²} - (1/2) ‖w(s)‖²_{L²} = ∫ₛᵗ (-‖∇u(r)‖²_{L²} + (1/2) ⟨Δψ, u(r)²⟩) dr`. -/
theorem half_norm_sq_sub_eq_integral {ψ : TauCeti.Wkp volume Ω ⊤ 2} {T : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℝ → TauCeti.W1p0 volume Ω 2}
    {u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2)}
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hU : IsDriftDiffusionWeakSol ψ T u₀ u u' w)
    (s t : Icc 0 T) :
    (1 / 2 : ℝ) * ‖w t‖ ^ 2 - (1 / 2 : ℝ) * ‖w s‖ ^ 2 =
      ∫ r in (s : ℝ)..(t : ℝ),
        (-‖TauCeti.W1p.gradient (u r : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          (1 / 2 : ℝ) * ∫ x in Ω, laplacianWkp ψ x *
            (TauCeti.W1p.value (u r : TauCeti.W1p volume Ω 2) x) ^ 2) := by
  have hnorm := hU.2.2.1.norm_sq_sub_norm_sq_eq_of_gelfandDual hU.1 hU.2.1 hU.2.2.2.2.1
    hU.2.2.2.2.2.1 s.2 t.2
  have hsub : volume.restrict (Ι (s : ℝ) (t : ℝ)) ≤ volume.restrict (Ioo 0 T) := by
    rw [restrict_Ioo_eq_restrict_Icc]
    exact Measure.restrict_mono (uIoc_subset_uIcc.trans (ordConnected_Icc.uIcc_subset s.2 t.2))
      le_rfl
  have hae : ∀ᵐ r ∂volume, r ∈ Ι (s : ℝ) (t : ℝ) →
      u' r (u r) = energyDissipation ψ u r :=
    (ae_restrict_iff' measurableSet_uIoc).mp (ae_mono hsub (ae_timeDeriv_apply_self_eq hU))
  rw [intervalIntegral.integral_congr_ae hae] at hnorm
  dsimp only [energyDissipation, valΩ] at hnorm
  linarith

/-- **Lemma `lem:drift-diffusion-pde-energy` (`HasDerivAt` form)**: for a.e. `t ∈ (0, T)`,
`(1/2) ‖w(t)‖²_{L²(Ω)}` is differentiable with derivative `-‖∇u(t)‖²_{L²(Ω)} + (1/2) ⟨Δψ, u(t)²⟩`.
-/
theorem ae_hasDerivAt_half_norm_sq {ψ : TauCeti.Wkp volume Ω ⊤ 2} {T : ℝ} (hT : 0 < T)
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℝ → TauCeti.W1p0 volume Ω 2}
    {u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2)}
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hU : IsDriftDiffusionWeakSol ψ T u₀ u u' w) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ‖w r‖ ^ 2)
        (-‖TauCeti.W1p.gradient (u t : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          (1 / 2 : ℝ) * ∫ x in Ω, laplacianWkp ψ x *
            (TauCeti.W1p.value (u t : TauCeti.W1p volume Ω 2) x) ^ 2) t := by
  have hp : IntegrableOn (fun r ↦ u' r (u r)) (Ioo 0 T) volume :=
    memLp_one_iff_integrable.1
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ (H10Ω Ω))).memLp_of_bilin 1 hU.2.1 hU.1)
  have hint := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
    (hp.congr_fun_ae (ae_timeDeriv_apply_self_eq hU))).ae_hasDerivAt_integral
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hint] with t ht htI
  have ht_uIcc : t ∈ uIcc 0 T := uIcc_of_le hT.le ▸ Ioo_subset_Icc_self htI
  have h0_uIcc : (0 : ℝ) ∈ uIcc 0 T := uIcc_of_le hT.le ▸ left_mem_Icc.2 hT.le
  refine ((ht ht_uIcc 0 h0_uIcc).const_add ((1 / 2 : ℝ) * ‖u₀‖ ^ 2)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds htI.1 htI.2] with r hr
  have hid := half_norm_sq_sub_eq_integral hU ⟨0, left_mem_Icc.2 hT.le⟩ ⟨r, Ioo_subset_Icc_self hr⟩
  rw [hU.2.2.2.2.2.2] at hid
  change (1 / 2 : ℝ) * ‖w r‖ ^ 2 - (1 / 2 : ℝ) * ‖u₀‖ ^ 2 =
    ∫ s in (0 : ℝ)..r, energyDissipation ψ u s at hid
  linarith

/-- **Lemma `lem:drift-diffusion-pde-energy` (`deriv` form)**: for a.e. `t ∈ (0, T)`,
`d/dt [(1/2) ‖w(t)‖²_{L²(Ω)}] = -‖∇u(t)‖²_{L²(Ω)} + (1/2) ⟨Δψ, u(t)²⟩`. -/
theorem ae_deriv_half_norm_sq_eq {ψ : TauCeti.Wkp volume Ω ⊤ 2} {T : ℝ} (hT : 0 < T)
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℝ → TauCeti.W1p0 volume Ω 2}
    {u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2)}
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hU : IsDriftDiffusionWeakSol ψ T u₀ u u' w) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      deriv (fun r ↦ (1 / 2 : ℝ) * ‖w r‖ ^ 2) t =
        -‖TauCeti.W1p.gradient (u t : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          (1 / 2 : ℝ) * ∫ x in Ω, laplacianWkp ψ x *
            (TauCeti.W1p.value (u t : TauCeti.W1p volume Ω 2) x) ^ 2 :=
  (ae_hasDerivAt_half_norm_sq hT hU).mono fun _ h ↦ h.deriv

/-- **Monotone `L²`-energy decay (`lem:drift-diffusion-pde-energy`)**: if `Δψ ≤ 0` a.e. on `Ω`,
then `‖w(t)‖²_{L²(Ω)} ≤ ‖w(s)‖²_{L²(Ω)}` for all `0 ≤ s ≤ t ≤ T`. -/
theorem norm_sq_le_of_le_of_laplacian_nonpos {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {T : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℝ → TauCeti.W1p0 volume Ω 2}
    {u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2)}
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hU : IsDriftDiffusionWeakSol ψ T u₀ u u' w)
    {s t : Icc 0 T} (hst : (s : ℝ) ≤ t) :
    ‖w t‖ ^ 2 ≤ ‖w s‖ ^ 2 := by
  have hid := half_norm_sq_sub_eq_integral hU s t
  have hint_nonpos : ∫ r in (s : ℝ)..(t : ℝ), energyDissipation ψ u r ≤ 0 := by
    rw [intervalIntegral.integral_of_le hst]
    refine setIntegral_nonpos measurableSet_Ioc fun r _ ↦ ?_
    have hlap : ∫ x in Ω, laplacianWkp ψ x * (valΩ (u r) x) ^ 2 ≤ 0 :=
      integral_nonpos_of_ae (hΔ.mono fun x hx ↦ mul_nonpos_of_nonpos_of_nonneg hx (sq_nonneg _))
    dsimp only [energyDissipation]
    linarith [sq_nonneg ‖TauCeti.W1p.gradient (u r : TauCeti.W1p volume Ω 2)‖]
  dsimp only [energyDissipation, valΩ] at hint_nonpos
  linarith

end EnergyIdentity

end Papers.arxiv_2410_05040

end
