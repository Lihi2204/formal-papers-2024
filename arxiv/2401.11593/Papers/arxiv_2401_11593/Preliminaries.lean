/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Mazgouri, A. El Ayoubi, "On the
   stability of second order parametric ordinary differential equations and applications",
   arXiv:2401.11593v1, https://arxiv.org/abs/2401.11593. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.ODE.CaratheodoryPeano
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Preliminaries for Second-Order Parametric ODE Stability

Mathematical preliminaries for Z. Mazgouri and A. El Ayoubi, *On the stability of second order
parametric ordinary differential equations and applications* (`arXiv:2401.11593v1`, Section 2):

1. **Carathéodory conditions and first-order Cauchy problems**:
   `IsL1CaratheodoryOn`, `IsL1CaratheodoryWith`, `IsFirstOrderSol`,
   `exists_firstOrderCauchy_of_l1CaratheodoryOn_of_integral_lt`,
   `exists_firstOrderCauchy_of_l1CaratheodoryOn_closedBall`,
   `exists_firstOrderCauchy_of_l1CaratheodoryOn`,
   `uniqueness_firstOrderCauchy_of_l1_lipschitz`,
   `existsUnique_firstOrderCauchy_of_l1CaratheodoryOn_lipschitz`,
   `not_unique_firstOrderCauchy_of_l1CaratheodoryOn`, and
   `existsUnique_firstOrderCauchy_of_caratheodoryLipschitz`.
2. **Second-order Cauchy problems and state-space augmentation**:
   `IsSecondOrderSol`, `firstOrderLift`, `isSecondOrderSol_iff_firstOrderSol`,
   `IsSecondOrderL1CaratheodoryOn`,
   `exists_secondOrderCauchy_of_l1CaratheodoryOn_of_integral_lt`,
   `exists_secondOrderCauchy_of_l1CaratheodoryOn_closedBall`,
   `exists_secondOrderCauchy_of_l1CaratheodoryOn`, and
   `existsUnique_secondOrderCauchy_of_caratheodoryLipschitz` (Section 2, Corollary 2.1).
3. **Perov's nonlinear integral inequality**:
   `perov_inequality` (Theorem 2.3; Mitrinović–Pečarić–Fink 1991, Theorem 1, p. 360).
4. **Energy-dissipation integral inequality**:
   `integral_norm_mul_norm_deriv_le` (Lemma 2.1).

## Main declarations

* `Papers.arxiv_2401_11593.IsL1CaratheodoryOn`, `isL1CaratheodoryOn_def`, `isL1CaratheodoryOn_iff`
* `Papers.arxiv_2401_11593.IsL1CaratheodoryWith`, `isL1CaratheodoryWith_def`,
  `isL1CaratheodoryWith_iff`, `isL1CaratheodoryOn_iff_exists_with`
* `Papers.arxiv_2401_11593.IsFirstOrderSol`, `isFirstOrderSol_def`, `isFirstOrderSol_iff`
* `Papers.arxiv_2401_11593.exists_firstOrderCauchy_of_l1CaratheodoryOn_of_integral_lt`,
  `exists_firstOrderCauchy_of_l1CaratheodoryOn_closedBall`,
  `exists_firstOrderCauchy_of_l1CaratheodoryOn`
* `Papers.arxiv_2401_11593.uniqueness_firstOrderCauchy_of_l1_lipschitz`,
  `existsUnique_firstOrderCauchy_of_l1CaratheodoryOn_lipschitz`,
  `not_unique_firstOrderCauchy_of_l1CaratheodoryOn`
* `Papers.arxiv_2401_11593.existsUnique_firstOrderCauchy_of_caratheodoryLipschitz`
* `Papers.arxiv_2401_11593.IsSecondOrderSol`, `isSecondOrderSol_def`, `isSecondOrderSol_iff`
* `Papers.arxiv_2401_11593.firstOrderLift`, `firstOrderLift_def`, `firstOrderLift_apply`
* `Papers.arxiv_2401_11593.isSecondOrderSol_iff_firstOrderSol`
* `Papers.arxiv_2401_11593.IsSecondOrderL1CaratheodoryOn`,
  `isSecondOrderL1CaratheodoryOn_def`, `isSecondOrderL1CaratheodoryOn_iff`,
  `firstOrderLift_isL1CaratheodoryOn`,
  `exists_secondOrderCauchy_of_l1CaratheodoryOn_of_integral_lt`,
  `exists_secondOrderCauchy_of_l1CaratheodoryOn_closedBall`,
  `exists_secondOrderCauchy_of_l1CaratheodoryOn`,
  `counterexample_corollary2_1_ball_exit`
* `Papers.arxiv_2401_11593.existsUnique_secondOrderCauchy_of_caratheodoryLipschitz`
* `Papers.arxiv_2401_11593.perov_inequality`
* `Papers.arxiv_2401_11593.integral_norm_mul_norm_deriv_le`

## Source correspondence

* `ME-Stability_of_ODE.tex` (`arXiv:2401.11593v1`, Section 2):
  - Theorem 2.1 (lines 165–180): `IsL1CaratheodoryOn`, `IsL1CaratheodoryWith`,
    `exists_firstOrderCauchy_of_l1CaratheodoryOn_of_integral_lt`,
    `exists_firstOrderCauchy_of_l1CaratheodoryOn_closedBall`,
    `exists_firstOrderCauchy_of_l1CaratheodoryOn`,
    `existsUnique_firstOrderCauchy_of_caratheodoryLipschitz`.
  - Theorem 2.2 (lines 182–187): `uniqueness_firstOrderCauchy_of_l1_lipschitz`,
    `existsUnique_firstOrderCauchy_of_l1CaratheodoryOn_lipschitz`.
  - Corollary 2.1 (lines 194–223): `firstOrderLift`, `IsSecondOrderSol`,
    `isSecondOrderSol_iff_firstOrderSol`, `IsSecondOrderL1CaratheodoryOn`,
    `firstOrderLift_isL1CaratheodoryOn`,
    `exists_secondOrderCauchy_of_l1CaratheodoryOn_of_integral_lt`,
    `exists_secondOrderCauchy_of_l1CaratheodoryOn_closedBall`,
    `exists_secondOrderCauchy_of_l1CaratheodoryOn`,
    `existsUnique_secondOrderCauchy_of_caratheodoryLipschitz`.
  - Theorem 2.3 (lines 235–245): `perov_inequality`.
  - Lemma 2.1 (lines 249–265): `integral_norm_mul_norm_deriv_le`.

## Formalization Notes

* In Theorem 2.1 (`ME-Stability_of_ODE.tex`, lines 177–180), an $L^1$-Carathéodory right-hand
  side without a spatial Lipschitz bound guarantees local existence (via Carathéodory–Peano) rather
  than uniqueness (`not_unique_firstOrderCauchy_of_l1CaratheodoryOn`); uniqueness holds under the
  integrable spatial Lipschitz condition of Theorem 2.2 (`ME-Stability_of_ODE.tex`, lines 182–187;
  `uniqueness_firstOrderCauchy_of_l1_lipschitz` and
  `existsUnique_firstOrderCauchy_of_l1CaratheodoryOn_lipschitz`). On an open ball `B(x₀, r)`,
  local existence holds for `∫₀ᵈ m(s) ds < r` (and on `closedBall x₀ r` for `∫₀ᵈ m(s) ds ≤ r`).
* In Corollary 2.1 (`ME-Stability_of_ODE.tex`, lines 209–223), the lifted first-order velocity
  component `ẋ = y` requires an additional position-from-velocity bound `d * (‖v₀‖ + ∫₀ᵈ g_r) < r`
  (or `d * (‖v₀‖ + r) < r`) alongside `∫₀ᵈ g_r(s) ds < r` to keep `x(t)` inside `B(x₀, r)`
  (`counterexample_corollary2_1_ball_exit`).
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2401_11593

/-! ### Section 2.1: $L^1$-Carathéodory functions and first-order Cauchy problems -/

section FirstOrderCauchy

variable {E : Type*} [NormedAddCommGroup E]

/-- A vector field `g : ℝ → E → E` satisfies the **$L^1$-Carathéodory conditions** on
`[0, T] × U` if:
1. for each `x ∈ U`, `t ↦ g t x` is strongly measurable on `[0, T]`;
2. for a.e. `t ∈ [0, T]`, `x ↦ g t x` is continuous on `U`;
3. there exists an integrable function `m : ℝ → ℝ` on `[0, T]` with `0 ≤ m` a.e. such that
   `‖g t x‖ ≤ m t` for all `x ∈ U` and a.e. `t ∈ [0, T]`. -/
@[expose] def IsL1CaratheodoryOn (g : ℝ → E → E) (T : ℝ) (U : Set E) : Prop :=
  (∀ x ∈ U, AEStronglyMeasurable (fun t ↦ g t x) (volume.restrict (Icc 0 T))) ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 T), ContinuousOn (g t) U) ∧
  ∃ m : ℝ → ℝ, IntegrableOn m (Icc 0 T) ∧ (∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ m t) ∧
    ∀ x ∈ U, ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖g t x‖ ≤ m t

/-- Definitional unfolding of `IsL1CaratheodoryOn`. -/
theorem isL1CaratheodoryOn_def (g : ℝ → E → E) (T : ℝ) (U : Set E) :
    IsL1CaratheodoryOn g T U =
      ((∀ x ∈ U, AEStronglyMeasurable (fun t ↦ g t x) (volume.restrict (Icc 0 T))) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ContinuousOn (g t) U) ∧
      ∃ m : ℝ → ℝ, IntegrableOn m (Icc 0 T) ∧ (∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ m t) ∧
        ∀ x ∈ U, ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖g t x‖ ≤ m t) :=
  rfl

/-- Characterization of `IsL1CaratheodoryOn`. -/
@[grind =]
theorem isL1CaratheodoryOn_iff {g : ℝ → E → E} {T : ℝ} {U : Set E} :
    IsL1CaratheodoryOn g T U ↔
      (∀ x ∈ U, AEStronglyMeasurable (fun t ↦ g t x) (volume.restrict (Icc 0 T))) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ContinuousOn (g t) U) ∧
      ∃ m : ℝ → ℝ, IntegrableOn m (Icc 0 T) ∧ (∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ m t) ∧
        ∀ x ∈ U, ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖g t x‖ ≤ m t :=
  Iff.rfl

/-- Explicit-majorant form of `IsL1CaratheodoryOn` with witness `m ∈ L¹([0, T], ℝ⁺)`. -/
@[expose] def IsL1CaratheodoryWith (g : ℝ → E → E) (T : ℝ) (U : Set E) (m : ℝ → ℝ) : Prop :=
  (∀ x ∈ U, AEStronglyMeasurable (fun t ↦ g t x) (volume.restrict (Icc 0 T))) ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 T), ContinuousOn (g t) U) ∧
  IntegrableOn m (Icc 0 T) ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ m t) ∧
  ∀ x ∈ U, ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖g t x‖ ≤ m t

/-- Definitional unfolding of `IsL1CaratheodoryWith`. -/
theorem isL1CaratheodoryWith_def (g : ℝ → E → E) (T : ℝ) (U : Set E) (m : ℝ → ℝ) :
    IsL1CaratheodoryWith g T U m =
      ((∀ x ∈ U, AEStronglyMeasurable (fun t ↦ g t x) (volume.restrict (Icc 0 T))) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ContinuousOn (g t) U) ∧
      IntegrableOn m (Icc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ m t) ∧
      ∀ x ∈ U, ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖g t x‖ ≤ m t) :=
  rfl

/-- Characterization of `IsL1CaratheodoryWith`. -/
theorem isL1CaratheodoryWith_iff {g : ℝ → E → E} {T : ℝ} {U : Set E} {m : ℝ → ℝ} :
    IsL1CaratheodoryWith g T U m ↔
      (∀ x ∈ U, AEStronglyMeasurable (fun t ↦ g t x) (volume.restrict (Icc 0 T))) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ContinuousOn (g t) U) ∧
      IntegrableOn m (Icc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ m t) ∧
      ∀ x ∈ U, ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖g t x‖ ≤ m t :=
  Iff.rfl

/-- Equivalence between `IsL1CaratheodoryOn` and existence of an `L¹` majorant for
`IsL1CaratheodoryWith`. -/
theorem isL1CaratheodoryOn_iff_exists_with {g : ℝ → E → E} {T : ℝ} {U : Set E} :
    IsL1CaratheodoryOn g T U ↔ ∃ m : ℝ → ℝ, IsL1CaratheodoryWith g T U m :=
  ⟨fun ⟨h1, h2, m, h3, h4, h5⟩ ↦ ⟨m, h1, h2, h3, h4, h5⟩,
   fun ⟨m, h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, m, h3, h4, h5⟩⟩

variable [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **Carathéodory solution** on `[0, T]` to the first-order Cauchy
problem `ẋ(t) = g(t, x(t))`, `x(0) = x₀`, if `x` is absolutely continuous on `[0, T]`,
`x 0 = x₀`, and `HasDerivAt x (g t (x t)) t` for a.e. `t ∈ [0, T]`. -/
@[expose] def IsFirstOrderSol (g : ℝ → E → E) (T : ℝ) (x₀ : E) (x : ℝ → E) : Prop :=
  AbsolutelyContinuousOnInterval x 0 T ∧
  x 0 = x₀ ∧
  ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (g t (x t)) t

/-- Definitional unfolding of `IsFirstOrderSol`. -/
theorem isFirstOrderSol_def (g : ℝ → E → E) (T : ℝ) (x₀ : E) (x : ℝ → E) :
    IsFirstOrderSol g T x₀ x =
      (AbsolutelyContinuousOnInterval x 0 T ∧
      x 0 = x₀ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (g t (x t)) t) :=
  rfl

/-- Characterization of `IsFirstOrderSol`. -/
@[grind =]
theorem isFirstOrderSol_iff {g : ℝ → E → E} {T : ℝ} {x₀ : E} {x : ℝ → E} :
    IsFirstOrderSol g T x₀ x ↔
      AbsolutelyContinuousOnInterval x 0 T ∧
      x 0 = x₀ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (g t (x t)) t :=
  Iff.rfl

private noncomputable def radialRetract (x₀ : E) (ρ : ℝ) (x : E) : E :=
  if ρ ≤ 0 then x₀
  else if ‖x - x₀‖ ≤ ρ then x
  else x₀ + (ρ / ‖x - x₀‖) • (x - x₀)

private lemma radialRetract_mem_closedBall {x₀ : E} {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) :
    radialRetract x₀ ρ x ∈ Metric.closedBall x₀ ρ := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_cases hρ0 : ρ ≤ 0
  · simp [radialRetract, hρ0, hρ]
  · have hρ_pos : 0 < ρ := lt_of_not_ge hρ0
    by_cases hx : ‖x - x₀‖ ≤ ρ
    · simp [radialRetract, hρ0, hx]
    · simp only [radialRetract, hρ0, hx, ↓reduceIte, add_sub_cancel_left]
      have hx_pos : 0 < ‖x - x₀‖ := hρ_pos.trans (lt_of_not_ge hx)
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ_pos.le hx_pos.le),
        div_mul_cancel₀ ρ hx_pos.ne']

private lemma radialRetract_eq_self {x₀ : E} {ρ : ℝ} {x : E}
    (hx : x ∈ Metric.closedBall x₀ ρ) : radialRetract x₀ ρ x = x := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  by_cases hρ0 : ρ ≤ 0
  · have hle : ‖x - x₀‖ ≤ 0 := hx.trans hρ0
    have h0 : x - x₀ = 0 := norm_le_zero_iff.mp hle
    simp [radialRetract, hρ0, (sub_eq_zero.mp h0).symm]
  · simp [radialRetract, hρ0, hx]

private lemma continuous_radialRetract (x₀ : E) (ρ : ℝ) : Continuous (radialRetract x₀ ρ) := by
  by_cases hρ0 : ρ ≤ 0
  · have hfun : radialRetract x₀ ρ = fun _ ↦ x₀ := by
      ext x; simp [radialRetract, hρ0]
    rw [hfun]; exact continuous_const
  · have hρ_pos : 0 < ρ := lt_of_not_ge hρ0
    let S₁ : Set E := {x : E | ‖x - x₀‖ ≤ ρ}
    let S₂ : Set E := {x : E | ρ ≤ ‖x - x₀‖}
    have hS₁ : IsClosed S₁ := isClosed_le (continuous_id.sub continuous_const).norm continuous_const
    have hS₂ : IsClosed S₂ := isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hU : S₁ ∪ S₂ = univ := by
      ext x; simp [S₁, S₂, le_total]
    have hc₁ : ContinuousOn (radialRetract x₀ ρ) S₁ := by
      refine continuousOn_id.congr fun x hx ↦ ?_
      have hx' : ‖x - x₀‖ ≤ ρ := hx
      simp [radialRetract, hρ0, hx']
    have hc₂ : ContinuousOn (radialRetract x₀ ρ) S₂ := by
      have hcont : ContinuousOn (fun x : E ↦ x₀ + (ρ / ‖x - x₀‖) • (x - x₀)) S₂ := by
        refine continuousOn_const.add ?_
        refine ContinuousOn.smul ?_ (continuous_id.sub continuous_const).continuousOn
        refine continuousOn_const.div (continuous_id.sub continuous_const).norm.continuousOn ?_
        intro x hx
        exact (hρ_pos.trans_le hx).ne'
      refine hcont.congr fun x hx ↦ ?_
      by_cases hle : ‖x - x₀‖ ≤ ρ
      · have heq : ‖x - x₀‖ = ρ := le_antisymm hle hx
        simp [radialRetract, hρ0, heq, div_self hρ_pos.ne']
      · simp [radialRetract, hρ0, hle]
    rw [← continuousOn_univ, ← hU]
    exact hc₁.union_of_isClosed hc₂ hS₁ hS₂

omit [NormedSpace ℝ E] in
private lemma ae_forall_norm_le_of_isL1CaratheodoryWith [ProperSpace E]
    {g : ℝ → E → E} {T : ℝ} {U : Set E} {m : ℝ → ℝ}
    (hg : IsL1CaratheodoryWith g T U m) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x ∈ U, ‖g t x‖ ≤ m t := by
  have : TopologicalSpace.SeparableSpace U := inferInstance
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense U
  have hD_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ y ∈ D, ‖g t y.1‖ ≤ m t :=
    (ae_ball_iff hD_cnt).mpr fun y _ ↦ hg.2.2.2.2 y.1 y.2
  filter_upwards [hg.2.1, hD_ae] with t ht_cont ht_bound x hx
  let S : Set U := {y : U | ‖g t y.1‖ ≤ m t}
  have hS_closed : IsClosed S :=
    isClosed_le ht_cont.domRestrict.norm continuous_const
  have hD_sub : D ⊆ S := ht_bound
  have hU_sub : univ ⊆ S := by
    rw [← hD_dense.closure_eq]
    exact closure_minimal hD_sub hS_closed
  exact hU_sub (mem_univ (⟨x, hx⟩ : U))

private lemma caratheodoryBoundedOn_radialRetract [ProperSpace E]
    {g : ℝ → E → E} {T d ρ : ℝ} {U : Set E} {m : ℝ → ℝ} {x₀ : E}
    (hd₀ : 0 ≤ d) (hdT : d ≤ T) (hρ : 0 ≤ ρ) (hsub : Metric.closedBall x₀ ρ ⊆ U)
    (hg : IsL1CaratheodoryWith g T U m) :
    ODE.IsCaratheodoryBoundedOn (fun t x ↦ g t (radialRetract x₀ ρ x)) 0 d m := by
  have hIcc : Icc 0 d ⊆ Icc 0 T := Icc_subset_Icc_right hdT
  have hμ : volume.restrict (Icc 0 d) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono hIcc le_rfl
  refine ⟨hd₀, hg.2.2.1.mono_set hIcc, ?_, ?_, ?_⟩
  · intro x
    exact (hg.1 _ (hsub (radialRetract_mem_closedBall hρ x))).mono_measure hμ
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hIcc hg.2.1] with t ht
    exact ht.comp_continuous (continuous_radialRetract x₀ ρ)
      fun x ↦ hsub (radialRetract_mem_closedBall hρ x)
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hIcc
      (ae_forall_norm_le_of_isL1CaratheodoryWith hg)] with t ht x
    exact ht _ (hsub (radialRetract_mem_closedBall hρ x))

/-- **Theorem 2.1 (`ME-Stability_of_ODE.tex`, lines 177–180, closed-ball sharp form)**: Local
Carathéodory–Peano existence on `[0, d]` for an $L^1$-Carathéodory vector field on
`[0, T] × closedBall x₀ r` whenever `0 < d ≤ T` and `∫ s in 0..d, m s ≤ r`. -/
theorem exists_firstOrderCauchy_of_l1CaratheodoryOn_closedBall [ProperSpace E]
    {g : ℝ → E → E} {T r d : ℝ} {m : ℝ → ℝ} {x₀ : E}
    (hd₀ : 0 < d) (hdT : d ≤ T)
    (hg : IsL1CaratheodoryWith g T (Metric.closedBall x₀ r) m)
    (hm_int : (∫ s in (0 : ℝ)..d, m s) ≤ r) :
    ∃ x : ℝ → E, IsFirstOrderSol g d x₀ x ∧
      ∀ t ∈ Icc 0 d, x t ∈ Metric.closedBall x₀ r := by
  let ρ : ℝ := ∫ s in (0 : ℝ)..d, m s
  have hIcc_eq : (∫ s in Icc 0 d, m s) = ∫ s in (0 : ℝ)..d, m s := by
    rw [intervalIntegral.integral_of_le hd₀.le]
    exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
  have hρ_nonneg : 0 ≤ ρ := by
    dsimp only [ρ]
    rw [← hIcc_eq]
    exact setIntegral_nonneg_of_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hdT) hg.2.2.2.1)
  have hcb := caratheodoryBoundedOn_radialRetract hd₀.le hdT hρ_nonneg
    (Metric.closedBall_subset_closedBall hm_int) hg
  obtain ⟨x, _, hx_ac, hx0, hx_ball, _, hx_deriv, _⟩ := hcb.exists_solution x₀
  have hx_mem : ∀ t, x t ∈ Metric.closedBall x₀ ρ := fun t ↦ by
    dsimp only [ρ]; rw [← hIcc_eq]; exact hx_ball t
  refine ⟨x, ⟨hx_ac, hx0, ?_⟩, fun t _ ↦ Metric.closedBall_subset_closedBall hm_int (hx_mem t)⟩
  filter_upwards [hx_deriv] with t ht
  rwa [radialRetract_eq_self (hx_mem t)] at ht

/-- **Theorem 2.1 (`ME-Stability_of_ODE.tex`, lines 177–180, open-ball explicit-horizon form)**:
Local Carathéodory–Peano existence on `[0, d]` for an $L^1$-Carathéodory vector field on
`[0, T] × B(x₀, r)` whenever `0 < d ≤ T` and `∫ s in 0..d, m s < r`. -/
theorem exists_firstOrderCauchy_of_l1CaratheodoryOn_of_integral_lt [ProperSpace E]
    {g : ℝ → E → E} {T r d : ℝ} {m : ℝ → ℝ} {x₀ : E}
    (hd₀ : 0 < d) (hdT : d ≤ T)
    (hg : IsL1CaratheodoryWith g T (Metric.ball x₀ r) m)
    (hm_int : (∫ s in (0 : ℝ)..d, m s) < r) :
    ∃ x : ℝ → E, IsFirstOrderSol g d x₀ x ∧
      ∀ t ∈ Icc 0 d, x t ∈ Metric.ball x₀ r := by
  let ρ : ℝ := ∫ s in (0 : ℝ)..d, m s
  have hIcc_eq : (∫ s in Icc 0 d, m s) = ∫ s in (0 : ℝ)..d, m s := by
    rw [intervalIntegral.integral_of_le hd₀.le]
    exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
  have hρ_nonneg : 0 ≤ ρ := by
    dsimp only [ρ]
    rw [← hIcc_eq]
    exact setIntegral_nonneg_of_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hdT) hg.2.2.2.1)
  have hcb := caratheodoryBoundedOn_radialRetract hd₀.le hdT hρ_nonneg
    (Metric.closedBall_subset_ball hm_int) hg
  obtain ⟨x, _, hx_ac, hx0, hx_ball, _, hx_deriv, _⟩ := hcb.exists_solution x₀
  have hx_mem : ∀ t, x t ∈ Metric.closedBall x₀ ρ := fun t ↦ by
    dsimp only [ρ]; rw [← hIcc_eq]; exact hx_ball t
  refine ⟨x, ⟨hx_ac, hx0, ?_⟩, fun t _ ↦ Metric.closedBall_subset_ball hm_int (hx_mem t)⟩
  filter_upwards [hx_deriv] with t ht
  rwa [radialRetract_eq_self (hx_mem t)] at ht

/-- **Theorem 2.1 (`ME-Stability_of_ODE.tex`, lines 177–180, direct `IsL1CaratheodoryOn` form)**:
Any $L^1$-Carathéodory vector field on `[0, T] × B(x₀, r)` (`T > 0`, `r > 0`) admits a local
Carathéodory solution on `[0, d]` for some `d ∈ (0, T]` remaining in `B(x₀, r)`. -/
theorem exists_firstOrderCauchy_of_l1CaratheodoryOn [ProperSpace E]
    {g : ℝ → E → E} {T r : ℝ} {x₀ : E}
    (hT : 0 < T) (hr : 0 < r) (hg : IsL1CaratheodoryOn g T (Metric.ball x₀ r)) :
    ∃ d ∈ Ioc 0 T, ∃ x : ℝ → E, IsFirstOrderSol g d x₀ x ∧
      ∀ t ∈ Icc 0 d, x t ∈ Metric.ball x₀ r := by
  obtain ⟨m, hgw⟩ := isL1CaratheodoryOn_iff_exists_with.mp hg
  have hm_uIcc : IntegrableOn m (uIcc 0 T) := by
    rw [uIcc_of_le hT.le]
    exact hgw.2.2.1
  have hcont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, m s) (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval hm_uIcc
    rwa [uIcc_of_le hT.le] at h
  have h0 : (∫ s in (0 : ℝ)..(0 : ℝ), m s) = 0 := intervalIntegral.integral_same
  have htend : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, m s) (𝓝[Icc 0 T] 0) (𝓝 0) := by
    have h := hcont.continuousWithinAt (left_mem_Icc.mpr hT.le)
    rw [ContinuousWithinAt, h0] at h
    exact h
  have hlt : ∀ᶠ t in 𝓝[Icc 0 T] 0, (∫ s in (0 : ℝ)..t, m s) < r :=
    htend.eventually (Iio_mem_nhds hr)
  have hnhds_Ioc : (𝓝[Ioc 0 T] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hT.ne]
    exact left_mem_Icc.mpr hT.le
  have hle_filter : 𝓝[Ioc 0 T] 0 ≤ 𝓝[Icc 0 T] 0 := nhdsWithin_mono 0 Ioc_subset_Icc_self
  obtain ⟨d, hd_lt, hd_mem⟩ := ((hlt.filter_mono hle_filter).and self_mem_nhdsWithin).exists
  obtain ⟨x, hx_sol, hx_ball⟩ :=
    exists_firstOrderCauchy_of_l1CaratheodoryOn_of_integral_lt hd_mem.1 hd_mem.2 hgw hd_lt
  exact ⟨d, hd_mem, x, hx_sol, hx_ball⟩

private lemma uniqueness_firstOrderCauchy_of_l1_lipschitz_of_integrableOn [CompleteSpace E]
    {g : ℝ → E → E} {T : ℝ} {U : Set E} {l : ℝ → ℝ} {x₀ y₀ : E}
    (hT : 0 ≤ T) (hl : IntegrableOn l (Icc 0 T))
    (hlip : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x ∈ U, ∀ y ∈ U, ‖g t x - g t y‖ ≤ l t * ‖x - y‖)
    {x y : ℝ → E} (hx : IsFirstOrderSol g T x₀ x) (hy : IsFirstOrderSol g T y₀ y)
    (hx₀ : x₀ = y₀)
    (hxU : ∀ t ∈ Icc 0 T, x t ∈ U) (hyU : ∀ t ∈ Icc 0 T, y t ∈ U)
    (hgx : IntegrableOn (fun t ↦ g t (x t)) (Icc 0 T))
    (hgy : IntegrableOn (fun t ↦ g t (y t)) (Icc 0 T)) :
    EqOn x y (Icc 0 T) := by
  let k : ℝ → ℝ := fun t ↦ max (l t) 0
  have hk : IntegrableOn k (Icc 0 T) := by
    refine hl.norm.mono'
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable hl.aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hk₀ : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ k t :=
    Eventually.of_forall fun t ↦ le_max_right _ _
  have hklip : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ x ∈ U, ∀ y ∈ U, ‖g t x - g t y‖ ≤ k t * ‖x - y‖ := by
    filter_upwards [hlip] with t ht x hxU' y hyU'
    exact (ht x hxU' y hyU').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hx_int : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in 0..t, g s (x s) := by
    have h := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT hgx).mp ⟨hx.1, hx.2.2⟩
    intro t ht
    simpa only [hx.2.1] using h t ht
  have hy_int : ∀ t ∈ Icc 0 T, y t = y₀ + ∫ s in 0..t, g s (y s) := by
    have h := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT hgy).mp ⟨hy.1, hy.2.2⟩
    intro t ht
    simpa only [hy.2.1] using h t ht
  have hx_c : ContinuousOn x (Icc 0 T) := uIcc_of_le hT ▸ hx.1.continuousOn'
  have hy_c : ContinuousOn y (Icc 0 T) := uIcc_of_le hT ▸ hy.1.continuousOn'
  have hdiff_cont : ContinuousOn (fun t ↦ ‖x t - y t‖) (Icc 0 T) := (hx_c.sub hy_c).norm
  have hgron : ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ 0 + ∫ s in 0..t, k s * ‖x s - y s‖ := by
    intro t ht
    rw [zero_add, hx_int t ht, hy_int t ht, hx₀, add_sub_add_left_eq_sub]
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hix := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hgx.mono_set hsub)
    have hiy := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hgy.mono_set hsub)
    rw [← intervalIntegral.integral_sub hix hiy]
    have hidom : IntervalIntegrable (fun s ↦ k s * ‖x s - y s‖) volume 0 t := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdiff_cont
      refine ((hk.mono_set hsub).norm.mul_const (max M 0)).mono'
        ((hk.mono_set hsub).aestronglyMeasurable.mul
          ((hdiff_cont.mono hsub).aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((hM s (hsub hs)).trans (le_max_left M 0)) (norm_nonneg _)
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hidom
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hklip] with s hs hst
    have hsb : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
    exact hs hsb (x s) (hxU s hsb) (y s) (hyU s hsb)
  have hbound := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    hdiff_cont hk hk₀ hgron
  intro t ht
  have h0 : ‖x t - y t‖ ≤ 0 := by simpa only [zero_mul] using hbound t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- **Theorem 2.2 (`ME-Stability_of_ODE.tex`, lines 182–187): Uniqueness for first-order
Carathéodory Cauchy problems**.
On a finite-dimensional real normed space `E` (`ℝⁿ` in the source), if `0 ≤ T`, `l ∈ L¹([0, T])`,
and `‖g t x - g t y‖ ≤ l t * ‖x - y‖` for all `x, y ∈ U` and a.e. `t ∈ [0, T]`, then any two
Carathéodory solutions `x, y` of `S(g, x₀)` remaining in `U` on `[0, T]` coincide on `[0, T]`. -/
theorem uniqueness_firstOrderCauchy_of_l1_lipschitz [FiniteDimensional ℝ E]
    {g : ℝ → E → E} {T : ℝ} {U : Set E} {l : ℝ → ℝ} {x₀ y₀ : E}
    (hT : 0 ≤ T) (hl : IntegrableOn l (Icc 0 T))
    (hlip : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x ∈ U, ∀ y ∈ U, ‖g t x - g t y‖ ≤ l t * ‖x - y‖)
    {x y : ℝ → E} (hx : IsFirstOrderSol g T x₀ x) (hy : IsFirstOrderSol g T y₀ y)
    (hx₀ : x₀ = y₀)
    (hxU : ∀ t ∈ Icc 0 T, x t ∈ U) (hyU : ∀ t ∈ Icc 0 T, y t ∈ U) :
    EqOn x y (Icc 0 T) := by
  have hInt : ∀ z₀ z, IsFirstOrderSol g T z₀ z → IntegrableOn (fun t ↦ g t (z t)) (Icc 0 T) :=
    fun _ z hz ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp <|
      hz.1.intervalIntegrable_of_ae_hasDerivAt <| by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hz.2.2] with t ht hmem
        rw [uIoc_of_le hT] at hmem; exact ht (Ioc_subset_Icc_self hmem)
  exact uniqueness_firstOrderCauchy_of_l1_lipschitz_of_integrableOn
    hT hl hlip hx hy hx₀ hxU hyU (hInt x₀ x hx) (hInt y₀ y hy)

private lemma integrableOn_comp_of_ball [ProperSpace E]
    {g : ℝ → E → E} {T d r : ℝ} {m : ℝ → ℝ} {x₀ : E} {y : ℝ → E}
    (hd₀ : 0 ≤ d) (hdT : d ≤ T)
    (hg : IsL1CaratheodoryWith g T (Metric.ball x₀ r) m)
    (hy_cont : ContinuousOn y (Icc 0 d)) (hy_ball : ∀ t ∈ Icc 0 d, y t ∈ Metric.ball x₀ r) :
    IntegrableOn (fun t ↦ g t (y t)) (Icc 0 d) := by
  have hne : (Icc 0 d).Nonempty := ⟨0, left_mem_Icc.mpr hd₀⟩
  have hdist_cont : ContinuousOn (fun t ↦ dist (y t) x₀) (Icc 0 d) :=
    continuous_dist.comp_continuousOn (hy_cont.prodMk continuousOn_const)
  obtain ⟨tₘ, htₘ, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hdist_cont
  let ρ : ℝ := dist (y tₘ) x₀
  have hρ_nonneg : 0 ≤ ρ := dist_nonneg
  have hρ_lt : ρ < r := hy_ball tₘ htₘ
  have hcb := caratheodoryBoundedOn_radialRetract hd₀ hdT hρ_nonneg
    (Metric.closedBall_subset_ball hρ_lt) hg
  have hint := hcb.integrableOn_comp hy_cont
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Icc
  exact congrArg (g t) (radialRetract_eq_self (hmax ht))

/-- **Combined local existence and uniqueness (Theorems 2.1 + 2.2)** for an $L^1$-Carathéodory
vector field on `[0, T] × B(x₀, r)` that is also $L^1$-Lipschitz in `x` on `B(x₀, r)`. -/
theorem existsUnique_firstOrderCauchy_of_l1CaratheodoryOn_lipschitz [ProperSpace E]
    {g : ℝ → E → E} {T r d : ℝ} {m l : ℝ → ℝ} {x₀ : E}
    (hd₀ : 0 < d) (hdT : d ≤ T)
    (hg : IsL1CaratheodoryWith g T (Metric.ball x₀ r) m)
    (hm_int : (∫ s in (0 : ℝ)..d, m s) < r)
    (hl : IntegrableOn l (Icc 0 T))
    (hlip : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      ‖g t x - g t y‖ ≤ l t * ‖x - y‖) :
    ∃ x : ℝ → E, IsFirstOrderSol g d x₀ x ∧
      (∀ t ∈ Icc 0 d, x t ∈ Metric.ball x₀ r) ∧
      ∀ y : ℝ → E, IsFirstOrderSol g d x₀ y → (∀ t ∈ Icc 0 d, y t ∈ Metric.ball x₀ r) →
        EqOn y x (Icc 0 d) := by
  obtain ⟨x, hx_sol, hx_ball⟩ :=
    exists_firstOrderCauchy_of_l1CaratheodoryOn_of_integral_lt hd₀ hdT hg hm_int
  have hx_cont : ContinuousOn x (Icc 0 d) := uIcc_of_le hd₀.le ▸ hx_sol.1.continuousOn'
  have hgx := integrableOn_comp_of_ball hd₀.le hdT hg hx_cont hx_ball
  have hIcc : Icc 0 d ⊆ Icc 0 T := Icc_subset_Icc_right hdT
  have hμ : volume.restrict (Icc 0 d) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono hIcc le_rfl
  refine ⟨x, hx_sol, hx_ball, fun y hy_sol hy_ball ↦ ?_⟩
  have hy_cont : ContinuousOn y (Icc 0 d) := uIcc_of_le hd₀.le ▸ hy_sol.1.continuousOn'
  have hgy := integrableOn_comp_of_ball hd₀.le hdT hg hy_cont hy_ball
  exact uniqueness_firstOrderCauchy_of_l1_lipschitz_of_integrableOn hd₀.le (hl.mono_set hIcc)
    (hlip.filter_mono (ae_mono hμ)) hy_sol hx_sol rfl hy_ball hx_ball hgy hgx

/-- **Non-uniqueness counterexample for Theorem 2.1 (`ME-Stability_of_ODE.tex`, lines 177–180)
without spatial Lipschitz**: `g(t, x) = 2 √|x|` is $L^1$-Carathéodory on `[0, 1] × B(0, 1)` with
`m(t) = 2` and `∫₀^{1/4} 2 ds = 1/2 < 1`, yet `x₁(t) = 0` and `x₂(t) = t²` are two distinct
solutions of `S(g, 0)` on `[0, 1/4]` remaining in `B(0, 1)`. -/
theorem not_unique_firstOrderCauchy_of_l1CaratheodoryOn :
    let g : ℝ → ℝ → ℝ := fun _ x ↦ 2 * Real.sqrt |x|
    let x₁ : ℝ → ℝ := fun _ ↦ 0
    let x₂ : ℝ → ℝ := fun t ↦ t ^ 2
    IsL1CaratheodoryWith g 1 (Metric.ball (0 : ℝ) 1) (fun _ ↦ (2 : ℝ)) ∧
    (∫ _ in (0 : ℝ)..(1 / 4 : ℝ), (2 : ℝ)) < 1 ∧
    IsFirstOrderSol g (1 / 4) 0 x₁ ∧
    IsFirstOrderSol g (1 / 4) 0 x₂ ∧
    (∀ t ∈ Icc (0 : ℝ) (1 / 4), x₁ t ∈ Metric.ball (0 : ℝ) 1) ∧
    (∀ t ∈ Icc (0 : ℝ) (1 / 4), x₂ t ∈ Metric.ball (0 : ℝ) 1) ∧
    x₁ (1 / 4) ≠ x₂ (1 / 4) := by
  intro g x₁ x₂
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _; exact aestronglyMeasurable_const
  · exact Eventually.of_forall fun _ ↦ (continuous_const.mul (continuous_abs.sqrt)).continuousOn
  · exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  · exact Eventually.of_forall fun _ ↦ by norm_num
  · intro x hx
    refine Eventually.of_forall fun _ ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    have hsqrt : Real.sqrt |x| ≤ 1 := (Real.sqrt_le_sqrt hx.le).trans_eq Real.sqrt_one
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
    linarith
  · norm_num [intervalIntegral.integral_const, smul_eq_mul]
  · refine ⟨(LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval,
      rfl, Eventually.of_forall fun t ↦ ?_⟩
    simpa [x₁, g] using hasDerivAt_const t (0 : ℝ)
  · have hx₂_ac : AbsolutelyContinuousOnInterval x₂ 0 (1 / 4) := by
      have hlip : LipschitzOnWith 1 (fun t : ℝ ↦ t ^ 2) (Icc 0 (1 / 4)) := by
        intro a ha b hb
        simp only [edist_dist, ENNReal.coe_one, one_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.dist_eq, Real.dist_eq, show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul,
          abs_of_nonneg (by linarith [ha.1, hb.1] : 0 ≤ a + b)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [ha.2, hb.2])
      exact (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4) ▸ hlip).absolutelyContinuousOnInterval
    refine ⟨hx₂_ac, by norm_num [x₂], ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hderiv : HasDerivAt x₂ (2 * t) t :=
      (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).congr_deriv
        (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [x₂, sq])
    have hsq : 2 * Real.sqrt |t ^ 2| = 2 * t := by
      rw [abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.1]
    simpa [g, x₂, hsq] using hderiv
  · intro t _; simp [x₁]
  · intro t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
    nlinarith [ht.1, ht.2]
  · norm_num [x₁, x₂]

/-- **Global existence and uniqueness for first-order $L^1$-Carathéodory–Lipschitz Cauchy
problems** (Theorems 2.1–2.2, `ME-Stability_of_ODE.tex`, lines 177–187). -/
theorem existsUnique_firstOrderCauchy_of_caratheodoryLipschitz [CompleteSpace E]
    {g : ℝ → E → E} {T : ℝ} {l : ℝ → ℝ}
    (hg : ODE.IsCaratheodoryLipschitzOn g 0 T l) (x₀ : E) :
    ∃ x : ℝ → E, IsFirstOrderSol g T x₀ x ∧
      ∀ y : ℝ → E, IsFirstOrderSol g T x₀ y → EqOn y x (Icc 0 T) := by
  refine ⟨hg.forwardSol x₀, ⟨hg.absolutelyContinuousOnInterval_forwardSol x₀,
    hg.forwardSol_initial x₀, hg.ae_hasDerivAt_forwardSol x₀⟩, ?_⟩
  intro y hy
  have hy_c : ContinuousOn y (Icc 0 T) := uIcc_of_le hg.le ▸ hy.1.continuousOn'
  have hy_int : ∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in 0..t, g s (y s) := by
    have h := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hg.le (hg.integrableOn_comp hy_c)).mp ⟨hy.1, hy.2.2⟩
    intro t ht
    simpa only [hy.2.1] using h t ht
  exact hg.eqOn_forwardSol_of_eq_add_intervalIntegral hy_c hy_int

end FirstOrderCauchy

/-! ### Section 2.2: Second-order Cauchy problems and state-space augmentation -/

section FirstOrderLiftDef

variable {E : Type*}

/-- First-order state-space lift `f̃(t, (x, y)) = (y, f(t, x, y))` on `WithLp 2 (E × E)`. -/
@[expose] def firstOrderLift (f : ℝ → E → E → E) (t : ℝ) (u : WithLp 2 (E × E)) :
    WithLp 2 (E × E) :=
  WithLp.toLp 2 (u.ofLp.2, f t u.ofLp.1 u.ofLp.2)

/-- Definitional unfolding of `firstOrderLift`. -/
theorem firstOrderLift_def (f : ℝ → E → E → E) (t : ℝ) (u : WithLp 2 (E × E)) :
    firstOrderLift f t u = WithLp.toLp 2 (u.ofLp.2, f t u.ofLp.1 u.ofLp.2) :=
  rfl

/-- Coordinate evaluation of `firstOrderLift`. -/
@[simp, grind =]
theorem firstOrderLift_apply (f : ℝ → E → E → E) (t : ℝ) (x y : E) :
    firstOrderLift f t (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (y, f t x y) :=
  rfl

end FirstOrderLiftDef

section SecondOrderCauchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **strong / Carathéodory solution** on `[0, T]` to the second-order
Cauchy problem `ẍ(t) = f(t, x(t), ẋ(t))`, `x(0) = x₀`, `ẋ(0) = v₀`, with velocity curve
`v : ℝ → E`, if `x` and `v` are absolutely continuous on `[0, T]`, `x 0 = x₀`, `v 0 = v₀`,
`HasDerivAt x (v t) t` for a.e. `t ∈ [0, T]`, and `HasDerivAt v (f t (x t) (v t)) t` for a.e.
`t ∈ [0, T]`. -/
@[expose] def IsSecondOrderSol (f : ℝ → E → E → E) (T : ℝ) (x₀ v₀ : E) (x v : ℝ → E) : Prop :=
  AbsolutelyContinuousOnInterval x 0 T ∧
  AbsolutelyContinuousOnInterval v 0 T ∧
  x 0 = x₀ ∧
  v 0 = v₀ ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (v t) t) ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt v (f t (x t) (v t)) t)

/-- Definitional unfolding of `IsSecondOrderSol`. -/
theorem isSecondOrderSol_def (f : ℝ → E → E → E) (T : ℝ) (x₀ v₀ : E) (x v : ℝ → E) :
    IsSecondOrderSol f T x₀ v₀ x v =
      (AbsolutelyContinuousOnInterval x 0 T ∧
      AbsolutelyContinuousOnInterval v 0 T ∧
      x 0 = x₀ ∧
      v 0 = v₀ ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (v t) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt v (f t (x t) (v t)) t)) :=
  rfl

/-- Characterization of `IsSecondOrderSol`. -/
@[grind =]
theorem isSecondOrderSol_iff {f : ℝ → E → E → E} {T : ℝ} {x₀ v₀ : E} {x v : ℝ → E} :
    IsSecondOrderSol f T x₀ v₀ x v ↔
      AbsolutelyContinuousOnInterval x 0 T ∧
      AbsolutelyContinuousOnInterval v 0 T ∧
      x 0 = x₀ ∧
      v 0 = v₀ ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (v t) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt v (f t (x t) (v t)) t) :=
  Iff.rfl

/-- Equivalence between second-order solutions `(x, v)` of `S(f, x₀, v₀)` and first-order
solutions `t ↦ WithLp.toLp 2 (x t, v t)` of `S(firstOrderLift f, (x₀, v₀))`. -/
theorem isSecondOrderSol_iff_firstOrderSol {f : ℝ → E → E → E} {T : ℝ} {x₀ v₀ : E}
    {x v : ℝ → E} :
    IsSecondOrderSol f T x₀ v₀ x v ↔
      IsFirstOrderSol (firstOrderLift f) T (WithLp.toLp 2 (x₀, v₀))
        (fun t ↦ WithLp.toLp 2 (x t, v t)) := by
  let e : WithLp 2 (E × E) ≃L[ℝ] E × E := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  have he_ac : AbsolutelyContinuousOnInterval (fun t ↦ WithLp.toLp 2 (x t, v t)) 0 T ↔
      AbsolutelyContinuousOnInterval x 0 T ∧ AbsolutelyContinuousOnInterval v 0 T := by
    constructor
    · intro h
      exact ⟨((ContinuousLinearMap.fst ℝ E E).comp
          e.toContinuousLinearMap).lipschitzWith.comp_absolutelyContinuousOnInterval h,
        ((ContinuousLinearMap.snd ℝ E E).comp
          e.toContinuousLinearMap).lipschitzWith.comp_absolutelyContinuousOnInterval h⟩
    · rintro ⟨hx, hv⟩
      exact e.symm.lipschitzWith.comp_absolutelyContinuousOnInterval (hx.prodMk hv)
  have he_init : WithLp.toLp 2 (x 0, v 0) = WithLp.toLp 2 (x₀, v₀) ↔ x 0 = x₀ ∧ v 0 = v₀ := by
    simp [WithLp.toLp.injEq, Prod.mk.injEq]
  have he_deriv :
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt (fun s ↦ WithLp.toLp 2 (x s, v s))
          (firstOrderLift f t (WithLp.toLp 2 (x t, v t))) t) ↔
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (v t) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt v (f t (x t) (v t)) t) := by
    rw [← eventually_and]
    refine eventually_congr (Eventually.of_forall fun t ↦ ?_)
    constructor
    · intro h
      have h' := e.hasFDerivAt.comp_hasDerivAt t h
      exact ⟨(hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E)).comp_hasDerivAt t h',
        (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E)).comp_hasDerivAt t h'⟩
    · rintro ⟨hx, hv⟩
      exact e.symm.hasFDerivAt.comp_hasDerivAt t (hx.prodMk hv)
  simp only [isSecondOrderSol_iff, isFirstOrderSol_iff, he_ac, he_init, he_deriv]
  tauto

/-- **Global existence and uniqueness for second-order Carathéodory–Lipschitz Cauchy problems**
(Section 2 corollary). -/
theorem existsUnique_secondOrderCauchy_of_caratheodoryLipschitz [CompleteSpace E]
    {f : ℝ → E → E → E} {T : ℝ} {l : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (firstOrderLift f) 0 T l) (x₀ v₀ : E) :
    ∃ x v : ℝ → E, IsSecondOrderSol f T x₀ v₀ x v ∧
      ∀ x' v' : ℝ → E, IsSecondOrderSol f T x₀ v₀ x' v' →
        EqOn x' x (Icc 0 T) ∧ EqOn v' v (Icc 0 T) := by
  obtain ⟨u, hu_sol, hu_uniq⟩ :=
    existsUnique_firstOrderCauchy_of_caratheodoryLipschitz hf (WithLp.toLp 2 (x₀, v₀))
  let x : ℝ → E := fun t ↦ (u t).ofLp.1
  let v : ℝ → E := fun t ↦ (u t).ofLp.2
  have hu_eq : (fun t ↦ WithLp.toLp 2 (x t, v t)) = u := by
    funext t; rfl
  have hxv_sol : IsSecondOrderSol f T x₀ v₀ x v :=
    isSecondOrderSol_iff_firstOrderSol.mpr (hu_eq ▸ hu_sol)
  refine ⟨x, v, hxv_sol, fun x' v' hxv' ↦ ?_⟩
  have hu' := hu_uniq (fun t ↦ WithLp.toLp 2 (x' t, v' t))
    (isSecondOrderSol_iff_firstOrderSol.mp hxv')
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact congrArg (fun z : WithLp 2 (E × E) ↦ z.ofLp.1) (hu' ht)
  · exact congrArg (fun z : WithLp 2 (E × E) ↦ z.ofLp.2) (hu' ht)

/-- Second-order $L^1$-Carathéodory conditions on `[0, T] × U₁ × U₂` with integrable majorant
`g_r ∈ L¹([0, T], ℝ⁺)` (`ME-Stability_of_ODE.tex`, Section 2 Corollary, lines 212–219). -/
@[expose] def IsSecondOrderL1CaratheodoryOn (f : ℝ → E → E → E) (T : ℝ) (U₁ U₂ : Set E)
    (g_r : ℝ → ℝ) : Prop :=
  (∀ x ∈ U₁, ∀ y ∈ U₂, AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Icc 0 T))) ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 T),
    ContinuousOn (fun p : E × E ↦ f t p.1 p.2) (U₁ ×ˢ U₂)) ∧
  IntegrableOn g_r (Icc 0 T) ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ g_r t) ∧
  ∀ x ∈ U₁, ∀ y ∈ U₂, ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖f t x y‖ ≤ g_r t

omit [NormedSpace ℝ E] in
/-- Definitional unfolding of `IsSecondOrderL1CaratheodoryOn`. -/
theorem isSecondOrderL1CaratheodoryOn_def (f : ℝ → E → E → E) (T : ℝ) (U₁ U₂ : Set E)
    (g_r : ℝ → ℝ) :
    IsSecondOrderL1CaratheodoryOn f T U₁ U₂ g_r =
      ((∀ x ∈ U₁, ∀ y ∈ U₂, AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Icc 0 T))) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        ContinuousOn (fun p : E × E ↦ f t p.1 p.2) (U₁ ×ˢ U₂)) ∧
      IntegrableOn g_r (Icc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ g_r t) ∧
      ∀ x ∈ U₁, ∀ y ∈ U₂, ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖f t x y‖ ≤ g_r t) :=
  rfl

omit [NormedSpace ℝ E] in
/-- Characterization of `IsSecondOrderL1CaratheodoryOn`. -/
theorem isSecondOrderL1CaratheodoryOn_iff {f : ℝ → E → E → E} {T : ℝ} {U₁ U₂ : Set E}
    {g_r : ℝ → ℝ} :
    IsSecondOrderL1CaratheodoryOn f T U₁ U₂ g_r ↔
      (∀ x ∈ U₁, ∀ y ∈ U₂, AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Icc 0 T))) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        ContinuousOn (fun p : E × E ↦ f t p.1 p.2) (U₁ ×ˢ U₂)) ∧
      IntegrableOn g_r (Icc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ g_r t) ∧
      ∀ x ∈ U₁, ∀ y ∈ U₂, ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖f t x y‖ ≤ g_r t :=
  Iff.rfl

omit [NormedSpace ℝ E] in
private lemma withLp_fst_norm_le {u : WithLp 2 (E × E)} : ‖u.ofLp.1‖ ≤ ‖u‖ := by
  have hsq : ‖u‖ ^ 2 = ‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 u
  have hle : ‖u.ofLp.1‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    change ‖u.fst‖ ^ 2 ≤ ‖u‖ ^ 2
    rw [hsq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  nlinarith [norm_nonneg u.ofLp.1, norm_nonneg u]

omit [NormedSpace ℝ E] in
private lemma withLp_snd_norm_le {u : WithLp 2 (E × E)} : ‖u.ofLp.2‖ ≤ ‖u‖ := by
  have hsq : ‖u‖ ^ 2 = ‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 u
  have hle : ‖u.ofLp.2‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    change ‖u.snd‖ ^ 2 ≤ ‖u‖ ^ 2
    rw [hsq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [norm_nonneg u.ofLp.2, norm_nonneg u]

omit [NormedSpace ℝ E] in
private lemma norm_withLp_toLp_le (a b : E) :
    ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  have hsq : ‖WithLp.toLp 2 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (a, b))
  have hle : ‖WithLp.toLp 2 (a, b)‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
    rw [hsq]
    nlinarith [norm_nonneg a, norm_nonneg b]
  nlinarith [norm_nonneg (WithLp.toLp 2 (a, b)), norm_nonneg a, norm_nonneg b]

/-- The first-order state-space lift `firstOrderLift f` inherits `IsL1CaratheodoryOn` on the
lifted ball `Metric.ball (WithLp.toLp 2 (x₀, v₀)) r` from `IsSecondOrderL1CaratheodoryOn`. -/
theorem firstOrderLift_isL1CaratheodoryOn {f : ℝ → E → E → E} {T r : ℝ} {g_r : ℝ → ℝ}
    {x₀ v₀ : E}
    (hf : IsSecondOrderL1CaratheodoryOn f T (Metric.ball x₀ r) (Metric.ball v₀ r) g_r) :
    IsL1CaratheodoryOn (firstOrderLift f) T (Metric.ball (WithLp.toLp 2 (x₀, v₀)) r) := by
  let e : WithLp 2 (E × E) ≃L[ℝ] E × E := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  have hmem : ∀ u : WithLp 2 (E × E), u ∈ Metric.ball (WithLp.toLp 2 (x₀, v₀)) r →
      u.ofLp.1 ∈ Metric.ball x₀ r ∧ u.ofLp.2 ∈ Metric.ball v₀ r := by
    intro u hu
    simp only [Metric.mem_ball, dist_eq_norm] at hu ⊢
    change ‖(u - WithLp.toLp 2 (x₀, v₀)).ofLp.1‖ < r ∧
      ‖(u - WithLp.toLp 2 (x₀, v₀)).ofLp.2‖ < r
    exact ⟨withLp_fst_norm_le.trans_lt hu, withLp_snd_norm_le.trans_lt hu⟩
  refine ⟨?_, ?_, fun t ↦ ‖v₀‖ + max r 0 + g_r t, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨hx, hy⟩ := hmem u hu
    have hm : AEStronglyMeasurable (fun t ↦ (u.ofLp.2, f t u.ofLp.1 u.ofLp.2))
        (volume.restrict (Icc 0 T)) :=
      aestronglyMeasurable_const.prodMk (hf.1 _ hx _ hy)
    exact e.symm.continuous.comp_aestronglyMeasurable hm
  · filter_upwards [hf.2.1] with t ht
    have hcont1 : ContinuousOn (fun u : WithLp 2 (E × E) ↦ u.ofLp.2)
        (Metric.ball (WithLp.toLp 2 (x₀, v₀)) r) :=
      ((ContinuousLinearMap.snd ℝ E E).comp e.toContinuousLinearMap).continuous.continuousOn
    have hcont2 : ContinuousOn (fun u : WithLp 2 (E × E) ↦ f t u.ofLp.1 u.ofLp.2)
        (Metric.ball (WithLp.toLp 2 (x₀, v₀)) r) :=
      ht.comp e.continuous.continuousOn fun u hu ↦ hmem u hu
    exact e.symm.continuous.comp_continuousOn (hcont1.prodMk hcont2)
  · exact (integrableOn_const (C := ‖v₀‖ + max r 0) (hs := measure_Icc_lt_top.ne)).add hf.2.2.1
  · filter_upwards [hf.2.2.2.1] with t ht
    exact add_nonneg (add_nonneg (norm_nonneg v₀) (le_max_right r 0)) ht
  · intro u hu
    obtain ⟨hx, hy⟩ := hmem u hu
    filter_upwards [hf.2.2.2.2 _ hx _ hy] with t ht_bdd
    have hy_bound : ‖u.ofLp.2‖ ≤ ‖v₀‖ + max r 0 := by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      calc ‖u.ofLp.2‖ = ‖(u.ofLp.2 - v₀) + v₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖u.ofLp.2 - v₀‖ + ‖v₀‖ := norm_add_le _ _
        _ ≤ max r 0 + ‖v₀‖ := add_le_add (hy.le.trans (le_max_left r 0)) le_rfl
        _ = ‖v₀‖ + max r 0 := add_comm _ _
    have hnorm : ‖firstOrderLift f t u‖ ≤ ‖u.ofLp.2‖ + ‖f t u.ofLp.1 u.ofLp.2‖ :=
      norm_withLp_toLp_le _ _
    linarith

omit [NormedSpace ℝ E] in
private lemma ae_forall_norm_le_of_isSecondOrderL1CaratheodoryOn [ProperSpace E]
    {f : ℝ → E → E → E} {T : ℝ} {U₁ U₂ : Set E} {g_r : ℝ → ℝ}
    (hf : IsSecondOrderL1CaratheodoryOn f T U₁ U₂ g_r) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x ∈ U₁, ∀ y ∈ U₂, ‖f t x y‖ ≤ g_r t := by
  have : TopologicalSpace.SeparableSpace (U₁ ×ˢ U₂) := inferInstance
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (U₁ ×ˢ U₂)
  have hD_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ p ∈ D, ‖f t p.1.1 p.1.2‖ ≤ g_r t :=
    (ae_ball_iff hD_cnt).mpr fun p _ ↦ hf.2.2.2.2 p.1.1 p.2.1 p.1.2 p.2.2
  filter_upwards [hf.2.1, hD_ae] with t ht_cont ht_bound x hx y hy
  let S : Set (U₁ ×ˢ U₂) := {p : U₁ ×ˢ U₂ | ‖f t p.1.1 p.1.2‖ ≤ g_r t}
  have hS_closed : IsClosed S :=
    isClosed_le ht_cont.domRestrict.norm continuous_const
  have hD_sub : D ⊆ S := ht_bound
  have hU_sub : univ ⊆ S := by
    rw [← hD_dense.closure_eq]
    exact closure_minimal hD_sub hS_closed
  exact hU_sub (mem_univ (⟨(x, y), ⟨hx, hy⟩⟩ : U₁ ×ˢ U₂))

private lemma properSpace_withLp_two_prod [ProperSpace E] : ProperSpace (WithLp 2 (E × E)) := by
  let e : WithLp 2 (E × E) ≃L[ℝ] E × E := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  refine ⟨fun c r ↦ ?_⟩
  have hsub : Metric.closedBall c r ⊆
      e ⁻¹' (Metric.closedBall (e c).1 r ×ˢ Metric.closedBall (e c).2 r) := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      exact (withLp_fst_norm_le (u := u - c)).trans hu
    · rw [Metric.mem_closedBall, dist_eq_norm]
      exact (withLp_snd_norm_le (u := u - c)).trans hu
  have hcomp : IsCompact (e ⁻¹' (Metric.closedBall (e c).1 r ×ˢ Metric.closedBall (e c).2 r)) :=
    e.toHomeomorph.isCompact_preimage.mpr
      ((isCompact_closedBall (e c).1 r).prod (isCompact_closedBall (e c).2 r))
  exact hcomp.of_isClosed_subset Metric.isClosed_closedBall hsub

private lemma exists_secondOrderCauchy_of_l1CaratheodoryOn_aux [ProperSpace E]
    {f : ℝ → E → E → E} {T d : ℝ} {U₁ U₂ : Set E} {g_r : ℝ → ℝ} {x₀ v₀ : E}
    (hd₀ : 0 < d) (hdT : d ≤ T)
    (hf : IsSecondOrderL1CaratheodoryOn f T U₁ U₂ g_r)
    (hsub₁ : Metric.closedBall x₀ (d * (‖v₀‖ + ∫ s in (0 : ℝ)..d, g_r s)) ⊆ U₁)
    (hsub₂ : Metric.closedBall v₀ (∫ s in (0 : ℝ)..d, g_r s) ⊆ U₂) :
    ∃ x v : ℝ → E, IsSecondOrderSol f d x₀ v₀ x v ∧
      ∀ t ∈ Icc 0 d, x t ∈ U₁ ∧ v t ∈ U₂ := by
  have : ProperSpace (WithLp 2 (E × E)) := properSpace_withLp_two_prod
  let ρ₂ : ℝ := ∫ s in (0 : ℝ)..d, g_r s
  let ρ₁ : ℝ := d * (‖v₀‖ + ρ₂)
  have hIcc_eq : (∫ s in Icc 0 d, g_r s) = ∫ s in (0 : ℝ)..d, g_r s := by
    rw [intervalIntegral.integral_of_le hd₀.le]
    exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
  have hρ₂_nonneg : 0 ≤ ρ₂ := by
    dsimp only [ρ₂]
    rw [← hIcc_eq]
    exact setIntegral_nonneg_of_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hdT) hf.2.2.2.1)
  have hρ₁_nonneg : 0 ≤ ρ₁ := mul_nonneg hd₀.le (add_nonneg (norm_nonneg v₀) hρ₂_nonneg)
  let π₁ : E → E := radialRetract x₀ ρ₁
  let π₂ : E → E := radialRetract v₀ ρ₂
  let F : ℝ → WithLp 2 (E × E) → WithLp 2 (E × E) :=
    fun t u ↦ WithLp.toLp 2 (π₂ u.ofLp.2, f t (π₁ u.ofLp.1) (π₂ u.ofLp.2))
  let M : ℝ → ℝ := fun t ↦ ‖v₀‖ + ρ₂ + g_r t
  let e : WithLp 2 (E × E) ≃L[ℝ] E × E := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  have hIcc : Icc 0 d ⊆ Icc 0 T := Icc_subset_Icc_right hdT
  have hμ : volume.restrict (Icc 0 d) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono hIcc le_rfl
  have hM_int : IntegrableOn M (Icc 0 d) :=
    (integrableOn_const (C := ‖v₀‖ + ρ₂) (hs := measure_Icc_lt_top.ne)).add
      (hf.2.2.1.mono_set hIcc)
  have hF_cb : ODE.IsCaratheodoryBoundedOn F 0 d M := by
    refine ⟨hd₀.le, hM_int, ?_, ?_, ?_⟩
    · intro u
      have h1 : π₁ u.ofLp.1 ∈ U₁ := hsub₁ (radialRetract_mem_closedBall hρ₁_nonneg u.ofLp.1)
      have h2 : π₂ u.ofLp.2 ∈ U₂ := hsub₂ (radialRetract_mem_closedBall hρ₂_nonneg u.ofLp.2)
      have hm := (hf.1 _ h1 _ h2).mono_measure hμ
      exact e.symm.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_const.prodMk hm)
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hIcc hf.2.1] with t ht
      have hcont_pair : Continuous (fun u : WithLp 2 (E × E) ↦ (π₁ u.ofLp.1, π₂ u.ofLp.2)) :=
        ((continuous_radialRetract x₀ ρ₁).comp
          ((ContinuousLinearMap.fst ℝ E E).comp e.toContinuousLinearMap).continuous).prodMk
          ((continuous_radialRetract v₀ ρ₂).comp
            ((ContinuousLinearMap.snd ℝ E E).comp e.toContinuousLinearMap).continuous)
      have hmaps : ∀ u : WithLp 2 (E × E), (π₁ u.ofLp.1, π₂ u.ofLp.2) ∈ U₁ ×ˢ U₂ := fun u ↦
        ⟨hsub₁ (radialRetract_mem_closedBall hρ₁_nonneg u.ofLp.1),
         hsub₂ (radialRetract_mem_closedBall hρ₂_nonneg u.ofLp.2)⟩
      have hcont1 : Continuous (fun u : WithLp 2 (E × E) ↦ π₂ u.ofLp.2) :=
        (continuous_radialRetract v₀ ρ₂).comp
          ((ContinuousLinearMap.snd ℝ E E).comp e.toContinuousLinearMap).continuous
      have hcont2 : Continuous (fun u : WithLp 2 (E × E) ↦ f t (π₁ u.ofLp.1) (π₂ u.ofLp.2)) :=
        ht.comp_continuous hcont_pair hmaps
      exact e.symm.continuous.comp (hcont1.prodMk hcont2)
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hIcc
        (ae_forall_norm_le_of_isSecondOrderL1CaratheodoryOn hf)] with t ht u
      have h1 : π₁ u.ofLp.1 ∈ U₁ := hsub₁ (radialRetract_mem_closedBall hρ₁_nonneg u.ofLp.1)
      have h2 : π₂ u.ofLp.2 ∈ U₂ := hsub₂ (radialRetract_mem_closedBall hρ₂_nonneg u.ofLp.2)
      have hπ₂_norm : ‖π₂ u.ofLp.2‖ ≤ ‖v₀‖ + ρ₂ := by
        have hball : π₂ u.ofLp.2 ∈ Metric.closedBall v₀ ρ₂ :=
          radialRetract_mem_closedBall hρ₂_nonneg u.ofLp.2
        rw [Metric.mem_closedBall, dist_eq_norm] at hball
        calc ‖π₂ u.ofLp.2‖ = ‖(π₂ u.ofLp.2 - v₀) + v₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖π₂ u.ofLp.2 - v₀‖ + ‖v₀‖ := norm_add_le _ _
          _ ≤ ρ₂ + ‖v₀‖ := add_le_add hball le_rfl
          _ = ‖v₀‖ + ρ₂ := add_comm _ _
      have hf_norm : ‖f t (π₁ u.ofLp.1) (π₂ u.ofLp.2)‖ ≤ g_r t := ht _ h1 _ h2
      have hnorm : ‖F t u‖ ≤ ‖π₂ u.ofLp.2‖ + ‖f t (π₁ u.ofLp.1) (π₂ u.ofLp.2)‖ :=
        norm_withLp_toLp_le _ _
      linarith
  obtain ⟨u, hu_cont, hu_ac, hu0, _, _, hu_deriv, _⟩ :=
    hF_cb.exists_solution (WithLp.toLp 2 (x₀, v₀))
  let x : ℝ → E := fun t ↦ (u t).ofLp.1
  let v : ℝ → E := fun t ↦ (u t).ofLp.2
  have hx_ac : AbsolutelyContinuousOnInterval x 0 d :=
    ((ContinuousLinearMap.fst ℝ E E).comp
      e.toContinuousLinearMap).lipschitzWith.comp_absolutelyContinuousOnInterval hu_ac
  have hv_ac : AbsolutelyContinuousOnInterval v 0 d :=
    ((ContinuousLinearMap.snd ℝ E E).comp
      e.toContinuousLinearMap).lipschitzWith.comp_absolutelyContinuousOnInterval hu_ac
  have hx0 : x 0 = x₀ := congrArg (fun z : WithLp 2 (E × E) ↦ z.ofLp.1) hu0
  have hv0 : v 0 = v₀ := congrArg (fun z : WithLp 2 (E × E) ↦ z.ofLp.2) hu0
  have hderiv_pair :
      (∀ᵐ t ∂volume.restrict (Icc 0 d), HasDerivAt x (π₂ (v t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 d), HasDerivAt v (f t (π₁ (x t)) (π₂ (v t))) t) := by
    rw [← eventually_and]
    filter_upwards [hu_deriv] with t ht
    have ht' := e.hasFDerivAt.comp_hasDerivAt t ht
    exact ⟨(hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E)).comp_hasDerivAt t ht',
      (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E)).comp_hasDerivAt t ht'⟩
  have hF_comp_int : IntegrableOn (fun s ↦ F s (u s)) (Icc 0 d) :=
    hF_cb.integrableOn_comp hu_cont.continuousOn
  have hf_comp_int : IntegrableOn (fun s ↦ f s (π₁ (x s)) (π₂ (v s))) (Icc 0 d) := by
    have hcomp := ((ContinuousLinearMap.snd ℝ E E).comp e.toContinuousLinearMap).integrableOn_comp
      hF_comp_int
    exact hcomp.congr_fun (fun _ _ ↦ rfl) measurableSet_Icc
  have hπ₂_int : IntegrableOn (fun s ↦ π₂ (v s)) (Icc 0 d) := by
    have hcomp := ((ContinuousLinearMap.fst ℝ E E).comp e.toContinuousLinearMap).integrableOn_comp
      hF_comp_int
    exact hcomp.congr_fun (fun _ _ ↦ rfl) measurableSet_Icc
  have hv_int : ∀ t ∈ Icc 0 d, v t = v₀ + ∫ s in (0 : ℝ)..t, f s (π₁ (x s)) (π₂ (v s)) := by
    have h := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hd₀.le hf_comp_int).mp ⟨hv_ac, hderiv_pair.2⟩
    intro t ht
    simpa only [hv0] using h t ht
  have hx_int : ∀ t ∈ Icc 0 d, x t = x₀ + ∫ s in (0 : ℝ)..t, π₂ (v s) := by
    have h := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hd₀.le hπ₂_int).mp ⟨hx_ac, hderiv_pair.1⟩
    intro t ht
    simpa only [hx0] using h t ht
  have hv_ball : ∀ t ∈ Icc 0 d, v t ∈ Metric.closedBall v₀ ρ₂ := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm, hv_int t ht, add_sub_cancel_left]
    have hsub_t : Icc 0 t ⊆ Icc 0 d := Icc_subset_Icc_right ht.2
    have hIoc_sub : Ioc 0 t ⊆ Icc 0 d := Ioc_subset_Icc_self.trans hsub_t
    have hi_norm_set : IntegrableOn (fun s ↦ ‖f s (π₁ (x s)) (π₂ (v s))‖) (Ioc 0 t) :=
      (hf_comp_int.norm.mono_measure (Measure.restrict_mono hIoc_sub le_rfl))
    have hi_gr_set : IntegrableOn g_r (Ioc 0 t) :=
      hf.2.2.1.mono_set (hIoc_sub.trans hIcc)
    have hi_gr_d : IntegrableOn g_r (Ioc 0 d) :=
      hf.2.2.1.mono_set (Ioc_subset_Icc_self.trans hIcc)
    have hle_ae : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
        ‖f s (π₁ (x s)) (π₂ (v s))‖ ≤ g_r s := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hIoc_sub.trans hIcc)
        (ae_forall_norm_le_of_isSecondOrderL1CaratheodoryOn hf)] with s hs
      exact hs _ (hsub₁ (radialRetract_mem_closedBall hρ₁_nonneg (x s)))
        _ (hsub₂ (radialRetract_mem_closedBall hρ₂_nonneg (v s)))
    have hnn_d : ∀ᵐ s ∂volume.restrict (Ioc 0 d), 0 ≤ g_r s :=
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hIcc) hf.2.2.2.1
    calc ‖∫ s in (0 : ℝ)..t, f s (π₁ (x s)) (π₂ (v s))‖
        ≤ ∫ s in (0 : ℝ)..t, ‖f s (π₁ (x s)) (π₂ (v s))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ = ∫ s in Ioc 0 t, ‖f s (π₁ (x s)) (π₂ (v s))‖ :=
          intervalIntegral.integral_of_le ht.1
      _ ≤ ∫ s in Ioc 0 t, g_r s :=
          setIntegral_mono_ae_restrict hi_norm_set hi_gr_set hle_ae
      _ ≤ ∫ s in Ioc 0 d, g_r s :=
          setIntegral_mono_set hi_gr_d hnn_d
            (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc_right ht.2 hx)
      _ = ∫ s in (0 : ℝ)..d, g_r s :=
          (intervalIntegral.integral_of_le hd₀.le).symm
  have hx_ball : ∀ t ∈ Icc 0 d, x t ∈ Metric.closedBall x₀ ρ₁ := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm, hx_int t ht, add_sub_cancel_left]
    have hsub_t : Icc 0 t ⊆ Icc 0 d := Icc_subset_Icc_right ht.2
    have hi_norm : IntervalIntegrable (fun s ↦ ‖π₂ (v s)‖) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hπ₂_int.norm.mono_measure (Measure.restrict_mono hsub_t le_rfl))
    have hbound : ∀ s ∈ Icc 0 t, ‖π₂ (v s)‖ ≤ ‖v₀‖ + ρ₂ := fun s _ ↦ by
      have hmem : π₂ (v s) ∈ Metric.closedBall v₀ ρ₂ :=
        radialRetract_mem_closedBall hρ₂_nonneg (v s)
      rw [Metric.mem_closedBall, dist_eq_norm] at hmem
      calc ‖π₂ (v s)‖ = ‖(π₂ (v s) - v₀) + v₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖π₂ (v s) - v₀‖ + ‖v₀‖ := norm_add_le _ _
        _ ≤ ρ₂ + ‖v₀‖ := add_le_add hmem le_rfl
        _ = ‖v₀‖ + ρ₂ := add_comm _ _
    calc ‖∫ s in (0 : ℝ)..t, π₂ (v s)‖
        ≤ ∫ s in (0 : ℝ)..t, ‖π₂ (v s)‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ _ in (0 : ℝ)..t, (‖v₀‖ + ρ₂) :=
          intervalIntegral.integral_mono_on ht.1 hi_norm intervalIntegrable_const hbound
      _ = t * (‖v₀‖ + ρ₂) := by simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ d * (‖v₀‖ + ρ₂) :=
          mul_le_mul_of_nonneg_right ht.2 (add_nonneg (norm_nonneg v₀) hρ₂_nonneg)
  refine ⟨x, v, ⟨hx_ac, hv_ac, hx0, hv0, ?_, ?_⟩, fun t ht ↦
    ⟨hsub₁ (hx_ball t ht), hsub₂ (hv_ball t ht)⟩⟩
  · filter_upwards [hderiv_pair.1, ae_restrict_mem measurableSet_Icc] with t ht_d ht_mem
    dsimp only [π₂] at ht_d
    rwa [radialRetract_eq_self (hv_ball t ht_mem)] at ht_d
  · filter_upwards [hderiv_pair.2, ae_restrict_mem measurableSet_Icc] with t ht_d ht_mem
    dsimp only [π₁, π₂] at ht_d
    rwa [radialRetract_eq_self (hx_ball t ht_mem),
      radialRetract_eq_self (hv_ball t ht_mem)] at ht_d

/-- **Section 2 Corollary (Corollary 2.1, closed-ball sharp form)**: Local Carathéodory–Peano
existence on `[0, d]` for the second-order Cauchy problem `S(f, x₀, v₀)` on
`[0, T] × closedBall x₀ r × closedBall v₀ r`, assuming both the acceleration-integral bound
`∫₀ᵈ g_r(s) ds ≤ r` and the lifted position-from-velocity bound `d * (‖v₀‖ + ∫₀ᵈ g_r) ≤ r`. -/
theorem exists_secondOrderCauchy_of_l1CaratheodoryOn_closedBall [ProperSpace E]
    {f : ℝ → E → E → E} {T r d : ℝ} {g_r : ℝ → ℝ} {x₀ v₀ : E}
    (hd₀ : 0 < d) (hdT : d ≤ T)
    (hf : IsSecondOrderL1CaratheodoryOn f T (Metric.closedBall x₀ r) (Metric.closedBall v₀ r) g_r)
    (hvel : (∫ s in (0 : ℝ)..d, g_r s) ≤ r)
    (hpos : d * (‖v₀‖ + ∫ s in (0 : ℝ)..d, g_r s) ≤ r) :
    ∃ x v : ℝ → E, IsSecondOrderSol f d x₀ v₀ x v ∧
      ∀ t ∈ Icc 0 d, x t ∈ Metric.closedBall x₀ r ∧ v t ∈ Metric.closedBall v₀ r :=
  exists_secondOrderCauchy_of_l1CaratheodoryOn_aux hd₀ hdT hf
    (Metric.closedBall_subset_closedBall hpos) (Metric.closedBall_subset_closedBall hvel)

/-- **Section 2 Corollary (Corollary 2.1, open-ball explicit-horizon form)**: Local
Carathéodory–Peano existence on `[0, d]` for `S(f, x₀, v₀)` on `[0, T] × B(x₀, r) × B(v₀, r)`
whenever `0 < d ≤ T`, `∫₀ᵈ g_r(s) ds < r`, and `d * (‖v₀‖ + ∫₀ᵈ g_r) < r`. -/
theorem exists_secondOrderCauchy_of_l1CaratheodoryOn_of_integral_lt [ProperSpace E]
    {f : ℝ → E → E → E} {T r d : ℝ} {g_r : ℝ → ℝ} {x₀ v₀ : E}
    (hd₀ : 0 < d) (hdT : d ≤ T)
    (hf : IsSecondOrderL1CaratheodoryOn f T (Metric.ball x₀ r) (Metric.ball v₀ r) g_r)
    (hvel : (∫ s in (0 : ℝ)..d, g_r s) < r)
    (hpos : d * (‖v₀‖ + ∫ s in (0 : ℝ)..d, g_r s) < r) :
    ∃ x v : ℝ → E, IsSecondOrderSol f d x₀ v₀ x v ∧
      ∀ t ∈ Icc 0 d, x t ∈ Metric.ball x₀ r ∧ v t ∈ Metric.ball v₀ r :=
  exists_secondOrderCauchy_of_l1CaratheodoryOn_aux hd₀ hdT hf
    (Metric.closedBall_subset_ball hpos) (Metric.closedBall_subset_ball hvel)

/-- **Section 2 Corollary (Corollary 2.1, existential-horizon form)**: Any second-order
$L^1$-Carathéodory vector field on `[0, T] × B(x₀, r) × B(v₀, r)` (`T > 0`, `r > 0`) admits a
local solution `(x, v)` on `[0, d]` for some `d ∈ (0, T]` remaining in `B(x₀, r) × B(v₀, r)`. -/
theorem exists_secondOrderCauchy_of_l1CaratheodoryOn [ProperSpace E]
    {f : ℝ → E → E → E} {T r : ℝ} {g_r : ℝ → ℝ} {x₀ v₀ : E}
    (hT : 0 < T) (hr : 0 < r)
    (hf : IsSecondOrderL1CaratheodoryOn f T (Metric.ball x₀ r) (Metric.ball v₀ r) g_r) :
    ∃ d ∈ Ioc 0 T, ∃ x v : ℝ → E, IsSecondOrderSol f d x₀ v₀ x v ∧
      ∀ t ∈ Icc 0 d, x t ∈ Metric.ball x₀ r ∧ v t ∈ Metric.ball v₀ r := by
  have hgr_uIcc : IntegrableOn g_r (uIcc 0 T) := by
    rw [uIcc_of_le hT.le]
    exact hf.2.2.1
  have hcont_int : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, g_r s) (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval hgr_uIcc
    rwa [uIcc_of_le hT.le] at h
  have hcont_pos : ContinuousOn (fun t ↦ t * (‖v₀‖ + ∫ s in (0 : ℝ)..t, g_r s)) (Icc 0 T) :=
    continuousOn_id.mul (continuousOn_const.add hcont_int)
  have h0_int : (∫ s in (0 : ℝ)..(0 : ℝ), g_r s) = 0 := intervalIntegral.integral_same
  have htend1 : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, g_r s) (𝓝[Icc 0 T] 0) (𝓝 0) := by
    have h := hcont_int.continuousWithinAt (left_mem_Icc.mpr hT.le)
    rw [ContinuousWithinAt, h0_int] at h
    exact h
  have htend2 : Tendsto (fun t ↦ t * (‖v₀‖ + ∫ s in (0 : ℝ)..t, g_r s))
      (𝓝[Icc 0 T] 0) (𝓝 0) := by
    have h := hcont_pos.continuousWithinAt (left_mem_Icc.mpr hT.le)
    rw [ContinuousWithinAt, h0_int, zero_mul] at h
    exact h
  have hlt1 : ∀ᶠ t in 𝓝[Ioc 0 T] 0, (∫ s in (0 : ℝ)..t, g_r s) < r :=
    (htend1.eventually (Iio_mem_nhds hr)).filter_mono (nhdsWithin_mono 0 Ioc_subset_Icc_self)
  have hlt2 : ∀ᶠ t in 𝓝[Ioc 0 T] 0, t * (‖v₀‖ + ∫ s in (0 : ℝ)..t, g_r s) < r :=
    (htend2.eventually (Iio_mem_nhds hr)).filter_mono (nhdsWithin_mono 0 Ioc_subset_Icc_self)
  have hnhds_Ioc : (𝓝[Ioc 0 T] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hT.ne]
    exact left_mem_Icc.mpr hT.le
  obtain ⟨d, ⟨hd1, hd2⟩, hd_mem⟩ := ((hlt1.and hlt2).and self_mem_nhdsWithin).exists
  obtain ⟨x, v, hsol, hball⟩ :=
    exists_secondOrderCauchy_of_l1CaratheodoryOn_of_integral_lt hd_mem.1 hd_mem.2 hf hd1 hd2
  exact ⟨d, hd_mem, x, v, hsol, hball⟩

/-- **Velocity-bound necessity witness for Corollary 2.1**:
With `f = 0`, `g_r = 0`, `T = 1`, `r = 1`, `x₀ = 0`, `v₀ = 10`, and `d = 1`, the printed condition
`∫₀ᵈ g_r(s) ds = 0 ≤ 1` holds, yet the unique solution `(x(t), v(t)) = (10 t, 10)` exits
`B(x₀, r)` on `[0, 1]` (specifically `x(1) = 10 ∉ B(0, 1)`). -/
theorem counterexample_corollary2_1_ball_exit :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let x : ℝ → ℝ := fun t ↦ 10 * t
    let v : ℝ → ℝ := fun _ ↦ 10
    IsSecondOrderL1CaratheodoryOn f 1 (Metric.ball (0 : ℝ) 1) (Metric.ball (10 : ℝ) 1)
      (fun _ ↦ (0 : ℝ)) ∧
    (∫ _ in (0 : ℝ)..(1 : ℝ), (0 : ℝ)) ≤ 1 ∧
    IsSecondOrderSol f 1 0 10 x v ∧
    (∀ x' v' : ℝ → ℝ, IsSecondOrderSol f 1 0 10 x' v' →
      EqOn x' x (Icc 0 1) ∧ EqOn v' v (Icc 0 1)) ∧
    x 1 ∉ Metric.ball (0 : ℝ) 1 := by
  intro f x v
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _; exact aestronglyMeasurable_const
  · exact Eventually.of_forall fun _ ↦ continuousOn_const
  · exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  · exact Eventually.of_forall fun _ ↦ le_rfl
  · intro _ _ _ _; exact Eventually.of_forall fun _ ↦ by simp [f]
  · simp
  · have hx_ac : AbsolutelyContinuousOnInterval x 0 1 := by
      have hlip : LipschitzWith 10 x := LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq, show 10 * a - 10 * b = 10 * (a - b) by
          ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      exact hlip.lipschitzOnWith.absolutelyContinuousOnInterval
    have hv_ac : AbsolutelyContinuousOnInterval v 0 1 :=
      (LipschitzWith.const (10 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    refine ⟨hx_ac, hv_ac, by simp [x], by simp [v],
      Eventually.of_forall fun t ↦ by simpa [x, v] using (hasDerivAt_id t).const_mul (10 : ℝ),
      Eventually.of_forall fun t ↦ by simpa [v, f] using hasDerivAt_const t (10 : ℝ)⟩
  · intro x' v' h'
    obtain ⟨hx'_ac, hv'_ac, hx'0, hv'0, hx'_d, hv'_d⟩ := isSecondOrderSol_iff.mp h'
    have hv'_int :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        zero_le_one (integrableOn_zero : IntegrableOn (fun _ ↦ (0 : ℝ)) (Icc (0 : ℝ) 1))).mp
        ⟨hv'_ac, hv'_d⟩
    have hv'_eq : EqOn v' v (Icc 0 1) := fun t ht ↦ by simpa [f, v, hv'0] using hv'_int t ht
    have hx'_int :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        zero_le_one
        (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hv'_ac.continuousOn').integrableOn_Icc).mp
        ⟨hx'_ac, hx'_d⟩
    refine ⟨fun t ht ↦ ?_, hv'_eq⟩
    have hxt := hx'_int t ht
    rw [hx'0, zero_add, intervalIntegral.integral_congr fun s hs ↦
      hv'_eq ((uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2) hs)] at hxt
    simpa [x, v, mul_comm] using hxt
  · norm_num [x, Metric.mem_ball]

end SecondOrderCauchy

/-! ### Section 2.3: Perov's nonlinear integral inequality -/

section PerovInequality

private lemma perov_inequality_of_pos {u a b : ℝ → ℝ} {t₀ T c α : ℝ}
    (ht₀ : t₀ ≤ T) (hc : 0 < c) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hu : ContinuousOn u (Icc t₀ T)) (hu₀ : ∀ t ∈ Icc t₀ T, 0 ≤ u t)
    (ha : ContinuousOn a (Icc t₀ T)) (ha₀ : ∀ t ∈ Icc t₀ T, 0 ≤ a t)
    (hb : ContinuousOn b (Icc t₀ T)) (hb₀ : ∀ t ∈ Icc t₀ T, 0 ≤ b t)
    (hle : ∀ t ∈ Icc t₀ T, u t ≤ c + ∫ s in t₀..t, (a s * u s + b s * u s ^ α)) :
    ∀ t ∈ Icc t₀ T, u t ≤
      (c ^ (1 - α) * Real.exp ((1 - α) * ∫ s in t₀..t, a s) +
        (1 - α) * ∫ s in t₀..t, b s * Real.exp ((1 - α) * ∫ r in s..t, a r)) ^ (1 - α)⁻¹ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have h1α_ne : 1 - α ≠ 0 := h1α.ne'
  let g : ℝ → ℝ := fun s ↦ a s * u s + b s * u s ^ α
  have hg_cont : ContinuousOn g (Icc t₀ T) :=
    (ha.mul hu).add (hb.mul (hu.rpow_const fun _ _ ↦ Or.inr hα₀))
  have hg₀ : ∀ s ∈ Icc t₀ T, 0 ≤ g s := fun s hs ↦
    add_nonneg (mul_nonneg (ha₀ s hs) (hu₀ s hs))
      (mul_nonneg (hb₀ s hs) (Real.rpow_nonneg (hu₀ s hs) α))
  let V : ℝ → ℝ := fun t ↦ c + ∫ s in t₀..t, g s
  have hV_cont : ContinuousOn V (Icc t₀ T) :=
    (continuousOn_const (c := c)).add
      (uIcc_of_le ht₀ ▸ intervalIntegral.continuousOn_primitive_interval
        (uIcc_of_le ht₀ ▸ hg_cont.integrableOn_Icc))
  have hV_ge_c : ∀ t ∈ Icc t₀ T, c ≤ V t := fun t ht ↦
    le_add_of_nonneg_right <|
      intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hg₀ s ⟨hs.1, hs.2.trans ht.2⟩
  have hV_pos : ∀ t ∈ Icc t₀ T, 0 < V t := fun t ht ↦ hc.trans_le (hV_ge_c t ht)
  have hu_le_V : ∀ t ∈ Icc t₀ T, u t ≤ V t := hle
  let A : ℝ → ℝ := fun t ↦ (1 - α) * ∫ s in t₀..t, a s
  have hA_cont : ContinuousOn A (Icc t₀ T) :=
    continuousOn_const.mul
      (uIcc_of_le ht₀ ▸ intervalIntegral.continuousOn_primitive_interval
        (uIcc_of_le ht₀ ▸ ha.integrableOn_Icc))
  let h : ℝ → ℝ := fun s ↦ (1 - α) * b s * Real.exp (-A s)
  have hh_cont : ContinuousOn h (Icc t₀ T) :=
    (continuousOn_const.mul hb).mul (Real.continuous_exp.comp_continuousOn hA_cont.neg)
  let F : ℝ → ℝ := fun t ↦ Real.exp (-A t) * V t ^ (1 - α) - ∫ s in t₀..t, h s
  have hF_cont : ContinuousOn F (Icc t₀ T) := by
    have hVpow : ContinuousOn (fun t ↦ V t ^ (1 - α)) (Icc t₀ T) :=
      hV_cont.rpow_const fun t ht ↦ Or.inl (hV_pos t ht).ne'
    have hHint : ContinuousOn (fun t ↦ ∫ s in t₀..t, h s) (Icc t₀ T) :=
      uIcc_of_le ht₀ ▸ intervalIntegral.continuousOn_primitive_interval
        (uIcc_of_le ht₀ ▸ hh_cont.integrableOn_Icc)
    exact ((Real.continuous_exp.comp_continuousOn hA_cont.neg).mul hVpow).sub hHint
  intro t ht
  have hsub_t : Icc t₀ t ⊆ Icc t₀ T := Icc_subset_Icc_right ht.2
  have hF_deriv : ∀ s ∈ Ioo t₀ t,
      HasDerivAt F (Real.exp (-A s) *
        ((1 - α) * V s ^ (-α) * g s - (1 - α) * a s * V s ^ (1 - α) - (1 - α) * b s)) s := by
    intro s hs
    have hs_mem : s ∈ Icc t₀ T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hs_oo : s ∈ Ioo t₀ T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hdV : HasDerivAt V (g s) s := by
      refine (intervalIntegral.integral_hasDerivAt_right
        ((hg_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr ht₀) hs_mem)).intervalIntegrable)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg_cont.mono Ioo_subset_Icc_self)
          s hs_oo)
        ((hg_cont.mono Ioo_subset_Icc_self).continuousAt
          (Ioo_mem_nhds hs_oo.1 hs_oo.2))).const_add c
    have hdVpow : HasDerivAt (fun r ↦ V r ^ (1 - α))
        ((1 - α) * V s ^ (-α) * g s) s := by
      have hpow := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl (hV_pos s hs_mem).ne')).comp
        s hdV
      exact hpow.congr_deriv (by rw [sub_sub_cancel_left])
    have hdA : HasDerivAt A ((1 - α) * a s) s := by
      refine (intervalIntegral.integral_hasDerivAt_right
        ((ha.mono (uIcc_subset_Icc (left_mem_Icc.mpr ht₀) hs_mem)).intervalIntegrable)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (ha.mono Ioo_subset_Icc_self)
          s hs_oo)
        ((ha.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hs_oo.1 hs_oo.2))).const_mul
        (1 - α)
    have hdh : HasDerivAt (fun r ↦ ∫ τ in t₀..r, h τ) (h s) s :=
      intervalIntegral.integral_hasDerivAt_right
        ((hh_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr ht₀) hs_mem)).intervalIntegrable)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hh_cont.mono Ioo_subset_Icc_self)
          s hs_oo)
        ((hh_cont.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hs_oo.1 hs_oo.2))
    refine (((hdA.neg.exp).mul hdVpow).sub hdh).congr_deriv ?_
    dsimp only [h, Pi.neg_apply]
    ring
  have hFt_le : F t ≤ F t₀ := by
    refine image_le_of_deriv_right_le_deriv_boundary
      (f' := fun s ↦ Real.exp (-A s) *
        ((1 - α) * V s ^ (-α) * g s - (1 - α) * a s * V s ^ (1 - α) - (1 - α) * b s))
      (B := fun _ ↦ F t₀) (B' := fun _ ↦ 0)
      (hF_cont.mono hsub_t) ?_ le_rfl continuousOn_const
      (fun s _ ↦ hasDerivWithinAt_const s (Ici s) (F t₀)) ?_ (right_mem_Icc.mpr ht.1)
    · intro s hs
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · have hs_oo : t₀ ∈ Icc t₀ T := left_mem_Icc.mpr ht₀
        have hdV : HasDerivWithinAt V (g t₀) (Ici t₀) t₀ := by
          have hmem : Icc t₀ T ∈ 𝓝[>] t₀ := Icc_mem_nhdsGT_of_mem ⟨le_rfl, hs.2.trans_le ht.2⟩
          refine (intervalIntegral.integral_hasDerivWithinAt_right
            ((hg_cont.mono (uIcc_subset_Icc hs_oo hs_oo)).intervalIntegrable)
            ((hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t₀).filter_mono
              (nhdsWithin_le_of_mem hmem))
            ((hg_cont t₀ hs_oo).mono_of_mem_nhdsWithin hmem)).const_add c
        have hdVpow : HasDerivWithinAt (fun r ↦ V r ^ (1 - α))
            ((1 - α) * V t₀ ^ (-α) * g t₀) (Ici t₀) t₀ := by
          have hpow := (Real.hasDerivAt_rpow_const (p := 1 - α)
            (Or.inl (hV_pos t₀ hs_oo).ne')).comp_hasDerivWithinAt t₀ hdV
          exact hpow.congr_deriv (by rw [sub_sub_cancel_left])
        have hdA : HasDerivWithinAt A ((1 - α) * a t₀) (Ici t₀) t₀ := by
          have hmem : Icc t₀ T ∈ 𝓝[>] t₀ := Icc_mem_nhdsGT_of_mem ⟨le_rfl, hs.2.trans_le ht.2⟩
          refine (intervalIntegral.integral_hasDerivWithinAt_right
            ((ha.mono (uIcc_subset_Icc hs_oo hs_oo)).intervalIntegrable)
            ((ha.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t₀).filter_mono
              (nhdsWithin_le_of_mem hmem))
            ((ha t₀ hs_oo).mono_of_mem_nhdsWithin hmem)).const_mul (1 - α)
        have hdh : HasDerivWithinAt (fun r ↦ ∫ τ in t₀..r, h τ) (h t₀) (Ici t₀) t₀ := by
          have hmem : Icc t₀ T ∈ 𝓝[>] t₀ := Icc_mem_nhdsGT_of_mem ⟨le_rfl, hs.2.trans_le ht.2⟩
          exact intervalIntegral.integral_hasDerivWithinAt_right
            ((hh_cont.mono (uIcc_subset_Icc hs_oo hs_oo)).intervalIntegrable)
            ((hh_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t₀).filter_mono
              (nhdsWithin_le_of_mem hmem))
            ((hh_cont t₀ hs_oo).mono_of_mem_nhdsWithin hmem)
        refine (((hdA.neg.exp).mul hdVpow).sub hdh).congr_deriv ?_
        dsimp only [h, Pi.neg_apply]; ring
      · exact (hF_deriv s ⟨hs_pos, hs.2⟩).hasDerivWithinAt
    · intro s hs
      have hs_mem : s ∈ Icc t₀ T := ⟨hs.1, hs.2.le.trans ht.2⟩
      have hVs_pos : 0 < V s := hV_pos s hs_mem
      have hu_rpow : u s ^ α ≤ V s ^ α :=
        Real.rpow_le_rpow (hu₀ s hs_mem) (hu_le_V s hs_mem) hα₀
      have hg_le : g s ≤ a s * V s + b s * V s ^ α :=
        add_le_add (mul_le_mul_of_nonneg_left (hu_le_V s hs_mem) (ha₀ s hs_mem))
          (mul_le_mul_of_nonneg_left hu_rpow (hb₀ s hs_mem))
      have hfac_nonneg : 0 ≤ (1 - α) * V s ^ (-α) :=
        mul_nonneg h1α.le (Real.rpow_nonneg hVs_pos.le (-α))
      have hmul := mul_le_mul_of_nonneg_left hg_le hfac_nonneg
      have hident : (1 - α) * V s ^ (-α) * (a s * V s + b s * V s ^ α) =
          (1 - α) * a s * V s ^ (1 - α) + (1 - α) * b s := by
        have h1 : V s ^ (-α) * V s = V s ^ (1 - α) := by
          conv_lhs => arg 2; rw [← Real.rpow_one (V s)]
          rw [← Real.rpow_add hVs_pos, neg_add_eq_sub]
        have h2 : V s ^ (-α) * V s ^ α = 1 := by
          rw [← Real.rpow_add hVs_pos, neg_add_cancel, Real.rpow_zero]
        calc (1 - α) * V s ^ (-α) * (a s * V s + b s * V s ^ α)
          _ = (1 - α) * a s * (V s ^ (-α) * V s) + (1 - α) * b s * (V s ^ (-α) * V s ^ α) := by
              ring
          _ = (1 - α) * a s * V s ^ (1 - α) + (1 - α) * b s := by rw [h1, h2, mul_one]
      have hbrack :
          (1 - α) * V s ^ (-α) * g s - (1 - α) * a s * V s ^ (1 - α) - (1 - α) * b s ≤ 0 := by
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hbrack
  have hFt₀ : F t₀ = c ^ (1 - α) := by
    simp [F, A, V, h]
  rw [hFt₀] at hFt_le
  have hVpow_le : V t ^ (1 - α) ≤
      c ^ (1 - α) * Real.exp (A t) + ∫ s in t₀..t, Real.exp (A t) * h s := by
    have hmul := mul_le_mul_of_nonneg_left hFt_le (Real.exp_pos (A t)).le
    have hlhs : Real.exp (A t) * F t =
        V t ^ (1 - α) - ∫ s in t₀..t, Real.exp (A t) * h s := by
      dsimp only [F]
      rw [mul_sub, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
        intervalIntegral.integral_const_mul]
    linarith
  have hint_eq : (∫ s in t₀..t, Real.exp (A t) * h s) =
      (1 - α) * ∫ s in t₀..t, b s * Real.exp ((1 - α) * ∫ r in s..t, a r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hsub := intervalIntegral.integral_interval_sub_left
      ((ha.mono (uIcc_subset_Icc (left_mem_Icc.mpr ht₀) ht)).intervalIntegrable (μ := volume))
      ((ha.mono
        (uIcc_subset_Icc (left_mem_Icc.mpr ht₀) ⟨hs.1, hs.2.trans ht.2⟩)).intervalIntegrable
        (μ := volume))
    dsimp only [h, A]
    rw [← hsub, mul_sub]
    simp only [sub_eq_add_neg, Real.exp_add]
    ring
  rw [hint_eq] at hVpow_le
  have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg (hV_pos t ht).le (1 - α))
    hVpow_le (inv_nonneg.mpr h1α.le)
  rw [← Real.rpow_mul (hV_pos t ht).le, mul_inv_cancel₀ h1α_ne, Real.rpow_one] at hfinal
  exact (hu_le_V t ht).trans hfinal

/-- **Perov's nonlinear integral inequality** (Theorem 2.3, `ME-Stability_of_ODE.tex`,
lines 235–245; Mitrinović–Pečarić–Fink 1991, Theorem 1, p. 360). If `u, a, b` are continuous and
nonnegative on `[t₀, T]`, `c ≥ 0`, `0 ≤ α < 1`, and
`u(t) ≤ c + ∫ s in t₀..t, (a(s) u(s) + b(s) u(s)^α)` for all `t ∈ [t₀, T]`, then
`u(t) ≤ (c^(1 - α) exp((1 - α) ∫_{t₀}^t a(s) ds) +`
`(1 - α) ∫_{t₀}^t b(s) exp((1 - α) ∫_s^t a(r) dr) ds)^(1/(1 - α))`. -/
theorem perov_inequality {u a b : ℝ → ℝ} {t₀ T c α : ℝ}
    (ht₀ : t₀ ≤ T) (hc : 0 ≤ c) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hu : ContinuousOn u (Icc t₀ T)) (hu₀ : ∀ t ∈ Icc t₀ T, 0 ≤ u t)
    (ha : ContinuousOn a (Icc t₀ T)) (ha₀ : ∀ t ∈ Icc t₀ T, 0 ≤ a t)
    (hb : ContinuousOn b (Icc t₀ T)) (hb₀ : ∀ t ∈ Icc t₀ T, 0 ≤ b t)
    (hle : ∀ t ∈ Icc t₀ T, u t ≤ c + ∫ s in t₀..t, (a s * u s + b s * u s ^ α)) :
    ∀ t ∈ Icc t₀ T, u t ≤
      (c ^ (1 - α) * Real.exp ((1 - α) * ∫ s in t₀..t, a s) +
        (1 - α) * ∫ s in t₀..t, b s * Real.exp ((1 - α) * ∫ r in s..t, a r)) ^ (1 - α)⁻¹ := by
  intro t ht
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  let E₁ : ℝ := Real.exp ((1 - α) * ∫ s in t₀..t, a s)
  let E₂ : ℝ := (1 - α) * ∫ s in t₀..t, b s * Real.exp ((1 - α) * ∫ r in s..t, a r)
  let Φ : ℝ → ℝ := fun x ↦ (x ^ (1 - α) * E₁ + E₂) ^ (1 - α)⁻¹
  have hΦ_cont : ContinuousAt Φ c := by
    refine ContinuousAt.rpow_const ?_ (Or.inr (inv_nonneg.mpr h1α.le))
    exact ((continuousAt_id.rpow_const (Or.inr h1α.le)).mul continuousAt_const).add
      continuousAt_const
  have hshift : Tendsto (fun ε : ℝ ↦ c + ε) (𝓝[>] 0) (𝓝 c) := by
    have h0 : Tendsto (fun ε : ℝ ↦ c + ε) (𝓝 0) (𝓝 c) := by
      simpa only [add_zero] using ((continuous_const_add c).continuousAt (x := (0 : ℝ))).tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (hΦ_cont.tendsto.comp hshift) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact perov_inequality_of_pos ht₀ (by linarith : 0 < c + ε) hα₀ hα₁ hu hu₀ ha ha₀ hb hb₀
    (fun s hs ↦ (hle s hs).trans (by linarith)) t ht

end PerovInequality

/-! ### Section 2.4: Energy-dissipation integral inequality -/

section EnergyLemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Energy-dissipation integral inequality**.
If `f : ℝ → E` is `C¹` on `[0, T]` with `f 0 = 0`, then for every `t ∈ [0, T]`,
`∫ s in 0..t, ‖f s‖ * ‖deriv f s‖ ≤ (t / 2) * ∫ s in 0..t, ‖deriv f s‖ ^ 2`. -/
theorem integral_norm_mul_norm_deriv_le {f : ℝ → E} {T : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T)) (hf₀ : f 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in 0..t, ‖f s‖ * ‖deriv f s‖) ≤ (t / 2) * ∫ s in 0..t, ‖deriv f s‖ ^ 2 := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp
  have hT : 0 < T := ht_pos.trans_le ht.2
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hf_diff_Ioo : ∀ s ∈ Ioo 0 T, HasDerivAt f (deriv f s) s := fun s hs ↦
    ((hf s (Ioo_subset_Icc_self hs)).differentiableWithinAt one_ne_zero).differentiableAt
      (Icc_mem_nhds hs.1 hs.2) |>.hasDerivAt
  let v : ℝ → E := derivWithin f (Icc 0 T)
  have hv_cont : ContinuousOn v (Icc 0 T) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hv_eq_Ioo : ∀ s ∈ Ioo 0 T, v s = deriv f s := fun s hs ↦
    (hf_diff_Ioo s hs).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc hT) s (Ioo_subset_Icc_self hs))
  have hv_norm_int : IntervalIntegrable (fun s ↦ ‖v s‖) volume 0 t :=
    (hv_cont.norm.mono hsub).intervalIntegrable_of_Icc ht.1
  have hv_sq_int : IntervalIntegrable (fun s ↦ ‖v s‖ ^ 2) volume 0 t :=
    ((hv_cont.norm.pow 2).mono hsub).intervalIntegrable_of_Icc ht.1
  let g : ℝ → ℝ := fun r ↦ ∫ s in 0..r, ‖v s‖
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    uIcc_of_le ht.1 ▸ intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le ht.1 ▸ (hv_cont.norm.mono hsub).integrableOn_Icc)
  have hg_deriv_Ioo : ∀ s ∈ Ioo 0 t, HasDerivAt g ‖v s‖ s := by
    intro s hs
    have hs_oo : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hcont_at : ContinuousAt (fun r ↦ ‖v r‖) s :=
      (hv_cont.norm.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hs_oo.1 hs_oo.2)
    exact intervalIntegral.integral_hasDerivAt_right
      (hv_norm_int.mono_set (uIcc_of_le hs.1.le ▸ uIcc_of_le ht.1 ▸ Icc_subset_Icc_right hs.2.le))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hv_cont.norm.mono Ioo_subset_Icc_self) s hs_oo)
      hcont_at
  have hf_le_g : ∀ s ∈ Icc 0 t, ‖f s‖ ≤ g s := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · simp [g, hf₀]
    have hftc : (∫ r in 0..s, v r) = f s - f 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        (hf.continuousOn.mono (Icc_subset_Icc_right (hs.2.trans ht.2)))
        (fun r hr ↦ ?_)
        ((hv_cont.mono (Icc_subset_Icc_right (hs.2.trans ht.2))).intervalIntegrable_of_Icc hs.1)
      have hr_oo : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_le (hs.2.trans ht.2)⟩
      rw [hv_eq_Ioo r hr_oo]
      exact hf_diff_Ioo r hr_oo
    rw [hf₀, sub_zero] at hftc
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm hs.1
  have hne_t : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
  have hcongr_lhs : (∫ s in 0..t, ‖f s‖ * ‖deriv f s‖) = ∫ s in 0..t, ‖f s‖ * ‖v s‖ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne_t] with s hst hs
    rw [uIoc_of_le ht.1] at hs
    have hs_oo : s ∈ Ioo 0 T := ⟨hs.1, (lt_of_le_of_ne hs.2 hst).trans_le ht.2⟩
    rw [hv_eq_Ioo s hs_oo]
  have hcongr_rhs : (∫ s in 0..t, ‖deriv f s‖ ^ 2) = ∫ s in 0..t, ‖v s‖ ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne_t] with s hst hs
    rw [uIoc_of_le ht.1] at hs
    have hs_oo : s ∈ Ioo 0 T := ⟨hs.1, (lt_of_le_of_ne hs.2 hst).trans_le ht.2⟩
    rw [hv_eq_Ioo s hs_oo]
  rw [hcongr_lhs, hcongr_rhs]
  have h1 : (∫ s in 0..t, ‖f s‖ * ‖v s‖) ≤ ∫ s in 0..t, g s * ‖v s‖ := by
    refine intervalIntegral.integral_mono_on ht.1
      (((hf.continuousOn.norm.mul hv_cont.norm).mono hsub).intervalIntegrable_of_Icc ht.1)
      ((hg_cont.mul (hv_cont.norm.mono hsub)).intervalIntegrable_of_Icc ht.1) fun s hs ↦
      mul_le_mul_of_nonneg_right (hf_le_g s hs) (norm_nonneg _)
  have h2 : (∫ s in 0..t, g s * ‖v s‖) = g t ^ 2 / 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((hg_cont.mul hg_cont).div_const 2)
      (fun s hs ↦ (((hg_deriv_Ioo s hs).mul (hg_deriv_Ioo s hs)).div_const 2).congr_deriv
        (by simp only [Pi.mul_apply]; ring))
      ((hg_cont.mul (hv_cont.norm.mono hsub)).intervalIntegrable_of_Icc ht.1)
    simpa [g, sq] using hftc
  have h3 : g t ^ 2 ≤ t * ∫ s in 0..t, ‖v s‖ ^ 2 := by
    have hquad_nn : 0 ≤ ∫ s in 0..t, (t * ‖v s‖ - g t) ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
    have hquad_eq : (∫ s in 0..t, (t * ‖v s‖ - g t) ^ 2) =
        t * (t * (∫ s in 0..t, ‖v s‖ ^ 2) - g t ^ 2) := by
      have hexp : (fun s ↦ (t * ‖v s‖ - g t) ^ 2) =
          fun s ↦ t ^ 2 * ‖v s‖ ^ 2 - 2 * t * g t * ‖v s‖ + g t ^ 2 := by funext s; ring
      rw [hexp, intervalIntegral.integral_add
          ((hv_sq_int.const_mul _).sub (hv_norm_int.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub (hv_sq_int.const_mul _) (hv_norm_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      change t ^ 2 * (∫ s in 0..t, ‖v s‖ ^ 2) - 2 * t * g t * g t + t * g t ^ 2 = _
      ring
    rw [hquad_eq] at hquad_nn
    have hfac := nonneg_of_mul_nonneg_right hquad_nn ht_pos
    linarith
  linarith

end EnergyLemma

end Papers.arxiv_2401_11593
