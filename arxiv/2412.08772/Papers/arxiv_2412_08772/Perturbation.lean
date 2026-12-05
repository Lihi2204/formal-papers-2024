/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Getachew K. Befekadu, "On improving
   generalization in a class of learning problems with the method of small parameters for
   weakly-controlled optimal gradient systems", arXiv:2412.08772,
   https://arxiv.org/abs/2412.08772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08772.Problem
public import Papers.arxiv_2412_08772.RegularPerturbationSensitivity
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regular Perturbation Equations and Decomposed Algorithm (`arXiv:2412.08772`, Section 2)

Formalizes the zeroth- and first-order perturbation equations and the four-step decomposed
approximation algorithm from Section 2 of Getachew K. Befekadu, *"On improving generalization in
a class of learning problems with the method of small parameters for weakly-controlled optimal
gradient systems"* (`arXiv:2412.08772`):

* Unperturbed gradient-flow trajectory $\theta^0$ (`Eq2.3`).
* Repaired backward linear costate $p^0$ solving $\dot{p}^0 = \nabla^2 J_0(\theta^0) p^0$ with
  terminal condition $p^0(T) = -\nabla \Phi(\theta^0(T))$ (repaired `Eq2.4` and Algorithm Step 1).
* Hamiltonian-maximizing zeroth-order control $u^0$ (`Eq2.5`) and its bang-bang switching
  specialization on $[-1, 1]$.
* First-order linearized variational state $\theta^1$ (`Eq2.6`) and adjoint duality pairing with
  $p^0$.
* Approximate optimal parameter $\theta^\ast = \theta^0(T) + \epsilon \theta^1(T)$ (`Eq2.7`) and
  four-step decomposed algorithm `decomposedApproxParam`.

## Main declarations

* `Papers.arxiv_2412_08772.IsUnperturbedState`,
  `Papers.arxiv_2412_08772.isUnperturbedState_def`,
  `Papers.arxiv_2412_08772.isUnperturbedState_iff`,
  `Papers.arxiv_2412_08772.isUnperturbedState_initial`,
  `Papers.arxiv_2412_08772.isUnperturbedState_iff_isControlledState_zero`,
  `Papers.arxiv_2412_08772.hasDerivWithinAt_of_isUnperturbedState`,
  `Papers.arxiv_2412_08772.eqOn_of_isUnperturbedState`: unperturbed gradient flow (`Eq2.3`).
* `Papers.arxiv_2412_08772.IsZerothCostate`, `Papers.arxiv_2412_08772.isZerothCostate_def`,
  `Papers.arxiv_2412_08772.isZerothCostate_iff`,
  `Papers.arxiv_2412_08772.isZerothCostate_terminal`,
  `Papers.arxiv_2412_08772.hasDerivWithinAt_of_isZerothCostate`,
  `Papers.arxiv_2412_08772.zerothCostate`, `Papers.arxiv_2412_08772.zerothCostate_def`,
  `Papers.arxiv_2412_08772.isZerothCostate_zerothCostate`,
  `Papers.arxiv_2412_08772.eqOn_zerothCostate_of_isZerothCostate`: backward linear costate
  equation (repaired `Eq2.4`).
* `Papers.arxiv_2412_08772.IsZerothExtremalControl`,
  `Papers.arxiv_2412_08772.isZerothExtremalControl_def`,
  `Papers.arxiv_2412_08772.isZerothExtremalControl_iff`,
  `Papers.arxiv_2412_08772.isZerothExtremalControl_iff_mul_inner`,
  `Papers.arxiv_2412_08772.zerothExtremalControl`,
  `Papers.arxiv_2412_08772.zerothExtremalControl_def`,
  `Papers.arxiv_2412_08772.zerothExtremalControl_apply`,
  `Papers.arxiv_2412_08772.zerothExtremalControl_mem`,
  `Papers.arxiv_2412_08772.isZerothExtremalControl_zerothExtremalControl`,
  `Papers.arxiv_2412_08772.zerothExtremalControl_Icc_neg_one_one`: zeroth-order extremal
  control (`Eq2.5`) and bang-bang switching formula.
* `Papers.arxiv_2412_08772.IsFirstOrderState`,
  `Papers.arxiv_2412_08772.isFirstOrderState_def`,
  `Papers.arxiv_2412_08772.isFirstOrderState_iff`,
  `Papers.arxiv_2412_08772.isFirstOrderState_initial`,
  `Papers.arxiv_2412_08772.ae_hasDerivAt_of_isFirstOrderState`,
  `Papers.arxiv_2412_08772.firstOrderState`, `Papers.arxiv_2412_08772.firstOrderState_def`,
  `Papers.arxiv_2412_08772.isFirstOrderState_firstOrderState`,
  `Papers.arxiv_2412_08772.eqOn_firstOrderState_of_isFirstOrderState`,
  `Papers.arxiv_2412_08772.zerothCostate_inner_firstOrderState`,
  `Papers.arxiv_2412_08772.isZerothCostate_inner_isFirstOrderState`: first-order variational
  state (`Eq2.6`) and adjoint duality pairing.
* `Papers.arxiv_2412_08772.approxOptimalParam`,
  `Papers.arxiv_2412_08772.approxOptimalParam_def`,
  `Papers.arxiv_2412_08772.approxOptimalParam_apply`,
  `Papers.arxiv_2412_08772.decomposedApproxParam`,
  `Papers.arxiv_2412_08772.decomposedApproxParam_def`,
  `Papers.arxiv_2412_08772.decomposedApproxParam_eq`: approximate optimal parameter (`Eq2.7`)
  and decomposed 4-step algorithm.

## Source correspondence

* Main compiled TeX source in `arXiv:2412.08772` (`\label{S2}`,
  `\label{Eq2.3}`–`\label{Eq2.7}`, Algorithm Steps 1–4, `arXiv:2412.08772`): all declarations
  in `Papers.arxiv_2412_08772`.

## Formalization Notes

* `\label{Eq2.4}` and Algorithm Step 1 omit the costate factor $p^0(t)$ on
  $\nabla^2 J_0(\theta^0(t), \mathcal{Z}^{(1)}) p^0(t)$; repaired in `IsZerothCostate` /
  `zerothCostate`. See `Papers/arxiv_2412_08772/Counterexamples.lean`.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2412_08772

/-! ### Zeroth-order state, costate, extremal control, and first-order sensitivity -/

section PerturbationEquations

/-- Solution predicate for the unperturbed gradient flow
$\dot{\theta}^0(t) = -\nabla J_0(\theta^0(t), \mathcal{Z}^{(1)})$ on $[0, T]$ with
$\theta^0(0) = \theta_0$. -/
@[expose] def IsUnperturbedState {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 : Fin m₁ → X × Y) (θ₀ : EuclideanSpace ℝ (Fin p)) (T : ℝ)
    (θ0 : ℝ → EuclideanSpace ℝ (Fin p)) : Prop :=
  ContinuousOn θ0 (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, θ0 t = θ₀ + ∫ s in (0 : ℝ)..t, -gradient (empiricalLoss h loss Z1) (θ0 s)

/-- Definitional unfolding of `IsUnperturbedState`. -/
theorem isUnperturbedState_def {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 : Fin m₁ → X × Y) (θ₀ : EuclideanSpace ℝ (Fin p)) (T : ℝ)
    (θ0 : ℝ → EuclideanSpace ℝ (Fin p)) :
    IsUnperturbedState h loss Z1 θ₀ T θ0 =
      (ContinuousOn θ0 (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          θ0 t = θ₀ + ∫ s in (0 : ℝ)..t, -gradient (empiricalLoss h loss Z1) (θ0 s)) := rfl

/-- Characterization of `IsUnperturbedState`. -/
@[simp, grind =]
theorem isUnperturbedState_iff {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 : Fin m₁ → X × Y) (θ₀ : EuclideanSpace ℝ (Fin p)) (T : ℝ)
    (θ0 : ℝ → EuclideanSpace ℝ (Fin p)) :
    IsUnperturbedState h loss Z1 θ₀ T θ0 ↔
      ContinuousOn θ0 (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          θ0 t = θ₀ + ∫ s in (0 : ℝ)..t, -gradient (empiricalLoss h loss Z1) (θ0 s) := Iff.rfl

/-- Initial condition $\theta^0(0) = \theta_0$ for any unperturbed gradient trajectory on $[0, T]$
($0 \le T$). -/
theorem isUnperturbedState_initial {X Y : Type*} {p m₁ : ℕ}
    {h : EuclideanSpace ℝ (Fin p) → X → ℝ} {loss : ℝ → Y → ℝ}
    {Z1 : Fin m₁ → X × Y} {θ₀ : EuclideanSpace ℝ (Fin p)} {T : ℝ}
    (hT : 0 ≤ T) {θ0 : ℝ → EuclideanSpace ℝ (Fin p)}
    (hθ0 : IsUnperturbedState h loss Z1 θ₀ T θ0) : θ0 0 = θ₀ := by
  simpa only [intervalIntegral.integral_same, add_zero] using hθ0.2 0 (left_mem_Icc.mpr hT)

/-- Equivalence between `IsUnperturbedState` and `IsControlledState` at $\epsilon = 0$. -/
theorem isUnperturbedState_iff_isControlledState_zero {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (θ₀ : EuclideanSpace ℝ (Fin p)) (T : ℝ)
    (u : ℝ → ℝ) (θ0 : ℝ → EuclideanSpace ℝ (Fin p)) :
    IsUnperturbedState h loss Z1 θ₀ T θ0 ↔
      IsControlledState h loss Z1 Z1Tilde 0 θ₀ T u θ0 := by
  simp only [isUnperturbedState_iff, isControlledState_iff, controlledDrift_apply, zero_mul,
    zero_smul, add_zero]

/-- Classical pointwise derivative on $[0, T]$ for any unperturbed gradient trajectory with $C^2$
empirical loss. -/
theorem hasDerivWithinAt_of_isUnperturbedState {X Y : Type*} {p m₁ : ℕ}
    {h : EuclideanSpace ℝ (Fin p) → X → ℝ} {loss : ℝ → Y → ℝ}
    {Z1 : Fin m₁ → X × Y} {θ₀ : EuclideanSpace ℝ (Fin p)} {T : ℝ}
    (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    {θ0 : ℝ → EuclideanSpace ℝ (Fin p)} (hθ0 : IsUnperturbedState h loss Z1 θ₀ T θ0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt θ0 (-gradient (empiricalLoss h loss Z1) (θ0 t)) (Icc 0 T) t := by
  let g : ℝ → EuclideanSpace ℝ (Fin p) := fun s ↦ -gradient (empiricalLoss h loss Z1) (θ0 s)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (contDiff_gradient (n := 1) hJ1).continuous.neg.comp_continuousOn hθ0.1
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have hint_deriv : HasDerivWithinAt (fun r ↦ θ₀ + ∫ s in (0 : ℝ)..r, g s) (g t) (Icc 0 T) t := by
    have hftc := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T)
      ((hg_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hg_cont.continuousWithinAt ht)
    simpa only [const_add] using hftc.const_add θ₀
  exact hint_deriv.congr (fun s hs ↦ hθ0.2 s hs) (hθ0.2 t ht)

/-- Uniqueness of bounded continuous unperturbed gradient trajectories on $[0, T]$. -/
theorem eqOn_of_isUnperturbedState {X Y : Type*} {p m₁ : ℕ}
    {h : EuclideanSpace ℝ (Fin p) → X → ℝ} {loss : ℝ → Y → ℝ}
    {Z1 : Fin m₁ → X × Y} {θ₀ : EuclideanSpace ℝ (Fin p)} {T R : ℝ}
    (hT : 0 ≤ T) (hR : 0 < R) (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    {θ₁ θ₂ : ℝ → EuclideanSpace ℝ (Fin p)}
    (hθ₁ : IsUnperturbedState h loss Z1 θ₀ T θ₁)
    (hθ₂ : IsUnperturbedState h loss Z1 θ₀ T θ₂)
    (hbd₁ : ∀ t ∈ Icc 0 T, θ₁ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R)
    (hbd₂ : ∀ t ∈ Icc 0 T, θ₂ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R) :
    EqOn θ₁ θ₂ (Icc 0 T) :=
  eqOn_of_isControlledState hT hR hJ1 hJ1 (u := fun _ ↦ 0) aestronglyMeasurable_const
    ⟨0, fun _ _ ↦ by norm_num⟩
    ((isUnperturbedState_iff_isControlledState_zero h loss Z1 Z1 θ₀ T _ θ₁).mp hθ₁)
    ((isUnperturbedState_iff_isControlledState_zero h loss Z1 Z1 θ₀ T _ θ₂).mp hθ₂)
    hbd₁ hbd₂

/-- Solution predicate for the repaired backward zeroth-order costate equation
$\dot{p}^0(t) = \nabla^2 J_0(\theta^0(t), \mathcal{Z}^{(1)}) p^0(t)$ on $[0, T]$ with terminal
condition $p^0(T) = -\nabla \Phi(\theta^0(T))$. -/
@[expose] def IsZerothCostate {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ) (T : ℝ)
    (θ0 p0 : ℝ → EuclideanSpace ℝ (Fin p)) : Prop :=
  ContinuousOn p0 (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T,
      p0 t = -gradient Φ (θ0 T) -
        ∫ s in t..T, hessianLin (empiricalLoss h loss Z1) (θ0 s) (p0 s)

/-- Definitional unfolding of `IsZerothCostate`. -/
theorem isZerothCostate_def {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ) (T : ℝ)
    (θ0 p0 : ℝ → EuclideanSpace ℝ (Fin p)) :
    IsZerothCostate h loss Z1 Φ T θ0 p0 =
      (ContinuousOn p0 (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          p0 t = -gradient Φ (θ0 T) -
            ∫ s in t..T, hessianLin (empiricalLoss h loss Z1) (θ0 s) (p0 s)) := rfl

/-- Characterization of `IsZerothCostate`. -/
@[simp, grind =]
theorem isZerothCostate_iff {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ) (T : ℝ)
    (θ0 p0 : ℝ → EuclideanSpace ℝ (Fin p)) :
    IsZerothCostate h loss Z1 Φ T θ0 p0 ↔
      ContinuousOn p0 (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          p0 t = -gradient Φ (θ0 T) -
            ∫ s in t..T, hessianLin (empiricalLoss h loss Z1) (θ0 s) (p0 s) := Iff.rfl

/-- Terminal condition $p^0(T) = -\nabla \Phi(\theta^0(T))$ for any zeroth-order costate on
$[0, T]$ ($0 \le T$). -/
theorem isZerothCostate_terminal {X Y : Type*} {p m₁ : ℕ}
    {h : EuclideanSpace ℝ (Fin p) → X → ℝ} {loss : ℝ → Y → ℝ}
    {Z1 : Fin m₁ → X × Y} {Φ : EuclideanSpace ℝ (Fin p) → ℝ} {T : ℝ}
    (hT : 0 ≤ T) {θ0 p0 : ℝ → EuclideanSpace ℝ (Fin p)}
    (hp0 : IsZerothCostate h loss Z1 Φ T θ0 p0) : p0 T = -gradient Φ (θ0 T) := by
  simpa only [intervalIntegral.integral_same, sub_zero] using hp0.2 T (right_mem_Icc.mpr hT)

/-- Classical pointwise derivative $\dot{p}^0(t) = \nabla^2 J_0(\theta^0(t), \mathcal{Z}^{(1)})
p^0(t)$ on $[0, T]$ for any zeroth-order costate. -/
theorem hasDerivWithinAt_of_isZerothCostate {X Y : Type*} {p m₁ : ℕ}
    {h : EuclideanSpace ℝ (Fin p) → X → ℝ} {loss : ℝ → Y → ℝ}
    {Z1 : Fin m₁ → X × Y} {Φ : EuclideanSpace ℝ (Fin p) → ℝ} {T : ℝ}
    (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    {θ0 p0 : ℝ → EuclideanSpace ℝ (Fin p)} (hθ0 : ContinuousOn θ0 (Icc 0 T))
    (hp0 : IsZerothCostate h loss Z1 Φ T θ0 p0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt p0 (hessianLin (empiricalLoss h loss Z1) (θ0 t) (p0 t)) (Icc 0 T) t := by
  let g : ℝ → EuclideanSpace ℝ (Fin p) := fun s ↦ hessianLin (empiricalLoss h loss Z1) (θ0 s) (p0 s)
  have hH_cont : Continuous (hessianLin (empiricalLoss h loss Z1)) :=
    (contDiff_gradient (n := 1) hJ1).continuous_fderiv one_ne_zero
  have hg_cont : ContinuousOn g (Icc 0 T) := (hH_cont.comp_continuousOn hθ0).clm_apply hp0.1
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have hint_deriv : HasDerivWithinAt (fun r ↦ -gradient Φ (θ0 T) - ∫ s in r..T, g s)
      (g t) (Icc 0 T) t := by
    have hftc := intervalIntegral.integral_hasDerivWithinAt_left (s := Icc 0 T)
      ((hg_cont.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)
      (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hg_cont.continuousWithinAt ht)
    simpa only [zero_sub, neg_neg] using
      (hasDerivWithinAt_const t (Icc 0 T) (-gradient Φ (θ0 T))).fun_sub hftc
  exact hint_deriv.congr (fun s hs ↦ hp0.2 s hs) (hp0.2 t ht)

/-- Canonical backward linear costate trajectory $p^0$ on $[0, T]$ solving
$\dot{p}^0(t) = \nabla^2 J_0(\theta^0(t), \mathcal{Z}^{(1)}) p^0(t)$,
$p^0(T) = -\nabla \Phi(\theta^0(T))$. -/
@[expose] noncomputable def zerothCostate {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ) (T : ℝ)
    (hT : 0 ≤ T) (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    (θ0 : ℝ → EuclideanSpace ℝ (Fin p)) (hθ0 : ContinuousOn θ0 (Icc 0 T)) :
    ℝ → EuclideanSpace ℝ (Fin p) :=
  Dynamics.linearAdjointTraj (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ) Φ θ0 T hT
    ((contDiff_gradient (n := 1) hJ1).neg.of_le (m := 1) (by norm_num)) hθ0

private lemma fderiv_neg_gradient_adjoint_eq {X Y : Type*} {p m₁ : ℕ}
    {h : EuclideanSpace ℝ (Fin p) → X → ℝ} {loss : ℝ → Y → ℝ}
    {Z1 : Fin m₁ → X × Y} (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    (ϑ : EuclideanSpace ℝ (Fin p)) :
    (fderiv ℝ (fun y ↦ -gradient (empiricalLoss h loss Z1) y) ϑ).adjoint =
      -hessianLin (empiricalLoss h loss Z1) ϑ := by
  have hd : HasFDerivAt (fun y ↦ -gradient (empiricalLoss h loss Z1) y)
      (-hessianLin (empiricalLoss h loss Z1) ϑ) ϑ :=
    (contDiff_gradient (n := 1) hJ1).differentiable one_ne_zero ϑ |>.hasFDerivAt.neg
  rw [hd.fderiv, map_neg, hessianLin_adjoint hJ1 ϑ]

/-- Definitional characterization of `zerothCostate` in terms of `Dynamics.linearAdjointTraj`. -/
theorem zerothCostate_def {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ) (T : ℝ)
    (hT : 0 ≤ T) (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    (θ0 : ℝ → EuclideanSpace ℝ (Fin p)) (hθ0 : ContinuousOn θ0 (Icc 0 T)) :
    zerothCostate h loss Z1 Φ T hT hJ1 θ0 hθ0 =
      Dynamics.linearAdjointTraj (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ) Φ θ0 T hT
        ((contDiff_gradient (n := 1) hJ1).neg.of_le (m := 1) (by norm_num)) hθ0 := rfl

/-- `zerothCostate` satisfies `IsZerothCostate` on $[0, T]$. -/
theorem isZerothCostate_zerothCostate {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ) (T : ℝ)
    (hT : 0 ≤ T) (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    (θ0 : ℝ → EuclideanSpace ℝ (Fin p)) (hθ0 : ContinuousOn θ0 (Icc 0 T)) :
    IsZerothCostate h loss Z1 Φ T θ0 (zerothCostate h loss Z1 Φ T hT hJ1 θ0 hθ0) := by
  refine ⟨Dynamics.continuousOn_linearAdjointTraj _ Φ θ0 T hT
      ((contDiff_gradient (n := 1) hJ1).neg.of_le (m := 1) (by norm_num)) hθ0, fun t ht ↦ ?_⟩
  have hsol := Dynamics.linearAdjointTraj_eq_intervalIntegral
    (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ) Φ θ0 T hT
    ((contDiff_gradient (n := 1) hJ1).neg.of_le (m := 1) (by norm_num)) hθ0 t ht
  rw [zerothCostate_def, hsol, sub_eq_add_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [fderiv_neg_gradient_adjoint_eq hJ1 (θ0 s), neg_apply]

/-- Uniqueness of continuous solutions to the backward zeroth-order costate equation on $[0, T]$. -/
theorem eqOn_zerothCostate_of_isZerothCostate {X Y : Type*} {p m₁ : ℕ}
    {h : EuclideanSpace ℝ (Fin p) → X → ℝ} {loss : ℝ → Y → ℝ}
    {Z1 : Fin m₁ → X × Y} {Φ : EuclideanSpace ℝ (Fin p) → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    {θ0 q : ℝ → EuclideanSpace ℝ (Fin p)} (hθ0 : ContinuousOn θ0 (Icc 0 T))
    (hq : IsZerothCostate h loss Z1 Φ T θ0 q) :
    EqOn q (zerothCostate h loss Z1 Φ T hT hJ1 θ0 hθ0) (Icc 0 T) := by
  refine Dynamics.eqOn_linearAdjointTraj_of_eq_intervalIntegral hT
    ((contDiff_gradient (n := 1) hJ1).neg.of_le (m := 1) (by norm_num)) hθ0 hq.1 fun t ht ↦ ?_
  rw [hq.2 t ht, sub_eq_add_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [fderiv_neg_gradient_adjoint_eq hJ1 (θ0 s), neg_apply]

/-- Optimality predicate for a zeroth-order extremal control
$u^0(t) \in \arg\max_{v \in U} \langle p^0(t), v B(\theta^0(t), \tilde{\mathcal{Z}}^{(1)}) \rangle$
almost everywhere on $[0, T]$. -/
@[expose] def IsZerothExtremalControl {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1Tilde : Fin m₁ → X × Y) (U : Set ℝ) (T : ℝ)
    (θ0 p0 : ℝ → EuclideanSpace ℝ (Fin p)) (u0 : ℝ → ℝ) : Prop :=
  IsAdmissibleControl U T u0 ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ U,
      inner ℝ (p0 t) (v • gradSqField h loss Z1Tilde (θ0 t)) ≤
        inner ℝ (p0 t) (u0 t • gradSqField h loss Z1Tilde (θ0 t))

/-- Definitional unfolding of `IsZerothExtremalControl`. -/
theorem isZerothExtremalControl_def {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1Tilde : Fin m₁ → X × Y) (U : Set ℝ) (T : ℝ)
    (θ0 p0 : ℝ → EuclideanSpace ℝ (Fin p)) (u0 : ℝ → ℝ) :
    IsZerothExtremalControl h loss Z1Tilde U T θ0 p0 u0 =
      (IsAdmissibleControl U T u0 ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ U,
          inner ℝ (p0 t) (v • gradSqField h loss Z1Tilde (θ0 t)) ≤
            inner ℝ (p0 t) (u0 t • gradSqField h loss Z1Tilde (θ0 t))) := rfl

/-- Characterization of `IsZerothExtremalControl`. -/
@[simp, grind =]
theorem isZerothExtremalControl_iff {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1Tilde : Fin m₁ → X × Y) (U : Set ℝ) (T : ℝ)
    (θ0 p0 : ℝ → EuclideanSpace ℝ (Fin p)) (u0 : ℝ → ℝ) :
    IsZerothExtremalControl h loss Z1Tilde U T θ0 p0 u0 ↔
      IsAdmissibleControl U T u0 ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ U,
          inner ℝ (p0 t) (v • gradSqField h loss Z1Tilde (θ0 t)) ≤
            inner ℝ (p0 t) (u0 t • gradSqField h loss Z1Tilde (θ0 t)) := Iff.rfl

/-- Scalar switching characterization of `IsZerothExtremalControl`. -/
theorem isZerothExtremalControl_iff_mul_inner {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1Tilde : Fin m₁ → X × Y) (U : Set ℝ) (T : ℝ)
    (θ0 p0 : ℝ → EuclideanSpace ℝ (Fin p)) (u0 : ℝ → ℝ) :
    IsZerothExtremalControl h loss Z1Tilde U T θ0 p0 u0 ↔
      IsAdmissibleControl U T u0 ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ U,
          v * inner ℝ (p0 t) (gradSqField h loss Z1Tilde (θ0 t)) ≤
            u0 t * inner ℝ (p0 t) (gradSqField h loss Z1Tilde (θ0 t)) := by
  simp only [isZerothExtremalControl_iff, inner_smul_right]

/-- Canonical measurable Hamiltonian-maximizing zeroth-order control selector on $U \subseteq
\mathbb{R}$. -/
@[expose] noncomputable def zerothExtremalControl {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1Tilde : Fin m₁ → X × Y) (U : Set ℝ)
    (θ0 p0 : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) : ℝ :=
  Dynamics.extremalControlSelector U p0 θ0 (gradSqField h loss Z1Tilde) t

/-- Definitional unfolding of `zerothExtremalControl`. -/
theorem zerothExtremalControl_def {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1Tilde : Fin m₁ → X × Y) (U : Set ℝ)
    (θ0 p0 : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    zerothExtremalControl h loss Z1Tilde U θ0 p0 t =
      Dynamics.extremalControlSelector U p0 θ0 (gradSqField h loss Z1Tilde) t := rfl

/-- Evaluation formula for `zerothExtremalControl`. -/
@[simp, grind =]
theorem zerothExtremalControl_apply {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1Tilde : Fin m₁ → X × Y) (U : Set ℝ)
    (θ0 p0 : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    zerothExtremalControl h loss Z1Tilde U θ0 p0 t =
      if 0 ≤ inner ℝ (p0 t) (gradSqField h loss Z1Tilde (θ0 t)) then sSup U else sInf U := rfl

/-- Membership in $U$ for `zerothExtremalControl` when $U$ is compact and nonempty. -/
theorem zerothExtremalControl_mem {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1Tilde : Fin m₁ → X × Y) {U : Set ℝ} (hUne : U.Nonempty) (hU : IsCompact U)
    (θ0 p0 : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    zerothExtremalControl h loss Z1Tilde U θ0 p0 t ∈ U :=
  Dynamics.extremalControlSelector_mem hUne hU p0 θ0 (gradSqField h loss Z1Tilde) t

/-- `zerothExtremalControl` is admissible and maximizes the zeroth-order Hamiltonian everywhere
on $[0, T]$. -/
theorem isZerothExtremalControl_zerothExtremalControl {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1Tilde : Fin m₁ → X × Y) {U : Set ℝ} (hUne : U.Nonempty) (hU : IsCompact U) {T : ℝ}
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    {θ0 p0 : ℝ → EuclideanSpace ℝ (Fin p)} (hθ0 : ContinuousOn θ0 (Icc 0 T))
    (hp0 : ContinuousOn p0 (Icc 0 T)) :
    IsZerothExtremalControl h loss Z1Tilde U T θ0 p0
      (zerothExtremalControl h loss Z1Tilde U θ0 p0) := by
  refine ⟨⟨Dynamics.aestronglyMeasurable_extremalControlSelector U hp0
      (contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t).continuous hθ0,
    fun t _ ↦ zerothExtremalControl_mem h loss Z1Tilde hUne hU θ0 p0 t⟩,
    Eventually.of_forall fun t v hv ↦ ?_⟩
  rw [inner_smul_right, inner_smul_right]
  exact Dynamics.isMaxOn_extremalControlSelector hU p0 θ0 (gradSqField h loss Z1Tilde) t hv

/-- Bang-bang switching specialization on $U = [-1, 1]$ matching Section 2's switching remark. -/
theorem zerothExtremalControl_Icc_neg_one_one {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1Tilde : Fin m₁ → X × Y) (θ0 p0 : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    zerothExtremalControl h loss Z1Tilde (Icc (-1 : ℝ) 1) θ0 p0 t =
      if 0 ≤ inner ℝ (p0 t) (gradSqField h loss Z1Tilde (θ0 t)) then 1 else -1 :=
  Dynamics.extremalControlSelector_Icc_neg_one_one p0 θ0 (gradSqField h loss Z1Tilde) t

/-- Solution predicate for the first-order linearized state equation
$\dot{\theta}^1(t) = -\nabla^2 J_0(\theta^0(t), \mathcal{Z}^{(1)}) \theta^1(t) +
u(t) B(\theta^0(t), \tilde{\mathcal{Z}}^{(1)})$ on $[0, T]$ with $\theta^1(0) = 0$. -/
@[expose] def IsFirstOrderState {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (T : ℝ) (u : ℝ → ℝ)
    (θ0 θ1 : ℝ → EuclideanSpace ℝ (Fin p)) : Prop :=
  ContinuousOn θ1 (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T,
      θ1 t = ∫ s in (0 : ℝ)..t,
        (-hessianLin (empiricalLoss h loss Z1) (θ0 s) (θ1 s) +
          u s • gradSqField h loss Z1Tilde (θ0 s))

/-- Definitional unfolding of `IsFirstOrderState`. -/
theorem isFirstOrderState_def {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (T : ℝ) (u : ℝ → ℝ)
    (θ0 θ1 : ℝ → EuclideanSpace ℝ (Fin p)) :
    IsFirstOrderState h loss Z1 Z1Tilde T u θ0 θ1 =
      (ContinuousOn θ1 (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          θ1 t = ∫ s in (0 : ℝ)..t,
            (-hessianLin (empiricalLoss h loss Z1) (θ0 s) (θ1 s) +
              u s • gradSqField h loss Z1Tilde (θ0 s))) := rfl

/-- Characterization of `IsFirstOrderState`. -/
@[simp, grind =]
theorem isFirstOrderState_iff {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (T : ℝ) (u : ℝ → ℝ)
    (θ0 θ1 : ℝ → EuclideanSpace ℝ (Fin p)) :
    IsFirstOrderState h loss Z1 Z1Tilde T u θ0 θ1 ↔
      ContinuousOn θ1 (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          θ1 t = ∫ s in (0 : ℝ)..t,
            (-hessianLin (empiricalLoss h loss Z1) (θ0 s) (θ1 s) +
              u s • gradSqField h loss Z1Tilde (θ0 s)) := Iff.rfl

/-- Initial condition $\theta^1(0) = 0$ for any first-order state trajectory on $[0, T]$
($0 \le T$). -/
theorem isFirstOrderState_initial {X Y : Type*} {p m₁ : ℕ}
    {h : EuclideanSpace ℝ (Fin p) → X → ℝ} {loss : ℝ → Y → ℝ}
    {Z1 Z1Tilde : Fin m₁ → X × Y} {T : ℝ} (hT : 0 ≤ T) {u : ℝ → ℝ}
    {θ0 θ1 : ℝ → EuclideanSpace ℝ (Fin p)} (hθ1 : IsFirstOrderState h loss Z1 Z1Tilde T u θ0 θ1) :
    θ1 0 = 0 := by
  simpa only [intervalIntegral.integral_same] using hθ1.2 0 (left_mem_Icc.mpr hT)

/-- Almost-everywhere differential equation satisfied by a first-order linearized state trajectory
on $[0, T]$. -/
theorem ae_hasDerivAt_of_isFirstOrderState {X Y : Type*} {p m₁ : ℕ}
    {h : EuclideanSpace ℝ (Fin p) → X → ℝ} {loss : ℝ → Y → ℝ}
    {Z1 Z1Tilde : Fin m₁ → X × Y} {T : ℝ} (hT : 0 ≤ T)
    (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    {u : ℝ → ℝ} (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U)
    {θ0 θ1 : ℝ → EuclideanSpace ℝ (Fin p)} (hθ0 : ContinuousOn θ0 (Icc 0 T))
    (hθ1 : IsFirstOrderState h loss Z1 Z1Tilde T u θ0 θ1) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt θ1
        (-hessianLin (empiricalLoss h loss Z1) (θ0 t) (θ1 t) +
          u t • gradSqField h loss Z1Tilde (θ0 t)) t := by
  obtain ⟨M_U, hU⟩ := hu_bd
  have hH_cont : Continuous (hessianLin (empiricalLoss h loss Z1)) :=
    (contDiff_gradient (n := 1) hJ1).continuous_fderiv one_ne_zero
  have hg_cont : Continuous (gradSqField h loss Z1Tilde) :=
    (contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t).continuous
  obtain ⟨M_g, hg_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont.comp_continuousOn hθ0)
  have hint_lin : IntegrableOn
      (fun s ↦ -hessianLin (empiricalLoss h loss Z1) (θ0 s) (θ1 s)) (Icc 0 T) :=
    (((hH_cont.comp_continuousOn hθ0).clm_apply hθ1.1).neg).integrableOn_Icc
  have hint_u : IntegrableOn (fun s ↦ u s • gradSqField h loss Z1Tilde (θ0 s)) (Icc 0 T) :=
    (integrableOn_const (C := max M_U 0 * max M_g 0) (hs := measure_Icc_lt_top.ne)).mono'
      (hu_meas.smul ((hg_cont.comp_continuousOn hθ0).aestronglyMeasurable measurableSet_Icc))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul ((hU s hs).trans (le_max_left _ _))
            ((hg_bd s hs).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
  exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT (hint_lin.add hint_u)).mpr
      (fun t ht ↦ by rw [isFirstOrderState_initial hT hθ1, zero_add]; exact hθ1.2 t ht) |>.2

/-- Canonical first-order linearized variational state trajectory $\theta^1_u$ on $[0, T]$. -/
@[expose] noncomputable def firstOrderState {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (T : ℝ) (hT : 0 ≤ T)
    (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    (θ0 : ℝ → EuclideanSpace ℝ (Fin p)) (hθ0 : ContinuousOn θ0 (Icc 0 T))
    (u : ℝ → ℝ) (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) :
    ℝ → EuclideanSpace ℝ (Fin p) :=
  Dynamics.linearVarTraj (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ)
    (gradSqField h loss Z1Tilde) θ0 u T hT
    ((contDiff_gradient (n := 1) hJ1).neg.of_le (m := 1) (by norm_num))
    (contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t).continuous hθ0 hu_meas hu_bd

/-- Definitional characterization of `firstOrderState` via `Dynamics.linearVarTraj`. -/
theorem firstOrderState_def {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (T : ℝ) (hT : 0 ≤ T)
    (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    (θ0 : ℝ → EuclideanSpace ℝ (Fin p)) (hθ0 : ContinuousOn θ0 (Icc 0 T))
    (u : ℝ → ℝ) (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) :
    firstOrderState h loss Z1 Z1Tilde T hT hJ1 hJ1t θ0 hθ0 u hu_meas hu_bd =
      Dynamics.linearVarTraj (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ)
        (gradSqField h loss Z1Tilde) θ0 u T hT
        ((contDiff_gradient (n := 1) hJ1).neg.of_le (m := 1) (by norm_num))
        (contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t).continuous hθ0 hu_meas hu_bd := rfl

private lemma fderiv_neg_gradient_eq {X Y : Type*} {p m₁ : ℕ}
    {h : EuclideanSpace ℝ (Fin p) → X → ℝ} {loss : ℝ → Y → ℝ}
    {Z1 : Fin m₁ → X × Y} (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    (ϑ : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ (fun y ↦ -gradient (empiricalLoss h loss Z1) y) ϑ =
      -hessianLin (empiricalLoss h loss Z1) ϑ :=
  ((contDiff_gradient (n := 1) hJ1).differentiable one_ne_zero ϑ |>.hasFDerivAt.neg).fderiv

/-- `firstOrderState` satisfies `IsFirstOrderState` on $[0, T]$. -/
theorem isFirstOrderState_firstOrderState {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (T : ℝ) (hT : 0 ≤ T)
    (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    (θ0 : ℝ → EuclideanSpace ℝ (Fin p)) (hθ0 : ContinuousOn θ0 (Icc 0 T))
    (u : ℝ → ℝ) (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) :
    IsFirstOrderState h loss Z1 Z1Tilde T u θ0
      (firstOrderState h loss Z1 Z1Tilde T hT hJ1 hJ1t θ0 hθ0 u hu_meas hu_bd) := by
  refine ⟨Dynamics.continuousOn_linearVarTraj _ _ θ0 u T hT
      ((contDiff_gradient (n := 1) hJ1).neg.of_le (m := 1) (by norm_num))
      (contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t).continuous hθ0 hu_meas hu_bd,
    fun t ht ↦ ?_⟩
  have hsol := Dynamics.linearVarTraj_eq_intervalIntegral
    (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ) (gradSqField h loss Z1Tilde) θ0 u T hT
    ((contDiff_gradient (n := 1) hJ1).neg.of_le (m := 1) (by norm_num))
    (contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t).continuous hθ0 hu_meas hu_bd t ht
  rw [firstOrderState_def, hsol]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [fderiv_neg_gradient_eq hJ1 (θ0 s), neg_apply]

/-- Uniqueness of continuous solutions to the first-order linearized equation on $[0, T]$. -/
theorem eqOn_firstOrderState_of_isFirstOrderState {X Y : Type*} {p m₁ : ℕ}
    {h : EuclideanSpace ℝ (Fin p) → X → ℝ} {loss : ℝ → Y → ℝ}
    {Z1 Z1Tilde : Fin m₁ → X × Y} {T : ℝ} (hT : 0 ≤ T)
    (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    {θ0 y : ℝ → EuclideanSpace ℝ (Fin p)} (hθ0 : ContinuousOn θ0 (Icc 0 T))
    {u : ℝ → ℝ} (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U)
    (hy : IsFirstOrderState h loss Z1 Z1Tilde T u θ0 y) :
    EqOn y (firstOrderState h loss Z1 Z1Tilde T hT hJ1 hJ1t θ0 hθ0 u hu_meas hu_bd) (Icc 0 T) := by
  refine Dynamics.eqOn_linearVarTraj_of_eq_intervalIntegral hT
    ((contDiff_gradient (n := 1) hJ1).neg.of_le (m := 1) (by norm_num))
    (contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t).continuous hθ0 hu_meas hu_bd hy.1
    fun t ht ↦ ?_
  rw [hy.2 t ht]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [fderiv_neg_gradient_eq hJ1 (θ0 s), neg_apply]

/-- Adjoint duality pairing between `zerothCostate` and `firstOrderState`:
$\langle p^0(T), \theta^1_u(T) \rangle =
\int_0^T u(t) \langle p^0(t), B(\theta^0(t), \tilde{\mathcal{Z}}^{(1)}) \rangle\,dt$. -/
theorem zerothCostate_inner_firstOrderState {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ) (T : ℝ)
    (hT : 0 ≤ T) (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    (θ0 : ℝ → EuclideanSpace ℝ (Fin p)) (hθ0 : ContinuousOn θ0 (Icc 0 T))
    (u : ℝ → ℝ) (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) :
    inner ℝ (zerothCostate h loss Z1 Φ T hT hJ1 θ0 hθ0 T)
        (firstOrderState h loss Z1 Z1Tilde T hT hJ1 hJ1t θ0 hθ0 u hu_meas hu_bd T) =
      ∫ t in (0 : ℝ)..T, u t *
        inner ℝ (zerothCostate h loss Z1 Φ T hT hJ1 θ0 hθ0 t)
          (gradSqField h loss Z1Tilde (θ0 t)) :=
  Dynamics.linearAdjoint_inner_linearVarTraj
    (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ) (gradSqField h loss Z1Tilde) Φ θ0 u T hT
    ((contDiff_gradient (n := 1) hJ1).neg.of_le (m := 1) (by norm_num))
    (contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t).continuous hθ0 hu_meas hu_bd

/-- Adjoint duality pairing for any solutions `p0` of `IsZerothCostate` and `θ1` of
`IsFirstOrderState`. -/
theorem isZerothCostate_inner_isFirstOrderState {X Y : Type*} {p m₁ : ℕ}
    {h : EuclideanSpace ℝ (Fin p) → X → ℝ} {loss : ℝ → Y → ℝ}
    {Z1 Z1Tilde : Fin m₁ → X × Y} {Φ : EuclideanSpace ℝ (Fin p) → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    {θ0 p0 θ1 : ℝ → EuclideanSpace ℝ (Fin p)} (hθ0 : ContinuousOn θ0 (Icc 0 T))
    {u : ℝ → ℝ} (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U)
    (hp0 : IsZerothCostate h loss Z1 Φ T θ0 p0)
    (hθ1 : IsFirstOrderState h loss Z1 Z1Tilde T u θ0 θ1) :
    inner ℝ (p0 T) (θ1 T) =
      ∫ t in (0 : ℝ)..T, u t * inner ℝ (p0 t) (gradSqField h loss Z1Tilde (θ0 t)) := by
  have hp_eq := eqOn_zerothCostate_of_isZerothCostate hT hJ1 hθ0 hp0
  have h1_eq := eqOn_firstOrderState_of_isFirstOrderState hT hJ1 hJ1t hθ0 hu_meas hu_bd hθ1
  have hT_mem : T ∈ Icc 0 T := right_mem_Icc.mpr hT
  rw [hp_eq hT_mem, h1_eq hT_mem, zerothCostate_inner_firstOrderState]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hT] at hs
  rw [hp_eq hs]

/-- First-order approximate optimal parameter $\theta^\ast = \theta^0(T) + \epsilon \theta^1(T)$. -/
@[expose] def approxOptimalParam {p : ℕ}
    (θ0 θ1 : ℝ → EuclideanSpace ℝ (Fin p)) (T ε : ℝ) : EuclideanSpace ℝ (Fin p) :=
  θ0 T + ε • θ1 T

/-- Definitional unfolding of `approxOptimalParam`. -/
theorem approxOptimalParam_def {p : ℕ} (θ0 θ1 : ℝ → EuclideanSpace ℝ (Fin p)) (T ε : ℝ) :
    approxOptimalParam θ0 θ1 T ε = θ0 T + ε • θ1 T := rfl

/-- Evaluation formula for `approxOptimalParam`. -/
@[simp, grind =]
theorem approxOptimalParam_apply {p : ℕ} (θ0 θ1 : ℝ → EuclideanSpace ℝ (Fin p)) (T ε : ℝ) :
    approxOptimalParam θ0 θ1 T ε = θ0 T + ε • θ1 T := rfl

/-- Four-step decomposed optimization algorithm output from an unperturbed gradient trajectory
$\theta^0$: (1) solve backward costate $p^0$, (2) compute extremal control $u^0$, (3) solve
forward first-order state $\theta^1$, and (4) return $\theta^0(T) + \epsilon \theta^1(T)$. -/
@[expose] noncomputable def decomposedApproxParam {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (U : Set ℝ) (hUne : U.Nonempty) (hU : IsCompact U) (T : ℝ) (hT : 0 ≤ T)
    (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    (θ0 : ℝ → EuclideanSpace ℝ (Fin p)) (hθ0 : ContinuousOn θ0 (Icc 0 T)) (ε : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  let p0 := zerothCostate h loss Z1 Φ T hT hJ1 θ0 hθ0
  let u0 := zerothExtremalControl h loss Z1Tilde U θ0 p0
  let hu0_meas : AEStronglyMeasurable u0 (volume.restrict (Icc 0 T)) :=
    (isZerothExtremalControl_zerothExtremalControl h loss Z1Tilde hUne hU hJ1t hθ0
      (isZerothCostate_zerothCostate h loss Z1 Φ T hT hJ1 θ0 hθ0).1).1.1
  let hu0_bd : ∃ M, ∀ t ∈ Icc 0 T, |u0 t| ≤ M :=
    ⟨(hU.isBounded.subset_closedBall (0 : ℝ)).choose, fun t _ ↦ by
      have hmem := (hU.isBounded.subset_closedBall (0 : ℝ)).choose_spec
        (zerothExtremalControl_mem h loss Z1Tilde hUne hU θ0 p0 t)
      rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem⟩
  let θ1 := firstOrderState h loss Z1 Z1Tilde T hT hJ1 hJ1t θ0 hθ0 u0 hu0_meas hu0_bd
  approxOptimalParam θ0 θ1 T ε

/-- Existential definitional unfolding of `decomposedApproxParam`. -/
theorem decomposedApproxParam_def {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (U : Set ℝ) (hUne : U.Nonempty) (hU : IsCompact U) (T : ℝ) (hT : 0 ≤ T)
    (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    (θ0 : ℝ → EuclideanSpace ℝ (Fin p)) (hθ0 : ContinuousOn θ0 (Icc 0 T)) (ε : ℝ) :
    ∃ p0 u0 hu0_meas hu0_bd,
      p0 = zerothCostate h loss Z1 Φ T hT hJ1 θ0 hθ0 ∧
      u0 = zerothExtremalControl h loss Z1Tilde U θ0 p0 ∧
      decomposedApproxParam h loss Z1 Z1Tilde Φ U hUne hU T hT hJ1 hJ1t θ0 hθ0 ε =
        approxOptimalParam θ0
          (firstOrderState h loss Z1 Z1Tilde T hT hJ1 hJ1t θ0 hθ0 u0 hu0_meas hu0_bd) T ε :=
  ⟨_, _, _, _, rfl, rfl, rfl⟩

/-- Direct equality unfolding of `decomposedApproxParam` for any measurability and boundedness
proofs of `zerothExtremalControl`. -/
theorem decomposedApproxParam_eq {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (U : Set ℝ) (hUne : U.Nonempty) (hU : IsCompact U) (T : ℝ) (hT : 0 ≤ T)
    (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    (θ0 : ℝ → EuclideanSpace ℝ (Fin p)) (hθ0 : ContinuousOn θ0 (Icc 0 T)) (ε : ℝ)
    (hu0_meas : AEStronglyMeasurable
      (zerothExtremalControl h loss Z1Tilde U θ0 (zerothCostate h loss Z1 Φ T hT hJ1 θ0 hθ0))
      (volume.restrict (Icc 0 T)))
    (hu0_bd : ∃ M, ∀ t ∈ Icc 0 T,
      |zerothExtremalControl h loss Z1Tilde U θ0
        (zerothCostate h loss Z1 Φ T hT hJ1 θ0 hθ0) t| ≤ M) :
    decomposedApproxParam h loss Z1 Z1Tilde Φ U hUne hU T hT hJ1 hJ1t θ0 hθ0 ε =
      approxOptimalParam θ0
        (firstOrderState h loss Z1 Z1Tilde T hT hJ1 hJ1t θ0 hθ0
          (zerothExtremalControl h loss Z1Tilde U θ0 (zerothCostate h loss Z1 Φ T hT hJ1 θ0 hθ0))
          hu0_meas hu0_bd) T ε :=
  rfl

end PerturbationEquations

end Papers.arxiv_2412_08772
