module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyprien Tamekue, Ruiqi Chen, ShiNung Ching,
   "On the control of recurrent neural networks using constant inputs", arXiv:2410.17199 (v2),
   https://arxiv.org/abs/2410.17199, DOI: https://doi.org/10.1109/TAC.2025.3615934. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17199.Defs
public import Papers.arxiv_2410_17199.FlowEstimates
public import Papers.arxiv_2410_17199.SecondDerivFlow
public import Papers.arxiv_2410_17199.LinearControl
public import Papers.arxiv_2410_17199.Representations
public import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Forward Chronological Expansion and Implicit/Explicit Nominal-State Synthesis

Forward series expansion (`pro:smooth and Lipschitz activation function 1`), uniform `O((T - a)³)`
remainder bounds, step-control shift identities, implicit forward nominal-state synthesis
(`thm:Forward nominal-state synthesis`,
`thm:forward implicit nominal-state synthesis step function`), Moore–Penrose solvability
(`cor:necessary and sufficient cond for solvability nonlinear forward`), and forward final-state
synthesis (`Section 3.3(ii)`), proved under standard Lean axioms.

## Source correspondence

* `tamekue2024control.tex` (`arXiv:2410.17199v2`):
  * `\label{pro:smooth and Lipschitz activation function 1}` (L432–451): `forwardKappa`,
    `forwardEta`, `forwardVarphi`, `stateSol_forward_expansion`.
  * `\label{thm:Forward nominal-state synthesis}` (L455–497): `forwardSynthOp`,
    `stateSol_eq_iff_forward_synthesis`.
  * `\label{cor:necessary and sufficient cond for solvability nonlinear forward}` (L560–570):
    `forwardExplicitRhs`, `exists_inputOp_eq_forwardExplicitRhs_iff_mem_range`,
    `leastNorm_forwardExplicit_control_solves_and_unique`.
  * `\label{thm:forward implicit nominal-state synthesis step function}` (L578–596, L1365–1386):
    `forwardStepKappa`, `forwardStepEta`, `forwardStepVarphi`,
    `stepStateSol_eq_iff_forward_synthesis`.
  * Section 3.3(ii) (L761–762): `forwardFinalVarphi`, `stateSol_forward_final_expansion`,
    `forwardFinalSynthOp`, `stateSol_eq_imp_forward_final_synthesis`.

## Formalization Notes

None for the results formalized in this file.
-/

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

public section

namespace Papers.arxiv_2410_17199

open HopfieldNetwork

section ForwardExpansionOperators

variable {d k : ℕ} (net : HopfieldNetwork d k)

/-- Time derivative `Z'(t) = D²N(φ_{T-t}(γ(t)))(Dφ_{T-t}(γ(t)) v)` of
`t ↦ DN(φ_{T-t}(γ(t)))` along a curve solving `γ' = N(γ) + v`. -/
noncomputable def HopfieldNetwork.forwardDriftZDeriv (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  net.driftSecondDeriv (net.flow (T - t) (γ t)) (fderiv ℝ (net.flow (T - t)) (γ t) v)
theorem HopfieldNetwork.forwardDriftZDeriv_def (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) : net.forwardDriftZDeriv T γ v t =
      net.driftSecondDeriv (net.flow (T - t) (γ t)) (fderiv ℝ (net.flow (T - t)) (γ t) v) := by
  rfl
@[simp] theorem HopfieldNetwork.forwardDriftZDeriv_apply (T : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : net.forwardDriftZDeriv T γ v t w =
      net.driftSecondDeriv (net.flow (T - t) (γ t)) (fderiv ℝ (net.flow (T - t)) (γ t) v) w := by
  rfl
@[simp] theorem HopfieldNetwork.forwardDriftZDeriv_zero_dir (T : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : net.forwardDriftZDeriv T γ 0 t = 0 := by
  simp [forwardDriftZDeriv_def]

/-- Time derivative `∑_{j < n} Z(t)^j ∘ Z'(t) ∘ Z(t)^{n-1-j}` of `t ↦ Z(t)^n`. -/
noncomputable def HopfieldNetwork.forwardPowerZDeriv (n : ℕ) (T : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ Finset.range n, (fderiv ℝ net.drift (net.flow (T - t) (γ t)) ^ j).comp
    ((net.forwardDriftZDeriv T γ v t).comp
      (fderiv ℝ net.drift (net.flow (T - t) (γ t)) ^ (n - 1 - j)))
theorem HopfieldNetwork.forwardPowerZDeriv_def (n : ℕ) (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) : net.forwardPowerZDeriv n T γ v t =
      ∑ j ∈ Finset.range n, (fderiv ℝ net.drift (net.flow (T - t) (γ t)) ^ j).comp
        ((net.forwardDriftZDeriv T γ v t).comp
          (fderiv ℝ net.drift (net.flow (T - t) (γ t)) ^ (n - 1 - j))) := by rfl
@[simp] theorem HopfieldNetwork.forwardPowerZDeriv_zero (T : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    net.forwardPowerZDeriv 0 T γ v t = 0 := by simp [forwardPowerZDeriv_def]
@[simp] theorem HopfieldNetwork.forwardPowerZDeriv_zero_dir (n : ℕ) (T : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : net.forwardPowerZDeriv n T γ 0 t = 0 := by
  simp [forwardPowerZDeriv_def]

private noncomputable def forwardKappaTailOn (t₀ a T : ℝ)
    (curve : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑' m : ℕ, ∫ t in a..T, ((t - t₀) ^ (m + 2) / ((m + 2).factorial : ℝ)) •
    ((net.forwardPowerZDeriv (m + 1) T curve v t).comp (fderiv ℝ (net.flow (T - t)) (curve t)))

private noncomputable def forwardEtaTailOn (t₀ a T : ℝ)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑' m : ℕ, ∫ t in a..T, ((t - t₀) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
    ((fderiv ℝ net.drift (net.flow (T - t) (curve t)) ^ m).comp
      (net.flowSecondDeriv (T - t) (curve t) (curveDeriv t)))

/-- Generalized `κ`-remainder operator (`eq:kappa_u`) on `[a, T]` with base point `T`. -/
noncomputable def HopfieldNetwork.forwardKappaOn (a T : ℝ) (curve : ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  forwardKappaTailOn net T a T curve v
theorem HopfieldNetwork.forwardKappaOn_def (a T : ℝ) (curve : ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) : net.forwardKappaOn a T curve v = ∑' m : ℕ, ∫ t in a..T,
      ((t - T) ^ (m + 2) / ((m + 2).factorial : ℝ)) •
        ((net.forwardPowerZDeriv (m + 1) T curve v t).comp
          (fderiv ℝ (net.flow (T - t)) (curve t))) := by rfl
@[simp] theorem HopfieldNetwork.forwardKappaOn_self (T : ℝ)
    (curve : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    net.forwardKappaOn T T curve v = 0 := by simp [forwardKappaOn_def]

/-- Generalized `η`-remainder operator (`eq:eta_u`) on `[a, T]` with base point `T`. -/
noncomputable def HopfieldNetwork.forwardEtaOn (a T : ℝ)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  forwardEtaTailOn net T a T curve curveDeriv
theorem HopfieldNetwork.forwardEtaOn_def (a T : ℝ)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) : net.forwardEtaOn a T curve curveDeriv =
      ∑' m : ℕ, ∫ t in a..T, ((t - T) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
        ((fderiv ℝ net.drift (net.flow (T - t) (curve t)) ^ m).comp
          (net.flowSecondDeriv (T - t) (curve t) (curveDeriv t))) := by rfl
@[simp] theorem HopfieldNetwork.forwardEtaOn_self (T : ℝ)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) :
    net.forwardEtaOn T T curve curveDeriv = 0 := by simp [forwardEtaOn_def]

/-- Combined generalized forward remainder operator `φ_on = κ_on + η_on` on `[a, T]`. -/
noncomputable def HopfieldNetwork.forwardVarphiOn (a T : ℝ)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  net.forwardKappaOn a T curve v + net.forwardEtaOn a T curve curveDeriv
theorem HopfieldNetwork.forwardVarphiOn_def (a T : ℝ)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    net.forwardVarphiOn a T curve curveDeriv v =
      net.forwardKappaOn a T curve v + net.forwardEtaOn a T curve curveDeriv := by rfl
@[simp] theorem HopfieldNetwork.forwardVarphiOn_apply (a T : ℝ)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (v w : EuclideanSpace ℝ (Fin d)) :
    net.forwardVarphiOn a T curve curveDeriv v w =
      net.forwardKappaOn a T curve v w + net.forwardEtaOn a T curve curveDeriv w := by rfl
@[simp] theorem HopfieldNetwork.forwardVarphiOn_self (T : ℝ)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    net.forwardVarphiOn T T curve curveDeriv v = 0 := by simp [forwardVarphiOn_def]

/-- Constant-input forward remainder operator `κ_u(T)` (`eq:kappa_u`). -/
noncomputable def HopfieldNetwork.forwardKappa (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  net.forwardKappaOn 0 T (fun t ↦ net.stateSol u t x₀) (inputOp net.B u)
theorem HopfieldNetwork.forwardKappa_def (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : net.forwardKappa u T x₀ =
      net.forwardKappaOn 0 T (fun t ↦ net.stateSol u t x₀) (inputOp net.B u) := by rfl
@[simp] theorem HopfieldNetwork.forwardKappa_zero (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) : net.forwardKappa u 0 x₀ = 0 := by simp [forwardKappa_def]

/-- Constant-input forward remainder operator `η_u(T)` (`eq:eta_u`). -/
noncomputable def HopfieldNetwork.forwardEta (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  net.forwardEtaOn 0 T (fun t ↦ net.stateSol u t x₀)
    (fun t ↦ net.drift (net.stateSol u t x₀) + inputOp net.B u)
theorem HopfieldNetwork.forwardEta_def (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : net.forwardEta u T x₀ =
      net.forwardEtaOn 0 T (fun t ↦ net.stateSol u t x₀)
        (fun t ↦ net.drift (net.stateSol u t x₀) + inputOp net.B u) := by rfl
@[simp] theorem HopfieldNetwork.forwardEta_zero (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) : net.forwardEta u 0 x₀ = 0 := by simp [forwardEta_def]

/-- Combined constant-input forward remainder operator `φ_u(T) = κ_u(T) + η_u(T)`
(`pro:smooth and Lipschitz activation function 1`). -/
noncomputable def HopfieldNetwork.forwardVarphi (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  net.forwardKappa u T x₀ + net.forwardEta u T x₀
theorem HopfieldNetwork.forwardVarphi_def (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.forwardVarphi u T x₀ = net.forwardKappa u T x₀ + net.forwardEta u T x₀ := by rfl
@[simp] theorem HopfieldNetwork.forwardVarphi_apply (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ w : EuclideanSpace ℝ (Fin d)) :
    net.forwardVarphi u T x₀ w = net.forwardKappa u T x₀ w + net.forwardEta u T x₀ w := by rfl
@[simp] theorem HopfieldNetwork.forwardVarphi_zero (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) : net.forwardVarphi u 0 x₀ = 0 := by simp [forwardVarphi_def]
theorem HopfieldNetwork.forwardVarphi_eq_forwardVarphiOn (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.forwardVarphi u T x₀ = net.forwardVarphiOn 0 T (fun t ↦ net.stateSol u t x₀)
      (fun t ↦ net.drift (net.stateSol u t x₀) + inputOp net.B u) (inputOp net.B u) := by rfl

/-- Step-control forward remainder operator `κ_u(τ, T)` over `[T - τ, T]`
(`thm:forward implicit nominal-state synthesis step function`). -/
noncomputable def HopfieldNetwork.forwardStepKappa (τ T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  net.forwardKappaOn (T - τ) T (net.stepStateSol τ T x₀ u) (inputOp net.B u)
theorem HopfieldNetwork.forwardStepKappa_def (τ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) : net.forwardStepKappa τ T x₀ u =
      net.forwardKappaOn (T - τ) T (net.stepStateSol τ T x₀ u) (inputOp net.B u) := by rfl
@[simp] theorem HopfieldNetwork.forwardStepKappa_zero (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    net.forwardStepKappa 0 T x₀ u = 0 := by simp [forwardStepKappa_def]

/-- Step-control forward remainder operator `η_u(τ, T)` over `[T - τ, T]`
(`thm:forward implicit nominal-state synthesis step function`). -/
noncomputable def HopfieldNetwork.forwardStepEta (τ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  net.forwardEtaOn (T - τ) T (net.stepStateSol τ T x₀ u)
    (fun t ↦ net.drift (net.stepStateSol τ T x₀ u t) + inputOp net.B u)
theorem HopfieldNetwork.forwardStepEta_def (τ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) :
    net.forwardStepEta τ T x₀ u = net.forwardEtaOn (T - τ) T (net.stepStateSol τ T x₀ u)
      (fun t ↦ net.drift (net.stepStateSol τ T x₀ u t) + inputOp net.B u) := by rfl
@[simp] theorem HopfieldNetwork.forwardStepEta_zero (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    net.forwardStepEta 0 T x₀ u = 0 := by simp [forwardStepEta_def]

/-- Combined step-control forward remainder operator `φ_u(τ, T) = κ_u(τ, T) + η_u(τ, T)`
(`thm:forward implicit nominal-state synthesis step function`). -/
noncomputable def HopfieldNetwork.forwardStepVarphi (τ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  net.forwardStepKappa τ T x₀ u + net.forwardStepEta τ T x₀ u
theorem HopfieldNetwork.forwardStepVarphi_def (τ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) : net.forwardStepVarphi τ T x₀ u =
      net.forwardStepKappa τ T x₀ u + net.forwardStepEta τ T x₀ u := by rfl
@[simp] theorem HopfieldNetwork.forwardStepVarphi_apply (τ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) (w : EuclideanSpace ℝ (Fin d)) :
    net.forwardStepVarphi τ T x₀ u w =
      net.forwardStepKappa τ T x₀ u w + net.forwardStepEta τ T x₀ u w := by rfl
@[simp] theorem HopfieldNetwork.forwardStepVarphi_zero (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    net.forwardStepVarphi 0 T x₀ u = 0 := by simp [forwardStepVarphi_def]

end ForwardExpansionOperators

section SummabilityAndBounds

variable {d k : ℕ} (net : HopfieldNetwork d k)

private lemma norm_clm_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} {c : ℝ} (hc : 0 ≤ c) (hA : ‖A‖ ≤ c) (n : ℕ) : ‖A ^ n‖ ≤ c ^ n := by
  induction n with
  | zero => simpa [ContinuousLinearMap.one_def] using ContinuousLinearMap.norm_id_le (𝕜 := ℝ)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih hA (norm_nonneg _) (pow_nonneg hc n))

private lemma dist_mem_uIcc_le {t₀ a T t : ℝ} (ht₀ : t₀ ∈ uIcc a T) (ht : t ∈ uIoc a T) :
    |t - t₀| ≤ |T - a| := by
  rcases le_total a T with h | h <;> have hu : t ∈ uIcc a T := Ioc_subset_Icc_self ht
  · rw [uIcc_of_le h] at ht₀ hu; rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_le.mpr ⟨by linarith [hu.1, ht₀.2], by linarith [hu.2, ht₀.1]⟩
  · rw [uIcc_of_ge h] at ht₀ hu; rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact abs_le.mpr ⟨by linarith [hu.1, ht₀.2], by linarith [hu.2, ht₀.1]⟩

private lemma abs_sub_le_of_mem_uIoc {a T t : ℝ} (ht : t ∈ uIoc a T) : |T - t| ≤ |T - a| :=
  abs_sub_comm T t ▸ dist_mem_uIcc_le right_mem_uIcc ht

private lemma abs_sub_div_fact_le {t₀ a T t : ℝ} (ht₀ : t₀ ∈ uIcc a T) (ht : t ∈ uIoc a T)
    (k : ℕ) : |(t - t₀) ^ k / (k.factorial : ℝ)| ≤ |T - a| ^ k / (k.factorial : ℝ) := by
  rw [abs_div, abs_pow, abs_of_pos (a := (k.factorial : ℝ)) (Nat.cast_pos.mpr k.factorial_pos)]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (dist_mem_uIcc_le ht₀ ht) k) (Nat.cast_nonneg _)

private lemma norm_fderiv_flow_sub_le [NeZero d] {a T t : ℝ} (ht : t ∈ uIoc a T)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (net.flow (T - t)) x‖ ≤ Real.exp (net.driftLipschitzConst * |T - a|) :=
  (net.norm_fderiv_flow_le (T - t) x).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_uIoc ht) net.driftLipschitzConst_pos.le))

private lemma norm_tsum_exp_dom_le {F : Type*} [NormedAddCommGroup F]
    {f : ℕ → F} {K c : ℝ} (hbd : ∀ m, ‖f m‖ ≤ K * (c ^ m / (m.factorial : ℝ))) :
    ‖∑' m, f m‖ ≤ K * Real.exp c :=
  tsum_of_norm_bounded (by simpa [Real.exp_eq_exp_ℝ] using
    (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) c).mul_left K) hbd

private lemma summable_exp_dom {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {f : ℕ → F} {K c : ℝ} (hbd : ∀ m, ‖f m‖ ≤ K * (c ^ m / (m.factorial : ℝ))) : Summable f :=
  ((NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) c).summable.mul_left K).of_norm_bounded hbd

private lemma succ_div_factorial_add_two_le (m : ℕ) :
    ((m + 1 : ℝ) / ((m + 2).factorial : ℝ)) ≤ ((m.factorial : ℝ))⁻¹ := by
  have : ((m + 2).factorial : ℝ) = (m + 2 : ℝ) * (m + 1 : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [this, show (m + 1 : ℝ) / ((m + 2 : ℝ) * (m + 1 : ℝ) * (m.factorial : ℝ)) =
    ((m + 2 : ℝ) * (m.factorial : ℝ))⁻¹ by field_simp]
  exact inv_anti₀ (by positivity) (le_mul_of_one_le_left (by positivity) (by norm_cast; omega))

private lemma norm_forwardPowerZDeriv_le_of_mem [NeZero d] (n : ℕ) {a T t : ℝ}
    (ht : t ∈ uIoc a T) (curve : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    ‖net.forwardPowerZDeriv n T curve v t‖ ≤ (n : ℝ) * net.driftLipschitzConst ^ (n - 1) *
      (net.secondDerivBound * Real.exp (net.driftLipschitzConst * |T - a|) * ‖v‖) := by
  have hΛ := net.driftLipschitzConst_pos.le
  have hZ := net.norm_fderiv_drift_le (net.flow (T - t) (curve t))
  let M := net.secondDerivBound * Real.exp (net.driftLipschitzConst * |T - a|) * ‖v‖
  have hM0 : 0 ≤ M := by have := net.secondDerivBound_nonneg; positivity
  have hZ' : ‖net.forwardDriftZDeriv T curve v t‖ ≤ M := by
    rw [forwardDriftZDeriv_def]; exact ((net.driftSecondDeriv _).le_opNorm _).trans ((mul_le_mul
      (net.norm_driftSecondDeriv_le _)
      (((fderiv ℝ (net.flow (T - t)) (curve t)).le_opNorm v).trans (mul_le_mul_of_nonneg_right
        (norm_fderiv_flow_sub_le net ht _) (norm_nonneg _)))
      (norm_nonneg _) net.secondDerivBound_nonneg).trans_eq (by ring))
  rw [forwardPowerZDeriv_def]; refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
    net.driftLipschitzConst ^ (n - 1) * M) fun j hj ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring))
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (norm_clm_pow_le hΛ hZ j)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hZ'
      (norm_clm_pow_le hΛ hZ (n - 1 - j)) (norm_nonneg _) hM0))
    (norm_nonneg _) (pow_nonneg hΛ j)).trans_eq (by
      rw [mul_comm M, ← mul_assoc, ← pow_add,
        show j + (n - 1 - j) = n - 1 by have := Finset.mem_range.mp hj; omega]))

private lemma norm_forwardKappaTailTerm_le [NeZero d] {t₀ a T : ℝ} (ht₀ : t₀ ∈ uIcc a T)
    (curve : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    ‖∫ t in a..T, ((t - t₀) ^ (m + 2) / ((m + 2).factorial : ℝ)) •
        ((net.forwardPowerZDeriv (m + 1) T curve v t).comp
          (fderiv ℝ (net.flow (T - t)) (curve t)))‖ ≤ (net.secondDerivBound * ‖v‖ * |T - a| ^ 3 *
      Real.exp (2 * net.driftLipschitzConst * |T - a|)) *
        ((net.driftLipschitzConst * |T - a|) ^ m / (m.factorial : ℝ)) := by
  let Λ := net.driftLipschitzConst; let Λ₁ := net.secondDerivBound; let r := |T - a|
  have hΛ := net.driftLipschitzConst_pos.le; have hΛ₁ := net.secondDerivBound_nonneg
  let C := (r ^ (m + 2) / ((m + 2).factorial : ℝ)) *
    ((m + 1 : ℝ) * Λ ^ m * (Λ₁ * Real.exp (Λ * r) * ‖v‖) * Real.exp (Λ * r))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun t ht ↦ ?_).trans ?_
  · have hP := norm_forwardPowerZDeriv_le_of_mem net (m + 1) ht curve v
    simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right] at hP
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_sub_div_fact_le ht₀ ht (m + 2)) ((ContinuousLinearMap.opNorm_comp_le _
      _).trans (mul_le_mul hP (norm_fderiv_flow_sub_le net ht _) (norm_nonneg _) (by positivity)))
      (norm_nonneg _) (by positivity)
  · rw [show C * r = (Λ₁ * ‖v‖ * r ^ 3 * Real.exp (2 * Λ * r)) *
        (((m + 1 : ℝ) / ((m + 2).factorial : ℝ)) * (Λ * r) ^ m) by
      dsimp only [C]; rw [show 2 * Λ * r = Λ * r + Λ * r by ring, Real.exp_add, mul_pow,
        pow_add _ m 2]; ring]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (succ_div_factorial_add_two_le m)
      (by positivity)).trans_eq (by ring)) (by positivity)

private lemma norm_forwardEtaTailTerm_le [NeZero d] {t₀ a T M : ℝ} (ht₀ : t₀ ∈ uIcc a T)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d))
    (hM : ∀ t ∈ uIoc a T, ‖curveDeriv t‖ ≤ M) (m : ℕ) :
    ‖∫ t in a..T, ((t - t₀) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
        ((fderiv ℝ net.drift (net.flow (T - t) (curve t)) ^ m).comp
          (net.flowSecondDeriv (T - t) (curve t) (curveDeriv t)))‖ ≤
      (net.secondDerivBound * max M 0 * |T - a| ^ 3 *
          Real.exp (2 * net.driftLipschitzConst * |T - a|)) *
        ((net.driftLipschitzConst * |T - a|) ^ m / (m.factorial : ℝ)) := by
  let Λ := net.driftLipschitzConst; let Λ₁ := net.secondDerivBound; let r := |T - a|
  have hΛ := net.driftLipschitzConst_pos.le; have hΛ₁ := net.secondDerivBound_nonneg
  let C := (r ^ (m + 1) / ((m + 1).factorial : ℝ)) *
    (Λ ^ m * (Λ₁ * r * Real.exp (2 * Λ * r) * max M 0))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun t ht ↦ ?_).trans ?_
  · have hD2 : ‖net.flowSecondDeriv (T - t) (curve t)‖ ≤ Λ₁ * r * Real.exp (2 * Λ * r) :=
      (net.norm_flowSecondDeriv_le_abs (T - t) (curve t)).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_uIoc ht) hΛ₁) (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_uIoc ht) (mul_nonneg zero_le_two hΛ)))
        (Real.exp_nonneg _) (mul_nonneg hΛ₁ (abs_nonneg _)))
    have hD2v := ((net.flowSecondDeriv _ _).le_opNorm _).trans
      (mul_le_mul hD2 ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _) (by positivity))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_sub_div_fact_le ht₀ ht (m + 1)) ((ContinuousLinearMap.opNorm_comp_le _ _
      ).trans (mul_le_mul (norm_clm_pow_le hΛ (net.norm_fderiv_drift_le _) m) hD2v (norm_nonneg _)
      (pow_nonneg hΛ m))) (norm_nonneg _) (by positivity)
  · rw [show C * r = (Λ₁ * max M 0 * r ^ 3 * Real.exp (2 * Λ * r)) *
        ((((m + 1).factorial : ℝ))⁻¹ * (Λ * r) ^ m) by
      dsimp only [C]; rw [mul_pow, pow_succ _ m]; ring]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (inv_anti₀
      (Nat.cast_pos.mpr m.factorial_pos) (Nat.cast_le.mpr (Nat.factorial_le m.le_succ)))
      (by positivity)).trans_eq (by ring)) (by positivity)

private lemma integral_fin_zero_eq_zero {a T : ℝ}
    (f : ℝ → EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0)) :
    ∫ t in a..T, f t = 0 := Subsingleton.elim _ _

private lemma summable_forwardKappaTailOn {t₀ a T : ℝ} (ht₀ : t₀ ∈ uIcc a T)
    (curve : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    Summable fun m : ℕ ↦ ∫ t in a..T, ((t - t₀) ^ (m + 2) / ((m + 2).factorial : ℝ)) •
      ((net.forwardPowerZDeriv (m + 1) T curve v t).comp
        (fderiv ℝ (net.flow (T - t)) (curve t))) := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact summable_zero.of_norm_bounded fun _ ↦ by simp [integral_fin_zero_eq_zero]
  · exact have : NeZero d := ⟨hd⟩; summable_exp_dom (norm_forwardKappaTailTerm_le net ht₀ curve v)

private lemma summable_forwardEtaTailOn_of_norm_le {t₀ a T M : ℝ} (ht₀ : t₀ ∈ uIcc a T)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (hM : ∀ t ∈ uIoc a T, ‖curveDeriv t‖ ≤ M) :
    Summable fun m : ℕ ↦ ∫ t in a..T, ((t - t₀) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
      ((fderiv ℝ net.drift (net.flow (T - t) (curve t)) ^ m).comp
        (net.flowSecondDeriv (T - t) (curve t) (curveDeriv t))) := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact summable_zero.of_norm_bounded fun _ ↦ by simp [integral_fin_zero_eq_zero]
  · exact have : NeZero d := ⟨hd⟩
      summable_exp_dom (norm_forwardEtaTailTerm_le net ht₀ curve curveDeriv hM)

private lemma norm_tsum_exp_three {F : Type*} [NormedAddCommGroup F]
    {f : ℕ → F} {A Λ r : ℝ}
    (hbd : ∀ m, ‖f m‖ ≤ (A * Real.exp (2 * Λ * r)) * ((Λ * r) ^ m / (m.factorial : ℝ))) :
    ‖∑' m, f m‖ ≤ A * Real.exp (3 * Λ * r) :=
  (norm_tsum_exp_dom_le hbd).trans_eq
    (by rw [mul_assoc, ← Real.exp_add, show 2 * Λ * r + Λ * r = 3 * Λ * r by ring])

private lemma norm_forwardKappaTailOn_le [NeZero d] {t₀ a T : ℝ} (haT : a ≤ T)
    (ht₀ : t₀ ∈ Icc a T) (curve : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    ‖forwardKappaTailOn net t₀ a T curve v‖ ≤ net.secondDerivBound * ‖v‖ * (T - a) ^ 3 *
      Real.exp (3 * net.driftLipschitzConst * (T - a)) := by
  dsimp only [forwardKappaTailOn]; refine norm_tsum_exp_three fun m ↦ ?_
  have hterm := norm_forwardKappaTailTerm_le net ((uIcc_of_le haT).symm ▸ ht₀) curve v m
  rw [abs_of_nonneg (sub_nonneg.mpr haT)] at hterm; exact hterm

private lemma norm_forwardEtaTailOn_le [NeZero d] {t₀ a T M : ℝ} (haT : a ≤ T)
    (ht₀ : t₀ ∈ Icc a T) (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d))
    (hM : ∀ t ∈ Icc a T, ‖curveDeriv t‖ ≤ M) :
    ‖forwardEtaTailOn net t₀ a T curve curveDeriv‖ ≤ net.secondDerivBound * M * (T - a) ^ 3 *
      Real.exp (3 * net.driftLipschitzConst * (T - a)) := by
  have hM0 : 0 ≤ M := (norm_nonneg (curveDeriv a)).trans (hM a ⟨le_rfl, haT⟩)
  dsimp only [forwardEtaTailOn]; refine norm_tsum_exp_three fun m ↦ ?_
  simpa only [abs_of_nonneg (sub_nonneg.mpr haT), max_eq_left hM0] using
    norm_forwardEtaTailTerm_le net (M := M) ((uIcc_of_le haT).symm ▸ ht₀) curve curveDeriv
      (fun t ht ↦ hM t (Ioc_subset_Icc_self (uIoc_of_le haT ▸ ht))) m

/-- Summability of the generalized `κ`-series (`eq:kappa_u`) on `[a, T]`. -/
theorem HopfieldNetwork.summable_forwardKappaOn (a T : ℝ)
    (curve : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    Summable fun m : ℕ ↦ ∫ t in a..T, ((t - T) ^ (m + 2) / ((m + 2).factorial : ℝ)) •
      ((net.forwardPowerZDeriv (m + 1) T curve v t).comp
        (fderiv ℝ (net.flow (T - t)) (curve t))) :=
  summable_forwardKappaTailOn net right_mem_uIcc curve v

/-- Equivalent `if n = 0 then 0 else ...` indexing (`∑_{n=1}^∞`) for `forwardKappaOn`. -/
theorem HopfieldNetwork.forwardKappaOn_eq_tsum_ite (a T : ℝ)
    (curve : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    net.forwardKappaOn a T curve v = ∑' n : ℕ, if n = 0 then 0 else
      ∫ t in a..T, ((t - T) ^ (n + 1) / ((n + 1).factorial : ℝ)) •
        ((net.forwardPowerZDeriv n T curve v t).comp
          (fderiv ℝ (net.flow (T - t)) (curve t))) := by
  have hsum : Summable fun n : ℕ ↦ if n = 0 then (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] _) else
      ∫ t in a..T, ((t - T) ^ (n + 1) / ((n + 1).factorial : ℝ)) •
        ((net.forwardPowerZDeriv n T curve v t).comp (fderiv ℝ (net.flow (T - t)) (curve t))) :=
    (summable_nat_add_iff 1).mp (by simpa using net.summable_forwardKappaOn a T curve v)
  rw [hsum.tsum_eq_zero_add, forwardKappaOn_def]; simp

/-- Summability of `forwardEtaOn` under a uniform bound on `curveDeriv`. -/
theorem HopfieldNetwork.summable_forwardEtaOn_of_norm_le {a T M : ℝ}
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (hM : ∀ t ∈ uIoc a T, ‖curveDeriv t‖ ≤ M) :
    Summable fun m : ℕ ↦ ∫ t in a..T, ((t - T) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
      ((fderiv ℝ net.drift (net.flow (T - t) (curve t)) ^ m).comp
        (net.flowSecondDeriv (T - t) (curve t) (curveDeriv t))) :=
  summable_forwardEtaTailOn_of_norm_le net right_mem_uIcc curve curveDeriv hM

/-- Summability of `forwardEtaOn` when `curveDeriv` is continuous on `uIcc a T`. -/
theorem HopfieldNetwork.summable_forwardEtaOn {a T : ℝ}
    {curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn curveDeriv (uIcc a T)) :
    Summable fun m : ℕ ↦ ∫ t in a..T, ((t - T) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
      ((fderiv ℝ net.drift (net.flow (T - t) (curve t)) ^ m).comp
        (net.flowSecondDeriv (T - t) (curve t) (curveDeriv t))) :=
  net.summable_forwardEtaOn_of_norm_le curve curveDeriv fun t ht ↦ le_csSup
    (isCompact_uIcc.image_of_continuousOn hcont.norm).bddAbove ⟨t, Ioc_subset_Icc_self ht, rfl⟩

/-- Summability of the constant-input series `forwardKappa`. -/
theorem HopfieldNetwork.summable_forwardKappa (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Summable fun m : ℕ ↦ ∫ t in (0 : ℝ)..T, ((t - T) ^ (m + 2) / ((m + 2).factorial : ℝ)) •
      ((net.forwardPowerZDeriv (m + 1) T (fun s ↦ net.stateSol u s x₀)
          (inputOp net.B u) t).comp (fderiv ℝ (net.flow (T - t)) (net.stateSol u t x₀))) :=
  net.summable_forwardKappaOn 0 T _ _

/-- Summability of the constant-input series `forwardEta`. -/
theorem HopfieldNetwork.summable_forwardEta (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Summable fun m : ℕ ↦ ∫ t in (0 : ℝ)..T, ((t - T) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
      ((fderiv ℝ net.drift (net.flow (T - t) (net.stateSol u t x₀)) ^ m).comp
        (net.flowSecondDeriv (T - t) (net.stateSol u t x₀)
          (net.drift (net.stateSol u t x₀) + inputOp net.B u))) :=
  net.summable_forwardEtaOn
    ((net.lipschitzWith_drift_base.continuous.comp (net.continuous_stateSol u x₀)).add
      continuous_const).continuousOn

/-- Uniform `O((T - a)³)` operator-norm bound on `forwardKappaOn`. -/
theorem HopfieldNetwork.norm_forwardKappaOn_le [NeZero d] {a T : ℝ} (haT : a ≤ T)
    (curve : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    ‖net.forwardKappaOn a T curve v‖ ≤ net.secondDerivBound * ‖v‖ * (T - a) ^ 3 *
      Real.exp (3 * net.driftLipschitzConst * (T - a)) :=
  norm_forwardKappaTailOn_le net haT ⟨haT, le_rfl⟩ curve v

/-- Uniform `O((T - a)³)` operator-norm bound on `forwardEtaOn`. -/
theorem HopfieldNetwork.norm_forwardEtaOn_le [NeZero d] {a T M : ℝ} (haT : a ≤ T)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (hM : ∀ t ∈ Icc a T, ‖curveDeriv t‖ ≤ M) :
    ‖net.forwardEtaOn a T curve curveDeriv‖ ≤ net.secondDerivBound * M * (T - a) ^ 3 *
      Real.exp (3 * net.driftLipschitzConst * (T - a)) :=
  norm_forwardEtaTailOn_le net haT ⟨haT, le_rfl⟩ curve curveDeriv hM

/-- Uniform `O((T - a)³)` operator-norm bound on `forwardVarphiOn`. -/
theorem HopfieldNetwork.norm_forwardVarphiOn_le [NeZero d] {a T M : ℝ} (haT : a ≤ T)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d))
    (hM : ∀ t ∈ Icc a T, ‖curveDeriv t‖ ≤ M) :
    ‖net.forwardVarphiOn a T curve curveDeriv v‖ ≤ net.secondDerivBound * (‖v‖ + M) *
      (T - a) ^ 3 * Real.exp (3 * net.driftLipschitzConst * (T - a)) := by
  rw [forwardVarphiOn_def]
  exact (norm_add_le _ _).trans ((add_le_add (net.norm_forwardKappaOn_le haT curve v)
    (net.norm_forwardEtaOn_le haT curve curveDeriv hM)).trans_eq (by ring))

/-- Dissipative exponential bound on the velocity `x'(t) = N(x(t)) + B u` for `0 ≤ t`. -/
theorem HopfieldNetwork.norm_stateSol_deriv_le [NeZero d]
    (u : EuclideanSpace ℝ (Fin k)) (x₀ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    ‖net.drift (net.stateSol u t x₀) + inputOp net.B u‖ ≤ Real.exp (-net.dissipativityGap * t) *
        (net.driftLipschitzConst * ‖x₀‖ + ‖inputOp net.B u‖) := by
  let z := fun s ↦ net.drift (net.stateSol u s x₀) + inputOp net.B u
  let A := fun s ↦ fderiv ℝ net.drift (net.stateSol u s x₀)
  have hz_c : Continuous z := (net.lipschitzWith_drift_base.continuous.comp
    (net.continuous_stateSol u x₀)).add continuous_const
  have hA_c : Continuous A := net.continuous_fderiv_drift.comp (net.continuous_stateSol u x₀)
  have hz_int : ∀ r ∈ uIcc (0 : ℝ) t, z r = z 0 + ∫ s in (0 : ℝ)..r, A s (z s) := fun r _ ↦
    eq_add_of_sub_eq' (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := z) (fun s _ ↦
      (((net.differentiable_drift _).hasFDerivAt.comp_hasDerivAt s
        (net.hasDerivAt_stateSol u x₀ s)).add_const _).congr_deriv rfl)
      ((hA_c.clm_apply hz_c).intervalIntegrable 0 r)).symm
  have hprop := ODE.eq_l1LinearPropagator_apply hA_c.aestronglyMeasurable
    hA_c.norm.continuousOn.integrableOn_uIcc hz_c.continuousOn hz_int
  have hlog_int : IntervalIntegrable (fun s ↦ (A s).logNorm) volume 0 t :=
    (ContinuousLinearMap.continuous_logNorm.comp hA_c).intervalIntegrable 0 t
  have hnorm_prop : ‖ODE.l1LinearPropagator A t 0‖ ≤ Real.exp (-net.dissipativityGap * t) :=
    (ODE.norm_l1LinearPropagator_le_exp_logNorm ht hA_c.aestronglyMeasurable
      hA_c.norm.continuousOn.integrableOn_Icc).trans (Real.exp_le_exp.mpr <| by
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
        intervalIntegral.integral_mono_on ht hlog_int (intervalIntegrable_const (μ := volume))
          fun s _ ↦ net.logNorm_fderiv_drift_le (net.stateSol u s x₀))
  have hz0 : ‖z 0‖ ≤ net.driftLipschitzConst * ‖x₀‖ + ‖inputOp net.B u‖ := by
    have hlip := net.lipschitzWith_drift.dist_le_mul x₀ 0
    rw [net.drift_zero, dist_zero_right, dist_zero_right,
      Real.coe_toNNReal _ net.driftLipschitzConst_pos.le] at hlip
    simpa [z] using (norm_add_le _ _).trans (add_le_add hlip le_rfl)
  change ‖z t‖ ≤ _; rw [hprop]; exact ((ODE.l1LinearPropagator A t 0).le_opNorm _).trans
    (mul_le_mul hnorm_prop hz0 (norm_nonneg _) (Real.exp_nonneg _))

/-- Uniform `O(1)` bound on `x'(t)` on `[0, T]` with exponent `net.driftLipschitzConst * T`. -/
theorem HopfieldNetwork.norm_stateSol_deriv_le_exp [NeZero d]
    (u : EuclideanSpace ℝ (Fin k)) (x₀ : EuclideanSpace ℝ (Fin d)) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖net.drift (net.stateSol u t x₀) + inputOp net.B u‖ ≤
      (net.driftLipschitzConst * ‖x₀‖ + ‖inputOp net.B u‖) *
        Real.exp (net.driftLipschitzConst * T) := by
  rw [mul_comm (_ * ‖x₀‖ + _)]
  exact (net.norm_stateSol_deriv_le u x₀ ht.1).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right
      net.neg_dissipativityGap_le_driftLipschitzConst ht.1).trans
      (mul_le_mul_of_nonneg_left ht.2 net.driftLipschitzConst_pos.le)))
    (add_nonneg (mul_nonneg net.driftLipschitzConst_pos.le (norm_nonneg _)) (norm_nonneg _)))

/-- `O(T³)` operator-norm bound on `forwardKappa`. -/
theorem HopfieldNetwork.norm_forwardKappa_le [NeZero d] (u : EuclideanSpace ℝ (Fin k))
    {T : ℝ} (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ‖net.forwardKappa u T x₀‖ ≤ net.secondDerivBound * ‖inputOp net.B u‖ * T ^ 3 *
      Real.exp (3 * net.driftLipschitzConst * T) := by
  simpa [forwardKappa_def] using net.norm_forwardKappaOn_le hT (fun t ↦ net.stateSol u t x₀) _

/-- `O(T³)` operator-norm bound on `forwardEta`. -/
theorem HopfieldNetwork.norm_forwardEta_le [NeZero d] (u : EuclideanSpace ℝ (Fin k))
    {T : ℝ} (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) : ‖net.forwardEta u T x₀‖ ≤
      net.secondDerivBound * (net.driftLipschitzConst * ‖x₀‖ + ‖inputOp net.B u‖) *
        T ^ 3 * Real.exp (4 * net.driftLipschitzConst * T) := by
  have hbd := net.norm_forwardEtaOn_le hT (fun t ↦ net.stateSol u t x₀)
    (fun t ↦ net.drift (net.stateSol u t x₀) + inputOp net.B u)
    fun t ht ↦ net.norm_stateSol_deriv_le_exp u x₀ ht; rw [← forwardEta_def, sub_zero] at hbd
  exact hbd.trans_eq (by rw [show 4 * net.driftLipschitzConst * T =
    net.driftLipschitzConst * T + 3 * net.driftLipschitzConst * T by ring, Real.exp_add]; ring)

/-- `O(T³)` operator-norm bound on `forwardVarphi`. -/
theorem HopfieldNetwork.norm_forwardVarphi_le [NeZero d] (u : EuclideanSpace ℝ (Fin k))
    {T : ℝ} (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) : ‖net.forwardVarphi u T x₀‖ ≤
      net.secondDerivBound * (net.driftLipschitzConst * ‖x₀‖ + 2 * ‖inputOp net.B u‖) *
        T ^ 3 * Real.exp (4 * net.driftLipschitzConst * T) := by
  have hK4 : ‖net.forwardKappa u T x₀‖ ≤ net.secondDerivBound * ‖inputOp net.B u‖ * T ^ 3 *
      Real.exp (4 * net.driftLipschitzConst * T) :=
    (net.norm_forwardKappa_le u hT x₀).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [net.driftLipschitzConst_pos.le]))
      (mul_nonneg (mul_nonneg net.secondDerivBound_nonneg (norm_nonneg _)) (pow_nonneg hT 3)))
  rw [forwardVarphi_def]
  exact (norm_add_le _ _).trans ((add_le_add hK4 (net.norm_forwardEta_le u hT x₀)).trans_eq
    (by ring))

private lemma integral_sub_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {τ T : ℝ} (hτ : 0 ≤ τ) (g h : ℝ → F) (hg : ∀ s ∈ Ioc 0 τ, g (s + (T - τ)) = h s) :
    ∫ t in (T - τ)..T, g t = ∫ s in (0 : ℝ)..τ, h s := by
  have hshift := intervalIntegral.integral_comp_add_right g (a := 0) (b := τ) (T - τ)
  simp only [zero_add, add_sub_cancel] at hshift; rw [← hshift]
  exact intervalIntegral.integral_congr_ae
    (Filter.Eventually.of_forall fun s hs ↦ hg s (uIoc_of_le hτ ▸ hs))

/-- Shift identity linking `forwardStepKappa` on `[T - τ, T]` to `forwardKappa` on `[0, τ]`
from `net.flow (T - τ) x₀`. -/
theorem HopfieldNetwork.forwardStepKappa_eq_forwardKappa_flow {τ T : ℝ} (hτ : 0 ≤ τ)
    (hτT : τ ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    net.forwardStepKappa τ T x₀ u = net.forwardKappa u τ (net.flow (T - τ) x₀) := by
  rw [forwardStepKappa_def, forwardKappaOn_def, forwardKappa_def, forwardKappaOn_def]
  refine tsum_congr fun m ↦ integral_sub_shift hτ _ _ fun s hs ↦ ?_
  have hsol : net.stepStateSol τ T x₀ u (s + (T - τ)) = net.stateSol u s (net.flow (T - τ) x₀) :=
    by rw [net.stepStateSol_of_gt hτT x₀ u (by linarith [hs.1]), add_sub_cancel_right]
  simp only [forwardPowerZDeriv_def, forwardDriftZDeriv_def,
    show s + (T - τ) - T = s - τ by ring, show T - (s + (T - τ)) = τ - s by ring, hsol]

/-- Shift identity linking `forwardStepEta` on `[T - τ, T]` to `forwardEta` on `[0, τ]`
from `net.flow (T - τ) x₀`. -/
theorem HopfieldNetwork.forwardStepEta_eq_forwardEta_flow {τ T : ℝ} (hτ : 0 ≤ τ)
    (hτT : τ ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    net.forwardStepEta τ T x₀ u = net.forwardEta u τ (net.flow (T - τ) x₀) := by
  rw [forwardStepEta_def, forwardEtaOn_def, forwardEta_def, forwardEtaOn_def]
  refine tsum_congr fun m ↦ integral_sub_shift hτ _ _ fun s hs ↦ ?_
  rw [show s + (T - τ) - T = s - τ by ring, show T - (s + (T - τ)) = τ - s by ring,
    net.stepStateSol_of_gt hτT x₀ u (by linarith [hs.1]), add_sub_cancel_right]

/-- Shift identity linking `forwardStepVarphi` on `[T - τ, T]` to `forwardVarphi` on `[0, τ]`
from `net.flow (T - τ) x₀`. -/
theorem HopfieldNetwork.forwardStepVarphi_eq_forwardVarphi_flow {τ T : ℝ} (hτ : 0 ≤ τ)
    (hτT : τ ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    net.forwardStepVarphi τ T x₀ u = net.forwardVarphi u τ (net.flow (T - τ) x₀) := by
  rw [forwardStepVarphi_def, forwardVarphi_def,
    net.forwardStepKappa_eq_forwardKappa_flow hτ hτT,
    net.forwardStepEta_eq_forwardEta_flow hτ hτT]

/-- Summability of the step-control series `forwardStepKappa`. -/
theorem HopfieldNetwork.summable_forwardStepKappa (τ T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    Summable fun m : ℕ ↦ ∫ t in (T - τ)..T, ((t - T) ^ (m + 2) / ((m + 2).factorial : ℝ)) •
      ((net.forwardPowerZDeriv (m + 1) T (net.stepStateSol τ T x₀ u) (inputOp net.B u) t).comp
        (fderiv ℝ (net.flow (T - t)) (net.stepStateSol τ T x₀ u t))) :=
  net.summable_forwardKappaOn (T - τ) T _ _

/-- Summability of the step-control series `forwardStepEta`. -/
theorem HopfieldNetwork.summable_forwardStepEta (τ T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    Summable fun m : ℕ ↦ ∫ t in (T - τ)..T, ((t - T) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
      ((fderiv ℝ net.drift (net.flow (T - t) (net.stepStateSol τ T x₀ u t)) ^ m).comp
        (net.flowSecondDeriv (T - t) (net.stepStateSol τ T x₀ u t)
          (net.drift (net.stepStateSol τ T x₀ u t) + inputOp net.B u))) :=
  net.summable_forwardEtaOn
    ((net.lipschitzWith_drift_base.continuous.comp (net.continuous_stepStateSol τ T x₀ u)).add
      continuous_const).continuousOn

/-- `O(τ³)` operator-norm bound on `forwardStepKappa`. -/
theorem HopfieldNetwork.norm_forwardStepKappa_le [NeZero d] {τ T : ℝ} (hτ : 0 ≤ τ)
    (hτT : τ ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    ‖net.forwardStepKappa τ T x₀ u‖ ≤ net.secondDerivBound * ‖inputOp net.B u‖ * τ ^ 3 *
      Real.exp (3 * net.driftLipschitzConst * τ) :=
  net.forwardStepKappa_eq_forwardKappa_flow hτ hτT x₀ u ▸
    net.norm_forwardKappa_le u hτ (net.flow (T - τ) x₀)

/-- `O(τ³)` operator-norm bound on `forwardStepEta`. -/
theorem HopfieldNetwork.norm_forwardStepEta_le [NeZero d] {τ T : ℝ} (hτ : 0 ≤ τ)
    (hτT : τ ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    ‖net.forwardStepEta τ T x₀ u‖ ≤
      net.secondDerivBound * (net.driftLipschitzConst * ‖net.flow (T - τ) x₀‖ +
        ‖inputOp net.B u‖) * τ ^ 3 * Real.exp (4 * net.driftLipschitzConst * τ) :=
  net.forwardStepEta_eq_forwardEta_flow hτ hτT x₀ u ▸
    net.norm_forwardEta_le u hτ (net.flow (T - τ) x₀)

/-- `O(τ³)` operator-norm bound on `forwardStepVarphi`. -/
theorem HopfieldNetwork.norm_forwardStepVarphi_le [NeZero d] {τ T : ℝ} (hτ : 0 ≤ τ)
    (hτT : τ ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    ‖net.forwardStepVarphi τ T x₀ u‖ ≤
      net.secondDerivBound * (net.driftLipschitzConst * ‖net.flow (T - τ) x₀‖ +
        2 * ‖inputOp net.B u‖) * τ ^ 3 * Real.exp (4 * net.driftLipschitzConst * τ) :=
  net.forwardStepVarphi_eq_forwardVarphi_flow hτ hτT x₀ u ▸
    net.norm_forwardVarphi_le u hτ (net.flow (T - τ) x₀)

end SummabilityAndBounds

section ForwardIBPAndExpansion

variable {d k : ℕ} (net : HopfieldNetwork d k)

/-- Time derivative of `s ↦ DN(φ_{T-s}(γ(s)))` when `γ'(t) = N(γ(t)) + v`. -/
theorem HopfieldNetwork.hasDerivAt_fderiv_drift_flow_comp {T t : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hγ : HasDerivAt γ (net.drift (γ t) + v) t) :
    HasDerivAt (fun s ↦ fderiv ℝ net.drift (net.flow (T - s) (γ s)))
      (net.forwardDriftZDeriv T γ v t) t :=
  ((net.hasFDerivAt_fderiv_drift _).comp_hasDerivAt t
    ((net.hasDerivAt_flow_comp ((hasDerivAt_id t).const_sub T) hγ).congr_deriv
      (by simp only [id_eq, neg_one_smul, map_add, net.fderiv_flow_drift]; abel))).congr_deriv
    (net.forwardDriftZDeriv_def T γ v t).symm

/-- Time derivative of `s ↦ DN(φ_{T-s}(γ(s)))^n` when `γ'(t) = N(γ(t)) + v`. -/
theorem HopfieldNetwork.hasDerivAt_pow_fderiv_drift_flow_comp (n : ℕ) {T t : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hγ : HasDerivAt γ (net.drift (γ t) + v) t) :
    HasDerivAt (fun s ↦ fderiv ℝ net.drift (net.flow (T - s) (γ s)) ^ n)
      (net.forwardPowerZDeriv n T γ v t) t := by
  let Z := fun s ↦ fderiv ℝ net.drift (net.flow (T - s) (γ s))
  have hZ := net.hasDerivAt_fderiv_drift_flow_comp (T := T) hγ; induction n with
  | zero => simpa [forwardPowerZDeriv_zero] using hasDerivAt_const t (1 : _ →L[ℝ] _)
  | succ n ihn =>
    rw [show (fun s ↦ Z s ^ (n + 1)) = fun s ↦ Z s ^ n * Z s from funext fun _ ↦ pow_succ _ n]
    refine (ihn.mul hZ).congr_deriv ?_
    rw [net.forwardPowerZDeriv_def (n + 1), Finset.sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
      net.forwardPowerZDeriv_def n, Finset.sum_mul]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_) rfl
    rw [show n - j = (n - 1 - j) + 1 by have := Finset.mem_range.mp hj; omega,
      pow_succ, ContinuousLinearMap.mul_def]; rfl

/-- Explicit `deriv` formula `deriv (fun s ↦ DN(φ_{T-s}(γ(s)))^n) t = forwardPowerZDeriv ...`. -/
theorem HopfieldNetwork.deriv_pow_fderiv_drift_flow_comp (n : ℕ) {T t : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hγ : HasDerivAt γ (net.drift (γ t) + v) t) :
    deriv (fun s ↦ fderiv ℝ net.drift (net.flow (T - s) (γ s)) ^ n) t =
      net.forwardPowerZDeriv n T γ v t := (net.hasDerivAt_pow_fderiv_drift_flow_comp n hγ).deriv

private lemma continuousOn_flow_pair {a T : ℝ} {curve : ℝ → EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn curve (Icc a T)) : ContinuousOn (fun t ↦ (T - t, curve t)) (Icc a T) :=
  (continuousOn_const.sub continuousOn_id).prodMk hcont

private lemma continuousOn_fderiv_flow_curve {a T : ℝ}
    {curve : ℝ → EuclideanSpace ℝ (Fin d)} (hcont : ContinuousOn curve (Icc a T)) :
    ContinuousOn (fun t ↦ fderiv ℝ (net.flow (T - t)) (curve t)) (Icc a T) :=
  net.continuous_uncurry_fderiv_flow.comp_continuousOn (continuousOn_flow_pair hcont)

private lemma continuousOn_forwardPowerZDeriv (n : ℕ) {a T : ℝ}
    {curve : ℝ → EuclideanSpace ℝ (Fin d)} (v : EuclideanSpace ℝ (Fin d))
    (hcont : ContinuousOn curve (Icc a T)) :
    ContinuousOn (net.forwardPowerZDeriv n T curve v) (Icc a T) := by
  have hflow := net.contDiff_flow_uncurry.continuous.comp_continuousOn
    (continuousOn_flow_pair hcont)
  have hZ := net.continuous_fderiv_drift.comp_continuousOn hflow
  have hZ' : ContinuousOn (net.forwardDriftZDeriv T curve v) (Icc a T) :=
    (net.continuous_driftSecondDeriv.comp_continuousOn hflow).clm_apply
      ((continuousOn_fderiv_flow_curve net hcont).clm_apply continuousOn_const)
  change ContinuousOn (fun t ↦ net.forwardPowerZDeriv n T curve v t) (Icc a T)
  simp_rw [fun t ↦ net.forwardPowerZDeriv_def n T curve v t]
  exact continuousOn_finsetSum _ fun j _ ↦ (hZ.pow j).clm_comp (hZ'.clm_comp (hZ.pow _))

private lemma ibp_step_tail {t₀ a T : ℝ} (haT : a ≤ T) {curve : ℝ → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} (hcont : ContinuousOn curve (Icc a T))
    (hderiv : ∀ t ∈ Ioo a T, HasDerivAt curve (net.drift (curve t) + v) t) (n : ℕ) :
    let Q := fun t ↦ fderiv ℝ (net.flow (T - t)) (curve t)
    let Z := fun t ↦ fderiv ℝ net.drift (net.flow (T - t) (curve t))
    let R := fun t ↦ net.flowSecondDeriv (T - t) (curve t) (net.drift (curve t) + v)
    (∫ t in a..T, ((t - t₀) ^ n / (n.factorial : ℝ)) • (Z t ^ n * Q t)) =
      ((T - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ)) • (Z T ^ n * Q T) -
        ((a - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ)) • (Z a ^ n * Q a) +
        (∫ t in a..T, ((t - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ)) • (Z t ^ (n + 1) * Q t)) -
        (∫ t in a..T, ((t - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ)) •
          ((net.forwardPowerZDeriv n T curve v t).comp (Q t))) -
        (∫ t in a..T, ((t - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ)) •
          ((Z t ^ n).comp (R t))) := by
  intro Q Z R; let u := fun t : ℝ ↦ (t - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ)
  let u' := fun t : ℝ ↦ (t - t₀) ^ n / (n.factorial : ℝ); let F := fun t ↦ Z t ^ n * Q t
  let F' := fun t ↦ (net.forwardPowerZDeriv n T curve v t).comp (Q t) - Z t ^ (n + 1) * Q t +
    (Z t ^ n).comp (R t)
  have hu_c : Continuous u := ((continuous_id.sub continuous_const).pow (n + 1)).div_const _
  have hQ_c := continuousOn_fderiv_flow_curve net hcont
  have hZ_c : ContinuousOn Z (Icc a T) := net.continuous_fderiv_drift.comp_continuousOn
    (net.contDiff_flow_uncurry.continuous.comp_continuousOn (continuousOn_flow_pair hcont))
  have hP_c := continuousOn_forwardPowerZDeriv net n v hcont
  have hR_c : ContinuousOn R (Icc a T) :=
    (net.continuous_flowSecondDeriv_uncurry.comp_continuousOn
      (continuousOn_flow_pair hcont)).clm_apply
      ((net.lipschitzWith_drift_base.continuous.comp_continuousOn hcont).add continuousOn_const)
  have hu_d : ∀ t ∈ Ioo (min a T) (max a T), HasDerivAt u (u' t) t := fun t _ ↦ by
    refine (((hasDerivAt_id t).sub_const t₀).pow (n + 1) |>.div_const _).congr_deriv ?_
    simp only [u', Nat.add_sub_cancel, id_eq, Nat.factorial_succ n, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, mul_one]; rw [mul_div_mul_left _ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
  have hF_d : ∀ t ∈ Ioo (min a T) (max a T), HasDerivAt F (F' t) t := fun t ht ↦ by
    have hγ := hderiv t (by rwa [min_eq_left haT, max_eq_right haT] at ht)
    have hQ_d : HasDerivAt Q (-(Z t * Q t) + R t) t :=
      (net.hasDerivAt_fderiv_flow_comp ((hasDerivAt_id t).const_sub T) hγ).congr_deriv
        (by simp [Z, Q, R, ContinuousLinearMap.mul_def])
    refine ((net.hasDerivAt_pow_fderiv_drift_flow_comp n hγ).mul hQ_d).congr_deriv ?_
    change net.forwardPowerZDeriv n T curve v t * Q t + Z t ^ n * (-(Z t * Q t) + R t) = F' t
    rw [mul_add, mul_neg, ← mul_assoc, ← pow_succ]
    simp only [F', ContinuousLinearMap.mul_def]; abel
  have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (uIcc_of_le haT ▸ hu_c.continuousOn) (uIcc_of_le haT ▸ (hZ_c.pow n).mul hQ_c) hu_d hF_d
    (((continuous_id.sub continuous_const).pow n).div_const _ |>.intervalIntegrable a T)
    ((((hP_c.clm_comp hQ_c).sub ((hZ_c.pow (n + 1)).mul hQ_c)).add
      ((hZ_c.pow n).clm_comp hR_c)).intervalIntegrable_of_Icc haT)
  have hI1 : IntervalIntegrable (fun t ↦ u t • ((net.forwardPowerZDeriv n T curve v t).comp
      (Q t))) volume a T :=
    (hu_c.continuousOn.smul (hP_c.clm_comp hQ_c)).intervalIntegrable_of_Icc haT
  have hI2 : IntervalIntegrable (fun t ↦ u t • (Z t ^ (n + 1) * Q t)) volume a T :=
    (hu_c.continuousOn.smul ((hZ_c.pow (n + 1)).mul hQ_c)).intervalIntegrable_of_Icc haT
  have hI3 : IntervalIntegrable (fun t ↦ u t • ((Z t ^ n).comp (R t))) volume a T :=
    (hu_c.continuousOn.smul ((hZ_c.pow n).clm_comp hR_c)).intervalIntegrable_of_Icc haT
  rw [show (∫ t in a..T, u' t • F t) = u T • F T - u a • F a - ∫ t in a..T, u t • F' t by
    rw [hibp]; abel]; simp_rw [F', smul_add, smul_sub]
  rw [intervalIntegral.integral_add (hI1.sub hI2) hI3, intervalIntegral.integral_sub hI1 hI2]
  dsimp only [u', F]; abel

private lemma integral_fderiv_flow_tail_partial {t₀ a T : ℝ} (haT : a ≤ T)
    {curve : ℝ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn curve (Icc a T))
    (hderiv : ∀ t ∈ Ioo a T, HasDerivAt curve (net.drift (curve t) + v) t) (N : ℕ) :
    let Q := fun t ↦ fderiv ℝ (net.flow (T - t)) (curve t)
    let Z := fun t ↦ fderiv ℝ net.drift (net.flow (T - t) (curve t))
    let R := fun t ↦ net.flowSecondDeriv (T - t) (curve t) (net.drift (curve t) + v)
    (∫ t in a..T, Q t) =
      (∑ n ∈ Finset.range N, (((T - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ)) • (Z T ^ n * Q T) -
        ((a - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ)) • (Z a ^ n * Q a))) -
        (∑ n ∈ Finset.range N, ∫ t in a..T, ((t - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ)) •
          ((net.forwardPowerZDeriv n T curve v t).comp (Q t))) -
        (∑ n ∈ Finset.range N, ∫ t in a..T, ((t - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ)) •
          ((Z t ^ n).comp (R t))) +
        (∫ t in a..T, ((t - t₀) ^ N / (N.factorial : ℝ)) • (Z t ^ N * Q t)) := by
  intro Q Z R; induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      ibp_step_tail net (t₀ := t₀) haT hcont hderiv N]; abel

private lemma tendsto_remainder_integral_zero {t₀ a T : ℝ} (haT : a ≤ T) (ht₀ : t₀ ∈ Icc a T)
    (curve : ℝ → EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun N : ℕ ↦ ∫ t in a..T, ((t - t₀) ^ N / (N.factorial : ℝ)) •
      (fderiv ℝ net.drift (net.flow (T - t) (curve t)) ^ N *
        fderiv ℝ (net.flow (T - t)) (curve t))) atTop (𝓝 0) := by
  rcases eq_or_ne d 0 with rfl | hd; · simp [integral_fin_zero_eq_zero]
  · have : NeZero d := ⟨hd⟩; have hΛ := net.driftLipschitzConst_pos.le
    let Λ := net.driftLipschitzConst; let C := (T - a) * Real.exp (Λ * (T - a))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ ?_) (by simpa [C] using
        Tendsto.const_mul C (FloorSemiring.tendsto_pow_div_factorial_atTop (Λ * (T - a)))))
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (|T - a| ^ N /
      (N.factorial : ℝ)) * (Λ ^ N * Real.exp (Λ * |T - a|))) fun t ht ↦ ?_).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr haT), mul_pow]; ring)
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (abs_sub_div_fact_le ((uIcc_of_le
      haT).symm ▸ ht₀) ht N) ((norm_mul_le _ _).trans (mul_le_mul (norm_clm_pow_le hΛ
      (net.norm_fderiv_drift_le _) N) (norm_fderiv_flow_sub_le net ht (curve t)) (norm_nonneg _)
      (pow_nonneg hΛ N))) (norm_nonneg _) (by positivity)

private lemma summable_boundary_term (s : ℝ)
    (A B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Summable fun n : ℕ ↦ (s ^ (n + 1) / ((n + 1).factorial : ℝ)) • (A ^ n * B) := by
  refine summable_exp_dom (K := |s| * ‖B‖) (c := ‖A‖ * |s|) fun n ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_pos (a := ((n + 1).factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  refine (mul_le_mul (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
    (Nat.cast_pos.mpr n.factorial_pos) (Nat.cast_le.mpr (Nat.factorial_le n.le_succ)))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_clm_pow_le (norm_nonneg _) le_rfl n) (norm_nonneg _)))
    (norm_nonneg _) (by positivity)).trans_eq (by rw [mul_pow, pow_succ]; ring)

private lemma integral_fderiv_flow_tail_expansion {t₀ a T : ℝ} (haT : a ≤ T)
    (ht₀ : t₀ ∈ Icc a T) {curve : ℝ → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} (hcont : ContinuousOn curve (Icc a T))
    (hderiv : ∀ t ∈ Ioo a T, HasDerivAt curve (net.drift (curve t) + v) t) :
    let Q := fun t ↦ fderiv ℝ (net.flow (T - t)) (curve t)
    let Z := fun t ↦ fderiv ℝ net.drift (net.flow (T - t) (curve t))
    (∫ t in a..T, Q t) =
      (∑' n : ℕ, ((T - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ)) • (Z T ^ n * Q T)) -
        (∑' n : ℕ, ((a - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ)) • (Z a ^ n * Q a)) -
        forwardKappaTailOn net t₀ a T curve v -
        forwardEtaTailOn net t₀ a T curve (fun t ↦ net.drift (curve t) + v) := by
  intro Q Z; have ht₀_u : t₀ ∈ uIcc a T := (uIcc_of_le haT).symm ▸ ht₀
  have hsumT := summable_boundary_term (T - t₀) (Z T) (Q T)
  have hsumA := summable_boundary_term (a - t₀) (Z a) (Q a)
  have hsumK : Summable fun n : ℕ ↦ ∫ t in a..T, ((t - t₀) ^ (n + 1) /
      ((n + 1).factorial : ℝ)) • ((net.forwardPowerZDeriv n T curve v t).comp (Q t)) :=
    (summable_nat_add_iff 1).mp (summable_forwardKappaTailOn net ht₀_u curve v)
  have hder_c : ContinuousOn (fun t ↦ net.drift (curve t) + v) (uIcc a T) := uIcc_of_le haT ▸
    (net.lipschitzWith_drift_base.continuous.comp_continuousOn hcont).add continuousOn_const
  have hsumE := summable_forwardEtaTailOn_of_norm_le net ht₀_u curve _ fun t ht ↦ le_csSup
    (isCompact_uIcc.image_of_continuousOn hder_c.norm).bddAbove ⟨t, Ioc_subset_Icc_self ht, rfl⟩
  have hK_tsum : (∑' n : ℕ, ∫ t in a..T, ((t - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ)) •
      ((net.forwardPowerZDeriv n T curve v t).comp (Q t))) =
      forwardKappaTailOn net t₀ a T curve v := by
    rw [hsumK.tsum_eq_zero_add]; simp [forwardKappaTailOn, forwardPowerZDeriv_zero, Q]
  have htendB := (hsumT.sub hsumA).hasSum.tendsto_sum_nat; rw [hsumT.tsum_sub hsumA] at htendB
  have htendE : Tendsto _ atTop (𝓝 (forwardEtaTailOn net t₀ a T curve
      (fun t ↦ net.drift (curve t) + v))) := hsumE.hasSum.tendsto_sum_nat
  have hconst : Tendsto (fun _ : ℕ ↦ ∫ t in a..T, Q t) atTop (𝓝 _) := tendsto_const_nhds
  rw [show (fun _ : ℕ ↦ ∫ t in a..T, Q t) = _ from
    funext (integral_fderiv_flow_tail_partial net haT hcont hderiv)] at hconst
  simpa only [sub_zero, add_zero] using tendsto_nhds_unique hconst
    (((htendB.sub (hK_tsum ▸ hsumK.hasSum.tendsto_sum_nat)).sub htendE).add
      (tendsto_remainder_integral_zero net haT ht₀ curve))

private lemma tsum_oneSubExpNegDivSelf_comp (s : ℝ)
    (Z Q : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (∑' n : ℕ, ((-1 : ℝ) ^ n * s ^ (n + 1) / ((n + 1).factorial : ℝ)) • ((Z ^ n).comp Q)) =
      (s • oneSubExpNegDivSelf ℝ (s • Z)).comp Q := by
  let L := s • (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).flip Q
  rw [oneSubExpNegDivSelf_eq_tsum, show (s • ∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ •
    (-(s • Z)) ^ n).comp Q = L (∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ • (-(s • Z)) ^ n) from rfl,
    (summable_oneSubExpNegDivSelf (s • Z)).map_tsum L L.continuous]; refine tsum_congr fun n ↦ ?_
  rw [← neg_smul, smul_pow, show (-s) ^ n = (-1 : ℝ) ^ n * s ^ n by rw [← neg_one_mul, mul_pow]]
  simp only [L, smul_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    smul_smul, ContinuousLinearMap.smul_comp]; congr 1; rw [pow_succ]; ring

private lemma apply_tsum_clm {f : ℕ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hf : Summable f) (v : EuclideanSpace ℝ (Fin d)) : (∑' n : ℕ, f n) v = ∑' n : ℕ, f n v :=
  hf.map_tsum (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v)
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v).continuous

private lemma stateSol_eq_flow_add_integral_fderiv (u : EuclideanSpace ℝ (Fin k))
    {T : ℝ} (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) : net.stateSol u T x₀ = net.flow T x₀ +
      (∫ t in (0 : ℝ)..T, fderiv ℝ (net.flow (T - t)) (net.stateSol u t x₀))
        (inputOp net.B u) := by
  have hint : IntervalIntegrable (fun t ↦ fderiv ℝ (net.flow (T - t)) (net.stateSol u t x₀))
      volume 0 T := (continuousOn_fderiv_flow_curve net
    (net.continuous_stateSol u x₀).continuousOn).intervalIntegrable_of_Icc hT
  have happ := ContinuousLinearMap.intervalIntegral_comp_comm
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (inputOp net.B u)) hint
  simp only [ContinuousLinearMap.apply_apply] at happ
  rw [net.stateSol_forward_representation_final u x₀ T, happ]

/-- Operator integral expansion (`tsum` form) on `[a, T]` for curves solving `γ' = N(γ) + v`. -/
theorem HopfieldNetwork.integral_fderiv_flow_eq_tsum_sub_forwardVarphiOn {a T : ℝ} (haT : a ≤ T)
    {curve : ℝ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn curve (Icc a T))
    (hderiv : ∀ t ∈ Ioo a T, HasDerivAt curve (net.drift (curve t) + v) t) :
    (∫ t in a..T, fderiv ℝ (net.flow (T - t)) (curve t)) =
      (∑' n : ℕ, ((-1 : ℝ) ^ n * (T - a) ^ (n + 1) / ((n + 1).factorial : ℝ)) •
        ((fderiv ℝ net.drift (net.flow (T - a) (curve a)) ^ n).comp
          (fderiv ℝ (net.flow (T - a)) (curve a)))) -
        net.forwardVarphiOn a T curve (fun t ↦ net.drift (curve t) + v) v := by
  have hexp := integral_fderiv_flow_tail_expansion net haT ⟨haT, le_rfl⟩ hcont hderiv
  dsimp only at hexp
  simp only [sub_self, zero_pow (Nat.succ_ne_zero _), zero_div, zero_smul, tsum_zero,
    zero_sub] at hexp
  rw [hexp, ← tsum_neg, sub_sub]; refine congrArg₂ (· - ·) (tsum_congr fun n ↦ ?_) rfl
  rw [← neg_smul, ContinuousLinearMap.mul_def, show -((a - T) ^ (n + 1) /
    ((n + 1).factorial : ℝ)) = (-1 : ℝ) ^ n * (T - a) ^ (n + 1) / ((n + 1).factorial : ℝ) by
    rw [← neg_div, show a - T = -(T - a) by ring, neg_pow, pow_succ]; ring]

/-- Compact `oneSubExpNegDivSelf` operator integral expansion on `[a, T]`. -/
theorem HopfieldNetwork.integral_fderiv_flow_eq_oneSubExpNegDivSelf_sub_forwardVarphiOn
    {a T : ℝ} (haT : a ≤ T) {curve : ℝ → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} (hcont : ContinuousOn curve (Icc a T))
    (hderiv : ∀ t ∈ Ioo a T, HasDerivAt curve (net.drift (curve t) + v) t) :
    (∫ t in a..T, fderiv ℝ (net.flow (T - t)) (curve t)) = ((T - a) • oneSubExpNegDivSelf ℝ
        ((T - a) • fderiv ℝ net.drift (net.flow (T - a) (curve a)))).comp
        (fderiv ℝ (net.flow (T - a)) (curve a)) -
      net.forwardVarphiOn a T curve (fun t ↦ net.drift (curve t) + v) v := by
  rw [net.integral_fderiv_flow_eq_tsum_sub_forwardVarphiOn haT hcont hderiv,
    tsum_oneSubExpNegDivSelf_comp]

/-- Compact `oneSubExpNegDivSelf` form of `stateSol_forward_expansion`. -/
theorem HopfieldNetwork.stateSol_forward_expansion_oneSubExpNegDivSelf
    (u : EuclideanSpace ℝ (Fin k)) {T : ℝ} (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.stateSol u T x₀ =
      ((T • oneSubExpNegDivSelf ℝ (T • fderiv ℝ net.drift (net.flow T x₀))).comp
          (fderiv ℝ (net.flow T) x₀)) (inputOp net.B u) +
        net.flow T x₀ - net.forwardVarphi u T x₀ (inputOp net.B u) := by
  have hexp := net.integral_fderiv_flow_eq_oneSubExpNegDivSelf_sub_forwardVarphiOn hT
    (net.continuous_stateSol u x₀).continuousOn (fun t _ ↦ net.hasDerivAt_stateSol u x₀ t)
  simp only [sub_zero, stateSol_zero_time, ← forwardVarphi_eq_forwardVarphiOn] at hexp
  rw [stateSol_eq_flow_add_integral_fderiv net u hT x₀, hexp, sub_apply]; abel

/-- Forward solution expansion (`pro:smooth and Lipschitz activation function 1`), `tsum` form. -/
theorem HopfieldNetwork.stateSol_forward_expansion (u : EuclideanSpace ℝ (Fin k))
    {T : ℝ} (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) : net.stateSol u T x₀ =
      (∑' n : ℕ, ((-1 : ℝ) ^ n * T ^ (n + 1) / ((n + 1).factorial : ℝ)) •
        ((fderiv ℝ net.drift (net.flow T x₀) ^ n).comp (fderiv ℝ (net.flow T) x₀))
          (inputOp net.B u)) + net.flow T x₀ - net.forwardVarphi u T x₀ (inputOp net.B u) := by
  let U := fderiv ℝ net.drift (net.flow T x₀); let Q := fderiv ℝ (net.flow T) x₀
  have hc := congrArg (fun L : _ →L[ℝ] _ ↦ L (inputOp net.B u))
    (tsum_oneSubExpNegDivSelf_comp T U Q)
  rw [apply_tsum_clm ((summable_boundary_term (-T) U Q).neg.congr fun n ↦ by
    rw [← neg_smul, ← neg_div, neg_pow, pow_succ]; congr 1; ring)] at hc
  simpa only [← hc, smul_apply, U, Q] using
    net.stateSol_forward_expansion_oneSubExpNegDivSelf u hT x₀

/-- Step-control forward expansion at `t = T` (`ss:proof of forward implicit nominal-state
synthesis step function`), compact `oneSubExpNegDivSelf` form (`0 ≤ τ ≤ T`). -/
theorem HopfieldNetwork.stepStateSol_forward_expansion {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) : net.stepStateSol τ T x₀ u T =
      ((τ • oneSubExpNegDivSelf ℝ (τ • fderiv ℝ net.drift (net.flow T x₀))).comp
          (fderiv ℝ (net.flow τ) (net.flow (T - τ) x₀))) (inputOp net.B u) +
        net.flow T x₀ - net.forwardStepVarphi τ T x₀ u (inputOp net.B u) := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · rw [net.stepStateSol_of_le hτT x₀ u (le_of_eq (sub_zero T).symm)]; simp
  · rw [net.stepStateSol_eq_stateSol_flow hτ_pos hτT,
      net.stateSol_forward_expansion_oneSubExpNegDivSelf u hτ (net.flow (T - τ) x₀),
      ← net.flow_add, add_sub_cancel, ← net.forwardStepVarphi_eq_forwardVarphi_flow hτ hτT]

end ForwardIBPAndExpansion

section ForwardSynthesisAndSolvability

variable {d k : ℕ} (net : HopfieldNetwork d k)

private lemma toEuclideanCLM_driftDerivMatrix (y : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (-net.decayMatrix + net.W * net.actDerivDiag y) =
      fderiv ℝ net.drift y := by
  rw [map_add, map_neg, map_mul, ContinuousLinearMap.mul_def, ← net.driftDeriv_def y,
    net.fderiv_drift y]

/-- Invertibility of `DN(y)` under `SpectralNonResonance (-D + W Df(y)) τ`. -/
theorem HopfieldNetwork.isUnit_fderiv_drift_of_spectralNonResonance {τ : ℝ}
    {y : EuclideanSpace ℝ (Fin d)}
    (hspec : SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag y) τ) :
    IsUnit (fderiv ℝ net.drift y) := by
  rw [← toEuclideanCLM_driftDerivMatrix, isUnit_toEuclideanCLM_iff]; exact hspec.isUnit

/-- Invertibility of `Id - exp (-τ DN(y))` under `SpectralNonResonance (-D + W Df(y)) τ`
for `τ ≠ 0`. -/
theorem HopfieldNetwork.isUnit_one_sub_exp_neg_fderiv_drift {τ : ℝ} (hτ : τ ≠ 0)
    {y : EuclideanSpace ℝ (Fin d)}
    (hspec : SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag y) τ) :
    IsUnit (1 - NormedSpace.exp (-(τ • fderiv ℝ net.drift y))) := by
  have hclm := (isUnit_toEuclideanCLM_iff _).mpr
    ((spectralNonResonance_iff_isUnit_one_sub_exp_neg_and _ hτ).mp hspec).2
  rwa [map_sub, map_one, ← neg_smul, Matrix.toEuclideanCLM_exp_smul,
    toEuclideanCLM_driftDerivMatrix, neg_smul] at hclm

/-- Invertibility of `exp (τ DN(y)) - Id` under `SpectralNonResonance (-D + W Df(y)) τ`
for `τ ≠ 0`. -/
theorem HopfieldNetwork.isUnit_exp_fderiv_drift_sub_one {τ : ℝ} (hτ : τ ≠ 0)
    {y : EuclideanSpace ℝ (Fin d)}
    (hspec : SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag y) τ) :
    IsUnit (NormedSpace.exp (τ • fderiv ℝ net.drift y) - 1) := by
  have hclm := (isUnit_toEuclideanCLM_iff _).mpr
    ((spectralNonResonance_iff_isUnit_exp_sub_one_and _ hτ).mp hspec).2
  rwa [map_sub, map_one, Matrix.toEuclideanCLM_exp_smul, toEuclideanCLM_driftDerivMatrix] at hclm

/-- Implicit forward synthesis operator
`A_{τ, y} = Dψ_τ(y) (Id - exp (-τ DN(y)))⁻¹ DN(y)` (`eq:matrix A_T(x^0)`). -/
noncomputable def HopfieldNetwork.forwardSynthOp (τ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (fderiv ℝ (net.invFlow τ) y).comp
    ((Ring.inverse (1 - NormedSpace.exp (-(τ • fderiv ℝ net.drift y)))).comp
      (fderiv ℝ net.drift y))
theorem HopfieldNetwork.forwardSynthOp_def (τ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    net.forwardSynthOp τ y = (fderiv ℝ (net.invFlow τ) y).comp
      ((Ring.inverse (1 - NormedSpace.exp (-(τ • fderiv ℝ net.drift y)))).comp
        (fderiv ℝ net.drift y)) := by rfl
@[simp] theorem HopfieldNetwork.forwardSynthOp_apply (τ : ℝ) (y v : EuclideanSpace ℝ (Fin d)) :
    net.forwardSynthOp τ y v = fderiv ℝ (net.invFlow τ) y
      ((Ring.inverse (1 - NormedSpace.exp (-(τ • fderiv ℝ net.drift y))))
        (fderiv ℝ net.drift y v)) := by rfl

/-- Invertibility of `net.forwardSynthOp τ y` under spectral non-resonance. -/
theorem HopfieldNetwork.isUnit_forwardSynthOp {τ : ℝ} (hτ : τ ≠ 0) {y : EuclideanSpace ℝ (Fin d)}
    (hspec : SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag y) τ) :
    IsUnit (net.forwardSynthOp τ y) := by
  have hinv : IsUnit (fderiv ℝ (net.invFlow τ) y) :=
    ⟨⟨fderiv ℝ (net.invFlow τ) y, fderiv ℝ (net.flow τ) (net.invFlow τ y),
      net.fderiv_invFlow_comp_fderiv_flow_self τ y,
      net.fderiv_flow_comp_fderiv_invFlow_self τ y⟩, rfl⟩
  have hE := net.isUnit_one_sub_exp_neg_fderiv_drift hτ hspec
  have hEinv : IsUnit (Ring.inverse (1 - NormedSpace.exp (-(τ • fderiv ℝ net.drift y)))) :=
    Ring.inverse_of_isUnit hE ▸ hE.unit⁻¹.isUnit
  rw [forwardSynthOp_def]
  exact hinv.mul (hEinv.mul (net.isUnit_fderiv_drift_of_spectralNonResonance hspec))

private lemma clm_mul_smul_oneSubExpNegDivSelf (s : ℝ)
    (U : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    U * (s • oneSubExpNegDivSelf ℝ (s • U)) = 1 - NormedSpace.exp (-(s • U)) := by
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    .restrictScalars ℚ ℝ _; rw [mul_smul_comm, ← smul_mul_assoc, mul_oneSubExpNegDivSelf]

private lemma forwardSynthOp_oneSubExp_comp {τ : ℝ} (hτ : τ ≠ 0) (z v : EuclideanSpace ℝ (Fin d))
    (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow τ z)) τ) :
    net.forwardSynthOp τ (net.flow τ z)
      (((τ • oneSubExpNegDivSelf ℝ (τ • fderiv ℝ net.drift (net.flow τ z))).comp
        (fderiv ℝ (net.flow τ) z)) v) = v := by
  let U := fderiv ℝ net.drift (net.flow τ z); let E := 1 - NormedSpace.exp (-(τ • U))
  rw [show net.forwardSynthOp τ (net.flow τ z) (((τ • oneSubExpNegDivSelf ℝ (τ • U)).comp
      (fderiv ℝ (net.flow τ) z)) v) = (fderiv ℝ (net.invFlow τ) (net.flow τ z) *
        ((Ring.inverse E * (U * (τ • oneSubExpNegDivSelf ℝ (τ • U)))) *
          fderiv ℝ (net.flow τ) z)) v by
      simp only [forwardSynthOp_def, U, E, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_apply],
    clm_mul_smul_oneSubExpNegDivSelf,
    Ring.inverse_mul_cancel E (net.isUnit_one_sub_exp_neg_fderiv_drift hτ hspec), one_mul]
  exact DFunLike.congr_fun (net.fderiv_invFlow_comp_fderiv_flow τ z) v

/-- Core algebraic identity for forward nominal-state synthesis. -/
theorem HopfieldNetwork.forwardSynthOp_stateSol_sub_flow (u : EuclideanSpace ℝ (Fin k))
    {T : ℝ} (hT : 0 < T) (x₀ : EuclideanSpace ℝ (Fin d)) (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T) :
    net.forwardSynthOp T (net.flow T x₀) (net.stateSol u T x₀ - net.flow T x₀) =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
          (net.forwardSynthOp T (net.flow T x₀)).comp (net.forwardVarphi u T x₀))
        (inputOp net.B u) := by
  rw [net.stateSol_forward_expansion_oneSubExpNegDivSelf u hT.le x₀, add_sub_right_comm,
    add_sub_cancel_right, map_sub, forwardSynthOp_oneSubExp_comp net hT.ne' x₀ _ hspec]
  simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]

/-- Implicit forward nominal-state synthesis (`thm:Forward nominal-state synthesis`):
`x(T) = x₁` iff `[Id - A_T(x₀) φ_u(T)] B u = A_T(x₀)(x₁ - φ_T(x₀))`. -/
theorem HopfieldNetwork.stateSol_eq_iff_forward_synthesis {T : ℝ} (hT : 0 < T)
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)} (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T)
    (u : EuclideanSpace ℝ (Fin k)) : net.stateSol u T x₀ = x₁ ↔
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
          (net.forwardSynthOp T (net.flow T x₀)).comp (net.forwardVarphi u T x₀))
        (inputOp net.B u) = net.forwardSynthOp T (net.flow T x₀) (x₁ - net.flow T x₀) := by
  have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp
    (net.isUnit_forwardSynthOp hT.ne' hspec)).1
  rw [← net.forwardSynthOp_stateSol_sub_flow u hT x₀ hspec]
  exact ⟨fun h ↦ by rw [h], fun h ↦ sub_left_inj.mp (hinj h)⟩

private lemma stepStateSol_forward_expansion_of_le {τ T : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) : net.stepStateSol τ T x₀ u T =
      ((τ • oneSubExpNegDivSelf ℝ (τ • fderiv ℝ net.drift (net.flow T x₀))).comp
          (fderiv ℝ (net.flow τ) (net.flow (T - τ) x₀))) (inputOp net.B u) +
        net.flow T x₀ - net.forwardStepVarphi τ T x₀ u (inputOp net.B u) := by
  have hint : IntervalIntegrable (fun t ↦ fderiv ℝ (net.flow (T - t))
      (net.stepStateSol τ T x₀ u t)) volume (T - τ) T := (continuousOn_fderiv_flow_curve net
    (net.continuous_stepStateSol τ T x₀ u).continuousOn).intervalIntegrable_of_Icc
      (sub_le_self T hτ.le)
  have happ := ContinuousLinearMap.intervalIntegral_comp_comm
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (inputOp net.B u)) hint
  have hexp := net.integral_fderiv_flow_eq_oneSubExpNegDivSelf_sub_forwardVarphiOn
    (v := inputOp net.B u) (sub_le_self T hτ.le)
    (net.continuous_stepStateSol τ T x₀ u).continuousOn fun t ht ↦
      (((net.hasDerivAt_stateSol u (net.flow (T - τ) x₀) (t - (T - τ))).scomp t
        ((hasDerivAt_id t).sub_const (T - τ))).congr_of_eventuallyEq (Filter.eventually_of_mem
          (Ioi_mem_nhds ht.1) fun s hs ↦ net.stepStateSol_of_gt hτT x₀ u hs)).congr_deriv
        (by simp [net.stepStateSol_of_gt hτT x₀ u ht.1])
  rw [sub_sub_cancel, net.stepStateSol_of_le hτT x₀ u le_rfl, ← net.flow_add, add_sub_cancel]
    at hexp
  change _ = ((τ • oneSubExpNegDivSelf ℝ (τ • fderiv ℝ net.drift (net.flow T x₀))).comp
      (fderiv ℝ (net.flow τ) (net.flow (T - τ) x₀))) - net.forwardStepVarphi τ T x₀ u at hexp
  simp only [ContinuousLinearMap.apply_apply] at happ
  rw [net.stepStateSol_forward_representation hτ hτT x₀ u, happ, hexp, sub_apply]; abel

/-- Implicit forward synthesis for two-piece step-function controls
(`thm:forward implicit nominal-state synthesis step function`):
`x_τ(T) = x₁` iff `[Id - A_{τ, T}(x₀) φ_u(τ, T)] B u = A_{τ, T}(x₀)(x₁ - φ_T(x₀))`. -/
theorem HopfieldNetwork.stepStateSol_eq_iff_forward_synthesis {τ T : ℝ} (hτ : 0 < τ)
    (hτT : τ ≤ T) {x₀ x₁ : EuclideanSpace ℝ (Fin d)} (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) τ)
    (u : EuclideanSpace ℝ (Fin k)) : net.stepStateSol τ T x₀ u T = x₁ ↔
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
          (net.forwardSynthOp τ (net.flow T x₀)).comp (net.forwardStepVarphi τ T x₀ u))
        (inputOp net.B u) = net.forwardSynthOp τ (net.flow T x₀) (x₁ - net.flow T x₀) := by
  have hflow : net.flow τ (net.flow (T - τ) x₀) = net.flow T x₀ := by
    rw [← net.flow_add, add_sub_cancel]
  have hcomp := forwardSynthOp_oneSubExp_comp net hτ.ne' (net.flow (T - τ) x₀)
    (inputOp net.B u) (hflow.symm ▸ hspec); rw [hflow] at hcomp
  have hA : net.forwardSynthOp τ (net.flow T x₀) (net.stepStateSol τ T x₀ u T - net.flow T x₀) =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
        (net.forwardSynthOp τ (net.flow T x₀)).comp (net.forwardStepVarphi τ T x₀ u))
        (inputOp net.B u) := by
    rw [stepStateSol_forward_expansion_of_le net hτ hτT x₀ u, add_sub_right_comm,
      add_sub_cancel_right, map_sub, hcomp]
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
  rw [← hA]; exact ⟨fun h ↦ by rw [h], fun h ↦ sub_left_inj.mp
    ((ContinuousLinearMap.isUnit_iff_bijective.mp (net.isUnit_forwardSynthOp hτ.ne' hspec)).1 h)⟩

/-- Explicit small-time forward synthesis right-hand side
`[exp (T U_T(x₀)) - Id]⁻¹ U_T(x₀) (x₁ - φ_T(x₀))`
(`eq:approximation of the forward nominal-state synthesis control`). -/
noncomputable def HopfieldNetwork.forwardExplicitRhs (T : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((Ring.inverse (NormedSpace.exp (T • fderiv ℝ net.drift (net.flow T x₀)) - 1)).comp
    (fderiv ℝ net.drift (net.flow T x₀))) (x₁ - net.flow T x₀)
theorem HopfieldNetwork.forwardExplicitRhs_def (T : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    net.forwardExplicitRhs T x₀ x₁ =
      ((Ring.inverse (NormedSpace.exp (T • fderiv ℝ net.drift (net.flow T x₀)) - 1)).comp
        (fderiv ℝ net.drift (net.flow T x₀))) (x₁ - net.flow T x₀) := by rfl

/-- Solvability of `B u = forwardExplicitRhs T x₀ x₁` is equivalent to membership in `Im B`
(`cor:necessary and sufficient cond for solvability nonlinear forward`). -/
theorem HopfieldNetwork.exists_inputOp_eq_forwardExplicitRhs_iff_mem_range (T : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    (∃ u : EuclideanSpace ℝ (Fin k), inputOp net.B u = net.forwardExplicitRhs T x₀ x₁) ↔
      net.forwardExplicitRhs T x₀ x₁ ∈ LinearMap.range (inputOp net.B).toLinearMap :=
  exists_inputOp_eq_iff_mem_range net.B (net.forwardExplicitRhs T x₀ x₁)

/-- Moore–Penrose pseudoinverse solvability equivalence for `forwardExplicitRhs`
(`cor:necessary and sufficient cond for solvability nonlinear forward`). -/
theorem HopfieldNetwork.mem_range_forwardExplicitRhs_iff_pinv (T : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    net.forwardExplicitRhs T x₀ x₁ ∈ LinearMap.range (inputOp net.B).toLinearMap ↔
      inputOp net.B (WithLp.toLp 2 (net.B.pinv *ᵥ (net.forwardExplicitRhs T x₀ x₁).ofLp)) =
        net.forwardExplicitRhs T x₀ x₁ :=
  mem_range_inputOp_iff_pinv net.B (net.forwardExplicitRhs T x₀ x₁)

/-- Least-norm optimality of `B† (forwardExplicitRhs T x₀ x₁)`. -/
theorem HopfieldNetwork.norm_pinv_le_of_inputOp_eq_forwardExplicitRhs {T : ℝ}
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin k)}
    (hu : inputOp net.B u = net.forwardExplicitRhs T x₀ x₁) :
    ‖WithLp.toLp 2 (net.B.pinv *ᵥ (net.forwardExplicitRhs T x₀ x₁).ofLp)‖ ≤ ‖u‖ :=
  norm_pinv_le_of_inputOp_eq hu

/-- Uniqueness of the least-norm solution `B† (forwardExplicitRhs T x₀ x₁)`. -/
theorem HopfieldNetwork.norm_pinv_eq_iff_of_inputOp_eq_forwardExplicitRhs {T : ℝ}
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin k)}
    (hu : inputOp net.B u = net.forwardExplicitRhs T x₀ x₁) :
    ‖u‖ = ‖WithLp.toLp 2 (net.B.pinv *ᵥ (net.forwardExplicitRhs T x₀ x₁).ofLp)‖ ↔
      u = WithLp.toLp 2 (net.B.pinv *ᵥ (net.forwardExplicitRhs T x₀ x₁).ofLp) :=
  norm_pinv_eq_iff_of_inputOp_eq hu

/-- Necessary and sufficient condition for solvability of the explicit forward synthesis equation
and uniqueness of the Moore–Penrose least-norm solution
(`cor:necessary and sufficient cond for solvability nonlinear forward`). -/
theorem HopfieldNetwork.leastNorm_forwardExplicit_control_solves_and_unique {T : ℝ} (hT : 0 < T)
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)} (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T) :
    IsUnit (NormedSpace.exp (T • fderiv ℝ net.drift (net.flow T x₀)) - 1) ∧
      ((∃ u : EuclideanSpace ℝ (Fin k), inputOp net.B u = net.forwardExplicitRhs T x₀ x₁) ↔
        net.forwardExplicitRhs T x₀ x₁ ∈ LinearMap.range (inputOp net.B).toLinearMap) ∧
      (net.forwardExplicitRhs T x₀ x₁ ∈ LinearMap.range (inputOp net.B).toLinearMap →
        let u₀ : EuclideanSpace ℝ (Fin k) :=
          WithLp.toLp 2 (net.B.pinv *ᵥ (net.forwardExplicitRhs T x₀ x₁).ofLp)
        inputOp net.B u₀ = net.forwardExplicitRhs T x₀ x₁ ∧
          ∀ u : EuclideanSpace ℝ (Fin k), inputOp net.B u = net.forwardExplicitRhs T x₀ x₁ →
            ‖u₀‖ ≤ ‖u‖ ∧ (‖u‖ = ‖u₀‖ ↔ u = u₀)) :=
  ⟨net.isUnit_exp_fderiv_drift_sub_one hT.ne' hspec,
    net.exists_inputOp_eq_forwardExplicitRhs_iff_mem_range T x₀ x₁,
    fun hrange ↦ ⟨(net.mem_range_forwardExplicitRhs_iff_pinv T x₀ x₁).mp hrange,
      fun _ hu ↦ ⟨norm_pinv_le_of_inputOp_eq hu, norm_pinv_eq_iff_of_inputOp_eq hu⟩⟩⟩

end ForwardSynthesisAndSolvability

section ForwardFinalStateSynthesis

variable {d k : ℕ} (net : HopfieldNetwork d k)

/-- Generalized `κ`-remainder operator on `[a, T]` with base point `a` (`Section 3.3(ii)`). -/
noncomputable def HopfieldNetwork.forwardFinalKappaOn (a T : ℝ)
    (curve : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  forwardKappaTailOn net a a T curve v
theorem HopfieldNetwork.forwardFinalKappaOn_def (a T : ℝ) (curve : ℝ → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) : net.forwardFinalKappaOn a T curve v = ∑' m : ℕ, ∫ t in a..T,
      ((t - a) ^ (m + 2) / ((m + 2).factorial : ℝ)) •
        ((net.forwardPowerZDeriv (m + 1) T curve v t).comp
          (fderiv ℝ (net.flow (T - t)) (curve t))) := by rfl
@[simp] theorem HopfieldNetwork.forwardFinalKappaOn_self (T : ℝ)
    (curve : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    net.forwardFinalKappaOn T T curve v = 0 := by simp [forwardFinalKappaOn_def]

/-- Generalized `η`-remainder operator on `[a, T]` with base point `a` (`Section 3.3(ii)`). -/
noncomputable def HopfieldNetwork.forwardFinalEtaOn (a T : ℝ)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  forwardEtaTailOn net a a T curve curveDeriv
theorem HopfieldNetwork.forwardFinalEtaOn_def (a T : ℝ)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) :
    net.forwardFinalEtaOn a T curve curveDeriv = ∑' m : ℕ, ∫ t in a..T,
      ((t - a) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
        ((fderiv ℝ net.drift (net.flow (T - t) (curve t)) ^ m).comp
          (net.flowSecondDeriv (T - t) (curve t) (curveDeriv t))) := by rfl
@[simp] theorem HopfieldNetwork.forwardFinalEtaOn_self (T : ℝ)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) :
    net.forwardFinalEtaOn T T curve curveDeriv = 0 := by simp [forwardFinalEtaOn_def]

/-- Combined forward final-state remainder operator on `[a, T]` (`Section 3.3(ii)`). -/
noncomputable def HopfieldNetwork.forwardFinalVarphiOn (a T : ℝ)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  net.forwardFinalKappaOn a T curve v + net.forwardFinalEtaOn a T curve curveDeriv
theorem HopfieldNetwork.forwardFinalVarphiOn_def (a T : ℝ)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    net.forwardFinalVarphiOn a T curve curveDeriv v =
      net.forwardFinalKappaOn a T curve v + net.forwardFinalEtaOn a T curve curveDeriv := by rfl
@[simp] theorem HopfieldNetwork.forwardFinalVarphiOn_apply (a T : ℝ)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (v w : EuclideanSpace ℝ (Fin d)) :
    net.forwardFinalVarphiOn a T curve curveDeriv v w = net.forwardFinalKappaOn a T curve v w +
      net.forwardFinalEtaOn a T curve curveDeriv w := by rfl
@[simp] theorem HopfieldNetwork.forwardFinalVarphiOn_self (T : ℝ)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    net.forwardFinalVarphiOn T T curve curveDeriv v = 0 := by simp [forwardFinalVarphiOn_def]

/-- Constant-input forward final-state `κ`-remainder over `[0, T]` (`Section 3.3(ii)`). -/
noncomputable def HopfieldNetwork.forwardFinalKappa (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  net.forwardFinalKappaOn 0 T (fun t ↦ net.stateSol u t x₀) (inputOp net.B u)
theorem HopfieldNetwork.forwardFinalKappa_def (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : net.forwardFinalKappa u T x₀ =
      net.forwardFinalKappaOn 0 T (fun t ↦ net.stateSol u t x₀) (inputOp net.B u) := by rfl
@[simp] theorem HopfieldNetwork.forwardFinalKappa_zero (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.forwardFinalKappa u 0 x₀ = 0 := by simp [forwardFinalKappa_def]

/-- Constant-input forward final-state `η`-remainder over `[0, T]` (`Section 3.3(ii)`). -/
noncomputable def HopfieldNetwork.forwardFinalEta (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  net.forwardFinalEtaOn 0 T (fun t ↦ net.stateSol u t x₀)
    (fun t ↦ net.drift (net.stateSol u t x₀) + inputOp net.B u)
theorem HopfieldNetwork.forwardFinalEta_def (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : net.forwardFinalEta u T x₀ =
      net.forwardFinalEtaOn 0 T (fun t ↦ net.stateSol u t x₀)
        (fun t ↦ net.drift (net.stateSol u t x₀) + inputOp net.B u) := by rfl
@[simp] theorem HopfieldNetwork.forwardFinalEta_zero (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.forwardFinalEta u 0 x₀ = 0 := by simp [forwardFinalEta_def]

/-- Combined constant-input forward final-state remainder operator (`Section 3.3(ii)`). -/
noncomputable def HopfieldNetwork.forwardFinalVarphi (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  net.forwardFinalKappa u T x₀ + net.forwardFinalEta u T x₀
theorem HopfieldNetwork.forwardFinalVarphi_def (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : net.forwardFinalVarphi u T x₀ =
      net.forwardFinalKappa u T x₀ + net.forwardFinalEta u T x₀ := by rfl
@[simp] theorem HopfieldNetwork.forwardFinalVarphi_apply (u : EuclideanSpace ℝ (Fin k)) (T : ℝ)
    (x₀ w : EuclideanSpace ℝ (Fin d)) : net.forwardFinalVarphi u T x₀ w =
      net.forwardFinalKappa u T x₀ w + net.forwardFinalEta u T x₀ w := by rfl
@[simp] theorem HopfieldNetwork.forwardFinalVarphi_zero (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.forwardFinalVarphi u 0 x₀ = 0 := by simp [forwardFinalVarphi_def]
theorem HopfieldNetwork.forwardFinalVarphi_eq_forwardFinalVarphiOn
    (u : EuclideanSpace ℝ (Fin k)) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.forwardFinalVarphi u T x₀ = net.forwardFinalVarphiOn 0 T (fun t ↦ net.stateSol u t x₀)
      (fun t ↦ net.drift (net.stateSol u t x₀) + inputOp net.B u) (inputOp net.B u) := by rfl

/-- Summability of `forwardFinalKappaOn`. -/
theorem HopfieldNetwork.summable_forwardFinalKappaOn (a T : ℝ)
    (curve : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    Summable fun m : ℕ ↦ ∫ t in a..T, ((t - a) ^ (m + 2) / ((m + 2).factorial : ℝ)) •
      ((net.forwardPowerZDeriv (m + 1) T curve v t).comp
        (fderiv ℝ (net.flow (T - t)) (curve t))) :=
  summable_forwardKappaTailOn net left_mem_uIcc curve v

/-- Summability of `forwardFinalEtaOn` when `curveDeriv` is continuous on `uIcc a T`. -/
theorem HopfieldNetwork.summable_forwardFinalEtaOn {a T : ℝ}
    {curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn curveDeriv (uIcc a T)) :
    Summable fun m : ℕ ↦ ∫ t in a..T, ((t - a) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
      ((fderiv ℝ net.drift (net.flow (T - t) (curve t)) ^ m).comp
        (net.flowSecondDeriv (T - t) (curve t) (curveDeriv t))) :=
  summable_forwardEtaTailOn_of_norm_le net left_mem_uIcc curve curveDeriv fun t ht ↦ le_csSup
    (isCompact_uIcc.image_of_continuousOn hcont.norm).bddAbove ⟨t, Ioc_subset_Icc_self ht, rfl⟩

/-- Uniform `O((T - a)³)` operator-norm bound on `forwardFinalKappaOn`. -/
theorem HopfieldNetwork.norm_forwardFinalKappaOn_le [NeZero d] {a T : ℝ} (haT : a ≤ T)
    (curve : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    ‖net.forwardFinalKappaOn a T curve v‖ ≤ net.secondDerivBound * ‖v‖ * (T - a) ^ 3 *
      Real.exp (3 * net.driftLipschitzConst * (T - a)) :=
  norm_forwardKappaTailOn_le net haT ⟨le_rfl, haT⟩ curve v

/-- Uniform `O((T - a)³)` operator-norm bound on `forwardFinalEtaOn`. -/
theorem HopfieldNetwork.norm_forwardFinalEtaOn_le [NeZero d] {a T M : ℝ} (haT : a ≤ T)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (hM : ∀ t ∈ Icc a T, ‖curveDeriv t‖ ≤ M) :
    ‖net.forwardFinalEtaOn a T curve curveDeriv‖ ≤ net.secondDerivBound * M * (T - a) ^ 3 *
      Real.exp (3 * net.driftLipschitzConst * (T - a)) :=
  norm_forwardEtaTailOn_le net haT ⟨le_rfl, haT⟩ curve curveDeriv hM

/-- Uniform `O((T - a)³)` operator-norm bound on `forwardFinalVarphiOn`. -/
theorem HopfieldNetwork.norm_forwardFinalVarphiOn_le [NeZero d] {a T M : ℝ} (haT : a ≤ T)
    (curve curveDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d))
    (hM : ∀ t ∈ Icc a T, ‖curveDeriv t‖ ≤ M) :
    ‖net.forwardFinalVarphiOn a T curve curveDeriv v‖ ≤ net.secondDerivBound * (‖v‖ + M) *
      (T - a) ^ 3 * Real.exp (3 * net.driftLipschitzConst * (T - a)) := by
  rw [forwardFinalVarphiOn_def]
  exact (norm_add_le _ _).trans ((add_le_add (net.norm_forwardFinalKappaOn_le haT curve v)
    (net.norm_forwardFinalEtaOn_le haT curve curveDeriv hM)).trans_eq (by ring))

private lemma tsum_oneSubExpNegDivSelf_neg (s : ℝ)
    (Z : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (∑' n : ℕ, (s ^ (n + 1) / ((n + 1).factorial : ℝ)) • Z ^ n) =
      s • oneSubExpNegDivSelf ℝ (-(s • Z)) := by
  have h := congrArg Neg.neg (tsum_oneSubExpNegDivSelf_comp (-s) Z 1)
  simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, ← tsum_neg, ← neg_smul,
    ← neg_div, show ∀ n : ℕ, -((-1 : ℝ) ^ n * (-s) ^ (n + 1)) = s ^ (n + 1) from fun n ↦ by
      rw [pow_succ, mul_neg, mul_neg, neg_neg, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul,
        ← pow_succ]] at h; simpa [neg_smul] using h

/-- Operator integral expansion (`tsum` form) on `[a, T]` with base point `a`
(`Section 3.3(ii)`). -/
theorem HopfieldNetwork.integral_fderiv_flow_eq_final_tsum_sub_forwardFinalVarphiOn {a T : ℝ}
    (haT : a ≤ T) {curve : ℝ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn curve (Icc a T))
    (hderiv : ∀ t ∈ Ioo a T, HasDerivAt curve (net.drift (curve t) + v) t) :
    (∫ t in a..T, fderiv ℝ (net.flow (T - t)) (curve t)) =
      (∑' n : ℕ, ((T - a) ^ (n + 1) / ((n + 1).factorial : ℝ)) •
        (fderiv ℝ net.drift (curve T) ^ n)) -
        net.forwardFinalVarphiOn a T curve (fun t ↦ net.drift (curve t) + v) v := by
  have hexp := integral_fderiv_flow_tail_expansion net haT ⟨le_rfl, haT⟩ hcont hderiv
  dsimp only at hexp
  simp only [sub_self, zero_pow (Nat.succ_ne_zero _), zero_div, zero_smul, tsum_zero, sub_zero,
    net.flow_zero, net.fderiv_flow_zero, ← ContinuousLinearMap.one_def, mul_one, sub_sub] at hexp
  exact hexp

/-- Compact `oneSubExpNegDivSelf` operator integral expansion on `[a, T]` with base point `a`. -/
theorem HopfieldNetwork.integral_fderiv_flow_eq_final_oneSubExpNegDivSelf_sub_forwardFinalVarphiOn
    {a T : ℝ} (haT : a ≤ T) {curve : ℝ → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} (hcont : ContinuousOn curve (Icc a T))
    (hderiv : ∀ t ∈ Ioo a T, HasDerivAt curve (net.drift (curve t) + v) t) :
    (∫ t in a..T, fderiv ℝ (net.flow (T - t)) (curve t)) =
      ((T - a) • oneSubExpNegDivSelf ℝ (-((T - a) • fderiv ℝ net.drift (curve T)))) -
        net.forwardFinalVarphiOn a T curve (fun t ↦ net.drift (curve t) + v) v := by
  rw [net.integral_fderiv_flow_eq_final_tsum_sub_forwardFinalVarphiOn haT hcont hderiv,
    tsum_oneSubExpNegDivSelf_neg]

/-- Compact `oneSubExpNegDivSelf` form of `stateSol_forward_final_expansion`. -/
theorem HopfieldNetwork.stateSol_forward_final_expansion_oneSubExpNegDivSelf
    (u : EuclideanSpace ℝ (Fin k)) {T : ℝ} (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) :
    net.stateSol u T x₀ =
      (T • oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ net.drift (net.stateSol u T x₀))))
          (inputOp net.B u) +
        net.flow T x₀ - net.forwardFinalVarphi u T x₀ (inputOp net.B u) := by
  have hexp := net.integral_fderiv_flow_eq_final_oneSubExpNegDivSelf_sub_forwardFinalVarphiOn hT
    (net.continuous_stateSol u x₀).continuousOn (fun t _ ↦ net.hasDerivAt_stateSol u x₀ t)
  simp only [sub_zero, ← forwardFinalVarphi_eq_forwardFinalVarphiOn] at hexp
  (conv_lhs => rw [stateSol_eq_flow_add_integral_fderiv net u hT x₀, hexp, sub_apply]); abel

/-- Forward final-state expansion (`Section 3.3(ii)`), `tsum` form. -/
theorem HopfieldNetwork.stateSol_forward_final_expansion (u : EuclideanSpace ℝ (Fin k))
    {T : ℝ} (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) : net.stateSol u T x₀ =
      (∑' n : ℕ, (T ^ (n + 1) / ((n + 1).factorial : ℝ)) •
        (fderiv ℝ net.drift (net.stateSol u T x₀) ^ n) (inputOp net.B u)) +
        net.flow T x₀ - net.forwardFinalVarphi u T x₀ (inputOp net.B u) := by
  let V₁ := fderiv ℝ net.drift (net.stateSol u T x₀)
  have hc := congrArg (fun L : _ →L[ℝ] _ ↦ L (inputOp net.B u))
    (tsum_oneSubExpNegDivSelf_neg T V₁)
  rw [apply_tsum_clm (by simpa [mul_one] using summable_boundary_term T V₁ 1)] at hc
  simpa only [← hc, smul_apply, V₁] using
    net.stateSol_forward_final_expansion_oneSubExpNegDivSelf u hT x₀

/-- Forward final-state synthesis operator
`C_T(x₁) = (exp (T DN(x₁)) - Id)⁻¹ DN(x₁)` (`Section 3.3(ii)`). -/
noncomputable def HopfieldNetwork.forwardFinalSynthOp (T : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Ring.inverse (NormedSpace.exp (T • fderiv ℝ net.drift x₁) - 1)).comp (fderiv ℝ net.drift x₁)
theorem HopfieldNetwork.forwardFinalSynthOp_def (T : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) :
    net.forwardFinalSynthOp T x₁ =
      (Ring.inverse (NormedSpace.exp (T • fderiv ℝ net.drift x₁) - 1)).comp
        (fderiv ℝ net.drift x₁) := by rfl
@[simp] theorem HopfieldNetwork.forwardFinalSynthOp_apply (T : ℝ)
    (x₁ v : EuclideanSpace ℝ (Fin d)) : net.forwardFinalSynthOp T x₁ v =
      Ring.inverse (NormedSpace.exp (T • fderiv ℝ net.drift x₁) - 1)
        (fderiv ℝ net.drift x₁ v) := by rfl

/-- Invertibility of `net.forwardFinalSynthOp T x₁` under spectral non-resonance at `x₁`. -/
theorem HopfieldNetwork.isUnit_forwardFinalSynthOp {T : ℝ} (hT : T ≠ 0)
    {x₁ : EuclideanSpace ℝ (Fin d)}
    (hspec : SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag x₁) T) :
    IsUnit (net.forwardFinalSynthOp T x₁) := by
  have hE := net.isUnit_exp_fderiv_drift_sub_one hT hspec
  have hEinv : IsUnit (Ring.inverse (NormedSpace.exp (T • fderiv ℝ net.drift x₁) - 1)) :=
    Ring.inverse_of_isUnit hE ▸ hE.unit⁻¹.isUnit
  rw [forwardFinalSynthOp_def]
  exact hEinv.mul (net.isUnit_fderiv_drift_of_spectralNonResonance hspec)

/-- Necessary condition for forward final-state synthesis (`Section 3.3(ii)`):
if `x(T) = x₁` and `i (2π ℓ / T) ∉ σ(DN(x₁))`, then
`[Id - C_T(x₁) forwardFinalVarphi u T x₀] B u = C_T(x₁)(x₁ - φ_T(x₀))`. -/
theorem HopfieldNetwork.stateSol_eq_imp_forward_final_synthesis {T : ℝ} (hT : 0 < T)
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)}
    (hspec : SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag x₁) T)
    {u : EuclideanSpace ℝ (Fin k)} (hsol : net.stateSol u T x₀ = x₁) :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
        (net.forwardFinalSynthOp T x₁).comp (net.forwardFinalVarphi u T x₀))
      (inputOp net.B u) = net.forwardFinalSynthOp T x₁ (x₁ - net.flow T x₀) := by
  let V₁ := fderiv ℝ net.drift x₁; let E_op := NormedSpace.exp (T • V₁) - 1
  have hexp := net.stateSol_forward_final_expansion_oneSubExpNegDivSelf u hT.le x₀
  rw [hsol] at hexp
  have hEV : V₁ * (T • oneSubExpNegDivSelf ℝ (-(T • V₁))) = E_op := by
    have h := congrArg Neg.neg (clm_mul_smul_oneSubExpNegDivSelf (-T) V₁)
    simp only [neg_smul, neg_neg, mul_neg, neg_sub] at h; exact h
  rw [show x₁ - net.flow T x₀ = (T • oneSubExpNegDivSelf ℝ (-(T • V₁))) (inputOp net.B u) -
      net.forwardFinalVarphi u T x₀ (inputOp net.B u) by rw [hexp]; abel,
    map_sub, show net.forwardFinalSynthOp T x₁ ((T • oneSubExpNegDivSelf ℝ (-(T • V₁)))
      (inputOp net.B u)) = (Ring.inverse E_op * (V₁ * (T • oneSubExpNegDivSelf ℝ
        (-(T • V₁))))) (inputOp net.B u) by simp only [forwardFinalSynthOp_def, V₁, E_op,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply], hEV,
    Ring.inverse_mul_cancel E_op (net.isUnit_exp_fderiv_drift_sub_one hT.ne' hspec),
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]

end ForwardFinalStateSynthesis

end Papers.arxiv_2410_17199
