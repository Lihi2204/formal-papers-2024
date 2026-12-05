module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyprien Tamekue, Ruiqi Chen, ShiNung Ching,
   "On the control of recurrent neural networks using constant inputs", arXiv:2410.17199 (v1),
   https://arxiv.org/abs/2410.17199, DOI: https://doi.org/10.1109/TAC.2025.3615934. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17199.Defs
public import Papers.arxiv_2410_17199.FlowEstimates
public import Papers.arxiv_2410_17199.LinearControl

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Flow-Based Solution Representations for Nonlinear Hopfield Networks

This file formalizes the chronological-calculus backward and forward solution representations
for the controlled Hopfield RNN `x'(t) = N(x(t)) + B u(t)` (`arXiv:2410.17199v1`, Section 2 and
Appendix B), including the converse characterization and `C³` regularity, specialization to the
linear variation-of-constants formula, extension to time-varying `L¹` (`IntervalIntegrable`)
controls, and the two-piece step-function representation (`stepStateSol` and `PiecewiseControl`).

## Main declarations

* `Papers.arxiv_2410_17199.HopfieldNetwork.stateSol_backward_representation`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.stateSol_of_backward_representation`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.contDiffOn_of_backward_representation`: backward
  representation (`thm:backward representation`) and its converse.
* `Papers.arxiv_2410_17199.linearNetwork_flow`,
  `Papers.arxiv_2410_17199.fderiv_linearNetwork_flow`,
  `Papers.arxiv_2410_17199.fderiv_linearNetwork_invFlow`,
  `Papers.arxiv_2410_17199.linearNetwork_stateSol_via_backward_representation`:
  specialization to the linear case (`cor:solution in the linear case`).
* `Papers.arxiv_2410_17199.HopfieldNetwork.stateSol_forward_representation`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.stateSol_forward_representation_final`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.stateSol_of_forward_representation`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.contDiffOn_of_forward_representation`: forward
  representation (`thm:forward representation`) and its converse.
* `Papers.arxiv_2410_17199.HopfieldNetwork.backward_representation_of_eq_add_integral`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.forward_representation_of_eq_add_integral`: backward
  and forward representations for time-varying `L¹` controls (`rmk:on piecewise control`).
* `Papers.arxiv_2410_17199.stepPiecewiseControl`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.stepStateSol_eq_piecewiseTerminalState`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.stepStateSol_eq_stateSol_flow`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.stepStateSol_eq_integral_stepControl`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.stepStateSol_forward_representation`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.stepStateSol_backward_representation`: step-control
  bridge and representations
  (`ss:proof of forward implicit nominal-state synthesis step function`).

## Source correspondence

* `tamekue2024control.tex` (`arXiv:2410.17199v1`):
  * `\label{thm:backward representation}` (L245–251, proof L1090–1125):
    `stateSol_backward_representation`, `stateSol_of_backward_representation`,
    `contDiffOn_of_backward_representation`.
  * `\label{cor:solution in the linear case}` (L255–264):
    `linearNetwork_flow`, `linearNetwork_invFlow`, `fderiv_linearNetwork_flow`,
    `fderiv_linearNetwork_invFlow`, `linearNetwork_stateSol_via_backward_representation`.
  * `\label{thm:forward representation}` (L270–276):
    `stateSol_forward_representation`, `stateSol_forward_representation_final`,
    `stateSol_of_forward_representation`, `contDiffOn_of_forward_representation`.
  * `\label{rmk:on piecewise control}` (L278–280):
    `backward_representation_of_eq_add_integral`, `forward_representation_of_eq_add_integral`.
  * `\label{ss:proof of forward implicit nominal-state synthesis step function}` (L1367–1377):
    `stepPiecewiseControl`, `stepStateSol_eq_piecewiseTerminalState`,
    `stepStateSol_eq_stateSol_flow`, `stepStateSol_eq_integral_stepControl`,
    `stepStateSol_forward_representation_on`, `stepStateSol_forward_representation`,
    `stepStateSol_backward_representation_on`, `stepStateSol_backward_representation`.

## Formalization Notes

None for the results formalized in this file.
-/

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.L2Operator

public section

namespace Papers.arxiv_2410_17199

section FlowCalculusHelpers

variable {d k : ℕ} (net : HopfieldNetwork d k)

/-- Joint continuity of `(t, x) ↦ Dφ_t(x)`. -/
theorem HopfieldNetwork.continuous_uncurry_fderiv_flow :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (net.flow p.1) p.2 := by
  have hcd : ContDiff ℝ 1
      (Function.uncurry fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ net.flow p.1) := by
    have heq :
        (Function.uncurry fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ net.flow p.1) =
          fun q : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
            Function.uncurry net.flow (q.1.1, q.2) := rfl
    rw [heq]
    exact (net.contDiff_flow_uncurry.of_le (by norm_num)).comp
      (contDiff_fst.fst.prodMk contDiff_snd)
  exact Continuous.fderiv_one hcd continuous_snd

/-- Joint continuity of `(t, x) ↦ Dψ_t(x)`. -/
theorem HopfieldNetwork.continuous_uncurry_fderiv_invFlow :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (net.invFlow p.1) p.2 := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (net.invFlow p.1) p.2) =
      fun p ↦ fderiv ℝ (net.flow (-p.1)) p.2 := by
    funext p
    rw [show net.invFlow p.1 = net.flow (-p.1) from funext fun y ↦ net.invFlow_def p.1 y]
  rw [heq]
  exact net.continuous_uncurry_fderiv_flow.comp (continuous_fst.neg.prodMk continuous_snd)

private lemma fderiv_uncurry_flow_apply (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (Function.uncurry net.flow) (t, y) (c, v) =
      c • net.drift (net.flow t y) + fderiv ℝ (net.flow t) y v := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry net.flow) (t, y) :=
    (net.contDiff_flow_uncurry.differentiable (by norm_num)) (t, y)
  have h10 : fderiv ℝ (Function.uncurry net.flow) (t, y) (1, 0) = net.drift (net.flow t y) := by
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    have hderiv := net.hasDerivAt_flow y t
    simpa [Function.comp_def] using hcomp.unique hderiv
  have h0v : fderiv ℝ (Function.uncurry net.flow) (t, y) (0, v) = fderiv ℝ (net.flow t) y v := by
    have hcomp := hdiff.hasFDerivAt.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
    have hf : HasFDerivAt (net.flow t) (fderiv ℝ (net.flow t) y) y :=
      (net.differentiable_flow t y).hasFDerivAt
    have heq := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ L v)
      (hcomp.unique hf)
    simpa [Function.comp_def] using heq
  have hsplit : (c, v) = c • (1, (0 : EuclideanSpace ℝ (Fin d))) + (0, v) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, h10, h0v]

/-- Chain rule for `r ↦ φ_{τ(r)}(z(r))` along a differentiable curve within `s`. -/
theorem HopfieldNetwork.hasDerivWithinAt_flow_comp {τ : ℝ → ℝ} {z : ℝ → EuclideanSpace ℝ (Fin d)}
    {s : Set ℝ} {t τ' : ℝ} {z' : EuclideanSpace ℝ (Fin d)}
    (hτ : HasDerivWithinAt τ τ' s t) (hz : HasDerivWithinAt z z' s t) :
    HasDerivWithinAt (fun r ↦ net.flow (τ r) (z r))
      (τ' • net.drift (net.flow (τ t) (z t)) + fderiv ℝ (net.flow (τ t)) (z t) z') s t := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry net.flow) (τ t, z t) :=
    (net.contDiff_flow_uncurry.differentiable (by norm_num)) (τ t, z t)
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivWithinAt t (hτ.prodMk hz)
  refine hcomp.congr_deriv ?_
  simpa using fderiv_uncurry_flow_apply net (τ t) (z t) τ' z'

/-- Chain rule for `r ↦ φ_{τ(r)}(z(r))` along a differentiable curve. -/
theorem HopfieldNetwork.hasDerivAt_flow_comp {τ : ℝ → ℝ} {z : ℝ → EuclideanSpace ℝ (Fin d)}
    {t τ' : ℝ} {z' : EuclideanSpace ℝ (Fin d)} (hτ : HasDerivAt τ τ' t)
    (hz : HasDerivAt z z' t) :
    HasDerivAt (fun r ↦ net.flow (τ r) (z r))
      (τ' • net.drift (net.flow (τ t) (z t)) + fderiv ℝ (net.flow (τ t)) (z t) z') t := by
  rw [← hasDerivWithinAt_univ] at hτ hz ⊢
  exact net.hasDerivWithinAt_flow_comp hτ hz

/-- Chain rule for `r ↦ ψ_{τ(r)}(z(r))` along a differentiable curve within `s`. -/
theorem HopfieldNetwork.hasDerivWithinAt_invFlow_comp {τ : ℝ → ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ} {t τ' : ℝ} {z' : EuclideanSpace ℝ (Fin d)}
    (hτ : HasDerivWithinAt τ τ' s t) (hz : HasDerivWithinAt z z' s t) :
    HasDerivWithinAt (fun r ↦ net.invFlow (τ r) (z r))
      ((-τ') • net.drift (net.invFlow (τ t) (z t)) +
        fderiv ℝ (net.invFlow (τ t)) (z t) z') s t := by
  have hcomp := net.hasDerivWithinAt_flow_comp hτ.neg hz
  have hinv : net.flow (-τ t) = net.invFlow (τ t) :=
    funext fun y ↦ (net.invFlow_def (τ t) y).symm
  refine (hcomp.congr (fun r _ ↦ net.invFlow_def (τ r) (z r))
    (net.invFlow_def (τ t) (z t))).congr_deriv ?_
  simp only [Pi.neg_apply, net.invFlow_def (τ t) (z t)]
  rw [hinv]

/-- Chain rule for `r ↦ ψ_{τ(r)}(z(r))` along a differentiable curve. -/
theorem HopfieldNetwork.hasDerivAt_invFlow_comp {τ : ℝ → ℝ} {z : ℝ → EuclideanSpace ℝ (Fin d)}
    {t τ' : ℝ} {z' : EuclideanSpace ℝ (Fin d)} (hτ : HasDerivAt τ τ' t)
    (hz : HasDerivAt z z' t) :
    HasDerivAt (fun r ↦ net.invFlow (τ r) (z r))
      ((-τ') • net.drift (net.invFlow (τ t) (z t)) +
        fderiv ℝ (net.invFlow (τ t)) (z t) z') t := by
  rw [← hasDerivWithinAt_univ] at hτ hz ⊢
  exact net.hasDerivWithinAt_invFlow_comp hτ hz

end FlowCalculusHelpers

section BackwardRepresentation

variable {d k : ℕ} (net : HopfieldNetwork d k)

/-- Backward chronological-calculus representation (`thm:backward representation`):
`x(t) = φ_t(x₀ + ∫₀ᵗ Dψ_s(x(s)) B u ds)`. -/
theorem HopfieldNetwork.stateSol_backward_representation (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    net.stateSol u t x₀ =
      net.flow t (x₀ + ∫ s in (0 : ℝ)..t,
        fderiv ℝ (net.invFlow s) (net.stateSol u s x₀) (inputOp net.B u)) := by
  let y : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ net.invFlow s (net.stateSol u s x₀)
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    fderiv ℝ (net.invFlow s) (net.stateSol u s x₀) (inputOp net.B u)
  have hy_deriv : ∀ s : ℝ, HasDerivAt y (g s) s := fun s ↦ by
    have hcomp := net.hasDerivAt_invFlow_comp (hasDerivAt_id s) (net.hasDerivAt_stateSol u x₀ s)
    refine hcomp.congr_deriv ?_
    simp only [id_eq, neg_one_smul, map_add, net.fderiv_invFlow_drift s (net.stateSol u s x₀), g]
    abel
  have hg_cont : Continuous g :=
    (net.continuous_uncurry_fderiv_invFlow.comp
      (continuous_id.prodMk (net.continuous_stateSol u x₀))).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hy_deriv s)
    (hg_cont.intervalIntegrable 0 t)
  have hy0 : y 0 = x₀ := by simp [y]
  have hy_eq : x₀ + ∫ s in (0 : ℝ)..t, g s = y t := by
    rw [hftc, hy0]
    abel
  rw [hy_eq]
  exact (net.flow_invFlow t (net.stateSol u t x₀)).symm

/-- Coupled `C³` regularity and backward representation (`thm:backward representation`). -/
theorem HopfieldNetwork.stateSol_contDiff_and_backward_representation
    (u : EuclideanSpace ℝ (Fin k)) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 3 (fun t ↦ net.stateSol u t x₀) ∧
      ∀ t : ℝ, net.stateSol u t x₀ =
        net.flow t (x₀ + ∫ s in (0 : ℝ)..t,
          fderiv ℝ (net.invFlow s) (net.stateSol u s x₀) (inputOp net.B u)) :=
  ⟨net.contDiff_stateSol u x₀, net.stateSol_backward_representation u x₀⟩

/-- Converse of `thm:backward representation`: any continuous curve on `[0, T]` solving the
backward integral equation equals the controlled solution `net.stateSol u t x₀`. -/
theorem HopfieldNetwork.stateSol_of_backward_representation {u : EuclideanSpace ℝ (Fin k)}
    {x₀ : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 ≤ T) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hγ_rep : ∀ t ∈ Icc 0 T, γ t = net.flow t (x₀ + ∫ s in (0 : ℝ)..t,
      fderiv ℝ (net.invFlow s) (γ s) (inputOp net.B u))) :
    ∀ t ∈ Icc 0 T, γ t = net.stateSol u t x₀ := by
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    fderiv ℝ (net.invFlow s) (γ s) (inputOp net.B u)
  let z : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, g s
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (net.continuous_uncurry_fderiv_invFlow.comp_continuousOn
      (continuousOn_id.prodMk hγ_cont)).clm_apply continuousOn_const
  have hg_int : IntervalIntegrable g volume 0 T := hg_cont.intervalIntegrable_of_Icc hT
  have hγ0 : γ 0 = x₀ := by
    have h0 := hγ_rep 0 ⟨le_rfl, hT⟩
    simpa [g] using h0
  have hγ_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt γ (net.drift (γ t) + inputOp net.B u) (Icc 0 T) t := by
    intro t ht
    have : intervalIntegral.FTCFilter t (𝓝[Icc 0 T] t) (𝓝[Icc 0 T] t) :=
      @intervalIntegral.FTCFilter.nhdsIcc t 0 T ⟨ht⟩
    have hg_meas : StronglyMeasurableAtFilter g (𝓝[Icc 0 T] t) :=
      hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    have hz_deriv : HasDerivWithinAt z (g t) (Icc 0 T) t := by
      have hi := intervalIntegral.integral_hasDerivWithinAt_right
        (s := Icc 0 T) (t := Icc 0 T) (a := 0) (b := t)
        (hg_int.mono_set (by
          rw [uIcc_of_le hT, uIcc_of_le ht.1]
          exact Icc_subset_Icc le_rfl ht.2))
        hg_meas (hg_cont t ht)
      exact hi.const_add x₀
    have hflow := net.hasDerivWithinAt_flow_comp (hasDerivWithinAt_id t (Icc 0 T)) hz_deriv
    have hcongr := hflow.congr (fun s hs ↦ hγ_rep s hs) (hγ_rep t ht)
    refine hcongr.congr_deriv ?_
    have hz_eq : z t = net.invFlow t (γ t) := by
      have h := congrArg (net.invFlow t) (hγ_rep t ht)
      simpa [z, g, net.invFlow_flow] using h.symm
    have hrep_t : net.flow t (z t) = γ t := (hγ_rep t ht).symm
    rw [id_eq, one_smul, hrep_t, hz_eq]
    dsimp only [g]
    have hcomp := DFunLike.congr_fun (net.fderiv_flow_comp_fderiv_invFlow_self t (γ t))
      (inputOp net.B u)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
    rw [hcomp]
  intro t ht
  rw [← hγ0]
  exact net.eq_stateSol_of_hasDerivWithinAt hγ_deriv ht

/-- Any continuous solution to the backward integral equation on `[0, T]` belongs to
`C³([0, T]; ℝ^d)` (`thm:backward representation`). -/
theorem HopfieldNetwork.contDiffOn_of_backward_representation {u : EuclideanSpace ℝ (Fin k)}
    {x₀ : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 ≤ T) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hγ_rep : ∀ t ∈ Icc 0 T, γ t = net.flow t (x₀ + ∫ s in (0 : ℝ)..t,
      fderiv ℝ (net.invFlow s) (γ s) (inputOp net.B u))) :
    ContDiffOn ℝ 3 γ (Icc 0 T) :=
  (net.contDiff_stateSol u x₀).contDiffOn.congr
    (net.stateSol_of_backward_representation hT hγ_cont hγ_rep)

end BackwardRepresentation

section LinearSpecialization

/-- Autonomous flow of a linear Hopfield network: `φ_t(x) = exp(t A) x`
(`cor:solution in the linear case`). -/
theorem linearNetwork_flow {d k : ℕ} (decay : Fin d → ℝ) (hdecay : ∀ i, 0 < decay i)
    (W : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ) (hkd : k ≤ d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (linearNetwork decay hdecay W B hkd).flow t x =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (NormedSpace.exp (t • (linearNetwork decay hdecay W B hkd).systemMatrix)) x := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (linearNetwork decay hdecay W B hkd).systemMatrix
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    .restrictScalars ℚ ℝ _
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ (NormedSpace.exp (r • L)) x)
      ((linearNetwork decay hdecay W B hkd).drift ((NormedSpace.exp (s • L)) x)) s := fun s ↦ by
    have hd := (hasDerivAt_exp_smul_const' L s).clm_apply (hasDerivAt_const s x)
    refine hd.congr_deriv ?_
    rw [linearNetwork_drift]
    simp [L, ContinuousLinearMap.mul_def]
  have huniq := TauCeti.eq_flowOfLipschitz
    (linearNetwork decay hdecay W B hkd).lipschitzWith_drift_base hderiv t
  rw [HopfieldNetwork.flow_def]
  simpa [Matrix.toEuclideanCLM_exp_smul, L] using huniq.symm

/-- Inverse autonomous flow of a linear Hopfield network: `ψ_t(x) = exp(-t A) x`. -/
theorem linearNetwork_invFlow {d k : ℕ} (decay : Fin d → ℝ) (hdecay : ∀ i, 0 < decay i)
    (W : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ) (hkd : k ≤ d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (linearNetwork decay hdecay W B hkd).invFlow t x =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (NormedSpace.exp ((-t) • (linearNetwork decay hdecay W B hkd).systemMatrix)) x := by
  rw [HopfieldNetwork.invFlow_def]
  exact linearNetwork_flow decay hdecay W B hkd (-t) x

/-- Fréchet derivative of the linear autonomous flow: `Dφ_t(x) = exp(t A)`. -/
theorem fderiv_linearNetwork_flow {d k : ℕ} (decay : Fin d → ℝ) (hdecay : ∀ i, 0 < decay i)
    (W : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ) (hkd : k ≤ d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ ((linearNetwork decay hdecay W B hkd).flow t) x =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (NormedSpace.exp (t • (linearNetwork decay hdecay W B hkd).systemMatrix)) := by
  have hfun : (linearNetwork decay hdecay W B hkd).flow t =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (NormedSpace.exp (t • (linearNetwork decay hdecay W B hkd).systemMatrix)) :=
    funext (linearNetwork_flow decay hdecay W B hkd t)
  rw [hfun]
  exact ContinuousLinearMap.fderiv _

/-- Fréchet derivative of the linear inverse flow: `Dψ_s(y) = exp(-s A)`. -/
theorem fderiv_linearNetwork_invFlow {d k : ℕ} (decay : Fin d → ℝ) (hdecay : ∀ i, 0 < decay i)
    (W : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ) (hkd : k ≤ d)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ ((linearNetwork decay hdecay W B hkd).invFlow s) y =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (NormedSpace.exp ((-s) • (linearNetwork decay hdecay W B hkd).systemMatrix)) := by
  have hfun : (linearNetwork decay hdecay W B hkd).invFlow s =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (NormedSpace.exp ((-s) • (linearNetwork decay hdecay W B hkd).systemMatrix)) :=
    funext (linearNetwork_invFlow decay hdecay W B hkd s)
  rw [hfun]
  exact ContinuousLinearMap.fderiv _

/-- Specialization of `thm:backward representation` to the variation-of-constants formula
(`cor:solution in the linear case`). -/
theorem linearNetwork_stateSol_via_backward_representation {d k : ℕ} (decay : Fin d → ℝ)
    (hdecay : ∀ i, 0 < decay i) (W : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (hkd : k ≤ d) (u : EuclideanSpace ℝ (Fin k)) (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    (linearNetwork decay hdecay W B hkd).stateSol u t x₀ =
      linearStateSol (linearNetwork decay hdecay W B hkd).systemMatrix B x₀ u t := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (linearNetwork decay hdecay W B hkd).systemMatrix
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    .restrictScalars ℚ ℝ _
  have hback := (linearNetwork decay hdecay W B hkd).stateSol_backward_representation u x₀ t
  rw [linearNetwork_flow] at hback
  simp_rw [fderiv_linearNetwork_invFlow, linearNetwork_B] at hback
  have hint :
      IntervalIntegrable
        (fun s : ℝ ↦ (NormedSpace.exp ((-s) • L)) (inputOp B u)) volume 0 t :=
    ((NormedSpace.exp_continuous.comp (continuous_id.neg.smul continuous_const)).clm_apply
      continuous_const).intervalIntegrable 0 t
  have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (NormedSpace.exp (t • L)) hint
  have hcongr :
      (∫ s in (0 : ℝ)..t,
        (NormedSpace.exp (t • L)) ((NormedSpace.exp ((-s) • L)) (inputOp B u))) =
        ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • L)) (inputOp B u) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← ContinuousLinearMap.exp_add_smul_apply, sub_eq_add_neg]
  rw [hback, linearStateSol_def]
  simp_rw [Matrix.toEuclideanCLM_exp_smul]
  change (NormedSpace.exp (t • L)) (x₀ + ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((-s) • L))
      (inputOp B u)) =
    (NormedSpace.exp (t • L)) x₀ +
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • L)) (inputOp B u)
  rw [map_add, ← hcomm, hcongr]

end LinearSpecialization

section ForwardRepresentation

variable {d k : ℕ} (net : HopfieldNetwork d k)

/-- Forward chronological-calculus representation (`thm:forward representation`):
`x(t) = ψ_{T - t}(φ_T(x₀) + ∫₀ᵗ Dφ_{T - s}(x(s)) B u ds)`. -/
theorem HopfieldNetwork.stateSol_forward_representation (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) (T t : ℝ) :
    net.stateSol u t x₀ =
      net.invFlow (T - t) (net.flow T x₀ + ∫ s in (0 : ℝ)..t,
        fderiv ℝ (net.flow (T - s)) (net.stateSol u s x₀) (inputOp net.B u)) := by
  let w : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ net.flow (T - s) (net.stateSol u s x₀)
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    fderiv ℝ (net.flow (T - s)) (net.stateSol u s x₀) (inputOp net.B u)
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (g s) s := fun s ↦ by
    have hτ : HasDerivAt (fun r : ℝ ↦ T - r) (-1) s := (hasDerivAt_id s).const_sub T
    have hcomp := net.hasDerivAt_flow_comp hτ (net.hasDerivAt_stateSol u x₀ s)
    refine hcomp.congr_deriv ?_
    simp only [neg_one_smul, map_add, net.fderiv_flow_drift (T - s) (net.stateSol u s x₀), g]
    abel
  have hg_cont : Continuous g :=
    (net.continuous_uncurry_fderiv_flow.comp
      ((continuous_const.sub continuous_id).prodMk (net.continuous_stateSol u x₀))).clm_apply
      continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hw_deriv s)
    (hg_cont.intervalIntegrable 0 t)
  have hw0 : w 0 = net.flow T x₀ := by simp [w]
  have hw_eq : net.flow T x₀ + ∫ s in (0 : ℝ)..t, g s = w t := by
    rw [hftc, hw0]
    abel
  rw [hw_eq]
  exact (net.invFlow_flow (T - t) (net.stateSol u t x₀)).symm

/-- Endpoint specialization of `thm:forward representation` at `t = T`:
`x(T) = φ_T(x₀) + ∫₀ᵀ Dφ_{T - s}(x(s)) B u ds`. -/
theorem HopfieldNetwork.stateSol_forward_representation_final (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    net.stateSol u T x₀ =
      net.flow T x₀ + ∫ s in (0 : ℝ)..T,
        fderiv ℝ (net.flow (T - s)) (net.stateSol u s x₀) (inputOp net.B u) := by
  have h := net.stateSol_forward_representation u x₀ T T
  simpa only [sub_self, net.invFlow_zero] using h

/-- Converse of `thm:forward representation`: any continuous curve on `[0, T]` solving the
forward integral equation equals the controlled solution `net.stateSol u t x₀`. -/
theorem HopfieldNetwork.stateSol_of_forward_representation {u : EuclideanSpace ℝ (Fin k)}
    {x₀ : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 ≤ T) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hγ_rep : ∀ t ∈ Icc 0 T, γ t = net.invFlow (T - t) (net.flow T x₀ + ∫ s in (0 : ℝ)..t,
      fderiv ℝ (net.flow (T - s)) (γ s) (inputOp net.B u))) :
    ∀ t ∈ Icc 0 T, γ t = net.stateSol u t x₀ := by
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    fderiv ℝ (net.flow (T - s)) (γ s) (inputOp net.B u)
  let w : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ net.flow T x₀ + ∫ s in (0 : ℝ)..t, g s
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (net.continuous_uncurry_fderiv_flow.comp_continuousOn
      ((continuousOn_const.sub continuousOn_id).prodMk hγ_cont)).clm_apply continuousOn_const
  have hg_int : IntervalIntegrable g volume 0 T := hg_cont.intervalIntegrable_of_Icc hT
  have hγ0 : γ 0 = x₀ := by
    have h0 := hγ_rep 0 ⟨le_rfl, hT⟩
    simpa [g, net.invFlow_flow] using h0
  have hγ_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt γ (net.drift (γ t) + inputOp net.B u) (Icc 0 T) t := by
    intro t ht
    have : intervalIntegral.FTCFilter t (𝓝[Icc 0 T] t) (𝓝[Icc 0 T] t) :=
      @intervalIntegral.FTCFilter.nhdsIcc t 0 T ⟨ht⟩
    have hg_meas : StronglyMeasurableAtFilter g (𝓝[Icc 0 T] t) :=
      hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    have hw_deriv : HasDerivWithinAt w (g t) (Icc 0 T) t := by
      have hi := intervalIntegral.integral_hasDerivWithinAt_right
        (s := Icc 0 T) (t := Icc 0 T) (a := 0) (b := t)
        (hg_int.mono_set (by
          rw [uIcc_of_le hT, uIcc_of_le ht.1]
          exact Icc_subset_Icc le_rfl ht.2))
        hg_meas (hg_cont t ht)
      exact hi.const_add (net.flow T x₀)
    have hτ : HasDerivWithinAt (fun r : ℝ ↦ T - r) (-1) (Icc 0 T) t :=
      (hasDerivWithinAt_id t (Icc 0 T)).const_sub T
    have hinv := net.hasDerivWithinAt_invFlow_comp hτ hw_deriv
    have hcongr := hinv.congr (fun s hs ↦ hγ_rep s hs) (hγ_rep t ht)
    refine hcongr.congr_deriv ?_
    have hw_eq : w t = net.flow (T - t) (γ t) := by
      have h := congrArg (net.flow (T - t)) (hγ_rep t ht)
      simpa [w, g, net.flow_invFlow] using h.symm
    have hrep_t : net.invFlow (T - t) (w t) = γ t := (hγ_rep t ht).symm
    rw [neg_neg, one_smul, hrep_t, hw_eq]
    dsimp only [g]
    have hcomp := DFunLike.congr_fun (net.fderiv_invFlow_comp_fderiv_flow (T - t) (γ t))
      (inputOp net.B u)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
    rw [hcomp]
  intro t ht
  rw [← hγ0]
  exact net.eq_stateSol_of_hasDerivWithinAt hγ_deriv ht

/-- Any continuous solution to the forward integral equation on `[0, T]` belongs to
`C³([0, T]; ℝ^d)` (`thm:forward representation`). -/
theorem HopfieldNetwork.contDiffOn_of_forward_representation {u : EuclideanSpace ℝ (Fin k)}
    {x₀ : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 ≤ T) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hγ_rep : ∀ t ∈ Icc 0 T, γ t = net.invFlow (T - t) (net.flow T x₀ + ∫ s in (0 : ℝ)..t,
      fderiv ℝ (net.flow (T - s)) (γ s) (inputOp net.B u))) :
    ContDiffOn ℝ 3 γ (Icc 0 T) :=
  (net.contDiff_stateSol u x₀).contDiffOn.congr
    (net.stateSol_of_forward_representation hT hγ_cont hγ_rep)

end ForwardRepresentation

section TimeVaryingAndStepControl

variable {d k : ℕ} (net : HopfieldNetwork d k)

private lemma ac_piLp_to_normed {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    @AbsolutelyContinuousOnInterval (EuclideanSpace ℝ (Fin d))
      NormedAddCommGroup.toSeminormedAddCommGroup.toPseudoMetricSpace γ a b := by
  let m₁ : PseudoMetricSpace (EuclideanSpace ℝ (Fin d)) := inferInstance
  let m₂ : PseudoMetricSpace (EuclideanSpace ℝ (Fin d)) :=
    NormedAddCommGroup.toSeminormedAddCommGroup.toPseudoMetricSpace
  have hiso : @Isometry (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
      m₁.toPseudoEMetricSpace m₂.toPseudoEMetricSpace id :=
    @Isometry.of_dist_eq (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) m₁ m₂ id
      fun x y ↦ by simp [dist_eq_norm]
  exact (@Isometry.absolutelyContinuousOnInterval_comp_iff
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) m₁ m₂ id hiso γ a b).mpr hγ

/-- Any mild solution `γ(t) = x₀ + ∫₀ᵗ (N(γ(s)) + B u(s)) ds` with `u ∈ L¹(0, T)` has
interval-integrable right-hand side on `[0, T]`. -/
theorem HopfieldNetwork.intervalIntegrable_of_eq_add_integral
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {x₀ : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntervalIntegrable u volume 0 T) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ∀ t ∈ Icc 0 T,
      γ t = x₀ + ∫ s in (0 : ℝ)..t, (net.drift (γ s) + inputOp net.B (u s))) :
    IntervalIntegrable (fun s ↦ net.drift (γ s) + inputOp net.B (u s)) volume 0 T := by
  let f : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ net.drift (γ s) + inputOp net.B (u s)
  let I : Set ℝ := {t ∈ Icc 0 T | IntervalIntegrable f volume 0 t}
  have hI0 : (0 : ℝ) ∈ I := ⟨⟨le_rfl, hT⟩, IntervalIntegrable.refl⟩
  have hIbdd : BddAbove I := ⟨T, fun _ ht ↦ ht.1.2⟩
  let tStar : ℝ := sSup I
  have htStar_nn : 0 ≤ tStar := le_csSup hIbdd hI0
  have htStar_le : tStar ≤ T := csSup_le ⟨0, hI0⟩ fun _ ht ↦ ht.1.2
  have hCont_of_mem : ∀ {t : ℝ}, t ∈ I → ContinuousOn γ (Icc 0 t) := by
    intro t ht
    have hac := ht.2.absolutelyContinuousOnInterval_intervalIntegral' (c := 0) left_mem_uIcc
    have hcont : ContinuousOn (fun r ↦ x₀ + ∫ s in (0 : ℝ)..r, f s) (uIcc 0 t) :=
      continuousOn_const.add hac.continuousOn'
    rw [uIcc_of_le ht.1.1] at hcont
    exact hcont.congr fun r hr ↦ hγ r ⟨hr.1, hr.2.trans ht.1.2⟩
  let K : ℝ := ‖net.decayMatrix‖ + ‖net.W‖
  have hK_nn : 0 ≤ K := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hBu_int : IntervalIntegrable (fun s ↦ inputOp net.B (u s)) volume 0 T := by
    rw [intervalIntegrable_iff] at hu ⊢
    exact (inputOp net.B).integrable_comp hu
  have hc_nn : 0 ≤ ‖x₀‖ + ‖inputOp net.B‖ * ∫ s in (0 : ℝ)..T, ‖u s‖ :=
    add_nonneg (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _))
  let c : ℝ := ‖x₀‖ + ‖inputOp net.B‖ * ∫ s in (0 : ℝ)..T, ‖u s‖
  have hGronwall : ∀ {t : ℝ}, t ∈ I → ∀ r ∈ Icc 0 t, ‖γ r‖ ≤ c * Real.exp (K * T) := by
    intro t ht r hr
    have hcont_t : ContinuousOn (fun s ↦ ‖γ s‖) (Icc 0 t) := (hCont_of_mem ht).norm
    have hbd : ∀ q ∈ Icc 0 t, ‖γ q‖ ≤ c + K * ∫ s in (0 : ℝ)..q, ‖γ s‖ := by
      intro q hq
      have hq_sub : uIcc 0 q ⊆ uIcc 0 t := by
        rw [uIcc_of_le hq.1, uIcc_of_le ht.1.1]
        exact Icc_subset_Icc le_rfl hq.2
      have hfq_int : IntervalIntegrable f volume 0 q := ht.2.mono_set hq_sub
      have hγq_int : IntervalIntegrable (fun s ↦ ‖γ s‖) volume 0 q :=
        (hcont_t.mono (Icc_subset_Icc le_rfl hq.2)).intervalIntegrable_of_Icc hq.1
      have huq_int : IntervalIntegrable (fun s ↦ ‖u s‖) volume 0 q :=
        hu.norm.mono_set (by
          rw [uIcc_of_le hq.1, uIcc_of_le hT]
          exact Icc_subset_Icc le_rfl (hq.2.trans ht.1.2))
      have hpt : ∀ s : ℝ, ‖f s‖ ≤ K * ‖γ s‖ + ‖inputOp net.B‖ * ‖u s‖ := fun s ↦ by
        have hdrift : ‖net.drift (γ s)‖ ≤ K * ‖γ s‖ := by
          have hlip := net.lipschitzWith_drift_base.dist_le_mul (γ s) 0
          rw [net.drift_zero, dist_zero_right, dist_zero_right,
            Real.coe_toNNReal _ hK_nn] at hlip
          exact hlip
        exact (norm_add_le _ _).trans (add_le_add hdrift ((inputOp net.B).le_opNorm (u s)))
      have hint_mono : ∫ s in (0 : ℝ)..q, ‖f s‖ ≤
          ∫ s in (0 : ℝ)..q, (K * ‖γ s‖ + ‖inputOp net.B‖ * ‖u s‖) :=
        intervalIntegral.integral_mono_on hq.1 hfq_int.norm
          ((hγq_int.const_mul K).add (huq_int.const_mul _)) fun s _ ↦ hpt s
      have hint_eq : ∫ s in (0 : ℝ)..q, (K * ‖γ s‖ + ‖inputOp net.B‖ * ‖u s‖) =
          (K * ∫ s in (0 : ℝ)..q, ‖γ s‖) + ‖inputOp net.B‖ * ∫ s in (0 : ℝ)..q, ‖u s‖ := by
        rw [intervalIntegral.integral_add (hγq_int.const_mul K) (huq_int.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hu_mono : ∫ s in (0 : ℝ)..q, ‖u s‖ ≤ ∫ s in (0 : ℝ)..T, ‖u s‖ :=
        intervalIntegral.integral_mono_interval le_rfl hq.1 (hq.2.trans ht.1.2)
          (Eventually.of_forall fun _ ↦ norm_nonneg _) hu.norm
      have hB_mono : ‖inputOp net.B‖ * ∫ s in (0 : ℝ)..q, ‖u s‖ ≤
          ‖inputOp net.B‖ * ∫ s in (0 : ℝ)..T, ‖u s‖ :=
        mul_le_mul_of_nonneg_left hu_mono (norm_nonneg _)
      calc
        ‖γ q‖ = ‖x₀ + ∫ s in (0 : ℝ)..q, f s‖ := by rw [hγ q ⟨hq.1, hq.2.trans ht.1.2⟩]
        _ ≤ ‖x₀‖ + ‖∫ s in (0 : ℝ)..q, f s‖ := norm_add_le _ _
        _ ≤ ‖x₀‖ + ∫ s in (0 : ℝ)..q, ‖f s‖ :=
            add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hq.1)
        _ ≤ ‖x₀‖ + ((K * ∫ s in (0 : ℝ)..q, ‖γ s‖) +
              ‖inputOp net.B‖ * ∫ s in (0 : ℝ)..q, ‖u s‖) :=
            add_le_add le_rfl (hint_mono.trans_eq hint_eq)
        _ ≤ c + K * ∫ s in (0 : ℝ)..q, ‖γ s‖ := by
            have hadd : ‖x₀‖ + ((K * ∫ s in (0 : ℝ)..q, ‖γ s‖) +
                  ‖inputOp net.B‖ * ∫ s in (0 : ℝ)..q, ‖u s‖) =
                (‖x₀‖ + ‖inputOp net.B‖ * ∫ s in (0 : ℝ)..q, ‖u s‖) +
                  K * ∫ s in (0 : ℝ)..q, ‖γ s‖ := by
              rw [add_left_comm, add_comm (K * ∫ s in (0 : ℝ)..q, ‖γ s‖)]
            rw [hadd]
            exact add_le_add (add_le_add le_rfl hB_mono) le_rfl
    have hle := TauCeti.le_mul_exp_of_le_add_mul_integral hcont_t hK_nn hbd r hr
    refine hle.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc_nn)
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (hr.2.trans ht.1.2) hK_nn
  let M : ℝ := max (c * Real.exp (K * T)) ‖x₀‖
  have hCont_Ioo : ContinuousOn γ (Ioo 0 tStar) := by
    refine continuousOn_of_forall_continuousAt fun r hr ↦ ?_
    obtain ⟨t, htI, hrt⟩ := exists_lt_of_lt_csSup ⟨0, hI0⟩ hr.2
    exact (hCont_of_mem htI).continuousAt (Icc_mem_nhds hr.1 hrt)
  have hBd_Ioo : ∀ r ∈ Ioo 0 tStar, ‖γ r‖ ≤ M := fun r hr ↦ by
    obtain ⟨t, htI, hrt⟩ := exists_lt_of_lt_csSup ⟨0, hI0⟩ hr.2
    exact (hGronwall htI r ⟨hr.1.le, hrt.le⟩).trans (le_max_left _ _)
  have hEq_Ioc : ∀ r ∈ Ioc tStar T, γ r = x₀ := fun r hr ↦ by
    have hr_notI : r ∉ I := fun hmem ↦ (le_csSup hIbdd hmem).not_gt hr.1
    have hr_notInt : ¬ IntervalIntegrable f volume 0 r := fun hint ↦
      hr_notI ⟨⟨htStar_nn.trans hr.1.le, hr.2⟩, hint⟩
    have hr_nn : 0 ≤ r := htStar_nn.trans hr.1.le
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr_nn] at hr_notInt
    have hint0 : ∫ s in (0 : ℝ)..r, f s = 0 := by
      rw [intervalIntegral.integral_of_le hr_nn, integral_undef hr_notInt]
    rw [hγ r ⟨hr_nn, hr.2⟩, hint0, add_zero]
  have hDrift_Ioo : IntegrableOn (fun s ↦ net.drift (γ s)) (Ioo 0 tStar) := by
    refine ⟨((net.lipschitzWith_drift_base.continuous.comp_continuousOn
      hCont_Ioo).aestronglyMeasurable measurableSet_Ioo), ?_⟩
    refine HasFiniteIntegral.restrict_of_bounded (K * M) measure_Ioo_lt_top ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hlip := net.lipschitzWith_drift_base.dist_le_mul (γ s) 0
    rw [net.drift_zero, dist_zero_right, dist_zero_right, Real.coe_toNNReal _ hK_nn] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (hBd_Ioo s hs) hK_nn)
  have hDrift_sing : IntegrableOn (fun s ↦ net.drift (γ s)) {tStar} :=
    integrableOn_singleton (by simp) (by simp)
  have hDrift_Ioc : IntegrableOn (fun s ↦ net.drift (γ s)) (Ioc tStar T) := by
    have hc : IntegrableOn (fun _ : ℝ ↦ net.drift x₀) (Ioc tStar T) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    exact hc.congr_fun (fun s hs ↦ by rw [hEq_Ioc s hs]) measurableSet_Ioc
  have hDrift_sub : Ioc 0 T ⊆ (Ioo 0 tStar ∪ {tStar}) ∪ Ioc tStar T := by
    intro s hs
    rcases lt_trichotomy s tStar with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨hs.1, hlt⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨hgt, hs.2⟩
  have hDrift_int : IntervalIntegrable (fun s ↦ net.drift (γ s)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact ((hDrift_Ioo.union hDrift_sing).union hDrift_Ioc).mono_set hDrift_sub
  exact hDrift_int.add hBu_int

/-- Continuity on `[0, T]` of a mild solution with `L¹` control (`rmk:on piecewise control`). -/
theorem HopfieldNetwork.continuousOn_of_eq_add_integral
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {x₀ : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntervalIntegrable u volume 0 T) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ∀ t ∈ Icc 0 T,
      γ t = x₀ + ∫ s in (0 : ℝ)..t, (net.drift (γ s) + inputOp net.B (u s))) :
    ContinuousOn γ (Icc 0 T) := by
  have hint := net.intervalIntegrable_of_eq_add_integral hT hu hγ
  have hac := hint.absolutelyContinuousOnInterval_intervalIntegral' (c := 0) left_mem_uIcc
  have hcont : ContinuousOn
      (fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, (net.drift (γ s) + inputOp net.B (u s))) (uIcc 0 T) :=
    continuousOn_const.add hac.continuousOn'
  rw [uIcc_of_le hT] at hcont
  exact hcont.congr fun t ht ↦ hγ t ht

/-- Absolute continuity on `[0, T]` of a mild solution with `L¹` control
(`rmk:on piecewise control`). -/
theorem HopfieldNetwork.absolutelyContinuousOnInterval_of_eq_add_integral
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {x₀ : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntervalIntegrable u volume 0 T) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ∀ t ∈ Icc 0 T,
      γ t = x₀ + ∫ s in (0 : ℝ)..t, (net.drift (γ s) + inputOp net.B (u s))) :
    AbsolutelyContinuousOnInterval γ 0 T := by
  have hint := net.intervalIntegrable_of_eq_add_integral hT hu hγ
  have hac_int := hint.absolutelyContinuousOnInterval_intervalIntegral' (c := 0) left_mem_uIcc
  have hac_const : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ x₀) 0 T :=
    (LipschitzWith.const x₀).lipschitzOnWith.absolutelyContinuousOnInterval
  exact (hac_const.add hac_int).congr fun t ht ↦ by
    rw [uIcc_of_le hT] at ht
    exact (hγ t ht).symm

private lemma ae_hasDerivAt_of_eq_add_integral {d k : ℕ} (net : HopfieldNetwork d k)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {x₀ : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntervalIntegrable u volume 0 T) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ∀ t ∈ Icc 0 T,
      γ t = x₀ + ∫ s in (0 : ℝ)..t, (net.drift (γ s) + inputOp net.B (u s))) :
    ∀ᵐ s, s ∈ Icc 0 T → HasDerivAt γ (net.drift (γ s) + inputOp net.B (u s)) s := by
  have hint := net.intervalIntegrable_of_eq_add_integral hT hu hγ
  have hae := IntervalIntegrable.ae_hasDerivAt_integral hint
  have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
  have hneT : ∀ᵐ s : ℝ, s ≠ T := by simp [ae_iff, measure_singleton]
  filter_upwards [hae, hne0, hneT] with s hs hs0 hsT hmem
  have hs_u : s ∈ uIcc 0 T := by rwa [uIcc_of_le hT]
  have h0_u : (0 : ℝ) ∈ uIcc 0 T := left_mem_uIcc
  have hd : HasDerivAt
      (fun t ↦ x₀ + ∫ q in (0 : ℝ)..t, (net.drift (γ q) + inputOp net.B (u q)))
      (net.drift (γ s) + inputOp net.B (u s)) s :=
    (hs hs_u 0 h0_u).const_add x₀
  have hIoo : s ∈ Ioo 0 T :=
    ⟨lt_of_le_of_ne hmem.1 hs0.symm, lt_of_le_of_ne hmem.2 hsT⟩
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hIoo.1 hIoo.2] with t ht
  exact hγ t ht

/-- Backward representation for time-varying `L¹` controls (`rmk:on piecewise control`). -/
theorem HopfieldNetwork.backward_representation_of_eq_add_integral
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {x₀ : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntervalIntegrable u volume 0 T) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ∀ t ∈ Icc 0 T,
      γ t = x₀ + ∫ s in (0 : ℝ)..t, (net.drift (γ s) + inputOp net.B (u s))) :
    ∀ t ∈ Icc 0 T, γ t = net.flow t (x₀ + ∫ s in (0 : ℝ)..t,
      fderiv ℝ (net.invFlow s) (γ s) (inputOp net.B (u s))) := by
  have hγ_ac := net.absolutelyContinuousOnInterval_of_eq_add_integral hT hu hγ
  have hγ_ae := ae_hasDerivAt_of_eq_add_integral net hT hu hγ
  have hγ0 : γ 0 = x₀ := by simpa using hγ 0 ⟨le_rfl, hT⟩
  intro t ht
  have hγ_ac_t : AbsolutelyContinuousOnInterval γ 0 t := hγ_ac.mono (by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc le_rfl ht.2)
  have hγ_ac_n := ac_piLp_to_normed hγ_ac_t
  have hid_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s) 0 t :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  let w : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ net.invFlow s (γ s)
  have hw_ac : @AbsolutelyContinuousOnInterval (EuclideanSpace ℝ (Fin d))
      NormedAddCommGroup.toSeminormedAddCommGroup.toPseudoMetricSpace w 0 t := by
    have hcomp := (hid_ac.prodMk hγ_ac_n).comp_of_contDiffAt
      (φ := Function.uncurry net.invFlow)
      fun _ _ ↦ (net.contDiff_invFlow_uncurry.of_le (by norm_num)).contDiffAt
    exact hcomp
  have hw_ae : ∀ᵐ s, s ∈ uIoc 0 t →
      HasDerivAt w (fderiv ℝ (net.invFlow s) (γ s) (inputOp net.B (u s))) s := by
    filter_upwards [hγ_ae] with s hs hs_mem
    have hs_Icc : s ∈ Icc 0 T := by
      rw [uIoc_of_le ht.1] at hs_mem
      exact ⟨hs_mem.1.le, hs_mem.2.trans ht.2⟩
    have hcomp := net.hasDerivAt_invFlow_comp (hasDerivAt_id s) (hs hs_Icc)
    refine hcomp.congr_deriv ?_
    simp only [id_eq, neg_one_smul, map_add, net.fderiv_invFlow_drift s (γ s)]
    abel
  have hftc := AbsolutelyContinuousOnInterval.integral_eq_sub_of_ae_hasDerivAt hw_ac hw_ae
  have hw0 : w 0 = x₀ := by simp [w, hγ0]
  have hw_eq : x₀ + ∫ s in (0 : ℝ)..t, fderiv ℝ (net.invFlow s) (γ s) (inputOp net.B (u s)) =
      w t := by
    rw [hftc, hw0]
    abel
  rw [hw_eq]
  exact (net.flow_invFlow t (γ t)).symm

/-- Forward representation for time-varying `L¹` controls (`rmk:on piecewise control`). -/
theorem HopfieldNetwork.forward_representation_of_eq_add_integral
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {x₀ : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntervalIntegrable u volume 0 T) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ∀ t ∈ Icc 0 T,
      γ t = x₀ + ∫ s in (0 : ℝ)..t, (net.drift (γ s) + inputOp net.B (u s))) :
    ∀ t ∈ Icc 0 T, γ t = net.invFlow (T - t) (net.flow T x₀ + ∫ s in (0 : ℝ)..t,
      fderiv ℝ (net.flow (T - s)) (γ s) (inputOp net.B (u s))) := by
  have hγ_ac := net.absolutelyContinuousOnInterval_of_eq_add_integral hT hu hγ
  have hγ_ae := ae_hasDerivAt_of_eq_add_integral net hT hu hγ
  have hγ0 : γ 0 = x₀ := by simpa using hγ 0 ⟨le_rfl, hT⟩
  intro t ht
  have hγ_ac_t : AbsolutelyContinuousOnInterval γ 0 t := hγ_ac.mono (by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc le_rfl ht.2)
  have hγ_ac_n := ac_piLp_to_normed hγ_ac_t
  have hτ_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ T - s) 0 t :=
    ((LipschitzWith.const T).sub LipschitzWith.id).lipschitzOnWith.absolutelyContinuousOnInterval
  let w : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ net.flow (T - s) (γ s)
  have hw_ac : @AbsolutelyContinuousOnInterval (EuclideanSpace ℝ (Fin d))
      NormedAddCommGroup.toSeminormedAddCommGroup.toPseudoMetricSpace w 0 t := by
    have hcomp := (hτ_ac.prodMk hγ_ac_n).comp_of_contDiffAt
      (φ := Function.uncurry net.flow)
      fun _ _ ↦ (net.contDiff_flow_uncurry.of_le (by norm_num)).contDiffAt
    exact hcomp
  have hw_ae : ∀ᵐ s, s ∈ uIoc 0 t →
      HasDerivAt w (fderiv ℝ (net.flow (T - s)) (γ s) (inputOp net.B (u s))) s := by
    filter_upwards [hγ_ae] with s hs hs_mem
    have hs_Icc : s ∈ Icc 0 T := by
      rw [uIoc_of_le ht.1] at hs_mem
      exact ⟨hs_mem.1.le, hs_mem.2.trans ht.2⟩
    have hτ : HasDerivAt (fun r : ℝ ↦ T - r) (-1) s := (hasDerivAt_id s).const_sub T
    have hcomp := net.hasDerivAt_flow_comp hτ (hs hs_Icc)
    refine hcomp.congr_deriv ?_
    simp only [neg_one_smul, map_add, net.fderiv_flow_drift (T - s) (γ s)]
    abel
  have hftc := AbsolutelyContinuousOnInterval.integral_eq_sub_of_ae_hasDerivAt hw_ac hw_ae
  have hw0 : w 0 = net.flow T x₀ := by simp [w, hγ0]
  have hw_eq : net.flow T x₀ +
      ∫ s in (0 : ℝ)..t, fderiv ℝ (net.flow (T - s)) (γ s) (inputOp net.B (u s)) = w t := by
    rw [hftc, hw0]
    abel
  rw [hw_eq]
  exact (net.invFlow_flow (T - t) (γ t)).symm

/-- Two-piece `PiecewiseControl` realization of `stepControl τ T u` with switch time `T - τ`. -/
def stepPiecewiseControl {k : ℕ} {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (u : EuclideanSpace ℝ (Fin k)) : PiecewiseControl k T where
  pieces := 1
  times := ![0, T - τ, T]
  values := ![0, u]
  times_zero := rfl
  times_last := rfl
  times_mono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

theorem stepPiecewiseControl_def {k : ℕ} {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (u : EuclideanSpace ℝ (Fin k)) :
    stepPiecewiseControl hτ hτT u =
      { pieces := 1
        times := ![0, T - τ, T]
        values := ![0, u]
        times_zero := rfl
        times_last := rfl
        times_mono := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith } := by rfl

@[simp]
theorem stepPiecewiseControl_pieces {k : ℕ} {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (u : EuclideanSpace ℝ (Fin k)) :
    (stepPiecewiseControl hτ hτT u).pieces = 1 := by rfl

@[simp]
theorem stepPiecewiseControl_times_zero {k : ℕ} {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (u : EuclideanSpace ℝ (Fin k)) :
    (stepPiecewiseControl hτ hτT u).times 0 = 0 := by rfl

@[simp]
theorem stepPiecewiseControl_times_one {k : ℕ} {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (u : EuclideanSpace ℝ (Fin k)) :
    (stepPiecewiseControl hτ hτT u).times 1 = T - τ := by rfl

@[simp]
theorem stepPiecewiseControl_times_two {k : ℕ} {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (u : EuclideanSpace ℝ (Fin k)) :
    (stepPiecewiseControl hτ hτT u).times 2 = T := by rfl

@[simp]
theorem stepPiecewiseControl_values_zero {k : ℕ} {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (u : EuclideanSpace ℝ (Fin k)) :
    (stepPiecewiseControl hτ hτT u).values 0 = 0 := by rfl

@[simp]
theorem stepPiecewiseControl_values_one {k : ℕ} {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (u : EuclideanSpace ℝ (Fin k)) :
    (stepPiecewiseControl hτ hτT u).values 1 = u := by rfl

/-- Terminal state of `stepStateSol` matches `piecewiseTerminalState` on
`stepPiecewiseControl`. -/
theorem HopfieldNetwork.stepStateSol_eq_piecewiseTerminalState {τ T : ℝ} (hτ : 0 < τ)
    (hτT : τ ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    net.stepStateSol τ T x₀ u T =
      net.piecewiseTerminalState (stepPiecewiseControl hτ.le hτT u) x₀ := by
  let pc := stepPiecewiseControl hτ.le hτT u
  have hlast : Fin.last (pc.pieces + 1) = ⟨2, by simp [pc]⟩ := by
    ext
    simp [pc]
  have hterm :
      net.piecewiseTerminalState pc x₀ = net.piecewiseNodeState pc x₀ ⟨2, by simp [pc]⟩ := by
    rw [net.piecewiseTerminalState_def, hlast]
  have h2 : net.piecewiseNodeState pc x₀ ⟨2, by simp [pc]⟩ =
      net.stateSol (pc.values ⟨1, by simp [pc]⟩)
        (pc.times ⟨2, by simp [pc]⟩ - pc.times ⟨1, by simp [pc]⟩)
        (net.piecewiseNodeState pc x₀ ⟨1, by simp [pc]⟩) :=
    net.piecewiseNodeState_succ pc x₀ (j := 1) (by simp [pc])
  have h1 : net.piecewiseNodeState pc x₀ ⟨1, by simp [pc]⟩ =
      net.stateSol (pc.values ⟨0, by simp [pc]⟩)
        (pc.times ⟨1, by simp [pc]⟩ - pc.times ⟨0, by simp [pc]⟩)
        (net.piecewiseNodeState pc x₀ ⟨0, by simp [pc]⟩) :=
    net.piecewiseNodeState_succ pc x₀ (j := 0) (by simp [pc])
  have h0 : net.piecewiseNodeState pc x₀ ⟨0, by simp [pc]⟩ = x₀ :=
    net.piecewiseNodeState_zero pc x₀ (by simp [pc])
  have hv1 : pc.values ⟨1, by simp [pc]⟩ = u := by rfl
  have hv0 : pc.values ⟨0, by simp [pc]⟩ = 0 := by rfl
  have ht2 : pc.times ⟨2, by simp [pc]⟩ = T := by rfl
  have ht1 : pc.times ⟨1, by simp [pc]⟩ = T - τ := by rfl
  have ht0 : pc.times ⟨0, by simp [pc]⟩ = 0 := by rfl
  rw [hterm, h2, h1, h0, hv1, hv0, ht2, ht1, ht0, sub_zero, net.stateSol_zero_control,
    net.stepStateSol_final hτ hτT x₀ u]
  ring_nf

/-- Endpoint of `stepStateSol` (`0 < τ ≤ T`) equals `net.stateSol u τ (net.flow (T - τ) x₀)`. -/
theorem HopfieldNetwork.stepStateSol_eq_stateSol_flow {τ T : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    net.stepStateSol τ T x₀ u T = net.stateSol u τ (net.flow (T - τ) x₀) :=
  net.stepStateSol_final hτ hτT x₀ u

/-- Interval integrability of the two-piece step control `stepControl τ T u`. -/
theorem intervalIntegrable_stepControl {k : ℕ} (τ T : ℝ) (u : EuclideanSpace ℝ (Fin k))
    (a b : ℝ) : IntervalIntegrable (stepControl τ T u) volume a b := by
  have hind : stepControl τ T u = Set.indicator (Ioi (T - τ)) fun _ ↦ u := by
    ext s
    by_cases hs : s ≤ T - τ
    · simp [stepControl_of_le u hs, Set.notMem_Ioi.mpr hs]
    · have hgt : T - τ < s := lt_of_not_ge hs
      simp [hgt]
  rw [hind]
  refine intervalIntegrable_iff.mpr ?_
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioi

/-- `stepStateSol` solves the integral equation driven by `stepControl τ T u` on `[0, T]`. -/
theorem HopfieldNetwork.stepStateSol_eq_integral_stepControl {τ T : ℝ} (hτ : 0 ≤ τ)
    (hτT : τ ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    ∀ t ∈ Icc 0 T, net.stepStateSol τ T x₀ u t = x₀ + ∫ s in (0 : ℝ)..t,
      (net.drift (net.stepStateSol τ T x₀ u s) + inputOp net.B (stepControl τ T u s)) := by
  let γ := net.stepStateSol τ T x₀ u
  let f : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    net.drift (γ s) + inputOp net.B (stepControl τ T u s)
  have hT : 0 ≤ T := hτ.trans hτT
  have hf_int : IntervalIntegrable f volume 0 T := by
    have hd : IntervalIntegrable (fun s ↦ net.drift (γ s)) volume 0 T :=
      (net.lipschitzWith_drift_base.continuous.comp
        (net.continuous_stepStateSol τ T x₀ u)).intervalIntegrable 0 T
    have hB : IntervalIntegrable (fun s ↦ inputOp net.B (stepControl τ T u s)) volume 0 T := by
      rw [intervalIntegrable_iff]
      exact (inputOp net.B).integrable_comp
        (intervalIntegrable_iff.mp (intervalIntegrable_stepControl τ T u 0 T))
    exact hd.add hB
  have h_le : ∀ t ∈ Icc 0 (T - τ), γ t = x₀ + ∫ s in (0 : ℝ)..t, f s := by
    intro t ht
    have hcongr : ∫ s in (0 : ℝ)..t, f s =
        ∫ s in (0 : ℝ)..t, net.drift (net.flow s x₀) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [uIoc_of_le ht.1] at hs
      have hs_le : s ≤ T - τ := hs.2.trans ht.2
      simp [f, γ, net.stepStateSol_of_le hτT x₀ u hs_le, stepControl_of_le u hs_le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ net.hasDerivAt_flow x₀ s)
      ((net.lipschitzWith_drift_base.continuous.comp
        (net.flow.continuous continuous_id continuous_const)).intervalIntegrable 0 t)
    rw [hcongr, hftc, net.flow_zero]
    change γ t = x₀ + (net.flow t x₀ - x₀)
    dsimp only [γ]
    rw [net.stepStateSol_of_le hτT x₀ u ht.2]
    abel
  intro t ht
  rcases le_or_gt t (T - τ) with hle | hgt
  · exact h_le t ⟨ht.1, hle⟩
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set (by
        rw [uIcc_of_le (sub_nonneg.mpr hτT), uIcc_of_le hT]
        exact Icc_subset_Icc le_rfl (sub_le_self T hτ)))
      (hf_int.mono_set (by
        rw [uIcc_of_le hgt.le, uIcc_of_le hT]
        exact Icc_subset_Icc (sub_nonneg.mpr hτT) ht.2))
    let η : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
      net.stateSol u (s - (T - τ)) (net.flow (T - τ) x₀)
    have hη_deriv : ∀ s : ℝ, HasDerivAt η (net.drift (η s) + inputOp net.B u) s := fun s ↦ by
      have hsub : HasDerivAt (fun r : ℝ ↦ r - (T - τ)) 1 s := (hasDerivAt_id s).sub_const (T - τ)
      simpa [η, Function.comp_def] using (net.hasDerivAt_stateSol u (net.flow (T - τ) x₀)
        (s - (T - τ))).scomp s hsub
    have hη_int : IntervalIntegrable (fun s ↦ net.drift (η s) + inputOp net.B u)
        volume (T - τ) t :=
      (((net.lipschitzWith_drift_base.continuous.comp
        ((net.continuous_stateSol u _).comp (continuous_id.sub continuous_const))).add
        continuous_const).intervalIntegrable (T - τ) t)
    have hcongr2 : ∫ s in (T - τ)..t, f s =
        ∫ s in (T - τ)..t, (net.drift (η s) + inputOp net.B u) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [uIoc_of_le hgt.le] at hs
      simp [f, γ, η, net.stepStateSol_of_gt hτT x₀ u hs.1, stepControl_of_gt u hs.1]
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hη_deriv s) hη_int
    have h1 := h_le (T - τ) ⟨sub_nonneg.mpr hτT, le_rfl⟩
    have hγ_switch : γ (T - τ) = net.flow (T - τ) x₀ := net.stepStateSol_of_le hτT x₀ u le_rfl
    rw [hγ_switch] at h1
    have hγt : γ t = η t := net.stepStateSol_of_gt hτT x₀ u hgt
    have hη0 : η (T - τ) = net.flow (T - τ) x₀ := by simp [η]
    change γ t = x₀ + ∫ s in (0 : ℝ)..t, f s
    rw [← hsplit, hcongr2, hftc2, hη0, ← hγt]
    have h1' : ∫ s in (0 : ℝ)..(T - τ), f s = net.flow (T - τ) x₀ - x₀ :=
      eq_sub_of_add_eq' h1.symm
    rw [h1']
    abel

private lemma intervalIntegral_clm_stepControl {d k : ℕ} {τ T t : ℝ} (hτ : 0 ≤ τ)
    (hτT : τ ≤ T) (ht : t ∈ Icc (T - τ) T)
    {F : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hF : Continuous F)
    (B : Matrix (Fin d) (Fin k) ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    (∫ s in (0 : ℝ)..t, F s (inputOp B (stepControl τ T u s))) =
      ∫ s in (T - τ)..t, F s (inputOp B u) := by
  have hT : 0 ≤ T := hτ.trans hτT
  let g₀ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ F s (inputOp B u)
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ F s (inputOp B (stepControl τ T u s))
  have hg₀_cont : Continuous g₀ := hF.clm_apply continuous_const
  have hg_ind : g = Set.indicator (Ioi (T - τ)) g₀ := by
    ext s
    by_cases hs : s ≤ T - τ
    · simp [g, g₀, stepControl_of_le u hs, Set.notMem_Ioi.mpr hs]
    · have hgt : T - τ < s := lt_of_not_ge hs
      simp [g, g₀, hgt]
  have hg_int : IntervalIntegrable g volume 0 T := by
    rw [hg_ind, intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact ((hg₀_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator
      measurableSet_Ioi)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_int.mono_set (by
      rw [uIcc_of_le (sub_nonneg.mpr hτT), uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl (sub_le_self T hτ)))
    (hg_int.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc (sub_nonneg.mpr hτT) ht.2))
  have h0 : ∫ s in (0 : ℝ)..(T - τ), g s = 0 := by
    have hzero : ∫ s in (0 : ℝ)..(T - τ), g s =
        ∫ _s in (0 : ℝ)..(T - τ), (0 : EuclideanSpace ℝ (Fin d)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [uIoc_of_le (sub_nonneg.mpr hτT)] at hs
      simp [g, stepControl_of_le u hs.2]
    simpa using hzero
  have h1 : ∫ s in (T - τ)..t, g s = ∫ s in (T - τ)..t, g₀ s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [uIoc_of_le ht.1] at hs
    simp [g, g₀, stepControl_of_gt u hs.1]
  rw [← hsplit, h0, zero_add, h1]

/-- Forward representation on `[T - τ, T]` for the two-piece step control trajectory
(`ss:proof of forward implicit nominal-state synthesis step function`). -/
theorem HopfieldNetwork.stepStateSol_forward_representation_on {τ T : ℝ} (hτ : 0 ≤ τ)
    (hτT : τ ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    ∀ t ∈ Icc (T - τ) T, net.stepStateSol τ T x₀ u t =
      net.invFlow (T - t) (net.flow T x₀ + ∫ s in (T - τ)..t,
        fderiv ℝ (net.flow (T - s)) (net.stepStateSol τ T x₀ u s) (inputOp net.B u)) := by
  have hT : 0 ≤ T := hτ.trans hτT
  have hf := net.forward_representation_of_eq_add_integral hT
    (intervalIntegrable_stepControl τ T u 0 T)
    (net.stepStateSol_eq_integral_stepControl hτ hτT x₀ u)
  have hF : Continuous fun s ↦
      fderiv ℝ (net.flow (T - s)) (net.stepStateSol τ T x₀ u s) :=
    net.continuous_uncurry_fderiv_flow.comp
      ((continuous_const.sub continuous_id).prodMk (net.continuous_stepStateSol τ T x₀ u))
  intro t ht
  have hrep := hf t ⟨(sub_nonneg.mpr hτT).trans ht.1, ht.2⟩
  rwa [intervalIntegral_clm_stepControl hτ hτT ht hF net.B u] at hrep

/-- Terminal forward representation for `stepStateSol` at `t = T`:
`x_τ(T) = φ_T(x₀) + ∫_{T-τ}^T Dφ_{T-s}(x_τ(s)) B u ds`
(`ss:proof of forward implicit nominal-state synthesis step function`). -/
theorem HopfieldNetwork.stepStateSol_forward_representation {τ T : ℝ} (hτ : 0 < τ)
    (hτT : τ ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    net.stepStateSol τ T x₀ u T =
      net.flow T x₀ + ∫ s in (T - τ)..T,
        fderiv ℝ (net.flow (T - s)) (net.stepStateSol τ T x₀ u s) (inputOp net.B u) := by
  have h := net.stepStateSol_forward_representation_on hτ.le hτT x₀ u T
    ⟨sub_le_self T hτ.le, le_rfl⟩
  simpa only [sub_self, net.invFlow_zero] using h

/-- Backward representation on `[T - τ, T]` for the two-piece step control trajectory. -/
theorem HopfieldNetwork.stepStateSol_backward_representation_on {τ T : ℝ} (hτ : 0 ≤ τ)
    (hτT : τ ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    ∀ t ∈ Icc (T - τ) T, net.stepStateSol τ T x₀ u t =
      net.flow t (x₀ + ∫ s in (T - τ)..t,
        fderiv ℝ (net.invFlow s) (net.stepStateSol τ T x₀ u s) (inputOp net.B u)) := by
  have hT : 0 ≤ T := hτ.trans hτT
  have hb := net.backward_representation_of_eq_add_integral hT
    (intervalIntegrable_stepControl τ T u 0 T)
    (net.stepStateSol_eq_integral_stepControl hτ hτT x₀ u)
  have hF : Continuous fun s ↦
      fderiv ℝ (net.invFlow s) (net.stepStateSol τ T x₀ u s) :=
    net.continuous_uncurry_fderiv_invFlow.comp
      (continuous_id.prodMk (net.continuous_stepStateSol τ T x₀ u))
  intro t ht
  have hrep := hb t ⟨(sub_nonneg.mpr hτT).trans ht.1, ht.2⟩
  rwa [intervalIntegral_clm_stepControl hτ hτT ht hF net.B u] at hrep

/-- Terminal backward representation for `stepStateSol` at `t = T`:
`x_τ(T) = φ_T(x₀ + ∫_{T-τ}^T Dψ_s(x_τ(s)) B u ds)`. -/
theorem HopfieldNetwork.stepStateSol_backward_representation {τ T : ℝ} (hτ : 0 < τ)
    (hτT : τ ≤ T) (x₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    net.stepStateSol τ T x₀ u T =
      net.flow T (x₀ + ∫ s in (T - τ)..T,
        fderiv ℝ (net.invFlow s) (net.stepStateSol τ T x₀ u s) (inputOp net.B u)) :=
  net.stepStateSol_backward_representation_on hτ.le hτT x₀ u T ⟨sub_le_self T hτ.le, le_rfl⟩

end TimeVaryingAndStepControl

end Papers.arxiv_2410_17199
