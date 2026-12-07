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

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Papers.arxiv_2410_17199.Defs
public import Papers.arxiv_2410_17199.FlowEstimates

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Second Spatial Derivative of the Flow, Duhamel Bounds, and Variational Commutation

This file establishes the joint `C¹` regularity and second spatial derivative `D²φ_t`, `D²ψ_t` of
the autonomous Hopfield RNN flow and inverse flow, the chain rule for `t ↦ Dφ_{γ(t)}(b(t))`,
the second-order variational ODE, a general inhomogeneous Duhamel formula for
`ODE.l1LinearPropagator`, exponential bounds on `‖D²φ_t‖` and `‖D²φ_{γ(t)}(y)‖`, and the
drift-flow variational commutation identity (`lem:on the SC`). All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_17199.HopfieldNetwork.flowSecondDeriv`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.invFlowSecondDeriv`: second spatial Fréchet
  derivatives `D²φ_t` and `D²ψ_t`.
* `Papers.arxiv_2410_17199.HopfieldNetwork.contDiff_flow_fderiv_uncurry`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.continuous_flowSecondDeriv_uncurry`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.isSymmSndFDerivAt_flow`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.hasDerivAt_fderiv_flow_comp`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.flowSecondDeriv_eq_integral`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.hasDerivAt_flowSecondDeriv`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.hasDerivAt_invFlowSecondDeriv`: joint regularity,
  symmetry, time-reparameterized chain rule, and second-order variational ODEs.
* `Papers.arxiv_2410_17199.duhamel_l1LinearPropagator`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.norm_flowSecondDeriv_le`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.norm_invFlowSecondDeriv_le`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.norm_flowSecondDeriv_comp_le`: Duhamel variation
  of constants for `ODE.l1LinearPropagator` and exponential bounds on `D²φ_t`, `D²ψ_t`, and
  `D²φ_{γ(t)}(y)`.
* `Papers.arxiv_2410_17199.HopfieldNetwork.driftDeriv_comp_fderiv_flow`,
  `Papers.arxiv_2410_17199.HopfieldNetwork.fderiv_drift_flow_eq`: variational commutation
  identity (`lem:on the SC`).

## Source correspondence

* `tamekue2024control.tex` (`arXiv:2410.17199v2`):
  * Appendix A, `\label{lem:general estimates flows}` Part 2 (L1026–1069):
    `norm_flowSecondDeriv_le`, `norm_flowSecondDeriv_comp_le`.
  * Appendix C, `\label{lem:on the SC}` (L1393–1432): `driftDeriv_comp_fderiv_flow`,
    `fderiv_drift_flow_eq`.

## Formalization Notes

None for the results in this file.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff Topology

public section

namespace Papers.arxiv_2410_17199

section SecondDerivRegularity

variable {d k : ℕ} (net : HopfieldNetwork d k)

/-- Second spatial Fréchet derivative `D²φ_t(x)` of the autonomous flow. -/
noncomputable def HopfieldNetwork.flowSecondDeriv (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ (fun y ↦ fderiv ℝ (net.flow t) y) x

theorem HopfieldNetwork.flowSecondDeriv_def (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    net.flowSecondDeriv t x = fderiv ℝ (fun y ↦ fderiv ℝ (net.flow t) y) x := by
  rfl

@[simp]
theorem HopfieldNetwork.flowSecondDeriv_apply (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    net.flowSecondDeriv t x v = fderiv ℝ (fun y ↦ fderiv ℝ (net.flow t) y) x v := by
  rfl

/-- Second spatial Fréchet derivative `D²ψ_t(x)` of the inverse autonomous flow. -/
noncomputable def HopfieldNetwork.invFlowSecondDeriv (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ (fun y ↦ fderiv ℝ (net.invFlow t) y) x

theorem HopfieldNetwork.invFlowSecondDeriv_def (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    net.invFlowSecondDeriv t x = fderiv ℝ (fun y ↦ fderiv ℝ (net.invFlow t) y) x := by
  rfl

@[simp]
theorem HopfieldNetwork.invFlowSecondDeriv_apply (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    net.invFlowSecondDeriv t x v = fderiv ℝ (fun y ↦ fderiv ℝ (net.invFlow t) y) x v := by
  rfl

theorem HopfieldNetwork.invFlowSecondDeriv_eq_flowSecondDeriv_neg (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    net.invFlowSecondDeriv t x = net.flowSecondDeriv (-t) x := by
  simp only [HopfieldNetwork.invFlowSecondDeriv_def, HopfieldNetwork.flowSecondDeriv_def]
  have hfun : (fun y ↦ fderiv ℝ (net.invFlow t) y) = fun y ↦ fderiv ℝ (net.flow (-t)) y :=
    funext fun y ↦ by
      have hfl : net.invFlow t = net.flow (-t) := funext fun z ↦ net.invFlow_def t z
      rw [hfl]
  rw [hfun]

private lemma hasFDerivAt_prod_mk_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp

private theorem HopfieldNetwork.fderiv_flow_eq_comp_inr (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (net.flow t) x =
      (fderiv ℝ (Function.uncurry net.flow) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry net.flow) (t, x) :=
    (net.contDiff_flow_uncurry.differentiable (by norm_num)) (t, x)
  have hcomp : HasFDerivAt (net.flow t)
      ((fderiv ℝ (Function.uncurry net.flow) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x := by
    simpa [Function.comp_def] using
      hdiff.hasFDerivAt.comp x (hasFDerivAt_prod_mk_left t x)
  exact hcomp.fderiv

theorem HopfieldNetwork.contDiff_flow_fderiv_uncurry :
    ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (net.flow p.1) p.2) := by
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) (Function.uncurry net.flow) := by
    convert net.contDiff_flow_uncurry
    norm_num
  have hfd : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry net.flow)) :=
    (contDiff_succ_iff_fderiv.mp h2).2.2
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (net.flow p.1) p.2) =
      fun p ↦ (fderiv ℝ (Function.uncurry net.flow) p).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) :=
    funext fun p ↦ net.fderiv_flow_eq_comp_inr p.1 p.2
  rw [hfun]
  exact hfd.clm_comp contDiff_const

theorem HopfieldNetwork.contDiff_invFlow_fderiv_uncurry :
    ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (net.invFlow p.1) p.2) := by
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (net.invFlow p.1) p.2) =
      fun p ↦ fderiv ℝ (net.flow (-p.1)) p.2 :=
    funext fun ⟨t, x⟩ ↦ by
      have hfl : net.invFlow t = net.flow (-t) := funext fun y ↦ net.invFlow_def t y
      rw [hfl]
  rw [hfun]
  exact net.contDiff_flow_fderiv_uncurry.comp (contDiff_fst.neg.prodMk contDiff_snd)

theorem HopfieldNetwork.differentiable_fderiv_flow (t : ℝ) :
    Differentiable ℝ fun x : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (net.flow t) x :=
  (net.contDiff_flow_fderiv_uncurry.differentiable one_ne_zero).comp
    ((differentiable_const t).prodMk differentiable_id)

theorem HopfieldNetwork.differentiable_fderiv_invFlow (t : ℝ) :
    Differentiable ℝ fun x : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (net.invFlow t) x :=
  (net.contDiff_invFlow_fderiv_uncurry.differentiable one_ne_zero).comp
    ((differentiable_const t).prodMk differentiable_id)

theorem HopfieldNetwork.continuous_flowSecondDeriv_uncurry :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ net.flowSecondDeriv p.1 p.2 := by
  let F : ℝ × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun p ↦ fderiv ℝ (net.flow p.1) p.2
  have hF : ContDiff ℝ 1 F := net.contDiff_flow_fderiv_uncurry
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hF_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ net.flowSecondDeriv p.1 p.2) =
      fun p ↦ (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
    refine funext fun ⟨t, x⟩ ↦ ?_
    have hcomp : HasFDerivAt (fun y ↦ F (t, y))
        ((fderiv ℝ F (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x :=
      (hF_diff (t, x)).hasFDerivAt.comp x (hasFDerivAt_prod_mk_left t x)
    rw [HopfieldNetwork.flowSecondDeriv_def]
    exact hcomp.fderiv
  rw [heq]
  exact hF_cont.clm_comp continuous_const

theorem HopfieldNetwork.continuous_invFlowSecondDeriv_uncurry :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ net.invFlowSecondDeriv p.1 p.2 := by
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ net.invFlowSecondDeriv p.1 p.2) =
      fun p ↦ net.flowSecondDeriv (-p.1) p.2 :=
    funext fun ⟨t, x⟩ ↦ net.invFlowSecondDeriv_eq_flowSecondDeriv_neg t x
  rw [hfun]
  exact net.continuous_flowSecondDeriv_uncurry.comp (continuous_fst.neg.prodMk continuous_snd)

theorem HopfieldNetwork.continuous_flowSecondDeriv_time (x : EuclideanSpace ℝ (Fin d)) :
    Continuous fun t : ℝ ↦ net.flowSecondDeriv t x :=
  net.continuous_flowSecondDeriv_uncurry.comp (continuous_id.prodMk continuous_const)

theorem HopfieldNetwork.continuous_invFlowSecondDeriv_time (x : EuclideanSpace ℝ (Fin d)) :
    Continuous fun t : ℝ ↦ net.invFlowSecondDeriv t x :=
  net.continuous_invFlowSecondDeriv_uncurry.comp (continuous_id.prodMk continuous_const)

theorem HopfieldNetwork.flowSecondDeriv_zero (x : EuclideanSpace ℝ (Fin d)) :
    net.flowSecondDeriv 0 x = 0 := by
  rw [HopfieldNetwork.flowSecondDeriv_def]
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (net.flow 0) y) =
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
    funext net.fderiv_flow_zero
  rw [hfun, fderiv_fun_const]
  rfl

theorem HopfieldNetwork.invFlowSecondDeriv_zero (x : EuclideanSpace ℝ (Fin d)) :
    net.invFlowSecondDeriv 0 x = 0 := by
  rw [net.invFlowSecondDeriv_eq_flowSecondDeriv_neg, neg_zero]
  exact net.flowSecondDeriv_zero x

theorem HopfieldNetwork.isSymmSndFDerivAt_flow (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsSymmSndFDerivAt ℝ (net.flow t) x :=
  (net.contDiff_flow t).contDiffAt.isSymmSndFDerivAt (by simp)

theorem HopfieldNetwork.isSymmSndFDerivAt_invFlow (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsSymmSndFDerivAt ℝ (net.invFlow t) x :=
  (net.contDiff_invFlow t).contDiffAt.isSymmSndFDerivAt (by simp)

theorem HopfieldNetwork.flowSecondDeriv_comm (t : ℝ)
    (x v w : EuclideanSpace ℝ (Fin d)) :
    net.flowSecondDeriv t x v w = net.flowSecondDeriv t x w v := by
  simpa only [HopfieldNetwork.flowSecondDeriv_def] using
    (net.isSymmSndFDerivAt_flow t x).eq v w

theorem HopfieldNetwork.invFlowSecondDeriv_comm (t : ℝ)
    (x v w : EuclideanSpace ℝ (Fin d)) :
    net.invFlowSecondDeriv t x v w = net.invFlowSecondDeriv t x w v := by
  simpa only [HopfieldNetwork.invFlowSecondDeriv_def] using
    (net.isSymmSndFDerivAt_invFlow t x).eq v w

theorem HopfieldNetwork.continuous_driftSecondDeriv :
    Continuous net.driftSecondDeriv := by
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) net.drift := by
    convert net.contDiff_drift
    norm_num
  have hfd : ContDiff ℝ 1 (fderiv ℝ net.drift) :=
    (contDiff_succ_iff_fderiv.mp h2).2.2
  have hcont : Continuous (fderiv ℝ (fun z ↦ fderiv ℝ net.drift z)) :=
    hfd.continuous_fderiv one_ne_zero
  have hfun : fderiv ℝ (fun z ↦ fderiv ℝ net.drift z) = net.driftSecondDeriv :=
    funext net.fderiv_fderiv_drift
  rwa [hfun] at hcont

theorem HopfieldNetwork.hasDerivAt_fderiv_flow_comp {γ : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d)} {γ' : ℝ} {b' : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s ↦ fderiv ℝ (net.flow (γ s)) (b s))
      (γ' • ((fderiv ℝ net.drift (net.flow (γ t) (b t))).comp
          (fderiv ℝ (net.flow (γ t)) (b t))) +
        net.flowSecondDeriv (γ t) (b t) b') t := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : ℝ × E → (E →L[ℝ] E) := fun p ↦ fderiv ℝ (net.flow p.1) p.2
  have hF_diff : Differentiable ℝ F :=
    net.contDiff_flow_fderiv_uncurry.differentiable one_ne_zero
  have hpair : HasDerivAt (fun s ↦ (γ s, b s)) (γ', b') t := hγ.prodMk hb
  have hcomp : HasDerivAt (fun s ↦ F (γ s, b s)) (fderiv ℝ F (γ t, b t) (γ', b')) t := by
    simpa only [Function.comp_def] using
      (hF_diff (γ t, b t)).hasFDerivAt.comp_hasDerivAt t hpair
  have htime : fderiv ℝ F (γ t, b t) ((1 : ℝ), (0 : E)) =
      (fderiv ℝ net.drift (net.flow (γ t) (b t))).comp (fderiv ℝ (net.flow (γ t)) (b t)) := by
    have hp1 : HasDerivAt (fun s : ℝ ↦ (s, b t)) ((1 : ℝ), (0 : E)) (γ t) :=
      (hasDerivAt_id (γ t)).prodMk (hasDerivAt_const (γ t) (b t))
    have hd1 : HasDerivAt (fun s : ℝ ↦ F (s, b t))
        (fderiv ℝ F (γ t, b t) ((1 : ℝ), (0 : E))) (γ t) := by
      simpa only [Function.comp_def] using
        (hF_diff (γ t, b t)).hasFDerivAt.comp_hasDerivAt (γ t) hp1
    exact hd1.unique (net.hasDerivAt_fderiv_flow (b t) (γ t))
  have hspace : fderiv ℝ F (γ t, b t) ((0 : ℝ), b') = net.flowSecondDeriv (γ t) (b t) b' := by
    have hd2 : HasFDerivAt (fun y ↦ F (γ t, y))
        ((fderiv ℝ F (γ t, b t)).comp (ContinuousLinearMap.inr ℝ ℝ E)) (b t) :=
      (hF_diff (γ t, b t)).hasFDerivAt.comp (b t) (hasFDerivAt_prod_mk_left (γ t) (b t))
    rw [HopfieldNetwork.flowSecondDeriv_def]
    have hfd := congrArg (fun L : E →L[ℝ] (E →L[ℝ] E) ↦ L b') hd2.fderiv
    simpa [ContinuousLinearMap.comp_apply] using hfd.symm
  refine hcomp.congr_deriv ?_
  have hsplit : (γ', b') = γ' • ((1 : ℝ), (0 : E)) + ((0 : ℝ), b') := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, htime, hspace]

theorem HopfieldNetwork.hasDerivAt_fderiv_invFlow_comp {γ : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d)} {γ' : ℝ} {b' : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s ↦ fderiv ℝ (net.invFlow (γ s)) (b s))
      (-(γ' • ((fderiv ℝ net.drift (net.invFlow (γ t) (b t))).comp
          (fderiv ℝ (net.invFlow (γ t)) (b t)))) +
        net.invFlowSecondDeriv (γ t) (b t) b') t := by
  have hfun : (fun s ↦ fderiv ℝ (net.invFlow (γ s)) (b s)) =
      fun s ↦ fderiv ℝ (net.flow (-γ s)) (b s) :=
    funext fun s ↦ by
      have hfl : net.invFlow (γ s) = net.flow (-γ s) := funext fun y ↦ net.invFlow_def (γ s) y
      rw [hfl]
  rw [hfun]
  have h := net.hasDerivAt_fderiv_flow_comp hγ.neg hb
  refine h.congr_deriv ?_
  have hfl : net.flow (-γ t) = net.invFlow (γ t) := funext fun y ↦ (net.invFlow_def (γ t) y).symm
  simp only [Pi.neg_apply, neg_smul]
  rw [net.invFlowSecondDeriv_eq_flowSecondDeriv_neg, hfl]

private lemma continuous_secondDerivVarIntegrand (x : EuclideanSpace ℝ (Fin d)) :
    Continuous fun s : ℝ ↦
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d))).flip (fderiv ℝ (net.flow s) x)).comp
        ((net.driftSecondDeriv (net.flow s x)).comp (fderiv ℝ (net.flow s) x)) +
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)) (fderiv ℝ net.drift (net.flow s x))).comp
        (net.flowSecondDeriv s x) := by
  let E := EuclideanSpace ℝ (Fin d)
  have h1 : Continuous fun s ↦ fderiv ℝ (net.flow s) x := net.continuous_fderiv_flow x
  have h2 : Continuous fun s ↦ net.driftSecondDeriv (net.flow s x) :=
    net.continuous_driftSecondDeriv.comp (net.flow.continuous continuous_id continuous_const)
  have h3 : Continuous fun s ↦ fderiv ℝ net.drift (net.flow s x) :=
    net.continuous_fderiv_drift.comp (net.flow.continuous continuous_id continuous_const)
  have h4 : Continuous fun s ↦ net.flowSecondDeriv s x := net.continuous_flowSecondDeriv_time x
  have hflip : Continuous fun s ↦ (ContinuousLinearMap.compL ℝ E E E).flip
      (fderiv ℝ (net.flow s) x) :=
    (ContinuousLinearMap.compL ℝ E E E).flip.continuous.comp h1
  have hcompL : Continuous fun s ↦ ContinuousLinearMap.compL ℝ E E E
      (fderiv ℝ net.drift (net.flow s x)) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous.comp h3
  exact (hflip.clm_comp (h2.clm_comp h1)).add (hcompL.clm_comp h4)

theorem HopfieldNetwork.flowSecondDeriv_eq_integral (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    net.flowSecondDeriv t x = ∫ s in (0 : ℝ)..t,
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d))).flip (fderiv ℝ (net.flow s) x)).comp
        ((net.driftSecondDeriv (net.flow s x)).comp (fderiv ℝ (net.flow s) x)) +
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)) (fderiv ℝ net.drift (net.flow s x))).comp
        (net.flowSecondDeriv s x) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : E → ℝ → (E →L[ℝ] E) :=
    fun y s ↦ (fderiv ℝ net.drift (net.flow s y)).comp (fderiv ℝ (net.flow s) y)
  have hflow_cd : ContDiff ℝ 1 (fun p : E × ℝ ↦ net.flow p.2 p.1) :=
    (net.contDiff_flow_uncurry.of_le (by norm_num)).comp (contDiff_snd.prodMk contDiff_fst)
  have hdrift_cd : ContDiff ℝ 1 (fderiv ℝ net.drift) := by
    have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) net.drift := by
      convert net.contDiff_drift
      norm_num
    exact (contDiff_succ_iff_fderiv.mp h2).2.2
  have hF_cd : ContDiff ℝ 1 F.uncurry := by
    have h1 : ContDiff ℝ 1 (fun p : E × ℝ ↦ fderiv ℝ net.drift (net.flow p.2 p.1)) :=
      hdrift_cd.comp hflow_cd
    have h2 : ContDiff ℝ 1 (fun p : E × ℝ ↦ fderiv ℝ (net.flow p.2) p.1) :=
      net.contDiff_flow_fderiv_uncurry.comp (contDiff_snd.prodMk contDiff_fst)
    exact h1.clm_comp h2
  have hI : HasFDerivAt (fun y ↦ ∫ s in (0 : ℝ)..t, F y s)
      (∫ s in (0 : ℝ)..t, fderiv ℝ (fun y ↦ F y s) x) x :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn Filter.univ_mem hF_cd.contDiffOn
  have hid_eq : (fun y : E ↦ fderiv ℝ (net.flow t) y) =
      fun y ↦ ContinuousLinearMap.id ℝ E + ∫ s in (0 : ℝ)..t, F y s :=
    funext fun y ↦ by
      have h1 := TauCeti.fderiv_flowOfLipschitz_eq_id_add_integral net.lipschitzWith_drift_base
        (net.contDiff_drift.of_le (by norm_num)) y t
      simpa only [← HopfieldNetwork.flow_def] using h1
  have hderiv : HasFDerivAt (fun y ↦ fderiv ℝ (net.flow t) y)
      (∫ s in (0 : ℝ)..t, fderiv ℝ (fun y ↦ F y s) x) x := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) (ContinuousLinearMap.id ℝ E) x).add hI
    rw [zero_add] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ hid_eq ▸ rfl)
  rw [HopfieldNetwork.flowSecondDeriv_def, hderiv.fderiv]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hc : HasFDerivAt (fun y ↦ fderiv ℝ net.drift (net.flow s y))
      ((net.driftSecondDeriv (net.flow s x)).comp (fderiv ℝ (net.flow s) x)) x :=
    (net.hasFDerivAt_fderiv_drift (net.flow s x)).comp x
      ((net.differentiable_flow s x).hasFDerivAt)
  have hd : HasFDerivAt (fun y ↦ fderiv ℝ (net.flow s) y) (net.flowSecondDeriv s x) x :=
    (net.differentiable_fderiv_flow s x).hasFDerivAt
  rw [(hc.clm_comp hd).fderiv, add_comm]

theorem HopfieldNetwork.flowSecondDeriv_eq_integral_apply (t : ℝ)
    (x h : EuclideanSpace ℝ (Fin d)) :
    net.flowSecondDeriv t x h = ∫ s in (0 : ℝ)..t,
      (net.driftSecondDeriv (net.flow s x) (fderiv ℝ (net.flow s) x h)).comp
          (fderiv ℝ (net.flow s) x) +
        (fderiv ℝ net.drift (net.flow s x)).comp (net.flowSecondDeriv s x h) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ev : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.apply ℝ (E →L[ℝ] E) h
  have hint : IntervalIntegrable (fun s : ℝ ↦
      ((ContinuousLinearMap.compL ℝ E E E).flip (fderiv ℝ (net.flow s) x)).comp
          ((net.driftSecondDeriv (net.flow s x)).comp (fderiv ℝ (net.flow s) x)) +
        (ContinuousLinearMap.compL ℝ E E E (fderiv ℝ net.drift (net.flow s x))).comp
          (net.flowSecondDeriv s x)) MeasureTheory.volume 0 t :=
    (continuous_secondDerivVarIntegrand net x).intervalIntegrable 0 t
  have hev := congrArg ev (net.flowSecondDeriv_eq_integral t x)
  rw [← ev.intervalIntegral_comp_comm hint] at hev
  simpa only [ev, ContinuousLinearMap.apply_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply] using hev

theorem HopfieldNetwork.hasDerivAt_flowSecondDeriv (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s ↦ net.flowSecondDeriv s x)
      (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d))).flip (fderiv ℝ (net.flow t) x)).comp
          ((net.driftSecondDeriv (net.flow t x)).comp (fderiv ℝ (net.flow t) x)) +
        (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d)) (fderiv ℝ net.drift (net.flow t x))).comp
          (net.flowSecondDeriv t x)) t := by
  have h := ((continuous_secondDerivVarIntegrand net x).integral_hasStrictDerivAt 0 t).hasDerivAt
  convert h using 1
  exact funext fun s ↦ net.flowSecondDeriv_eq_integral s x

theorem HopfieldNetwork.hasDerivAt_invFlowSecondDeriv (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s ↦ net.invFlowSecondDeriv s x)
      (-(((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
              (EuclideanSpace ℝ (Fin d))).flip (fderiv ℝ (net.invFlow t) x)).comp
            ((net.driftSecondDeriv (net.invFlow t x)).comp (fderiv ℝ (net.invFlow t) x)) +
          (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
              (EuclideanSpace ℝ (Fin d)) (fderiv ℝ net.drift (net.invFlow t x))).comp
            (net.invFlowSecondDeriv t x))) t := by
  have h := (net.hasDerivAt_flowSecondDeriv x (-t)).scomp t (hasDerivAt_neg t)
  have hfun : (fun s ↦ net.flowSecondDeriv (-s) x) = fun s ↦ net.invFlowSecondDeriv s x :=
    funext fun s ↦ (net.invFlowSecondDeriv_eq_flowSecondDeriv_neg s x).symm
  rw [Function.comp_def, hfun] at h
  refine h.congr_deriv ?_
  have hfl : net.flow (-t) = net.invFlow t := funext fun y ↦ (net.invFlow_def t y).symm
  rw [neg_one_smul, hfl, ← net.invFlowSecondDeriv_eq_flowSecondDeriv_neg t x]

theorem HopfieldNetwork.hasDerivAt_flowSecondDeriv_comp {γ : ℝ → ℝ} {γ' : ℝ} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (y : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ net.flowSecondDeriv (γ s) y)
      (γ' • (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
              (EuclideanSpace ℝ (Fin d))).flip (fderiv ℝ (net.flow (γ t)) y)).comp
            ((net.driftSecondDeriv (net.flow (γ t) y)).comp (fderiv ℝ (net.flow (γ t)) y)) +
          (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
              (EuclideanSpace ℝ (Fin d)) (fderiv ℝ net.drift (net.flow (γ t) y))).comp
            (net.flowSecondDeriv (γ t) y))) t :=
  (net.hasDerivAt_flowSecondDeriv y (γ t)).scomp t hγ

end SecondDerivRegularity

section DuhamelAndFlowSecondDerivBounds

private lemma absolutelyContinuousOnInterval_clm_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : ℝ → F →L[ℝ] F} {H : ℝ → F} {a b : ℝ}
    (hU : AbsolutelyContinuousOnInterval U a b)
    (hH : AbsolutelyContinuousOnInterval H a b) :
    AbsolutelyContinuousOnInterval (fun r ↦ U r (H r)) a b := by
  obtain ⟨C, hC⟩ := hU.exists_bound
  obtain ⟨D, hD⟩ := hH.exists_bound
  have hC0 : 0 ≤ C := (norm_nonneg (U a)).trans (hC a left_mem_uIcc)
  have hD0 : 0 ≤ D := (norm_nonneg (H a)).trans (hD a left_mem_uIcc)
  change Tendsto _ _ (𝓝 0) at hU hH
  have hlim : Tendsto (fun E : ℕ × (ℕ → ℝ × ℝ) ↦
      C * (∑ i ∈ Finset.range E.1, dist (H (E.2 i).1) (H (E.2 i).2)) +
        D * (∑ i ∈ Finset.range E.1, dist (U (E.2 i).1) (U (E.2 i).2)))
      (AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b)) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hH.const_mul C).add (hU.const_mul D)
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) ?_ hlim
  rw [eventually_inf_principal]
  filter_upwards with ⟨n, I⟩ hnI
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hmem := hnI.1 i hi
  calc
    dist (U (I i).1 (H (I i).1)) (U (I i).2 (H (I i).2))
      ≤ dist (U (I i).1 (H (I i).1)) (U (I i).1 (H (I i).2)) +
          dist (U (I i).1 (H (I i).2)) (U (I i).2 (H (I i).2)) := dist_triangle _ _ _
    _ = ‖U (I i).1 (H (I i).1 - H (I i).2)‖ + ‖(U (I i).1 - U (I i).2) (H (I i).2)‖ := by
        simp only [dist_eq_norm, map_sub, sub_apply]
    _ ≤ ‖U (I i).1‖ * ‖H (I i).1 - H (I i).2‖ + ‖U (I i).1 - U (I i).2‖ * ‖H (I i).2‖ :=
        add_le_add ((U (I i).1).le_opNorm _) ((U (I i).1 - U (I i).2).le_opNorm _)
    _ ≤ C * dist (H (I i).1) (H (I i).2) + D * dist (U (I i).1) (U (I i).2) := by
        simp only [dist_eq_norm]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (hC _ hmem.1) (norm_nonneg _))
          ((mul_le_mul_of_nonneg_left (hD _ hmem.2) (norm_nonneg _)).trans_eq (mul_comm _ D))

/-- General Duhamel (variation-of-constants) formula for `ODE.l1LinearPropagator`. -/
theorem duhamel_l1LinearPropagator {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {A : ℝ → F →L[ℝ] F} {G W : ℝ → F} {a b : ℝ} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hW_cont : ContinuousOn W (Icc a b))
    (hW_deriv : ∀ s ∈ Ioo a b, HasDerivAt W (A s (W s) + G s) s) :
    W b = ODE.l1LinearPropagator A b a (W a) +
      ∫ s in a..b, ODE.l1LinearPropagator A b s (G s) := by
  have hA_meas : AEStronglyMeasurable A (MeasureTheory.volume.restrict (Icc a b)) :=
    hA.aestronglyMeasurable measurableSet_Icc
  have hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b) := hA.norm.integrableOn_Icc
  let U : ℝ → F →L[ℝ] F := fun r ↦ ODE.l1LinearPropagator A r a
  let V : ℝ → F →L[ℝ] F := fun s ↦ ODE.l1LinearPropagator A a s
  have hU_ac : AbsolutelyContinuousOnInterval U a b :=
    ODE.absolutelyContinuousOnInterval_l1LinearPropagator hab hA_meas hA_norm
      (left_mem_Icc.mpr hab)
  have hU_cont : ContinuousOn U (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact hU_ac.continuousOn
  have hUV : ∀ s ∈ Icc a b, V s * U s = 1 ∧ U s * V s = 1 := fun s hs ↦ by
    have hsub : uIcc a s ⊆ Icc a b := by
      rw [uIcc_of_le hs.1]
      exact Icc_subset_Icc_right hs.2
    have hAm : AEStronglyMeasurable A (MeasureTheory.volume.restrict (uIcc a s)) :=
      hA_meas.mono_set hsub
    have hAn : IntegrableOn (fun τ ↦ ‖A τ‖) (uIcc a s) := hA_norm.mono_set hsub
    refine ⟨?_, ?_⟩
    · simpa only [ContinuousLinearMap.mul_def] using ODE.l1LinearPropagator_comp_swap hAm hAn
    · simpa only [ContinuousLinearMap.mul_def] using
        ODE.l1LinearPropagator_comp_swap (uIcc_comm a s ▸ hAm) (uIcc_comm a s ▸ hAn)
  have hV_eq : ∀ s ∈ Icc a b, V s = Ring.inverse (U s) := fun s hs ↦ by
    let u : (F →L[ℝ] F)ˣ := ⟨U s, V s, (hUV s hs).2, (hUV s hs).1⟩
    exact (Ring.inverse_unit u).symm
  have hV_cont : ContinuousOn V (Icc a b) := by
    refine ContinuousOn.congr (f := fun s ↦ Ring.inverse (U s)) (fun s hs ↦ ?_) hV_eq
    let u : (F →L[ℝ] F)ˣ := ⟨U s, V s, (hUV s hs).2, (hUV s hs).1⟩
    have hcont : ContinuousAt Ring.inverse (U s) :=
      (contDiffAt_ringInverse ℝ (n := 0) u).continuousAt
    exact hcont.comp_continuousWithinAt (hU_cont s hs)
  have hVG_cont : ContinuousOn (fun s ↦ V s (G s)) (Icc a b) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn (hV_cont.prodMk hG)
  have hVG_int : IntegrableOn (fun s ↦ V s (G s)) (Icc a b) := hVG_cont.integrableOn_Icc
  have hVG_iv : IntervalIntegrable (fun s ↦ V s (G s)) MeasureTheory.volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hVG_int
  let H : ℝ → F := fun r ↦ W a + ∫ s in a..r, V s (G s)
  have hH_ac : AbsolutelyContinuousOnInterval H a b :=
    ((LipschitzWith.const (W a)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral' hVG_iv left_mem_uIcc)
  have hH_deriv : ∀ᵐ r ∂MeasureTheory.volume.restrict (Icc a b),
      HasDerivAt H (V r (G r)) r := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hVG_iv] with r hr_int hr
    exact (hr_int (uIcc_of_le hab ▸ hr) a left_mem_uIcc).const_add (W a)
  let Z : ℝ → F := fun r ↦ U r (H r)
  have hZ_ac : AbsolutelyContinuousOnInterval Z a b :=
    absolutelyContinuousOnInterval_clm_apply hU_ac hH_ac
  have hU_deriv := ODE.ae_hasDerivAt_l1LinearPropagator hab hA_meas hA_norm (left_mem_Icc.mpr hab)
  have hZ_deriv : ∀ᵐ r ∂MeasureTheory.volume.restrict (Icc a b),
      HasDerivAt Z (A r (Z r) + G r) r := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hU_deriv, hH_deriv] with r hr hrU hrH
    have hd := hrU.clm_apply hrH
    refine hd.congr_deriv ?_
    have h1 : (A r ∘L U r) (H r) = A r (Z r) := rfl
    have h2 : U r (V r (G r)) = G r := by
      have hmul : (U r * V r) (G r) = (1 : F →L[ℝ] F) (G r) := by
        rw [(hUV r hr).2]
      simpa [ContinuousLinearMap.mul_def] using hmul
    rw [h1, h2]
  have hW_int : ∀ r ∈ Icc a b, W r = W a + ∫ s in a..r, (A s (W s) + G s) := fun r hr ↦ by
    have hAG_cont : ContinuousOn (fun s ↦ A s (W s) + G s) (Icc a r) :=
      (isBoundedBilinearMap_apply.continuous.comp_continuousOn
        (hA.prodMk hW_cont)).add hG |>.mono (Icc_subset_Icc_right hr.2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      (hW_cont.mono (Icc_subset_Icc_right hr.2))
      (fun s hs ↦ hW_deriv s ⟨hs.1, hs.2.trans_le hr.2⟩)
      (hAG_cont.intervalIntegrable_of_Icc hr.1)
    rw [hftc]
    abel
  have hAG_int : IntegrableOn (fun s ↦ A s (W s) + G s) (Icc a b) :=
    (isBoundedBilinearMap_apply.continuous.comp_continuousOn (hA.prodMk hW_cont)).add hG
      |>.integrableOn_Icc
  obtain ⟨hW_ac, hW_deriv_ae⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      hAG_int).mpr hW_int
  let D : ℝ → F := fun r ↦ W r - Z r
  have hD_ac : AbsolutelyContinuousOnInterval D a b := hW_ac.sub hZ_ac
  have hD_deriv : ∀ᵐ r ∂MeasureTheory.volume.restrict (uIcc a b),
      HasDerivAt D (A r (D r)) r := by
    rw [uIcc_of_le hab]
    filter_upwards [hW_deriv_ae, hZ_deriv] with r hrW hrZ
    exact (hrW.sub hrZ).congr_deriv (by simp [D, map_sub])
  have hD_eq := ODE.eq_l1LinearPropagator_apply_of_ae_hasDerivAt
    (uIcc_of_le hab ▸ hA_meas) (uIcc_of_le hab ▸ hA_norm) hD_ac hD_deriv
  have hDa : D a = 0 := by
    simp [D, Z, U, H, ODE.l1LinearPropagator_self]
  rw [hDa, map_zero] at hD_eq
  have hWb : W b = Z b := sub_eq_zero.mp hD_eq
  rw [hWb]
  have hint_comm : U b (∫ s in a..b, V s (G s)) = ∫ s in a..b, U b (V s (G s)) :=
    ((U b).intervalIntegral_comp_comm hVG_iv).symm
  change U b (W a + ∫ s in a..b, V s (G s)) = _
  rw [map_add, hint_comm]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hab] at hs
  have hcomp := ODE.l1LinearPropagator_comp hab hA_meas hA_norm hs (left_mem_Icc.mpr hab)
    (right_mem_Icc.mpr hab)
  exact congrArg (fun L : F →L[ℝ] F ↦ L (G s)) hcomp

private noncomputable def leftCompBilinCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E →L[ℝ] E) →L[ℝ] ((E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E)) :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] E)).comp
    (ContinuousLinearMap.compL ℝ E E E)

private lemma leftCompBilinCLM_apply_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) (W : E →L[ℝ] E →L[ℝ] E) (h : E) :
    (leftCompBilinCLM E M W) h = M.comp (W h) :=
  rfl

private lemma norm_leftCompBilinCLM_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) :
    ‖leftCompBilinCLM E M‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun W ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg M) (norm_nonneg W))
    fun h ↦ ?_
  rw [leftCompBilinCLM_apply_apply]
  calc
    ‖M.comp (W h)‖ ≤ ‖M‖ * ‖W h‖ := M.opNorm_comp_le (W h)
    _ ≤ ‖M‖ * (‖W‖ * ‖h‖) := by gcongr; exact W.le_opNorm h
    _ = ‖M‖ * ‖W‖ * ‖h‖ := by ring

private noncomputable def secondDerivForcing {d k : ℕ} (net : HopfieldNetwork d k)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
  let E := EuclideanSpace ℝ (Fin d)
  ((ContinuousLinearMap.compL ℝ E E E).flip (fderiv ℝ (net.flow s) y)).comp
    ((net.driftSecondDeriv (net.flow s y)).comp (fderiv ℝ (net.flow s) y))

private lemma continuous_secondDerivForcing {d k : ℕ} (net : HopfieldNetwork d k)
    (y : EuclideanSpace ℝ (Fin d)) :
    Continuous fun s ↦ secondDerivForcing net s y := by
  let E := EuclideanSpace ℝ (Fin d)
  have h1 : Continuous fun s ↦ fderiv ℝ (net.flow s) y := net.continuous_fderiv_flow y
  have h2 : Continuous fun s ↦ net.driftSecondDeriv (net.flow s y) :=
    net.continuous_driftSecondDeriv.comp (net.flow.continuous continuous_id continuous_const)
  have hflip : Continuous fun s ↦ (ContinuousLinearMap.compL ℝ E E E).flip
      (fderiv ℝ (net.flow s) y) :=
    (ContinuousLinearMap.compL ℝ E E E).flip.continuous.comp h1
  exact hflip.clm_comp (h2.clm_comp h1)

private lemma norm_secondDerivForcing_le {d k : ℕ} (net : HopfieldNetwork d k) [NeZero d]
    (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖secondDerivForcing net s y‖ ≤ net.secondDerivBound * ‖fderiv ℝ (net.flow s) y‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg net.secondDerivBound_nonneg (sq_nonneg _)) fun h ↦ ?_
  have happ : secondDerivForcing net s y h =
      (net.driftSecondDeriv (net.flow s y) (fderiv ℝ (net.flow s) y h)).comp
        (fderiv ℝ (net.flow s) y) :=
    rfl
  rw [happ]
  have h1 : ‖net.driftSecondDeriv (net.flow s y) (fderiv ℝ (net.flow s) y h)‖ ≤
      net.secondDerivBound * (‖fderiv ℝ (net.flow s) y‖ * ‖h‖) :=
    ((net.driftSecondDeriv (net.flow s y)).le_opNorm _).trans
      (mul_le_mul (net.norm_driftSecondDeriv_le (net.flow s y))
        ((fderiv ℝ (net.flow s) y).le_opNorm h) (norm_nonneg _) net.secondDerivBound_nonneg)
  calc
    ‖(net.driftSecondDeriv (net.flow s y) (fderiv ℝ (net.flow s) y h)).comp
          (fderiv ℝ (net.flow s) y)‖
      ≤ ‖net.driftSecondDeriv (net.flow s y) (fderiv ℝ (net.flow s) y h)‖ *
          ‖fderiv ℝ (net.flow s) y‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (net.secondDerivBound * (‖fderiv ℝ (net.flow s) y‖ * ‖h‖)) *
          ‖fderiv ℝ (net.flow s) y‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = net.secondDerivBound * ‖fderiv ℝ (net.flow s) y‖ ^ 2 * ‖h‖ := by ring

variable {d k : ℕ} (net : HopfieldNetwork d k)

private lemma norm_flowSecondDeriv_signed_le [NeZero d] {ε T : ℝ} (hε : |ε| = 1)
    (hT : 0 ≤ T) (y : EuclideanSpace ℝ (Fin d)) :
    ‖net.flowSecondDeriv (ε * T) y‖ ≤
      net.secondDerivBound * T * Real.exp (2 * net.driftLipschitzConst * T) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F := E →L[ℝ] E →L[ℝ] E
  let A : ℝ → F →L[ℝ] F :=
    fun s ↦ ε • leftCompBilinCLM E (fderiv ℝ net.drift (net.flow (ε * s) y))
  let G : ℝ → F := fun s ↦ ε • secondDerivForcing net (ε * s) y
  let W : ℝ → F := fun s ↦ net.flowSecondDeriv (ε * s) y
  have hA_cont : Continuous A :=
    Continuous.const_smul ((leftCompBilinCLM E).continuous.comp
      (net.continuous_fderiv_drift.comp (net.flow.continuous
        (continuous_const.mul continuous_id) continuous_const))) ε
  have hG_cont : Continuous G :=
    Continuous.const_smul ((continuous_secondDerivForcing net y).comp
      (continuous_const.mul continuous_id)) ε
  have hW_cont : Continuous W :=
    (net.continuous_flowSecondDeriv_time y).comp (continuous_const.mul continuous_id)
  have hW_deriv : ∀ s : ℝ, HasDerivAt W (A s (W s) + G s) s := fun s ↦ by
    have hs : HasDerivAt (fun r : ℝ ↦ ε * r) ε s := by
      simpa using (hasDerivAt_id s).const_mul ε
    have hcomp := net.hasDerivAt_flowSecondDeriv_comp hs y
    refine hcomp.congr_deriv ?_
    rw [smul_add, add_comm]
    congr 1
  have hduh := duhamel_l1LinearPropagator hT hA_cont.continuousOn hG_cont.continuousOn
    hW_cont.continuousOn fun s _ ↦ hW_deriv s
  have hW0 : W 0 = 0 := by
    simp only [W, mul_zero]
    exact net.flowSecondDeriv_zero y
  rw [hW0, map_zero, zero_add] at hduh
  have hA_meas : AEStronglyMeasurable A (MeasureTheory.volume.restrict (Icc 0 T)) :=
    hA_cont.aestronglyMeasurable
  have hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc 0 T) :=
    hA_cont.norm.continuousOn.integrableOn_Icc
  have hA_le : ∀ τ : ℝ, ‖A τ‖ ≤ net.driftLipschitzConst := fun τ ↦ by
    calc
      ‖A τ‖ = |ε| * ‖leftCompBilinCLM E (fderiv ℝ net.drift (net.flow (ε * τ) y))‖ := by
          simp [A, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖fderiv ℝ net.drift (net.flow (ε * τ) y)‖ := by
          rw [hε]
          gcongr
          exact norm_leftCompBilinCLM_le _
      _ ≤ net.driftLipschitzConst := by
          rw [one_mul]
          exact net.norm_fderiv_drift_le _
  have hprop_le : ∀ s ∈ Icc 0 T,
      ‖ODE.l1LinearPropagator A T s‖ ≤ Real.exp (net.driftLipschitzConst * (T - s)) :=
    fun s hs ↦ by
      have hlog := ODE.norm_l1LinearPropagator_le_exp_logNorm hs.2
        (hA_meas.mono_set (Icc_subset_Icc_left hs.1))
        (hA_norm.mono_set (Icc_subset_Icc_left hs.1))
      refine hlog.trans (Real.exp_le_exp.mpr ?_)
      have hlog_int : IntervalIntegrable (fun τ ↦ (A τ).logNorm) MeasureTheory.volume s T :=
        (ContinuousLinearMap.continuous_logNorm.comp hA_cont).intervalIntegrable s T
      have hmono := intervalIntegral.integral_mono_on hs.2 hlog_int intervalIntegrable_const
        fun τ _ ↦ (ContinuousLinearMap.logNorm_le_norm (A τ)).trans (hA_le τ)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
  have hG_le : ∀ s ∈ Icc 0 T,
      ‖G s‖ ≤ net.secondDerivBound * Real.exp (2 * net.driftLipschitzConst * s) :=
    fun s hs ↦ by
      have habs : |ε * s| = s := by rw [abs_mul, hε, one_mul, abs_of_nonneg hs.1]
      have hfderiv : ‖fderiv ℝ (net.flow (ε * s)) y‖ ^ 2 ≤
          Real.exp (2 * net.driftLipschitzConst * s) := by
        have h1 := net.norm_fderiv_flow_le (ε * s) y
        rw [habs] at h1
        have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
        simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, mul_assoc] using hsq
      calc
        ‖G s‖ = |ε| * ‖secondDerivForcing net (ε * s) y‖ := by
            simp [G, norm_smul, Real.norm_eq_abs]
        _ = ‖secondDerivForcing net (ε * s) y‖ := by rw [hε, one_mul]
        _ ≤ net.secondDerivBound * ‖fderiv ℝ (net.flow (ε * s)) y‖ ^ 2 :=
            norm_secondDerivForcing_le net (ε * s) y
        _ ≤ net.secondDerivBound * Real.exp (2 * net.driftLipschitzConst * s) :=
            mul_le_mul_of_nonneg_left hfderiv net.secondDerivBound_nonneg
  have hint_le : ∀ s ∈ Icc 0 T,
      ‖ODE.l1LinearPropagator A T s (G s)‖ ≤
        net.secondDerivBound * Real.exp (2 * net.driftLipschitzConst * T) :=
    fun s hs ↦ by
      calc
        ‖ODE.l1LinearPropagator A T s (G s)‖
          ≤ ‖ODE.l1LinearPropagator A T s‖ * ‖G s‖ := (ODE.l1LinearPropagator A T s).le_opNorm _
        _ ≤ Real.exp (net.driftLipschitzConst * (T - s)) *
              (net.secondDerivBound * Real.exp (2 * net.driftLipschitzConst * s)) :=
            mul_le_mul (hprop_le s hs) (hG_le s hs) (norm_nonneg _) (Real.exp_nonneg _)
        _ = net.secondDerivBound * Real.exp (net.driftLipschitzConst * (T + s)) := by
            rw [mul_left_comm, ← Real.exp_add]
            congr 2
            ring
        _ ≤ net.secondDerivBound * Real.exp (2 * net.driftLipschitzConst * T) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
              net.secondDerivBound_nonneg
            have hL : 0 ≤ net.driftLipschitzConst := net.driftLipschitzConst_pos.le
            nlinarith [hs.2]
  have hnorm : ‖W T‖ ≤ (net.secondDerivBound * Real.exp (2 * net.driftLipschitzConst * T)) *
      |T - 0| := by
    rw [show W T = ∫ s in (0 : ℝ)..T, ODE.l1LinearPropagator A T s (G s) from hduh]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
      hint_le s (Ioc_subset_Icc_self (by rwa [uIoc_of_le hT] at hs))
  rw [sub_zero, abs_of_nonneg hT] at hnorm
  simpa [W, mul_assoc, mul_left_comm, mul_comm] using hnorm

theorem HopfieldNetwork.norm_flowSecondDeriv_le_abs [NeZero d] (t : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖net.flowSecondDeriv t y‖ ≤
      net.secondDerivBound * |t| * Real.exp (2 * net.driftLipschitzConst * |t|) := by
  rcases le_total 0 t with ht | ht
  · simpa [abs_of_nonneg ht] using norm_flowSecondDeriv_signed_le net (ε := 1) (T := t)
      (by norm_num) ht y
  · have hneg : -t ≥ 0 := neg_nonneg.mpr ht
    have h := norm_flowSecondDeriv_signed_le net (ε := -1) (T := -t) (by norm_num) hneg y
    simpa [abs_of_nonpos ht] using h

theorem HopfieldNetwork.norm_flowSecondDeriv_le [NeZero d] {t : ℝ} (ht : 0 ≤ t)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖net.flowSecondDeriv t y‖ ≤
      net.secondDerivBound * t * Real.exp (2 * net.driftLipschitzConst * t) := by
  simpa [abs_of_nonneg ht] using net.norm_flowSecondDeriv_le_abs t y

theorem HopfieldNetwork.norm_invFlowSecondDeriv_le_abs [NeZero d] (t : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖net.invFlowSecondDeriv t y‖ ≤
      net.secondDerivBound * |t| * Real.exp (2 * net.driftLipschitzConst * |t|) := by
  rw [net.invFlowSecondDeriv_eq_flowSecondDeriv_neg]
  simpa only [abs_neg] using net.norm_flowSecondDeriv_le_abs (-t) y

theorem HopfieldNetwork.norm_invFlowSecondDeriv_le [NeZero d] {t : ℝ} (ht : 0 ≤ t)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖net.invFlowSecondDeriv t y‖ ≤
      net.secondDerivBound * t * Real.exp (2 * net.driftLipschitzConst * t) := by
  simpa [abs_of_nonneg ht] using net.norm_invFlowSecondDeriv_le_abs t y

/-- Part 2 of `lem:general estimates flows` with an explicit uniform bound `M` on `|γ'|`. -/
theorem HopfieldNetwork.norm_flowSecondDeriv_comp_le_of_bound [NeZero d] {γ γ' : ℝ → ℝ}
    {t M : ℝ} (ht : 0 ≤ t) (hγ0 : 0 ≤ γ 0) (hγ_cont : ContinuousOn γ (Icc 0 t))
    (hγ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt γ (γ' s) s)
    (hγ'_cont : ContinuousOn γ' (Icc 0 t)) (hM : ∀ s ∈ Icc 0 t, |γ' s| ≤ M)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖net.flowSecondDeriv (γ t) y‖ ≤
      net.secondDerivBound *
          Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|) *
        (γ 0 * Real.exp (2 * net.driftLipschitzConst * γ 0) +
          M * t * Real.exp (-2 * γ 0 * net.dissipativityGap) *
            Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F := E →L[ℝ] E →L[ℝ] E
  let A : ℝ → F →L[ℝ] F :=
    fun s ↦ γ' s • leftCompBilinCLM E (fderiv ℝ net.drift (net.flow (γ s) y))
  let G : ℝ → F := fun s ↦ γ' s • secondDerivForcing net (γ s) y
  let W : ℝ → F := fun s ↦ net.flowSecondDeriv (γ s) y
  have hflow_cont : ContinuousOn (fun s ↦ net.flow (γ s) y) (Icc 0 t) :=
    (net.flow.continuous continuous_id continuous_const).comp_continuousOn hγ_cont
  have hA_cont : ContinuousOn A (Icc 0 t) :=
    hγ'_cont.smul ((leftCompBilinCLM E).continuous.comp_continuousOn
      (net.continuous_fderiv_drift.comp_continuousOn hflow_cont))
  have hG_cont : ContinuousOn G (Icc 0 t) :=
    hγ'_cont.smul ((continuous_secondDerivForcing net y).comp_continuousOn hγ_cont)
  have hW_cont : ContinuousOn W (Icc 0 t) :=
    (net.continuous_flowSecondDeriv_time y).comp_continuousOn hγ_cont
  have hW_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt W (A s (W s) + G s) s := fun s hs ↦ by
    refine (net.hasDerivAt_flowSecondDeriv_comp (hγ_deriv s hs) y).congr_deriv ?_
    rw [smul_add, add_comm]
    congr 1
  have hduh := duhamel_l1LinearPropagator ht hA_cont hG_cont hW_cont hW_deriv
  have hA_meas : AEStronglyMeasurable A (MeasureTheory.volume.restrict (Icc 0 t)) :=
    hA_cont.aestronglyMeasurable measurableSet_Icc
  have hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc 0 t) := hA_cont.norm.integrableOn_Icc
  have hA_le : ∀ τ ∈ Icc 0 t, ‖A τ‖ ≤ net.driftLipschitzConst * |γ' τ| := fun τ _ ↦ by
    calc
      ‖A τ‖ = |γ' τ| * ‖leftCompBilinCLM E (fderiv ℝ net.drift (net.flow (γ τ) y))‖ := by
          simp [A, norm_smul, Real.norm_eq_abs]
      _ ≤ |γ' τ| * ‖fderiv ℝ net.drift (net.flow (γ τ) y)‖ :=
          mul_le_mul_of_nonneg_left (norm_leftCompBilinCLM_le _) (abs_nonneg _)
      _ ≤ |γ' τ| * net.driftLipschitzConst :=
          mul_le_mul_of_nonneg_left (net.norm_fderiv_drift_le _) (abs_nonneg _)
      _ = net.driftLipschitzConst * |γ' τ| := mul_comm _ _
  have hγ'_int : IntervalIntegrable (fun τ ↦ |γ' τ|) MeasureTheory.volume 0 t :=
    hγ'_cont.abs.intervalIntegrable_of_Icc ht
  have hprop_le : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t →
      ‖ODE.l1LinearPropagator A b a‖ ≤
        Real.exp (net.driftLipschitzConst * ∫ τ in a..b, |γ' τ|) :=
    fun a b ha hab hbt ↦ by
      have hsub : Icc a b ⊆ Icc 0 t := Icc_subset_Icc ha hbt
      have hlog := ODE.norm_l1LinearPropagator_le_exp_logNorm hab (hA_meas.mono_set hsub)
        (hA_norm.mono_set hsub)
      refine hlog.trans (Real.exp_le_exp.mpr ?_)
      have hlog_int : IntervalIntegrable (fun τ ↦ (A τ).logNorm) MeasureTheory.volume a b :=
        (ContinuousLinearMap.continuous_logNorm.comp_continuousOn
          (hA_cont.mono hsub)).intervalIntegrable_of_Icc hab
      have hsub_iv : IntervalIntegrable (fun τ ↦ net.driftLipschitzConst * |γ' τ|)
          MeasureTheory.volume a b :=
        (hγ'_int.mono_set (by rw [uIcc_of_le hab, uIcc_of_le ht]; exact hsub)).const_mul _
      have hmono := intervalIntegral.integral_mono_on hab hlog_int hsub_iv fun τ hτ ↦
        (ContinuousLinearMap.logNorm_le_norm (A τ)).trans (hA_le τ (hsub hτ))
      simpa [intervalIntegral.integral_const_mul] using hmono
  have hterm1 : ‖ODE.l1LinearPropagator A t 0 (W 0)‖ ≤
      net.secondDerivBound * Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|) *
        (γ 0 * Real.exp (2 * net.driftLipschitzConst * γ 0)) := by
    calc
      ‖ODE.l1LinearPropagator A t 0 (W 0)‖
        ≤ ‖ODE.l1LinearPropagator A t 0‖ * ‖W 0‖ :=
          (ODE.l1LinearPropagator A t 0).le_opNorm _
      _ ≤ Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|) *
            (net.secondDerivBound * γ 0 * Real.exp (2 * net.driftLipschitzConst * γ 0)) :=
          mul_le_mul (hprop_le 0 t le_rfl ht le_rfl) (net.norm_flowSecondDeriv_le hγ0 y)
            (norm_nonneg _) (Real.exp_nonneg _)
      _ = net.secondDerivBound *
            Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|) *
            (γ 0 * Real.exp (2 * net.driftLipschitzConst * γ 0)) := by ring
  have hint_split : ∀ s ∈ Icc 0 t,
      (∫ τ in (0 : ℝ)..s, |γ' τ|) + (∫ τ in s..t, |γ' τ|) = ∫ τ in (0 : ℝ)..t, |γ' τ| :=
    fun s hs ↦ intervalIntegral.integral_add_adjacent_intervals
      (hγ'_int.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le ht]; exact Icc_subset_Icc_right hs.2))
      (hγ'_int.mono_set (by rw [uIcc_of_le hs.2, uIcc_of_le ht]; exact Icc_subset_Icc_left hs.1))
  have hint_s_le : ∀ s ∈ Icc 0 t,
      ∫ τ in (0 : ℝ)..s, |γ' τ| ≤ ∫ τ in (0 : ℝ)..t, |γ' τ| := fun s hs ↦ by
    have hnn : 0 ≤ ∫ τ in s..t, |γ' τ| :=
      intervalIntegral.integral_nonneg hs.2 fun τ _ ↦ abs_nonneg _
    linarith [hint_split s hs]
  have hint_bnd : ∀ s ∈ Icc 0 t,
      ‖ODE.l1LinearPropagator A t s (G s)‖ ≤
        net.secondDerivBound *
          Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|) *
          (M * Real.exp (-2 * γ 0 * net.dissipativityGap) *
            Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|)) :=
    fun s hs ↦ by
      have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
      have hf1 := net.norm_fderiv_flow_comp_le hs.1 hγ0 (hγ_cont.mono hsub)
        (fun τ hτ ↦ hγ_deriv τ ⟨hτ.1, hτ.2.trans_le hs.2⟩) (hγ'_cont.mono hsub) y
      have hsq : ‖fderiv ℝ (net.flow (γ s)) y‖ ^ 2 ≤
          Real.exp (-2 * γ 0 * net.dissipativityGap) *
            Real.exp (2 * net.driftLipschitzConst * ∫ τ in (0 : ℝ)..s, |γ' τ|) := by
        have hp := pow_le_pow_left₀ (norm_nonneg _) hf1 2
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hp
        simpa only [Nat.cast_ofNat, show (2 : ℝ) * (-γ 0 * net.dissipativityGap) =
            -2 * γ 0 * net.dissipativityGap by ring,
          show (2 : ℝ) * (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..s, |γ' τ|) =
            2 * net.driftLipschitzConst * ∫ τ in (0 : ℝ)..s, |γ' τ| by ring] using hp
      have hG_le : ‖G s‖ ≤ M * (net.secondDerivBound *
          (Real.exp (-2 * γ 0 * net.dissipativityGap) *
            Real.exp (2 * net.driftLipschitzConst * ∫ τ in (0 : ℝ)..s, |γ' τ|))) := by
        have h1 : ‖secondDerivForcing net (γ s) y‖ ≤ net.secondDerivBound *
            (Real.exp (-2 * γ 0 * net.dissipativityGap) *
              Real.exp (2 * net.driftLipschitzConst * ∫ τ in (0 : ℝ)..s, |γ' τ|)) :=
          (norm_secondDerivForcing_le net (γ s) y).trans
            (mul_le_mul_of_nonneg_left hsq net.secondDerivBound_nonneg)
        calc
          ‖G s‖ = |γ' s| * ‖secondDerivForcing net (γ s) y‖ := by
              simp [G, norm_smul, Real.norm_eq_abs]
          _ ≤ M * (net.secondDerivBound *
                (Real.exp (-2 * γ 0 * net.dissipativityGap) *
                  Real.exp (2 * net.driftLipschitzConst * ∫ τ in (0 : ℝ)..s, |γ' τ|))) :=
              mul_le_mul (hM s hs) h1 (norm_nonneg _)
                ((abs_nonneg (γ' s)).trans (hM s hs))
      have hexp_le :
          Real.exp (net.driftLipschitzConst * ∫ τ in s..t, |γ' τ|) *
            Real.exp (2 * net.driftLipschitzConst * ∫ τ in (0 : ℝ)..s, |γ' τ|) ≤
          Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|) *
            Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hL := net.driftLipschitzConst_pos.le
        have hsplit := hint_split s hs
        have hsle := hint_s_le s hs
        nlinarith
      have h0M : 0 ≤ M := (abs_nonneg (γ' 0)).trans (hM 0 ⟨le_rfl, ht⟩)
      calc
        ‖ODE.l1LinearPropagator A t s (G s)‖
          ≤ ‖ODE.l1LinearPropagator A t s‖ * ‖G s‖ :=
            (ODE.l1LinearPropagator A t s).le_opNorm _
        _ ≤ Real.exp (net.driftLipschitzConst * ∫ τ in s..t, |γ' τ|) *
              (M * (net.secondDerivBound *
                (Real.exp (-2 * γ 0 * net.dissipativityGap) *
                  Real.exp (2 * net.driftLipschitzConst * ∫ τ in (0 : ℝ)..s, |γ' τ|)))) :=
            mul_le_mul (hprop_le s t hs.1 hs.2 le_rfl) hG_le (norm_nonneg _) (Real.exp_nonneg _)
        _ = net.secondDerivBound * M * Real.exp (-2 * γ 0 * net.dissipativityGap) *
              (Real.exp (net.driftLipschitzConst * ∫ τ in s..t, |γ' τ|) *
                Real.exp (2 * net.driftLipschitzConst * ∫ τ in (0 : ℝ)..s, |γ' τ|)) := by
            ring
        _ ≤ net.secondDerivBound * M * Real.exp (-2 * γ 0 * net.dissipativityGap) *
              (Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|) *
                Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|)) :=
            mul_le_mul_of_nonneg_left hexp_le
              (mul_nonneg (mul_nonneg net.secondDerivBound_nonneg h0M) (Real.exp_nonneg _))
        _ = net.secondDerivBound *
              Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|) *
              (M * Real.exp (-2 * γ 0 * net.dissipativityGap) *
                Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|)) := by ring
  have hterm2 : ‖∫ s in (0 : ℝ)..t, ODE.l1LinearPropagator A t s (G s)‖ ≤
      net.secondDerivBound *
          Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|) *
        (M * t * Real.exp (-2 * γ 0 * net.dissipativityGap) *
          Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|)) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
      hint_bnd s (Ioc_subset_Icc_self (by rwa [uIoc_of_le ht] at hs))
    rw [sub_zero, abs_of_nonneg ht] at hle
    refine hle.trans_eq ?_
    ring
  calc
    ‖W t‖ = ‖ODE.l1LinearPropagator A t 0 (W 0) +
        ∫ s in (0 : ℝ)..t, ODE.l1LinearPropagator A t s (G s)‖ := by rw [hduh]
    _ ≤ ‖ODE.l1LinearPropagator A t 0 (W 0)‖ +
          ‖∫ s in (0 : ℝ)..t, ODE.l1LinearPropagator A t s (G s)‖ := norm_add_le _ _
    _ ≤ net.secondDerivBound *
            Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|) *
          (γ 0 * Real.exp (2 * net.driftLipschitzConst * γ 0)) +
        net.secondDerivBound *
            Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|) *
          (M * t * Real.exp (-2 * γ 0 * net.dissipativityGap) *
            Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|)) :=
        add_le_add hterm1 hterm2
    _ = net.secondDerivBound *
            Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|) *
          (γ 0 * Real.exp (2 * net.driftLipschitzConst * γ 0) +
            M * t * Real.exp (-2 * γ 0 * net.dissipativityGap) *
              Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|)) := by ring

/-- Part 2 of `lem:general estimates flows` (`eq:spectral norm of D^2_Phi`). -/
theorem HopfieldNetwork.norm_flowSecondDeriv_comp_le [NeZero d] {γ γ' : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hγ0 : 0 ≤ γ 0) (hγ_cont : ContinuousOn γ (Icc 0 t))
    (hγ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt γ (γ' s) s)
    (hγ'_cont : ContinuousOn γ' (Icc 0 t)) (y : EuclideanSpace ℝ (Fin d)) :
    ‖net.flowSecondDeriv (γ t) y‖ ≤
      net.secondDerivBound *
          Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|) *
        (γ 0 * Real.exp (2 * net.driftLipschitzConst * γ 0) +
          (sSup ((fun s ↦ |γ' s|) '' Icc 0 t)) * t *
            Real.exp (-2 * γ 0 * net.dissipativityGap) *
            Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |γ' τ|)) := by
  have hbdd : BddAbove ((fun s ↦ |γ' s|) '' Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn hγ'_cont.abs).bddAbove
  exact net.norm_flowSecondDeriv_comp_le_of_bound ht hγ0 hγ_cont hγ_deriv hγ'_cont
    (fun s hs ↦ le_csSup hbdd ⟨s, hs, rfl⟩) y

theorem HopfieldNetwork.norm_flowSecondDeriv_comp_le_of_contDiffOn [NeZero d] {γ : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Ici 0)) (hγ0 : 0 ≤ γ 0) {t : ℝ} (ht : 0 ≤ t)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖net.flowSecondDeriv (γ t) y‖ ≤
      net.secondDerivBound *
          Real.exp (net.driftLipschitzConst * ∫ τ in (0 : ℝ)..t, |derivWithin γ (Ici 0) τ|) *
        (γ 0 * Real.exp (2 * net.driftLipschitzConst * γ 0) +
          (sSup ((fun s ↦ |derivWithin γ (Ici 0) s|) '' Icc 0 t)) * t *
            Real.exp (-2 * γ 0 * net.dissipativityGap) *
            Real.exp (net.driftLipschitzConst *
              ∫ τ in (0 : ℝ)..t, |derivWithin γ (Ici 0) τ|)) := by
  have hsub : Icc 0 t ⊆ Ici 0 := fun _ hs ↦ hs.1
  have hpair := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici (0 : ℝ))).mp hγ
  refine net.norm_flowSecondDeriv_comp_le ht hγ0 (hpair.1.continuousOn.mono hsub) (fun s hs ↦ ?_)
    (hpair.2.mono hsub) y
  exact (hpair.1 s (hsub (Ioo_subset_Icc_self hs))).hasDerivWithinAt.hasDerivAt
    (Ici_mem_nhds hs.1)

end DuhamelAndFlowSecondDerivBounds

section VariationalCommutation

variable {d k : ℕ} (net : HopfieldNetwork d k)

/-- Drift-flow variational commutation identity (`lem:on the SC`):
`DN(φ_T(x)) Dφ_{T-t}(φ_t(x)) = Dφ_{T-t}(φ_t(x)) DN(φ_t(x)) + D²φ_{T-t}(φ_t(x)) N(φ_t(x))`. -/
theorem HopfieldNetwork.driftDeriv_comp_fderiv_flow (T t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ net.drift (net.flow T x)).comp (fderiv ℝ (net.flow (T - t)) (net.flow t x)) =
      (fderiv ℝ (net.flow (T - t)) (net.flow t x)).comp (fderiv ℝ net.drift (net.flow t x)) +
        net.flowSecondDeriv (T - t) (net.flow t x) (net.drift (net.flow t x)) := by
  let s := T - t
  let z := net.flow t x
  have hsz : net.flow s z = net.flow T x := by
    dsimp only [s, z]
    rw [← net.flow_add, sub_add_cancel]
  have hL : HasFDerivAt (fun y ↦ fderiv ℝ (net.flow s) y (net.drift y))
      ((fderiv ℝ (net.flow s) z).comp (fderiv ℝ net.drift z) +
        (net.flowSecondDeriv s z).flip (net.drift z)) z :=
    (net.differentiable_fderiv_flow s z).hasFDerivAt.clm_apply
      (net.differentiable_drift z).hasFDerivAt
  have hR : HasFDerivAt (fun y ↦ net.drift (net.flow s y))
      ((fderiv ℝ net.drift (net.flow s z)).comp (fderiv ℝ (net.flow s) z)) z :=
    (net.differentiable_drift (net.flow s z)).hasFDerivAt.comp z
      (net.differentiable_flow s z).hasFDerivAt
  have heq_fun : (fun y ↦ fderiv ℝ (net.flow s) y (net.drift y)) =
      fun y ↦ net.drift (net.flow s y) :=
    funext fun y ↦ net.fderiv_flow_drift s y
  have hderiv := (heq_fun ▸ hL).unique hR
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ L v)
    hderiv
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at hv
  rw [net.flowSecondDeriv_comm s z v (net.drift z)] at hv
  rw [← hsz]
  simpa only [add_apply, ContinuousLinearMap.comp_apply] using hv.symm

/-- Inverse-conjugated drift-flow variational identity (`lem:on the SC`):
`DN(φ_T(x)) = Dφ_T(x) DN(x) [Dφ_T(x)]⁻¹ + D²φ_T(x) N(x) [Dφ_T(x)]⁻¹`. -/
theorem HopfieldNetwork.fderiv_drift_flow_eq (T : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ net.drift (net.flow T x) =
      ((fderiv ℝ (net.flow T) x).comp (fderiv ℝ net.drift x)).comp
          (fderiv ℝ (net.invFlow T) (net.flow T x)) +
        (net.flowSecondDeriv T x (net.drift x)).comp
          (fderiv ℝ (net.invFlow T) (net.flow T x)) := by
  have h0 := net.driftDeriv_comp_fderiv_flow T 0 x
  rw [sub_zero, net.flow_zero] at h0
  have hcomp := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
    L.comp (fderiv ℝ (net.invFlow T) (net.flow T x))) h0
  rw [ContinuousLinearMap.comp_assoc, net.fderiv_flow_comp_fderiv_invFlow T x,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.add_comp] at hcomp
  exact hcomp

end VariationalCommutation

end Papers.arxiv_2410_17199
