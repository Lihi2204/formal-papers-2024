module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Papazov, Scott Pesme, Nicolas
   Flammarion, "Leveraging Continuous Time to Understand Momentum When Training Diagonal Linear
   Networks", arXiv:2403.05293 (v1), https://arxiv.org/abs/2403.05293v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.HeavyBallFlow
public import PaperLib.Optimization.FirstOrder.HyperbolicEntropy
public import Papers.arxiv_2403_05293.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Gradient Flow Implicit Bias and MGF Existence, Regularity, Energy, and Convergence

This module formalizes Section 3.1 (conservation laws, exponential weight formulas, mirror-flow
identity, and implicit bias of gradient flow over a 2-layer diagonal linear network), Appendix C.1
(global existence, uniqueness on $[0, \infty)$, $C^\infty$ smoothness bootstrap on $(0, \infty)$,
and linear scalar second-order ODE uniqueness), MGF convergence under boundedness and nonzero
asymptotic balancedness (Section 3.2 / Appendix C.1), and MGF energy/balancedness identities
(Proposition 3 prerequisites) from Papazov, Pesme, and Flammarion (`arXiv:2403.05293v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Section 3.1 (Gradient Flow)**: `isDLNGFSolution_sq_sub_sq_eq`,
  `isDLNGFSolution_balancedness_eq`, `isDLNGFSolution_wPlus_eq_exp`,
  `isDLNGFSolution_wMinus_eq_exp`, `isDLNGFSolution_wPlus_wMinus_ne_zero`,
  `isDLNGFSolution_mirror_flow`, `gf_grad_eq_zero_imp_interpolator`, `gf_implicit_bias`.
- **Appendix C.1 (ODE Existence, Uniqueness, Smoothness)**:
  `isDLNMGFSolution_unique_on_nonneg`, `isDLNMGFSolution_contDiff_top`, `exists_isDLNMGFSolution`,
  `scalar_secondOrder_linear_ode_zero_of_zero`.
- **Section 3.2 & Energy/Conservation Laws**: `mgf_converges_of_bounded`,
  `mgf_limit_mem_interpolatorSet`, `isDLNMGFSolution_energy_add_integral_eq`,
  `isDLNMGFSolution_integrableOn_norm_deriv_sq`, `isDLNMGFSolution_sq_sub_sq_eq`.
-/

public section

namespace Papers.arxiv_2403_05293

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 0. Shared Smoothness and Calculus Helpers -/

section SmoothHelpers

private lemma contDiff_hadamardMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {k : ℕ∞ω} {u v : E → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ k u) (hv : ContDiff ℝ k v) :
    ContDiff ℝ k (fun x ↦ hadamardMul (u x) (v x)) := by
  rw [contDiff_euclidean] at hu hv ⊢
  intro i
  simpa [hadamardMul_ofLp] using (hu i).mul (hv i)

private lemma contDiff_predictor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {k : ℕ∞ω} {u v : E → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ k u) (hv : ContDiff ℝ k v) :
    ContDiff ℝ k (fun x ↦ predictor (u x) (v x)) := by
  simpa [predictor_def] using contDiff_hadamardMul hu hv

private lemma contDiff_gradLeastSquaresLoss {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (gradLeastSquaresLoss X y) := by
  have hfun : gradLeastSquaresLoss X y =
      fun θ ↦ (1 / (n : ℝ)) • ∑ i, (⟪X i, θ⟫_ℝ - y i) • X i :=
    funext fun θ ↦ gradLeastSquaresLoss_def X y θ
  rw [hfun]
  refine ContDiff.const_smul _ (ContDiff.sum fun i _ ↦ ?_)
  exact ((innerSL ℝ (X i)).contDiff.sub contDiff_const).smul contDiff_const

private noncomputable def dlnUCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d))).comp
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)).toContinuousLinearMap

private lemma dlnUCLM_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    dlnUCLM d z = dlnU z := by
  dsimp only [dlnUCLM]
  rw [dlnU_def]
  rfl

private noncomputable def dlnVCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d))).comp
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)).toContinuousLinearMap

private lemma dlnVCLM_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    dlnVCLM d z = dlnV z := by
  dsimp only [dlnVCLM]
  rw [dlnV_def]
  rfl

private lemma contDiff_gradient_dlnLoss {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (gradient (dlnLoss X y)) := by
  let S := (EuclideanSpace.sumEquivProd
    (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)).symm.toContinuousLinearMap
  have hU_eq : (dlnU (d := d)) = dlnUCLM d := funext fun w ↦ (dlnUCLM_apply w).symm
  have hV_eq : (dlnV (d := d)) = dlnVCLM d := funext fun w ↦ (dlnVCLM_apply w).symm
  have hU : ContDiff ℝ (⊤ : ℕ∞) (dlnU (d := d)) := hU_eq ▸ (dlnUCLM d).contDiff
  have hV : ContDiff ℝ (⊤ : ℕ∞) (dlnV (d := d)) := hV_eq ▸ (dlnVCLM d).contDiff
  have hg : ContDiff ℝ (⊤ : ℕ∞)
      (fun w ↦ gradLeastSquaresLoss X y (predictor (dlnU w) (dlnV w))) :=
    (contDiff_gradLeastSquaresLoss X y).comp (contDiff_predictor hU hV)
  have hfun : gradient (dlnLoss X y) = fun w ↦
      S (hadamardMul (gradLeastSquaresLoss X y (predictor (dlnU w) (dlnV w))) (dlnV w),
        hadamardMul (gradLeastSquaresLoss X y (predictor (dlnU w) (dlnV w))) (dlnU w)) :=
    funext fun w ↦ by rw [gradient_dlnLoss, dlnPair_def]; rfl
  rw [hfun]
  exact S.contDiff.comp ((contDiff_hadamardMul hg hV).prodMk (contDiff_hadamardMul hg hU))

private lemma proj_intervalIntegral_eq {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (i : Fin d) (a b : ℝ) :
    (∫ s in a..b, f s).ofLp i = ∫ s in a..b, (f s).ofLp i :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm
    (hf.intervalIntegrable a b)).symm

private lemma intervalIntegral_mem_featureSpan {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hmem : ∀ s, f s ∈ featureSpan X) (a b : ℝ) :
    (∫ s in a..b, f s) ∈ featureSpan X := by
  rw [← (featureSpan X).orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro z hz
  have hint : ⟪z, ∫ s in a..b, f s⟫_ℝ = ∫ s in a..b, ⟪z, f s⟫_ℝ :=
    ((innerSL ℝ z).intervalIntegral_comp_comm (hf.intervalIntegrable a b)).symm
  rw [hint]
  have hzero : ∀ s, ⟪z, f s⟫_ℝ = 0 := fun s ↦ by
    rw [real_inner_comm]
    exact hz (f s) (hmem s)
  simp only [hzero, intervalIntegral.integral_zero]

private lemma tendsto_euclidean_iff {d : ℕ} {α : Type*} {l : Filter α}
    {f : α → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)} :
    Tendsto f l (𝓝 x) ↔ ∀ i, Tendsto (fun t ↦ (f t).ofLp i) l (𝓝 (x.ofLp i)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  constructor
  · intro h i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp h
  · intro h
    have he : Tendsto (fun t ↦ e (f t)) l (𝓝 (e x)) :=
      tendsto_pi_nhds.mpr fun i ↦ by
        dsimp only [e]; simpa only [PiLp.coe_continuousLinearEquiv] using h i
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      e.symm.continuous.continuousAt.tendsto.comp he

private lemma continuous_euclidean {d : ℕ} {α : Type*} [TopologicalSpace α]
    {f : α → EuclideanSpace ℝ (Fin d)} :
    Continuous f ↔ ∀ i, Continuous (fun t ↦ (f t).ofLp i) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  exact ⟨fun hf i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hf, fun hf ↦ by
    have hc : Continuous (fun t ↦ e (f t)) :=
      continuous_pi fun i ↦ by
        dsimp only [e]; simpa only [PiLp.coe_continuousLinearEquiv] using hf i
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      e.symm.continuous.comp hc⟩

private lemma differentiable_of_contDiff_two' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) : Differentiable ℝ f ∧ Differentiable ℝ (deriv f) := by
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) f := hf
  have hsucc := (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp h2
  exact ⟨hsucc.1, (contDiff_one_iff_deriv.mp hsucc.2.2).1⟩

private lemma deriv_ofLp_eq {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Differentiable ℝ f) (i : Fin d) (t : ℝ) :
    deriv (fun s ↦ (f s).ofLp i) t = (deriv f t).ofLp i :=
  (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hf t).hasDerivAt) :
    HasDerivAt (fun s ↦ (f s).ofLp i) ((deriv f t).ofLp i) t).deriv

private lemma deriv_deriv_ofLp_eq {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 2 f) (i : Fin d) (t : ℝ) :
    deriv (deriv (fun s ↦ (f s).ofLp i)) t = (deriv (deriv f) t).ofLp i := by
  rcases differentiable_of_contDiff_two' hf with ⟨hf1, hf2⟩
  rw [show deriv (fun s ↦ (f s).ofLp i) = fun s ↦ (deriv f s).ofLp i from
    funext fun s ↦ deriv_ofLp_eq hf1 i s]
  exact deriv_ofLp_eq hf2 i t

private lemma deriv_dlnPair_clm {d : ℕ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (t : ℝ) :
    deriv (fun s ↦ dlnPair (u s) (v s)) t = dlnPair (deriv u t) (deriv v t) := by
  let S :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)).symm.toContinuousLinearMap
  have hS_eq : (fun s ↦ S (u s, v s)) = fun s ↦ dlnPair (u s) (v s) := funext fun s ↦ by
    dsimp only [S]; rw [dlnPair_def]; rfl
  rw [← hS_eq]
  have hp : HasDerivAt (fun s ↦ (u s, v s)) (deriv u t, deriv v t) t :=
    (hu t).hasDerivAt.prodMk (hv t).hasDerivAt
  have hcomp := (S.hasFDerivAt.comp_hasDerivAt t hp).deriv
  exact hcomp.trans (by dsimp only [S]; rw [dlnPair_def]; rfl)

end SmoothHelpers

/-! ### 1. Gradient Flow Conservation, Exponential Formula, and Implicit Bias (Section 3.1) -/

section GradientFlow

private lemma gf_diff_u_v {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} (h : IsDLNGFSolution X y u v) :
    Differentiable ℝ u ∧ Differentiable ℝ v :=
  ⟨h.contDiff_u.differentiable one_ne_zero, h.contDiff_v.differentiable one_ne_zero⟩

private lemma gf_coord_ode {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} (h : IsDLNGFSolution X y u v) (i : Fin d) :
    (∀ t : ℝ, HasDerivAt (fun s ↦ (u s).ofLp i) ((deriv u t).ofLp i) t) ∧
    (∀ t : ℝ, HasDerivAt (fun s ↦ (v s).ofLp i) ((deriv v t).ofLp i) t) ∧
    ∀ t ≥ 0,
      (deriv u t).ofLp i =
        -(gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i * (v t).ofLp i ∧
      (deriv v t).ofLp i =
        -(gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i * (u t).ofLp i := by
  rcases gf_diff_u_v h with ⟨hu1, hv1⟩
  have hcoord := (isDLNGFSolution_iff_coord X y u v).mp h
  have hdu : ∀ t : ℝ, HasDerivAt (fun s ↦ (u s).ofLp i) ((deriv u t).ofLp i) t := fun t ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hu1 t).hasDerivAt
  have hdv : ∀ t : ℝ, HasDerivAt (fun s ↦ (v s).ofLp i) ((deriv v t).ofLp i) t := fun t ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hv1 t).hasDerivAt
  refine ⟨hdu, hdv, fun t ht ↦ ?_⟩
  rcases hcoord.2.2 t ht i with ⟨hu_ode, hv_ode⟩
  rw [(hdu t).deriv] at hu_ode
  rw [(hdv t).deriv] at hv_ode
  exact ⟨by linarith, by linarith⟩

/-- Coordinatewise conservation of $u_i(t)^2 - v_i(t)^2$ along 2-layer DLN gradient flow. -/
theorem isDLNGFSolution_sq_sub_sq_eq {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNGFSolution X y u v) (i : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    (u t).ofLp i ^ 2 - (v t).ofLp i ^ 2 = (u 0).ofLp i ^ 2 - (v 0).ofLp i ^ 2 := by
  rcases gf_coord_ode h i with ⟨hdu, hdv, hode⟩
  let q : ℝ → ℝ := fun s ↦ (u s).ofLp i ^ 2 - (v s).ofLp i ^ 2
  have hq_cont : ContinuousOn q (Icc 0 t) := fun s _ ↦
    (((hdu s).pow 2).sub ((hdv s).pow 2)).continuousAt.continuousWithinAt
  have hq_deriv : ∀ s ≥ (0 : ℝ), HasDerivAt q 0 s := fun s hs ↦ by
    have hd := ((hdu s).pow 2).sub ((hdv s).pow 2)
    have hz : 2 * (u s).ofLp i ^ 1 * (deriv u s).ofLp i -
        2 * (v s).ofLp i ^ 1 * (deriv v s).ofLp i = 0 := by
      rcases hode s hs with ⟨huo, hvo⟩
      rw [pow_one, pow_one, huo, hvo]; ring
    exact hd.congr_deriv hz
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hq_cont
    (fun s hs ↦ hq_deriv s hs.1.le) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  exact sub_eq_zero.mp hftc.symm

/-- Conservation of balancedness $\Delta_t = \Delta_0$ along 2-layer DLN gradient flow. -/
theorem isDLNGFSolution_balancedness_eq {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNGFSolution X y u v) {t : ℝ} (ht : 0 ≤ t) :
    balancedness (u t) (v t) = balancedness (u 0) (v 0) := by
  ext i
  simp only [balancedness_ofLp, isDLNGFSolution_sq_sub_sq_eq h i ht]

private lemma continuous_grad_dln {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun s ↦ gradLeastSquaresLoss X y (predictor (u s) (v s))) :=
  (contDiff_gradLeastSquaresLoss X y).continuous.comp
    (contDiff_predictor (contDiff_zero.mpr hu) (contDiff_zero.mpr hv)).continuous

/-- Exponential integral formula for $w_{+,i}(t)$ along 2-layer DLN gradient flow. -/
theorem isDLNGFSolution_wPlus_eq_exp {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNGFSolution X y u v) (i : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    (wPlus (u t) (v t)).ofLp i =
      (wPlus (u 0) (v 0)).ofLp i *
        Real.exp (-∫ s in (0 : ℝ)..t,
          (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) := by
  rcases gf_coord_ode h i with ⟨hdu, hdv, hode⟩
  have hg_cont :
      Continuous (fun s ↦ (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (continuous_grad_dln h.contDiff_u.continuous h.contDiff_v.continuous)
  let g : ℝ → ℝ := fun s ↦ (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  have hG : ∀ s, HasDerivAt G (g s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hg_cont.continuousAt
  let z : ℝ → ℝ := fun s ↦ (wPlus (u s) (v s)).ofLp i * Real.exp (G s)
  have hz_deriv : ∀ s ≥ (0 : ℝ), HasDerivAt z 0 s := fun s hs ↦ by
    have hw : HasDerivAt (fun r ↦ (wPlus (u r) (v r)).ofLp i)
        ((deriv u s).ofLp i + (deriv v s).ofLp i) s := by
      simpa only [wPlus_ofLp] using (hdu s).fun_add (hdv s)
    have hprod := hw.mul (hG s).exp
    refine hprod.congr_deriv ?_
    rcases hode s hs with ⟨huo, hvo⟩
    simp only [g, wPlus_ofLp] at huo hvo ⊢
    rw [huo, hvo]; ring
  have hz_cont : ContinuousOn z (Icc 0 t) := fun s _ ↦ by
    have hw : HasDerivAt (fun r ↦ (wPlus (u r) (v r)).ofLp i)
        ((deriv u s).ofLp i + (deriv v s).ofLp i) s := by
      simpa only [wPlus_ofLp] using (hdu s).fun_add (hdv s)
    exact (hw.mul (hG s).exp).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hz_cont
    (fun s hs ↦ hz_deriv s hs.1.le) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hzt : z t = z 0 := sub_eq_zero.mp hftc.symm
  have hz0 : z 0 = (wPlus (u 0) (v 0)).ofLp i := by simp [z, G]
  have hmul := congrArg (· * Real.exp (-G t)) (hzt.trans hz0)
  dsimp only [z] at hmul
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Exponential integral formula for $w_{-,i}(t)$ along 2-layer DLN gradient flow. -/
theorem isDLNGFSolution_wMinus_eq_exp {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNGFSolution X y u v) (i : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    (wMinus (u t) (v t)).ofLp i =
      (wMinus (u 0) (v 0)).ofLp i *
        Real.exp (∫ s in (0 : ℝ)..t,
          (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) := by
  rcases gf_coord_ode h i with ⟨hdu, hdv, hode⟩
  have hg_cont :
      Continuous (fun s ↦ (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (continuous_grad_dln h.contDiff_u.continuous h.contDiff_v.continuous)
  let g : ℝ → ℝ := fun s ↦ (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  have hG : ∀ s, HasDerivAt G (g s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hg_cont.continuousAt
  let z : ℝ → ℝ := fun s ↦ (wMinus (u s) (v s)).ofLp i * Real.exp (-G s)
  have hz_deriv : ∀ s ≥ (0 : ℝ), HasDerivAt z 0 s := fun s hs ↦ by
    have hw : HasDerivAt (fun r ↦ (wMinus (u r) (v r)).ofLp i)
        ((deriv u s).ofLp i - (deriv v s).ofLp i) s := by
      simpa only [wMinus_ofLp] using (hdu s).fun_sub (hdv s)
    have hprod := hw.mul (hG s).neg.exp
    refine hprod.congr_deriv ?_
    rcases hode s hs with ⟨huo, hvo⟩
    simp only [g, wMinus_ofLp] at huo hvo ⊢
    rw [huo, hvo]; ring
  have hz_cont : ContinuousOn z (Icc 0 t) := fun s _ ↦ by
    have hw : HasDerivAt (fun r ↦ (wMinus (u r) (v r)).ofLp i)
        ((deriv u s).ofLp i - (deriv v s).ofLp i) s := by
      simpa only [wMinus_ofLp] using (hdu s).fun_sub (hdv s)
    exact (hw.mul (hG s).neg.exp).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hz_cont
    (fun s hs ↦ hz_deriv s hs.1.le) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hzt : z t = z 0 := sub_eq_zero.mp hftc.symm
  have hz0 : z 0 = (wMinus (u 0) (v 0)).ofLp i := by simp [z, G]
  have hmul := congrArg (· * Real.exp (G t)) (hzt.trans hz0)
  dsimp only [z] at hmul
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- When $\Delta_0$ has strictly positive coordinates, $w_+(t)$ and $w_-(t)$ never vanish for
$t \ge 0$ along gradient flow. -/
theorem isDLNGFSolution_wPlus_wMinus_ne_zero {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNGFSolution X y u v) (hΔ : ∀ i, 0 < (balancedness (u 0) (v 0)).ofLp i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    (wPlus (u t) (v t)).ofLp i ≠ 0 ∧ (wMinus (u t) (v t)).ofLp i ≠ 0 := by
  have hprod : (wPlus (u 0) (v 0)).ofLp i * (wMinus (u 0) (v 0)).ofLp i ≠ 0 :=
    abs_ne_zero.mp (by rw [← balancedness_ofLp_eq_abs_wPlus_mul_wMinus]; exact (hΔ i).ne')
  have h0 := mul_ne_zero_iff.mp hprod
  rw [isDLNGFSolution_wPlus_eq_exp h i ht, isDLNGFSolution_wMinus_eq_exp h i ht]
  exact ⟨mul_ne_zero h0.1 (Real.exp_ne_zero _), mul_ne_zero h0.2 (Real.exp_ne_zero _)⟩

/-- Mirror-flow identity for gradient flow over a 2-layer diagonal linear network:
$\nabla \psi_{\Delta_0}(\theta_t) - \nabla \psi_{\Delta_0}(\theta_0) =
-\int_0^t \nabla \mathcal{L}(\theta_s)\,ds \in \mathrm{span}(x_1, \dots, x_n)$. -/
theorem isDLNGFSolution_mirror_flow {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNGFSolution X y u v) (hΔ : ∀ i, 0 < (balancedness (u 0) (v 0)).ofLp i)
    {t : ℝ} (ht : 0 ≤ t) :
    Optimization.gradHyperbolicEntropy (balancedness (u 0) (v 0)) (predictor (u t) (v t)) -
        Optimization.gradHyperbolicEntropy (balancedness (u 0) (v 0)) (predictor (u 0) (v 0)) =
      -∫ s in (0 : ℝ)..t, gradLeastSquaresLoss X y (predictor (u s) (v s)) ∧
    Optimization.gradHyperbolicEntropy (balancedness (u 0) (v 0)) (predictor (u t) (v t)) -
        Optimization.gradHyperbolicEntropy (balancedness (u 0) (v 0)) (predictor (u 0) (v 0)) ∈
      featureSpan X := by
  have hg_cont : Continuous (fun s ↦ gradLeastSquaresLoss X y (predictor (u s) (v s))) :=
    continuous_grad_dln h.contDiff_u.continuous h.contDiff_v.continuous
  have heq :
      Optimization.gradHyperbolicEntropy (balancedness (u 0) (v 0)) (predictor (u t) (v t)) -
        Optimization.gradHyperbolicEntropy (balancedness (u 0) (v 0)) (predictor (u 0) (v 0)) =
        -∫ s in (0 : ℝ)..t, gradLeastSquaresLoss X y (predictor (u s) (v s)) := by
    ext i
    have hprod : (wPlus (u 0) (v 0)).ofLp i * (wMinus (u 0) (v 0)).ofLp i ≠ 0 :=
      abs_ne_zero.mp (by rw [← balancedness_ofLp_eq_abs_wPlus_mul_wMinus]; exact (hΔ i).ne')
    rcases mul_ne_zero_iff.mp hprod with ⟨hp0, hm0⟩
    let aP := (wPlus (u 0) (v 0)).ofLp i
    let aM := (wMinus (u 0) (v 0)).ofLp i
    let ξi : ℝ :=
      -∫ s in (0 : ℝ)..t, (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i
    have hθt : (predictor (u t) (v t)).ofLp i =
        (1 / 4 : ℝ) * (aP ^ 2 * Real.exp (2 * ξi) - aM ^ 2 * Real.exp (-2 * ξi)) := by
      rw [predictor_ofLp_eq_wPlus_sq_sub_wMinus_sq,
        isDLNGFSolution_wPlus_eq_exp h i ht, isDLNGFSolution_wMinus_eq_exp h i ht]
      have h1 : Real.exp (-∫ s in (0 : ℝ)..t,
          (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) ^ 2 =
          Real.exp (2 * ξi) := by
        rw [← Real.exp_nat_mul]; congr 1
      have h2 : Real.exp (∫ s in (0 : ℝ)..t,
          (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) ^ 2 =
          Real.exp (-2 * ξi) := by
        rw [← Real.exp_nat_mul]; congr 1; dsimp only [ξi]; rw [Nat.cast_ofNat]; ring
      rw [mul_pow, mul_pow, h1, h2]
      dsimp only [aP, aM]; ring
    have hθ0 : (predictor (u 0) (v 0)).ofLp i = (aP ^ 2 - aM ^ 2) / 4 :=
      predictor_ofLp_eq_wPlus_sq_sub_wMinus_sq (u 0) (v 0) i
    have hΔ0 : (balancedness (u 0) (v 0)).ofLp i = |aP * aM| :=
      balancedness_ofLp_eq_abs_wPlus_mul_wMinus (u 0) (v 0) i
    have hcoord := Optimization.gradHyperbolicEntropyCoord_sub_phi_eq_xi hp0 hm0 ξi
    rw [← Optimization.gradHyperbolicEntropyCoord_sq_sub_sq_div_four aP aM] at hcoord
    rw [PiLp.sub_apply, Optimization.gradHyperbolicEntropy_ofLp,
      Optimization.gradHyperbolicEntropy_ofLp, hΔ0, hθt, hθ0]
    rw [hcoord, PiLp.neg_apply, proj_intervalIntegral_eq hg_cont i 0 t]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Submodule.neg_mem _ (intervalIntegral_mem_featureSpan hg_cont
    (fun s ↦ gradLeastSquaresLoss_mem_featureSpan X y _) 0 t)

/-- If a DLN gradient-flow trajectory with positive initial balancedness converges to a critical
point of `dlnLoss X y`, the limit predictor is an interpolator. -/
theorem gf_grad_eq_zero_imp_interpolator {n d : ℕ} (hn : 0 < n)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hS : (interpolatorSet X y).Nonempty) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNGFSolution X y u v) (hΔ : ∀ i, 0 < (balancedness (u 0) (v 0)).ofLp i)
    {uInf vInf : EuclideanSpace ℝ (Fin d)} (hu : Tendsto u atTop (𝓝 uInf))
    (hv : Tendsto v atTop (𝓝 vInf))
    (hgrad : gradient (dlnLoss X y) (dlnPair uInf vInf) = 0) :
    predictor uInf vInf ∈ interpolatorSet X y := by
  have hbal_const : Tendsto (fun t ↦ balancedness (u t) (v t)) atTop
      (𝓝 (balancedness (u 0) (v 0))) :=
    tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
      (isDLNGFSolution_balancedness_eq h ht).symm)
  have hbal_lim : Tendsto (fun t ↦ balancedness (u t) (v t)) atTop
      (𝓝 (balancedness uInf vInf)) := by
    rw [tendsto_euclidean_iff] at hu hv ⊢
    intro i
    simpa only [balancedness_ofLp] using ((hu i).pow 2).sub ((hv i).pow 2) |>.abs
  have hbal_eq : balancedness uInf vInf = balancedness (u 0) (v 0) :=
    tendsto_nhds_unique hbal_lim hbal_const
  rw [gradient_dlnLoss, dlnU_dlnPair, dlnV_dlnPair, ← dlnPair_zero, dlnPair_inj] at hgrad
  rcases hgrad with ⟨hv0, hu0⟩
  have hL_zero : gradLeastSquaresLoss X y (predictor uInf vInf) = 0 := by
    ext i
    have hΔi : 0 < (balancedness uInf vInf).ofLp i := hbal_eq ▸ hΔ i
    have hne : uInf.ofLp i ^ 2 - vInf.ofLp i ^ 2 ≠ 0 := by
      rw [balancedness_ofLp] at hΔi; exact abs_pos.mp hΔi
    have hgi1 : (gradLeastSquaresLoss X y (predictor uInf vInf)).ofLp i * vInf.ofLp i = 0 := by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) hv0
    have hgi2 : (gradLeastSquaresLoss X y (predictor uInf vInf)).ofLp i * uInf.ofLp i = 0 := by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) hu0
    have hmul : (gradLeastSquaresLoss X y (predictor uInf vInf)).ofLp i *
        (uInf.ofLp i ^ 2 - vInf.ofLp i ^ 2) = 0 := by
      calc (gradLeastSquaresLoss X y (predictor uInf vInf)).ofLp i *
            (uInf.ofLp i ^ 2 - vInf.ofLp i ^ 2)
          = ((gradLeastSquaresLoss X y (predictor uInf vInf)).ofLp i * uInf.ofLp i) *
                uInf.ofLp i -
              ((gradLeastSquaresLoss X y (predictor uInf vInf)).ofLp i * vInf.ofLp i) *
                vInf.ofLp i := by ring
        _ = 0 := by rw [hgi1, hgi2]; ring
    exact (mul_eq_zero.mp hmul).resolve_right hne
  rcases hS with ⟨θStar, hStar⟩
  exact (gradLeastSquaresLoss_eq_zero_iff_mem_interpolatorSet hn hStar _).mp hL_zero

/-- **Gradient Flow Implicit Bias**: if a 2-layer DLN gradient flow
trajectory with positive initial balancedness converges in predictor to $\theta^{\mathrm{GF}} \in
\mathcal{S}$, then $\theta^{\mathrm{GF}}$ uniquely minimizes the hyperbolic Bregman divergence
$D_{\psi_{\Delta_0}}(\theta^\star, \theta_0)$ over $\theta^\star \in \mathcal{S}$. -/
theorem gf_implicit_bias {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} (h : IsDLNGFSolution X y u v)
    (hΔ : ∀ i, 0 < (balancedness (u 0) (v 0)).ofLp i)
    {θGF : EuclideanSpace ℝ (Fin d)}
    (hLim : Tendsto (fun t ↦ predictor (u t) (v t)) atTop (𝓝 θGF))
    (hGF : θGF ∈ interpolatorSet X y) :
    IsMinOn (fun θStar ↦
        Optimization.hyperbolicBregmanDiv (balancedness (u 0) (v 0)) θStar
          (predictor (u 0) (v 0)))
      (interpolatorSet X y) θGF ∧
    (∀ θStar ∈ interpolatorSet X y,
      Optimization.hyperbolicBregmanDiv (balancedness (u 0) (v 0)) θStar
          (predictor (u 0) (v 0)) =
        Optimization.hyperbolicBregmanDiv (balancedness (u 0) (v 0)) θGF
          (predictor (u 0) (v 0)) ↔
        θStar = θGF) ∧
    (∀ θStar ∈ interpolatorSet X y,
      IsMinOn (fun θ' ↦ Optimization.hyperbolicBregmanDiv (balancedness (u 0) (v 0)) θ'
          (predictor (u 0) (v 0))) (interpolatorSet X y) θStar ↔
        θStar = θGF) := by
  let Δ₀ := balancedness (u 0) (v 0)
  let θ₀ := predictor (u 0) (v 0)
  have hgrad_cont : Continuous (fun θ ↦ Optimization.gradHyperbolicEntropy Δ₀ θ) := by
    rw [continuous_euclidean]
    intro i
    simp only [Optimization.gradHyperbolicEntropy_ofLp]
    exact (Optimization.contDiff_gradHyperbolicEntropyCoord (Δ₀.ofLp i)).continuous
      |>.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hdiff_lim :
      Tendsto (fun t ↦ Optimization.gradHyperbolicEntropy Δ₀ (predictor (u t) (v t)) -
          Optimization.gradHyperbolicEntropy Δ₀ θ₀)
        atTop (𝓝 (Optimization.gradHyperbolicEntropy Δ₀ θGF -
          Optimization.gradHyperbolicEntropy Δ₀ θ₀)) :=
    (hgrad_cont.continuousAt.tendsto.comp hLim).sub_const _
  have hclosed : IsClosed (featureSpan X : Set (EuclideanSpace ℝ (Fin d))) :=
    (featureSpan X).isClosed_of_finiteDimensional
  have hmem_span : Optimization.gradHyperbolicEntropy Δ₀ θGF -
      Optimization.gradHyperbolicEntropy Δ₀ θ₀ ∈ featureSpan X :=
    hclosed.mem_of_tendsto hdiff_lim
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (isDLNGFSolution_mirror_flow h hΔ ht).2)
  have horth : ∀ θStar ∈ interpolatorSet X y,
      ⟪θStar - θGF, Optimization.gradHyperbolicEntropy Δ₀ θGF -
        Optimization.gradHyperbolicEntropy Δ₀ θ₀⟫_ℝ = 0 := fun θStar hStar ↦ by
    rw [real_inner_comm]
    exact (sub_mem_orthogonal_featureSpan_of_mem_interpolatorSet hStar hGF) _ hmem_span
  exact Optimization.hyperbolicBregmanDiv_unique_minimizer hΔ hGF horth

end GradientFlow

/-! ### 2. Global Existence, Uniqueness, Smoothness, and Linear Uniqueness (Appendix C.1) -/

section ODEExistenceUniqueness

private noncomputable def mgfField {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (lam : ℝ) :
    EuclideanSpace ℝ (Fin d ⊕ Fin d) × EuclideanSpace ℝ (Fin d ⊕ Fin d) →
      EuclideanSpace ℝ (Fin d ⊕ Fin d) × EuclideanSpace ℝ (Fin d ⊕ Fin d) :=
  fun z ↦ (z.2, (-lam⁻¹) • (z.2 + gradient (dlnLoss X y) z.1))

private lemma contDiff_mgfField {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (lam : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mgfField X y lam) := by
  have hG := contDiff_gradient_dlnLoss X y
  exact contDiff_snd.prodMk ((contDiff_snd.add (hG.comp contDiff_fst)).const_smul (-lam⁻¹))

private lemma mgfField_lipschitzOn_closedBall {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (lam : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d ⊕ Fin d) × EuclideanSpace ℝ (Fin d ⊕ Fin d)) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (mgfField X y lam) (Metric.closedBall z₀ R) :=
  (contDiff_mgfField X y lam).contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall z₀ R) (isCompact_closedBall z₀ R)

private lemma isDLNMGFSolution_deriv_pair_eq {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) :
    let w : ℝ → EuclideanSpace ℝ (Fin d ⊕ Fin d) := fun t ↦ dlnPair (u t) (v t)
    let z : ℝ → EuclideanSpace ℝ (Fin d ⊕ Fin d) × EuclideanSpace ℝ (Fin d ⊕ Fin d) :=
      fun t ↦ (w t, deriv w t)
    ∀ t ≥ 0, HasDerivAt z (mgfField X y lam (z t)) t := by
  intro w z t ht
  rcases (isDLNMGFSolution_def X y lam u v).mp h with ⟨hflow, _, _⟩
  rcases (Optimization.isHeavyBallFlow_iff _ _ _).mp hflow with ⟨hsmooth, hode⟩
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) w := hsmooth
  have hsucc := (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp h2
  have hw1 : Differentiable ℝ w := hsucc.1
  have hw2 : Differentiable ℝ (deriv w) := (contDiff_one_iff_deriv.mp hsucc.2.2).1
  have hddw : deriv (deriv w) t = (-lam⁻¹) • (deriv w t + gradient (dlnLoss X y) (w t)) := by
    have h0 := hode t ht
    have hsub : lam • deriv (deriv w) t = -(deriv w t + gradient (dlnLoss X y) (w t)) :=
      eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using h0)
    rw [neg_smul, ← smul_neg, ← hsub, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  have hd : HasDerivAt z (deriv w t, deriv (deriv w) t) t :=
    (hw1 t).hasDerivAt.prodMk (hw2 t).hasDerivAt
  simpa only [z, mgfField, hddw] using hd

/-- **Uniqueness of MGF Solutions on $[0, \infty)$ (Appendix C.1)**: if $\lambda > 0$ and
two MGF trajectories $(u_1, v_1)$ and $(u_2, v_2)$ satisfy $u_1(0) = u_2(0)$ and
$v_1(0) = v_2(0)$, then they agree for all $t \ge 0$. -/
theorem isDLNMGFSolution_unique_on_nonneg {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u₁ v₁ u₂ v₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsDLNMGFSolution X y lam u₁ v₁) (h₂ : IsDLNMGFSolution X y lam u₂ v₂)
    (hu0 : u₁ 0 = u₂ 0) (hv0 : v₁ 0 = v₂ 0) {t : ℝ} (ht : 0 ≤ t) :
    u₁ t = u₂ t ∧ v₁ t = v₂ t := by
  let w₁ : ℝ → EuclideanSpace ℝ (Fin d ⊕ Fin d) := fun s ↦ dlnPair (u₁ s) (v₁ s)
  let w₂ : ℝ → EuclideanSpace ℝ (Fin d ⊕ Fin d) := fun s ↦ dlnPair (u₂ s) (v₂ s)
  let z₁ := fun s ↦ (w₁ s, deriv w₁ s)
  let z₂ := fun s ↦ (w₂ s, deriv w₂ s)
  have hz₁ := isDLNMGFSolution_deriv_pair_eq hlam h₁
  have hz₂ := isDLNMGFSolution_deriv_pair_eq hlam h₂
  rcases (isDLNMGFSolution_def X y lam u₁ v₁).mp h₁ with ⟨hflow₁, hdu₁0, hdv₁0⟩
  rcases (isDLNMGFSolution_def X y lam u₂ v₂).mp h₂ with ⟨hflow₂, hdu₂0, hdv₂0⟩
  have hz_cont₁ : Continuous z₁ := by
    have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) w₁ :=
      ((Optimization.isHeavyBallFlow_iff _ _ _).mp hflow₁).1
    exact h2.continuous.prodMk ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp h2).2.2.continuous
  have hz_cont₂ : Continuous z₂ := by
    have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) w₂ :=
      ((Optimization.isHeavyBallFlow_iff _ _ _).mp hflow₂).1
    exact h2.continuous.prodMk ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp h2).2.2.continuous
  let T := t + 1
  have hT : 0 < T := by linarith
  have hne : (Icc 0 T).Nonempty := ⟨0, le_rfl, hT.le⟩
  obtain ⟨s₁, _, hs₁⟩ := isCompact_Icc.exists_isMaxOn hne hz_cont₁.norm.continuousOn
  obtain ⟨s₂, _, hs₂⟩ := isCompact_Icc.exists_isMaxOn hne hz_cont₂.norm.continuousOn
  let R : ℝ := max ‖z₁ s₁‖ ‖z₂ s₂‖
  obtain ⟨K, hLip⟩ := mgfField_lipschitzOn_closedBall X y lam 0 R
  have hz1_mem : ∀ s ∈ Ico 0 T, z₁ s ∈ Metric.closedBall (0 : _ × _) R := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hs₁ ⟨hs.1, hs.2.le⟩).trans (le_max_left _ _)
  have hz2_mem : ∀ s ∈ Ico 0 T, z₂ s ∈ Metric.closedBall (0 : _ × _) R := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hs₂ ⟨hs.1, hs.2.le⟩).trans (le_max_right _ _)
  have hz0 : z₁ 0 = z₂ 0 := by
    have hd1 : deriv w₁ 0 = 0 := by
      have hdu := h₁.contDiff_u.differentiable two_ne_zero
      have hdv := h₁.contDiff_v.differentiable two_ne_zero
      change deriv (fun s ↦ dlnPair (u₁ s) (v₁ s)) 0 = 0
      rw [deriv_dlnPair_clm hdu hdv 0, hdu₁0, hdv₁0, dlnPair_zero]
    have hd2 : deriv w₂ 0 = 0 := by
      have hdu := h₂.contDiff_u.differentiable two_ne_zero
      have hdv := h₂.contDiff_v.differentiable two_ne_zero
      change deriv (fun s ↦ dlnPair (u₂ s) (v₂ s)) 0 = 0
      rw [deriv_dlnPair_clm hdu hdv 0, hdu₂0, hdv₂0, dlnPair_zero]
    simp only [z₁, z₂, w₁, w₂, hu0, hv0, hd1, hd2]
  have heq := ODE_solution_unique_of_mem_Icc_right (fun s _ ↦ hLip)
    hz_cont₁.continuousOn (fun s hs ↦ (hz₁ s hs.1).hasDerivWithinAt) hz1_mem
    hz_cont₂.continuousOn (fun s hs ↦ (hz₂ s hs.1).hasDerivWithinAt) hz2_mem
    hz0 (⟨ht, by linarith⟩ : t ∈ Icc 0 T)
  have hw_eq : w₁ t = w₂ t := congrArg Prod.fst heq
  exact dlnPair_inj.mp hw_eq

/-- **$C^\infty$ Smoothness Bootstrap (Appendix C.1)**: for $\lambda > 0$, any MGF trajectory
$(u, v)$ is of class $C^\infty$ (`ContDiffOn ℝ (⊤ : ℕ∞)`) on $(0, \infty)$. -/
theorem isDLNMGFSolution_contDiff_top {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) :
    ContDiffOn ℝ (⊤ : ℕ∞) u (Ioi 0) ∧ ContDiffOn ℝ (⊤ : ℕ∞) v (Ioi 0) := by
  let w : ℝ → EuclideanSpace ℝ (Fin d ⊕ Fin d) := fun t ↦ dlnPair (u t) (v t)
  rcases (isDLNMGFSolution_def X y lam u v).mp h with ⟨hflow, _, _⟩
  rcases (Optimization.isHeavyBallFlow_iff _ _ _).mp hflow with ⟨hsmooth, hode⟩
  have hG : ContDiff ℝ (⊤ : ℕ∞) (gradient (dlnLoss X y)) := contDiff_gradient_dlnLoss X y
  have hnat : ∀ k : ℕ, ContDiffOn ℝ (k : ℕ∞ω) w (Ioi 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | _ | m
      · exact (hsmooth.of_le (by simp)).contDiffOn
      · exact (hsmooth.of_le (by simp)).contDiffOn
      · exact hsmooth.contDiffOn
      · have hm2 : ContDiffOn ℝ ((m + 2 : ℕ) : ℕ∞ω) w (Ioi 0) := ih (m + 2) (by omega)
        have hm2' : ContDiffOn ℝ (((m + 1 : ℕ) : ℕ∞ω) + 1) w (Ioi 0) := by
          have heq : (((m + 1 : ℕ) : ℕ∞ω) + 1) = ((m + 2 : ℕ) : ℕ∞ω) := by norm_cast
          exact heq ▸ hm2
        have hw_succ := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hm2'
        have hw_diff : Differentiable ℝ w :=
          (hsmooth.of_le (by norm_num)).differentiable one_ne_zero
        have hddw_c : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (deriv (deriv w)) (Ioi 0) := by
          have hrhs : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω)
              (fun t ↦ (-lam⁻¹) • (deriv w t + gradient (dlnLoss X y) (w t))) (Ioi 0) := by
            have hGm : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞ω) (gradient (dlnLoss X y)) :=
              hG.of_le (by simp)
            exact (hw_succ.2.2.add (hGm.comp_contDiffOn (hm2.of_le (by norm_cast; omega))))
              |>.const_smul _
          refine hrhs.congr fun t ht ↦ ?_
          have h0 := hode t (le_of_lt ht)
          have hsub : lam • deriv (deriv w) t = -(deriv w t + gradient (dlnLoss X y) (w t)) :=
            eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using h0)
          rw [neg_smul, ← smul_neg, ← hsub, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
        have hdw_c : ContDiffOn ℝ ((m + 2 : ℕ) : ℕ∞ω) (deriv w) (Ioi 0) := by
          have hdw_diff : Differentiable ℝ (deriv w) :=
            ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hsmooth).2.2.differentiable
              one_ne_zero
          have heq : ((m + 2 : ℕ) : ℕ∞ω) = ((m + 1 : ℕ) : ℕ∞ω) + 1 := by norm_cast
          rw [heq, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
          exact ⟨hdw_diff.differentiableOn, by simp, hddw_c⟩
        have heq3 : ((m + 3 : ℕ) : ℕ∞ω) = ((m + 2 : ℕ) : ℕ∞ω) + 1 := by norm_cast
        have hgoal : ContDiffOn ℝ ((m + 3 : ℕ) : ℕ∞ω) w (Ioi 0) := by
          rw [heq3, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
          exact ⟨hw_diff.differentiableOn, by simp, hdw_c⟩
        exact hgoal
  have hw_top : ContDiffOn ℝ (⊤ : ℕ∞) w (Ioi 0) := contDiffOn_infty.mpr hnat
  have hu_eq : (fun t ↦ dlnUCLM d (w t)) = u := funext fun t ↦ by
    rw [dlnUCLM_apply]
    exact dlnU_dlnPair (u t) (v t)
  have hv_eq : (fun t ↦ dlnVCLM d (w t)) = v := funext fun t ↦ by
    rw [dlnVCLM_apply]
    exact dlnV_dlnPair (u t) (v t)
  exact ⟨hu_eq ▸ (dlnUCLM d).contDiff.comp_contDiffOn hw_top,
    hv_eq ▸ (dlnVCLM d).contDiff.comp_contDiffOn hw_top⟩

private lemma exists_mgf_sol_on_Icc {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (w₀ : EuclideanSpace ℝ (Fin d ⊕ Fin d))
    (T : ℝ) (hT : 1 ≤ T) :
    ∃ α : ℝ → EuclideanSpace ℝ (Fin d ⊕ Fin d) × EuclideanSpace ℝ (Fin d ⊕ Fin d),
      α 0 = (w₀, 0) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt α (mgfField X y lam (α t)) (Icc 0 T) t := by
  let E := EuclideanSpace ℝ (Fin d ⊕ Fin d)
  let G := gradient (dlnLoss X y)
  let z₀ : E × E := (w₀, 0)
  let E₀ : ℝ := dlnLoss X y w₀
  have hE₀ : 0 ≤ E₀ := dlnLoss_nonneg X y w₀
  let Mp : ℝ := √((2 / lam) * E₀)
  have hMp : 0 ≤ Mp := Real.sqrt_nonneg _
  let R₁ : ℝ := max (Mp * T) Mp + 1
  have hR₁ : 1 ≤ R₁ := le_add_of_nonneg_of_le (le_max_of_le_right hMp) le_rfl
  have hcpt1 : IsCompact (Metric.closedBall z₀ (R₁ + 1)) := isCompact_closedBall z₀ (R₁ + 1)
  have hne1 : (Metric.closedBall z₀ (R₁ + 1)).Nonempty :=
    ⟨z₀, Metric.mem_closedBall_self (by linarith)⟩
  obtain ⟨zx, _, hzx⟩ :=
    hcpt1.exists_isMaxOn hne1 (contDiff_mgfField X y lam).continuous.norm.continuousOn
  let L : ℝ≥0 := Real.toNNReal (‖mgfField X y lam zx‖ + 1)
  have hL_coe : (L : ℝ) = ‖mgfField X y lam zx‖ + 1 := Real.coe_toNNReal _ (by positivity)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by rw [hL_coe]; positivity
  let a : ℝ := (L : ℝ) * T + R₁ + 2
  have ha_nn : 0 ≤ a := by positivity
  have hRa : R₁ + 1 ≤ a := by
    have : 0 ≤ (L : ℝ) * T := mul_nonneg L.2 (by linarith)
    linarith [hR₁]
  let χ : E × E → ℝ := fun z ↦ Real.smoothTransition (R₁ + 1 - ‖z - z₀‖)
  let Vtilde : E × E → E × E := fun z ↦ χ z • mgfField X y lam z
  have hV_bd : ∀ z ∈ Metric.closedBall z₀ a, ‖Vtilde z‖ ≤ (L : ℝ) := fun z _ ↦ by
    by_cases hz : ‖z - z₀‖ ≤ R₁ + 1
    · have hmem : z ∈ Metric.closedBall z₀ (R₁ + 1) := by
        rwa [Metric.mem_closedBall, dist_eq_norm]
      have hχ : |χ z| ≤ 1 := by
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      calc ‖Vtilde z‖ = |χ z| * ‖mgfField X y lam z‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖mgfField X y lam zx‖ :=
            mul_le_mul hχ (hzx hmem) (norm_nonneg _) zero_le_one
        _ ≤ (L : ℝ) := by rw [hL_coe]; linarith
    · push Not at hz
      have hχ0 : χ z = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [Vtilde, hχ0, zero_smul, norm_zero]
      exact hL_pos.le
  have hχ_lip : ∃ Ks : ℝ≥0, LipschitzOnWith Ks χ (Metric.closedBall z₀ a) := by
    obtain ⟨Ks, hKs⟩ := (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).contDiffOn
      |>.exists_lipschitzOnWith one_ne_zero (convex_Icc (R₁ + 1 - a) (R₁ + 1)) isCompact_Icc
    refine ⟨Ks, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    have hm₁ : R₁ + 1 - ‖z₁ - z₀‖ ∈ Icc (R₁ + 1 - a) (R₁ + 1) := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz₁
      exact ⟨by linarith, by linarith [norm_nonneg (z₁ - z₀)]⟩
    have hm₂ : R₁ + 1 - ‖z₂ - z₀‖ ∈ Icc (R₁ + 1 - a) (R₁ + 1) := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz₂
      exact ⟨by linarith, by linarith [norm_nonneg (z₂ - z₀)]⟩
    refine (hKs hm₁ hm₂).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ≥0∞) ≤ (Ks : ℝ≥0∞))
    rw [edist_dist, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, dist_eq_norm]
    calc |R₁ + 1 - ‖z₁ - z₀‖ - (R₁ + 1 - ‖z₂ - z₀‖)|
        = |‖z₂ - z₀‖ - ‖z₁ - z₀‖| := by congr 1; ring
      _ ≤ ‖(z₂ - z₀) - (z₁ - z₀)‖ := abs_norm_sub_norm_le _ _
      _ = ‖z₁ - z₂‖ := by rw [sub_sub_sub_cancel_right, norm_sub_rev]
  obtain ⟨Ks, hKs⟩ := hχ_lip
  obtain ⟨KV, hKV⟩ := mgfField_lipschitzOn_closedBall X y lam z₀ a
  obtain ⟨zM, _, hzM⟩ := (isCompact_closedBall z₀ a).exists_isMaxOn
    ⟨z₀, Metric.mem_closedBall_self ha_nn⟩
    (contDiff_mgfField X y lam).continuous.norm.continuousOn
  let MV : ℝ≥0 := Real.toNNReal ‖mgfField X y lam zM‖
  have hMV_coe : (MV : ℝ) = ‖mgfField X y lam zM‖ := Real.coe_toNNReal _ (norm_nonneg _)
  have hV_lip : LipschitzOnWith (Ks * MV + KV) Vtilde (Metric.closedBall z₀ a) := by
    intro z₁ hz₁ z₂ hz₂
    have hsplit : Vtilde z₁ - Vtilde z₂ =
        (χ z₁ - χ z₂) • mgfField X y lam z₁ +
          χ z₂ • (mgfField X y lam z₁ - mgfField X y lam z₂) := by
      dsimp only [Vtilde]; rw [sub_smul, smul_sub]; abel
    have hed : edist (Vtilde z₁) (Vtilde z₂) ≤
        edist (χ z₁) (χ z₂) * (MV : ℝ≥0∞) +
          1 * edist (mgfField X y lam z₁) (mgfField X y lam z₂) := by
      rw [edist_dist, dist_eq_norm, hsplit]
      calc ENNReal.ofReal ‖(χ z₁ - χ z₂) • mgfField X y lam z₁ +
              χ z₂ • (mgfField X y lam z₁ - mgfField X y lam z₂)‖
          ≤ ENNReal.ofReal (|χ z₁ - χ z₂| * ‖mgfField X y lam z₁‖ +
              |χ z₂| * ‖mgfField X y lam z₁ - mgfField X y lam z₂‖) := by
            refine ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans (add_le_add ?_ ?_))
            · rw [norm_smul, Real.norm_eq_abs]
            · rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ENNReal.ofReal (|χ z₁ - χ z₂| * (MV : ℝ) +
              1 * ‖mgfField X y lam z₁ - mgfField X y lam z₂‖) := by
            refine ENNReal.ofReal_le_ofReal (add_le_add
              (mul_le_mul_of_nonneg_left (hMV_coe ▸ hzM hz₁) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right
                ((abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le
                  (Real.smoothTransition.le_one _)) (norm_nonneg _)))
        _ = ENNReal.ofReal (|χ z₁ - χ z₂| * (MV : ℝ)) +
              ENNReal.ofReal (1 * ‖mgfField X y lam z₁ - mgfField X y lam z₂‖) :=
            ENNReal.ofReal_add (by positivity) (by positivity)
        _ = edist (χ z₁) (χ z₂) * (MV : ℝ≥0∞) +
              1 * edist (mgfField X y lam z₁) (mgfField X y lam z₂) := by
            simp only [edist_dist, dist_eq_norm, Real.norm_eq_abs, one_mul,
              ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_coe_nnreal]
    calc edist (Vtilde z₁) (Vtilde z₂)
        ≤ ((Ks : ℝ≥0∞) * edist z₁ z₂) * (MV : ℝ≥0∞) +
            1 * ((KV : ℝ≥0∞) * edist z₁ z₂) :=
          hed.trans (add_le_add
            (mul_le_mul_of_nonneg_right (hKs hz₁ hz₂) (by positivity : (0 : ℝ≥0∞) ≤ _))
            (mul_le_mul_of_nonneg_left (hKV hz₁ hz₂) (by positivity : (0 : ℝ≥0∞) ≤ _)))
      _ = ((Ks * MV + KV : ℝ≥0) : ℝ≥0∞) * edist z₁ z₂ := by
          push_cast; ring
  have hPL := IsPicardLindelof.of_time_independent (tmin := 0) (tmax := T)
    (t₀ := ⟨0, le_rfl, by linarith⟩) (x₀ := z₀) (a := Real.toNNReal a) (r := 0)
    (L := L) (K := Ks * MV + KV)
    (by simpa [Real.coe_toNNReal _ ha_nn] using hV_bd)
    (by simpa [Real.coe_toNNReal _ ha_nn] using hV_lip)
    (by simp only [NNReal.coe_zero, sub_zero, max_eq_left (by linarith : 0 ≤ T), sub_self,
        Real.coe_toNNReal _ ha_nn]; dsimp [a]; linarith [hR₁])
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hα_cont : ContinuousOn α (Icc 0 T) := fun t ht ↦ (hα t ht).continuousWithinAt
  let w : ℝ → E := fun t ↦ (α t).1
  let p : ℝ → E := fun t ↦ (α t).2
  have hw_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (χ (α t) • p t) (Icc 0 T) t := fun t ht ↦
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hα t ht)
  have hp_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt p (χ (α t) • ((-lam⁻¹) • (p t + G (w t)))) (Icc 0 T) t := fun t ht ↦
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hα t ht)
  let en : ℝ → ℝ := fun t ↦ dlnLoss X y (w t) + (lam / 2) * ‖p t‖ ^ 2
  have hen_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt en (-χ (α t) * ‖p t‖ ^ 2) (Icc 0 T) t :=
    fun t ht ↦ by
    have hL_d : HasDerivWithinAt (fun s ↦ dlnLoss X y (w s))
        ⟪G (w t), χ (α t) • p t⟫_ℝ (Icc 0 T) t := by
      have hg := (hasGradientAt_dlnLoss X y (w t)).hasFDerivAt
      rw [← gradient_dlnLoss] at hg
      exact (hg.comp_hasDerivWithinAt t (hw_deriv t ht)).congr_deriv
        (InnerProductSpace.toDual_apply_apply)
    have hp_sq : HasDerivWithinAt (fun s ↦ ‖p s‖ ^ 2)
        (2 * ⟪χ (α t) • ((-lam⁻¹) • (p t + G (w t))), p t⟫_ℝ) (Icc 0 T) t := by
      have hin := (hp_deriv t ht).inner ℝ (hp_deriv t ht)
      have hev : (fun s ↦ ‖p s‖ ^ 2) =ᶠ[𝓝[Icc 0 T] t] (fun s ↦ ⟪p s, p s⟫_ℝ) :=
        Eventually.of_forall fun s ↦ (real_inner_self_eq_norm_sq (p s)).symm
      refine (hin.congr_of_eventuallyEq hev
        (real_inner_self_eq_norm_sq (p t)).symm).congr_deriv ?_
      rw [real_inner_comm]; ring
    refine (hL_d.fun_add (hp_sq.const_mul (lam / 2))).congr_deriv ?_
    rw [real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
      inner_add_left, real_inner_self_eq_norm_sq]
    have hinv : lam / 2 * (2 * (χ (α t) * (-lam⁻¹ * (‖p t‖ ^ 2 + ⟪G (w t), p t⟫_ℝ)))) =
        -χ (α t) * (‖p t‖ ^ 2 + ⟪G (w t), p t⟫_ℝ) := by
      have := hlam.ne'; field_simp
    linarith
  have hen_anti : AntitoneOn en (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hen_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hen_deriv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.smoothTransition.nonneg _)) (sq_nonneg _))
  have hp_bd : ∀ t ∈ Icc 0 T, ‖p t‖ ≤ Mp := fun t ht ↦ by
    have h0mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, by linarith⟩
    have hle := hen_anti h0mem ht ht.1
    have hp0 : p 0 = 0 := congrArg Prod.snd hα0
    have hw0 : w 0 = w₀ := congrArg Prod.fst hα0
    have hloss : 0 ≤ dlnLoss X y (w t) := dlnLoss_nonneg X y (w t)
    have hsq : ‖p t‖ ^ 2 ≤ (2 / lam) * E₀ := by
      have hlam_sq : (lam / 2) * ‖p t‖ ^ 2 ≤ E₀ := by
        dsimp only [en] at hle
        rw [hw0, hp0, norm_zero] at hle
        simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at hle
        change _ ≤ E₀ at hle
        linarith
      calc ‖p t‖ ^ 2 = ((lam / 2) * ‖p t‖ ^ 2) * (2 / lam) := by
            have := hlam.ne'; field_simp
        _ ≤ E₀ * (2 / lam) := mul_le_mul_of_nonneg_right hlam_sq (by positivity)
        _ = (2 / lam) * E₀ := mul_comm _ _
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hw_bd : ∀ t ∈ Icc 0 T, ‖w t - w₀‖ ≤ Mp * T := fun t ht ↦ by
    have hnorm_d : ∀ s ∈ Icc 0 T, ‖χ (α s) • p s‖ ≤ Mp := fun s hs ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      calc χ (α s) * ‖p s‖ ≤ 1 * Mp :=
            mul_le_mul (Real.smoothTransition.le_one _) (hp_bd s hs) (norm_nonneg _) zero_le_one
        _ = Mp := one_mul _
    have hmvt := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hw_deriv hnorm_d ⟨le_rfl, by linarith⟩ ht
    have hw0 : w 0 = w₀ := congrArg Prod.fst hα0
    rw [hw0, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left ht.2 hMp)
  refine ⟨α, hα0, fun t ht ↦ ?_⟩
  have hnorm_α : ‖α t - z₀‖ < R₁ := by
    have h1 : ‖w t - w₀‖ ≤ max (Mp * T) Mp := (hw_bd t ht).trans (le_max_left _ _)
    have h2 : ‖p t - 0‖ ≤ max (Mp * T) Mp := by
      simpa using (hp_bd t ht).trans (le_max_right (Mp * T) Mp)
    have hmax : ‖α t - z₀‖ = max ‖w t - w₀‖ ‖p t - 0‖ := rfl
    rw [hmax]; dsimp [R₁]; linarith [max_le h1 h2]
  have hχ_one : ∀ s ∈ Icc 0 T, χ (α s) = 1 := fun s hs ↦ by
    apply Real.smoothTransition.one_of_one_le
    have h1 : ‖w s - w₀‖ ≤ max (Mp * T) Mp := (hw_bd s hs).trans (le_max_left _ _)
    have h2 : ‖p s - 0‖ ≤ max (Mp * T) Mp := by
      simpa using (hp_bd s hs).trans (le_max_right (Mp * T) Mp)
    have hmax : ‖α s - z₀‖ ≤ max (Mp * T) Mp := max_le h1 h2
    dsimp [R₁]; linarith
  have hV_eq : ∀ s ∈ Icc 0 T, Vtilde (α s) = mgfField X y lam (α s) := fun s hs ↦ by
    dsimp only [Vtilde]; rw [hχ_one s hs, one_smul]
  exact (hα t ht).congr_deriv (hV_eq t ht)

/-- **Global Existence of MGF Solutions (Appendix C.1)**: for any $\lambda > 0$ and any initial
weights $(u_0, v_0)$, there exists a global $C^2$ trajectory $(u, v)$ solving MGF with
$u(0) = u_0$, $v(0) = v_0$, and $\dot{u}(0) = \dot{v}(0) = 0$. -/
theorem exists_isDLNMGFSolution {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (u₀ v₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ u v : ℝ → EuclideanSpace ℝ (Fin d), u 0 = u₀ ∧ v 0 = v₀ ∧ IsDLNMGFSolution X y lam u v := by
  let E := EuclideanSpace ℝ (Fin d ⊕ Fin d)
  let G := gradient (dlnLoss X y)
  let w₀ : E := dlnPair u₀ v₀
  obtain ⟨αN, hαN⟩ := Classical.axiom_of_choice fun N : ℕ ↦
    exists_mgf_sol_on_Icc X y hlam w₀ ((N : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hagree : ∀ N M : ℕ, N ≤ M → ∀ t ∈ Icc 0 ((N : ℝ) + 1), αN N t = αN M t := by
    intro N M hNM t ht
    have hM_le : (N : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hNM
    have hcontN : ContinuousOn (αN N) (Icc 0 ((N : ℝ) + 1)) :=
      fun s hs ↦ ((hαN N).2 s hs).continuousWithinAt
    have hcontM : ContinuousOn (αN M) (Icc 0 ((N : ℝ) + 1)) :=
      fun s hs ↦ (((hαN M).2 s ⟨hs.1, hs.2.trans hM_le⟩).mono
        (Icc_subset_Icc_right hM_le)).continuousWithinAt
    have hne : (Icc 0 ((N : ℝ) + 1)).Nonempty := ⟨0, le_rfl, by positivity⟩
    obtain ⟨s₁, _, hs₁⟩ := isCompact_Icc.exists_isMaxOn hne hcontN.norm
    obtain ⟨s₂, _, hs₂⟩ := isCompact_Icc.exists_isMaxOn hne hcontM.norm
    obtain ⟨K, hLip⟩ := mgfField_lipschitzOn_closedBall X y lam 0 (max ‖αN N s₁‖ ‖αN M s₂‖)
    have hmemN : ∀ s ∈ Ico 0 ((N : ℝ) + 1),
        αN N s ∈ Metric.closedBall (0 : E × E) (max ‖αN N s₁‖ ‖αN M s₂‖) := fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hs₁ ⟨hs.1, hs.2.le⟩).trans (le_max_left _ _)
    have hmemM : ∀ s ∈ Ico 0 ((N : ℝ) + 1),
        αN M s ∈ Metric.closedBall (0 : E × E) (max ‖αN N s₁‖ ‖αN M s₂‖) := fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hs₂ ⟨hs.1, hs.2.le⟩).trans (le_max_right _ _)
    have hderN : ∀ s ∈ Ico 0 ((N : ℝ) + 1),
        HasDerivWithinAt (αN N) (mgfField X y lam (αN N s)) (Ici s) s := fun s hs ↦
      ((hαN N).2 s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
    have hderM : ∀ s ∈ Ico 0 ((N : ℝ) + 1),
        HasDerivWithinAt (αN M) (mgfField X y lam (αN M s)) (Ici s) s := fun s hs ↦
      ((hαN M).2 s ⟨hs.1, hs.2.le.trans hM_le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hs.1, hs.2.trans_le hM_le⟩)
    exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hLip)
      hcontN hderN hmemN hcontM hderM hmemM ((hαN N).1.trans (hαN M).1.symm) ht
  let αpos : ℝ → E × E := fun t ↦ αN (Nat.floor t) t
  have hαpos_eq : ∀ N : ℕ, ∀ t ∈ Icc 0 ((N : ℝ) + 1), αpos t = αN N t := by
    intro N t ht
    by_cases hle : Nat.floor t ≤ N
    · have hfl : t ∈ Icc 0 ((Nat.floor t : ℝ) + 1) :=
        ⟨ht.1, (Nat.lt_floor_add_one t).le⟩
      exact hagree (Nat.floor t) N hle t hfl
    · have hlt : N < Nat.floor t := lt_of_not_ge hle
      exact (hagree N (Nat.floor t) hlt.le t ht).symm
  let a₀ : E := (-lam⁻¹) • G w₀
  let w : ℝ → E := fun t ↦ if 0 ≤ t then (αpos t).1 else w₀ + ((1 / 2 : ℝ) * t ^ 2) • a₀
  let p : ℝ → E := fun t ↦ if 0 ≤ t then (αpos t).2 else t • a₀
  have hw0 : w 0 = w₀ := by
    have h0 : αpos 0 = αN 0 0 := hαpos_eq 0 0 ⟨le_rfl, by norm_num⟩
    dsimp only [w]
    rw [ite_eq_left le_rfl, h0, (hαN 0).1]
  have hp0 : p 0 = 0 := by
    have h0 : αpos 0 = αN 0 0 := hαpos_eq 0 0 ⟨le_rfl, by norm_num⟩
    dsimp only [p]
    rw [ite_eq_left le_rfl, h0, (hαN 0).1]
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (p t) t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hleft : HasDerivAt (fun s : ℝ ↦ w₀ + ((1 / 2 : ℝ) * s ^ 2) • a₀) (t • a₀) t := by
        have hs : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
        simpa using (hs.smul_const a₀).const_add w₀
      have heq : w =ᶠ[𝓝 t] fun s ↦ w₀ + ((1 / 2 : ℝ) * s ^ 2) • a₀ :=
        Filter.Eventually.mono (Iio_mem_nhds ht) fun s (hs : s < 0) ↦
          ite_eq_right (not_le.mpr hs)
      simpa only [p, ite_eq_right (not_le.mpr ht)] using hleft.congr_of_eventuallyEq heq
    · have hleft : HasDerivWithinAt w (p 0) (Iic 0) 0 := by
        have hd : HasDerivAt (fun s : ℝ ↦ w₀ + ((1 / 2 : ℝ) * s ^ 2) • a₀) 0 0 := by
          have hs : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) 0 0 := by
            simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ))
          simpa using (hs.smul_const a₀).const_add w₀
        have hw0' : w 0 = w₀ + ((1 / 2 : ℝ) * (0 : ℝ) ^ 2) • a₀ := by simpa using hw0
        rw [hp0]
        refine hd.hasDerivWithinAt.congr (fun s (hs : s ≤ 0) ↦ ?_) hw0'
        rcases eq_or_lt_of_le hs with rfl | hslt
        · exact hw0'
        · exact ite_eq_right (not_le.mpr hslt)
      have hright : HasDerivWithinAt w (p 0) (Ici 0) 0 := by
        have hα0 := (hαN 0).2 0 ⟨le_rfl, by norm_num⟩
        have hf0 : HasDerivWithinAt (fun s ↦ (αN 0 s).1) (mgfField X y lam (αN 0 0)).1
            (Icc 0 ((0 : ℕ) + 1 : ℝ)) 0 :=
          (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt 0 hα0
        have heq_Icc : ∀ s ∈ Icc (0 : ℝ) 1, w s = (αN 0 s).1 := fun s hs ↦ by
          dsimp only [w]
          rw [ite_eq_left hs.1, hαpos_eq 0 s (by simpa using hs)]
        have hIcc : HasDerivWithinAt w (p 0) (Icc (0 : ℝ) 1) 0 := by
          have hf0' : HasDerivWithinAt (fun s ↦ (αN 0 s).1) (p 0) (Icc (0 : ℝ) 1) 0 := by
            simpa only [mgfField, (hαN 0).1, hp0, Nat.cast_zero, zero_add] using hf0
          exact hf0'.congr heq_Icc (heq_Icc 0 ⟨le_rfl, zero_le_one⟩)
        exact hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨le_rfl, zero_lt_one⟩)
      have hunion := hleft.union hright
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · let N := Nat.floor t + 1
      have ht_mem : t ∈ Ioo (0 : ℝ) ((N : ℝ) + 1) :=
        ⟨ht, (Nat.lt_floor_add_one t).trans (by dsimp [N]; push_cast; linarith)⟩
      have hαt := (hαN N).2 t ⟨ht_mem.1.le, ht_mem.2.le⟩
      have hw_t : HasDerivWithinAt (fun s ↦ (αN N s).1) ((αN N t).2)
          (Icc 0 ((N : ℝ) + 1)) t :=
        (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t hαt
      have hev : w =ᶠ[𝓝 t] fun s ↦ (αN N s).1 :=
        Filter.Eventually.mono (Ioo_mem_nhds ht_mem.1 ht_mem.2) fun s hs ↦ by
          dsimp only [w]
          rw [ite_eq_left hs.1.le, hαpos_eq N s ⟨hs.1.le, hs.2.le⟩]
      have hw_nhds : HasDerivAt (fun s ↦ (αN N s).1) ((αN N t).2) t :=
        hw_t.hasDerivAt (Icc_mem_nhds ht_mem.1 ht_mem.2)
      have hp_eq : p t = (αN N t).2 := by
        dsimp only [p]
        rw [ite_eq_left ht.le, hαpos_eq N t ⟨ht_mem.1.le, ht_mem.2.le⟩]
      rw [hp_eq]; exact hw_nhds.congr_of_eventuallyEq hev
  let q : ℝ → E := fun t ↦ if 0 ≤ t then (-lam⁻¹) • (p t + G (w t)) else a₀
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (q t) t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hleft : HasDerivAt (fun s : ℝ ↦ s • a₀) a₀ t := by
        simpa using (hasDerivAt_id' t).smul_const a₀
      have heq : p =ᶠ[𝓝 t] fun s ↦ s • a₀ :=
        Filter.Eventually.mono (Iio_mem_nhds ht) fun s (hs : s < 0) ↦
          ite_eq_right (not_le.mpr hs)
      simpa only [q, ite_eq_right (not_le.mpr ht)] using hleft.congr_of_eventuallyEq heq
    · have hleft : HasDerivWithinAt p (q 0) (Iic 0) 0 := by
        have hd : HasDerivAt (fun s : ℝ ↦ s • a₀) a₀ 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).smul_const a₀
        have hq0 : q 0 = a₀ := by
          dsimp only [q]; rw [ite_eq_left le_rfl, hp0, hw0, zero_add]
        have hp0' : p 0 = (0 : ℝ) • a₀ := by rw [hp0, zero_smul]
        rw [hq0]
        refine hd.hasDerivWithinAt.congr (fun s (hs : s ≤ 0) ↦ ?_) hp0'
        rcases eq_or_lt_of_le hs with rfl | hslt
        · exact hp0'
        · exact ite_eq_right (not_le.mpr hslt)
      have hright : HasDerivWithinAt p (q 0) (Ici 0) 0 := by
        have hα0 := (hαN 0).2 0 ⟨le_rfl, by norm_num⟩
        have hf0 : HasDerivWithinAt (fun s ↦ (αN 0 s).2) (mgfField X y lam (αN 0 0)).2
            (Icc 0 ((0 : ℕ) + 1 : ℝ)) 0 :=
          (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt 0 hα0
        have heq_Icc : ∀ s ∈ Icc (0 : ℝ) 1, p s = (αN 0 s).2 := fun s hs ↦ by
          dsimp only [p]
          rw [ite_eq_left hs.1, hαpos_eq 0 s (by simpa using hs)]
        have hIcc : HasDerivWithinAt p (q 0) (Icc (0 : ℝ) 1) 0 := by
          have hq0' : (mgfField X y lam (αN 0 0)).2 = q 0 := by
            dsimp only [mgfField, q]
            rw [(hαN 0).1, ite_eq_left le_rfl, hp0, hw0]
          have hf0' : HasDerivWithinAt (fun s ↦ (αN 0 s).2) (q 0) (Icc (0 : ℝ) 1) 0 := by
            rw [← hq0']; simpa only [Nat.cast_zero, zero_add] using hf0
          exact hf0'.congr heq_Icc (heq_Icc 0 ⟨le_rfl, zero_le_one⟩)
        exact hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨le_rfl, zero_lt_one⟩)
      have hunion := hleft.union hright
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · let N := Nat.floor t + 1
      have ht_mem : t ∈ Ioo (0 : ℝ) ((N : ℝ) + 1) :=
        ⟨ht, (Nat.lt_floor_add_one t).trans (by dsimp [N]; push_cast; linarith)⟩
      have hαt := (hαN N).2 t ⟨ht_mem.1.le, ht_mem.2.le⟩
      have hp_t : HasDerivWithinAt (fun s ↦ (αN N s).2)
          ((-lam⁻¹) • ((αN N t).2 + G (αN N t).1)) (Icc 0 ((N : ℝ) + 1)) t :=
        (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t hαt
      have hev : p =ᶠ[𝓝 t] fun s ↦ (αN N s).2 :=
        Filter.Eventually.mono (Ioo_mem_nhds ht_mem.1 ht_mem.2) fun s hs ↦ by
          dsimp only [p]
          rw [ite_eq_left hs.1.le, hαpos_eq N s ⟨hs.1.le, hs.2.le⟩]
      have hp_nhds : HasDerivAt (fun s ↦ (αN N s).2)
          ((-lam⁻¹) • ((αN N t).2 + G (αN N t).1)) t :=
        hp_t.hasDerivAt (Icc_mem_nhds ht_mem.1 ht_mem.2)
      have hq_eq : q t = (-lam⁻¹) • ((αN N t).2 + G (αN N t).1) := by
        dsimp only [q, w, p]
        simp only [ite_eq_left ht.le, hαpos_eq N t ⟨ht_mem.1.le, ht_mem.2.le⟩]
      rw [hq_eq]; exact hp_nhds.congr_of_eventuallyEq hev
  have hdw : deriv w = p := funext fun t ↦ (hw_deriv t).deriv
  have hdp : deriv p = q := funext fun t ↦ (hp_deriv t).deriv
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun t ↦ (hw_deriv t).continuousAt
  have hp_cont : Continuous p := continuous_iff_continuousAt.mpr fun t ↦ (hp_deriv t).continuousAt
  have hq_cont : Continuous q := by
    have hcont1 : Continuous (fun t ↦ (-lam⁻¹) • (p t + G (w t))) :=
      (continuous_const (y := (-lam⁻¹ : ℝ))).smul
        (hp_cont.add ((contDiff_gradient_dlnLoss X y).continuous.comp hw_cont))
    have h0_eq : (-lam⁻¹) • (p 0 + G (w 0)) = a₀ := by rw [hp0, hw0, zero_add]
    rw [continuous_iff_continuousAt]; intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact continuousAt_const.congr
        (Filter.Eventually.mono (Iio_mem_nhds ht) fun s (hs : s < 0) ↦
          (ite_eq_right (not_le.mpr hs)).symm)
    · have hq0 : q 0 = a₀ := by
        dsimp only [q]; rw [ite_eq_left le_rfl, hp0, hw0, zero_add]
      rw [ContinuousAt, hq0]
      refine tendsto_iff_dist_tendsto_zero.mpr ?_
      have h1 : Tendsto (fun s ↦ dist ((-lam⁻¹) • (p s + G (w s))) a₀) (𝓝 0) (𝓝 0) := by
        rw [← h0_eq]
        exact tendsto_iff_dist_tendsto_zero.mp hcont1.continuousAt
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun s ↦ ?_) h1
      by_cases hs : 0 ≤ s
      · dsimp only [q]; rw [ite_eq_left hs]
      · dsimp only [q]; rw [ite_eq_right hs, dist_self]; exact dist_nonneg
    · exact hcont1.continuousAt.congr
        (Filter.Eventually.mono (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦
          (ite_eq_left hs.le).symm)
  have hw_smooth : ContDiff ℝ 2 w := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hw_deriv t).differentiableAt, by simp, ?_⟩
    rw [hdw, show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hp_deriv t).differentiableAt, by simp, ?_⟩
    rw [hdp]; exact contDiff_zero.mpr hq_cont
  let u : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ dlnU (w t)
  let v : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ dlnV (w t)
  have huv_eq : (fun t ↦ dlnPair (u t) (v t)) = w := funext fun t ↦ dlnPair_dlnU_dlnV (w t)
  have hflow : Optimization.IsHeavyBallFlow (gradient (dlnLoss X y)) lam
      (fun t ↦ dlnPair (u t) (v t)) := by
    rw [huv_eq, Optimization.isHeavyBallFlow_iff]
    refine ⟨hw_smooth, fun t ht ↦ ?_⟩
    rw [hdw, hdp]
    dsimp only [q]
    rw [ite_eq_left ht, smul_smul, show lam * -lam⁻¹ = -1 by have := hlam.ne'; field_simp,
      neg_one_smul]
    abel
  have hdu0 : deriv u 0 = 0 := by
    let U := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).comp
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)).toContinuousLinearMap
    have hU_eq : (⇑U ∘ w) = u := funext fun t ↦ by
      change U (w t) = dlnU (w t); rw [dlnU_def]; rfl
    have hU : deriv u 0 = U (p 0) := by
      rw [← hU_eq]
      exact (U.hasFDerivAt.comp_hasDerivAt 0 (hw_deriv 0)).deriv
    rw [hU, hp0, map_zero]
  have hdv0 : deriv v 0 = 0 := by
    let V := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).comp
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)).toContinuousLinearMap
    have hV_eq : (⇑V ∘ w) = v := funext fun t ↦ by
      change V (w t) = dlnV (w t); rw [dlnV_def]; rfl
    have hV : deriv v 0 = V (p 0) := by
      rw [← hV_eq]
      exact (V.hasFDerivAt.comp_hasDerivAt 0 (hw_deriv 0)).deriv
    rw [hV, hp0, map_zero]
  refine ⟨u, v, ?_, ?_, (isDLNMGFSolution_def X y lam u v).mpr ⟨hflow, hdu0, hdv0⟩⟩
  · dsimp [u]; rw [hw0]; exact dlnU_dlnPair u₀ v₀
  · dsimp [v]; rw [hw0]; exact dlnV_dlnPair u₀ v₀

/-- **Scalar Second-Order Linear ODE Uniqueness (Appendix C.1)**: if $\lambda > 0$, $g$ is
continuous on $[0, \infty)$, $w \in C^2$, $w(T) = \dot{w}(T) = 0$ for some $T \ge 0$, and
$\lambda \ddot{w}(t) + \dot{w}(t) + g(t) w(t) = 0$ for all $t \ge 0$, then $w(t) = 0$ for all
$t \ge 0$. -/
theorem scalar_secondOrder_linear_ode_zero_of_zero {lam : ℝ} (hlam : 0 < lam)
    {g w : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) (hw : ContDiff ℝ 2 w)
    {T : ℝ} (hT : 0 ≤ T) (hwT : w T = 0) (hdwT : deriv w T = 0)
    (hode : ∀ t ≥ 0, lam * deriv (deriv w) t + deriv w t + g t * w t = 0) :
    ∀ t ≥ 0, w t = 0 := by
  intro t ht
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) w := hw
  have hsucc := (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp h2
  have hw1 : Differentiable ℝ w := hsucc.1
  have hw2 : Differentiable ℝ (deriv w) := (contDiff_one_iff_deriv.mp hsucc.2.2).1
  let z : ℝ → ℝ × ℝ := fun s ↦ (w s, deriv w s)
  let M : ℝ := max T t
  have hT_mem : T ∈ Icc 0 M := ⟨hT, le_max_left T t⟩
  have ht_mem : t ∈ Icc 0 M := ⟨ht, le_max_right T t⟩
  have hne : (Icc 0 M).Nonempty := ⟨0, le_rfl, hT.trans (le_max_left T t)⟩
  obtain ⟨s_g, _, hs_g⟩ := isCompact_Icc.exists_isMaxOn hne
    ((hg.mono Icc_subset_Ici_self).norm)
  let G := ‖g s_g‖
  let K : ℝ := max 1 (lam⁻¹ * (1 + G))
  have hK_bd : ∀ s ∈ Icc 0 M, ‖(deriv w s, deriv (deriv w) s)‖ ≤ K * ‖z s‖ + 0 := fun s hs ↦ by
    have h1 : |deriv w s| ≤ ‖z s‖ := le_max_right |w s| |deriv w s|
    have hw_bd : |w s| ≤ ‖z s‖ := le_max_left |w s| |deriv w s|
    have hddw : deriv (deriv w) s = -lam⁻¹ * (deriv w s + g s * w s) := by
      have := hode s hs.1
      have hinv : lam * (lam⁻¹ * (deriv w s + g s * w s)) = deriv w s + g s * w s := by
        have := hlam.ne'; field_simp
      nlinarith
    have hg_bd : |g s| ≤ G := hs_g hs
    have h2 : |deriv (deriv w) s| ≤ lam⁻¹ * (1 + G) * ‖z s‖ := by
      rw [hddw, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hlam)]
      calc lam⁻¹ * |deriv w s + g s * w s|
          ≤ lam⁻¹ * (|deriv w s| + |g s| * |w s|) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq (by rw [abs_mul]))
              (inv_nonneg.mpr hlam.le)
        _ ≤ lam⁻¹ * (‖z s‖ + G * ‖z s‖) := by
            gcongr
        _ = lam⁻¹ * (1 + G) * ‖z s‖ := by ring
    change max |deriv w s| |deriv (deriv w) s| ≤ K * ‖z s‖ + 0
    rw [add_zero]
    refine max_le (h1.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)))
      (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  have hz0 : ‖z T‖ ≤ 0 := by simp [z, hwT, hdwT]
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le hT_mem
    (fun s _ ↦ (show HasDerivAt z (deriv w s, deriv (deriv w) s) s from
      (hw1 s).hasDerivAt.prodMk (hw2 s).hasDerivAt).hasDerivWithinAt)
    hz0 hK_bd t ht_mem
  rw [gronwallBound_ε0, zero_mul] at hgron
  have hzw : |w t| ≤ ‖z t‖ := le_max_left _ _
  exact abs_nonpos_iff.mp (hzw.trans hgron)

end ODEExistenceUniqueness

/-! ### 3. MGF Convergence under Boundedness and Nonzero Balancedness (Section 3.2, App. C.1) -/

section MGFConvergence

/-- **MGF Trajectory Convergence (Assumption 1 / Appendix C.1)**: for $\lambda > 0$, any
bounded MGF trajectory $(u_t, v_t)$ converges to a critical point $(u_\infty, v_\infty)$ of
$F(w) = \mathcal{L}(u \odot v)$ with $\dot{u}_t, \dot{v}_t \to 0$. -/
theorem mgf_converges_of_bounded {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v)
    (hbdd : ∃ R : ℝ, ∀ t ≥ 0, ‖u t‖ ≤ R ∧ ‖v t‖ ≤ R) :
    ∃ uInf vInf : EuclideanSpace ℝ (Fin d),
      Tendsto u atTop (𝓝 uInf) ∧
      Tendsto v atTop (𝓝 vInf) ∧
      Tendsto (deriv u) atTop (𝓝 0) ∧
      Tendsto (deriv v) atTop (𝓝 0) ∧
      gradient (dlnLoss X y) (dlnPair uInf vInf) = 0 := by
  rcases hbdd with ⟨R, hR⟩
  rcases (isDLNMGFSolution_def X y lam u v).mp h with ⟨hflow, _, _⟩
  let w : ℝ → EuclideanSpace ℝ (Fin d ⊕ Fin d) := fun t ↦ dlnPair (u t) (v t)
  have hwbdd : ∃ R' : ℝ, ∀ t ≥ 0, ‖w t‖ ≤ R' := ⟨2 * R, fun t ht ↦ by
    have h1 := norm_dlnPair_le (u t) (v t)
    linarith [(hR t ht).1, (hR t ht).2]⟩
  obtain ⟨_, wInf, hgrad, hw_lim, hdw_lim⟩ :=
    Optimization.tendsto_heavyBallFlow_of_analyticOnNhd hlam
      (analyticOnNhd_dlnLoss X y) hflow hwbdd
  rcases differentiable_of_contDiff_two' h.contDiff_u with ⟨hu1, _⟩
  rcases differentiable_of_contDiff_two' h.contDiff_v with ⟨hv1, _⟩
  refine ⟨dlnU wInf, dlnV wInf, ?_, ?_, ?_, ?_, ?_⟩
  · have hlim := (dlnUCLM d).continuous.continuousAt.tendsto.comp hw_lim
    simpa only [Function.comp_def, dlnUCLM_apply, w, dlnU_dlnPair] using hlim
  · have hlim := (dlnVCLM d).continuous.continuousAt.tendsto.comp hw_lim
    simpa only [Function.comp_def, dlnVCLM_apply, w, dlnV_dlnPair] using hlim
  · have hlim : Tendsto (fun t ↦ dlnUCLM d (deriv w t)) atTop (𝓝 (dlnUCLM d 0)) :=
      (dlnUCLM d).continuous.continuousAt.tendsto.comp hdw_lim
    rw [map_zero] at hlim
    refine hlim.congr fun t ↦ ?_
    simp only [w, deriv_dlnPair_clm hu1 hv1 t, dlnUCLM_apply, dlnU_dlnPair]
  · have hlim : Tendsto (fun t ↦ dlnVCLM d (deriv w t)) atTop (𝓝 (dlnVCLM d 0)) :=
      (dlnVCLM d).continuous.continuousAt.tendsto.comp hdw_lim
    rw [map_zero] at hlim
    refine hlim.congr fun t ↦ ?_
    simp only [w, deriv_dlnPair_clm hu1 hv1 t, dlnVCLM_apply, dlnV_dlnPair]
  · simpa only [dlnPair_dlnU_dlnV] using hgrad

/-- **Zero-Loss Convergence under Assumption 2 (Appendix C.1)**: if a critical point
$(u_\infty, v_\infty)$ of `dlnLoss X y` has strictly positive balancedness coordinates, then
`predictor uInf vInf` belongs to `interpolatorSet X y`. -/
theorem mgf_limit_mem_interpolatorSet {n d : ℕ} (hn : 0 < n)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hS : (interpolatorSet X y).Nonempty) {uInf vInf : EuclideanSpace ℝ (Fin d)}
    (hgrad : gradient (dlnLoss X y) (dlnPair uInf vInf) = 0)
    (hΔ : ∀ i, 0 < (balancedness uInf vInf).ofLp i) :
    predictor uInf vInf ∈ interpolatorSet X y := by
  rw [gradient_dlnLoss, dlnU_dlnPair, dlnV_dlnPair, ← dlnPair_zero, dlnPair_inj] at hgrad
  rcases hgrad with ⟨hv0, hu0⟩
  have hL_zero : gradLeastSquaresLoss X y (predictor uInf vInf) = 0 := by
    ext i
    have hΔi : 0 < (balancedness uInf vInf).ofLp i := hΔ i
    have hne : uInf.ofLp i ^ 2 - vInf.ofLp i ^ 2 ≠ 0 := by
      rw [balancedness_ofLp] at hΔi; exact abs_pos.mp hΔi
    have hgi1 : (gradLeastSquaresLoss X y (predictor uInf vInf)).ofLp i * vInf.ofLp i = 0 := by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) hv0
    have hgi2 : (gradLeastSquaresLoss X y (predictor uInf vInf)).ofLp i * uInf.ofLp i = 0 := by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) hu0
    have hmul : (gradLeastSquaresLoss X y (predictor uInf vInf)).ofLp i *
        (uInf.ofLp i ^ 2 - vInf.ofLp i ^ 2) = 0 := by
      calc (gradLeastSquaresLoss X y (predictor uInf vInf)).ofLp i *
            (uInf.ofLp i ^ 2 - vInf.ofLp i ^ 2)
          = ((gradLeastSquaresLoss X y (predictor uInf vInf)).ofLp i * uInf.ofLp i) *
                uInf.ofLp i -
              ((gradLeastSquaresLoss X y (predictor uInf vInf)).ofLp i * vInf.ofLp i) *
                vInf.ofLp i := by ring
        _ = 0 := by rw [hgi1, hgi2]; ring
    exact (mul_eq_zero.mp hmul).resolve_right hne
  rcases hS with ⟨θStar, hStar⟩
  exact (gradLeastSquaresLoss_eq_zero_iff_mem_interpolatorSet hn hStar _).mp hL_zero

end MGFConvergence

/-! ### 4. MGF Energy Dissipation and Balancedness Evolution Identities -/

section MGFEnergy

/-- Mechanical energy dissipation identity along `IsDLNMGFSolution`:
$\mathcal{L}(\theta_t) + \frac{\lambda}{2} (\|\dot{u}_t\|^2 + \|\dot{v}_t\|^2) +
\int_0^t (\|\dot{u}_s\|^2 + \|\dot{v}_s\|^2)\,ds = \mathcal{L}(\theta_0)$. -/
theorem isDLNMGFSolution_energy_add_integral_eq {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} (h : IsDLNMGFSolution X y lam u v)
    {t : ℝ} (ht : 0 ≤ t) :
    leastSquaresLoss X y (predictor (u t) (v t)) +
        (lam / 2) * (‖deriv u t‖ ^ 2 + ‖deriv v t‖ ^ 2) +
        ∫ s in (0 : ℝ)..t, (‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2) =
      leastSquaresLoss X y (predictor (u 0) (v 0)) := by
  rcases (isDLNMGFSolution_def X y lam u v).mp h with ⟨hflow, hdu0, hdv0⟩
  have hgrad : ∀ s ≥ (0 : ℝ),
      HasGradientAt (dlnLoss X y) (gradient (dlnLoss X y) (dlnPair (u s) (v s)))
        (dlnPair (u s) (v s)) := fun s _ ↦ by
    have hd := hasGradientAt_dlnLoss X y (dlnPair (u s) (v s))
    rwa [← hd.gradient] at hd
  have hid := hflow.heavyBallEnergy_add_integral_eq hgrad ht
  rcases differentiable_of_contDiff_two' h.contDiff_u with ⟨hu1, _⟩
  rcases differentiable_of_contDiff_two' h.contDiff_v with ⟨hv1, _⟩
  have hdw : ∀ s, ‖deriv (fun r ↦ dlnPair (u r) (v r)) s‖ ^ 2 =
      ‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2 := fun s ↦ by
    simp only [deriv_dlnPair_clm hu1 hv1 s, norm_sq_dlnPair]
  rw [Optimization.heavyBallEnergy_apply, Optimization.heavyBallEnergy_apply] at hid
  rw [dlnLoss_dlnPair, dlnLoss_dlnPair, hdw t, hdw 0, hdu0, hdv0, norm_zero] at hid
  simpa [hdw] using hid

/-- Global $L^2([0, \infty))$ velocity bound along `IsDLNMGFSolution` for $\lambda \ge 0$. -/
theorem isDLNMGFSolution_integrableOn_norm_deriv_sq {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} (h : IsDLNMGFSolution X y lam u v) :
    IntegrableOn (fun t ↦ ‖deriv u t‖ ^ 2 + ‖deriv v t‖ ^ 2) (Ici 0) volume ∧
      ∫ t in Ici (0 : ℝ), (‖deriv u t‖ ^ 2 + ‖deriv v t‖ ^ 2) ≤
        leastSquaresLoss X y (predictor (u 0) (v 0)) := by
  rcases (isDLNMGFSolution_def X y lam u v).mp h with ⟨hflow, hdu0, hdv0⟩
  have hgrad : ∀ s ≥ (0 : ℝ),
      HasGradientAt (dlnLoss X y) (gradient (dlnLoss X y) (dlnPair (u s) (v s)))
        (dlnPair (u s) (v s)) := fun s _ ↦ by
    have hd := hasGradientAt_dlnLoss X y (dlnPair (u s) (v s))
    rwa [← hd.gradient] at hd
  obtain ⟨hint, hbd, _⟩ := hflow.integrableOn_norm_deriv_sq_of_bddBelow hlam hgrad
    (dlnLoss_nonneg X y)
  rcases differentiable_of_contDiff_two' h.contDiff_u with ⟨hu1, _⟩
  rcases differentiable_of_contDiff_two' h.contDiff_v with ⟨hv1, _⟩
  have hdw : (fun t ↦ ‖deriv (fun r ↦ dlnPair (u r) (v r)) t‖ ^ 2) =
      fun t ↦ ‖deriv u t‖ ^ 2 + ‖deriv v t‖ ^ 2 :=
    funext fun t ↦ by simp only [deriv_dlnPair_clm hu1 hv1 t, norm_sq_dlnPair]
  rw [hdw] at hint
  rw [hdw, Optimization.heavyBallEnergy_apply] at hbd
  rw [dlnLoss_dlnPair, deriv_dlnPair_clm hu1 hv1 0, hdu0, hdv0, dlnPair_zero, norm_zero] at hbd
  exact ⟨hint, by simpa using hbd⟩

/-- Exact coordinatewise evolution identity along
`IsDLNMGFSolution` for $\lambda > 0$ and $t \ge 0$:
$u_i(t)^2 - v_i(t)^2 = u_i(0)^2 - v_i(0)^2 + 2 \lambda \int_0^t (\dot{u}_i(s)^2 - \dot{v}_i(s)^2)
(1 - e^{-(t - s)/\lambda})\,ds$. -/
theorem isDLNMGFSolution_sq_sub_sq_eq {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) (i : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    (u t).ofLp i ^ 2 - (v t).ofLp i ^ 2 =
      (u 0).ofLp i ^ 2 - (v 0).ofLp i ^ 2 +
        2 * lam * ∫ s in (0 : ℝ)..t,
          ((deriv u s).ofLp i ^ 2 - (deriv v s).ofLp i ^ 2) *
            (1 - Real.exp (-(t - s) / lam)) := by
  rcases (isDLNMGFSolution_def X y lam u v).mp h with ⟨_, hdu0, hdv0⟩
  rcases differentiable_of_contDiff_two' h.contDiff_u with ⟨hu1, hu2⟩
  rcases differentiable_of_contDiff_two' h.contDiff_v with ⟨hv1, hv2⟩
  have hcoord := (isDLNMGFSolution_iff_coord X y lam u v).mp h
  let ui : ℝ → ℝ := fun s ↦ (u s).ofLp i
  let vi : ℝ → ℝ := fun s ↦ (v s).ofLp i
  let dui : ℝ → ℝ := fun s ↦ (deriv u s).ofLp i
  let dvi : ℝ → ℝ := fun s ↦ (deriv v s).ofLp i
  have hui : ∀ s, HasDerivAt ui (dui s) s := fun s ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hu1 s).hasDerivAt
  have hvi : ∀ s, HasDerivAt vi (dvi s) s := fun s ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hv1 s).hasDerivAt
  have hdui : ∀ s, HasDerivAt dui ((deriv (deriv u) s).ofLp i) s := fun s ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hu2 s).hasDerivAt
  have hdvi : ∀ s, HasDerivAt dvi ((deriv (deriv v) s).ofLp i) s := fun s ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hv2 s).hasDerivAt
  let f : ℝ → ℝ := fun s ↦ dui s * ui s - dvi s * vi s
  let g : ℝ → ℝ := fun s ↦ -lam * (dui s ^ 2 - dvi s ^ 2)
  have hf_deriv : ∀ s, HasDerivAt f
      (((deriv (deriv u) s).ofLp i * ui s + dui s ^ 2) -
        ((deriv (deriv v) s).ofLp i * vi s + dvi s ^ 2)) s := fun s ↦
    ((hdui s).mul (hui s)).sub ((hdvi s).mul (hvi s)) |>.congr_deriv (by ring)
  have hf : ∀ s ≥ (0 : ℝ), HasDerivAt f (deriv f s) s :=
    fun s _ ↦ (hf_deriv s).differentiableAt.hasDerivAt
  have hg_cont : Continuous g := continuous_const.mul
    ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu2.continuous).pow 2).sub
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv2.continuous).pow 2))
  have hode : ∀ s ≥ (0 : ℝ), lam * deriv f s + f s + g s = 0 := fun s hs ↦ by
    rw [(hf_deriv s).deriv]
    rcases hcoord.2.2.2.2 s hs i with ⟨huo, hvo⟩
    rw [deriv_ofLp_eq hu1 i s, deriv_deriv_ofLp_eq h.contDiff_u i s] at huo
    rw [deriv_ofLp_eq hv1 i s, deriv_deriv_ofLp_eq h.contDiff_v i s] at hvo
    have huo' := congrArg (· * ui s) huo
    have hvo' := congrArg (· * vi s) hvo
    dsimp only [f, g, ui, vi, dui, dvi] at huo' hvo' ⊢
    rw [zero_mul] at huo' hvo'
    linarith
  have hconv := Optimization.ode_convolution_integral hlam.ne' hf hg_cont.continuousOn hode ht
  have hf0 : f 0 = 0 := by simp [f, dui, dvi, hdu0, hdv0]
  rw [hf0, mul_zero, zero_mul, zero_sub] at hconv
  have hconv' : ∫ s in (0 : ℝ)..t, f s =
      lam * ∫ s in (0 : ℝ)..t, (dui s ^ 2 - dvi s ^ 2) * (1 - Real.exp (-(t - s) / lam)) := by
    rw [hconv, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [g]; ring
  have hq_deriv : ∀ s, HasDerivAt (fun r ↦ ui r ^ 2 - vi r ^ 2) (2 * f s) s := fun s ↦
    (((hui s).pow 2).sub ((hvi s).pow 2)).congr_deriv (by dsimp [f]; ring)
  have hf_cont : Continuous f :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu2.continuous).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu1.continuous) |>.sub
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv2.continuous).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv1.continuous))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (fun s _ ↦ (hq_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hq_deriv s) ((hf_cont.const_mul 2).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul, hconv'] at hftc
  dsimp only [ui, vi, dui, dvi] at hftc ⊢
  linarith

end MGFEnergy

end Papers.arxiv_2403_05293
