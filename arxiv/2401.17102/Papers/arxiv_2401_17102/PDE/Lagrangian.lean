module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueke Pu, Wenli Zhou, Dongfen Bian, "Linear
   stability analysis of the Couette flow for the 2D Euler-Poisson system", arXiv:2401.17102,
   https://arxiv.org/abs/2401.17102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.17102/README.md.
-/

public import Papers.arxiv_2401_17102.PDE.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sheared Lagrangian Calculus, Harmonic Vanishing, and Propagator Commutation

This module establishes the sheared Lagrangian time-derivative formulas for `η`, `ω = ∇^⊥ · u`,
and `ψ = ∇ · u`, the algebraic Helmholtz relation, energy vanishing for the `k = 0` harmonic
system, shifted Plancherel integrals, complex-scalar commutation for `symmPropagator`, and
order-2 envelope bounds for steady Gaussian shear profiles.

## Main declarations

* `Papers.«arxiv-2401.17102».hasDerivAt_stripFourier_lag`,
  `Papers.«arxiv-2401.17102».helmholtz_algebraic_relation`,
  `Papers.«arxiv-2401.17102».complex_harmonic_vanishing`,
  `Papers.«arxiv-2401.17102».shifted_plancherel_tsum_integral`:
  Lagrangian Fourier differentiation, Helmholtz relation, and harmonic vanishing.
* `Papers.«arxiv-2401.17102».symmPropagator_smul_complex`,
  `Papers.«arxiv-2401.17102».intervalIntegral_symmPropagator_smul_complex`,
  `Papers.«arxiv-2401.17102».symmPropagator_comp_apply`:
  complex-scalar commutation and composition for `symmPropagator`.

## Source correspondence

* Section 2 (`\label{se:2}`), eqs. `\eqref{eq:xyt}`–`\eqref{eq:pta}` ↔ sheared Lagrangian
  derivatives, Helmholtz identity, and shifted Plancherel formulas.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17102

open MeasureTheory Filter
open scoped Topology

section LagrangianAndHelmholtz

private lemma hasDerivAt_lag_of_contDiff1 {f g : ℝ → PeriodicStrip → ℝ}
    (hf1 : ContDiff ℝ 1 (stripLift3 f))
    (hderiv_pt : ∀ t x y : ℝ,
      fderiv ℝ (stripLift3 f) (t, x, y) eT + y * fderiv ℝ (stripLift3 f) (t, x, y) eX =
        g t ((x : AddCircle (2 * Real.pi)), y))
    (t : ℝ) (q : PeriodicStrip) :
    HasDerivAt (fun τ ↦ f τ (stripShear τ q)) (g t (stripShear t q)) t := by
  obtain ⟨x, y, rfl⟩ := strip_induction q
  have hfun : (fun τ : ℝ ↦ f τ (stripShear τ ((x : AddCircle (2 * Real.pi)), y))) =
      fun τ ↦ stripLift3 f (τ, (x + τ * y, y)) := by
    ext τ; simp [stripLift3_apply, stripShear_apply, QuotientAddGroup.mk_add]
  have hx : HasDerivAt (fun τ : ℝ ↦ x + τ * y) y t := by
    simpa using ((hasDerivAt_id t).mul_const y).const_add x
  have hγ : HasDerivAt (fun τ : ℝ ↦ (τ, (x + τ * y, y))) (1, (y, 0)) t :=
    ((hasDerivAt_id t).hasFDerivAt.prodMk
      (hx.hasFDerivAt.prodMk (hasDerivAt_const t y).hasFDerivAt)).hasDerivAt.congr_deriv
      (by ext <;> simp)
  have hcomp := ((hf1.contDiffAt (x := (t, (x + t * y, y)))).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t hγ
  rw [hfun]
  refine hcomp.congr_deriv ?_
  have hvec : (1, (y, (0 : ℝ))) = eT + y • eX := by ext <;> simp [eT_def, eX_def]
  rw [hvec, map_add, map_smul, smul_eq_mul, hderiv_pt t (x + t * y) y]
  simp [stripShear_apply, QuotientAddGroup.mk_add]

private lemma clairaut_lift3 {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (v w q : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun z ↦ fderiv ℝ F z v) q w = fderiv ℝ (fun z ↦ fderiv ℝ F z w) q v := by
  have hev : ∀ u : ℝ × ℝ × ℝ, fderiv ℝ (fun z ↦ fderiv ℝ F z u) q =
      (ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ F) q) := fun u ↦ by
    have hd : DifferentiableAt ℝ (fderiv ℝ F) q :=
      ((hF.fderiv_right (m := 1) le_rfl).contDiffAt (x := q)).differentiableAt one_ne_zero
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp q hd.hasFDerivAt).fderiv
  rw [hev v, hev w]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)).eq w v

/-- Time derivative of the sheared Lagrangian Fourier mode along a transport identity. -/
theorem hasDerivAt_stripFourier_lag {f g : ℝ → PeriodicStrip → ℝ}
    (hf_cont : ∀ τ, Continuous (f τ)) (hg_cont : ∀ τ, Continuous (g τ))
    (hf_env : HasLocalVerticalEnvelope f) (hg_env : HasLocalVerticalEnvelope g)
    (hderiv : ∀ τ q, HasDerivAt (fun σ ↦ f σ (stripShear σ q)) (g τ (stripShear τ q)) τ)
    (t : ℝ) (k : ℤ) (ξ : ℝ) :
    HasDerivAt (fun τ ↦ stripFourier (fun q ↦ (f τ (stripShear τ q) : ℂ)) k ξ)
      (stripFourier (fun q ↦ (g t (stripShear t q) : ℂ)) k ξ) t := by
  let ker : PeriodicStrip → ℂ := fun p ↦
    _root_.fourier (-k) p.1 * Complex.exp (-(p.2 * ξ : ℂ) * Complex.I)
  have hker_cont : Continuous ker :=
    ((_root_.fourier (-k)).continuous.comp continuous_fst).mul (by fun_prop)
  have hker_norm : ∀ p : PeriodicStrip, ‖ker p‖ = 1 := fun p ↦ by
    dsimp only [ker]
    rw [norm_mul, _root_.fourier_apply, Circle.norm_coe, one_mul,
      show -(p.2 * ξ : ℂ) * Complex.I = ((-(p.2 * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let F : ℝ → PeriodicStrip → ℂ := fun τ p ↦ ker p * ((f τ (stripShear τ p) : ℝ) : ℂ)
  let F' : ℝ → PeriodicStrip → ℂ := fun τ p ↦ ker p * ((g τ (stripShear τ p) : ℝ) : ℂ)
  rcases hg_env.bound (t - 1) (t + 1) (by linarith) with ⟨boundY, hbound_int, _, hbound_le⟩
  have hshear_c : ∀ τ, Continuous (stripShear τ) := fun τ ↦
    (continuous_fst.add ((AddCircle.continuous_mk' _).comp
      (continuous_const.mul continuous_snd))).prodMk continuous_snd
  have hF_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (F τ) stripVolume := .of_forall fun τ ↦
    (hker_cont.mul
      (Complex.continuous_ofReal.comp ((hf_cont τ).comp (hshear_c τ)))).aestronglyMeasurable
  have hF_int : Integrable (F t) stripVolume :=
    (integrable_stripShearPullback t (integrable_of_envelope hf_cont hf_env t)).bdd_mul
      (c := 1) hker_cont.aestronglyMeasurable (.of_forall fun p ↦ (hker_norm p).le)
  have hF'_meas : AEStronglyMeasurable (F' t) stripVolume :=
    (hker_cont.mul
      (Complex.continuous_ofReal.comp ((hg_cont t).comp (hshear_c t)))).aestronglyMeasurable
  have hbound_vol : Integrable (fun p : PeriodicStrip ↦ boundY p.2) stripVolume := by
    rw [integrable_stripVolume_iff_haar, stripHaar_def]
    exact hbound_int.comp_snd (μ := @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)
  have h_bound : ∀ᵐ p ∂stripVolume, ∀ τ ∈ Set.Ioo (t - 1) (t + 1), ‖F' τ p‖ ≤ boundY p.2 :=
    .of_forall fun p τ hτ ↦ by
      dsimp only [F']
      rw [norm_mul, hker_norm p, one_mul, Complex.norm_real, Real.norm_eq_abs]
      simpa [stripShear_apply] using hbound_le τ ⟨hτ.1.le, hτ.2.le⟩ (stripShear τ p)
  have h_diff : ∀ᵐ p ∂stripVolume, ∀ τ ∈ Set.Ioo (t - 1) (t + 1),
      HasDerivAt (fun σ ↦ F σ p) (F' τ p) τ := .of_forall fun p τ _ ↦ by
    simpa [F, F'] using (hderiv τ p).ofReal_comp.const_mul (ker p)
  have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith) (by linarith))
    hF_meas hF_int hF'_meas h_bound hbound_vol h_diff).2
  have hres : HasDerivAt
      (fun τ ↦ (((2 * Real.pi : ℝ)⁻¹ : ℂ)) • ∫ p : PeriodicStrip, F τ p ∂stripVolume)
      ((((2 * Real.pi : ℝ)⁻¹ : ℂ)) • ∫ p : PeriodicStrip, F' t p ∂stripVolume) t :=
    hint_deriv.const_smul (((2 * Real.pi : ℝ)⁻¹ : ℂ))
  have hlhs : (fun τ ↦ (((2 * Real.pi : ℝ)⁻¹ : ℂ)) • ∫ p : PeriodicStrip, F τ p ∂stripVolume) =
      fun τ ↦ stripFourier (fun q ↦ (f τ (stripShear τ q) : ℂ)) k ξ := by
    ext τ; rw [stripFourier_apply]; congr 1
    exact integral_congr_ae (.of_forall fun p ↦ by simp [F, ker, smul_eq_mul, mul_assoc])
  have hrhs : (((2 * Real.pi : ℝ)⁻¹ : ℂ)) • ∫ p : PeriodicStrip, F' t p ∂stripVolume =
      stripFourier (fun q ↦ (g t (stripShear t q) : ℂ)) k ξ := by
    rw [stripFourier_apply]; congr 1
    exact integral_congr_ae (.of_forall fun p ↦ by simp [F', ker, smul_eq_mul, mul_assoc])
  rwa [hlhs, hrhs] at hres

/-- Pointwise Lagrangian time derivative of `η` from the linearized continuity PDE. -/
theorem hasDerivAt_lagEta_of_pde {eta ux uy : ℝ → PeriodicStrip → ℝ}
    (heta : IsStripSmooth2 eta)
    (heq_eta : ∀ t q,
      stripDerivT eta t q + q.2 * stripDerivX (eta t) q + stripDiv (ux t) (uy t) q = 0)
    (t : ℝ) (q : PeriodicStrip) :
    HasDerivAt (fun τ ↦ eta τ (stripShear τ q))
      (-(stripDiv (ux t) (uy t) (stripShear t q))) t := by
  refine hasDerivAt_lag_of_contDiff1 (g := fun τ q' ↦ -(stripDiv (ux τ) (uy τ) q'))
    (heta.lift3_contDiff1) (fun τ x y ↦ ?_) t q
  have h := heq_eta τ ((x : AddCircle (2 * Real.pi)), y)
  rw [stripDerivT_lift3 heta τ x y, stripDerivX_lift3 heta τ x y] at h; linarith

private lemma fderiv_eT_ux_eq {ux uy eta phi : ℝ → PeriodicStrip → ℝ} {cEta cPhi : ℝ}
    (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (heta : IsStripSmooth2 eta) (hphi : IsStripSmooth2 phi)
    (heq_ux : ∀ t q, stripDerivT ux t q + q.2 * stripDerivX (ux t) q + uy t q +
      cEta * stripDerivX (eta t) q = -cPhi * stripDerivX (phi t) q)
    (z0 : ℝ × ℝ × ℝ) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun z ↦ fderiv ℝ (stripLift3 ux) z eT) z0 v =
      -(v.2.2 * fderiv ℝ (stripLift3 ux) z0 eX) -
        z0.2.2 * fderiv ℝ (fun z ↦ fderiv ℝ (stripLift3 ux) z eX) z0 v -
        fderiv ℝ (stripLift3 uy) z0 v -
        cEta * fderiv ℝ (fun z ↦ fderiv ℝ (stripLift3 eta) z eX) z0 v -
        cPhi * fderiv ℝ (fun z ↦ fderiv ℝ (stripLift3 phi) z eX) z0 v := by
  have heq : (fun z : ℝ × ℝ × ℝ ↦ fderiv ℝ (stripLift3 ux) z eT) =
      ((-( (fun z : ℝ × ℝ × ℝ ↦ z.2.2) * (fun z ↦ fderiv ℝ (stripLift3 ux) z eX) ) -
        stripLift3 uy) - fun z ↦ cEta * fderiv ℝ (stripLift3 eta) z eX) -
        fun z ↦ cPhi * fderiv ℝ (stripLift3 phi) z eX := by
    ext ⟨τ', x', y'⟩
    have h := heq_ux τ' ((x' : AddCircle (2 * Real.pi)), y')
    rw [stripDerivT_lift3 hux, stripDerivX_lift3 hux, stripDerivX_lift3 heta,
      stripDerivX_lift3 hphi] at h
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, stripLift3_apply]
    linarith
  have hcoordY : HasFDerivAt (fun z : ℝ × ℝ × ℝ ↦ z.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) z0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z0
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  have hux_d : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (stripLift3 ux) z eX) z0 :=
    ((contDiff1_lift3_deriv hux eX).contDiffAt (x := z0)).differentiableAt one_ne_zero
  have huy_0 : DifferentiableAt ℝ (stripLift3 uy) z0 :=
    ((isStripSmooth2_lift3 huy).contDiffAt (x := z0)).differentiableAt two_ne_zero
  have heta_d : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (stripLift3 eta) z eX) z0 :=
    ((contDiff1_lift3_deriv heta eX).contDiffAt (x := z0)).differentiableAt one_ne_zero
  have hphi_d : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (stripLift3 phi) z eX) z0 :=
    ((contDiff1_lift3_deriv hphi eX).contDiffAt (x := z0)).differentiableAt one_ne_zero
  have hprod := ((hcoordY.mul hux_d.hasFDerivAt).neg.sub huy_0.hasFDerivAt).sub
    (heta_d.hasFDerivAt.const_mul cEta) |>.sub (hphi_d.hasFDerivAt.const_mul cPhi)
  rw [heq]
  have hap := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ ↦ L v) hprod.fderiv
  rw [hap]
  simp only [sub_apply, add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul]
  have hsnd : (ContinuousLinearMap.snd ℝ ℝ ℝ) ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) v) = v.2.2 :=
    rfl
  rw [hsnd]
  ring

private lemma fderiv_eT_uy_eq {uy eta phi : ℝ → PeriodicStrip → ℝ} {cEta cPhi : ℝ}
    (huy : IsStripSmooth2 uy) (heta : IsStripSmooth2 eta) (hphi : IsStripSmooth2 phi)
    (heq_uy : ∀ t q, stripDerivT uy t q + q.2 * stripDerivX (uy t) q +
      cEta * stripDerivY (eta t) q = -cPhi * stripDerivY (phi t) q)
    (z0 : ℝ × ℝ × ℝ) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun z ↦ fderiv ℝ (stripLift3 uy) z eT) z0 v =
      -(v.2.2 * fderiv ℝ (stripLift3 uy) z0 eX) -
        z0.2.2 * fderiv ℝ (fun z ↦ fderiv ℝ (stripLift3 uy) z eX) z0 v -
        cEta * fderiv ℝ (fun z ↦ fderiv ℝ (stripLift3 eta) z eY) z0 v -
        cPhi * fderiv ℝ (fun z ↦ fderiv ℝ (stripLift3 phi) z eY) z0 v := by
  have heq : (fun z : ℝ × ℝ × ℝ ↦ fderiv ℝ (stripLift3 uy) z eT) =
      (-((fun z : ℝ × ℝ × ℝ ↦ z.2.2) * (fun z ↦ fderiv ℝ (stripLift3 uy) z eX)) -
        fun z ↦ cEta * fderiv ℝ (stripLift3 eta) z eY) -
        fun z ↦ cPhi * fderiv ℝ (stripLift3 phi) z eY := by
    ext ⟨τ', x', y'⟩
    have h := heq_uy τ' ((x' : AddCircle (2 * Real.pi)), y')
    rw [stripDerivT_lift3 huy, stripDerivX_lift3 huy, stripDerivY_lift3 heta,
      stripDerivY_lift3 hphi] at h
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]
    linarith
  have hcoordY : HasFDerivAt (fun z : ℝ × ℝ × ℝ ↦ z.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) z0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z0
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  have huy_d : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (stripLift3 uy) z eX) z0 :=
    ((contDiff1_lift3_deriv huy eX).contDiffAt (x := z0)).differentiableAt one_ne_zero
  have heta_d : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (stripLift3 eta) z eY) z0 :=
    ((contDiff1_lift3_deriv heta eY).contDiffAt (x := z0)).differentiableAt one_ne_zero
  have hphi_d : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (stripLift3 phi) z eY) z0 :=
    ((contDiff1_lift3_deriv hphi eY).contDiffAt (x := z0)).differentiableAt one_ne_zero
  have hprod := ((hcoordY.mul huy_d.hasFDerivAt).neg.sub
    (heta_d.hasFDerivAt.const_mul cEta)).sub (hphi_d.hasFDerivAt.const_mul cPhi)
  rw [heq]
  have hap := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ ↦ L v) hprod.fderiv
  rw [hap]
  simp only [sub_apply, add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul]
  have hsnd : (ContinuousLinearMap.snd ℝ ℝ ℝ) ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) v) = v.2.2 :=
    rfl
  rw [hsnd]
  ring

/-- Pointwise Lagrangian time derivative of `ω = ∇^⊥ · u` from the linearized momentum PDEs. -/
theorem hasDerivAt_lagOmega_of_pde {ux uy eta phi : ℝ → PeriodicStrip → ℝ}
    {cEta cPhi : ℝ} (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (heta : IsStripSmooth2 eta) (hphi : IsStripSmooth2 phi)
    (heq_ux : ∀ t q, stripDerivT ux t q + q.2 * stripDerivX (ux t) q + uy t q +
      cEta * stripDerivX (eta t) q = -cPhi * stripDerivX (phi t) q)
    (heq_uy : ∀ t q, stripDerivT uy t q + q.2 * stripDerivX (uy t) q +
      cEta * stripDerivY (eta t) q = -cPhi * stripDerivY (phi t) q)
    (t : ℝ) (q : PeriodicStrip) :
    HasDerivAt (fun τ ↦ stripCurl (ux τ) (uy τ) (stripShear τ q))
      (stripDiv (ux t) (uy t) (stripShear t q)) t := by
  let Lω := stripLift3 (fun τ ↦ stripCurl (ux τ) (uy τ))
  have hLω_eq : Lω = fun z ↦ fderiv ℝ (stripLift3 uy) z eX - fderiv ℝ (stripLift3 ux) z eY := by
    ext ⟨τ, x, y⟩
    simp only [Lω, stripLift3_apply, stripCurl_apply]
    rw [stripDerivX_lift3 huy, stripDerivY_lift3 hux]
  have hLω1 : ContDiff ℝ 1 Lω := by
    rw [hLω_eq]; exact (contDiff1_lift3_deriv huy eX).sub (contDiff1_lift3_deriv hux eY)
  refine hasDerivAt_lag_of_contDiff1 (g := fun τ q' ↦ stripDiv (ux τ) (uy τ) q')
    hLω1 (fun τ x y ↦ ?_) t q
  let z0 : ℝ × ℝ × ℝ := (τ, x, y)
  have hLω_d : ∀ v : ℝ × ℝ × ℝ, fderiv ℝ Lω z0 v =
      fderiv ℝ (fun z ↦ fderiv ℝ (stripLift3 uy) z eX) z0 v -
        fderiv ℝ (fun z ↦ fderiv ℝ (stripLift3 ux) z eY) z0 v := fun v ↦ by
    have hs := ((contDiff1_lift3_deriv huy eX).contDiffAt (x := z0)).differentiableAt
        one_ne_zero |>.hasFDerivAt.sub
      (((contDiff1_lift3_deriv hux eY).contDiffAt (x := z0)).differentiableAt
        one_ne_zero |>.hasFDerivAt)
    rw [hLω_eq]; exact congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ ↦ L v) hs.fderiv
  rw [hLω_d eT, hLω_d eX,
    clairaut_lift3 (isStripSmooth2_lift3 huy) eX eT z0,
    clairaut_lift3 (isStripSmooth2_lift3 hux) eY eT z0,
    fderiv_eT_uy_eq huy heta hphi heq_uy z0 eX,
    fderiv_eT_ux_eq hux huy heta hphi heq_ux z0 eY,
    clairaut_lift3 (isStripSmooth2_lift3 hux) eX eY z0,
    clairaut_lift3 (isStripSmooth2_lift3 heta) eY eX z0,
    clairaut_lift3 (isStripSmooth2_lift3 hphi) eY eX z0,
    clairaut_lift3 (isStripSmooth2_lift3 hux) eY eX z0,
    stripDiv_apply, stripDerivX_lift3 hux τ x y, stripDerivY_lift3 huy τ x y]
  simp only [z0, eX_def, eY_def]
  ring

/-- Pointwise Lagrangian time derivative of `ψ = ∇ · u` from the linearized momentum PDEs. -/
theorem hasDerivAt_lagPsi_of_pde {ux uy eta phi : ℝ → PeriodicStrip → ℝ}
    {cEta cPhi : ℝ} (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (heta : IsStripSmooth2 eta) (hphi : IsStripSmooth2 phi)
    (heq_ux : ∀ t q, stripDerivT ux t q + q.2 * stripDerivX (ux t) q + uy t q +
      cEta * stripDerivX (eta t) q = -cPhi * stripDerivX (phi t) q)
    (heq_uy : ∀ t q, stripDerivT uy t q + q.2 * stripDerivX (uy t) q +
      cEta * stripDerivY (eta t) q = -cPhi * stripDerivY (phi t) q)
    (t : ℝ) (q : PeriodicStrip) :
    HasDerivAt (fun τ ↦ stripDiv (ux τ) (uy τ) (stripShear τ q))
      ((-2 * stripDerivX (uy t) (stripShear t q) - cEta * stripLaplacian (eta t) (stripShear t q) -
        cPhi * stripLaplacian (phi t) (stripShear t q))) t := by
  let Lψ := stripLift3 (fun τ ↦ stripDiv (ux τ) (uy τ))
  have hLψ_eq : Lψ = fun z ↦ fderiv ℝ (stripLift3 ux) z eX + fderiv ℝ (stripLift3 uy) z eY := by
    ext ⟨τ, x, y⟩
    simp only [Lψ, stripLift3_apply, stripDiv_apply]
    rw [stripDerivX_lift3 hux, stripDerivY_lift3 huy]
  have hLψ1 : ContDiff ℝ 1 Lψ := by
    rw [hLψ_eq]; exact (contDiff1_lift3_deriv hux eX).add (contDiff1_lift3_deriv huy eY)
  refine hasDerivAt_lag_of_contDiff1 (g := fun τ q' ↦ -2 * stripDerivX (uy τ) q' -
      cEta * stripLaplacian (eta τ) q' - cPhi * stripLaplacian (phi τ) q')
    hLψ1 (fun τ x y ↦ ?_) t q
  let z0 : ℝ × ℝ × ℝ := (τ, x, y)
  have hLψ_d : ∀ v : ℝ × ℝ × ℝ, fderiv ℝ Lψ z0 v =
      fderiv ℝ (fun z ↦ fderiv ℝ (stripLift3 ux) z eX) z0 v +
        fderiv ℝ (fun z ↦ fderiv ℝ (stripLift3 uy) z eY) z0 v := fun v ↦ by
    have hs := ((contDiff1_lift3_deriv hux eX).contDiffAt (x := z0)).differentiableAt
        one_ne_zero |>.hasFDerivAt.add
      (((contDiff1_lift3_deriv huy eY).contDiffAt (x := z0)).differentiableAt
        one_ne_zero |>.hasFDerivAt)
    rw [hLψ_eq]; exact congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ ↦ L v) hs.fderiv
  rw [hLψ_d eT, hLψ_d eX,
    clairaut_lift3 (isStripSmooth2_lift3 hux) eX eT z0,
    clairaut_lift3 (isStripSmooth2_lift3 huy) eY eT z0,
    fderiv_eT_ux_eq hux huy heta hphi heq_ux z0 eX,
    fderiv_eT_uy_eq huy heta hphi heq_uy z0 eY,
    clairaut_lift3 (isStripSmooth2_lift3 huy) eX eY z0,
    stripDerivX_lift3 huy τ x y, stripLaplacian_apply, stripLaplacian_apply,
    stripDerivXX_lift3 heta τ x y, stripDerivYY_lift3 heta τ x y,
    stripDerivXX_lift3 hphi τ x y, stripDerivYY_lift3 hphi τ x y]
  simp only [z0, eX_def, eY_def]
  ring

/-- Algebraic Helmholtz identity relating `-α u_ŷ` to `i k ω̂ + i ξ' ψ̂`. -/
theorem helmholtz_algebraic_relation {ux uy : ℝ → PeriodicStrip → ℝ}
    (hux : IsStripSmooth2 ux) (huy : IsStripSmooth2 uy)
    (hux_env : HasOrder2VerticalEnvelopes ux) (huy_env : HasOrder2VerticalEnvelopes uy)
    (t : ℝ) (k : ℤ) (ξ' : ℝ) :
    -(((k : ℝ) ^ 2 + ξ' ^ 2 : ℝ) : ℂ) * stripFourier (fun q ↦ (uy t q : ℂ)) k ξ' =
      Complex.I * (k : ℂ) * stripFourier (fun q ↦ (stripCurl (ux t) (uy t) q : ℂ)) k ξ' +
        Complex.I * (ξ' : ℂ) * stripFourier (fun q ↦ (stripDiv (ux t) (uy t) q : ℂ)) k ξ' := by
  have hux1 := hux.lift3_contDiff1
  have huy1 := huy.lift3_contDiff1
  have hc_ux := continuous_of_isStripSmooth2 hux
  have hc_uy := continuous_of_isStripSmooth2 huy
  have hc_ux_x := continuous_stripDerivX_of_smooth2 hux
  have hc_ux_y := continuous_stripDerivY_of_smooth2 hux
  have hc_uy_x := continuous_stripDerivX_of_smooth2 huy
  have hc_uy_y := continuous_stripDerivY_of_smooth2 huy
  have hi_ux := integrable_of_envelope hc_ux hux_env.env0
  have hi_uy := integrable_of_envelope hc_uy huy_env.env0
  have hi_ux_x := integrable_of_envelope hc_ux_x hux_env.envX
  have hi_ux_y := integrable_of_envelope hc_ux_y hux_env.envY
  have hi_uy_x := integrable_of_envelope hc_uy_x huy_env.envX
  have hi_uy_y := integrable_of_envelope hc_uy_y huy_env.envY
  have hω : stripFourier (fun q ↦ (stripCurl (ux t) (uy t) q : ℂ)) k ξ' =
      Complex.I * (k : ℂ) * stripFourier (fun q ↦ (uy t q : ℂ)) k ξ' -
        Complex.I * (ξ' : ℂ) * stripFourier (fun q ↦ (ux t q : ℂ)) k ξ' := by
    have heq : (fun q ↦ (stripCurl (ux t) (uy t) q : ℂ)) =
        fun q ↦ ((stripDerivX (uy t) q : ℝ) : ℂ) - ((stripDerivY (ux t) q : ℝ) : ℂ) := by
      ext q; rw [stripCurl_apply, Complex.ofReal_sub]
    rw [heq, stripFourier_sub (hi_uy_x t) (hi_ux_y t) k ξ',
      stripFourier_stripDerivX_of_contDiff1 huy1 hi_uy hi_uy_x t k ξ',
      stripFourier_stripDerivY_of_contDiff1 hux1 hi_ux hi_ux_y
        (integrable_slice_of_envelope hc_ux hux_env.env0)
        (integrable_slice_of_envelope hc_ux_y hux_env.envY) t k ξ']
  have hψ : stripFourier (fun q ↦ (stripDiv (ux t) (uy t) q : ℂ)) k ξ' =
      Complex.I * (k : ℂ) * stripFourier (fun q ↦ (ux t q : ℂ)) k ξ' +
        Complex.I * (ξ' : ℂ) * stripFourier (fun q ↦ (uy t q : ℂ)) k ξ' := by
    have heq : (fun q ↦ (stripDiv (ux t) (uy t) q : ℂ)) =
        fun q ↦ ((stripDerivX (ux t) q : ℝ) : ℂ) + ((stripDerivY (uy t) q : ℝ) : ℂ) := by
      ext q; rw [stripDiv_apply, Complex.ofReal_add]
    rw [heq, stripFourier_add (hi_ux_x t) (hi_uy_y t) k ξ',
      stripFourier_stripDerivX_of_contDiff1 hux1 hi_ux hi_ux_x t k ξ',
      stripFourier_stripDerivY_of_contDiff1 huy1 hi_uy hi_uy_y
        (integrable_slice_of_envelope hc_uy huy_env.env0)
        (integrable_slice_of_envelope hc_uy_y huy_env.envY) t k ξ']
  rw [hω, hψ]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  calc -((k : ℂ) ^ 2 + (ξ' : ℂ) ^ 2) * stripFourier (fun q ↦ (uy t q : ℂ)) k ξ'
      = (Complex.I * Complex.I) * ((k : ℂ) ^ 2 + (ξ' : ℂ) ^ 2) *
          stripFourier (fun q ↦ (uy t q : ℂ)) k ξ' := by rw [hI2]; ring
    _ = Complex.I * (k : ℂ) *
          (Complex.I * (k : ℂ) * stripFourier (fun q ↦ (uy t q : ℂ)) k ξ' -
            Complex.I * (ξ' : ℂ) * stripFourier (fun q ↦ (ux t q : ℂ)) k ξ') +
          Complex.I * (ξ' : ℂ) *
            (Complex.I * (k : ℂ) * stripFourier (fun q ↦ (ux t q : ℂ)) k ξ' +
              Complex.I * (ξ' : ℂ) * stripFourier (fun q ↦ (uy t q : ℂ)) k ξ') := by ring

private lemma eq_zero_at_zero_of_continuous_eq_zero_ne {f : ℝ → ℂ}
    (hf : Continuous f) (h : ∀ ξ ≠ 0, f ξ = 0) (ξ : ℝ) : f ξ = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hf0 : Tendsto (fun n : ℕ ↦ f (1 / ((n : ℝ) + 1))) atTop (𝓝 (f 0)) :=
      hf.continuousAt.tendsto.comp ht
    have hzero : (fun n : ℕ ↦ f (1 / ((n : ℝ) + 1))) = fun _ ↦ 0 :=
      funext fun n ↦ h _ (by positivity)
    rw [hzero] at hf0
    exact tendsto_nhds_unique hf0 tendsto_const_nhds
  · exact h ξ hξ

/-- Vanishing of solutions to `a' = -b, b' = C a` (`C ≥ 0`) with zero initial data. -/
theorem complex_harmonic_vanishing {a b : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha : ∀ t, HasDerivAt a (-b t) t) (hb : ∀ t, HasDerivAt b ((C : ℂ) * a t) t) (t : ℝ) :
    a t = 0 ∧ b t = 0 := by
  let E : ℝ → ℝ := fun τ ↦ ‖b τ‖ ^ 2 + C * ‖a τ‖ ^ 2
  have hnorm_d : ∀ (f : ℝ → ℂ) (f' : ℂ) (τ : ℝ), HasDerivAt f f' τ →
      HasDerivAt (fun σ ↦ ‖f σ‖ ^ 2) (2 * (f' * star (f τ)).re) τ := by
    intro f f' τ hf
    have hstar : HasDerivAt (fun σ ↦ star (f σ)) (star f') τ := by
      simpa using (hasDerivAt_const τ (Complex.conjCLE : ℂ →L[ℝ] ℂ)).clm_apply hf
    have hre : HasDerivAt (fun σ ↦ (f σ * star (f σ)).re)
        (f' * star (f τ) + f τ * star f').re τ := by
      simpa using (hasDerivAt_const τ (Complex.reCLM : ℂ →L[ℝ] ℝ)).clm_apply (hf.mul hstar)
    have hfun : (fun σ ↦ (f σ * star (f σ)).re) = fun σ ↦ ‖f σ‖ ^ 2 := by
      ext σ; rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hfun] at hre
    refine hre.congr_deriv ?_
    have hcomm : (f τ * star f').re = (f' * star (f τ)).re := by
      rw [← Complex.conj_re (f' * star (f τ))]; simp [mul_comm]
    rw [Complex.add_re, hcomm, two_mul]
  have hE_deriv : ∀ τ, HasDerivAt E 0 τ := by
    intro τ
    have hd := (hnorm_d b ((C : ℂ) * a τ) τ (hb τ)).add
      ((hnorm_d a (-b τ) τ (ha τ)).const_mul C)
    refine hd.congr_deriv ?_
    have hcomm : (a τ * star (b τ)).re = (b τ * star (a τ)).re := by
      rw [← Complex.conj_re (b τ * star (a τ))]; simp [mul_comm]
    have hreC : ((C : ℂ) * a τ * star (b τ)).re = C * (a τ * star (b τ)).re := by
      rw [mul_assoc, Complex.re_ofReal_mul]
    rw [hreC, hcomm]
    simp only [neg_mul, Complex.neg_re]
    ring
  have hE_const : ∀ τ, E τ = 0 := fun τ ↦ by
    have hconst := is_const_of_deriv_eq_zero (fun σ ↦ (hE_deriv σ).differentiableAt)
      (fun σ ↦ (hE_deriv σ).deriv) τ 0
    simpa [E, ha0, hb0] using hconst
  have hb_all : ∀ τ, b τ = 0 := fun τ ↦ by
    have hle : ‖b τ‖ ^ 2 ≤ E τ := by dsimp [E]; linarith [mul_nonneg hC (sq_nonneg ‖a τ‖)]
    rw [hE_const τ] at hle
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hle (sq_nonneg _)))
  have ha_all : a t = 0 := by
    have ha_d0 : ∀ τ, HasDerivAt a 0 τ := fun τ ↦ by
      simpa [hb_all τ] using ha τ
    have hconst := is_const_of_deriv_eq_zero (fun σ ↦ (ha_d0 σ).differentiableAt)
      (fun σ ↦ (ha_d0 σ).deriv) t 0
    simpa [ha0] using hconst
  exact ⟨ha_all, hb_all t⟩

/-- Weighted Plancherel integral rewritten in sheared Lagrangian Fourier coordinates. -/
theorem shifted_plancherel_tsum_integral {f : PeriodicStrip → ℝ}
    (hf1 : Integrable (fun q ↦ (f q : ℂ)) stripVolume)
    (hf2 : MemLp (fun q ↦ (f q : ℂ)) 2 stripVolume)
    (w : PeriodicStripFreq → ℝ)
    (hint : Integrable (fun q : PeriodicStripFreq ↦
      w q * ‖stripPlancherelEquiv (hf2.toLp (fun q ↦ (f q : ℂ))) q‖ ^ 2) stripFreqMeasure)
    (t : ℝ) :
    ∫ q : PeriodicStripFreq,
        w q * ‖stripPlancherelEquiv (hf2.toLp (fun q ↦ (f q : ℂ))) q‖ ^ 2 ∂stripFreqMeasure =
      ∑' k : ℤ, ∫ ξ : ℝ,
        w (k, ξ - (k : ℝ) * t) * ‖stripFourier (stripShearPullback t
          (fun q ↦ (f q : ℂ))) k ξ‖ ^ 2 := by
  have hae : (fun q : PeriodicStripFreq ↦
        w q * ‖stripPlancherelEquiv (hf2.toLp (fun q ↦ (f q : ℂ))) q‖ ^ 2) =ᵐ[stripFreqMeasure]
      fun q : PeriodicStripFreq ↦ w q * ‖stripFourier (fun p ↦ (f p : ℂ)) q.1 q.2‖ ^ 2 :=
    (hf1.coeFn_stripPlancherelEquiv_toLp hf2).mono fun q hq ↦ by dsimp only at hq ⊢; rw [hq]
  have hint' : Integrable (fun q : PeriodicStripFreq ↦
      w q * ‖stripFourier (fun p ↦ (f p : ℂ)) q.1 q.2‖ ^ 2) stripFreqMeasure :=
    hint.congr hae
  rw [integral_congr_ae hae, integral_stripFreqMeasure_eq_tsum hint']
  refine tsum_congr fun k ↦ ?_
  rw [← integral_sub_right_eq_self (fun ξ' ↦
      w (k, ξ') * ‖stripFourier (fun p ↦ (f p : ℂ)) k ξ'‖ ^ 2) ((k : ℝ) * t)]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [stripFourier_stripShearPullback hf1 t k ξ]


end LagrangianAndHelmholtz

/-! ### Complex-Scalar Commutation for Symmetrized Propagators -/

section PropagatorComplexComm

private def complexSmulCLM (z : ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) where
  toFun w := z • w
  map_add' := smul_add z
  map_smul' r w := by ext <;> simp [Complex.real_smul] <;> ring
  cont := (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)

private lemma complexSmulCLM_apply (z : ℂ) (w : ℂ × ℂ) : complexSmulCLM z w = z • w := by rfl

/-- Complex scalar multiplication commutes with `symmPropagator h m p t s` because the
generator coefficients `h, m, p` are real-valued. -/
theorem symmPropagator_smul_complex (h m p : ℝ → ℝ)
    (hh : Continuous h) (hm : Continuous m) (hp : Continuous p)
    (t s : ℝ) (z : ℂ) (v : ℂ × ℂ) :
    symmPropagator h m p t s (z • v) = z • symmPropagator h m p t s v := by
  let Lz := complexSmulCLM z
  have hgen : Continuous (symmGeneratorCLM h m p) := continuous_symmGeneratorCLM hh hm hp
  have hw : ∀ τ : ℝ, HasDerivAt (fun σ ↦ Lz (symmPropagator h m p σ s v))
      (symmGeneratorCLM h m p τ (Lz (symmPropagator h m p τ s v))) τ := by
    intro τ
    have hd : HasDerivAt (fun σ ↦ Lz (symmPropagator h m p σ s v))
        (Lz (symmGeneratorCLM h m p τ (symmPropagator h m p τ s v))) τ := by
      simp_rw [symmPropagator_def]
      simpa only [zero_apply, zero_add] using
        (hasDerivAt_const τ Lz).clm_apply (TauCeti.hasDerivAt_linearPropagator_apply hgen s v τ)
    refine hd.congr_deriv ?_
    simp only [Lz, complexSmulCLM_apply, symmGeneratorCLM_apply]
    ext <;> simp <;> ring
  have huniq := TauCeti.eq_linearPropagator_apply hgen hw t s
  have hs0 : Lz (symmPropagator h m p s s v) = z • v := by
    rw [symmPropagator_self hh hm hp s, _root_.one_apply_eq_self, complexSmulCLM_apply]
  rw [symmPropagator_def, hs0] at huniq
  simpa [Lz, complexSmulCLM_apply, symmPropagator_def] using huniq.symm

/-- Complex scalar multiplication pulls outside the interval integral of `symmPropagator`. -/
theorem intervalIntegral_symmPropagator_smul_complex (h m p : ℝ → ℝ)
    (hh : Continuous h) (hm : Continuous m) (hp : Continuous p)
    (t a b : ℝ) (z : ℂ) {f : ℝ → ℂ × ℂ}
    (hf : IntervalIntegrable (fun s ↦ symmPropagator h m p t s (f s)) volume a b) :
    ∫ s in a..b, symmPropagator h m p t s (z • f s) =
      z • ∫ s in a..b, symmPropagator h m p t s (f s) := by
  have hfun : (fun s ↦ symmPropagator h m p t s (z • f s)) =
      fun s ↦ complexSmulCLM z (symmPropagator h m p t s (f s)) := by
    funext s; rw [symmPropagator_smul_complex h m p hh hm hp t s z (f s), complexSmulCLM_apply]
  rw [hfun, (complexSmulCLM z).intervalIntegral_comp_comm hf, complexSmulCLM_apply]

/-- Chapman–Kolmogorov composition law for `symmPropagator`. -/
theorem symmPropagator_comp_apply {h m p : ℝ → ℝ}
    (hh : Continuous h) (hm : Continuous m) (hp : Continuous p)
    (t u s : ℝ) (v : ℂ × ℂ) :
    symmPropagator h m p t u (symmPropagator h m p u s v) = symmPropagator h m p t s v := by
  rw [symmPropagator_def, symmPropagator_def, symmPropagator_def, ← _root_.mul_apply_eq_comp,
    TauCeti.linearPropagator_mul_linearPropagator (continuous_symmGeneratorCLM hh hm hp) t u s]

end PropagatorComplexComm

section SteadyWitnessRegularity

/-- The identically zero field on `ℝ × PeriodicStrip` is `IsStripSmooth2`. -/
theorem smooth2_zero : IsStripSmooth2 (fun _ _ ↦ (0 : ℝ)) := by
  rw [IsStripSmooth2_def]; exact contDiff_const

/-- The Gaussian shear profile `e^{-y²}` is `IsStripSmooth2`. -/
theorem gaussianY_smooth2 :
    IsStripSmooth2 (fun (_ : ℝ) (q : PeriodicStrip) ↦ Real.exp (-(q.2 ^ 2))) := by
  rw [IsStripSmooth2_def]
  fun_prop

/-- The Gaussian shear profile `e^{-y²}` has order-2 vertical envelopes. -/
theorem gaussianY_order2_env :
    HasOrder2VerticalEnvelopes (fun (_ : ℝ) (q : PeriodicStrip) ↦ Real.exp (-(q.2 ^ 2))) := by
  have h1 : Integrable (fun y : ℝ ↦ Real.exp (-(y ^ 2))) volume := by
    simpa using integrable_exp_neg_mul_sq (b := 1) zero_lt_one
  have h2 : MemLp (fun y : ℝ ↦ Real.exp (-(y ^ 2))) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (by fun_prop : Continuous fun y : ℝ ↦
      Real.exp (-(y ^ 2))).aestronglyMeasurable]
    refine (integrable_exp_neg_mul_sq (b := 2) zero_lt_two).congr (.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_nat_mul]
    congr 1; ring
  have h0_env : HasLocalVerticalEnvelope (fun (_ : ℝ) (q : PeriodicStrip) ↦
      Real.exp (-(q.2 ^ 2))) := by
    rw [HasLocalVerticalEnvelope_def]; intro _ _ _
    exact ⟨fun y ↦ Real.exp (-(y ^ 2)), h1, h2, fun _ _ q ↦ by simp [abs_of_pos (Real.exp_pos _)]⟩
  have hx_eq : (fun (_ : ℝ) ↦ stripDerivX (fun q : PeriodicStrip ↦ Real.exp (-(q.2 ^ 2)))) =
      fun _ _ ↦ 0 := by
    ext t q; simp [stripDerivX_apply]
  have hy_eq : (fun (_ : ℝ) ↦ stripDerivY (fun q : PeriodicStrip ↦ Real.exp (-(q.2 ^ 2)))) =
      fun _ q ↦ (-2 * q.2) * Real.exp (-(q.2 ^ 2)) := by
    ext t ⟨x, y⟩
    rw [stripDerivY_apply]
    have hsq : HasDerivAt (fun y' : ℝ ↦ -(y' ^ 2)) (-2 * y) y := by
      change HasDerivAt (-fun y' : ℝ ↦ y' ^ 2) (-2 * y) y
      exact (hasDerivAt_pow 2 y).neg.congr_deriv (by ring)
    rw [hsq.exp.deriv, mul_comm]
  have hyy_eq : (fun (_ : ℝ) ↦ stripDerivY (stripDerivY (fun q : PeriodicStrip ↦
      Real.exp (-(q.2 ^ 2))))) =
      fun _ q ↦ (4 * q.2 ^ 2 - 2) * Real.exp (-(q.2 ^ 2)) := by
    ext t ⟨x, y⟩
    have hfun : (fun y' : ℝ ↦ stripDerivY (fun q : PeriodicStrip ↦ Real.exp (-(q.2 ^ 2)))
        (x, y')) = fun y' ↦ (-2 * y') * Real.exp (-(y' ^ 2)) := by
      ext y'; exact congrFun (congrFun hy_eq t) (x, y')
    rw [stripDerivY_apply, hfun]
    have hd1 : HasDerivAt (fun y' : ℝ ↦ -2 * y') (-2) y := by
      simpa using (hasDerivAt_id y).const_mul (-2 : ℝ)
    have hsq : HasDerivAt (fun y' : ℝ ↦ -(y' ^ 2)) (-2 * y) y := by
      change HasDerivAt (-fun y' : ℝ ↦ y' ^ 2) (-2 * y) y
      exact (hasDerivAt_pow 2 y).neg.congr_deriv (by ring)
    exact ((hd1.mul (by simpa [mul_comm] using hsq.exp)).congr_deriv (by ring)).deriv
  have h1_half : Integrable (fun y : ℝ ↦ Real.exp (-(y ^ 2) / 2)) volume := by
    refine (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).congr (.of_forall fun y ↦ ?_)
    dsimp only; congr 1; ring
  have h2_half : MemLp (fun y : ℝ ↦ Real.exp (-(y ^ 2) / 2)) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (by fun_prop : Continuous fun y : ℝ ↦
      Real.exp (-(y ^ 2) / 2)).aestronglyMeasurable]
    refine (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).congr (.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_nat_mul]
    congr 1; ring
  have hsq_exp : ∀ y : ℝ, y ^ 2 * Real.exp (-(y ^ 2)) ≤ 2 * Real.exp (-(y ^ 2) / 2) := by
    intro y
    have h1 : y ^ 2 ≤ 2 * Real.exp (y ^ 2 / 2) := by linarith [Real.add_one_le_exp (y ^ 2 / 2)]
    calc y ^ 2 * Real.exp (-(y ^ 2))
        ≤ (2 * Real.exp (y ^ 2 / 2)) * Real.exp (-(y ^ 2)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = 2 * (Real.exp (y ^ 2 / 2) * Real.exp (-(y ^ 2))) := by ring
      _ = 2 * Real.exp (-(y ^ 2) / 2) := by rw [← Real.exp_add]; congr 2; ring
  have hx_env : HasLocalVerticalEnvelope (fun t ↦ stripDerivX (fun q : PeriodicStrip ↦
      Real.exp (-(q.2 ^ 2)))) := by rw [hx_eq]; exact hasLocalVerticalEnvelope_zero
  have hxx_env : HasLocalVerticalEnvelope (fun (t : ℝ) ↦ stripDerivX (stripDerivX
      (fun q : PeriodicStrip ↦ Real.exp (-(q.2 ^ 2))))) := by
    have heq : (fun (t : ℝ) ↦ stripDerivX (stripDerivX (fun q : PeriodicStrip ↦
        Real.exp (-(q.2 ^ 2))))) = fun _ _ ↦ 0 := by ext t q; simp [stripDerivX_apply]
    rw [heq]; exact hasLocalVerticalEnvelope_zero
  have hy_env : HasLocalVerticalEnvelope (fun t ↦ stripDerivY (fun q : PeriodicStrip ↦
      Real.exp (-(q.2 ^ 2)))) := by
    rw [hy_eq, HasLocalVerticalEnvelope_def]
    intro _ _ _
    refine ⟨fun y ↦ 2 * Real.exp (-(y ^ 2)) + 4 * Real.exp (-(y ^ 2) / 2),
      (h1.const_mul 2).add (h1_half.const_mul 4), (h2.const_mul 2).add (h2_half.const_mul 4),
      fun _ _ q ↦ ?_⟩
    have hy_le : |(-2 * q.2)| ≤ 2 * (1 + q.2 ^ 2) := by
      rw [abs_mul, abs_neg, abs_of_pos zero_lt_two]
      have hab : |q.2| ≤ 1 + q.2 ^ 2 := by nlinarith [sq_abs q.2, sq_nonneg (|q.2| - 1)]
      linarith
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |(-2 * q.2)| * Real.exp (-(q.2 ^ 2))
        ≤ 2 * (1 + q.2 ^ 2) * Real.exp (-(q.2 ^ 2)) :=
          mul_le_mul_of_nonneg_right hy_le (Real.exp_nonneg _)
      _ = 2 * Real.exp (-(q.2 ^ 2)) + 2 * (q.2 ^ 2 * Real.exp (-(q.2 ^ 2))) := by ring
      _ ≤ 2 * Real.exp (-(q.2 ^ 2)) + 2 * (2 * Real.exp (-(q.2 ^ 2) / 2)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left (hsq_exp q.2) zero_le_two) _
      _ = 2 * Real.exp (-(q.2 ^ 2)) + 4 * Real.exp (-(q.2 ^ 2) / 2) := by ring
  have hyy_env : HasLocalVerticalEnvelope (fun t ↦ stripDerivY (stripDerivY (fun q : PeriodicStrip ↦
      Real.exp (-(q.2 ^ 2))))) := by
    rw [hyy_eq, HasLocalVerticalEnvelope_def]
    intro _ _ _
    refine ⟨fun y ↦ 2 * Real.exp (-(y ^ 2)) + 8 * Real.exp (-(y ^ 2) / 2),
      (h1.const_mul 2).add (h1_half.const_mul 8), (h2.const_mul 2).add (h2_half.const_mul 8),
      fun _ _ q ↦ ?_⟩
    have h4_le : |4 * q.2 ^ 2 - 2| ≤ 4 * q.2 ^ 2 + 2 := by
      calc |4 * q.2 ^ 2 - 2| ≤ |4 * q.2 ^ 2| + |(2 : ℝ)| := abs_sub _ _
        _ = 4 * q.2 ^ 2 + 2 := by rw [abs_of_nonneg (by positivity), abs_of_pos zero_lt_two]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |4 * q.2 ^ 2 - 2| * Real.exp (-(q.2 ^ 2))
        ≤ (4 * q.2 ^ 2 + 2) * Real.exp (-(q.2 ^ 2)) :=
          mul_le_mul_of_nonneg_right h4_le (Real.exp_nonneg _)
      _ = 2 * Real.exp (-(q.2 ^ 2)) + 4 * (q.2 ^ 2 * Real.exp (-(q.2 ^ 2))) := by ring
      _ ≤ 2 * Real.exp (-(q.2 ^ 2)) + 4 * (2 * Real.exp (-(q.2 ^ 2) / 2)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left (hsq_exp q.2) (by norm_num)) _
      _ = 2 * Real.exp (-(q.2 ^ 2)) + 8 * Real.exp (-(q.2 ^ 2) / 2) := by ring
  rw [HasOrder2VerticalEnvelopes_iff]
  exact ⟨h0_env, hx_env, hy_env, hxx_env, hyy_env⟩


end SteadyWitnessRegularity

end Papers.arxiv_2401_17102
