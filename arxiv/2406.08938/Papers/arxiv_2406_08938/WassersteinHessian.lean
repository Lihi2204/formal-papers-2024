module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Théo Uscidda, Adam David,
   Pierre-Cyril Aubin-Frankowski, Anna Korba, "Mirror and Preconditioned Gradient Descent in
   Wasserstein Space", arXiv:2406.08938v2, https://arxiv.org/abs/2406.08938v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Papers.arxiv_2406_08938.BregmanL2
public import Papers.arxiv_2406_08938.WassersteinCalculus
public import TauCeti.Analysis.GradientFlow.GeodesicConvex
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InteractionEnergy
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.PotentialEnergy
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.TangentSpace

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.Probability.Moments.Variance

/-!
# Wasserstein Hessians and Second-Order Calculus Along Curves

Geodesic Wasserstein Hessians (`def:wass_hessian`), acceleration-free Hessians along affine
pushforward curves (`hess:wass_hessian_acc_free`), coordinate-change compatibility under invertible
transport maps, time-derivative of the Wasserstein gradient (`lemma:derivative_grad`), and closed-
form acceleration-free Hessian operator (`prop:hessian`).

## Main declarations

* `Papers.«arxiv-2406.08938».HasWassersteinHessianAt`,
  `Papers.«arxiv-2406.08938».HasAccFreeHessianAt`: geodesic and acceleration-free Wasserstein
  Hessians and their coordinate-change compatibility.
* `Papers.«arxiv-2406.08938».tG`, `Papers.«arxiv-2406.08938».hasDerivAt_tG_comp`:
  time-derivative of $t \mapsto \nabla_{W_2}\mathcal{F}(\mu_t) \circ T_t$ (`lemma:derivative_grad`).
* `Papers.«arxiv-2406.08938».mulOpLp`, `Papers.«arxiv-2406.08938».accFreeHessianOp`,
  `Papers.«arxiv-2406.08938».hasAccFreeHessianAt_of_closedForm`: closed-form acceleration-free
  Hessian operator (`prop:hessian`).

## Source correspondence

Read against `arXiv:2406.08938`:
`appendix/background_wasserstein.tex` (L65–138) and `appendix/proofs.tex` (L224–288).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti Topology
open scoped ENNReal Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_08938

section SharedHelpers

theorem aesm_clm_apply {Ω E : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Ω → (E →L[ℝ] E)} {v : Ω → E}
    (hM : AEStronglyMeasurable M ρ) (hv : AEStronglyMeasurable v ρ) :
    AEStronglyMeasurable (fun ω ↦ M ω (v ω)) ρ :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_aestronglyMeasurable₂
    hM hv

theorem aesm_real_inner {Ω E : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : Ω → E}
    (hf : AEStronglyMeasurable f ρ) (hg : AEStronglyMeasurable g ρ) :
    AEStronglyMeasurable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) ρ :=
  hf.inner hg

theorem hasDerivAt_add_smul_pt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (s : ℝ) : HasDerivAt (fun r : ℝ ↦ a + r • b) b s := by
  have h := (hasDerivAt_const s a).add ((hasDerivAt_id s).smul_const b)
  rwa [zero_add, one_smul] at h

theorem add_smul_ae_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} (S v : Lp E 2 μ) (s : ℝ) :
    (⇑(S + s • v) : E → E) =ᵐ[μ] fun x ↦ S x + s • v x := by
  filter_upwards [Lp.coeFn_add S (s • v), Lp.coeFn_smul s v] with x h1 h2
  rw [h1, Pi.add_apply, h2, Pi.smul_apply]

theorem prod_sub_add_smul_ae_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} (S v : Lp E 2 μ) (s : ℝ) :
    (fun p : E × E ↦ (S + s • v : Lp E 2 μ) p.1 - (S + s • v : Lp E 2 μ) p.2) =ᵐ[μ.prod μ]
      fun p : E × E ↦ (S p.1 + s • v p.1) - (S p.2 + s • v p.2) := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae_eq_comp
      (add_smul_ae_eq S v s),
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae_eq_comp (add_smul_ae_eq S v s)]
    with p hp1 hp2
  simp only [Function.comp_apply] at hp1 hp2; rw [hp1, hp2]

theorem l2_sq_norm_integrable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} (f : Lp E 2 μ) : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)

theorem l2_norm_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} (f : Lp E 2 μ) : ∫ x, ‖f x‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ (real_inner_self_eq_norm_sq (f x)).symm)

theorem potentialEnergy_pushforward_eq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : WassersteinSpace 2 E} {V : E → ℝ}
    (hVc : Continuous V) {R : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hR : Integrable (fun x ↦ V (R x)) ((μ : ProbabilityMeasure E) : Measure E)) :
    (TauCeti.potentialEnergy V
      ((pushforwardMeasure μ R : ProbabilityMeasure E) : Measure E)).toReal =
      ∫ x, V (R x) ∂((μ : ProbabilityMeasure E) : Measure E) := by
  rw [coe_pushforwardMeasure]
  have hmeas := (Lp.aestronglyMeasurable R).aemeasurable.measurable_mk
  have hae := (Lp.aestronglyMeasurable R).aemeasurable.ae_eq_mk
  rw [Measure.map_congr hae, TauCeti.potentialEnergy_map hVc.measurable hmeas.aemeasurable,
    TauCeti.potentialEnergy_of_integrable (hR.congr (hae.mono fun _ hx ↦ by dsimp; rw [hx])),
    EReal.toReal_coe]
  exact integral_congr_ae (hae.symm.mono fun _ hx ↦ by dsimp; rw [hx])

theorem interactionEnergy_pushforward_eq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : WassersteinSpace 2 E}
    {W : E → ℝ} (hWc : Continuous W) {R : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hR : Integrable (fun p : E × E ↦ W (R p.1 - R p.2))
      (((μ : ProbabilityMeasure E) : Measure E).prod
        ((μ : ProbabilityMeasure E) : Measure E))) :
    (TauCeti.interactionEnergy (fun p : E × E ↦ W (p.1 - p.2))
      ((pushforwardMeasure μ R : ProbabilityMeasure E) : Measure E)).toReal =
      (1 / 2 : ℝ) * ∫ p : E × E, W (R p.1 - R p.2)
        ∂(((μ : ProbabilityMeasure E) : Measure E).prod
          ((μ : ProbabilityMeasure E) : Measure E)) := by
  rw [coe_pushforwardMeasure]
  have hmeas := (Lp.aestronglyMeasurable R).aemeasurable.measurable_mk
  have hae := (Lp.aestronglyMeasurable R).aemeasurable.ae_eq_mk
  have hprod : (fun p : E × E ↦ W (R p.1 - R p.2)) =ᵐ[
      (((μ : ProbabilityMeasure E) : Measure E).prod
        ((μ : ProbabilityMeasure E) : Measure E))] fun p : E × E ↦
      W ((Lp.aestronglyMeasurable R).aemeasurable.mk R p.1 -
        (Lp.aestronglyMeasurable R).aemeasurable.mk R p.2) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst
        (μ := ((μ : ProbabilityMeasure E) : Measure E))
        (ν := ((μ : ProbabilityMeasure E) : Measure E))).ae_eq_comp hae,
      (Measure.quasiMeasurePreserving_snd
        (μ := ((μ : ProbabilityMeasure E) : Measure E))
        (ν := ((μ : ProbabilityMeasure E) : Measure E))).ae_eq_comp hae] with p hp1 hp2
    simp only [Function.comp_apply] at hp1 hp2; rw [hp1, hp2]
  have hWm : Measurable (fun p : E × E ↦ W (p.1 - p.2)) := hWc.measurable.comp measurable_sub
  rw [Measure.map_congr hae, TauCeti.interactionEnergy_map hWm hmeas,
    TauCeti.interactionEnergy_of_integrable (hR.congr hprod), EReal.toReal_coe, one_div,
    inv_mul_eq_div]
  congr 1; exact integral_congr_ae hprod.symm

theorem hasDerivAt_integral_comp_add_smul_memLp {Ω E : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Φ : E → ℝ} {C : ℝ} (hΦ : Differentiable ℝ Φ)
    (hgrad_cont : Continuous (gradient Φ)) (hC0 : 0 ≤ C)
    (hC : ∀ z : E, ‖gradient Φ z‖ ≤ C * (1 + ‖z‖)) {A B : Ω → E} (hA : MemLp A 2 ρ)
    (hB : MemLp B 2 ρ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ ω, Φ (A ω + s • B ω) ∂ρ)
      (∫ ω, ⟪gradient Φ (A ω + t • B ω), B ω⟫_ℝ ∂ρ) t := by
  have hA_sq := (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).1 hA
  have hB_sq := (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).1 hB
  let bound : Ω → ℝ := fun ω ↦
    C * (‖B ω‖ + (‖A ω‖ ^ 2 + ‖B ω‖ ^ 2) / 2 + (|t| + 1) * ‖B ω‖ ^ 2)
  have hbound_int : Integrable bound ρ :=
    (((hB.integrable one_le_two).norm.add ((hA_sq.add hB_sq).div_const 2)).add
      (hB_sq.const_mul (|t| + 1))).const_mul C
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun ω ↦ Φ (A ω + s • B ω)) ρ :=
    .of_forall fun s ↦ hΦ.continuous.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.add (hB.aestronglyMeasurable.const_smul s))
  have hF_int := TauCeti.integrable_comp_of_norm_gradient_le hΦ hC (hA.add (hB.const_smul t))
  have hF'_meas : AEStronglyMeasurable (fun ω ↦ ⟪gradient Φ (A ω + t • B ω), B ω⟫_ℝ) ρ :=
    aesm_real_inner (hgrad_cont.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.add (hB.aestronglyMeasurable.const_smul t))) hB.aestronglyMeasurable
  have hbd : ∀ᵐ ω ∂ρ, ∀ s ∈ Metric.ball t 1, ‖⟪gradient Φ (A ω + s • B ω), B ω⟫_ℝ‖ ≤ bound ω := by
    refine .of_forall fun ω s hs ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at hs
    have hs_abs : |s| ≤ |t| + 1 := by linarith [abs_sub_abs_le_abs_sub s t]
    have hnorm_x : ‖A ω + s • B ω‖ ≤ ‖A ω‖ + (|t| + 1) * ‖B ω‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hs_abs (norm_nonneg _)))
    calc ‖⟪gradient Φ (A ω + s • B ω), B ω⟫_ℝ‖
        ≤ ‖gradient Φ (A ω + s • B ω)‖ * ‖B ω‖ := by
          rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
      _ ≤ C * (1 + (‖A ω‖ + (|t| + 1) * ‖B ω‖)) * ‖B ω‖ :=
          mul_le_mul_of_nonneg_right
            ((hC _).trans (mul_le_mul_of_nonneg_left (by linarith) hC0)) (norm_nonneg _)
      _ ≤ bound ω := by
          dsimp only [bound]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖A ω‖ - ‖B ω‖)]) hC0
  have hpt : ∀ᵐ ω ∂ρ, ∀ s ∈ Metric.ball t 1,
      HasDerivAt (fun r ↦ Φ (A ω + r • B ω)) ⟪gradient Φ (A ω + s • B ω), B ω⟫_ℝ s := by
    refine .of_forall fun ω s _ ↦ ?_
    have hfv := (hΦ (A ω + s • B ω)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_add_smul_pt (A ω) (B ω) s)
    rwa [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hfv
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t one_pos)
    hF_meas hF_int hF'_meas hbd hbound_int hpt).2

theorem hasDerivAt_integral_inner_grad_add_smul_memLp {Ω E : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsFiniteMeasure ρ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {F : E → E} {M C : ℝ}
    (hF : Differentiable ℝ F) (hFM : ∀ z : E, ‖fderiv ℝ F z‖ ≤ M) (hC0 : 0 ≤ C)
    (hC : ∀ z : E, ‖F z‖ ≤ C * (1 + ‖z‖)) {A B G_v : Ω → E} (hA : MemLp A 2 ρ)
    (hB : MemLp B 2 ρ) (hG : MemLp G_v 2 ρ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ ω, ⟪F (A ω + s • B ω), G_v ω⟫_ℝ ∂ρ)
      (∫ ω, ⟪fderiv ℝ F (A ω + t • B ω) (B ω), G_v ω⟫_ℝ ∂ρ) t := by
  have hM0 : 0 ≤ M := (norm_nonneg (fderiv ℝ F 0)).trans (hFM 0)
  have hA_sq := (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).1 hA
  have hB_sq := (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).1 hB
  have hG_sq := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG
  let bound : Ω → ℝ := fun ω ↦ M * ((‖B ω‖ ^ 2 + ‖G_v ω‖ ^ 2) / 2)
  have hbound_int : Integrable bound ρ := ((hB_sq.add hG_sq).div_const 2).const_mul M
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun ω ↦ ⟪F (A ω + s • B ω), G_v ω⟫_ℝ) ρ :=
    .of_forall fun s ↦ aesm_real_inner (hF.continuous.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.add (hB.aestronglyMeasurable.const_smul s))) hG.aestronglyMeasurable
  have hF_int : Integrable (fun ω ↦ ⟪F (A ω + t • B ω), G_v ω⟫_ℝ) ρ := by
    have hm := aesm_real_inner (hF.continuous.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.add (hB.aestronglyMeasurable.const_smul t))) hG.aestronglyMeasurable
    have hdom : Integrable (fun ω ↦ C * (‖G_v ω‖ + (‖A ω‖ ^ 2 + ‖G_v ω‖ ^ 2) / 2 +
        |t| * (‖B ω‖ ^ 2 + ‖G_v ω‖ ^ 2) / 2)) ρ :=
      (((hG.integrable one_le_two).norm.add ((hA_sq.add hG_sq).div_const 2)).add
        (((hB_sq.add hG_sq).const_mul |t|).div_const 2)).const_mul C
    refine hdom.mono' hm (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hnorm : ‖A ω + t • B ω‖ ≤ ‖A ω‖ + |t| * ‖B ω‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (by rw [norm_smul, Real.norm_eq_abs]))
    have hnorm1 : 1 + ‖A ω + t • B ω‖ ≤ 1 + (‖A ω‖ + |t| * ‖B ω‖) := add_le_add le_rfl hnorm
    have h1 := (abs_real_inner_le_norm (F (A ω + t • B ω)) (G_v ω)).trans
      (mul_le_mul_of_nonneg_right ((hC (A ω + t • B ω)).trans
        (mul_le_mul_of_nonneg_left hnorm1 hC0)) (norm_nonneg _))
    refine h1.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by
        nlinarith [sq_nonneg (‖A ω‖ - ‖G_v ω‖), sq_nonneg (‖B ω‖ - ‖G_v ω‖),
          abs_nonneg t]) hC0)
  have hF'_meas : AEStronglyMeasurable (fun ω ↦ ⟪fderiv ℝ F (A ω + t • B ω) (B ω), G_v ω⟫_ℝ) ρ :=
    aesm_real_inner (aesm_clm_apply ((measurable_fderiv ℝ F).comp_aemeasurable
      (hA.aemeasurable.add (hB.aemeasurable.const_smul t))).aestronglyMeasurable
      hB.aestronglyMeasurable) hG.aestronglyMeasurable
  have hbd : ∀ᵐ ω ∂ρ, ∀ s ∈ Metric.ball t 1,
      ‖⟪fderiv ℝ F (A ω + s • B ω) (B ω), G_v ω⟫_ℝ‖ ≤ bound ω := by
    refine .of_forall fun ω s _ ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 := (ContinuousLinearMap.le_opNorm (fderiv ℝ F (A ω + s • B ω)) (B ω)).trans
      (mul_le_mul_of_nonneg_right (hFM _) (norm_nonneg _))
    have h2 : M * ‖B ω‖ * ‖G_v ω‖ ≤ bound ω := by
      dsimp only [bound]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖B ω‖ - ‖G_v ω‖)]) hM0
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans h2)
  have hpt : ∀ᵐ ω ∂ρ, ∀ s ∈ Metric.ball t 1,
      HasDerivAt (fun r ↦ ⟪F (A ω + r • B ω), G_v ω⟫_ℝ)
        ⟪fderiv ℝ F (A ω + s • B ω) (B ω), G_v ω⟫_ℝ s := by
    refine .of_forall fun ω s _ ↦ ?_
    have hgrad := (hF (A ω + s • B ω)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_add_smul_pt (A ω) (B ω) s)
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ (G_v ω)).hasFDerivAt.comp_hasDerivAt s hgrad
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t one_pos)
    hF_meas hF_int hF'_meas hbd hbound_int hpt).2

end SharedHelpers

section WassersteinHessians

section AccFreeDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- Acceleration-free Wasserstein Hessian (`hess:wass_hessian_acc_free`,
`background_wasserstein.tex:78-84`): `H : L²(μ) →L[ℝ] L²(μ)` satisfies
`d²/dt² F((S + t • v)_# μ) = ⟪H v, v⟫_ℝ` at time `t`. -/
def HasAccFreeHessianAt (F : WassersteinSpace 2 E → ℝ) (μ : WassersteinSpace 2 E)
    (S v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (t : ℝ)
    (H : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) →L[ℝ]
      Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) : Prop :=
  ∃ φ' : ℝ → ℝ,
    (∀ᶠ s in 𝓝 t, HasDerivAt (fun r ↦ F (pushforwardMeasure μ (S + r • v))) (φ' s) s) ∧
    HasDerivAt φ' ⟪H v, v⟫_ℝ t

/-- Unfolding characterization of `HasAccFreeHessianAt`. -/
@[simp, grind =]
theorem hasAccFreeHessianAt_iff {F : WassersteinSpace 2 E → ℝ} {μ : WassersteinSpace 2 E}
    {S v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} {t : ℝ}
    {H : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) →L[ℝ]
      Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} :
    HasAccFreeHessianAt F μ S v t H ↔
      ∃ φ' : ℝ → ℝ,
        (∀ᶠ s in 𝓝 t, HasDerivAt (fun r ↦ F (pushforwardMeasure μ (S + r • v))) (φ' s) s) ∧
        HasDerivAt φ' ⟪H v, v⟫_ℝ t :=
  Iff.rfl

/-- Any two acceleration-free Hessians for the same curve agree on `⟪H v, v⟫_ℝ`. -/
theorem HasAccFreeHessianAt.inner_eq {F : WassersteinSpace 2 E → ℝ} {μ : WassersteinSpace 2 E}
    {S v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} {t : ℝ}
    {H₁ H₂ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) →L[ℝ]
      Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (h₁ : HasAccFreeHessianAt F μ S v t H₁) (h₂ : HasAccFreeHessianAt F μ S v t H₂) :
    ⟪H₁ v, v⟫_ℝ = ⟪H₂ v, v⟫_ℝ := by
  obtain ⟨φ₁', hφ₁, hd₁⟩ := h₁; obtain ⟨φ₂', hφ₂, hd₂⟩ := h₂
  exact hd₁.unique (hd₂.congr_of_eventuallyEq (by
    filter_upwards [hφ₁, hφ₂] with s hs₁ hs₂; exact hs₁.unique hs₂))

/-- Acceleration-free Hessian along `(1 - r) • S + r • T` equals `HasAccFreeHessianAt` with
direction `T - S`. -/
theorem hasAccFreeHessianAt_lineMap_iff {F : WassersteinSpace 2 E → ℝ}
    {μ : WassersteinSpace 2 E} {S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} {t : ℝ}
    {H : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) →L[ℝ]
      Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} :
    HasAccFreeHessianAt F μ S (T - S) t H ↔
      ∃ φ' : ℝ → ℝ,
        (∀ᶠ s in 𝓝 t,
          HasDerivAt (fun r ↦ F (pushforwardMeasure μ ((1 - r) • S + r • T))) (φ' s) s) ∧
        HasDerivAt φ' ⟪H (T - S), T - S⟫_ℝ t := by
  have hcur : (fun r : ℝ ↦ F (pushforwardMeasure μ (S + r • (T - S)))) =
      fun r : ℝ ↦ F (pushforwardMeasure μ ((1 - r) • S + r • T)) := by
    ext r; congr 2; module
  simp only [hasAccFreeHessianAt_iff, hcur]

end AccFreeDef

section TransportDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
/-- Measure-preserving transport of an invertible map `S =ᵐ[μ] e` from `μ` to `S_# μ`. -/
theorem measurePreserving_equiv_pushforward {μ : WassersteinSpace 2 E}
    {S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} (e : E ≃ᵐ E)
    (he : (S : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] e) :
    MeasurePreserving e ((μ : ProbabilityMeasure E) : Measure E)
      ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E) :=
  ⟨e.measurable, by rw [coe_pushforwardMeasure, Measure.map_congr he]⟩

/-- Transported velocity `v ∘ e⁻¹` in `L²(S_# μ)` along a measurable equivalence `e`. -/
def transportVelocity {μ : WassersteinSpace 2 E}
    {S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} (e : E ≃ᵐ E)
    (he : (S : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] e)
    (v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    Lp E 2 ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E) :=
  Lp.compMeasurePreservingₗᵢ ℝ e.symm (measurePreserving_equiv_pushforward e he).symm v

/-- Pointwise a.e. formula for `transportVelocity`. -/
theorem transportVelocity_ae_eq {μ : WassersteinSpace 2 E}
    {S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} (e : E ≃ᵐ E)
    (he : (S : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] e)
    (v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    (transportVelocity e he v : E → E) =ᵐ[((pushforwardMeasure μ S : ProbabilityMeasure E) :
      Measure E)] fun y ↦ v (e.symm y) :=
  AEEqFun.coeFn_compMeasurePreserving (v : E →ₘ[((μ : ProbabilityMeasure E) : Measure E)] E)
    (measurePreserving_equiv_pushforward e he).symm

/-- Pulling `transportVelocity e he v` back along `S` recovers `v`. -/
theorem compLp_transportVelocity {μ : WassersteinSpace 2 E}
    {S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} (e : E ≃ᵐ E)
    (he : (S : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] e)
    (v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    compLp μ S (transportVelocity e he v) = v := by
  refine Lp.ext ?_
  have hqmp := (measurePreserving_equiv_pushforward e he).quasiMeasurePreserving
  filter_upwards [compLp_ae_eq μ S (transportVelocity e he v), he,
    hqmp.ae_eq_comp (transportVelocity_ae_eq e he v)] with x hcomp hxS htr
  simp only [Function.comp_apply] at htr; rw [hcomp, hxS, htr, e.symm_apply_apply]

end TransportDefs

section GeodesicAndTransport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Geodesic Wasserstein Hessian operator (`def:wass_hessian`,
`background_wasserstein.tex:70-72`): `H` on `Tan_μ P₂(E)` satisfies
`d²/dt² F(ρ_t)|_{t=0} = ⟪H v₀, v₀⟫_ℝ` along every Wasserstein geodesic `ρ` starting at `μ`
generated on `[0, 1]` by `id + t • v₀`. -/
def HasWassersteinHessianAt (F : WassersteinSpace 2 E → ℝ) (μ : WassersteinSpace 2 E)
    (H : TauCeti.wassersteinTangentSpace ((μ : ProbabilityMeasure E) : Measure E) →L[ℝ]
      TauCeti.wassersteinTangentSpace ((μ : ProbabilityMeasure E) : Measure E)) : Prop :=
  ∀ (v₀ : TauCeti.wassersteinTangentSpace ((μ : ProbabilityMeasure E) : Measure E))
    (ρ : ℝ → WassersteinSpace 2 E),
    IsGeodesicSegment ρ μ (ρ 1) →
    (∀ t ∈ Icc (0 : ℝ) 1,
      ρ t = pushforwardMeasure μ
        (idLp μ + t • (v₀ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)))) →
    ∃ φ' : ℝ → ℝ,
      (∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0,
        HasDerivWithinAt (fun r ↦ F (ρ r)) (φ' s) (Icc (0 : ℝ) 1) s) ∧
      HasDerivWithinAt φ' ⟪H v₀, v₀⟫_ℝ (Icc (0 : ℝ) 1) 0

/-- Unfolding characterization of `HasWassersteinHessianAt`. -/
@[simp, grind =]
theorem hasWassersteinHessianAt_iff {F : WassersteinSpace 2 E → ℝ} {μ : WassersteinSpace 2 E}
    {H : TauCeti.wassersteinTangentSpace ((μ : ProbabilityMeasure E) : Measure E) →L[ℝ]
      TauCeti.wassersteinTangentSpace ((μ : ProbabilityMeasure E) : Measure E)} :
    HasWassersteinHessianAt F μ H ↔
      ∀ (v₀ : TauCeti.wassersteinTangentSpace ((μ : ProbabilityMeasure E) : Measure E))
        (ρ : ℝ → WassersteinSpace 2 E),
        IsGeodesicSegment ρ μ (ρ 1) →
        (∀ t ∈ Icc (0 : ℝ) 1,
          ρ t = pushforwardMeasure μ
            (idLp μ + t • (v₀ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)))) →
        ∃ φ' : ℝ → ℝ,
          (∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0,
            HasDerivWithinAt (fun r ↦ F (ρ r)) (φ' s) (Icc (0 : ℝ) 1) s) ∧
          HasDerivWithinAt φ' ⟪H v₀, v₀⟫_ℝ (Icc (0 : ℝ) 1) 0 :=
  Iff.rfl

/-- Compressing an acceleration-free Hessian `H₀` at `S = idLp μ`, `t = 0` onto `Tan_μ P₂(E)`
yields a geodesic Wasserstein Hessian (`background_wasserstein.tex:85`). -/
theorem hasWassersteinHessianAt_of_hasAccFreeHessianAt {F : WassersteinSpace 2 E → ℝ}
    {μ : WassersteinSpace 2 E}
    {H₀ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) →L[ℝ]
      Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hacc : ∀ v₀ : TauCeti.wassersteinTangentSpace ((μ : ProbabilityMeasure E) : Measure E),
      HasAccFreeHessianAt F μ (idLp μ) (v₀ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))
        0 H₀) :
    HasWassersteinHessianAt F μ
      ((TauCeti.wassersteinTangentSpace
          ((μ : ProbabilityMeasure E) : Measure E)).orthogonalProjectionOnto.comp
        (H₀.comp (TauCeti.wassersteinTangentSpace
          ((μ : ProbabilityMeasure E) : Measure E)).subtypeL)) := by
  intro v₀ ρ _ hρ
  obtain ⟨φ', hφ', hd₀⟩ := hacc v₀
  have hcongr : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0,
      HasDerivWithinAt (fun r ↦ F (ρ r)) (φ' s) (Icc (0 : ℝ) 1) s := by
    filter_upwards [nhdsWithin_le_nhds hφ', self_mem_nhdsWithin] with s hs hsI
    exact (hs.hasDerivWithinAt (s := Icc (0 : ℝ) 1)).congr (fun r hr ↦ by rw [hρ r hr])
      (by rw [hρ s hsI])
  have hinner :
      ⟪((TauCeti.wassersteinTangentSpace
          ((μ : ProbabilityMeasure E) : Measure E)).orthogonalProjectionOnto
        (H₀ (v₀ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)))), v₀⟫_ℝ =
        ⟪H₀ (v₀ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)),
          (v₀ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))⟫_ℝ := by
    change ⟪((TauCeti.wassersteinTangentSpace
        ((μ : ProbabilityMeasure E) : Measure E)).starProjection
        (H₀ (v₀ : Lp E 2 _)) : Lp E 2 _), (v₀ : Lp E 2 _)⟫_ℝ = _
    have h0 := Submodule.starProjection_inner_eq_zero
      (H₀ (v₀ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))) (v₀ : Lp E 2 _) v₀.2
    rw [inner_sub_left, sub_eq_zero] at h0; exact h0.symm
  refine ⟨φ', hcongr, ?_⟩
  simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hinner] using
    hd₀.hasDerivWithinAt

/-- Pushforward curve identity `(S + t • v)_# μ = (id + t • (v ∘ e⁻¹))_# (S_# μ)` when
`S =ᵐ[μ] e` (`background_wasserstein.tex:116-120`). -/
theorem pushforwardMeasure_add_smul_eq_transport {μ : WassersteinSpace 2 E}
    {S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} (e : E ≃ᵐ E)
    (he : (S : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] e)
    (v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (t : ℝ) :
    pushforwardMeasure μ (S + t • v) =
      pushforwardMeasure (pushforwardMeasure μ S)
        (idLp (pushforwardMeasure μ S) + t • transportVelocity e he v) := by
  apply WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  have h1 : (⇑(S + t • v) : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)]
      fun x ↦ e x + t • v x := by
    filter_upwards [add_smul_ae_eq S v t, he] with x hadd hxS; rw [hadd, hxS]
  have h2 : (⇑(idLp (pushforwardMeasure μ S) + t • transportVelocity e he v) : E → E) =ᵐ[
      ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)]
      fun y ↦ y + t • v (e.symm y) := by
    filter_upwards [add_smul_ae_eq (idLp (pushforwardMeasure μ S)) (transportVelocity e he v) t,
      idLp_ae_eq (pushforwardMeasure μ S), transportVelocity_ae_eq e he v] with y hadd hid htr
    rw [hadd, hid, id_eq, htr]
  rw [coe_pushforwardMeasure, coe_pushforwardMeasure, Measure.map_congr h1,
    Measure.map_congr h2, coe_pushforwardMeasure, Measure.map_congr he,
    Measure.map_map (by fun_prop) e.measurable]
  exact Measure.map_congr (.of_forall fun x ↦ by
    simp only [Function.comp_apply, e.symm_apply_apply])

/-- Coordinate-change compatibility for `HasAccFreeHessianAt` at time `t` when `T_t := S + t • v`
is represented by `e_t : E ≃ᵐ E` (`background_wasserstein.tex:120-128`). -/
theorem hasAccFreeHessianAt_transport_iff {F : WassersteinSpace 2 E → ℝ}
    {μ : WassersteinSpace 2 E} {S v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} {t : ℝ}
    (e_t : E ≃ᵐ E)
    (he_t : (⇑(S + t • v) : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] e_t)
    {H_μ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) →L[ℝ]
      Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    {H_t : Lp E 2 ((pushforwardMeasure μ (S + t • v) : ProbabilityMeasure E) : Measure E) →L[ℝ]
      Lp E 2 ((pushforwardMeasure μ (S + t • v) : ProbabilityMeasure E) : Measure E)}
    (hinner :
      ⟪H_μ v, v⟫_ℝ = ⟪H_t (transportVelocity e_t he_t v), transportVelocity e_t he_t v⟫_ℝ) :
    HasAccFreeHessianAt F μ S v t H_μ ↔
      HasAccFreeHessianAt F (pushforwardMeasure μ (S + t • v))
        (idLp (pushforwardMeasure μ (S + t • v))) (transportVelocity e_t he_t v) 0 H_t := by
  have hcurve (s : ℝ) :
      pushforwardMeasure μ (S + (t + s) • v) =
        pushforwardMeasure (pushforwardMeasure μ (S + t • v))
          (idLp (pushforwardMeasure μ (S + t • v)) + s • transportVelocity e_t he_t v) := by
    rw [show S + (t + s) • v = (S + t • v) + s • v by module]
    exact pushforwardMeasure_add_smul_eq_transport e_t he_t v s
  constructor
  · rintro ⟨φ', hφ', hd⟩
    refine ⟨fun s ↦ φ' (t + s), ?_, ?_⟩
    · have htend : Tendsto (fun s : ℝ ↦ t + s) (𝓝 0) (𝓝 t) := by
        simpa only [add_zero] using (continuous_const_add t).continuousAt (x := (0 : ℝ)) |>.tendsto
      filter_upwards [htend.eventually hφ'] with s hs
      simpa only [hcurve] using hs.comp_const_add t s
    · have hd0 : HasDerivAt (fun s ↦ φ' (t + s)) ⟪H_μ v, v⟫_ℝ 0 :=
        ((add_zero t).symm ▸ hd).comp_const_add t 0
      rwa [hinner] at hd0
  · rintro ⟨ψ', hψ', hd⟩
    refine ⟨fun s ↦ ψ' (s - t), ?_, ?_⟩
    · have htend : Tendsto (fun s : ℝ ↦ s - t) (𝓝 t) (𝓝 0) := by
        simpa only [sub_self] using (continuous_sub_right t).continuousAt (x := t) |>.tendsto
      filter_upwards [htend.eventually hψ'] with s hs
      have heq : (fun r : ℝ ↦ F (pushforwardMeasure μ (S + r • v))) =
          fun r ↦ F (pushforwardMeasure (pushforwardMeasure μ (S + t • v))
            (idLp (pushforwardMeasure μ (S + t • v)) +
              (r - t) • transportVelocity e_t he_t v)) := by
        ext r; rw [← hcurve (r - t), add_sub_cancel]
      rw [heq]; exact hs.comp_sub_const s t
    · have hd0 : HasDerivAt (fun s ↦ ψ' (s - t))
          ⟪H_t (transportVelocity e_t he_t v), transportVelocity e_t he_t v⟫_ℝ t :=
        ((sub_self t).symm ▸ hd).comp_sub_const t t
      exact hinner ▸ hd0

end GeodesicAndTransport

end WassersteinHessians

section DerivativeOfWassersteinGrad

section PullbackGradDef

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Pullback gradient map `tG μ G T x = G (T_# μ) x` (`proofs.tex:226`). -/
def tG (μ : WassersteinSpace 2 E) (G : WassersteinSpace 2 E → E → E)
    (T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (x : E) : E :=
  G (pushforwardMeasure μ T) x

/-- Definitional formula for `tG`. -/
theorem tG_def (μ : WassersteinSpace 2 E) (G : WassersteinSpace 2 E → E → E)
    (T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (x : E) :
    tG μ G T x = G (pushforwardMeasure μ T) x := rfl

/-- Applied simplification rule for `tG`. -/
@[simp, grind =]
theorem tG_apply (μ : WassersteinSpace 2 E) (G : WassersteinSpace 2 E → E → E)
    (T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (x : E) :
    tG μ G T x = G (pushforwardMeasure μ T) x := rfl

end PullbackGradDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Derivative of the Wasserstein gradient along a curve** (`lemma:derivative_grad`,
`background_wasserstein.tex:90-95`, `proofs.tex:224-267`): using `prop:frechet_derivative`
(`hasFDerivAt_pullbackReal`) on each coordinate functional `ν ↦ ⟪G ν (T_ev t x), u⟫_ℝ`
and the joint chain rule on `(S, z) ↦ tG μ G S z`, computes `(d/dt)(G ((T_t)_# μ) (T_t x))`. -/
theorem hasDerivAt_tG_comp {μ : WassersteinSpace 2 E} {G : WassersteinSpace 2 E → E → E}
    {K₁ : WassersteinSpace 2 E → E → (E →L[ℝ] E)}
    {K₂ : WassersteinSpace 2 E → E → E → (E →L[ℝ] E)}
    {T : ℝ → Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} {T_ev : ℝ → E → E}
    {T' : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} {t : ℝ} {x : E}
    (hT : HasDerivAt T T' t)
    (hTev_ae : (T t : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] T_ev t)
    (hTev_deriv : HasDerivAt (fun s ↦ T_ev s x) (T' x) t)
    (hΦ_diff : DifferentiableAt ℝ (fun p : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) × E ↦
      tG μ G p.1 p.2) (T t, T_ev t x))
    (hK₁ : HasFDerivAt (fun z ↦ G (pushforwardMeasure μ (T t)) z)
      (K₁ (pushforwardMeasure μ (T t)) (T_ev t x)) (T_ev t x))
    (hK₂ : ∀ u : E, ∃ g : Lp E 2 ((pushforwardMeasure μ (T t) : ProbabilityMeasure E) : Measure E),
      HasTangentWassersteinGradAt (fun ν ↦ (⟪G ν (T_ev t x), u⟫_ℝ : EReal))
        (pushforwardMeasure μ (T t)) g ∧
      (g : E → E) =ᵐ[((pushforwardMeasure μ (T t) : ProbabilityMeasure E) : Measure E)]
        fun w ↦ (K₂ (pushforwardMeasure μ (T t)) (T_ev t x) w).adjoint u) :
    HasDerivAt (fun s ↦ G (pushforwardMeasure μ (T s)) (T_ev s x))
      (∫ y, K₂ (pushforwardMeasure μ (T t)) (T_ev t x) (T_ev t y) (T' y)
          ∂((μ : ProbabilityMeasure E) : Measure E) +
        K₁ (pushforwardMeasure μ (T t)) (T_ev t x) (T' x)) t := by
  let νt := pushforwardMeasure μ (T t)
  let z₀ := T_ev t x
  let D := fderiv ℝ (fun p : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) × E ↦ tG μ G p.1 p.2)
    (T t, z₀)
  have hD := hΦ_diff.hasFDerivAt
  have hD_fst : HasFDerivAt (fun R ↦ G (pushforwardMeasure μ R) z₀)
      (D.comp (ContinuousLinearMap.inl ℝ (Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) E))
      (T t) := by
    simpa only [D, Function.comp_def, tG_apply] using
      hD.comp (T t) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (T t) z₀)
  have hD_snd : HasFDerivAt (fun z ↦ G νt z)
      (D.comp (ContinuousLinearMap.inr ℝ (Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) E))
      z₀ := by
    simpa only [D, Function.comp_def, tG_apply] using
      hD.comp z₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) (T t) z₀)
  have hD2 : D (0, T' x) = K₁ νt z₀ (T' x) := by
    have h := DFunLike.congr_fun (hD_snd.unique hK₁) (T' x)
    change D (0, T' x) = K₁ νt z₀ (T' x) at h; exact h
  have hmp := (measurePreserving_mk_pushforward (T t)).quasiMeasurePreserving
  have hcoord_int (u : E) :
      Integrable (fun y ↦ ⟪K₂ νt z₀ (T_ev t y) (T' y), u⟫_ℝ)
        ((μ : ProbabilityMeasure E) : Measure E) ∧
      ⟪D (T', 0), u⟫_ℝ = ∫ y, ⟪K₂ νt z₀ (T_ev t y) (T' y), u⟫_ℝ
        ∂((μ : ProbabilityMeasure E) : Measure E) := by
    obtain ⟨g, hg_grad, hg_ae⟩ := hK₂ u
    have hD_u : HasFDerivAt (fun R ↦ ⟪G (pushforwardMeasure μ R) z₀, u⟫_ℝ)
        ((innerSL ℝ u).comp (D.comp (ContinuousLinearMap.inl ℝ
          (Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) E))) (T t) :=
      ((innerSL ℝ u).hasFDerivAt.comp (T t) hD_fst).congr_of_eventuallyEq
        (.of_forall fun R ↦ by simp only [Function.comp_def, innerSL_apply_apply, real_inner_comm])
    have hinner_eq : ⟪D (T', 0), u⟫_ℝ = ⟪compLp μ (T t) g, T'⟫_ℝ := by
      have hc := DFunLike.congr_fun (hD_u.unique (hasFDerivAt_pullbackReal hg_grad)) T'
      change ⟪u, D (T', 0)⟫_ℝ = ⟪compLp μ (T t) g, T'⟫_ℝ at hc
      rwa [real_inner_comm] at hc
    have hcomp_ae : (compLp μ (T t) g : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)]
        fun y ↦ (K₂ νt z₀ (T_ev t y)).adjoint u := by
      filter_upwards [compLp_ae_eq μ (T t) g, hmp.ae_eq_comp hg_ae, hTev_ae,
        (Lp.aestronglyMeasurable (T t)).aemeasurable.ae_eq_mk] with y hy1 hy2 hy3 hy4
      simp only [Function.comp_apply] at hy2
      rw [hy1, hy3]; rw [← hy4, hy3] at hy2; exact hy2
    have hint_ae : (fun y ↦ ⟪(compLp μ (T t) g) y, T' y⟫_ℝ) =ᵐ[_]
        fun y ↦ ⟪K₂ νt z₀ (T_ev t y) (T' y), u⟫_ℝ :=
      hcomp_ae.mono fun y hy ↦ by
        dsimp only; rw [hy, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    refine ⟨(MeasureTheory.L2.integrable_inner (compLp μ (T t) g) T').congr hint_ae, ?_⟩
    rw [hinner_eq, L2.inner_def]; exact integral_congr_ae hint_ae
  let b := stdOrthonormalBasis ℝ E
  have hK₂_int : Integrable (fun y ↦ K₂ νt z₀ (T_ev t y) (T' y))
      ((μ : ProbabilityMeasure E) : Measure E) := by
    rw [show (fun y ↦ K₂ νt z₀ (T_ev t y) (T' y)) =
        fun y ↦ ∑ i, ⟪b i, K₂ νt z₀ (T_ev t y) (T' y)⟫_ℝ • b i from
      funext fun y ↦ (b.sum_repr' (K₂ νt z₀ (T_ev t y) (T' y))).symm]
    have hfin : ∀ s : Finset (Fin (Module.finrank ℝ E)),
        Integrable (fun y ↦ ∑ i ∈ s, ⟪b i, K₂ νt z₀ (T_ev t y) (T' y)⟫_ℝ • b i)
          ((μ : ProbabilityMeasure E) : Measure E) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp only [Finset.sum_empty]; exact integrable_zero E E _
      | cons i s _ ih =>
        simp only [Finset.sum_cons]
        exact ((by simpa only [real_inner_comm] using (hcoord_int (b i)).1 :
          Integrable (fun y ↦ ⟪b i, K₂ νt z₀ (T_ev t y) (T' y)⟫_ℝ) _).smul_const (b i)).add ih
    exact hfin Finset.univ
  have hD1 : D (T', 0) = ∫ y, K₂ νt z₀ (T_ev t y) (T' y)
      ∂((μ : ProbabilityMeasure E) : Measure E) := by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [(hcoord_int u).2, real_inner_comm]
    have hcomm :
        ∫ y, ⟪K₂ νt z₀ (T_ev t y) (T' y), u⟫_ℝ ∂((μ : ProbabilityMeasure E) : Measure E) =
          ∫ y, (innerSL ℝ u) (K₂ νt z₀ (T_ev t y) (T' y))
            ∂((μ : ProbabilityMeasure E) : Measure E) :=
      integral_congr_ae
        (.of_forall fun y ↦ (real_inner_comm (K₂ νt z₀ (T_ev t y) (T' y)) u).symm)
    exact hcomm.trans (ContinuousLinearMap.integral_comp_comm
      (μ := ((μ : ProbabilityMeasure E) : Measure E)) (innerSL ℝ u)
      (φ := fun y ↦ K₂ νt z₀ (T_ev t y) (T' y)) hK₂_int)
  have hcomp : HasDerivAt (fun s ↦ tG μ G (T s) (T_ev s x)) (D (T', T' x)) t := by
    simpa only [Function.comp_def] using hD.comp_hasDerivAt t (hT.prodMk hTev_deriv)
  have hsplit : D (T', T' x) = D (T', 0) + D (0, T' x) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  simpa only [tG_apply, hsplit, hD1, hD2] using hcomp

end DerivativeOfWassersteinGrad

section ClosedFormHessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

omit [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Pointwise operator-multiplication maps `L²(μ)` into `L²(μ)` when the operator family is
a.e. bounded. -/
theorem memLp_mulOp {μ : Measure E} {M : E → (E →L[ℝ] E)}
    (hM_meas : AEStronglyMeasurable M μ) {C : ℝ} (hM_bd : ∀ᵐ x ∂μ, ‖M x‖ ≤ C)
    (v : Lp E 2 μ) : MemLp (fun x ↦ M x (v x)) 2 μ := by
  refine ((Lp.memLp v).norm.const_mul C).mono' (aesm_clm_apply hM_meas (Lp.aestronglyMeasurable v))
    ?_
  filter_upwards [hM_bd] with x hx
  exact (ContinuousLinearMap.le_opNorm (M x) (v x)).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

omit [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Pointwise operator-multiplication `v ↦ (x ↦ M x (v x))` on `Lp E 2 μ`. -/
def mulOpLp (μ : Measure E) (M : E → (E →L[ℝ] E))
    (hM_meas : AEStronglyMeasurable M μ) {C : ℝ} (hC : 0 ≤ C)
    (hM_bd : ∀ᵐ x ∂μ, ‖M x‖ ≤ C) :
    Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (memLp_mulOp hM_meas hM_bd v).toLp (fun x ↦ M x (v x))
      map_add' := fun u v ↦ Lp.ext (by
        filter_upwards [MemLp.coeFn_toLp (memLp_mulOp hM_meas hM_bd (u + v)),
          Lp.coeFn_add (MemLp.toLp _ (memLp_mulOp hM_meas hM_bd u))
            (MemLp.toLp _ (memLp_mulOp hM_meas hM_bd v)),
          MemLp.coeFn_toLp (memLp_mulOp hM_meas hM_bd u),
          MemLp.coeFn_toLp (memLp_mulOp hM_meas hM_bd v), Lp.coeFn_add u v]
          with x h1 hadd ha hb huv
        rw [h1, huv, Pi.add_apply, map_add, hadd, Pi.add_apply, ha, hb])
      map_smul' := fun c v ↦ Lp.ext (by
        filter_upwards [MemLp.coeFn_toLp (memLp_mulOp hM_meas hM_bd (c • v)),
          Lp.coeFn_smul c (MemLp.toLp _ (memLp_mulOp hM_meas hM_bd v)),
          MemLp.coeFn_toLp (memLp_mulOp hM_meas hM_bd v), Lp.coeFn_smul c v]
          with x h1 hsmul hv hcv
        rw [h1, hcv, Pi.smul_apply, map_smul, RingHom.id_apply, hsmul, Pi.smul_apply, hv]) }
    C fun v ↦ by
      refine (Lp.norm_toLp _ (memLp_mulOp hM_meas hM_bd v)).trans_le ?_
      have hnorm_smul : ‖(C • v : Lp E 2 μ)‖ = C * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg hC]
      rw [← hnorm_smul, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp (C • v)).eLpNorm_ne_top
        (eLpNorm_mono_ae (memLp_mulOp hM_meas hM_bd v).aestronglyMeasurable ?_)
      filter_upwards [hM_bd, Lp.coeFn_smul C v] with x hx hcv
      rw [hcv, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
      exact (ContinuousLinearMap.le_opNorm (M x) (v x)).trans
        (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

omit [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Pointwise a.e. action of `mulOpLp`. -/
theorem coeFn_mulOpLp {μ : Measure E} {M : E → (E →L[ℝ] E)}
    (hM_meas : AEStronglyMeasurable M μ) {C : ℝ} (hC : 0 ≤ C) (hM_bd : ∀ᵐ x ∂μ, ‖M x‖ ≤ C)
    (v : Lp E 2 μ) : (mulOpLp μ M hM_meas hC hM_bd v : E → E) =ᵐ[μ] fun x ↦ M x (v x) :=
  MemLp.coeFn_toLp (memLp_mulOp hM_meas hM_bd v)

omit [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Probability-measure bound on row/column operator-norm integrals for `accFreeHessianOp`. -/
theorem lintegral_enorm_le_of_prob {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → (E →L[ℝ] E)} {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C) :
    ∫⁻ x, ‖f x‖ₑ ∂μ ≤ (C.toNNReal : ℝ≥0∞) := by
  calc ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ∫⁻ _, (C.toNNReal : ℝ≥0∞) ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        change ‖f x‖ₑ ≤ ENNReal.ofReal C; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hf x)
    _ = (C.toNNReal : ℝ≥0∞) := by simp

/-- Closed-form acceleration-free Hessian operator
`v ↦ (x ↦ ∫ y, K₂ x y (v y) ∂μ + K₁ x (v x))` on `Lp E 2 μ` (`prop:hessian`,
`background_wasserstein.tex:108`). -/
def accFreeHessianOp (μ : Measure E) [IsProbabilityMeasure μ]
    (K₁ : E → (E →L[ℝ] E)) (K₂ : E → E → (E →L[ℝ] E))
    (hK₁_meas : AEStronglyMeasurable K₁ μ)
    (hK₂_meas : AEStronglyMeasurable (uncurry K₂) (μ.prod μ))
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hK₁_bd : ∀ x, ‖K₁ x‖ ≤ C₁) (hK₂_bd : ∀ x y, ‖K₂ x y‖ ≤ C₂) :
    Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  integralOperatorLp K₂ 2 hK₂_meas
      (.of_forall fun x ↦ lintegral_enorm_le_of_prob (hK₂_bd x))
      (.of_forall fun y ↦ lintegral_enorm_le_of_prob fun x ↦ hK₂_bd x y) +
    mulOpLp μ K₁ hK₁_meas hC₁ (.of_forall hK₁_bd)

omit [BorelSpace E] in
/-- Pointwise a.e. action of `accFreeHessianOp`. -/
theorem coeFn_accFreeHessianOp {μ : Measure E} [IsProbabilityMeasure μ]
    {K₁ : E → (E →L[ℝ] E)} {K₂ : E → E → (E →L[ℝ] E)}
    (hK₁_meas : AEStronglyMeasurable K₁ μ)
    (hK₂_meas : AEStronglyMeasurable (uncurry K₂) (μ.prod μ))
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hK₁_bd : ∀ x, ‖K₁ x‖ ≤ C₁) (hK₂_bd : ∀ x y, ‖K₂ x y‖ ≤ C₂)
    (v : Lp E 2 μ) :
    (accFreeHessianOp μ K₁ K₂ hK₁_meas hK₂_meas hC₁ hK₁_bd hK₂_bd v : E → E) =ᵐ[μ]
      fun x ↦ ∫ y, K₂ x y (v y) ∂μ + K₁ x (v x) := by
  let I := integralOperatorLp K₂ 2 hK₂_meas
    (.of_forall fun x ↦ lintegral_enorm_le_of_prob (hK₂_bd x))
    (.of_forall fun y ↦ lintegral_enorm_le_of_prob fun x ↦ hK₂_bd x y)
  let M := mulOpLp μ K₁ hK₁_meas hC₁ (.of_forall hK₁_bd)
  filter_upwards [Lp.coeFn_add (I v) (M v), coeFn_integralOperatorLp (hK := hK₂_meas) v,
    coeFn_mulOpLp hK₁_meas hC₁ (.of_forall hK₁_bd) v] with x hadd hI hM
  dsimp only [accFreeHessianOp]; rw [add_apply, hadd, Pi.add_apply, hI, hM]

omit [BorelSpace E] in
/-- Inner product of `accFreeHessianOp` with `v` equals the pointwise integral. -/
theorem inner_accFreeHessianOp {μ : Measure E} [IsProbabilityMeasure μ]
    {K₁ : E → (E →L[ℝ] E)} {K₂ : E → E → (E →L[ℝ] E)}
    (hK₁_meas : AEStronglyMeasurable K₁ μ)
    (hK₂_meas : AEStronglyMeasurable (uncurry K₂) (μ.prod μ))
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hK₁_bd : ∀ x, ‖K₁ x‖ ≤ C₁) (hK₂_bd : ∀ x y, ‖K₂ x y‖ ≤ C₂)
    (v : Lp E 2 μ) :
    ⟪accFreeHessianOp μ K₁ K₂ hK₁_meas hK₂_meas hC₁ hK₁_bd hK₂_bd v, v⟫_ℝ =
      ∫ x, ⟪∫ y, K₂ x y (v y) ∂μ + K₁ x (v x), v x⟫_ℝ ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae
    ((coeFn_accFreeHessianOp hK₁_meas hK₂_meas hC₁ hK₁_bd hK₂_bd v).mono fun _ hx ↦ by
      dsimp; rw [hx])

/-- Coordinate change of the closed-form Hessian quadratic form under an invertible transport map
(`background_wasserstein.tex:123-137`). -/
theorem inner_accFreeHessianOp_transport {μ : WassersteinSpace 2 E}
    {S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} (e : E ≃ᵐ E)
    (he : (S : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] e)
    (K₁ : E → (E →L[ℝ] E)) (K₂ : E → E → (E →L[ℝ] E))
    (hK₁_meas : AEStronglyMeasurable
      (fun x ↦ K₁ (e x)) ((μ : ProbabilityMeasure E) : Measure E))
    (hK₂_meas : AEStronglyMeasurable
      (uncurry fun x y ↦ K₂ (e x) (e y))
      (((μ : ProbabilityMeasure E) : Measure E).prod ((μ : ProbabilityMeasure E) : Measure E)))
    (hK₁'_meas : AEStronglyMeasurable K₁
      ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E))
    (hK₂'_meas : AEStronglyMeasurable (uncurry K₂)
      (((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E).prod
        ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)))
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hK₁_bd : ∀ x, ‖K₁ x‖ ≤ C₁) (hK₂_bd : ∀ x y, ‖K₂ x y‖ ≤ C₂)
    (v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    ⟪accFreeHessianOp ((μ : ProbabilityMeasure E) : Measure E)
        (fun x ↦ K₁ (e x)) (fun x y ↦ K₂ (e x) (e y))
        hK₁_meas hK₂_meas hC₁ (fun _ ↦ hK₁_bd _) (fun _ _ ↦ hK₂_bd _ _) v, v⟫_ℝ =
      ⟪accFreeHessianOp ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)
        K₁ K₂ hK₁'_meas hK₂'_meas hC₁ hK₁_bd hK₂_bd (transportVelocity e he v),
        transportVelocity e he v⟫_ℝ := by
  have hmp := measurePreserving_equiv_pushforward e he
  have hv_ae : ∀ᵐ y ∂((μ : ProbabilityMeasure E) : Measure E),
      transportVelocity e he v (e y) = v y := by
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp (transportVelocity_ae_eq e he v)]
      with y hy
    simpa only [Function.comp_apply, e.symm_apply_apply] using hy
  rw [inner_accFreeHessianOp, inner_accFreeHessianOp, ← hmp.integral_comp']
  refine integral_congr_ae (hv_ae.mono fun x hx ↦ ?_)
  have hrow : ∫ y', K₂ (e x) y' (transportVelocity e he v y')
        ∂((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E) =
      ∫ y, K₂ (e x) (e y) (v y) ∂((μ : ProbabilityMeasure E) : Measure E) := by
    rw [← hmp.integral_comp']
    exact integral_congr_ae (hv_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  dsimp only; rw [hrow, hx]

/-- First derivative along `s ↦ F ((S + s • v)_# μ)` via `prop:frechet_derivative`
(`hasFDerivAt_pullbackReal`). -/
theorem hasDerivAt_pullbackReal_add_smul {F : WassersteinSpace 2 E → ℝ} {μ : WassersteinSpace 2 E}
    {G : WassersteinSpace 2 E → E → E}
    {S v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} {s : ℝ}
    {g : Lp E 2 ((pushforwardMeasure μ (S + s • v) : ProbabilityMeasure E) : Measure E)}
    (hg : HasTangentWassersteinGradAt (fun ν ↦ (F ν : EReal)) (pushforwardMeasure μ (S + s • v)) g)
    (hG : (g : E → E) =ᵐ[((pushforwardMeasure μ (S + s • v) : ProbabilityMeasure E) : Measure E)]
      G (pushforwardMeasure μ (S + s • v))) :
    HasDerivAt (fun r ↦ F (pushforwardMeasure μ (S + r • v)))
      (∫ x, ⟪G (pushforwardMeasure μ (S + s • v)) (S x + s • v x), v x⟫_ℝ
        ∂((μ : ProbabilityMeasure E) : Measure E)) s := by
  have hfd := (hasFDerivAt_pullbackReal hg).comp_hasDerivAt s (hasDerivAt_add_smul_pt S v s)
  simp only [Function.comp_def, pullbackReal_apply, innerSL_apply_apply] at hfd
  have hmp := (measurePreserving_mk_pushforward (S + s • v)).quasiMeasurePreserving
  have heq : ⟪compLp μ (S + s • v) g, v⟫_ℝ =
      ∫ x, ⟪G (pushforwardMeasure μ (S + s • v)) (S x + s • v x), v x⟫_ℝ
        ∂((μ : ProbabilityMeasure E) : Measure E) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [compLp_ae_eq μ (S + s • v) g, hmp.ae_eq_comp hG, add_smul_ae_eq S v s,
      (Lp.aestronglyMeasurable (S + s • v)).aemeasurable.ae_eq_mk] with x hc hg' ht hmk
    simp only [Function.comp_apply] at hg'; rw [hc, ht]; rw [← hmk, ht] at hg'; rw [hg']
  rwa [heq] at hfd

/-- **Closed-form Wasserstein Hessian** (`prop:hessian`, `background_wasserstein.tex:104-114`,
`proofs.tex:270-287`): differentiating the first-order formula under the integral sign via
`lemma:derivative_grad` and `hasDerivAt_integral_of_dominated_loc_of_deriv_le`. -/
theorem hasDerivAt_integral_inner_tG {μ : WassersteinSpace 2 E}
    {G : WassersteinSpace 2 E → E → E}
    {K₁ : WassersteinSpace 2 E → E → (E →L[ℝ] E)}
    {K₂ : WassersteinSpace 2 E → E → E → (E →L[ℝ] E)}
    {S v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} {t δ : ℝ} (hδ : 0 < δ)
    (hG_lp : ∀ s ∈ Metric.ball t δ,
      AEStronglyMeasurable (fun x ↦ G (pushforwardMeasure μ (S + s • v)) (S x + s • v x))
        ((μ : ProbabilityMeasure E) : Measure E))
    (hG_int : Integrable (fun x ↦ ⟪G (pushforwardMeasure μ (S + t • v)) (S x + t • v x), v x⟫_ℝ)
      ((μ : ProbabilityMeasure E) : Measure E))
    (hΦ_diff : ∀ᵐ x ∂((μ : ProbabilityMeasure E) : Measure E), ∀ s ∈ Metric.ball t δ,
      DifferentiableAt ℝ (fun p : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) × E ↦
        tG μ G p.1 p.2) (S + s • v, S x + s • v x))
    (hK₁_deriv : ∀ᵐ x ∂((μ : ProbabilityMeasure E) : Measure E), ∀ s ∈ Metric.ball t δ,
      HasFDerivAt (fun z ↦ G (pushforwardMeasure μ (S + s • v)) z)
        (K₁ (pushforwardMeasure μ (S + s • v)) (S x + s • v x)) (S x + s • v x))
    (hK₂_grad : ∀ᵐ x ∂((μ : ProbabilityMeasure E) : Measure E), ∀ s ∈ Metric.ball t δ, ∀ u : E,
      ∃ g : Lp E 2 ((pushforwardMeasure μ (S + s • v) : ProbabilityMeasure E) : Measure E),
        HasTangentWassersteinGradAt (fun ν ↦ (⟪G ν (S x + s • v x), u⟫_ℝ : EReal))
          (pushforwardMeasure μ (S + s • v)) g ∧
        (g : E → E) =ᵐ[((pushforwardMeasure μ (S + s • v) : ProbabilityMeasure E) : Measure E)]
          fun w ↦ (K₂ (pushforwardMeasure μ (S + s • v)) (S x + s • v x) w).adjoint u)
    (hK₁_meas : AEStronglyMeasurable
      (fun x ↦ K₁ (pushforwardMeasure μ (S + t • v)) (S x + t • v x))
      ((μ : ProbabilityMeasure E) : Measure E))
    (hK₂_meas : AEStronglyMeasurable
      (uncurry fun x y ↦
        K₂ (pushforwardMeasure μ (S + t • v)) (S x + t • v x) (S y + t • v y))
      (((μ : ProbabilityMeasure E) : Measure E).prod ((μ : ProbabilityMeasure E) : Measure E)))
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hK₁_bd : ∀ s ∈ Metric.ball t δ, ∀ z : E, ‖K₁ (pushforwardMeasure μ (S + s • v)) z‖ ≤ C₁)
    (hK₂_bd : ∀ s ∈ Metric.ball t δ, ∀ z w : E, ‖K₂ (pushforwardMeasure μ (S + s • v)) z w‖ ≤ C₂) :
    HasDerivAt
      (fun s ↦ ∫ x, ⟪G (pushforwardMeasure μ (S + s • v)) (S x + s • v x), v x⟫_ℝ
        ∂((μ : ProbabilityMeasure E) : Measure E))
      ⟪accFreeHessianOp ((μ : ProbabilityMeasure E) : Measure E)
        (fun x ↦ K₁ (pushforwardMeasure μ (S + t • v)) (S x + t • v x))
        (fun x y ↦ K₂ (pushforwardMeasure μ (S + t • v)) (S x + t • v x) (S y + t • v y))
        hK₁_meas hK₂_meas hC₁ (fun _ ↦ hK₁_bd t (Metric.mem_ball_self hδ) _)
        (fun _ _ ↦ hK₂_bd t (Metric.mem_ball_self hδ) _ _) v, v⟫_ℝ t := by
  let T : ℝ → Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) := fun s ↦ S + s • v
  let T_ev : ℝ → E → E := fun s x ↦ S x + s • v x
  let H := accFreeHessianOp ((μ : ProbabilityMeasure E) : Measure E)
    (fun x ↦ K₁ (pushforwardMeasure μ (T t)) (T_ev t x))
    (fun x y ↦ K₂ (pushforwardMeasure μ (T t)) (T_ev t x) (T_ev t y))
    hK₁_meas hK₂_meas hC₁ (fun _ ↦ hK₁_bd t (Metric.mem_ball_self hδ) _)
    (fun _ _ ↦ hK₂_bd t (Metric.mem_ball_self hδ) _ _)
  let F_int : ℝ → E → ℝ := fun s x ↦ ⟪G (pushforwardMeasure μ (T s)) (T_ev s x), v x⟫_ℝ
  let F'_int : ℝ → E → ℝ := fun s x ↦
    ⟪∫ y, K₂ (pushforwardMeasure μ (T s)) (T_ev s x) (T_ev s y) (v y)
        ∂((μ : ProbabilityMeasure E) : Measure E) +
      K₁ (pushforwardMeasure μ (T s)) (T_ev s x) (v x), v x⟫_ℝ
  let bound : E → ℝ := fun x ↦
    (C₂ * (∫ y, ‖v y‖ ∂((μ : ProbabilityMeasure E) : Measure E)) + C₁ * ‖v x‖) * ‖v x‖
  have hv_int : Integrable (fun y ↦ ‖v y‖) ((μ : ProbabilityMeasure E) : Measure E) :=
    ((Lp.memLp v).integrable one_le_two).norm
  have hbound_int : Integrable bound ((μ : ProbabilityMeasure E) : Measure E) :=
    (((hv_int.const_mul (C₂ * ∫ y, ‖v y‖ ∂((μ : ProbabilityMeasure E) : Measure E))).add
      ((l2_sq_norm_integrable v).const_mul C₁))).congr
      (.of_forall fun x ↦ by dsimp only [bound, Pi.add_apply]; ring)
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (F_int s) ((μ : ProbabilityMeasure E) : Measure E) := by
    filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    exact (hG_lp s hs).inner (Lp.aestronglyMeasurable v)
  have hF'_meas : AEStronglyMeasurable (F'_int t) ((μ : ProbabilityMeasure E) : Measure E) := by
    refine AEStronglyMeasurable.congr
      ((Lp.aestronglyMeasurable (H v)).inner (Lp.aestronglyMeasurable v)) ?_
    filter_upwards [coeFn_accFreeHessianOp hK₁_meas hK₂_meas hC₁
      (fun _ ↦ hK₁_bd t (Metric.mem_ball_self hδ) _)
      (fun _ _ ↦ hK₂_bd t (Metric.mem_ball_self hδ) _ _) v] with x hx
    dsimp only [F'_int]; rw [hx]
  have hdiff : ∀ᵐ x ∂((μ : ProbabilityMeasure E) : Measure E),
      ∀ s ∈ Metric.ball t δ, HasDerivAt (F_int · x) (F'_int s x) s := by
    filter_upwards [hΦ_diff, hK₁_deriv, hK₂_grad] with x hxΦ hxK₁ hxK₂ s hs
    have hG_deriv := hasDerivAt_tG_comp (G := G) (T_ev := T_ev) (hasDerivAt_add_smul_pt S v s)
      (add_smul_ae_eq S v s) (hasDerivAt_add_smul_pt (S x) (v x) s)
      (hxΦ s hs) (hxK₁ s hs) (hxK₂ s hs)
    have hc : HasDerivAt (F_int · x) (⟪v x,
        ∫ y, K₂ (pushforwardMeasure μ (T s)) (T_ev s x) (T_ev s y) (v y)
            ∂((μ : ProbabilityMeasure E) : Measure E) +
          K₁ (pushforwardMeasure μ (T s)) (T_ev s x) (v x)⟫_ℝ) s :=
      ((innerSL ℝ (v x)).hasFDerivAt.comp_hasDerivAt s hG_deriv).congr_of_eventuallyEq
        (.of_forall fun r ↦ by
          simp only [Function.comp_def, innerSL_apply_apply]; exact real_inner_comm _ _)
    exact hc.congr_deriv (real_inner_comm _ _)
  have hbound : ∀ᵐ x ∂((μ : ProbabilityMeasure E) : Measure E),
      ∀ s ∈ Metric.ball t δ, ‖F'_int s x‖ ≤ bound x := by
    refine .of_forall fun x s hs ↦ ?_
    have hint_K₂ : ‖∫ y, K₂ (pushforwardMeasure μ (T s)) (T_ev s x) (T_ev s y) (v y)
        ∂((μ : ProbabilityMeasure E) : Measure E)‖ ≤
        C₂ * ∫ y, ‖v y‖ ∂((μ : ProbabilityMeasure E) : Measure E) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      exact integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hv_int.const_mul C₂)
        (.of_forall fun y ↦ (ContinuousLinearMap.le_opNorm _ (v y)).trans
          (mul_le_mul_of_nonneg_right (hK₂_bd s hs _ _) (norm_nonneg _)))
    have hnorm_op :
        ‖∫ y, K₂ (pushforwardMeasure μ (T s)) (T_ev s x) (T_ev s y) (v y)
            ∂((μ : ProbabilityMeasure E) : Measure E) +
          K₁ (pushforwardMeasure μ (T s)) (T_ev s x) (v x)‖ ≤
          C₂ * ∫ y, ‖v y‖ ∂((μ : ProbabilityMeasure E) : Measure E) + C₁ * ‖v x‖ :=
      (norm_add_le _ _).trans (add_le_add hint_K₂ ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hK₁_bd s hs _) (norm_nonneg _))))
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg _))
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hδ)
    hF_meas hG_int hF'_meas hbound hbound_int hdiff).2
  rwa [← inner_accFreeHessianOp hK₁_meas hK₂_meas hC₁
    (fun _ ↦ hK₁_bd t (Metric.mem_ball_self hδ) _)
    (fun _ _ ↦ hK₂_bd t (Metric.mem_ball_self hδ) _ _) v] at hres

/-- `HasAccFreeHessianAt` consequence of `prop:hessian`, combining
`hasDerivAt_pullbackReal_add_smul` and `hasDerivAt_integral_inner_tG`. -/
theorem hasAccFreeHessianAt_of_closedForm {F : WassersteinSpace 2 E → ℝ} {μ : WassersteinSpace 2 E}
    {G : WassersteinSpace 2 E → E → E}
    {K₁ : WassersteinSpace 2 E → E → (E →L[ℝ] E)}
    {K₂ : WassersteinSpace 2 E → E → E → (E →L[ℝ] E)}
    {S v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)} {t δ : ℝ} (hδ : 0 < δ)
    (h_grad : ∀ s ∈ Metric.ball t δ,
      ∃ g_s : Lp E 2 ((pushforwardMeasure μ (S + s • v) : ProbabilityMeasure E) : Measure E),
        HasTangentWassersteinGradAt (fun ν ↦ (F ν : EReal)) (pushforwardMeasure μ (S + s • v)) g_s ∧
        (g_s : E → E) =ᵐ[((pushforwardMeasure μ (S + s • v) : ProbabilityMeasure E) : Measure E)]
          G (pushforwardMeasure μ (S + s • v)))
    (hΦ_diff : ∀ᵐ x ∂((μ : ProbabilityMeasure E) : Measure E), ∀ s ∈ Metric.ball t δ,
      DifferentiableAt ℝ (fun p : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) × E ↦
        tG μ G p.1 p.2) (S + s • v, S x + s • v x))
    (hK₁_deriv : ∀ᵐ x ∂((μ : ProbabilityMeasure E) : Measure E), ∀ s ∈ Metric.ball t δ,
      HasFDerivAt (fun z ↦ G (pushforwardMeasure μ (S + s • v)) z)
        (K₁ (pushforwardMeasure μ (S + s • v)) (S x + s • v x)) (S x + s • v x))
    (hK₂_grad : ∀ᵐ x ∂((μ : ProbabilityMeasure E) : Measure E), ∀ s ∈ Metric.ball t δ, ∀ u : E,
      ∃ g : Lp E 2 ((pushforwardMeasure μ (S + s • v) : ProbabilityMeasure E) : Measure E),
        HasTangentWassersteinGradAt (fun ν ↦ (⟪G ν (S x + s • v x), u⟫_ℝ : EReal))
          (pushforwardMeasure μ (S + s • v)) g ∧
        (g : E → E) =ᵐ[((pushforwardMeasure μ (S + s • v) : ProbabilityMeasure E) : Measure E)]
          fun w ↦ (K₂ (pushforwardMeasure μ (S + s • v)) (S x + s • v x) w).adjoint u)
    (hK₁_meas : AEStronglyMeasurable
      (fun x ↦ K₁ (pushforwardMeasure μ (S + t • v)) (S x + t • v x))
      ((μ : ProbabilityMeasure E) : Measure E))
    (hK₂_meas : AEStronglyMeasurable
      (uncurry fun x y ↦
        K₂ (pushforwardMeasure μ (S + t • v)) (S x + t • v x) (S y + t • v y))
      (((μ : ProbabilityMeasure E) : Measure E).prod ((μ : ProbabilityMeasure E) : Measure E)))
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hK₁_bd : ∀ s ∈ Metric.ball t δ, ∀ z : E, ‖K₁ (pushforwardMeasure μ (S + s • v)) z‖ ≤ C₁)
    (hK₂_bd : ∀ s ∈ Metric.ball t δ, ∀ z w : E, ‖K₂ (pushforwardMeasure μ (S + s • v)) z w‖ ≤ C₂) :
    HasAccFreeHessianAt F μ S v t
      (accFreeHessianOp ((μ : ProbabilityMeasure E) : Measure E)
        (fun x ↦ K₁ (pushforwardMeasure μ (S + t • v)) (S x + t • v x))
        (fun x y ↦ K₂ (pushforwardMeasure μ (S + t • v)) (S x + t • v x) (S y + t • v y))
        hK₁_meas hK₂_meas hC₁ (fun _ ↦ hK₁_bd t (Metric.mem_ball_self hδ) _)
        (fun _ _ ↦ hK₂_bd t (Metric.mem_ball_self hδ) _ _)) := by
  have hG_ae (s : ℝ) (hs : s ∈ Metric.ball t δ) :
      ∃ g_s : Lp E 2 ((pushforwardMeasure μ (S + s • v) : ProbabilityMeasure E) : Measure E),
        (compLp μ (S + s • v) g_s : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)]
          fun x ↦ G (pushforwardMeasure μ (S + s • v)) (S x + s • v x) := by
    obtain ⟨g_s, _, hg_ae⟩ := h_grad s hs
    have hmp := (measurePreserving_mk_pushforward (S + s • v)).quasiMeasurePreserving
    refine ⟨g_s, ?_⟩
    filter_upwards [compLp_ae_eq μ (S + s • v) g_s, hmp.ae_eq_comp hg_ae, add_smul_ae_eq S v s,
      (Lp.aestronglyMeasurable (S + s • v)).aemeasurable.ae_eq_mk] with x hc hg' ht hmk
    simp only [Function.comp_apply] at hg'; rw [hc, ht]; rw [← hmk, ht] at hg'; exact hg'
  have hG_lp (s : ℝ) (hs : s ∈ Metric.ball t δ) :
      AEStronglyMeasurable (fun x ↦ G (pushforwardMeasure μ (S + s • v)) (S x + s • v x))
        ((μ : ProbabilityMeasure E) : Measure E) :=
    let ⟨g_s, hgs⟩ := hG_ae s hs; (Lp.aestronglyMeasurable (compLp μ (S + s • v) g_s)).congr hgs
  have hG_int : Integrable (fun x ↦ ⟪G (pushforwardMeasure μ (S + t • v)) (S x + t • v x), v x⟫_ℝ)
      ((μ : ProbabilityMeasure E) : Measure E) :=
    let ⟨g_t, hgt⟩ := hG_ae t (Metric.mem_ball_self hδ)
    (MeasureTheory.L2.integrable_inner (compLp μ (S + t • v) g_t) v).congr
      (hgt.mono fun _ hx ↦ by dsimp; rw [hx])
  refine ⟨fun s ↦ ∫ x, ⟪G (pushforwardMeasure μ (S + s • v)) (S x + s • v x), v x⟫_ℝ
      ∂((μ : ProbabilityMeasure E) : Measure E), ?_, ?_⟩
  · filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    obtain ⟨g_s, hg_grad, hg_ae⟩ := h_grad s hs
    exact hasDerivAt_pullbackReal_add_smul hg_grad hg_ae
  · exact hasDerivAt_integral_inner_tG hδ hG_lp hG_int hΦ_diff hK₁_deriv hK₂_grad
      hK₁_meas hK₂_meas hC₁ hK₁_bd hK₂_bd

end ClosedFormHessian

end Papers.arxiv_2406_08938
