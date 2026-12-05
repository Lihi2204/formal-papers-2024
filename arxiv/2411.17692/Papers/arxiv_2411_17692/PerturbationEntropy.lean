module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinhao Fan, Shreesh P Mysore, "Quantifying
   information stored in synaptic connections rather than in firing activities of neural
   networks", arXiv:2411.17692 (v1), https://arxiv.org/abs/2411.17692v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic

/-!
# Density Perturbation and Differential Entropy Stability (Propositions S2 and S3)

Formalizes Propositions S2 and S3 of `arXiv:2411.17692v1` (`manuscript.tex` Section 4.6 and
`supplementary.pdf` pp. 3–7, Eqs. 10–28, included via `\includepdf` at `manuscript.tex:941`) on
`EuclideanSpace ℝ η` under standard Lean axioms. Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2411_17692

open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
  TauCeti.Probability Topology
open scoped ENNReal NNReal RealInnerProductSpace

local notation "Euc" => EuclideanSpace ℝ
local notation "gPDF" => multivariateGaussianPDFReal

private lemma fderiv_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E → ℝ}
    (hd : Differentiable ℝ (Function.uncurry f)) (x y : E) : fderiv ℝ (fun u ↦ f u y) x =
      (fderiv ℝ (Function.uncurry f) (x, y)).comp (ContinuousLinearMap.inl ℝ E E) :=
  (hd.differentiableAt.hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).fderiv

section PropS2
variable {η : Type*} [Fintype η]

/-- Shear-marginalized Lebesgue density `z ↦ ∫ y, jointPDF (z - δ • y) y` of `T_FW + δ • F`. -/
noncomputable def perturbedDensity (jointPDF : EuclideanSpace ℝ η → EuclideanSpace ℝ η → ℝ)
    (δ : ℝ) (z : EuclideanSpace ℝ η) : ℝ := ∫ y, jointPDF (z - δ • y) y

/-- Definitional unfolding of `perturbedDensity`. -/
theorem perturbedDensity_def (jointPDF : EuclideanSpace ℝ η → EuclideanSpace ℝ η → ℝ) (δ : ℝ)
    (z : EuclideanSpace ℝ η) : perturbedDensity jointPDF δ z = ∫ y, jointPDF (z - δ • y) y := rfl

/-- At `δ = 0`, `perturbedDensity` reduces to the marginal density `z ↦ ∫ y, jointPDF z y`. -/
@[simp, grind =] theorem perturbedDensity_zero
    (jointPDF : EuclideanSpace ℝ η → EuclideanSpace ℝ η → ℝ) (z : EuclideanSpace ℝ η) :
    perturbedDensity jointPDF 0 z = ∫ y, jointPDF z y := by simp [perturbedDensity_def]

private noncomputable def shearEquiv (δ : ℝ) : (Euc η × Euc η) ≃ᵐ (Euc η × Euc η) :=
  Homeomorph.toMeasurableEquiv
    { toFun := fun p ↦ (p.1 + δ • p.2, p.2)
      invFun := fun q ↦ (q.1 - δ • q.2, q.2)
      left_inv := fun p ↦ by simp
      right_inv := fun q ↦ by simp
      continuous_toFun := (continuous_fst.add (continuous_snd.const_smul δ)).prodMk continuous_snd
      continuous_invFun :=
        (continuous_fst.sub (continuous_snd.const_smul δ)).prodMk continuous_snd }

@[simp] private lemma shearEquiv_apply (δ : ℝ) (p : Euc η × Euc η) :
    shearEquiv δ p = (p.1 + δ • p.2, p.2) := rfl

private lemma mp_shear (δ : ℝ) :
    MeasurePreserving (shearEquiv (η := η) δ) (volume.prod volume) (volume.prod volume) where
  measurable := (shearEquiv δ).measurable
  map_eq := Measure.ext fun s hs ↦ by
    rw [Measure.map_apply (shearEquiv δ).measurable hs,
      Measure.prod_apply_symm (hs.preimage (shearEquiv δ).measurable), Measure.prod_apply_symm hs]
    exact lintegral_congr fun y ↦ by rw [show (fun x ↦ (x, y)) ⁻¹' (shearEquiv δ ⁻¹' s) =
      (fun x ↦ x + δ • y) ⁻¹' ((fun x ↦ (x, y)) ⁻¹' s) by ext x; simp, measure_preimage_add_right]

private lemma int_shear (δ : ℝ) {f : Euc η → Euc η → ℝ}
    (hi : Integrable (Function.uncurry f) (volume.prod volume)) :
    Integrable (fun p : Euc η × Euc η ↦ f (p.1 - δ • p.2) p.2) (volume.prod volume) :=
  (((mp_shear (η := η) (-δ)).integrable_comp_emb (shearEquiv (-δ)).measurableEmbedding).mpr
    hi).congr (ae_of_all _ fun p ↦ by simp [Function.uncurry, sub_eq_add_neg])

/-- Exact pushforward density law for `T_FW + δ • F` from the joint Lebesgue density. -/
theorem map_add_smul_eq_withDensity_perturbedDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T_FW F : Ω → EuclideanSpace ℝ η} (hT : AEMeasurable T_FW P)
    (hF : AEMeasurable F P) {f : EuclideanSpace ℝ η → EuclideanSpace ℝ η → ℝ}
    (hnn : ∀ x y, 0 ≤ f x y) (hi : Integrable (Function.uncurry f) (volume.prod volume))
    (hlaw : P.map (fun ω ↦ (T_FW ω, F ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (f p.1 p.2))) (δ : ℝ) :
    P.map (fun ω ↦ T_FW ω + δ • F ω) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (perturbedDensity f δ z)) := by
  refine Measure.ext fun t ht ↦ ?_
  have hs := (ht.preimage measurable_fst).preimage (shearEquiv δ).measurable
  have haem : AEMeasurable (fun ω ↦ T_FW ω + δ • F ω) P := hT.add (hF.const_smul δ)
  rw [Measure.map_apply_of_aemeasurable haem ht, show (fun ω ↦ T_FW ω + δ • F ω) ⁻¹' t =
      (fun ω ↦ (T_FW ω, F ω)) ⁻¹' (shearEquiv δ ⁻¹' (Prod.fst ⁻¹' t)) by ext ω; simp,
    ← Measure.map_apply_of_aemeasurable (hT.prodMk hF) hs, hlaw, withDensity_apply _ hs,
    withDensity_apply _ ht, ← lintegral_indicator hs, ← lintegral_indicator ht]
  set q : Euc η × Euc η → ℝ := fun r ↦ f (r.1 - δ • r.2) r.2; have hq := int_shear δ hi
  have hqp : Integrable (perturbedDensity f δ) volume := hq.integral_prod_left
  have h1 : (shearEquiv δ ⁻¹' (Prod.fst ⁻¹' t)).indicator (fun p ↦ ENNReal.ofReal (f p.1 p.2)) =
      fun p ↦ ENNReal.ofReal ((Prod.fst ⁻¹' t).indicator q (shearEquiv δ p)) := by
    ext p; by_cases hp : p.1 + δ • p.2 ∈ t <;> simp [q, hp]
  rw [h1, (mp_shear δ).lintegral_comp_emb (shearEquiv δ).measurableEmbedding
      (fun r ↦ ENNReal.ofReal ((Prod.fst ⁻¹' t).indicator q r)),
    show t.indicator (fun z ↦ ENNReal.ofReal (perturbedDensity f δ z)) =
      fun z ↦ ENNReal.ofReal (t.indicator (perturbedDensity f δ) z) by
      ext z; by_cases hz : z ∈ t <;> simp [hz],
    ← ofReal_integral_eq_lintegral_ofReal (hq.indicator (ht.preimage measurable_fst))
      (ae_of_all _ fun r ↦ indicator_nonneg (fun _ _ ↦ hnn _ _) r),
    ← ofReal_integral_eq_lintegral_ofReal (hqp.indicator ht)
      (ae_of_all _ fun z ↦ indicator_nonneg (fun _ _ ↦ integral_nonneg fun y ↦ hnn _ y) z),
    integral_prod _ (hq.indicator (ht.preimage measurable_fst))]
  congr 1; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ t <;> simp [hz, perturbedDensity_def]

/-- Probability-density property of `perturbedDensity f δ` on a probability space. -/
theorem isProbabilityDensity_perturbedDensity_of_map_eq_withDensity {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T_FW F : Ω → EuclideanSpace ℝ η}
    (hT : AEMeasurable T_FW P) (hF : AEMeasurable F P)
    {f : EuclideanSpace ℝ η → EuclideanSpace ℝ η → ℝ} (hnn : ∀ x y, 0 ≤ f x y)
    (hi : Integrable (Function.uncurry f) (volume.prod volume))
    (hlaw : P.map (fun ω ↦ (T_FW ω, F ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (f p.1 p.2))) (δ : ℝ) :
    IsProbabilityDensity (perturbedDensity f δ) := by
  have haem : AEMeasurable (fun ω ↦ T_FW ω + δ • F ω) P := hT.add (hF.const_smul δ)
  have huniv : P.map (fun ω ↦ T_FW ω + δ • F ω) univ = 1 := by
    rw [Measure.map_apply_of_aemeasurable haem MeasurableSet.univ, preimage_univ, measure_univ]
  have hnn' : ∀ z, 0 ≤ perturbedDensity f δ z := fun z ↦ integral_nonneg fun y ↦ hnn _ y
  have hi' : Integrable (perturbedDensity f δ) volume := (int_shear δ hi).integral_prod_left
  rw [map_add_smul_eq_withDensity_perturbedDensity hT hF hnn hi hlaw δ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hnn')] at huniv
  have h1 := congrArg ENNReal.toReal huniv
  rw [ENNReal.toReal_ofReal (integral_nonneg hnn'), ENNReal.toReal_one] at h1
  exact ⟨hnn', hi', h1⟩

/-- Integrability of `perturbedDensity f δ - perturbedDensity f 0`. -/
theorem integrable_perturbedDensity_sub {f : EuclideanSpace ℝ η → EuclideanSpace ℝ η → ℝ}
    (hi : Integrable (Function.uncurry f) (volume.prod volume)) (δ : ℝ) :
    Integrable (fun z ↦ perturbedDensity f δ z - perturbedDensity f 0 z) volume :=
  (int_shear δ hi).integral_prod_left.sub (int_shear 0 hi).integral_prod_left

/-- Global $L^1$ $O(\delta)$ remainder bound for `perturbedDensity` for a $C^1$ joint density. -/
theorem integral_abs_perturbedDensity_sub_le {f : EuclideanSpace ℝ η → EuclideanSpace ℝ η → ℝ}
    (h_cd : ContDiff ℝ 1 (Function.uncurry f))
    (hi : Integrable (Function.uncurry f) (volume.prod volume))
    (h_grad : Integrable (fun p : EuclideanSpace ℝ η × EuclideanSpace ℝ η ↦
      ‖p.2‖ * ‖fderiv ℝ (fun x ↦ f x p.2) p.1‖) (volume.prod volume)) (δ : ℝ) :
    ∫ z, |perturbedDensity f δ z - perturbedDensity f 0 z| ≤
      |δ| * ∫ p : EuclideanSpace ℝ η × EuclideanSpace ℝ η,
        ‖p.2‖ * ‖fderiv ℝ (fun x ↦ f x p.2) p.1‖ ∂(volume.prod volume) := by
  have h_diff := h_cd.differentiable one_ne_zero
  have hfd : Continuous fun p : Euc η × Euc η ↦ fderiv ℝ (fun x ↦ f x p.2) p.1 := by
    simp_rw [fun p : Euc η × Euc η ↦ fderiv_fst h_diff p.1 p.2]
    exact (h_cd.continuous_fderiv one_ne_zero).clm_comp continuous_const
  set G : Euc η × Euc η → ℝ := fun p ↦ ‖p.2‖ * ‖fderiv ℝ (fun x ↦ f x p.2) p.1‖
  set μI : Measure ℝ := volume.restrict (Ioc 0 1)
  let _ : IsFiniteMeasure μI := ⟨by simp [μI, volume_Ioc]⟩
  set H : ℝ × (Euc η × Euc η) → ℝ := fun q ↦ |δ| * G (q.2.1 - (q.1 * δ) • q.2.2, q.2.2)
  have hHc : Continuous H := continuous_const.mul ((continuous_snd.norm.mul hfd.norm).comp
    (by fun_prop : Continuous fun q : ℝ × (Euc η × Euc η) ↦ (q.2.1 - (q.1 * δ) • q.2.2, q.2.2)))
  let mp (t : ℝ) := mp_shear (η := η) (-(t * δ))
  let me (t : ℝ) := (shearEquiv (η := η) (-(t * δ))).measurableEmbedding
  have hHt : ∀ t : ℝ, ∫ p, H (t, p) ∂(volume.prod volume) =
      |δ| * ∫ p, G p ∂(volume.prod volume) := fun t ↦ by
    dsimp only [H]; rw [integral_const_mul]
    exact congrArg _ (by simpa [G, sub_eq_add_neg] using (mp t).integral_comp (me t) G)
  have hHi : Integrable H (μI.prod (volume.prod volume)) := by
    refine (integrable_prod_iff hHc.aestronglyMeasurable).mpr ⟨ae_of_all _ fun t ↦
      (((mp t).integrable_comp_emb (me t)).mpr (h_grad.const_mul |δ|)).congr
        (ae_of_all _ fun p ↦ by simp [H, G, sub_eq_add_neg]), ?_⟩
    rw [show (fun t ↦ ∫ p, ‖H (t, p)‖ ∂(volume.prod volume)) = fun _ ↦
      |δ| * ∫ p, G p ∂(volume.prod volume) from funext fun t ↦ (integral_congr_ae (ae_of_all _
        fun _ ↦ norm_of_nonneg (by dsimp [H, G]; positivity))).trans (hHt t)]
    exact integrable_const _
  have hsδ := int_shear δ hi
  set d : Euc η × Euc η → ℝ := fun p ↦ f (p.1 - δ • p.2) p.2 - f p.1 p.2
  have hdi : Integrable d (volume.prod volume) := hsδ.sub hi
  have h_pt : ∀ p, |d p| ≤ ∫ t, H (t, p) ∂μI := fun ⟨z, y⟩ ↦ by
    set φ' : ℝ → ℝ := fun t ↦ fderiv ℝ (fun x ↦ f x y) (z - (t * δ) • y) (-(δ • y))
    have hφc : Continuous φ' := (hfd.comp
      (by fun_prop : Continuous fun t : ℝ ↦ (z - (t * δ) • y, y))).clm_apply continuous_const
    have hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (z - (s * δ) • y) y) (φ' t) t := fun t ↦
      (h_diff.comp (differentiable_id.prodMk (differentiable_const y))
        ).differentiableAt.hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).mul_const δ).smul_const y |>.const_sub z)
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hder t)
      (hφc.intervalIntegrable 0 1)
    have hH_zy : IntervalIntegrable (fun t ↦ H (t, (z, y))) volume 0 1 :=
      (hHc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
    simp only [one_mul, zero_mul, zero_smul, sub_zero] at h_ftc; dsimp only [d]; rw [← h_ftc]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      ((intervalIntegral.integral_mono_on zero_le_one (hφc.abs.intervalIntegrable 0 1) hH_zy
        fun t _ ↦ ?_).trans_eq (intervalIntegral.integral_of_le zero_le_one))
    rw [← norm_eq_abs]; refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
    dsimp only [H, G]; rw [norm_neg, norm_smul, norm_eq_abs]; ring
  calc ∫ z, |perturbedDensity f δ z - perturbedDensity f 0 z|
      ≤ ∫ z, ∫ y, |d (z, y)| := integral_mono_ae (integrable_perturbedDensity_sub hi δ).abs
        hdi.abs.integral_prod_left (by
          filter_upwards [(integrable_prod_iff hsδ.aestronglyMeasurable).mp hsδ |>.1,
            (integrable_prod_iff hi.aestronglyMeasurable).mp hi |>.1] with z hzδ hz0
          have hz0' : Integrable (fun y ↦ f z y) volume := hz0
          rw [perturbedDensity_def, perturbedDensity_zero, ← integral_sub hzδ hz0']
          exact abs_integral_le_integral_abs)
    _ = ∫ p, |d p| ∂(volume.prod volume) := (integral_prod _ hdi.abs).symm
    _ ≤ ∫ p, (∫ t, H (t, p) ∂μI) ∂(volume.prod volume) :=
        integral_mono hdi.abs hHi.integral_prod_right h_pt
    _ = |δ| * ∫ p, G p ∂(volume.prod volume) := by
        rw [← integral_prod_symm H hHi, integral_prod H hHi]; simp_rw [hHt]; simp [μI]

/-- Conditional perturbation flux vector `z ↦ ∫ y, jointPDF z y • y`. -/
noncomputable def conditionalFlux (jointPDF : EuclideanSpace ℝ η → EuclideanSpace ℝ η → ℝ)
    (z : EuclideanSpace ℝ η) : EuclideanSpace ℝ η := ∫ y, jointPDF z y • y

/-- Definitional unfolding of `conditionalFlux`. -/
theorem conditionalFlux_def (jointPDF : EuclideanSpace ℝ η → EuclideanSpace ℝ η → ℝ)
    (z : EuclideanSpace ℝ η) : conditionalFlux jointPDF z = ∫ y, jointPDF z y • y := rfl

end PropS2

section PropS2Div
variable {η : Type*} [Fintype η] [DecidableEq η]

/-- Spatial divergence `∇_z · (∫ y, jointPDF z y • y)` of `conditionalFlux`. -/
noncomputable def divConditionalFlux (jointPDF : EuclideanSpace ℝ η → EuclideanSpace ℝ η → ℝ)
    (z : EuclideanSpace ℝ η) : ℝ :=
  ∑ i : η, fderiv ℝ (fun u ↦ conditionalFlux jointPDF u i) z (EuclideanSpace.single i 1)

/-- Definitional unfolding of `divConditionalFlux`. -/
theorem divConditionalFlux_def (jointPDF : EuclideanSpace ℝ η → EuclideanSpace ℝ η → ℝ)
    (z : EuclideanSpace ℝ η) : divConditionalFlux jointPDF z =
      ∑ i : η, fderiv ℝ (fun u ↦ conditionalFlux jointPDF u i) z
        (EuclideanSpace.single i 1) := rfl

/-- Pointwise first-order divergence expansion of `perturbedDensity` with quadratic remainder. -/
theorem abs_perturbedDensity_sub_firstOrder_le {f : EuclideanSpace ℝ η → EuclideanSpace ℝ η → ℝ}
    (h_cd : ContDiff ℝ 2 (Function.uncurry f)) {G₁ G₂ : EuclideanSpace ℝ η → ℝ}
    (hG₁ : ∀ x y, ‖fderiv ℝ (fun u ↦ f u y) x‖ ≤ G₁ y)
    (hG₂ : ∀ x y, ‖fderiv ℝ (fderiv ℝ (fun u ↦ f u y)) x‖ ≤ G₂ y)
    (hG₁i : Integrable (fun y ↦ ‖y‖ * G₁ y) volume)
    (hG₂i : Integrable (fun y ↦ ‖y‖ ^ 2 * G₂ y) volume)
    {z : EuclideanSpace ℝ η} (hzi : Integrable (fun y ↦ f z y) volume)
    (hfli : Integrable (fun y ↦ f z y • y) volume) (δ : ℝ) :
    |perturbedDensity f δ z - (perturbedDensity f 0 z - δ * divConditionalFlux f z)| ≤
      (δ ^ 2 / 2) * ∫ y, ‖y‖ ^ 2 * G₂ y := by
  have h_cd1 : ContDiff ℝ 1 (Function.uncurry f) := h_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have hx_cd : ∀ y, ContDiff ℝ ((1 : ℕ∞) + 1) (fun u ↦ f u y) := fun y ↦
    h_cd.comp (contDiff_id.prodMk contDiff_const)
  have hx_diff : ∀ y, Differentiable ℝ (fun u ↦ f u y) := fun y ↦
    (contDiff_succ_iff_fderiv.mp (hx_cd y)).1
  have hx_fd : ∀ y, Differentiable ℝ (fderiv ℝ (fun u ↦ f u y)) := fun y ↦
    (contDiff_succ_iff_fderiv.mp (hx_cd y)).2.2.differentiable one_ne_zero
  have hzδ : Integrable (fun y ↦ f (z - δ • y) y) volume := by
    have hc : Continuous fun y ↦ f (z - δ • y) y - f z y :=
      (h_cd.continuous.comp ((continuous_const.sub (continuous_id.const_smul δ)).prodMk
        continuous_id)).sub (h_cd.continuous.comp (continuous_const.prodMk continuous_id))
    refine (((hG₁i.const_mul |δ|).mono' hc.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)).add
      hzi).congr (ae_of_all _ fun _ ↦ sub_add_cancel _ _)
    exact (Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x _ ↦ hx_diff y x)
      (fun x _ ↦ hG₁ x y) convex_univ (mem_univ z) (mem_univ (z - δ • y))).trans_eq
      (by simp only [sub_sub_cancel_left, norm_neg, norm_smul, norm_eq_abs]; ring)
  have hfd_c : Continuous fun y ↦ fderiv ℝ (fun u ↦ f u y) z := by
    simp_rw [fun y ↦ fderiv_fst (h_cd1.differentiable one_ne_zero) z y]
    exact ((h_cd1.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  set F' : Euc η → Euc η → (Euc η →L[ℝ] Euc η) :=
    fun u y ↦ (fderiv ℝ (fun x ↦ f x y) u).smulRight y
  have hF'_c : Continuous (F' z) :=
    ((ContinuousLinearMap.smulRightL ℝ _ _).continuous.comp hfd_c).clm_apply continuous_id
  have hF'_bd : ∀ u y, ‖F' u y‖ ≤ ‖y‖ * G₁ y := fun u y ↦ by
    rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm]
    exact mul_le_mul_of_nonneg_left (hG₁ u y) (norm_nonneg y)
  have hFD : HasFDerivAt (conditionalFlux f) (∫ y, F' z y) z :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le univ_mem
      (Eventually.of_forall fun u ↦ ((h_cd.continuous.comp
        (continuous_const.prodMk continuous_id)).smul continuous_id).aestronglyMeasurable)
      hfli hF'_c.aestronglyMeasurable (ae_of_all _ fun y u _ ↦ hF'_bd u y) hG₁i
      (ae_of_all _ fun y u _ ↦ (hx_diff y u).hasFDerivAt.smul_const y)
  have hF'i : Integrable (F' z) volume :=
    hG₁i.mono' hF'_c.aestronglyMeasurable (ae_of_all _ (hF'_bd z))
  let pr (i : η) : Euc η →L[ℝ] ℝ := EuclideanSpace.proj i
  let trL : (Euc η →L[ℝ] Euc η) →L[ℝ] ℝ :=
    ∑ i : η, (pr i).comp (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i (1 : ℝ)))
  have htr : ∀ y, trL (F' z y) = fderiv ℝ (fun u ↦ f u y) z y := fun y ↦ by
    dsimp only [trL, pr, F']; rw [sum_apply, congrArg (fderiv ℝ (fun u ↦ f u y) z)
      (show y = ∑ i : η, y i • EuclideanSpace.single i (1 : ℝ) by ext j; simp [Pi.single_apply]),
      map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [map_smul, smul_eq_mul, mul_comm]
  have hdiv : divConditionalFlux f z = ∫ y, fderiv ℝ (fun u ↦ f u y) z y := by
    rw [show divConditionalFlux f z = trL (∫ y, F' z y) by
      rw [divConditionalFlux_def]; dsimp only [trL]; rw [sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (fun u ↦ conditionalFlux f u i) = pr i ∘ conditionalFlux f from rfl,
        ((pr i).hasFDerivAt.comp z hFD).fderiv]; rfl, ← trL.integral_comp_comm hF'i]
    exact integral_congr_ae (ae_of_all _ htr)
  have htay : ∀ y, |(f (z - δ • y) y - f z y) + δ * fderiv ℝ (fun u ↦ f u y) z y| ≤
      (δ ^ 2 / 2) * (‖y‖ ^ 2 * G₂ y) := fun y ↦ by
    set φ' : ℝ → ℝ := fun t ↦ fderiv ℝ (fun u ↦ f u y) (z - (t * δ) • y) (-(δ • y))
    set g : ℝ → ℝ := fun t ↦ (f (z - (t * δ) • y) y - f z y) - t * φ' 0
    set C := δ ^ 2 * (‖y‖ ^ 2 * G₂ y)
    have hg' : ∀ t : ℝ, HasDerivAt g (φ' t - φ' 0) t := fun t ↦
      (((hx_diff y _).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).mul_const δ).smul_const y |>.const_sub z)).sub_const _
        ).sub (((hasDerivAt_id t).mul_const (φ' 0)).congr_deriv (one_mul _))
    have hbd := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := (0 : ℝ)) (b := 1)
      (fun t _ ↦ (hg' t).continuousAt.continuousWithinAt) (fun t _ ↦ (hg' t).hasDerivWithinAt)
      (B := fun t ↦ t ^ 2 / 2 * C) (B' := fun t ↦ t * C) (by simp [g])
      (fun t ↦ (((hasDerivAt_pow 2 t).div_const 2).mul_const C).congr_deriv (by push_cast; ring))
      (fun t ht ↦ by
        have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x _ ↦ hx_fd y x)
          (fun x _ ↦ hG₂ x y) convex_univ (mem_univ z) (mem_univ (z - (t * δ) • y))
        rw [show φ' t - φ' 0 = (fderiv ℝ (fun u ↦ f u y) (z - (t * δ) • y) -
          fderiv ℝ (fun u ↦ f u y) z) (-(δ • y)) by simp [φ']]
        refine (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul_of_nonneg_right hlip (norm_nonneg _)).trans_eq ?_)
        simp only [sub_sub_cancel_left, norm_neg, norm_smul, norm_eq_abs, abs_mul,
          abs_of_nonneg ht.1]; dsimp [C]
        rw [show G₂ y * (t * |δ| * ‖y‖) * (|δ| * ‖y‖) = t * (|δ| ^ 2 * (‖y‖ ^ 2 * G₂ y)) by ring,
          sq_abs]) (right_mem_Icc.mpr zero_le_one)
    exact (by simpa [g, φ', C, norm_eq_abs, map_neg, map_smul, smul_eq_mul, sub_neg_eq_add]
      using hbd : _ ≤ 2⁻¹ * (δ ^ 2 * (‖y‖ ^ 2 * G₂ y))).trans_eq (by ring)
  have hd1 : Integrable (fun y ↦ f (z - δ • y) y - f z y) volume := hzδ.sub hzi
  have hd2 : Integrable (fun y ↦ δ * fderiv ℝ (fun u ↦ f u y) z y) volume :=
    ((trL.integrable_comp hF'i).congr (ae_of_all _ htr)).const_mul δ
  rw [show perturbedDensity f δ z - (perturbedDensity f 0 z - δ * divConditionalFlux f z) =
      ∫ y, ((f (z - δ • y) y - f z y) + δ * fderiv ℝ (fun u ↦ f u y) z y) by
    rw [integral_add hd1 hd2, integral_sub hzδ hzi, integral_const_mul, perturbedDensity_def,
      perturbedDensity_zero, hdiv]; ring]
  exact abs_integral_le_integral_abs.trans ((integral_mono (hd1.add hd2).abs
    (hG₂i.const_mul (δ ^ 2 / 2)) htay).trans_eq (integral_const_mul _ _))

omit [DecidableEq η] in
/-- Pointwise $O(\delta)$ asymptotic bound on `perturbedDensity f δ z` at `δ = 0`. -/
theorem isBigO_perturbedDensity_sub_zero {f : EuclideanSpace ℝ η → EuclideanSpace ℝ η → ℝ}
    (h_cd : ContDiff ℝ 2 (Function.uncurry f)) {G₁ G₂ : EuclideanSpace ℝ η → ℝ}
    (hG₁ : ∀ x y, ‖fderiv ℝ (fun u ↦ f u y) x‖ ≤ G₁ y)
    (hG₂ : ∀ x y, ‖fderiv ℝ (fderiv ℝ (fun u ↦ f u y)) x‖ ≤ G₂ y)
    (hG₁i : Integrable (fun y ↦ ‖y‖ * G₁ y) volume)
    (hG₂i : Integrable (fun y ↦ ‖y‖ ^ 2 * G₂ y) volume)
    {z : EuclideanSpace ℝ η} (hzi : Integrable (fun y ↦ f z y) volume)
    (hfli : Integrable (fun y ↦ f z y • y) volume) :
    (fun δ ↦ perturbedDensity f δ z - perturbedDensity f 0 z) =O[𝓝 0] id := by
  classical
  set C₁ := |divConditionalFlux f z|; set C₂ := ∫ y, ‖y‖ ^ 2 * G₂ y
  have hC₂ : 0 ≤ C₂ :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) ((norm_nonneg _).trans (hG₂ 0 y))
  refine IsBigO.of_bound (C₁ + C₂ / 2) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
  have hδ1 : |δ| ≤ 1 := by simpa [dist_eq] using hδ
  have hrem := abs_perturbedDensity_sub_firstOrder_le h_cd hG₁ hG₂ hG₁i hG₂i hzi hfli δ
  simp only [norm_eq_abs, id_eq]
  set A := perturbedDensity f δ z; set B := perturbedDensity f 0 z
  set D := divConditionalFlux f z
  have htri : |A - B| ≤ |δ| * C₁ + |A - (B - δ * D)| := by
    rw [show A - B = -(δ * D) + (A - (B - δ * D)) by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_neg, abs_mul]
  have hsq : δ ^ 2 ≤ |δ| := by rw [← sq_abs]; nlinarith [abs_nonneg δ]
  nlinarith

end PropS2Div

private noncomputable def jExp (η : Type*) [Fintype η] : ℝ := (Fintype.card η : ℝ) + 4

section PropS3General
variable {η : Type*} [Fintype η]

private noncomputable def jWeight (z : Euc η) : ℝ := ((1 : ℝ) + ‖z‖ ^ 2) ^ (-jExp η)
private noncomputable def jBase (z : Euc η) : ℝ := ((1 : ℝ) + ‖z‖ ^ 2) ^ (-jExp η / 2)

private lemma int_jBase : Integrable (jBase (η := η)) volume :=
  integrable_rpow_neg_one_add_norm_sq (by rw [finrank_euclideanSpace, jExp]; linarith)

private lemma abs_mul_log_env {z : Euc η} {u M₀ : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ M₀) : |u * log u| ≤
    4 * (jWeight z) ^ (3 / 4 : ℝ) + jExp η * (‖z‖ ^ 2 * u) + max 0 (log M₀) * u := by
  have hd_pos : 0 < jExp η := by dsimp [jExp]; positivity
  have hw_pos : 0 < jWeight z := rpow_pos_of_pos (by positivity) _
  have hw_le1 : jWeight z ≤ 1 := (rpow_le_rpow_of_nonpos zero_lt_one
    (by linarith [sq_nonneg ‖z‖]) (by linarith)).trans (by simp)
  by_cases h1 : u ≤ jWeight z
  · have h4 : |u * log u| ≤ 4 * u ^ (3 / 4 : ℝ) := by
      rcases eq_or_lt_of_le hu0 with rfl | hupos
      · simp [zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
      · rw [abs_mul, abs_of_pos hupos, abs_of_nonpos (log_nonpos hu0 (h1.trans hw_le1))]
        have hle : log (u ^ (-(1 / 4 : ℝ))) ≤ u ^ (-(1 / 4 : ℝ)) :=
          (log_le_sub_one_of_pos (rpow_pos_of_pos hupos _)).trans (by linarith)
        calc u * -log u = 4 * (u * log (u ^ (-(1 / 4 : ℝ)))) := by rw [log_rpow hupos]; ring
          _ ≤ 4 * (u * u ^ (-(1 / 4 : ℝ))) := by gcongr
          _ = 4 * u ^ (3 / 4 : ℝ) := by rw [← rpow_one_add' hu0 (by norm_num)]; norm_num
    have h4' := h4.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow hu0 h1 (by positivity))
      (by positivity))
    linarith [show 0 ≤ jExp η * (‖z‖ ^ 2 * u) + max 0 (log M₀) * u by positivity]
  · push Not at h1; by_cases h2 : u < 1
    · have hupos : 0 < u := hw_pos.trans h1; have hlt := log_lt_log hw_pos h1
      rw [show log (jWeight z) = -jExp η * log (1 + ‖z‖ ^ 2) by
        dsimp [jWeight]; rw [log_rpow (by positivity), neg_mul]] at hlt
      have h1x : log (1 + ‖z‖ ^ 2) ≤ ‖z‖ ^ 2 :=
        (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hlog : -log u ≤ jExp η * ‖z‖ ^ 2 := by nlinarith
      have hmid : |u * log u| ≤ jExp η * (‖z‖ ^ 2 * u) := by
        rw [abs_mul, abs_of_pos hupos, abs_of_neg (log_neg hupos h2)]; nlinarith
      linarith [show 0 ≤ 4 * (jWeight z) ^ (3 / 4 : ℝ) + max 0 (log M₀) * u by positivity]
    · push Not at h2
      have hlg := (log_le_log (zero_lt_one.trans_le h2) huM).trans (le_max_right 0 _)
      have htop : |u * log u| ≤ max 0 (log M₀) * u := by
        rw [abs_mul, abs_of_nonneg hu0, abs_of_nonneg (log_nonneg h2), mul_comm]
        exact mul_le_mul_of_nonneg_right hlg hu0
      linarith [show 0 ≤ 4 * (jWeight z) ^ (3 / 4 : ℝ) + jExp η * (‖z‖ ^ 2 * u) by positivity]

private lemma norm_sq_le_rpow {z : Euc η} {β : ℝ} (hβ : 0 < β) : ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ (2 + β) := by
  by_cases hz : ‖z‖ ≤ 1
  · linarith [show ‖z‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg z], rpow_nonneg (norm_nonneg z) (2 + β)]
  · push Not at hz
    have h := rpow_le_rpow_of_exponent_le hz.le (by linarith : (2 : ℝ) ≤ 2 + β)
    rw [rpow_two] at h; linarith

private lemma int_sq_of_rpow {p : Euc η → ℝ} (hp : IsProbabilityDensity p) {β : ℝ} (hβ : 0 < β)
    (hmom : Integrable (fun z ↦ ‖z‖ ^ (2 + β) * p z) volume) :
    Integrable (fun z ↦ ‖z‖ ^ 2 * p z) volume :=
  (hp.integrable.add hmom).mono'
    ((continuous_norm.pow 2).aestronglyMeasurable.mul hp.integrable.aestronglyMeasurable)
    (ae_of_all _ fun z ↦ by
      rw [norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp.nonneg z)), Pi.add_apply]
      nlinarith [norm_sq_le_rpow (z := z) hβ, hp.nonneg z])

/-- Bounded Lebesgue probability densities with finite `(2 + β)`-th moment have finite entropy. -/
theorem integrable_mul_log_of_bounded_moment {p : EuclideanSpace ℝ η → ℝ} {M₀ β : ℝ}
    (hp : IsProbabilityDensity p) (hM : ∀ z, p z ≤ M₀) (hβ : 0 < β)
    (hmom : Integrable (fun z ↦ ‖z‖ ^ (2 + β) * p z) volume) :
    Integrable (fun z ↦ p z * Real.log (p z)) volume := by
  have hw : Integrable (fun z : Euc η ↦ (jWeight z) ^ (3 / 4 : ℝ)) volume :=
    (integrable_rpow_neg_one_add_norm_sq (r := 3 / 2 * jExp η)
      (by rw [finrank_euclideanSpace, jExp]; linarith)).congr (ae_of_all _ fun z ↦ by
        dsimp only [jWeight]; rw [← rpow_mul (by positivity)]
        exact congrArg ((1 + ‖z‖ ^ 2) ^ ·) (by ring))
  refine (((hw.const_mul 4).add ((int_sq_of_rpow hp hβ hmom).const_mul (jExp η))).add
      (hp.integrable.const_mul (max 0 (log M₀)))).mono'
    (continuous_mul_log.comp_aestronglyMeasurable hp.integrable.aestronglyMeasurable)
    (ae_of_all _ fun z ↦ by rw [norm_eq_abs]; exact abs_mul_log_env (hp.nonneg z) (hM z))

/-- Bridge from `multivariateDiffEntropy` of `volume.withDensity` to `shannonDiffEntropy`. -/
theorem multivariateDiffEntropy_withDensity_of_bounded_moment {p : EuclideanSpace ℝ η → ℝ}
    {M₀ β : ℝ} (hp : IsProbabilityDensity p) (hM : ∀ z, p z ≤ M₀) (hβ : 0 < β)
    (hmom : Integrable (fun z ↦ ‖z‖ ^ (2 + β) * p z) volume) :
    multivariateDiffEntropy (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) =
      ((shannonDiffEntropy p : ℝ) : EReal) := by
  rw [multivariateDiffEntropy_def, relDiffEntropy_def,
    show (volume : Measure (Euc η)).withDensity (fun z ↦ ENNReal.ofReal (p z)) =
      volume.withDensity fun z ↦ ((p z).toNNReal : ℝ≥0∞) from rfl,
    TauCeti.boltzmannEntropy_withDensity
      hp.integrable.aestronglyMeasurable.aemeasurable.real_toNNReal,
    show (fun z : Euc η ↦ ((p z).toNNReal : ℝ) * log (p z).toNNReal) =
      fun z ↦ p z * log (p z) from funext fun z ↦ by simp [hp.nonneg z],
    TauCeti.potentialEnergy_of_integrable (integrable_mul_log_of_bounded_moment hp hM hβ hmom),
    ← EReal.coe_neg, shannonDiffEntropy_def]

private lemma tail_mul_log_le {q : Euc η → ℝ} {B β K' R : ℝ} (hq : IsProbabilityDensity q)
    (hB1 : 1 ≤ B) (hqB : ∀ z, q z ≤ B) (hβ : 0 < β)
    (hmom : Integrable (fun z ↦ ‖z‖ ^ (2 + β) * q z) volume)
    (hK : ∫ z, ‖z‖ ^ (2 + β) * q z ≤ K') (hR : 1 ≤ R) :
    ∫ z in (Metric.closedBall (0 : Euc η) R)ᶜ, |q z * log (q z)| ≤
      4 * (∫ z : Euc η, jBase z) * R⁻¹ + (jExp η + log B) * max 0 K' * R ^ (-β) := by
  set T := (Metric.closedBall (0 : Euc η) R)ᶜ; have hR0 : 0 < R := by linarith
  have h_pt : ∀ z ∈ T, |q z * log (q z)| ≤ 4 * R⁻¹ * jBase z +
      (jExp η + log B) * R ^ (-β) * (‖z‖ ^ (2 + β) * q z) := fun z hz ↦ by
    have hzR : R < ‖z‖ := by simpa [T, Metric.mem_closedBall, dist_zero_right] using hz
    have hd : -jExp η / 4 ≤ -1 := by
      have : 0 ≤ (Fintype.card η : ℝ) := Nat.cast_nonneg _; dsimp [jExp]; linarith
    have hw_eq : (jWeight z) ^ (3 / 4 : ℝ) = ((1 : ℝ) + ‖z‖ ^ 2) ^ (-jExp η / 4) * jBase z := by
      dsimp only [jWeight, jBase]; rw [← rpow_mul (by positivity), ← rpow_add (by positivity)]
      exact congrArg _ (by ring)
    have hwt : (jWeight z) ^ (3 / 4 : ℝ) ≤ R⁻¹ * jBase z := hw_eq.le.trans
      (mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖z‖])
        hd).trans ((rpow_le_rpow_of_nonpos hR0 (by nlinarith) (by norm_num)).trans_eq
          (rpow_neg_one R))) (by dsimp [jBase]; positivity))
    have hnsq : ‖z‖ ^ 2 ≤ R ^ (-β) * ‖z‖ ^ (2 + β) := by
      rw [show ‖z‖ ^ 2 = ‖z‖ ^ (-β) * ‖z‖ ^ (2 + β) by
        rw [← rpow_two, ← rpow_add (hR0.trans hzR)]; exact congrArg (‖z‖ ^ ·) (by ring)]
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hR0 hzR.le (by linarith : -β ≤ 0))
        (by positivity)
    have hq_sq : ‖z‖ ^ 2 * q z ≤ R ^ (-β) * (‖z‖ ^ (2 + β) * q z) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hnsq (hq.nonneg z)
    have hq1 := (le_mul_of_one_le_left (hq.nonneg z) (by nlinarith : 1 ≤ ‖z‖ ^ 2)).trans hq_sq
    have henv := abs_mul_log_env (z := z) (hq.nonneg z) (hqB z)
    rw [max_eq_right (log_nonneg hB1)] at henv
    have : 0 ≤ jExp η := by dsimp [jExp]; positivity
    nlinarith [log_nonneg hB1]
  have hd_nn : 0 ≤ jExp η + log B := add_nonneg (by dsimp [jExp]; positivity) (log_nonneg hB1)
  have hUi : Integrable (fun z ↦ 4 * R⁻¹ * jBase z +
      (jExp η + log B) * R ^ (-β) * (‖z‖ ^ (2 + β) * q z)) volume :=
    (int_jBase.const_mul _).add (hmom.const_mul _)
  have h_le := (setIntegral_mono_on
    (integrable_mul_log_of_bounded_moment hq hqB hβ hmom).abs.integrableOn hUi.integrableOn
    measurableSet_closedBall.compl h_pt).trans (setIntegral_le_integral hUi (ae_of_all _ fun z ↦
      add_nonneg (by dsimp [jBase]; positivity) (mul_nonneg (mul_nonneg hd_nn (by positivity))
        (mul_nonneg (by positivity) (hq.nonneg z)))))
  rw [integral_add (int_jBase.const_mul _) (hmom.const_mul _), integral_const_mul,
    integral_const_mul] at h_le
  have h2 := mul_le_mul_of_nonneg_left (hK.trans (le_max_right 0 K'))
    (mul_nonneg hd_nn (by positivity : 0 ≤ R ^ (-β)))
  linarith

end PropS3General

section PropS3Gaussian
variable {η : Type*} [Fintype η] [DecidableEq η]

private lemma isProb_gauss (m : Euc η) {S : Matrix η η ℝ} (hS : S.PosDef) :
    IsProbabilityDensity (gPDF m S) := by
  have hpdf : Integrable (gPDF m S) volume :=
    (Measure.integrable_toReal_rnDeriv (μ := multivariateGaussian m S) (ν := volume)).congr <| by
      filter_upwards [rnDeriv_multivariateGaussian hS m] with z hz
      rw [hz, toReal_multivariateGaussianPDF]
  have h1 := Measure.integral_toReal_rnDeriv
    (multivariateGaussian_absolutelyContinuous_volume m hS)
  rw [probReal_univ] at h1
  refine ⟨multivariateGaussianPDFReal_nonneg m S, hpdf, h1 ▸ integral_congr_ae ?_⟩
  filter_upwards [rnDeriv_multivariateGaussian hS m] with z hz
  rw [hz, toReal_multivariateGaussianPDF]

private lemma gauss_le_mean (m : Euc η) {S : Matrix η η ℝ} (hS : S.PosDef) (z : Euc η) :
    gPDF m S z ≤ gPDF m S m := by
  have hdet : 0 < S.det := hS.det_pos
  have hmul : (S⁻¹.toEuclideanLin (z - m)).ofLp = S⁻¹.mulVec (z - m).ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) S⁻¹ (z - m)
  have hq_nn : 0 ≤ ⟪z - m, S⁻¹.toEuclideanLin (z - m)⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hmul]
    simpa only [dotProduct, star_trivial, mul_comm] using
      hS.inv.posSemidef.dotProduct_mulVec_nonneg (z - m).ofLp
  rw [multivariateGaussianPDFReal_def]; dsimp only
  simp only [sub_self, map_zero, inner_zero_right, neg_zero, zero_div, exp_zero, mul_one]
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by linarith))

private lemma int_rpow_gauss (m : Euc η) {S : Matrix η η ℝ} (hS : S.PosDef) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun z ↦ ‖z‖ ^ (2 + β) * gPDF m S z) volume := by
  have hint := (IsGaussian.memLp_id (multivariateGaussian m S) (ENNReal.ofReal (2 + β))
    (by simp)).integrable_norm_rpow (by positivity) (by simp)
  rw [ENNReal.toReal_ofReal (by positivity), multivariateGaussian_eq_withDensity hS m,
    integrable_withDensity_iff_integrable_smul' (measurable_multivariateGaussianPDF m S)
      (ae_of_all _ (multivariateGaussianPDF_lt_top m S))] at hint
  exact hint.congr (ae_of_all _ fun z ↦ by
    simp [toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm])

/-- Quadratic growth bound for `|Real.log (multivariateGaussianPDFReal m S z)|`. -/
theorem exists_abs_log_multivariateGaussianPDFReal_le (m : EuclideanSpace ℝ η) {S : Matrix η η ℝ}
    (hS : S.PosDef) : ∃ c₁ ≥ 0, ∃ c₂ ≥ 0, ∀ z : EuclideanSpace ℝ η,
      |Real.log (multivariateGaussianPDFReal m S z)| ≤ c₁ + c₂ * ‖z‖ ^ 2 := by
  have hdet : 0 < S.det := hS.det_pos
  set Zinv : ℝ := (2 * Real.pi) ^ (-(Fintype.card η : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hZ_pos : 0 < Zinv := by dsimp [Zinv]; positivity
  set L : Euc η →L[ℝ] Euc η := (S⁻¹.toEuclideanLin).toContinuousLinearMap
  refine ⟨|log Zinv| + ‖L‖ * ‖m‖ ^ 2, by positivity, ‖L‖, norm_nonneg L, fun z ↦ ?_⟩
  rw [show log (gPDF m S z) = log Zinv - ⟪z - m, L (z - m)⟫ / 2 by
    rw [multivariateGaussianPDFReal_def]; dsimp only [Zinv, L]
    rw [log_mul hZ_pos.ne' (exp_pos _).ne', log_exp]
    simp [LinearMap.coe_toContinuousLinearMap']; ring]
  have hinner : |⟪z - m, L (z - m)⟫| ≤ ‖L‖ * (2 * ‖z‖ ^ 2 + 2 * ‖m‖ ^ 2) :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (L.le_opNorm (z - m))
      (norm_nonneg _)).trans (by
        have := norm_sub_le z m
        have : ‖z - m‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖m‖ ^ 2 := by
          nlinarith [sq_nonneg (‖z‖ - ‖m‖), norm_nonneg (z - m)]
        nlinarith [norm_nonneg L]))
  have htri : |log Zinv - ⟪z - m, L (z - m)⟫ / 2| ≤
      |log Zinv| + |⟪z - m, L (z - m)⟫| / 2 := (abs_sub _ _).trans_eq (by simp [abs_div])
  linarith

/-- Cross-entropy integrability `Integrable (fun z ↦ p z * Real.log (p_FW z)) volume`. -/
theorem integrable_mul_log_multivariateGaussianPDFReal (m : EuclideanSpace ℝ η) {S : Matrix η η ℝ}
    (hS : S.PosDef) {p : EuclideanSpace ℝ η → ℝ} {β : ℝ} (hp : IsProbabilityDensity p)
    (hβ : 0 < β) (hmom : Integrable (fun z ↦ ‖z‖ ^ (2 + β) * p z) volume) :
    Integrable (fun z ↦ p z * Real.log (multivariateGaussianPDFReal m S z)) volume := by
  obtain ⟨c₁, _, c₂, _, hquad⟩ := exists_abs_log_multivariateGaussianPDFReal_le m hS
  have hlog_m := measurable_log.comp (measurable_multivariateGaussianPDFReal m S)
  refine ((hp.integrable.const_mul c₁).add ((int_sq_of_rpow hp hβ hmom).const_mul c₂)).mono'
    (hp.integrable.aestronglyMeasurable.mul hlog_m.aestronglyMeasurable) (ae_of_all _ fun z ↦ by
      rw [norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg z), Pi.add_apply]
      nlinarith [hquad z, hp.nonneg z])

/-- Two-integral decomposition of `shannonDiffEntropy p_FW - shannonDiffEntropy p`. -/
theorem shannonDiffEntropy_gaussian_sub_eq_add (m : EuclideanSpace ℝ η) {S : Matrix η η ℝ}
    (hS : S.PosDef) {p : EuclideanSpace ℝ η → ℝ} {M₀ β : ℝ} (hp : IsProbabilityDensity p)
    (hM : ∀ z, p z ≤ M₀) (hβ : 0 < β) (hmom : Integrable (fun z ↦ ‖z‖ ^ (2 + β) * p z) volume) :
    shannonDiffEntropy (multivariateGaussianPDFReal m S) - shannonDiffEntropy p =
      (∫ z, (p z - multivariateGaussianPDFReal m S z) *
          Real.log (multivariateGaussianPDFReal m S z)) +
        ∫ z, p z * Real.log (p z / multivariateGaussianPDFReal m S z) := by
  set pFW := gPDF m S
  have hp_log := integrable_mul_log_of_bounded_moment hp hM hβ hmom
  have hp_logFW := integrable_mul_log_multivariateGaussianPDFReal m hS hp hβ hmom
  have hg_log := integrable_mul_log_of_bounded_moment (isProb_gauss m hS) (gauss_le_mean m hS)
    zero_lt_one (int_rpow_gauss m hS zero_lt_one)
  rw [show (fun z ↦ p z * log (p z / pFW z)) =
      fun z ↦ p z * log (p z) - p z * log (pFW z) from funext fun z ↦ by
        rcases eq_or_lt_of_le (hp.nonneg z) with hz0 | hz_pos
        · simp [← hz0]
        · rw [log_div hz_pos.ne' (multivariateGaussianPDFReal_pos hS.det_pos m z).ne', mul_sub],
    show (fun z ↦ (p z - pFW z) * log (pFW z)) =
      fun z ↦ p z * log (pFW z) - pFW z * log (pFW z) from funext fun _ ↦ sub_mul _ _ _,
    integral_sub hp_logFW hg_log, integral_sub hp_log hp_logFW,
    shannonDiffEntropy_def, shannonDiffEntropy_def]; ring

private lemma int_abs_mul_sq (m : Euc η) {S : Matrix η η ℝ} (hS : S.PosDef) {p r : Euc η → ℝ}
    {β δ : ℝ} (hp_nn : ∀ z, 0 ≤ p z) (hβ : 0 < β)
    (hmom : Integrable (fun z ↦ ‖z‖ ^ (2 + β) * p z) volume) (hr : Integrable r volume)
    (hpert : ∀ z, p z = gPDF m S z + δ * r z) :
    Integrable (fun z ↦ |δ * r z| * ‖z‖ ^ 2) volume := by
  have hd : Integrable (fun z ↦ δ * r z) volume := hr.const_mul δ
  refine (hd.abs.add (hmom.add (int_rpow_gauss m hS hβ))).mono'
    (hd.abs.aestronglyMeasurable.mul (continuous_norm.pow 2).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  rw [norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)), Pi.add_apply, Pi.add_apply]
  have habs : |δ * r z| ≤ p z + gPDF m S z := (show δ * r z = p z - gPDF m S z by
    linarith [hpert z]) ▸ (abs_sub _ _).trans (by
      rw [abs_of_nonneg (hp_nn z), abs_of_nonneg (multivariateGaussianPDFReal_nonneg m S z)])
  nlinarith [norm_sq_le_rpow (z := z) hβ, rpow_nonneg (norm_nonneg z) (2 + β), habs,
    abs_nonneg (δ * r z)]

/-- Explicit Hölder moment bound on `∫ z, |δ * r z| * ‖z‖ ^ 2` when `p z = p_FW z + δ * r z`. -/
theorem integral_abs_sub_mul_norm_sq_le_moments (m : EuclideanSpace ℝ η) {S : Matrix η η ℝ}
    (hS : S.PosDef) {p r : EuclideanSpace ℝ η → ℝ} {β δ : ℝ} (hp_nn : ∀ z, 0 ≤ p z) (hβ : 0 < β)
    (hmom : Integrable (fun z ↦ ‖z‖ ^ (2 + β) * p z) volume) (hr : Integrable r volume)
    (hpert : ∀ z, p z = multivariateGaussianPDFReal m S z + δ * r z) :
    ∫ z, |δ * r z| * ‖z‖ ^ 2 ≤ (|δ| * ∫ z, |r z|) ^ (β / (2 + β)) *
      ((∫ z, ‖z‖ ^ (2 + β) * p z) +
        ∫ z, ‖z‖ ^ (2 + β) * multivariateGaussianPDFReal m S z) ^ (2 / (2 + β)) := by
  set pFW := gPDF m S; have hmFW := int_rpow_gauss m hS hβ
  set d : Euc η → ℝ := fun z ↦ δ * r z; have hd : Integrable d volume := hr.const_mul δ
  set g₂ : Euc η → ℝ := fun z ↦ ‖z‖ ^ (2 + β) * p z + ‖z‖ ^ (2 + β) * pFW z
  have hg₂ : Integrable g₂ volume := hmom.add hmFW
  have hg₂_nn : ∀ z, 0 ≤ g₂ z := fun z ↦ add_nonneg (mul_nonneg (by positivity) (hp_nn z))
    (mul_nonneg (by positivity) (multivariateGaussianPDFReal_nonneg m S z))
  have habs_le : ∀ z, |d z| * ‖z‖ ^ (2 + β) ≤ g₂ z := fun z ↦ by
    have habs : |d z| ≤ p z + pFW z := (show d z = p z - pFW z by dsimp [d]; linarith [hpert z]) ▸
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (hp_nn z), abs_of_nonneg (multivariateGaussianPDFReal_nonneg m S z)])
    dsimp [g₂]; nlinarith [rpow_nonneg (norm_nonneg z) (2 + β)]
  have hsq : Integrable (fun z ↦ |d z| * ‖z‖ ^ 2) volume :=
    int_abs_mul_sq m hS hp_nn hβ hmom hr hpert
  change ∫ z, |d z| * ‖z‖ ^ 2 ≤ _
  rw [show |δ| * ∫ z, |r z| = ∫ z, |d z| by
      simp_rw [d, abs_mul]; exact (integral_const_mul _ _).symm, ← integral_add hmom hmFW]
  set A := ∫ z, |d z|; set B := ∫ z, g₂ z; set w₁ := β / (2 + β); set w₂ := 2 / (2 + β)
  have hw₁ : 0 < w₁ := by positivity
  have hw₂ : 0 < w₂ := by positivity
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp; ring
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ abs_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg hg₂_nn
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
      hd.abs).mp hA0.symm
    rw [integral_eq_zero_of_ae (hae.mono fun z (hz : |d z| = 0) ↦ by simp [hz])]; positivity
  · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg₂_nn) hg₂).mp hB0.symm
      rw [integral_eq_zero_of_ae (hae.mono fun z hz ↦ by
        have h0 : |d z| * ‖z‖ ^ (2 + β) = 0 :=
          le_antisymm ((habs_le z).trans_eq hz) (mul_nonneg (abs_nonneg _) (by positivity))
        rcases mul_eq_zero.mp h0 with hdz | hnz
        · simp [hdz]
        · simp [(rpow_eq_zero (norm_nonneg z) (by positivity)).mp hnz])]; positivity
    · have hI1 := (hd.abs.div_const A).const_mul w₁; have hI2 := (hg₂.div_const B).const_mul w₂
      have hint := (integral_mono (hsq.div_const (A ^ w₁ * B ^ w₂)) (hI1.add hI2) fun z ↦ by
        have h1 := geom_mean_le_arith_mean2_weighted (p₁ := |d z| / A) (p₂ := g₂ z / B)
          hw₁.le hw₂.le (div_nonneg (abs_nonneg _) hA_pos.le) (div_nonneg (hg₂_nn z) hB_pos.le)
          hw_sum
        have hle : (|d z| * ‖z‖ ^ (2 + β) / B) ^ w₂ ≤ (g₂ z / B) ^ w₂ := rpow_le_rpow
          (div_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) hB_pos.le)
          (div_le_div_of_nonneg_right (habs_le z) hB_pos.le) hw₂.le
        have h2 := (mul_le_mul_of_nonneg_left hle (by positivity)).trans h1
        rwa [div_rpow (abs_nonneg _) hA_pos.le,
          div_rpow (mul_nonneg (abs_nonneg _) (by positivity)) hB_pos.le,
          mul_rpow (abs_nonneg _) (by positivity), ← rpow_mul (norm_nonneg z),
          show (2 + β) * w₂ = 2 by dsimp [w₂]; field_simp, rpow_two, div_mul_div_comm,
          ← mul_assoc, ← rpow_add' (abs_nonneg _) (by linarith), hw_sum, rpow_one]
          at h2).trans_eq (integral_add hI1 hI2)
      rw [integral_div, integral_const_mul, integral_const_mul, integral_div, integral_div,
        div_self hA_pos.ne', div_self hB_pos.ne', mul_one, mul_one, hw_sum] at hint
      exact (div_le_one (by positivity : 0 < A ^ w₁ * B ^ w₂)).mp hint

/-- Convergence to `0` of `∫ z, (p δ z - p_FW z) * Real.log (p_FW z)` along `l ≤ 𝓝 0`. -/
theorem tendsto_integral_sub_mul_log_gaussian (m : EuclideanSpace ℝ η) {S : Matrix η η ℝ}
    (hS : S.PosDef) {l : Filter ℝ} (hl : l ≤ 𝓝 0) {p r : ℝ → EuclideanSpace ℝ η → ℝ} {β K L : ℝ}
    (hβ : 0 < β) (hp : ∀ᶠ δ in l, IsProbabilityDensity (p δ))
    (hmom : ∀ᶠ δ in l, Integrable (fun z ↦ ‖z‖ ^ (2 + β) * p δ z) volume ∧
      ∫ z, ‖z‖ ^ (2 + β) * p δ z ≤ K)
    (hpert : ∀ᶠ δ in l, (∀ z, p δ z = multivariateGaussianPDFReal m S z + δ * r δ z) ∧
      Integrable (r δ) volume ∧ ∫ z, |r δ z| ≤ L) :
    Tendsto (fun δ ↦ ∫ z, (p δ z - multivariateGaussianPDFReal m S z) *
      Real.log (multivariateGaussianPDFReal m S z)) l (𝓝 0) := by
  set pFW := gPDF m S
  obtain ⟨c₁, hc₁, c₂, hc₂, hquad⟩ := exists_abs_log_multivariateGaussianPDFReal_le m hS
  set M := ∫ z, ‖z‖ ^ (2 + β) * pFW z; set L' := max 0 L; set K' := max 0 K
  have h0 : Tendsto (fun δ : ℝ ↦ |δ| * L') l (𝓝 0) := by
    simpa using ((continuous_abs.tendsto 0).mono_left hl).mul_const L'
  have h_up : Tendsto (fun δ : ℝ ↦ c₁ * (|δ| * L') +
      c₂ * ((|δ| * L') ^ (β / (2 + β)) * (K' + M) ^ (2 / (2 + β)))) l (𝓝 0) := by
    simpa [zero_rpow (by positivity : β / (2 + β) ≠ 0)] using (h0.const_mul c₁).add
      ((((continuousAt_rpow_const 0 (β / (2 + β)) (Or.inr (by positivity))).tendsto.comp
        h0).mul_const _).const_mul c₂)
  have hg_log := integrable_mul_log_of_bounded_moment (isProb_gauss m hS) (gauss_le_mean m hS)
    zero_lt_one (int_rpow_gauss m hS zero_lt_one)
  refine squeeze_zero_norm' ?_ h_up
  filter_upwards [hp, hmom, hpert] with δ hpδ ⟨hm₁, hm₂⟩ ⟨hp_eq, hr_int, hr_le⟩
  have hsq := int_abs_mul_sq m hS hpδ.nonneg hβ hm₁ hr_int hp_eq
  have h2 := integral_abs_sub_mul_norm_sq_le_moments m hS hpδ.nonneg hβ hm₁ hr_int hp_eq
  rw [norm_eq_abs]
  have hI1 := ((hr_int.const_mul δ).abs).const_mul c₁; have hI2 := hsq.const_mul c₂
  have h_le1 := abs_integral_le_integral_abs.trans ((integral_mono
    (((integrable_mul_log_multivariateGaussianPDFReal m hS hpδ hβ hm₁).sub hg_log).congr
      (ae_of_all _ fun z ↦ (sub_mul _ _ _).symm)).abs (hI1.add hI2) fun z ↦ by
      dsimp only [Pi.add_apply]
      rw [show p δ z - pFW z = δ * r δ z by linarith [hp_eq z], abs_mul]
      nlinarith [hquad z, abs_nonneg (δ * r δ z)]).trans_eq (integral_add hI1 hI2))
  rw [integral_const_mul, integral_const_mul,
    show ∫ z, |δ * r δ z| = |δ| * ∫ z, |r δ z| by simp_rw [abs_mul]; exact integral_const_mul _ _]
    at h_le1
  have hM_nn : 0 ≤ (∫ z, ‖z‖ ^ (2 + β) * p δ z) + M :=
    add_nonneg (integral_nonneg fun z ↦ mul_nonneg (by positivity) (hpδ.nonneg z))
      (integral_nonneg fun z ↦ mul_nonneg (by positivity)
        (multivariateGaussianPDFReal_nonneg m S z))
  have hL_nn : 0 ≤ ∫ z, |r δ z| := integral_nonneg fun _ ↦ abs_nonneg _
  have hr_L' : ∫ z, |r δ z| ≤ L' := hr_le.trans (le_max_right 0 L)
  have hm_K' : ∫ z, ‖z‖ ^ (2 + β) * p δ z ≤ K' := hm₂.trans (le_max_right 0 K)
  exact h_le1.trans (by gcongr; exact h2.trans (by gcongr))

/-- **Shannon differential entropy stability under uniform $L^1$ density perturbations**. -/
theorem tendsto_shannonDiffEntropy_of_L1_perturbation (m : EuclideanSpace ℝ η) {S : Matrix η η ℝ}
    (hS : S.PosDef) {l : Filter ℝ} (hl : l ≤ 𝓝 0) {p r : ℝ → EuclideanSpace ℝ η → ℝ}
    {M₀ β K L : ℝ} (hβ : 0 < β) (hp : ∀ᶠ δ in l, IsProbabilityDensity (p δ))
    (hM : ∀ᶠ δ in l, ∀ z, p δ z ≤ M₀)
    (hmom : ∀ᶠ δ in l, Integrable (fun z ↦ ‖z‖ ^ (2 + β) * p δ z) volume ∧
      ∫ z, ‖z‖ ^ (2 + β) * p δ z ≤ K)
    (hpert : ∀ᶠ δ in l, (∀ z, p δ z = multivariateGaussianPDFReal m S z + δ * r δ z) ∧
      Integrable (r δ) volume ∧ ∫ z, |r δ z| ≤ L) :
    Tendsto (fun δ ↦ shannonDiffEntropy (p δ)) l
      (𝓝 (shannonDiffEntropy (multivariateGaussianPDFReal m S))) := by
  set pFW := gPDF m S; set g : ℝ → ℝ := fun u ↦ u * log u
  have hpFW := isProb_gauss m hS; have hmFW := int_rpow_gauss m hS hβ
  set B₀ := max 1 (max M₀ (pFW m)); have hB1 : 1 ≤ B₀ := le_max_left _ _
  have hBFW : ∀ z, pFW z ≤ B₀ := fun z ↦
    (gauss_le_mean m hS z).trans ((le_max_right _ _).trans (le_max_right _ _))
  set K₀ := max (max 0 K) (∫ z, ‖z‖ ^ (2 + β) * pFW z); set W₀ := ∫ z : Euc η, jBase z
  suffices h_int : Tendsto (fun δ ↦ ∫ z, g (p δ z)) l (𝓝 (∫ z, g (pFW z))) by
    simpa [shannonDiffEntropy_def, g] using h_int.neg
  rw [Metric.tendsto_nhds]; intro ε hε
  have htl : Tendsto (fun R : ℝ ↦ 4 * W₀ * R⁻¹ + (jExp η + log B₀) * max 0 K₀ * R ^ (-β))
      atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.const_mul (4 * W₀)).add
      ((tendsto_rpow_neg_atTop hβ).const_mul ((jExp η + log B₀) * max 0 K₀))
  obtain ⟨R, hR⟩ := (((tendsto_order.mp htl).2 (ε / 3) (by positivity)).and
    (eventually_ge_atTop (1 : ℝ))).exists
  set B_R := Metric.closedBall (0 : Euc η) R; set V_R := volume.real B_R
  have hV_nn : 0 ≤ V_R := measureReal_nonneg; set ε₀ := ε / (6 * (V_R + 1))
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := B₀)).uniformContinuousOn_of_continuous
      continuous_mul_log.continuousOn) ε₀ (by positivity)
  set G₀ := 4 + B₀ * log B₀
  have hG_pos : 0 < G₀ := by
    have : 0 ≤ B₀ * log B₀ := mul_nonneg (by linarith) (log_nonneg hB1); dsimp [G₀]; linarith
  have hg_bd : ∀ u ∈ Icc (0 : ℝ) B₀, |g u| ≤ G₀ := fun u ⟨hu0, huB⟩ ↦ by
    have h0 := abs_mul_log_env (z := (0 : Euc η)) hu0 huB
    simp only [jWeight, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, one_rpow, mul_one, zero_mul, max_eq_right (log_nonneg hB1)] at h0
    dsimp [g, G₀]; nlinarith [log_nonneg hB1]
  have hll : Tendsto (fun δ : ℝ ↦ (2 * G₀ / η₀) * (|δ| * max 0 L)) l (𝓝 0) := by
    simpa using (((continuous_abs.tendsto 0).mono_left hl).mul_const (max 0 L)).const_mul _
  have hlFW := integrable_mul_log_of_bounded_moment hpFW hBFW hβ hmFW
  filter_upwards [hp, hM, hmom, hpert, (tendsto_order.mp hll).2 (ε / 6) (by positivity)]
    with δ hpδ hMδ ⟨hm₁, hm₂⟩ ⟨hp_eq, hr_int, hr_le⟩ hδ_lt
  have hpδB : ∀ z, p δ z ≤ B₀ := fun z ↦
    (hMδ z).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hlδ := integrable_mul_log_of_bounded_moment hpδ hpδB hβ hm₁
  have h_tδ : ∫ z in B_Rᶜ, |g (p δ z)| < ε / 3 :=
    (tail_mul_log_le hpδ hB1 hpδB hβ hm₁
      (hm₂.trans ((le_max_right 0 K).trans (le_max_left _ _))) hR.2).trans_lt hR.1
  have h_tFW : ∫ z in B_Rᶜ, |g (pFW z)| < ε / 3 :=
    (tail_mul_log_le hpFW hB1 hBFW hβ hmFW (le_max_right _ _) hR.2).trans_lt hR.1
  have hdiff : Integrable (fun z ↦ g (p δ z) - g (pFW z)) volume := hlδ.sub hlFW
  have hu1 : IntegrableOn (fun _ ↦ ε₀) B_R volume :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hu2 : Integrable (fun z ↦ (2 * G₀ / η₀) * |δ * r δ z|) volume :=
    ((hr_int.const_mul δ).abs).const_mul (2 * G₀ / η₀)
  have h_ball := (setIntegral_mono_on hdiff.abs.integrableOn (hu1.add hu2.integrableOn)
    measurableSet_closedBall fun z _ ↦ by
      dsimp only [Pi.add_apply]
      have hu : p δ z ∈ Icc 0 B₀ := ⟨hpδ.nonneg z, hpδB z⟩
      have hv : pFW z ∈ Icc 0 B₀ := ⟨hpFW.nonneg z, hBFW z⟩
      by_cases huv : |p δ z - pFW z| < η₀
      · have hlt := hη₀ (p δ z) hu (pFW z) hv (by simpa [dist_eq] using huv)
        rw [dist_eq] at hlt; dsimp [g]
        linarith [show 0 ≤ (2 * G₀ / η₀) * |δ * r δ z| by positivity]
      · push Not at huv
        have h1 : |g (p δ z) - g (pFW z)| ≤ 2 * G₀ :=
          (abs_sub _ _).trans (by linarith [hg_bd _ hu, hg_bd _ hv])
        have h2 : 2 * G₀ ≤ (2 * G₀ / η₀) * |δ * r δ z| := by
          rw [show δ * r δ z = p δ z - pFW z by linarith [hp_eq z], div_mul_eq_mul_div,
            le_div_iff₀ hη₀_pos]; exact mul_le_mul_of_nonneg_left huv (by positivity)
        linarith [show 0 ≤ ε₀ by positivity]).trans_eq (integral_add hu1 hu2.integrableOn)
  rw [setIntegral_const, smul_eq_mul] at h_ball
  have h_u2 : ∫ z in B_R, (2 * G₀ / η₀) * |δ * r δ z| ≤ (2 * G₀ / η₀) * (|δ| * ∫ z, |r δ z|) :=
    (setIntegral_le_integral hu2 (s := B_R) (ae_of_all _ fun _ ↦ by positivity)).trans_eq
      (by rw [integral_const_mul]; simp_rw [abs_mul]; exact congrArg _ (integral_const_mul _ _))
  have hBm : MeasurableSet B_R := measurableSet_closedBall
  have h_tail : ∫ z in B_Rᶜ, |g (p δ z) - g (pFW z)| ≤
      (∫ z in B_Rᶜ, |g (p δ z)|) + ∫ z in B_Rᶜ, |g (pFW z)| :=
    (setIntegral_mono_on hdiff.abs.integrableOn (hlδ.abs.integrableOn.add hlFW.abs.integrableOn)
      hBm.compl fun z _ ↦ abs_sub _ _).trans_eq
        (integral_add hlδ.abs.integrableOn hlFW.abs.integrableOn)
  have h_Ve : V_R * ε₀ ≤ ε / 6 := by
    dsimp [ε₀]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h_rB : (2 * G₀ / η₀) * (|δ| * ∫ z, |r δ z|) ≤ (2 * G₀ / η₀) * (|δ| * max 0 L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr_le.trans (le_max_right 0 L))
      (abs_nonneg δ)) (by positivity)
  rw [dist_eq, ← integral_sub hlδ hlFW]
  linarith [abs_integral_le_integral_abs (f := fun z ↦ g (p δ z) - g (pFW z)) (μ := volume),
    integral_add_compl hBm hdiff.abs]

/-- **Multivariate differential entropy stability under uniform $L^1$ density perturbations**. -/
theorem tendsto_multivariateDiffEntropy_of_L1_perturbation (m : EuclideanSpace ℝ η)
    {S : Matrix η η ℝ} (hS : S.PosDef) {l : Filter ℝ} (hl : l ≤ 𝓝 0)
    {p r : ℝ → EuclideanSpace ℝ η → ℝ} {M₀ β K L : ℝ} (hβ : 0 < β)
    (hp : ∀ᶠ δ in l, IsProbabilityDensity (p δ)) (hM : ∀ᶠ δ in l, ∀ z, p δ z ≤ M₀)
    (hmom : ∀ᶠ δ in l, Integrable (fun z ↦ ‖z‖ ^ (2 + β) * p δ z) volume ∧
      ∫ z, ‖z‖ ^ (2 + β) * p δ z ≤ K)
    (hpert : ∀ᶠ δ in l, (∀ z, p δ z = multivariateGaussianPDFReal m S z + δ * r δ z) ∧
      Integrable (r δ) volume ∧ ∫ z, |r δ z| ≤ L) :
    Tendsto (fun δ ↦ multivariateDiffEntropy (volume.withDensity fun z ↦ ENNReal.ofReal (p δ z)))
      l (𝓝 (multivariateDiffEntropy (multivariateGaussian m S))) := by
  rw [multivariateGaussian_eq_withDensity hS m, multivariateGaussianPDF_def,
    multivariateDiffEntropy_withDensity_of_bounded_moment (isProb_gauss m hS) (gauss_le_mean m hS)
      zero_lt_one (int_rpow_gauss m hS zero_lt_one)]
  refine ((continuous_coe_real_ereal.tendsto _).comp
    (tendsto_shannonDiffEntropy_of_L1_perturbation m hS hl hβ hp hM hmom hpert)).congr' ?_
  filter_upwards [hp, hM, hmom] with δ hpδ hMδ ⟨hm₁, _⟩
  exact (multivariateDiffEntropy_withDensity_of_bounded_moment hpδ hMδ hβ hm₁).symm

/-- **Fixed-direction $L^1$ perturbation corollary for `multivariateDiffEntropy`** as `δ → 0⁺`. -/
theorem tendsto_multivariateDiffEntropy_add_smul (m : EuclideanSpace ℝ η) {S : Matrix η η ℝ}
    (hS : S.PosDef) {r : EuclideanSpace ℝ η → ℝ} (hr : Integrable r volume) {δ₀ M₀ β : ℝ}
    (hδ₀ : 0 < δ₀) (hβ : 0 < β)
    (hp₀ : IsProbabilityDensity (fun z ↦ multivariateGaussianPDFReal m S z + δ₀ * r z))
    (hM₀ : ∀ z, multivariateGaussianPDFReal m S z + δ₀ * r z ≤ M₀)
    (hmom₀ : Integrable (fun z ↦ ‖z‖ ^ (2 + β) *
      (multivariateGaussianPDFReal m S z + δ₀ * r z)) volume) :
    Tendsto (fun δ ↦ multivariateDiffEntropy (volume.withDensity fun z ↦
        ENNReal.ofReal (multivariateGaussianPDFReal m S z + δ * r z)))
      (𝓝[>] 0) (𝓝 (multivariateDiffEntropy (multivariateGaussian m S))) := by
  set pFW := gPDF m S; set p₀ := fun z ↦ pFW z + δ₀ * r z
  set q : ℝ → Euc η → ℝ := fun δ z ↦ pFW z + δ * r z
  have hpFW := isProb_gauss m hS; have hmFW := int_rpow_gauss m hS hβ
  have hr0 : ∫ z, r z = 0 := by
    have h1 := hp₀.integral_eq_one
    rw [integral_add hpFW.integrable (hr.const_mul δ₀), hpFW.integral_eq_one,
      integral_const_mul] at h1
    exact (mul_eq_zero.mp (by linarith : δ₀ * ∫ z, r z = 0)).resolve_left hδ₀.ne'
  have hIoo : Ioo (0 : ℝ) δ₀ ∈ 𝓝[>] (0 : ℝ) := mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio δ₀, Iio_mem_nhds hδ₀, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  set M₁ := ∫ z, ‖z‖ ^ (2 + β) * p₀ z; set M₂ := ∫ z, ‖z‖ ^ (2 + β) * pFW z
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsProbabilityDensity (q δ) ∧ (∀ z, q δ z ≤ max M₀ (pFW m)) ∧
      Integrable (fun z ↦ ‖z‖ ^ (2 + β) * q δ z) volume ∧
      ∫ z, ‖z‖ ^ (2 + β) * q δ z ≤ max M₁ M₂ := by
    filter_upwards [hIoo] with δ ⟨hδ0, hδ1⟩
    have hθ0 : 0 ≤ δ / δ₀ := by positivity
    have hθ1 : 0 ≤ 1 - δ / δ₀ := by linarith [(div_le_one hδ₀).mpr hδ1.le]
    have hconv : ∀ z, q δ z = (1 - δ / δ₀) * pFW z + (δ / δ₀) * p₀ z := fun z ↦ by
      dsimp [q, p₀]; rw [show δ * r z = ((δ / δ₀) * δ₀) * r z by rw [div_mul_cancel₀ δ hδ₀.ne']]
      ring
    have hfun : (fun z ↦ ‖z‖ ^ (2 + β) * q δ z) =
        fun z ↦ (1 - δ / δ₀) * (‖z‖ ^ (2 + β) * pFW z) + (δ / δ₀) * (‖z‖ ^ (2 + β) * p₀ z) :=
      funext fun z ↦ by rw [hconv z]; ring
    refine ⟨⟨fun z ↦ ?_, hpFW.integrable.add (hr.const_mul δ), ?_⟩, fun z ↦ ?_,
      hfun ▸ (hmFW.const_mul _).add (hmom₀.const_mul _), ?_⟩
    · rw [hconv z]
      exact add_nonneg (mul_nonneg hθ1 (hpFW.nonneg z)) (mul_nonneg hθ0 (hp₀.nonneg z))
    · rw [integral_add hpFW.integrable (hr.const_mul δ), hpFW.integral_eq_one,
        integral_const_mul, hr0, mul_zero, add_zero]
    · rw [hconv z]; nlinarith [(gauss_le_mean m hS z).trans (le_max_right M₀ _),
        (hM₀ z).trans (le_max_left M₀ (pFW m))]
    · rw [hfun, integral_add (hmFW.const_mul _) (hmom₀.const_mul _),
        integral_const_mul, integral_const_mul]
      nlinarith [le_max_right M₁ M₂, le_max_left M₁ M₂]
  exact tendsto_multivariateDiffEntropy_of_L1_perturbation m hS nhdsWithin_le_nhds hβ
    (p := q) (r := fun _ ↦ r) (L := ∫ z, |r z|)
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2.1) (hev.mono fun _ h ↦ h.2.2)
    (Eventually.of_forall fun _ ↦ ⟨fun _ ↦ rfl, hr, le_rfl⟩)

end PropS3Gaussian
end Papers.arxiv_2411_17692
