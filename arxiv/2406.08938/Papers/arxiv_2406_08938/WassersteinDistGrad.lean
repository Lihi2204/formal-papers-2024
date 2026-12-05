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

public import Papers.arxiv_2406_08938.WassersteinCalculus
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.TangentSpace

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Cost.Quadratic
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Tangent Wasserstein Gradient of Squared Wasserstein-2 Distance

This module proves that:
1. `idLp μ` lies in the Wasserstein tangent space `Tan_μ P₂(E)`.
2. Gradients of Brenier-type proper lower semicontinuous convex extended-real potentials `u : E →
   EReal` (when in `L²(μ)`) lie in `Tan_μ P₂(E)`.
3. For `ν₀ ≪ volume` and any quadratic optimal transport map `T_opt ∈ L²(ν₀)` from `ν₀` to `ρ`,
   `idLp ν₀ - T_opt` is the tangent Wasserstein gradient of `ν ↦ (1 / 2) * W₂²(ν, ρ)` at `ν₀`.

## Main declarations

* `Papers.«arxiv-2406.08938».idLp_mem_wassersteinTangentSpace`
* `Papers.«arxiv-2406.08938».gradient_convex_ereal_mem_wassersteinTangentSpace`
* `Papers.«arxiv-2406.08938».hasWassersteinGradAt_half_dist_sq`
* `Papers.«arxiv-2406.08938».hasTangentWassersteinGradAt_half_dist_sq`
* `Papers.«arxiv-2406.08938».exists_hasTangentWassersteinGradAt_half_dist_sq`

## Source correspondence

Read against `arXiv:2406.08938`:
* `appendix/add_results.tex` (L151–170, `lemma:bregman_w2` prerequisite
  $\nabla_{\mathcal{W}_2}\big(\frac{1}{2}\mathcal{W}_2^2(\cdot,\rho)\big) = \mathrm{id} -
  T_{\cdot}^\rho$).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti Topology
open scoped Convolution ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2406_08938

private lemma mp_integral_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {m : α → β} (hmp : MeasurePreserving m μ ν)
    {f : β → ℝ} (hf : AEStronglyMeasurable f ν) :
    ∫ x, f (m x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hf)]

private lemma l2_norm_sq_eq_integral' {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Measure α} (f : Lp E 2 ρ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ρ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq (f x))

section TangentSpaceApproximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma toDual_symm_innerSL (x : E) :
    (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ x) = x := by
  rw [(InnerProductSpace.toDual ℝ E).symm_apply_eq]; ext v; simp

omit [MeasurableSpace E] [BorelSpace E] in
private lemma hasGradientAt_half_norm_sq (x : E) :
    HasGradientAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  simpa only [one_div, inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul, add_zero] using
    (TauCeti.hasGradientAt_mul_norm_sq_add (E := E) 1 0 x).congr_of_eventuallyEq
      (.of_forall fun z ↦ by simp [div_eq_mul_inv, mul_comm])

omit [MeasurableSpace E] [BorelSpace E] in
private lemma gradient_zero_of_eventually_zero {f : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] 0) :
    ∇ f x = 0 := by
  have hfd : HasFDerivAt f 0 x :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq h
  rw [gradient, hfd.fderiv, map_zero]

/-- The identity map `idLp μ` lies in `TauCeti.wassersteinTangentSpace μ`. -/
theorem idLp_mem_wassersteinTangentSpace (μ : WassersteinSpace 2 E) :
    idLp μ ∈ TauCeti.wassersteinTangentSpace ((μ : ProbabilityMeasure E) : Measure E) := by
  let μm : Measure E := ((μ : ProbabilityMeasure E) : Measure E)
  obtain ⟨C, hC0, hC⟩ := TauCeti.exists_cutoff_fderiv_bound (E := E)
  let ρ_fn : ℕ → E → ℝ := fun n ↦ (hC 0 ((n : ℝ) + 1) (by positivity)).choose
  let ρ'_fn : ℕ → E → E →L[ℝ] ℝ :=
    fun n ↦ (hC 0 ((n : ℝ) + 1) (by positivity)).choose_spec.choose
  have hρ_spec (n : ℕ) := (hC 0 ((n : ℝ) + 1) (by positivity)).choose_spec.choose_spec
  let φ : ℕ → E → ℝ := fun n x ↦ ρ_fn n x * ((1 / 2 : ℝ) * ‖x‖ ^ 2)
  have hφ_cd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (φ n) := by
    have hq : ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
      have heq : (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = fun x : E ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ :=
        funext fun x ↦ by rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
    exact ((hρ_spec n).1 ⊤).mul hq
  have hρ_comp (n : ℕ) : HasCompactSupport (ρ_fn n) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) (2 * ((n : ℝ) + 1))) fun x hx ↦ ?_
    rw [Metric.mem_closedBall]; by_contra! hgt
    exact hx ((hρ_spec n).2.2.2.1 x hgt)
  have hφ_comp (n : ℕ) : HasCompactSupport (φ n) := (hρ_comp n).mul_right
  have hφ_mem (n : ℕ) : MemLp (∇ (φ n)) 2 μm :=
    (hφ_comp n).memLp_gradient ((hφ_cd n).of_le (by simp))
  let seq : ℕ → Lp E 2 μm := fun n ↦ (hφ_mem n).toLp (∇ (φ n))
  have hseq_mem (n : ℕ) : seq n ∈ TauCeti.wassersteinTangentSpace μm :=
    TauCeti.toLp_gradient_mem_wassersteinTangentSpace (hφ_cd n) (hφ_comp n) (hφ_mem n)
  have hgrad_ball (n : ℕ) {x : E} (hx : ‖x‖ < (n : ℝ) + 1) : ∇ (φ n) x = x := by
    have hev : φ n =ᶠ[𝓝 x] fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
      filter_upwards [Metric.ball_mem_nhds x (sub_pos.2 hx)] with z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hzn : dist z 0 ≤ (n : ℝ) + 1 := by
        rw [dist_zero_right]
        have htr : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by
          calc ‖z‖ = ‖x + (z - x)‖ := by rw [add_sub_cancel]
            _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le _ _
        linarith
      have h1 : ρ_fn n z = 1 := (hρ_spec n).2.2.1 z (Metric.mem_closedBall.2 hzn)
      dsimp only [φ]; rw [h1, one_mul]
    exact ((hasGradientAt_half_norm_sq x).congr_of_eventuallyEq hev).gradient
  have hgrad_bd (n : ℕ) (x : E) : ‖∇ (φ n) x‖ ≤ (1 + C) * ‖x‖ := by
    set r : ℝ := (n : ℝ) + 1
    have hr : 0 < r := by positivity
    rcases le_or_gt (dist x 0) (2 * r) with hle | hgt
    · rw [dist_zero_right] at hle
      have hfd : HasFDerivAt (φ n)
          (ρ_fn n x • innerSL ℝ x + ((1 / 2 : ℝ) * ‖x‖ ^ 2) • ρ'_fn n x) x := by
        have hq := (hasGradientAt_half_norm_sq x).hasFDerivAt
        have hq' : HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ x) x := by
          convert hq using 1; ext v; simp
        exact ((hρ_spec n).2.2.2.2.1 x).mul hq'
      have hgrad_eq : ∇ (φ n) x = ρ_fn n x • x +
          ((1 / 2 : ℝ) * ‖x‖ ^ 2) • (InnerProductSpace.toDual ℝ E).symm (ρ'_fn n x) := by
        rw [gradient, hfd.fderiv, map_add, map_smul, map_smul, toDual_symm_innerSL]
      rw [hgrad_eq]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖ρ_fn n x • x‖ ≤ 1 * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg ((hρ_spec n).2.1 x).1]
        exact mul_le_mul_of_nonneg_right ((hρ_spec n).2.1 x).2 (norm_nonneg x)
      have h2 : ‖((1 / 2 : ℝ) * ‖x‖ ^ 2) •
          (InnerProductSpace.toDual ℝ E).symm (ρ'_fn n x)‖ ≤ C * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map]
        calc ((1 / 2 : ℝ) * ‖x‖ ^ 2) * ‖ρ'_fn n x‖
            ≤ ((1 / 2 : ℝ) * ‖x‖ ^ 2) * (C * r⁻¹) :=
              mul_le_mul_of_nonneg_left ((hρ_spec n).2.2.2.2.2 x) (by positivity)
          _ = C * ‖x‖ * (‖x‖ / (2 * r)) := by field_simp
          _ ≤ C * ‖x‖ * 1 := by
              refine mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 hle) ?_
              exact mul_nonneg hC0 (norm_nonneg x)
          _ = C * ‖x‖ := mul_one _
      linarith
    · have hev : φ n =ᶠ[𝓝 x] 0 := by
        filter_upwards [isOpen_lt continuous_const (continuous_dist.comp₂ continuous_id
          continuous_const) |>.mem_nhds hgt] with z hz
        have h0 : ρ_fn n z = 0 := (hρ_spec n).2.2.2.1 z hz
        dsimp only [φ, Pi.zero_apply]; rw [h0, zero_mul]
      rw [gradient_zero_of_eventually_zero hev, norm_zero]; positivity
  have htend_norm : Tendsto (fun n ↦ ∫ x, ‖∇ (φ n) x - x‖ ^ 2 ∂μm) atTop (𝓝 0) := by
    have hbound_int : Integrable (fun x : E ↦ (2 + C) ^ 2 * ‖x‖ ^ 2) μm :=
      ((memLp_two_iff_integrable_sq_norm
        μ.hasFiniteMoment.memLp_id.aestronglyMeasurable).1
        μ.hasFiniteMoment.memLp_id).const_mul _
    have hlim := tendsto_integral_of_dominated_convergence
      (F := fun n x ↦ ‖∇ (φ n) x - x‖ ^ 2) (f := fun _ ↦ (0 : ℝ))
      (fun x : E ↦ (2 + C) ^ 2 * ‖x‖ ^ 2)
      (fun n ↦ ((hφ_cd n).continuous_gradient (by simp)).measurable.sub
        measurable_id |>.norm.pow_const 2 |>.aestronglyMeasurable)
      hbound_int
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hsub : ‖∇ (φ n) x - x‖ ≤ (2 + C) * ‖x‖ := by
          calc ‖∇ (φ n) x - x‖ ≤ ‖∇ (φ n) x‖ + ‖x‖ := norm_sub_le _ _
            _ ≤ (1 + C) * ‖x‖ + ‖x‖ := add_le_add (hgrad_bd n x) le_rfl
            _ = (2 + C) * ‖x‖ := by ring
        calc ‖∇ (φ n) x - x‖ ^ 2 ≤ ((2 + C) * ‖x‖) ^ 2 :=
              (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hsub
          _ = (2 + C) ^ 2 * ‖x‖ ^ 2 := by ring)
      (.of_forall fun x ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
        refine (tendsto_const_nhds (x := (0 : ℝ))).congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
        have hx : ‖x‖ < (n : ℝ) + 1 :=
          hN.trans_le (le_add_of_le_of_nonneg (Nat.cast_le.2 hn) zero_le_one)
        dsimp only; rw [hgrad_ball n hx, sub_self, norm_zero, sq, mul_zero])
    simpa only [integral_zero] using hlim
  have htend_lp : Tendsto seq atTop (𝓝 (idLp μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : Tendsto (fun n ↦ ‖seq n - idLp μ‖ ^ 2) atTop (𝓝 0) := by
      refine htend_norm.congr fun n ↦ ?_
      rw [l2_norm_sq_eq_integral']
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (seq n) (idLp μ), (hφ_mem n).coeFn_toLp,
        idLp_ae_eq μ] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2, id_eq]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hnorm_sq.sqrt
  exact (TauCeti.isClosed_wassersteinTangentSpace μm).mem_of_tendsto htend_lp
    (.of_forall hseq_mem)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma epigraph_convex_gradient_le {u : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hbot : ∀ x, u x ≠ ⊥)
    {z x : E} (hz_nbhd : ∀ᶠ z' in 𝓝 z, u z' ≠ ⊤)
    (hz_diff : DifferentiableAt ℝ (fun z' ↦ (u z').toReal) z) (hx : u x ≠ ⊤) :
    (u z).toReal + ⟪∇ (fun w ↦ (u w).toReal) z, x - z⟫_ℝ ≤ (u x).toReal := by
  have hz_ntop : u z ≠ ⊤ := hz_nbhd.self_of_nhds
  have hmem_z : (z, (u z).toReal) ∈ {p : E × ℝ | u p.1 ≤ p.2} := by
    simp only [mem_ofPred_eq, EReal.coe_toReal hz_ntop (hbot z), le_rfl]
  have hmem_x : (x, (u x).toReal) ∈ {p : E × ℝ | u p.1 ≤ p.2} := by
    simp only [mem_ofPred_eq, EReal.coe_toReal hx (hbot x), le_rfl]
  have hline : Tendsto (fun t : ℝ ↦ z + t • (x - z)) (𝓝[>] 0) (𝓝 z) := by
    have h0 : ContinuousAt (fun t : ℝ ↦ z + t • (x - z)) 0 := by fun_prop
    simpa using h0.continuousWithinAt.tendsto
  have hslope_le : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ((u (z + t • (x - z))).toReal - (u z).toReal) / t ≤ (u x).toReal - (u z).toReal := by
    filter_upwards [hline.eventually hz_nbhd, Ioo_mem_nhdsGT zero_lt_one] with t ht_ntop ht
    have hcomb : (1 - t) • (z, (u z).toReal) + t • (x, (u x).toReal) ∈
        {p : E × ℝ | u p.1 ≤ p.2} :=
      hconv hmem_z hmem_x (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
    have hpt : (1 - t) • z + t • x = z + t • (x - z) := by module
    rw [hpt, ← EReal.coe_toReal ht_ntop (hbot _), EReal.coe_le_coe_iff] at hcomb
    rw [div_le_iff₀ ht.1]; linarith
  have hderiv : HasDerivAt (fun t : ℝ ↦ (u (z + t • (x - z))).toReal)
      ⟪∇ (fun w ↦ (u w).toReal) z, x - z⟫_ℝ 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ z + t • (x - z)) (x - z) 0 := by
      have h0 : HasDerivAt (fun t : ℝ ↦ z + t • (x - z)) ((1 : ℝ) • (x - z)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const (x - z)).const_add z
      simpa only [one_smul] using h0
    have hcomp := (hz_diff.hasGradientAt.hasFDerivAt).comp_hasDerivAt_of_eq 0 hl (by simp)
    rw [InnerProductSpace.toDual_apply_apply] at hcomp; exact hcomp
  have htend : Tendsto (fun t : ℝ ↦ ((u (z + t • (x - z))).toReal - (u z).toReal) / t)
      (𝓝[>] 0) (𝓝 ⟪∇ (fun w ↦ (u w).toReal) z, x - z⟫_ℝ) := by
    simpa only [slope_def_field, zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul]
      using hderiv.tendsto_slope_zero_right
  have hle := le_of_tendsto htend hslope_le; linarith

private lemma convexOn_normed_convolution {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (ρ : ContDiffBump (0 : E)) :
    ConvexOn ℝ Set.univ ((ρ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) := by
  have hi : ConvolutionExists (ρ.normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    ρ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (ContinuousLinearMap.lsmul ℝ ℝ) ρ.integrable_normed.locallyIntegrable hf_cont
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hpt : ∀ t : E, ρ.normed volume t * f (a • x + b • y - t) ≤
      a * (ρ.normed volume t * f (x - t)) + b * (ρ.normed volume t * f (y - t)) := fun t ↦ by
    have harg : a • x + b • y - t = a • (x - t) + b • (y - t) := by
      calc a • x + b • y - t = a • x + b • y - (a + b) • t := by rw [hab, one_smul]
        _ = a • (x - t) + b • (y - t) := by module
    rw [harg]
    have hc := hf_conv.2 (mem_univ (x - t)) (mem_univ (y - t)) ha hb hab
    simp only [smul_eq_mul] at hc
    have hmul := mul_le_mul_of_nonneg_left hc (ρ.nonneg_normed (μ := volume) t); linarith
  have hInt : Integrable (fun t ↦ a * (ρ.normed volume t * f (x - t)) +
      b * (ρ.normed volume t * f (y - t))) volume :=
    ((hi x).integrable.const_mul a).add ((hi y).integrable.const_mul b)
  have hmono := integral_mono (hi (a • x + b • y)).integrable hInt hpt
  have hadd := integral_add ((hi x).integrable.const_mul a) ((hi y).integrable.const_mul b)
  dsimp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hmono hadd
  rw [hadd, integral_const_mul, integral_const_mul] at hmono; exact hmono

private lemma gradient_cutoff_mem_wassersteinTangentSpace (μ : Measure E) [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f) {R : ℝ} (hR : 0 ≤ R)
    (hf_lip : LipschitzWith R.toNNReal f) :
    ∃ hm : MemLp (∇ f) 2 μ, hm.toLp (∇ f) ∈ TauCeti.wassersteinTangentSpace μ := by
  have hf_grad_bd : ∀ x : E, ‖∇ f x‖ ≤ R := fun x ↦ by
    have hl : ‖fderiv ℝ f x‖ ≤ (R.toNNReal : ℝ) := norm_fderiv_le_of_lipschitz ℝ hf_lip
    rw [Real.coe_toNNReal R hR] at hl; rwa [gradient, LinearIsometryEquiv.norm_map]
  have hf_mem : MemLp (∇ f) 2 μ :=
    MemLp.of_bound ((hf_cd.continuous_gradient (by simp)).aestronglyMeasurable) R
      (.of_forall hf_grad_bd)
  refine ⟨hf_mem, ?_⟩
  obtain ⟨C, hC0, hC⟩ := TauCeti.exists_cutoff_fderiv_bound (E := E)
  let χ : ℕ → E → ℝ := fun M ↦ (hC 0 ((M : ℝ) + 1) (by positivity)).choose
  let χ' : ℕ → E → E →L[ℝ] ℝ :=
    fun M ↦ (hC 0 ((M : ℝ) + 1) (by positivity)).choose_spec.choose
  have hχ_spec (M : ℕ) := (hC 0 ((M : ℝ) + 1) (by positivity)).choose_spec.choose_spec
  let g : ℕ → E → ℝ := fun M x ↦ χ M x * f x
  have hg_cd (M : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (g M) := ((hχ_spec M).1 ⊤).mul hf_cd
  have hχ_comp (M : ℕ) : HasCompactSupport (χ M) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) (2 * ((M : ℝ) + 1))) fun x hx ↦ ?_
    rw [Metric.mem_closedBall]; by_contra! hgt; exact hx ((hχ_spec M).2.2.2.1 x hgt)
  have hg_comp (M : ℕ) : HasCompactSupport (g M) := (hχ_comp M).mul_right
  have hg_mem (M : ℕ) : MemLp (∇ (g M)) 2 μ :=
    (hg_comp M).memLp_gradient ((hg_cd M).of_le (by simp))
  let seq : ℕ → Lp E 2 μ := fun M ↦ (hg_mem M).toLp (∇ (g M))
  have hseq_mem (M : ℕ) : seq M ∈ TauCeti.wassersteinTangentSpace μ :=
    TauCeti.toLp_gradient_mem_wassersteinTangentSpace (hg_cd M) (hg_comp M) (hg_mem M)
  have hgrad_ball (M : ℕ) {x : E} (hx : ‖x‖ < (M : ℝ) + 1) : ∇ (g M) x = ∇ f x := by
    have hev : g M =ᶠ[𝓝 x] f := by
      filter_upwards [Metric.ball_mem_nhds x (sub_pos.2 hx)] with z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hzn : dist z 0 ≤ (M : ℝ) + 1 := by
        rw [dist_zero_right]
        have htr : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by
          calc ‖z‖ = ‖x + (z - x)‖ := by rw [add_sub_cancel]
            _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le _ _
        linarith
      have h1 : χ M z = 1 := (hχ_spec M).2.2.1 z (Metric.mem_closedBall.2 hzn)
      dsimp only [g]; rw [h1, one_mul]
    exact (((hf_cd.differentiable (by simp) x).hasGradientAt).congr_of_eventuallyEq hev).gradient
  let B : ℝ := R + C * (|f 0| + 2 * R)
  have hB0 : 0 ≤ B := by positivity
  have hgrad_bd (M : ℕ) (x : E) : ‖∇ (g M) x‖ ≤ B := by
    set r : ℝ := (M : ℝ) + 1
    have hr1 : 1 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have hr : 0 < r := by positivity
    rcases le_or_gt (dist x 0) (2 * r) with hle | hgt
    · rw [dist_zero_right] at hle
      have hfd : HasFDerivAt (g M) (χ M x • fderiv ℝ f x + f x • χ' M x) x :=
        ((hχ_spec M).2.2.2.2.1 x).mul ((hf_cd.differentiable (by simp) x).hasFDerivAt)
      have hgrad_eq : ∇ (g M) x =
          χ M x • ∇ f x + f x • (InnerProductSpace.toDual ℝ E).symm (χ' M x) := by
        rw [gradient, hfd.fderiv, map_add, map_smul, map_smul, gradient]
      have hfx_bd : |f x| ≤ |f 0| + R * (2 * r) := by
        have hdl := hf_lip.dist_le_mul x 0
        rw [Real.coe_toNNReal R hR, dist_zero_right, Real.dist_eq] at hdl
        have habs : |f x| ≤ |f 0| + |f x - f 0| := by
          simpa only [add_sub_cancel] using abs_add_le (f 0) (f x - f 0)
        linarith [mul_le_mul_of_nonneg_left hle hR]
      rw [hgrad_eq]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖χ M x • ∇ f x‖ ≤ R := by
        rw [norm_smul, Real.norm_of_nonneg ((hχ_spec M).2.1 x).1]
        exact (mul_le_mul ((hχ_spec M).2.1 x).2 (hf_grad_bd x) (norm_nonneg _) zero_le_one).trans
          (by rw [one_mul])
      have h2 : ‖f x • (InnerProductSpace.toDual ℝ E).symm (χ' M x)‖ ≤ C * (|f 0| + 2 * R) := by
        rw [norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map]
        calc |f x| * ‖χ' M x‖
            ≤ (|f 0| + R * (2 * r)) * (C * r⁻¹) :=
              mul_le_mul hfx_bd ((hχ_spec M).2.2.2.2.2 x) (norm_nonneg _) (by positivity)
          _ = C * (|f 0| * r⁻¹ + 2 * R * (r * r⁻¹)) := by ring
          _ ≤ C * (|f 0| * 1 + 2 * R * 1) := by
              refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC0
              · exact mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hr1) (abs_nonneg _)
              · rw [mul_inv_cancel₀ hr.ne']
          _ = C * (|f 0| + 2 * R) := by ring
      linarith
    · have hev : g M =ᶠ[𝓝 x] 0 := by
        filter_upwards [isOpen_lt continuous_const (continuous_dist.comp₂ continuous_id
          continuous_const) |>.mem_nhds hgt] with z hz
        have h0 : χ M z = 0 := (hχ_spec M).2.2.2.1 z hz
        dsimp only [g, Pi.zero_apply]; rw [h0, zero_mul]
      rw [gradient_zero_of_eventually_zero hev, norm_zero]; exact hB0
  have htend_norm : Tendsto (fun M ↦ ∫ x, ‖∇ (g M) x - ∇ f x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence
      (F := fun M x ↦ ‖∇ (g M) x - ∇ f x‖ ^ 2) (f := fun _ ↦ (0 : ℝ))
      (fun _ : E ↦ (B + R) ^ 2)
      (fun M ↦ ((hg_cd M).continuous_gradient (by simp)).measurable.sub
        (hf_cd.continuous_gradient (by simp)).measurable
        |>.norm.pow_const 2 |>.aestronglyMeasurable)
      (integrable_const (μ := μ) ((B + R) ^ 2))
      (fun M ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hsub : ‖∇ (g M) x - ∇ f x‖ ≤ B + R :=
          (norm_sub_le _ _).trans (add_le_add (hgrad_bd M x) (hf_grad_bd x))
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hsub)
      (.of_forall fun x ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
        refine (tendsto_const_nhds (x := (0 : ℝ))).congr' (eventually_atTop.2 ⟨N, fun M hM ↦ ?_⟩)
        have hx : ‖x‖ < (M : ℝ) + 1 :=
          hN.trans_le (le_add_of_le_of_nonneg (Nat.cast_le.2 hM) zero_le_one)
        dsimp only
        rw [hgrad_ball M hx, sub_self, norm_zero, sq, mul_zero])
    simpa only [integral_zero] using hlim
  have htend_lp : Tendsto seq atTop (𝓝 (hf_mem.toLp (∇ f))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : Tendsto (fun M ↦ ‖seq M - hf_mem.toLp (∇ f)‖ ^ 2) atTop (𝓝 0) := by
      refine htend_norm.congr fun M ↦ ?_
      rw [l2_norm_sq_eq_integral']
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (seq M) (hf_mem.toLp (∇ f)), (hg_mem M).coeFn_toLp,
        hf_mem.coeFn_toLp] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hnorm_sq.sqrt
  exact (TauCeti.isClosed_wassersteinTangentSpace μ).mem_of_tendsto htend_lp (.of_forall hseq_mem)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_smooth_approx_truncated {u : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hbot : ∀ x, u x ≠ ⊥)
    {D : Set E}
    (hD : ∀ z ∈ D, (∀ᶠ z' in 𝓝 z, u z' ≠ ⊤) ∧ DifferentiableAt ℝ (fun z' ↦ (u z').toReal) z)
    {x₀ : E} (hx₀ : x₀ ∈ D)
    {R : ℝ} (hR : max 1 ‖∇ (fun w ↦ (u w).toReal) x₀‖ ≤ R) :
    let T_fn : E → E := ∇ fun x ↦ (u x).toReal
    let A : Set E := {z : E | z ∈ D ∧ ‖T_fn z‖ ≤ R}
    ∃ seq : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (seq n)) ∧
      (∀ n, LipschitzWith R.toNNReal (seq n)) ∧
      (∀ n x, ‖∇ (seq n) x‖ ≤ R) ∧
      (∀ x ∈ A, Tendsto (fun n ↦ ∇ (seq n) x) atTop (𝓝 (T_fn x))) := by
  intro T_fn A
  have hR0 : 0 ≤ R := (le_trans zero_le_one (le_max_left _ _)).trans hR
  have hx₀A : x₀ ∈ A := ⟨hx₀, (le_max_right _ _).trans hR⟩
  have hAne : Nonempty A := ⟨⟨x₀, hx₀A⟩⟩
  let u_R : E → ℝ := fun x ↦
    sSup (Set.range fun z : A ↦ (u z.1).toReal + ⟪T_fn z.1, x - z.1⟫_ℝ)
  have hbdd (x : E) :
      BddAbove (Set.range fun z : A ↦ (u z.1).toReal + ⟪T_fn z.1, x - z.1⟫_ℝ) := by
    refine ⟨(u x₀).toReal + R * ‖x - x₀‖, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hle := epigraph_convex_gradient_le hconv hbot (hD z.1 z.2.1).1 (hD z.1 z.2.1).2
      (hD x₀ hx₀).1.self_of_nhds
    have hsplit : x - z.1 = (x₀ - z.1) + (x - x₀) := by abel
    dsimp only
    rw [hsplit, inner_add_right]
    have hcs := (le_abs_self ⟪T_fn z.1, x - x₀⟫_ℝ).trans (abs_real_inner_le_norm _ _)
    have hmul := mul_le_mul_of_nonneg_right z.2.2 (norm_nonneg (x - x₀))
    linarith
  have huR_conv : ConvexOn ℝ Set.univ u_R := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨z, rfl⟩
    have harg : a • x + b • y - z.1 = a • (x - z.1) + b • (y - z.1) := by
      calc a • x + b • y - z.1 = a • x + b • y - (a + b) • z.1 := by rw [hab, one_smul]
        _ = a • (x - z.1) + b • (y - z.1) := by module
    have hx_le : (u z.1).toReal + ⟪T_fn z.1, x - z.1⟫_ℝ ≤ u_R x :=
      le_csSup (hbdd x) ⟨z, rfl⟩
    have hy_le : (u z.1).toReal + ⟪T_fn z.1, y - z.1⟫_ℝ ≤ u_R y :=
      le_csSup (hbdd y) ⟨z, rfl⟩
    dsimp only
    rw [harg, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left hx_le ha
    have h2 := mul_le_mul_of_nonneg_left hy_le hb
    have h0 : a * (u z.1).toReal + b * (u z.1).toReal = (u z.1).toReal := by
      rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul]; linarith
  have huR_lip : LipschitzWith R.toNNReal u_R := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal R hR0, Real.dist_eq]
    have hxy (a b : E) : u_R a - u_R b ≤ R * dist a b := by
      have hs : u_R a ≤ u_R b + R * dist a b := by
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨z, rfl⟩
        have hb_le : (u z.1).toReal + ⟪T_fn z.1, b - z.1⟫_ℝ ≤ u_R b :=
          le_csSup (hbdd b) ⟨z, rfl⟩
        have hsp : a - z.1 = (b - z.1) + (a - b) := by abel
        have hcs := (le_abs_self ⟪T_fn z.1, a - b⟫_ℝ).trans (abs_real_inner_le_norm _ _)
        have hmul := mul_le_mul_of_nonneg_right z.2.2 (norm_nonneg (a - b))
        dsimp only; rw [hsp, inner_add_right]; rw [← dist_eq_norm] at hcs hmul; linarith
      linarith
    have hyx : u_R y - u_R x ≤ R * dist x y := by simpa only [dist_comm] using hxy y x
    exact abs_le.2 ⟨by linarith, hxy x y⟩
  have huR_fderiv {x : E} (hx : x ∈ A) : HasFDerivAt u_R (innerSL ℝ (T_fn x)) x := by
    have hsup : u_R x = (u x).toReal := by
      refine le_antisymm ?_ ?_
      · refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨z, rfl⟩
        exact epigraph_convex_gradient_le hconv hbot (hD z.1 z.2.1).1 (hD z.1 z.2.1).2
          (hD x hx.1).1.self_of_nhds
      · simpa only [sub_self, inner_zero_right, add_zero] using
          le_csSup (hbdd x) ⟨⟨x, hx⟩, rfl⟩
    have h_diff := (hD x hx.1).2.hasGradientAt.hasFDerivAt
    have h_diff' : HasFDerivAt (fun y ↦ (u y).toReal) (innerSL ℝ (T_fn x)) x := by
      convert h_diff using 1; ext v; simp [T_fn]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h_diff' ⊢
    rw [Asymptotics.isLittleO_iff] at h_diff' ⊢
    intro c hc
    have h_ev : ∀ᶠ h in 𝓝 (0 : E), u (x + h) ≠ ⊤ := by
      have hc_add : ContinuousAt (fun h : E ↦ x + h) 0 := continuousAt_const.add continuousAt_id
      have ht := hc_add.tendsto; rw [add_zero] at ht; exact ht.eventually (hD x hx.1).1
    filter_upwards [h_diff' hc, h_ev] with h hh hntop
    have hlo : (u x).toReal + ⟪T_fn x, (x + h) - x⟫_ℝ ≤ u_R (x + h) :=
      le_csSup (hbdd (x + h)) ⟨⟨x, hx⟩, rfl⟩
    rw [add_sub_cancel_left] at hlo
    have hhi : u_R (x + h) ≤ (u (x + h)).toReal := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨z, rfl⟩
      exact epigraph_convex_gradient_le hconv hbot (hD z.1 z.2.1).1 (hD z.1 z.2.1).2 hntop
    rw [Real.norm_eq_abs] at hh ⊢; rw [hsup]
    simp only [innerSL_apply_apply] at hh ⊢
    have h0 : 0 ≤ u_R (x + h) - (u x).toReal - ⟪T_fn x, h⟫_ℝ := by linarith
    have hle1 : u_R (x + h) - (u x).toReal - ⟪T_fn x, h⟫_ℝ ≤
        (u (x + h)).toReal - (u x).toReal - ⟪T_fn x, h⟫_ℝ := by linarith
    rw [abs_of_nonneg h0]; exact hle1.trans ((le_abs_self _).trans hh)
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let bump : ℕ → ContDiffBump (0 : E) := fun n ↦ ContDiffBump.shrinking (c := (0 : E)) one_pos n
  let seq : ℕ → E → ℝ :=
    fun n ↦ ((bump n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u_R
  have hseq_cd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (seq n) :=
    (bump n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((bump n).contDiff_normed (n := ⊤)) huR_lip.continuous.locallyIntegrable
  have hseq_lip (n : ℕ) : LipschitzWith R.toNNReal (seq n) := huR_lip.normed_convolution (bump n)
  have hseq_conv (n : ℕ) : ConvexOn ℝ Set.univ (seq n) :=
    convexOn_normed_convolution huR_conv huR_lip.continuous (bump n)
  have hseq_bd (n : ℕ) (x : E) : ‖∇ (seq n) x‖ ≤ R := by
    have hl : ‖fderiv ℝ (seq n) x‖ ≤ (R.toNNReal : ℝ) :=
      norm_fderiv_le_of_lipschitz ℝ (hseq_lip n)
    rw [Real.coe_toNNReal R hR0] at hl; rwa [gradient, LinearIsometryEquiv.norm_map]
  have hu_tend : TendstoUniformly seq u_R atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution
      (ContDiffBump.tendsto_rOut_shrinking (c := (0 : E)) one_pos)
      huR_lip.uniformContinuous
  have hseq_tend (x : E) (hx : x ∈ A) : Tendsto (fun n ↦ ∇ (seq n) x) atTop (𝓝 (T_fn x)) := by
    have hinner_tend (v : E) : Tendsto (fun n ↦ ⟪∇ (seq n) x, v⟫_ℝ) atTop (𝓝 ⟪T_fn x, v⟫_ℝ) := by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      rw [Metric.tendsto_atTop]; intro ε hε
      have hfd := huR_fderiv hx
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hfd
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.1
        (hfd (c := ε / (4 * ‖v‖)) (by positivity))
      set t : ℝ := δ / (2 * ‖v‖)
      have ht_pos : 0 < t := by positivity
      have h_norm_tv : ‖t • v‖ < δ := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc t * ‖v‖ = δ / 2 := by dsimp only [t]; field_simp
          _ < δ := half_lt_self hδ
      have h_norm_neg : ‖(-t) • v‖ < δ := by
        rwa [norm_smul, Real.norm_eq_abs, abs_neg, ← Real.norm_eq_abs, ← norm_smul]
      have hp := hδ_ball (by simpa only [dist_zero_right] using h_norm_tv)
      have hn := hδ_ball (by simpa only [dist_zero_right] using h_norm_neg)
      rw [innerSL_apply_apply, real_inner_smul_right] at hp hn
      rw [show ‖t • v‖ = t * ‖v‖ by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]] at hp
      rw [show ‖(-t) • v‖ = t * ‖v‖ by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht_pos.le]] at hn
      have h_upper_u : (u_R (x + t • v) - u_R x) / t ≤ ⟪T_fn x, v⟫_ℝ + ε / 4 := by
        have h1 := (abs_le.1 hp).2; rw [div_le_iff₀ ht_pos]
        have hmul : ε / (4 * ‖v‖) * (t * ‖v‖) = (ε / 4) * t := by field_simp
        linarith
      have h_lower_u : ⟪T_fn x, v⟫_ℝ - ε / 4 ≤ (u_R x - u_R (x + (-t) • v)) / t := by
        have h1 := (abs_le.1 hn).2; rw [le_div_iff₀ ht_pos]
        have hmul : ε / (4 * ‖v‖) * (t * ‖v‖) = (ε / 4) * t := by field_simp
        linarith
      have hp_unif := hu_tend.tendsto_at (x + t • v)
      have hx_unif := hu_tend.tendsto_at x
      have hm_unif := hu_tend.tendsto_at (x + (-t) • v)
      rw [Metric.tendsto_atTop] at hp_unif hx_unif hm_unif
      obtain ⟨N₁, hN₁⟩ := hp_unif (t * ε / 4) (by positivity)
      obtain ⟨N₂, hN₂⟩ := hx_unif (t * ε / 4) (by positivity)
      obtain ⟨N₃, hN₃⟩ := hm_unif (t * ε / 4) (by positivity)
      refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
      have hn1 := abs_lt.1 (by
        simpa only [Real.dist_eq] using hN₁ n (le_trans (le_max_left _ _) hn))
      have hn2 := abs_lt.1 (by
        simpa only [Real.dist_eq] using
          hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn))
      have hn3 := abs_lt.1 (by
        simpa only [Real.dist_eq] using
          hN₃ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn))
      have hconv_n := hseq_conv n
      have hdiff_n : Differentiable ℝ (seq n) := (hseq_cd n).differentiable (by simp)
      have hsec (y : E) : seq n x + ⟪∇ (seq n) x, y - x⟫_ℝ ≤ seq n y := by
        have hnn := (convexOn_iff_gateauxBregmanDiv_nonneg fun z ↦
          (hdiff_n z).hasFDerivAt.hasGateauxDerivAt.gateauxDifferentiableAt).1 hconv_n y x
        rw [gateauxBregmanDiv_def, gateauxGrad_eq_gradient (hdiff_n x)] at hnn; linarith
      have hsec_pos : seq n x + t * ⟪∇ (seq n) x, v⟫_ℝ ≤ seq n (x + t • v) := by
        simpa only [add_sub_cancel_left, real_inner_smul_right] using hsec (x + t • v)
      have hsec_neg : seq n x - t * ⟪∇ (seq n) x, v⟫_ℝ ≤ seq n (x + (-t) • v) := by
        simpa only [add_sub_cancel_left, real_inner_smul_right, neg_mul,
          ← sub_eq_add_neg] using hsec (x + (-t) • v)
      have h_upper_n : ⟪∇ (seq n) x, v⟫_ℝ ≤ (seq n (x + t • v) - seq n x) / t :=
        (le_div_iff₀ ht_pos).2 (by linarith)
      have h_lower_n : (seq n x - seq n (x + (-t) • v)) / t ≤ ⟪∇ (seq n) x, v⟫_ℝ :=
        (div_le_iff₀ ht_pos).2 (by linarith)
      have h_up_diff : (seq n (x + t • v) - seq n x) / t <
          (u_R (x + t • v) - u_R x) / t + ε / 2 := by
        rw [div_lt_iff₀ ht_pos, show ((u_R (x + t • v) - u_R x) / t + ε / 2) * t =
          u_R (x + t • v) - u_R x + 2 * (t * ε / 4) by field_simp; ring]; linarith
      have h_lo_diff : (u_R x - u_R (x + (-t) • v)) / t - ε / 2 <
          (seq n x - seq n (x + (-t) • v)) / t := by
        rw [lt_div_iff₀ ht_pos, show ((u_R x - u_R (x + (-t) • v)) / t - ε / 2) * t =
          u_R x - u_R (x + (-t) • v) - 2 * (t * ε / 4) by field_simp; ring]; linarith
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    let b := stdOrthonormalBasis ℝ E
    have hsum : (fun n ↦ ∇ (seq n) x) = fun n ↦ ∑ i, ⟪b i, ∇ (seq n) x⟫_ℝ • b i :=
      funext fun n ↦ (b.sum_repr' (∇ (seq n) x)).symm
    have hsum_T : T_fn x = ∑ i, ⟪b i, T_fn x⟫_ℝ • b i := (b.sum_repr' (T_fn x)).symm
    rw [hsum, hsum_T]
    have hfin_sum : ∀ s : Finset _,
        Tendsto (fun n ↦ ∑ i ∈ s, ⟪b i, ∇ (seq n) x⟫_ℝ • b i) atTop
          (𝓝 (∑ i ∈ s, ⟪b i, T_fn x⟫_ℝ • b i)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have hba : Tendsto (fun n ↦ ⟪b a, ∇ (seq n) x⟫_ℝ) atTop (𝓝 ⟪b a, T_fn x⟫_ℝ) := by
          simpa only [real_inner_comm] using hinner_tend (b a)
        exact (hba.smul_const (b a)).add ih
    exact hfin_sum Finset.univ
  exact ⟨seq, hseq_cd, hseq_lip, hseq_bd, hseq_tend⟩

/-- Every `L²(μ)`-integrable gradient `∇ u` of a proper lower semicontinuous convex potential
`u : E → EReal` lies in `TauCeti.wassersteinTangentSpace μ`. -/
theorem gradient_convex_ereal_mem_wassersteinTangentSpace (μ : Measure E) [IsProbabilityMeasure μ]
    {u : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2})
    (hbot : ∀ x, u x ≠ ⊥)
    (hdiff : ∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x)
    (hm : MemLp (∇ fun x ↦ (u x).toReal) 2 μ) :
    hm.toLp (∇ fun x ↦ (u x).toReal) ∈ TauCeti.wassersteinTangentSpace μ := by
  let T_fn : E → E := ∇ fun x ↦ (u x).toReal
  let D : Set E := {x | (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x}
  have hD_ae : ∀ᵐ x ∂μ, x ∈ D := hdiff
  obtain ⟨x₀, hx₀⟩ := hD_ae.exists
  have hT_sq : Integrable (fun x : E ↦ ‖T_fn x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have hD_meas : MeasurableSet D := by
    have h1 : IsOpen {x : E | ∀ᶠ x' in 𝓝 x, u x' ≠ ⊤} := by
      rw [isOpen_iff_eventually]; exact fun _ hx ↦ hx.eventually_nhds
    have h2 : MeasurableSet {x : E | DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x} :=
      measurableSet_of_differentiableAt ℝ (fun x' ↦ (u x').toReal)
    exact h1.measurableSet.inter h2
  have hT_meas : Measurable T_fn := TauCeti.measurable_gradient _
  have happrox : ∀ k : ℕ, ∃ w : Lp E 2 μ,
      w ∈ TauCeti.wassersteinTangentSpace μ ∧
      ‖w - hm.toLp T_fn‖ ^ 2 ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k
    set ε : ℝ := (1 : ℝ) / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have htail_lim : Tendsto (fun m : ℕ ↦
        ∫ x, ({z : E | z ∈ D ∧ (m : ℝ) < ‖T_fn z‖}.indicator
          fun z ↦ 4 * ‖T_fn z‖ ^ 2) x ∂μ) atTop (𝓝 0) := by
      have hlim := tendsto_integral_of_dominated_convergence
        (F := fun (m : ℕ) (x : E) ↦ ({z : E | z ∈ D ∧ (m : ℝ) < ‖T_fn z‖}.indicator
          fun z ↦ 4 * ‖T_fn z‖ ^ 2) x)
        (f := fun _ ↦ (0 : ℝ)) (fun x : E ↦ 4 * ‖T_fn x‖ ^ 2)
        (fun m ↦ ((hT_sq.const_mul 4).indicator
          (hD_meas.inter (measurableSet_lt measurable_const hT_meas.norm))).aestronglyMeasurable)
        (hT_sq.const_mul 4)
        (fun m ↦ .of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)]
          exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ by positivity) _)
        (.of_forall fun x ↦ by
          obtain ⟨M, hM⟩ := exists_nat_gt ‖T_fn x‖
          refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨M, fun m hm_ge ↦ ?_⟩)
          have hnmem : x ∉ {z : E | z ∈ D ∧ (m : ℝ) < ‖T_fn z‖} := fun h ↦
            absurd h.2 (not_lt.2 (hM.trans_le (Nat.cast_le.2 hm_ge)).le)
          dsimp only; rw [Set.indicator_of_notMem hnmem])
      simpa only [integral_zero] using hlim
    obtain ⟨m, hm_tail⟩ := Metric.tendsto_atTop.1 htail_lim (ε / 2) (by positivity)
    set R : ℝ := max (max 1 ‖T_fn x₀‖) (m : ℝ)
    have hR0 : 0 ≤ R := (le_trans zero_le_one (le_max_left _ _)).trans (le_max_left _ _)
    have hR_x₀ : max 1 ‖T_fn x₀‖ ≤ R := le_max_left _ _
    obtain ⟨seq, hseq_cd, hseq_lip, hseq_bd, hseq_tend⟩ :=
      exists_smooth_approx_truncated hconv hbot (fun _ hz ↦ hz) hx₀ hR_x₀
    let A : Set E := {z : E | z ∈ D ∧ ‖T_fn z‖ ≤ R}
    have hA_meas : MeasurableSet A :=
      hD_meas.inter (measurableSet_le hT_meas.norm measurable_const)
    have hAR_lim : Tendsto (fun n ↦ ∫ x, (A.indicator
        (fun z ↦ ‖∇ (seq n) z - T_fn z‖ ^ 2)) x ∂μ) atTop (𝓝 0) := by
      have hbd_int : Integrable (fun z : E ↦ 2 * R ^ 2 + 2 * ‖T_fn z‖ ^ 2) μ :=
        (integrable_const (2 * R ^ 2)).add (hT_sq.const_mul 2)
      have hlim := tendsto_integral_of_dominated_convergence
        (F := fun n x ↦ A.indicator (fun z ↦ ‖∇ (seq n) z - T_fn z‖ ^ 2) x)
        (f := fun _ ↦ (0 : ℝ)) (fun z : E ↦ 2 * R ^ 2 + 2 * ‖T_fn z‖ ^ 2)
        (fun n ↦ AEStronglyMeasurable.indicator
          (((hseq_cd n).continuous_gradient (by simp)).measurable.sub hT_meas
            |>.norm.pow_const 2 |>.aestronglyMeasurable) hA_meas)
        hbd_int
        (fun n ↦ .of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
          refine (Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ sq_nonneg _) _).trans ?_
          have h1 : ‖∇ (seq n) z - T_fn z‖ ^ 2 ≤ (‖∇ (seq n) z‖ + ‖T_fn z‖) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (norm_sub_le _ _)
          have hsq_bd : ‖∇ (seq n) z‖ ^ 2 ≤ R ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) hR0).2 (hseq_bd n z)
          nlinarith [h1, hsq_bd, sq_nonneg (‖∇ (seq n) z‖ - ‖T_fn z‖)])
        (.of_forall fun z ↦ by
          by_cases hz : z ∈ A
          · simp only [Set.indicator_of_mem hz]
            have ht := ((hseq_tend z hz).sub
              (tendsto_const_nhds (x := ∇ (fun x ↦ (u x).toReal) z))).norm.pow 2
            simpa only [sub_self, norm_zero, sq, mul_zero] using ht
          · simp only [Set.indicator_of_notMem hz, tendsto_const_nhds])
      simpa only [integral_zero] using hlim
    obtain ⟨n, hn_head⟩ := Metric.tendsto_atTop.1 hAR_lim (ε / 2) (by positivity)
    obtain ⟨hmem_n, htan_n⟩ := gradient_cutoff_mem_wassersteinTangentSpace μ
      (hseq_cd n) hR0 (hseq_lip n)
    refine ⟨hmem_n.toLp (∇ (seq n)), htan_n, ?_⟩
    rw [l2_norm_sq_eq_integral']
    have hcoe : (fun x ↦ ‖(hmem_n.toLp (∇ (seq n)) - hm.toLp T_fn) x‖ ^ 2) =ᵐ[μ]
        fun x ↦ ‖∇ (seq n) x - T_fn x‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub (hmem_n.toLp (∇ (seq n))) (hm.toLp T_fn),
        hmem_n.coeFn_toLp, hm.coeFn_toLp] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    rw [integral_congr_ae hcoe]
    have hle_ae : (fun x : E ↦ ‖∇ (seq n) x - T_fn x‖ ^ 2) ≤ᵐ[μ]
        fun x : E ↦ A.indicator (fun z ↦ ‖∇ (seq n) z - T_fn z‖ ^ 2) x +
          ({z : E | z ∈ D ∧ (m : ℝ) < ‖T_fn z‖}.indicator
            fun z ↦ 4 * ‖T_fn z‖ ^ 2) x := by
      filter_upwards [hD_ae] with x hxD
      by_cases hxA : x ∈ A
      · rw [Set.indicator_of_mem hxA]
        exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
      · have hxgt : R < ‖T_fn x‖ := lt_of_not_ge fun hle ↦ hxA ⟨hxD, hle⟩
        have hxm : (m : ℝ) < ‖T_fn x‖ := (le_max_right _ _).trans_lt hxgt
        rw [Set.indicator_of_notMem hxA, zero_add,
          Set.indicator_of_mem (⟨hxD, hxm⟩ : x ∈ {z : E | z ∈ D ∧ (m : ℝ) < ‖T_fn z‖}) _]
        have htri : ‖∇ (seq n) x - T_fn x‖ ≤ 2 * ‖T_fn x‖ := by
          calc ‖∇ (seq n) x - T_fn x‖ ≤ ‖∇ (seq n) x‖ + ‖T_fn x‖ := norm_sub_le _ _
            _ ≤ R + ‖T_fn x‖ := add_le_add (hseq_bd n x) le_rfl
            _ ≤ ‖T_fn x‖ + ‖T_fn x‖ := add_le_add hxgt.le le_rfl
            _ = 2 * ‖T_fn x‖ := by ring
        calc ‖∇ (seq n) x - T_fn x‖ ^ 2 ≤ (2 * ‖T_fn x‖) ^ 2 :=
              (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 htri
          _ = 4 * ‖T_fn x‖ ^ 2 := by ring
    have hint_diff : Integrable (fun x : E ↦ ‖∇ (seq n) x - T_fn x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm
        (hmem_n.aestronglyMeasurable.sub hm.aestronglyMeasurable)).1 (hmem_n.sub hm)
    have hint_head : Integrable (A.indicator fun z ↦ ‖∇ (seq n) z - T_fn z‖ ^ 2) μ := by
      have hbd : Integrable (fun z : E ↦ 2 * R ^ 2 + 2 * ‖T_fn z‖ ^ 2) μ :=
        (integrable_const _).add (hT_sq.const_mul 2)
      refine hbd.mono' (AEStronglyMeasurable.indicator
        (((hseq_cd n).continuous_gradient (by simp)).measurable.sub hT_meas
          |>.norm.pow_const 2 |>.aestronglyMeasurable) hA_meas) (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
      refine (Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ sq_nonneg _) _).trans ?_
      have h1 : ‖∇ (seq n) z - T_fn z‖ ^ 2 ≤ (‖∇ (seq n) z‖ + ‖T_fn z‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (norm_sub_le _ _)
      have hsq_bd : ‖∇ (seq n) z‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg _) hR0).2 (hseq_bd n z)
      nlinarith [h1, hsq_bd, sq_nonneg (‖∇ (seq n) z‖ - ‖T_fn z‖)]
    have hint_tail : Integrable ({z : E | z ∈ D ∧ (m : ℝ) < ‖T_fn z‖}.indicator
        fun z ↦ 4 * ‖T_fn z‖ ^ 2) μ :=
      (hT_sq.const_mul 4).indicator (hD_meas.inter (measurableSet_lt measurable_const hT_meas.norm))
    have hmono := integral_mono_ae hint_diff (hint_head.add hint_tail) hle_ae
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add hint_head hint_tail] at hmono
    have hh1 : ∫ x, A.indicator (fun z ↦ ‖∇ (seq n) z - T_fn z‖ ^ 2) x ∂μ < ε / 2 := by
      have h0 := hn_head n le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
        Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)] at h0
      exact h0
    have hh2 : ∫ x, ({z : E | z ∈ D ∧ (m : ℝ) < ‖T_fn z‖}.indicator
        fun z ↦ 4 * ‖T_fn z‖ ^ 2) x ∂μ < ε / 2 := by
      have h0 := hm_tail m le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
        Set.indicator_nonneg (fun _ _ ↦ by positivity) _)] at h0
      exact h0
    linarith
  let seq_k : ℕ → Lp E 2 μ := fun k ↦ (happrox k).choose
  have hseq_k_mem (k : ℕ) : seq_k k ∈ TauCeti.wassersteinTangentSpace μ := (happrox k).choose_spec.1
  have hseq_k_tend : Tendsto seq_k atTop (𝓝 (hm.toLp T_fn)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (mul_pos hδ hδ)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hle := (happrox k).choose_spec.2
    have hdiv : (1 : ℝ) / ((k : ℝ) + 1) ≤ (1 : ℝ) / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hlt : ‖seq_k k - hm.toLp T_fn‖ ^ 2 < δ ^ 2 := by
      calc ‖seq_k k - hm.toLp T_fn‖ ^ 2 ≤ (1 : ℝ) / ((k : ℝ) + 1) := hle
        _ ≤ (1 : ℝ) / ((K : ℝ) + 1) := hdiv
        _ < δ * δ := hK
        _ = δ ^ 2 := by ring
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le hlt
  exact (TauCeti.isClosed_wassersteinTangentSpace μ).mem_of_tendsto hseq_k_tend
    (.of_forall hseq_k_mem)

end TangentSpaceApproximation

section HalfWassersteinDistGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma graphPlan_ae_eq_optimal {ν₀ ρ : WassersteinSpace 2 E}
    (hν₀ : ((ν₀ : ProbabilityMeasure E) : Measure E) ≪ volume)
    (T_opt : Lp E 2 ((ν₀ : ProbabilityMeasure E) : Measure E))
    (hT_opt : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      (graphPlan (T_opt : E → E) ((ν₀ : ProbabilityMeasure E) : Measure E))
      ((ν₀ : ProbabilityMeasure E) : Measure E) ((ρ : ProbabilityMeasure E) : Measure E)) :
    ∃ (u : E → EReal),
      Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} ∧ LowerSemicontinuous u ∧ (∀ x, u x ≠ ⊥) ∧
      (∀ᵐ x ∂((ν₀ : ProbabilityMeasure E) : Measure E),
        (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x) ∧
      (T_opt : E → E) =ᵐ[((ν₀ : ProbabilityMeasure E) : Measure E)]
        (∇ fun x ↦ (u x).toReal) ∧
      (∀ σ : Measure (E × E),
        IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) σ
          ((ν₀ : ProbabilityMeasure E) : Measure E) ((ρ : ProbabilityMeasure E) : Measure E) →
        σ = graphPlan (T_opt : E → E) ((ν₀ : ProbabilityMeasure E) : Measure E)) := by
  let ν₀m := ((ν₀ : ProbabilityMeasure E) : Measure E)
  let ρm := ((ρ : ProbabilityMeasure E) : Measure E)
  have hfin : transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) ν₀m ρm ≠ ∞ :=
    TauCeti.transportCost_norm_sub_sq_div_two_ne_top ν₀ ρ
  obtain ⟨u, hconv, hlsc, hbot, hdiff, -, hopt_iff, -⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient (ρ := volume) hν₀ hfin
  have hT_half := TauCeti.isOptimalCoupling_norm_sub_sq_div_two_of_edist_rpow_two hT_opt
  have hgp_eq : graphPlan (T_opt : E → E) ν₀m = graphPlan (∇ fun x ↦ (u x).toReal) ν₀m :=
    (hopt_iff _).1 hT_half
  have hae : (T_opt : E → E) =ᵐ[ν₀m] ∇ fun x ↦ (u x).toReal :=
    (graphPlan_eq_graphPlan_iff (Lp.aestronglyMeasurable T_opt).aemeasurable
      (TauCeti.measurable_gradient _).aemeasurable).1 hgp_eq
  refine ⟨u, hconv, hlsc, hbot, hdiff, hae, fun σ hσ ↦ ?_⟩
  have hσ_half := TauCeti.isOptimalCoupling_norm_sub_sq_div_two_of_edist_rpow_two hσ
  exact ((hopt_iff σ).1 hσ_half).trans hgp_eq.symm

/-- **Wasserstein gradient of `(1 / 2) * W₂²(·, ρ)`** (`appendix/add_results.tex:160`):
at `ν₀ ≪ volume`, for any quadratic optimal transport map `T_opt ∈ L²(ν₀)` from `ν₀` to `ρ`,
`idLp ν₀ - T_opt` is a Wasserstein gradient of `ν ↦ (1 / 2) * dist ν ρ ^ 2`. -/
theorem hasWassersteinGradAt_half_dist_sq {ν₀ ρ : WassersteinSpace 2 E}
    (hν₀ : ((ν₀ : ProbabilityMeasure E) : Measure E) ≪ volume)
    {T_opt : Lp E 2 ((ν₀ : ProbabilityMeasure E) : Measure E)}
    (hT_opt : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      (graphPlan (T_opt : E → E) ((ν₀ : ProbabilityMeasure E) : Measure E))
      ((ν₀ : ProbabilityMeasure E) : Measure E) ((ρ : ProbabilityMeasure E) : Measure E)) :
    HasWassersteinGradAt (fun ν ↦ (((1 / 2 : ℝ) * dist ν ρ ^ 2 : ℝ) : EReal)) ν₀
      (idLp ν₀ - T_opt) := by
  let ν₀m := ((ν₀ : ProbabilityMeasure E) : Measure E)
  let ρm := ((ρ : ProbabilityMeasure E) : Measure E)
  let ξ : Lp E 2 ν₀m := idLp ν₀ - T_opt
  have hξ_ae : (ξ : E → E) =ᵐ[ν₀m] fun x ↦ x - T_opt x := by
    filter_upwards [Lp.coeFn_sub (idLp ν₀) T_opt, idLp_ae_eq ν₀] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2, id_eq]
  have hdist0 : dist ν₀ ρ ^ 2 = ∫ x, ‖x - T_opt x‖ ^ 2 ∂ν₀m := by
    rw [TauCeti.WassersteinSpace.dist_sq_eq_integral hT_opt,
      integral_graphPlan (Lp.aestronglyMeasurable T_opt).aemeasurable (by fun_prop)]
  have hT_map_ρ : ν₀m.map (T_opt : E → E) = ρm := by
    rw [← TauCeti.snd_graphPlan (Lp.aestronglyMeasurable T_opt).aemeasurable]
    exact hT_opt.toIsCoupling.snd_eq
  rw [hasWassersteinGradAt_iff_littleO]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  -- Upper bound for `ν ∈ ball ν₀ (2 * ε)` and lower bound by contradiction.
  have hupper_all : ∀ (ν : WassersteinSpace 2 E) (γ : Measure (E × E)),
      IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ ν₀m
        ((ν : ProbabilityMeasure E) : Measure E) →
      (1 / 2 : ℝ) * dist ν ρ ^ 2 - (1 / 2 : ℝ) * dist ν₀ ρ ^ 2 -
          ∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂γ ≤
        (1 / 2 : ℝ) * dist ν₀ ν ^ 2 := by
    intro ν γ hγ
    let νm := ((ν : ProbabilityMeasure E) : Measure E)
    have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    let ψ : E × E → E × E := fun z ↦ (z.2, T_opt z.1)
    have hψ_meas : AEMeasurable ψ γ :=
      continuous_snd.aemeasurable.prodMk
        ((Lp.aestronglyMeasurable T_opt).aemeasurable.comp_quasiMeasurePreserving
          hγ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving)
    let σ : Measure (E × E) := γ.map ψ
    have hσ : IsCoupling σ νm ρm := by
      refine ⟨?_, ?_⟩
      · change (γ.map ψ).map Prod.fst = νm
        rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hψ_meas]
        exact hγ.toIsCoupling.snd_eq
      · change (γ.map ψ).map Prod.snd = ρm
        rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hψ_meas]
        change γ.map ((T_opt : E → E) ∘ Prod.fst) = ρm
        have h_fst_map : γ.map Prod.fst = ν₀m := hγ.toIsCoupling.fst_eq
        have hT_am : AEMeasurable (T_opt : E → E) (γ.map Prod.fst) :=
          h_fst_map.symm ▸ (Lp.aestronglyMeasurable T_opt).aemeasurable
        rw [← AEMeasurable.map_map_of_aemeasurable hT_am measurable_fst.aemeasurable,
          h_fst_map, hT_map_ρ]
    have hdist_le : dist ν ρ ^ 2 ≤ ∫ z, ‖z.2 - T_opt z.1‖ ^ 2 ∂γ := by
      have h1 := TauCeti.WassersteinSpace.dist_sq_le_integral hσ
      have hm_int : AEStronglyMeasurable (fun w : E × E ↦ ‖w.1 - w.2‖ ^ 2) σ := by fun_prop
      rw [integral_map hψ_meas hm_int] at h1
      exact h1
    have h1_mem : MemLp (fun z : E × E ↦ z.1) 2 γ :=
      ν₀.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.toIsCoupling.measurePreserving_fst
    have h2_mem : MemLp (fun z : E × E ↦ z.2) 2 γ :=
      ν.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.toIsCoupling.measurePreserving_snd
    have hT_mem : MemLp (fun z : E × E ↦ T_opt z.1) 2 γ :=
      (Lp.memLp T_opt).comp_measurePreserving hγ.toIsCoupling.measurePreserving_fst
    have hi1 : Integrable (fun z : E × E ↦ ‖z.1 - T_opt z.1‖ ^ 2) γ :=
      (memLp_two_iff_integrable_sq_norm (h1_mem.sub hT_mem).aestronglyMeasurable).1
        (h1_mem.sub hT_mem)
    have hi2 : Integrable (fun z : E × E ↦ ⟪z.1 - T_opt z.1, z.2 - z.1⟫_ℝ) γ := by
      have hm_ξ := (Lp.memLp ξ).comp_measurePreserving hγ.toIsCoupling.measurePreserving_fst
      have hae_c : (fun z : E × E ↦ ⟪ξ z.1, z.2 - z.1⟫_ℝ) =ᵐ[γ]
          fun z : E × E ↦ ⟪z.1 - T_opt z.1, z.2 - z.1⟫_ℝ := by
        filter_upwards [hγ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp
          hξ_ae] with z hz
        simp only [Function.comp_apply] at hz; rw [hz]
      have hint_ξ : Integrable (fun z : E × E ↦ ⟪ξ z.1, z.2 - z.1⟫_ℝ) γ := by
        have hd := memLp_sub_of_hasFiniteMoment (hγ.toIsCoupling.fst_eq ▸ ν₀.hasFiniteMoment)
          (hγ.toIsCoupling.snd_eq ▸ ν.hasFiniteMoment)
        have hxi := (memLp_two_iff_integrable_sq_norm hm_ξ.aestronglyMeasurable).1 hm_ξ
        have hdi := (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).1 hd
        refine (hxi.add hdi).mono' (hm_ξ.aestronglyMeasurable.inner hd.aestronglyMeasurable)
          (.of_forall fun z ↦ ?_)
        simp only [Pi.add_apply, Real.norm_eq_abs]
        dsimp only [Function.comp_apply]
        nlinarith [abs_real_inner_le_norm (ξ z.1) (z.2 - z.1),
          sq_nonneg (‖ξ z.1‖ - ‖z.2 - z.1‖)]
      exact hint_ξ.congr hae_c
    have hi3 : Integrable (fun z : E × E ↦ ‖z.2 - z.1‖ ^ 2) γ :=
      integrable_norm_sub_sq_of_hasFiniteMoment (hγ.toIsCoupling.fst_eq ▸ ν₀.hasFiniteMoment)
        (hγ.toIsCoupling.snd_eq ▸ ν.hasFiniteMoment) |>.congr
        (.of_forall fun z ↦ by dsimp only; rw [norm_sub_rev])
    have hexp : ∫ z, ‖z.2 - T_opt z.1‖ ^ 2 ∂γ =
        ∫ z, ‖z.1 - T_opt z.1‖ ^ 2 ∂γ + 2 * ∫ z, ⟪z.1 - T_opt z.1, z.2 - z.1⟫_ℝ ∂γ +
          ∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ := by
      have hpt : (fun z : E × E ↦ ‖z.2 - T_opt z.1‖ ^ 2) =
          fun z : E × E ↦ (‖z.1 - T_opt z.1‖ ^ 2 +
            2 * ⟪z.1 - T_opt z.1, z.2 - z.1⟫_ℝ) + ‖z.2 - z.1‖ ^ 2 := funext fun z ↦ by
        have hs : z.2 - T_opt z.1 = (z.1 - T_opt z.1) + (z.2 - z.1) := by abel
        rw [hs, norm_add_sq_real]
      rw [hpt]
      have ha1 := integral_add (hi1.add (hi2.const_mul 2)) hi3
      have ha2 := integral_add hi1 (hi2.const_mul 2)
      dsimp only [Pi.add_apply] at ha1 ha2
      rw [ha1, ha2, integral_const_mul]
    have h0_eq : ∫ z, ‖z.1 - T_opt z.1‖ ^ 2 ∂γ = dist ν₀ ρ ^ 2 := by
      rw [hdist0]
      have hint_x : Integrable (fun x : E ↦ ‖x - T_opt x‖ ^ 2) ν₀m :=
        (memLp_two_iff_integrable_sq_norm
          (ν₀.hasFiniteMoment.memLp_id.sub (Lp.memLp T_opt)).aestronglyMeasurable).1
          (ν₀.hasFiniteMoment.memLp_id.sub (Lp.memLp T_opt))
      exact hγ.toIsCoupling.integral_comp_fst hint_x.aestronglyMeasurable
    have hν_eq : ∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ = dist ν₀ ν ^ 2 :=
      (integral_congr_ae (.of_forall fun z ↦ by rw [norm_sub_rev])).trans
        (TauCeti.WassersteinSpace.dist_sq_eq_integral hγ).symm
    have hξ_eq : ∫ z, ⟪z.1 - T_opt z.1, z.2 - z.1⟫_ℝ ∂γ = ∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂γ := by
      refine integral_congr_ae ?_
      filter_upwards [hγ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp
        hξ_ae] with z hz
      simp only [Function.comp_apply] at hz; rw [hz]
    rw [hexp, h0_eq, hν_eq, hξ_eq] at hdist_le; linarith
  have hlower_ev : ∀ᶠ ν : WassersteinSpace 2 E in 𝓝 ν₀,
      ∀ γ : Measure (E × E),
        IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ ν₀m
          ((ν : ProbabilityMeasure E) : Measure E) →
        -(ε * dist ν₀ ν) ≤
          (1 / 2 : ℝ) * dist ν ρ ^ 2 - (1 / 2 : ℝ) * dist ν₀ ρ ^ 2 -
            ∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂γ := by
    by_contra hnot
    have hseq_exists : ∀ n : ℕ, ∃ ν : WassersteinSpace 2 E,
        dist ν ν₀ < 1 / ((n : ℝ) + 1) ∧
        ∃ γ : Measure (E × E),
          IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ ν₀m
            ((ν : ProbabilityMeasure E) : Measure E) ∧
          (1 / 2 : ℝ) * dist ν ρ ^ 2 - (1 / 2 : ℝ) * dist ν₀ ρ ^ 2 -
              ∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂γ <
            -(ε * dist ν₀ ν) := by
      intro n
      have hball_not : ¬ ∀ ν ∈ Metric.ball ν₀ (1 / ((n : ℝ) + 1)),
          ∀ γ : Measure (E × E),
            IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ ν₀m
              ((ν : ProbabilityMeasure E) : Measure E) →
            -(ε * dist ν₀ ν) ≤
              (1 / 2 : ℝ) * dist ν ρ ^ 2 - (1 / 2 : ℝ) * dist ν₀ ρ ^ 2 -
                ∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂γ := fun h ↦
        hnot (Filter.eventually_of_mem (Metric.ball_mem_nhds ν₀ (by positivity)) h)
      push Not at hball_not
      obtain ⟨ν, hν_ball, γ, hγ, hlt⟩ := hball_not
      exact ⟨ν, Metric.mem_ball.1 hν_ball, γ, hγ, hlt⟩
    let ν : ℕ → WassersteinSpace 2 E := fun n ↦ (hseq_exists n).choose
    let γ : ℕ → Measure (E × E) := fun n ↦ (hseq_exists n).choose_spec.2.choose
    have hν_dist (n : ℕ) : dist (ν n) ν₀ < 1 / ((n : ℝ) + 1) := (hseq_exists n).choose_spec.1
    have hγ_opt (n : ℕ) : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
        (γ n) ν₀m ((ν n : ProbabilityMeasure E) : Measure E) :=
      (hseq_exists n).choose_spec.2.choose_spec.1
    have hν_bad (n : ℕ) : (1 / 2 : ℝ) * dist (ν n) ρ ^ 2 - (1 / 2 : ℝ) * dist ν₀ ρ ^ 2 -
        ∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂(γ n) < -(ε * dist ν₀ (ν n)) :=
      (hseq_exists n).choose_spec.2.choose_spec.2
    have hν_dist_pos (n : ℕ) : 0 < dist ν₀ (ν n) := by
      by_contra! hle
      have h0 : dist ν₀ (ν n) = 0 := le_antisymm hle dist_nonneg
      have heq_ν : ν n = ν₀ := (dist_eq_zero.1 h0).symm
      have : IsProbabilityMeasure (γ n) := (hγ_opt n).isProbabilityMeasure
      have hcs := (hγ_opt n).abs_integral_inner_le ξ
      rw [h0, mul_zero] at hcs
      have hbad := hν_bad n
      rw [heq_ν, dist_self, mul_zero, neg_zero, sub_self, zero_sub] at hbad
      linarith [(abs_le.1 hcs).1, (abs_le.1 hcs).2]
    have hσ_exists (n : ℕ) := TauCeti.exists_isOptimalCoupling_edist_rpow
      ((ν n : ProbabilityMeasure E) : Measure E) ρm 2
    let σ : ℕ → Measure (E × E) := fun n ↦ (hσ_exists n).choose
    have hσ_opt (n : ℕ) : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
        (σ n) ((ν n : ProbabilityMeasure E) : Measure E) ρm :=
      (hσ_exists n).choose_spec
    have hglue_exists (n : ℕ) : ∃ η : Measure (E × E × E),
        η.map (Prod.map id Prod.fst) = γ n ∧ η.snd = σ n := by
      have : IsProbabilityMeasure (σ n) := (hσ_opt n).isProbabilityMeasure
      exact MeasureTheory.Measure.exists_glue_of_standardBorel_right (γ n) (σ n)
        ((hγ_opt n).toIsCoupling.snd_eq.trans (hσ_opt n).toIsCoupling.fst_eq.symm)
    let η : ℕ → Measure (E × E × E) := fun n ↦ (hglue_exists n).choose
    have hη_fst (n : ℕ) : (η n).map (Prod.map id Prod.fst) = γ n :=
      (hglue_exists n).choose_spec.1
    have hη_snd (n : ℕ) : (η n).snd = σ n := (hglue_exists n).choose_spec.2
    have hη_prob (n : ℕ) : IsProbabilityMeasure (η n) := by
      have : IsProbabilityMeasure (σ n) := (hσ_opt n).isProbabilityMeasure
      refine ⟨?_⟩; rw [← Measure.snd_univ (ρ := η n), hη_snd n, measure_univ]
    let m₀ : E × E × E → E × E := fun w ↦ (w.1, w.2.2)
    have hm₀ : Measurable m₀ := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    let m₁ : E × E × E → E × E := Prod.map id Prod.fst
    have hm₁ : Measurable m₁ := measurable_id.prodMap measurable_fst
    let π : ℕ → Measure (E × E) := fun n ↦ (η n).map m₀
    have hπ_cpl (n : ℕ) : IsCoupling (π n) ν₀m ρm := by
      refine ⟨?_, ?_⟩
      · change ((η n).map m₀).map Prod.fst = ν₀m
        rw [Measure.map_map measurable_fst hm₀]
        have hc : Prod.fst ∘ m₀ = Prod.fst ∘ m₁ := rfl
        rw [hc, ← Measure.map_map measurable_fst hm₁, hη_fst n]
        exact (hγ_opt n).toIsCoupling.fst_eq
      · change ((η n).map m₀).map Prod.snd = ρm
        rw [Measure.map_map measurable_snd hm₀]
        have hc : Prod.snd ∘ m₀ = Prod.snd ∘ Prod.snd := rfl
        rw [hc, ← Measure.map_map measurable_snd measurable_snd]
        change ((η n).snd).snd = ρm; rw [hη_snd n]; exact (hσ_opt n).toIsCoupling.snd_eq
    have hmp₀ (n : ℕ) : MeasurePreserving m₀ (η n) (π n) := ⟨hm₀, rfl⟩
    have hmp₁ (n : ℕ) : MeasurePreserving m₁ (η n) (γ n) := ⟨hm₁, hη_fst n⟩
    have hmp₂ (n : ℕ) : MeasurePreserving Prod.snd (η n) (σ n) := ⟨measurable_snd, hη_snd n⟩
    have hmp_w1 (n : ℕ) : MeasurePreserving (fun w : E × E × E ↦ w.1) (η n) ν₀m :=
      (hγ_opt n).toIsCoupling.measurePreserving_fst.comp (hmp₁ n)
    have hw1_mem (n : ℕ) : MemLp (fun w : E × E × E ↦ w.1) 2 (η n) :=
      ν₀.hasFiniteMoment.memLp_id.comp_measurePreserving (hmp_w1 n)
    have hw21_mem (n : ℕ) : MemLp (fun w : E × E × E ↦ w.2.1) 2 (η n) :=
      (ν n).hasFiniteMoment.memLp_id.comp_measurePreserving
        ((hγ_opt n).toIsCoupling.measurePreserving_snd.comp (hmp₁ n))
    have hw22_mem (n : ℕ) : MemLp (fun w : E × E × E ↦ w.2.2) 2 (η n) :=
      ρ.hasFiniteMoment.memLp_id.comp_measurePreserving
        ((hσ_opt n).toIsCoupling.measurePreserving_snd.comp (hmp₂ n))
    have hTw1_mem (n : ℕ) : MemLp (fun w : E × E × E ↦ T_opt w.1) 2 (η n) :=
      (Lp.memLp T_opt).comp_measurePreserving (hmp_w1 n)
    have hTdiff_mem (n : ℕ) : MemLp (fun w : E × E × E ↦ T_opt w.1 - w.2.2) 2 (η n) :=
      (hTw1_mem n).sub (hw22_mem n)
    have h21_1_mem (n : ℕ) : MemLp (fun w : E × E × E ↦ w.2.1 - w.1) 2 (η n) :=
      (hw21_mem n).sub (hw1_mem n)
    have h1_22_mem (n : ℕ) : MemLp (fun w : E × E × E ↦ w.1 - w.2.2) 2 (η n) :=
      (hw1_mem n).sub (hw22_mem n)
    have h21_22_mem (n : ℕ) : MemLp (fun w : E × E × E ↦ w.2.1 - w.2.2) 2 (η n) :=
      (hw21_mem n).sub (hw22_mem n)
    have hπ_cost_le (n : ℕ) :
        ∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂(π n) ≤ (2 * dist ν₀ (ν n) + dist ν₀ ρ) ^ 2 := by
      have : IsProbabilityMeasure (η n) := hη_prob n
      let d1 : Lp E 2 (η n) := (hw1_mem n).sub (hw21_mem n) |>.toLp _
      let d2 : Lp E 2 (η n) := (h21_22_mem n).toLp _
      have hd1_sq : ‖d1‖ ^ 2 = dist ν₀ (ν n) ^ 2 := by
        rw [l2_norm_sq_eq_integral' d1]
        have hcoe : (fun w ↦ ‖d1 w‖ ^ 2) =ᵐ[η n] fun w ↦ ‖w.1 - w.2.1‖ ^ 2 :=
          ((hw1_mem n).sub (hw21_mem n)).coeFn_toLp.mono fun w hw ↦ by
            dsimp only; rw [hw, Pi.sub_apply]
        have hmp1_eq : ∫ w : E × E × E, ‖w.1 - w.2.1‖ ^ 2 ∂(η n) =
            ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂(γ n) :=
          mp_integral_comp (hmp₁ n) (f := fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) (by fun_prop)
        rw [integral_congr_ae hcoe, hmp1_eq]
        exact (TauCeti.WassersteinSpace.dist_sq_eq_integral (hγ_opt n)).symm
      have hd2_sq : ‖d2‖ ^ 2 = dist (ν n) ρ ^ 2 := by
        rw [l2_norm_sq_eq_integral' d2]
        have hcoe : (fun w ↦ ‖d2 w‖ ^ 2) =ᵐ[η n] fun w ↦ ‖w.2.1 - w.2.2‖ ^ 2 :=
          (h21_22_mem n).coeFn_toLp.mono fun w hw ↦ by dsimp only; rw [hw]
        have hmp2_eq : ∫ w : E × E × E, ‖w.2.1 - w.2.2‖ ^ 2 ∂(η n) =
            ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂(σ n) :=
          mp_integral_comp (hmp₂ n) (f := fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) (by fun_prop)
        rw [integral_congr_ae hcoe, hmp2_eq]
        exact (TauCeti.WassersteinSpace.dist_sq_eq_integral (hσ_opt n)).symm
      have hd1_eq : ‖d1‖ = dist ν₀ (ν n) := by
        rw [← Real.sqrt_sq (norm_nonneg d1), hd1_sq, Real.sqrt_sq dist_nonneg]
      have hd2_eq : ‖d2‖ = dist (ν n) ρ := by
        rw [← Real.sqrt_sq (norm_nonneg d2), hd2_sq, Real.sqrt_sq dist_nonneg]
      have hsum_sq : ‖d1 + d2‖ ^ 2 = ∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂(π n) := by
        rw [l2_norm_sq_eq_integral' (d1 + d2)]
        have hcoe : (fun w ↦ ‖(d1 + d2) w‖ ^ 2) =ᵐ[η n] fun w ↦ ‖w.1 - w.2.2‖ ^ 2 := by
          filter_upwards [Lp.coeFn_add d1 d2, ((hw1_mem n).sub (hw21_mem n)).coeFn_toLp,
            (h21_22_mem n).coeFn_toLp] with w ha h1 h2
          rw [ha, Pi.add_apply, h1, h2, Pi.sub_apply, sub_add_sub_cancel]
        have hmp0_eq : ∫ w : E × E × E, ‖w.1 - w.2.2‖ ^ 2 ∂(η n) =
            ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂(π n) :=
          mp_integral_comp (hmp₀ n) (f := fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) (by fun_prop)
        rw [integral_congr_ae hcoe, hmp0_eq]
      have htri_lp : ‖d1 + d2‖ ≤ 2 * dist ν₀ (ν n) + dist ν₀ ρ := by
        calc ‖d1 + d2‖ ≤ ‖d1‖ + ‖d2‖ := norm_add_le d1 d2
          _ = dist ν₀ (ν n) + dist (ν n) ρ := by rw [hd1_eq, hd2_eq]
          _ ≤ dist ν₀ (ν n) + (dist (ν n) ν₀ + dist ν₀ ρ) :=
              add_le_add le_rfl (dist_triangle _ _ _)
          _ = 2 * dist ν₀ (ν n) + dist ν₀ ρ := by rw [dist_comm (ν n) ν₀]; ring
      rw [← hsum_sq]; exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 htri_lp
    have hlower_eps (n : ℕ) : ε ^ 2 < ∫ p : E × E, ‖T_opt p.1 - p.2‖ ^ 2 ∂(π n) := by
      have : IsProbabilityMeasure (η n) := hη_prob n
      have hint_21_22 : Integrable (fun w : E × E × E ↦ ‖w.2.1 - w.2.2‖ ^ 2) (η n) :=
        (memLp_two_iff_integrable_sq_norm (h21_22_mem n).aestronglyMeasurable).1 (h21_22_mem n)
      have hint_1_22 : Integrable (fun w : E × E × E ↦ ‖w.1 - w.2.2‖ ^ 2) (η n) :=
        (memLp_two_iff_integrable_sq_norm (h1_22_mem n).aestronglyMeasurable).1 (h1_22_mem n)
      have hint_21_1 : Integrable (fun w : E × E × E ↦ ‖w.2.1 - w.1‖ ^ 2) (η n) :=
        (memLp_two_iff_integrable_sq_norm (h21_1_mem n).aestronglyMeasurable).1 (h21_1_mem n)
      have hint_inn (A B : E × E × E → E) (hA : MemLp A 2 (η n)) (hB : MemLp B 2 (η n)) :
          Integrable (fun w : E × E × E ↦ ⟪A w, B w⟫_ℝ) (η n) := by
        have hA2 := (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).1 hA
        have hB2 := (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).1 hB
        refine (hA2.add hB2).mono' (hA.aestronglyMeasurable.inner hB.aestronglyMeasurable)
          (.of_forall fun w ↦ ?_)
        simp only [Pi.add_apply, Real.norm_eq_abs]
        nlinarith [abs_real_inner_le_norm (A w) (B w), sq_nonneg (‖A w‖ - ‖B w‖)]
      have hi_1_22 := hint_inn _ _ (h1_22_mem n) (h21_1_mem n)
      have hξ_mem : MemLp (fun w : E × E × E ↦ ξ w.1) 2 (η n) :=
        (Lp.memLp ξ).comp_measurePreserving (hmp_w1 n)
      have hi_ξ := hint_inn _ _ hξ_mem (h21_1_mem n)
      have hexp : (1 / 2 : ℝ) * ∫ w : E × E × E, ‖w.2.1 - w.2.2‖ ^ 2 ∂(η n) =
          (1 / 2 : ℝ) * ∫ w : E × E × E, ‖w.1 - w.2.2‖ ^ 2 ∂(η n) +
            ∫ w : E × E × E, ⟪w.1 - w.2.2, w.2.1 - w.1⟫_ℝ ∂(η n) +
            (1 / 2 : ℝ) * ∫ w : E × E × E, ‖w.2.1 - w.1‖ ^ 2 ∂(η n) := by
        have hpt : (fun w : E × E × E ↦ (1 / 2 : ℝ) * ‖w.2.1 - w.2.2‖ ^ 2) =
            fun w : E × E × E ↦ ((1 / 2 : ℝ) * ‖w.1 - w.2.2‖ ^ 2 +
              ⟪w.1 - w.2.2, w.2.1 - w.1⟫_ℝ) + (1 / 2 : ℝ) * ‖w.2.1 - w.1‖ ^ 2 := funext fun w ↦ by
          have hs : w.2.1 - w.2.2 = (w.1 - w.2.2) + (w.2.1 - w.1) := by abel
          rw [hs, norm_add_sq_real]; ring
        rw [← integral_const_mul, hpt]
        have ha1 := integral_add ((hint_1_22.const_mul (1 / 2 : ℝ)).add hi_1_22)
          (hint_21_1.const_mul (1 / 2 : ℝ))
        have ha2 := integral_add (hint_1_22.const_mul (1 / 2 : ℝ)) hi_1_22
        dsimp only [Pi.add_apply] at ha1 ha2
        rw [ha1, ha2, integral_const_mul, integral_const_mul]
      have h_lhs : ∫ w : E × E × E, ‖w.2.1 - w.2.2‖ ^ 2 ∂(η n) = dist (ν n) ρ ^ 2 := by
        have hmp2_eq : ∫ w : E × E × E, ‖w.2.1 - w.2.2‖ ^ 2 ∂(η n) =
            ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂(σ n) :=
          mp_integral_comp (hmp₂ n) (f := fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) (by fun_prop)
        rw [hmp2_eq]; exact (TauCeti.WassersteinSpace.dist_sq_eq_integral (hσ_opt n)).symm
      have h_mid : dist ν₀ ρ ^ 2 ≤ ∫ w : E × E × E, ‖w.1 - w.2.2‖ ^ 2 ∂(η n) := by
        have hmp0_eq : ∫ w : E × E × E, ‖w.1 - w.2.2‖ ^ 2 ∂(η n) =
            ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂(π n) :=
          mp_integral_comp (hmp₀ n) (f := fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) (by fun_prop)
        rw [hmp0_eq]; exact TauCeti.WassersteinSpace.dist_sq_le_integral (hπ_cpl n)
      have h_sq : ∫ w : E × E × E, ‖w.2.1 - w.1‖ ^ 2 ∂(η n) = dist ν₀ (ν n) ^ 2 := by
        have hmp1_eq : ∫ w : E × E × E, ‖w.2.1 - w.1‖ ^ 2 ∂(η n) =
            ∫ z : E × E, ‖z.2 - z.1‖ ^ 2 ∂(γ n) :=
          mp_integral_comp (hmp₁ n) (f := fun z : E × E ↦ ‖z.2 - z.1‖ ^ 2) (by fun_prop)
        rw [hmp1_eq]
        exact (integral_congr_ae (.of_forall fun z ↦ by rw [norm_sub_rev])).trans
          (TauCeti.WassersteinSpace.dist_sq_eq_integral (hγ_opt n)).symm
      have h_ξ_int : ∫ w : E × E × E, ⟪ξ w.1, w.2.1 - w.1⟫_ℝ ∂(η n) =
          ∫ z : E × E, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂(γ n) := by
        have hξ_am : AEStronglyMeasurable (fun z : E × E ↦ ⟪ξ z.1, z.2 - z.1⟫_ℝ) (γ n) :=
          ((Lp.aestronglyMeasurable ξ).comp_quasiMeasurePreserving
            (hγ_opt n).toIsCoupling.measurePreserving_fst.quasiMeasurePreserving).inner
            (continuous_snd.sub continuous_fst).aestronglyMeasurable
        exact mp_integral_comp (hmp₁ n) (f := fun z : E × E ↦ ⟪ξ z.1, z.2 - z.1⟫_ℝ) hξ_am
      have h_diff_inn :
          ∫ w : E × E × E, ⟪w.1 - w.2.2, w.2.1 - w.1⟫_ℝ ∂(η n) -
            ∫ z : E × E, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂(γ n) =
          ∫ w : E × E × E, ⟪T_opt w.1 - w.2.2, w.2.1 - w.1⟫_ℝ ∂(η n) := by
        rw [← h_ξ_int, ← integral_sub hi_1_22 hi_ξ]
        refine integral_congr_ae ?_
        filter_upwards [(hmp_w1 n).quasiMeasurePreserving.ae_eq_comp hξ_ae] with w hw
        simp only [Function.comp_apply] at hw
        rw [hw, ← inner_sub_left]; congr 1; abel
      have h_cs : |∫ w : E × E × E, ⟪T_opt w.1 - w.2.2, w.2.1 - w.1⟫_ℝ ∂(η n)| ≤
          Real.sqrt (∫ p : E × E, ‖T_opt p.1 - p.2‖ ^ 2 ∂(π n)) * dist ν₀ (ν n) := by
        let a : Lp E 2 (η n) := (hTdiff_mem n).toLp _
        let b : Lp E 2 (η n) := (h21_1_mem n).toLp _
        have hinn : ∫ w : E × E × E, ⟪T_opt w.1 - w.2.2, w.2.1 - w.1⟫_ℝ ∂(η n) = ⟪a, b⟫_ℝ := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [(hTdiff_mem n).coeFn_toLp, (h21_1_mem n).coeFn_toLp] with w ha hb
          rw [ha, hb]
        have ha_norm : ‖a‖ = Real.sqrt (∫ p : E × E, ‖T_opt p.1 - p.2‖ ^ 2 ∂(π n)) := by
          have ha_sq : ‖a‖ ^ 2 = ∫ p : E × E, ‖T_opt p.1 - p.2‖ ^ 2 ∂(π n) := by
            rw [l2_norm_sq_eq_integral' a]
            have hcoe : (fun w ↦ ‖a w‖ ^ 2) =ᵐ[η n] fun w ↦ ‖T_opt w.1 - w.2.2‖ ^ 2 :=
              (hTdiff_mem n).coeFn_toLp.mono fun w hw ↦ by dsimp only; rw [hw]
            have hT_am : AEStronglyMeasurable (fun z : E × E ↦ ‖T_opt z.1 - z.2‖ ^ 2) (π n) :=
              (((Lp.aestronglyMeasurable T_opt).comp_quasiMeasurePreserving
                (hπ_cpl n).measurePreserving_fst.quasiMeasurePreserving).sub
                continuous_snd.aestronglyMeasurable).norm.pow 2
            have hmp0_eq : ∫ w : E × E × E, ‖T_opt w.1 - w.2.2‖ ^ 2 ∂(η n) =
                ∫ z : E × E, ‖T_opt z.1 - z.2‖ ^ 2 ∂(π n) :=
              mp_integral_comp (hmp₀ n) (f := fun z : E × E ↦ ‖T_opt z.1 - z.2‖ ^ 2) hT_am
            rw [integral_congr_ae hcoe, hmp0_eq]
          rw [← Real.sqrt_sq (norm_nonneg a), ha_sq]
        have hb_norm : ‖b‖ = dist ν₀ (ν n) := by
          have hb_sq : ‖b‖ ^ 2 = dist ν₀ (ν n) ^ 2 := by
            rw [l2_norm_sq_eq_integral' b]
            have hcoe : (fun w ↦ ‖b w‖ ^ 2) =ᵐ[η n] fun w ↦ ‖w.2.1 - w.1‖ ^ 2 :=
              (h21_1_mem n).coeFn_toLp.mono fun w hw ↦ by dsimp only; rw [hw]
            rw [integral_congr_ae hcoe, h_sq]
          rw [← Real.sqrt_sq (norm_nonneg b), hb_sq, Real.sqrt_sq dist_nonneg]
        rw [hinn, ← ha_norm, ← hb_norm]; exact abs_real_inner_le_norm a b
      rw [h_lhs, h_sq] at hexp
      have hlow_n : -Real.sqrt (∫ p : E × E, ‖T_opt p.1 - p.2‖ ^ 2 ∂(π n)) * dist ν₀ (ν n) ≤
          (1 / 2 : ℝ) * dist (ν n) ρ ^ 2 - (1 / 2 : ℝ) * dist ν₀ ρ ^ 2 -
            ∫ z, ⟪ξ z.1, z.2 - z.1⟫_ℝ ∂(γ n) := by
        have hsq_nn : 0 ≤ (1 / 2 : ℝ) * dist ν₀ (ν n) ^ 2 := by positivity
        linarith [(abs_le.1 h_cs).1]
      have hmul_lt : ε * dist ν₀ (ν n) <
          Real.sqrt (∫ p : E × E, ‖T_opt p.1 - p.2‖ ^ 2 ∂(π n)) * dist ν₀ (ν n) := by
        linarith [hν_bad n]
      have hlt_sqrt : ε < Real.sqrt (∫ p : E × E, ‖T_opt p.1 - p.2‖ ^ 2 ∂(π n)) :=
        lt_of_mul_lt_mul_right hmul_lt dist_nonneg
      calc ε ^ 2 < (Real.sqrt (∫ p : E × E, ‖T_opt p.1 - p.2‖ ^ 2 ∂(π n))) ^ 2 :=
            pow_lt_pow_left₀ hlt_sqrt hε.le (by norm_num)
        _ = ∫ p : E × E, ‖T_opt p.1 - p.2‖ ^ 2 ∂(π n) :=
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    let ν₀p : ProbabilityMeasure E := (ν₀ : ProbabilityMeasure E)
    let ρp : ProbabilityMeasure E := (ρ : ProbabilityMeasure E)
    let π_prob : ℕ → ProbabilityMeasure (E × E) := fun n ↦ ⟨π n, (hπ_cpl n).isProbabilityMeasure⟩
    let K : Set (ProbabilityMeasure (E × E)) :=
      {q | IsCoupling q.toMeasure ν₀p.toMeasure ρp.toMeasure}
    have hK_cpt : IsCompact K := TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace ν₀p ρp
    have hmemK (n : ℕ) : π_prob n ∈ K := hπ_cpl n
    obtain ⟨π_lim, hπ_lim_mem, φ, hφ_mono, hφ_tend⟩ := hK_cpt.tendsto_subseq hmemK
    have hπ_lim_cost : ∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂π_lim.toMeasure ≤ dist ν₀ ρ ^ 2 := by
      let fR : ℕ → BoundedContinuousFunction (E × E) ℝ := fun R ↦
        BoundedContinuousFunction.mkOfBound
          ⟨fun p : E × E ↦ min (‖p.1 - p.2‖ ^ 2) (R : ℝ), by fun_prop⟩ (R : ℝ) fun p q ↦ by
            rw [Real.dist_eq, abs_le]; dsimp only [ContinuousMap.coe_mk]
            have hp0 : 0 ≤ min (‖p.1 - p.2‖ ^ 2) (R : ℝ) :=
              le_min (sq_nonneg _) (Nat.cast_nonneg R)
            have hq0 : 0 ≤ min (‖q.1 - q.2‖ ^ 2) (R : ℝ) :=
              le_min (sq_nonneg _) (Nat.cast_nonneg R)
            exact ⟨by linarith [hp0, min_le_right (‖q.1 - q.2‖ ^ 2) (R : ℝ)],
              by linarith [hq0, min_le_right (‖p.1 - p.2‖ ^ 2) (R : ℝ)]⟩
      have hfR_le (R : ℕ) : ∫ p : E × E, fR R p ∂π_lim.toMeasure ≤ dist ν₀ ρ ^ 2 := by
        have ht1 : Tendsto (fun k ↦ ∫ p : E × E, fR R p ∂(π (φ k))) atTop
            (𝓝 (∫ p : E × E, fR R p ∂π_lim.toMeasure)) :=
          (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hφ_tend) (fR R)
        have hstep_le (k : ℕ) :
            ∫ p : E × E, fR R p ∂(π (φ k)) ≤ (2 * dist ν₀ (ν (φ k)) + dist ν₀ ρ) ^ 2 := by
          have hint_p : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2) (π (φ k)) :=
            integrable_norm_sub_sq_of_hasFiniteMoment
              ((hπ_cpl (φ k)).fst_eq ▸ ν₀.hasFiniteMoment)
              ((hπ_cpl (φ k)).snd_eq ▸ ρ.hasFiniteMoment)
          have hmono := integral_mono_of_nonneg (.of_forall fun p ↦
            le_min (sq_nonneg _) (Nat.cast_nonneg R)) hint_p
            (.of_forall fun p ↦ min_le_left _ _)
          exact hmono.trans (hπ_cost_le (φ k))
        have hdist_tend : Tendsto (fun k ↦ dist ν₀ (ν (φ k))) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
            tendsto_one_div_add_atTop_nhds_zero_nat
          rw [dist_comm]
          have hle1 : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le k) 1)
          exact (hν_dist (φ k)).le.trans hle1
        have hrhs_tend : Tendsto (fun k ↦ (2 * dist ν₀ (ν (φ k)) + dist ν₀ ρ) ^ 2) atTop
            (𝓝 (dist ν₀ ρ ^ 2)) := by
          have ht := (((tendsto_const_nhds (x := (2 : ℝ))).mul hdist_tend).add
            (tendsto_const_nhds (x := dist ν₀ ρ))).pow 2
          simpa only [mul_zero, zero_add] using ht
        exact le_of_tendsto_of_tendsto ht1 hrhs_tend (.of_forall hstep_le)
      have hint_lim : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2) π_lim.toMeasure :=
        integrable_norm_sub_sq_of_hasFiniteMoment
          (hπ_lim_mem.fst_eq ▸ ν₀.hasFiniteMoment) (hπ_lim_mem.snd_eq ▸ ρ.hasFiniteMoment)
      have hm_lim : Tendsto (fun R : ℕ ↦ ∫ p : E × E, fR R p ∂π_lim.toMeasure) atTop
          (𝓝 (∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂π_lim.toMeasure)) := by
        refine MeasureTheory.integral_tendsto_of_tendsto_of_monotone
          (fun R ↦ (fR R).integrable _) hint_lim ?_ ?_
        · exact .of_forall fun p R₁ R₂ hle ↦ min_le_min le_rfl (Nat.cast_le.2 hle)
        · refine .of_forall fun p ↦ ?_
          obtain ⟨R₀, hR₀⟩ := exists_nat_gt (‖p.1 - p.2‖ ^ 2)
          refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨R₀, fun R hR ↦ ?_⟩)
          have hlt : ‖p.1 - p.2‖ ^ 2 ≤ (R : ℝ) := hR₀.le.trans (Nat.cast_le.2 hR)
          dsimp only [fR, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
          exact (min_eq_left hlt).symm
      exact le_of_tendsto hm_lim (.of_forall hfR_le)
    have hπ_lim_opt : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
        π_lim.toMeasure ν₀m ρm :=
      TauCeti.WassersteinSpace.isOptimalCoupling_of_integral_le_dist_sq hπ_lim_mem hπ_lim_cost
    obtain ⟨-, -, -, -, -, -, hgp_uniq⟩ := graphPlan_ae_eq_optimal hν₀ T_opt hT_opt
    have hπ_lim_eq : π_lim.toMeasure = graphPlan (T_opt : E → E) ν₀m :=
      hgp_uniq π_lim.toMeasure hπ_lim_opt
    have hT_mem_ofReal : MemLp (T_opt : E → E) (ENNReal.ofReal 2) ν₀m := by
      simpa only [ENNReal.ofReal_ofNat] using Lp.memLp T_opt
    obtain ⟨g, hg_int_rpow, -⟩ :=
      hT_mem_ofReal.exists_boundedContinuous_integral_rpow_sub_le zero_lt_two (ε := ε ^ 2 / 32)
        (by positivity)
    have hg_memLp : MemLp g 2 ν₀m :=
      MemLp.of_bound g.continuous.aestronglyMeasurable ‖g‖ (.of_forall fun x ↦ g.norm_coe_le_norm x)
    have hg_int : ∫ x : E, ‖T_opt x - g x‖ ^ 2 ∂ν₀m ≤ ε ^ 2 / 32 := by
      simpa only [Real.rpow_two] using hg_int_rpow
    let B : ℝ := ‖g‖
    let U : E → ℝ := fun y ↦ 2 * B ^ 2 + 2 * ‖y‖ ^ 2
    have hU_int : Integrable U ρm :=
      (integrable_const (2 * B ^ 2)).add
        (((memLp_two_iff_integrable_sq_norm
          ρ.hasFiniteMoment.memLp_id.aestronglyMeasurable).1
          ρ.hasFiniteMoment.memLp_id).const_mul 2)
    have hmin_int (R : ℕ) : Integrable (fun y : E ↦ min (U y) (R : ℝ)) ρm :=
      (hU_int.inf (integrable_const (R : ℝ))).congr (.of_forall fun _ ↦ rfl)
    have hU_tail : Tendsto (fun R : ℕ ↦ ∫ y : E, (U y - min (U y) (R : ℝ)) ∂ρm) atTop (𝓝 0) := by
      have hlim := tendsto_integral_of_dominated_convergence
        (F := fun (R : ℕ) (y : E) ↦ U y - min (U y) (R : ℝ)) (f := fun _ ↦ (0 : ℝ)) U
        (fun R ↦ (hU_int.sub (hmin_int R)).aestronglyMeasurable) hU_int
        (fun R ↦ .of_forall fun y ↦ by
          have hU0 : 0 ≤ U y := by positivity
          have hm0 : 0 ≤ min (U y) (R : ℝ) := le_min hU0 (Nat.cast_nonneg R)
          rw [Real.norm_of_nonneg (sub_nonneg.2 (min_le_left _ _))]; linarith)
        (.of_forall fun y ↦ by
          obtain ⟨R₀, hR₀⟩ := exists_nat_gt (U y)
          refine (tendsto_const_nhds (x := (0 : ℝ))).congr'
            (eventually_atTop.2 ⟨R₀, fun R hR ↦ ?_⟩)
          have hle : U y ≤ (R : ℝ) := hR₀.le.trans (Nat.cast_le.2 hR)
          dsimp only; rw [min_eq_left hle, sub_self])
      simpa only [integral_zero] using hlim
    obtain ⟨R, hR_tail⟩ := Metric.tendsto_atTop.1 hU_tail (ε ^ 2 / 16) (by positivity)
    have hR_tail_lt : ∫ y : E, (U y - min (U y) (R : ℝ)) ∂ρm < ε ^ 2 / 16 := by
      have hR0 := hR_tail R le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun y ↦
        sub_nonneg.2 (min_le_left _ _))] at hR0
      exact hR0
    let hR_bcf : BoundedContinuousFunction (E × E) ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun p : E × E ↦ min (‖g p.1 - p.2‖ ^ 2) (R : ℝ), by fun_prop⟩ (R : ℝ) fun p q ↦ by
          rw [Real.dist_eq, abs_le]; dsimp only [ContinuousMap.coe_mk]
          have hp0 : 0 ≤ min (‖g p.1 - p.2‖ ^ 2) (R : ℝ) :=
            le_min (sq_nonneg _) (Nat.cast_nonneg R)
          have hq0 : 0 ≤ min (‖g q.1 - q.2‖ ^ 2) (R : ℝ) :=
            le_min (sq_nonneg _) (Nat.cast_nonneg R)
          exact ⟨by linarith [hp0, min_le_right (‖g q.1 - q.2‖ ^ 2) (R : ℝ)],
            by linarith [hq0, min_le_right (‖g p.1 - p.2‖ ^ 2) (R : ℝ)]⟩
    have hlim_bcf : ∫ p : E × E, hR_bcf p ∂π_lim.toMeasure ≤ ε ^ 2 / 32 := by
      have hint_gp :
          Integrable (fun p : E × E ↦ ‖g p.1 - p.2‖ ^ 2) (graphPlan (T_opt : E → E) ν₀m) := by
        rw [graphPlan_def]
        refine (integrable_map_measure (by fun_prop)
          (TauCeti.aemeasurable_prodMk_self (Lp.aestronglyMeasurable T_opt).aemeasurable)).2 ?_
        have hbg : MemLp (fun x ↦ g x - T_opt x) 2 ν₀m := hg_memLp.sub (Lp.memLp T_opt)
        exact (memLp_two_iff_integrable_sq_norm hbg.aestronglyMeasurable).1 hbg
      rw [hπ_lim_eq]
      calc ∫ p : E × E, hR_bcf p ∂(graphPlan (T_opt : E → E) ν₀m)
          ≤ ∫ p : E × E, ‖g p.1 - p.2‖ ^ 2 ∂(graphPlan (T_opt : E → E) ν₀m) :=
            integral_mono (hR_bcf.integrable _) hint_gp fun p ↦ min_le_left _ _
        _ = ∫ x : E, ‖g x - T_opt x‖ ^ 2 ∂ν₀m :=
            integral_graphPlan (Lp.aestronglyMeasurable T_opt).aemeasurable (by fun_prop)
        _ = ∫ x : E, ‖T_opt x - g x‖ ^ 2 ∂ν₀m :=
            integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [norm_sub_rev])
        _ ≤ ε ^ 2 / 32 := hg_int
    have ht_bcf : Tendsto (fun k ↦ ∫ p : E × E, hR_bcf p ∂(π (φ k))) atTop
        (𝓝 (∫ p : E × E, hR_bcf p ∂π_lim.toMeasure)) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hφ_tend) hR_bcf
    obtain ⟨K_idx, hK_idx⟩ := Metric.tendsto_atTop.1 ht_bcf (ε ^ 2 / 32) (by positivity)
    have hhead_lt : ∫ p : E × E, hR_bcf p ∂(π (φ K_idx)) < ε ^ 2 / 16 := by
      have hab : |∫ p : E × E, hR_bcf p ∂(π (φ K_idx)) -
          ∫ p : E × E, hR_bcf p ∂π_lim.toMeasure| < ε ^ 2 / 32 := by
        simpa only [Real.dist_eq] using hK_idx K_idx le_rfl
      linarith [(abs_lt.1 hab).2]
    set n := φ K_idx
    have hint_g_all : Integrable (fun p : E × E ↦ ‖g p.1 - p.2‖ ^ 2) (π n) := by
      have hm1 : MemLp (fun p : E × E ↦ g p.1) 2 (π n) :=
        hg_memLp.comp_measurePreserving (hπ_cpl n).measurePreserving_fst
      have hm2 : MemLp (fun p : E × E ↦ p.2) 2 (π n) :=
        ρ.hasFiniteMoment.memLp_id.comp_measurePreserving (hπ_cpl n).measurePreserving_snd
      exact (memLp_two_iff_integrable_sq_norm (hm1.sub hm2).aestronglyMeasurable).1 (hm1.sub hm2)
    have hint_T_g : Integrable (fun p : E × E ↦ ‖T_opt p.1 - g p.1‖ ^ 2) (π n) := by
      have hm1 : MemLp (fun p : E × E ↦ T_opt p.1) 2 (π n) :=
        (Lp.memLp T_opt).comp_measurePreserving (hπ_cpl n).measurePreserving_fst
      have hm2 : MemLp (fun p : E × E ↦ g p.1) 2 (π n) :=
        hg_memLp.comp_measurePreserving (hπ_cpl n).measurePreserving_fst
      exact (memLp_two_iff_integrable_sq_norm (hm1.sub hm2).aestronglyMeasurable).1 (hm1.sub hm2)
    have hint_T_all : Integrable (fun p : E × E ↦ ‖T_opt p.1 - p.2‖ ^ 2) (π n) := by
      have hm1 : MemLp (fun p : E × E ↦ T_opt p.1) 2 (π n) :=
        (Lp.memLp T_opt).comp_measurePreserving (hπ_cpl n).measurePreserving_fst
      have hm2 : MemLp (fun p : E × E ↦ p.2) 2 (π n) :=
        ρ.hasFiniteMoment.memLp_id.comp_measurePreserving (hπ_cpl n).measurePreserving_snd
      exact (memLp_two_iff_integrable_sq_norm (hm1.sub hm2).aestronglyMeasurable).1 (hm1.sub hm2)
    have hsplit_g : ∫ p : E × E, ‖g p.1 - p.2‖ ^ 2 ∂(π n) < ε ^ 2 / 8 := by
      have heq_sum : ∫ p : E × E, ‖g p.1 - p.2‖ ^ 2 ∂(π n) =
          ∫ p : E × E, hR_bcf p ∂(π n) +
            ∫ p : E × E, (‖g p.1 - p.2‖ ^ 2 - hR_bcf p) ∂(π n) := by
        have ha := integral_add (hR_bcf.integrable (π n)) (hint_g_all.sub (hR_bcf.integrable (π n)))
        dsimp only [Pi.add_apply, Pi.sub_apply] at ha
        rw [← ha]; refine integral_congr_ae (.of_forall fun p ↦ ?_); ring
      have htail_le : ∫ p : E × E, (‖g p.1 - p.2‖ ^ 2 - hR_bcf p) ∂(π n) ≤
          ∫ y : E, (U y - min (U y) (R : ℝ)) ∂ρm := by
        have hint_U : Integrable (fun p : E × E ↦ U p.2 - min (U p.2) (R : ℝ)) (π n) :=
          (hπ_cpl n).integrable_comp_snd (hU_int.sub (hmin_int R))
        have hle_pt : ∀ p : E × E, ‖g p.1 - p.2‖ ^ 2 - hR_bcf p ≤ U p.2 - min (U p.2) (R : ℝ) :=
          fun p ↦ by
            have hgb : ‖g p.1‖ ≤ B := g.norm_coe_le_norm p.1
            have hU_ge : ‖g p.1 - p.2‖ ^ 2 ≤ U p.2 := by
              have ht : ‖g p.1 - p.2‖ ≤ B + ‖p.2‖ := (norm_sub_le _ _).trans (add_le_add hgb le_rfl)
              have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 ht
              nlinarith [sq_nonneg (B - ‖p.2‖)]
            dsimp only [hR_bcf, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
            rcases le_or_gt (‖g p.1 - p.2‖ ^ 2) (R : ℝ) with h1 | h2
            · rw [min_eq_left h1, sub_self]; exact sub_nonneg.2 (min_le_left _ _)
            · rw [min_eq_right h2.le, min_eq_right (h2.le.trans hU_ge)]; linarith
        have hm := integral_mono (hint_g_all.sub (hR_bcf.integrable _)) hint_U hle_pt
        have hcomp : ∫ p : E × E, (U p.2 - min (U p.2) (R : ℝ)) ∂(π n) =
            ∫ y : E, (U y - min (U y) (R : ℝ)) ∂ρm :=
          (hπ_cpl n).integral_comp_snd (hU_int.sub (hmin_int R)).aestronglyMeasurable
        exact hm.trans_eq hcomp
      linarith [heq_sum, hhead_lt, htail_le, hR_tail_lt]
    have hfinal_lt : ∫ p : E × E, ‖T_opt p.1 - p.2‖ ^ 2 ∂(π n) < ε ^ 2 := by
      have htri_all : ∫ p : E × E, ‖T_opt p.1 - p.2‖ ^ 2 ∂(π n) ≤
          2 * ∫ p : E × E, ‖T_opt p.1 - g p.1‖ ^ 2 ∂(π n) +
            2 * ∫ p : E × E, ‖g p.1 - p.2‖ ^ 2 ∂(π n) := by
        have hpt : ∀ p : E × E,
            ‖T_opt p.1 - p.2‖ ^ 2 ≤ 2 * ‖T_opt p.1 - g p.1‖ ^ 2 + 2 * ‖g p.1 - p.2‖ ^ 2 :=
          fun p ↦ by
            have hs : T_opt p.1 - p.2 = (T_opt p.1 - g p.1) + (g p.1 - p.2) := by abel
            have ht : ‖T_opt p.1 - p.2‖ ≤ ‖T_opt p.1 - g p.1‖ + ‖g p.1 - p.2‖ := by
              rw [hs]; exact norm_add_le _ _
            have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 ht
            nlinarith [sq_nonneg (‖T_opt p.1 - g p.1‖ - ‖g p.1 - p.2‖)]
        have hm := integral_mono hint_T_all ((hint_T_g.const_mul 2).add (hint_g_all.const_mul 2))
          hpt
        have ha := integral_add (hint_T_g.const_mul 2) (hint_g_all.const_mul 2)
        dsimp only [Pi.add_apply] at hm
        rwa [ha, integral_const_mul, integral_const_mul] at hm
      have hTg_eq : ∫ p : E × E, ‖T_opt p.1 - g p.1‖ ^ 2 ∂(π n) =
          ∫ x : E, ‖T_opt x - g x‖ ^ 2 ∂ν₀m :=
        (hπ_cpl n).integral_comp_fst
          (((Lp.memLp T_opt).sub hg_memLp).aestronglyMeasurable |>.norm.pow 2)
      linarith [htri_all, hTg_eq, hg_int, hsplit_g, sq_pos_of_pos hε]
    exact not_lt_of_gt hfinal_lt (hlower_eps n)
  filter_upwards [Metric.ball_mem_nhds ν₀ (by positivity : (0 : ℝ) < 2 * ε), hlower_ev]
    with ν hν_ball hlow
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun γ hγ ↦ ?_⟩
  simp only [EReal.toReal_coe]
  have hup := hupper_all ν γ hγ
  have h_half_sq : (1 / 2 : ℝ) * dist ν₀ ν ^ 2 ≤ ε * dist ν₀ ν := by
    have hd : dist ν₀ ν < 2 * ε := by simpa only [Metric.mem_ball, dist_comm] using hν_ball
    nlinarith [dist_nonneg (x := ν₀) (y := ν)]
  exact abs_le.2 ⟨hlow γ hγ, hup.trans h_half_sq⟩

/-- **Tangent Wasserstein gradient of `(1 / 2) * W₂²(·, ρ)`** (`appendix/add_results.tex:160`):
for `ν₀ ≪ volume` and any quadratic optimal transport map `T_opt ∈ L²(ν₀)` from `ν₀` to `ρ`,
`idLp ν₀ - T_opt` is the unique tangent Wasserstein gradient of `ν ↦ (1 / 2) * dist ν ρ ^ 2` at
`ν₀`. -/
theorem hasTangentWassersteinGradAt_half_dist_sq {ν₀ ρ : WassersteinSpace 2 E}
    (hν₀ : ((ν₀ : ProbabilityMeasure E) : Measure E) ≪ volume)
    {T_opt : Lp E 2 ((ν₀ : ProbabilityMeasure E) : Measure E)}
    (hT_opt : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      (graphPlan (T_opt : E → E) ((ν₀ : ProbabilityMeasure E) : Measure E))
      ((ν₀ : ProbabilityMeasure E) : Measure E) ((ρ : ProbabilityMeasure E) : Measure E)) :
    HasTangentWassersteinGradAt (fun ν ↦ (((1 / 2 : ℝ) * dist ν ρ ^ 2 : ℝ) : EReal)) ν₀
      (idLp ν₀ - T_opt) := by
  have hgrad := hasWassersteinGradAt_half_dist_sq hν₀ hT_opt
  obtain ⟨u, hconv, -, hbot, hdiff, hae, -⟩ := graphPlan_ae_eq_optimal hν₀ T_opt hT_opt
  have hm : MemLp (∇ fun x ↦ (u x).toReal) 2 ((ν₀ : ProbabilityMeasure E) : Measure E) :=
    (Lp.memLp T_opt).ae_eq hae
  have htan_grad :=
    gradient_convex_ereal_mem_wassersteinTangentSpace ((ν₀ : ProbabilityMeasure E) : Measure E)
      hconv hbot hdiff hm
  have hT_eq : T_opt = hm.toLp (∇ fun x ↦ (u x).toReal) :=
    Lp.ext (hae.trans hm.coeFn_toLp.symm)
  have hT_tan : T_opt ∈ TauCeti.wassersteinTangentSpace ((ν₀ : ProbabilityMeasure E) : Measure E) :=
    hT_eq ▸ htan_grad
  exact ⟨hgrad, Submodule.sub_mem _ (idLp_mem_wassersteinTangentSpace ν₀) hT_tan⟩

/-- Existence of a Brenier optimal transport map `T_opt ∈ L²(ν₀)` from `ν₀ ≪ volume` to `ρ`
yielding `idLp ν₀ - T_opt` as the tangent Wasserstein gradient of `(1 / 2) * W₂²(·, ρ)`. -/
theorem exists_hasTangentWassersteinGradAt_half_dist_sq (ν₀ ρ : WassersteinSpace 2 E)
    (hν₀ : ((ν₀ : ProbabilityMeasure E) : Measure E) ≪ volume) :
    ∃ T_opt : Lp E 2 ((ν₀ : ProbabilityMeasure E) : Measure E),
      pushforwardMeasure ν₀ T_opt = ρ ∧
      IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
        (graphPlan (T_opt : E → E) ((ν₀ : ProbabilityMeasure E) : Measure E))
        ((ν₀ : ProbabilityMeasure E) : Measure E) ((ρ : ProbabilityMeasure E) : Measure E) ∧
      HasTangentWassersteinGradAt (fun ν ↦ (((1 / 2 : ℝ) * dist ν ρ ^ 2 : ℝ) : EReal)) ν₀
        (idLp ν₀ - T_opt) := by
  let ν₀m := ((ν₀ : ProbabilityMeasure E) : Measure E)
  let ρm := ((ρ : ProbabilityMeasure E) : Measure E)
  have hfin : transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) ν₀m ρm ≠ ∞ :=
    TauCeti.transportCost_norm_sub_sq_div_two_ne_top ν₀ ρ
  obtain ⟨u, -, -, -, -, hT_ot, hopt_iff, -⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient (ρ := volume) hν₀ hfin
  let grad_u : E → E := ∇ fun x ↦ (u x).toReal
  have hm : MemLp grad_u 2 ν₀m := by
    have hm_ρ : MemLp id 2 (ν₀m.map grad_u) := by
      rw [hT_ot.toHasLaw.map_eq]; exact ρ.hasFiniteMoment.memLp_id
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (TauCeti.measurable_gradient _).aemeasurable).1 hm_ρ
  let T_opt : Lp E 2 ν₀m := hm.toLp grad_u
  have hgp_eq : graphPlan (T_opt : E → E) ν₀m = graphPlan grad_u ν₀m := by
    simp only [graphPlan_def]
    exact Measure.map_congr (hm.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hT_push : pushforwardMeasure ν₀ T_opt = ρ := by
    apply WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [coe_pushforwardMeasure, Measure.map_congr hm.coeFn_toLp, hT_ot.toHasLaw.map_eq]
  have hT_opt_edist : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      (graphPlan (T_opt : E → E) ν₀m) ν₀m ρm :=
    TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two ((hopt_iff _).2 hgp_eq)
  exact ⟨T_opt, hT_push, hT_opt_edist, hasTangentWassersteinGradAt_half_dist_sq hν₀ hT_opt_edist⟩

end HalfWassersteinDistGrad

end Papers.arxiv_2406_08938
