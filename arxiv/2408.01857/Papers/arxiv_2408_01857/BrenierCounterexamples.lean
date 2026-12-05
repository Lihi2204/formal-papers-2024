/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Karris, Evangelos A. Nikitopoulos,
   Ioannis G. Kevrekidis, Seungjoon Lee, Alexander Cloninger, "Using Linearized Optimal
   Transport to Predict the Evolution of Stochastic Particle Systems", arXiv:2408.01857,
   https://arxiv.org/abs/2408.01857. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Counterexamples for Literal Hypotheses in Theorem 2.1 (Brenier) of `arXiv:2408.01857`

This module formalizes three concrete counterexamples on `EuclideanSpace ℝ (Fin 1)` establishing
the mathematical necessity of the sharpened hypotheses in Brenier's theorem
(`ArXivSubmission20251116.tex:273,275`), alongside `Papers.arxiv_2408_01857.brenier_theorem` in
`Papers/arxiv_2408_01857/OptimalTransportBackground.lean`:

1. **`brenier_wrong_measure_counterexample` (L273 `dμ(x)` vs `dσ(x)`)**:
   with `σ = Unif([0,1])` and `μ = Unif([0, 1/2])`, `μ ≪ σ ≪ volume`, `T(x) = (1/2) • x` is the
   `σ`-a.e. unique Brenier map, `W₂(σ, μ)² = 1/12`, whereas `∫ ‖x - S(x)‖² dμ(x) = 1/48 ≠ 1/12`
   for every `σ`-a.e. representative `S =ᵐ[σ] T`.
2. **`brenier_real_convex_counterexample` (L275 finite `ℝ`-valued potential `φ : ℝ^d → ℝ`)**:
   with `σ = Unif([0,1])` and `μ = N(0,1)`, no everywhere-finite convex `φ : ℝ¹ → ℝ` can satisfy
   `T = ∇φ` `σ`-a.e. for any transport map `T` pushing `σ` to `μ` (`φ` must take values in
   `(-∞, +∞]`).
3. **`brenier_additive_const_counterexample` (L275 additive-constant potential uniqueness)**:
   with `σ = μ = ½ Unif([0,1]) + ½ Unif([2,3]) ≪ volume` (disconnected support), `T = id` is
   optimal, yet there exist everywhere-`C¹` convex potentials `φ₁, φ₂ : ℝ¹ → ℝ` with
   `∇φ₁ = ∇φ₂ = id` `σ`-a.e. whose difference is `0` on `[0,1]` and `-1/4` on `[2,3]`.

## Main declarations

* `Papers.arxiv_2408_01857.brenier_wrong_measure_counterexample`
* `Papers.arxiv_2408_01857.brenier_real_convex_counterexample`
* `Papers.arxiv_2408_01857.brenier_additive_const_counterexample`

## Source correspondence

* `ArXivSubmission20251116.tex` (`L268–276`, Theorem 2.1).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2408_01857

section BrenierCounterexamples

private def euclFinOneEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
  invFun y := y 0
  left_inv _ := rfl
  right_inv y := by ext i; rw [Fin.eq_zero i]
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, Finset.univ_unique, Finset.sum_singleton, sq_abs]
    exact Real.sqrt_sq_eq_abs x

private lemma euclFinOneEquiv_apply (x : ℝ) (i : Fin 1) : euclFinOneEquiv x i = x := by
  rfl

private lemma map_euclFinOneEquiv_volume :
    (volume : Measure ℝ).map euclFinOneEquiv = (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  euclFinOneEquiv.measurePreserving.map_eq

private lemma map_euclFinOneEquiv_hasFiniteMoment_of_bounded
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {a b : ℝ}
    (hsupp : ∀ᵐ x ∂ν, x ∈ Ioc a b) :
    TauCeti.HasFiniteMoment 2 (ν.map euclFinOneEquiv) := by
  refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : EuclideanSpace ℝ (Fin 1))
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := max |a| |b|)) ?_
  rw [ae_map_iff euclFinOneEquiv.continuous.measurable.aemeasurable]
  · filter_upwards [hsupp] with x hx
    simp only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map,
      Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [hx.1, neg_abs_le a, le_max_left |a| |b|],
      by linarith [hx.2, le_abs_self b, le_max_right |a| |b|]⟩
  · exact measurableSet_closedBall

private lemma isProbabilityMeasure_map_euclFinOneEquiv
    {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ν.map euclFinOneEquiv) :=
  (Measure.isProbabilityMeasure_map_iff
    euclFinOneEquiv.continuous.measurable.aemeasurable).2 inferInstance

private lemma coe_wasserstein_mk (ν : Measure (EuclideanSpace ℝ (Fin 1)))
    (hp : IsProbabilityMeasure ν) (hν : TauCeti.HasFiniteMoment 2 ν) :
    ((TauCeti.WassersteinSpace.mk ⟨ν, hp⟩ hν :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) = ν :=
  congrArg (fun ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) ↦
    (ρ : Measure (EuclideanSpace ℝ (Fin 1)))) (TauCeti.WassersteinSpace.coe_mk ⟨ν, hp⟩ hν)

private lemma uniformMeasure_ac_volume (a b : ℝ) :
    TauCeti.Probability.uniformMeasure a b ≪ volume := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul]
  exact Measure.restrict_le_self.absolutelyContinuous.smul_left _

private lemma convexOn_mul_norm_sq (c : ℝ) (hc : 0 ≤ c) :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ c * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    simpa [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
      norm_add_le (a • x) (b • y)
  have h2 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have heq : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      calc
        a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
            = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
              rw [hab, one_mul]
        _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
  calc
    c * ‖a • x + b • y‖ ^ 2 ≤ c * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (h2.trans h3) hc
    _ = a • (c * ‖x‖ ^ 2) + b • (c * ‖y‖ ^ 2) := by simp [smul_eq_mul]; ring

/-- Counterexample showing that the quadratic transport cost in Brenier's theorem must be
integrated against the source measure `σ` rather than the target measure `μ`
(`ArXivSubmission20251116.tex:273`): taking `σ = Unif([0,1])` and `μ = Unif([0, 1/2])` on
`EuclideanSpace ℝ (Fin 1)` (so `μ ≪ σ ≪ volume`), the unique Brenier optimal transport map
`T(x) = (1/2) • x = ∇(‖x‖² / 4)` satisfies `W₂(σ, μ)² = 1/12`, whereas for every
`σ`-a.e. equal representative `S =ᵐ[σ] T`, `∫ ‖x - S(x)‖² dμ(x) = 1/48 ≠ 1/12`. -/
theorem brenier_wrong_measure_counterexample :
    ∃ (σ μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)))
      (T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
          Measure (EuclideanSpace ℝ (Fin 1))) ≪ volume ∧
        TauCeti.IsKantorovichOptimalTransportMap
          (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
            ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1)))
          ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1))) T ∧
        (∀ S : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
          TauCeti.IsKantorovichOptimalTransportMap
            (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
              ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
            ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
              Measure (EuclideanSpace ℝ (Fin 1)))
            ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
              Measure (EuclideanSpace ℝ (Fin 1))) S →
            S =ᵐ[((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
              Measure (EuclideanSpace ℝ (Fin 1)))] T) ∧
        dist σ μ ^ 2 = 1 / 12 ∧
        ∀ S : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
          S =ᵐ[((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1)))] T →
          ∫ x, ‖x - S x‖ ^ 2 ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1))) = 1 / 48 := by
  let σ₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let μ₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 (1 / 2)
  have hσ₀_isProb : IsProbabilityMeasure σ₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hμ₀_isProb : IsProbabilityMeasure μ₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hσ₀_prob : IsProbabilityMeasure (σ₀.map euclFinOneEquiv) :=
    isProbabilityMeasure_map_euclFinOneEquiv
  have hμ₀_prob : IsProbabilityMeasure (μ₀.map euclFinOneEquiv) :=
    isProbabilityMeasure_map_euclFinOneEquiv
  have hσ_mom : TauCeti.HasFiniteMoment 2 (σ₀.map euclFinOneEquiv) :=
    map_euclFinOneEquiv_hasFiniteMoment_of_bounded TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have hμ_mom : TauCeti.HasFiniteMoment 2 (μ₀.map euclFinOneEquiv) :=
    map_euclFinOneEquiv_hasFiniteMoment_of_bounded TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  let σ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) :=
    TauCeti.WassersteinSpace.mk ⟨σ₀.map euclFinOneEquiv, hσ₀_prob⟩ hσ_mom
  let μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) :=
    TauCeti.WassersteinSpace.mk ⟨μ₀.map euclFinOneEquiv, hμ₀_prob⟩ hμ_mom
  let T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (1 / 2 : ℝ) • x
  have hσ_coe : ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) = σ₀.map euclFinOneEquiv :=
    coe_wasserstein_mk _ hσ₀_prob hσ_mom
  have hμ_coe : ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) = μ₀.map euclFinOneEquiv :=
    coe_wasserstein_mk _ hμ₀_prob hμ_mom
  have hσ_ac : ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) ≪ volume := by
    rw [hσ_coe, ← map_euclFinOneEquiv_volume]
    exact (uniformMeasure_ac_volume 0 1).map euclFinOneEquiv.continuous.measurable
  have hμ_ac_σ : ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) ≪
      ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1))) := by
    rw [hμ_coe, hσ_coe]
    refine Measure.AbsolutelyContinuous.map ?_ euclFinOneEquiv.continuous.measurable
    dsimp only [μ₀, σ₀]
    rw [TauCeti.Probability.uniformMeasure_eq_smul, TauCeti.Probability.uniformMeasure_eq_smul]
    have h1 : (ENNReal.ofReal ((1 : ℝ) - 0))⁻¹ = 1 := by norm_num
    rw [h1, one_smul]
    exact (Measure.restrict_mono (Ioc_subset_Ioc_right (by norm_num))
      le_rfl).absolutelyContinuous.smul_left _
  have hmap_law : σ₀.map (fun x : ℝ ↦ (1 / 2 : ℝ) * x) = μ₀ := by
    simpa [σ₀, μ₀] using TauCeti.Probability.map_uniformMeasure_affine (a := 0) (b := 1 / 2)
      (by norm_num)
  have hT_meas : Measurable T := (continuous_const_smul (1 / 2 : ℝ)).measurable
  have hT_law : HasLaw T ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1)))
      ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1))) := by
    refine ⟨hT_meas.aemeasurable, ?_⟩
    have hm : Measurable (fun x : ℝ ↦ (1 / 2 : ℝ) * x) :=
      (continuous_const_smul (1 / 2 : ℝ)).measurable
    rw [hσ_coe, hμ_coe, Measure.map_map hT_meas euclFinOneEquiv.continuous.measurable,
      show (T ∘ euclFinOneEquiv) = (euclFinOneEquiv ∘ fun x : ℝ ↦ (1 / 2 : ℝ) * x) from by
        ext x i; simp [T, euclFinOneEquiv_apply],
      ← Measure.map_map euclFinOneEquiv.continuous.measurable hm, hmap_law]
  let u : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ (((1 / 4 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
  have hu_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | u p.1 ≤ p.2} := by
    have hcv := convexOn_mul_norm_sq (1 / 4) (by norm_num)
    have heq : {p : EuclideanSpace ℝ (Fin 1) × ℝ | u p.1 ≤ p.2} =
        {p : EuclideanSpace ℝ (Fin 1) × ℝ | p.1 ∈ univ ∧ (1 / 4 : ℝ) * ‖p.1‖ ^ 2 ≤ p.2} := by
      ext p
      simp only [u, mem_ofPred_eq, EReal.coe_le_coe_iff, mem_univ, true_and]
    rw [heq]
    exact hcv.convex_epigraph
  have hu_real : (fun x' : EuclideanSpace ℝ (Fin 1) ↦ (u x').toReal) =
      fun x' ↦ (1 / 2 : ℝ) / 2 * ‖x'‖ ^ 2 + 0 := by
    ext x'
    simp only [u, EReal.toReal_coe]
    ring
  have hu_grad : ∀ x, ∇ (fun x' ↦ (u x').toReal) x = T x := fun x ↦ by
    rw [hu_real, TauCeti.gradient_mul_norm_sq_add (1 / 2) 0 x]
  have hT_opt : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) : Measure (EuclideanSpace ℝ (Fin 1)))
      ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) : Measure (EuclideanSpace ℝ (Fin 1)))
      T := by
    have hgrad : TauCeti.IsKantorovichOptimalTransportMap
        (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) : Measure (EuclideanSpace ℝ (Fin 1)))
        ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) : Measure (EuclideanSpace ℝ (Fin 1)))
        (∇ fun x ↦ (u x).toReal) :=
      TauCeti.isKantorovichOptimalTransportMap_gradient σ.hasFiniteMoment.memLp_id
        μ.hasFiniteMoment.memLp_id hu_conv (fun _ ↦ EReal.coe_ne_bot _)
        (.of_forall fun x ↦ ⟨EReal.coe_ne_top _, by
          rw [hu_real]
          exact (TauCeti.hasGradientAt_mul_norm_sq_add (1 / 2) 0 x).differentiableAt⟩)
        (by simpa only [show (∇ fun x ↦ (u x).toReal) = T from funext hu_grad] using hT_law)
    simpa only [show (∇ fun x ↦ (u x).toReal) = T from funext hu_grad] using hgrad
  have hT_uniq : ∀ S : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) : Measure (EuclideanSpace ℝ (Fin 1)))
        ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) : Measure (EuclideanSpace ℝ (Fin 1)))
        S →
        S =ᵐ[((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
          Measure (EuclideanSpace ℝ (Fin 1)))] T := by
    intro S hS
    have hc : Continuous (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) :=
      ENNReal.continuous_ofReal.comp
        (((continuous_norm.comp (continuous_fst.sub continuous_snd)).pow 2).div_const 2)
    have hπS := (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      hS.toHasLaw hc.measurable.aemeasurable).1 hS
    have hπT := (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      hT_law hc.measurable.aemeasurable).1 hT_opt
    have hfin := TauCeti.transportCost_norm_sub_sq_div_two_ne_top σ μ
    exact (TauCeti.graphPlan_eq_graphPlan_iff hS.toHasLaw.aemeasurable
      hT_law.aemeasurable).1 (hπS.unique hσ_ac hπT hfin)
  have hW2 : dist σ μ ^ 2 = 1 / 12 := by
    have hc : Continuous (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) :=
      ENNReal.continuous_ofReal.comp
        (((continuous_norm.comp (continuous_fst.sub continuous_snd)).pow 2).div_const 2)
    have hπT := (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      hT_law hc.measurable.aemeasurable).1 hT_opt
    have hπT2 : TauCeti.IsOptimalCoupling
        (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ edist z.1 z.2 ^ (2 : ℝ))
        (TauCeti.graphPlan T ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
          Measure (EuclideanSpace ℝ (Fin 1))))
        ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) : Measure (EuclideanSpace ℝ (Fin 1)))
        ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
          Measure (EuclideanSpace ℝ (Fin 1))) := by
      have hcost : (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          edist z.1 z.2 ^ (2 : ℝ)) =
          fun z ↦ (2 : ℝ≥0∞) * ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) :=
        funext TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two
      rw [hcost]
      exact hπT.const_mul ENNReal.ofNat_ne_top
    have hsq := TauCeti.WassersteinSpace.dist_sq_eq_integral hπT2
    have h_int_eq : ∫ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), ‖z.1 - z.2‖ ^ 2
          ∂(TauCeti.graphPlan T ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1)))) =
        ∫ x, ‖x - T x‖ ^ 2 ∂((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
          Measure (EuclideanSpace ℝ (Fin 1))) := by
      rw [TauCeti.graphPlan_def]
      exact integral_map (measurable_id.prodMk hT_meas).aemeasurable
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).pow 2).aestronglyMeasurable
    rw [h_int_eq] at hsq
    have hf_aesm : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x - T x‖ ^ 2) (σ₀.map euclFinOneEquiv) :=
      ((continuous_id.sub (continuous_const_smul (1 / 2 : ℝ))).norm.pow 2).aestronglyMeasurable
    rw [hsq, hσ_coe, integral_map euclFinOneEquiv.continuous.measurable.aemeasurable hf_aesm]
    have hint_simp : (fun x : ℝ ↦ ‖euclFinOneEquiv x - T (euclFinOneEquiv x)‖ ^ 2) =
        fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 2 := by
      funext x
      have : euclFinOneEquiv x - T (euclFinOneEquiv x) = euclFinOneEquiv ((1 / 2 : ℝ) * x) := by
        ext i; simp [T, euclFinOneEquiv_apply]; ring
      rw [this, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs, mul_pow]
      norm_num
    rw [hint_simp, TauCeti.Probability.integral_uniformMeasure (by norm_num), sub_zero, inv_one,
      one_smul, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  refine ⟨σ, μ, T, hσ_ac, hT_opt, hT_uniq, hW2, fun S hST ↦ ?_⟩
  have hS_ae_μ : S =ᵐ[((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1)))] T := hμ_ac_σ.ae_eq hST
  have h_eq : ∫ x, ‖x - S x‖ ^ 2 ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1))) =
      ∫ x, ‖x - T x‖ ^ 2 ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1))) :=
    integral_congr_ae (hS_ae_μ.mono fun x hx ↦ congrArg (fun y ↦ ‖x - y‖ ^ 2) hx)
  have hf_aesm : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x - T x‖ ^ 2) (μ₀.map euclFinOneEquiv) :=
    ((continuous_id.sub (continuous_const_smul (1 / 2 : ℝ))).norm.pow 2).aestronglyMeasurable
  rw [h_eq, hμ_coe, integral_map euclFinOneEquiv.continuous.measurable.aemeasurable hf_aesm]
  have hint_simp : (fun x : ℝ ↦ ‖euclFinOneEquiv x - T (euclFinOneEquiv x)‖ ^ 2) =
      fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 2 := by
    funext x
    have : euclFinOneEquiv x - T (euclFinOneEquiv x) = euclFinOneEquiv ((1 / 2 : ℝ) * x) := by
      ext i; simp [T, euclFinOneEquiv_apply]; ring
    rw [this, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs, mul_pow]
    norm_num
  rw [hint_simp, TauCeti.Probability.integral_uniformMeasure (by norm_num), sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- Counterexample showing that a Brenier convex potential cannot in general be taken to be
everywhere finite (`ℝ`-valued) (`ArXivSubmission20251116.tex:275`): for `σ = Unif([0,1])` and
`μ = N(0,1)` on `EuclideanSpace ℝ (Fin 1)`, both in `P₂` with `σ ≪ volume`, no everywhere-finite
convex function `φ : ℝ¹ → ℝ` can satisfy `T = ∇φ` `σ`-a.e. for any transport map `T` pushing `σ`
to `μ` (a convex potential must be allowed to take values in `(-∞, +∞]`). -/
theorem brenier_real_convex_counterexample :
    ∃ (σ μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1))),
      ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
          Measure (EuclideanSpace ℝ (Fin 1))) ≪ volume ∧
        ¬ ∃ (φ : EuclideanSpace ℝ (Fin 1) → ℝ)
            (T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
          ConvexOn ℝ univ φ ∧
            HasLaw T
              ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
                Measure (EuclideanSpace ℝ (Fin 1)))
              ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
                Measure (EuclideanSpace ℝ (Fin 1))) ∧
            (∀ᵐ x ∂((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
              Measure (EuclideanSpace ℝ (Fin 1))),
              DifferentiableAt ℝ φ x ∧ T x = ∇ φ x) := by
  let σ₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let μ₀ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have hσ₀_isProb : IsProbabilityMeasure σ₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hσ₀_prob : IsProbabilityMeasure (σ₀.map euclFinOneEquiv) :=
    isProbabilityMeasure_map_euclFinOneEquiv
  have hμ₀_prob : IsProbabilityMeasure (μ₀.map euclFinOneEquiv) :=
    isProbabilityMeasure_map_euclFinOneEquiv
  have hσ_mom : TauCeti.HasFiniteMoment 2 (σ₀.map euclFinOneEquiv) :=
    map_euclFinOneEquiv_hasFiniteMoment_of_bounded TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have hμ_mom : TauCeti.HasFiniteMoment 2 (μ₀.map euclFinOneEquiv) := by
    have hml : MemLp (id : ℝ → ℝ) 2 μ₀ := ProbabilityTheory.memLp_id_gaussianReal 2
    have hint : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) μ₀ := hml.integrable_norm_pow (by norm_num)
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top 0
        (μ₀.map euclFinOneEquiv), ENNReal.toReal_ofNat]
    have hm_ed : Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦
        edist (0 : EuclideanSpace ℝ (Fin 1)) y ^ (2 : ℝ)) :=
      (measurable_edist.comp (measurable_const.prodMk measurable_id)).pow_const 2
    rw [lintegral_map hm_ed euclFinOneEquiv.continuous.measurable]
    have h_eq : (fun x : ℝ ↦ edist (0 : EuclideanSpace ℝ (Fin 1)) (euclFinOneEquiv x) ^ (2 : ℝ)) =
        fun x : ℝ ↦ ‖‖x‖ ^ 2‖ₑ := by
      funext x
      rw [edist_zero_left, LinearIsometryEquiv.nnNorm_map]
      simp [eNorm_eq_nnNorm]
    rw [h_eq]
    exact hint.hasFiniteIntegral.ne
  let σ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) :=
    TauCeti.WassersteinSpace.mk ⟨σ₀.map euclFinOneEquiv, hσ₀_prob⟩ hσ_mom
  let μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) :=
    TauCeti.WassersteinSpace.mk ⟨μ₀.map euclFinOneEquiv, hμ₀_prob⟩ hμ_mom
  have hσ_coe : ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) = σ₀.map euclFinOneEquiv :=
    coe_wasserstein_mk _ hσ₀_prob hσ_mom
  have hμ_coe : ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) = μ₀.map euclFinOneEquiv :=
    coe_wasserstein_mk _ hμ₀_prob hμ_mom
  have hσ_ac : ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) ≪ volume := by
    rw [hσ_coe, ← map_euclFinOneEquiv_volume]
    exact (uniformMeasure_ac_volume 0 1).map euclFinOneEquiv.continuous.measurable
  refine ⟨σ, μ, hσ_ac, ?_⟩
  rintro ⟨φ, T, hφ_conv, hT_law, hT_ae⟩
  let φ₀ : ℝ → ℝ := φ ∘ euclFinOneEquiv
  have hφ₀_conv : ConvexOn ℝ univ φ₀ :=
    hφ_conv.comp_linearMap (euclFinOneEquiv : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
  let B : ℝ := φ₀ 2 - φ₀ 1
  have hT_bdd : ∀ᵐ x ∂((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))), (T x) 0 ≤ B := by
    have hae_Ioc : ∀ᵐ x ∂((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1))), x 0 ∈ Ioc (0 : ℝ) 1 := by
      have hs : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioc (0 : ℝ) 1} :=
        measurableSet_Ioc.preimage (PiLp.continuous_apply 2 _ 0).measurable
      rw [hσ_coe, ae_map_iff euclFinOneEquiv.continuous.measurable.aemeasurable hs]
      exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    filter_upwards [hT_ae, hae_Ioc] with x ⟨hdiff, hgrad⟩ hx
    have hx' : euclFinOneEquiv (x 0) = x := by ext i; rw [Fin.eq_zero i]; rfl
    have hdiff' : DifferentiableAt ℝ φ (euclFinOneEquiv (x 0)) := by rwa [hx']
    have hcomp : DifferentiableAt ℝ φ₀ (x 0) :=
      hdiff'.comp (x 0) euclFinOneEquiv.differentiableAt
    have hderiv_eq : deriv φ₀ (x 0) = (∇ φ x) 0 := by
      have h2 : HasDerivAt (euclFinOneEquiv : ℝ → EuclideanSpace ℝ (Fin 1))
          (euclFinOneEquiv 1) (x 0) := by
        simpa using euclFinOneEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasDerivAt
      have hhas := hdiff'.hasGradientAt.hasFDerivAt.comp_hasDerivAt (x 0) h2
      rw [show φ₀ = φ ∘ euclFinOneEquiv from rfl, hhas.deriv, hx']
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Finset.univ_unique, Fin.default_eq_zero, euclFinOneEquiv_apply]
    have hsl1 : deriv φ₀ (x 0) ≤ slope φ₀ (x 0) 2 :=
      hφ₀_conv.deriv_le_slope (mem_univ _) (mem_univ _) (by linarith [hx.2]) hcomp
    have hs12 : slope φ₀ (x 0) 2 ≤ slope φ₀ 1 2 := by
      by_cases hx1 : x 0 = 1
      · rw [hx1]
      · have hxlt : x 0 < 1 := lt_of_le_of_ne hx.2 hx1
        have hsec := hφ₀_conv.secant_mono_aux3 (mem_univ (x 0)) (mem_univ 2) hxlt (by norm_num)
        simpa [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul] using hsec
    have hB : slope φ₀ 1 2 = B := by
      simp only [slope, B, vsub_eq_sub, smul_eq_mul]
      norm_num
    rw [hgrad, ← hderiv_eq]
    linarith [hsl1, hs12, hB]
  have hmeas_zero : ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) {z | B < z 0} = 0 := by
    have hs : MeasurableSet {z : EuclideanSpace ℝ (Fin 1) | B < z 0} :=
      measurableSet_Ioi.preimage (PiLp.continuous_apply 2 _ 0).measurable
    rw [← hT_law.map_eq, Measure.map_apply_of_aemeasurable hT_law.aemeasurable hs]
    exact measure_mono_null (fun x hx ↦ not_le.2 hx) (ae_iff.1 hT_bdd)
  have hmeas_pos : ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) {z | B < z 0} ≠ 0 := by
    have hs : MeasurableSet {z : EuclideanSpace ℝ (Fin 1) | B < z 0} :=
      measurableSet_Ioi.preimage (PiLp.continuous_apply 2 _ 0).measurable
    rw [hμ_coe, Measure.map_apply euclFinOneEquiv.continuous.measurable hs]
    have hpre : euclFinOneEquiv ⁻¹' {z | B < z 0} = Ioi B := by ext t; simp [euclFinOneEquiv_apply]
    rw [hpre, ProbabilityTheory.gaussianReal_apply 0 one_ne_zero (Ioi B)]
    rw [ne_eq, lintegral_eq_zero_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)]
    intro hzero
    have hsupp := ProbabilityTheory.support_gaussianPDF (μ := 0) (v := 1) one_ne_zero
    have hae : ∀ᵐ x ∂(volume.restrict (Ioi B)),
        x ∉ Function.support (ProbabilityTheory.gaussianPDF 0 1) :=
      hzero.mono fun x hx hmem ↦ hmem hx
    rw [hsupp] at hae
    have h1 : (volume.restrict (Ioi B)) univ = 0 := by
      simpa using ae_iff.1 hae
    rw [Measure.restrict_apply_univ, Real.volume_Ioi] at h1
    exact absurd h1 ENNReal.top_ne_zero
  exact hmeas_pos hmeas_zero

/-- Counterexample showing that `σ`-a.e. uniqueness of the Brenier convex potential up to an
additive constant can fail when the support of `σ` is disconnected
(`ArXivSubmission20251116.tex:275`): on `EuclideanSpace ℝ (Fin 1)`, with
`σ = μ = ½ Unif([0,1]) + ½ Unif([2,3]) ≪ volume` (disconnected support), `T = id` is the unique
Brenier map, yet there exist everywhere-`C¹` convex functions `φ₁, φ₂ : ℝ¹ → ℝ` with
`∇φ₁ = ∇φ₂ = id` `σ`-a.e. whose difference is `0` on `[0,1]` and `-1/4` on `[2,3]`, so
`φ₂ - φ₁` is not `σ`-a.e. equal to any constant. -/
theorem brenier_additive_const_counterexample :
    ∃ (σ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)))
      (φ₁ φ₂ : EuclideanSpace ℝ (Fin 1) → ℝ),
      ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
          Measure (EuclideanSpace ℝ (Fin 1))) ≪ volume ∧
        ContDiff ℝ 1 φ₁ ∧ ContDiff ℝ 1 φ₂ ∧
        ConvexOn ℝ univ φ₁ ∧ ConvexOn ℝ univ φ₂ ∧
        TauCeti.IsKantorovichOptimalTransportMap
          (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
            ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1)))
          ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1)))
          (∇ φ₁) ∧
        TauCeti.IsKantorovichOptimalTransportMap
          (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
            ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1)))
          ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1)))
          (∇ φ₂) ∧
        (∇ φ₁ =ᵐ[((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
          Measure (EuclideanSpace ℝ (Fin 1)))] id) ∧
        (∇ φ₂ =ᵐ[((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
          Measure (EuclideanSpace ℝ (Fin 1)))] id) ∧
        ∀ c : ℝ, ¬ (∀ᵐ x ∂((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
          Measure (EuclideanSpace ℝ (Fin 1))), φ₂ x - φ₁ x = c) := by
  let σA : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let σB : Measure ℝ := TauCeti.Probability.uniformMeasure 2 3
  have hσA_prob : IsProbabilityMeasure σA :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hσB_prob : IsProbabilityMeasure σB :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let σ₀ : Measure ℝ := (1 / 2 : ℝ≥0∞) • σA + (1 / 2 : ℝ≥0∞) • σB
  have hσ₀_prob : IsProbabilityMeasure σ₀ := ⟨by
    simp only [σ₀, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have hσ_prob : IsProbabilityMeasure (σ₀.map euclFinOneEquiv) :=
    isProbabilityMeasure_map_euclFinOneEquiv
  have hσ₀_supp : ∀ᵐ x ∂σ₀, x ∈ Ioc (0 : ℝ) 3 := by
    rw [ae_iff, add_apply, smul_apply, smul_apply]
    have hA : σA (Ioc (0 : ℝ) 3)ᶜ = 0 := ae_iff.1
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩)
    have hB : σB (Ioc (0 : ℝ) 3)ᶜ = 0 := ae_iff.1
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩)
    change (1 / 2 : ℝ≥0∞) • σA (Ioc (0 : ℝ) 3)ᶜ + (1 / 2 : ℝ≥0∞) • σB (Ioc (0 : ℝ) 3)ᶜ = 0
    rw [hA, hB]; simp
  have hσ_mom : TauCeti.HasFiniteMoment 2 (σ₀.map euclFinOneEquiv) :=
    map_euclFinOneEquiv_hasFiniteMoment_of_bounded hσ₀_supp
  let σ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) :=
    TauCeti.WassersteinSpace.mk ⟨σ₀.map euclFinOneEquiv, hσ_prob⟩ hσ_mom
  have hσ_coe : ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) = σ₀.map euclFinOneEquiv :=
    coe_wasserstein_mk _ hσ_prob hσ_mom
  have hσ_ac : ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) ≪ volume := by
    rw [hσ_coe, ← map_euclFinOneEquiv_volume]
    exact ((uniformMeasure_ac_volume 0 1).smul_left _).add_left
      ((uniformMeasure_ac_volume 2 3).smul_left _) |>.map euclFinOneEquiv.continuous.measurable
  let f : ℝ → ℝ := fun t ↦ min t 1 + max 0 (min (2 * t - 3) 1) + max 0 (t - 2)
  have hf_cont : Continuous f := by fun_prop
  have hf_mono : Monotone f := fun a b hab ↦ by dsimp only [f]; gcongr
  have hf_le1 : ∀ t ≤ 1, f t = t := fun t ht ↦ by
    dsimp only [f]
    have h1 : min t 1 = t := min_eq_left ht
    have h2 : min (2 * t - 3) 1 ≤ 0 := (min_le_left _ _).trans (by linarith)
    have h3 : max 0 (min (2 * t - 3) 1) = 0 := max_eq_left h2
    have h4 : max 0 (t - 2) = 0 := max_eq_left (by linarith)
    rw [h1, h3, h4]; ring
  have hf_1_32 : ∀ t ∈ Icc (1 : ℝ) (3 / 2), f t = 1 := fun t ht ↦ by
    dsimp only [f]
    have h1 : min t 1 = 1 := min_eq_right ht.1
    have h2 : min (2 * t - 3) 1 ≤ 0 := (min_le_left _ _).trans (by linarith [ht.2])
    have h3 : max 0 (min (2 * t - 3) 1) = 0 := max_eq_left h2
    have h4 : max 0 (t - 2) = 0 := max_eq_left (by linarith [ht.2])
    rw [h1, h3, h4]; ring
  have hf_32_2 : ∀ t ∈ Icc (3 / 2 : ℝ) 2, f t = 2 * t - 2 := fun t ht ↦ by
    dsimp only [f]
    have h1 : min t 1 = 1 := min_eq_right (by linarith [ht.1])
    have h2 : min (2 * t - 3) 1 = 2 * t - 3 := min_eq_left (by linarith [ht.2])
    have h3 : max 0 (2 * t - 3) = 2 * t - 3 := max_eq_right (by linarith [ht.1])
    have h4 : max 0 (t - 2) = 0 := max_eq_left (by linarith [ht.2])
    rw [h1, h2, h3, h4]; ring
  have hf_ge2 : ∀ t ≥ 2, f t = t := fun t ht ↦ by
    dsimp only [f]
    have h1 : min t 1 = 1 := min_eq_right (by linarith)
    have h2 : min (2 * t - 3) 1 = 1 := min_eq_right (by linarith)
    have h3 : max 0 (1 : ℝ) = 1 := max_eq_right zero_le_one
    have h4 : max 0 (t - 2) = t - 2 := max_eq_right (by linarith)
    rw [h1, h2, h3, h4]; ring
  let φ₂₀ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f s
  have hφ₂₀_deriv : ∀ t : ℝ, HasDerivAt φ₂₀ (f t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
  have hφ₂₀_cd : ContDiff ℝ 1 φ₂₀ := contDiff_one_iff_deriv.2
    ⟨fun t ↦ (hφ₂₀_deriv t).differentiableAt,
      by simpa only [show deriv φ₂₀ = f from funext fun t ↦ (hφ₂₀_deriv t).deriv] using hf_cont⟩
  have hφ₂₀_conv : ConvexOn ℝ univ φ₂₀ :=
    Monotone.convexOn_univ_of_deriv (fun t ↦ (hφ₂₀_deriv t).differentiableAt)
      (by simpa only [show deriv φ₂₀ = f from funext fun t ↦ (hφ₂₀_deriv t).deriv] using hf_mono)
  let φ₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let φ₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ φ₂₀ (y 0)
  have hφ₁_cd : ContDiff ℝ 1 φ₁ := by
    have heq : φ₁ = fun y ↦ (1 / 2 : ℝ) * (euclFinOneEquiv.symm y) ^ 2 := by
      ext y
      have hnorm : ‖y‖ ^ 2 = (y 0) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Finset.sum_singleton,
          Fin.default_eq_zero]
      have hsym : euclFinOneEquiv.symm y = y 0 := rfl
      dsimp only [φ₁]
      rw [hnorm, hsym]
      ring
    rw [heq]
    exact (contDiff_const (c := (1 / 2 : ℝ))).mul
      ((euclFinOneEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).pow 2)
  have hφ₂_cd : ContDiff ℝ 1 φ₂ := by
    have hcomp : φ₂ = φ₂₀ ∘ (euclFinOneEquiv.symm : EuclideanSpace ℝ (Fin 1) → ℝ) := rfl
    rw [hcomp]
    exact hφ₂₀_cd.comp euclFinOneEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hφ₁_conv : ConvexOn ℝ univ φ₁ := by
    have heq : φ₁ = fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by ext y; ring
    rw [heq]
    exact convexOn_mul_norm_sq (1 / 2) (by norm_num)
  have hφ₂_conv : ConvexOn ℝ univ φ₂ :=
    hφ₂₀_conv.comp_linearMap (euclFinOneEquiv.symm : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ)
  have hgrad1 : ∀ y : EuclideanSpace ℝ (Fin 1), ∇ φ₁ y = y := fun y ↦ by
    have heq : φ₁ = fun z ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 + 0 := by ext z; dsimp only [φ₁]; ring
    rw [heq, TauCeti.gradient_mul_norm_sq_add 1 0 y, one_smul]
  have hgrad2 : ∀ y : EuclideanSpace ℝ (Fin 1), ∇ φ₂ y = euclFinOneEquiv (f (y 0)) := fun y ↦ by
    have hhas : HasGradientAt φ₂ (euclFinOneEquiv (f (y 0))) y := by
      have hhas1 := (hφ₂₀_deriv (y 0)).hasFDerivAt.comp y
        euclFinOneEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hhas1.congr_fderiv ?_
      ext v
      have hsym : euclFinOneEquiv.symm v = v 0 := rfl
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.univ_unique,
        euclFinOneEquiv_apply, hsym, mul_comm]
    exact hhas.gradient
  have hae_grad1 : ∇ φ₁ =ᵐ[((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1)))] id := .of_forall hgrad1
  have hsupp_union : ∀ᵐ y ∂((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))), y 0 ∈ Ioc (0 : ℝ) 1 ∪ Ioc (2 : ℝ) 3 := by
    have hs : MeasurableSet {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Ioc (0 : ℝ) 1 ∪ Ioc (2 : ℝ) 3} :=
      (measurableSet_Ioc.union measurableSet_Ioc).preimage (PiLp.continuous_apply 2 _ 0).measurable
    rw [hσ_coe, ae_map_iff euclFinOneEquiv.continuous.measurable.aemeasurable hs]
    rw [ae_iff, add_apply, smul_apply, smul_apply]
    have hA : σA (Ioc (0 : ℝ) 1 ∪ Ioc (2 : ℝ) 3)ᶜ = 0 := ae_iff.1
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ Or.inl hx)
    have hB : σB (Ioc (0 : ℝ) 1 ∪ Ioc (2 : ℝ) 3)ᶜ = 0 := ae_iff.1
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ Or.inr hx)
    change (1 / 2 : ℝ≥0∞) • σA (Ioc (0 : ℝ) 1 ∪ Ioc (2 : ℝ) 3)ᶜ +
      (1 / 2 : ℝ≥0∞) • σB (Ioc (0 : ℝ) 1 ∪ Ioc (2 : ℝ) 3)ᶜ = 0
    rw [hA, hB]; simp
  have hae_grad2 : ∇ φ₂ =ᵐ[((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1)))] id := by
    filter_upwards [hsupp_union] with y hy
    rw [hgrad2 y]
    rcases hy with hy | hy
    · rw [hf_le1 (y 0) hy.2]; ext i; rw [Fin.eq_zero i]; rfl
    · rw [hf_ge2 (y 0) hy.1.le]; ext i; rw [Fin.eq_zero i]; rfl
  have hid_opt : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) : Measure (EuclideanSpace ℝ (Fin 1)))
      ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) : Measure (EuclideanSpace ℝ (Fin 1)))
      id :=
    TauCeti.isKantorovichOptimalTransportMap_id (fun x ↦ by simp) _
  have hopt1 := hid_opt.congr hae_grad1
  have hopt2 := hid_opt.congr hae_grad2
  have hdiff_Ioc01 : ∀ y : EuclideanSpace ℝ (Fin 1), y 0 ∈ Ioc (0 : ℝ) 1 → φ₂ y - φ₁ y = 0 := by
    intro y hy
    have hnorm : ‖y‖ ^ 2 = (y 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Finset.sum_singleton,
        Fin.default_eq_zero]
    have hint : ∫ s in (0 : ℝ)..(y 0), f s = ∫ s in (0 : ℝ)..(y 0), s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hy.1.le] at hs
      exact hf_le1 s (hs.2.trans hy.2)
    simp only [φ₂, φ₁, φ₂₀, hnorm, hint, integral_id]
    ring
  have hdiff_Ioc23 : ∀ y : EuclideanSpace ℝ (Fin 1),
      y 0 ∈ Ioc (2 : ℝ) 3 → φ₂ y - φ₁ y = -(1 / 4 : ℝ) := by
    intro y hy
    have hnorm : ‖y‖ ^ 2 = (y 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Finset.sum_singleton,
        Fin.default_eq_zero]
    have h01 : ∫ s in (0 : ℝ)..1, f s = 1 / 2 := by
      have hc : ∫ s in (0 : ℝ)..1, f s = ∫ s in (0 : ℝ)..1, s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le zero_le_one] at hs
          exact hf_le1 s hs.2
      rw [hc, integral_id]
      norm_num
    have h132 : ∫ s in (1 : ℝ)..(3 / 2), f s = 1 / 2 := by
      have hc : ∫ s in (1 : ℝ)..(3 / 2), f s = ∫ _ in (1 : ℝ)..(3 / 2), (1 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le (by norm_num)] at hs
          exact hf_1_32 s hs
      rw [hc, intervalIntegral.integral_const]
      norm_num
    have h322 : ∫ s in (3 / 2 : ℝ)..2, f s = 3 / 4 := by
      have hc : ∫ s in (3 / 2 : ℝ)..2, f s = ∫ s in (3 / 2 : ℝ)..2, (2 * s - 2) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le (by norm_num)] at hs
          exact hf_32_2 s hs
      have hlin : Continuous (fun s : ℝ ↦ 2 * s) := continuous_const.mul continuous_id
      rw [hc, intervalIntegral.integral_sub (hlin.intervalIntegrable (3 / 2) 2)
          intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
      norm_num
    have h2y : ∫ s in (2 : ℝ)..(y 0), f s = (y 0) ^ 2 / 2 - 2 := by
      have hc : ∫ s in (2 : ℝ)..(y 0), f s = ∫ s in (2 : ℝ)..(y 0), s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hy.1.le] at hs
          exact hf_ge2 s hs.1
      rw [hc, integral_id]
      ring
    have hsplit : φ₂₀ (y 0) = (∫ s in (0 : ℝ)..1, f s) + (∫ s in (1 : ℝ)..(3 / 2), f s) +
        (∫ s in (3 / 2 : ℝ)..2, f s) + (∫ s in (2 : ℝ)..(y 0), f s) := by
      dsimp only [φ₂₀]
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable 0 2) (hf_cont.intervalIntegrable 2 (y 0)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable 0 (3 / 2)) (hf_cont.intervalIntegrable (3 / 2) 2),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable 0 1) (hf_cont.intervalIntegrable 1 (3 / 2))]
    simp only [φ₂, φ₁, hnorm]
    rw [hsplit, h01, h132, h322, h2y]
    ring
  refine ⟨σ, φ₁, φ₂, hσ_ac, hφ₁_cd, hφ₂_cd, hφ₁_conv, hφ₂_conv, hopt1, hopt2,
    hae_grad1, hae_grad2, fun c hc ↦ ?_⟩
  have hpos1 : ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) {y | y 0 ∈ Ioc (0 : ℝ) 1} ≠ 0 := by
    have hs : MeasurableSet {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Ioc (0 : ℝ) 1} :=
      measurableSet_Ioc.preimage (PiLp.continuous_apply 2 _ 0).measurable
    rw [hσ_coe, Measure.map_apply euclFinOneEquiv.continuous.measurable hs]
    have hpre : euclFinOneEquiv ⁻¹' {y | y 0 ∈ Ioc (0 : ℝ) 1} = Ioc 0 1 := by
      ext t; simp [euclFinOneEquiv_apply]
    rw [hpre, add_apply, smul_apply]
    have hAc : σA (Ioc (0 : ℝ) 1)ᶜ = 0 :=
      ae_iff.1 TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    have hA1 : σA (Ioc 0 1) = 1 := by
      have h := measure_add_measure_compl (s := Ioc (0 : ℝ) 1) measurableSet_Ioc (μ := σA)
      rw [hAc, add_zero, measure_univ] at h
      exact h
    rw [hA1]; simp
  have hpos2 : ((σ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) {y | y 0 ∈ Ioc (2 : ℝ) 3} ≠ 0 := by
    have hs : MeasurableSet {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Ioc (2 : ℝ) 3} :=
      measurableSet_Ioc.preimage (PiLp.continuous_apply 2 _ 0).measurable
    rw [hσ_coe, Measure.map_apply euclFinOneEquiv.continuous.measurable hs]
    have hpre : euclFinOneEquiv ⁻¹' {y | y 0 ∈ Ioc (2 : ℝ) 3} = Ioc 2 3 := by
      ext t; simp [euclFinOneEquiv_apply]
    rw [hpre, add_apply, smul_apply, smul_apply]
    have hBc : σB (Ioc (2 : ℝ) 3)ᶜ = 0 :=
      ae_iff.1 TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    have hB1 : σB (Ioc 2 3) = 1 := by
      have h := measure_add_measure_compl (s := Ioc (2 : ℝ) 3) measurableSet_Ioc (μ := σB)
      rw [hBc, add_zero, measure_univ] at h
      exact h
    rw [hB1]; simp
  have h1 : ∃ y, y 0 ∈ Ioc (0 : ℝ) 1 ∧ φ₂ y - φ₁ y = c := by
    by_contra hnot
    push Not at hnot
    exact hpos1 (measure_mono_null (fun y hy ↦ hnot y hy) (ae_iff.1 hc))
  have h2 : ∃ y, y 0 ∈ Ioc (2 : ℝ) 3 ∧ φ₂ y - φ₁ y = c := by
    by_contra hnot
    push Not at hnot
    exact hpos2 (measure_mono_null (fun y hy ↦ hnot y hy) (ae_iff.1 hc))
  obtain ⟨y₁, hy₁, hcy₁⟩ := h1
  obtain ⟨y₂, hy₂, hcy₂⟩ := h2
  linarith [hdiff_Ioc01 y₁ hy₁, hdiff_Ioc23 y₂ hy₂]

end BrenierCounterexamples

end Papers.arxiv_2408_01857
