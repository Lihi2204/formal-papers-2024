module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meshal Abuqrais, Davide Pigoli, "A
   Riemannian covariance for manifold-valued data", arXiv:2410.06164v1 (arXiv:2410.06164),
   https://arxiv.org/abs/2410.06164. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06164.Consistency
public import Papers.arxiv_2410_06164.Properties
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Betweenness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.MeasureTheory.Measure.FrechetMean.Empirical
import TauCeti.MeasureTheory.Measure.FrechetMean.Stability
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Empirical
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Intended-Domain Non-Vacuity Witnesses on a Compact Connected Riemannian Manifold

This module constructs explicit intended-domain witnesses on a compact connected boundaryless
smooth one-dimensional Riemannian circle (`AddCircle (4 : ℝ)` equipped with its smooth flat
Riemannian metric `dθ²`) verifying joint satisfiability of all standing and local hypotheses
across Sections 3 and 4 of Meshal Abuqrais and Davide Pigoli, *"A Riemannian covariance for
manifold-valued data"* (`arXiv:2410.06164v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_06164.exists_distinctMeans_riemannianCovariance_witness`: exhibits a
  compact connected smooth Riemannian manifold `M` (`0 < Module.finrank ℝ ℝ`), an open
  geodesically convex set `C ⊆ M`, a probability space `(α, P)`, an independent identically
  distributed paired continuous sample `(X k, Y k)` with `HasRiemannianDensity`, distinct unique
  quadratic Fréchet barycenters `μ ≠ ν` in `C` (`frechetBarycenters 2 _ = {μ}`, `{ν}`), geodesic
  midpoint `m = geodesicMidpoint 𝓘(ℝ) M μ ν ∈ C`, compact ball support at `m` inside the
  injectivity radius, positive self-covariances, population correlation `rcorr = 1`, empirical
  quadratic Fréchet barycenter sequences `μHat, νHat` for `TauCeti.Probability.empiricalMeasure`,
  and almost-sure strong consistency of `sampleRcov` and `sampleRcorr` at sample size `n + 1` and
  `geodesicMidpoint 𝓘(ℝ) M (μHat n a) (νHat n a)`.
* `Papers.arxiv_2410_06164.exists_commonMean_negOne_rcorr_witness`: exhibits on the same compact
  connected smooth Riemannian circle an independent identically distributed paired continuous
  sample `(X k, X' k)` with `HasRiemannianDensity`, common unique quadratic Fréchet barycenter `μ`,
  `rcov 𝓘(ℝ) M P (X 0) (X 0) μ = (frechetPower 2 (P.map (X 0)) μ).toReal > 0`, population
  correlation `rcorr = -1`, a pooled empirical Fréchet barycenter sequence `μPoolHat` for
  `pooledEmpiricalMeasure`, and almost-sure convergence of `sampleRcov` and `sampleRcorr` at
  sample size `n + 1` and `μPoolHat n` to `rcov` and `-1`.

## Source correspondence

From `Riemannian_covariance.tex` (`arXiv:2410.06164v1`):

* Definitions 3.1, 3.2, and 3.4, Propositions 3.3 and 3.5 (sharpness of both endpoints `-1` and
  `+1` of `[-1, 1]`), Lemmas 4.1 and 4.2, Theorem 4.3, Corollary 4.4, and Propositions 4.5 and
  4.6:
  `exists_distinctMeans_riemannianCovariance_witness`,
  `exists_commonMean_negOne_rcorr_witness`.
-/

public section

open Bundle Filter Function Manifold MeasureTheory Metric ProbabilityTheory
open RiemannianGeometry Set TauCeti TauCeti.Manifold TauCeti.Probability
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace Papers.arxiv_2410_06164

section FlatCircleWitnesses

private local instance fact_four_pos : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩

private theorem flatCircle4_descend_compat (t t' : ℝ) (v w : TangentSpace 𝓘(ℝ) t)
    (v' w' : TangentSpace 𝓘(ℝ) t') (_ : (t : AddCircle (4 : ℝ)) = (t' : AddCircle (4 : ℝ)))
    (hv : mfderiv 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle (4 : ℝ)) t v =
      mfderiv 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle (4 : ℝ)) t' v')
    (hw : mfderiv 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle (4 : ℝ)) t w =
      mfderiv 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle (4 : ℝ)) t' w') :
    ((riemannianMetricVectorSpace ℝ).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)).inner t v w =
      ((riemannianMetricVectorSpace ℝ).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)).inner t' v' w' := by
  rw [AddCircle.mfderiv_coe, AddCircle.mfderiv_coe] at hv hw
  rw [ContMDiffRiemannianMetric.ofLE_inner]
  change inner ℝ (v : ℝ) (w : ℝ) = inner ℝ (v' : ℝ) (w' : ℝ)
  have hv' : (v : ℝ) = (v' : ℝ) := hv
  have hw' : (w : ℝ) = (w' : ℝ) := hw
  rw [hv', hw']
  rfl

private def flatCircle4Metric :
    ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ (fun θ : AddCircle (4 : ℝ) ↦ TangentSpace 𝓘(ℝ) θ) :=
  ((riemannianMetricVectorSpace ℝ).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)).descend
    (f := ((↑) : ℝ → AddCircle (4 : ℝ)))
    (AddCircle.isLocalDiffeomorph_coe (4 : ℝ) ((∞ : ℕ∞ω) + 1))
    QuotientAddGroup.mk_surjective flatCircle4_descend_compat

private theorem flatCircle4Metric_inner (θ : AddCircle (4 : ℝ))
    (v w : TangentSpace 𝓘(ℝ) θ) :
    flatCircle4Metric.inner θ v w =
      tangentSpaceCastModel 𝓘(ℝ) θ v * tangentSpaceCastModel 𝓘(ℝ) θ w := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hdesc := ((riemannianMetricVectorSpace ℝ).ofLE
      (le_top : (∞ : ℕ∞ω) ≤ ω)).descend_inner_mfderiv
    (AddCircle.isLocalDiffeomorph_coe (4 : ℝ) ((∞ : ℕ∞ω) + 1)) QuotientAddGroup.mk_surjective
    flatCircle4_descend_compat t
    ((NormedSpace.fromTangentSpace t).symm (tangentSpaceCastModel 𝓘(ℝ) (t : AddCircle (4 : ℝ)) v))
    ((NormedSpace.fromTangentSpace t).symm (tangentSpaceCastModel 𝓘(ℝ) (t : AddCircle (4 : ℝ)) w))
  rw [AddCircle.mfderiv_coe, ContMDiffRiemannianMetric.ofLE_inner] at hdesc
  have h1 : flatCircle4Metric.inner (t : AddCircle (4 : ℝ)) v w =
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ) (t : AddCircle (4 : ℝ)) v)
        (tangentSpaceCastModel 𝓘(ℝ) (t : AddCircle (4 : ℝ)) w) := hdesc
  rw [h1, RCLike.inner_apply, conj_trivial, mul_comm]

private abbrev FlatCircle4 : Type := WithMetric flatCircle4Metric

private local instance t2Space_flatCircle4 : T2Space FlatCircle4 :=
  (WithMetric.homeomorph flatCircle4Metric).symm.t2Space

private local instance connectedSpace_flatCircle4 : ConnectedSpace FlatCircle4 :=
  (WithMetric.homeomorph flatCircle4Metric).symm.connectedSpace_iff.mp inferInstance

private local instance instMetricSpaceFlatCircle4 : MetricSpace FlatCircle4 :=
  TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ) FlatCircle4

private def circleProj (t : ℝ) : FlatCircle4 :=
  WithMetric.toWithMetric flatCircle4Metric (t : AddCircle (4 : ℝ))

private theorem circleProj_surjective : Surjective circleProj := fun p ↦ by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective p.ofWithMetric
  exact ⟨t, by simp [circleProj, ht]⟩

private theorem continuous_circleProj : Continuous circleProj :=
  (WithMetric.contMDiff_toWithMetric.comp (AddCircle.contMDiff_coe (4 : ℝ) ∞)).continuous

private theorem mfderiv_circleProj (t : ℝ) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) circleProj t = ContinuousLinearMap.id ℝ ℝ := by
  have hcomp := mfderiv_comp t
    ((WithMetric.contMDiff_toWithMetric (g := flatCircle4Metric) (k := 1)).mdifferentiableAt
      one_ne_zero)
    (AddCircle.hasMFDerivAt_coe (4 : ℝ) t).mdifferentiableAt
  rw [show circleProj = WithMetric.toWithMetric flatCircle4Metric ∘ ((↑) : ℝ → AddCircle (4 : ℝ))
      from rfl, hcomp, WithMetric.mfderiv_toWithMetric, AddCircle.mfderiv_coe]
  rfl

private theorem isLocalRiemannianIsometry_circleProj :
    TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ) 𝓘(ℝ) circleProj where
  contMDiff := WithMetric.contMDiff_toWithMetric.comp (AddCircle.contMDiff_coe (4 : ℝ) ∞)
  isInvertible_mfderiv t := by
    rw [mfderiv_circleProj t]
    exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩
  inner_mfderiv t v w := by
    rw [mfderiv_circleProj t, WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
      WithMetric.mfderiv_ofWithMetric_apply]
    change flatCircle4Metric.inner (t : AddCircle (4 : ℝ))
        ((tangentSpaceCastModel 𝓘(ℝ) (t : AddCircle (4 : ℝ))).symm
          (NormedSpace.fromTangentSpace t v))
        ((tangentSpaceCastModel 𝓘(ℝ) (t : AddCircle (4 : ℝ))).symm
          (NormedSpace.fromTangentSpace t w)) =
      inner ℝ v w
    rw [flatCircle4Metric_inner, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    change (NormedSpace.fromTangentSpace t v) * (NormedSpace.fromTangentSpace t w) =
      inner ℝ (NormedSpace.fromTangentSpace t v) (NormedSpace.fromTangentSpace t w)
    rw [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem isLocalDiffeomorph_circleProj :
    IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ circleProj :=
  isLocalDiffeomorph_of_mfderiv_eq isLocalRiemannianIsometry_circleProj.contMDiff (by simp)
    isLocalRiemannianIsometry_circleProj.isInvertible_mfderiv

private def realToTangent (s : ℝ) : ℝ ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ) s :=
  LinearEquiv.isometryOfInner (NormedSpace.fromTangentSpace s).symm.toLinearEquiv fun _ _ ↦ rfl

private def circleTangentEquiv (s : ℝ) : ℝ ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ) (circleProj s) :=
  (realToTangent s).trans
    (Classical.choose
      (isLocalRiemannianIsometry_circleProj.exists_linearIsometryEquiv_eq_mfderiv s))

private theorem circleTangentEquiv_apply (s w : ℝ) :
    circleTangentEquiv s w =
      mfderiv 𝓘(ℝ) 𝓘(ℝ) circleProj s ((NormedSpace.fromTangentSpace s).symm w) :=
  Classical.choose_spec
    (isLocalRiemannianIsometry_circleProj.exists_linearIsometryEquiv_eq_mfderiv s)
    ((NormedSpace.fromTangentSpace s).symm w)

private theorem riemannianExp_circleProj (s w : ℝ) :
    riemannianExp 𝓘(ℝ) FlatCircle4 (circleProj s) (circleTangentEquiv s w) =
      circleProj (s + w) := by
  let γ : ℝ → ℝ := fun u ↦ s + u • w
  have hγ : IsGeodesicCurveOnFrom 𝓘(ℝ, ℝ) γ univ s w :=
    isGeodesicCurveOnFrom_add_smul s w
  have hcomp_geo : IsGeodesicCurveOn 𝓘(ℝ) (circleProj ∘ γ) univ :=
    isLocalRiemannianIsometry_circleProj.isGeodesicCurveOn_comp hγ.isGeodesicCurveOn
  have hfrom : IsGeodesicCurveOnFrom 𝓘(ℝ) (circleProj ∘ γ) univ
      (circleProj s)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) circleProj s ((NormedSpace.fromTangentSpace s).symm w)) := by
    refine ⟨hcomp_geo, mem_univ 0, ?_⟩
    have hlift := tangentMap_curveVelocityLiftWithin
      (isLocalRiemannianIsometry_circleProj.mdifferentiableAt (γ 0))
      (hγ.isGeodesicCurveOn.mdifferentiableOn 0 (mem_univ 0))
      (uniqueDiffOn_univ 0 (mem_univ 0)).uniqueMDiffWithinAt
    calc
      TotalSpace.mk' ℝ ((circleProj ∘ γ) 0)
          (curveVelocityWithin 𝓘(ℝ) (circleProj ∘ γ) univ 0)
        = curveVelocityLiftWithin 𝓘(ℝ) (circleProj ∘ γ) univ 0 :=
            (curveVelocityLiftWithin_apply (I := 𝓘(ℝ)) _ univ 0).symm
      _ = tangentMap 𝓘(ℝ) 𝓘(ℝ) circleProj
            (curveVelocityLiftWithin 𝓘(ℝ, ℝ) γ univ 0) := hlift.symm
      _ = tangentMap 𝓘(ℝ) 𝓘(ℝ) circleProj (TotalSpace.mk' ℝ s w) := by
            rw [curveVelocityLiftWithin_apply, hγ.initial_eq]
      _ = TotalSpace.mk' ℝ (circleProj s)
            (mfderiv 𝓘(ℝ) 𝓘(ℝ) circleProj s ((NormedSpace.fromTangentSpace s).symm w)) :=
          TotalSpace.ext tangentMap_proj (heq_of_eq tangentMap_snd)
  rw [circleTangentEquiv_apply, riemannianExp_def]
  refine (hfrom.eq_maximalGeodesic_of_univ 1).trans ?_
  dsimp [γ]
  simp

private theorem riemannianExp_circleProj_symm (s : ℝ) (v : TangentSpace 𝓘(ℝ) (circleProj s)) :
    riemannianExp 𝓘(ℝ) FlatCircle4 (circleProj s) v =
      circleProj (s + (circleTangentEquiv s).symm v) := by
  conv_lhs => rw [← (circleTangentEquiv s).apply_symm_apply v]
  exact riemannianExp_circleProj s ((circleTangentEquiv s).symm v)

private theorem dist_circleProj_le (s t : ℝ) :
    dist (circleProj s) (circleProj t) ≤ |s - t| := by
  have h := dist_riemannianExp_le (I := 𝓘(ℝ)) (M := FlatCircle4) (circleProj s)
    (circleTangentEquiv s (t - s))
  rwa [riemannianExp_circleProj, add_sub_cancel, LinearIsometryEquiv.norm_map,
    Real.norm_eq_abs, abs_sub_comm] at h

private theorem circleProj_eq_iff (x y : ℝ) :
    circleProj x = circleProj y ↔ ∃ k : ℤ, x - y = (k : ℝ) * 4 := by
  have hinj : Injective (WithMetric.toWithMetric flatCircle4Metric) :=
    WithMetric.toWithMetric_injective flatCircle4Metric
  rw [circleProj, circleProj, hinj.eq_iff, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [zsmul_eq_mul] at hk
    push_cast
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [zsmul_eq_mul]
    push_cast
    linarith

private theorem abs_sub_int_mul_four_ge {d : ℝ} (hd : |d| ≤ 2) (k : ℤ) :
    |d| ≤ |d - (k : ℝ) * 4| := by
  have hd_bounds := abs_le.mp hd
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    have hpos : 0 ≤ d - (k : ℝ) * 4 := by linarith
    rw [abs_of_nonneg hpos]
    linarith [le_abs_self d, neg_abs_le d, hd_bounds.1, hd_bounds.2]
  · simp
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hk
    have hneg : d - (k : ℝ) * 4 ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    linarith [le_abs_self d, neg_abs_le d, hd_bounds.1, hd_bounds.2]

private theorem dist_circleProj_eq {s t : ℝ} (hst : |s - t| ≤ 2) :
    dist (circleProj s) (circleProj t) = |s - t| := by
  refine le_antisymm (dist_circleProj_le s t) ?_
  have : IsContinuousRiemannianBundle ℝ (fun x : FlatCircle4 ↦ TangentSpace 𝓘(ℝ) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ)) (n := ∞)
  obtain ⟨v, hv_exp, hv_norm⟩ := exists_riemannianExp_eq_and_norm_eq_dist
    (expDomain_eq_univ_of_compactSpace (I := 𝓘(ℝ)) (circleProj s)) (circleProj t)
  rw [riemannianExp_circleProj_symm] at hv_exp
  set w : ℝ := (circleTangentEquiv s).symm v
  have hw_norm : |w| = dist (circleProj s) (circleProj t) := by
    have h1 : ‖w‖ = ‖v‖ := (circleTangentEquiv s).symm.norm_map v
    rw [Real.norm_eq_abs] at h1
    exact h1.trans hv_norm
  obtain ⟨k, hk⟩ := (circleProj_eq_iff (s + w) t).mp hv_exp
  rw [← hw_norm]
  have hrew : -w = (s - t) - (k : ℝ) * 4 := by linarith
  rw [← abs_neg w, hrew]
  exact abs_sub_int_mul_four_ge hst k

private theorem isNormalDomain_ball_one (s : ℝ) :
    IsNormalDomain 𝓘(ℝ) FlatCircle4 (circleProj s) (Metric.ball 0 1) where
  isOpen := Metric.isOpen_ball
  zero_mem := Metric.mem_ball_self zero_lt_one
  starConvex := (convex_ball 0 1).starConvex (Metric.mem_ball_self zero_lt_one)
  subset_expDomain := by
    have : IsContinuousRiemannianBundle ℝ (fun x : FlatCircle4 ↦ TangentSpace 𝓘(ℝ) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ)) (n := ∞)
    rw [expDomain_eq_univ_of_compactSpace (I := 𝓘(ℝ)) (circleProj s)]
    exact subset_univ _
  injOn v₁ hv₁ v₂ hv₂ heq := by
    rw [riemannianExp_circleProj_symm, riemannianExp_circleProj_symm] at heq
    set w₁ : ℝ := (circleTangentEquiv s).symm v₁
    set w₂ : ℝ := (circleTangentEquiv s).symm v₂
    have hw₁ : |w₁| < 1 := by
      have h := mem_ball_zero_iff.mp hv₁
      rwa [← (circleTangentEquiv s).symm.norm_map v₁, Real.norm_eq_abs] at h
    have hw₂ : |w₂| < 1 := by
      have h := mem_ball_zero_iff.mp hv₂
      rwa [← (circleTangentEquiv s).symm.norm_map v₂, Real.norm_eq_abs] at h
    have hle : |(s + w₁) - (s + w₂)| ≤ 2 := by
      have hsub : (s + w₁) - (s + w₂) = w₁ - w₂ := by ring
      rw [hsub]
      linarith [abs_sub w₁ w₂]
    have hd0 : dist (circleProj (s + w₁)) (circleProj (s + w₂)) = 0 := by
      rw [heq, dist_self]
    rw [dist_circleProj_eq hle, abs_eq_zero, sub_eq_zero] at hd0
    exact (circleTangentEquiv s).symm.injective (by linarith)
  isLocalDiffeomorphOn v := by
    let eL : TangentSpace 𝓘(ℝ) (circleProj s) ≃L[ℝ] ℝ :=
      (circleTangentEquiv s).symm.toContinuousLinearEquiv
    let φ : TangentSpace 𝓘(ℝ) (circleProj s) → ℝ := fun u ↦ s + eL u
    have hφ_diff : ContDiff ℝ ∞ φ := contDiff_const.add eL.contDiff
    have hφ_local : IsLocalDiffeomorph 𝓘(ℝ, TangentSpace 𝓘(ℝ) (circleProj s)) 𝓘(ℝ) ∞ φ := by
      refine isLocalDiffeomorph_of_mfderiv_eq (contMDiff_iff_contDiff.mpr hφ_diff) (by simp)
        fun y ↦ ⟨eL, ?_⟩
      have hfd : HasFDerivAt φ (eL : TangentSpace 𝓘(ℝ) (circleProj s) →L[ℝ] ℝ) y := by
        simpa [φ] using eL.hasFDerivAt.const_add s
      exact (hasMFDerivAt_iff_hasFDerivAt.mpr hfd).mfderiv.symm
    have hexp_eq : riemannianExp 𝓘(ℝ) FlatCircle4 (circleProj s) = circleProj ∘ φ :=
      funext (riemannianExp_circleProj_symm s)
    rw [hexp_eq]
    exact (hφ_local v.1).comp (hg := isLocalDiffeomorph_circleProj (φ v.1))

private theorem one_le_injectivityRadiusAt (p : FlatCircle4) :
    (1 : ℝ≥0∞) ≤ injectivityRadiusAt 𝓘(ℝ) FlatCircle4 p := by
  obtain ⟨s, rfl⟩ := circleProj_surjective p
  have h := ((isNormalDomain_ball_iff (I := 𝓘(ℝ)) (M := FlatCircle4)
    (circleProj s) 1).mp (isNormalDomain_ball_one s)).2
  simpa using h

private theorem riemannianBallLog_circleProj {s t : ℝ} (hst : |t - s| < 1) :
    riemannianBallLog 𝓘(ℝ) FlatCircle4 (circleProj s) (circleProj t) =
      circleTangentEquiv s (t - s) := by
  have hv_inj : circleTangentEquiv s (t - s) ∈
      injectivityBall 𝓘(ℝ) FlatCircle4 (circleProj s) := by
    rw [mem_injectivityBall_iff_ofReal, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
    have hlt1 : ENNReal.ofReal |t - s| < 1 := by
      simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hst
    exact hlt1.trans_le (one_le_injectivityRadiusAt (circleProj s))
  have hexp := riemannianExp_circleProj s (t - s)
  rw [add_sub_cancel] at hexp
  rw [← hexp]
  exact riemannianBallLog_riemannianExp hv_inj

private theorem geodesicPoint_circleProj {s t : ℝ} (hst : |t - s| < 1) (u : ℝ) :
    geodesicPoint 𝓘(ℝ) FlatCircle4 u (circleProj s) (circleProj t) =
      circleProj (s + u * (t - s)) := by
  rw [geodesicPoint_def, riemannianBallLog_circleProj hst, ← LinearIsometryEquiv.map_smul,
    smul_eq_mul, riemannianExp_circleProj]

private def circleCoverOpen : Set FlatCircle4 :=
  circleProj '' Set.Ioo (-1 / 2 : ℝ) (1 / 2)

private theorem isGeodesicallyConvexOpen_circleCoverOpen :
    IsGeodesicallyConvexOpen 𝓘(ℝ) FlatCircle4 circleCoverOpen where
  isOpen := isLocalDiffeomorph_circleProj.isLocalHomeomorph.isOpenMap _ isOpen_Ioo
  isGeodesicallyConvex := Metric.isGeodesicallyConvex_iff.mpr fun γ p q hγ hp hq u hu ↦ by
    rcases hp with ⟨s, hs, rfl⟩
    rcases hq with ⟨t, ht, rfl⟩
    have hst : |t - s| < 1 := by
      rw [abs_lt]
      exact ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
    have hq_eb : circleProj t ∈
        Metric.eball (circleProj s) (injectivityRadiusAt 𝓘(ℝ) FlatCircle4 (circleProj s)) := by
      rw [Metric.mem_eball', edist_dist, dist_circleProj_eq (by linarith [abs_sub_comm s t])]
      have hlt1 : ENNReal.ofReal |t - s| < 1 := by
        simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hst
      exact (abs_sub_comm s t ▸ hlt1).trans_le (one_le_injectivityRadiusAt (circleProj s))
    set w := riemannianBallLog 𝓘(ℝ) FlatCircle4 (circleProj s) (circleProj t)
    have hball_sub : Metric.ball (0 : TangentSpace 𝓘(ℝ) (circleProj s)) 1 ⊆
        injectivityBall 𝓘(ℝ) FlatCircle4 (circleProj s) :=
      (ball_subset_injectivityBall_iff (I := 𝓘(ℝ)) (M := FlatCircle4) (circleProj s) 1).mpr
        (by simpa using one_le_injectivityRadiusAt (circleProj s))
    have hw_ball : w ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ) (circleProj s)) 1 := by
      rw [mem_ball_zero_iff]
      dsimp [w]
      rwa [riemannianBallLog_circleProj hst, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
    have hexp_w : riemannianExp 𝓘(ℝ) FlatCircle4 (circleProj s) w = circleProj t :=
      riemannianExp_riemannianBallLog hq_eb
    have hseg := (isNormalDomain_injectivityBall (I := 𝓘(ℝ)) (M := FlatCircle4)
      (circleProj s)).eqOn_riemannianExp_smul_of_isGeodesicSegment hball_sub hw_ball
      (hexp_w.symm ▸ hγ) hu
    rw [hseg]
    dsimp only [w]
    rw [← geodesicPoint_def, geodesicPoint_circleProj hst u]
    have hconv_eq : s + u * (t - s) = (1 - u) * s + u * t := by ring
    refine ⟨s + u * (t - s), ?_, rfl⟩
    rw [hconv_eq]
    exact (convex_Ioo (-1 / 2 : ℝ) (1 / 2)) hs ht (sub_nonneg.mpr hu.2) hu.1 (by ring)
  mem_eball := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [Metric.mem_eball', edist_dist]
    have hst : |s - t| < 1 := by
      rw [abs_lt]
      exact ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    rw [dist_circleProj_eq (by linarith)]
    have hlt1 : ENNReal.ofReal |s - t| < 1 := by
      simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hst
    exact hlt1.trans_le (one_le_injectivityRadiusAt (circleProj s))

private theorem volume_preimage_circleProj_eq_zero {s : Set FlatCircle4}
    (hs : riemannianVolume 𝓘(ℝ) FlatCircle4 s = 0) :
    (volume : Measure ℝ) (circleProj ⁻¹' s) = 0 := by
  have : IsContinuousRiemannianBundle ℝ (fun x : FlatCircle4 ↦ TangentSpace 𝓘(ℝ) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ)) (n := ∞)
  have : IsManifold 𝓘(ℝ) 1 FlatCircle4 :=
    IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))
  have hnull : IsNullSet 𝓘(ℝ) s := isNullSet_iff_riemannianVolume_eq_zero.mpr hs
  obtain ⟨t, -, hcover⟩ := isCompact_univ.elim_nhds_subcover
    (fun x : FlatCircle4 ↦ (extChartAt 𝓘(ℝ) x).source)
    (fun x _ ↦ extChartAt_source_mem_nhds x)
  have hsub_pre : circleProj ⁻¹' s ⊆
      ⋃ x ∈ t, circleProj ⁻¹' (s ∩ (extChartAt 𝓘(ℝ) x).source) := by
    intro y hy
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (hcover (mem_univ (circleProj y)))
    exact mem_iUnion₂.mpr ⟨x, hxt, hy, hyx⟩
  refine measure_mono_null hsub_pre
    ((measure_biUnion_null_iff t.countable_toSet).mpr fun x _ ↦ ?_)
  set e := extChartAt 𝓘(ℝ) x
  have he_null : (volume : Measure ℝ) (e '' (s ∩ e.source)) = 0 :=
    hnull.chartwise x (volume : Measure ℝ)
  have hchart_sub : circleProj ⁻¹' (s ∩ e.source) ⊆
      ⋃ k : ℤ, (fun w : ℝ ↦ w + (k : ℝ) * 4) ⁻¹' (e '' (s ∩ e.source)) := by
    intro y hy
    have hy_add : (y : AddCircle (4 : ℝ)) ∈ (extChartAt 𝓘(ℝ) x.ofWithMetric).source := by
      have hsrc : circleProj y ∈ (extChartAt 𝓘(ℝ) x).source := hy.2
      rw [extChartAt_source] at hsrc ⊢
      exact (WithMetric.mem_chartAt_source_iff x (circleProj y)).mp hsrc
    have hcoe : circleProj (e (circleProj y)) = circleProj y := by
      simp only [circleProj, e, WithMetric.extChartAt_apply]
      rw [AddCircle.coe_extChartAt_apply x.ofWithMetric hy_add]
    obtain ⟨k, hk⟩ := (circleProj_eq_iff (e (circleProj y)) y).mp hcoe
    refine mem_iUnion.mpr ⟨k, ?_⟩
    rw [Set.mem_preimage]
    have hy_eq : y + (k : ℝ) * 4 = e (circleProj y) := by linarith
    rw [hy_eq]
    exact mem_image_of_mem e hy
  refine measure_mono_null hchart_sub (measure_iUnion_null fun k ↦ ?_)
  rwa [measure_preimage_add_right]

/-! ### Continuous Uniform Law on `(-(1 / 8), 1 / 8)` and Infinite Product Sample Space -/

private abbrev stepSupport : Set ℝ := Set.Ioo (-(1 / 8 : ℝ)) (1 / 8)

private def stepMeasure : Measure ℝ :=
  (4 : ℝ≥0) • (volume : Measure ℝ).restrict stepSupport

private local instance isProbabilityMeasure_stepMeasure : IsProbabilityMeasure stepMeasure := by
  refine ⟨?_⟩
  rw [stepMeasure, stepSupport, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.smul_def, ENNReal.coe_ofNat,
    show (1 / 8 : ℝ) - -(1 / 8) = (4 : ℝ)⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private theorem ae_mem_stepSupport : ∀ᵐ u ∂stepMeasure, u ∈ stepSupport := by
  rw [ae_iff]
  change stepMeasure stepSupportᶜ = 0
  rw [stepMeasure, smul_apply, Measure.restrict_apply isOpen_Ioo.measurableSet.compl,
    Set.compl_inter_self, measure_empty, smul_zero]

private theorem stepMeasure_map_neg : stepMeasure.map Neg.neg = stepMeasure := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, stepMeasure, smul_apply, smul_apply,
    Measure.restrict_apply hs, Measure.restrict_apply (hs.preimage measurable_neg)]
  congr 1
  have hsymm : Neg.neg ⁻¹' stepSupport = stepSupport := by
    ext u
    simp only [stepSupport, Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hpre : Neg.neg ⁻¹' s ∩ stepSupport = Neg.neg ⁻¹' (s ∩ stepSupport) := by
    rw [Set.preimage_inter, hsymm]
  rw [hpre, ← Measure.map_apply measurable_neg (hs.inter isOpen_Ioo.measurableSet),
    Measure.map_neg_eq_self]

private theorem integral_stepMeasure_eq {f : ℝ → ℝ} :
    ∫ u, f u ∂stepMeasure = 4 * ∫ u in (-(1 / 8 : ℝ))..(1 / 8), f u := by
  rw [stepMeasure, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_ofNat, smul_eq_mul,
    stepSupport, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]

private theorem integrable_id_stepMeasure : Integrable (fun u : ℝ ↦ u) stepMeasure := by
  refine Integrable.of_bound measurable_id.aestronglyMeasurable (1 / 8) ?_
  filter_upwards [ae_mem_stepSupport] with u hu
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨hu.1.le, hu.2.le⟩

private theorem integrable_sq_stepMeasure : Integrable (fun u : ℝ ↦ u ^ 2) stepMeasure := by
  refine Integrable.of_bound (measurable_id.pow_const 2).aestronglyMeasurable (1 / 64) ?_
  filter_upwards [ae_mem_stepSupport] with u hu
  have habs : |u| ≤ 1 / 8 := abs_le.mpr ⟨hu.1.le, hu.2.le⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u), ← sq_abs]
  nlinarith [abs_nonneg u]

private theorem integral_id_stepMeasure : ∫ u : ℝ, u ∂stepMeasure = 0 := by
  rw [integral_stepMeasure_eq]
  have hderiv : ∀ u ∈ Set.uIcc (-(1 / 8 : ℝ)) (1 / 8),
      HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := fun u _ ↦ by
    have h := (hasDerivAt_pow 2 u).div_const 2
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_id.intervalIntegrable _ _)]
  norm_num

private theorem integral_sq_stepMeasure : ∫ u : ℝ, u ^ 2 ∂stepMeasure = 1 / 192 := by
  rw [integral_stepMeasure_eq]
  have hderiv : ∀ u ∈ Set.uIcc (-(1 / 8 : ℝ)) (1 / 8),
      HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (u ^ 2) u := fun u _ ↦ by
    have h := (hasDerivAt_pow 3 u).div_const 3
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.pow 2).intervalIntegrable _ _)]
  norm_num

private abbrev SampleSpace : Type := ℕ → ℝ

private def sampleMeasure : Measure SampleSpace :=
  Measure.infinitePi fun _ : ℕ ↦ stepMeasure

private local instance isProbabilityMeasure_sampleMeasure :
    IsProbabilityMeasure sampleMeasure := by
  unfold sampleMeasure
  infer_instance

private theorem sampleMeasure_map_eval (k : ℕ) :
    sampleMeasure.map (fun a : SampleSpace ↦ a k) = stepMeasure :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ stepMeasure) k

private theorem ae_mem_stepSupport_eval (k : ℕ) :
    ∀ᵐ a ∂sampleMeasure, a k ∈ stepSupport :=
  (ae_map_iff (measurable_pi_apply k).aemeasurable isOpen_Ioo.measurableSet).mp
    (sampleMeasure_map_eval k ▸ ae_mem_stepSupport)

private theorem paired_iid_of_measurable {φ ψ : ℝ → FlatCircle4}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    iIndepFun (fun k (a : SampleSpace) ↦ (φ (a k), ψ (a k))) sampleMeasure ∧
    (∀ k, IdentDistrib (fun a : SampleSpace ↦ (φ (a k), ψ (a k)))
      (fun a : SampleSpace ↦ (φ (a 0), ψ (a 0))) sampleMeasure sampleMeasure) := by
  have hindep_all := ProbabilityTheory.iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ stepMeasure)
    (X := fun _ (u : ℝ) ↦ (φ u, ψ u)) (fun _ ↦ hφ.prodMk hψ)
  refine ⟨hindep_all, fun k ↦ ?_⟩
  have hid_eval : IdentDistrib (fun a : SampleSpace ↦ a k) (fun a : SampleSpace ↦ a 0)
      sampleMeasure sampleMeasure :=
    { aemeasurable_fst := (measurable_pi_apply k).aemeasurable
      aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
      map_eq := by rw [sampleMeasure_map_eval, sampleMeasure_map_eval] }
  exact hid_eval.comp (hφ.prodMk hψ)

/-! ### Shifted Continuous Circle Variables: Density, Unique Fréchet Mean, and Ball Support -/

private def shiftedSample (c : ℝ) (k : ℕ) (a : SampleSpace) : FlatCircle4 :=
  circleProj (a k + c)

private def reflectedShiftedSample (c : ℝ) (k : ℕ) (a : SampleSpace) : FlatCircle4 :=
  circleProj (-a k + c)

private theorem measurable_circleProj_add (c : ℝ) :
    Measurable (fun u : ℝ ↦ circleProj (u + c)) :=
  (continuous_circleProj.comp (continuous_id.add continuous_const)).measurable

private theorem measurable_circleProj_neg_add (c : ℝ) :
    Measurable (fun u : ℝ ↦ circleProj (-u + c)) :=
  (continuous_circleProj.comp (continuous_neg.add continuous_const)).measurable

private theorem measurable_shiftedSample (c : ℝ) (k : ℕ) :
    Measurable (shiftedSample c k) :=
  (measurable_circleProj_add c).comp (measurable_pi_apply k)

private theorem measurable_reflectedShiftedSample (c : ℝ) (k : ℕ) :
    Measurable (reflectedShiftedSample c k) :=
  (measurable_circleProj_neg_add c).comp (measurable_pi_apply k)

private theorem map_shiftedSample_eq (c : ℝ) (k : ℕ) :
    sampleMeasure.map (shiftedSample c k) = stepMeasure.map (fun u : ℝ ↦ circleProj (u + c)) := by
  have hcomp : shiftedSample c k = (fun u : ℝ ↦ circleProj (u + c)) ∘ fun a : SampleSpace ↦ a k :=
    rfl
  rw [hcomp, ← Measure.map_map (measurable_circleProj_add c) (measurable_pi_apply k),
    sampleMeasure_map_eval]

private theorem map_reflectedShiftedSample_eq_shiftedSample (c : ℝ) (k : ℕ) :
    sampleMeasure.map (reflectedShiftedSample c k) = sampleMeasure.map (shiftedSample c k) := by
  have hcomp : reflectedShiftedSample c k =
      ((fun u : ℝ ↦ circleProj (u + c)) ∘ Neg.neg) ∘ fun a : SampleSpace ↦ a k := rfl
  rw [hcomp,
    ← Measure.map_map ((measurable_circleProj_add c).comp measurable_neg) (measurable_pi_apply k),
    sampleMeasure_map_eval,
    ← Measure.map_map (measurable_circleProj_add c) measurable_neg,
    stepMeasure_map_neg, map_shiftedSample_eq]

private theorem hasRiemannianDensity_shiftedSample (c : ℝ) :
    HasRiemannianDensity 𝓘(ℝ) FlatCircle4 sampleMeasure (shiftedSample c 0) := by
  have : IsContinuousRiemannianBundle ℝ (fun x : FlatCircle4 ↦ TangentSpace 𝓘(ℝ) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ)) (n := ∞)
  rw [hasRiemannianDensity_iff, map_shiftedSample_eq]
  refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
  rw [Measure.map_apply (measurable_circleProj_add c) hs]
  have hpre_zero : (volume : Measure ℝ) (circleProj ⁻¹' s) = 0 :=
    volume_preimage_circleProj_eq_zero hvol
  have hshift_zero : (volume : Measure ℝ) ((fun u : ℝ ↦ circleProj (u + c)) ⁻¹' s) = 0 := by
    change (volume : Measure ℝ) ((fun u : ℝ ↦ u + c) ⁻¹' (circleProj ⁻¹' s)) = 0
    rwa [measure_preimage_add_right]
  rw [stepMeasure, smul_apply,
    Measure.restrict_apply (hs.preimage (measurable_circleProj_add c)),
    measure_mono_null Set.inter_subset_left hshift_zero, smul_zero]

private theorem hasRiemannianDensity_reflectedShiftedSample (c : ℝ) :
    HasRiemannianDensity 𝓘(ℝ) FlatCircle4 sampleMeasure (reflectedShiftedSample c 0) := by
  have : IsContinuousRiemannianBundle ℝ (fun x : FlatCircle4 ↦ TangentSpace 𝓘(ℝ) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ)) (n := ∞)
  rw [hasRiemannianDensity_iff, map_reflectedShiftedSample_eq_shiftedSample,
    ← hasRiemannianDensity_iff]
  exact hasRiemannianDensity_shiftedSample c

private theorem frechetPower_two_shiftedSample_self (c : ℝ) :
    (frechetPower 2 (sampleMeasure.map (shiftedSample c 0)) (circleProj c)).toReal = 1 / 192 := by
  have : IsProbabilityMeasure (sampleMeasure.map (shiftedSample c 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_shiftedSample c 0).aemeasurable).mpr
      inferInstance
  rw [frechetPower_two_toReal_eq_integral_dist_sq]
  have hmeas_dist : AEStronglyMeasurable
      (fun x : FlatCircle4 ↦ dist (circleProj c) x ^ 2)
      (stepMeasure.map (fun u : ℝ ↦ circleProj (u + c))) :=
    ((continuous_const.dist continuous_id).pow 2).measurable.aestronglyMeasurable
  rw [map_shiftedSample_eq,
    integral_map (measurable_circleProj_add c).aemeasurable hmeas_dist]
  have hae : (fun u : ℝ ↦ dist (circleProj c) (circleProj (u + c)) ^ 2) =ᵐ[stepMeasure]
      fun u : ℝ ↦ u ^ 2 := by
    filter_upwards [ae_mem_stepSupport] with u hu
    have hle : |c - (u + c)| ≤ 2 := by
      have hsub : c - (u + c) = -u := by ring
      rw [hsub, abs_neg, abs_le]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [dist_circleProj_eq hle]
    have hsub : c - (u + c) = -u := by ring
    rw [hsub, abs_neg, sq_abs]
  rw [integral_congr_ae hae, integral_sq_stepMeasure]

private theorem frechetPower_two_shiftedSample_lt (c : ℝ) {q : FlatCircle4}
    (hq_ne : q ≠ circleProj c) :
    frechetPower 2 (sampleMeasure.map (shiftedSample c 0)) (circleProj c) <
      frechetPower 2 (sampleMeasure.map (shiftedSample c 0)) q := by
  have : IsProbabilityMeasure (sampleMeasure.map (shiftedSample c 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_shiftedSample c 0).aemeasurable).mpr
      inferInstance
  refine (ENNReal.toReal_lt_toReal (frechetPower_two_ne_top _)
    (frechetPower_two_ne_top _)).mp ?_
  rw [frechetPower_two_shiftedSample_self c, frechetPower_two_toReal_eq_integral_dist_sq]
  obtain ⟨t₀, rfl⟩ := circleProj_surjective q
  set k : ℤ := round ((t₀ - c) / 4)
  set t : ℝ := t₀ - (k : ℝ) * 4
  have ht_proj : circleProj t = circleProj t₀ := by
    symm
    exact (circleProj_eq_iff t₀ t).mpr ⟨k, by dsimp [t]; ring⟩
  rw [← ht_proj] at hq_ne ⊢
  have ht_ne : t ≠ c := fun htc ↦ hq_ne (htc ▸ rfl)
  have htc_le_two : |t - c| ≤ 2 := by
    have hround : |(t₀ - c) / 4 - (k : ℝ)| ≤ 1 / 2 := abs_sub_round ((t₀ - c) / 4)
    have hrew : t - c = 4 * ((t₀ - c) / 4 - (k : ℝ)) := by
      dsimp [t]
      ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hmeas_dist : AEStronglyMeasurable
      (fun x : FlatCircle4 ↦ dist (circleProj t) x ^ 2)
      (stepMeasure.map (fun u : ℝ ↦ circleProj (u + c))) :=
    ((continuous_const.dist continuous_id).pow 2).measurable.aestronglyMeasurable
  rw [map_shiftedSample_eq,
    integral_map (measurable_circleProj_add c).aemeasurable hmeas_dist]
  by_cases htc_one : |t - c| ≤ 1
  · have hae : (fun u : ℝ ↦ dist (circleProj t) (circleProj (u + c)) ^ 2) =ᵐ[stepMeasure]
        fun u : ℝ ↦ (u ^ 2 - (2 * (t - c)) * u) + (t - c) ^ 2 := by
      filter_upwards [ae_mem_stepSupport] with u hu
      have hle : |t - (u + c)| ≤ 2 := by
        have hsub : t - (u + c) = (t - c) - u := by ring
        rw [hsub]
        have hu_abs : |u| ≤ 1 / 8 := abs_le.mpr ⟨hu.1.le, hu.2.le⟩
        linarith [abs_sub (t - c) u]
      rw [dist_circleProj_eq hle, sq_abs]
      ring
    have hint_lin : Integrable (fun u : ℝ ↦ u ^ 2 - 2 * (t - c) * u) stepMeasure :=
      integrable_sq_stepMeasure.sub (integrable_id_stepMeasure.const_mul (2 * (t - c)))
    rw [integral_congr_ae hae, integral_add hint_lin (integrable_const _),
      integral_sub integrable_sq_stepMeasure
        (integrable_id_stepMeasure.const_mul (2 * (t - c))),
      integral_const_mul, integral_sq_stepMeasure, integral_id_stepMeasure,
      integral_const, probReal_univ, one_smul]
    have hsq_pos : 0 < (t - c) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht_ne)
    linarith
  · rw [not_le] at htc_one
    have hint_dist : Integrable
        (fun u : ℝ ↦ dist (circleProj t) (circleProj (u + c)) ^ 2) stepMeasure := by
      have hcont : Continuous fun u : ℝ ↦ dist (circleProj t) (circleProj (u + c)) ^ 2 :=
        (continuous_const.dist
          (continuous_circleProj.comp (continuous_id.add continuous_const))).pow 2
      refine Integrable.of_bound hcont.aestronglyMeasurable
        (Metric.diam (Set.univ : Set FlatCircle4) ^ 2) (Filter.Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ dist_nonneg
        (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)) 2
    have hae_ge : ∀ᵐ u ∂stepMeasure,
        (49 / 64 : ℝ) ≤ dist (circleProj t) (circleProj (u + c)) ^ 2 := by
      filter_upwards [ae_mem_stepSupport] with u hu
      have hdist_ct : dist (circleProj c) (circleProj t) = |t - c| := by
        rw [dist_comm, dist_circleProj_eq htc_le_two]
      have hdist_cu : dist (circleProj c) (circleProj (u + c)) = |u| := by
        have hle : |c - (u + c)| ≤ 2 := by
          have hsub : c - (u + c) = -u := by ring
          rw [hsub, abs_neg, abs_le]
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [dist_circleProj_eq hle]
        have hsub : c - (u + c) = -u := by ring
        rw [hsub, abs_neg]
      have htri := dist_triangle (circleProj c) (circleProj (u + c)) (circleProj t)
      rw [dist_comm (circleProj (u + c)) (circleProj t), hdist_ct, hdist_cu] at htri
      have hu_lt : |u| < 1 / 8 := abs_lt.mpr hu
      have h78 : 7 / 8 ≤ dist (circleProj t) (circleProj (u + c)) := by linarith
      nlinarith
    have hge : (49 / 64 : ℝ) ≤
        ∫ u, dist (circleProj t) (circleProj (u + c)) ^ 2 ∂stepMeasure := by
      have h := integral_mono_ae (integrable_const (49 / 64 : ℝ)) hint_dist hae_ge
      simpa only [integral_const, probReal_univ, one_smul] using h
    linarith

private theorem isFrechetBarycenter_shiftedSample (c : ℝ) :
    IsFrechetBarycenter 2 (sampleMeasure.map (shiftedSample c 0)) (circleProj c) := by
  have : IsProbabilityMeasure (sampleMeasure.map (shiftedSample c 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_shiftedSample c 0).aemeasurable).mpr
      inferInstance
  have hm : ∀ z : FlatCircle4,
      AEMeasurable (fun y ↦ edist z y) (sampleMeasure.map (shiftedSample c 0)) := fun z ↦
    (continuous_const.edist continuous_id).measurable.aemeasurable
  rw [isFrechetBarycenter_iff_forall_frechetPower_le (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top hm]
  refine ⟨?_, fun z ↦ ?_⟩
  · rw [frechetRadius_def]
    exact ((hasFiniteMoment_of_boundedSpace _).memLp
      (hm (circleProj c)).aestronglyMeasurable).eLpNorm_ne_top
  · by_cases hz : z = circleProj c
    · rw [hz]
    · exact (frechetPower_two_shiftedSample_lt c hz).le

private theorem frechetBarycenters_shiftedSample (c : ℝ) :
    frechetBarycenters 2 (sampleMeasure.map (shiftedSample c 0)) = {circleProj c} := by
  ext q
  rw [mem_frechetBarycenters, Set.mem_singleton_iff]
  refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ isFrechetBarycenter_shiftedSample c⟩
  by_contra hne
  have hm : ∀ z : FlatCircle4,
      AEMeasurable (fun y ↦ edist z y) (sampleMeasure.map (shiftedSample c 0)) := fun z ↦
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hle := ((isFrechetBarycenter_iff_forall_frechetPower_le (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top hm).mp hq).2 (circleProj c)
  exact (frechetPower_two_shiftedSample_lt c hne).not_ge hle

private theorem isCompactlySupportedInBall_shiftedSample {c s r : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < 1) (hcs : |c - s| + 1 / 8 ≤ r) :
    IsCompactlySupportedInBall 𝓘(ℝ) FlatCircle4 sampleMeasure
      (shiftedSample c 0) (circleProj s) r := by
  rw [isCompactlySupportedInBall_iff]
  refine ⟨hr_pos, ?_, ?_⟩
  · have hlt1 : ENNReal.ofReal r < 1 := by
      simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr_lt
    exact hlt1.trans_le (one_le_injectivityRadiusAt (circleProj s))
  · filter_upwards [ae_mem_stepSupport_eval 0] with a ha
    rw [Metric.mem_ball, dist_comm]
    have hu_lt : |a 0| < 1 / 8 := abs_lt.mpr ha
    have hle2 : |s - (a 0 + c)| ≤ 2 := by
      have hsub : s - (a 0 + c) = -(a 0 + (c - s)) := by ring
      rw [hsub, abs_neg]
      linarith [abs_add_le (a 0) (c - s)]
    rw [shiftedSample, dist_circleProj_eq hle2]
    have hsub : s - (a 0 + c) = -(a 0 + (c - s)) := by ring
    rw [hsub, abs_neg]
    linarith [abs_add_le (a 0) (c - s)]

private theorem isCompactlySupportedInBall_reflectedShiftedSample {c s r : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < 1) (hcs : |c - s| + 1 / 8 ≤ r) :
    IsCompactlySupportedInBall 𝓘(ℝ) FlatCircle4 sampleMeasure
      (reflectedShiftedSample c 0) (circleProj s) r := by
  have hsupp := isCompactlySupportedInBall_shiftedSample hr_pos hr_lt hcs
  rw [isCompactlySupportedInBall_iff] at hsupp ⊢
  refine ⟨hsupp.1, hsupp.2.1, ?_⟩
  have hmap : ∀ᵐ x ∂sampleMeasure.map (shiftedSample c 0), x ∈ Metric.ball (circleProj s) r :=
    (ae_map_iff (measurable_shiftedSample c 0).aemeasurable
      Metric.isOpen_ball.measurableSet).mpr hsupp.2.2
  rw [← map_reflectedShiftedSample_eq_shiftedSample] at hmap
  exact (ae_map_iff (measurable_reflectedShiftedSample c 0).aemeasurable
    Metric.isOpen_ball.measurableSet).mp hmap

/-! ### Exact Population `rcov` and `rcorr` Formulas on `FlatCircle4` -/

private theorem integrable_eval_zero_sampleMeasure :
    Integrable (fun a : SampleSpace ↦ a 0) sampleMeasure := by
  have hm : Integrable (fun u : ℝ ↦ u) (sampleMeasure.map (fun a : SampleSpace ↦ a 0)) := by
    rw [sampleMeasure_map_eval 0]
    exact integrable_id_stepMeasure
  exact (integrable_map_measure hm.aestronglyMeasurable
    (measurable_pi_apply 0).aemeasurable).mp hm

private theorem integral_eval_zero_sampleMeasure :
    ∫ a : SampleSpace, a 0 ∂sampleMeasure = 0 := by
  have hφ : AEMeasurable (fun a : SampleSpace ↦ a 0) sampleMeasure :=
    (measurable_pi_apply 0).aemeasurable
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u)
      (sampleMeasure.map (fun a : SampleSpace ↦ a 0)) := by
    rw [sampleMeasure_map_eval 0]
    exact integrable_id_stepMeasure.aestronglyMeasurable
  have hm := integral_map hφ hmeas
  rw [sampleMeasure_map_eval 0, integral_id_stepMeasure] at hm
  exact hm.symm

private theorem integral_sq_eval_zero_sampleMeasure :
    ∫ a : SampleSpace, (a 0) ^ 2 ∂sampleMeasure = 1 / 192 := by
  have hφ : AEMeasurable (fun a : SampleSpace ↦ a 0) sampleMeasure :=
    (measurable_pi_apply 0).aemeasurable
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u ^ 2)
      (sampleMeasure.map (fun a : SampleSpace ↦ a 0)) := by
    rw [sampleMeasure_map_eval 0]
    exact integrable_sq_stepMeasure.aestronglyMeasurable
  have hm := integral_map hφ hmeas
  rw [sampleMeasure_map_eval 0, integral_sq_stepMeasure] at hm
  exact hm.symm

private theorem integral_riemannianBallLog_shiftedSample {c s : ℝ} (hcs : |c - s| ≤ 1 / 4) :
    ∫ a, riemannianBallLog 𝓘(ℝ) FlatCircle4 (circleProj s) (shiftedSample c 0 a) ∂sampleMeasure =
      circleTangentEquiv s (c - s) := by
  let L : ℝ →L[ℝ] TangentSpace 𝓘(ℝ) (circleProj s) :=
    (circleTangentEquiv s).toContinuousLinearEquiv.toContinuousLinearMap
  have hae : (fun a : SampleSpace ↦
        riemannianBallLog 𝓘(ℝ) FlatCircle4 (circleProj s) (shiftedSample c 0 a))
      =ᵐ[sampleMeasure] fun a : SampleSpace ↦ L (a 0 + (c - s)) := by
    filter_upwards [ae_mem_stepSupport_eval 0] with a ha
    have hu_lt : |a 0| < 1 / 8 := abs_lt.mpr ha
    have hlt1 : |(a 0 + c) - s| < 1 := by
      have hrew : (a 0 + c) - s = a 0 + (c - s) := by ring
      rw [hrew]
      linarith [abs_add_le (a 0) (c - s)]
    rw [shiftedSample, riemannianBallLog_circleProj hlt1]
    have hrew : (a 0 + c) - s = a 0 + (c - s) := by ring
    rw [hrew]
    rfl
  have hint_real : Integrable (fun a : SampleSpace ↦ a 0 + (c - s)) sampleMeasure :=
    integrable_eval_zero_sampleMeasure.add (integrable_const (c - s))
  have hint_val : ∫ a : SampleSpace, (a 0 + (c - s)) ∂sampleMeasure = c - s := by
    rw [integral_add integrable_eval_zero_sampleMeasure (integrable_const _),
      integral_eval_zero_sampleMeasure, integral_const, probReal_univ, one_smul, zero_add]
  rw [integral_congr_ae hae, L.integral_comp_comm hint_real, hint_val]
  rfl

private theorem integral_riemannianBallLog_reflectedShiftedSample {c s : ℝ}
    (hcs : |c - s| ≤ 1 / 4) :
    ∫ a, riemannianBallLog 𝓘(ℝ) FlatCircle4 (circleProj s)
        (reflectedShiftedSample c 0 a) ∂sampleMeasure =
      circleTangentEquiv s (c - s) := by
  have hsupp_shift := isCompactlySupportedInBall_shiftedSample
    (c := c) (s := s) (r := 1 / 2) (by norm_num) (by norm_num) (by linarith)
  have hmeas_log : AEStronglyMeasurable
      (riemannianBallLog 𝓘(ℝ) FlatCircle4 (circleProj s))
      (sampleMeasure.map (shiftedSample c 0)) := by
    have hmap : ∀ᵐ x ∂sampleMeasure.map (shiftedSample c 0),
        x ∈ Metric.eball (circleProj s) (injectivityRadiusAt 𝓘(ℝ) FlatCircle4 (circleProj s)) :=
      (ae_map_iff (measurable_shiftedSample c 0).aemeasurable
        Metric.isOpen_eball.measurableSet).mpr
        (ae_mem_eball_of_mem_selfComparisonDomain
          (hsupp_shift.mem_selfComparisonDomain (measurable_shiftedSample c 0).aemeasurable)
          (measurable_shiftedSample c 0).aemeasurable)
    rw [← Measure.restrict_eq_self_of_ae_mem hmap]
    exact (continuousOn_riemannianBallLog (circleProj s)).aestronglyMeasurable
      Metric.isOpen_eball.measurableSet
  have h1 := integral_map (measurable_shiftedSample c 0).aemeasurable hmeas_log
  have h2 := integral_map (measurable_reflectedShiftedSample c 0).aemeasurable
    (by rwa [map_reflectedShiftedSample_eq_shiftedSample] : AEStronglyMeasurable _ _)
  rw [← h2, map_reflectedShiftedSample_eq_shiftedSample, h1]
  exact integral_riemannianBallLog_shiftedSample hcs

private theorem rcov_shiftedSample_pair {c₁ c₂ s : ℝ}
    (hc₁ : |c₁ - s| ≤ 1 / 4) (hc₂ : |c₂ - s| ≤ 1 / 4) :
    rcov 𝓘(ℝ) FlatCircle4 sampleMeasure (shiftedSample c₁ 0) (shiftedSample c₂ 0)
      (circleProj s) = 1 / 192 := by
  have hsupp₁ := isCompactlySupportedInBall_shiftedSample
    (c := c₁) (s := s) (r := 1 / 2) (by norm_num) (by norm_num) (by linarith)
  have hsupp₂ := isCompactlySupportedInBall_shiftedSample
    (c := c₂) (s := s) (r := 1 / 2) (by norm_num) (by norm_num) (by linarith)
  have hp := mem_comparisonDomain_of_isCompactlySupportedInBall
    hsupp₁ (measurable_shiftedSample c₁ 0).aemeasurable
    hsupp₂ (measurable_shiftedSample c₂ 0).aemeasurable
  rw [rcov_eq_integral_inner_sub_mean hp (measurable_shiftedSample c₁ 0).aemeasurable
    (measurable_shiftedSample c₂ 0).aemeasurable,
    integral_riemannianBallLog_shiftedSample hc₁,
    integral_riemannianBallLog_shiftedSample hc₂]
  have hae : (fun a : SampleSpace ↦
        ⟪riemannianBallLog 𝓘(ℝ) FlatCircle4 (circleProj s) (shiftedSample c₁ 0 a) -
            circleTangentEquiv s (c₁ - s),
          riemannianBallLog 𝓘(ℝ) FlatCircle4 (circleProj s) (shiftedSample c₂ 0 a) -
            circleTangentEquiv s (c₂ - s)⟫_ℝ)
      =ᵐ[sampleMeasure] fun a : SampleSpace ↦ (a 0) ^ 2 := by
    filter_upwards [ae_mem_stepSupport_eval 0] with a ha
    have hu_lt : |a 0| < 1 / 8 := abs_lt.mpr ha
    have hlt₁ : |(a 0 + c₁) - s| < 1 := by
      have hrew : (a 0 + c₁) - s = a 0 + (c₁ - s) := by ring
      rw [hrew]; linarith [abs_add_le (a 0) (c₁ - s)]
    have hlt₂ : |(a 0 + c₂) - s| < 1 := by
      have hrew : (a 0 + c₂) - s = a 0 + (c₂ - s) := by ring
      rw [hrew]; linarith [abs_add_le (a 0) (c₂ - s)]
    rw [shiftedSample, shiftedSample, riemannianBallLog_circleProj hlt₁,
      riemannianBallLog_circleProj hlt₂, ← map_sub, ← map_sub,
      LinearIsometryEquiv.inner_map_map]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [integral_congr_ae hae, integral_sq_eval_zero_sampleMeasure]

private theorem rcov_shifted_reflected_self (c : ℝ) :
    rcov 𝓘(ℝ) FlatCircle4 sampleMeasure (shiftedSample c 0) (reflectedShiftedSample c 0)
      (circleProj c) = -1 / 192 := by
  have hsupp₁ := isCompactlySupportedInBall_shiftedSample
    (c := c) (s := c) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hsupp₂ := isCompactlySupportedInBall_reflectedShiftedSample
    (c := c) (s := c) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hp := mem_comparisonDomain_of_isCompactlySupportedInBall
    hsupp₁ (measurable_shiftedSample c 0).aemeasurable
    hsupp₂ (measurable_reflectedShiftedSample c 0).aemeasurable
  rw [rcov_eq_integral_inner_sub_mean hp (measurable_shiftedSample c 0).aemeasurable
    (measurable_reflectedShiftedSample c 0).aemeasurable,
    integral_riemannianBallLog_shiftedSample (by norm_num),
    integral_riemannianBallLog_reflectedShiftedSample (by norm_num)]
  have hae : (fun a : SampleSpace ↦
        ⟪riemannianBallLog 𝓘(ℝ) FlatCircle4 (circleProj c) (shiftedSample c 0 a) -
            circleTangentEquiv c (c - c),
          riemannianBallLog 𝓘(ℝ) FlatCircle4 (circleProj c) (reflectedShiftedSample c 0 a) -
            circleTangentEquiv c (c - c)⟫_ℝ)
      =ᵐ[sampleMeasure] fun a : SampleSpace ↦ -((a 0) ^ 2) := by
    filter_upwards [ae_mem_stepSupport_eval 0] with a ha
    have hu_lt : |a 0| < 1 / 8 := abs_lt.mpr ha
    have hlt₁ : |(a 0 + c) - c| < 1 := by
      rw [add_sub_cancel_right]; linarith
    have hlt₂ : |(-a 0 + c) - c| < 1 := by
      rw [add_sub_cancel_right, abs_neg]; linarith
    rw [shiftedSample, reflectedShiftedSample, riemannianBallLog_circleProj hlt₁,
      riemannianBallLog_circleProj hlt₂, ← map_sub, ← map_sub,
      LinearIsometryEquiv.inner_map_map]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [integral_congr_ae hae, integral_neg, integral_sq_eval_zero_sampleMeasure]
  norm_num

/-! ### Empirical Fréchet Barycenters on `FlatCircle4` -/

private theorem exists_isFrechetBarycenter_flatCircle4 (Q : Measure FlatCircle4)
    [IsProbabilityMeasure Q] : ∃ x : FlatCircle4, IsFrechetBarycenter 2 Q x := by
  have hfin : frechetRadius 2 Q (circleProj 0) ≠ ⊤ := by
    rw [frechetRadius_def]
    exact ((hasFiniteMoment_of_boundedSpace Q).memLp
      (continuous_const.edist continuous_id).measurable.aestronglyMeasurable).eLpNorm_ne_top
  exact exists_isFrechetBarycenter one_le_two Q hfin

private theorem ae_tendsto_empiricalFrechetBarycenter
    {X : ℕ → SampleSpace → FlatCircle4}
    (hindepX : iIndepFun X sampleMeasure)
    (hmeasX : ∀ k, Measurable (X k))
    (hmapX : ∀ k, sampleMeasure.map (X k) = sampleMeasure.map (X 0))
    {μ : FlatCircle4} (huniq : frechetBarycenters 2 (sampleMeasure.map (X 0)) = {μ})
    {μHat : ℕ → SampleSpace → FlatCircle4}
    (hμHat : ∀ a n, IsFrechetBarycenter 2
      (empiricalMeasure (fun k ↦ X k a) n : Measure FlatCircle4) (μHat n a)) :
    ∀ᵐ a ∂sampleMeasure, Tendsto (fun n ↦ μHat n a) atTop (𝓝 μ) := by
  let Q : ProbabilityMeasure FlatCircle4 :=
    ⟨sampleMeasure.map (X 0),
      (Measure.isProbabilityMeasure_map_iff (hmeasX 0).aemeasurable).mpr inferInstance⟩
  have hlaw : ∀ k, HasLaw (X k) (Q : Measure FlatCircle4) sampleMeasure := fun k ↦
    { aemeasurable := (hmeasX k).aemeasurable
      map_eq := hmapX k }
  have hc : IsFrechetBarycenter 2 (Q : Measure FlatCircle4) μ :=
    mem_frechetBarycenters.mp (huniq ▸ Set.mem_singleton μ)
  have hu : (frechetBarycenters 2 (Q : Measure FlatCircle4)).Subsingleton :=
    huniq ▸ Set.subsingleton_singleton
  have htend := tendsto_of_isFrechetBarycenter_empiricalMeasure_ae one_le_two ENNReal.ofNat_ne_top
    (hasFiniteMoment_of_boundedSpace (Q : Measure FlatCircle4)) hindepX hlaw hc hu
  filter_upwards [htend] with a ha
  exact ha (fun n ↦ μHat n a) (Filter.Eventually.of_forall (hμHat a))

private theorem ae_tendsto_pooledEmpiricalFrechetBarycenter
    {X Y : ℕ → SampleSpace → FlatCircle4}
    (hindepX : iIndepFun X sampleMeasure) (hindepY : iIndepFun Y sampleMeasure)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (hmapX : ∀ k, sampleMeasure.map (X k) = sampleMeasure.map (X 0))
    (hmapY : ∀ k, sampleMeasure.map (Y k) = sampleMeasure.map (X 0))
    {μ : FlatCircle4} (huniq : frechetBarycenters 2 (sampleMeasure.map (X 0)) = {μ})
    {μPoolHat : ℕ → SampleSpace → FlatCircle4}
    (hpool : ∀ a n, IsFrechetBarycenter 2
      (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n) (μPoolHat n a)) :
    ∀ᵐ a ∂sampleMeasure, Tendsto (fun n ↦ μPoolHat n a) atTop (𝓝 μ) := by
  let Q : ProbabilityMeasure FlatCircle4 :=
    ⟨sampleMeasure.map (X 0),
      (Measure.isProbabilityMeasure_map_iff (hmeasX 0).aemeasurable).mpr inferInstance⟩
  have hQ_mom : HasFiniteMoment 2 (Q : Measure FlatCircle4) :=
    hasFiniteMoment_of_boundedSpace (Q : Measure FlatCircle4)
  have hlawX : ∀ k, HasLaw (X k) (Q : Measure FlatCircle4) sampleMeasure := fun k ↦
    { aemeasurable := (hmeasX k).aemeasurable
      map_eq := hmapX k }
  have hlawY : ∀ k, HasLaw (Y k) (Q : Measure FlatCircle4) sampleMeasure := fun k ↦
    { aemeasurable := (hmeasY k).aemeasurable
      map_eq := hmapY k }
  have hW_X := tendsto_wassersteinEDist_empiricalMeasure_ae (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top hQ_mom hindepX hlawX
  have hW_Y := tendsto_wassersteinEDist_empiricalMeasure_ae (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top hQ_mom hindepY hlawY
  have hc : IsFrechetBarycenter 2 (Q : Measure FlatCircle4) μ :=
    mem_frechetBarycenters.mp (huniq ▸ Set.mem_singleton μ)
  have hu : (frechetBarycenters 2 (Q : Measure FlatCircle4)).Subsingleton :=
    huniq ▸ Set.subsingleton_singleton
  filter_upwards [hW_X, hW_Y] with a haX haY
  have hW_sq : Tendsto
      (fun n ↦ wassersteinEDist 2
        (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n)
        (Q : Measure FlatCircle4) ^ (2 : ℝ))
      atTop (𝓝 0) := by
    have hle : ∀ n,
        wassersteinEDist 2
          (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n)
          (Q : Measure FlatCircle4) ^ (2 : ℝ) ≤
        (2⁻¹ : ℝ≥0∞) * wassersteinEDist 2
          (empiricalMeasure (fun k ↦ X k a) n : Measure FlatCircle4)
          (Q : Measure FlatCircle4) ^ (2 : ℝ) +
        (2⁻¹ : ℝ≥0∞) * wassersteinEDist 2
          (empiricalMeasure (fun k ↦ Y k a) n : Measure FlatCircle4)
          (Q : Measure FlatCircle4) ^ (2 : ℝ) := by
      intro n
      let μs : Bool → Measure FlatCircle4 := fun b ↦
        if b then (empiricalMeasure (fun k ↦ X k a) n : Measure FlatCircle4)
        else (empiricalMeasure (fun k ↦ Y k a) n : Measure FlatCircle4)
      have hpool_sum : (∑ b : Bool, (2⁻¹ : ℝ≥0∞) • μs b) =
          pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n := by
        rw [Fintype.sum_bool, pooledEmpiricalMeasure_def]
        rfl
      have hQ_sum : (∑ b : Bool, (2⁻¹ : ℝ≥0∞) • (Q : Measure FlatCircle4)) =
          (Q : Measure FlatCircle4) := by
        rw [Fintype.sum_bool, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
      have hmix := wassersteinEDist_finset_sum_smul_rpow_le (X := FlatCircle4)
        (p := (2 : ℝ≥0∞)) measurable_edist (by norm_num) ENNReal.ofNat_ne_top Finset.univ
        (a := fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞)) (fun _ _ ↦ by simp) μs (fun _ ↦ Q)
      rw [hpool_sum, hQ_sum, Fintype.sum_bool, ENNReal.toReal_ofNat] at hmix
      exact hmix
    have hpowX : Tendsto (fun n ↦
        (2⁻¹ : ℝ≥0∞) * wassersteinEDist 2
          (empiricalMeasure (fun k ↦ X k a) n : Measure FlatCircle4)
          (Q : Measure FlatCircle4) ^ (2 : ℝ))
        atTop (𝓝 0) := by
      have h0 := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h0
      have h2X : Tendsto (fun n ↦
          wassersteinEDist 2
            (empiricalMeasure (fun k ↦ X k a) n : Measure FlatCircle4)
            (Q : Measure FlatCircle4) ^ (2 : ℝ))
          atTop (𝓝 0) := (h0.comp haX).congr fun _ ↦ rfl
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h2X (Or.inr (by norm_num))
    have hpowY : Tendsto (fun n ↦
        (2⁻¹ : ℝ≥0∞) * wassersteinEDist 2
          (empiricalMeasure (fun k ↦ Y k a) n : Measure FlatCircle4)
          (Q : Measure FlatCircle4) ^ (2 : ℝ))
        atTop (𝓝 0) := by
      have h0 := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h0
      have h2Y : Tendsto (fun n ↦
          wassersteinEDist 2
            (empiricalMeasure (fun k ↦ Y k a) n : Measure FlatCircle4)
            (Q : Measure FlatCircle4) ^ (2 : ℝ))
          atTop (𝓝 0) := (h0.comp haY).congr fun _ ↦ rfl
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h2Y (Or.inr (by norm_num))
    have hRHS : Tendsto (fun n ↦
        (2⁻¹ : ℝ≥0∞) * wassersteinEDist 2
          (empiricalMeasure (fun k ↦ X k a) n : Measure FlatCircle4)
          (Q : Measure FlatCircle4) ^ (2 : ℝ) +
        (2⁻¹ : ℝ≥0∞) * wassersteinEDist 2
          (empiricalMeasure (fun k ↦ Y k a) n : Measure FlatCircle4)
          (Q : Measure FlatCircle4) ^ (2 : ℝ))
        atTop (𝓝 0) := by
      simpa only [add_zero] using hpowX.add hpowY
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRHS
      (fun _ ↦ zero_le) hle
  have hW_pool : Tendsto
      (fun n ↦ wassersteinEDist 2
        (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ Y k a) n)
        (Q : Measure FlatCircle4))
      atTop (𝓝 0) := by
    have h0 := (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h0
    refine (h0.comp hW_sq).congr fun n ↦ ?_
    simp only [Function.comp_apply]
    exact ENNReal.rpow_rpow_inv (by norm_num : (2 : ℝ) ≠ 0) _
  exact tendsto_of_isFrechetBarycenter one_le_two hW_pool
    (Filter.Eventually.of_forall (hpool a)) hc hu

/-! ### Exported Intended-Domain Non-Vacuity Witnesses -/

/-- **Intended-domain joint non-vacuity witness (distinct population Fréchet means and midpoint
correlation `+1`)**: exhibits a compact connected boundaryless smooth one-dimensional Riemannian
manifold `M` (`0 < Module.finrank ℝ ℝ`), an open geodesically convex set `C ⊆ M`, a probability
space `(α, P)`, and an independent identically distributed paired continuous sample `(X k, Y k)`
with `HasRiemannianDensity`, distinct unique quadratic Fréchet barycenters `μ ≠ ν` in `C`,
geodesic midpoint `m = geodesicMidpoint 𝓘(ℝ) M μ ν ∈ C`, compact ball support at `m` inside the
injectivity radius, positive self-covariances, population correlation
`rcorr 𝓘(ℝ) M P (X 0) (Y 0) m = 1` (attaining the upper endpoint of `[-1, 1]`), empirical
quadratic Fréchet barycenter sequences `μHat, νHat` for `TauCeti.Probability.empiricalMeasure`, and
almost-sure strong consistency of `sampleRcov` and `sampleRcorr` at sample size `n + 1` and the
empirical geodesic midpoint `geodesicMidpoint 𝓘(ℝ) M (μHat n a) (νHat n a)`. -/
theorem exists_distinctMeans_riemannianCovariance_witness :
    0 < Module.finrank ℝ ℝ ∧
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace ℝ M) (_ : IsManifold 𝓘(ℝ) ∞ M)
      (_ : MeasurableSpace M) (_ : BorelSpace M) (_ : CompactSpace M) (_ : ConnectedSpace M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ) x))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun x : M ↦ TangentSpace 𝓘(ℝ) x))
      (_ : IsRiemannianManifold 𝓘(ℝ) M)
      (C : Set M) (α : Type) (_ : MeasurableSpace α) (P : Measure α) (_ : IsProbabilityMeasure P)
      (X Y μHat νHat : ℕ → α → M) (μ ν : M) (r : ℝ),
      IsGeodesicallyConvexOpen 𝓘(ℝ) M C ∧
      μ ∈ C ∧ ν ∈ C ∧ μ ≠ ν ∧
      geodesicMidpoint 𝓘(ℝ) M μ ν ∈ C ∧
      (∀ k, Measurable (X k)) ∧ (∀ k, Measurable (Y k)) ∧
      iIndepFun (fun k a ↦ (X k a, Y k a)) P ∧
      (∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P) ∧
      HasRiemannianDensity 𝓘(ℝ) M P (X 0) ∧
      HasRiemannianDensity 𝓘(ℝ) M P (Y 0) ∧
      frechetBarycenters 2 (P.map (X 0)) = {μ} ∧
      frechetBarycenters 2 (P.map (Y 0)) = {ν} ∧
      IsCompactlySupportedInBall 𝓘(ℝ) M P (X 0) (geodesicMidpoint 𝓘(ℝ) M μ ν) r ∧
      IsCompactlySupportedInBall 𝓘(ℝ) M P (Y 0) (geodesicMidpoint 𝓘(ℝ) M μ ν) r ∧
      0 < rcov 𝓘(ℝ) M P (X 0) (X 0) (geodesicMidpoint 𝓘(ℝ) M μ ν) ∧
      0 < rcov 𝓘(ℝ) M P (Y 0) (Y 0) (geodesicMidpoint 𝓘(ℝ) M μ ν) ∧
      rcorr 𝓘(ℝ) M P (X 0) (Y 0) (geodesicMidpoint 𝓘(ℝ) M μ ν) = 1 ∧
      (∀ a n, IsFrechetBarycenter 2
        (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a)) ∧
      (∀ a n, IsFrechetBarycenter 2
        (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) ∧
      (∀ᵐ a ∂P,
        Tendsto (fun n ↦ geodesicMidpoint 𝓘(ℝ) M (μHat n a) (νHat n a))
          atTop (𝓝 (geodesicMidpoint 𝓘(ℝ) M μ ν))) ∧
      (∀ᵐ a ∂P,
        Tendsto
          (fun n ↦ sampleRcov 𝓘(ℝ) M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
            (geodesicMidpoint 𝓘(ℝ) M (μHat n a) (νHat n a)))
          atTop (𝓝 (rcov 𝓘(ℝ) M P (X 0) (Y 0) (geodesicMidpoint 𝓘(ℝ) M μ ν)))) ∧
      (∀ᵐ a ∂P,
        Tendsto
          (fun n ↦ sampleRcorr 𝓘(ℝ) M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
            (geodesicMidpoint 𝓘(ℝ) M (μHat n a) (νHat n a)))
          atTop (𝓝 1)) := by
  have hdim : 0 < Module.finrank ℝ ℝ := by simp
  let X : ℕ → SampleSpace → FlatCircle4 := shiftedSample (-(1 / 8))
  let Y : ℕ → SampleSpace → FlatCircle4 := shiftedSample (1 / 8)
  let μ : FlatCircle4 := circleProj (-(1 / 8))
  let ν : FlatCircle4 := circleProj (1 / 8)
  let m : FlatCircle4 := circleProj 0
  let μHat : ℕ → SampleSpace → FlatCircle4 := fun n a ↦
    Classical.choose
      (exists_isFrechetBarycenter_flatCircle4 (empiricalMeasure (fun k ↦ X k a) n : Measure _))
  let νHat : ℕ → SampleSpace → FlatCircle4 := fun n a ↦
    Classical.choose
      (exists_isFrechetBarycenter_flatCircle4 (empiricalMeasure (fun k ↦ Y k a) n : Measure _))
  have hC : IsGeodesicallyConvexOpen 𝓘(ℝ) FlatCircle4 circleCoverOpen :=
    isGeodesicallyConvexOpen_circleCoverOpen
  have hμC : μ ∈ circleCoverOpen := ⟨-(1 / 8), ⟨by norm_num, by norm_num⟩, rfl⟩
  have hνC : ν ∈ circleCoverOpen := ⟨1 / 8, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hmC : m ∈ circleCoverOpen := ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hμν_ne : μ ≠ ν := by
    intro heq
    have hd : dist μ ν = 0 := by rw [heq, dist_self]
    have hd_val : dist μ ν = 1 / 4 := by
      dsimp [μ, ν]
      rw [dist_circleProj_eq (by norm_num)]
      norm_num
    linarith
  have hm_eq : geodesicMidpoint 𝓘(ℝ) FlatCircle4 μ ν = m := by
    rw [geodesicMidpoint_def, ← geodesicPoint_def, geodesicPoint_circleProj (by norm_num)]
    congr 1
    norm_num
  obtain ⟨hindep, hident⟩ := paired_iid_of_measurable
    (measurable_circleProj_add (-(1 / 8))) (measurable_circleProj_add (1 / 8))
  have hmeasX : ∀ k, Measurable (X k) := measurable_shiftedSample (-(1 / 8))
  have hmeasY : ∀ k, Measurable (Y k) := measurable_shiftedSample (1 / 8)
  have hindepX : iIndepFun X sampleMeasure :=
    hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hindepY : iIndepFun Y sampleMeasure :=
    hindep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have hmapX : ∀ k, sampleMeasure.map (X k) = sampleMeasure.map (X 0) := fun k ↦ by
    simp only [X, map_shiftedSample_eq]
  have hmapY : ∀ k, sampleMeasure.map (Y k) = sampleMeasure.map (Y 0) := fun k ↦ by
    simp only [Y, map_shiftedSample_eq]
  have hsuppX : IsCompactlySupportedInBall 𝓘(ℝ) FlatCircle4 sampleMeasure (X 0) m (1 / 4) :=
    isCompactlySupportedInBall_shiftedSample (by norm_num) (by norm_num) (by norm_num)
  have hsuppY : IsCompactlySupportedInBall 𝓘(ℝ) FlatCircle4 sampleMeasure (Y 0) m (1 / 4) :=
    isCompactlySupportedInBall_shiftedSample (by norm_num) (by norm_num) (by norm_num)
  have hrcovXX : rcov 𝓘(ℝ) FlatCircle4 sampleMeasure (X 0) (X 0) m = 1 / 192 :=
    rcov_shiftedSample_pair (by norm_num) (by norm_num)
  have hrcovYY : rcov 𝓘(ℝ) FlatCircle4 sampleMeasure (Y 0) (Y 0) m = 1 / 192 :=
    rcov_shiftedSample_pair (by norm_num) (by norm_num)
  have hrcovXY : rcov 𝓘(ℝ) FlatCircle4 sampleMeasure (X 0) (Y 0) m = 1 / 192 :=
    rcov_shiftedSample_pair (by norm_num) (by norm_num)
  have hrcorr : rcorr 𝓘(ℝ) FlatCircle4 sampleMeasure (X 0) (Y 0) m = 1 := by
    rw [rcorr_def, hrcovXY, hrcovXX, hrcovYY, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hμHat : ∀ a n, IsFrechetBarycenter 2
      (empiricalMeasure (fun k ↦ X k a) n : Measure FlatCircle4) (μHat n a) := fun a n ↦
    Classical.choose_spec
      (exists_isFrechetBarycenter_flatCircle4 (empiricalMeasure (fun k ↦ X k a) n : Measure _))
  have hνHat : ∀ a n, IsFrechetBarycenter 2
      (empiricalMeasure (fun k ↦ Y k a) n : Measure FlatCircle4) (νHat n a) := fun a n ↦
    Classical.choose_spec
      (exists_isFrechetBarycenter_flatCircle4 (empiricalMeasure (fun k ↦ Y k a) n : Measure _))
  have huniqX : frechetBarycenters 2 (sampleMeasure.map (X 0)) = {μ} :=
    frechetBarycenters_shiftedSample (-(1 / 8))
  have huniqY : frechetBarycenters 2 (sampleMeasure.map (Y 0)) = {ν} :=
    frechetBarycenters_shiftedSample (1 / 8)
  have hμ_tend := ae_tendsto_empiricalFrechetBarycenter hindepX hmeasX hmapX huniqX hμHat
  have hν_tend := ae_tendsto_empiricalFrechetBarycenter hindepY hmeasY hmapY huniqY hνHat
  have hcont_mid : ContinuousAt
      (fun z : FlatCircle4 × FlatCircle4 ↦ geodesicMidpoint 𝓘(ℝ) FlatCircle4 z.1 z.2) (μ, ν) :=
    hC.continuousOn_geodesicMidpoint.continuousAt
      ((hC.isOpen.prod hC.isOpen).mem_nhds ⟨hμC, hνC⟩)
  have hmid_tend : ∀ᵐ a ∂sampleMeasure,
      Tendsto (fun n ↦ geodesicMidpoint 𝓘(ℝ) FlatCircle4 (μHat n a) (νHat n a))
        atTop (𝓝 (geodesicMidpoint 𝓘(ℝ) FlatCircle4 μ ν)) := by
    filter_upwards [hμ_tend, hν_tend] with a haμ haν
    exact hcont_mid.tendsto.comp (haμ.prodMk_nhds haν)
  have hmid_tend_m : ∀ᵐ a ∂sampleMeasure,
      Tendsto (fun n ↦ geodesicMidpoint 𝓘(ℝ) FlatCircle4 (μHat n a) (νHat n a))
        atTop (𝓝 m) := hm_eq ▸ hmid_tend
  have hsub1 : Tendsto (fun N : ℕ ↦ N - 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun N hN ↦ Nat.le_sub_of_add_le hN⟩
  let pSeq : ℕ → SampleSpace → FlatCircle4 := fun N a ↦
    geodesicMidpoint 𝓘(ℝ) FlatCircle4 (μHat (N - 1) a) (νHat (N - 1) a)
  have hpSeq_tend : ∀ᵐ a ∂sampleMeasure, Tendsto (fun N ↦ pSeq N a) atTop (𝓝 m) :=
    hmid_tend_m.mono fun a ha ↦ ha.comp hsub1
  have hposX : 0 < rcov 𝓘(ℝ) FlatCircle4 sampleMeasure (X 0) (X 0) m := by
    rw [hrcovXX]; norm_num
  have hposY : 0 < rcov 𝓘(ℝ) FlatCircle4 sampleMeasure (Y 0) (Y 0) m := by
    rw [hrcovYY]; norm_num
  have hsamp_rcov0 := ae_tendsto_sampleRcov (fun _ _ hne ↦ hindep.indepFun hne)
    hident hsuppX hsuppY hpSeq_tend
  have hsamp_rcov : ∀ᵐ a ∂sampleMeasure,
      Tendsto
        (fun n ↦ sampleRcov 𝓘(ℝ) FlatCircle4 (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
          (geodesicMidpoint 𝓘(ℝ) FlatCircle4 (μHat n a) (νHat n a)))
        atTop (𝓝 (rcov 𝓘(ℝ) FlatCircle4 sampleMeasure (X 0) (Y 0) m)) :=
    hsamp_rcov0.mono fun a ha ↦ ha.comp (tendsto_add_atTop_nat 1)
  have hsamp_rcorr0 := ae_tendsto_sampleRcorr (fun _ _ hne ↦ hindep.indepFun hne)
    hident hsuppX hsuppY hposX hposY hpSeq_tend
  have hsamp_rcorr : ∀ᵐ a ∂sampleMeasure,
      Tendsto
        (fun n ↦ sampleRcorr 𝓘(ℝ) FlatCircle4 (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
          (geodesicMidpoint 𝓘(ℝ) FlatCircle4 (μHat n a) (νHat n a)))
        atTop (𝓝 1) := by
    have hsamp_rcorr' : ∀ᵐ a ∂sampleMeasure,
        Tendsto
          (fun n ↦ sampleRcorr 𝓘(ℝ) FlatCircle4 (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
            (geodesicMidpoint 𝓘(ℝ) FlatCircle4 (μHat n a) (νHat n a)))
          atTop (𝓝 (rcorr 𝓘(ℝ) FlatCircle4 sampleMeasure (X 0) (Y 0) m)) :=
      hsamp_rcorr0.mono fun a ha ↦ ha.comp (tendsto_add_atTop_nat 1)
    rwa [hrcorr] at hsamp_rcorr'
  refine ⟨hdim, FlatCircle4, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    circleCoverOpen, SampleSpace, inferInstance, sampleMeasure, inferInstance,
    X, Y, μHat, νHat, μ, ν, 1 / 4,
    hC, hμC, hνC, hμν_ne, ?_, hmeasX, hmeasY, hindep, hident,
    hasRiemannianDensity_shiftedSample (-(1 / 8)),
    hasRiemannianDensity_shiftedSample (1 / 8),
    huniqX, huniqY, ?_, ?_, ?_, ?_, ?_, hμHat, hνHat, hmid_tend, ?_, hsamp_rcorr⟩
  · rwa [hm_eq]
  · rwa [hm_eq]
  · rwa [hm_eq]
  · rwa [hm_eq]
  · rwa [hm_eq]
  · rwa [hm_eq]
  · rwa [hm_eq]

/-- **Intended-domain joint non-vacuity witness (common population Fréchet mean, pooled empirical
Fréchet mean, and antipodal correlation `-1`)**: on a compact connected boundaryless smooth
one-dimensional Riemannian manifold `M` (`0 < Module.finrank ℝ ℝ`), exhibits an independent
identically distributed paired continuous sample `(X k, X' k)` with `HasRiemannianDensity`, common
unique quadratic Fréchet barycenter `μ`, positive self-covariances equal to
`(frechetPower 2 (P.map (X 0)) μ).toReal`, population correlation
`rcorr 𝓘(ℝ) M P (X 0) (X' 0) μ = -1` (attaining the lower endpoint `-1` of `[-1, 1]` alongside
`+1` in `exists_distinctMeans_riemannianCovariance_witness`), a pooled empirical Fréchet barycenter
sequence `μPoolHat` for `pooledEmpiricalMeasure`, and almost-sure convergence of `sampleRcov` and
`sampleRcorr` at sample size `n + 1` and `μPoolHat n` to `rcov` and `-1`. -/
theorem exists_commonMean_negOne_rcorr_witness :
    0 < Module.finrank ℝ ℝ ∧
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace ℝ M) (_ : IsManifold 𝓘(ℝ) ∞ M)
      (_ : MeasurableSpace M) (_ : BorelSpace M) (_ : CompactSpace M) (_ : ConnectedSpace M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ) x))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun x : M ↦ TangentSpace 𝓘(ℝ) x))
      (_ : IsRiemannianManifold 𝓘(ℝ) M)
      (α : Type) (_ : MeasurableSpace α) (P : Measure α) (_ : IsProbabilityMeasure P)
      (X X' μPoolHat : ℕ → α → M) (μ : M) (r : ℝ),
      (∀ k, Measurable (X k)) ∧ (∀ k, Measurable (X' k)) ∧
      iIndepFun (fun k a ↦ (X k a, X' k a)) P ∧
      (∀ k, IdentDistrib (fun a ↦ (X k a, X' k a)) (fun a ↦ (X 0 a, X' 0 a)) P P) ∧
      HasRiemannianDensity 𝓘(ℝ) M P (X 0) ∧
      HasRiemannianDensity 𝓘(ℝ) M P (X' 0) ∧
      frechetBarycenters 2 (P.map (X 0)) = {μ} ∧
      frechetBarycenters 2 (P.map (X' 0)) = {μ} ∧
      IsCompactlySupportedInBall 𝓘(ℝ) M P (X 0) μ r ∧
      IsCompactlySupportedInBall 𝓘(ℝ) M P (X' 0) μ r ∧
      rcov 𝓘(ℝ) M P (X 0) (X 0) μ = (frechetPower 2 (P.map (X 0)) μ).toReal ∧
      0 < rcov 𝓘(ℝ) M P (X 0) (X 0) μ ∧
      0 < rcov 𝓘(ℝ) M P (X' 0) (X' 0) μ ∧
      rcorr 𝓘(ℝ) M P (X 0) (X' 0) μ = -1 ∧
      (∀ a n, IsFrechetBarycenter 2
        (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ X' k a) n) (μPoolHat n a)) ∧
      (∀ᵐ a ∂P, Tendsto (fun n ↦ μPoolHat n a) atTop (𝓝 μ)) ∧
      (∀ᵐ a ∂P,
        Tendsto (fun n ↦ sampleRcov 𝓘(ℝ) M (fun k ↦ X k a) (fun k ↦ X' k a) (n + 1)
          (μPoolHat n a))
          atTop (𝓝 (rcov 𝓘(ℝ) M P (X 0) (X' 0) μ))) ∧
      (∀ᵐ a ∂P,
        Tendsto (fun n ↦ sampleRcorr 𝓘(ℝ) M (fun k ↦ X k a) (fun k ↦ X' k a) (n + 1)
          (μPoolHat n a))
          atTop (𝓝 (-1))) := by
  have hdim : 0 < Module.finrank ℝ ℝ := by simp
  let X : ℕ → SampleSpace → FlatCircle4 := shiftedSample (-(1 / 8))
  let X' : ℕ → SampleSpace → FlatCircle4 := reflectedShiftedSample (-(1 / 8))
  let μ : FlatCircle4 := circleProj (-(1 / 8))
  let μPoolHat : ℕ → SampleSpace → FlatCircle4 := fun n a ↦
    Classical.choose (exists_isFrechetBarycenter_flatCircle4
      (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ X' k a) n))
  obtain ⟨hindep, hident⟩ := paired_iid_of_measurable
    (measurable_circleProj_add (-(1 / 8))) (measurable_circleProj_neg_add (-(1 / 8)))
  have hmeasX : ∀ k, Measurable (X k) := measurable_shiftedSample (-(1 / 8))
  have hmeasX' : ∀ k, Measurable (X' k) := measurable_reflectedShiftedSample (-(1 / 8))
  have hindepX : iIndepFun X sampleMeasure :=
    hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hindepX' : iIndepFun X' sampleMeasure :=
    hindep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have hmapX : ∀ k, sampleMeasure.map (X k) = sampleMeasure.map (X 0) := fun k ↦ by
    simp only [X, map_shiftedSample_eq]
  have hmapX' : ∀ k, sampleMeasure.map (X' k) = sampleMeasure.map (X 0) := fun k ↦ by
    simp only [X', X, map_reflectedShiftedSample_eq_shiftedSample, map_shiftedSample_eq]
  have huniqX : frechetBarycenters 2 (sampleMeasure.map (X 0)) = {μ} :=
    frechetBarycenters_shiftedSample (-(1 / 8))
  have huniqX' : frechetBarycenters 2 (sampleMeasure.map (X' 0)) = {μ} := by
    dsimp [X', X]
    rw [map_reflectedShiftedSample_eq_shiftedSample]
    exact huniqX
  have hsuppX : IsCompactlySupportedInBall 𝓘(ℝ) FlatCircle4 sampleMeasure (X 0) μ (1 / 4) :=
    isCompactlySupportedInBall_shiftedSample (by norm_num) (by norm_num) (by norm_num)
  have hsuppX' : IsCompactlySupportedInBall 𝓘(ℝ) FlatCircle4 sampleMeasure (X' 0) μ (1 / 4) :=
    isCompactlySupportedInBall_reflectedShiftedSample (by norm_num) (by norm_num) (by norm_num)
  have hrcovXX : rcov 𝓘(ℝ) FlatCircle4 sampleMeasure (X 0) (X 0) μ = 1 / 192 :=
    rcov_shiftedSample_pair (by norm_num) (by norm_num)
  have hrcovX'X' : rcov 𝓘(ℝ) FlatCircle4 sampleMeasure (X' 0) (X' 0) μ = 1 / 192 := by
    rw [rcov_self_eq_frechetPower_of_unique_isFrechetBarycenter (hmeasX' 0).aemeasurable
      (hsuppX'.mem_selfComparisonDomain (hmeasX' 0).aemeasurable) huniqX',
      map_reflectedShiftedSample_eq_shiftedSample,
      frechetPower_two_shiftedSample_self (-(1 / 8))]
  have hrcov_var : rcov 𝓘(ℝ) FlatCircle4 sampleMeasure (X 0) (X 0) μ =
      (frechetPower 2 (sampleMeasure.map (X 0)) μ).toReal :=
    rcov_self_eq_frechetPower_of_unique_isFrechetBarycenter (hmeasX 0).aemeasurable
      (hsuppX.mem_selfComparisonDomain (hmeasX 0).aemeasurable) huniqX
  have hrcovXX' : rcov 𝓘(ℝ) FlatCircle4 sampleMeasure (X 0) (X' 0) μ = -1 / 192 :=
    rcov_shifted_reflected_self (-(1 / 8))
  have hrcorr : rcorr 𝓘(ℝ) FlatCircle4 sampleMeasure (X 0) (X' 0) μ = -1 := by
    rw [rcorr_def, hrcovXX', hrcovXX, hrcovX'X', Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hposX : 0 < rcov 𝓘(ℝ) FlatCircle4 sampleMeasure (X 0) (X 0) μ := by
    rw [hrcovXX]; norm_num
  have hposX' : 0 < rcov 𝓘(ℝ) FlatCircle4 sampleMeasure (X' 0) (X' 0) μ := by
    rw [hrcovX'X']; norm_num
  have hpool : ∀ a n, IsFrechetBarycenter 2
      (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ X' k a) n) (μPoolHat n a) := fun a n ↦
    Classical.choose_spec (exists_isFrechetBarycenter_flatCircle4
      (pooledEmpiricalMeasure (fun k ↦ X k a) (fun k ↦ X' k a) n))
  have hpool_tend : ∀ᵐ a ∂sampleMeasure, Tendsto (fun n ↦ μPoolHat n a) atTop (𝓝 μ) :=
    ae_tendsto_pooledEmpiricalFrechetBarycenter hindepX hindepX' hmeasX hmeasX' hmapX hmapX'
      huniqX hpool
  have hsub1 : Tendsto (fun N : ℕ ↦ N - 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun N hN ↦ Nat.le_sub_of_add_le hN⟩
  let pSeq : ℕ → SampleSpace → FlatCircle4 := fun N a ↦ μPoolHat (N - 1) a
  have hpSeq_tend : ∀ᵐ a ∂sampleMeasure, Tendsto (fun N ↦ pSeq N a) atTop (𝓝 μ) :=
    hpool_tend.mono fun a ha ↦ ha.comp hsub1
  have hsamp_rcov0 := ae_tendsto_sampleRcov (fun _ _ hne ↦ hindep.indepFun hne)
    hident hsuppX hsuppX' hpSeq_tend
  have hsamp_rcov : ∀ᵐ a ∂sampleMeasure,
      Tendsto (fun n ↦ sampleRcov 𝓘(ℝ) FlatCircle4 (fun k ↦ X k a) (fun k ↦ X' k a) (n + 1)
        (μPoolHat n a))
        atTop (𝓝 (rcov 𝓘(ℝ) FlatCircle4 sampleMeasure (X 0) (X' 0) μ)) :=
    hsamp_rcov0.mono fun a ha ↦ ha.comp (tendsto_add_atTop_nat 1)
  have hsamp_rcorr0 := ae_tendsto_sampleRcorr (fun _ _ hne ↦ hindep.indepFun hne)
    hident hsuppX hsuppX' hposX hposX' hpSeq_tend
  have hsamp_rcorr : ∀ᵐ a ∂sampleMeasure,
      Tendsto (fun n ↦ sampleRcorr 𝓘(ℝ) FlatCircle4 (fun k ↦ X k a) (fun k ↦ X' k a) (n + 1)
        (μPoolHat n a))
        atTop (𝓝 (-1)) := by
    have hsamp_rcorr' : ∀ᵐ a ∂sampleMeasure,
        Tendsto (fun n ↦ sampleRcorr 𝓘(ℝ) FlatCircle4 (fun k ↦ X k a) (fun k ↦ X' k a) (n + 1)
          (μPoolHat n a))
          atTop (𝓝 (rcorr 𝓘(ℝ) FlatCircle4 sampleMeasure (X 0) (X' 0) μ)) :=
      hsamp_rcorr0.mono fun a ha ↦ ha.comp (tendsto_add_atTop_nat 1)
    rwa [hrcorr] at hsamp_rcorr'
  exact ⟨hdim, FlatCircle4, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    SampleSpace, inferInstance, sampleMeasure, inferInstance,
    X, X', μPoolHat, μ, 1 / 4,
    hmeasX, hmeasX', hindep, hident,
    hasRiemannianDensity_shiftedSample (-(1 / 8)),
    hasRiemannianDensity_reflectedShiftedSample (-(1 / 8)),
    huniqX, huniqX', hsuppX, hsuppX', hrcov_var, hposX, hposX', hrcorr,
    hpool, hpool_tend, hsamp_rcov, hsamp_rcorr⟩

end FlatCircleWitnesses

end Papers.arxiv_2410_06164

end
