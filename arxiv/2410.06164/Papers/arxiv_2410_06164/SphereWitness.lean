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

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2410_06164.Consistency
public import Papers.arxiv_2410_06164.MidpointSampleMeans
public import Papers.arxiv_2410_06164.Properties
public import Papers.arxiv_2410_06164.SampleMeans
public import Papers.arxiv_2410_06164.WeightedSampleMeans
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import PaperLib.Geometry.Riemannian.SpaceForm
import PaperLib.Geometry.Riemannian.WarpedSphereDiameter
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Probability.ProductMeasure
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Curved `2`-Sphere Non-Vacuity Witness (`arXiv:2410.06164v1`, Section 5.1)

This module constructs an explicit, `sorry`-free witness under standard Lean axioms confirming the
non-vacuity of the population and strong-consistency theory on a positively curved,
`2`-dimensional (`2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))`) compact connected boundaryless
smooth Riemannian manifold, matching the spherical setting of Section 5.1 of Meshal Abuqrais and
Davide Pigoli, *"A Riemannian covariance for manifold-valued data"* (`arXiv:2410.06164v1`):

* **Carrier (`S2Riem`)**: the unit round `2`-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`
  endowed with its intrinsic geodesic metric (`TauCeti.WithMetric`) and constant positive
  sectional curvature `1`.
* **Geodesically convex open cap (`C`)**: the open geodesic ball `Metric.ball north (π / 3)`.
* **Uniform cap distribution (`Q₀`)**: normalized Riemannian volume on `Metric.ball north (π / 24)`,
  with `HasRiemannianDensity` and strictly unique quadratic Fréchet barycenter `north`.
* **Paired rotated process `(X k, Y k)`**: an i.i.d. sequence on `ℕ → S2Riem` with `Y k` obtained by
  rotating `X k` by `π / 12` in the `(0, 2)`-plane, yielding distinct Fréchet barycenters `μ ≠ ν`
  in `C`, geodesic midpoint `m ∈ C`, compact sub-injectivity ball support at `m`, positive
  self-covariances, correlation in `[-1, 1]`, and almost-sure strong consistency of empirical
  barycenters, `geodesicMidpoint`, `sampleRcov`, and `sampleRcorr`.

## Main declaration

* `Papers.arxiv_2410_06164.exists_curvedSphere_riemannianCovariance_witness`: non-vacuity witness
  on the unit round `2`-sphere under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative Filter Finset Function Manifold MeasureTheory Metric
open ProbabilityTheory RiemannianGeometry Set TauCeti TauCeti.Manifold TauCeti.Probability
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2410_06164

section SphereWitnessConstruction

/-! ### 1. Unit Round `2`-Sphere Carrier, Curvature, Distance, and Injectivity Radius -/

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private lemma instFactFinrankE3_proof : Module.finrank ℝ E3 = 2 + 1 :=
  finrank_euclideanSpace_fin

private local instance instFactFinrankE3 : Fact (Module.finrank ℝ E3 = 2 + 1) :=
  ⟨instFactFinrankE3_proof⟩

private def s2Metric :
    ContMDiffRiemannianMetric (𝓡 2) ∞ E2
      (fun x : Metric.sphere (0 : E3) 1 ↦ TangentSpace (𝓡 2) x) :=
  (sphereRoundMetric (E := E3) (n := 2)).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)

private abbrev S2Riem : Type := WithMetric s2Metric

private local instance instT3SpaceS2Riem : T3Space S2Riem :=
  (WithMetric.homeomorph s2Metric).isEmbedding.t3Space

private local instance instPreconnectedSpaceS2Riem : PreconnectedSpace S2Riem := by
  have hrank : 1 < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : PreconnectedSpace (Metric.sphere (0 : E3) 1) :=
    Subtype.preconnectedSpace
      (isPathConnected_sphere (E := E3) hrank 0 zero_le_one).isConnected.isPreconnected
  exact DenseRange.preconnectedSpace (WithMetric.homeomorph s2Metric).symm.surjective.denseRange
    (WithMetric.homeomorph s2Metric).symm.continuous

private local instance instNonemptyS2Riem : Nonempty S2Riem :=
  ⟨WithMetric.toWithMetric s2Metric ⟨EuclideanSpace.single 2 1, by simp⟩⟩

private local instance instConnectedSpaceS2Riem : ConnectedSpace S2Riem :=
  ⟨inferInstance⟩

private local instance instMetricSpaceS2Riem : MetricSpace S2Riem :=
  MetricSpace.ofRiemannianMetric (𝓡 2) S2Riem

private local instance instCompleteSpaceS2Riem : CompleteSpace S2Riem :=
  complete_of_compact

private def s2Isom :
    RiemannianIsometry (𝓡 2) (𝓡 2) S2Riem (Metric.sphere (0 : E3) 1) where
  toDiffeomorph := WithMetric.diffeomorph s2Metric ∞
  inner_mfderiv' x v w := by
    rw [show ⇑(WithMetric.diffeomorph s2Metric ∞) = WithMetric.ofWithMetric from
      WithMetric.coe_diffeomorph ∞, WithMetric.inner_def]
    have hg : (RiemannianBundle.g (E := fun y : Metric.sphere (0 : E3) 1 ↦
        TangentSpace (𝓡 2) y)) = s2Metric.toRiemannianMetric := by
      dsimp [s2Metric]
      rw [ContMDiffRiemannianMetric.toRiemannianMetric_ofLE]
      rfl
    change RiemannianBundle.g.inner x.ofWithMetric _ _ = _
    rw [hg]
    rfl

private theorem hasConstantSectionalCurvature_s2Riem :
    (leviCivitaConnection (𝓡 2) S2Riem).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 2)) 1 := by
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ E2
      (fun x : Metric.sphere (0 : E3) 1 ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (le_top : (∞ : ℕ∞ω) ≤ ω)
  exact (s2Isom.hasConstantSectionalCurvature_iff 1).mp hasConstantSectionalCurvature_sphere

private theorem dist_s2Riem_eq_arccos (x y : S2Riem) :
    dist x y = Real.arccos ⟪(s2Isom x : E3), (s2Isom y : E3)⟫_ℝ := by
  rw [dist_edist]
  change (riemannianEDist (𝓡 2) x y).toReal = _
  rw [← s2Isom.riemannianEDist_eq x y, riemannianEDist_sphere_eq_arccos (by norm_num : 1 ≤ 2),
    ENNReal.toReal_ofReal (Real.arccos_nonneg _)]

private theorem isNormalDomain_ball_of_riemannianIsometry
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {M' : Type*} [TopologicalSpace M'] [T2Space M'] [ChartedSpace E2 M']
    [IsManifold (𝓡 2) ∞ M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : M' ↦ TangentSpace (𝓡 2) x)]
    (Φ : RiemannianIsometry (𝓡 2) J M' N) {p : M'} {r : ℝ}
    (hU : Manifold.IsNormalDomain J N (Φ p) (Metric.ball 0 r)) :
    Manifold.IsNormalDomain (𝓡 2) M' p (Metric.ball 0 r) := by
  have hr : 0 < r := by simpa [mem_ball_zero_iff] using hU.zero_mem
  have hmaps : MapsTo (mfderiv (𝓡 2) J Φ p) (Metric.ball (0 : TangentSpace (𝓡 2) p) r)
      (Metric.ball (0 : TangentSpace J (Φ p)) r) := fun v hv ↦ by
    rw [mem_ball_zero_iff, Φ.norm_mfderiv]
    exact mem_ball_zero_iff.1 hv
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self hr,
    (convex_ball (0 : TangentSpace (𝓡 2) p) r).starConvex (Metric.mem_ball_self hr),
    fun v hv ↦ Φ.mfderiv_mem_expDomain_iff.1 (hU.subset_expDomain (hmaps hv)),
    fun v hv w hw hvw ↦ Φ.mfderiv_injective p (hU.injOn (hmaps hv) (hmaps hw) (by
      rw [Φ.riemannianExp_mfderiv, Φ.riemannianExp_mfderiv, hvw])),
    fun ⟨v, hv⟩ ↦ ?_⟩
  let dΦ : TangentSpace (𝓡 2) p ≃L[ℝ] TangentSpace J (Φ p) :=
    Φ.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) p
  have hdΦ_apply (w : TangentSpace (𝓡 2) p) : dΦ w = mfderiv (𝓡 2) J Φ p w :=
    DFunLike.congr_fun (Φ.toDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp)) w
  have hcomp : Manifold.riemannianExp (𝓡 2) M' p =
      Φ.symm ∘ (Manifold.riemannianExp J N (Φ p) ∘ dΦ) := by
    funext w
    simp only [Function.comp_apply, hdΦ_apply, Φ.riemannianExp_mfderiv, Φ.symm_apply_apply]
  have hld1 :
      IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace (𝓡 2) p) 𝓘(ℝ, TangentSpace J (Φ p)) ∞ dΦ v := by
    have h := dΦ.toDiffeomorph.isLocalDiffeomorph v
    rwa [ContinuousLinearEquiv.coe_toDiffeomorph] at h
  have hld2 : IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace J (Φ p)) J ∞
      (Manifold.riemannianExp J N (Φ p)) (dΦ v) :=
    hU.isLocalDiffeomorphOn ⟨dΦ v, by rw [hdΦ_apply]; exact hmaps hv⟩
  have hld3 :
      IsLocalDiffeomorphAt J (𝓡 2) ∞ Φ.symm (Manifold.riemannianExp J N (Φ p) (dΦ v)) :=
    Φ.symm.toDiffeomorph.isLocalDiffeomorph _
  rw [hcomp]
  exact IsLocalDiffeomorphAt.comp (𝓡 2) M' (IsLocalDiffeomorphAt.comp J N hld1 hld2) hld3

private theorem pi_le_injectivityRadiusAt_s2Riem (p : S2Riem) :
    ENNReal.ofReal Real.pi ≤ injectivityRadiusAt (𝓡 2) S2Riem p := by
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ E2
      (fun x : Metric.sphere (0 : E3) 1 ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (le_top : (∞ : ℕ∞ω) ≤ ω)
  have hnorm : Manifold.IsNormalDomain (𝓡 2) S2Riem p (Metric.ball 0 Real.pi) :=
    isNormalDomain_ball_of_riemannianIsometry s2Isom
      (isNormalDomain_ball_unitSphere (s2Isom p) Real.pi_pos le_rfl)
  exact ((isNormalDomain_ball_iff p Real.pi).mp hnorm).2

/-! ### 2. Open Geodesically Convex Cap `C := Metric.ball north (π / 3)` -/

private def north₀ : Metric.sphere (0 : E3) 1 :=
  ⟨EuclideanSpace.single 2 1, by simp⟩

private def north : S2Riem :=
  s2Isom.symm north₀

private theorem s2Isom_north : s2Isom north = north₀ :=
  s2Isom.apply_symm_apply north₀

private theorem inner_north₀_eq (v : E3) :
    ⟪(north₀ : E3), v⟫_ℝ = v 2 := by
  simp [north₀, EuclideanSpace.inner_single_left]

private theorem dist_north_eq_arccos (x : S2Riem) :
    dist north x = Real.arccos ((s2Isom x : E3) 2) := by
  rw [dist_s2Riem_eq_arccos, s2Isom_north, inner_north₀_eq]

private theorem coord_mem_Icc_neg_one_one (x : S2Riem) (i : Fin 3) :
    (s2Isom x : E3) i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hnorm : ‖(s2Isom x : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp (s2Isom x).2
  have hle : |(s2Isom x : E3) i| ≤ 1 := by
    calc |(s2Isom x : E3) i|
        = ‖(s2Isom x : E3) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(s2Isom x : E3)‖ := PiLp.norm_apply_le _ i
      _ = 1 := hnorm
  exact abs_le.mp hle

private def capC : Set S2Riem :=
  Metric.ball north (Real.pi / 3)

private theorem mem_capC_iff {x : S2Riem} :
    x ∈ capC ↔ (1 / 2 : ℝ) < (s2Isom x : E3) 2 := by
  rw [capC, Metric.mem_ball, dist_comm, dist_north_eq_arccos]
  have hhalf_eq : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  rw [← hhalf_eq]
  have hx_mem := coord_mem_Icc_neg_one_one x 2
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact Real.strictAntiOn_arccos.lt_iff_gt hx_mem hhalf_mem

private theorem isGeodesicallyConvexOpen_capC :
    IsGeodesicallyConvexOpen (𝓡 2) S2Riem capC := by
  refine ⟨Metric.isOpen_ball, ?_, ?_⟩
  · rw [Metric.isGeodesicallyConvex_iff]
    intro γ p q hγ hp hq t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rwa [hγ.source]
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rwa [hγ.target]
    have hp_ball : dist p north < Real.pi / 3 := Metric.mem_ball.mp hp
    have hq_ball : dist q north < Real.pi / 3 := Metric.mem_ball.mp hq
    have hpq_lt : dist p q < 2 * Real.pi / 3 := by
      calc dist p q
          ≤ dist p north + dist north q := dist_triangle p north q
        _ = dist p north + dist q north := by rw [dist_comm north q]
        _ < Real.pi / 3 + Real.pi / 3 := add_lt_add hp_ball hq_ball
        _ = 2 * Real.pi / 3 := by ring
    have hr_pos : (0 : ℝ) < 2 * Real.pi / 3 := by positivity
    have hr_le : ENNReal.ofReal (2 * Real.pi / 3) ≤ injectivityRadiusAt (𝓡 2) S2Riem p :=
      (ENNReal.ofReal_le_ofReal (by linarith [Real.pi_pos])).trans
        (pi_le_injectivityRadiusAt_s2Riem p)
    have hN : IsNormalDomain (𝓡 2) S2Riem p (Metric.ball 0 (2 * Real.pi / 3)) :=
      isNormalDomain_ball_of_le hr_pos hr_le
    have hq_eb : q ∈ Metric.eball p (injectivityRadiusAt (𝓡 2) S2Riem p) := by
      rw [Metric.mem_eball', edist_dist]
      exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (hpq_lt.trans (by linarith [Real.pi_pos]))).trans_le (pi_le_injectivityRadiusAt_s2Riem p)
    set v : TangentSpace (𝓡 2) p := riemannianBallLog (𝓡 2) S2Riem p q
    have hv_ball : v ∈ Metric.ball (0 : TangentSpace (𝓡 2) p) (2 * Real.pi / 3) := by
      rw [mem_ball_zero_iff, ← dist_eq_norm_riemannianBallLog hq_eb]
      exact hpq_lt
    have hexp_v : riemannianExp (𝓡 2) S2Riem p v = q := riemannianExp_riemannianBallLog hq_eb
    have hγt : γ t = riemannianExp (𝓡 2) S2Riem p (t • v) :=
      hN.eqOn_riemannianExp_smul_of_isGeodesicSegment Subset.rfl hv_ball
        (hexp_v.symm ▸ hγ) ht
    by_cases hv0 : v = 0
    · have hγp : γ t = p := by rw [hγt, hv0, smul_zero, riemannianExp_zero]
      rwa [hγp]
    · set w : TangentSpace (𝓡 2) (s2Isom p) := mfderiv (𝓡 2) (𝓡 2) s2Isom p v
      have hw_norm : ‖w‖ = ‖v‖ := s2Isom.norm_mfderiv p v
      have hw_pos : 0 < ‖w‖ := by rw [hw_norm]; exact norm_pos_iff.mpr hv0
      have hw_lt : ‖w‖ < Real.pi := by
        rw [hw_norm, ← dist_eq_norm_riemannianBallLog hq_eb]
        exact hpq_lt.trans (by linarith [Real.pi_pos])
      set θ : ℝ := ‖w‖
      have hsin_θ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hw_pos hw_lt
      have hs2_t : s2Isom (γ t) =
          riemannianExp (𝓡 2) (Metric.sphere (0 : E3) 1) (s2Isom p) (t • w) := by
        rw [hγt, ← s2Isom.riemannianExp_mfderiv p (t • v), map_smul]
      have hs2_q : s2Isom q =
          riemannianExp (𝓡 2) (Metric.sphere (0 : E3) 1) (s2Isom p) w := by
        rw [← hexp_v, ← s2Isom.riemannianExp_mfderiv p v]
      set u : E3 :=
        mvfderiv (𝓡 2) ((↑) : Metric.sphere (0 : E3) 1 → E3) (s2Isom p) w
      have hq_vec : (s2Isom q : E3) =
          Real.cos θ • (s2Isom p : E3) + (Real.sin θ / θ) • u := by
        have h := congrArg (Subtype.val : Metric.sphere (0 : E3) 1 → E3) hs2_q
        rwa [coe_riemannianExp_sphere] at h
      have ht_vec : (s2Isom (γ t) : E3) =
          Real.cos (t * θ) • (s2Isom p : E3) + (Real.sin (t * θ) / θ) • u := by
        have h := congrArg (Subtype.val : Metric.sphere (0 : E3) 1 → E3) hs2_t
        rw [coe_riemannianExp_sphere, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
          map_smul, smul_smul] at h
        have hcoeff : (Real.sin (t * θ) / (t * θ)) * t = Real.sin (t * θ) / θ := by
          field_simp [ht0.ne', hw_pos.ne']
        rwa [hcoeff] at h
      have hu_elim : Real.sin θ • ((θ⁻¹ : ℝ) • u) =
          (s2Isom q : E3) - Real.cos θ • (s2Isom p : E3) := by
        rw [hq_vec, add_sub_cancel_left, smul_smul, div_eq_mul_inv, mul_comm (Real.sin θ) θ⁻¹]
      have hcomb : Real.sin θ • (s2Isom (γ t) : E3) =
          Real.sin ((1 - t) * θ) • (s2Isom p : E3) +
            Real.sin (t * θ) • (s2Isom q : E3) := by
        rw [ht_vec, smul_add, smul_smul, smul_smul, div_eq_mul_inv]
        have h1 : (Real.sin θ * (Real.sin (t * θ) * θ⁻¹)) • u =
            Real.sin (t * θ) • (Real.sin θ • (θ⁻¹ • u)) := by
          rw [mul_left_comm, ← smul_smul, ← smul_smul]
        rw [h1, hu_elim, smul_sub, smul_smul, ← add_sub_assoc]
        have hsin_id : Real.sin θ * Real.cos (t * θ) - Real.sin (t * θ) * Real.cos θ =
            Real.sin ((1 - t) * θ) := by
          rw [show (1 - t) * θ = θ - t * θ by ring, Real.sin_sub]
          ring
        rw [← sub_add_eq_add_sub, ← sub_smul, hsin_id]
      have hcoord := congrArg (fun z : E3 ↦ z 2) hcomb
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcoord
      have hA_lt_pi : (1 - t) * θ < Real.pi := by nlinarith
      have hB_lt_pi : t * θ < Real.pi := by nlinarith
      have hA_pos : 0 < (1 - t) * θ := mul_pos (sub_pos.mpr ht1) hw_pos
      have hB_pos : 0 < t * θ := mul_pos ht0 hw_pos
      have hsinA_pos : 0 < Real.sin ((1 - t) * θ) := Real.sin_pos_of_pos_of_lt_pi hA_pos hA_lt_pi
      have hsinB_pos : 0 < Real.sin (t * θ) := Real.sin_pos_of_pos_of_lt_pi hB_pos hB_lt_pi
      have hp2 : (1 / 2 : ℝ) < (s2Isom p : E3) 2 := mem_capC_iff.mp hp
      have hq2 : (1 / 2 : ℝ) < (s2Isom q : E3) 2 := mem_capC_iff.mp hq
      have hsin_sum : Real.sin θ ≤ Real.sin ((1 - t) * θ) + Real.sin (t * θ) := by
        conv_lhs => rw [show θ = (1 - t) * θ + t * θ by ring]
        rw [Real.sin_add]
        have h1 : Real.sin ((1 - t) * θ) * Real.cos (t * θ) ≤ Real.sin ((1 - t) * θ) * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one _) hsinA_pos.le
        have h2 : Real.cos ((1 - t) * θ) * Real.sin (t * θ) ≤ 1 * Real.sin (t * θ) :=
          mul_le_mul_of_nonneg_right (Real.cos_le_one _) hsinB_pos.le
        linarith
      have hgt : Real.sin θ * (1 / 2 : ℝ) < Real.sin θ * (s2Isom (γ t) : E3) 2 := by
        calc Real.sin θ * (1 / 2 : ℝ)
            ≤ (Real.sin ((1 - t) * θ) + Real.sin (t * θ)) * (1 / 2 : ℝ) := by
              linarith
          _ = Real.sin ((1 - t) * θ) * (1 / 2 : ℝ) + Real.sin (t * θ) * (1 / 2 : ℝ) := by ring
          _ < Real.sin ((1 - t) * θ) * (s2Isom p : E3) 2 +
                Real.sin (t * θ) * (s2Isom q : E3) 2 := by
              exact add_lt_add (mul_lt_mul_of_pos_left hp2 hsinA_pos)
                (mul_lt_mul_of_pos_left hq2 hsinB_pos)
          _ = Real.sin θ * (s2Isom (γ t) : E3) 2 := hcoord.symm
      exact mem_capC_iff.mpr (lt_of_mul_lt_mul_left hgt hsin_θ_pos.le)
  · intro p hp q hq
    have hp_ball : dist p north < Real.pi / 3 := Metric.mem_ball.mp hp
    have hq_ball : dist q north < Real.pi / 3 := Metric.mem_ball.mp hq
    have hpq_lt : dist p q < Real.pi := by
      calc dist p q
          ≤ dist p north + dist north q := dist_triangle p north q
        _ = dist p north + dist q north := by rw [dist_comm north q]
        _ < Real.pi / 3 + Real.pi / 3 := add_lt_add hp_ball hq_ball
        _ < Real.pi := by linarith [Real.pi_pos]
    rw [Metric.mem_eball', edist_dist]
    exact ((ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mpr hpq_lt).trans_le
      (pi_le_injectivityRadiusAt_s2Riem p)

/-! ### 3. Uniform Cap Law `Q₀` on `B₀ := Metric.ball north (π / 24)` and Unique Mean `north` -/

private def ballB₀ : Set S2Riem :=
  Metric.ball north (Real.pi / 24)

private theorem riemannianVolume_pos_of_mem_isOpen {s : Set S2Riem} (hs : IsOpen s)
    {x : S2Riem} (hx : x ∈ s) :
    0 < riemannianVolume (𝓡 2) S2Riem s := by
  let u : Set S2Riem := s ∩ (chartAt E2 x).source
  have hu_open : IsOpen u := hs.inter (chartAt E2 x).open_source
  have hxu : x ∈ u := ⟨hx, mem_chart_source E2 x⟩
  have hu_sub : u ⊆ (chartAt E2 x).source := Set.inter_subset_right
  calc (0 : ℝ≥0∞)
      < chartRiemannianVolume (I := 𝓡 2) x u :=
        chartRiemannianVolume_pos_of_isOpen_subset_source x hu_open hu_sub ⟨x, hxu⟩
    _ = riemannianVolume (𝓡 2) S2Riem u := (riemannianVolume_apply_of_subset hu_sub).symm
    _ ≤ riemannianVolume (𝓡 2) S2Riem s := measure_mono Set.inter_subset_left

private theorem riemannianVolume_ballB₀_pos :
    0 < riemannianVolume (𝓡 2) S2Riem ballB₀ :=
  riemannianVolume_pos_of_mem_isOpen Metric.isOpen_ball (Metric.mem_ball_self (by positivity))

private theorem riemannianVolume_ballB₀_ne_top :
    riemannianVolume (𝓡 2) S2Riem ballB₀ ≠ ⊤ := by
  have hfin : IsFiniteMeasure (riemannianVolume (𝓡 2) S2Riem) :=
    isFiniteMeasure_iff_isFiniteMeasureOnCompacts_of_compactSpace.mpr inferInstance
  exact measure_ne_top (riemannianVolume (𝓡 2) S2Riem) ballB₀

private def Q₀ : Measure S2Riem :=
  (riemannianVolume (𝓡 2) S2Riem ballB₀)⁻¹ •
    (riemannianVolume (𝓡 2) S2Riem).restrict ballB₀

private local instance instIsProbabilityMeasure_Q₀ : IsProbabilityMeasure Q₀ where
  measure_univ := by
    rw [Q₀, smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul, ENNReal.inv_mul_cancel riemannianVolume_ballB₀_pos.ne'
        riemannianVolume_ballB₀_ne_top]

private theorem Q₀_absolutelyContinuous :
    Q₀ ≪ riemannianVolume (𝓡 2) S2Riem := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
  rw [Q₀, smul_apply, Measure.restrict_apply hs,
    measure_mono_null Set.inter_subset_left hvol, smul_zero]

private theorem ae_mem_ballB₀_Q₀ : ∀ᵐ x ∂Q₀, x ∈ ballB₀ := by
  have hB₀_meas : MeasurableSet ballB₀ := Metric.isOpen_ball.measurableSet
  rw [ae_iff]
  change Q₀ ballB₀ᶜ = 0
  rw [Q₀, smul_apply, Measure.restrict_apply hB₀_meas.compl]
  simp

private def symmE : E3 ≃ₗᵢ[ℝ] E3 :=
  { toFun := fun x ↦ WithLp.toLp 2 ![-(x 0), -(x 1), x 2]
    invFun := fun x ↦ WithLp.toLp 2 ![-(x 0), -(x 1), x 2]
    left_inv := fun x ↦ by
      ext i
      fin_cases i
      · change -(-(x 0)) = x 0; ring
      · change -(-(x 1)) = x 1; ring
      · rfl
    right_inv := fun x ↦ by
      ext i
      fin_cases i
      · change -(-(x 0)) = x 0; ring
      · change -(-(x 1)) = x 1; ring
      · rfl
    map_add' := fun x y ↦ by
      ext i
      fin_cases i
      · change -(x 0 + y 0) = -(x 0) + -(y 0); ring
      · change -(x 1 + y 1) = -(x 1) + -(y 1); ring
      · rfl
    map_smul' := fun c x ↦ by
      ext i
      fin_cases i
      · change -(c * x 0) = c * -(x 0); ring
      · change -(c * x 1) = c * -(x 1); ring
      · rfl
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      change (-(x 0)) ^ 2 + (-(x 1)) ^ 2 + (x 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
      ring }

private theorem symmE_apply (x : E3) (i : Fin 3) :
    symmE x i = ![-(x 0), -(x 1), x 2] i :=
  rfl

private def symmS : RiemannianIsometry (𝓡 2) (𝓡 2) S2Riem S2Riem :=
  s2Isom.trans ((symmE.unitSphereRiemannianIsometry).trans s2Isom.symm)

private theorem s2Isom_symmS (x : S2Riem) :
    (s2Isom (symmS x) : E3) = symmE (s2Isom x : E3) := by
  rw [symmS, RiemannianIsometry.trans_apply, RiemannianIsometry.trans_apply,
    s2Isom.apply_symm_apply, LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply]

private theorem symmS_north : symmS north = north := by
  refine s2Isom.injective (Subtype.ext ?_)
  change (s2Isom (symmS north) : E3) = (s2Isom north : E3)
  rw [s2Isom_symmS, s2Isom_north]
  ext i
  fin_cases i <;> simp [symmE_apply, north₀]

private theorem symmS_preimage_ballB₀ : symmS ⁻¹' ballB₀ = ballB₀ := by
  ext x
  have hiso : dist (symmS x) north = dist x north := by
    calc dist (symmS x) north
        = dist (symmS x) (symmS north) := by rw [symmS_north]
      _ = dist x north := (symmS : S2Riem ≃ᵢ S2Riem).dist_eq x north
  simp [ballB₀, Metric.mem_ball, hiso]

private theorem measurePreserving_symmS_Q₀ : MeasurePreserving symmS Q₀ Q₀ := by
  let symmMap : S2Riem → S2Riem := symmS
  have hm : Measurable symmMap := symmS.continuous.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  change (Q₀.map symmMap) s = Q₀ s
  rw [Measure.map_apply hm hs, Q₀, smul_apply, smul_apply,
    Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
  have hpre : symmMap ⁻¹' s ∩ ballB₀ = symmS ⁻¹' (s ∩ ballB₀) := by
    change symmS ⁻¹' s ∩ ballB₀ = symmS ⁻¹' (s ∩ ballB₀)
    rw [Set.preimage_inter, symmS_preimage_ballB₀]
  rw [hpre]
  congr 1
  exact symmS.measurePreserving_riemannianVolume.measure_preimage
    (hs.inter Metric.isOpen_ball.measurableSet).nullMeasurableSet

private theorem convexOn_arccos_sq :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ (Real.arccos t) ^ 2) := by
  let k : ℝ → ℝ := fun θ ↦ Real.sin θ - θ * Real.cos θ
  have hk_deriv : ∀ θ : ℝ, HasDerivAt k (θ * Real.sin θ) θ := fun θ ↦ by
    have h1 := Real.hasDerivAt_sin θ
    have h2 : HasDerivAt (fun x : ℝ ↦ x * Real.cos x)
        (1 * Real.cos θ + θ * -Real.sin θ) θ :=
      (hasDerivAt_id θ).mul (Real.hasDerivAt_cos θ)
    convert h1.sub h2 using 1
    ring
  have hk_mono : MonotoneOn k (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
      (fun θ _ ↦ (hk_deriv θ).differentiableAt.differentiableWithinAt) fun θ hθ ↦ ?_
    rw [interior_Icc] at hθ
    rw [(hk_deriv θ).deriv]
    exact mul_nonneg hθ.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le
      (by linarith [hθ.2, Real.pi_pos]))
  have hk_nonneg : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 ≤ k θ := fun θ hθ ↦ by
    have h0 : k 0 = 0 := by simp [k]
    rw [← h0]
    exact hk_mono ⟨le_rfl, by positivity⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1.le
  let h : ℝ → ℝ := fun θ ↦ θ / Real.sin θ
  have hh_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt h (k θ / Real.sin θ ^ 2) θ := fun θ hθ ↦ by
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hd : HasDerivAt (fun x : ℝ ↦ x / Real.sin x)
        ((1 * Real.sin θ - θ * Real.cos θ) / Real.sin θ ^ 2) θ :=
      (hasDerivAt_id θ).div (Real.hasDerivAt_sin θ) hsin_pos.ne'
    exact (show (1 * Real.sin θ - θ * Real.cos θ) / Real.sin θ ^ 2 =
      k θ / Real.sin θ ^ 2 by dsimp only [k]; ring) ▸ hd
  have hh_mono : MonotoneOn h (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) ?_ ?_ fun θ hθ ↦ ?_
    · intro θ hθ
      have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      exact (continuousAt_id.div Real.continuous_sin.continuousAt hsin_pos.ne').continuousWithinAt
    · intro θ hθ
      rw [interior_Ioo] at hθ
      exact (hh_deriv θ hθ).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at hθ
      rw [(hh_deriv θ hθ).deriv]
      exact div_nonneg (hk_nonneg θ hθ) (sq_nonneg _)
  let f : ℝ → ℝ := fun t ↦ (Real.arccos t) ^ 2
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    (Real.continuous_arccos.pow 2).continuousOn
  have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f (-2 * h (Real.arccos t)) t := fun t ht ↦ by
    have ht1 : t ≠ -1 := by linarith [ht.1]
    have ht2 : t ≠ 1 := ht.2.ne
    have hd := (Real.hasDerivAt_arccos ht1 ht2).pow 2
    convert hd using 1
    simp only [h, Real.sin_arccos, Nat.add_one_sub_one, pow_one]
    ring
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) hf_cont
    (fun t ht ↦ ?_) fun t₁ ht₁ t₂ ht₂ hle ↦ ?_
  · rw [interior_Icc] at ht
    exact (hf_deriv t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at ht₁ ht₂
    rw [(hf_deriv t₁ ht₁).deriv, (hf_deriv t₂ ht₂).deriv]
    have harc_mem : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
        Real.arccos t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := fun {t} ht ↦ by
      have ht_icc : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.le⟩
      have h1_icc : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have h0_icc : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hlt1 : Real.arccos 1 < Real.arccos t :=
        Real.strictAntiOn_arccos ht_icc h1_icc ht.2
      have hlt2 : Real.arccos t < Real.arccos 0 :=
        Real.strictAntiOn_arccos h0_icc ht_icc ht.1
      rw [Real.arccos_one] at hlt1
      rw [Real.arccos_zero] at hlt2
      exact ⟨hlt1, hlt2⟩
    have harc_le : Real.arccos t₂ ≤ Real.arccos t₁ :=
      Real.strictAntiOn_arccos.antitoneOn ⟨by linarith [ht₁.1], ht₁.2.le⟩
        ⟨by linarith [ht₂.1], ht₂.2.le⟩ hle
    have hh_le := hh_mono (harc_mem ht₂) (harc_mem ht₁) harc_le
    linarith

private theorem frechet_integral_north_lt_small {q : S2Riem} (hq_ne : q ≠ north)
    (hbig : dist q north < Real.pi / 6) :
    ∫ x, dist north x ^ 2 ∂Q₀ < ∫ x, dist q x ^ 2 ∂Q₀ := by
  set α : ℝ := dist q north
  have hα_pos : 0 < α := dist_pos.mpr hq_ne
  have hint_n : Integrable (fun x : S2Riem ↦ dist north x ^ 2) Q₀ :=
    ((continuous_const.dist continuous_id).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_q : Integrable (fun x : S2Riem ↦ dist q x ^ 2) Q₀ :=
    ((continuous_const.dist continuous_id).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let g : S2Riem → ℝ := fun x ↦ dist q x ^ 2 + dist q (symmS x) ^ 2 - 2 * dist north x ^ 2
  have hg_cont : Continuous g :=
    (((continuous_const.dist continuous_id).pow 2).add
      ((continuous_const.dist symmS.continuous).pow 2)).sub
      (((continuous_const.dist continuous_id).pow 2).const_mul 2)
  have hg_int : Integrable g Q₀ :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg_nonneg_on : ∀ x ∈ ballB₀, 0 ≤ g x := by
    intro x hx
    have hx_lt : dist north x < Real.pi / 24 := by
      rw [dist_comm]; exact Metric.mem_ball.mp hx
    have hsx : symmS x ∈ ballB₀ := by rwa [← symmS_preimage_ballB₀] at hx
    have hqx_lt : dist q x < Real.pi / 2 := by
      calc dist q x
          ≤ dist q north + dist north x := dist_triangle q north x
        _ < Real.pi / 6 + Real.pi / 24 := add_lt_add hbig hx_lt
        _ < Real.pi / 2 := by linarith [Real.pi_pos]
    have hqsx_lt : dist q (symmS x) < Real.pi / 2 := by
      have hsx_lt : dist north (symmS x) < Real.pi / 24 := by
        rw [dist_comm]; exact Metric.mem_ball.mp hsx
      calc dist q (symmS x)
          ≤ dist q north + dist north (symmS x) := dist_triangle q north (symmS x)
        _ < Real.pi / 6 + Real.pi / 24 := add_lt_add hbig hsx_lt
        _ < Real.pi / 2 := by linarith [Real.pi_pos]
    set t₁ : ℝ := ⟪(s2Isom q : E3), (s2Isom x : E3)⟫_ℝ
    set t₂ : ℝ := ⟪(s2Isom q : E3), (s2Isom (symmS x) : E3)⟫_ℝ
    have ht₁_cos : t₁ = Real.cos (dist q x) := by
      rw [dist_s2Riem_eq_arccos]
      have hmem : t₁ ∈ Set.Icc (-1 : ℝ) 1 := by
        have hcs := abs_real_inner_le_norm (s2Isom q : E3) (s2Isom x : E3)
        rw [mem_sphere_zero_iff_norm.mp (s2Isom q).2,
          mem_sphere_zero_iff_norm.mp (s2Isom x).2, mul_one] at hcs
        exact abs_le.mp hcs
      exact (Real.cos_arccos hmem.1 hmem.2).symm
    have ht₂_cos : t₂ = Real.cos (dist q (symmS x)) := by
      rw [dist_s2Riem_eq_arccos]
      have hmem : t₂ ∈ Set.Icc (-1 : ℝ) 1 := by
        have hcs := abs_real_inner_le_norm (s2Isom q : E3) (s2Isom (symmS x) : E3)
        rw [mem_sphere_zero_iff_norm.mp (s2Isom q).2,
          mem_sphere_zero_iff_norm.mp (s2Isom (symmS x)).2, mul_one] at hcs
        exact abs_le.mp hcs
      exact (Real.cos_arccos hmem.1 hmem.2).symm
    have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ht₁_cos ▸ Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [dist_nonneg (x := q) (y := x), Real.pi_pos], hqx_lt.le⟩,
        ht₁_cos ▸ Real.cos_le_one _⟩
    have ht₂_mem : t₂ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ht₂_cos ▸ Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [dist_nonneg (x := q) (y := symmS x), Real.pi_pos], hqsx_lt.le⟩,
        ht₂_cos ▸ Real.cos_le_one _⟩
    have hmid_eq : (1 / 2 : ℝ) * t₁ + (1 / 2 : ℝ) * t₂ =
        Real.cos α * Real.cos (dist north x) := by
      have hyq : Real.cos α = (s2Isom q : E3) 2 := by
        rw [show α = dist north q from dist_comm q north, dist_north_eq_arccos]
        exact Real.cos_arccos (coord_mem_Icc_neg_one_one q 2).1
          (coord_mem_Icc_neg_one_one q 2).2
      have hyx : Real.cos (dist north x) = (s2Isom x : E3) 2 := by
        rw [dist_north_eq_arccos]
        exact Real.cos_arccos (coord_mem_Icc_neg_one_one x 2).1
          (coord_mem_Icc_neg_one_one x 2).2
      have ht₁_sum : t₁ =
          (s2Isom q : E3) 0 * (s2Isom x : E3) 0 +
            (s2Isom q : E3) 1 * (s2Isom x : E3) 1 +
            (s2Isom q : E3) 2 * (s2Isom x : E3) 2 := by
        dsimp only [t₁]
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp only [RCLike.inner_apply, conj_trivial]
        ring
      have ht₂_sum : t₂ =
          (s2Isom q : E3) 0 * (-(s2Isom x : E3) 0) +
            (s2Isom q : E3) 1 * (-(s2Isom x : E3) 1) +
            (s2Isom q : E3) 2 * (s2Isom x : E3) 2 := by
        dsimp only [t₂]
        rw [s2Isom_symmS, PiLp.inner_apply, Fin.sum_univ_three]
        simp only [RCLike.inner_apply, conj_trivial, symmE_apply]
        have hm2 : (![-(s2Isom x : E3) 0, -(s2Isom x : E3) 1, (s2Isom x : E3) 2] :
            Fin 3 → ℝ) 2 = (s2Isom x : E3) 2 := rfl
        rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, hm2]
        ring
      rw [hyq, hyx, ht₁_sum, ht₂_sum]
      ring
    have hconv := convexOn_arccos_sq.2 ht₁_mem ht₂_mem
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    rw [hmid_eq] at hconv
    have hcos_α_nonneg : 0 ≤ Real.cos α :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [hα_pos, Real.pi_pos], by linarith [hbig, Real.pi_pos]⟩
    have hcos_x_nonneg : 0 ≤ Real.cos (dist north x) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [dist_nonneg (x := north) (y := x), Real.pi_pos],
          by linarith [hx_lt, Real.pi_pos]⟩
    have hprod_le : Real.cos α * Real.cos (dist north x) ≤ Real.cos (dist north x) := by
      simpa using mul_le_mul_of_nonneg_right (Real.cos_le_one α) hcos_x_nonneg
    have hprod_mem : Real.cos α * Real.cos (dist north x) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [mul_nonneg hcos_α_nonneg hcos_x_nonneg], hprod_le.trans (Real.cos_le_one _)⟩
    have hcos_x_mem : Real.cos (dist north x) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith, Real.cos_le_one _⟩
    have harc_le : dist north x ≤ Real.arccos (Real.cos α * Real.cos (dist north x)) := by
      have harc_x : Real.arccos (Real.cos (dist north x)) = dist north x :=
        Real.arccos_cos dist_nonneg (by linarith [hx_lt, Real.pi_pos])
      nth_rw 1 [← harc_x]
      exact Real.strictAntiOn_arccos.antitoneOn hprod_mem hcos_x_mem hprod_le
    have harc_sq_le : dist north x ^ 2 ≤
        (Real.arccos (Real.cos α * Real.cos (dist north x))) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg harc_le 2
    have hd₁ : Real.arccos t₁ = dist q x := (dist_s2Riem_eq_arccos q x).symm
    have hd₂ : Real.arccos t₂ = dist q (symmS x) := (dist_s2Riem_eq_arccos q (symmS x)).symm
    rw [hd₁, hd₂] at hconv
    dsimp only [g]
    linarith
  let U : Set S2Riem := ballB₀ ∩ {x : S2Riem | α ^ 2 < g x}
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const hg_cont)
  have hnorth_U : north ∈ U := by
    refine ⟨Metric.mem_ball_self (by positivity), ?_⟩
    have hgn : g north = 2 * α ^ 2 := by
      dsimp only [g, α]
      rw [symmS_north, dist_self]
      ring
    change α ^ 2 < g north
    rw [hgn]
    nlinarith [sq_pos_of_pos hα_pos]
  have hvol_U_pos : 0 < riemannianVolume (𝓡 2) S2Riem U :=
    riemannianVolume_pos_of_mem_isOpen hU_open hnorth_U
  have hQ₀_U_pos : 0 < Q₀.real U := by
    have hQ₀_U : 0 < Q₀ U := by
      rw [Q₀, smul_apply, Measure.restrict_apply hU_open.measurableSet,
        Set.inter_eq_left.mpr Set.inter_subset_left, smul_eq_mul]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr riemannianVolume_ballB₀_ne_top)
        hvol_U_pos.ne'
    exact ENNReal.toReal_pos hQ₀_U.ne' (measure_ne_top Q₀ U)
  have hind_int : Integrable (U.indicator fun _ : S2Riem ↦ α ^ 2) Q₀ :=
    (integrable_const _).indicator hU_open.measurableSet
  have hind_le : ∀ᵐ x ∂Q₀, (U.indicator fun _ : S2Riem ↦ α ^ 2) x ≤ g x := by
    filter_upwards [ae_mem_ballB₀_Q₀] with x hxB
    by_cases hxU : x ∈ U
    · rw [Set.indicator_of_mem hxU]
      exact hxU.2.le
    · rw [Set.indicator_of_notMem hxU]
      exact hg_nonneg_on x hxB
  have hg_pos : 0 < ∫ x, g x ∂Q₀ := by
    have h1 : 0 < α ^ 2 * Q₀.real U := mul_pos (sq_pos_of_pos hα_pos) hQ₀_U_pos
    have h2 : ∫ x, (U.indicator fun _ : S2Riem ↦ α ^ 2) x ∂Q₀ = α ^ 2 * Q₀.real U := by
      rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
    have h3 := integral_mono_ae hind_int hg_int hind_le
    linarith
  have hcomp_eq : ∫ x, dist q (symmS x) ^ 2 ∂Q₀ = ∫ x, dist q x ^ 2 ∂Q₀ :=
    measurePreserving_symmS_Q₀.integral_comp symmS.toHomeomorph.measurableEmbedding
      (fun x : S2Riem ↦ dist q x ^ 2)
  have hint_qs : Integrable (fun x : S2Riem ↦ dist q (symmS x) ^ 2) Q₀ :=
    ((continuous_const.dist symmS.continuous).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_sum : Integrable (fun x : S2Riem ↦ dist q x ^ 2 + dist q (symmS x) ^ 2) Q₀ :=
    hint_q.add hint_qs
  have hint_2n : Integrable (fun x : S2Riem ↦ 2 * dist north x ^ 2) Q₀ :=
    hint_n.const_mul 2
  have hg_eval : ∫ x, g x ∂Q₀ =
      2 * ∫ x, dist q x ^ 2 ∂Q₀ - 2 * ∫ x, dist north x ^ 2 ∂Q₀ := by
    change ∫ x, (dist q x ^ 2 + dist q (symmS x) ^ 2 - 2 * dist north x ^ 2) ∂Q₀ = _
    rw [integral_sub hint_sum hint_2n, integral_add hint_q hint_qs, integral_const_mul, hcomp_eq]
    ring
  linarith

private theorem frechetBarycenters_Q₀_eq_singleton :
    frechetBarycenters 2 Q₀ = {north} := by
  have hm : ∀ z : S2Riem, AEMeasurable (fun y ↦ edist z y) Q₀ := fun z ↦
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hfin : ∀ z : S2Riem, frechetRadius 2 Q₀ z ≠ ⊤ := fun z ↦ by
    have hpow : frechetRadius 2 Q₀ z ^ (2 : ℝ) = frechetPower 2 Q₀ z :=
      frechetRadius_rpow_eq_frechetPower (by norm_num) ENNReal.ofNat_ne_top (hm z)
    intro htop
    have h1 := congrArg (fun x : ℝ≥0∞ ↦ x ^ (2 : ℝ)) htop
    rw [hpow, ENNReal.top_rpow_of_pos (by norm_num)] at h1
    exact frechetPower_two_ne_top (Q := Q₀) z h1
  have hstrict : ∀ q : S2Riem, q ≠ north →
      ∫ x, dist north x ^ 2 ∂Q₀ < ∫ x, dist q x ^ 2 ∂Q₀ := by
    intro q hq_ne
    by_cases hbig : Real.pi / 6 ≤ dist q north
    · have hint_n : Integrable (fun x : S2Riem ↦ dist north x ^ 2) Q₀ :=
        ((continuous_const.dist continuous_id).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_q : Integrable (fun x : S2Riem ↦ dist q x ^ 2) Q₀ :=
        ((continuous_const.dist continuous_id).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hle_n : ∫ x, dist north x ^ 2 ∂Q₀ ≤ (Real.pi / 24) ^ 2 := by
        calc ∫ x, dist north x ^ 2 ∂Q₀
            ≤ ∫ _, (Real.pi / 24) ^ 2 ∂Q₀ := by
              refine integral_mono_ae hint_n (integrable_const _) ?_
              filter_upwards [ae_mem_ballB₀_Q₀] with x hx
              have hdx : dist north x ≤ Real.pi / 24 := by
                rw [dist_comm]; exact (Metric.mem_ball.mp hx).le
              exact pow_le_pow_left₀ dist_nonneg hdx 2
          _ = (Real.pi / 24) ^ 2 := by simp
      have hge_q : (Real.pi / 8) ^ 2 ≤ ∫ x, dist q x ^ 2 ∂Q₀ := by
        calc (Real.pi / 8) ^ 2
            = ∫ _, (Real.pi / 8) ^ 2 ∂Q₀ := by simp
          _ ≤ ∫ x, dist q x ^ 2 ∂Q₀ := by
              refine integral_mono_ae (integrable_const _) hint_q ?_
              filter_upwards [ae_mem_ballB₀_Q₀] with x hx
              have hdx : dist x north < Real.pi / 24 := Metric.mem_ball.mp hx
              have hqx : Real.pi / 8 ≤ dist q x := by
                have htri : dist q north ≤ dist q x + dist x north := dist_triangle q x north
                linarith
              exact pow_le_pow_left₀ (by positivity) hqx 2
      have hsq_lt : (Real.pi / 24) ^ 2 < (Real.pi / 8) ^ 2 := by nlinarith [Real.pi_pos]
      linarith
    · push Not at hbig
      exact frechet_integral_north_lt_small hq_ne hbig
  have hpow_strict : ∀ q : S2Riem, q ≠ north →
      frechetPower 2 Q₀ north < frechetPower 2 Q₀ q := by
    intro q hq
    have hlt := hstrict q hq
    rw [← frechetPower_two_toReal_eq_integral_dist_sq north,
      ← frechetPower_two_toReal_eq_integral_dist_sq q] at hlt
    have hne_n := frechetPower_two_ne_top (Q := Q₀) north
    have hne_q := frechetPower_two_ne_top (Q := Q₀) q
    exact (ENNReal.toReal_lt_toReal hne_n hne_q).mp hlt
  have hnorth_bar : IsFrechetBarycenter 2 Q₀ north := by
    rw [isFrechetBarycenter_iff_forall_frechetPower_le (by norm_num) ENNReal.ofNat_ne_top hm]
    refine ⟨hfin north, fun z ↦ ?_⟩
    rcases eq_or_ne z north with rfl | hne
    · exact le_rfl
    · exact (hpow_strict z hne).le
  ext q
  rw [mem_frechetBarycenters, Set.mem_singleton_iff]
  constructor
  · intro hq
    by_contra hne
    rw [isFrechetBarycenter_iff_forall_frechetPower_le (by norm_num) ENNReal.ofNat_ne_top hm] at hq
    exact absurd (hq.2 north) (not_le_of_gt (hpow_strict q hne))
  · rintro rfl
    exact hnorth_bar

/-! ### 4. Rotated Paired Process `(X k, Y k)` and Empirical Strong Consistency -/

private def rotE (θ : ℝ) : E3 ≃ₗᵢ[ℝ] E3 :=
  { toFun := fun x ↦ WithLp.toLp 2
      ![Real.cos θ * x 0 + Real.sin θ * x 2, x 1, -Real.sin θ * x 0 + Real.cos θ * x 2]
    invFun := fun x ↦ WithLp.toLp 2
      ![Real.cos (-θ) * x 0 + Real.sin (-θ) * x 2, x 1,
        -Real.sin (-θ) * x 0 + Real.cos (-θ) * x 2]
    left_inv := fun x ↦ by
      ext i
      fin_cases i
      · change Real.cos (-θ) * (Real.cos θ * x 0 + Real.sin θ * x 2) +
            Real.sin (-θ) * (-Real.sin θ * x 0 + Real.cos θ * x 2) = x 0
        rw [Real.cos_neg, Real.sin_neg]
        linear_combination (x 0) * Real.cos_sq_add_sin_sq θ
      · rfl
      · change -Real.sin (-θ) * (Real.cos θ * x 0 + Real.sin θ * x 2) +
            Real.cos (-θ) * (-Real.sin θ * x 0 + Real.cos θ * x 2) = x 2
        rw [Real.cos_neg, Real.sin_neg]
        linear_combination (x 2) * Real.cos_sq_add_sin_sq θ
    right_inv := fun x ↦ by
      ext i
      fin_cases i
      · change Real.cos θ * (Real.cos (-θ) * x 0 + Real.sin (-θ) * x 2) +
            Real.sin θ * (-Real.sin (-θ) * x 0 + Real.cos (-θ) * x 2) = x 0
        rw [Real.cos_neg, Real.sin_neg]
        linear_combination (x 0) * Real.cos_sq_add_sin_sq θ
      · rfl
      · change -Real.sin θ * (Real.cos (-θ) * x 0 + Real.sin (-θ) * x 2) +
            Real.cos θ * (-Real.sin (-θ) * x 0 + Real.cos (-θ) * x 2) = x 2
        rw [Real.cos_neg, Real.sin_neg]
        linear_combination (x 2) * Real.cos_sq_add_sin_sq θ
    map_add' := fun x y ↦ by
      ext i
      fin_cases i
      · change Real.cos θ * (x 0 + y 0) + Real.sin θ * (x 2 + y 2) =
            (Real.cos θ * x 0 + Real.sin θ * x 2) + (Real.cos θ * y 0 + Real.sin θ * y 2)
        ring
      · rfl
      · change -Real.sin θ * (x 0 + y 0) + Real.cos θ * (x 2 + y 2) =
            (-Real.sin θ * x 0 + Real.cos θ * x 2) + (-Real.sin θ * y 0 + Real.cos θ * y 2)
        ring
    map_smul' := fun c x ↦ by
      ext i
      fin_cases i
      · change Real.cos θ * (c * x 0) + Real.sin θ * (c * x 2) =
            c * (Real.cos θ * x 0 + Real.sin θ * x 2)
        ring
      · rfl
      · change -Real.sin θ * (c * x 0) + Real.cos θ * (c * x 2) =
            c * (-Real.sin θ * x 0 + Real.cos θ * x 2)
        ring
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      change (Real.cos θ * x 0 + Real.sin θ * x 2) ^ 2 + (x 1) ^ 2 +
          (-Real.sin θ * x 0 + Real.cos θ * x 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
      linear_combination (x 0 ^ 2 + x 2 ^ 2) * Real.cos_sq_add_sin_sq θ }

private theorem rotE_apply (θ : ℝ) (x : E3) (i : Fin 3) :
    rotE θ x i =
      ![Real.cos θ * x 0 + Real.sin θ * x 2, x 1, -Real.sin θ * x 0 + Real.cos θ * x 2] i :=
  rfl

private def rotS (θ : ℝ) : RiemannianIsometry (𝓡 2) (𝓡 2) S2Riem S2Riem :=
  s2Isom.trans (((rotE θ).unitSphereRiemannianIsometry).trans s2Isom.symm)

private theorem s2Isom_rotS (θ : ℝ) (x : S2Riem) :
    (s2Isom (rotS θ x) : E3) = rotE θ (s2Isom x : E3) := by
  rw [rotS, RiemannianIsometry.trans_apply, RiemannianIsometry.trans_apply,
    s2Isom.apply_symm_apply, LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply]

private theorem rotS_zero (x : S2Riem) : rotS 0 x = x := by
  refine s2Isom.injective (Subtype.ext ?_)
  change (s2Isom (rotS 0 x) : E3) = (s2Isom x : E3)
  rw [s2Isom_rotS]
  ext i
  fin_cases i
  · simp [rotE_apply]
  · simp [rotE_apply]
  · simp [rotE_apply]

private theorem dist_rotS_north (s t : ℝ) (hst : |s - t| ≤ Real.pi) :
    dist (rotS s north) (rotS t north) = |s - t| := by
  rw [dist_s2Riem_eq_arccos, s2Isom_rotS, s2Isom_rotS, s2Isom_north]
  have hcoord : ∀ α : ℝ,
      rotE α (north₀ : E3) 0 = Real.sin α ∧
      rotE α (north₀ : E3) 1 = 0 ∧
      rotE α (north₀ : E3) 2 = Real.cos α := fun α ↦ by
    have hn0 : (north₀ : E3) 0 = 0 := by simp [north₀]
    have hn1 : (north₀ : E3) 1 = 0 := by simp [north₀]
    have hn2 : (north₀ : E3) 2 = 1 := by simp [north₀]
    refine ⟨?_, ?_, ?_⟩
    · change Real.cos α * (north₀ : E3) 0 + Real.sin α * (north₀ : E3) 2 = Real.sin α
      rw [hn0, hn2]; ring
    · change (north₀ : E3) 1 = 0
      exact hn1
    · change -Real.sin α * (north₀ : E3) 0 + Real.cos α * (north₀ : E3) 2 = Real.cos α
      rw [hn0, hn2]; ring
  have hinner :
      ⟪rotE s (north₀ : E3), rotE t (north₀ : E3)⟫_ℝ = Real.cos (s - t) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [(hcoord s).1, (hcoord s).2.1, (hcoord s).2.2,
      (hcoord t).1, (hcoord t).2.1, (hcoord t).2.2, Real.cos_sub]
    ring
  rw [hinner, ← Real.cos_abs (s - t), Real.arccos_cos (abs_nonneg _) hst]

private def θ₀ : ℝ := Real.pi / 12

private theorem θ₀_pos : 0 < θ₀ := by dsimp [θ₀]; positivity

private theorem θ₀_le_pi : θ₀ ≤ Real.pi := by dsimp [θ₀]; linarith [Real.pi_pos]

private def rotMean : S2Riem := rotS θ₀ north

private def midPt : S2Riem := rotS (Real.pi / 24) north

private theorem dist_north_rotMean : dist north rotMean = θ₀ := by
  have hd := dist_rotS_north 0 θ₀ (by
    rw [zero_sub, abs_neg, abs_of_pos θ₀_pos]
    exact θ₀_le_pi)
  rwa [rotS_zero, zero_sub, abs_neg, abs_of_pos θ₀_pos] at hd

private theorem north_ne_rotMean : north ≠ rotMean := by
  intro heq
  have h0 : dist north rotMean = 0 := by rw [← heq, dist_self]
  linarith [dist_north_rotMean, θ₀_pos]

private theorem rotMean_mem_capC : rotMean ∈ capC := by
  rw [capC, Metric.mem_ball, dist_comm, dist_north_rotMean, θ₀]
  linarith [Real.pi_pos]

private theorem geodesicMidpoint_north_rotMean_eq :
    geodesicMidpoint (𝓡 2) S2Riem north rotMean = midPt := by
  let γ : ℝ → S2Riem := fun t ↦ rotS (t * θ₀) north
  have hγ : IsGeodesicSegment γ north rotMean :=
    { source := by dsimp [γ]; rw [zero_mul, rotS_zero]
      target := by dsimp [γ]; rw [one_mul, rotMean]
      dist_eq := fun s hs t ht ↦ by
        have hst : |s * θ₀ - t * θ₀| ≤ Real.pi := by
          rw [← sub_mul, abs_mul, abs_of_pos θ₀_pos]
          have habs : |s - t| ≤ 1 := abs_sub_le_iff.mpr
            ⟨by linarith [hs.2, ht.1], by linarith [ht.2, hs.1]⟩
          nlinarith [θ₀_pos, θ₀_le_pi]
        rw [dist_rotS_north (s * θ₀) (t * θ₀) hst, ← sub_mul, abs_mul,
          abs_of_pos θ₀_pos, dist_north_rotMean] }
  have heq := isGeodesicallyConvexOpen_capC.apply_eq_geodesicPoint
    (Metric.mem_ball_self (by positivity : 0 < Real.pi / 3)) rotMean_mem_capC hγ
    (t := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  rw [geodesicPoint_def, ← geodesicMidpoint_def] at heq
  have hhalf : γ (1 / 2 : ℝ) = midPt := by
    dsimp [γ, midPt, θ₀]
    ring_nf
  exact heq.symm.trans hhalf

private theorem dist_midPt_north : dist midPt north = Real.pi / 24 := by
  have h24_pos : (0 : ℝ) < Real.pi / 24 := by positivity
  have h := dist_rotS_north (Real.pi / 24) 0
    (by rw [sub_zero, abs_of_pos h24_pos]; linarith [Real.pi_pos])
  rwa [rotS_zero, sub_zero, abs_of_pos h24_pos] at h

private theorem dist_midPt_rotMean : dist midPt rotMean = Real.pi / 24 := by
  have h24_pos : (0 : ℝ) < Real.pi / 24 := by positivity
  have hdiff : Real.pi / 24 - θ₀ = -(Real.pi / 24) := by dsimp [θ₀]; ring
  have h := dist_rotS_north (Real.pi / 24) θ₀
    (by rw [hdiff, abs_neg, abs_of_pos h24_pos]; linarith [Real.pi_pos])
  rwa [hdiff, abs_neg, abs_of_pos h24_pos] at h

private theorem frechetBarycenters_map_isometryEquiv
    (e : S2Riem ≃ᵢ S2Riem) (hm : Measurable e) :
    frechetBarycenters 2 (Q₀.map e) = e '' frechetBarycenters 2 Q₀ := by
  have hpow : ∀ z : S2Riem, frechetPower 2 (Q₀.map e) (e z) = frechetPower 2 Q₀ z := fun z ↦ by
    rw [frechetPower_def, frechetPower_def, ENNReal.toReal_ofNat,
      lintegral_map (f := fun y : S2Riem ↦ edist (e z) y ^ (2 : ℝ))
        ((continuous_const.edist continuous_id).measurable.pow_const _) hm]
    refine lintegral_congr fun x ↦ ?_
    rw [e.edist_eq z x]
  have hrad : ∀ z : S2Riem, frechetRadius 2 (Q₀.map e) (e z) = frechetRadius 2 Q₀ z := fun z ↦ by
    rw [frechetRadius_def, frechetRadius_def]
    have heq : (fun y ↦ edist (e z) y) ∘ e = fun x ↦ edist z x := funext fun x ↦ e.edist_eq z x
    rw [← heq]
    have hsm : AEStronglyMeasurable (fun y ↦ edist (e z) y) (Q₀.map e) :=
      (continuous_const.edist continuous_id).measurable.aestronglyMeasurable
    exact eLpNorm_map_measure hsm hm.aemeasurable
  have hiff : ∀ q : S2Riem,
      IsFrechetBarycenter 2 (Q₀.map e) (e q) ↔ IsFrechetBarycenter 2 Q₀ q := fun q ↦ by
    have hm1 : ∀ z : S2Riem, AEMeasurable (fun y ↦ edist z y) (Q₀.map e) := fun z ↦
      (continuous_const.edist continuous_id).measurable.aemeasurable
    have hm0 : ∀ z : S2Riem, AEMeasurable (fun y ↦ edist z y) Q₀ := fun z ↦
      (continuous_const.edist continuous_id).measurable.aemeasurable
    rw [isFrechetBarycenter_iff_forall_frechetPower_le (by norm_num) ENNReal.ofNat_ne_top hm1,
      isFrechetBarycenter_iff_forall_frechetPower_le (by norm_num) ENNReal.ofNat_ne_top hm0,
      hrad q]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro h z
      simpa only [hpow q, hpow z] using h (e z)
    · intro h w
      obtain ⟨z, rfl⟩ := e.surjective w
      simpa only [hpow q, hpow z] using h z
  ext y
  rw [Set.mem_image]
  constructor
  · intro hy
    obtain ⟨q, rfl⟩ := e.surjective y
    exact ⟨q, mem_frechetBarycenters.mpr ((hiff q).mp (mem_frechetBarycenters.mp hy)), rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact mem_frechetBarycenters.mpr ((hiff q).mpr (mem_frechetBarycenters.mp hq))

private theorem exists_isFrechetBarycenter_empiricalMeasure (x : ℕ → S2Riem) (n : ℕ) :
    ∃ c : S2Riem, IsFrechetBarycenter 2 (empiricalMeasure x n : Measure S2Riem) c := by
  have hm : AEMeasurable (fun y : S2Riem ↦ edist north y)
      (empiricalMeasure x n : Measure S2Riem) :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hfin : frechetRadius 2 (empiricalMeasure x n : Measure S2Riem) north ≠ ⊤ := by
    intro htop
    have hpow := frechetRadius_rpow_eq_frechetPower (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top hm
    rw [ENNReal.toReal_ofNat] at hpow
    have h1 := congrArg (fun z : ℝ≥0∞ ↦ z ^ (2 : ℝ)) htop
    rw [hpow, ENNReal.top_rpow_of_pos (by norm_num)] at h1
    exact frechetPower_two_ne_top (Q := (empiricalMeasure x n : Measure S2Riem)) north h1
  exact exists_isFrechetBarycenter (by norm_num) _ hfin

private def s2P : Measure (ℕ → S2Riem) :=
  Measure.infinitePi (fun _ : ℕ ↦ Q₀)

private local instance instIsProbabilityMeasure_s2P : IsProbabilityMeasure s2P := by
  unfold s2P
  infer_instance

private def s2X (k : ℕ) (a : ℕ → S2Riem) : S2Riem := a k

private def s2Y (k : ℕ) (a : ℕ → S2Riem) : S2Riem := rotS θ₀ (a k)

private def s2MuHat (n : ℕ) (a : ℕ → S2Riem) : S2Riem :=
  Classical.choose (exists_isFrechetBarycenter_empiricalMeasure (fun i ↦ s2X i a) n)

private def s2NuHat (n : ℕ) (a : ℕ → S2Riem) : S2Riem :=
  Classical.choose (exists_isFrechetBarycenter_empiricalMeasure (fun i ↦ s2Y i a) n)

private theorem s2Paired_props :
    (∀ k, Measurable (s2X k)) ∧ (∀ k, Measurable (s2Y k)) ∧
    s2P.map (s2X 0) = Q₀ ∧ s2P.map (s2Y 0) = Q₀.map (rotS θ₀) ∧
    iIndepFun (fun k a ↦ (s2X k a, s2Y k a)) s2P ∧
    (∀ k, IdentDistrib (fun a ↦ (s2X k a, s2Y k a)) (fun a ↦ (s2X 0 a, s2Y 0 a)) s2P s2P) ∧
    HasRiemannianDensity (𝓡 2) S2Riem s2P (s2X 0) ∧
    HasRiemannianDensity (𝓡 2) S2Riem s2P (s2Y 0) ∧
    frechetBarycenters 2 (s2P.map (s2X 0)) = {north} ∧
    frechetBarycenters 2 (s2P.map (s2Y 0)) = {rotMean} ∧
    IsCompactlySupportedInBall (𝓡 2) S2Riem s2P (s2X 0) midPt (Real.pi / 6) ∧
    IsCompactlySupportedInBall (𝓡 2) S2Riem s2P (s2Y 0) midPt (Real.pi / 6) := by
  have hX_meas : ∀ k : ℕ, Measurable (s2X k) := fun k ↦ measurable_pi_apply k
  have hY_meas : ∀ k : ℕ, Measurable (s2Y k) := fun k ↦
    (rotS θ₀).continuous.measurable.comp (hX_meas k)
  let rotMap : S2Riem → S2Riem := rotS θ₀
  have hrot_meas : Measurable rotMap := (rotS θ₀).continuous.measurable
  have hmap_X0 : s2P.map (s2X 0) = Q₀ := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ Q₀) 0
  have hmap_Y0 : s2P.map (s2Y 0) = Q₀.map rotMap := by
    change s2P.map (rotMap ∘ s2X 0) = Q₀.map rotMap
    rw [← Measure.map_map hrot_meas (hX_meas 0), hmap_X0]
  let pairMap : S2Riem → S2Riem × S2Riem := fun x ↦ (x, rotS θ₀ x)
  have hpair_meas : Measurable pairMap := measurable_id.prodMk (rotS θ₀).continuous.measurable
  have hindep_pair : iIndepFun (fun k a ↦ (s2X k a, s2Y k a)) s2P :=
    (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q₀)).comp (fun _ ↦ pairMap) (fun _ ↦ hpair_meas)
  have hident_pair :
      ∀ k : ℕ, IdentDistrib (fun a ↦ (s2X k a, s2Y k a)) (fun a ↦ (s2X 0 a, s2Y 0 a)) s2P s2P :=
    fun k ↦ (Measure.identDistrib_eval_infinitePi Q₀ k 0).comp hpair_meas
  have hdensX : HasRiemannianDensity (𝓡 2) S2Riem s2P (s2X 0) :=
    (hasRiemannianDensity_iff s2P (s2X 0)).mpr (hmap_X0 ▸ Q₀_absolutelyContinuous)
  have hdensY : HasRiemannianDensity (𝓡 2) S2Riem s2P (s2Y 0) := by
    rw [hasRiemannianDensity_iff, hmap_Y0, ← (rotS θ₀).measurePreserving_riemannianVolume.map_eq]
    exact Q₀_absolutelyContinuous.map hrot_meas
  have hbarX : frechetBarycenters 2 (s2P.map (s2X 0)) = {north} :=
    hmap_X0 ▸ frechetBarycenters_Q₀_eq_singleton
  have hbarY : frechetBarycenters 2 (s2P.map (s2Y 0)) = {rotMean} := by
    rw [hmap_Y0]
    have h1 := frechetBarycenters_map_isometryEquiv (rotS θ₀ : S2Riem ≃ᵢ S2Riem) hrot_meas
    change frechetBarycenters 2 (Q₀.map rotMap) = rotMap '' frechetBarycenters 2 Q₀ at h1
    rw [h1, frechetBarycenters_Q₀_eq_singleton, Set.image_singleton]
    rfl
  have hX0_ae_ball : ∀ᵐ a ∂s2P, s2X 0 a ∈ ballB₀ :=
    (ae_map_iff (hX_meas 0).aemeasurable Metric.isOpen_ball.measurableSet).mp
      (hmap_X0.symm ▸ ae_mem_ballB₀_Q₀)
  have hlt_inj : ENNReal.ofReal (Real.pi / 6) < injectivityRadiusAt (𝓡 2) S2Riem midPt :=
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by linarith [Real.pi_pos])).trans_le (pi_le_injectivityRadiusAt_s2Riem midPt)
  have hsuppX : IsCompactlySupportedInBall (𝓡 2) S2Riem s2P (s2X 0) midPt (Real.pi / 6) := by
    refine isCompactlySupportedInBall_iff.mpr ⟨by positivity, hlt_inj, ?_⟩
    filter_upwards [hX0_ae_ball] with a ha
    rw [Metric.mem_ball]
    have ha' : dist (s2X 0 a) north < Real.pi / 24 := Metric.mem_ball.mp ha
    have htri := dist_triangle (s2X 0 a) north midPt
    rw [dist_comm north midPt, dist_midPt_north] at htri
    linarith [Real.pi_pos]
  have hsuppY : IsCompactlySupportedInBall (𝓡 2) S2Riem s2P (s2Y 0) midPt (Real.pi / 6) := by
    refine isCompactlySupportedInBall_iff.mpr ⟨by positivity, hlt_inj, ?_⟩
    filter_upwards [hX0_ae_ball] with a ha
    rw [Metric.mem_ball]
    have ha' : dist (s2X 0 a) north < Real.pi / 24 := Metric.mem_ball.mp ha
    have hdist_rot : dist (s2Y 0 a) rotMean = dist (s2X 0 a) north :=
      (rotS θ₀ : S2Riem ≃ᵢ S2Riem).dist_eq (s2X 0 a) north
    have htri := dist_triangle (s2Y 0 a) rotMean midPt
    rw [hdist_rot, dist_comm rotMean midPt, dist_midPt_rotMean] at htri
    linarith [Real.pi_pos]
  exact ⟨hX_meas, hY_meas, hmap_X0, hmap_Y0, hindep_pair, hident_pair, hdensX, hdensY,
    hbarX, hbarY, hsuppX, hsuppY⟩

/-- **Curved `2`-sphere non-vacuity witness matching Section 5.1 of `arXiv:2410.06164v1`**.
Constructs the unit round `2`-sphere `S²` (`2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))`) with
constant positive sectional curvature `1`, the geodesically convex open spherical cap
`B(north, π / 3)`, the uniform probability law on `B(north, π / 24)` and its `(0, 2)`-plane
i.i.d. paired process `(X k, Y k)` having Riemannian volume densities, distinct unique global
quadratic Fréchet barycenters `μ ≠ ν`, geodesic midpoint `m = geodesicMidpoint (𝓡 2) M μ ν ∈ C`,
compact support inside `Metric.ball m (π / 6)`, positive self-covariances, correlation in `[-1, 1]`,
empirical Fréchet barycenter sequences `μHat, νHat`, and almost-sure strong consistency of
`geodesicMidpoint`, `sampleRcov`, and `sampleRcorr`. -/
theorem exists_curvedSphere_riemannianCovariance_witness :
    2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M)
        (_ : IsManifold (𝓡 2) ∞ M) (_ : MeasurableSpace M) (_ : BorelSpace M)
        (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : CompleteSpace M)
        (_ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x))
        (_ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
          (fun x : M ↦ TangentSpace (𝓡 2) x))
        (_ : IsRiemannianManifold (𝓡 2) M)
        (C : Set M)
        (α : Type) (_ : MeasurableSpace α) (P : Measure α) (_ : IsProbabilityMeasure P)
        (X Y : ℕ → α → M) (μ ν : M) (μHat νHat : ℕ → α → M),
        (leviCivitaConnection (𝓡 2) M).HasConstantSectionalCurvature
          (isMetricCompatible_leviCivitaConnection (𝓡 2)) 1 ∧
        IsGeodesicallyConvexOpen (𝓡 2) M C ∧
        iIndepFun (fun k a ↦ (X k a, Y k a)) P ∧
        (∀ k : ℕ, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P) ∧
        HasRiemannianDensity (𝓡 2) M P (X 0) ∧
        HasRiemannianDensity (𝓡 2) M P (Y 0) ∧
        μ ∈ C ∧ ν ∈ C ∧ μ ≠ ν ∧
        frechetBarycenters 2 (P.map (X 0)) = {μ} ∧
        frechetBarycenters 2 (P.map (Y 0)) = {ν} ∧
        geodesicMidpoint (𝓡 2) M μ ν ∈ C ∧
        IsCompactlySupportedInBall (𝓡 2) M P (X 0) (geodesicMidpoint (𝓡 2) M μ ν)
          (Real.pi / 6) ∧
        IsCompactlySupportedInBall (𝓡 2) M P (Y 0) (geodesicMidpoint (𝓡 2) M μ ν)
          (Real.pi / 6) ∧
        0 < rcov (𝓡 2) M P (X 0) (X 0) (geodesicMidpoint (𝓡 2) M μ ν) ∧
        0 < rcov (𝓡 2) M P (Y 0) (Y 0) (geodesicMidpoint (𝓡 2) M μ ν) ∧
        rcorr (𝓡 2) M P (X 0) (Y 0) (geodesicMidpoint (𝓡 2) M μ ν) ∈ Set.Icc (-1 : ℝ) 1 ∧
        (∀ n a,
          IsFrechetBarycenter 2 (empiricalMeasure (fun i ↦ X i a) n : Measure M) (μHat n a) ∧
          IsFrechetBarycenter 2 (empiricalMeasure (fun i ↦ Y i a) n : Measure M) (νHat n a)) ∧
        (∀ᵐ a ∂P, Tendsto (fun n ↦ μHat n a) atTop (𝓝 μ)) ∧
        (∀ᵐ a ∂P, Tendsto (fun n ↦ νHat n a) atTop (𝓝 ν)) ∧
        (∀ᵐ a ∂P, Tendsto (fun n ↦ geodesicMidpoint (𝓡 2) M (μHat n a) (νHat n a))
          atTop (𝓝 (geodesicMidpoint (𝓡 2) M μ ν))) ∧
        (∀ᵐ a ∂P,
          Tendsto
            (fun n ↦ sampleRcov (𝓡 2) M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
              (geodesicMidpoint (𝓡 2) M (μHat n a) (νHat n a)))
            atTop (𝓝 (rcov (𝓡 2) M P (X 0) (Y 0) (geodesicMidpoint (𝓡 2) M μ ν)))) ∧
        (∀ᵐ a ∂P,
          Tendsto
            (fun n ↦ sampleRcorr (𝓡 2) M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
              (geodesicMidpoint (𝓡 2) M (μHat n a) (νHat n a)))
            atTop (𝓝 (rcorr (𝓡 2) M P (X 0) (Y 0) (geodesicMidpoint (𝓡 2) M μ ν)))) := by
  refine ⟨by rw [finrank_euclideanSpace_fin], ?_⟩
  obtain ⟨hX_meas, hY_meas, _, _, hindep_pair, hident_pair, hdensX, hdensY,
    hbarX, hbarY, hsuppX₀, hsuppY₀⟩ := s2Paired_props
  have hmid_mem : geodesicMidpoint (𝓡 2) S2Riem north rotMean ∈ capC := by
    rw [geodesicMidpoint_north_rotMean_eq, capC, Metric.mem_ball, dist_midPt_north]
    linarith [Real.pi_pos]
  have hsuppX : IsCompactlySupportedInBall (𝓡 2) S2Riem s2P (s2X 0)
      (geodesicMidpoint (𝓡 2) S2Riem north rotMean) (Real.pi / 6) :=
    geodesicMidpoint_north_rotMean_eq.symm ▸ hsuppX₀
  have hsuppY : IsCompactlySupportedInBall (𝓡 2) S2Riem s2P (s2Y 0)
      (geodesicMidpoint (𝓡 2) S2Riem north rotMean) (Real.pi / 6) :=
    geodesicMidpoint_north_rotMean_eq.symm ▸ hsuppY₀
  have hdomX := hsuppX.mem_selfComparisonDomain (hX_meas 0).aemeasurable
  have hdomY := hsuppY.mem_selfComparisonDomain (hY_meas 0).aemeasurable
  have hdomXY := mem_comparisonDomain_of_isCompactlySupportedInBall hsuppX (hX_meas 0).aemeasurable
    hsuppY (hY_meas 0).aemeasurable
  have hdim_pos : 0 < Module.finrank ℝ E2 := by rw [finrank_euclideanSpace_fin]; norm_num
  have hposX := rcov_self_pos_of_hasRiemannianDensity hdim_pos hdensX hdomX (hX_meas 0).aemeasurable
  have hposY := rcov_self_pos_of_hasRiemannianDensity hdim_pos hdensY hdomY (hY_meas 0).aemeasurable
  have hcorr_mem := rcorr_mem_Icc hdomXY (hX_meas 0).aemeasurable (hY_meas 0).aemeasurable
  have hhat_bar : ∀ n a,
      IsFrechetBarycenter 2 (empiricalMeasure (fun i ↦ s2X i a) n : Measure S2Riem) (s2MuHat n a) ∧
      IsFrechetBarycenter 2 (empiricalMeasure (fun i ↦ s2Y i a) n : Measure S2Riem)
        (s2NuHat n a) := fun n a ↦
    ⟨Classical.choose_spec (exists_isFrechetBarycenter_empiricalMeasure (fun i ↦ s2X i a) n),
     Classical.choose_spec (exists_isFrechetBarycenter_empiricalMeasure (fun i ↦ s2Y i a) n)⟩
  have hμHat_ae : ∀ᵐ a ∂s2P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun i ↦ s2X i a) n : Measure S2Riem) (s2MuHat n a) :=
    Filter.Eventually.of_forall fun a ↦ Filter.Eventually.of_forall fun n ↦ (hhat_bar n a).1
  have hνHat_ae : ∀ᵐ a ∂s2P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun i ↦ s2Y i a) n : Measure S2Riem) (s2NuHat n a) :=
    Filter.Eventually.of_forall fun a ↦ Filter.Eventually.of_forall fun n ↦ (hhat_bar n a).2
  have hn_mem : north ∈ capC := Metric.mem_ball_self (by positivity : 0 < Real.pi / 3)
  obtain ⟨hμ_tend, hν_tend⟩ := ae_tendsto_empiricalFrechetBarycenter_pair
    hindep_pair hident_pair hX_meas hY_meas hbarX hbarY hμHat_ae hνHat_ae
  have hmid_tend := (ae_eventually_mem_and_tendsto_geodesicMidpoint_sampleFrechetMeans
    isGeodesicallyConvexOpen_capC hn_mem rotMean_mem_capC hindep_pair hident_pair hX_meas hY_meas
    hbarX hbarY hμHat_ae hνHat_ae).mono fun _ h ↦ h.2
  have hrcov_tend := ae_tendsto_sampleRcov_sampleMidpoint
    isGeodesicallyConvexOpen_capC hn_mem rotMean_mem_capC hindep_pair hident_pair hX_meas hY_meas
    hbarX hbarY hsuppX hsuppY hμHat_ae hνHat_ae
  have hrcorr_tend := ae_tendsto_sampleRcorr_sampleMidpoint_of_hasRiemannianDensity hdim_pos
    isGeodesicallyConvexOpen_capC hn_mem rotMean_mem_capC hindep_pair hident_pair hX_meas hY_meas
    hbarX hbarY hsuppX hsuppY hdensX hdensY hμHat_ae hνHat_ae
  exact ⟨S2Riem, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    capC, ℕ → S2Riem, inferInstance, s2P, inferInstance, s2X, s2Y, north, rotMean, s2MuHat, s2NuHat,
    hasConstantSectionalCurvature_s2Riem, isGeodesicallyConvexOpen_capC, hindep_pair, hident_pair,
    hdensX, hdensY, hn_mem, rotMean_mem_capC,
    north_ne_rotMean, hbarX, hbarY, hmid_mem, hsuppX, hsuppY, hposX, hposY, hcorr_mem, hhat_bar,
    hμ_tend, hν_tend, hmid_tend, hrcov_tend, hrcorr_tend⟩

/-! ### 5. Uniform $\mathbb{S}^2$ Full-Manifold Fréchet Mean Set & Variance-Weighted Witness -/

private def householderFun (w x : E3) : E3 :=
  x - ((2 / ‖w‖ ^ 2) * ⟪w, x⟫_ℝ) • w

private theorem householderFun_involutive {w : E3} (hw : w ≠ 0) (x : E3) :
    householderFun w (householderFun w x) = x := by
  have hw_sq : ‖w‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne'
  have hmul : (2 / ‖w‖ ^ 2) * ‖w‖ ^ 2 = 2 := div_mul_cancel₀ 2 hw_sq
  have hin : ⟪w, householderFun w x⟫_ℝ = -⟪w, x⟫_ℝ := by
    rw [householderFun, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    linear_combination -⟪w, x⟫_ℝ * hmul
  rw [householderFun, hin, householderFun, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]

private theorem householderFun_norm {w : E3} (hw : w ≠ 0) (x : E3) :
    ‖householderFun w x‖ = ‖x‖ := by
  have hw_sq : ‖w‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne'
  have hmul : (2 / ‖w‖ ^ 2) * ‖w‖ ^ 2 = 2 := div_mul_cancel₀ 2 hw_sq
  have hcomm : ⟪x, w⟫_ℝ = ⟪w, x⟫_ℝ := real_inner_comm w x
  rw [householderFun, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
    inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hcomm]
  linear_combination ((2 / ‖w‖ ^ 2) * ⟪w, x⟫_ℝ ^ 2) * hmul

private def householderE3 (w : E3) (hw : w ≠ 0) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := householderFun w
  invFun := householderFun w
  left_inv := householderFun_involutive hw
  right_inv := householderFun_involutive hw
  map_add' x y := by
    simp only [householderFun, inner_add_right, mul_add, add_smul]
    abel
  map_smul' c x := by
    simp only [householderFun, RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]
    congr 2
    ring
  norm_map' := householderFun_norm hw

private theorem householderE3_swap_unit {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u - v ≠ 0) :
    householderE3 (u - v) huv u = v := by
  have hw_sq : ‖u - v‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr huv)).ne'
  have hin : 2 * ⟪u - v, u⟫_ℝ = ‖u - v‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hu, hv,
      real_inner_comm v u]
    ring
  have hcoeff : (2 / ‖u - v‖ ^ 2) * ⟪u - v, u⟫_ℝ = 1 := by
    rw [div_mul_eq_mul_div, hin, div_self hw_sq]
  change householderFun (u - v) u = v
  rw [householderFun, hcoeff, one_smul, sub_sub_cancel]

/-- **Section 2.2 example (`arXiv:2410.06164v1`, line 281): uniform distribution on $\mathbb{S}^2$
has Fréchet mean set equal to the entire sphere**. Exhibits on the positively curved round
`2`-sphere `M` a random variable `X` with `HasRiemannianDensity` (normalized Riemannian volume)
whose quadratic Fréchet mean set is `Set.univ` and contains distinct points `p ≠ q`. -/
theorem nonvacuity_uniformSphere_frechetBarycenters_eq_univ :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M)
      (_ : IsManifold (𝓡 2) ∞ M) (_ : MeasurableSpace M) (_ : BorelSpace M)
      (_ : CompactSpace M) (_ : ConnectedSpace M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x))
      (_ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : M ↦ TangentSpace (𝓡 2) x))
      (_ : IsRiemannianManifold (𝓡 2) M)
      (P : Measure M) (_ : IsProbabilityMeasure P) (p q : M),
      (leviCivitaConnection (𝓡 2) M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡 2)) 1 ∧
      HasRiemannianDensity (𝓡 2) M P id ∧
      p ≠ q ∧
      frechetBarycenters 2 (P.map id) = Set.univ := by
  have hfin : IsFiniteMeasure (riemannianVolume (𝓡 2) S2Riem) :=
    isFiniteMeasure_iff_isFiniteMeasureOnCompacts_of_compactSpace.mpr inferInstance
  have hpos : 0 < riemannianVolume (𝓡 2) S2Riem Set.univ :=
    riemannianVolume_ballB₀_pos.trans_le (measure_mono (Set.subset_univ ballB₀))
  have hne_top : riemannianVolume (𝓡 2) S2Riem Set.univ ≠ ⊤ :=
    measure_ne_top (riemannianVolume (𝓡 2) S2Riem) Set.univ
  let U : Measure S2Riem :=
    (riemannianVolume (𝓡 2) S2Riem Set.univ)⁻¹ • riemannianVolume (𝓡 2) S2Riem
  have hU_prob : IsProbabilityMeasure U :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hne_top]⟩
  have hdens : HasRiemannianDensity (𝓡 2) S2Riem U id := by
    rw [hasRiemannianDensity_iff, Measure.map_id]
    exact Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ by simp [U, h0]
  have hpow_eq : ∀ p q : S2Riem, frechetPower 2 U p = frechetPower 2 U q := fun p q ↦ by
    by_cases hpq : p = q
    · rw [hpq]
    · set u : E3 := (s2Isom p : E3)
      set v : E3 := (s2Isom q : E3)
      have huv : u - v ≠ 0 := sub_ne_zero.mpr fun heq ↦
        hpq (s2Isom.injective (Subtype.ext heq))
      let Φ : RiemannianIsometry (𝓡 2) (𝓡 2) S2Riem S2Riem :=
        s2Isom.trans (((householderE3 (u - v) huv).unitSphereRiemannianIsometry).trans s2Isom.symm)
      have hΦp : Φ p = q := by
        refine s2Isom.injective (Subtype.ext ?_)
        change (s2Isom (Φ p) : E3) = v
        rw [RiemannianIsometry.trans_apply, RiemannianIsometry.trans_apply,
          s2Isom.apply_symm_apply, LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply]
        exact householderE3_swap_unit (mem_sphere_zero_iff_norm.mp (s2Isom p).2)
          (mem_sphere_zero_iff_norm.mp (s2Isom q).2) huv
      let Φf : S2Riem → S2Riem := Φ
      have hΦ_meas : Measurable Φf := Φ.continuous.measurable
      have hU_map : U.map Φf = U := by
        dsimp only [U]
        ext s hs
        rw [Measure.map_apply hΦ_meas hs, smul_apply, smul_apply]
        congr 1
        exact Φ.measurePreserving_riemannianVolume.measure_preimage hs.nullMeasurableSet
      rw [← hΦp]
      conv_rhs => rw [← hU_map]
      rw [frechetPower_def, frechetPower_def, ENNReal.toReal_ofNat,
        lintegral_map (f := fun y : S2Riem ↦ edist (Φ p) y ^ (2 : ℝ))
          ((continuous_const.edist continuous_id).measurable.pow_const _) hΦ_meas]
      refine lintegral_congr fun x ↦ ?_
      have hed : edist (Φ p) (Φf x) = edist p x := (Φ : S2Riem ≃ᵢ S2Riem).edist_eq p x
      rw [hed]
  have hm : ∀ z : S2Riem, AEMeasurable (fun y ↦ edist z y) U := fun z ↦
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have huniv : frechetBarycenters 2 U = Set.univ := by
    ext p
    simp only [mem_frechetBarycenters, Set.mem_univ, iff_true]
    exact (isFrechetBarycenter_iff_forall_frechetPower_le (by norm_num) ENNReal.ofNat_ne_top hm).mpr
      ⟨frechetRadius_two_ne_top p, fun q ↦ (hpow_eq p q).le⟩
  refine ⟨S2Riem, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    U, hU_prob, north, rotMean, hasConstantSectionalCurvature_s2Riem, hdens, north_ne_rotMean, ?_⟩
  rwa [Measure.map_id]

/-- **Curved `2`-sphere non-vacuity witness for plug-in Fréchet-variance-weighted geodesic
consistency** (§4, lines 648–650): instantiates `WeightedSampleMeans` on the positively curved
round `2`-sphere (`HasConstantSectionalCurvature 1`), verifying positive population Fréchet total
variances and almost-sure strong consistency of both `sampleRcov` and `sampleRcorr` at the
data-driven empirical Fréchet-variance-weighted geodesic point. -/
theorem nonvacuity_curvedSphere_varianceWeighted_consistency :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M)
      (_ : IsManifold (𝓡 2) ∞ M) (_ : MeasurableSpace M) (_ : BorelSpace M)
      (_ : CompactSpace M) (_ : ConnectedSpace M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x))
      (_ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : M ↦ TangentSpace (𝓡 2) x))
      (_ : IsRiemannianManifold (𝓡 2) M)
      (C : Set M) (α : Type) (_ : MeasurableSpace α) (P : Measure α) (_ : IsProbabilityMeasure P)
      (X Y μHat νHat : ℕ → α → M) (μ ν : M),
      (leviCivitaConnection (𝓡 2) M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡 2)) 1 ∧
      IsGeodesicallyConvexOpen (𝓡 2) M C ∧
      μ ∈ C ∧ ν ∈ C ∧ μ ≠ ν ∧
      0 < (⨅ p : M, frechetPower 2 (P.map (X 0)) p).toReal ∧
      0 < (⨅ p : M, frechetPower 2 (P.map (Y 0)) p).toReal ∧
      (∀ᵐ a ∂P, Tendsto (fun n ↦ sampleRcorr (𝓡 2) M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
          (geodesicWeightedPoint (𝓡 2) M
            (frechetPower 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a)).toReal
            (frechetPower 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)).toReal
            (μHat n a) (νHat n a)))
        atTop (𝓝 (rcorr (𝓡 2) M P (X 0) (Y 0)
          (geodesicWeightedPoint (𝓡 2) M (⨅ p : M, frechetPower 2 (P.map (X 0)) p).toReal
            (⨅ p : M, frechetPower 2 (P.map (Y 0)) p).toReal μ ν)))) := by
  obtain ⟨hX_meas, hY_meas, hmap_X0, hmap_Y0, hindep_pair, hident_pair, hdensX, hdensY,
    hbarX, hbarY, hsuppX₀, hsuppY₀⟩ := s2Paired_props
  have hdim_pos : 0 < Module.finrank ℝ E2 := by rw [finrank_euclideanSpace_fin]; norm_num
  have hvarX_pos := frechetTotalVariance_pos_of_hasRiemannianDensity hdim_pos hdensX
    (hX_meas 0).aemeasurable
  have hvarY_pos := frechetTotalVariance_pos_of_hasRiemannianDensity hdim_pos hdensY
    (hY_meas 0).aemeasurable
  have hvar_eq : (⨅ p : S2Riem, frechetPower 2 (s2P.map (s2Y 0)) p).toReal =
      (⨅ p : S2Riem, frechetPower 2 (s2P.map (s2X 0)) p).toReal := by
    have hmX : ∀ z : S2Riem, AEMeasurable (fun y ↦ edist z y) (s2P.map (s2X 0)) := fun _ ↦
      (continuous_const.edist continuous_id).measurable.aemeasurable
    have hmY : ∀ z : S2Riem, AEMeasurable (fun y ↦ edist z y) (s2P.map (s2Y 0)) := fun _ ↦
      (continuous_const.edist continuous_id).measurable.aemeasurable
    have hbX := mem_frechetBarycenters.mp (hbarX ▸ Set.mem_singleton north)
    have hbY := mem_frechetBarycenters.mp (hbarY ▸ Set.mem_singleton rotMean)
    have hiX : (⨅ p, frechetPower 2 (s2P.map (s2X 0)) p) = frechetPower 2 Q₀ north := by
      rw [← hmap_X0]
      exact le_antisymm (iInf_le _ north) (le_iInf ((isFrechetBarycenter_iff_forall_frechetPower_le
        (by norm_num) ENNReal.ofNat_ne_top hmX).mp hbX).2)
    have hiY : (⨅ p, frechetPower 2 (s2P.map (s2Y 0)) p) =
        frechetPower 2 (Q₀.map (rotS θ₀)) rotMean := by
      rw [← hmap_Y0]
      exact le_antisymm (iInf_le _ rotMean)
        (le_iInf ((isFrechetBarycenter_iff_forall_frechetPower_le
          (by norm_num) ENNReal.ofNat_ne_top hmY).mp hbY).2)
    have hrot_pow : frechetPower 2 (Q₀.map (rotS θ₀)) rotMean = frechetPower 2 Q₀ north := by
      let rotMap : S2Riem → S2Riem := rotS θ₀
      have hrot_meas : Measurable rotMap := (rotS θ₀).continuous.measurable
      change frechetPower 2 (Q₀.map rotMap) rotMean = frechetPower 2 Q₀ north
      rw [rotMean, frechetPower_def, frechetPower_def, ENNReal.toReal_ofNat,
        lintegral_map (f := fun y : S2Riem ↦ edist (rotS θ₀ north) y ^ (2 : ℝ))
          ((continuous_const.edist continuous_id).measurable.pow_const _) hrot_meas]
      refine lintegral_congr fun x ↦ ?_
      have hed : edist (rotS θ₀ north) (rotMap x) = edist north x :=
        (rotS θ₀ : S2Riem ≃ᵢ S2Riem).edist_eq north x
      rw [hed]
    rw [hiX, hiY, hrot_pow]
  have hw_eq_mid : geodesicWeightedPoint (𝓡 2) S2Riem
      (⨅ p : S2Riem, frechetPower 2 (s2P.map (s2X 0)) p).toReal
      (⨅ p : S2Riem, frechetPower 2 (s2P.map (s2Y 0)) p).toReal north rotMean = midPt := by
    rw [hvar_eq, geodesicWeightedPoint_def]
    have hdiv : (⨅ p : S2Riem, frechetPower 2 (s2P.map (s2X 0)) p).toReal /
        ((⨅ p : S2Riem, frechetPower 2 (s2P.map (s2X 0)) p).toReal +
          (⨅ p : S2Riem, frechetPower 2 (s2P.map (s2X 0)) p).toReal) = 1 / 2 := by
      have hne := hvarX_pos.ne'
      field_simp
      ring
    rw [hdiv, geodesicPoint_def, ← geodesicMidpoint_def, geodesicMidpoint_north_rotMean_eq]
  have hμHat_ae : ∀ᵐ a ∂s2P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ s2X k a) n : Measure S2Riem)
        (s2MuHat n a) :=
    Filter.Eventually.of_forall fun a ↦ Filter.Eventually.of_forall fun n ↦
      Classical.choose_spec (exists_isFrechetBarycenter_empiricalMeasure (fun i ↦ s2X i a) n)
  have hνHat_ae : ∀ᵐ a ∂s2P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ s2Y k a) n : Measure S2Riem)
        (s2NuHat n a) :=
    Filter.Eventually.of_forall fun a ↦ Filter.Eventually.of_forall fun n ↦
      Classical.choose_spec (exists_isFrechetBarycenter_empiricalMeasure (fun i ↦ s2Y i a) n)
  have hcons := ae_tendsto_sampleRcorr_frechetVarianceWeightedPoint_of_hasRiemannianDensity
    hdim_pos isGeodesicallyConvexOpen_capC (Metric.mem_ball_self (by positivity)) rotMean_mem_capC
    hindep_pair hident_pair hX_meas hY_meas hbarX hbarY (hw_eq_mid.symm ▸ hsuppX₀)
    (hw_eq_mid.symm ▸ hsuppY₀) hdensX hdensY hμHat_ae hνHat_ae
  exact ⟨S2Riem, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    capC, ℕ → S2Riem, inferInstance, s2P, inferInstance, s2X, s2Y, s2MuHat, s2NuHat,
    north, rotMean, hasConstantSectionalCurvature_s2Riem, isGeodesicallyConvexOpen_capC,
    Metric.mem_ball_self (by positivity), rotMean_mem_capC, north_ne_rotMean,
    hvarX_pos, hvarY_pos, hcons⟩

end SphereWitnessConstruction

end Papers.arxiv_2410_06164

end
