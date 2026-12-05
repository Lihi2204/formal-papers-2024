module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-wen Zhou, Ling-ling Liu, Chao Min,
   Yao-jia Zhang, Nan-Jing Huang, "On the supporting quasi-hyperplane and separation theorem of
   geodesic convex sets with applications on Riemannian manifolds", arXiv:2401.13316,
   https://arxiv.org/abs/2401.13316. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2401_13316.Preliminaries
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Extension
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic

/-!
# Joint Two-Geodesic Convexity of Riemannian Distance and Positive-Curvature Counterexample

This module complements `Preliminaries.lean` for Lemma 2.6 (`\label{p2.3}`) of Zhou, Liu, Min,
Zhang, and Huang (`arXiv:2401.13316v1`):

1. **Radial ray distance comparison in nonpositive sectional curvature**
   (`dist_riemannianExp_smul_le_of_sectionalCurvature_nonpos`): inside a ball `Metric.ball p r`
   strictly within the geodesic convexity radius `convexityRadius I M p` on which all sectional
   curvatures are nonpositive,
   $$d(\exp_p(t v_0), \exp_p(t v_1)) \le t\, d(\exp_p v_0, \exp_p v_1) \qquad (t \in [0, 1]).$$
2. **Joint two-geodesic convexity of Riemannian distance**
   (`dist_le_convexComb_of_sectionalCurvature_nonpos`): on a strongly geodesically convex
   neighborhood `U` of nonpositive sectional curvature whose diameter lies within the local
   convexity radius, every pair of geodesic segments `γ₁, γ₂ : [0, 1] → U` satisfies
   $$d(\gamma_1(t), \gamma_2(t)) \le (1 - t)\, d(\gamma_1(0), \gamma_2(0)) +
     t\, d(\gamma_1(1), \gamma_2(1)) \qquad (t \in [0, 1]).$$
3. **Round 2-sphere counterexample without curvature hypotheses** (`counterexample_p2_3_sphere`):
   on the unit 2-sphere $S^2 \subset \mathbb{R}^3$ (positive sectional curvature $+1$), along the
   equatorial great-circle geodesic $\gamma : [-\pi/2, \pi/2] \to S^2$ passing through the south
   pole $\gamma(0) = (0, 0, -1)$ and the north pole $y = (0, 0, 1)$,
   $$d_{S^2}(\gamma(0), y) \ge 2 > \frac{\pi}{2} \ge
     \frac{1}{2}\, d_{S^2}(\gamma(-\pi/2), y) + \frac{1}{2}\, d_{S^2}(\gamma(\pi/2), y),$$
   demonstrating that neither $d(\cdot, y)$ nor $(x_1, x_2) \mapsto d(x_1, x_2)$ is geodesically
   convex without a nonpositive sectional curvature / normal-neighborhood hypothesis.

## Main declarations

* `Papers.«arxiv-2401.13316».dist_riemannianExp_smul_le_of_sectionalCurvature_nonpos`
* `Papers.«arxiv-2401.13316».dist_le_convexComb_of_sectionalCurvature_nonpos`
* `Papers.«arxiv-2401.13316».counterexample_p2_3_sphere`

## Source correspondence

* `main.tex` (`arXiv:2401.13316v1`), Section 2, Lemma 2.6
  (`\label{p2.3}`): `dist_le_convexComb_of_sectionalCurvature_nonpos` and
  `counterexample_p2_3_sphere` (alongside `isGeodesicConvexFunOn_dist_of_sectionalCurvature_nonpos`
  in `Preliminaries.lean`).
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function GeodesicConvex Manifold MeasureTheory Metric Set
  TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2401_13316

section NonpositiveCurvatureDistance

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem norm_curveVelocity_riemannianExp_smul_le {p : M} {r : ℝ}
    (hN : IsNormalDomain I M p (Metric.ball 0 r))
    (hK : ∀ x ∈ Metric.ball p r, ∀ u w : TangentSpace I x,
      LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0)
    {v : ℝ → TangentSpace I p} {η : ℝ → M} {S : Set ℝ} (hS : IsOpen S)
    (hv_ball : ∀ s ∈ S, v s ∈ Metric.ball (0 : TangentSpace I p) r)
    (hv_c1 : ∀ s ∈ S, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) 1 v s)
    (hexp_v : ∀ s ∈ S, riemannianExp I M p (v s) = η s)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {s : ℝ} (hs : s ∈ S) :
    ‖curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (t • v τ)) s‖ ≤
      t * ‖curveVelocity I η s‖ := by
  have hvs_dom : v s ∈ expDomain I M p := hN.subset_expDomain (hv_ball s hs)
  have htv_ball : t • v s ∈ Metric.ball (0 : TangentSpace I p) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0]
    have h1 := mem_ball_zero_iff.mp (hv_ball s hs)
    nlinarith [norm_nonneg (v s)]
  have hexp_at_tv : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) (t • v s) :=
    (contMDiffOn_riemannianExp p).contMDiffAt
      ((isOpen_expDomain p).mem_nhds (hN.subset_expDomain htv_ball))
  have hexp_at_v : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) (v s) :=
    (contMDiffOn_riemannianExp p).contMDiffAt ((isOpen_expDomain p).mem_nhds hvs_dom)
  have hv_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) v s :=
    (hv_c1 s hs).mdifferentiableAt one_ne_zero
  let w : TangentSpace I p := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) v s 1
  have htv_has : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) (fun τ : ℝ ↦ t • v τ) s
      (t • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) v s) :=
    hv_md.hasMFDerivAt.const_smul t
  have hσ_vel : curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (t • v τ)) s =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v s) (t • w) := by
    have hmd := (hexp_at_tv.mdifferentiableAt (by simp)).hasMFDerivAt.comp s htv_has
    rw [curveVelocity_apply]
    exact DFunLike.congr_fun hmd.mfderiv 1
  have hη_vel : curveVelocity I η s =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (v s) w := by
    have heq_nhds : η =ᶠ[𝓝 s] fun τ ↦ riemannianExp I M p (v τ) :=
      Filter.eventuallyEq_of_mem (hS.mem_nhds hs) fun τ hτ ↦ (hexp_v τ hτ).symm
    have hmd := (hexp_at_v.mdifferentiableAt (by simp)).hasMFDerivAt.comp s hv_md.hasMFDerivAt
    rw [curveVelocity_apply, heq_nhds.mfderiv_eq]
    exact DFunLike.congr_fun hmd.mfderiv 1
  have hsub_int : Icc (0 : ℝ) 1 ⊆ geodesicInterval I M p (v s) := by
    intro τ hτ
    refine mem_geodesicInterval_iff_smul_mem_expDomain.mpr (hN.subset_expDomain ?_)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hτ.1]
    have h1 := mem_ball_zero_iff.mp (hv_ball s hs)
    nlinarith [norm_nonneg (v s), hτ.2]
  have hJ := (isJacobiFieldOn_mfderiv_riemannianExp p (v s) w).mono
    (uniqueDiffOn_Icc zero_lt_one) hsub_int
  have hK_ray : ∀ τ ∈ Icc (0 : ℝ) 1,
      ∀ u z : TangentSpace I (riemannianExp I M p (τ • v s)),
        LinearIndependent ℝ ![u, z] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (τ • v s)) u z ≤ 0 := by
    intro τ hτ u z hli
    have hτ_ball : τ • v s ∈ Metric.ball (0 : TangentSpace I p) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hτ.1]
      have h1 := mem_ball_zero_iff.mp (hv_ball s hs)
      nlinarith [norm_nonneg (v s), hτ.2]
    have hexp_ball : riemannianExp I M p (τ • v s) ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_comm,
        hN.dist_riemannianExp_eq_of_mem_ball Subset.rfl hτ_ball]
      exact mem_ball_zero_iff.mp hτ_ball
    exact hK _ hexp_ball u z hli
  have hc := hJ.convexOn_norm_of_sectionalCurvature_nonpos isPreconnected_Icc hK_ray
  have hconv_ineq := hc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  have hnorm (τ : ℝ) :
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (τ • v s) (τ • w)‖ =
        |τ| * ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (τ • v s) w‖ := by
    calc
      _ = ‖τ • mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (τ • v s) w‖ :=
        congrArg norm ((mfderiv 𝓘(ℝ, TangentSpace I p) I
          (riemannianExp I M p) (τ • v s)).map_smul τ w)
      _ = _ := norm_smul τ _
  simp_rw [hnorm] at hconv_ineq
  have hcoord : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp
  rw [hcoord] at hconv_ineq
  simp only [abs_zero, abs_one, zero_mul, one_mul, smul_eq_mul, abs_of_nonneg ht0] at hconv_ineq
  rw [mul_zero, zero_add, one_smul, hexp_v s hs] at hconv_ineq
  rw [hσ_vel, hη_vel, hnorm t, abs_of_nonneg ht0]
  exact hconv_ineq

end NonpositiveCurvatureDistance

section PathELengthMono

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem pathELength_le_mul_of_norm_curveVelocity_le
    {σ η : ℝ → M} {t : ℝ} (ht0 : 0 ≤ t)
    (hvel : ∀ s ∈ Ioo (0 : ℝ) 1, ‖curveVelocity I σ s‖ ≤ t * ‖curveVelocity I η s‖) :
    pathELength I σ 0 1 ≤ ENNReal.ofReal t * pathELength I η 0 1 := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
  have h1 : mfderiv 𝓘(ℝ, ℝ) I σ s 1 = curveVelocity I σ s := by rw [curveVelocity_apply]; rfl
  have h2 : mfderiv 𝓘(ℝ, ℝ) I η s 1 = curveVelocity I η s := by rw [curveVelocity_apply]; rfl
  rw [h1, h2, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul ht0]
  exact ENNReal.ofReal_le_ofReal (hvel s hs)

end PathELengthMono

section NonpositiveCurvatureDistance

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Radial ray distance comparison in nonpositive sectional curvature**: inside a normal ball
`Metric.ball p r` strictly below `convexityRadius I M p` on which all sectional curvatures are
`≤ 0`, radial contraction by `t ∈ [0, 1]` contracts Riemannian distance by at least `t`. -/
theorem dist_riemannianExp_smul_le_of_sectionalCurvature_nonpos {p : M} {r : ℝ}
    (hr_rad : ENNReal.ofReal r < convexityRadius I M p)
    (hK : ∀ x ∈ Metric.ball p r, ∀ u w : TangentSpace I x,
      LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0)
    {v₀ v₁ : TangentSpace I p} (hv₀ : ‖v₀‖ < r) (hv₁ : ‖v₁‖ < r)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist (riemannianExp I M p (t • v₀)) (riemannianExp I M p (t • v₁)) ≤
      t * dist (riemannianExp I M p v₀) (riemannianExp I M p v₁) := by
  have hr_pos : 0 < r := (norm_nonneg v₀).trans_lt hv₀
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  have hN : IsNormalDomain I M p (Metric.ball 0 r) :=
    isNormalDomain_of_lt_convexityRadius hr_pos hr_rad
  have hconv_ball : IsStronglyGeodesicConvex I (Metric.ball p r) :=
    isStronglyGeodesicConvex_ball_of_lt_convexityRadius hr_pos hr_rad
  set q₀ : M := riemannianExp I M p v₀ with hq₀_def
  set q₁ : M := riemannianExp I M p v₁ with hq₁_def
  have hv₀_ball : v₀ ∈ Metric.ball (0 : TangentSpace I p) r := mem_ball_zero_iff.mpr hv₀
  have hv₁_ball : v₁ ∈ Metric.ball (0 : TangentSpace I p) r := mem_ball_zero_iff.mpr hv₁
  have hq₀_ball : q₀ ∈ Metric.ball p r := by
    rw [hq₀_def, Metric.mem_ball, dist_comm,
      hN.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv₀_ball]
    exact hv₀
  have hq₁_ball : q₁ ∈ Metric.ball p r := by
    rw [hq₁_def, Metric.mem_ball, dist_comm,
      hN.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv₁_ball]
    exact hv₁
  obtain ⟨γ, hγ_min, _⟩ := hconv_ball.1 hq₀_ball hq₁_ball
  obtain ⟨c, hca, d, hbd, η, hη, hη_eq⟩ :=
    (hγ_min.1.mono isOpen_Ioo.uniqueDiffOn
      Ioo_subset_Icc_self).exists_isGeodesicCurveOn_Ioo_of_continuousOn_Icc zero_lt_one
      hγ_min.1.continuousOn
  have hsub_cd : Icc (0 : ℝ) 1 ⊆ Ioo c d := fun s hs ↦ ⟨hca.trans_le hs.1, hs.2.trans_lt hbd⟩
  set S : Set ℝ := Ioo c d ∩ η ⁻¹' Metric.ball p r with hS_def
  have hS_open : IsOpen S := by
    rw [hS_def]
    exact hη.continuousOn.isOpen_inter_preimage isOpen_Ioo Metric.isOpen_ball
  have hIcc_S : Icc (0 : ℝ) 1 ⊆ S := by
    rw [hS_def]
    intro s hs
    refine ⟨hsub_cd hs, ?_⟩
    rw [mem_preimage, hη_eq hs]
    exact hconv_ball.mapsTo_of_isMinimalGeodesicFromTo hq₀_ball hq₁_ball hγ_min hs
  have hη_sm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 η S :=
    (hη.contMDiffOn.mono (by rw [hS_def]; exact inter_subset_left)).of_le one_le_two
  set v : ℝ → TangentSpace I p := riemannianLog I M p (Metric.ball 0 r) ∘ η with hv_def
  have hv_mem_ball : ∀ s ∈ S, v s ∈ Metric.ball (0 : TangentSpace I p) r := by
    intro s hs
    have hs_ball : η s ∈ Metric.ball p r := by rw [hS_def] at hs; exact hs.2
    rw [hv_def]
    exact riemannianLog_mem (mem_image_riemannianExp_ball_of_mem_ball hN hs_ball)
  have hexp_v : ∀ s ∈ S, riemannianExp I M p (v s) = η s := by
    intro s hs
    have hs_ball : η s ∈ Metric.ball p r := by rw [hS_def] at hs; exact hs.2
    rw [hv_def]
    exact riemannianExp_riemannianLog (mem_image_riemannianExp_ball_of_mem_ball hN hs_ball)
  have hv_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) 1
      (riemannianLog I M p (Metric.ball 0 r) ∘ η) S := by
    intro s hs
    have hs_ball : η s ∈ Metric.ball p r := by rw [hS_def] at hs; exact hs.2
    have hlog_at : ContMDiffAt I 𝓘(ℝ, TangentSpace I p) 1
        (riemannianLog I M p (Metric.ball 0 r)) (η s) :=
      (hN.contMDiffOn_riemannianLog.contMDiffAt (by
        rw [hN.image_riemannianExp_ball Subset.rfl]
        refine Metric.isOpen_eball.mem_nhds (Metric.mem_eball'.mpr ?_)
        rw [edist_dist]
        exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (Metric.mem_ball'.mp hs_ball))).of_le
        (by simp)
    have hη_at : ContMDiffAt 𝓘(ℝ, ℝ) I 1 η s :=
      (hη.contMDiffOn.contMDiffAt
        (isOpen_Ioo.mem_nhds (by rw [hS_def] at hs; exact hs.1))).of_le one_le_two
    exact (hlog_at.comp s hη_at).contMDiffWithinAt
  rw [← hv_def] at hv_sm
  have hv_c1 : ∀ s ∈ S, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) 1 v s := fun s hs ↦
    hv_sm.contMDiffAt (hS_open.mem_nhds hs)
  have hv_0 : v 0 = v₀ := by
    have h0 : η 0 = riemannianExp I M p v₀ :=
      (hη_eq ⟨le_rfl, zero_le_one⟩).trans (hγ_min.2.1.trans hq₀_def)
    rw [hv_def, Function.comp_apply, h0, hN.riemannianLog_riemannianExp hv₀_ball]
  have hv_1 : v 1 = v₁ := by
    have h1 : η 1 = riemannianExp I M p v₁ :=
      (hη_eq ⟨zero_le_one, le_rfl⟩).trans (hγ_min.2.2.1.trans hq₁_def)
    rw [hv_def, Function.comp_apply, h1, hN.riemannianLog_riemannianExp hv₁_ball]
  set σ : ℝ → M := fun s ↦ riemannianExp I M p (t • v s) with hσ_def
  clear_value q₀ q₁ S v σ
  have hσ_0 : σ 0 = riemannianExp I M p (t • v₀) := by rw [hσ_def]; dsimp only; rw [hv_0]
  have hσ_1 : σ 1 = riemannianExp I M p (t • v₁) := by rw [hσ_def]; dsimp only; rw [hv_1]
  have htv_dom : ∀ s ∈ S, t • v s ∈ expDomain I M p := by
    intro s hs
    refine hN.subset_expDomain ?_
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0]
    have h1 := mem_ball_zero_iff.mp (hv_mem_ball s hs)
    nlinarith [norm_nonneg (v s)]
  have hσ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 σ S := by
    rw [hσ_def]
    intro s hs
    have hexp_at : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I 1 (riemannianExp I M p) (t • v s) :=
      ((contMDiffOn_riemannianExp p).of_le (by simp)).contMDiffAt
        ((isOpen_expDomain p).mem_nhds (htv_dom s hs))
    have htv_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) 1 (fun τ : ℝ ↦ t • v τ) s :=
      ((t • ContinuousLinearMap.id ℝ (TangentSpace I p)).contMDiff.contMDiffAt).comp s
        (hv_c1 s hs)
    exact (hexp_at.comp s htv_at).contMDiffWithinAt
  have hlen_le : pathELength I σ 0 1 ≤ ENNReal.ofReal t * pathELength I η 0 1 := by
    refine pathELength_le_mul_of_norm_curveVelocity_le ht0 fun s hs ↦ ?_
    rw [hσ_def]
    exact norm_curveVelocity_riemannianExp_smul_le hN hK hS_open hv_mem_ball hv_c1 hexp_v
      ht0 ht1 (hIcc_S (Ioo_subset_Icc_self hs))
  have hlen_η : pathELength I η 0 1 = edist q₀ q₁ := by
    rw [pathELength_congr hη_eq]
    exact hγ_min.2.2.2
  have hed_le : edist (σ 0) (σ 1) ≤ ENNReal.ofReal t * edist q₀ q₁ :=
    (TauCeti.IsRiemannianManifold.edist_le_pathELength (hσ_sm.mono hIcc_S) zero_le_one).trans
      (hlen_le.trans_eq (by rw [hlen_η]))
  rw [hσ_0, hσ_1] at hed_le
  rw [dist_edist, dist_edist]
  have hfin : (edist (riemannianExp I M p (t • v₀)) (riemannianExp I M p (t • v₁))).toReal ≤
      (ENNReal.ofReal t * edist q₀ q₁).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top _ _)) hed_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht0] at hfin

/-- **Joint two-geodesic convexity of Riemannian distance in nonpositive sectional curvature**:
if `U ⊆ M` is strongly geodesically convex, all sectional curvatures inside
`⋃ x ∈ U, Metric.ball x (2 * R)` are nonpositive, and every `x ∈ U` satisfies
`U ⊆ Metric.ball x (2 * R)` with `ENNReal.ofReal (2 * R) < convexityRadius I M x`, then for any two
geodesic segments `γ₁, γ₂ : [0, 1] → U` and `t ∈ [0, 1]`,
$$d(\gamma_1(t), \gamma_2(t)) \le (1 - t)\, d(\gamma_1(0), \gamma_2(0)) +
  t\, d(\gamma_1(1), \gamma_2(1)).$$ -/
theorem dist_le_convexComb_of_sectionalCurvature_nonpos {U : Set M} {R : ℝ}
    (hU_conv : IsStronglyGeodesicConvex I U)
    (hU_sub : ∀ x ∈ U, U ⊆ Metric.ball x (2 * R))
    (hU_rad : ∀ x ∈ U, ENNReal.ofReal (2 * R) < convexityRadius I M x)
    (hK : ∀ x ∈ U, ∀ z ∈ Metric.ball x (2 * R), ∀ u w : TangentSpace I z,
      LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        z u w ≤ 0)
    {γ₁ γ₂ : ℝ → M}
    (hγ₁ : IsGeodesicCurveOn I γ₁ (Icc 0 1)) (hγ₁_U : MapsTo γ₁ (Icc 0 1) U)
    (hγ₂ : IsGeodesicCurveOn I γ₂ (Icc 0 1)) (hγ₂_U : MapsTo γ₂ (Icc 0 1) U)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist (γ₁ t) (γ₂ t) ≤ (1 - t) * dist (γ₁ 0) (γ₂ 0) + t * dist (γ₁ 1) (γ₂ 1) := by
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have hx₁_U : γ₁ 0 ∈ U := hγ₁_U h0_mem
  have hy₁_U : γ₁ 1 ∈ U := hγ₁_U h1_mem
  have hx₂_U : γ₂ 0 ∈ U := hγ₂_U h0_mem
  have hy₂_U : γ₂ 1 ∈ U := hγ₂_U h1_mem
  have h2R_pos : 0 < 2 * R := by
    have hb : γ₁ 0 ∈ Metric.ball (γ₁ 0) (2 * R) := hU_sub (γ₁ 0) hx₁_U hx₁_U
    simpa using Metric.mem_ball.mp hb
  have hgeo_exp_start : ∀ {a b : M} {η : ℝ → M},
      a ∈ U → b ∈ U → IsGeodesicCurveOn I η (Icc 0 1) → MapsTo η (Icc 0 1) U →
      η 0 = a → η 1 = b →
      ∃ v : TangentSpace I a, ‖v‖ < 2 * R ∧ riemannianExp I M a v = b ∧
        ∀ s ∈ Icc (0 : ℝ) 1, η s = riemannianExp I M a (s • v) := by
    intro a b η haU hbU hη hη_U hη0 hη1
    have h2R_rad_a : ENNReal.ofReal (2 * R) < convexityRadius I M a := hU_rad a haU
    obtain ⟨hN_a, hconv_a, hev_min_a⟩ := mem_convexityRadius_of_lt h2R_pos h2R_rad_a
    have hb_ball : b ∈ Metric.ball a (2 * R) := hU_sub a haU hbU
    let v : TangentSpace I a := riemannianLog I M a (Metric.ball 0 (2 * R)) b
    have hb_img : b ∈ riemannianExp I M a '' Metric.ball (0 : TangentSpace I a) (2 * R) :=
      mem_image_riemannianExp_ball_of_mem_ball hN_a hb_ball
    have hv_ball : v ∈ Metric.ball (0 : TangentSpace I a) (2 * R) := riemannianLog_mem hb_img
    have hexp_v : riemannianExp I M a v = b := riemannianExp_riemannianLog hb_img
    let ξ : ℝ → M := fun s ↦ riemannianExp I M a (s • v)
    have hξ_min : IsMinimalGeodesicFromTo I ξ a b := by
      refine ⟨?_, by simp [ξ], by simpa [ξ] using hexp_v, ?_⟩
      · have hmax := (isGeodesicCurveOnFrom_maximalGeodesic a v).isGeodesicCurveOn
        have hsub : Icc (0 : ℝ) 1 ⊆ geodesicInterval I M a v := fun s hs ↦
          hN_a.mem_geodesicInterval hv_ball hs.1 hs.2
        exact (hmax.mono (uniqueDiffOn_Icc zero_lt_one) hsub).congr fun s _ ↦
          riemannianExp_smul a v s
      · rw [hN_a.pathELength_riemannianExp_smul_eq_edist_of_mem_ball Subset.rfl hv_ball, hexp_v]
    have hη_ball : MapsTo η (Icc 0 1) (Metric.ball a (2 * R)) := fun s hs ↦
      hU_sub a haU (hη_U hs)
    have hη_min : IsMinimalGeodesicFromTo I η a b := by
      refine ⟨hη, hη0, hη1, ?_⟩
      have hlen := hev_min_a zero_le_one hη hη_ball
      rwa [hη0, hη1] at hlen
    have ha_ball : a ∈ Metric.ball a (2 * R) := Metric.mem_ball_self h2R_pos
    exact ⟨v, mem_ball_zero_iff.mp hv_ball, hexp_v, fun s hs ↦
      hconv_a.2 ha_ball hb_ball hη_min hξ_min hs⟩
  obtain ⟨σ, hσ_min, hσ_U⟩ := hU_conv.1 hx₁_U hy₂_U
  obtain ⟨v₁, hv₁_norm, hv₁_exp, hγ₁_exp⟩ :=
    hgeo_exp_start hx₁_U hy₁_U hγ₁ hγ₁_U rfl rfl
  obtain ⟨w₁, hw₁_norm, hw₁_exp, hσ_exp_start⟩ :=
    hgeo_exp_start hx₁_U hy₂_U hσ_min.1 hσ_U hσ_min.2.1 hσ_min.2.2.1
  have hd_left : dist (γ₁ t) (σ t) ≤ t * dist (γ₁ 1) (γ₂ 1) := by
    rw [hγ₁_exp t ht_mem, hσ_exp_start t ht_mem]
    have h1 := dist_riemannianExp_smul_le_of_sectionalCurvature_nonpos (hU_rad _ hx₁_U)
      (hK _ hx₁_U) hv₁_norm hw₁_norm ht0 ht1
    rwa [hv₁_exp, hw₁_exp] at h1
  let γ₂_rev : ℝ → M := γ₂ ∘ fun s : ℝ ↦ (-1) * s + 1
  let σ_rev : ℝ → M := σ ∘ fun s : ℝ ↦ (-1) * s + 1
  have hrev_maps : MapsTo (fun s : ℝ ↦ (-1 : ℝ) * s + 1) (Icc 0 1) (Icc 0 1) := fun s hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hγ₂_rev_geo : IsGeodesicCurveOn I γ₂_rev (Icc 0 1) :=
    hγ₂.comp_affine (-1) 1 (uniqueDiffOn_Icc zero_lt_one) hrev_maps
  have hσ_rev_geo : IsGeodesicCurveOn I σ_rev (Icc 0 1) :=
    hσ_min.1.comp_affine (-1) 1 (uniqueDiffOn_Icc zero_lt_one) hrev_maps
  have hγ₂_rev_U : MapsTo γ₂_rev (Icc 0 1) U := fun s hs ↦ hγ₂_U (hrev_maps hs)
  have hσ_rev_U : MapsTo σ_rev (Icc 0 1) U := fun s hs ↦ hσ_U (hrev_maps hs)
  obtain ⟨v₂, hv₂_norm, hv₂_exp, hγ₂_rev_exp⟩ :=
    hgeo_exp_start hy₂_U hx₂_U hγ₂_rev_geo hγ₂_rev_U (by simp [γ₂_rev]) (by simp [γ₂_rev])
  obtain ⟨w₂, hw₂_norm, hw₂_exp, hσ_rev_exp⟩ :=
    hgeo_exp_start hy₂_U hx₁_U hσ_rev_geo hσ_rev_U
      (by simp [σ_rev, hσ_min.2.2.1]) (by simp [σ_rev, hσ_min.2.1])
  have hd_right : dist (σ t) (γ₂ t) ≤ (1 - t) * dist (γ₁ 0) (γ₂ 0) := by
    have h1t_mem : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht1, sub_le_self 1 ht0⟩
    have hγ₂_t : γ₂ t = γ₂_rev (1 - t) := by dsimp [γ₂_rev, Function.comp_def]; ring_nf
    have hσ_t : σ t = σ_rev (1 - t) := by dsimp [σ_rev, Function.comp_def]; ring_nf
    rw [dist_comm (σ t) (γ₂ t), hγ₂_t, hσ_t, hγ₂_rev_exp (1 - t) h1t_mem,
      hσ_rev_exp (1 - t) h1t_mem]
    have h1 := dist_riemannianExp_smul_le_of_sectionalCurvature_nonpos (hU_rad _ hy₂_U)
      (hK _ hy₂_U) hv₂_norm hw₂_norm (sub_nonneg.mpr ht1) (sub_le_self 1 ht0)
    rw [hv₂_exp, hw₂_exp, dist_comm (γ₂ 0) (γ₁ 0)] at h1
    exact h1
  calc dist (γ₁ t) (γ₂ t) ≤ dist (γ₁ t) (σ t) + dist (σ t) (γ₂ t) := dist_triangle _ _ _
    _ ≤ t * dist (γ₁ 1) (γ₂ 1) + (1 - t) * dist (γ₁ 0) (γ₂ 0) := add_le_add hd_left hd_right
    _ = (1 - t) * dist (γ₁ 0) (γ₂ 0) + t * dist (γ₁ 1) (γ₂ 1) := add_comm _ _

end NonpositiveCurvatureDistance

/-! ### Round 2-Sphere Counterexample Without Curvature Hypotheses -/

section SphereCounterexample

/-- Ambient Euclidean space `ℝ³` for the round 2-sphere counterexample. -/
abbrev SphereAmbient := EuclideanSpace ℝ (Fin 3)

/-- The unit 2-sphere $S^2 \subset \mathbb{R}^3$. -/
abbrev UnitSphere2 := Metric.sphere (0 : SphereAmbient) 1

private instance instFinrankSphereAmbient : Fact (Module.finrank ℝ SphereAmbient = 2 + 1) :=
  ⟨by simp⟩

private theorem sphereAmbient_norm_single (i : Fin 3) (c : ℝ) :
    ‖(EuclideanSpace.single i c : SphereAmbient)‖ = |c| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  fin_cases i <;> simp [Real.sqrt_sq_eq_abs]

/-- **Round 2-sphere counterexample to unrestricted distance convexity**: on the unit 2-sphere
$S^2 \subset \mathbb{R}^3$, let $\gamma : [-\pi/2, \pi/2] \to S^2$ be the equatorial great-circle
geodesic from $(-1, 0, 0)$ through the south pole $\gamma(0) = (0, 0, -1)$ to $(1, 0, 0)$, and let
$y = (0, 0, 1)$ be the north pole. Then $0 = \frac{1}{2}(-\pi/2) + \frac{1}{2}(\pi/2)$, yet
$$d_{S^2}(\gamma(0), y) \ge 2 > \frac{\pi}{2} \ge
  \frac{1}{2}\, d_{S^2}(\gamma(-\pi/2), y) + \frac{1}{2}\, d_{S^2}(\gamma(\pi/2), y),$$
showing that neither $x \mapsto d_{S^2}(x, y)$ nor $(x_1, x_2) \mapsto d_{S^2}(x_1, x_2)$ is
geodesically convex on a general Riemannian manifold without nonpositive sectional curvature /
normal-neighborhood assumptions. -/
theorem counterexample_p2_3_sphere :
    ∃ (γ : ℝ → UnitSphere2) (y : UnitSphere2),
      IsGeodesicCurveOn (𝓡 2) γ (Icc (-Real.pi / 2) (Real.pi / 2)) ∧
      (Manifold.riemannianEDist (𝓡 2) (γ (-Real.pi / 2)) y +
          Manifold.riemannianEDist (𝓡 2) (γ (Real.pi / 2)) y) / 2 <
        Manifold.riemannianEDist (𝓡 2) (γ 0) y := by
  let p : UnitSphere2 := ⟨EuclideanSpace.single 2 (-1), by
    rw [mem_sphere_zero_iff_norm, sphereAmbient_norm_single]; norm_num⟩
  let q : UnitSphere2 := ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm, sphereAmbient_norm_single]; norm_num⟩
  let y : UnitSphere2 := ⟨EuclideanSpace.single 2 1, by
    rw [mem_sphere_zero_iff_norm, sphereAmbient_norm_single]; norm_num⟩
  have hpq : inner ℝ (p : SphereAmbient) (q : SphereAmbient) = 0 := by
    simp [p, q, EuclideanSpace.inner_single_left]
  have hqy : inner ℝ (q : SphereAmbient) (y : SphereAmbient) = 0 := by
    simp [q, y, EuclideanSpace.inner_single_left]
  let γ : ℝ → UnitSphere2 := TauCeti.sphereGreatCircle p q hpq
  have hγ_geo : IsGeodesicCurveOn (𝓡 2) γ (Icc (-Real.pi / 2) (Real.pi / 2)) :=
    (isGeodesicCurveOn_univ.mpr (TauCeti.isGeodesicCurve_sphereGreatCircle (n := 2) p q hpq)).mono
      (uniqueDiffOn_Icc (by linarith [Real.pi_pos])) (subset_univ _)
  let q_neg : UnitSphere2 := ⟨-EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm, norm_neg, sphereAmbient_norm_single]; norm_num⟩
  have hq_neg_y : inner ℝ (q_neg : SphereAmbient) (y : SphereAmbient) = 0 := by
    simp [q_neg, y, inner_neg_left, EuclideanSpace.inner_single_left]
  have hγ_neg : γ (-Real.pi / 2) = q_neg := by
    ext i
    have hcos : Real.cos (-Real.pi / 2) = 0 := by
      rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
    have hsin : Real.sin (-Real.pi / 2) = -1 := by
      rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
    simp [γ, TauCeti.coe_sphereGreatCircle, hcos, hsin, q, q_neg]
  have hγ_pos : γ (Real.pi / 2) = q := TauCeti.sphereGreatCircle_pi_div_two p q hpq
  have hγ_zero : γ 0 = p := TauCeti.sphereGreatCircle_zero p q hpq
  have hed_gc_le : ∀ (a b : UnitSphere2)
      (hab : inner ℝ (a : SphereAmbient) (b : SphereAmbient) = 0),
      Manifold.riemannianEDist (𝓡 2) a b ≤ ENNReal.ofReal (Real.pi / 2) := by
    intro a b hab
    let σ := TauCeti.sphereGreatCircle a b hab
    have hσ_geo : IsGeodesicCurveOn (𝓡 2) σ (Icc 0 (Real.pi / 2)) :=
      (isGeodesicCurveOn_univ.mpr (TauCeti.isGeodesicCurve_sphereGreatCircle (n := 2) a b hab)).mono
        (uniqueDiffOn_Icc (half_pos Real.pi_pos)) (subset_univ _)
    have hlen : Manifold.pathELength (𝓡 2) σ 0 (Real.pi / 2) = ENNReal.ofReal (Real.pi / 2) := by
      have hmid : Real.pi / 4 ∈ Icc (0 : ℝ) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [hσ_geo.pathELength_eq isPreconnected_Icc ⟨le_rfl, (half_pos Real.pi_pos).le⟩
        ⟨(half_pos Real.pi_pos).le, le_rfl⟩ hmid, sub_zero]
      have hnhds : Icc (0 : ℝ) (Real.pi / 2) ∈ 𝓝 (Real.pi / 4) :=
        Icc_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hvel_mid : ‖curveVelocityWithin (𝓡 2) σ (Icc 0 (Real.pi / 2)) (Real.pi / 4)‖ = 1 := by
        rw [curveVelocityWithin_of_mem_nhds hnhds]
        exact TauCeti.norm_curveVelocity_sphereGreatCircle a b hab (Real.pi / 4)
      rw [← ofReal_norm, hvel_mid, ENNReal.ofReal_one, one_mul]
    calc Manifold.riemannianEDist (𝓡 2) a b
      _ = Manifold.riemannianEDist (𝓡 2) (σ 0) (σ (Real.pi / 2)) := by
            dsimp [σ]
            rw [TauCeti.sphereGreatCircle_zero, TauCeti.sphereGreatCircle_pi_div_two]
      _ ≤ Manifold.pathELength (𝓡 2) σ 0 (Real.pi / 2) :=
            Manifold.riemannianEDist_le_pathELength (hσ_geo.contMDiffOn.of_le (by simp))
              rfl rfl (half_pos Real.pi_pos).le
      _ = ENNReal.ofReal (Real.pi / 2) := hlen
  have hd_left : Manifold.riemannianEDist (𝓡 2) (γ (-Real.pi / 2)) y ≤
      ENNReal.ofReal (Real.pi / 2) := by
    rw [hγ_neg]; exact hed_gc_le q_neg y hq_neg_y
  have hd_right : Manifold.riemannianEDist (𝓡 2) (γ (Real.pi / 2)) y ≤
      ENNReal.ofReal (Real.pi / 2) := by
    rw [hγ_pos]; exact hed_gc_le q y hqy
  have hd_mid : ENNReal.ofReal 2 ≤ Manifold.riemannianEDist (𝓡 2) (γ 0) y := by
    rw [hγ_zero]
    have hpy_norm : ‖(p : SphereAmbient) - (y : SphereAmbient)‖ = 2 := by
      have hsub : (p : SphereAmbient) - (y : SphereAmbient) =
          EuclideanSpace.single 2 (-2) := by
        ext i; fin_cases i <;> simp [p, y]; norm_num
      rw [hsub, sphereAmbient_norm_single]
      norm_num
    have hed_chord : edist p y = ENNReal.ofReal 2 := by
      rw [edist_dist, Subtype.dist_eq, dist_eq_norm, hpy_norm]
    have hchord_le := TauCeti.edist_le_riemannianEDist_sphere (n := 2) p y
    rwa [hed_chord] at hchord_le
  have hsum_le : (Manifold.riemannianEDist (𝓡 2) (γ (-Real.pi / 2)) y +
      Manifold.riemannianEDist (𝓡 2) (γ (Real.pi / 2)) y) / 2 ≤
      ENNReal.ofReal (Real.pi / 2) := by
    calc (Manifold.riemannianEDist (𝓡 2) (γ (-Real.pi / 2)) y +
          Manifold.riemannianEDist (𝓡 2) (γ (Real.pi / 2)) y) / 2
      _ ≤ (ENNReal.ofReal (Real.pi / 2) + ENNReal.ofReal (Real.pi / 2)) / 2 :=
            ENNReal.div_le_div_right (add_le_add hd_left hd_right) 2
      _ = ENNReal.ofReal (Real.pi / 2) := by
            rw [← two_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num), mul_div_cancel₀ _ (by norm_num),
              ← ENNReal.ofReal_div_of_pos (by norm_num)]
  have hstrict : ENNReal.ofReal (Real.pi / 2) < ENNReal.ofReal 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  exact ⟨γ, y, hγ_geo, hsum_le.trans_lt (hstrict.trans_le hd_mid)⟩

end SphereCounterexample

end Papers.arxiv_2401_13316
