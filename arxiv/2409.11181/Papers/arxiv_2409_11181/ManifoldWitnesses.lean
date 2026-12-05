/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Zhou, Kangkang Deng, Hongxia Wang,
   Zheng Peng, "Inexact Riemannian Gradient Descent Method for Nonconvex Optimization",
   arXiv:2409.11181, https://arxiv.org/abs/2409.11181. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_11181/README.md.
-/

public import Papers.arxiv_2409_11181.Prelims
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Sphere.Connected
public import TauCeti.Geometry.Manifold.VectorField.Regularity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Canonical Manifold Retraction and Vector-Transport Witnesses

This module constructs canonical retractions, vector transports, and retraction distance bounds on
three standard classes of Riemannian manifolds:

1. **Flat Euclidean spaces**: `euclidRetr`, `euclidTrans`, `isRetraction_euclid`,
   `isVectorTransport_euclid`, `isIsometricVectorTransport_euclid`, and
   `hasRetractionDistBound_euclid`.
2. **Complete Riemannian exponential retractions**: `isRetraction_riemannianExp` and
   `hasRetractionDistBound_riemannianExp`.
3. **Curved unit spheres `Metric.sphere 0 1`**: radial projection retraction `sphereRadialRetr` and
   differentiated-retraction / Schild isometric transport `sphereSchildTrans`, together with
   `isRetraction_sphereRadial`, `isIsometricVectorTransport_sphereSchild`,
   `hasRetractionDistBound_sphereRadial` (chordal metric), and `riemannianDist_sphereRadialRetr_le`
   (intrinsic Riemannian metric).

## Main declarations

* `Papers.arxiv_2409_11181.euclidRetr`, `Papers.arxiv_2409_11181.euclidTrans`,
  `Papers.arxiv_2409_11181.isRetraction_euclid`,
  `Papers.arxiv_2409_11181.isVectorTransport_euclid`,
  `Papers.arxiv_2409_11181.isIsometricVectorTransport_euclid`,
  `Papers.arxiv_2409_11181.hasRetractionDistBound_euclid`.
* `Papers.arxiv_2409_11181.isRetraction_riemannianExp`,
  `Papers.arxiv_2409_11181.hasRetractionDistBound_riemannianExp`.
* `Papers.arxiv_2409_11181.sphereRadialRetr`, `Papers.arxiv_2409_11181.sphereSchildTrans`,
  `Papers.arxiv_2409_11181.isRetraction_sphereRadial`,
  `Papers.arxiv_2409_11181.isIsometricVectorTransport_sphereSchild`,
  `Papers.arxiv_2409_11181.hasRetractionDistBound_sphereRadial`,
  `Papers.arxiv_2409_11181.riemannianDist_sphereRadialRetr_le`.

## Source correspondence

Supports the canonical manifold instantiations of Section 2, Section 3, and Section 4 of
`Manuscript.tex`
(`arXiv:2409.11181`).

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Filter Manifold Metric Module Set TauCeti TauCeti.Manifold VariationalAnalysis
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2409_11181

/-! ### 1. Flat Euclidean retraction and vector transport -/

section EuclideanWitness

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Canonical Euclidean retraction `R_x(η) = x + η` on a real inner product space. -/
def euclidRetr (x : F) (η : TangentSpace 𝓘(ℝ, F) x) : F :=
  x + tangentSpaceCastModel 𝓘(ℝ, F) x η

/-- Definitional unfolding of `euclidRetr`. -/
theorem euclidRetr_def (x : F) (η : TangentSpace 𝓘(ℝ, F) x) :
    euclidRetr F x η = x + tangentSpaceCastModel 𝓘(ℝ, F) x η := rfl

/-- Canonical Euclidean identity vector transport `T_η ξ = ξ`. -/
def euclidTrans (x : F) (η : TangentSpace 𝓘(ℝ, F) x) :
    TangentSpace 𝓘(ℝ, F) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, F) (euclidRetr F x η) :=
  (tangentSpaceCast 𝓘(ℝ, F) x (euclidRetr F x η)).toLinearMap

/-- Definitional unfolding of `euclidTrans`. -/
@[simp]
theorem euclidTrans_apply (x : F) (η ξ : TangentSpace 𝓘(ℝ, F) x) :
    euclidTrans F x η ξ = tangentSpaceCast 𝓘(ℝ, F) x (euclidRetr F x η) ξ := rfl

/-- `euclidRetr` is a smooth retraction on `F`. -/
theorem isRetraction_euclid : IsRetraction 𝓘(ℝ, F) F (euclidRetr F) := by
  refine ⟨?_, fun x ↦ by simp [euclidRetr], fun x v ↦ ?_⟩
  · have hp : ContMDiff 𝓘(ℝ, F).tangent 𝓘(ℝ, F) ∞
        (fun z : TangentBundle 𝓘(ℝ, F) F ↦ z.proj) := Bundle.contMDiff_proj _
    have hs : ContMDiff 𝓘(ℝ, F).tangent 𝓘(ℝ, F) ∞
        (fun z : TangentBundle 𝓘(ℝ, F) F ↦ tangentSpaceCastModel 𝓘(ℝ, F) z.proj z.2) :=
      contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F)
    exact hp.add hs
  · have hfun : (fun u : F ↦ euclidRetr F x ((tangentSpaceCastModel 𝓘(ℝ, F) x).symm u)) =
        fun u : F ↦ x + u := by
      ext u
      simp [euclidRetr]
    have hder_aux : ∀ (g : F → F) (q : F) (_ : q = g 0) (_ : g = fun u : F ↦ x + u)
        (w₀ : TangentSpace 𝓘(ℝ, F) 0),
        tangentSpaceCast 𝓘(ℝ, F) q x (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) g 0 w₀) =
          (tangentSpaceCastModel 𝓘(ℝ, F) x).symm
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) 0 w₀) := by
      rintro _ _ rfl rfl w₀
      have hfd : fderiv ℝ (fun u : F ↦ x + u) 0 = ContinuousLinearMap.id ℝ F :=
        ((hasFDerivAt_id (0 : F)).const_add x).fderiv
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hfd, ContinuousLinearMap.id_apply]
      rfl
    have heq : (tangentSpaceCastModel 𝓘(ℝ, F) x).symm
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) 0 (tangentSpaceCastModel 𝓘(ℝ, F) x v)) = v :=
      (tangentSpaceCastModel 𝓘(ℝ, F) x).symm_apply_apply v
    exact (hder_aux _ _ (by simp [euclidRetr]) hfun _).trans heq

/-- `euclidTrans` is a smooth vector transport on `F`. -/
theorem isVectorTransport_euclid :
    IsVectorTransport 𝓘(ℝ, F) F (euclidRetr F) (euclidTrans F) := by
  refine ⟨fun z₀ ↦ ?_, fun x ξ ↦ rfl⟩
  rw [Bundle.contMDiffAt_totalSpace_iff]
  have hprod := Bundle.contMDiffAt_totalSpace_prod_iff.mp
    (contMDiffAt_id (I := 𝓘(ℝ, F).prod 𝓘(ℝ, F × F)) (n := ∞) (x := z₀))
  refine ⟨(isRetraction_euclid F).contMDiff.contMDiffAt.comp z₀ hprod.1, ?_⟩
  have hsnd : ContMDiffAt (𝓘(ℝ, F).prod 𝓘(ℝ, F × F)) 𝓘(ℝ, F) ∞
      (fun z : Bundle.TotalSpace (F × F) (TangentSpace 𝓘(ℝ, F) ×ᵇ TangentSpace 𝓘(ℝ, F)) ↦
        tangentSpaceCastModel 𝓘(ℝ, F) z.proj z.2.2) z₀ :=
    (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F)).contMDiffAt.comp z₀ hprod.2
  refine hsnd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [trivializationAt_model_space_apply]
  rfl

/-- Under the standard vector-space Riemannian metric, `euclidTrans` is an isometric vector
transport. -/
theorem isIsometricVectorTransport_euclid
    [inst : RiemannianBundle (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    (hg : RiemannianBundle.g = (riemannianMetricVectorSpace F).toRiemannianMetric) :
    IsIsometricVectorTransport 𝓘(ℝ, F) F (euclidRetr F) (euclidTrans F) := by
  refine ⟨isVectorTransport_euclid F, fun x η ξ ζ ↦ ?_⟩
  obtain ⟨_⟩ := inst
  subst hg
  exact rfl

/-- Under the standard vector-space Riemannian metric, `euclidRetr` satisfies
`HasRetractionDistBound` with `κ = 1`. -/
theorem hasRetractionDistBound_euclid
    [inst : RiemannianBundle (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    (hg : RiemannianBundle.g = (riemannianMetricVectorSpace F).toRiemannianMetric) :
    HasRetractionDistBound 𝓘(ℝ, F) F (euclidRetr F) 1 := by
  refine ⟨one_pos, fun x η ↦ ?_⟩
  obtain ⟨_⟩ := inst
  subst hg
  rw [euclidRetr_def, dist_eq_norm, add_sub_cancel_left, one_mul]
  exact norm_tangentSpace_vectorSpace.symm.le

end EuclideanWitness

/-! ### 2. Riemannian exponential retraction on complete manifolds -/

section ExponentialWitness

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- On a complete Riemannian manifold, the exponential map `riemannianExp I M` is a smooth
retraction. -/
theorem isRetraction_riemannianExp : IsRetraction I M (riemannianExp I M) := by
  have hsmooth : ContMDiff I.tangent I ∞
      (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.2) := by
    rw [← contMDiffOn_univ]
    have huniv : {z : TangentBundle I M | z.2 ∈ expDomain I M z.proj} = Set.univ :=
      Set.eq_univ_iff_forall.2 fun z ↦ by
        change z.2 ∈ expDomain I M z.proj
        rw [expDomain_eq_univ_of_completeSpace (I := I) z.proj]
        exact Set.mem_univ _
    simpa only [huniv] using contMDiffOn_riemannianExp_tangentBundle (I := I) (M := M)
  refine ⟨hsmooth, riemannianExp_zero, fun x v ↦ ?_⟩
  have hcast : ∀ (y : M), x = y → tangentSpaceCast I y x v = v := by
    rintro _ rfl; rfl
  have hexp_d : HasMFDerivAt 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x)
      ((tangentSpaceCastModel I x).symm 0)
      (NormedSpace.fromTangentSpace (0 : TangentSpace I x)).toContinuousLinearMap := by
    rw [map_zero]
    exact hasMFDerivAt_riemannianExp_zero x
  have hcast_d : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I x)
      (fun u : E ↦ (tangentSpaceCastModel I x).symm u) 0
      (tangentSpaceCastModel I x).symm.toContinuousLinearMap :=
    (tangentSpaceCastModel I x).symm.toContinuousLinearMap.hasMFDerivAt
  have hcomp : HasMFDerivAt 𝓘(ℝ, E) I
      (fun u : E ↦ riemannianExp I M x ((tangentSpaceCastModel I x).symm u)) 0
      ((NormedSpace.fromTangentSpace (0 : TangentSpace I x)).toContinuousLinearMap.comp
        (tangentSpaceCastModel I x).symm.toContinuousLinearMap) :=
    hexp_d.comp 0 hcast_d
  have hmf : mfderiv 𝓘(ℝ, E) I
      (fun u : E ↦ riemannianExp I M x ((tangentSpaceCastModel I x).symm u)) 0
      (tangentSpaceCastModel I x v) =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : TangentSpace I x)
        ((tangentSpaceCastModel I x).symm (tangentSpaceCastModel I x v)) :=
    DFunLike.congr_fun hcomp.mfderiv (tangentSpaceCastModel I x v)
  rw [ContinuousLinearEquiv.symm_apply_apply] at hmf
  exact (congrArg (tangentSpaceCast I (riemannianExp I M x 0) x) hmf).trans
    (hcast (riemannianExp I M x 0) (riemannianExp_zero x).symm)

omit [CompleteSpace M] in
/-- On a complete Riemannian manifold, the exponential map satisfies `HasRetractionDistBound` with
`κ = 1`. -/
theorem hasRetractionDistBound_riemannianExp :
    HasRetractionDistBound I M (riemannianExp I M) 1 := by
  refine ⟨one_pos, fun x η ↦ ?_⟩
  rw [one_mul, dist_comm]
  exact dist_riemannianExp_le x η

end ExponentialWitness

/-! ### 3. Radial retraction and Schild transport on the unit sphere `Metric.sphere 0 1` -/

section SphereWitness

section SphereLocal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (Module.finrank ℝ E = n + 1)]

private lemma sphere_coe_inner_self (p : Metric.sphere (0 : E) 1) :
    inner ℝ (p : E) (p : E) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]

private lemma sphere_radial_norm_sq (p : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p) :
    ‖(p : E) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v‖ ^ 2 =
      1 + ‖mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_eq_of_mem_sphere p, one_pow,
    inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, add_zero]

private lemma sphere_radial_ne_zero (p : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p) :
    (p : E) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v ≠ 0 := by
  intro h0
  have hsq := sphere_radial_norm_sq p v
  rw [h0, norm_zero, sq, mul_zero] at hsq
  linarith [sq_nonneg ‖mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v‖]

end SphereLocal

/-- Radial projective retraction `R_p(v) = (p + dι_p v) / ‖p + dι_p v‖` on `Metric.sphere 0 1`. -/
def sphereRadialRetr (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] (p : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p) :
    Metric.sphere (0 : E) 1 :=
  ⟨‖(p : E) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v‖⁻¹ •
      ((p : E) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v),
    by exact mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (sphere_radial_ne_zero p v))⟩

/-- Ambient coordinates of `sphereRadialRetr`. -/
@[simp]
theorem coe_sphereRadialRetr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (p : Metric.sphere (0 : E) 1) [Fact (Module.finrank ℝ E = n + 1)] (v : TangentSpace (𝓡 n) p) :
    (sphereRadialRetr E p v : E) =
      ‖(p : E) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v‖⁻¹ •
        ((p : E) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v) := rfl

/-- Zero-tangent identity `sphereRadialRetr E p 0 = p`. -/
@[simp]
theorem sphereRadialRetr_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (p : Metric.sphere (0 : E) 1) [Fact (Module.finrank ℝ E = n + 1)] :
    sphereRadialRetr E p (0 : TangentSpace (𝓡 n) p) = p := by
  ext
  rw [coe_sphereRadialRetr, map_zero, add_zero, norm_eq_of_mem_sphere p, inv_one, one_smul]

/-- `sphereRadialRetr` is a smooth retraction on the unit sphere `Metric.sphere 0 1`. -/
theorem isRetraction_sphereRadial (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] :
    IsRetraction (𝓡 n) (Metric.sphere (0 : E) 1) (sphereRadialRetr E) := by
  let g : TangentBundle (𝓡 n) (Metric.sphere (0 : E) 1) → E :=
    fun z ↦ (z.proj : E) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) z.proj z.2
  have hg_smooth : ContMDiff (𝓡 n).tangent 𝓘(ℝ, E) ∞ g :=
    (contMDiff_coe_sphere.comp (Bundle.contMDiff_proj _)).add
      ((contMDiff_coe_sphere (E := E) (n := n) (m := ω)).contMDiff_mvfderiv_apply le_top)
  have hg_norm : ContMDiff (𝓡 n).tangent 𝓘(ℝ) ∞ (fun z ↦ ‖g z‖) := fun z ↦
    (contDiffAt_norm ℝ (n := ∞) (sphere_radial_ne_zero z.proj z.2)).contMDiffAt.comp z
      (hg_smooth z)
  have hg_inv : ContMDiff (𝓡 n).tangent 𝓘(ℝ) ∞ (fun z ↦ ‖g z‖⁻¹) := fun z ↦
    (contDiffAt_inv ℝ (norm_ne_zero_iff.2 (sphere_radial_ne_zero z.proj z.2))).contMDiffAt.comp
      z (hg_norm z)
  have hs_retr : ContMDiff (𝓡 n).tangent (𝓡 n) ∞
      (fun z : TangentBundle (𝓡 n) (Metric.sphere (0 : E) 1) ↦ sphereRadialRetr E z.proj z.2) :=
    (hg_inv.smul hg_smooth).codRestrict_sphere _
  refine ⟨hs_retr, fun p ↦ sphereRadialRetr_zero p, fun p v ↦ ?_⟩
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
    (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p).comp
      (tangentSpaceCastModel (𝓡 n) p).symm.toContinuousLinearMap
  have hL0 : L (0 : EuclideanSpace ℝ (Fin n)) = 0 := map_zero L
  have hnsq := ((hasStrictFDerivAt_norm_sq (L (0 : EuclideanSpace ℝ (Fin n)))).hasFDerivAt.comp
    (0 : EuclideanSpace ℝ (Fin n)) L.hasFDerivAt).const_add 1
  have hsqrt1 : (1 : ℝ) + ((fun x : E ↦ ‖x‖ ^ 2) ∘ ⇑L) (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
    change 1 + ‖L (0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1
    rw [hL0, norm_zero]; norm_num
  have hnorm_d := (Real.hasDerivAt_sqrt (by rw [hsqrt1]; exact one_ne_zero)).comp_hasFDerivAt
    (0 : EuclideanSpace ℝ (Fin n)) hnsq
  have hinv_d := (hasDerivAt_inv
    (by change Real.sqrt (1 + _) ≠ 0
        rw [hsqrt1, Real.sqrt_one]; exact one_ne_zero)).comp_hasFDerivAt
    (0 : EuclideanSpace ℝ (Fin n)) hnorm_d
  have hadd_d : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (p : E) + L u) L 0 :=
    L.hasFDerivAt.const_add (p : E)
  have hprod_d : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin n) ↦ (Real.sqrt (1 + ‖L u‖ ^ 2))⁻¹ • ((p : E) + L u))
      L 0 := by
    refine (hinv_d.smul hadd_d).congr_fderiv ?_
    ext u
    rw [hL0]
    simp
  have hcoe_eq : (fun u : EuclideanSpace ℝ (Fin n) ↦
      (sphereRadialRetr E p ((tangentSpaceCastModel (𝓡 n) p).symm u) : E)) =
      fun u ↦ (Real.sqrt (1 + ‖L u‖ ^ 2))⁻¹ • ((p : E) + L u) := by
    ext u
    rw [coe_sphereRadialRetr, norm_eq_sqrt_real_inner, real_inner_self_eq_norm_sq,
      sphere_radial_norm_sq]
    rfl
  have hcoe_md : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E)
      (((↑) : Metric.sphere (0 : E) 1 → E) ∘
        fun u ↦ sphereRadialRetr E p ((tangentSpaceCastModel (𝓡 n) p).symm u)) 0
      (L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin n)) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) (p : E)) :=
    (hasMFDerivAt_iff_hasFDerivAt.2 hprod_d).congr_of_eventuallyEq
      (Eventually.of_forall (congrFun hcoe_eq))
  have hretr_at : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
      (fun u ↦ sphereRadialRetr E p ((tangentSpaceCastModel (𝓡 n) p).symm u)) 0 := by
    have hproj : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n).tangent ∞
        (fun u : EuclideanSpace ℝ (Fin n) ↦
          TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p ((tangentSpaceCastModel (𝓡 n) p).symm u)) :=
      contMDiff_tangentBundle_mk_constBase (I := 𝓡 n) (M := Metric.sphere (0 : E) 1)
        (contMDiff_id (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (n := ∞)) p
    exact ((hs_retr.comp hproj) 0).mdifferentiableAt (by simp)
  have hinc_md : HasMFDerivAt (𝓡 n) 𝓘(ℝ, E) ((↑) : Metric.sphere (0 : E) 1 → E)
      (sphereRadialRetr E p ((tangentSpaceCastModel (𝓡 n) p).symm 0))
      (mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : Metric.sphere (0 : E) 1 → E)
        (sphereRadialRetr E p ((tangentSpaceCastModel (𝓡 n) p).symm 0))) :=
    ((contMDiff_coe_sphere (m := 1) _).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hcomp_md := hinc_md.comp 0 hretr_at.hasMFDerivAt
  have huniq := DFunLike.congr_fun (hasMFDerivAt_unique hcomp_md hcoe_md)
    (tangentSpaceCastModel (𝓡 n) p v)
  have hmvf_lhs :
      mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p
        (tangentSpaceCast (𝓡 n) (sphereRadialRetr E p 0) p
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
            (fun u ↦ sphereRadialRetr E p ((tangentSpaceCastModel (𝓡 n) p).symm u)) 0
            (tangentSpaceCastModel (𝓡 n) p v))) =
      mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v := by
    let f : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : E) 1 :=
      fun u ↦ sphereRadialRetr E p ((tangentSpaceCastModel (𝓡 n) p).symm u)
    let df := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) f 0 (tangentSpaceCastModel (𝓡 n) p v)
    have hcast_simple : ∀ (q : Metric.sphere (0 : E) 1) (_ : q = p) (w : TangentSpace (𝓡 n) q),
        mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p (tangentSpaceCast (𝓡 n) q p w) =
          mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : Metric.sphere (0 : E) 1 → E) q w := by
      rintro _ rfl w; exact mvfderiv_apply_eq_mfderiv_apply _ _ w
    have hcongr : ∀ (a b : Metric.sphere (0 : E) 1) (_ : a = b) (w : TangentSpace (𝓡 n) a),
        mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : Metric.sphere (0 : E) 1 → E) a w =
          mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : Metric.sphere (0 : E) 1 → E) b
            (tangentSpaceCast (𝓡 n) a b w) := by rintro _ _ rfl w; rfl
    have hg : ∀ (a : TangentSpace (𝓡 n) p) (_ : a = 0),
        tangentSpaceCast (𝓡 n) (sphereRadialRetr E p 0) (sphereRadialRetr E p a) df = df := by
      rintro _ rfl; rfl
    change mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p
      (tangentSpaceCast (𝓡 n) (sphereRadialRetr E p 0) p df) = _
    rw [hcast_simple (sphereRadialRetr E p 0) (sphereRadialRetr_zero p) df,
      hcongr _ _ (by simp [f] : sphereRadialRetr E p 0 = f 0) df, hg _ (map_zero _)]
    exact huniq
  exact injective_mvfderiv_subtypeVal_sphere p hmvf_lhs

private lemma sphere_radial_inner_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (p : Metric.sphere (0 : E) 1)
    (η : TangentSpace (𝓡 n) p) :
    0 < 1 + inner ℝ (p : E) (sphereRadialRetr E p η : E) := by
  rw [coe_sphereRadialRetr, real_inner_smul_right, inner_add_right, sphere_coe_inner_self,
    inner_coe_mvfderiv_subtypeVal_sphere, add_zero, mul_one]
  have hpos : 0 < ‖(p : E) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p η‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 (sphere_radial_ne_zero p η))
  linarith

private lemma sphere_schild_mem_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (p : Metric.sphere (0 : E) 1)
    (η : TangentSpace (𝓡 n) p) (ξ : TangentSpace (𝓡 n) p) :
    let q := sphereRadialRetr E p η
    let w := mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p ξ
    w - (inner ℝ (q : E) w / (1 + inner ℝ (p : E) (q : E))) • ((p : E) + (q : E)) ∈
      (ℝ ∙ (q : E))ᗮ := by
  intro q w
  have hcomm : inner ℝ (q : E) (p : E) = inner ℝ (p : E) (q : E) := real_inner_comm _ _
  have hpos : 1 + inner ℝ (p : E) (q : E) ≠ 0 := (sphere_radial_inner_pos p η).ne'
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_smul_right,
    inner_add_right, hcomm, sphere_coe_inner_self]
  field_simp [hpos]
  ring

/-- Differentiated retraction / Schild isometric vector transport along `sphereRadialRetr` on
`Metric.sphere 0 1`: in ambient coordinates,
`w ↦ w - (⟪q, w⟫ / (1 + ⟪p, q⟫)) • (p + q)` where `q = sphereRadialRetr E p η`. -/
def sphereSchildTrans (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] (p : Metric.sphere (0 : E) 1) (η : TangentSpace (𝓡 n) p) :
    TangentSpace (𝓡 n) p →ₗ[ℝ] TangentSpace (𝓡 n) (sphereRadialRetr E p η) where
  toFun ξ := (sphereTangentEquiv (sphereRadialRetr E p η)).symm
    ⟨mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p ξ -
      (inner ℝ (sphereRadialRetr E p η : E)
          (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p ξ) /
        (1 + inner ℝ (p : E) (sphereRadialRetr E p η : E))) •
        ((p : E) + (sphereRadialRetr E p η : E)),
      by exact sphere_schild_mem_orth p η ξ⟩
  map_add' ξ ζ := by
    apply (sphereTangentEquiv (sphereRadialRetr E p η)).injective
    apply Subtype.ext
    simp only [map_add, LinearIsometryEquiv.apply_symm_apply, Submodule.coe_add, inner_add_right,
      add_div, add_smul]
    abel
  map_smul' c ξ := by
    apply (sphereTangentEquiv (sphereRadialRetr E p η)).injective
    apply Subtype.ext
    dsimp only [RingHom.id_apply]
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.map_smul,
      LinearIsometryEquiv.apply_symm_apply]
    simp only [SetLike.val_smul, map_smul, real_inner_smul_right, smul_sub, smul_smul,
      mul_div_assoc]

/-- Ambient coordinates of `sphereSchildTrans`. -/
theorem mvfderiv_coe_sphereSchildTrans {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (p : Metric.sphere (0 : E) 1) [Fact (Module.finrank ℝ E = n + 1)]
    (η ξ : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) (sphereRadialRetr E p η)
        (sphereSchildTrans E p η ξ) =
      mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p ξ -
        (inner ℝ (sphereRadialRetr E p η : E)
            (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p ξ) /
          (1 + inner ℝ (p : E) (sphereRadialRetr E p η : E))) •
          ((p : E) + (sphereRadialRetr E p η : E)) := by
  rw [mvfderiv_apply_eq_mfderiv_apply, ← coe_sphereTangentEquiv_apply]
  exact congrArg Subtype.val ((sphereTangentEquiv (sphereRadialRetr E p η)).apply_symm_apply _)

/-- `sphereSchildTrans` is an isometric vector transport associated with `sphereRadialRetr` on
`Metric.sphere 0 1`. -/
theorem isIsometricVectorTransport_sphereSchild (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] :
    IsIsometricVectorTransport (𝓡 n) (Metric.sphere (0 : E) 1)
      (sphereRadialRetr E) (sphereSchildTrans E) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  refine ⟨⟨?_, fun p ξ ↦ ?_⟩, fun p η ξ ζ ↦ ?_⟩
  · -- Smoothness on `TM ⊕ TM` by expanding in an orthonormal basis of `E`
    let b := stdOrthonormalBasis ℝ E
    let TT := Bundle.TotalSpace (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      ((TangentSpace (𝓡 n) : Metric.sphere (0 : E) 1 → Type _) ×ᵇ
        (TangentSpace (𝓡 n) : Metric.sphere (0 : E) 1 → Type _))
    let TI := (𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    let base : TT → Metric.sphere (0 : E) 1 := fun z ↦ sphereRadialRetr E z.proj z.2.1
    have hq_smooth : ContMDiff TI (𝓡 n) ∞ base := fun z₀ ↦ by
      have hprod := Bundle.contMDiffAt_totalSpace_prod_iff.mp
        (contMDiffAt_id (I := TI) (n := ∞) (x := z₀))
      exact (isRetraction_sphereRadial E n).contMDiff.contMDiffAt.comp z₀ hprod.1
    have hp_coe : ContMDiff TI 𝓘(ℝ, E) ∞ (fun z : TT ↦ (z.proj : E)) :=
      contMDiff_coe_sphere.comp (Bundle.contMDiff_proj _)
    have hq_coe : ContMDiff TI 𝓘(ℝ, E) ∞ (fun z : TT ↦ (base z : E)) :=
      contMDiff_coe_sphere.comp hq_smooth
    have hw_smooth : ContMDiff TI 𝓘(ℝ, E) ∞
        (fun z : TT ↦ mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) z.proj z.2.2) :=
      fun z₀ ↦ by
        have hprod := Bundle.contMDiffAt_totalSpace_prod_iff.mp
          (contMDiffAt_id (I := TI) (n := ∞) (x := z₀))
        have hm := ((contMDiff_coe_sphere (E := E) (n := n) (m := ω)).contMDiff_mvfderiv_apply
          (m := ∞) le_top).contMDiffAt (x := ⟨z₀.proj, z₀.2.2⟩)
        exact hm.comp z₀ hprod.2
    let W : TT → E := fun z ↦
      let w := mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) z.proj z.2.2
      w - (inner ℝ (base z : E) w / (1 + inner ℝ (z.proj : E) (base z : E))) •
        ((z.proj : E) + (base z : E))
    have hW_smooth : ContMDiff TI 𝓘(ℝ, E) ∞ W := by
      have hden : ContMDiff TI 𝓘(ℝ) ∞ (fun z : TT ↦ 1 + inner ℝ (z.proj : E) (base z : E)) :=
        contMDiff_const.add ((contDiff_inner (𝕜 := ℝ)).contMDiff.comp (hp_coe.prodMk_space hq_coe))
      have hden_ne : ∀ z : TT, 1 + inner ℝ (z.proj : E) (base z : E) ≠ 0 :=
        fun z ↦ (sphere_radial_inner_pos z.proj z.2.1).ne'
      have hcoef : ContMDiff TI 𝓘(ℝ) ∞
          (fun z : TT ↦ inner ℝ (base z : E)
            (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) z.proj z.2.2) /
            (1 + inner ℝ (z.proj : E) (base z : E))) :=
        (((contDiff_inner (𝕜 := ℝ)).contMDiff.comp (hq_coe.prodMk_space hw_smooth)).mul
          fun z ↦ (contDiffAt_inv ℝ (hden_ne z)).contMDiffAt.comp z (hden z)).congr
          fun _ ↦ div_eq_mul_inv _ _
      exact hw_smooth.sub (hcoef.smul (hp_coe.add hq_coe))
    let gradBasis : Fin (Module.finrank ℝ E) →
        ∀ x : Metric.sphere (0 : E) 1, TangentSpace (𝓡 n) x := fun i x ↦
      mgradient (𝓡 n) (fun y : Metric.sphere (0 : E) 1 ↦ inner ℝ (b i) (y : E)) x
    have hgrad_smooth : ∀ i, ContMDiff (𝓡 n) (𝓡 n).tangent ∞
        (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x (gradBasis i x)) := fun i ↦ by
      have hf : ContMDiff (𝓡 n) 𝓘(ℝ) ω
          (fun y : Metric.sphere (0 : E) 1 ↦ inner ℝ (b i) (y : E)) :=
        ((innerSL ℝ (b i)).contDiff.contMDiff.comp contMDiff_coe_sphere)
      exact contMDiff_mgradient (I := 𝓡 n) (n := ∞) (hf.of_le le_top)
    have hsum_smooth : ContMDiff TI (𝓡 n).tangent ∞
        (fun z : TT ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (base z)
          (∑ i : Fin (Module.finrank ℝ E), inner ℝ (b i) (W z) • gradBasis i (base z))) :=
      ContMDiff.sum_sectionAlong Finset.univ _ hq_smooth fun i _ ↦
        (((innerSL ℝ (b i)).contDiff.contMDiff.of_le le_top).comp hW_smooth).smul_totalSpace
          ((hgrad_smooth i).comp hq_smooth)
    refine hsum_smooth.congr fun z ↦ ?_
    ext
    · rfl
    · refine heq_of_eq ?_
      apply injective_mvfderiv_subtypeVal_sphere (base z)
      rw [mvfderiv_coe_sphereSchildTrans]
      simp only [map_sum, map_smul, gradBasis, mvfderiv_coe_mgradient_inner_coe_sphere,
        smul_sub, Finset.sum_sub_distrib]
      have horth : inner ℝ (base z : E) (W z) = 0 := by
        have hmem := sphere_schild_mem_orth z.proj z.2.1 z.2.2
        rwa [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
      have hsum1 : ∑ i : Fin (Module.finrank ℝ E), inner ℝ (b i) (W z) • b i = W z :=
        b.sum_repr' (W z)
      have hsum2 : ∑ i : Fin (Module.finrank ℝ E),
          inner ℝ (b i) (W z) • inner ℝ (b i) (base z : E) • (base z : E) = 0 := by
        have hfactor : ∀ i,
            inner ℝ (b i) (W z) • inner ℝ (b i) (base z : E) • (base z : E) =
              (inner ℝ (b i) (W z) * inner ℝ (b i) (base z : E)) • (base z : E) := fun i ↦ by
          rw [smul_smul]
        simp_rw [hfactor, ← Finset.sum_smul]
        have hparseval : ∑ i : Fin (Module.finrank ℝ E),
            inner ℝ (b i) (W z) * inner ℝ (b i) (base z : E) =
            inner ℝ (W z) (base z : E) := by
          rw [Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (W z) (b i)]]
          exact b.sum_inner_mul_inner (W z) (base z : E)
        rw [hparseval, real_inner_comm (base z : E) (W z), horth, zero_smul]
      rw [hsum1, hsum2, sub_zero]
  · apply injective_mvfderiv_subtypeVal_sphere (sphereRadialRetr E p 0)
    have hcast_mvf : ∀ (q : Metric.sphere (0 : E) 1) (hq : p = q) (u : TangentSpace (𝓡 n) p),
        mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) q (tangentSpaceCast (𝓡 n) p q u) =
          mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p u := by
      rintro _ rfl u; rfl
    rw [mvfderiv_coe_sphereSchildTrans, hcast_mvf _ (sphereRadialRetr_zero p).symm,
      sphereRadialRetr_zero, inner_coe_mvfderiv_subtypeVal_sphere, zero_div, zero_smul, sub_zero]
  · rw [inner_tangentSpace_sphere, mvfderiv_coe_sphereSchildTrans, mvfderiv_coe_sphereSchildTrans,
      inner_tangentSpace_sphere]
    set q := (sphereRadialRetr E p η : E)
    set w₁ := mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p ξ
    set w₂ := mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p ζ
    set c : ℝ := 1 + inner ℝ (p : E) q
    have hc : c ≠ 0 := (sphere_radial_inner_pos p η).ne'
    have hpp : inner ℝ (p : E) (p : E) = 1 := sphere_coe_inner_self p
    have hqq : inner ℝ q q = 1 := sphere_coe_inner_self (sphereRadialRetr E p η)
    have hpw1 : inner ℝ (p : E) w₁ = 0 := inner_coe_mvfderiv_subtypeVal_sphere p ξ
    have hpw2 : inner ℝ (p : E) w₂ = 0 := inner_coe_mvfderiv_subtypeVal_sphere p ζ
    have hqp : inner ℝ q (p : E) = inner ℝ (p : E) q := real_inner_comm _ _
    have hpq_norm : inner ℝ ((p : E) + q) ((p : E) + q) = 2 * c := by
      rw [inner_add_left, inner_add_right, inner_add_right, hpp, hqq, hqp]
      dsimp only [c]
      ring
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      inner_add_right, inner_add_left,
      real_inner_comm (p : E) w₁, hpw1, hpw2, hpq_norm,
      real_inner_comm w₁ q, zero_add, zero_add]
    field_simp [hc]
    ring

/-- Under the ambient chordal metric on `Metric.sphere 0 1`, `sphereRadialRetr` satisfies
`HasRetractionDistBound` with `κ = 1`. -/
theorem hasRetractionDistBound_sphereRadial (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] :
    HasRetractionDistBound (𝓡 n) (Metric.sphere (0 : E) 1) (sphereRadialRetr E) 1 := by
  refine ⟨one_pos, fun p v ↦ ?_⟩
  rw [one_mul, Subtype.dist_eq, dist_eq_norm, norm_tangentSpace_sphere]
  set w := mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v
  set r : ℝ := ‖(p : E) + w‖
  have hr_sq : r ^ 2 = 1 + ‖w‖ ^ 2 := sphere_radial_norm_sq p v
  have hr_pos : 0 < r := norm_pos_iff.2 (sphere_radial_ne_zero p v)
  have hr_ge1 : 1 ≤ r := by
    have h1 : (1 : ℝ) ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg ‖w‖]
    exact (sq_le_sq₀ zero_le_one hr_pos.le).1 h1
  have hinner : inner ℝ (sphereRadialRetr E p v : E) (p : E) = r⁻¹ := by
    rw [coe_sphereRadialRetr, real_inner_smul_left, inner_add_left, sphere_coe_inner_self,
      real_inner_comm (p : E) (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v),
      inner_coe_mvfderiv_subtypeVal_sphere, add_zero, mul_one]
  have hsq : ‖(sphereRadialRetr E p v : E) - (p : E)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere (sphereRadialRetr E p v), norm_eq_of_mem_sphere p,
      hinner]
    have hdiff : 2 * ‖w‖ ^ 2 = 2 * (r ^ 2 - 1) := by linarith
    have halg : 1 ^ 2 - 2 * r⁻¹ + 1 ^ 2 = 2 * (r ^ 2 - 1) / (r * (r + 1)) := by
      have hr1 : r + 1 ≠ 0 := by linarith
      field_simp [hr_pos.ne', hr1]
      ring
    rw [halg, ← hdiff]
    have hden : 2 ≤ r * (r + 1) := by nlinarith
    exact div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith [sq_nonneg ‖w‖])
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Under the intrinsic Riemannian metric on the unit sphere `Sⁿ` (`1 ≤ n`), `sphereRadialRetr`
also satisfies `dist (sphereRadialRetr E p v) p ≤ ‖v‖` (`κ = 1`). -/
theorem riemannianDist_sphereRadialRetr_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (p : Metric.sphere (0 : E) 1) [NeZero n]
    [Fact (Module.finrank ℝ E = n + 1)] (v : TangentSpace (𝓡 n) p) :
    have : ConnectedSpace (Metric.sphere (0 : E) 1) := TauCeti.connectedSpace_sphere n
    @dist (Metric.sphere (0 : E) 1)
      (TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n) (Metric.sphere (0 : E) 1)).toDist
      (sphereRadialRetr E p v) p ≤ ‖v‖ := by
  have : ConnectedSpace (Metric.sphere (0 : E) 1) := TauCeti.connectedSpace_sphere n
  let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n) (Metric.sphere (0 : E) 1)
  have h_edist : @edist (Metric.sphere (0 : E) 1) ms.toEDist p (sphereRadialRetr E p v) ≤
      ENNReal.ofReal ‖v‖ := by
    let γ : ℝ → Metric.sphere (0 : E) 1 := fun t ↦ sphereRadialRetr E p (t • v)
    let w : E := mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v
    let a : ℝ := ‖w‖ ^ 2
    have hγ_smooth : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ := by
      have hray : ContMDiff 𝓘(ℝ) (𝓡 n).tangent ∞ (fun t : ℝ ↦
          (⟨p, t • v⟩ : TangentBundle (𝓡 n) (Metric.sphere (0 : E) 1))) :=
        contMDiff_tangentBundle_mk_constBase (I := 𝓡 n) (M := Metric.sphere (0 : E) 1)
          (J := 𝓘(ℝ)) (n := ∞)
          ((contMDiff_iff_contDiff.2 (contDiff_id.smul contDiff_const)).comp
            contMDiff_id) p
      exact (isRetraction_sphereRadial E n).contMDiff.comp hray
    have hvel_le : ∀ t : ℝ, ‖curveVelocity (𝓡 n) γ t‖ ≤ ‖v‖ := by
      intro t
      rw [norm_tangentSpace_sphere]
      let s : ℝ := 1 + a * t ^ 2
      have hs_pos : 0 < s := by positivity
      have hs_d : HasDerivAt (fun r : ℝ ↦ 1 + a * r ^ 2) (2 * a * t) t := by
        convert ((hasDerivAt_pow 2 t).const_mul a).const_add 1 using 1; ring
      have hsqrt_d : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 + a * r ^ 2))
          ((2 * a * t) / (2 * Real.sqrt s)) t := hs_d.sqrt hs_pos.ne'
      have hinv_d : HasDerivAt (fun r : ℝ ↦ (Real.sqrt (1 + a * r ^ 2))⁻¹)
          (-(a * t) / (s * Real.sqrt s)) t := by
        have hsqrt_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs_pos).ne'
        refine (hsqrt_d.inv hsqrt_ne).congr_deriv ?_
        change -(2 * a * t / (2 * Real.sqrt s)) / (Real.sqrt s) ^ 2 = -(a * t) / (s * Real.sqrt s)
        rw [Real.sq_sqrt hs_pos.le]; field_simp [hsqrt_ne]
      have hu_d : HasDerivAt (fun r : ℝ ↦ (p : E) + r • w) w t :=
        (((hasDerivAt_id' t).smul_const w).const_add (p : E)).congr_deriv (one_smul ℝ w)
      have hcoe_eq : (fun r : ℝ ↦ (γ r : E)) =
          fun r ↦ (Real.sqrt (1 + a * r ^ 2))⁻¹ • ((p : E) + r • w) := by
        ext r; change (sphereRadialRetr E p (r • v) : E) = _
        rw [coe_sphereRadialRetr, map_smul, norm_eq_sqrt_real_inner, real_inner_self_eq_norm_sq,
          norm_add_sq_real, norm_eq_of_mem_sphere p, one_pow, real_inner_smul_right,
          inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, mul_zero, add_zero, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs]
        dsimp only [a, w]; rw [mul_comm (r ^ 2)]
      have hprod_d : HasDerivAt (fun r ↦ (γ r : E))
          ((Real.sqrt (1 + a * t ^ 2))⁻¹ • w + (-(a * t) / (s * Real.sqrt s)) • ((p : E) + t • w))
          t :=
        (hinv_d.smul hu_d).congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ by dsimp only [Pi.smul_apply]; exact congrFun hcoe_eq r)
      have hγ_md : MDifferentiableAt 𝓘(ℝ) (𝓡 n) γ t := (hγ_smooth t).mdifferentiableAt (by simp)
      have hcoe_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E)
          ((↑) : Metric.sphere (0 : E) 1 → E) (γ t) :=
        ((contMDiff_coe_sphere (n := n) (m := 1) (γ t)).mdifferentiableAt one_ne_zero)
      have hvel_eq : mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) (γ t)
          (curveVelocity (𝓡 n) γ t) =
          (-(a * t) / (s * Real.sqrt s)) • ((p : E) + t • w) + (Real.sqrt s)⁻¹ • w :=
        ((hasDerivAt_comp_curve hcoe_md (hasMFDerivAt_curveVelocity hγ_md)).unique
          hprod_d).trans (add_comm _ _)
      rw [hvel_eq]
      have hrewrite : (-(a * t) / (s * Real.sqrt s)) • ((p : E) + t • w) + (Real.sqrt s)⁻¹ • w =
          (s * Real.sqrt s)⁻¹ • ((-(a * t)) • (p : E) + w) := by
        have hsqrt_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs_pos).ne'
        have hs_ne : s ≠ 0 := hs_pos.ne'
        rw [smul_add, smul_add, smul_smul, smul_smul, add_assoc]
        refine congrArg₂ (· + ·) ?_ ?_
        · congr 1; field_simp [hs_ne, hsqrt_ne]
        · rw [← add_smul]; congr 1; field_simp [hs_ne, hsqrt_ne]; dsimp only [s]; ring
      rw [hrewrite, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by positivity))]
      have hvec_sq : ‖(-(a * t)) • (p : E) + w‖ ^ 2 = a * s := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          norm_eq_of_mem_sphere p, one_pow, mul_one, real_inner_smul_left,
          inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, mul_zero, add_zero]
        dsimp only [a, s]; ring
      have hvec_norm : ‖(-(a * t)) • (p : E) + w‖ = ‖w‖ * Real.sqrt s :=
        (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
          (by rw [mul_pow, Real.sq_sqrt hs_pos.le]; exact hvec_sq)
      rw [hvec_norm]
      have hsqrt_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs_pos).ne'
      have h1_le_s : 1 ≤ s := by dsimp only [s]; linarith [mul_nonneg (sq_nonneg ‖w‖) (sq_nonneg t)]
      calc (s * Real.sqrt s)⁻¹ * (‖w‖ * Real.sqrt s) = ‖w‖ / s := by
            field_simp [hs_pos.ne', hsqrt_ne]
        _ ≤ ‖w‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg w) zero_lt_one h1_le_s
        _ = ‖v‖ := by rw [div_one, norm_tangentSpace_sphere]
    let K : NNReal := ⟨‖v‖, norm_nonneg _⟩
    have hrm : @IsRiemannianManifold (EuclideanSpace ℝ (Fin n)) _ _ (EuclideanSpace ℝ (Fin n)) _
        (𝓡 n) (Metric.sphere (0 : E) 1) _ ms.toPseudoEMetricSpace _ _ :=
      @IsRiemannianManifold.mk (EuclideanSpace ℝ (Fin n)) _ _ (EuclideanSpace ℝ (Fin n)) _
        (𝓡 n) (Metric.sphere (0 : E) 1) _ ms.toPseudoEMetricSpace _ _ (fun _ _ ↦ rfl)
    have hlip := @TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le
      (EuclideanSpace ℝ (Fin n)) _ _ (EuclideanSpace ℝ (Fin n)) _ (𝓡 n)
      (Metric.sphere (0 : E) 1) ms.toPseudoEMetricSpace _ _ hrm
      γ Set.univ K Set.ordConnected_univ (fun t _ ↦ (hγ_smooth t).of_le (by simp))
      (fun t _ ↦ hvel_le t)
    have h01 := hlip (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    have hγ0 : γ 0 = p := by simp [γ, sphereRadialRetr_zero]
    have hγ1 : γ 1 = sphereRadialRetr E p v := by simp [γ]
    have hed : edist (0 : ℝ) 1 = 1 := by simp [edist_dist, Real.dist_eq]
    rw [hγ0, hγ1, hed, mul_one] at h01
    exact h01.trans_eq (ENNReal.ofReal_coe_nnreal (p := K)).symm
  change @dist (Metric.sphere (0 : E) 1) ms.toDist (sphereRadialRetr E p v) p ≤ ‖v‖
  rw [@dist_comm _ ms.toPseudoMetricSpace (sphereRadialRetr E p v) p]
  have h_le := @edist_le_ofReal (Metric.sphere (0 : E) 1) ms.toPseudoMetricSpace
    p (sphereRadialRetr E p v) ‖v‖ (norm_nonneg v)
  exact h_le.1 h_edist

end SphereWitness

end Papers.arxiv_2409_11181
end
