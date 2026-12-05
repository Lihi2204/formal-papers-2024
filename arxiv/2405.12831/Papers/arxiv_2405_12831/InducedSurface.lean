module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López, Adela
   Mihai, "Constant sectional curvature surfaces with a semi-symmetric non-metric connection",
   arXiv:2405.12831, https://arxiv.org/abs/2405.12831, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128795. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import Papers.arxiv_2405_12831.AmbientCurvature
public import Papers.arxiv_2405_12831.ImmersedSurface
public import TauCeti.Geometry.Manifold.Riemannian.Induced
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Induced Riemannian Manifolds of Regular Parametric Surfaces

This module builds the genuine induced Riemannian $2$-manifold structure for any smooth regular
surface parametrization $\sigma : \mathbb{R}^2 \to \mathbb{R}^3$ on an open parameter domain
$U : \mathrm{Opens}\,\mathbb{R}^2$ under standard Lean axioms, and bridges its intrinsic
semi-symmetric non-metric (snm) sectional curvature to the coordinate Gaussian and mean curvatures:

1. **Genuine Riemannian $2$-manifold**: `inducedSurfaceMetric`, `InducedSurface`
   (`TauCeti.WithMetric`), and the canonical isometric immersion `inducedSurfaceImmersion`
   (`TauCeti.IsIsometricImmersion`).
2. **Intrinsic sectional curvature**: `surfaceSnmSecCurvature` and
   `surfaceCanonicalSnmSecCurvature`, defined as the intrinsic `symmPlaneSectionalCurvature` of the
   $P^\top$-generated semi-symmetric non-metric connection on `InducedSurface`.
3. **Curvature bridges & Prop. 2.3 (`help0`)**: identification of intrinsic Levi-Civita sectional
   curvature and `immersedMeanCurvature` with `ParametricSurface.gaussCurvature` and
   `ParametricSurface.meanCurvature`, general `surfaceSnmSecCurvature_eq`
   ($K = \widetilde{K} + G - \langle P(\sigma p), N(p) \rangle H$), unit-normal, orthonormal-frame,
   and orthogonal-parameter specializations, equality characterization
   $K = \widetilde{K} \iff G = \langle P, N \rangle H$, translation invariance,
   and open-restriction invariance.

## Main declarations

* `injective_mvfderiv_sigma_restrict`.
* `inducedSurfaceMetric`, `inducedSurfaceMetric_def`, `inducedSurfaceMetric_inner`,
  `InducedSurface`, `instT2SpaceInducedSurface`.
* `inducedSurfaceImmersion`, `inducedSurfaceImmersion_def`, `inducedSurfaceImmersion_toWithMetric`,
  `isIsometricImmersion_inducedSurfaceImmersion`.
* `surfaceSnmSecCurvature`, `surfaceSnmSecCurvature_def`, `surfaceCanonicalSnmSecCurvature`,
  `surfaceCanonicalSnmSecCurvature_def`.
* `symmPlaneSectionalCurvature_leviCivita_inducedSurface_eq_gaussCurvature`,
  `immersedMeanCurvature_inducedSurface_eq_meanCurvature`, `gaussCurvature_add_const`.
* `surfaceSnmSecCurvature_eq`, `surfaceCanonicalSnmSecCurvature_eq`,
  `surfaceCanonicalSnmSecCurvature_eq_of_unit_normal`,
  `surfaceCanonicalSnmSecCurvature_eq_of_orthonormal`,
  `surfaceCanonicalSnmSecCurvature_eq_of_orthogonal_params`,
  `surfaceSnmSecCurvature_eq_ambient_iff`, `surfaceCanonicalSnmSecCurvature_eq_ambient_iff`,
  `surfaceCanonicalSnmSecCurvature_add_const`, `surfaceSnmSecCurvature_mono`,
  `surfaceCanonicalSnmSecCurvature_mono`.

## Source correspondence

- `arXiv:2405.12831v1` (`Manuscript-Aydin,Lopez,Mihai.tex`):
  - Sec. 2 (`\label{s2}`, Prop. 2.3, Remark `\label{re-23}`, line 240):
    `inducedSurfaceMetric`, `InducedSurface`, `inducedSurfaceImmersion`,
    `isIsometricImmersion_inducedSurfaceImmersion`, `surfaceSnmSecCurvature`,
    `surfaceCanonicalSnmSecCurvature`, `surfaceSnmSecCurvature_eq`,
    `surfaceCanonicalSnmSecCurvature_eq_of_unit_normal`,
    `surfaceCanonicalSnmSecCurvature_eq_of_orthonormal`,
    `surfaceCanonicalSnmSecCurvature_eq_of_orthogonal_params`,
    `surfaceSnmSecCurvature_eq_ambient_iff`, `surfaceCanonicalSnmSecCurvature_eq_ambient_iff`,
    `surfaceCanonicalSnmSecCurvature_add_const`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_12831

open Bundle CovariantDerivative Function Manifold Module PaperLib.Geometry.Riemannian
  ParametricSurface Set TauCeti.Manifold TopologicalSpace WithLp
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

section InducedManifold

private theorem contMDiff_sigma_restrict (U : TopologicalSpace.Opens E2) (σ : E2 → E3)
    (hσ : ContDiffOn ℝ ∞ σ U) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (fun p : U ↦ σ p.1) := fun p ↦
  ((hσ.contDiffAt (U.isOpen.mem_nhds p.2)).contMDiffAt).comp p (contMDiff_subtype_val p)

private def openParamTangentEquiv {U : TopologicalSpace.Opens E2} (p : U) :
    TangentSpace 𝓘(ℝ, E2) p ≃L[ℝ] E2 :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) p).trans (tangentSpaceCastModel 𝓘(ℝ, E2) p.1)

private theorem mvfderiv_sigma_restrict_apply (U : TopologicalSpace.Opens E2) (σ : E2 → E3)
    (hσ : ContDiffOn ℝ ∞ σ U) (p : U) (v : TangentSpace 𝓘(ℝ, E2) p) :
    mvfderiv 𝓘(ℝ, E2) (fun q : U ↦ σ q.1) p v =
      fderiv ℝ σ p.1 (openParamTangentEquiv p v) := by
  have hσd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) σ p.1 :=
    ((hσ.contDiffAt (U.isOpen.mem_nhds p.2)).differentiableAt (by simp)).mdifferentiableAt
  have hsub : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Subtype.val : U → E2) p :=
    (contMDiff_subtype_val (n := ∞) p).mdifferentiableAt (by simp)
  change NormedSpace.fromTangentSpace (σ p.1)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (σ ∘ Subtype.val) p v) = _
  rw [mfderiv_comp_apply p hσd hsub v, TauCeti.Manifold.mfderiv_subtype_val]
  change mvfderiv 𝓘(ℝ, E2) σ p.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E2)) p v) = _
  rw [mvfderiv_eq_fderiv]; rfl

/-- Injectivity of the differential of a regular smooth surface parametrization restricted to an
open parameter domain `U`. -/
theorem injective_mvfderiv_sigma_restrict (U : TopologicalSpace.Opens E2) (σ : E2 → E3)
    (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0) (p : U) :
    Function.Injective (mvfderiv 𝓘(ℝ, E2) (fun q : U ↦ σ q.1) p) := by
  intro v w hvw
  rw [mvfderiv_sigma_restrict_apply U σ hσ, mvfderiv_sigma_restrict_apply U σ hσ] at hvw
  have hinj : Function.Injective (fderiv ℝ σ p.1) :=
    (injective_fderiv_iff_normalCross_ne_zero σ p.1).mpr (hreg p.1 p.2)
  exact (openParamTangentEquiv p).injective (hinj hvw)

/-- The smooth Riemannian metric (first fundamental form) induced on an open parameter domain
`U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))` by a smooth regular surface parametrization
`σ : ℝ² → ℝ³`. -/
def inducedSurfaceMetric (U : TopologicalSpace.Opens E2) (σ : E2 → E3)
    (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E2) ∞ E2 (fun p : U ↦ TangentSpace 𝓘(ℝ, E2) p) :=
  TauCeti.inducedRiemannianMetric (fun p : U ↦ σ p.1)
    (by simpa using contMDiff_sigma_restrict U σ hσ)
    (injective_mvfderiv_sigma_restrict U σ hσ hreg)

/-- Unfolding identity for `inducedSurfaceMetric`. -/
theorem inducedSurfaceMetric_def (U : TopologicalSpace.Opens E2) (σ : E2 → E3)
    (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0) :
    inducedSurfaceMetric U σ hσ hreg =
      TauCeti.inducedRiemannianMetric (fun p : U ↦ σ p.1)
        (by simpa using contMDiff_sigma_restrict U σ hσ)
        (injective_mvfderiv_sigma_restrict U σ hσ hreg) := by rfl

/-- Inner product evaluation for `inducedSurfaceMetric`. -/
@[simp]
theorem inducedSurfaceMetric_inner (U : TopologicalSpace.Opens E2) (σ : E2 → E3)
    (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0)
    (p : U) (v w : TangentSpace 𝓘(ℝ, E2) p) :
    (inducedSurfaceMetric U σ hσ hreg).inner p v w =
      ⟪mvfderiv 𝓘(ℝ, E2) (fun q : U ↦ σ q.1) p v,
        mvfderiv 𝓘(ℝ, E2) (fun q : U ↦ σ q.1) p w⟫_ℝ := by
  simp [inducedSurfaceMetric_def]

/-- The smooth Riemannian `2`-manifold `TauCeti.WithMetric (inducedSurfaceMetric U σ hσ hreg)`
associated to a regular smooth surface parametrization `σ` on `U`. -/
abbrev InducedSurface (U : TopologicalSpace.Opens E2) (σ : E2 → E3)
    (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0) : Type :=
  TauCeti.WithMetric (inducedSurfaceMetric U σ hσ hreg)

/-- Hausdorff instance on `InducedSurface U σ hσ hreg`, pulled back from `U ⊆ ℝ²`. -/
instance instT2SpaceInducedSurface (U : TopologicalSpace.Opens E2) (σ : E2 → E3)
    (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0) :
    T2Space (InducedSurface U σ hσ hreg) :=
  (TauCeti.WithMetric.homeomorph (inducedSurfaceMetric U σ hσ hreg)).symm.t2Space

/-- The canonical immersion `InducedSurface U σ hσ hreg → ℝ³` sending `x` to `σ x.ofWithMetric.1`.
-/
def inducedSurfaceImmersion (U : TopologicalSpace.Opens E2) (σ : E2 → E3)
    (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0)
    (x : InducedSurface U σ hσ hreg) : E3 :=
  σ x.ofWithMetric.1

/-- Unfolding identity for `inducedSurfaceImmersion`. -/
theorem inducedSurfaceImmersion_def (U : TopologicalSpace.Opens E2) (σ : E2 → E3)
    (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0)
    (x : InducedSurface U σ hσ hreg) :
    inducedSurfaceImmersion U σ hσ hreg x = σ x.ofWithMetric.1 := by rfl

@[simp, grind =]
theorem inducedSurfaceImmersion_toWithMetric (U : TopologicalSpace.Opens E2) (σ : E2 → E3)
    (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0) (p : U) :
    inducedSurfaceImmersion U σ hσ hreg
      (TauCeti.WithMetric.toWithMetric (inducedSurfaceMetric U σ hσ hreg) p) = σ p.1 := by rfl

private def surfaceTangentModelEquiv {U : TopologicalSpace.Opens E2} {σ : E2 → E3}
    {hσ : ContDiffOn ℝ ∞ σ U} {hreg : ∀ p ∈ U, normalCross σ p ≠ 0}
    (x : InducedSurface U σ hσ hreg) :
    TangentSpace 𝓘(ℝ, E2) x ≃L[ℝ] E2 where
  toFun v := openParamTangentEquiv x.ofWithMetric
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) TauCeti.WithMetric.ofWithMetric x v)
  invFun w := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
    (TauCeti.WithMetric.toWithMetric (inducedSurfaceMetric U σ hσ hreg)) x.ofWithMetric
      ((openParamTangentEquiv x.ofWithMetric).symm w)
  left_inv v := by
    simp [TauCeti.WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric]
  right_inv w := by
    change openParamTangentEquiv x.ofWithMetric
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) TauCeti.WithMetric.ofWithMetric
        (TauCeti.WithMetric.toWithMetric (inducedSurfaceMetric U σ hσ hreg) x.ofWithMetric)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
          (TauCeti.WithMetric.toWithMetric (inducedSurfaceMetric U σ hσ hreg)) x.ofWithMetric
          ((openParamTangentEquiv x.ofWithMetric).symm w))) = w
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    simp
  map_add' u v := by simp
  map_smul' c v := by simp
  continuous_toFun :=
    (openParamTangentEquiv x.ofWithMetric).continuous.comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) TauCeti.WithMetric.ofWithMetric x).continuous
  continuous_invFun :=
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (TauCeti.WithMetric.toWithMetric (inducedSurfaceMetric U σ hσ hreg))
      x.ofWithMetric).continuous.comp (openParamTangentEquiv x.ofWithMetric).symm.continuous

private theorem mvfderiv_inducedSurfaceImmersion_apply (U : TopologicalSpace.Opens E2)
    (σ : E2 → E3) (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0)
    (x : InducedSurface U σ hσ hreg) (v : TangentSpace 𝓘(ℝ, E2) x) :
    mvfderiv 𝓘(ℝ, E2) (inducedSurfaceImmersion U σ hσ hreg) x v =
      fderiv ℝ σ x.ofWithMetric.1 (surfaceTangentModelEquiv x v) := by
  change mvfderiv 𝓘(ℝ, E2) ((fun q : U ↦ σ q.1) ∘ TauCeti.WithMetric.ofWithMetric) x v = _
  rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply, mvfderiv_sigma_restrict_apply U σ hσ]
  rfl

private theorem range_mvfderiv_inducedSurfaceImmersion (U : TopologicalSpace.Opens E2)
    (σ : E2 → E3) (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0)
    (x : InducedSurface U σ hσ hreg) :
    LinearMap.range (mvfderiv 𝓘(ℝ, E2) (inducedSurfaceImmersion U σ hσ hreg) x).toLinearMap =
      LinearMap.range (fderiv ℝ σ x.ofWithMetric.1).toLinearMap := by
  ext w
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    mvfderiv_inducedSurfaceImmersion_apply]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨surfaceTangentModelEquiv x v, hv⟩,
    fun ⟨u, hu⟩ ↦ ⟨(surfaceTangentModelEquiv x).symm u, by simp [hu]⟩⟩

/-- `inducedSurfaceImmersion U σ hσ hreg` is a smooth isometric immersion of
`InducedSurface U σ hσ hreg` into `EuclideanSpace ℝ (Fin 3)`. -/
theorem isIsometricImmersion_inducedSurfaceImmersion (U : TopologicalSpace.Opens E2)
    (σ : E2 → E3) (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0) :
    IsIsometricImmersion 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (inducedSurfaceImmersion U σ hσ hreg) := by
  have hcmd : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (inducedSurfaceImmersion U σ hσ hreg) :=
    (contMDiff_sigma_restrict U σ hσ).comp TauCeti.WithMetric.contMDiff_ofWithMetric
  rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨hcmd, fun x u v ↦ ?_⟩
  rw [inner_mfderiv_eq_inner_mvfderiv, TauCeti.WithMetric.inner_def]
  change ⟪mvfderiv 𝓘(ℝ, E2) ((fun q : U ↦ σ q.1) ∘ TauCeti.WithMetric.ofWithMetric) x u,
      mvfderiv 𝓘(ℝ, E2) ((fun q : U ↦ σ q.1) ∘ TauCeti.WithMetric.ofWithMetric) x v⟫_ℝ = _
  rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
    TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply, inducedSurfaceMetric_inner]

/-- The intrinsic semi-symmetric non-metric sectional curvature `K(p)` of a smooth regular
parametric surface `σ` on `U` at `p : U` with respect to a smooth ambient generator field `P` on
`ℝ³`, defined as the manifold `symmPlaneSectionalCurvature` of the `P^⊤`-generated semi-symmetric
non-metric connection on `InducedSurface U σ hσ hreg`. -/
def surfaceSnmSecCurvature (U : TopologicalSpace.Opens E2) (σ : E2 → E3)
    (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0)
    (P : Π y : E3, TangentSpace 𝓘(ℝ, E3) y)
    (hP : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3).tangent ∞ (T% P)) (p : U) : ℝ :=
  let f := inducedSurfaceImmersion U σ hσ hreg
  let hPtop : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞ (T% (tangentialPart 𝓘(ℝ, E2) f P)) :=
    contMDiff_tangentialPart (isIsometricImmersion_inducedSurfaceImmersion U σ hσ hreg).contMDiff hP
  let _ : ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E2) (InducedSurface U σ hσ hreg)
        (tangentialPart 𝓘(ℝ, E2) f P)) ∞ :=
    contMDiffCovariantDerivative_semiSymmetricNonMetricConnection hPtop
  (semiSymmetricNonMetricConnection 𝓘(ℝ, E2) (InducedSurface U σ hσ hreg)
    (tangentialPart 𝓘(ℝ, E2) f P)).symmPlaneSectionalCurvature
      (TauCeti.WithMetric.toWithMetric (inducedSurfaceMetric U σ hσ hreg) p) ⊤

/-- Unfolding identity for `surfaceSnmSecCurvature`. -/
theorem surfaceSnmSecCurvature_def (U : TopologicalSpace.Opens E2) (σ : E2 → E3)
    (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0)
    (P : Π y : E3, TangentSpace 𝓘(ℝ, E3) y)
    (hP : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3).tangent ∞ (T% P)) (p : U) :
    surfaceSnmSecCurvature U σ hσ hreg P hP p =
      (let f := inducedSurfaceImmersion U σ hσ hreg
      let hPtop : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞ (T% (tangentialPart 𝓘(ℝ, E2) f P)) :=
        contMDiff_tangentialPart
          (isIsometricImmersion_inducedSurfaceImmersion U σ hσ hreg).contMDiff hP
      let _ : ContMDiffCovariantDerivative
          (semiSymmetricNonMetricConnection 𝓘(ℝ, E2) (InducedSurface U σ hσ hreg)
            (tangentialPart 𝓘(ℝ, E2) f P)) ∞ :=
        contMDiffCovariantDerivative_semiSymmetricNonMetricConnection hPtop
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E2) (InducedSurface U σ hσ hreg)
        (tangentialPart 𝓘(ℝ, E2) f P)).symmPlaneSectionalCurvature
          (TauCeti.WithMetric.toWithMetric (inducedSurfaceMetric U σ hσ hreg) p) ⊤) := by rfl

/-- The intrinsic sectional curvature `K(p)` of a smooth regular parametric surface `σ` on `U` with
respect to `canonicalSnmConnection C`. -/
def surfaceCanonicalSnmSecCurvature (U : TopologicalSpace.Opens E2) (σ : E2 → E3)
    (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0) (C : E3) (p : U) : ℝ :=
  surfaceSnmSecCurvature U σ hσ hreg (constFieldEuclid3 C) (contMDiff_constFieldEuclid3 C) p

/-- Unfolding identity for `surfaceCanonicalSnmSecCurvature`. -/
theorem surfaceCanonicalSnmSecCurvature_def (U : TopologicalSpace.Opens E2) (σ : E2 → E3)
    (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0) (C : E3) (p : U) :
    surfaceCanonicalSnmSecCurvature U σ hσ hreg C p =
      surfaceSnmSecCurvature U σ hσ hreg (constFieldEuclid3 C) (contMDiff_constFieldEuclid3 C) p :=
  by rfl

private theorem secondFundamentalForm_inducedSurfaceImmersion_eq
    (U : TopologicalSpace.Opens E2) (σ : E2 → E3) (hσ : ContDiffOn ℝ ∞ σ U)
    (hreg : ∀ p ∈ U, normalCross σ p ≠ 0) (x : InducedSurface U σ hσ hreg)
    (u v : TangentSpace 𝓘(ℝ, E2) x) :
    TauCeti.Manifold.secondFundamentalForm 𝓘(ℝ, E2) (inducedSurfaceImmersion U σ hσ hreg) x u v =
      TauCeti.secondFundamentalForm ℝ σ x.ofWithMetric.1
        (surfaceTangentModelEquiv x u) (surfaceTangentModelEquiv x v) := by
  let _ : IsManifold 𝓘(ℝ, E2) 2 (InducedSurface U σ hσ hreg) := inferInstance
  let M_σ := InducedSurface U σ hσ hreg
  let f_σ := inducedSurfaceImmersion U σ hσ hreg
  let ι : M_σ → E2 := Subtype.val ∘ TauCeti.WithMetric.ofWithMetric
  have hι_cmd : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ι :=
    contMDiff_subtype_val.comp TauCeti.WithMetric.contMDiff_ofWithMetric
  have hι_mf (y : M_σ) :
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ι y =
        ((surfaceTangentModelEquiv y).trans
          (tangentSpaceCastModel 𝓘(ℝ, E2) (ι y)).symm).toContinuousLinearMap := by
    have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Subtype.val : U → E2) y.ofWithMetric :=
      (contMDiff_subtype_val (n := ∞) y.ofWithMetric).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) TauCeti.WithMetric.ofWithMetric y :=
      (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric y).mdifferentiableAt
    ext w
    rw [show ι = Subtype.val ∘ TauCeti.WithMetric.ofWithMetric from rfl,
      mfderiv_comp_apply y h1 h2 w, TauCeti.Manifold.mfderiv_subtype_val]
    rfl
  have hι_inv (y : M_σ) : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ι y).IsInvertible :=
    ⟨(surfaceTangentModelEquiv y).trans (tangentSpaceCastModel 𝓘(ℝ, E2) (ι y)).symm,
      (hι_mf y).symm⟩
  let v₀ : E2 := surfaceTangentModelEquiv x v
  let V_E2 : Π z : E2, TangentSpace 𝓘(ℝ, E2) z :=
    fun z ↦ (tangentSpaceCastModel 𝓘(ℝ, E2) z).symm v₀
  have hV_E2 : CMDiff ∞ (T% V_E2) := by
    rw [show V_E2 = fun _ ↦ v₀ from funext fun _ ↦ by rfl]
    exact (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  let V : Π y : M_σ, TangentSpace 𝓘(ℝ, E2) y := VectorField.mpullback 𝓘(ℝ, E2) 𝓘(ℝ, E2) ι V_E2
  have hV_md : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent (T% V) x :=
    (hV_E2.mdifferentiable (by simp) (ι x)).mpullback_vectorField hι_cmd.contMDiffAt (hι_inv x)
      (by simp)
  have hV_apply (y : M_σ) : surfaceTangentModelEquiv y (V y) = v₀ := by
    have hm := (hι_inv y).self_apply_inverse (V_E2 (ι y))
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ι y (V y) = V_E2 (ι y) at hm
    rw [hι_mf y] at hm
    simpa [V_E2] using congrArg (tangentSpaceCastModel 𝓘(ℝ, E2) (ι y)) hm
  have hVx : V x = v := (surfaceTangentModelEquiv x).injective (hV_apply x)
  have hf2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) 2 f_σ x :=
    ((isIsometricImmersion_inducedSurfaceImmersion U σ hσ hreg).contMDiff.of_le (by simp)) x
  have h_sff := secondFundamentalForm_eq_of_section 𝓘(ℝ, E2) hf2 hV_md u
  rw [hVx] at h_sff
  have hdfV : (fun y : M_σ ↦ mvfderiv 𝓘(ℝ, E2) f_σ y (V y)) =
      (fun z : E2 ↦ fderiv ℝ σ z v₀) ∘ ι := by
    funext y; rw [mvfderiv_inducedSurfaceImmersion_apply, hV_apply y]; rfl
  have hσ2 : ContDiffAt ℝ 2 σ (ι x) :=
    (hσ.contDiffAt (U.isOpen.mem_nhds x.ofWithMetric.2)).of_le (by simp)
  have hfd_diff : HasFDerivAt (fun z : E2 ↦ fderiv ℝ σ z v₀)
      ((fderiv ℝ (fderiv ℝ σ) (ι x)).flip v₀) (ι x) :=
    hσ2.hasFDerivAt_fderiv_apply le_rfl v₀
  have hmvf : mvfderiv 𝓘(ℝ, E2) ((fun z : E2 ↦ fderiv ℝ σ z v₀) ∘ ι) x u =
      fderiv ℝ (fderiv ℝ σ) x.ofWithMetric.1 (surfaceTangentModelEquiv x u) v₀ := by
    rw [mvfderiv_comp_hasFDerivAt hfd_diff (hι_cmd.mdifferentiableAt (by simp) (x := x)) u]
    change ((fderiv ℝ (fderiv ℝ σ) (ι x)).flip v₀)
      (NormedSpace.fromTangentSpace (ι x) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ι x u)) = _
    rw [hι_mf x]; rfl
  have hrange : (LinearMap.range (mvfderiv 𝓘(ℝ, E2) f_σ x).toLinearMap)ᗮ =
      (LinearMap.range (fderiv ℝ σ x.ofWithMetric.1).toLinearMap)ᗮ :=
    congrArg Submodule.orthogonal (range_mvfderiv_inducedSurfaceImmersion U σ hσ hreg x)
  rw [h_sff, hdfV, hmvf, TauCeti.secondFundamentalForm_apply]
  let z := fderiv ℝ (fderiv ℝ σ) x.ofWithMetric.1 (surfaceTangentModelEquiv x u) v₀
  change (LinearMap.range (mvfderiv 𝓘(ℝ, E2) f_σ x).toLinearMap)ᗮ.starProjection z =
    (fderiv ℝ σ x.ofWithMetric.1).rangeᗮ.starProjection z
  have hdiff_mem :
      (LinearMap.range (mvfderiv 𝓘(ℝ, E2) f_σ x).toLinearMap)ᗮ.starProjection z -
        (fderiv ℝ σ x.ofWithMetric.1).rangeᗮ.starProjection z ∈
      (fderiv ℝ σ x.ofWithMetric.1).rangeᗮ := by
    refine Submodule.sub_mem _ ?_ (Submodule.starProjection_apply_mem _ z)
    rw [← hrange]
    exact Submodule.starProjection_apply_mem _ z
  have hdiff_orth :
      ∀ w ∈ (fderiv ℝ σ x.ofWithMetric.1).rangeᗮ,
        ⟪(LinearMap.range (mvfderiv 𝓘(ℝ, E2) f_σ x).toLinearMap)ᗮ.starProjection z -
            (fderiv ℝ σ x.ofWithMetric.1).rangeᗮ.starProjection z, w⟫_ℝ = 0 := by
    intro w hw
    have hw' : w ∈ (LinearMap.range (mvfderiv 𝓘(ℝ, E2) f_σ x).toLinearMap)ᗮ := by rwa [hrange]
    rw [inner_sub_left, Submodule.inner_starProjection_left_eq_right,
      Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hw',
      Submodule.starProjection_eq_self_iff.mpr hw, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hdiff_orth _ hdiff_mem))

/-- Bridge identifying the intrinsic Levi-Civita sectional curvature of
`InducedSurface U σ hσ hreg` at `p : U` with `ParametricSurface.gaussCurvature σ p.1`. -/
theorem symmPlaneSectionalCurvature_leviCivita_inducedSurface_eq_gaussCurvature
    (U : TopologicalSpace.Opens E2) (σ : E2 → E3) (hσ : ContDiffOn ℝ ∞ σ U)
    (hreg : ∀ p ∈ U, normalCross σ p ≠ 0) (p : U) :
    (leviCivitaConnection 𝓘(ℝ, E2) (InducedSurface U σ hσ hreg)).symmPlaneSectionalCurvature
        (TauCeti.WithMetric.toWithMetric (inducedSurfaceMetric U σ hσ hreg) p) ⊤ =
      gaussCurvature σ p.1 := by
  let _ : IsManifold 𝓘(ℝ, E2) ∞ (InducedSurface U σ hσ hreg) := inferInstance
  let x := TauCeti.WithMetric.toWithMetric (inducedSurfaceMetric U σ hσ hreg) p
  let f_σ := inducedSurfaceImmersion U σ hσ hreg
  have hf := isIsometricImmersion_inducedSurfaceImmersion U σ hσ hreg
  have hdim : Module.finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  let u₀ : TangentSpace 𝓘(ℝ, E2) x := (surfaceTangentModelEquiv x).symm (EuclideanSpace.single 0 1)
  let u₁ : TangentSpace 𝓘(ℝ, E2) x := (surfaceTangentModelEquiv x).symm (EuclideanSpace.single 1 1)
  have hli_std : LinearIndependent ℝ ![EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] := by
    have hcomp : ![EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] =
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
      funext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
    rw [hcomp]; exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
  have hli : LinearIndependent ℝ ![u₀, u₁] := by
    have hmap : ![u₀, u₁] = (surfaceTangentModelEquiv x).symm.toLinearEquiv ∘
        ![EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] := by
      funext i; fin_cases i <;> rfl
    rw [hmap]; exact hli_std.map' _ (surfaceTangentModelEquiv x).symm.toLinearEquiv.ker
  have hinner_ui (i j : Fin 2) :
      ⟪![u₀, u₁] i, ![u₀, u₁] j⟫_ℝ = firstFundForm σ p.1 i j := by
    rw [← hf.inner_mfderiv x, inner_mfderiv_eq_inner_mvfderiv,
      mvfderiv_inducedSurfaceImmersion_apply, mvfderiv_inducedSurfaceImmersion_apply]
    fin_cases i <;> fin_cases j <;>
      simp [u₀, u₁, firstFundForm_apply, paramTangent_def, x]
  have hgram : Matrix.gram ℝ ![u₀, u₁] = firstFundForm σ p.1 := by ext i j; exact hinner_ui i j
  let N := unitNormal σ p.1
  have hN_orth : N ∈ (LinearMap.range (mvfderiv 𝓘(ℝ, E2) f_σ x).toLinearMap)ᗮ := by
    rw [range_mvfderiv_inducedSurfaceImmersion]; exact unitNormal_mem_orthogonal_range_fderiv σ p.1
  have hN_norm : ‖N‖ = 1 := norm_unitNormal_of_ne_zero (hreg p.1 p.2)
  have hN_inner : ⟪N, N⟫_ℝ = 1 := inner_self_unitNormal_of_ne_zero (hreg p.1 p.2)
  have hσ2 : ContDiffAt ℝ 2 σ p.1 := (hσ.contDiffAt (U.isOpen.mem_nhds p.2)).of_le (by simp)
  have hII_N (i j : Fin 2) :
      TauCeti.Manifold.secondFundamentalForm 𝓘(ℝ, E2) f_σ x (![u₀, u₁] i) (![u₀, u₁] j) =
        secondFundFormMat σ p.1 i j • N := by
    have hfactor := secondFundamentalForm_eq_inner_smul_unit_normal_dim_two hdim hf x hN_orth
      hN_norm (![u₀, u₁] i) (![u₀, u₁] j)
    rw [hfactor, secondFundamentalForm_inducedSurfaceImmersion_eq, real_inner_comm]
    congr 1
    have h_sff_ij : ∀ a b : Fin 2,
        ⟪N, TauCeti.secondFundamentalForm ℝ σ p.1
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)⟫_ℝ =
          secondFundFormMat σ p.1 a b := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        exact (secondFundFormMat_apply_eq_inner_secondFundamentalForm hσ2 _ _).symm
    fin_cases i <;> fin_cases j <;>
      simpa [u₀, u₁, x, N] using h_sff_ij _ _
  rw [symmPlaneSectionalCurvature_leviCivita_top_eq_sectionalCurvature hdim x hli,
    sectionalCurvature_apply, hgram,
    inner_curvatureTensor_eq_secondFundamentalForm 𝓘(ℝ, E2) (hf.of_le (by simp)) x u₀ u₁ u₁ u₀]
  have h00 := hII_N 0 0; have h11 := hII_N 1 1; have h01 := hII_N 0 1; have h10 := hII_N 1 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11 h01 h10
  rw [h11, h00, h01, h10, gaussCurvature_eq_det_div (hreg p.1 p.2), Matrix.det_fin_two,
    Matrix.det_fin_two]
  simp only [real_inner_smul_left, real_inner_smul_right, hN_inner, mul_one]; ring

/-- Bridge identifying the intrinsic `immersedMeanCurvature` of `InducedSurface U σ hσ hreg` along
`unitNormal σ p.1` at `p : U` with `ParametricSurface.meanCurvature σ p.1`. -/
theorem immersedMeanCurvature_inducedSurface_eq_meanCurvature
    (U : TopologicalSpace.Opens E2) (σ : E2 → E3) (hσ : ContDiffOn ℝ ∞ σ U)
    (hreg : ∀ p ∈ U, normalCross σ p ≠ 0) (p : U) :
    immersedMeanCurvature 𝓘(ℝ, E2) (inducedSurfaceImmersion U σ hσ hreg)
        (TauCeti.WithMetric.toWithMetric (inducedSurfaceMetric U σ hσ hreg) p)
        (unitNormal σ p.1) =
      meanCurvature σ p.1 := by
  let _ : IsManifold 𝓘(ℝ, E2) ∞ (InducedSurface U σ hσ hreg) := inferInstance
  let x := TauCeti.WithMetric.toWithMetric (inducedSurfaceMetric U σ hσ hreg) p
  let f_σ := inducedSurfaceImmersion U σ hσ hreg
  have hf := isIsometricImmersion_inducedSurfaceImmersion U σ hσ hreg
  have hinj : Function.Injective (fderiv ℝ σ p.1) :=
    (injective_fderiv_iff_normalCross_ne_zero σ p.1).mpr (hreg p.1 p.2)
  have hσ2 : ContDiffAt ℝ 2 σ p.1 := (hσ.contDiffAt (U.isOpen.mem_nhds p.2)).of_le (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E2) x)
  let e := fun k ↦ surfaceTangentModelEquiv x (b k)
  let b_vec : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E2) x)) → (fderiv ℝ σ p.1).range :=
    fun k ↦ ⟨fderiv ℝ σ p.1 (e k), e k, rfl⟩
  have hb_orth : Orthonormal ℝ b_vec := by
    rw [orthonormal_iff_ite]; intro i j; rw [Submodule.coe_inner]
    have hiso : ⟪fderiv ℝ σ p.1 (e i), fderiv ℝ σ p.1 (e j)⟫_ℝ = ⟪b i, b j⟫_ℝ := by
      change ⟪fderiv ℝ σ x.ofWithMetric.1 (surfaceTangentModelEquiv x (b i)),
          fderiv ℝ σ x.ofWithMetric.1 (surfaceTangentModelEquiv x (b j))⟫_ℝ = _
      rw [← mvfderiv_inducedSurfaceImmersion_apply, ← mvfderiv_inducedSurfaceImmersion_apply,
        ← inner_mfderiv_eq_inner_mvfderiv, hf.inner_mfderiv]
    rw [hiso]; exact orthonormal_iff_ite.mp b.orthonormal i j
  have hcard : Fintype.card (Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E2) x))) =
      Module.finrank ℝ (fderiv ℝ σ p.1).range := by
    rw [Fintype.card_fin, TauCeti.finrank_tangentSpace, LinearMap.finrank_range_of_inj hinj]
  have hdim_pos : 0 < Module.finrank ℝ (TangentSpace 𝓘(ℝ, E2) x) := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]; omega
  let _ : Nonempty (Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E2) x))) :=
    Fin.pos_iff_nonempty.mp hdim_pos
  let b_onb : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E2) x))) ℝ
      (fderiv ℝ σ p.1).range :=
    (Module.Basis.mk hb_orth.linearIndependent
      (hb_orth.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge).toOrthonormalBasis
      (by simpa [Module.Basis.coe_mk] using hb_orth)
  have hb_apply (k : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E2) x))) :
      fderiv ℝ σ p.1 (e k) = (b_onb k : E3) := by simp [b_onb, b_vec]
  rw [meanCurvature_eq_half_inner_meanCurvatureVector hσ2,
    TauCeti.meanCurvatureVector_eq_sum hinj b_onb hb_apply, inner_sum, immersedMeanCurvature_def]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [secondFundamentalForm_inducedSurfaceImmersion_eq, real_inner_comm]

/-- **Parametric surface semi-symmetric non-metric sectional curvature formula**: for any smooth
regular surface parametrization `σ` on `U : TopologicalSpace.Opens ℝ²` and any smooth ambient
vector field `P` on `ℝ³`, the intrinsic manifold sectional curvature `surfaceSnmSecCurvature` at
`p : U` equals `K̃(Dσ_{p}(ℝ²)) + G(p) - ⟨P(σ p), N(p)⟩ H(p)`. -/
theorem surfaceSnmSecCurvature_eq (U : TopologicalSpace.Opens E2) (σ : E2 → E3)
    (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0)
    (P : Π y : E3, TangentSpace 𝓘(ℝ, E3) y) (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 P) ∞]
    (p : U) :
    surfaceSnmSecCurvature U σ hσ hreg P hP p =
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 P).symmPlaneSectionalCurvature (σ p.1)
          (Submodule.map (tangentSpaceCastModel 𝓘(ℝ, E3) (σ p.1)).symm.toLinearMap
            (LinearMap.range (fderiv ℝ σ p.1).toLinearMap)) +
        gaussCurvature σ p.1 -
        ⟪tangentSpaceCastModel 𝓘(ℝ, E3) (σ p.1) (P (σ p.1)), unitNormal σ p.1⟫_ℝ *
          meanCurvature σ p.1 := by
  let _ : IsManifold 𝓘(ℝ, E2) ∞ (InducedSurface U σ hσ hreg) := inferInstance
  let x := TauCeti.WithMetric.toWithMetric (inducedSurfaceMetric U σ hσ hreg) p
  let f_σ := inducedSurfaceImmersion U σ hσ hreg
  have hf := isIsometricImmersion_inducedSurfaceImmersion U σ hσ hreg
  have hPtop : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞ (T% (tangentialPart 𝓘(ℝ, E2) f_σ P)) :=
    contMDiff_tangentialPart hf.contMDiff hP
  let _ : ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E2) (InducedSurface U σ hσ hreg)
        (tangentialPart 𝓘(ℝ, E2) f_σ P)) ∞ :=
    contMDiffCovariantDerivative_semiSymmetricNonMetricConnection hPtop
  have hN_orth : unitNormal σ p.1 ∈ (LinearMap.range (mvfderiv 𝓘(ℝ, E2) f_σ x).toLinearMap)ᗮ := by
    rw [range_mvfderiv_inducedSurfaceImmersion]; exact unitNormal_mem_orthogonal_range_fderiv σ p.1
  have hN_norm : ‖unitNormal σ p.1‖ = 1 := norm_unitNormal_of_ne_zero (hreg p.1 p.2)
  rw [surfaceSnmSecCurvature_def]
  dsimp only
  rw [symmPlaneSectionalCurvature_snm_surface_eq finrank_euclideanSpace_fin hf hP x
      hN_orth hN_norm,
    range_mvfderiv_inducedSurfaceImmersion,
    symmPlaneSectionalCurvature_leviCivita_inducedSurface_eq_gaussCurvature U σ hσ hreg p,
    immersedMeanCurvature_inducedSurface_eq_meanCurvature U σ hσ hreg p]
  rfl

/-- Specialization of `surfaceSnmSecCurvature_eq` to `canonicalSnmConnection C`. -/
theorem surfaceCanonicalSnmSecCurvature_eq (U : TopologicalSpace.Opens E2) (σ : E2 → E3)
    (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0) (C : E3) (p : U) :
    surfaceCanonicalSnmSecCurvature U σ hσ hreg C p =
      (canonicalSnmConnection C).symmPlaneSectionalCurvature (σ p.1)
          (Submodule.map (tangentSpaceCastModel 𝓘(ℝ, E3) (σ p.1)).symm.toLinearMap
            (LinearMap.range (fderiv ℝ σ p.1).toLinearMap)) +
        gaussCurvature σ p.1 - ⟪C, unitNormal σ p.1⟫_ℝ * meanCurvature σ p.1 := by
  have h1 := surfaceSnmSecCurvature_eq U σ hσ hreg (constFieldEuclid3 C)
    (contMDiff_constFieldEuclid3 C) p
  rw [tangentSpaceCastModel_constFieldEuclid3] at h1
  simpa only [surfaceCanonicalSnmSecCurvature_def, canonicalSnmConnection_def] using h1

/-- **Unit-normal canonical snm sectional curvature formula**: when `‖C‖ = 1`, for every `p : U`,
`surfaceCanonicalSnmSecCurvature U σ hσ hreg C p = (1 - ⟨N(p), C⟩²) / 2 + G(p) - ⟨C, N(p)⟩ H(p)`.
-/
theorem surfaceCanonicalSnmSecCurvature_eq_of_unit_normal (U : TopologicalSpace.Opens E2)
    (σ : E2 → E3) (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0)
    {C : E3} (hC : ‖C‖ = 1) (p : U) :
    surfaceCanonicalSnmSecCurvature U σ hσ hreg C p =
      (1 - ⟪unitNormal σ p.1, C⟫_ℝ ^ 2) / 2 +
        gaussCurvature σ p.1 - ⟪C, unitNormal σ p.1⟫_ℝ * meanCurvature σ p.1 := by
  have hinj : Function.Injective (fderiv ℝ σ p.1).toLinearMap :=
    (injective_fderiv_iff_normalCross_ne_zero σ p.1).mpr (hreg p.1 p.2)
  have hdim : Module.finrank ℝ (LinearMap.range (fderiv ℝ σ p.1).toLinearMap) = 2 := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  rw [surfaceCanonicalSnmSecCurvature_eq,
    symmPlaneSectionalCurvature_canonicalSnmConnection_map_of_unit_normal hC (σ p.1) hdim
      (unitNormal_mem_orthogonal_range_fderiv σ p.1) (norm_unitNormal_of_ne_zero (hreg p.1 p.2))]

/-- **Orthonormal-frame canonical snm sectional curvature formula**: for any `C : ℝ³` and any
orthonormal tangent pair `(u, v)` in `range (fderiv ℝ σ p.1)`,
`surfaceCanonicalSnmSecCurvature U σ hσ hreg C p =`
`(⟨u, C⟩² + ⟨v, C⟩²) / 2 + G(p) - ⟨C, N(p)⟩ H(p)`. -/
theorem surfaceCanonicalSnmSecCurvature_eq_of_orthonormal (U : TopologicalSpace.Opens E2)
    (σ : E2 → E3) (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0)
    (C : E3) (p : U) {u v : E3}
    (hu : u ∈ LinearMap.range (fderiv ℝ σ p.1).toLinearMap)
    (hv : v ∈ LinearMap.range (fderiv ℝ σ p.1).toLinearMap)
    (huv : Orthonormal ℝ ![u, v]) :
    surfaceCanonicalSnmSecCurvature U σ hσ hreg C p =
      (⟪u, C⟫_ℝ ^ 2 + ⟪v, C⟫_ℝ ^ 2) / 2 +
        gaussCurvature σ p.1 - ⟪C, unitNormal σ p.1⟫_ℝ * meanCurvature σ p.1 := by
  have hinj : Function.Injective (fderiv ℝ σ p.1).toLinearMap :=
    (injective_fderiv_iff_normalCross_ne_zero σ p.1).mpr (hreg p.1 p.2)
  have hdim : Module.finrank ℝ (LinearMap.range (fderiv ℝ σ p.1).toLinearMap) = 2 := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  rw [surfaceCanonicalSnmSecCurvature_eq,
    symmPlaneSectionalCurvature_canonicalSnmConnection_map_of_orthonormal C (σ p.1) hdim hu hv huv]

/-- **Orthogonal-parameter canonical snm sectional curvature formula**: when the coordinate
tangents at `p : U` are orthogonal (`firstFundForm σ p.1 0 1 = 0`),
`surfaceCanonicalSnmSecCurvature` equals
`(⟨∂₀σ, C⟩² / E + ⟨∂₁σ, C⟩² / G_11) / 2 + gaussCurvature - ⟨C, N⟩ meanCurvature`. -/
theorem surfaceCanonicalSnmSecCurvature_eq_of_orthogonal_params (U : TopologicalSpace.Opens E2)
    (σ : E2 → E3) (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0)
    (C : E3) (p : U) (horth : firstFundForm σ p.1 0 1 = 0) :
    surfaceCanonicalSnmSecCurvature U σ hσ hreg C p =
      (⟪paramTangent σ p.1 0, C⟫_ℝ ^ 2 / firstFundForm σ p.1 0 0 +
          ⟪paramTangent σ p.1 1, C⟫_ℝ ^ 2 / firstFundForm σ p.1 1 1) / 2 +
        gaussCurvature σ p.1 - ⟪C, unitNormal σ p.1⟫_ℝ * meanCurvature σ p.1 := by
  have hli := (normalCross_ne_zero_iff_linearIndependent σ p.1).mp (hreg p.1 p.2)
  have ht0_ne : paramTangent σ p.1 0 ≠ 0 := hli.ne_zero 0
  have ht1_ne : paramTangent σ p.1 1 ≠ 0 := hli.ne_zero 1
  have hn0 : ‖paramTangent σ p.1 0‖ ≠ 0 := norm_ne_zero_iff.mpr ht0_ne
  have hn1 : ‖paramTangent σ p.1 1‖ ≠ 0 := norm_ne_zero_iff.mpr ht1_ne
  let u : E3 := ‖paramTangent σ p.1 0‖⁻¹ • paramTangent σ p.1 0
  let v : E3 := ‖paramTangent σ p.1 1‖⁻¹ • paramTangent σ p.1 1
  have hu_mem : u ∈ LinearMap.range (fderiv ℝ σ p.1).toLinearMap :=
    Submodule.smul_mem _ _ ⟨EuclideanSpace.single 0 1, rfl⟩
  have hv_mem : v ∈ LinearMap.range (fderiv ℝ σ p.1).toLinearMap :=
    Submodule.smul_mem _ _ ⟨EuclideanSpace.single 1 1, rfl⟩
  have huv : Orthonormal ℝ ![u, v] := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j
    · change ⟪u, u⟫_ℝ = 1
      dsimp only [u]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hn0]
    · change ⟪u, v⟫_ℝ = 0
      dsimp only [u, v]
      rw [real_inner_smul_left, real_inner_smul_right, ← firstFundForm_apply, horth, mul_zero,
        mul_zero]
    · change ⟪v, u⟫_ℝ = 0
      dsimp only [u, v]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
      rw [← firstFundForm_apply, horth, mul_zero, mul_zero]
    · change ⟪v, v⟫_ℝ = 1
      dsimp only [v]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hn1]
  have hI00 : firstFundForm σ p.1 0 0 = ‖paramTangent σ p.1 0‖ ^ 2 := by
    rw [firstFundForm_apply, real_inner_self_eq_norm_sq]
  have hI11 : firstFundForm σ p.1 1 1 = ‖paramTangent σ p.1 1‖ ^ 2 := by
    rw [firstFundForm_apply, real_inner_self_eq_norm_sq]
  rw [surfaceCanonicalSnmSecCurvature_eq_of_orthonormal U σ hσ hreg C p hu_mem hv_mem huv,
    hI00, hI11]
  simp only [u, v, real_inner_smul_left]
  congr 2; field_simp [hn0, hn1]

/-- **Open-restriction invariance of `surfaceSnmSecCurvature`**: restricting a regular smooth
parametrization `σ` from `U` to an open subset `V ≤ U` preserves `surfaceSnmSecCurvature` at every
point `p : V`. -/
theorem surfaceSnmSecCurvature_mono {V U : TopologicalSpace.Opens E2} (hVU : V ≤ U)
    (σ : E2 → E3) (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0)
    (P : Π y : E3, TangentSpace 𝓘(ℝ, E3) y) (hP : CMDiff ∞ (T% P)) (p : V) :
    surfaceSnmSecCurvature V σ (hσ.mono hVU) (fun q hq ↦ hreg q (hVU hq)) P hP p =
      surfaceSnmSecCurvature U σ hσ hreg P hP ⟨p.1, hVU p.2⟩ := by
  let _ : ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 P) ∞ :=
    contMDiffCovariantDerivative_semiSymmetricNonMetricConnection hP
  rw [surfaceSnmSecCurvature_eq, surfaceSnmSecCurvature_eq]

/-- **Open-restriction invariance of `surfaceCanonicalSnmSecCurvature`**: restricting a regular
smooth parametrization `σ` from `U` to `V ≤ U` preserves `surfaceCanonicalSnmSecCurvature`. -/
theorem surfaceCanonicalSnmSecCurvature_mono {V U : TopologicalSpace.Opens E2} (hVU : V ≤ U)
    (σ : E2 → E3) (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0)
    (C : E3) (p : V) :
    surfaceCanonicalSnmSecCurvature V σ (hσ.mono hVU) (fun q hq ↦ hreg q (hVU hq)) C p =
      surfaceCanonicalSnmSecCurvature U σ hσ hreg C ⟨p.1, hVU p.2⟩ :=
  surfaceSnmSecCurvature_mono hVU σ hσ hreg (constFieldEuclid3 C) (contMDiff_constFieldEuclid3 C) p

/-- Ambient translation preserves Gaussian curvature. -/
@[scoped simp]
theorem gaussCurvature_add_const (σ : E2 → E3) (c : E3) (p : E2) :
    gaussCurvature (fun q ↦ σ q + c) p = gaussCurvature σ p := by
  rw [gaussCurvature_def, gaussCurvature_def, weingartenMatrix_def, weingartenMatrix_def,
    firstFundForm_add_const, secondFundFormMat_add_const]

/-- **Characterization of equality with ambient sectional curvature (`K = K̃ ↔ G = ⟨P, N⟩ H`)**:
for any smooth regular surface parametrization `σ` on `U` and smooth ambient vector field `P`,
the intrinsic snm sectional curvature agrees with the ambient snm sectional curvature of the
tangent plane at `p : U` if and only if `G(p) = ⟨P(σ p), N(p)⟩ H(p)`. -/
theorem surfaceSnmSecCurvature_eq_ambient_iff (U : TopologicalSpace.Opens E2) (σ : E2 → E3)
    (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0)
    (P : Π y : E3, TangentSpace 𝓘(ℝ, E3) y) (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 P) ∞]
    (p : U) :
    surfaceSnmSecCurvature U σ hσ hreg P hP p =
        (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 P).symmPlaneSectionalCurvature (σ p.1)
          (Submodule.map (tangentSpaceCastModel 𝓘(ℝ, E3) (σ p.1)).symm.toLinearMap
            (LinearMap.range (fderiv ℝ σ p.1).toLinearMap)) ↔
      gaussCurvature σ p.1 =
        ⟪tangentSpaceCastModel 𝓘(ℝ, E3) (σ p.1) (P (σ p.1)), unitNormal σ p.1⟫_ℝ *
          meanCurvature σ p.1 := by
  rw [surfaceSnmSecCurvature_eq]; constructor <;> intro h <;> linarith

/-- **Canonical characterization of `K = K̃` (`K = K̃ ↔ G = ⟨C, N⟩ H`)**: for
`canonicalSnmConnection C`, `surfaceCanonicalSnmSecCurvature` agrees with the ambient plane
sectional curvature of the tangent plane at `p : U` if and only if `G(p) = ⟨C, N(p)⟩ H(p)`. -/
theorem surfaceCanonicalSnmSecCurvature_eq_ambient_iff (U : TopologicalSpace.Opens E2)
    (σ : E2 → E3) (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0)
    (C : E3) (p : U) :
    surfaceCanonicalSnmSecCurvature U σ hσ hreg C p =
        (canonicalSnmConnection C).symmPlaneSectionalCurvature (σ p.1)
          (Submodule.map (tangentSpaceCastModel 𝓘(ℝ, E3) (σ p.1)).symm.toLinearMap
            (LinearMap.range (fderiv ℝ σ p.1).toLinearMap)) ↔
      gaussCurvature σ p.1 = ⟪C, unitNormal σ p.1⟫_ℝ * meanCurvature σ p.1 := by
  rw [surfaceCanonicalSnmSecCurvature_eq]; constructor <;> intro h <;> linarith

/-- **Translation invariance of intrinsic sectional curvature**: translating a smooth regular
surface `σ` by a constant ambient vector `v₀ : ℝ³` leaves `surfaceCanonicalSnmSecCurvature`
unchanged at every parameter point `p : U`. -/
theorem surfaceCanonicalSnmSecCurvature_add_const (U : TopologicalSpace.Opens E2) (σ : E2 → E3)
    (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0) (C v₀ : E3) (p : U) :
    surfaceCanonicalSnmSecCurvature U (fun q ↦ σ q + v₀) (hσ.add contDiffOn_const)
        (fun q hq ↦ by simpa [normalCross_add_const] using hreg q hq) C p =
      surfaceCanonicalSnmSecCurvature U σ hσ hreg C p := by
  rw [surfaceCanonicalSnmSecCurvature_eq, surfaceCanonicalSnmSecCurvature_eq]
  have hfd : fderiv ℝ (fun q ↦ σ q + v₀) p.1 = fderiv ℝ σ p.1 := fderiv_add_const v₀
  rw [hfd, symmPlaneSectionalCurvature_canonicalSnmConnection_map_symm C (σ p.1 + v₀) (σ p.1),
    gaussCurvature_add_const, unitNormal_add_const, meanCurvature_add_const]

end InducedManifold

end

end Papers.arxiv_2405_12831

end
